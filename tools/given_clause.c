/* Given-clause saturation for condensed detachment, bounded by formula size (C version of
   tools/given_clause.py, same semantics, much faster).

   Every kept formula has at most W symbols, so the kept set is finite up to renaming and the loop
   terminates. At the end, every formula with a derivation whose formulas all have at most W
   symbols is an instance of a kept formula: forward subsumption drops only instances of kept
   formulas, and condensed detachment lifts instances (if X is an instance of b and X -> Y of a,
   then Y is an instance of D(a, b), which has at most as many symbols as Y).

   Formulas are flat preorder arrays: a variable is its number (0, 1, ... in order of first
   occurrence), C (->) is -1, N is -2, o (verum) is -3, f (falsum) is -4. Input and output in
   Polish notation (C, N, o, f, other lower-case letters variables).

   Usage: given_clause W AXIOM [TARGET...] [-d DUMPFILE] [-r REPORT] [-l LEMMA,LEMMA,...] [-a]
     -d  write every kept formula (Polish) to DUMPFILE at the end
     -r  progress line every REPORT given formulas (default 10000)
     -l  theorems of the axiom to start from as well (shown as [lemma] in derivations)
     -a  keep going after all targets are found (default: stop)                              */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXW 120
#define IMP (-1)
#define NEG (-2)
#define TOP (-3)
#define BOT (-4)
typedef signed char sym;

/* ---------- formula store ---------- */
static sym *pool;          /* symbols of all kept formulas */
static unsigned char *epool;   /* end[i]: index just past the subterm starting at i */
static long poolcap, poollen;
static long *off;          /* formula id -> offset in pool */
static int *len_, *major_, *minor_;   /* origin: major, minor ids; -1 axiom, -2 lemma */
static long nform, formcap;

static void compute_ends(const sym *s, int n, unsigned char *e) {
    /* end of subterm at i, by a backwards stack pass */
    int stack[MAXW + 4], sp = 0;
    for (int i = n - 1; i >= 0; i--) {
        if (s[i] >= 0 || s[i] == TOP || s[i] == BOT) { e[i] = (unsigned char)(i + 1); stack[sp++] = i; }
        else if (s[i] == NEG) { int a = stack[--sp]; e[i] = e[a]; stack[sp++] = i; }
        else { int a = stack[--sp]; int b = stack[--sp]; (void)a; e[i] = e[b]; stack[sp++] = i; }
    }
}

static long store(const sym *s, int n, int maj, int min) {
    if (poollen + n > poolcap) {
        poolcap = (poolcap + n) * 2;
        pool = realloc(pool, poolcap); epool = realloc(epool, poolcap);
        if (!pool || !epool) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    if (nform == formcap) {
        formcap = formcap ? formcap * 2 : 1024;
        off = realloc(off, formcap * sizeof *off); len_ = realloc(len_, formcap * sizeof *len_);
        major_ = realloc(major_, formcap * sizeof *major_); minor_ = realloc(minor_, formcap * sizeof *minor_);
        if (!off || !len_ || !major_ || !minor_) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    memcpy(pool + poollen, s, n);
    compute_ends(s, n, epool + poollen);
    off[nform] = poollen; len_[nform] = n; major_[nform] = maj; minor_[nform] = min;
    poollen += n;
    return nform++;
}

/* ---------- parsing and printing ---------- */
static int parse_rec(const char **p, sym *out, int *n, int *names) {
    char c = **p;
    if (!c) return 0;
    (*p)++;
    if (*n >= MAXW) return 0;
    if (c == 'C') { out[(*n)++] = IMP; return parse_rec(p, out, n, names) && parse_rec(p, out, n, names); }
    if (c == 'N') { out[(*n)++] = NEG; return parse_rec(p, out, n, names); }
    if (c == 'o') { out[(*n)++] = TOP; return 1; }
    if (c == 'f') { out[(*n)++] = BOT; return 1; }
    if (c < 'a' || c > 'z') return 0;
    if (names[(int)c] < 0) { int m = 0; for (int k = 0; k < 256; k++) if (names[k] >= 0) m++; names[(int)c] = m; }
    out[(*n)++] = (sym)names[(int)c];
    return 1;
}
static int parse(const char *text, sym *out) {
    int names[256], n = 0; memset(names, -1, sizeof names);
    const char *p = text;
    if (!parse_rec(&p, out, &n, names) || *p) { fprintf(stderr, "cannot parse %s\n", text); exit(1); }
    return n;
}
static void print_polish(FILE *fp, const sym *s, int n) {
    static const char *letters = "pqrstuvwxyzabcdeghijklm";
    for (int i = 0; i < n; i++) {
        if (s[i] == IMP) fputc('C', fp); else if (s[i] == NEG) fputc('N', fp);
        else if (s[i] == TOP) fputc('o', fp); else if (s[i] == BOT) fputc('f', fp);
        else if (s[i] < 23) fputc(letters[(int)s[i]], fp); else fprintf(fp, "x%d.", s[i]);
    }
}

/* ---------- matching: is f an instance of g? ---------- */
static int instance(const sym *f, const unsigned char *ef, int nf, const sym *g, int ng) {
    int bindpos[MAXW], bindlen[MAXW];
    for (int k = 0; k < ng; k++) bindpos[k] = -1;   /* variables of g are < ng */
    int i = 0, j = 0;
    while (i < ng) {
        if (j >= nf) return 0;
        if (g[i] >= 0) {
            int k = g[i], e = ef[j];
            if (bindpos[k] < 0) { bindpos[k] = j; bindlen[k] = e - j; }
            else if (bindlen[k] != e - j || memcmp(f + bindpos[k], f + j, e - j)) return 0;
            j = e; i++;
        } else {
            if (f[j] != g[i]) return 0;
            i++; j++;
        }
    }
    return j == nf;
}

/* ---------- discrimination trie over preorder symbols, variables as '*' ---------- */
typedef struct { int child[5]; int leaf; } TNode;      /* 0 '*', 1 C, 2 N, 3 o, 4 f */
static TNode *trie; static long ntrie, triecap;
static int *leafnext, *leafid; static long nleaf, leafcap;
static int slot(sym c) { return c >= 0 ? 0 : -c; }
static long newnode(void) {
    if (ntrie == triecap) { triecap = triecap ? triecap * 2 : 4096; trie = realloc(trie, triecap * sizeof *trie);
        if (!trie) { fprintf(stderr, "out of memory\n"); exit(2); } }
    for (int k = 0; k < 5; k++) trie[ntrie].child[k] = -1;
    trie[ntrie].leaf = -1;
    return ntrie++;
}
static void trie_add(long id) {
    const sym *s = pool + off[id]; int n = len_[id];
    long node = 0;
    for (int i = 0; i < n; i++) {
        int c = slot(s[i]);
        if (trie[node].child[c] < 0) { long m = newnode(); trie[node].child[c] = (int)m; }
        node = trie[node].child[c];
    }
    if (nleaf == leafcap) { leafcap = leafcap ? leafcap * 2 : 4096;
        leafnext = realloc(leafnext, leafcap * sizeof *leafnext); leafid = realloc(leafid, leafcap * sizeof *leafid); }
    leafid[nleaf] = (int)id; leafnext[nleaf] = trie[node].leaf; trie[node].leaf = (int)nleaf++;
}
/* is f an instance of some formula in the trie? */
static int subsumed(const sym *f, const unsigned char *ef, int nf) {
    int stn[MAXW * 4 + 8], stj[MAXW * 4 + 8], sp = 0;
    stn[sp] = 0; stj[sp] = 0; sp++;
    while (sp) {
        sp--; int node = stn[sp], j = stj[sp];
        if (j == nf) {
            for (int l = trie[node].leaf; l >= 0; l = leafnext[l]) {
                int g = leafid[l];
                if (instance(f, ef, nf, pool + off[g], len_[g])) return 1;
            }
            continue;
        }
        int c = trie[node].child[0];
        if (c >= 0) { stn[sp] = c; stj[sp] = ef[j]; sp++; }
        if (f[j] < 0) { c = trie[node].child[slot(f[j])]; if (c >= 0) { stn[sp] = c; stj[sp] = j + 1; sp++; } }
    }
    return 0;
}

/* ---------- condensed detachment on flat formulas ---------- */
/* a term is (side, pos): side 0 = major, 1 = minor; variables of each side are separate */
static const sym *S[2]; static const unsigned char *E[2];
static int bside[2][MAXW], bpos[2][MAXW];   /* binding of variable v of side s, or bside = -1 */

static void deref(int *s, int *p) {
    while (S[*s][*p] >= 0) {
        int v = S[*s][*p];
        if (bside[*s][v] < 0) return;
        int ns = bside[*s][v], np = bpos[*s][v];
        *s = ns; *p = np;
    }
}
static int occurs(int vs, int v, int s, int p) {
    deref(&s, &p);
    sym c = S[s][p];
    if (c >= 0) return s == vs && c == v;
    if (c == IMP) { int a = p + 1, b = E[s][p + 1]; return occurs(vs, v, s, a) || occurs(vs, v, s, b); }
    if (c == NEG) return occurs(vs, v, s, p + 1);
    return 0;
}
static int unify(int s1, int p1, int s2, int p2) {
    int st[4 * MAXW * 2 + 8], sp = 0;
    st[sp++] = s1; st[sp++] = p1; st[sp++] = s2; st[sp++] = p2;
    while (sp) {
        int q2 = st[--sp], t2 = st[--sp], q1 = st[--sp], t1 = st[--sp];
        deref(&t1, &q1); deref(&t2, &q2);
        sym c1 = S[t1][q1], c2 = S[t2][q2];
        if (c1 >= 0 && c2 >= 0 && t1 == t2 && c1 == c2) continue;
        if (c1 >= 0) {
            if (occurs(t1, c1, t2, q2)) return 0;
            bside[t1][c1] = t2; bpos[t1][c1] = q2; continue;
        }
        if (c2 >= 0) {
            if (occurs(t2, c2, t1, q1)) return 0;
            bside[t2][c2] = t1; bpos[t2][c2] = q1; continue;
        }
        if (c1 != c2) return 0;
        if (c1 == IMP) {
            if (sp + 8 > (int)(sizeof st / sizeof *st)) return 0;   /* (never for W <= MAXW) */
            st[sp++] = t1; st[sp++] = E[t1][q1 + 1]; st[sp++] = t2; st[sp++] = E[t2][q2 + 1];
            st[sp++] = t1; st[sp++] = q1 + 1; st[sp++] = t2; st[sp++] = q2 + 1;
        } else if (c1 == NEG) {
            st[sp++] = t1; st[sp++] = q1 + 1; st[sp++] = t2; st[sp++] = q2 + 1;
        }
    }
    return 1;
}
static sym out[MAXW + 2]; static int outn, W;
static int vmapside[2][MAXW];   /* new number of an unbound variable, or -1 */
static int nvars;
static int emit(int s, int p) {
    deref(&s, &p);
    sym c = S[s][p];
    if (outn >= W) return 0;
    if (c >= 0) {
        if (vmapside[s][c] < 0) vmapside[s][c] = nvars++;
        out[outn++] = (sym)vmapside[s][c];
        return 1;
    }
    out[outn++] = c;
    if (c == IMP) return emit(s, p + 1) && emit(s, E[s][p + 1]);
    if (c == NEG) return emit(s, p + 1);
    return 1;
}
/* D(major a, minor b) into out[0..outn); 0 if not unifiable or longer than W */
static int dstep(long a, long b) {
    const sym *sa = pool + off[a];
    if (sa[0] != IMP) return 0;
    S[0] = sa; E[0] = epool + off[a]; S[1] = pool + off[b]; E[1] = epool + off[b];
    int na = len_[a], nb = len_[b];
    for (int v = 0; v < na; v++) { bside[0][v] = -1; vmapside[0][v] = -1; }
    for (int v = 0; v < nb; v++) { bside[1][v] = -1; vmapside[1][v] = -1; }
    if (!unify(0, 1, 1, 0)) return 0;
    outn = 0; nvars = 0;
    return emit(0, E[0][1]);
}

/* ---------- queue: one FIFO bucket per size ---------- */
static long *bucket[MAXW + 2]; static long bcap[MAXW + 2], bhead[MAXW + 2], btail[MAXW + 2];
static void push(long id) {
    int k = len_[id];
    if (btail[k] == bcap[k]) { bcap[k] = bcap[k] ? bcap[k] * 2 : 256; bucket[k] = realloc(bucket[k], bcap[k] * sizeof(long)); }
    bucket[k][btail[k]++] = id;
}
static long pop(void) {
    for (int k = 1; k <= W; k++) if (bhead[k] < btail[k]) return bucket[k][bhead[k]++];
    return -1;
}
static long queued(void) { long q = 0; for (int k = 1; k <= W; k++) q += btail[k] - bhead[k]; return q; }

/* ---------- derivations ---------- */
static long *num; static long nline;
static void derivation(long id) {
    if (num[id]) return;
    if (major_[id] >= 0) { derivation(major_[id]); derivation(minor_[id]); }
    num[id] = ++nline;
    printf("%6ld. ", nline);
    print_polish(stdout, pool + off[id], len_[id]);
    if (major_[id] == -1) printf("   [axiom]\n");
    else if (major_[id] == -2) printf("   [lemma]\n");
    else printf("   [D(%ld, %ld)]\n", num[major_[id]], num[minor_[id]]);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: given_clause W AXIOM [TARGET...] [-d FILE] [-r N] [-l L1,L2] [-a]\n"); return 1; }
    W = atoi(argv[1]);
    if (W < 1 || W > MAXW) { fprintf(stderr, "W must be 1..%d\n", MAXW); return 1; }
    const char *dumpfile = NULL, *lemmas = NULL; long report = 10000; int all = 0;
    sym tg[32][MAXW]; int tgn[32]; unsigned char tge[32][MAXW]; const char *tgname[32]; long tgfound[32]; int ntg = 0;
    sym buf[MAXW + 2]; unsigned char ebuf[MAXW + 2];
    poolcap = 1 << 20; pool = malloc(poolcap); epool = malloc(poolcap);
    newnode();
    int n = parse(argv[2], buf);
    long ax = store(buf, n, -1, -1);
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "-d")) dumpfile = argv[++i];
        else if (!strcmp(argv[i], "-r")) report = atol(argv[++i]);
        else if (!strcmp(argv[i], "-l")) lemmas = argv[++i];
        else if (!strcmp(argv[i], "-a")) all = 1;
        else { tgn[ntg] = parse(argv[i], tg[ntg]); compute_ends(tg[ntg], tgn[ntg], tge[ntg]);
               tgname[ntg] = argv[i]; tgfound[ntg] = -1; ntg++; }
    }
    trie_add(ax); push(ax);
    if (lemmas) {
        char *copy = strdup(lemmas);
        for (char *t = strtok(copy, ","); t; t = strtok(NULL, ",")) {
            int m = parse(t, buf); compute_ends(buf, m, ebuf);
            if (m <= W && !subsumed(buf, ebuf, m)) { long id = store(buf, m, -2, -2); trie_add(id); push(id); }
        }
        free(copy);
    }
    long *usable = NULL, nus = 0, uscap = 0, nfound = 0;
    for (int t = 0; t < ntg; t++)
        for (long id = 0; id < nform; id++)
            if (tgfound[t] < 0 && instance(tg[t], tge[t], tgn[t], pool + off[id], len_[id])) { tgfound[t] = id; nfound++; }
    clock_t t0 = clock();
    long tries = 0;
    int stop = 0;
    while (!stop) {
        long g = pop();
        if (g < 0) break;
        if (nus == uscap) { uscap = uscap ? uscap * 2 : 4096; usable = realloc(usable, uscap * sizeof *usable); }
        usable[nus++] = g;
        for (long k = 0; k < nus && !stop; k++) {
            long u = usable[k];
            for (int dir = 0; dir < (u == g ? 1 : 2) && !stop; dir++) {
                long maj = dir == 0 ? g : u, min = dir == 0 ? u : g;
                tries++;
                if (!dstep(maj, min)) continue;
                int m = outn; memcpy(buf, out, m); compute_ends(buf, m, ebuf);
                if (subsumed(buf, ebuf, m)) continue;
                long id = store(buf, m, (int)maj, (int)min);
                trie_add(id); push(id);
                for (int t = 0; t < ntg; t++)
                    if (tgfound[t] < 0 && instance(tg[t], tge[t], tgn[t], buf, m)) {
                        tgfound[t] = id; nfound++;
                        fprintf(stderr, "found %s after %ld given\n", tgname[t], nus);
                    }
                if (ntg && nfound == ntg && !all) stop = 1;
            }
        }
        if (nus % report == 0)
            fprintf(stderr, "  given %ld, kept %ld, queued %ld, %ld detachments, %.0fs\n", nus, nform, queued(), tries,
                    (double)(clock() - t0) / CLOCKS_PER_SEC);
    }
    int saturated = !stop && queued() == 0;
    printf("W=%d: %ld given, %ld kept, saturated=%s, %.0fs; found:", W, nus, nform, saturated ? "yes" : "no",
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    for (int t = 0; t < ntg; t++) if (tgfound[t] >= 0) printf(" %s", tgname[t]);
    printf("\n");
    num = calloc(nform, sizeof *num);
    for (int t = 0; t < ntg; t++) if (tgfound[t] >= 0) {
        printf("%s:\n", tgname[t]); memset(num, 0, nform * sizeof *num); nline = 0; derivation(tgfound[t]);
    }
    if (dumpfile) {
        FILE *fp = fopen(dumpfile, "w");
        for (long k = 0; k < nus; k++) { print_polish(fp, pool + off[usable[k]], len_[usable[k]]); fputc('\n', fp); }
        fclose(fp);
    }
    (void)ax;
    return 0;
}
