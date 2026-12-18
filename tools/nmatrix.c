/* Search small non-deterministic matrices (Avron's Nmatrices) that refute a single axiom.

   An Nmatrix has values 0..n-1, a designated set D, and for each connective a table of NONEMPTY
   SETS of values: a legal valuation v picks v(A -> B) from imp[v(A)][v(B)] (and v(¬A) from
   neg[v(A)], v(⊥) from bot, v(⊤) from top), one value per formula. A formula is valid if every
   legal valuation designates it.

   Valid formulas are closed under substitution (v∘σ is again a legal valuation), and under modus
   ponens when no imp[a][b] with a designated and b undesignated contains a designated value.
   So if the axiom is valid and a target theorem is not, the target does not follow from the
   axiom by substitution and modus ponens (condensed detachment).

   Values are computed as sets bottom-up. This is exact for a formula whose compound subformulas
   are pairwise distinct (each is then chosen independently); with repeated compound subformulas
   the sets are an over-approximation: still sound for "the axiom is valid", so the program
   refuses targets with repeated compound subformulas.

   Usage: nmatrix N AXIOM TARGET... [-n MAXMODELS] [-D DMASK] [-b BOTMASK]   (Polish notation:
   C implication, N negation, f falsum, o verum, other lower-case letters variables)
   Deterministic matrices are the special case where every set is a singleton.            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 4
#define MAXNODE 128
enum { VAR, BOT, TOP, IMP, NEG };

typedef struct { int kind, a, b; } Node;   /* a, b: children, or variable number for VAR */
typedef struct { Node nd[MAXNODE]; int len, nvars, root; char text[256]; } Form;

static int nvals;
static int imp[MAXN][MAXN], neg[MAXN], bot, top, D;

static int parse_rec(Form *f, const char **s, int *names) {
    char c = **s;
    if (!c) { fprintf(stderr, "short formula\n"); exit(1); }
    (*s)++;
    int k = f->len++;
    if (c == 'C') { f->nd[k].kind = IMP; int x = parse_rec(f, s, names); int y = parse_rec(f, s, names);
                    f->nd[k].a = x; f->nd[k].b = y; }
    else if (c == 'N') { f->nd[k].kind = NEG; f->nd[k].a = parse_rec(f, s, names); }
    else if (c == 'f') f->nd[k].kind = BOT;
    else if (c == 'o') f->nd[k].kind = TOP;
    else { if (names[(int)c] < 0) names[(int)c] = f->nvars++; f->nd[k].kind = VAR; f->nd[k].a = names[(int)c]; }
    return k;
}

static void parse(Form *f, const char *s) {
    int names[256]; memset(names, -1, sizeof names);
    f->len = 0; f->nvars = 0; strncpy(f->text, s, 255);
    const char *p = s; f->root = parse_rec(f, &p, names);
    if (*p) { fprintf(stderr, "trailing symbols in %s\n", s); exit(1); }
}

/* structural equality of subtrees, for the repeated-subformula check */
static int same(const Form *f, int x, int y) {
    const Node *a = &f->nd[x], *b = &f->nd[y];
    if (a->kind != b->kind) return 0;
    if (a->kind == VAR) return a->a == b->a;
    if (a->kind == IMP) return same(f, a->a, b->a) && same(f, a->b, b->b);
    if (a->kind == NEG) return same(f, a->a, b->a);
    return 1;
}
static int repeated(const Form *f) {
    for (int i = 0; i < f->len; i++) for (int j = i + 1; j < f->len; j++)
        if ((f->nd[i].kind == IMP || f->nd[i].kind == NEG) && same(f, i, j)) return 1;
    return 0;
}

static int setmap2(int ma, int mb) {     /* union of imp[a][b] over a in ma, b in mb */
    int r = 0;
    for (int a = 0; a < nvals; a++) if (ma >> a & 1)
        for (int b = 0; b < nvals; b++) if (mb >> b & 1) r |= imp[a][b];
    return r;
}
static int eval(const Form *f, int k, const int *val) {
    const Node *n = &f->nd[k];
    switch (n->kind) {
    case VAR: return 1 << val[n->a];
    case BOT: return bot;
    case TOP: return top;
    case NEG: { int m = eval(f, n->a, val), r = 0;
                for (int a = 0; a < nvals; a++) if (m >> a & 1) r |= neg[a]; return r; }
    default: return setmap2(eval(f, n->a, val), eval(f, n->b, val));
    }
}
/* 1 if every legal valuation designates f (exactly so without repeated compound subformulas) */
static int valid(const Form *f) {
    int val[16] = {0};
    for (;;) {
        if (eval(f, f->root, val) & ~D) return 0;
        int i = 0;
        while (i < f->nvars && ++val[i] == nvals) val[i++] = 0;
        if (i == f->nvars) return 1;
    }
}

static Form ax, tg[32];
static int ntg, uses_bot, uses_top, uses_neg, found, maxmodels = 5;
static long long tried;

static void report(void) {
    printf("MODEL: n=%d D=", nvals);
    for (int a = 0; a < nvals; a++) if (D >> a & 1) printf("%d", a);
    if (uses_bot) printf(" f={%s%s%s%s}", bot&1?"0":"", bot&2?"1":"", bot&4?"2":"", bot&8?"3":"");
    if (uses_top) printf(" o={%s%s%s%s}", top&1?"0":"", top&2?"1":"", top&4?"2":"", top&8?"3":"");
    printf("\n  imp:");
    for (int a = 0; a < nvals; a++) { printf(" ["); for (int b = 0; b < nvals; b++) {
        printf("{"); for (int c = 0; c < nvals; c++) if (imp[a][b] >> c & 1) printf("%d", c); printf("}"); } printf("]"); }
    if (uses_neg) { printf("\n  neg:"); for (int a = 0; a < nvals; a++) { printf(" {");
        for (int c = 0; c < nvals; c++) if (neg[a] >> c & 1) printf("%d", c); printf("}"); } }
    printf("\n  refuted:");
    for (int t = 0; t < ntg; t++) if (!valid(&tg[t])) printf(" %s", tg[t].text);
    printf("\n"); fflush(stdout);
}

static int cell_ok(int a, int b, int m) {  /* modus ponens: a in D, b not in D => m disjoint from D */
    return !((D >> a & 1) && !(D >> b & 1) && (m & D));
}

static void cells(int c) {
    if (found >= maxmodels) return;
    if (c == nvals * nvals) {
        tried++;
        int any = 0;
        for (int t = 0; t < ntg && !any; t++) if (!valid(&tg[t])) any = 1;
        if (any && valid(&ax)) { found++; report(); }
        return;
    }
    int a = c / nvals, b = c % nvals, full = (1 << nvals) - 1;
    for (int m = 1; m <= full; m++) if (cell_ok(a, b, m)) { imp[a][b] = m; cells(c + 1); }
}

static void negs(int a) {
    if (!uses_neg || a == nvals) { cells(0); return; }
    for (int m = 1; m < (1 << nvals); m++) { neg[a] = m; negs(a + 1); }
}

int main(int argc, char **argv) {
    int onlyD = 0, onlyBot = 0, i = 1;
    if (argc < 4) { fprintf(stderr, "usage: nmatrix N AXIOM TARGET... [-n MAX] [-D MASK] [-b MASK]\n"); return 1; }
    nvals = atoi(argv[i++]);
    parse(&ax, argv[i++]);
    for (; i < argc; i++) {
        if (!strcmp(argv[i], "-n")) maxmodels = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-D")) onlyD = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-b")) onlyBot = atoi(argv[++i]);
        else { parse(&tg[ntg], argv[i]);
               if (repeated(&tg[ntg])) { fprintf(stderr, "skip target %s (repeated subformula)\n", argv[i]); continue; }
               ntg++; }
    }
    const char *all = argv[2];
    uses_bot = strchr(all, 'f') != NULL; uses_top = strchr(all, 'o') != NULL; uses_neg = strchr(all, 'N') != NULL;
    for (int t = 0; t < ntg; t++) { if (strchr(tg[t].text, 'f')) uses_bot = 1; if (strchr(tg[t].text, 'o')) uses_top = 1;
                                    if (strchr(tg[t].text, 'N')) uses_neg = 1; }
    int full = (1 << nvals) - 1;
    for (D = 1; D < full; D++) {
        if (onlyD && D != onlyD) continue;
        for (int bm = 1; bm <= (uses_bot ? full : 1); bm++) {
            if (onlyBot && bm != onlyBot) continue;
            bot = bm;
            for (int tm = 1; tm <= (uses_top ? full : 1); tm++) { top = tm; negs(0); }
        }
    }
    printf("done: %lld tables tried, %d models\n", tried, found);
    return 0;
}
