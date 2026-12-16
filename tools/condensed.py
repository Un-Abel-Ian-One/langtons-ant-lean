#!/usr/bin/env python3
"""Condensed detachment: shortest proofs over ALL axiom instances, not just a menu.

Every proof tree of the Hilbert system (K, S, CP and modus ponens) has a *shape*: which schema at
each leaf, and how the leaves are combined. Meredith's observation: among all the formulas a shape
proves (one for each choice of formulas substituted into its axioms) there is a **most general**
one, of which all the others are instances. It is computed bottom-up by unification: a leaf proves
its schema; a modus ponens step with major premise `a` (proving `p → q`) and minor premise `b`
(proving `p`) unifies `a` with `b → X`, after renaming `b` apart from `a`, and proves `X` under
the most general unifier ("condensed detachment", D(a, b)).

This tool saturates: `level[n]` holds most general theorems of proofs of size n (nodes of the
proof tree: 1 per axiom, 1 per modus ponens), leaving out any formula that is an instance of one
already kept at size n or smaller (forward subsumption). Every formula with a proof of size n is
then an instance of a kept formula of size at most n, so a target that is an instance of no kept
formula of size < N has no proof of size < N, whatever formulas are substituted into the axioms.

Formulas: ('v', n), ('n', f), ('i', f, g).

Usage: python3 tools/condensed.py MAXSIZE [target ...]   (targets: id dn_elim dn_intro ...)
"""
import sys
import time

V = lambda n: ('v', n)
N = lambda f: ('n', f)
I = lambda f, g: ('i', f, g)
A, B, C = V(0), V(1), V(2)

AXIOMS = [I(A, I(B, A)),                                   # K
          I(I(A, I(B, C)), I(I(A, B), I(A, C))),           # S
          I(I(N(B), N(A)), I(A, B))]                        # CP

TARGETS = {
    'id': I(A, A),
    'dn_elim': I(N(N(A)), A),
    'dn_intro': I(A, N(N(A))),
    'neg_imp_any': I(N(A), I(A, B)),
    'syllogism': I(I(A, B), I(I(B, C), I(A, C))),
    'contrapose': I(I(A, B), I(N(B), N(A))),
    'imp_neg_imp': I(A, I(N(B), N(I(A, B)))),
    'imp_cases': I(I(A, B), I(I(N(A), B), B)),
    'peirce': I(I(I(A, B), A), A),
    'clavius': I(I(N(A), A), A),
    'peirce_chain': I(I(I(A, B), C), I(I(C, A), A)),
}


def show(f):
    if f[0] == 'v':
        return 'ABCDEFGHJKLMPQRSTUW'[f[1]] if f[1] < 19 else f'x{f[1]}'
    if f[0] == 'n':
        inner = show(f[1])
        return '¬' + (f'({inner})' if f[1][0] == 'i' else inner)
    l = show(f[1])
    if f[1][0] == 'i':
        l = '(' + l + ')'
    return l + ' → ' + show(f[2])


def maxvar(f):
    if f[0] == 'v':
        return f[1]
    return max(maxvar(g) for g in f[1:]) if len(f) > 1 else -1


def shift(f, k):
    if f[0] == 'v':
        return ('v', f[1] + k)
    return (f[0],) + tuple(shift(g, k) for g in f[1:])


def walk(f, s):
    while f[0] == 'v' and f[1] in s:
        f = s[f[1]]
    return f


def occurs(n, f, s):
    f = walk(f, s)
    if f[0] == 'v':
        return f[1] == n
    return any(occurs(n, g, s) for g in f[1:])


def unify(x, y, s):
    """Extend the triangular substitution s to unify x and y, or None."""
    stack = [(x, y)]
    while stack:
        x, y = stack.pop()
        x, y = walk(x, s), walk(y, s)
        if x == y:
            continue
        if x[0] == 'v':
            if occurs(x[1], y, s):
                return None
            s[x[1]] = y
        elif y[0] == 'v':
            if occurs(y[1], x, s):
                return None
            s[y[1]] = x
        elif x[0] != y[0]:
            return None
        else:
            stack.extend(zip(x[1:], y[1:]))
    return s


def resolve(f, s):
    f = walk(f, s)
    if f[0] == 'v':
        return f
    return (f[0],) + tuple(resolve(g, s) for g in f[1:])


def normalize(f):
    """Rename variables 0, 1, 2, ... in order of first appearance."""
    m = {}

    def go(f):
        if f[0] == 'v':
            if f[1] not in m:
                m[f[1]] = len(m)
            return ('v', m[f[1]])
        return (f[0],) + tuple(go(g) for g in f[1:])
    return go(f)


def dstep(a, b):
    """Condensed detachment: major a (p → q), minor b (p). The most general conclusion, or None."""
    if a[0] == 'v':
        return None      # a bare variable never occurs as a theorem here
    k = maxvar(a) + 1
    b2 = shift(b, k)                                   # rename b apart from a
    x = ('v', max(k, maxvar(b2) + 1))                  # a fresh variable for the conclusion
    s = unify(a, ('i', b2, x), {})
    if s is None:
        return None
    return normalize(resolve(x, s))


def match(pat, f, m):
    """Extend m so that pat under m is f (one-sided), or None."""
    if pat[0] == 'v':
        if pat[1] in m:
            return m if m[pat[1]] == f else None
        m[pat[1]] = f
        return m
    if pat[0] != f[0]:
        return None
    for p, g in zip(pat[1:], f[1:]):
        if match(p, g, m) is None:
            return None
    return m


def is_instance(f, pat):
    return match(pat, f, {}) is not None


def size(f):
    return 1 if f[0] == 'v' else 1 + sum(size(g) for g in f[1:])


def key(f):
    """Index key: the top two levels of connectives (variables wildcarded)."""
    if f[0] == 'v':
        return 'v'
    return f[0] + ''.join('v' if g[0] == 'v' else g[0] for g in f[1:])


def preorder(f):
    """Symbols in preorder, a variable as '*'."""
    out = []

    def go(f):
        if f[0] == 'v':
            out.append('*')
        else:
            out.append(f[0])
            for g in f[1:]:
                go(g)
    go(f)
    return out


ARITY = {'n': 1, 'i': 2}


class DTree:
    """Discrimination tree: finds the stored formulas that may generalise a given formula."""

    def __init__(self):
        self.root = {}

    def add(self, f):
        node = self.root
        for sym in preorder(f):
            node = node.setdefault(sym, {})
        node.setdefault(None, []).append(f)

    def generalisations(self, f):
        """Stored g that match f's skeleton (variables of g as wildcards); then check by match."""
        # f as a list of subterms in preorder, with the index where each subterm ends
        syms, ends = [], []

        def go(f):
            k = len(syms)
            syms.append(f[0] if f[0] != 'v' else 'v')
            ends.append(None)
            if f[0] != 'v':
                for g in f[1:]:
                    go(g)
            ends[k] = len(syms)
        go(f)
        out = []
        stack = [(self.root, 0)]
        while stack:
            node, i = stack.pop()
            if i == len(syms):
                out.extend(node.get(None, []))
                continue
            if '*' in node:
                stack.append((node['*'], ends[i]))
            if syms[i] != 'v' and syms[i] in node:
                stack.append((node[syms[i]], i + 1))
        return out

    def subsumes(self, f):
        return any(is_instance(f, g) for g in self.generalisations(f))


origin = {}   # kept formula -> ('ax', k) or ('mp', minor, major)
last_tree = None


def saturate(maxsize, targets, max_formula=None, verbose=True):
    level = {1: [normalize(a) for a in AXIOMS]}
    origin.clear()
    for k, a in enumerate(level[1]):
        origin[a] = ('ax', k)
    earlier = DTree()                 # kept formulas of the sizes before the current one
    for a in level[1]:
        earlier.add(a)
    found = {name: 1 for name, t in targets.items() if any(is_instance(t, a) for a in level[1])}
    for n in range(3, maxsize + 1, 2):
        t0 = time.time()
        new, tried, cur = [], 0, DTree()
        for n1 in range(1, n - 1, 2):
            n2 = n - 1 - n1
            for a in level.get(n1, []):
                for b in level.get(n2, []):
                    tried += 1
                    r = dstep(a, b)
                    if r is None or (max_formula and size(r) > max_formula):
                        continue
                    if earlier.subsumes(r) or cur.subsumes(r):
                        continue
                    new.append(r)
                    cur.add(r)
                    origin.setdefault(r, ('mp', b, a))      # minor, major
        # same size: drop a formula that is a proper instance of another one kept at this size
        new = [g for g in new if not any(h != g and is_instance(g, h)
                                         for h in cur.generalisations(g))]
        level[n] = new
        for g in new:
            earlier.add(g)
        for name, t in targets.items():
            if name not in found and any(is_instance(t, a) for a in new):
                found[name] = n
        if verbose:
            print(f'size {n:3}: {len(new):7} new most general theorems '
                  f'({tried:,} detachments, {time.time() - t0:.1f}s); '
                  f'found so far: {found}', flush=True)
    global last_tree
    last_tree = earlier          # the index of every kept formula, reused by lean_cert
    return level, found


# ---------------------------------------------------------------- proof terms (upper bounds)

def proof_term(f):
    """A concrete proof tree of `f` from the most general theorems' origins: one global
    unification over the shape, with the target's variables held fixed."""
    g = next(g for g in origin if is_instance(f, g) and size_of_shape(g) == shortest[f])
    counter = [0]
    eqs = []

    def build(h):                      # returns (tree, formula proved, with fresh variables)
        o = origin[h]
        if o[0] == 'ax':
            k = o[1]
            base = counter[0]
            counter[0] += 3
            copy = shift(AXIOMS[k], base)
            return ('ax', k, [('v', base), ('v', base + 1), ('v', base + 2)]), copy
        tmin, pmin = build(o[1])
        tmaj, pmaj = build(o[2])
        x = ('v', counter[0])
        counter[0] += 1
        eqs.append((pmaj, ('i', pmin, x)))
        return ('mp', tmin, tmaj), x
    tree, concl = build(g)
    # the target's variables become constants: rename them far away and never bind them
    rigid = shift(f, 10 ** 6)
    s = {}
    for x, y in eqs + [(concl, rigid)]:
        if unify(x, y, s) is None:
            raise ValueError('proof term does not unify')
    if any(k >= 10 ** 6 for k in s):
        raise ValueError('a target variable got bound')

    def concrete(t):
        t = resolve(t, s)
        if t[0] == 'v':
            return ('v', t[1] - 10 ** 6) if t[1] >= 10 ** 6 else ('v', 0)
        return (t[0],) + tuple(concrete(u) for u in t[1:])

    def emit(t):
        if t[0] == 'ax':
            return ('ax', t[1], [concrete(v) for v in t[2]])
        return ('mp', emit(t[1]), emit(t[2]))
    return emit(tree)


shortest = {}
shape_size = {}


def size_of_shape(g):
    return shape_size[g]


def term_size(t):
    return 1 if t[0] == 'ax' else term_size(t[1]) + term_size(t[2]) + 1


def term_concl(t):
    if t[0] == 'ax':
        a, b, c = t[2]
        return subst3(AXIOMS[t[1]], a, b, c)
    p, q = term_concl(t[1]), term_concl(t[2])
    assert q[0] == 'i' and q[1] == p, 'proof term does not fit'
    return q[2]


def subst3(f, a, b, c):
    if f[0] == 'v':
        return (a, b, c)[f[1]]
    return (f[0],) + tuple(subst3(g, a, b, c) for g in f[1:])


# ---------------------------------------------------------------- Lean output

def wrap_long(text, width=100):
    """Rewrap paragraphs of a comment that have a line longer than `width`."""
    import textwrap
    out = []
    for para in text.split('\n\n'):
        lines = para.split('\n')
        if any(len(line) > width for line in lines) and not para.lstrip().startswith(('/-', '#', '*')):
            para = textwrap.fill(' '.join(lines), width, break_long_words=False,
                                 break_on_hyphens=False)
        elif any(len(line) > width for line in lines) and para.lstrip().startswith('*'):
            items = para.split('\n* ')
            para = '\n'.join(textwrap.fill(('' if k == 0 else '* ') + it, width,
                                            subsequent_indent='  ', break_long_words=False,
                                            break_on_hyphens=False)
                             for k, it in enumerate(items))
        out.append(para)
    return '\n\n'.join(out)


def lean(f):
    if f[0] == 'v':
        return ('fA', 'fB', 'fC')[f[1]] if f[1] < 3 else f'(.var {f[1]})'
    if f[0] == 'n':
        return f'(∼{lean(f[1])})'
    return f'({lean(f[1])} ⇒ {lean(f[2])})'


def lean_term(t, ind=4):
    if t[0] == 'ax':
        a, b, c = (lean(x) for x in t[2])
        return f'.ax {t[1]} {a} {b} {c}'
    pad = ' ' * ind
    return f'.mp\n{pad}({lean_term(t[1], ind + 2)})\n{pad}({lean_term(t[2], ind + 2)})'


def encode(f):
    """Preorder tokens, 6 bits each, lowest first (Lean: `decodeF`)."""
    toks = []

    def go(f):
        if f[0] == 'v':
            assert f[1] < 60, 'too many variables for the coding'
            toks.append(4 + f[1])
        elif f[0] == 'n':
            toks.append(0); go(f[1])
        else:
            toks.append({'i': 1, 'a': 2, 'o': 3}[f[0]]); go(f[1]); go(f[2])
    go(f)
    return sum(t << (6 * i) for i, t in enumerate(toks))


def tree_term(nums, ind=2):
    """A `PackTree` with the numbers at its leaves, and its depth (as `pack_tree`)."""
    depth = 0
    while (1 << depth) < max(1, len(nums)):
        depth += 1

    def term(lo, d, ind):
        if lo >= len(nums):
            return '.leaf 0'
        if d == 0:
            return f'.leaf {hex(nums[lo])}'
        return (f'.node ({term(lo, d - 1, ind + 1)})\n{"  " * ind}'
                f'({term(lo + (1 << (d - 1)), d - 1, ind + 1)})')
    return term(0, depth, ind), depth


def table_defs(name, nums, doc, split=0):
    """Lean text defining the `PackTree` `name` with the numbers at its leaves, and its depth.
    With `split = 2 ^ c`, every subtree of `split` leaves is a separate definition (`name_k`)
    under a small top tree, and all of them are `noncomputable` (only the kernel reads them): one
    definition with hundreds of thousands of nodes exhausts the elaborator and code generator."""
    head = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
            "-- a large literal table: elaborating it takes long but always ends\n")
    if not split:
        tree, depth = tree_term(nums)
        return f"{head}/-- {doc} -/\ndef {name} : PackTree :=\n  {tree}\n\n", depth
    c = split.bit_length() - 1
    assert split == 1 << c, 'split must be a power of two'
    depth = 0
    while (1 << depth) < max(1, len(nums)):
        depth += 1
    c = min(c, depth)
    parts = [nums[lo:lo + (1 << c)] for lo in range(0, len(nums), 1 << c)]
    text = []
    for k, part in enumerate(parts):
        tree, _ = tree_term(part + [0] * 0)
        # pad to depth c: `tree_term` pads to the next power of two of the part's length
        td = 0
        while (1 << td) < max(1, len(part)):
            td += 1
        for _ in range(c - td):
            tree = f'.node ({tree})\n  (.leaf 0)'
        text.append(f"{head}/-- Part {k} of `{name}`. -/\nnoncomputable def {name}_{k} : PackTree :="
                    f"\n  {tree}\n\n")

    def top(k, d, ind):
        if k >= len(parts):
            return '.leaf 0'
        if d == 0:
            return f'{name}_{k}'
        return (f'.node ({top(k, d - 1, ind + 1)})\n{"  " * ind}'
                f'({top(k + (1 << (d - 1)), d - 1, ind + 1)})')
    text.append(f"set_option maxRecDepth 100000 in\n/-- {doc} -/\nnoncomputable def {name} : "
                f"PackTree :=\n  {top(0, depth - c, 2)}\n\n")
    return ''.join(text), depth


def pack_numbers(values, bits):
    nums = []
    for start in range(0, len(values), 500):
        x = 0
        for i, v in enumerate(values[start:start + 500]):
            x |= v << (bits * i)
        nums.append(x)
    return nums


THEOREM_NAMES = {'id': 'id', 'neg_imp_any': 'negImpAny', 'syllogism': 'syllogism',
                 'dn_elim': 'dnElim', 'dn_intro': 'dnIntro', 'clavius': 'clavius',
                 'contrapose': 'contrapose', 'imp_neg_imp': 'impNegImp',
                 'imp_cases': 'impCases', 'peirce': 'peirce', 'peirce_chain': 'peirceChain'}


def lean_cert(top, names, Nm, module, job_pairs=150, folder=False, jobs_per_file=12,
              extra=True, per_leaf=1, split=0):
    """A closure certificate up to level `top` (proof size 2 top + 1), with lower bounds for the
    targets and proof terms for those found by size 2 top + 3."""
    global last_tree
    targets = {n: TARGETS[n] for n in names}
    reach = 2 * top + 3 if extra else 2 * top + 1     # proof terms only for targets found by then
    level, found = saturate(reach, targets, verbose=False)
    for n, fs in level.items():
        for g in fs:
            shape_size[g] = n
    for n, t in targets.items():
        if n in found:
            shortest[t] = found[n]
    K, st = [], [0]
    for l in range(top + 1):
        K += level.get(2 * l + 1, [])
        st.append(len(K))
    index = {g: i for i, g in enumerate(K)}
    dt = last_tree                  # saturate's index (it may also hold formulas beyond K)
    hints, jobs, blocks = [], [], []
    P = job_pairs
    for i in range(top + 1):
        for j in range(top - i):
            lvl = i + j + 1
            na, nb = st[i + 1] - st[i], st[j + 1] - st[j]
            rects = []
            if na and nb:
                if nb <= P:
                    c = max(1, P // nb)
                    rects = [(ga, min(c, st[i + 1] - ga), st[j], nb)
                             for ga in range(st[i], st[i + 1], c)]
                else:
                    rects = [(ga, 1, gb, min(P, st[j + 1] - gb))
                             for ga in range(st[i], st[i + 1]) for gb in range(st[j], st[j + 1], P)]
            ids = []
            for ga0, c, gb0, d in rects:
                p0 = len(hints)
                for ga in range(ga0, ga0 + c):
                    a = K[ga]
                    for gb in range(gb0, gb0 + d):
                        r = dstep(a, K[gb])
                        if r is None:
                            hints.append(0)
                            continue
                        if index.get(r, len(K)) < st[lvl + 1]:
                            hints.append(index[r])        # r itself was kept
                            continue
                        hs = [index[g] for g in dt.generalisations(r)
                              if index.get(g, len(K)) < st[lvl + 1] and is_instance(r, g)]
                        assert hs, f'no cover for a detachment at level {lvl}'
                        hints.append(min(hs))
                ids.append(len(jobs))
                jobs.append((i, j, gb0, d, ga0, c, p0))
            blocks.append((i, j, [(jobs[k], k) for k in ids]))
    # the saturation's structures are no longer needed: free them before writing the text
    last_tree = None
    dt = None
    keep = {t: proof_term(t) for n, t in targets.items() if n in found and found[n] <= reach}
    origin.clear()
    shape_size.clear()
    level = None
    import gc
    gc.collect()
    bits = max(1, (len(K) - 1).bit_length())
    codes = [encode(g) for g in K]
    nc = 'noncomputable ' if split else ''
    odefs, odoc = '', ''
    if per_leaf == 1:
        knums = codes
        kget = f"fm ({Nm}K.get {{kd}} g)"
        kdoc = "one per leaf"
    else:
        # variable length: the codes of `per_leaf` formulas concatenated (formulas are
        # self-delimiting, and `fm` ignores what follows), with a table of where each starts
        knums, offs = [], []
        for start in range(0, len(codes), per_leaf):
            x, pos = 0, 0
            for c in codes[start:start + per_leaf]:
                offs.append(pos)
                x |= c << (6 * pos)
                pos += -(-c.bit_length() // 6)
            knums.append(x)
        obits = max(1, max(offs).bit_length())
        odefs, od = table_defs(f'{Nm}O', pack_numbers(offs, obits),
                               f"Where each formula starts in its leaf of `{Nm}K`, in 6-bit "
                               f"tokens, {obits} bits each, 500 per number.", split)
        kget = (f"fm ({Nm}K.get {{kd}} (g / {per_leaf}) >>> (6 * {Nm}Off g))")
        kdoc = f"{per_leaf} per leaf, codes concatenated"
        odoc = (f"/-- Where formula `g` starts in its leaf. -/\n{nc}def {Nm}Off (g : ℕ) : ℕ := "
                f"tslot {Nm}O {od} {obits} g\n\n")
    kdefs, kd = table_defs(f'{Nm}K', knums,
                           f"The most general theorems, {kdoc}, sorted by proof size.", split)
    kget = kget.format(kd=kd)
    hdefs, hd = table_defs(f'{Nm}H', pack_numbers(hints, bits),
                           f"The hints, {bits} bits each, 500 per number.", split)
    doc = [f"""/-!
# Shortest proofs over all axiom instances, by condensed detachment

Generated by `tools/condensed.py`. A closure certificate (`Lpl/Condensed.lean`) up to proof
size {2 * top + 1}: {len(K):,} most general theorems, and {len(hints):,} pairs of them checked by
detachment.

"""]
    for n in names:
        t = targets[n]
        if n in found and found[n] <= reach:
            doc.append(f"* **`{THEOREM_NAMES[n]}_shortest`**: `{show(t)}` has a proof tree of size "
                       f"{found[n]}, with any formulas substituted into the axioms, and none "
                       f"smaller.\n")
        else:
            doc.append(f"* **`{THEOREM_NAMES[n]}_ge`**: every proof tree of `{show(t)}` has size at "
                       f"least {2 * top + 3}.\n")
    doc.append("\nStandard axioms only.\n-/\n")
    doc = wrap_long(''.join(doc))
    pre = """set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

"""
    data = kdefs + hdefs + odefs + odoc + f"""/-- Where each level (proof size `2 l + 1`) starts. -/
def {Nm}St : List ℕ := {st}

/-- The certificate. -/
{nc}def {Nm}C : CDCert where
  K g := {kget}
  st l := {Nm}St.getD l {len(K)}
  hint _ _ := 0
  fuel := 100000

/-- The hint at position `p`. -/
{nc}def {Nm}Hint (p : ℕ) : ℕ := tslot {Nm}H {hd} {bits} p

"""
    job_thms = [f"theorem {Nm}J{jn} : {Nm}C.jobOK {Nm}Hint {i} {j} {gb} {d} {ga} {c} {pp} = true := by "
                f"decide +kernel\n" for jn, (i, j, gb, d, ga, c, pp) in enumerate(jobs)]
    # lower bounds: "none of the kept formulas below st[L + 1] generalises the target", in chunks
    Q = 400
    bound_info = {}
    terms = ''
    for n in names:
        t = targets[n]
        tn = THEOREM_NAMES[n]
        L = (found[n] - 3) // 2 if n in found and found[n] <= reach else top
        chunks = []
        for lo in range(0, st[L + 1], Q):
            cnt = min(Q, st[L + 1] - lo)
            nm = f'{Nm}N_{tn}_{len(chunks)}'
            job_thms.append(f"theorem {nm} : {Nm}C.noneIn {lean(t)} {lo} {cnt} = true := "
                            f"by decide +kernel\n")
            chunks.append((lo, cnt, nm))
        bound_info[n] = (L, chunks)
        if n in found and found[n] <= reach:
            pt = keep[t]
            assert term_concl(pt) == t and term_size(pt) == found[n]
            terms += (f"/-- A proof term of `{show(t)}` of size {found[n]}. -/\n"
                      f"def {tn}Term : DTerm :=\n  {lean_term(pt)}\n\n")
            job_thms.append(f"theorem {tn}Term_concl : {tn}Term.concl = some {lean(t)} := "
                            f"by decide +kernel\n")
    data += terms
    out = []
    w = out.append
    def split(items, var, lo_of, leaf):
        """Balanced case split on `var` over items sorted by `lo_of`; Lean tactic lines."""
        if len(items) == 1:
            return leaf(items[0])
        h = len(items) // 2
        x = lo_of(items[h])
        out = [f'by_cases h{var}{x} : {var} < {x}']
        for side in (items[:h], items[h:]):
            sub = split(side, var, lo_of, leaf)
            out += ['· ' + sub[0]] + ['  ' + t for t in sub[1:]]
        return out

    for i, j, rj in blocks:
        w(f"theorem {Nm}B{i}_{j} : {Nm}C.BlockOK {i} {j} := by\n")
        w(f"  intro ga h1 h2 gb h3 h4\n")
        w(f"  have e1 : {Nm}C.st {i} = {st[i]} := rfl\n")
        w(f"  have e2 : {Nm}C.st ({i} + 1) = {st[i + 1]} := rfl\n")
        w(f"  have e3 : {Nm}C.st {j} = {st[j]} := rfl\n")
        w(f"  have e4 : {Nm}C.st ({j} + 1) = {st[j + 1]} := rfl\n")
        if not rj:
            w(f"  omega\n\n")
            continue
        rows = {}
        for job, k in rj:
            rows.setdefault(job[4], []).append((job, k))
        rowlist = [rows[g] for g in sorted(rows)]

        def leaf(item):
            (i_, j_, gb, d, ga, c, pp), k = item
            return [f"exact {Nm}C.jobOK_spec {Nm}Hint {i_} {j_} {gb} {d} {c} {ga} {pp} {Nm}J{k} ga "
                    f"(by omega) (by omega) gb (by omega) (by omega)"]

        def row_leaf(row):
            return split(row, 'gb', lambda it: it[0][2], leaf)
        lines = split(rowlist, 'ga', lambda row: row[0][0][4], row_leaf)
        w(''.join(f'  {t}\n' for t in lines))
        w('\n')
    haves = ''.join(f"  have := {Nm}B{i}_{j}\n" for i, j, _ in blocks)
    w(f"""theorem {Nm}Pairs : ∀ i j, i + j + 1 ≤ {top} → {Nm}C.BlockOK i j := by
{haves}  intro i j h
  have hi : i ≤ {max(top - 1, 0)} := by omega
  have hj : j ≤ {max(top - 1, 0)} := by omega
  interval_cases i <;> interval_cases j <;> first | omega | assumption

/-- **The certificate holds** up to proof size {2 * top + 1}. -/
theorem {Nm}Valid : {Nm}C.Valid {top} where
  st_zero := rfl
  st_mono := by intro l hl; interval_cases l <;> decide
  axioms k := ⟨k.val, by fin_cases k <;> decide, by fin_cases k <;> decide +kernel⟩
  pairs i j h ga h1 h2 gb h3 h4 := {Nm}Pairs i j h ga h1 h2 gb h3 h4

""")
    for n in names:
        t = targets[n]
        tn = THEOREM_NAMES[n]
        L, chunks = bound_info[n]

        def nleaf(ch):
            lo, cnt, nm = ch
            return [f"exact CDCert.noneIn_spec {nm} g (by omega) (by omega)"]
        lines = split(chunks, 'g', lambda ch: ch[0], nleaf)
        body = ''.join(f'    {x}\n' for x in lines)
        w(f"""/-- Every proof tree of `{show(t)}` has size at least {2 * L + 3}. -/
theorem {tn}_ge (n : ℕ) (h : PTree {lean(t)} n) : {2 * L + 3} ≤ n := by
  have hf : ∀ g < {st[L + 1]}, isInst {lean(t)} ({Nm}C.K g) = false := by
    intro g hg
{body}  have e : {Nm}C.st ({L} + 1) = {st[L + 1]} := rfl
  have := {Nm}Valid.lower_bound (l := {L}) (by decide) (fun g hg => hf g (by omega)) h
  omega

""")
        if n in found and found[n] <= reach:
            w(f"""/-- **`{show(t)}` has a proof tree of size {found[n]}, and none smaller**, whatever formulas
are substituted into the axioms. -/
theorem {tn}_shortest : PTree {lean(t)} {found[n]} ∧ ∀ n, PTree {lean(t)} n → {found[n]} ≤ n :=
  ⟨DTerm.ptree {tn}Term {tn}Term_concl, {tn}_ge⟩

""")
    w('end Ant\n')
    stats = (len(K), len(hints), len(jobs))
    if not folder:
        return [('', 'import Lpl.Condensed\n\n' + doc + '\n' + pre + data + ''.join(job_thms) +
                 '\n' + ''.join(out))], stats
    files = [('Data', f'import Lpl.Condensed\n\n/-! Data of the certificate `{module}` '
              f'(generated). -/\n\n' + pre + data + 'end Ant\n')]
    for f0 in range(0, len(job_thms), jobs_per_file):
        files.append((f'Jobs{f0 // jobs_per_file:03d}',
                      f'import {module}.Data\n\n/-! Pair checks of the certificate `{module}` '
                      f'(generated). -/\n\n' + pre + ''.join(job_thms[f0:f0 + jobs_per_file]) +
                      '\nend Ant\n'))
    imports = '\n'.join(f'import {module}.{suf}' for suf, _ in files)
    files.append(('', imports + '\n\n' + doc + '\n' + pre + ''.join(out)))
    return files, stats


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == '--lean':
        # --lean TOP NAME MODULE target ...
        top, Nm, module = int(sys.argv[2]), sys.argv[3], sys.argv[4]
        folder = '--folder' in sys.argv
        opts = dict(a[2:].split('=') for a in sys.argv[5:] if a.startswith('--') and '=' in a)
        names = [a for a in sys.argv[5:] if not a.startswith('--')]
        files, (nk, npairs, njobs) = lean_cert(
            top, names, Nm, module, folder=folder,
            job_pairs=int(opts.get('job-pairs', 150)),
            jobs_per_file=int(opts.get('jobs-per-file', 12)),
            extra='--no-extra' not in sys.argv,
            per_leaf=int(opts.get('per-leaf', 1)),
            split=int(opts.get('split', 0)))
        import os
        root = module.replace('.', '/')
        if folder:
            os.makedirs(root, exist_ok=True)
        for suf, content in files:
            path = f'{root}/{suf}.lean' if suf else f'{root}.lean'
            open(path, 'w', encoding='utf-8').write(content)
        print(f'{root}: {nk} formulas, {npairs} pairs, {njobs} jobs, {len(files)} files')
        sys.exit(0)
    maxsize = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    names = sys.argv[2:] or list(TARGETS)
    saturate(maxsize, {n: TARGETS[n] for n in names})
