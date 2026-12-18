#!/usr/bin/env python3
"""Find a non-deterministic matrix (Nmatrix) refuting a single axiom, with a SAT solver.

See tools/nmatrix.c for the semantics: values 0..n-1, designated values 0..d-1 (any designated
set is one of these up to renaming), imp[a][b] a nonempty set of values, likewise for ⊥, ⊤, ¬.
A model must make
  * the axiom valid: every legal valuation designates it (encoded with "c is a possible value of
    this subformula under this assignment" variables, forced upward, and no undesignated value
    allowed at the root; this over-approximates, so it is sound),
  * modus ponens sound: imp[a][b] has no designated value when a is designated and b is not,
  * some target invalid: an explicit legal valuation (one value per node) that leaves the target
    undesignated (exact, since targets must have no repeated compound subformula).
Then every formula derivable from the axiom is valid, and the refuted target is not derivable.
The model found is re-checked by brute force in Python before it is reported.

Solver: CaDiCaL, as shipped with the Lean toolchain (~/.elan/toolchains/*/bin/cadical).

Usage: python3 tools/nmatrix_sat.py N AXIOM TARGET... [--d=K] [--det]   (Polish notation)
       --det: deterministic tables only (ordinary matrices), for comparison.
"""
import glob
import itertools
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(__file__))
import single_axiom as sa   # noqa: E402


def cadical():
    hits = sorted(glob.glob(os.path.expanduser('~/.elan/toolchains/*/bin/cadical')))
    if not hits:
        sys.exit('cadical not found in ~/.elan/toolchains')
    return hits[-1]


class CNF:
    """Clauses are streamed to a temporary file (large encodings do not fit in memory)."""
    def __init__(self):
        self.n = 0
        self.count = 0
        self.fh = tempfile.NamedTemporaryFile('w', suffix='.body', delete=False)

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.count += 1
        self.fh.write(' '.join(map(str, lits)) + ' 0\n')


def subterms(f, out):
    if f[0] in ('i', 'n'):
        for g in f[1:]:
            subterms(g, out)
    out.append(f)
    return out


def vars_of(f):
    return sorted(sa.variables(f, set()))


def encode(n, d, axiom, targets, det=False):
    cnf = CNF()
    V = range(n)
    D = set(range(d))
    imp = {(a, b, c): cnf.var() for a in V for b in V for c in V}
    neg = {(a, c): cnf.var() for a in V for c in V}
    bot = {c: cnf.var() for c in V}
    top = {c: cnf.var() for c in V}
    tables = [[imp[a, b, c] for c in V] for a in V for b in V] + \
             [[neg[a, c] for c in V] for a in V] + [[bot[c] for c in V], [top[c] for c in V]]
    for t in tables:
        cnf.add(*t)                                    # nonempty
        if det:
            for x, y in itertools.combinations(t, 2):
                cnf.add(-x, -y)
    for a in D:
        for b in set(V) - D:
            for c in D:
                cnf.add(-imp[a, b, c])                 # modus ponens sound

    # axiom valid: possible-value variables, forced upward, memoised on (subformula, values)
    memo = {}

    def poss(f, env):
        if f[0] == 'v':
            return None, env[f[1]]
        key = (f, tuple(env[v] for v in vars_of(f)))
        if key in memo:
            return memo[key], None
        m = [cnf.var() for _ in V]
        memo[key] = m
        if f[0] in ('o', 'f'):
            tbl = top if f[0] == 'o' else bot
            for c in V:
                cnf.add(-tbl[c], m[c])
        elif f[0] == 'n':
            ma, fixed = poss(f[1], env)
            for a in V:
                for c in V:
                    if fixed is not None:
                        if a == fixed:
                            cnf.add(-neg[a, c], m[c])
                    else:
                        cnf.add(-ma[a], -neg[a, c], m[c])
        else:
            ma, fa = poss(f[1], env)
            mb, fb = poss(f[2], env)
            for a in V:
                if fa is not None and a != fa:
                    continue
                for b in V:
                    if fb is not None and b != fb:
                        continue
                    for c in V:
                        lits = [-imp[a, b, c], m[c]]
                        if fa is None:
                            lits.append(-ma[a])
                        if fb is None:
                            lits.append(-mb[b])
                        cnf.add(*lits)
        return m, None

    avs = vars_of(axiom)
    for vals in itertools.product(V, repeat=len(avs)):
        env = dict(zip(avs, vals))
        m, fixed = poss(axiom, env)
        if fixed is not None:
            raise SystemExit('axiom is a bare variable')
        for c in set(V) - D:
            cnf.add(-m[c])

    # some target invalid: one explicit legal valuation per target, switched on by a selector
    sels = []
    for t in targets:
        s = cnf.var()
        sels.append(s)
        val = {}

        def onehot(lst):
            cnf.add(-s, *lst)
            for x, y in itertools.combinations(lst, 2):
                cnf.add(-x, -y)
        for v in vars_of(t):
            val[('v', v)] = [cnf.var() for _ in V]
            onehot(val[('v', v)])
        for g in subterms(t, []):
            if g[0] == 'v':
                continue
            w = [cnf.var() for _ in V]
            onehot(w)
            val[g] = w
            if g[0] in ('o', 'f'):
                tbl = top if g[0] == 'o' else bot
                for c in V:
                    cnf.add(-s, -w[c], tbl[c])
            elif g[0] == 'n':
                wa = val[g[1]]
                for a in V:
                    for c in V:
                        cnf.add(-s, -wa[a], -w[c], neg[a, c])
            else:
                wa, wb = val[g[1]], val[g[2]]
                for a in V:
                    for b in V:
                        for c in V:
                            cnf.add(-s, -wa[a], -wb[b], -w[c], imp[a, b, c])
        for c in D:
            cnf.add(-s, -val[t][c])
    cnf.add(*sels)
    return cnf, imp, neg, bot, top, sels


def solve(cnf):
    cnf.fh.close()
    path = cnf.fh.name + '.cnf'
    with open(path, 'w') as out, open(cnf.fh.name) as body:
        out.write(f'p cnf {cnf.n} {cnf.count}\n')
        for line in body:
            out.write(line)
    os.unlink(cnf.fh.name)
    try:
        out = subprocess.run([cadical(), '-q', path], capture_output=True, text=True).stdout
    finally:
        os.unlink(path)
    if 's SATISFIABLE' not in out:
        return None
    true = set()
    for line in out.splitlines():
        if line.startswith('v '):
            true.update(int(x) for x in line.split()[1:] if int(x) > 0)
    return true


# ---- brute-force re-check of a model (independent of the encoding)

def possible(f, env, M):
    n, imp, neg, bot, top = M
    if f[0] == 'v':
        return {env[f[1]]}
    if f[0] == 'o':
        return set(top)
    if f[0] == 'f':
        return set(bot)
    if f[0] == 'n':
        return {c for a in possible(f[1], env, M) for c in neg[a]}
    return {c for a in possible(f[1], env, M) for b in possible(f[2], env, M) for c in imp[a][b]}


def valid(f, D, M):
    vs = vars_of(f)
    return all(possible(f, dict(zip(vs, vals)), M) <= D
               for vals in itertools.product(range(M[0]), repeat=len(vs)))


def main(argv):
    opts = {a.split('=')[0]: a.split('=')[1] if '=' in a else True
            for a in argv if a.startswith('--')}
    args = [a for a in argv if not a.startswith('--')]
    n = int(args[0])
    axiom = sa.parse(args[1])
    targets = [sa.parse(t) for t in args[2:]]
    for t in targets:
        subs = [g for g in subterms(t, []) if g[0] in ('i', 'n')]
        if len(subs) != len(set(subs)):
            sys.exit(f'target {sa.polish(t)} has a repeated compound subformula')
    ds = [int(opts['--d'])] if '--d' in opts else range(1, n)
    for d in ds:
        cnf, imp, neg, bot, top, sels = encode(n, d, axiom, targets, det='--det' in opts)
        print(f'n={n} d={d}: {cnf.n} variables, {cnf.count} clauses', flush=True)
        true = solve(cnf)
        if true is None:
            print('  unsatisfiable')
            continue
        V = range(n)
        M = (n, [[[c for c in V if imp[a, b, c] in true] for b in V] for a in V],
             [[c for c in V if neg[a, c] in true] for a in V],
             [c for c in V if bot[c] in true], [c for c in V if top[c] in true])
        D = set(range(d))
        refuted = [sa.polish(t) for t in targets if not valid(t, D, M)]
        mp_ok = all(not (set(M[1][a][b]) & D) for a in D for b in set(V) - D)
        print(f'  MODEL, designated {sorted(D)}; re-check: axiom valid {valid(axiom, D, M)}, '
              f'modus ponens sound {mp_ok}, refuted {refuted}')
        print('  imp:', [[''.join(map(str, M[1][a][b])) for b in V] for a in V])
        if any(f in args[1] + ''.join(args[2:]) for f in 'N'):
            print('  neg:', [''.join(map(str, x)) for x in M[2]])
        print('  bot:', M[3], 'top:', M[4])
        return
    print('no model')


if __name__ == '__main__':
    main(sys.argv[1:])
