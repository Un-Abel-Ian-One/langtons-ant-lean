#!/usr/bin/env python3
"""Find a core grammar for the theorems of a single axiom, and test it.

Input: the most general theorems of an axiom up to some formula size, as written by
`tools/given_clause.py W AXIOM TARGET --dump=FILE` (complete for derivations whose formulas all
have at most W symbols).

Two operations seen in such lists (found for F17, see `Lpl/F17.lean`):
  prefix  F ↦ a → F               (a a variable occurring nowhere else)
  wrap    F ↦ (F → s) → (t → s)   (s, t variables occurring nowhere else)
Undoing them as long as possible leaves a **core**. The tool prints the distinct cores (up to
renaming, after removing cores that are instances of others) and then tests the grammar G =
"instances of cores, closed under prefix and wrap" (with a, s, t any formulas): every theorem in
the list must be in G, and so must every condensed detachment between two of them. Passing is
evidence, not proof; the proof is a closure argument like the one in `Lpl/F17.lean`.

Usage: python3 tools/core_grammar.py DUMPFILE [--no-pairs]
"""
import sys
from functools import lru_cache

sys.path.insert(0, __import__('os').path.dirname(__file__))
import condensed as cd     # noqa: E402
import single_axiom as sa  # noqa: E402


def occ(f, v):
    if f[0] == 'v':
        return int(f[1] == v)
    return sum(occ(g, v) for g in f[1:])


def strip(f):
    """Undo prefixes and wraps (with fresh variables) as long as possible."""
    while True:
        if f[0] == 'i' and f[1][0] == 'v' and occ(f, f[1][1]) == 1:
            f = f[2]
            continue
        if (f[0] == 'i' and f[1][0] == 'i' and f[2][0] == 'i' and f[1][2][0] == 'v'
                and f[2][2] == f[1][2] and f[2][1][0] == 'v' and f[2][1] != f[1][2]
                and occ(f, f[1][2][1]) == 2 and occ(f, f[2][1][1]) == 1):
            f = f[1][1]
            continue
        return f


def cores_of(theorems):
    cores = {}
    for f in theorems:
        c = cd.normalize(strip(f))
        cores[c] = cores.get(c, 0) + 1
    # drop cores that are instances of other cores
    keep = {c: n for c, n in cores.items()
            if not any(d != c and cd.is_instance(c, d) for d in cores)}
    return keep


def member(cores):
    @lru_cache(maxsize=None)
    def M(f):
        if f[0] != 'i':
            return False
        if any(cd.is_instance(f, c) for c in cores):
            return True
        if M(f[2]):
            return True
        a, b = f[1], f[2]
        return a[0] == 'i' and b[0] == 'i' and a[2] == b[2] and M(a[1])
    return M


def infix(f):
    t = f[0]
    if t == 'v':
        return 'pqrstuvwxyzabcdeg'[f[1]] if f[1] < 17 else f'x{f[1]}'
    if t in 'of':
        return {'o': '⊤', 'f': '⊥'}[t]
    if t == 'n':
        return '¬' + infix(f[1])
    a = infix(f[1])
    if f[1][0] == 'i':
        a = '(' + a + ')'
    return a + ' → ' + infix(f[2])


def main(argv):
    path = [a for a in argv if not a.startswith('--')][0]
    L = [cd.normalize(sa.parse(x.strip())) for x in open(path) if x.strip()]
    L = [f for f in L if not any(g != f and cd.is_instance(f, g) for g in L)]
    cores = cores_of(L)
    print(f'{len(L)} most general theorems, {len(cores)} cores:')
    for c, n in sorted(cores.items(), key=lambda x: cd.size(x[0])):
        print(f'  {n:5} [{cd.size(c):2}] {sa.polish(c):30} {infix(c)}')
    M = member(list(cores))
    missing = [f for f in L if not M(f)]
    print(f'theorems outside the grammar: {len(missing)}')
    if '--no-pairs' in argv:
        return
    n = bad = 0
    for a in L:
        for b in L:
            r = cd.dstep(a, b)
            if r is None:
                continue
            n += 1
            if not M(r):
                bad += 1
                if bad <= 5:
                    print('  outside:', sa.polish(r), 'from', sa.polish(a), sa.polish(b))
    print(f'{n} detachments between them, {bad} outside the grammar')


if __name__ == '__main__':
    main(sys.argv[1:])
