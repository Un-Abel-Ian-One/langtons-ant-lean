#!/usr/bin/env python3
"""Search for a finite closed schema set: a certificate that a single axiom is NOT complete.

A finite set S of formulas is **closed** if for every a, b in S the condensed detachment D(a, b)
either fails or is an instance of some member of S. If S is closed and the axiom is an instance of
a member, then every formula derivable from the axiom by substitution and modus ponens is an
instance of a member of S (induction over derivations, using the lifting lemma of condensed
detachment). So if a target theorem is an instance of no member of S, the axiom does not derive
it and is not a single axiom. Checking a certificate is a finite list of unifications.

Finite matrices (what model finders such as Vampire or Mace4 search) give regular sets of
formulas; a closed schema set may need repeated variables (`C a b r` with `a` twice), which no
finite matrix expresses. Ulrich's u4 needs an infinite family (see `Lpl/Ulrich.lean`), but other
candidates may have a finite S.

Search: start from the axiom; repeatedly detach all pairs; a result covered by S is dropped; an
uncovered result r is added after generalising it as far as is safe: the least general
generalisation (anti-unification) of r with the derived member of S it is closest to (never
with the axiom, which always stays), provided the target
is not an instance of it and it is not a bare variable; otherwise r itself. Members that become
instances of a new member are removed. Stop at a fixed point (success) or at the limits.

Usage: python3 tools/cd_invariant.py AXIOM TARGET [--rounds=N] [--max-set=N] [--max-formula=N]
       (Polish notation as in tools/single_axiom.py)
"""
import sys
import time

sys.path.insert(0, __import__('os').path.dirname(__file__))
import condensed as cd     # noqa: E402
import single_axiom as sa  # noqa: E402


def lgg(a, b):
    """Least general generalisation of a and b (Plotkin): same structure where they agree, a
    variable for each distinct pair of disagreeing subterms."""
    table = {}

    def go(x, y):
        if x[0] != 'v' and x[0] == y[0] and len(x) == len(y):
            return (x[0],) + tuple(go(p, q) for p, q in zip(x[1:], y[1:]))
        key = (x, y)
        if key not in table:
            table[key] = ('v', len(table))
        return table[key]
    return cd.normalize(go(a, b))


def covered(f, S):
    return any(cd.is_instance(f, g) for g in S)


def similarity(a, b):
    """Size of the lgg: larger means a and b share more structure."""
    return cd.size(lgg(a, b))


def closure_run(ax, target, forbidden, rounds, max_set, max_formula, verbose):
    """One run of the generalising closure. Returns (S, why, history of generalisations)."""
    S = [ax]
    history = []
    done = set()
    t0 = time.time()
    for rnd in range(rounds):
        added = 0
        snapshot = list(S)
        for a in snapshot:
            for b in snapshot:
                if (a, b) in done or a not in S or b not in S:
                    continue
                done.add((a, b))
                r = cd.dstep(a, b)
                if r is None or covered(r, S):
                    continue
                if cd.size(r) > max_formula:
                    return None, f'formula over {max_formula} symbols', history
                if cd.is_instance(target, r):
                    return None, f'target derived: {sa.polish(r)}', history
                new = r
                for g in sorted((g for g in S if g != ax), key=lambda g: -similarity(r, g)):
                    h = lgg(r, g)
                    if h[0] == 'v' or h in forbidden or cd.is_instance(target, h):
                        continue
                    new = h
                    history.append(h)
                    break
                S = [g for g in S if g == ax or not cd.is_instance(g, new)] + [new]
                added += 1
                if len(S) > max_set:
                    return None, f'set over {max_set}', history
        if verbose:
            print(f'  round {rnd}: |S| = {len(S)}, added {added}, {time.time() - t0:.1f}s',
                  flush=True)
        if added == 0:
            return S, 'closed', history
    return None, f'no fixed point in {rounds} rounds', history


def search(axiom, target, rounds=50, max_set=400, max_formula=200, restarts=200, verbose=True):
    """Generalising closure with backtracking: when a run fails, forbid its last generalisation
    and start again."""
    ax = cd.normalize(axiom)
    forbidden = set()
    for k in range(restarts):
        S, why, history = closure_run(ax, target, forbidden, rounds, max_set, max_formula,
                                      verbose and k == 0)
        if S is not None:
            return S, f'closed after {k} restarts'
        fresh = [h for h in history if h not in forbidden]
        if verbose:
            print(f'run {k}: {why}; {len(fresh)} generalisations, {len(forbidden)} forbidden',
                  flush=True)
        if not fresh:
            return None, why + ' (no generalisation left to undo)'
        forbidden.add(fresh[-1])
    return None, f'no certificate in {restarts} restarts'


def check(axiom, target, S):
    """Independent check of a certificate: closed, contains the axiom, misses the target."""
    ax = cd.normalize(axiom)
    assert covered(ax, S), 'axiom not covered'
    assert not covered(target, S), 'target covered'
    for a in S:
        for b in S:
            r = cd.dstep(a, b)
            assert r is None or covered(r, S), f'not closed: D({sa.polish(a)}, {sa.polish(b)})'
    return True


def main(argv):
    opts = {a.split('=')[0]: a.split('=')[1] if '=' in a else True
            for a in argv if a.startswith('--')}
    args = [a for a in argv if not a.startswith('--')]
    axiom, target = sa.parse(args[0]), sa.parse(args[1])
    S, why = search(axiom, target, int(opts.get('--rounds', 50)), int(opts.get('--max-set', 400)),
                    int(opts.get('--max-formula', 200)), int(opts.get('--restarts', 200)))
    print(why)
    if S is not None:
        check(axiom, target, S)
        print(f'CERTIFICATE ({len(S)} schemas, checked): {sa.polish(target)} is not derivable')
        for g in sorted(S, key=cd.size):
            print('  ', sa.polish(g))


if __name__ == '__main__':
    main(sys.argv[1:])
