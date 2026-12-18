#!/usr/bin/env python3
"""Suffix-pattern invariants: certificates that a single axiom does not derive a target.

Write a formula along its right spine, F = A1 → (A2 → (… → (Ak → h))), h not an implication.
Its **tails** are F, A2 → … → h, …, Ak → h, h. Given a finite set P of patterns (formulas with
variables), call F **Good** if some tail of F is a substitution instance of some pattern in P.
Good formulas are closed under substitution (a tail of σF is σ of a tail of F, or a tail of σx
for the variable x ending F's spine — handled below).

P is a **certificate** for (axiom, target) when
  (O1) the axiom is Good;
  (O2) for every pattern A → C in P, every tail A' of A that is not a bare variable, and every
       pattern ρ in P (renamed apart): if A' and ρ unify with most general unifier θ, then
       θ(C) is Good;
  (O3) for every pattern A → C in P whose A ends its spine in a variable x: C ends its spine
       in the same variable x;
  (O4) the target is not Good.
Then everything derivable from the axiom by substitution and modus ponens is Good, so the target
is not derivable. Proof, by induction on derivations: axiom instances are Good by (O1) and
substitution. Modus ponens: X and X → Y Good. If the Good tail of X → Y is a tail of Y, Y is Good.
Otherwise X → Y = σ(A → C) for a pattern. X = σ(A) is Good: a tail of σ(A) is an instance of a
pattern ρ. That tail is σ(A') for a non-variable tail A' of A, so σ factors through θ of (O2) and
Y = σ(C) is an instance of the Good θ(C); or it is a tail of σ(x) for the variable x ending A's
spine, so σ(x) is Good, and by (O3) σ(x) is a tail of σ(C) = Y.

`refine` grows P from the tails of the most general theorems found by saturation: start from
their spine-2 tails, check, and add the failing θ(C) (its spine-2 tail, normalised) until P is a
certificate, the target becomes Good, or a limit is hit.

Usage: python3 tools/suffix_invariant.py AXIOM TARGET [--sat=N] [--rounds=N] [--tail=K]
"""
import sys

sys.path.insert(0, __import__('os').path.dirname(__file__))
import condensed as cd     # noqa: E402
import single_axiom as sa  # noqa: E402


def tails(f):
    """F and the consequents along its right spine, down to (and including) the head."""
    out = [f]
    while f[0] == 'i':
        f = f[2]
        out.append(f)
    return out


def spine(f):
    k = 0
    while f[0] == 'i':
        k += 1
        f = f[2]
    return k


def tail_of_spine(f, k):
    """The tail of f with exactly k antecedents (f itself if it has fewer than k... None)."""
    ts = [t for t in tails(f) if spine(t) == k]
    return ts[0] if ts else None


def good(f, P):
    return any(cd.is_instance(t, p) for t in tails(f) if t[0] != 'v' for p in P)


def unify_apart(a, b):
    """Unify a and b with b's variables renamed apart; return (theta, offset) or None."""
    k = cd.maxvar(a) + 1
    b2 = cd.shift(b, k)
    s = cd.unify(a, b2, {})
    return s


def obligations(axiom, target, P):
    """List of failures: (kind, details). Empty means P is a certificate."""
    fails = []
    if not good(axiom, P):
        fails.append(('O1', axiom, None))
    if good(target, P):
        fails.append(('O4', target, None))
    for pi in P:
        if pi[0] != 'i':
            fails.append(('pattern-not-implication', pi, None))
            continue
        A, C = pi[1], pi[2]
        hA = tails(A)[-1]
        if hA[0] == 'v' and tails(C)[-1] != hA:
            fails.append(('O3', pi, None))
        for At in tails(A):
            if At[0] == 'v':
                continue
            for rho in P:
                # rename rho apart from pi (pi's variables stay as they are)
                k = cd.maxvar(pi) + 1
                r2 = cd.shift(rho, k)
                s = cd.unify(At, r2, {})
                if s is None:
                    continue
                thC = cd.normalize(cd.resolve(C, s))
                if not good(thC, P):
                    fails.append(('O2', pi, thC))
    return fails


def refine(axiom, target, sat=41, rounds=30, k=2, verbose=True):
    ax = cd.normalize(axiom)
    cd.AXIOMS = [ax]
    lv, _ = cd.saturate(sat, {}, verbose=False)
    P = []

    def add(f):
        nonlocal P
        f = cd.normalize(f)
        if any(cd.is_instance(f, p) for p in P):
            return False
        P = [p for p in P if not cd.is_instance(p, f)] + [f]
        return True
    for n in sorted(lv):
        for g in lv[n]:
            t = tail_of_spine(g, k)
            add(t if t is not None else g)
    for rnd in range(rounds):
        fails = obligations(ax, target, P)
        if verbose:
            kinds = {}
            for f in fails:
                kinds[f[0]] = kinds.get(f[0], 0) + 1
            print(f'round {rnd}: |P| = {len(P)}, failures {kinds}', flush=True)
        if not fails:
            return P, 'certificate'
        if any(f[0] in ('O4', 'O1', 'pattern-not-implication') for f in fails):
            return None, f'failed: {[(f[0], sa.polish(f[1])) for f in fails if f[0] != "O2"][:5]}'
        changed = False
        for kind, pi, extra in fails:
            if kind == 'O2':
                t = tail_of_spine(extra, k)
                if t is None:
                    return None, f'O2 result with spine < {k}: {sa.polish(extra)} from {sa.polish(pi)}'
                changed |= add(t)
            elif kind == 'O3':
                return None, f'O3 fails for {sa.polish(pi)}'
        if not changed:
            return None, 'no progress'
    return None, f'no certificate in {rounds} rounds'


def main(argv):
    opts = {a.split('=')[0]: a.split('=')[1] if '=' in a else True
            for a in argv if a.startswith('--')}
    args = [a for a in argv if not a.startswith('--')]
    axiom, target = sa.parse(args[0]), sa.parse(args[1])
    P, why = refine(axiom, target, int(opts.get('--sat', 41)), int(opts.get('--rounds', 30)),
                    int(opts.get('--tail', 2)))
    print(why)
    if P is not None:
        assert not obligations(cd.normalize(axiom), target, P)
        print(f'CERTIFICATE: {len(P)} patterns; {sa.polish(target)} is not derivable')
        for p in sorted(P, key=cd.size):
            print('  ', sa.polish(p))


if __name__ == '__main__':
    main(sys.argv[1:])
