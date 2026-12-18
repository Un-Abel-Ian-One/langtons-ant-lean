#!/usr/bin/env python3
"""Given-clause saturation for condensed detachment, bounded by FORMULA size (Otter style).

tools/condensed.py saturates by proof-tree size, which is exact for shortest proofs but cannot
reach long, narrow derivations. Here every kept formula has at most W symbols. The kept set is
then finite up to renaming, so the loop terminates: at the end, every formula derivable by a
derivation whose formulas all have at most W symbols is an instance of a kept formula (forward
subsumption only drops instances of kept formulas, and condensed detachment lifts instances).
So "saturated, target not found" proves: no derivation of the target in which every formula has
at most W symbols. A hit gives a derivation (printed as a proof tree).

Usage: python3 tools/given_clause.py W AXIOM TARGET... [--report=N] [--dump=FILE] [--lemmas=F1,F2,...]
       (FILE: kept formulas; lemmas: theorems of the axiom to start from too, marked as axioms
       in printed proofs)
"""
import heapq
import sys
import time

sys.path.insert(0, __import__('os').path.dirname(__file__))
import condensed as cd     # noqa: E402
import single_axiom as sa  # noqa: E402


def saturate(axiom, targets, W, report=2000, verbose=True, lemmas=()):
    """lemmas: theorems of the axiom (already derived) to start from as well."""
    ax = cd.normalize(axiom)
    kept = cd.DTree()          # usable + queued (for subsumption)
    usable = []
    origin = {ax: None}
    queue = [(cd.size(ax), 0, ax)]
    kept.add(ax)
    tick = 1
    for lem in lemmas:
        lem = cd.normalize(lem)
        if not kept.subsumes(lem):
            kept.add(lem)
            origin[lem] = None
            queue.append((cd.size(lem), tick, lem))
            tick += 1
    heapq.heapify(queue)
    t0 = time.time()
    found = {}

    def check_targets(f):
        for name, t in targets.items():
            if name not in found and cd.is_instance(t, f):
                found[name] = f

    check_targets(ax)
    while queue:
        _, _, g = heapq.heappop(queue)
        usable.append(g)
        for u in usable:
            for major, minor in ((g, u), (u, g)) if u is not g else ((g, g),):
                r = cd.dstep(major, minor)
                if r is None or cd.size(r) > W or kept.subsumes(r):
                    continue
                kept.add(r)
                origin[r] = (major, minor)
                heapq.heappush(queue, (cd.size(r), tick, r))
                tick += 1
                check_targets(r)
        if verbose and len(usable) % report == 0:
            print(f'  given {len(usable)}, queued {len(queue)}, {time.time() - t0:.0f}s, '
                  f'found {sorted(found)}', flush=True)
        if len(found) == len(targets):
            break
    return usable, origin, found, not queue


def proof(f, origin):
    """The derivation of f as numbered lines, each lemma once (a DAG, not a tree)."""
    num, lines = {}, []

    def go(g):
        if g in num:
            return num[g]
        o = origin[g]
        if o is None:
            text = 'axiom'
        else:
            a, b = go(o[0]), go(o[1])
            text = f'D({a}, {b})'
        num[g] = len(lines) + 1
        lines.append(f'{num[g]:4}. {sa.polish(g)}   [{text}]')
        return num[g]
    go(f)
    return lines


def main(argv):
    opts = {a.split('=')[0]: a.split('=')[1] if '=' in a else True
            for a in argv if a.startswith('--')}
    args = [a for a in argv if not a.startswith('--')]
    W = int(args[0])
    axiom = sa.parse(args[1])
    targets = {t: sa.parse(t) for t in args[2:]}
    lemmas = [sa.parse(x) for x in opts['--lemmas'].split(',')] if '--lemmas' in opts else []
    usable, origin, found, saturated = saturate(axiom, targets, W, int(opts.get('--report', 2000)),
                                                lemmas=lemmas)
    print(f'W={W}: {len(usable)} formulas kept, saturated={saturated}, found {sorted(found)}')
    if '--dump' in opts:
        with open(opts['--dump'], 'w') as fh:
            for f in usable:
                fh.write(sa.polish(f) + '\n')
    for name, f in found.items():
        lines = proof(f, origin)
        print(f'{name}: proof with {len(lines)} lines' + (':' if len(lines) <= 60 else ' (first 60):'))
        print('\n'.join(lines[:60]))


if __name__ == '__main__':
    main(sys.argv[1:])
