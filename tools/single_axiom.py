#!/usr/bin/env python3
"""Condensed detachment from a single axiom: how does its closure grow?

A candidate single axiom is refuted when what it derives misses a known theorem. `tools/condensed.py`
saturates: at every proof size it keeps the most general theorems not already covered. For Ulrich's
u4 this showed exactly ONE new theorem per size, always the axiom applied to the previous one, a
single chain that never reaches `p → p` (proved in `Lpl/Ulrich.lean`). This tool runs the same
saturation from any one formula and reports the shape of the growth, so that thin, chain-like
closures (candidates for a u4-style refutation) stand out.

Formulas in Polish notation, as in Ulrich's and Meredith's papers: C (→), N (¬), the constants
o (verum) and f (falsum), and any other lower-case letter as a variable. Spaces are ignored.

Usage:
  python3 tools/single_axiom.py MAXSIZE AXIOM [TARGET ...] [--max-formula=N] [--show=K]
  python3 tools/single_axiom.py MAXSIZE --known NAME     (u4, O1 ... O6: see KNOWN)

Each line reports: proof size, number of new most general theorems, how many of them come from
the axiom as major premise, the sizes of the smallest and largest, and the targets found so far.
"""
import itertools
import sys
import time

sys.path.insert(0, __import__('os').path.dirname(__file__))
import condensed as cd   # noqa: E402

# Open (or once open) single-axiom questions. Sources: Fitelson & Peltier, J. Automated Reasoning
# 70 (2026) for u4; Walsh & Fitelson, "Answers to some open questions of Ulrich & Meredith" (2021)
# for O1-O6, with the bases they use as targets.
LUK_CN = ['CCpqCCqrCpr', 'CpCNpq', 'CCNppp']                 # Łukasiewicz, C/N
TARSKI_CF = ['CCpqCCqrCpr', 'CpCqp', 'CCCpqpp', 'Cfp']        # Tarski-Bernays, C/f
LUK_CO = ['CCCpqrCCrpCsp', 'o']                               # Łukasiewicz, C/o
KNOWN = {
    'u4': ('CCCpqrCCqCrsCqs', ['Cpp', 'CpCqp', 'CCpCqrCCpqCpr']),
    'O1': ('CCCpqCCrNsCtNtCCtpCrp', LUK_CN),      # 21 symbols, C/N
    'O2': ('CCCpqrCCCCsftCrpCsp', TARSKI_CF),     # 19 symbols, C/f
    'O3': ('CCpCqrCCCrsCoqCtCpr', LUK_CO),        # 19 symbols, C/o
    'O4': ('CCCpqCorCsCCrpCtp', LUK_CO),          # 17 symbols, C/o
    'O5': ('CCCpqrCCrCoCrpCsp', LUK_CO),          # 17 symbols, C/o
    'O6': ('CCpqCrCCCqsCopCtq', LUK_CO),          # 17 symbols, C/o
}


def parse(text):
    """Polish notation to condensed.py terms; variables numbered by first appearance."""
    text = text.replace(' ', '')
    names = {}
    pos = 0

    def go():
        nonlocal pos
        c = text[pos]
        pos += 1
        if c == 'C':
            a = go()
            return ('i', a, go())
        if c == 'N':
            return ('n', go())
        if c in 'of':
            return (c,)
        if not c.islower():
            raise ValueError(f'unexpected {c!r} in {text}')
        names.setdefault(c, len(names))
        return ('v', names[c])
    f = go()
    if pos != len(text):
        raise ValueError(f'trailing symbols in {text}')
    return f


def polish(f):
    letters = 'pqrstuvwxyzabcdeghijklm'
    if f[0] == 'v':
        return letters[f[1]] if f[1] < len(letters) else f'x{f[1]}'
    if f[0] == 'i':
        return 'C' + polish(f[1]) + polish(f[2])
    if f[0] == 'n':
        return 'N' + polish(f[1])
    return f[0]


def variables(f, out):
    if f[0] == 'v':
        out.add(f[1])
    for g in f[1:]:
        if isinstance(g, tuple):
            variables(g, out)
    return out


def evaluate(f, val):
    t = f[0]
    if t == 'v':
        return val[f[1]]
    if t == 'o':
        return True
    if t == 'f':
        return False
    if t == 'n':
        return not evaluate(f[1], val)
    return (not evaluate(f[1], val)) or evaluate(f[2], val)


def tautology(f):
    vs = sorted(variables(f, set()))
    return all(evaluate(f, dict(zip(vs, bits)))
               for bits in itertools.product([False, True], repeat=len(vs)))


def run(maxsize, axiom, targets, max_formula=None, show=0):
    ax = cd.normalize(axiom)
    print(f'axiom {polish(ax)} ({cd.size(ax)} symbols), tautology: {tautology(ax)}')
    for t in targets:
        print(f'target {polish(t)}, tautology: {tautology(t)}')
    cd.AXIOMS = [ax]
    tg = {polish(t): t for t in targets}
    t0 = time.time()
    level, found = cd.saturate(maxsize, tg, max_formula=max_formula, verbose=False)
    for n in sorted(level):
        new = level[n]
        if not new:
            print(f'size {n:3}: none')
            continue
        by_axiom = sum(1 for g in new if cd.origin[g][0] == 'mp' and cd.origin[g][2] == ax)
        sizes = [cd.size(g) for g in new]
        hit = {k: v for k, v in found.items() if v == n}
        print(f'size {n:3}: {len(new):6} new, {by_axiom:6} with the axiom as major, '
              f'formula sizes {min(sizes)}..{max(sizes)}' + (f'  FOUND {hit}' if hit else ''))
        for g in new[:show]:
            print('      ', polish(g))
    print(f'found {found}; {time.time() - t0:.1f}s')
    return level, found


def main(argv):
    opts = {a.split('=')[0]: a.split('=')[1] if '=' in a else True
            for a in argv if a.startswith('--')}
    args = [a for a in argv if not a.startswith('--')]
    maxsize = int(args[0])
    if '--known' in opts:
        name = args[1]
        axiom, targets = KNOWN[name]
        print(f'{name}:')
    else:
        axiom, targets = args[1], args[2:]
    mf = int(opts['--max-formula']) if '--max-formula' in opts else None
    run(maxsize, parse(axiom), [parse(t) for t in targets], mf, int(opts.get('--show', 0)))


if __name__ == '__main__':
    main(sys.argv[1:])
