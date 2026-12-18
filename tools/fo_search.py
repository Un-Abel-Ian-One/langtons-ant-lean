#!/usr/bin/env python3
"""First-order proof search for the Hilbert system of Lpl/FOL.lean.

Given a first-order formula, search for a proof and output it as a derivation in the format of
the Lean checker `checkDeriv` (Lpl/FOL.lean): lines justified by the propositional schemas K, S,
CP, forall-elimination, forall over ->, modus ponens and generalization. The derivation is checked
here by a copy of `checkDeriv`, and `--lean` writes it for the Lean kernel; by
`provable_iff_ant` (Lpl/FOLAnt.lean) the ant then accepts it.

The search is an analytic tableau that refutes the negation of the formula:
  * a branch is a list of formulas, closed when it holds some A and its negation;
  * ~~A adds A; ~(A -> B) adds A and ~B; A -> B splits into ~A | B;
  * ~forall A adds a witness: with de Bruijn variables the whole branch is lifted and ~A added,
    so variable 0 is the new witness and nothing has to be renamed;
  * a split with a branch that closes at once is preferred (it becomes modus ponens);
  * forall A is instantiated with the variables of the branch, all at once in rounds, under a
    budget raised step by step (iterative deepening). The search always succeeds on valid
    formulas, given time (the completeness theorem); on others it may run forever, which is
    unavoidable (Church): it stops at --max-rounds.

Before the tableau, a direct prover tries backward chaining: to prove A -> B assume A; to prove
forall A, prove A over the lifted hypotheses and generalize; otherwise use a hypothesis, or one
whose instance A1 -> ... -> Am -> goal has premises proved the same way; ~A by refuting A (or
~~A); a contradiction from X and an instance A1 -> ... -> Am -> ~X; an atom, last, by reductio.
A hypothesis also says what follows at once: ~(A -> B) gives A and ~B, ~~A gives A (views).
A third route splits a tableau proof into a first-order skeleton and propositional
tautologies: forall instances become facts (one axiom each) and witnesses lemmas (proved the same
way one level down, then generalized); what remains at each level is one tautology over the
atoms and forall-formulas, proved by the propositional tableau or the direct prover and then
shortened by Knuth's search over its own building blocks (tools/proof_search.py, up to 100
blocks). The shortest of all the proofs is kept.

A closed tableau becomes a Hilbert derivation: a branch G1, ..., Gn is refuted by a proof of the
chain G1 -> (G2 -> ... -> bot), bot = ~(p -> p) for a fixed closed atom p. The goal's leading ->
and forall are stripped first (assume, generalize at the end), so only what is left is refuted.
Every tableau rule is a few derived rules (lifting under hypotheses, modus ponens under
hypotheses, reductio, and generalization under hypotheses, as in `all_chain` of
Lpl/FOLTaut.lean). To keep the derivations short:
  * each subtree works with exactly the hypotheses it uses, and its parent adds the missing ones
    (2 lines each in front, about 5 elsewhere); unused steps are dropped;
  * modus ponens under one hypothesis is one S step; deeper, it recurses from there;
  * fixed propositional lemmas (A -> A, ex falso, reductio, double negation) are the shortest
    proofs over all axiom instances, found by tools/condensed.py (TEMPLATES);
  * ~(A -> B) is used in two ways (its consequences A and ~B, or reductio under A); both
    translations are made and the shorter is kept.

Syntax: P(x, y), ~A, A & B, A | B, A -> B, A <-> B, forall x. A, exists x. A; a quantifier
reaches as far right as it can, so write (forall x. A) -> B for the narrow reading. Free
variables are allowed (the formula is then read with them universally).

The whole pipeline: search, keep the shortest proof, check it (a copy of checkDeriv), write it
for the Lean kernel (--lean, --module) and check it there (--build), and print a proof for people
(--explain): the tableau as a proof by contradiction, which --module also puts in the header.

Usage:
    python3 tools/fo_search.py --explain --lean NAME --module LplCerts/FOSearch/NAME.lean --build F
    python3 tools/fo_search.py '(forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)'
    python3 tools/fo_search.py --lean NAME 'exists x. (P(x) -> forall y. P(y))'   # drinker
    python3 tools/fo_search.py --examples
"""

import argparse
import itertools
import os
import re
import sys

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- formulas (de Bruijn)
# ('atom', r, (x1, ..., xk)) | ('neg', A) | ('imp', A, B) | ('all', A)


def Atom(r, xs): return ('atom', r, tuple(xs))
def Neg(a): return ('neg', a)
def Imp(a, b): return ('imp', a, b)
def All(a): return ('all', a)


def up(rho):
    return lambda n: 0 if n == 0 else rho(n - 1) + 1


def rename(f, rho):
    t = f[0]
    if t == 'atom':
        return ('atom', f[1], tuple(rho(x) for x in f[2]))
    if t == 'neg':
        return ('neg', rename(f[1], rho))
    if t == 'imp':
        return ('imp', rename(f[1], rho), rename(f[2], rho))
    return ('all', rename(f[1], up(rho)))


def lift(f): return rename(f, lambda n: n + 1)
def inst(y): return lambda n: y if n == 0 else n - 1
def instantiate(body, y): return rename(body, inst(y))


def free_vars(f, depth=0, acc=None):
    """The free variables of f (as indices outside f)."""
    if acc is None:
        acc = set()
    t = f[0]
    if t == 'atom':
        acc.update(x - depth for x in f[2] if x >= depth)
    elif t == 'neg':
        free_vars(f[1], depth, acc)
    elif t == 'imp':
        free_vars(f[1], depth, acc)
        free_vars(f[2], depth, acc)
    else:
        free_vars(f[1], depth + 1, acc)
    return acc


def size(f):
    t = f[0]
    if t == 'atom':
        return 1
    if t in ('neg', 'all'):
        return 1 + size(f[1])
    return 1 + size(f[1]) + size(f[2])


# ---------------------------------------------------------------- the axioms (Lpl/FOL.lean)

def prop_ax(k, a, b, c):
    if k == 0:
        return Imp(a, Imp(b, a))
    if k == 1:
        return Imp(Imp(a, Imp(b, c)), Imp(Imp(a, b), Imp(a, c)))
    return Imp(Imp(Neg(b), Neg(a)), Imp(a, b))


def allE_ax(phi, y): return Imp(All(phi), instantiate(phi, y))
def allD_ax(phi, psi): return Imp(All(Imp(lift(phi), psi)), Imp(phi, All(psi)))


def check(lines):
    """A copy of checkDeriv (Lpl/FOL.lean): every line justified by axioms or earlier lines."""
    for n, (f, j) in enumerate(lines):
        k = j[0]
        if k == 'prop':
            ok = f == prop_ax(j[1], j[2], j[3], j[4])
        elif k == 'allE':
            ok = f == allE_ax(j[1], j[2])
        elif k == 'allD':
            ok = f == allD_ax(j[1], j[2])
        elif k == 'mp':
            i, jj = j[1], j[2]
            ok = i < n and jj < n and lines[jj][0] == Imp(lines[i][0], f)
        elif k == 'gen':
            ok = j[1] < n and f == All(lines[j[1]][0])
        else:
            ok = False
        if not ok:
            return n
    return None


# ---------------------------------------------------------------- derived rules

P0 = Atom(0, [])            # a fixed closed atom
TOP = Imp(P0, P0)           # provable
BOT = Neg(TOP)              # the "contradiction"; closed, so lifting keeps it


def chain(gs, x):
    for g in reversed(gs):
        x = Imp(g, x)
    return x


# shortest proofs over all axiom instances (tools/condensed.py), as proof trees: ('ax', k, [a, b, c])
# for an axiom instance, ('mp', minor, major); formulas ('v', n), ('n', f), ('i', f, g).
TEMPLATES = {
    'id': ('mp', ('ax', 0, [('v', 0), ('v', 0), ('v', 0)]), ('mp', ('ax', 0, [('v', 0), ('i', ('v', 0), ('v', 0)), ('v', 0)]), ('ax', 1, [('v', 0), ('i', ('v', 0), ('v', 0)), ('v', 0)]))),
    'efq': ('mp', ('ax', 0, [('n', ('v', 0)), ('n', ('v', 1)), ('v', 0)]), ('mp', ('mp', ('ax', 2, [('v', 0), ('v', 1), ('v', 0)]), ('ax', 0, [('i', ('i', ('n', ('v', 1)), ('n', ('v', 0))), ('i', ('v', 0), ('v', 1))), ('n', ('v', 0)), ('v', 0)])), ('ax', 1, [('n', ('v', 0)), ('i', ('n', ('v', 1)), ('n', ('v', 0))), ('i', ('v', 0), ('v', 1))]))),
    'efq2': ('mp', ('ax', 0, [('v', 0), ('n', ('v', 0)), ('v', 0)]), ('mp', ('mp', ('mp', ('mp', ('ax', 0, [('n', ('v', 0)), ('n', ('v', 1)), ('v', 0)]), ('mp', ('mp', ('ax', 2, [('v', 0), ('v', 1), ('v', 0)]), ('ax', 0, [('i', ('i', ('n', ('v', 1)), ('n', ('v', 0))), ('i', ('v', 0), ('v', 1))), ('n', ('v', 0)), ('v', 0)])), ('ax', 1, [('n', ('v', 0)), ('i', ('n', ('v', 1)), ('n', ('v', 0))), ('i', ('v', 0), ('v', 1))]))), ('ax', 1, [('n', ('v', 0)), ('v', 0), ('v', 1)])), ('ax', 0, [('i', ('i', ('n', ('v', 0)), ('v', 0)), ('i', ('n', ('v', 0)), ('v', 1))), ('v', 0), ('v', 0)])), ('ax', 1, [('v', 0), ('i', ('n', ('v', 0)), ('v', 0)), ('i', ('n', ('v', 0)), ('v', 1))]))),
    'raa_top': ('mp', ('mp', ('mp', ('ax', 0, [('v', 1), ('v', 0), ('v', 0)]), ('mp', ('ax', 0, [('v', 1), ('i', ('v', 0), ('v', 1)), ('v', 0)]), ('ax', 1, [('v', 1), ('i', ('v', 0), ('v', 1)), ('v', 1)]))), ('ax', 0, [('i', ('v', 1), ('v', 1)), ('i', ('n', ('v', 0)), ('n', ('i', ('v', 1), ('v', 1)))), ('v', 0)])), ('mp', ('ax', 2, [('i', ('v', 1), ('v', 1)), ('v', 0), ('v', 0)]), ('ax', 1, [('i', ('n', ('v', 0)), ('n', ('i', ('v', 1), ('v', 1)))), ('i', ('v', 1), ('v', 1)), ('v', 0)]))),
    'dne': ('mp', ('ax', 0, [('n', ('n', ('v', 0))), ('v', 0), ('v', 0)]), ('mp', ('mp', ('mp', ('ax', 0, [('n', ('n', ('v', 0))), ('n', ('n', ('i', ('v', 0), ('n', ('n', ('v', 0)))))), ('v', 0)]), ('mp', ('mp', ('ax', 2, [('n', ('v', 0)), ('n', ('i', ('v', 0), ('n', ('n', ('v', 0))))), ('v', 0)]), ('ax', 0, [('i', ('i', ('n', ('n', ('i', ('v', 0), ('n', ('n', ('v', 0)))))), ('n', ('n', ('v', 0)))), ('i', ('n', ('v', 0)), ('n', ('i', ('v', 0), ('n', ('n', ('v', 0))))))), ('n', ('n', ('v', 0))), ('v', 0)])), ('ax', 1, [('n', ('n', ('v', 0))), ('i', ('n', ('n', ('i', ('v', 0), ('n', ('n', ('v', 0)))))), ('n', ('n', ('v', 0)))), ('i', ('n', ('v', 0)), ('n', ('i', ('v', 0), ('n', ('n', ('v', 0))))))]))), ('mp', ('mp', ('ax', 2, [('i', ('v', 0), ('n', ('n', ('v', 0)))), ('v', 0), ('v', 0)]), ('ax', 0, [('i', ('i', ('n', ('v', 0)), ('n', ('i', ('v', 0), ('n', ('n', ('v', 0)))))), ('i', ('i', ('v', 0), ('n', ('n', ('v', 0)))), ('v', 0))), ('n', ('n', ('v', 0))), ('v', 0)])), ('ax', 1, [('n', ('n', ('v', 0))), ('i', ('n', ('v', 0)), ('n', ('i', ('v', 0), ('n', ('n', ('v', 0)))))), ('i', ('i', ('v', 0), ('n', ('n', ('v', 0)))), ('v', 0))]))), ('ax', 1, [('n', ('n', ('v', 0))), ('i', ('v', 0), ('n', ('n', ('v', 0)))), ('v', 0)]))),
    'dni': ('mp', ('mp', ('ax', 0, [('n', ('n', ('n', ('v', 0)))), ('v', 0), ('v', 0)]), ('mp', ('mp', ('mp', ('ax', 0, [('n', ('n', ('n', ('v', 0)))), ('n', ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))))), ('v', 0)]), ('mp', ('mp', ('ax', 2, [('n', ('n', ('v', 0))), ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0)))))), ('v', 0)]), ('ax', 0, [('i', ('i', ('n', ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))))), ('n', ('n', ('n', ('v', 0))))), ('i', ('n', ('n', ('v', 0))), ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0)))))))), ('n', ('n', ('n', ('v', 0)))), ('v', 0)])), ('ax', 1, [('n', ('n', ('n', ('v', 0)))), ('i', ('n', ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))))), ('n', ('n', ('n', ('v', 0))))), ('i', ('n', ('n', ('v', 0))), ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0)))))))]))), ('mp', ('mp', ('ax', 2, [('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))), ('n', ('v', 0)), ('v', 0)]), ('ax', 0, [('i', ('i', ('n', ('n', ('v', 0))), ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))))), ('i', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))), ('n', ('v', 0)))), ('n', ('n', ('n', ('v', 0)))), ('v', 0)])), ('ax', 1, [('n', ('n', ('n', ('v', 0)))), ('i', ('n', ('n', ('v', 0))), ('n', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))))), ('i', ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))), ('n', ('v', 0)))]))), ('ax', 1, [('n', ('n', ('n', ('v', 0)))), ('i', ('v', 0), ('n', ('n', ('n', ('v', 0))))), ('n', ('v', 0))]))), ('ax', 2, [('v', 0), ('n', ('n', ('v', 0))), ('v', 0)])),
}


class Deriv:
    """A derivation being built: each formula is proved once and reused."""

    def __init__(self, nimp_by_raa=True, neg_by_raa=False, quant=True):
        self.quant = quant                         # False: forall-formulas are letters
        self.why = {}                              # line -> how direct found it
        self.nimp_by_raa = nimp_by_raa             # how to use ~(A -> B): see translate
        self.neg_by_raa = neg_by_raa               # how direct proves ~A: see direct
        self.lines = []
        self.at = {}
        self.memo = {}

    def add(self, f, j):
        if f in self.at:
            return self.at[f]
        self.lines.append((f, j))
        self.at[f] = len(self.lines) - 1
        return self.at[f]

    def f(self, i): return self.lines[i][0]

    def prop(self, k, a, b, c=None):
        c = c if c is not None else a
        return self.add(prop_ax(k, a, b, c), ('prop', k, a, b, c))

    def allE(self, phi, y): return self.add(allE_ax(phi, y), ('allE', phi, y))
    def allD(self, phi, psi): return self.add(allD_ax(phi, psi), ('allD', phi, psi))

    def mp(self, i, j):
        """From A (line i) and A -> B (line j), B."""
        a, ab = self.f(i), self.f(j)
        assert ab[0] == 'imp' and ab[1] == a, 'mp mismatch'
        return self.add(ab[2], ('mp', i, j))

    def gen(self, i): return self.add(All(self.f(i)), ('gen', i))

    # -- propositional
    def template(self, name, *fs):
        """A stored shortest proof, its variables 0, 1, 2 replaced by fs."""
        def conv(t):
            if t[0] == 'v':
                return fs[t[1]] if t[1] < len(fs) else fs[0]
            if t[0] == 'n':
                return Neg(conv(t[1]))
            return Imp(conv(t[1]), conv(t[2]))

        def go(t):
            if t[0] == 'ax':
                a, b, c = (conv(u) for u in t[2])
                return self.prop(t[1], a, b, c)
            return self.mp(go(t[1]), go(t[2]))
        return go(TEMPLATES[name])

    def ident(self, a):
        """A -> A (5 lines)."""
        return self.template('id', a)

    def klift(self, i, g):
        """From X, G -> X."""
        x = self.f(i)
        return self.mp(i, self.prop(0, x, g))

    def sdist(self, i, j):
        """From G -> (X -> Y) and G -> X, G -> Y."""
        gxy, gx = self.f(i), self.f(j)
        g, x, y = gxy[1], gxy[2][1], gxy[2][2]
        assert gx == Imp(g, x)
        return self.mp(j, self.mp(i, self.prop(1, g, x, y)))

    def compose(self, i, j):
        """From X -> Y and Y -> Z, X -> Z."""
        x = self.f(i)[1]
        return self.sdist(self.klift(j, x), i)

    # -- under hypotheses: chain(gs, x) = g1 -> (g2 -> ... -> x)
    def chain_lift(self, i, gs):
        """From X, gs ->* X."""
        for g in reversed(gs):
            i = self.klift(i, g)
        return i

    def chain_mp_thm(self, gs, x, y):
        """(gs ->* (X -> Y)) -> ((gs ->* X) -> (gs ->* Y)); one hypothesis: an S instance."""
        key = ('cmt', tuple(gs), x, y)
        if key in self.memo:
            return self.memo[key]
        if not gs:
            r = self.ident(Imp(x, y))
        elif len(gs) == 1:
            r = self.prop(1, gs[0], x, y)
        else:
            g = gs[0]
            t = self.chain_mp_thm(gs[1:], x, y)
            p, q, rr = chain(gs[1:], Imp(x, y)), chain(gs[1:], x), chain(gs[1:], y)
            a = self.klift(t, g)
            b = self.mp(a, self.prop(1, g, p, Imp(q, rr)))
            r = self.compose(b, self.prop(1, g, q, rr))
        self.memo[key] = r
        return r

    def chain_mp(self, gs, i, j):
        """From gs ->* (X -> Y) and gs ->* X, gs ->* Y."""
        if not gs:
            return self.mp(j, i)
        if len(gs) == 1:
            return self.sdist(i, j)
        f = self.f(i)
        for _ in gs:
            f = f[2]
        x, y = f[1], f[2]
        t = self.chain_mp_thm(gs[1:], x, y)          # under the first hypothesis g:
        a = self.klift(t, gs[0])                     # g -> (P -> (Q -> R))
        return self.sdist(self.sdist(a, i), j)

    def hyp(self, gs, k):
        """gs ->* gs[k]."""
        key = ('hyp', tuple(gs), k)
        if key in self.memo:
            return self.memo[key]
        h, rest = gs[k], gs[k + 1:]
        if not rest:
            cur = self.ident(h)
        else:
            cur = self.prop(0, h, rest[-1])                 # h -> (last -> h)
            inner = Imp(rest[-1], h)
            for g in reversed(rest[:-1]):                   # h -> (g -> (... -> h))
                cur = self.compose(cur, self.prop(0, inner, g))
                inner = Imp(g, inner)
        r = self.chain_lift(cur, gs[:k])
        self.memo[key] = r
        return r

    def all_chain(self, gs, a):
        """forall (gs^ ->* A) -> (gs ->* forall A)."""
        key = ('ac', tuple(gs), a)
        if key in self.memo:
            return self.memo[key]
        if not gs:
            r = self.ident(All(a))
        else:
            h = gs[0]
            rr = chain([lift(g) for g in gs[1:]], a)
            d = self.allD(h, rr)                           # forall(h^ -> R) -> (h -> forall R)
            ih = self.all_chain(gs[1:], a)                  # forall R -> (gs' ->* forall A)
            b, c = All(rr), chain(gs[1:], All(a))
            m = self.mp(self.klift(ih, h), self.prop(1, h, b, c))
            r = self.compose(d, m)
        self.memo[key] = r
        return r

    def gen_chain(self, gs, i):
        """From gs^ ->* A, gs ->* forall A (gs^: gs lifted)."""
        f = self.f(i)
        for _ in gs:
            f = f[2]
        return self.mp(self.gen(i), self.all_chain(gs, f))

    # -- weakening: from S ->* z to T ->* z, S a subsequence of T
    def weaken_thm(self, T, S, z):
        """(S ->* z) -> (T ->* z)."""
        key = ('wk', tuple(T), tuple(S), z)
        if key in self.memo:
            return self.memo[key]
        if T == S:
            r = self.ident(chain(S, z))
        elif S and T[0] == S[0]:
            g, a, b = T[0], chain(S[1:], z), chain(T[1:], z)
            r = self.mp(self.klift(self.weaken_thm(T[1:], S[1:], z), g), self.prop(1, g, a, b))
        else:
            w = self.weaken_thm(T[1:], S, z)
            r = self.compose(w, self.prop(0, chain(T[1:], z), T[0]))
        self.memo[key] = r
        return r

    def weaken(self, T, S, z, line):
        """From S ->* z (line), T ->* z: hypotheses missing in front cost 2 lines each."""
        if T == S:
            return line
        if S and T[0] == S[0]:
            w = self.weaken_thm(T[1:], S[1:], z)
            return self.sdist(self.klift(w, T[0]), line)
        return self.klift(self.weaken(T[1:], S, z, line), T[0])

    # -- classical
    def efq(self, x, y):
        """~X -> (X -> Y) (7 lines)."""
        return self.template('efq', x, y)

    def efq2(self, x, y):
        """X -> (~X -> Y) (15 lines)."""
        return self.template('efq2', x, y)

    def raa(self, gs, i):
        """From gs ->* (~A -> bot), gs ->* A, by (~A -> ~(p -> p)) -> A (11 lines)."""
        f = self.f(i)
        for _ in gs:
            f = f[2]
        a = f[1][1]
        return self.chain_mp(gs, self.chain_lift(self.template('raa_top', a, P0), gs), i)

    def contra(self, gs, i, j):
        """From gs ->* X and gs ->* ~X, gs ->* bot."""
        x = self.f(i)
        for _ in gs:
            x = x[2]
        e = self.chain_lift(self.efq(x, BOT), gs)
        return self.chain_mp(gs, self.chain_mp(gs, e, j), i)

    def close(self, gs, a, b):
        """gs ->* bot, with X = gs[a] and ~X = gs[b]: if one of them is the last hypothesis,
        discharge it directly."""
        n = len(gs) - 1
        if b == n and a < n:                       # gs' ->* (~X -> bot) from X in gs'
            return self.use(gs[:-1], self.efq2(gs[a], BOT), a)
        if a == n and b < n:                       # gs' ->* (X -> bot) from ~X in gs'
            return self.use(gs[:-1], self.efq(gs[a], BOT), b)
        return self.contra(gs, self.hyp(gs, a), self.hyp(gs, b))

    def neg_intro(self, a):
        """(A -> bot) -> ~A: from A -> bot and ~~A, A (dne) and so bot; then reductio."""
        key = ('ni', a)
        if key not in self.memo:
            g = [Imp(a, BOT), Neg(Neg(a))]
            a_bot = self.weaken(g, [g[0]], Imp(a, BOT), self.hyp([g[0]], 0))   # g ->* (A -> bot)
            bot = self.chain_mp(g, a_bot, self.chain_lift(self.dne(a), [g[0]]))
            self.memo[key] = self.raa([g[0]], bot)
        return self.memo[key]

    def conj_intro(self, a, b):
        """A -> (B -> A & B), A & B being ~(A -> ~B): from A, B and A -> ~B a contradiction."""
        key = ('ci', a, b)
        if key not in self.memo:
            g = [a, b, Imp(a, Neg(b))]
            nb = self.chain_mp(g, self.hyp(g, 2), self.hyp(g, 0))     # A, B, A -> ~B |- ~B
            bot = self.contra(g, self.hyp(g, 1), nb)                   # ... |- bot
            ni = self.chain_lift(self.neg_intro(g[2]), g[:2])          # A, B |- (.. -> bot) -> ~..
            self.memo[key] = self.chain_mp(g[:2], ni, bot)
        return self.memo[key]

    def compose3(self, i, j, k):
        return self.compose(self.compose(i, j), k)

    def dne(self, a):
        """~~A -> A (17 lines)."""
        return self.template('dne', a)

    def dni(self, a):
        """A -> ~~A (19 lines)."""
        return self.template('dni', a)

    def nimp_left(self, a, b):
        """~(A -> B) -> A: CP from ~A -> ~~(A -> B)."""
        ab = Imp(a, b)
        pre = self.compose(self.efq(a, b), self.dni(ab))
        return self.mp(pre, self.prop(2, Neg(ab), a))

    def nimp_right(self, a, b):
        """~(A -> B) -> ~B: CP from ~~B -> ~~(A -> B)."""
        ab = Imp(a, b)
        pre = self.compose3(self.dne(b), self.prop(0, b, a), self.dni(ab))
        return self.mp(pre, self.prop(2, Neg(ab), Neg(b)))

    def use(self, gs, lemma, k):
        """From the lemma H -> X and H = gs[k], gs ->* X."""
        if k == len(gs) - 1:                       # gs ->* X is gs' ->* (H -> X)
            return self.chain_lift(lemma, gs[:-1])
        return self.chain_mp(gs, self.chain_lift(lemma, gs), self.hyp(gs, k))

    def contra(self, gs, i, j):
        """From gs ->* X and gs ->* ~X, gs ->* bot."""
        x = self.f(i)
        for _ in gs:
            x = x[2]
        e = self.chain_lift(self.efq(x, BOT), gs)
        return self.chain_mp(gs, self.chain_mp(gs, e, j), i)


# ---------------------------------------------------------------- the tableau

def terms(branch):
    vs = set()
    for f in branch:
        free_vars(f, 0, vs)
    return sorted(vs) or [0]


def refute(branch, budget, done, stats, quant=True):
    """A closed tableau for the branch, or None. `done`: positions of ~forall formulas used."""
    stats['nodes'] += 1
    if stats['nodes'] > stats['limit']:
        raise TimeoutError
    have = {f: i for i, f in enumerate(branch)}
    for i, f in enumerate(branch):
        if Neg(f) in have:
            return ('close', i, have[Neg(f)])
    for i, f in enumerate(branch):
        if f[0] == 'neg' and f[1][0] == 'neg' and f[1][1] not in have:
            c = refute(branch + [f[1][1]], budget, done, stats, quant)
            return c and ('dneg', i, c)
        if f[0] == 'neg' and f[1][0] == 'imp' and (f[1][1] not in have or Neg(f[1][2]) not in have):
            c = refute(branch + [f[1][1], Neg(f[1][2])], budget, done, stats, quant)
            return c and ('nimp', i, c)
    for i, f in enumerate(branch):
        if quant and f[0] == 'neg' and f[1][0] == 'all' and i not in done:
            c = refute([lift(g) for g in branch] + [Neg(f[1][1])], budget, done | {i}, stats)
            return c and ('nall', i, c)
    imps = [i for i, f in enumerate(branch)
            if f[0] == 'imp' and Neg(f[1]) not in have and f[2] not in have]
    # prefer a split with a branch that closes at once (A present, or ~B present)
    imps.sort(key=lambda i: not (branch[i][1] in have or Neg(branch[i][2]) in have))
    for i in imps:
        f = branch[i]
        left = refute(branch + [Neg(f[1])], budget, done, stats, quant)
        if left is None:
            return None
        right = refute(branch + [f[2]], budget, done, stats, quant)
        return right and ('imp', i, left, right)
    if quant and budget > 0:
        new = []
        for i, f in enumerate(branch):
            if f[0] == 'all':
                for t in terms(branch):
                    g = instantiate(f[1], t)
                    if g not in have and g not in [n[2] for n in new]:
                        new.append((i, t, g))
        if new:
            c = refute(branch + [n[2] for n in new], budget - 1, done, stats)
            return c and ('round', new, c)
    return None


def needs(node, n, memo, keep_nall=False):
    """The positions (below n, the branch length) of the formulas the closed tableau uses. With
    keep_nall a ~forall step counts as used even when its witness is not (the skeleton needs
    that: its parent tautology uses the generalized lemma against ~forall A)."""
    key = (id(node), n, keep_nall)
    if key in memo:
        return memo[key]
    k = node[0]
    if k == 'close':
        r = {node[1], node[2]}
    elif k == 'dneg':
        c = needs(node[2], n + 1, memo, keep_nall)
        r = c if n not in c else (c - {n}) | {node[1]}
    elif k == 'nall':
        c = needs(node[2], n + 1, memo, keep_nall)
        r = (c - {n}) | {node[1]} if keep_nall or n in c else c
    elif k == 'nimp':
        c = needs(node[2], n + 2, memo, keep_nall)
        r = c if not c & {n, n + 1} else (c - {n, n + 1}) | {node[1]}
    elif k == 'imp':
        left = needs(node[2], n + 1, memo, keep_nall)
        right = needs(node[3], n + 1, memo, keep_nall)
        if n not in left:
            r = left
        elif n not in right:
            r = right
        else:
            r = (left | right) - {n} | {node[1]}
    else:                                                    # round
        m = len(node[1])
        c = needs(node[2], n + m, memo, keep_nall)
        used = [q for q in range(m) if n + q in c]
        r = (c - set(range(n, n + m))) | {node[1][q][0] for q in used}
    memo[key] = r
    return r


def translate(D, branch, node, memo):
    """(line, ctx): the line proves gs ->* bot for gs the branch's formulas at the positions
    ctx, exactly those the closed tableau below uses."""
    n = len(branch)
    ctx = sorted(needs(node, n, memo))
    gs = [branch[p] for p in ctx]
    at = {p: q for q, p in enumerate(ctx)}
    k = node[0]

    def child(br, nd, new):
        """The child's refutation, weakened to gs followed by the new formulas it uses."""
        line, c = translate(D, br, nd, memo)
        used = [p for p in new if p in c]
        T = [br[p] for p in ctx] + [br[p] for p in used]
        return D.weaken(T, [br[p] for p in c], BOT, line), used

    if k == 'close':
        return D.close(gs, at[node[1]], at[node[2]]), ctx
    if k == 'dneg':
        a = branch[node[1]][1][1]
        if n not in needs(node[2], n + 1, memo):
            return translate(D, branch + [a], node[2], memo)
        line, _ = child(branch + [a], node[2], [n])                  # gs ->* (A -> bot)
        return D.chain_mp(gs, line, D.use(gs, D.dne(a), at[node[1]])), ctx
    if k == 'nimp':
        a, b = branch[node[1]][1][1], branch[node[1]][1][2]
        if not needs(node[2], n + 2, memo) & {n, n + 1}:
            return translate(D, branch + [a, Neg(b)], node[2], memo)
        if D.nimp_by_raa:                            # gs, A ->* (~B -> bot) gives gs ->* (A -> B)
            line, used = translate(D, branch + [a, Neg(b)], node[2], memo)
            br = branch + [a, Neg(b)]
            line = D.weaken(gs + [a, Neg(b)], [br[p] for p in used], BOT, line)
            return D.contra(gs, D.raa(gs + [a], line), D.hyp(gs, at[node[1]])), ctx
        line, used = child(branch + [a, Neg(b)], node[2], [n, n + 1])
        if n in used:                                # gs ->* (A -> ...): discharge A first
            line = D.chain_mp(gs, line, D.use(gs, D.nimp_left(a, b), at[node[1]]))
        if n + 1 in used:
            line = D.chain_mp(gs, line, D.use(gs, D.nimp_right(a, b), at[node[1]]))
        return line, ctx
    if k == 'imp':
        a, b = branch[node[1]][1], branch[node[1]][2]
        if n not in needs(node[2], n + 1, memo):
            return translate(D, branch + [Neg(a)], node[2], memo)
        if n not in needs(node[3], n + 1, memo):
            return translate(D, branch + [b], node[3], memo)
        if node[2][0] == 'close' and a in gs:        # ~A closes against A: modus ponens
            a_ = D.hyp(gs, gs.index(a))
        else:
            left, _ = child(branch + [Neg(a)], node[2], [n])        # gs ->* (~A -> bot)
            a_ = D.raa(gs, left)
        b_ = D.chain_mp(gs, D.hyp(gs, at[node[1]]), a_)              # gs ->* B
        if node[3][0] == 'close' and Neg(b) in gs:   # B closes against ~B
            return D.contra(gs, b_, D.hyp(gs, gs.index(Neg(b)))), ctx
        right, _ = child(branch + [b], node[3], [n])                # gs ->* (B -> bot)
        return D.chain_mp(gs, right, b_), ctx
    if k == 'nall':
        a = branch[node[1]][1][1]
        lifted = [lift(g) for g in branch]
        line, _ = child(lifted + [Neg(a)], node[2], [n])
        if n not in needs(node[2], n + 1, memo):     # the witness is unused: gs^ ->* bot
            all_bot = D.gen_chain(gs, line)                          # gs ->* forall bot
            e = D.chain_lift(D.allE(BOT, 0), gs)                     # forall bot -> bot
            return D.chain_mp(gs, e, all_bot), ctx
        all_a = D.gen_chain(gs, D.raa([lift(g) for g in gs], line))  # gs ->* forall A
        return D.contra(gs, all_a, D.hyp(gs, at[node[1]])), ctx
    if k == 'round':
        new, nd = node[1], node[2]
        m = len(new)
        line, used = child(branch + [x[2] for x in new], nd, list(range(n, n + m)))
        used = [p - n for p in used]
        for r in reversed(range(len(used))):                           # discharge the instances
            cx = gs + [new[q][2] for q in used[:r]]
            i, t, g = new[used[r]]
            e = D.chain_mp(cx, D.chain_lift(D.allE(branch[i][1], t), cx), D.hyp(cx, at[i]))
            line = D.chain_mp(cx, line, e)
        return line, ctx
    raise ValueError(k)


def match(pat, goal, k, d=0, binds=None):
    """Bindings of the k outer quantifiers of a pattern (their variables are, at depth d inside
    it, d .. d + k - 1) that make it equal to goal, or None."""
    if binds is None:
        binds = {}
    if pat[0] != goal[0]:
        return None
    t = pat[0]
    if t == 'atom':
        if pat[1] != goal[1] or len(pat[2]) != len(goal[2]):
            return None
        for x, y in zip(pat[2], goal[2]):
            if x < d:
                ok = y == x
            elif x < d + k:                       # a quantified variable: bind it
                if y < d:
                    return None
                ok = binds.setdefault(x - d, y - d) == y - d
            else:
                ok = y == x - k
            if not ok:
                return None
        return binds
    if t == 'neg':
        return match(pat[1], goal[1], k, d, binds)
    if t == 'imp':
        return (match(pat[1], goal[1], k, d, binds) is not None and
                match(pat[2], goal[2], k, d, binds) is not None) and binds or None
    return match(pat[1], goal[1], k, d + 1, binds)


def instances(D, gs, i, terms_):
    """(line, formula) for every instance of the hypothesis gs[i] = forall ... body with the
    given terms (for its leading quantifiers, outermost first)."""
    line, f = D.hyp(gs, i), gs[i]
    for t in terms_:
        line = D.chain_mp(gs, D.chain_lift(D.allE(f[1], t), gs), line)
        f = instantiate(f[1], t)
    return line, f


def instantiate_line(D, gs, line, f, ts):
    """Instantiate the leading quantifiers of the formula f (proved by line under gs)."""
    for t in ts:
        line = D.chain_mp(gs, D.chain_lift(D.allE(f[1], t), gs), line)
        f = instantiate(f[1], t)
    return line, f


def views(body):
    """What a hypothesis says: itself; for ~(A -> B) also A and ~B; for ~~A also A; again for
    those. Each with the steps that get it: 'nl', 'nr', 'dne'."""
    yield body, ()
    if body[0] == 'neg' and body[1][0] == 'imp':
        for v, st in views(body[1][1]):
            yield v, ('nl',) + st
        for v, st in views(Neg(body[1][2])):
            yield v, ('nr',) + st
    if body[0] == 'neg' and body[1][0] == 'neg':
        for v, st in views(body[1][1]):
            yield v, ('dne',) + st


def apply_steps(D, gs, line, f, steps):
    for st in steps:
        if st == 'nl':
            lemma, f = D.nimp_left(f[1][1], f[1][2]), f[1][1]
        elif st == 'nr':
            lemma, f = D.nimp_right(f[1][1], f[1][2]), Neg(f[1][2])
        else:
            lemma, f = D.dne(f[1][1]), f[1][1]
        line = D.chain_mp(gs, D.chain_lift(lemma, gs), line)
    return line, f


def strip_all(h, quant=True):
    k = 0
    while quant and h[0] == 'all':
        k, h = k + 1, h[1]
    return k, h


def direct(D, gs, goal, depth):
    """A short proof of gs ->* goal by backward chaining, or None: use a hypothesis (or what it
    says: views), or one whose instance A1 -> ... -> Am -> goal has premises proved the same way;
    ~A by refuting A (or, with D.neg_by_raa, ~~A); bot from X and an instance ~X; an atom, last,
    by reductio. D.why records, for each line returned, how it was found (for explain_direct)."""
    def ret(line, node):
        # A -> B under gs is B under gs + [A]: key both. Keep the FIRST way a line was found: a
        # line found again later (lines are shared) may be found from itself, a loop; the first
        # way only uses lines recorded before it, so the records stay well-founded.
        D.why.setdefault((line, len(gs)), node)
        return line
    if goal in gs:
        return ret(D.hyp(gs, gs.index(goal)), ('hyp', goal))
    if goal[0] == 'imp':
        r = direct(D, gs + [goal[1]], goal[2], depth)
        return r if r is None else ret(r, ('assume', goal[1], r, goal))
    if goal[0] == 'all' and D.quant:
        r = direct(D, [lift(g) for g in gs], goal[1], depth)
        return r if r is None else ret(D.gen_chain(gs, r), ('arb', r, goal))
    if depth == 0:
        return None
    if goal == BOT:            # a contradiction: X and an instance A1 -> ... -> Am -> ~X
        cands = terms(gs)
        for i, h in enumerate(gs):
            k, body = strip_all(h, D.quant)
            for v, steps in views(body):
                k2, vb = strip_all(v, D.quant)
                m, c = 0, vb
                while c[0] == 'imp':
                    m, c = m + 1, c[2]
                if c[0] != 'neg':
                    continue
                for ts in itertools.product(cands, repeat=k + k2):
                    line, f = instances(D, gs, i, ts[:k])
                    line, f = apply_steps(D, gs, line, f, steps)
                    line, f = instantiate_line(D, gs, line, f, ts[k:])
                    inst, subs = f, []
                    for _ in range(m):
                        sub = direct(D, gs, f[1], depth - 1)
                        if sub is None:
                            break
                        subs.append(sub)
                        line, f = D.chain_mp(gs, line, sub), f[2]
                    else:
                        sub = direct(D, gs, f[1], depth - 1)
                        if sub is not None:
                            return ret(D.contra(gs, sub, line),
                                       ('contra', h, list(ts), inst, subs, f, sub))
        return None
    if goal[0] == 'neg' and goal[1][0] == 'imp' and goal[1][2][0] == 'neg':   # A & B
        a, b = goal[1][1], goal[1][2][1]
        ra = direct(D, gs, a, depth)
        rb = direct(D, gs, b, depth) if ra is not None else None
        if rb is not None:
            ci = D.chain_lift(D.conj_intro(a, b), gs)
            return ret(D.chain_mp(gs, D.chain_mp(gs, ci, ra), rb), ('conj', ra, rb, goal))
    if goal[0] == 'neg':
        if D.neg_by_raa:
            r = direct(D, gs + [Neg(goal)], BOT, depth)
            if r is not None:
                return ret(D.raa(gs, r), ('raa', Neg(goal), r, goal))
        else:
            r = direct(D, gs + [goal[1]], BOT, depth)
            if r is not None:
                return ret(D.chain_mp(gs, D.chain_lift(D.neg_intro(goal[1]), gs), r),
                           ('raa', goal[1], r, goal))
    for i, h in enumerate(gs):
        k, body = strip_all(h, D.quant)
        for view, steps in views(body):
            k2, vb = strip_all(view, D.quant)        # a view may be quantified itself
            K = k + k2
            prem, concl = [], vb
            while True:
                b = match(concl, goal, K)
                if b is not None:
                    free_ = [j for j in range(K) if K - 1 - j not in b]   # not fixed by the goal
                    cands = terms(gs + [goal]) if free_ else [0]
                    for choice in itertools.product(cands, repeat=len(free_)):
                        pick = dict(zip(free_, choice))
                        ts = [b[K - 1 - j] if K - 1 - j in b else pick[j] for j in range(K)]
                        line, f = instances(D, gs, i, ts[:k])
                        line, f = apply_steps(D, gs, line, f, steps)
                        line, f = instantiate_line(D, gs, line, f, ts[k:])
                        inst, subs, ok = f, [], True
                        for _ in prem:
                            sub = direct(D, gs, f[1], depth - 1)
                            if sub is None:
                                ok = False
                                break
                            subs.append(sub)
                            line = D.chain_mp(gs, line, sub)
                            f = f[2]
                        if ok and f == goal:
                            return ret(line, ('use', h, view if steps else None, ts, inst,
                                              subs, goal))
                if concl[0] != 'imp':
                    break
                prem.append(concl[1])
                concl = concl[2]
    if goal[0] == 'atom':                          # reductio: refute ~goal
        r = direct(D, gs + [Neg(goal)], BOT, depth - 1)
        if r is not None:
            return ret(D.raa(gs, r), ('raa', Neg(goal), r, goal))
    return None


# ---------------------------------------------------------------- skeleton + tautology

def prime_vars(fs):
    """Number the atoms and forall-formulas (the propositional letters) of the formulas."""
    ids = {}
    def go(f):
        if f[0] == 'neg':
            go(f[1])
        elif f[0] == 'imp':
            go(f[1])
            go(f[2])
        elif f not in ids:
            ids[f] = len(ids)
    for f in fs:
        go(f)
    return ids


def to_prop(f, ids):
    if f[0] == 'neg':
        return ('not', to_prop(f[1], ids))
    if f[0] == 'imp':
        return ('imp', to_prop(f[1], ids), to_prop(f[2], ids))
    return ('v', ids[f])


def from_prop(f, back):
    if f[0] == 'v':
        return back[f[1]]
    if f[0] == 'not':
        return Neg(from_prop(f[1], back))
    return Imp(from_prop(f[1], back), from_prop(f[2], back))


def taut_proof(D, t, optimise=True, max_menu=100):
    """A line proving the propositional tautology t (atoms and forall-formulas as letters):
    the shorter of the propositional tableau's proof and the direct prover's, which Knuth's
    search over its own building blocks (tools/proof_search.py) then shortens."""
    gs, goal = [], t
    while goal[0] == 'imp':
        gs.append(goal[1])
        goal = goal[2]
    start = gs + [Neg(goal)]
    tree = refute(start, 0, frozenset(), {'nodes': 0, 'limit': 10 ** 6}, quant=False)
    assert tree, 'not a tautology'
    P = Deriv(quant=False)
    line, ctx = translate(P, start, tree, {})
    line = P.weaken(start, [start[p] for p in ctx], BOT, line)
    line = P.raa(gs, line)
    lines = prune(P.lines, line)
    bases = [lines]
    for mode in (False, True):
        Q = Deriv(neg_by_raa=mode, quant=False)
        r = direct(Q, [], t, 3)
        if r is not None:
            cand = prune(Q.lines, r)
            bases.append(cand)
            if len(cand) < len(lines):
                lines = cand
    if optimise:
        import proof_search as PS
        ids = prime_vars([f for b in bases for f, _ in b])
        back = {v: f for f, v in ids.items()}
        blocks = lambda ls: {to_prop(x, ids) for _, j in ls if j[0] == 'prop' for x in j[2:]}
        menu = sorted(set().union(*(blocks(b) for b in bases)))     # all base proofs' blocks
        if len(menu) > max_menu:
            menu = sorted(blocks(lines))                              # else the shortest one's
        if len(menu) <= max_menu:
            size, how, _ = PS.search(to_prop(t, ids), menu)
            if size is not None and size < len(lines):
                lines = []
                for f, j in PS.linearise(to_prop(t, ids), how):
                    if j[0] == 'ax':
                        lines.append((from_prop(f, back), ('prop', PS.LEAN_SCHEMA[j[1]],
                                      from_prop(j[2], back), from_prop(j[3], back),
                                      from_prop(j[4], back))))
                    else:
                        lines.append((from_prop(f, back), j))
    # copy into D
    at = []
    for f, j in lines:
        if j[0] == 'prop':
            at.append(D.prop(j[1], j[2], j[3], j[4]))
        else:
            at.append(D.mp(at[j[1]], at[j[2]]))
    assert D.f(at[-1]) == t
    return at[-1]


def skeleton(D, branch, node, memo, conclusion):
    """A line proving gs ->* conclusion, gs the formulas the closed tableau uses (all of the
    branch but its last formula, ~conclusion): its first-order steps become facts (forall
    instances: one axiom each; witnesses: lemmas, generalized), and the rest one tautology."""
    n = len(branch)
    ctx = sorted(p for p in needs(node, n, memo, True) if p < n - 1)
    gs = [branch[p] for p in ctx]
    facts = []

    def collect(br, nd):
        k = nd[0]
        m = len(br)
        if k == 'close':
            return
        if k == 'dneg':
            collect(br + [br[nd[1]][1][1]], nd[2])
        elif k == 'nimp':
            f = br[nd[1]][1]
            collect(br + [f[1], Neg(f[2])], nd[2])
        elif k == 'imp':
            f = br[nd[1]]
            if m not in needs(nd[2], m + 1, memo, True):
                collect(br + [Neg(f[1])], nd[2])
            elif m not in needs(nd[3], m + 1, memo, True):
                collect(br + [f[2]], nd[3])
            else:
                collect(br + [Neg(f[1])], nd[2])
                collect(br + [f[2]], nd[3])
        elif k == 'round':
            c = needs(nd[2], m + len(nd[1]), memo, True)
            for q, (i, t, g) in enumerate(nd[1]):
                if m + q in c:
                    facts.append(D.allE(br[i][1], t))
            collect(br + [x[2] for x in nd[1]], nd[2])
        elif k == 'nall':
            a = br[nd[1]][1][1]
            lifted = [lift(g) for g in br] + [Neg(a)]
            used = sorted(p for p in needs(nd[2], m + 1, memo, True) if p < m)
            sub = skeleton(D, lifted, nd[2], memo, a)              # gs^ ->* A
            facts.append(D.gen_chain([br[p] for p in used], sub))   # gs ->* forall A
    collect(branch, node)
    t = chain([D.f(i) for i in facts], chain(gs, conclusion))
    line = taut_proof(D, t)
    for i in facts:
        line = D.mp(i, line)
    return line


def goal_frames(phi):
    """Strip the goal's leading -> and forall: to prove A -> B, assume A and prove B (free: the
    chain is the formula); to prove forall A, prove A over the lifted hypotheses, then
    generalize. Returns the hypotheses, the remaining goal, and the contexts to generalize at."""
    gs, gens = [], []
    goal = phi
    while goal[0] in ('imp', 'all'):
        if goal[0] == 'imp':
            gs.append(goal[1])
            goal = goal[2]
        else:
            gens.append(list(gs))
            gs = [lift(g) for g in gs]
            goal = goal[1]
    return gs, goal, gens


def prove(phi, max_rounds=6, limit=200000):
    """A derivation of phi (list of (formula, justification)), or None."""
    stats = {'nodes': 0, 'limit': limit}
    best = None
    for mode in (False, True):                      # backward chaining: short when it works
        D = Deriv(neg_by_raa=mode)
        r = direct(D, [], phi, 3)
        if r is not None:
            lines = prune(D.lines, r)
            if best is None or len(lines) < len(best):
                best = lines
                stats['route'] = 'backward chaining'
                stats['direct'] = (D, r)
    gs, goal, gens = goal_frames(phi)
    start = gs + [Neg(goal)]
    stats['start'] = start
    tree = None
    try:
        for budget in range(max_rounds + 1):
            tree = refute(start, budget, frozenset(), stats)
            if tree:
                break
    except TimeoutError:
        return best, stats
    if not tree:
        return best, stats
    stats['tree'] = tree
    try:                                           # skeleton + tautology, when worth it
        if best is not None and len(best) <= 60:
            raise StopIteration
        D = Deriv()
        line = skeleton(D, start, tree, {}, goal)
        for outer in reversed(gens):
            line = D.gen_chain(outer, line)
        lines = prune(D.lines, line)
        stats['skeleton'] = len(lines)
        if best is None or len(lines) < len(best):
            best = lines
            stats['route'] = 'skeleton + tautologies'
    except StopIteration:
        stats['skeleton'] = 'skipped'
    except (AssertionError, RecursionError) as e:
        stats['skeleton'] = f'failed: {e}'
    for mode in (True, False):                     # two ways to use ~(A -> B): keep the shorter
        D = Deriv(nimp_by_raa=mode)
        line, ctx = translate(D, start, tree, {})
        line = D.weaken(start, [start[p] for p in ctx], BOT, line)  # gs ->* (~goal -> bot)
        line = D.raa(gs, line)                                       # gs ->* goal
        for outer in reversed(gens):                                 # generalize, innermost first
            line = D.gen_chain(outer, line)
        assert D.f(line) == phi
        lines = prune(D.lines, line)
        assert check(lines) is None, 'the tableau translation fails the check'
        stats['tableau_lines'] = min(stats.get('tableau_lines', len(lines)), len(lines))
        if best is None or len(lines) < len(best):
            best = lines
            stats['route'] = 'tableau'
    return best, stats


def prune(lines, top):
    need, stack = set(), [top]
    while stack:
        n = stack.pop()
        if n in need:
            continue
        need.add(n)
        j = lines[n][1]
        if j[0] == 'mp':
            stack += [j[1], j[2]]
        elif j[0] == 'gen':
            stack.append(j[1])
    order = sorted(need)
    new = {old: k for k, old in enumerate(order)}
    out = []
    for old in order:
        f, j = lines[old]
        if j[0] == 'mp':
            j = ('mp', new[j[1]], new[j[2]])
        elif j[0] == 'gen':
            j = ('gen', new[j[1]])
        out.append((f, j))
    return out


# ---------------------------------------------------------------- syntax

TOKEN = re.compile(r'\s*(<->|->|forall|exists|[A-Za-z_][A-Za-z_0-9]*|[~&|().,])')


class Parser:
    def __init__(self, text):
        self.toks = []
        pos = 0
        text = text.strip()
        while pos < len(text):
            m = TOKEN.match(text, pos)
            if not m:
                raise SyntaxError('cannot read: ' + text[pos:])
            self.toks.append(m.group(1))
            pos = m.end()
        self.i = 0
        self.rels = {}
        self.free = []

    def peek(self): return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, t=None):
        tok = self.peek()
        if t is not None and tok != t:
            raise SyntaxError(f'expected {t}, got {tok}')
        self.i += 1
        return tok

    def formula(self, bound):
        a = self.disj(bound)
        if self.peek() == '->':
            self.take()
            return Imp(a, self.formula(bound))
        if self.peek() == '<->':
            self.take()
            b = self.formula(bound)
            return Neg(Imp(Imp(a, b), Neg(Imp(b, a))))
        return a

    def disj(self, bound):
        a = self.conj(bound)
        while self.peek() == '|':
            self.take()
            a = Imp(Neg(a), self.conj(bound))
        return a

    def conj(self, bound):
        a = self.unary(bound)
        while self.peek() == '&':
            self.take()
            a = Neg(Imp(a, Neg(self.unary(bound))))
        return a

    def unary(self, bound):
        t = self.peek()
        if t == '~':
            self.take()
            return Neg(self.unary(bound))
        if t in ('forall', 'exists'):
            self.take()
            v = self.take()
            self.take('.')
            body = self.formula([v] + bound)
            return All(body) if t == 'forall' else Neg(All(Neg(body)))
        if t == '(':
            self.take()
            a = self.formula(bound)
            self.take(')')
            return a
        name = self.take()
        if name not in self.rels:
            self.rels[name] = len(self.rels) + 1
        xs = []
        if self.peek() == '(':
            self.take()
            while True:
                xs.append(self.var(self.take(), bound))
                if self.peek() == ',':
                    self.take()
                    continue
                self.take(')')
                break
        return Atom(self.rels[name], xs)

    def var(self, v, bound):
        if v in bound:
            return bound.index(v)
        if v not in self.free:
            self.free.append(v)
        return len(bound) + self.free.index(v)


def parse(text, with_free=False):
    p = Parser(text)
    f = p.formula([])
    if p.peek() is not None:
        raise SyntaxError('unexpected ' + p.peek())
    return (f, p.rels, p.free) if with_free else (f, p.rels)


def show(f, names=None, depth=0, rels=None):
    """f with named variables: bound x0, x1, ... by depth, free v0, v1, ..."""
    inv = {v: k for k, v in (rels or {}).items()}
    def var(x, d):
        return f'x{d - 1 - x}' if x < d else f'v{x - d}'
    def go(f, d):
        t = f[0]
        if t == 'atom':
            n = inv.get(f[1], f'R{f[1]}')
            return n + ('(' + ', '.join(var(x, d) for x in f[2]) + ')' if f[2] else '')
        if t == 'neg':
            if f[1][0] == 'all' and f[1][1][0] == 'neg':
                return f'(exists x{d}. {go(f[1][1][1], d + 1)})'
            return '~' + go(f[1], d)
        if t == 'imp':
            return f'({go(f[1], d)} -> {go(f[2], d)})'
        return f'(forall x{d}. {go(f[1], d + 1)})'
    return go(f, depth)


# ---------------------------------------------------------------- a proof for people

BOUND = ['x', 'y', 'z', 'u', 'w', 's', 't']
WITNESS = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'k', 'm', 'n']


def pretty(f, env, rels):
    """f with names: free variable i is env[i]; bound variables x, y, z, ...; ~forall~ as exists,
    ~(A -> ~B) as A and B (A <-> B when they are converse implications)."""
    inv = {v: k for k, v in (rels or {}).items()}

    def var(i, bound):
        if i < len(bound):
            return bound[i]
        i -= len(bound)
        return env[i] if i < len(env) else f'v{i}'

    def fresh(bound):
        for b in BOUND:
            if b not in bound and b not in env:
                return b
        return f'x{len(bound)}'

    def binary(g):                 # shown with a binary connective at the top
        if g[0] == 'imp':
            return True
        return g[0] == 'neg' and g[1][0] == 'imp' and g[1][2][0] == 'neg'

    def iff(g):                    # shown as A <-> B
        if not (g[0] == 'neg' and g[1][0] == 'imp' and g[1][2][0] == 'neg'):
            return False
        a, b = g[1][1], g[1][2][1]
        return a[0] == 'imp' and b[0] == 'imp' and a[1] == b[2] and a[2] == b[1]

    def body(g, bound):            # a quantifier's body: bracketed if binary
        return go(g, bound, not binary(g))

    def go(f, bound, top=False):
        t = f[0]
        if t == 'atom':
            n = inv.get(f[1], f'R{f[1]}')
            return n + ('(' + ', '.join(var(x, bound) for x in f[2]) + ')' if f[2] else '')
        if t == 'neg':
            g = f[1]
            if g[0] == 'all' and g[1][0] == 'neg':
                v = fresh(bound)
                r = f'∃{v} {body(g[1][1], [v] + bound)}'
                return r if top else f'({r})'
            if g[0] == 'imp' and g[2][0] == 'neg':
                a, b = g[1], g[2][1]
                if a[0] == 'imp' and b[0] == 'imp' and a[1] == b[2] and a[2] == b[1]:
                    r = f'{go(a[1], bound)} ↔ {go(a[2], bound)}'
                else:
                    r = f'{go(a, bound)} ∧ {go(b, bound)}'
                return r if top else f'({r})'
            return '¬' + go(g, bound, g[0] == 'all')
        if t == 'imp':             # A -> B -> C and A -> B & C need no brackets; A -> (B <-> C) does
            r = f'{go(f[1], bound)} → {go(f[2], bound, not iff(f[2]))}'
            return r if top else f'({r})'
        v = fresh(bound)
        r = f'∀{v} {body(f[1], [v] + bound)}'
        return r if top else f'({r})'
    return go(f, [], True)


class Elem:
    """An element of a readable proof. It gets its name when the text first mentions it, so
    elements the text never mentions use up no names, and the two cases of a split can reuse
    the same names."""
    __slots__ = ('name',)

    def __init__(self, name=None):
        self.name = name


def free_vars(f, depth=0, acc=None):
    """The free de Bruijn indices of f, as indices at the top level."""
    acc = set() if acc is None else acc
    t = f[0]
    if t == 'atom':
        acc.update(v - depth for v in f[2] if v >= depth)
    elif t == 'neg':
        free_vars(f[1], depth, acc)
    elif t == 'imp':
        free_vars(f[1], depth, acc)
        free_vars(f[2], depth, acc)
    else:
        free_vars(f[1], depth + 1, acc)
    return acc


def name_elem(e, env):
    """e's name, choosing one now if it has none: the first not taken by an element in env (the
    elements the text can still mention here)."""
    if e.name is None:
        used = {x.name for x in env if x.name is not None}
        e.name = next((w for w in WITNESS if w not in used), None) or \
            next(f'a{i}' for i in itertools.count(1) if f'a{i}' not in used)
    return e.name


def pretty_env(f, env, rels):
    """pretty, naming the elements of env that f mentions."""
    for i in free_vars(f):
        if i < len(env):
            name_elem(env[i], env)
    return pretty(f, [x.name or '?' for x in env], rels)


def explain(phi, stats, rels, free=()):
    """The search's tableau as a proof by contradiction, for people."""
    out = []
    env = [Elem(w) for w in free]

    def new_elem(env):
        e = Elem()
        name_elem(e, env)
        return e

    P = lambda f, e: pretty_env(f, e, rels)
    goal = phi
    while goal[0] in ('imp', 'all'):                 # the goal's leading -> and forall
        if goal[0] == 'imp':
            out.append(f'Assume {P(goal[1], env)}.')
            goal = goal[2]
        else:
            w = new_elem(env)
            env = [w] + env
            out.append(f'Let {w.name} be arbitrary.')
            goal = goal[1]
    start = stats['start']
    quiet = set()                  # positions whose ~~ removal is already said
    if goal[0] == 'neg' and goal[1][0] == 'imp' and goal[1][2][0] == 'neg':   # a conjunction
        out.append(f'We show {P(goal, env)}. Suppose not: not both '
                   f'{P(goal[1][1], env)} and {P(goal[1][2][1], env)}.')
        quiet.add(len(start) - 1)
    elif goal[0] == 'neg':
        out.append(f'We show {P(goal, env)}. Suppose {P(goal[1], env)}.')
        quiet.add(len(start) - 1)
    else:
        out.append(f'We show {P(goal, env)}. Suppose not: {P(Neg(goal), env)}.')
    memo = {}

    def say(ind, text):
        out.append('  ' * ind + text)

    def shown(f):                  # what a formula says, ~~A read as A
        return f[1][1] if f[0] == 'neg' and f[1][0] == 'neg' else f

    def denial(a, env):            # ~A in words: ~(X and Y) as "not both X and Y"
        if a[0] == 'neg' and a[1][0] == 'imp' and a[1][2][0] == 'neg':
            return f'not both {P(a[1][1], env)} and {P(a[1][2][1], env)}'
        return P(shown(Neg(a)), env)

    def walk(branch, node, env, ind, quiet):
        n = len(branch)
        k = node[0]
        if k == 'close':
            older = branch[min(node[1], node[2])]
            say(ind, f'This contradicts {P(shown(older), env)}.')
            return
        if k == 'dneg':
            a = branch[node[1]][1][1]
            if n in needs(node[2], n + 1, memo) and node[1] not in quiet:
                say(ind, f'So {P(a, env)}.')
            return walk(branch + [a], node[2], env, ind, quiet)
        if k == 'nimp':
            f = branch[node[1]]
            a, b = f[1][1], f[1][2]
            c = needs(node[2], n + 2, memo)
            got = [P(shown(x), env) for p, x in ((n, a), (n + 1, Neg(b))) if p in c]
            if got:
                say(ind, f'From {P(f, env)}: ' + ' and '.join(got) + '.')
            return walk(branch + [a, Neg(b)], node[2], env, ind, quiet | {n + 1})
        if k == 'imp':
            f = branch[node[1]]
            a, b = f[1], f[2]
            na = shown(Neg(a))
            if n not in needs(node[2], n + 1, memo):
                return walk(branch + [Neg(a)], node[2], env, ind, quiet)
            if n not in needs(node[3], n + 1, memo):
                return walk(branch + [b], node[3], env, ind, quiet)
            if na == b:                              # either way B
                say(ind, f'By {P(f, env)}, {P(b, env)} either way.')
                return walk(branch + [b], node[3], env, ind, quiet)
            if node[2][0] == 'close':                # ~A is refuted at once: modus ponens
                say(ind, f'From {P(a, env)} and {P(f, env)}: {P(b, env)}.')
                return walk(branch + [b], node[3], env, ind, quiet)
            if node[3][0] == 'close':                # B is refuted at once: modus tollens
                say(ind, f'From {P(shown(Neg(b)), env)} and {P(f, env)}: {denial(a, env)}.')
                return walk(branch + [Neg(a)], node[2], env, ind, quiet | {n})
            say(ind, f'By {P(f, env)}, {denial(a, env)} or {P(b, env)}.')
            say(ind, f'Case {denial(a, env)}:')
            walk(branch + [Neg(a)], node[2], env, ind + 1, quiet | {n})
            say(ind, f'Case {P(b, env)}:')
            walk(branch + [b], node[3], env, ind + 1, quiet)
            return
        if k == 'nall':
            f = branch[node[1]]
            w = Elem()                 # named when first mentioned
            env2 = [w] + env
            if n not in needs(node[2], n + 1, memo):   # the witness is not used: say nothing
                return walk([lift(g) for g in branch] + [Neg(f[1][1])], node[2], env2, ind,
                            quiet)
            name_elem(w, env2)
            say(ind, f'From {P(f, env)}, take {w.name} with {P(shown(Neg(f[1][1])), env2)}.')
            return walk([lift(g) for g in branch] + [Neg(f[1][1])], node[2], env2, ind,
                        quiet | {n})
        if k == 'round':
            new, child = node[1], node[2]
            c = needs(child, n + len(new), memo)
            env2 = list(env)
            for q, (i, t, g) in enumerate(new):
                while t >= len(env2):
                    env2.append(Elem())
                if n + q in c:
                    fresh_ = env2[t].name is None      # not mentioned before: any element
                    name_elem(env2[t], env2)
                    where = f'an arbitrary {env2[t].name}' if fresh_ else env2[t].name
                    say(ind, f'Taking {where} in {P(branch[i], env2)}: {P(g, env2)}.')
            return walk(branch + [x[2] for x in new], child, env2, ind, quiet)

    walk(start, stats['tree'], env, 0, frozenset(quiet))
    out.append(f'This proves {pretty(phi, list(free), rels)}.')
    return out


def explain_direct(phi, stats, rels, free=()):
    """A backward-chaining proof (direct), for people: assumptions, arbitrary elements, the parts
    of a conjunction, which hypothesis gives each step and from what, contradictions."""
    D, top = stats['direct']
    out = []
    used_names = set(free)

    def new_name():
        for w in WITNESS:
            if w not in used_names:
                used_names.add(w)
                return w
        w = f'a{len(used_names)}'
        used_names.add(w)
        return w

    P = lambda f, e: pretty(f, e, rels)

    def say(ind, text):
        out.append('  ' * ind + text)

    def names(ts, env):            # new elements get a name here (env grows in place)
        out_ = []
        for t in ts:
            fresh = t >= len(env)
            while t >= len(env):
                env.append(new_name())
            out_.append(f'an arbitrary {env[t]}' if fresh else env[t])
        return ', '.join(out_)

    def goal_of(line, n):
        node = D.why[(line, n)]
        return node[1] if node[0] == 'hyp' else node[-1]

    onpath = set()             # a loop in D.why would print forever: fail at once instead

    def go(line, n, env, ind):
        assert (line, n) not in onpath, f'loop in the proof records at line {line}'
        onpath.add((line, n))
        try:
            go_(line, n, env, ind)
        finally:
            onpath.discard((line, n))

    def go_(line, n, env, ind):
        node = D.why[(line, n)]
        k = node[0]
        if k == 'hyp':
            return
        if k == 'assume':
            say(ind, f'Assume {P(node[1], env)}.')
            return go(node[2], n + 1, env, ind)
        if k == 'arb':
            w = new_name()
            say(ind, f'Let {w} be arbitrary.')
            return go(node[1], n, [w] + list(env), ind)
        if k == 'conj':
            g = node[3]
            parts = [(node[1], g[1][1]), (node[2], g[1][2][1])]
            assumed = [D.why[(x, n)][0] == 'hyp' for x, _ in parts]
            if all(assumed):
                say(ind, f'Both {P(parts[0][1], env)} and {P(parts[1][1], env)} are assumed.')
                return
            say(ind, f'We show {P(parts[0][1], env)} and {P(parts[1][1], env)}.')
            for (x, f), a in zip(parts, assumed):
                if a:
                    say(ind + 1, f'{P(f, env)}: assumed.')
                else:              # separate subproofs: names introduced in one are free again
                    saved = set(used_names)
                    go(x, n, list(env), ind + 1)
                    used_names.clear()
                    used_names.update(saved)
            return
        if k == 'raa':
            g = node[3]
            say(ind, f'{P(g, env)}: suppose {P(shown_(node[1]), env)}.')
            return go(node[2], n + 1, env, ind + 1)
        if k == 'use':
            h, view, ts, inst, subs, goal = node[1:]
            at = f' at {names(ts, env)}' if ts else ''
            src = P(h, env) + at
            if view is not None and inst != goal:
                src += f', which gives {P(inst, env)}'
            at = ''
            pre = [goal_of(sb, n) for sb in subs]
            frm = (', from ' + ' and '.join(P(x, env) for x in pre)) if pre else ''
            say(ind, f'{P(goal, env)}: by {src}{at}{frm}.')
            for sb in subs:
                go(sb, n, env, ind + 1)
            return
        if k == 'contra':
            h, ts, inst, subs, negx, sub = node[1:]
            if not ts and not subs and inst == h:    # h itself is ~X
                say(ind, f'{P(h, env)} contradicts {P(negx[1], env)}, which holds:')
                go(sub, n, env, ind + 1)
                return
            at = f' at {names(ts, env)}' if ts else ''
            say(ind, f'By {P(h, env)}{at}: {P(inst, env)}; but {P(negx[1], env)}, a contradiction.')
            for sb in subs + [sub]:
                go(sb, n, env, ind + 1)
            return

    def shown_(f):
        return f[1][1] if f[0] == 'neg' and f[1][0] == 'neg' else f

    go(top, 0, list(free), 0)
    out.append(f'This proves {P(phi, list(free))}.')
    return out


def lean_file(name, text, phi, lines, chunk=100):
    """The derivation for the Lean kernel. Every subformula is its own definition, so the terms
    stay small and shared."""
    names = {}
    defs = []

    def ref(f):
        if f in names:
            return names[f]
        t = f[0]
        if t == 'atom':
            body = f'.atom {f[1]} [{", ".join(map(str, f[2]))}]'
        elif t == 'neg':
            body = f'.neg {ref(f[1])}'
        elif t == 'imp':
            body = f'.imp {ref(f[1])} {ref(f[2])}'
        else:
            body = f'.all {ref(f[1])}'
        n = f'{name}F{len(names)}'
        names[f] = n
        defs.append(f'def {n} : Formula := {body}')
        return n

    def just(j):
        k = j[0]
        if k == 'prop':
            return f'.prop {j[1]} {ref(j[2])} {ref(j[3])} {ref(j[4])}'
        if k == 'allE':
            return f'.allE {ref(j[1])} {j[2]}'
        if k == 'allD':
            return f'.allD {ref(j[1])} {ref(j[2])}'
        if k == 'mp':
            return f'.mp {j[1]} {j[2]}'
        return f'.gen {j[1]}'

    rows = [f'({ref(f)}, {just(j)})' for f, j in lines]
    target = ref(phi)
    chunks = [rows[a:a + chunk] for a in range(0, len(rows), chunk)]
    n = len(chunks)
    import textwrap
    out = [f'-- {x}' for x in textwrap.wrap(text, 96, break_on_hyphens=False)] + [
           f'-- found by tools/fo_search.py: {len(lines)} lines, '
           f'{len(defs)} formulas, checked in {n} chunks', ''] + defs + ['']
    for c, rs in enumerate(chunks):
        out += ['set_option maxRecDepth 100000 in',
                f'def {name}C{c} : List (Formula × Just) := [']
        out += [f'  {r},' for r in rs[:-1]] + [f'  {rs[-1]}]', '']
    out += [f'def {name}P0 : List Formula := []']
    for c in range(1, n):
        out.append(f'def {name}P{c} : List Formula := {name}P{c - 1} ++ {name}C{c - 1}.map Prod.fst')
    out.append('')
    for c in range(n):
        out += ['set_option maxHeartbeats 0 in',
                f'-- the kernel evaluates the checker on {len(chunks[c])} lines: no time limit',
                'set_option maxRecDepth 100000 in',
                f'theorem {name}_ok{c} : checkDeriv {name}P{c} {name}C{c} = true := by decide +kernel',
                '']
    out.append(f'def {name}T{n - 1} : List (Formula × Just) := {name}C{n - 1}')
    for c in reversed(range(n - 1)):
        out.append(f'def {name}T{c} : List (Formula × Just) := {name}C{c} ++ {name}T{c + 1}')
    out.append('')
    out.append(f'theorem {name}_tail{n - 1} : checkDeriv {name}P{n - 1} {name}T{n - 1} = true := '
               f'{name}_ok{n - 1}')
    for c in reversed(range(n - 1)):
        out += [f'theorem {name}_tail{c} : checkDeriv {name}P{c} {name}T{c} = true := by',
                f'  rw [{name}T{c}, checkDeriv_append, {name}_ok{c}, Bool.true_and]',
                f'  exact {name}_tail{c + 1}']
    out += ['', 'set_option maxRecDepth 100000 in',
            '/-- The formula above, found by the search and checked by the kernel. -/',
            f'theorem {name}_checks : Derives {name}T0 {target} :=',
            f'  ⟨{name}_tail0, by decide +kernel⟩', '']
    wrapped = []
    for line in out:                                 # keep lines within 100 characters
        if len(line) > 100 and ' := ' in line:
            a, b = line.rsplit(' := ', 1)
            wrapped += [a + ' :=', '    ' + b]
        else:
            wrapped.append(line)
    out = wrapped
    return '\n'.join(out)


EXAMPLES = [
    '(forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)',
    '(exists x. forall y. R(x,y)) -> forall y. exists x. R(x,y)',
    'exists x. (P(x) -> forall y. P(y))',
    '(forall x. (P(x) -> Q(x))) -> (forall x. P(x)) -> forall x. Q(x)',
    '(forall x. P(x)) -> exists x. P(x)',
    '~(exists x. forall y. (R(y,x) <-> ~R(y,y)))',
    '((exists x. P(x)) -> exists x. Q(x)) -> exists x. (P(x) -> Q(x))',
    'forall x. (P(x) | ~P(x))',
    'P(v) -> P(v)',
]


def run(text, args):
    phi, rels, free = parse(text, with_free=True)
    lines, stats = prove(phi, args.max_rounds, args.limit)
    if lines is None:
        print(f'{text}\n  no proof found ({stats["nodes"]} tableau nodes)')
        return None
    bad = check(lines)
    assert bad is None, f'line {bad} fails the check'
    assert lines[-1][0] == phi
    print(f'{text}\n  proved: {len(lines)} lines by {stats.get("route")} '
          f'({stats["nodes"]} tableau nodes, as a derivation {stats.get("tableau_lines")} lines; '
          f'skeleton {stats.get("skeleton")}), checked')
    if stats.get('route') == 'backward chaining' and 'direct' in stats:
        readable = explain_direct(phi, stats, rels, free)
    else:
        readable = explain(phi, stats, rels, free) if 'tree' in stats else None
    return phi, lines, readable


def wrap_line(line, width=100):
    """A line of the readable proof, wrapped to width, continuation lines indented more."""
    import textwrap
    ind = len(line) - len(line.lstrip())
    return textwrap.wrap(line.strip(), width, initial_indent=' ' * ind,
                         subsequent_indent=' ' * (ind + 4), break_on_hyphens=False) or ['']


def build(module):
    """Check a written module with Lean's kernel (lake build)."""
    import shutil
    import subprocess
    import time
    lake = shutil.which('lake') or os.path.expanduser('~/.elan/bin/lake')
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    name = os.path.relpath(os.path.abspath(module), root)[:-5].replace(os.sep, '.')
    t0 = time.time()
    r = subprocess.run([lake, 'build', name], cwd=root, capture_output=True, text=True)
    ok = r.returncode == 0 and 'error' not in r.stdout
    print(f'  Lean kernel: {name} {"accepted" if ok else "FAILED"} ({time.time() - t0:.0f} s)')
    if not ok:
        print(r.stdout[-2000:], r.stderr[-2000:])
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument('formula', nargs='?')
    ap.add_argument('--lean', metavar='NAME', help='print a Lean derivation and its check')
    ap.add_argument('--module', metavar='PATH',
                    help='with --lean: write a whole Lean module there (e.g. LplCerts/FOSearch/X.lean)')
    ap.add_argument('--show', action='store_true', help='print the derivation')
    ap.add_argument('--explain', action='store_true', help='print a proof for people')
    ap.add_argument('--build', action='store_true',
                    help='with --module: check the module with the Lean kernel (lake build)')
    ap.add_argument('--examples', action='store_true')
    ap.add_argument('--max-rounds', type=int, default=6)
    ap.add_argument('--limit', type=int, default=200000, help='tableau nodes at most')
    args = ap.parse_args()
    if args.examples:
        for t in EXAMPLES:
            run(t, args)
        return
    if not args.formula:
        ap.error('give a formula, or --examples')
    r = run(args.formula, args)
    if r and args.explain and r[2]:
        print()
        print('\n'.join(r[2]))
        print()
    if r and args.show:
        phi, lines, _ = r
        for n, (f, j) in enumerate(lines):
            jj = j[0] + (' ' + ' '.join(map(str, j[1:])) if j[0] in ('mp', 'gen') else '')
            print(f'{n:4}  {show(f)}   [{jj}]')
    if r and args.lean:
        body = lean_file(args.lean, args.formula, r[0], r[1])
        if args.module:
            readable = ['A proof for people, following the proof the search found (the derivation',
                        'below is a Hilbert proof of the same formula):', ''] + \
                [w for x in (r[2] or []) for w in wrap_line('    ' + x)] + ['']
            head = ['/-', 'A first-order proof found by `tools/fo_search.py`:', ''] + \
                wrap_line(f'    {args.formula}') + [''] + readable + [
                    'The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks',
                    '(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.',
                    'Generated: do not edit.', '-/', 'import Lpl.FOL', '', 'namespace Ant.FOL', '']
            with open(args.module, 'w') as fh:
                fh.write('\n'.join(head) + body + '\nend Ant.FOL\n')
            print('wrote', args.module)
            if args.build:
                build(args.module)
        else:
            print(body)


if __name__ == '__main__':
    main()
