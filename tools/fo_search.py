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
  * forall A is instantiated with the variables of the branch, all at once in rounds, under a
    budget raised step by step (iterative deepening). The search always succeeds on valid
    formulas, given time (the completeness theorem); on others it may run forever, which is
    unavoidable (Church): it stops at --max-rounds.

A closed tableau becomes a Hilbert derivation: a branch G1, ..., Gn is refuted by a proof of the
chain G1 -> (G2 -> ... -> bot), bot = ~(p -> p) for a fixed closed atom p. Every tableau rule is a
few derived rules (lifting under hypotheses, modus ponens under hypotheses, reductio, and
generalization under hypotheses, as in `all_chain` of Lpl/FOLTaut.lean).

Syntax: P(x, y), ~A, A & B, A | B, A -> B, A <-> B, forall x. A, exists x. A; a quantifier
reaches as far right as it can, so write (forall x. A) -> B for the narrow reading. Free
variables are allowed (the formula is then read with them universally).

Usage:
    python3 tools/fo_search.py '(forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)'
    python3 tools/fo_search.py --lean NAME 'exists x. (P(x) -> forall y. P(y))'   # drinker
    python3 tools/fo_search.py --examples
"""

import argparse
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


class Deriv:
    """A derivation being built: each formula is proved once and reused."""

    def __init__(self):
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
    def ident(self, a):
        """A -> A."""
        s = self.prop(1, a, Imp(a, a), a)
        k1 = self.prop(0, a, Imp(a, a))
        k2 = self.prop(0, a, a)
        return self.mp(k2, self.mp(k1, s))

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
        """(gs ->* (X -> Y)) -> ((gs ->* X) -> (gs ->* Y))."""
        key = ('cmt', tuple(gs), x, y)
        if key in self.memo:
            return self.memo[key]
        if not gs:
            r = self.ident(Imp(x, y))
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
        f = self.f(i)
        for _ in gs:
            f = f[2]
        x, y = f[1], f[2]
        return self.mp(j, self.mp(i, self.chain_mp_thm(gs, x, y)))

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

    # -- classical
    def efq(self, x, y):
        """~X -> (X -> Y)."""
        return self.compose(self.prop(0, Neg(x), Neg(y)), self.prop(2, x, y))

    def raa(self, gs, i):
        """From gs ->* (~A -> bot), gs ->* A."""
        f = self.f(i)
        for _ in gs:
            f = f[2]
        a = f[1][1]
        cp = self.chain_lift(self.prop(2, TOP, a), gs)       # (~A -> ~T) -> (T -> A)
        ta = self.chain_mp(gs, cp, i)
        return self.chain_mp(gs, ta, self.chain_lift(self.ident(P0), gs))

    def dne(self, a):
        """~~A -> A, proved in a context of one formula."""
        g = [Neg(Neg(a)), Neg(a)]
        return self.raa([g[0]], self.contra(g, self.hyp(g, 1), self.hyp(g, 0)))

    def nimp_left(self, a, b):
        """~(A -> B) -> A."""
        n = Neg(Imp(a, b))
        g = [n, Neg(a), a, Neg(b)]
        ab = self.raa(g[:3], self.contra(g, self.hyp(g, 2), self.hyp(g, 1)))
        return self.raa([n], self.contra(g[:2], ab, self.hyp(g[:2], 0)))

    def nimp_right(self, a, b):
        """~(A -> B) -> ~B."""
        n = Neg(Imp(a, b))
        g = [n, Neg(Neg(b)), a, Neg(b)]
        ab = self.raa(g[:3], self.contra(g, self.hyp(g, 3), self.hyp(g, 1)))
        return self.raa([n], self.contra(g[:2], ab, self.hyp(g[:2], 0)))

    def use(self, gs, lemma, k):
        """From the lemma H -> X and H = gs[k], gs ->* X."""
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


def refute(branch, budget, done, stats):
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
            c = refute(branch + [f[1][1]], budget, done, stats)
            return c and ('dneg', i, c)
        if f[0] == 'neg' and f[1][0] == 'imp' and (f[1][1] not in have or Neg(f[1][2]) not in have):
            c = refute(branch + [f[1][1], Neg(f[1][2])], budget, done, stats)
            return c and ('nimp', i, c)
    for i, f in enumerate(branch):
        if f[0] == 'neg' and f[1][0] == 'all' and i not in done:
            c = refute([lift(g) for g in branch] + [Neg(f[1][1])], budget, done | {i}, stats)
            return c and ('nall', i, c)
    for i, f in enumerate(branch):
        if f[0] == 'imp' and Neg(f[1]) not in have and f[2] not in have:
            left = refute(branch + [Neg(f[1])], budget, done, stats)
            if left is None:
                return None
            right = refute(branch + [f[2]], budget, done, stats)
            return right and ('imp', i, left, right)
    if budget > 0:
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


def needs(node, n, memo):
    """The positions (below n, the branch length) of the formulas the closed tableau uses."""
    key = (id(node), n)
    if key in memo:
        return memo[key]
    k = node[0]
    if k == 'close':
        r = {node[1], node[2]}
    elif k in ('dneg', 'nall'):
        c = needs(node[2], n + 1, memo)
        r = c if n not in c else (c - {n}) | {node[1]}
    elif k == 'nimp':
        c = needs(node[2], n + 2, memo)
        r = c if not c & {n, n + 1} else (c - {n, n + 1}) | {node[1]}
    elif k == 'imp':
        left = needs(node[2], n + 1, memo)
        right = needs(node[3], n + 1, memo)
        if n not in left:
            r = left
        elif n not in right:
            r = right
        else:
            r = (left | right) - {n} | {node[1]}
    else:                                                    # round
        m = len(node[1])
        c = needs(node[2], n + m, memo)
        used = [q for q in range(m) if n + q in c]
        r = (c - set(range(n, n + m))) | {node[1][q][0] for q in used}
    memo[key] = r
    return r


def translate(D, branch, kept, node, memo):
    """A line proving gs ->* bot, gs the formulas of the branch at the positions `kept` (which
    include every position the closed tableau below uses)."""
    gs = [branch[p] for p in kept]
    at = {p: q for q, p in enumerate(kept)}
    n = len(branch)
    k = node[0]
    if k == 'close':
        return D.contra(gs, D.hyp(gs, at[node[1]]), D.hyp(gs, at[node[2]]))
    if k == 'dneg':
        a = branch[node[1]][1][1]
        if n not in needs(node[2], n + 1, memo):
            return translate(D, branch + [a], kept, node[2], memo)
        child = translate(D, branch + [a], kept + [n], node[2], memo)   # gs ->* (A -> bot)
        return D.chain_mp(gs, child, D.use(gs, D.dne(a), at[node[1]]))
    if k == 'nimp':
        a, b = branch[node[1]][1][1], branch[node[1]][1][2]
        c = needs(node[2], n + 2, memo)
        new = [p for p in (n, n + 1) if p in c]
        line = translate(D, branch + [a, Neg(b)], kept + new, node[2], memo)
        if n in c:                                   # gs ->* (A -> ...): discharge A first
            line = D.chain_mp(gs, line, D.use(gs, D.nimp_left(a, b), at[node[1]]))
        if n + 1 in c:
            line = D.chain_mp(gs, line, D.use(gs, D.nimp_right(a, b), at[node[1]]))
        return line
    if k == 'imp':
        a, b = branch[node[1]][1], branch[node[1]][2]
        left_needs = needs(node[2], n + 1, memo)
        if n not in left_needs:
            return translate(D, branch + [Neg(a)], kept, node[2], memo)
        if n not in needs(node[3], n + 1, memo):
            return translate(D, branch + [b], kept, node[3], memo)
        left = translate(D, branch + [Neg(a)], kept + [n], node[2], memo)  # gs ->* (~A -> bot)
        right = translate(D, branch + [b], kept + [n], node[3], memo)      # gs ->* (B -> bot)
        b_ = D.chain_mp(gs, D.hyp(gs, at[node[1]]), D.raa(gs, left))
        return D.chain_mp(gs, right, b_)
    if k == 'nall':
        a = branch[node[1]][1][1]
        lifted = [lift(g) for g in branch]
        if n not in needs(node[2], n + 1, memo):
            return translate(D, lifted + [Neg(a)], kept, node[2], memo)
        child = translate(D, lifted + [Neg(a)], kept + [n], node[2], memo)  # gs^ ->* (~A -> bot)
        all_a = D.gen_chain(gs, D.raa([lift(g) for g in gs], child))       # gs ->* forall A
        return D.contra(gs, all_a, D.hyp(gs, at[node[1]]))
    if k == 'round':
        new, child = node[1], node[2]
        m = len(new)
        c = needs(child, n + m, memo)
        used = [q for q in range(m) if n + q in c]
        line = translate(D, branch + [x[2] for x in new], kept + [n + q for q in used], child, memo)
        for r in reversed(range(len(used))):                           # discharge the instances
            ctx = gs + [new[q][2] for q in used[:r]]
            i, t, g = new[used[r]]
            e = D.chain_mp(ctx, D.chain_lift(D.allE(branch[i][1], t), ctx), D.hyp(ctx, at[i]))
            line = D.chain_mp(ctx, line, e)
        return line
    raise ValueError(k)


def prove(phi, max_rounds=6, limit=200000):
    """A derivation of phi (list of (formula, justification)), or None."""
    stats = {'nodes': 0, 'limit': limit}
    tree = None
    try:
        for budget in range(max_rounds + 1):
            tree = refute([Neg(phi)], budget, frozenset(), stats)
            if tree:
                break
    except TimeoutError:
        return None, stats
    if not tree:
        return None, stats
    D = Deriv()
    memo = {}
    kept = sorted(needs(tree, 1, memo))
    assert kept == [0], 'the refutation must use the negated goal'
    bot_line = translate(D, [Neg(phi)], kept, tree, memo)               # ~phi -> bot
    D.raa([], bot_line)
    # keep only what the last line needs, renumbered
    return prune(D.lines, D.at[phi]), stats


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


def parse(text):
    p = Parser(text)
    f = p.formula([])
    if p.peek() is not None:
        raise SyntaxError('unexpected ' + p.peek())
    return f, p.rels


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
    out = [f'-- {text}', f'-- found by tools/fo_search.py: {len(lines)} lines, '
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
    '(exists x. P(x) -> exists x. Q(x)) -> exists x. (P(x) -> Q(x))',
    'forall x. (P(x) | ~P(x))',
    'P(v) -> P(v)',
]


def run(text, args):
    phi, rels = parse(text)
    lines, stats = prove(phi, args.max_rounds, args.limit)
    if lines is None:
        print(f'{text}\n  no proof found ({stats["nodes"]} tableau nodes)')
        return None
    bad = check(lines)
    assert bad is None, f'line {bad} fails the check'
    assert lines[-1][0] == phi
    print(f'{text}\n  proved: {len(lines)} lines ({stats["nodes"]} tableau nodes), checked')
    return phi, lines


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument('formula', nargs='?')
    ap.add_argument('--lean', metavar='NAME', help='print a Lean derivation and its check')
    ap.add_argument('--module', metavar='PATH',
                    help='with --lean: write a whole Lean module there (e.g. LplCerts/FOSearch/X.lean)')
    ap.add_argument('--show', action='store_true', help='print the derivation')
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
    if r and args.show:
        phi, lines = r
        for n, (f, j) in enumerate(lines):
            jj = j[0] + (' ' + ' '.join(map(str, j[1:])) if j[0] in ('mp', 'gen') else '')
            print(f'{n:4}  {show(f)}   [{jj}]')
    if r and args.lean:
        body = lean_file(args.lean, args.formula, *r)
        if args.module:
            head = ['/-', 'A first-order proof found by `tools/fo_search.py`:', '',
                    f'    {args.formula}', '',
                    'The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks',
                    '(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.',
                    'Generated: do not edit.', '-/', 'import Lpl.FOL', '', 'namespace Ant.FOL', '']
            with open(args.module, 'w') as fh:
                fh.write('\n'.join(head) + body + '\nend Ant.FOL\n')
            print('wrote', args.module)
        else:
            print(body)


if __name__ == '__main__':
    main()
