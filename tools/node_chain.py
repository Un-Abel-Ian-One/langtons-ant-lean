#!/usr/bin/env python3
"""Two connected branching-program nodes: the layout of `Lpl/NodeChain.lean`, simulated.

A node at frame g is a conveyor trail, three right turns and a switch (Lpl/Switch.lean): a
highway arrives heading south-east on one of the trail's roads, leaves north-west, turns
north-east, south-east and south-west (after roads of M1, M2, M3 periods), and the switch reads
the node's bit (bit 0: K more periods before its turn). Both edges leave heading south-east,
and after EDGE periods they are exactly node B's roads 0 and 2K.

The tool does two things for every input (x0, x1):

1. it runs the whole layout and reports when the ant passes each expected head;
2. it runs the route check of `Lpl/Route.lean` (`routeOK`, `endOK`): each gadget's visited cells
   avoid the junk of all earlier gadgets and the layout cells still to come, and no junk lies on
   the final head's road.

The geometry was found with it: without the first road (M1 = 0) the third turn fails; without
the last (M3 = 0) the switch cell lies in the third turn's zone; with a short second road the
switch sits on the trail's diagonal and its bit-0 branch runs into the trail.

With --lanes it checks `Lpl/LaneChain.lean` instead: node B placed so that A's edges must change
lanes, the edges planned as `edgePlan` plans them (up u periods, down d periods: lane change
-26 + 4(u - d)), the bit-0 edge staggered by 60 periods so that the two edges keep clear of each
other's turn cells. With --scan it tries every lane change from -186 to 134 (2 mod 4).

Usage: python3 tools/node_chain.py [M1 M2 M3 K EDGE]   (default 20 30 10 8 30)
       python3 tools/node_chain.py --lanes [U D]       (default 20 0)
       python3 tools/node_chain.py --scan
"""
import sys

D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
SEED = {(-2, -4), (-2, -3), (-2, 0), (-2, 1), (-1, -5), (-1, -2), (-1, -1), (-1, 0), (-1, 1),
        (0, -6), (0, -5), (0, -4), (0, 0), (1, -6), (1, -5), (1, -4), (1, -3), (1, -2), (2, -5),
        (3, -4), (3, -3)}


def rot(r, q):
    x, y = q
    return [(x, y), (y, -x), (-x, -y), (-y, x)][r % 4]


class Motion:
    """A rigid motion: rotate by r quarter turns, then translate by t (as in Lean)."""
    def __init__(self, r, t):
        self.r, self.t = r % 4, t

    def __mul__(m, n):
        a = rot(m.r, n.t)
        return Motion(m.r + n.r, (m.t[0] + a[0], m.t[1] + a[1]))

    def ap(m, q):
        a = rot(m.r, q)
        return (m.t[0] + a[0], m.t[1] + a[1])

    def inv(m):
        return Motion(-m.r, rot(-m.r, (-m.t[0], -m.t[1])))

    def key(m):
        return (m.r, m.t)

    def __repr__(m):
        return f'<{m.r}, {m.t}>'


ONE = Motion(0, (0, 0))
gL, gR = Motion(3, (-35, -48)), Motion(1, (-39, -22))
cellL, cellR = (-41, -43), (-41, -41)
mergeExit = Motion(1, (-28, 30))
MERGE_T = {0: 7096, 1: 7098, 2: 7100, 4: 7104, 8: 7112, 16: 7128, 32: 7160, 52: 7860}


def fwd(k):
    return Motion(0, (-2 * k, -2 * k))


def mergeEntry(k):
    return Motion(3, (-150 - k, 10 - k))


def run(black, pos, h, n):
    black = set(black)
    x, y = pos
    traj = []
    for _ in range(n):
        traj.append((x, y))
        if (x, y) in black:
            h = (h - 1) % 4
            black.discard((x, y))
        else:
            h = (h + 1) % 4
            black.add((x, y))
        x += D[h][0]
        y += D[h][1]
    return black, (x, y), h, traj


TRAIL = run(SEED, (0, 0), 3, 6000)[0]


def head(g):
    return {g.ap(q) for q in SEED}, g.t, (3 + g.r) % 4


# ---------------------------------------------------------------- gadgets and routes (Route.lean)

def piece(kind, k=0):
    if kind == 'road':
        return dict(start=ONE, cells=set(), time=k * 104, out=fwd(k), name=f'road {k}')
    if kind == 'L':
        return dict(start=ONE, cells={cellL}, time=2599, out=gL, name='turnL')
    if kind == 'R':
        return dict(start=ONE, cells={cellR}, time=7811, out=gR, name='turnR')
    return dict(start=mergeEntry(k), cells=set(TRAIL), time=MERGE_T[k], out=mergeExit,
                name=f'merge {k}')


CACHE = {}


def model_run(G):
    """The model's visited cells and its junk (where it ends up differing from the clean head)."""
    if G['name'] not in CACHE:
        hb, pos, h = head(G['start'])
        fin, p, hh, traj = run(hb | G['cells'], pos, h, G['time'])
        cb, cp, ch = head(G['out'])
        assert (p, hh) == (cp, ch), G['name']
        CACHE[G['name']] = (traj, fin ^ cb)
    return CACHE[G['name']]


def route_cells(Gs, h):
    out = set()
    for G in Gs:
        g = h * G['start'].inv()
        out |= {g.ap(c) for c in G['cells']}
        h = g * G['out']
    return out


def on_road(h, q):
    p = h.inv().ap(q)
    a, b = -2 * p[0] - 2 * p[1], 2 * p[0] - 2 * p[1]
    return a >= 0 and -6 <= b <= 14


def route_check(Gs, h, F):
    """`routeOK` and `endOK`; returns the final head, or None with a message."""
    past = []
    for i, G in enumerate(Gs):
        g = h * G['start'].inv()
        E = route_cells(Gs[i + 1:], g * G['out']) | F
        traj, junk = model_run(G)
        for q in traj:
            p = g.ap(q)
            for j, (ginv, J) in enumerate(past):
                if ginv.ap(p) in J:
                    print(f'  {G["name"]} (piece {i}) meets the junk of piece {j} at {p}')
                    return None
            if p in E:
                print(f'  {G["name"]} (piece {i}) meets a layout cell at {p}')
                return None
        past.append((g.inv(), junk))
        h = g * G['out']
    for j, (ginv, J) in enumerate(past):
        gj = ginv.inv()
        for x in J:
            if on_road(h, gj.ap(x)):
                print(f'  junk of piece {j} on the final road at {gj.ap(x)}')
                return None
    if any(on_road(h, c) for c in F):
        print('  a foreign cell on the final road')
        return None
    return h


# ---------------------------------------------------------------- the two-node layout

def node(g, m1, m2, m3, K):
    h1 = g * mergeExit
    h2 = h1 * gR * fwd(m1)
    h3 = h2 * gR * fwd(m2)
    gs = h3 * gR * fwd(m3)
    w = gs.ap(fwd(K).ap(cellL))
    cells = {g.ap(q) for q in TRAIL} | {h1.ap(cellR), h2.ap(cellR), h3.ap(cellR), w}
    return dict(cells=cells, switch=gs.ap(cellL), w=w, heads=[h1, h2, h3, gs],
                out={True: gs * gL, False: gs * fwd(K) * gL})


def node_route(k, m1, m2, m3, K, b):
    r = [piece('merge', k), piece('R'), piece('road', m1), piece('R'), piece('road', m2),
         piece('R'), piece('road', m3)]
    return r + ([piece('L')] if b else [piece('road', K), piece('L')])


def passes(black, start, heads, n):
    """When the ant first stands on each expected head (in order), clean nearby."""
    bl = set(black)
    (x, y), h = start
    res, k = [], 0
    for i in range(n):
        if k < len(heads) and (x, y) == heads[k].t and h == (3 + heads[k].r) % 4:
            hb = head(heads[k])[0]
            g = heads[k]
            v = rot(g.r, (-2, -2))
            ahead = lambda q: (g.t[0] * v[0] + g.t[1] * v[1] <= q[0] * v[0] + q[1] * v[1]
                               and abs(q[0] - x) + abs(q[1] - y) <= 60)
            if all((q in bl) == (q in hb) for q in bl | hb if ahead(q)):
                res.append(i)
                k += 1
        if (x, y) in bl:
            h = (h - 1) % 4
            bl.discard((x, y))
        else:
            h = (h + 1) % 4
            bl.add((x, y))
        x += D[h][0]
        y += D[h][1]
    return res


def main(m1, m2, m3, K, edge):
    A = node(ONE, m1, m2, m3, K)
    gB = A['out'][True] * fwd(edge) * mergeEntry(0).inv()
    assert gB.r == 0
    B = node(gB, m1, m2, m3, K)
    assert (A['out'][False] * fwd(edge)).key() == (gB * mergeEntry(2 * K)).key()
    print(f'node B at {gB}; outputs: bit 1 {B["out"][True]}, bit 0 {B["out"][False]}')
    ok = True
    for x0 in (False, True):
        for x1 in (False, True):
            layout = A['cells'] | B['cells'] | ({A['switch']} if x0 else set()) | \
                ({B['switch']} if x1 else set())
            F = ({A['w']} if x0 else set()) | ({B['w']} if x1 else set())
            Gs = node_route(0, m1, m2, m3, K, x0) + [piece('road', edge)] + \
                node_route(0 if x0 else 2 * K, m1, m2, m3, K, x1)
            h0 = mergeEntry(0)
            assert route_cells(Gs, h0) | F == layout
            hb, pos, h = head(h0)
            heads = A['heads'] + [A['out'][x0], gB * mergeEntry(0 if x0 else 2 * K)] + \
                B['heads'] + [B['out'][x1]]
            times = passes(layout | hb, (pos, h), heads, 130000)
            end = route_check(Gs, h0, F)
            good = len(times) == len(heads) and end is not None and \
                end.key() == B['out'][x1].key()
            ok &= good
            print(f'x0={int(x0)} x1={int(x1)}: heads passed at {times}; route check '
                  f'{"passes" if end else "FAILS"}; total time {sum(G["time"] for G in Gs)}')
    print('all inputs correct' if ok else 'SOME INPUT FAILS')


# ---------------------------------------------------------------- lane changes (Lanes.lean)

def edge_pieces(s0, u, s, d, n):
    return [piece('road', s0), piece('L'), piece('road', u), piece('R'), piece('road', s),
            piece('R'), piece('road', d), piece('L'), piece('road', n)]


def route_end(Gs, h):
    for G in Gs:
        h = h * G['start'].inv() * G['out']
    return h


def edge_plan(s0, s, src, tgt):
    """As `edgePlan`: the edge from src to tgt (both heading south-east), or None."""
    lane = lambda h: h.t[0] + h.t[1]
    along = lambda h: h.t[0] - h.t[1]
    dl, da = lane(tgt) - lane(src), along(tgt) - along(src)
    if not (src.r == 3 and tgt.r == 3 and dl % 4 == 2 and da % 4 == 2 and 174 + 4 * (s0 + s) <= da):
        return None
    e = (dl + 26) // 4
    return edge_pieces(s0, max(e, 0), s, max(-e, 0), (da - 174) // 4 - s0 - s)


def lanes(u, d, m=(20, 30, 10), K=8, stagger=60, final=30, s=5, quiet=False):
    """The two-node chain with lane-changing edges; True if every input is correct."""
    m1, m2, m3 = m
    A = node(ONE, m1, m2, m3, K)
    gB = route_end(edge_pieces(0, u, s, d, stagger + final), A['out'][True]) * \
        mergeEntry(0).inv()
    B = node(gB, m1, m2, m3, K)
    E = {True: edge_plan(0, s, A['out'][True], gB * mergeEntry(0)),
         False: edge_plan(stagger, s, A['out'][False], gB * mergeEntry(2 * K))}
    cells = {b: route_cells(E[b], A['out'][b]) for b in (True, False)}
    if not quiet:
        print(f'node B at {gB}; lane change {-26 + 4 * (u - d)}')
    ok = True
    for x0 in (False, True):
        for x1 in (False, True):
            layout = A['cells'] | B['cells'] | cells[True] | cells[False] | \
                ({A['switch']} if x0 else set()) | ({B['switch']} if x1 else set())
            F = ({A['w']} if x0 else set()) | ({B['w']} if x1 else set()) | cells[not x0]
            Gs = node_route(0, m1, m2, m3, K, x0) + E[x0] + \
                node_route(0 if x0 else 2 * K, m1, m2, m3, K, x1)
            assert route_cells(Gs, mergeEntry(0)) | F == layout
            if quiet:
                import contextlib
                import io
                with contextlib.redirect_stdout(io.StringIO()):
                    end = route_check(Gs, mergeEntry(0), F)
            else:
                end = route_check(Gs, mergeEntry(0), F)
            good = end is not None and end.key() == B['out'][x1].key()
            ok &= good
            if not quiet:
                print(f'x0={int(x0)} x1={int(x1)}: route check {"passes" if good else "FAILS"}; '
                      f'total time {sum(G["time"] for G in Gs)}')
    return ok


if __name__ == '__main__':
    if sys.argv[1:2] == ['--lanes']:
        args = [int(a) for a in sys.argv[2:]] or [20, 0]
        print('all inputs correct' if lanes(*args) else 'SOME INPUT FAILS')
    elif sys.argv[1:2] == ['--scan']:
        for diff in range(-40, 41):
            u, d = max(diff, 0), max(-diff, 0)
            print(f'lane change {-26 + 4 * diff:5}: {"ok" if lanes(u, d, quiet=True) else "FAILS"}')
    else:
        args = [int(a) for a in sys.argv[1:]] or [20, 30, 10, 8, 30]
        main(*args)
