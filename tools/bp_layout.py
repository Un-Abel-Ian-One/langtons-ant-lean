#!/usr/bin/env python3
"""Layered branching programs as ant layouts: several nodes per level, edges routed on tracks.

A program has levels of nodes; node (l, i) reads bit x_l and goes to node succ0 or succ1 of the
next level (the last level goes to sinks). Every node is the node of `Lpl/NodeChain.lean` (a
conveyor trail, three right turns, a switch); a sink is a trail and two right turns, after which
the ant runs away south-east on the sink's own lane.

Coordinates: lane = x + y, along = x - y. Node i of level l is the translation to lane
LANE[l] + i * H, along ALONG[l]; consecutive levels differ by 2 (mod 4) in both, so every edge
needs a lane change of 2 (mod 4), which the edge shape of `Lpl/Lanes.lean` makes (road s0, up u,
road s, down d, road n).

Channel routing: in the channel between two levels, edge j gets its own up column (first road
s0 = j * SIGMA), its own down column (middle road s = S, the same for all, so that every down
column comes after every up column), and its own track lane T_j (spaced RHO apart, all above
every source and target lane). A turn cell is then near another edge's road only where roads
cross, at distances SIGMA, RHO or the 32 lanes between merge roads: a node's incoming edges use
merge roads 0, 16, 32, 52.

For every input the tool builds the route (pieces of `Lpl/Route.lean`) and runs the route
check (`routeOK`, `endOK`).

Usage: python3 tools/bp_layout.py [--muxs] [--simulate]   (--simulate: also run the plain ant)
       python3 tools/bp_layout.py [--muxs] --components (the per-component checks)
(--muxs: the read-many program (if s then b else a) xor s instead of the parity of three bits;
 --and3, --and=N: x0 and ... and x(N-1) as a full tree, with join levels)
"""
import contextlib
import io
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from node_chain import (Motion, TRAIL, cellR, edge_pieces, fwd, gR, mergeEntry,  # noqa: E402
                        mergeExit, node, node_route, piece, route_cells, route_check, route_end)

M1, M2, M3, K = 20, 30, 10, 8
H = 500          # lanes between the nodes of a level
RHO = 64         # lanes between tracks
SIGMA = 30       # periods between columns
TRACK_MARGIN = 120
N_MIN = 30       # periods of straight road before a node's merge
ROADS = [0, 16, 32, 52]


def lane(h):
    return h.t[0] + h.t[1]


def along(h):
    return h.t[0] - h.t[1]


def frame(ln, al):
    assert (ln + al) % 2 == 0
    return Motion(0, ((ln + al) // 2, (ln - al) // 2))


def sink(g):
    """A sink at frame g: its cells and its final head (heading south-east)."""
    h1 = g * mergeExit
    h2 = h1 * gR * fwd(M1)
    cells = {g.ap(q) for q in TRAIL} | {h1.ap(cellR), h2.ap(cellR)}
    return dict(cells=cells, out=h2 * gR)


def sink_route(k):
    return [piece('merge', k), piece('R'), piece('road', M1), piece('R')]


PARITY3 = dict(
    levels=[[(0, 1)], [(0, 1), (1, 0)], [(0, 1), (1, 0)]],
    sinks=['even', 'odd'])

# read-many: (if s then b else a) xor s, reading s = x0 at levels 0 and 2
MUXS = dict(
    levels=[[(0, 1)], [(0, 1), (0, 1)], [(0, 1), (1, 0)]],
    vars=[[0], [1, 2], [0, 0]],
    nvars=3,
    sinks=['0', '1'])


# x0 and x1 and x2 as a full binary tree: the sink "0" has in-degree 7
AND3 = dict(
    levels=[[(0, 1)], [(0, 1), (2, 3)], [(0, 0), (0, 0), (0, 0), (0, 1)]],
    sinks=['0', '1'])


def and_tree(n):
    """x0 and ... and x(n-1) as a full binary tree; the sink "0" has in-degree 2^n - 1."""
    levels = [[(2 * i, 2 * i + 1) for i in range(2 ** l)] for l in range(n - 1)]
    last = [(0, 0)] * (2 ** (n - 1) - 1) + [(0, 1)]
    return dict(levels=levels + [last], sinks=['0', '1'])


def with_joins(prog):
    """Insert join levels where a node has more than 4 incoming edges. A join is a node whose two
    edges go to the same node (its bit does not matter); it takes up to 4 incoming edges and sends
    2 on, so each join level halves the in-degree. Variables become explicit."""
    levels = [list(lv) for lv in prog['levels']]
    L = len(levels)
    vars_ = [[var_of(prog, l, i) for i in range(len(levels[l]))] for l in range(L)]
    out_levels, out_vars = [], []
    widths = [len(lv) for lv in levels] + [len(prog['sinks'])]
    for l in range(L):
        cur, cur_vars = levels[l], vars_[l]
        nxt_w = widths[l + 1]
        while True:
            indeg = [0] * nxt_w
            for (s0, s1) in cur:
                indeg[s0] += 1
                indeg[s1] += 1
            if max(indeg, default=0) <= 4:
                break
            # one join level: for each target, groups of 4 incoming edges in srcs order (bit 1, bit 0)
            joins, idx = [], {}
            for t in range(nxt_w):
                ins = [(i, b) for i, succ in enumerate(cur) for b in (1, 0) if succ[b] == t]
                for g in range(0, len(ins), 4):
                    for e in ins[g:g + 4]:
                        idx[e] = len(joins)
                    joins.append((t, t))
            cur = [(idx[(i, 0)], idx[(i, 1)]) for i in range(len(cur))]
            out_levels.append(cur)
            out_vars.append(cur_vars)
            cur, cur_vars = joins, [0] * len(joins)
        out_levels.append(cur)
        out_vars.append(cur_vars)
    # the loop appended the redirected levels as it went: rebuild in order
    return dict(levels=out_levels, vars=out_vars, nvars=prog.get('nvars', L), sinks=prog['sinks'])


def var_of(prog, l, i):
    vs = prog.get('vars')
    return vs[l][i] if vs and l < len(vs) and i < len(vs[l]) else l


def layout(prog):
    """Place nodes and sinks, route the channels. Returns everything needed to check inputs."""
    levels, nsink = prog['levels'], len(prog['sinks'])
    L = len(levels)
    ln0, al0 = 0, 0
    lanes = [ln0 + 2 * l for l in range(L + 1)]
    frames, edges = {}, {}
    alongs = [al0]
    # place level 0; later levels are placed once their channel is routed
    for i in range(len(levels[0])):
        frames[(0, i)] = frame(lanes[0] + i * H, al0)
    for l in range(L):
        n_next = len(levels[l + 1]) if l + 1 < L else nsink
        # in-edges of each next node, in order: they get roads 0, 16, 32, 52
        incoming = {t: [] for t in range(n_next)}
        srcs = []
        for i, succ in enumerate(levels[l]):
            for b in (1, 0):
                t = succ[b]
                incoming[t].append((i, b))
                srcs.append((i, b, t))
        road = {}
        for t, ins in incoming.items():
            assert len(ins) <= 4, 'in-degree above 4'
            for r, (i, b) in enumerate(ins):
                road[(i, b)] = ROADS[r]
        E = len(srcs)
        S = SIGMA * (E - 1) + 10
        # next level's along: far enough for every edge's last road
        A0 = alongs[l]
        need = 174 + 4 * (SIGMA * (E - 1) + S + N_MIN) + (A0 + 92) + 160
        al_next = need + ((2 - (need - A0)) % 4)
        alongs.append(al_next)
        for t in range(n_next):
            frames[(l + 1, t)] = frame(lanes[l + 1] + t * H, al_next)
        # source and target heads
        nodes_here = {i: node(frames[(l, i)], M1, M2, M3, K) for i in range(len(levels[l]))}
        heads = []
        for (i, b, t) in srcs:
            src = nodes_here[i]['out'][bool(b)]
            tgt = frames[(l + 1, t)] * mergeEntry(road[(i, b)])
            heads.append((src, tgt))
        top = max(max(lane(s), lane(t)) for s, t in heads) + TRACK_MARGIN
        for j, ((i, b, t), (src, tgt)) in enumerate(zip(srcs, heads)):
            T = top + j * RHO
            T += (lane(src) + 74 - T) % 4
            u = (T - lane(src) - 74) // 4
            dl = lane(tgt) - lane(src)
            assert dl % 4 == 2, dl
            e = (dl + 26) // 4
            d = u - e
            s0 = j * SIGMA
            da = along(tgt) - along(src)
            assert da % 4 == 2, da
            n = (da - 174) // 4 - s0 - S
            assert u >= 0 and d >= 0 and n >= N_MIN, (u, d, n)
            Ps = edge_pieces(s0, u, S, d, n)
            assert route_end(Ps, src).key() == tgt.key()
            edges[(l, i, b)] = dict(pieces=Ps, src=src, road=road[(i, b)], target=t)
    return dict(prog=prog, frames=frames, edges=edges, L=L)


def check(prog, quiet=False, simulate=False):
    lay = layout(prog)
    levels, L, frames, edges = prog['levels'], lay['L'], lay['frames'], lay['edges']
    nodes = {(l, i): node(frames[(l, i)], M1, M2, M3, K)
             for l in range(L) for i in range(len(levels[l]))}
    sinks = {j: sink(frames[(L, j)]) for j in range(len(prog['sinks']))}
    edge_cells = {key: route_cells(e['pieces'], e['src']) for key, e in edges.items()}
    fixed = set()
    for nd in nodes.values():
        fixed |= nd['cells']
    for sk in sinks.values():
        fixed |= sk['cells']
    for c in edge_cells.values():
        fixed |= c
    ok = True
    results = {}
    for xs in itertools.product((0, 1), repeat=prog.get('nvars', L)):
        layout_cells = fixed | {nodes[(l, i)]['switch'] for l in range(L)
                                for i in range(len(levels[l])) if xs[var_of(prog, l, i)]}
        Gs, used, i, k = [], set(), 0, 0
        h0 = frames[(0, 0)] * mergeEntry(0)
        for l in range(L):
            b = xs[var_of(prog, l, i)]
            Gs += node_route(k, M1, M2, M3, K, bool(b))
            e = edges[(l, i, b)]
            Gs += e['pieces']
            i, k = e['target'], e['road']
        Gs += sink_route(k)
        rc = route_cells(Gs, h0)
        F = layout_cells - rc
        assert rc <= layout_cells
        with contextlib.redirect_stdout(io.StringIO()) as f:
            end = route_check(Gs, h0, F)
        good = end is not None and end.key() == sinks[i]['out'].key()
        if simulate and good:
            good = simulate_input(layout_cells, h0, sum(G['time'] for G in Gs), sinks[i]['out'])
        ok &= good
        results[xs] = (prog['sinks'][i], good)
        if not quiet:
            print(f'input {xs}: ends in sink {prog["sinks"][i]}: route check '
                  f'{"passes" if good else "FAILS " + f.getvalue().strip()}; '
                  f'{len(Gs)} pieces, {sum(G["time"] for G in Gs)} steps')
    if not quiet:
        print('cells in the layout (without switch cells):', len(fixed))
    return ok, results


# ---------------------------------------------------------------- per-component checks

def zone_and_junk(Gs, h):
    """The cells the route's models visit, and the junk they leave, placed along the route."""
    from node_chain import model_run
    zone, junk = set(), set()
    for G in Gs:
        g = h * G['start'].inv()
        traj, J = model_run(G)
        zone |= {g.ap(q) for q in traj}
        junk |= {g.ap(q) for q in J}
        h = g * G['out']
    return zone, junk


def internal_ok(Gs, h, F):
    """The route check of one component, without the final road check."""
    from node_chain import model_run
    past = []
    for i, G in enumerate(Gs):
        g = h * G['start'].inv()
        E = route_cells(Gs[i + 1:], g * G['out']) | F
        traj, J = model_run(G)
        for q in traj:
            p = g.ap(q)
            if p in E or any(ginv.ap(p) in D for ginv, D in past):
                return False
        past.append((g.inv(), J))
        h = g * G['out']
    return True


def catalogue(prog):
    """Every component any input can use: (stage, object, pieces, start head, own unused cells)."""
    lay = layout(prog)
    levels, L, frames, edges = prog['levels'], lay['L'], lay['frames'], lay['edges']
    objs, insts = {}, []
    roads_in = {}
    for (l, i, b), e in edges.items():
        roads_in.setdefault((l + 1, e['target']), set()).add(e['road'])
    roads_in[(0, 0)] = {0}
    for l in range(L):
        for i in range(len(levels[l])):
            nd = node(frames[(l, i)], M1, M2, M3, K)
            ec = {b: route_cells(edges[(l, i, b)]['pieces'], edges[(l, i, b)]['src']) for b in (0, 1)}
            objs[(l, i)] = nd['cells'] | {nd['switch']} | ec[0] | ec[1]
            for k in sorted(roads_in.get((l, i), ())):
                for b in (0, 1):
                    Ps = node_route(k, M1, M2, M3, K, bool(b)) + edges[(l, i, b)]['pieces']
                    h = frames[(l, i)] * mergeEntry(k)
                    mine = nd['cells'] | ec[0] | ec[1] | ({nd['switch']} if b else set())
                    insts.append(dict(stage=l, obj=(l, i), Ps=Ps, h=h,
                                      F=mine - route_cells(Ps, h), name=f'node {l},{i} road {k} bit {b}'))
    for j in range(len(prog['sinks'])):
        sk = sink(frames[(L, j)])
        objs[(L, j)] = sk['cells']
        for k in sorted(roads_in.get((L, j), ())):
            Ps, h = sink_route(k), frames[(L, j)] * mergeEntry(k)
            insts.append(dict(stage=L, obj=(L, j), Ps=Ps, h=h, F=set(), name=f'sink {j} road {k}',
                              sink=sk['out']))
    return objs, insts


def check_components(prog, quiet=False):
    """The input-independent checks; True if all pass."""
    from node_chain import on_road
    objs, insts = catalogue(prog)
    for a in insts:
        a['zone'], a['junk'] = zone_and_junk(a['Ps'], a['h'])
    ok = True

    def fail(msg):
        nonlocal ok
        ok = False
        if not quiet:
            print('  FAIL', msg)
    for a in insts:
        if not internal_ok(a['Ps'], a['h'], a['F']):
            fail(f'internal: {a["name"]}')
        if not route_cells(a['Ps'], a['h']) <= objs[a['obj']]:
            fail(f'cells outside its object: {a["name"]}')
        for o, cells in objs.items():
            if o != a['obj'] and a['zone'] & cells:
                fail(f'{a["name"]} visits a cell of object {o}')
        for b in insts:
            if b['stage'] < a['stage'] and a['zone'] & b['junk']:
                fail(f'{a["name"]} visits junk of {b["name"]}')
        if 'sink' in a:
            for b in insts:
                if any(on_road(a['sink'], q) for q in b['junk']):
                    fail(f'junk of {b["name"]} on the road of {a["name"]}')
            for o, cells in objs.items():
                if o != a['obj'] and any(on_road(a['sink'], q) for q in cells):
                    fail(f'object {o} on the road of {a["name"]}')
    if not quiet:
        print(f'{len(insts)} components, {len(objs)} objects: '
              f'{"all checks pass" if ok else "SOME CHECK FAILS"}')
    return ok


def simulate_input(cells, h0, T, out):
    """Run the plain ant for T steps: it must stand on the sink's head, with the road ahead as a
    fresh head's."""
    from node_chain import head, run, on_road
    hb, pos, h = head(h0)
    black, p, hh, _ = run(cells | hb, pos, h, T)
    cb, cp, ch = head(out)
    if (p, hh) != (cp, ch):
        return False
    return all((q in black) == (q in cb) for q in black | cb if on_road(out, q))


if __name__ == '__main__':
    prog = MUXS if '--muxs' in sys.argv else PARITY3
    if '--and3' in sys.argv:
        prog = with_joins(AND3)
        print('levels:', prog['levels'])
    for a in sys.argv:
        if a.startswith('--and='):
            prog = with_joins(and_tree(int(a[6:])))
            print('levels:', [len(lv) for lv in prog['levels']], 'join levels:',
                  len(prog['levels']) - int(a[6:]))
    if '--components' in sys.argv:
        check_components(prog)
        sys.exit(0)
    ok, res = check(prog, simulate='--simulate' in sys.argv)
    print('all inputs correct' if ok else 'SOME INPUT FAILS')
