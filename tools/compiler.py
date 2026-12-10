"""Layout compiler: decision tree -> ant configuration (switch cells per input bit).

Builds the 3-bit checker for phi(a,b,c) = (a or b) and (not a or c) and (not b or not c).
Valid iff the ant finally runs away to the north-west.
"""
import itertools, json, sys

D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
SEED = {(-2,-4),(-2,-3),(-2,0),(-2,1),(-1,-5),(-1,-2),(-1,-1),(-1,0),(-1,1),(0,-6),(0,-5),
        (0,-4),(0,0),(1,-6),(1,-5),(1,-4),(1,-3),(1,-2),(2,-5),(3,-4),(3,-3)}
DIRS = {"SW": (-2, -2), "SE": (2, -2), "NW": (-2, 2), "NE": (2, 2)}
NAME = {v: k for k, v in DIRS.items()}
P = 104

def phi(a, b, c):
    return (a or b) and ((not a) or c) and ((not b) or (not c))

cells = {"a": [], "b": [], "c": []}          # switch cells for each input bit

def config(assign):
    """Black cells for an input assignment {var: 0/1}."""
    s = set(SEED)
    for v, cs in cells.items():
        if assign.get(v, 0):
            s |= set(cs)
    return s

def simulate(black, n, x=0, y=0, h=3, snap_at=()):
    black = set(black); bits = []; pos = []; snaps = {}
    for t in range(n):
        if t in snap_at:
            snaps[t] = ((x, y), h, frozenset(black))
        c = (x, y) in black; bits.append(c); pos.append((x, y))
        if c: h = (h - 1) % 4; black.discard((x, y))
        else: h = (h + 1) % 4; black.add((x, y))
        x += D[h][0]; y += D[h][1]
    if n in snap_at:
        snaps[n] = ((x, y), h, frozenset(black))
    return bits, pos, snaps, (black, x, y, h)

def settle_time(bits):
    """Earliest t such that bits are 104-periodic from t to the end (None if not periodic at the end)."""
    n = len(bits)
    if any(bits[i] != bits[i - P] for i in range(n - 2000, n)):
        return None
    t = n - P
    while t > 0 and bits[t - 1] == bits[t - 1 + P]:
        t -= 1
    return t

def direction(pos):
    return NAME.get((pos[-1][0] - pos[-1 - P][0], pos[-1][1] - pos[-1 - P][1]))

def cert_at(black, T):
    """Check the highway certificate at step T (period 104). Returns (v, m) or None."""
    _, pos, snaps, _ = simulate(black, T + P, snap_at={T, T + P})
    (pa, ha, Ba), (pb, hb, Bb) = snaps[T], snaps[T + P]
    v = (pb[0] - pa[0], pb[1] - pa[1]); dot = lambda q: q[0] * v[0] + q[1] * v[1]
    if ha != hb or v == (0, 0): return None
    m = min(dot(pos[T + i]) for i in range(P))
    ok = all((q[0] + v[0], q[1] + v[1]) in Bb for q in Ba if dot(q) >= m) and \
         all((r[0] - v[0], r[1] - v[1]) in Ba for r in Bb if dot((r[0] - v[0], r[1] - v[1])) >= m)
    return (v, m) if ok else None

def find_cert(black, n):
    bits, pos, _, _ = simulate(black, n)
    t = settle_time(bits)
    if t is None: return None
    for T in range(t, n - P - 1, P // 4):
        r = cert_at(black, T)
        if r: return T, r[0], r[1], direction(pos)
    return None

def place_switch(assign, var, target, horizon=60000, ahead_periods=25, cond=None, window=10):
    """Put a switch for `var` on the route taken by `assign` (var's earlier cells included),
    turning that route's highway towards `target`."""
    black = config(assign)
    bits, pos, _, _ = simulate(black, horizon)
    t = settle_time(bits)
    assert t is not None, f"route {assign} has not settled"
    v = DIRS[direction(pos)]
    T0 = t + ahead_periods * P
    while cond and not cond(pos[T0]): T0 += P
    _, _, snaps, _ = simulate(black, T0, snap_at={T0})
    (x0, y0), h0, B0 = snaps[T0]
    visited = set(pos[:T0])
    # coordinates along / across the highway
    along = lambda q: (q[0] * v[0] + q[1] * v[1]) // 2
    across = lambda q: (-q[0] * v[1] + q[1] * v[0]) // 2
    recent = pos[T0 - 4 * P:T0]
    umin, umax = min(map(across, recent)), max(map(across, recent))
    s0 = along((x0, y0)) + 20
    placed = {c for cs in cells.values() for c in cs}
    best = None
    for s in range(s0, s0 + window):
        for u in range(umin - 3, umax + 4):
            # invert (along, across) -> (x, y): along = (vx x + vy y)/2, across = (-vy x + vx y)/2
            ax, ay = v[0] // 2, v[1] // 2
            # inverse of the matrix [[ax, ay], [-ay, ax]] (determinant 2)
            if (ax * s - ay * u) % 2: continue
            x = (ax * s - ay * u) // 2; y = (ay * s + ax * u) // 2
            c = (x, y)
            assert along(c) == s and across(c) == u
            if c in visited or c in placed or c in B0: continue
            b2, p2, _, _ = simulate(B0 | {c}, 25000, x0, y0, h0)
            st = settle_time(b2)
            if st is None or direction(p2) != target: continue
            if best is None or st < best[0]: best = (st, c)
    assert best, f"no switch found for {var} on route {assign} towards {target}"
    cells[var].append(best[1])
    print(f"  switch for {var} on route {assign}: cell {best[1]} turns {direction(pos)} -> {target} "
          f"(settles {best[0]} steps after step {T0})", flush=True)

print("building the tree", flush=True)
cells["a"].append((-41, -43))                                   # root: a=1 turns SW -> SE
place_switch({"a": 0}, "b", "NW")                               # route SW: b=1 turns NW
place_switch({"a": 1}, "b", "NE")                               # route SE: b=1 turns NE
place_switch({"a": 0, "b": 1}, "c", "SW")                       # route NW: c=1 turns away (SW)
place_switch({"a": 1, "b": 0}, "c", "NE")                       # route SE: c=1 turns NE ...
place_switch({"a": 1, "b": 0, "c": 1}, "c", "NW",               # ... then NW, once clear of the seed
             cond=lambda q: q[0] + q[1] >= 40)
print("cells:", json.dumps(cells), flush=True)

print("verifying all 8 inputs (all cells present)", flush=True)
results = {}
for a, b, c in itertools.product((0, 1), repeat=3):
    black = config({"a": a, "b": b, "c": c})
    r = find_cert(black, 90000)
    assert r, f"input {a}{b}{c}: no certificate found"
    T, v, m, d = r
    ok = (d == "NW") == bool(phi(a, b, c))
    results[f"{a}{b}{c}"] = {"T": T, "v": v, "m": m, "dir": d, "phi": bool(phi(a, b, c)), "ok": ok}
    print(f"  input {a}{b}{c}: phi={int(bool(phi(a,b,c)))}  final highway {d}  certificate at T={T} m={m}  "
          f"{'OK' if ok else 'WRONG'}", flush=True)
json.dump({"cells": cells, "results": results}, open(sys.argv[1] if len(sys.argv) > 1 else "tree3.json", "w"))
