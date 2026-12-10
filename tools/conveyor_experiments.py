"""Three conveyor experiments: re-riding a damaged trail, closing a loop once, other approach directions."""
from collections import Counter
D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
SEED = {(-2,-4),(-2,-3),(-2,0),(-2,1),(-1,-5),(-1,-2),(-1,-1),(-1,0),(-1,1),(0,-6),(0,-5),(0,-4),(0,0),
        (1,-6),(1,-5),(1,-4),(1,-3),(1,-2),(2,-5),(3,-4),(3,-3)}
NAME = {(-2, -2): "SW", (2, -2): "SE", (-2, 2): "NW", (2, 2): "NE"}

def R(r, q):
    x, y = q
    return [(x, y), (y, -x), (-x, -y), (-y, x)][r % 4]
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def apply(m, q): return add(m[1], R(m[0], q))
def mul(m, n): return ((m[0] + n[0]) % 4, add(m[1], R(m[0], n[1])))
V = (-2, -2); gL = (3, (-35, -48)); cellL = (-41, -43)

def seed_at(m):
    """The seed moved by the rigid motion m: its cells, the ant's position and heading."""
    return {apply(m, q) for q in SEED}, m[1], (3 + m[0]) % 4

def run(black, x, y, h, n):
    black = set(black); bits = []; pos = []
    for t in range(n):
        c = (x, y) in black; bits.append(c); pos.append((x, y))
        if c: h = (h - 1) % 4; black.discard((x, y))
        else: h = (h + 1) % 4; black.add((x, y))
        x += D[h][0]; y += D[h][1]
    return black, bits, pos

def verdict(bits, pos):
    n = len(bits)
    if all(bits[i] == bits[i - 104] for i in range(n - 2000, n)):
        t = n - 104
        while t > 0 and bits[t - 1] == bits[t - 1 + 104]: t -= 1
        return NAME.get((pos[-1][0] - pos[-105][0], pos[-1][1] - pos[-105][1]), "?"), t
    return "no highway", None

def near(p, q, r=4): return abs(p[0] - q[0]) <= r and abs(p[1] - q[1]) <= r

# the old trail: the seed's SW highway for 6000 steps, frozen
TRAIL, _, _ = run(SEED, 0, 0, 3, 6000)

def report(label, black, m, n=60000):
    cells, (x, y), h = seed_at(m)
    _, bits, pos = run(black | cells, x, y, h, n)
    d, t = verdict(bits, pos)
    touch = next((k for k, p in enumerate(pos) if p in black and k > 50), None)
    home = next((k for k, p in enumerate(pos) if near(p, (0, 0)) and k > 50), None)
    return label, d, t, touch, home

print("=== Experiment 1: re-riding a damaged conveyor ===")
first, _, _ = run(TRAIL | seed_at((3, (-150, 10)))[0], -150, 10, 2, 30000)   # first ride, then freeze
damaged = {q for q in first if abs(q[0] - q[1]) <= 40 and q[0] + q[1] < 30}   # keep the trail region
print("  cells in trail region: original", len({q for q in TRAIL if abs(q[0]-q[1]) <= 40}),
      "| after the first ride", len(damaged))
outs = [report(f"offset {k}", damaged, (3, (-150 - k, 10 + k))) for k in range(0, 40, 2)]
print("  second rides:", Counter(o[1] for o in outs))
print("  returned to the origin in", sum(o[4] is not None for o in outs), "of", len(outs), "runs")
for o in outs[:5]: print("   ", o)

print("=== Experiment 2: closing a loop once (one ant, three left turns) ===")
for d1, d2, d3 in [(60, 80, 30), (60, 100, 40), (70, 90, 20)]:
    g = (0, (0, 0)); cells = set(SEED); heads = [g]
    for d in (d1, d2, d3):
        q = mul(g, (0, (d * V[0], d * V[1])))
        cells.add(apply(q, cellL))             # left-turn switch d periods along this leg
        g = mul(q, gL); heads.append(g)
    _, bits, pos = run(cells, 0, 0, 3, 120000)
    dfin, t = verdict(bits, pos)
    trail1 = set(run(SEED, 0, 0, 3, d1 * 104)[0])
    touch = next((k for k, p in enumerate(pos) if k > (d1 + d2 + d3) * 104 + 3 * 2599 and p in trail1), None)
    home = next((k for k, p in enumerate(pos) if touch and k > touch and near(p, (0, 0))), None)
    print(f"  legs {d1},{d2},{d3}: final {dfin} (settled from {t}); hits own first trail at step {touch};"
          f" back at origin at step {home}; ant ends at {pos[-1]}")

print("=== Experiment 3: other approach directions ===")
tests = {
  "NW into the trail from the SE side": [(1, (-20 + k, -150 - k)) for k in range(0, 40, 2)],
  "NE head-on into the trail's far tip": [(2, (-180 + k, -180 - k)) for k in range(-12, 13, 2)],
  "SW chasing the trail into its origin": [(0, (60 + k, 60 - k)) for k in range(-12, 13, 2)],
}
for label, ms in tests.items():
    outs = [report(label, TRAIL, m) for m in ms]
    print(f"  {label}: {dict(Counter(o[1] for o in outs))}; returned to origin in "
          f"{sum(o[4] is not None for o in outs)} of {len(outs)}")
