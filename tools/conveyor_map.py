"""Map the conveyor: a highway hits an old trail at a right angle.

For each hit offset we record where the ant first touches the trail, whether and when it reaches
the trail's origin, which highway it finally leaves on (direction and track), and the group
element of each part of the walk, both in G = Z^2 x| Z/4 and projected to the readout group
G' = G / N (N = translations by the lattice spanned by (2, 2) and (2, -2)).
"""
from collections import Counter

D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
SEED = {(-2,-4),(-2,-3),(-2,0),(-2,1),(-1,-5),(-1,-2),(-1,-1),(-1,0),(-1,1),(0,-6),(0,-5),(0,-4),(0,0),
        (1,-6),(1,-5),(1,-4),(1,-3),(1,-2),(2,-5),(3,-4),(3,-3)}
NAME = {(-2, -2): "SW", (2, -2): "SE", (-2, 2): "NW", (2, 2): "NE"}

def R(r, q):
    x, y = q
    return [(x, y), (y, -x), (-x, -y), (-y, x)][r % 4]
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def sub(p, q): return (p[0] - q[0], p[1] - q[1])

def run(black, x, y, h, n):
    black = set(black); bits, pos, head = [], [], []
    for t in range(n):
        c = (x, y) in black; bits.append(c); pos.append((x, y)); head.append(h)
        if c: h = (h - 1) % 4; black.discard((x, y))
        else: h = (h + 1) % 4; black.add((x, y))
        x += D[h][0]; y += D[h][1]
    return black, bits, pos, head

def settle(bits, pos):
    n = len(bits)
    if not all(bits[i] == bits[i - 104] for i in range(n - 2000, n)): return None, None
    t = n - 104
    while t > 0 and bits[t - 1] == bits[t - 1 + 104]: t -= 1
    return NAME.get(sub(pos[-1], pos[-105]), "?"), t

def motion(pos, head, t1, t2):
    """The walk from step t1 to step t2 as an element of G, in the ant's frame at t1
    (heading 0 = north is the identity frame)."""
    return ((head[t2] - head[t1]) % 4, R(-head[t1], sub(pos[t2], pos[t1])))

def in_Gprime(m):
    """Project to G' = G / N: rotation mod 4 and the translation's class mod N."""
    r, (a, b) = m
    return (r, (a + b) % 4, (a - b) % 4)

TRAIL, _, _, _ = run(SEED, 0, 0, 3, 6000)   # the old trail, frozen

def ride(start, rot):
    """A fresh highway (the seed rotated by `rot` quarter-turns, placed at `start`) hits the trail."""
    cells = {add(start, R(rot, q)) for q in SEED}
    _, bits, pos, head = run(TRAIL | cells, start[0], start[1], (3 + rot) % 4, 40000)
    touch = next(k for k, p in enumerate(pos) if p in TRAIL and k > 50)
    home = next((k for k, p in enumerate(pos) if k > touch and abs(p[0]) <= 3 and abs(p[1]) <= 3), None)
    d, T = settle(bits, pos)
    track = (pos[-1][0] + pos[-1][1]) if d in ("NW", "SE") else (pos[-1][0] - pos[-1][1])
    return dict(touch=touch, hit=pos[touch], home=home, exit=d, settle=T, track=track,
                ride=motion(pos, head, touch, T), total=motion(pos, head, 0, T),
                ride_G1=in_Gprime(motion(pos, head, touch, T)),
                total_G1=in_Gprime(motion(pos, head, 0, T)))

if __name__ == "__main__":
    for label, rot, starts in [
        ("heading SE, hitting from the NW side", 3, [(-150 - k, 10 + k) for k in range(0, 110)]),
        ("heading NW, hitting from the SE side", 1, [(10 + k, -150 - k) for k in range(0, 110)]),
    ]:
        rs = [ride(s, rot) for s in starts]
        print(f"=== {label} ({len(rs)} offsets) ===")
        print("  exit direction:", Counter(r["exit"] for r in rs))
        print("  reached the trail's origin:", sum(r["home"] is not None for r in rs), "of", len(rs))
        print("  exit track (perpendicular coordinate):", Counter(r["track"] for r in rs).most_common(6))
        print("  ride duration (touch -> new highway):",
              min(r["settle"] - r["touch"] for r in rs), "to", max(r["settle"] - r["touch"] for r in rs))
        print("  ride element in G' (rot, (a+b) mod 4, (a-b) mod 4):", Counter(r["ride_G1"] for r in rs))
        print("  whole-walk element in G':", Counter(r["total_G1"] for r in rs))
        print("  ride element in G, by rotation:", Counter(r["ride"][0] for r in rs))
        for r in rs[:4]:
            print("   ", {k: r[k] for k in ("hit", "touch", "home", "exit", "settle", "track", "ride")})

def depth_scan():
    """Vary where along the trail the highway hits: incoming SE highways on tracks x + y = c."""
    print("=== depth scan: SE highways hitting the trail at different depths ===")
    rows = []
    for c in range(-20, -221, -2):
        r = ride((c // 2 - 50, c // 2 + 50), 3)
        rows.append((c, r))
    print("  exit direction:", Counter(r["exit"] for _, r in rows))
    print("  reached the trail's origin:", sum(r["home"] is not None for _, r in rows), "of", len(rows))
    print("  ride element in G':", Counter(r["ride_G1"] for _, r in rows))
    print("  ride rotation in G:", Counter(r["ride"][0] for _, r in rows))
    print("  exit track:", Counter(r["track"] for _, r in rows).most_common(5))
    print("  depth (x+y of track) -> hit point, ride element in G, ride in G'")
    for c, r in rows[::8]:
        print(f"    {c:5d}: hit {r['hit']}, ride {r['ride']}, G' {r['ride_G1']}, exit {r['exit']} track {r['track']}")
    return rows

if __name__ == "__main__":
    depth_scan()
