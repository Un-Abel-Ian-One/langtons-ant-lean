#!/usr/bin/env python3
"""The conveyor as a merge gadget: different roads, one continuation.

A highway (the seed's SW highway from the origin, run for TRAIL_STEPS steps and frozen) leaves a
trail. A fresh highway heading SE that hits the trail at a right angle is carried back along it
and leaves heading NW (a half-turn). This tool checks that roads hitting the trail at different
points all continue as the *same* walk: after settling, each run is road 0's run step for step
(position, heading and the colour of every cell read), only later in time.

Since only one route of a layout is ever travelled, the damage a ride does to the trail never
matters, and the trail merges every road that hits it into one exit highway: the building block
of a branching-program compiler (routes that reach the same state continue as one).

For each road it reports where the road hits the trail and the delay relative to road 0.

Usage: python3 tools/merge_gadget.py [k ...]   (road k starts at (-150 - k, 10 - k))
"""
import sys

D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
SEED = {(-2, -4), (-2, -3), (-2, 0), (-2, 1), (-1, -5), (-1, -2), (-1, -1), (-1, 0), (-1, 1),
        (0, -6), (0, -5), (0, -4), (0, 0), (1, -6), (1, -5), (1, -4), (1, -3), (1, -2), (2, -5),
        (3, -4), (3, -3)}
TRAIL_STEPS = 6000


def R(r, q):
    x, y = q
    return [(x, y), (y, -x), (-x, -y), (-y, x)][r % 4]


def run(black, x, y, h, n):
    black = set(black)
    bits, pos, head = [], [], []
    for _ in range(n):
        c = (x, y) in black
        bits.append(c); pos.append((x, y)); head.append(h)
        if c:
            h = (h - 1) % 4; black.discard((x, y))
        else:
            h = (h + 1) % 4; black.add((x, y))
        x += D[h][0]; y += D[h][1]
    return black, bits, pos, head


def settle(bits, pos):
    n = len(bits)
    if not all(bits[i] == bits[i - 104] for i in range(n - 2000, n)):
        return None
    t = n - 104
    while t > 0 and bits[t - 1] == bits[t - 1 + 104]:
        t -= 1
    return t


TRAIL = run(SEED, 0, 0, 3, TRAIL_STEPS)[0]


def road(k, n=70000):
    """Road k: a fresh highway heading SE (the seed turned by 3 quarter-turns) from (-150-k, 10-k),
    on the line x + y = -140 - 2k; it hits the trail at (-70-k, -70-k)."""
    start = (-150 - k, 10 - k)
    cells = {(start[0] + R(3, q)[0], start[1] + R(3, q)[1]) for q in SEED}
    _, bits, pos, head = run(TRAIL | cells, start[0], start[1], (3 + 3) % 4, n)
    return start, settle(bits, pos), bits, pos, head


def main(ks):
    s0, T0, b0, p0, h0 = road(0)
    occ = {}
    for t in range(max(0, T0 - 3000), len(p0)):
        occ.setdefault((p0[t], h0[t]), []).append(t)
    for k in ks:
        start, T, b, p, h = road(k)
        if T is None:
            print(f'road {k}: no highway'); continue
        t = T + 500
        same = None
        for s in occ.get((p[t], h[t]), []):
            L = min(len(p) - t, len(p0) - s)
            if all(p[t + i] == p0[s + i] and h[t + i] == h0[s + i] and b[t + i] == b0[s + i]
                   for i in range(L)):
                same = (t - s, L); break
        line = start[0] + start[1]
        print(f'road {k:3}: line x + y = {line}, hits the trail at {(-70 - k, -70 - k)}, settles at '
              f'step {T}; ' + (f'identical to road 0, {same[0]:+d} steps later, for {same[1]} steps'
                               if same else 'NOT identical to road 0'))


if __name__ == '__main__':
    main([int(a) for a in sys.argv[1:]] or [0, 1, 2, 5, 13, 26, 52])
