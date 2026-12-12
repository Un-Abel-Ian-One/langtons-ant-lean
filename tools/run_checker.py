#!/usr/bin/env python3
"""Run the ant as a resolution-proof checker.

The layout comes from tools/compact_layout.json, exported from Lean by tools/ExportLayout.lean:
the compact checker of Lpl/CompactChecker.lean. A 21-bit proof is written into the grid (the
switch cells of its true literals are black, plus the 21-cell seed), the ant runs, and the
direction of the highway it ends on is the verdict:

    south-east  ->  ACCEPT  (a valid resolution refutation of F)
    south-west  ->  REJECT

Lean proves this for every input (`ant_checks_resolution_compact`); this script just watches
it happen, as an independent simulation.

Usage:
    python3 tools/run_checker.py                         # the refutation and the wrong pivot
    python3 tools/run_checker.py --proof 0001001010...   # any 21-bit string
    python3 tools/run_checker.py --name zeros --png out.png
    python3 tools/run_checker.py --all-valid

Names: refutation, wrong_pivot, zeros, valid0 .. valid3.
--png FILE draws the ant's route (needs Pillow).
"""

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]  # heading 0 = north, turning right = +1 (as in Lean)
PERIOD = 104


def load_layout(path=HERE / "compact_layout.json"):
    with open(path) as f:
        return json.load(f)


def written_cells(layout, proof):
    """The black cells for this input: the seed plus the switch cells of true literals."""
    n = layout["bits"]
    if len(proof) != n or set(proof) - {"0", "1"}:
        raise ValueError(f"a proof is {n} characters, each 0 or 1")

    def x(v):
        return proof[v] == "1" if v < n else True  # every other variable (the constant) is true

    switches = [tuple(c["pos"]) for c in layout["cells"] if x(c["var"]) == c["pol"]]
    seed = [tuple(p) for p in layout["seed"]["black"]]
    return seed, switches


def simulate(layout, black0, max_steps=200_000_000, track=None):
    """Run until the ant is on a highway with nothing ahead of it. Returns (verdict, steps,
    shift). `track(x, y)` is called on every step, if given."""
    black = set(black0)
    x, y = layout["seed"]["pos"]
    h = layout["seed"]["heading"]
    bits = []
    xs, ys = [p[0] for p in black0], [p[1] for p in black0]
    lo_x, hi_x, lo_y, hi_y = min(xs), max(xs), min(ys), max(ys)
    corners = [(lo_x, lo_y), (lo_x, hi_y), (hi_x, lo_y), (hi_x, hi_y)]
    history = []  # positions over the last period
    t = 0
    chunk = 50_000
    while t < max_steps:
        for _ in range(chunk):
            p = (x, y)
            if p in black:
                bits.append(1)
                h = (h - 1) & 3
                black.discard(p)
            else:
                bits.append(0)
                h = (h + 1) & 3
                black.add(p)
            dx, dy = DIRS[h]
            x += dx
            y += dy
            if track:
                track(x, y)
            history.append((x, y))
        t += chunk
        del history[:-PERIOD - 1]
        if len(bits) > 20 * PERIOD:
            bits = bits[-20 * PERIOD:]
        # On a highway: the last 20 periods repeat, and no starting cell lies ahead.
        if not all(bits[i] == bits[i - PERIOD] for i in range(PERIOD, len(bits))):
            continue
        sx, sy = x - history[0][0], y - history[0][1]
        if (sx, sy) == (0, 0):
            continue
        if all((cx - x) * sx + (cy - y) * sy < -50 for cx, cy in corners):
            if [sx, sy] == layout["shift_accept"]:
                return "ACCEPT", t, (sx, sy)
            if [sx, sy] == layout["shift_reject"]:
                return "REJECT", t, (sx, sy)
            return "OTHER HIGHWAY", t, (sx, sy)
    return "NO VERDICT", t, None


def draw(path, layout, proof, seed, switches, visited, scale, origin, verdict, size):
    from PIL import Image, ImageDraw

    W, H = size
    img = Image.new("RGB", (W, H), "white")
    d = ImageDraw.Draw(img)
    ox, oy = origin

    def px(cx, cy):
        return ((cx - ox) // scale, H - 1 - (cy - oy) // scale)

    for (u, v) in visited:
        d.point((u, H - 1 - v), fill=(90, 90, 90))
    used = set(switches)
    for c in layout["cells"]:
        p = tuple(c["pos"])
        u, v = px(*p)
        if p in used:
            d.ellipse((u - 4, v - 4, u + 4, v + 4), fill=(200, 30, 30))
        else:
            d.ellipse((u - 3, v - 3, u + 3, v + 3), outline=(150, 170, 220))
    u, v = px(0, 0)
    d.ellipse((u - 5, v - 5, u + 5, v + 5), fill=(20, 150, 60))
    d.text((8, 8), f"proof {proof}", fill="black")
    d.text((8, 22), f"verdict: {verdict}", fill="black")
    d.text((8, 36), "green: start   red: switch cells written by this proof   "
                    "blue rings: switch cells left white", fill="black")
    img.save(path)


def run_one(layout, label, proof, png=None):
    seed, switches = written_cells(layout, proof)
    track = None
    visited = set()
    if png:
        allc = [tuple(c["pos"]) for c in layout["cells"]] + seed
        xs, ys = [p[0] for p in allc], [p[1] for p in allc]
        lo_x, hi_x, lo_y, hi_y = min(xs) - 400, max(xs) + 400, min(ys) - 400, max(ys) + 400
        scale = max(1, -(-max(hi_x - lo_x, hi_y - lo_y) // 1200))
        size = ((hi_x - lo_x) // scale + 1, (hi_y - lo_y) // scale + 1)

        def track(cx, cy):
            if lo_x <= cx <= hi_x and lo_y <= cy <= hi_y:
                visited.add(((cx - lo_x) // scale, (cy - lo_y) // scale))

    verdict, steps, shift = simulate(layout, seed + switches, track=track)
    expected = "ACCEPT" if proof in layout["valid_proofs"] else "REJECT"
    print(f"{label:12} {proof}  {verdict:7} after {steps:,} steps"
          f"  (highway shift {shift}; Lean's checker says {expected})")
    if png:
        draw(png, layout, proof, seed, switches, visited, scale, (lo_x, lo_y), verdict, size)
        print(f"{'':12} route drawn to {png}")
    return verdict == expected


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--proof", help="a 21-bit string")
    ap.add_argument("--name", help="refutation, wrong_pivot, zeros, valid0 .. valid3")
    ap.add_argument("--all-valid", action="store_true", help="run all 4 valid refutations")
    ap.add_argument("--png", help="draw the route to this file (one input only)")
    args = ap.parse_args()

    layout = load_layout()
    named = {"refutation": layout["refutation"], "wrong_pivot": layout["wrong_pivot"],
             "zeros": "0" * layout["bits"]}
    named.update({f"valid{i}": p for i, p in enumerate(layout["valid_proofs"])})

    if args.proof:
        jobs = [("input", args.proof)]
    elif args.name:
        jobs = [(args.name, named[args.name])]
    elif args.all_valid:
        jobs = [(f"valid{i}", p) for i, p in enumerate(layout["valid_proofs"])]
    else:
        jobs = [("refutation", named["refutation"]), ("wrong_pivot", named["wrong_pivot"])]
    if args.png and len(jobs) > 1:
        sys.exit("--png draws one input: use it with --proof or --name")

    print(f"layout: {len(layout['cells'])} switch cells "
          f"({layout['tree_branch_nodes']} tree nodes plus forced turns)")
    ok = all(run_one(layout, label, proof, args.png) for label, proof in jobs)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
