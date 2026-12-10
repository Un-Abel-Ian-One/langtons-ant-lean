import Lpl.Readout
open Ant

def showBits (w : List Color) : String := String.ofList (w.map (fun c => if c = 0 then '0' else '1'))

-- The 104 bits of one highway period, starting at step 9977 (0 = white, 1 = black).
#eval showBits (cycleWord start 9977 104)

-- That word as an element of G = ℤ² ⋊ ℤ/4 (rotation, translation in the ant's frame).
#eval cycle start 9977 104

-- The ant's frame when the highway starts, and one, two periods later.
#eval [(run 9977 start).frame, (run 10081 start).frame, (run 10185 start).frame]

-- Evidence (not proof!) of periodicity: compare bits for 3000 steps after 9977.
#eval
  let w := bits (run 9977 start) 3104
  (List.range 3000).all (fun i => w[i + 104]! == w[i]!)

-- frame_highway predicts the frame 10 periods later: act (frame at T) (g ^ 10).
#eval (act (run 9977 start).frame (cycle start 9977 104 ^ 10), (run (9977 + 10 * 104) start).frame)

-- The computed highway cycle is exactly the `g` that defines G'.
#eval decide (cycle start 9977 104 = g)
