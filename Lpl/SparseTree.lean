import Lpl.SparseCert

/-!
# A tree layout for large sparse certificates

A sparse certificate (`Lpl/SparseCert.lean`) reads its node table and hash table through `look`,
`find` and `fneg`, which can be any functions: every answer is checked, so how the tables are
stored needs no proof. The list layout (`fslot`) walks the list of 32-number groups to reach an
entry, which is cheap for tables of a few groups but costs more and more as they grow: the
graph of `imp_cases` has 1,836 numbers of nodes and 5,507 of hash slots, and its checks spend
most of their time walking.

Here the same numbers, 500 entries each, sit at the leaves of a binary tree, and the bits of the
number's index choose the way down: 11 steps for the nodes of `imp_cases`, 13 for its hash
table, instead of walks of hundreds of cells. The lookups are otherwise those of the list layout:
the same packing, hash functions and probing.
-/

namespace Ant

/-- A binary tree with numbers at its leaves. -/
inductive PackTree where
  | leaf (x : ℕ)
  | node (l r : PackTree)

/-- Leaf `g` of a tree of depth `d`: bit `d - 1` of `g` picks the subtree, and so on down. A leaf
higher up stands for a subtree of leaves with that number (the generator uses `leaf 0` to pad
the tree out to a power of two). -/
def PackTree.get : PackTree → ℕ → ℕ → ℕ
  | .leaf x, _, _ => x
  | .node _ _, 0, _ => 0
  | .node l r, d + 1, g => if (g >>> d) % 2 = 0 then l.get d g else r.get d g

/-- Entry `idx` of a table packed `bits` bits per entry and 500 entries per number, the numbers
at the leaves of a tree of depth `D`. -/
def tslot (T : PackTree) (D bits idx : ℕ) : ℕ :=
  (T.get D (idx / 500) >>> (bits * (idx % 500))) &&& (2 ^ bits - 1)

/-- The nodes, kind, size and value, as `spLook`, `spSize` and `spVal` read them. -/
def tLook (T : PackTree) (D len i : ℕ) : Option Node :=
  if i < len then some (spUnpack (tslot T D 64 i)) else none

def tSize (T : PackTree) (D i : ℕ) : ℕ := tslot T D 64 i >>> 46 &&& 1023

def tVal (T : PackTree) (D i : ℕ) : ℕ := tslot T D 64 i >>> 56 &&& 255

theorem tLook_none (T : PackTree) (D len : ℕ) : ∀ i, len ≤ i → tLook T D len i = none := by
  intro i hi; simp [tLook, show ¬ i < len by omega]

/-- Linear probing as in `hprobe`, in a hash table stored as a tree of depth `DH`. -/
def tprobe (H : PackTree) (DH P : ℕ) (look : ℕ → Option Node) (nd : Node) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, h =>
    let x := tslot H DH 22 (h % P)
    if look x = some nd then x else tprobe H DH P look nd fuel (h + 1)

/-- The node `j → k`, from the hash table (as `hashedFind`). -/
def treeFind (T H : PackTree) (DT DH len P j k : ℕ) : ℕ :=
  tprobe H DH P (tLook T DT len) (.imp j k) 64 (hashImp j k)

/-- The node `¬j`, from the hash table (as `hashedFneg`). -/
def treeFneg (T H : PackTree) (DT DH len P j : ℕ) : ℕ :=
  tprobe H DH P (tLook T DT len) (.neg j) 64 (hashNeg j)

end Ant
