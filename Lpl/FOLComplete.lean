import Lpl.FOLEncoding
import Lpl.DerivComplete

/-!
# Every first-order derivation has an accepted encoding

**`encCheckFor_complete`**: a derivation of `φ` that the first-order `checkDeriv` accepts, within
the sizes (`Fits`), has an encoding that `encCheckFor φ` accepts. With `encCheckFor_provable`, the
encoded checker accepts exactly the derivations (as far as they fit).

* **The table** stores every formula and argument list the derivation mentions (`Item`), closed
  under children, each **once** and children before parents (`addI` only ever appends). Then
  every equality `checkDeriv` asks for is a pointer equality.
* **The claims**: for each `∀`-elimination line `∀ φ → φ[y]`, the claims that `φ` and its parts,
  renamed by `inst y` under their binders, are the parts of `φ[y]` (`genF`, children first, the
  root last); for each `∀` over `→` line, the same for `φ↑`. Claims may repeat.
* **The bits**: every record (node, claim, line) is a list of fields `(value, width)`; one lemma
  (`field_read`) reads any field back.
-/

namespace Ant
namespace FOL

/-! ## Items: formulas and argument lists -/

/-- What a node of the table holds: a formula or an argument list. -/
inductive Item
  | fm (φ : Formula)
  | ls (xs : List ℕ)
  deriving DecidableEq

/-- An item's children. -/
def Item.children : Item → List Item
  | .fm (.atom _ xs) => [.ls xs]
  | .fm (.neg φ) => [.fm φ]
  | .fm (.imp φ ψ) => [.fm φ, .fm ψ]
  | .fm (.all φ) => [.fm φ]
  | .ls [] => []
  | .ls (_ :: vs) => [.ls vs]

/-- Append an item unless it is there. -/
def ins (a : List Item) (i : Item) : List Item := if i ∈ a then a else a ++ [i]

/-- Add an argument list after its tails. -/
def addL (acc : List Item) : List ℕ → List Item
  | [] => ins acc (.ls [])
  | v :: vs => ins (addL acc vs) (.ls (v :: vs))

/-- Add a formula after its parts. -/
def addF (acc : List Item) : Formula → List Item
  | .atom r xs => ins (addL acc xs) (.fm (.atom r xs))
  | .neg φ => ins (addF acc φ) (.fm (.neg φ))
  | .imp φ ψ => ins (addF (addF acc φ) ψ) (.fm (.imp φ ψ))
  | .all φ => ins (addF acc φ) (.fm (.all φ))

/-- Add an item after its parts. -/
def addI (acc : List Item) : Item → List Item
  | .fm φ => addF acc φ
  | .ls xs => addL acc xs

/-- No item twice, and every item's children come earlier. -/
def Good (L : List Item) : Prop :=
  L.Nodup ∧ ∀ i ∈ L, ∀ c ∈ i.children, c ∈ L ∧ L.idxOf c < L.idxOf i

theorem ins_prefix (a : List Item) (i : Item) : ∃ e, ins a i = a ++ e := by
  unfold ins; split_ifs
  · exact ⟨[], by simp⟩
  · exact ⟨[i], rfl⟩

theorem mem_ins_self (a : List Item) (i : Item) : i ∈ ins a i := by
  unfold ins; split_ifs with h
  · exact h
  · simp

theorem addL_prefix (acc : List Item) : ∀ xs, ∃ e, addL acc xs = acc ++ e
  | [] => ins_prefix _ _
  | v :: vs => by
    obtain ⟨e1, h1⟩ := addL_prefix acc vs
    obtain ⟨e2, h2⟩ := ins_prefix (addL acc vs) (.ls (v :: vs))
    exact ⟨e1 ++ e2, by rw [addL, h2, h1, List.append_assoc]⟩

theorem addF_prefix : ∀ (acc : List Item) (φ : Formula), ∃ e, addF acc φ = acc ++ e
  | acc, .atom r xs => by
    obtain ⟨e1, h1⟩ := addL_prefix acc xs
    obtain ⟨e2, h2⟩ := ins_prefix (addL acc xs) (.fm (.atom r xs))
    exact ⟨e1 ++ e2, by rw [addF, h2, h1, List.append_assoc]⟩
  | acc, .neg φ => by
    obtain ⟨e1, h1⟩ := addF_prefix acc φ
    obtain ⟨e2, h2⟩ := ins_prefix (addF acc φ) (.fm (.neg φ))
    exact ⟨e1 ++ e2, by rw [addF, h2, h1, List.append_assoc]⟩
  | acc, .imp φ ψ => by
    obtain ⟨e1, h1⟩ := addF_prefix acc φ
    obtain ⟨e2, h2⟩ := addF_prefix (addF acc φ) ψ
    obtain ⟨e3, h3⟩ := ins_prefix (addF (addF acc φ) ψ) (.fm (.imp φ ψ))
    exact ⟨e1 ++ e2 ++ e3, by rw [addF, h3, h2, h1]; simp⟩
  | acc, .all φ => by
    obtain ⟨e1, h1⟩ := addF_prefix acc φ
    obtain ⟨e2, h2⟩ := ins_prefix (addF acc φ) (.fm (.all φ))
    exact ⟨e1 ++ e2, by rw [addF, h2, h1, List.append_assoc]⟩

theorem addI_prefix (acc : List Item) (i : Item) : ∃ e, addI acc i = acc ++ e := by
  cases i
  · exact addF_prefix _ _
  · exact addL_prefix _ _

theorem mem_addI_of_mem {acc : List Item} {j : Item} (i : Item) (h : j ∈ acc) : j ∈ addI acc i := by
  obtain ⟨e, he⟩ := addI_prefix acc i
  rw [he]; exact List.mem_append_left _ h

theorem mem_addI_self (acc : List Item) : ∀ i, i ∈ addI acc i
  | .fm (.atom _ _) | .fm (.neg _) | .fm (.imp _ _) | .fm (.all _) | .ls [] | .ls (_ :: _) =>
    mem_ins_self _ _

theorem idxOf_append_of_mem {L E : List Item} {i : Item} (h : i ∈ L) :
    (L ++ E).idxOf i = L.idxOf i := by
  simp [List.idxOf_append, h]

theorem good_ins {a : List Item} {i : Item} (ha : Good a) (hc : ∀ c ∈ i.children, c ∈ a) :
    Good (ins a i) := by
  unfold ins
  split_ifs with hi
  · exact ha
  refine ⟨List.nodup_append.2 ⟨ha.1, List.nodup_singleton _, ?_⟩, ?_⟩
  · intro y hy z hz hyz
    rw [List.mem_singleton] at hz
    exact hi (hz ▸ hyz ▸ hy)
  intro j hj c hcj
  rcases List.mem_append.1 hj with hj | hj
  · obtain ⟨h1, h2⟩ := ha.2 j hj c hcj
    refine ⟨List.mem_append_left _ h1, ?_⟩
    rw [idxOf_append_of_mem h1, idxOf_append_of_mem hj]; exact h2
  · rw [List.mem_singleton] at hj; subst hj
    have h1 := hc c hcj
    refine ⟨List.mem_append_left _ h1, ?_⟩
    rw [idxOf_append_of_mem h1, List.idxOf_append]
    simp [hi, List.idxOf_lt_length_of_mem h1]

theorem mem_addL_of_mem {acc : List Item} {j : Item} (xs : List ℕ) (h : j ∈ acc) :
    j ∈ addL acc xs := mem_addI_of_mem (.ls xs) h

theorem mem_addF_of_mem {acc : List Item} {j : Item} (φ : Formula) (h : j ∈ acc) :
    j ∈ addF acc φ := mem_addI_of_mem (.fm φ) h

theorem mem_addL_self (acc : List Item) (xs : List ℕ) : Item.ls xs ∈ addL acc xs :=
  mem_addI_self acc (.ls xs)

theorem mem_addF_self (acc : List Item) (φ : Formula) : Item.fm φ ∈ addF acc φ :=
  mem_addI_self acc (.fm φ)

theorem good_addL {acc : List Item} (h : Good acc) : ∀ xs, Good (addL acc xs)
  | [] => good_ins h (by simp [Item.children])
  | v :: vs => good_ins (good_addL h vs) (by simp [Item.children, mem_addL_self])

theorem good_addF : ∀ {acc : List Item}, Good acc → ∀ φ, Good (addF acc φ)
  | acc, h, .atom r xs => good_ins (good_addL h xs) (by simp [Item.children, mem_addL_self])
  | acc, h, .neg φ => good_ins (good_addF h φ) (by simp [Item.children, mem_addF_self])
  | acc, h, .imp φ ψ => good_ins (good_addF (good_addF h φ) ψ) (by
      simp only [Item.children, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · exact mem_addF_of_mem _ (mem_addF_self _ _)
      · exact mem_addF_self _ _)
  | acc, h, .all φ => good_ins (good_addF h φ) (by simp [Item.children, mem_addF_self])

/-- **Adding keeps the table good.** -/
theorem good_addI (acc : List Item) (h : Good acc) : ∀ i, Good (addI acc i)
  | .fm φ => good_addF h φ
  | .ls xs => good_addL h xs

theorem good_nil : Good [] := ⟨List.nodup_nil, by simp⟩

/-- The table of a list of items. -/
def tableOf (is : List Item) : List Item := is.foldl addI []

theorem good_foldl (is : List Item) : ∀ acc, Good acc → Good (is.foldl addI acc) := by
  induction is with
  | nil => intro acc h; exact h
  | cons i is ih => intro acc h; exact ih _ (good_addI acc h i)

theorem mem_foldl (is : List Item) :
    ∀ acc, ∀ j, (j ∈ acc ∨ j ∈ is) → j ∈ is.foldl addI acc := by
  induction is with
  | nil => intro acc j h; simpa using h
  | cons i is ih =>
    intro acc j h
    apply ih
    rcases h with h | h
    · exact Or.inl (mem_addI_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (mem_addI_self _ _)
      · exact Or.inr h

/-! ## Records of fields -/

/-- A record: fields `(value, width)`, written one after the other. -/
def recBits (r : List (ℕ × ℕ)) : List Bool := r.flatMap fun p => Dims.bitsOf p.1 p.2

/-- Where field `j` of a record starts. -/
def off (r : List (ℕ × ℕ)) (j : ℕ) : ℕ := ((r.take j).map Prod.snd).sum

theorem recBits_length (r : List (ℕ × ℕ)) : (recBits r).length = (r.map Prod.snd).sum := by
  induction r with
  | nil => rfl
  | cons p r ih => simp [recBits, bitsOf_length] at ih ⊢

theorem recBits_field : ∀ (r : List (ℕ × ℕ)) (j : ℕ) (hj : j < r.length) (t : ℕ), t < r[j].2 →
    (recBits r).getD (off r j + t) false = (Dims.bitsOf r[j].1 r[j].2).getD t false
  | [], j, hj, _, _ => by simp at hj
  | p :: r, 0, _, t, ht => by
    simp only [off, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      List.getElem_cons_zero] at ht ⊢
    simp only [recBits, List.flatMap_cons]
    exact getD_append_left' (by rw [bitsOf_length]; exact ht) _
  | p :: r, j + 1, hj, t, ht => by
    simp only [List.getElem_cons_succ] at ht ⊢
    have e : off (p :: r) (j + 1) + t = (Dims.bitsOf p.1 p.2).length + (off r j + t) := by
      simp [off, bitsOf_length]; omega
    rw [e]
    simp only [recBits, List.flatMap_cons]
    rw [getD_append_right']
    exact recBits_field r j (by simpa using hj) t ht

theorem flatMap_recBits_length (L : List (List (ℕ × ℕ))) (s : ℕ)
    (hs : ∀ r ∈ L, (recBits r).length = s) : (L.flatMap recBits).length = L.length * s := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hs r List.mem_cons_self, ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))]; ring

/-- **Reading a field back**: field `j` of record `i` of a table of records of length `s`,
written after `A`, reads as its value mod `2^width`. -/
theorem field_read (A B : List Bool) (L : List (List (ℕ × ℕ))) (s : ℕ)
    (hs : ∀ r ∈ L, (recBits r).length = s) {i : ℕ} (hi : i < L.length) {j : ℕ}
    (hj : j < L[i].length) (hoff : off L[i] j + L[i][j].2 ≤ s) :
    fld (fun t => (A ++ L.flatMap recBits ++ B).getD t false) (A.length + i * s + off L[i] j)
      L[i][j].2 = L[i][j].1 % 2 ^ L[i][j].2 := by
  refine fld_bitsOf _ _ _ _ fun t ht => ?_
  have hlen := flatMap_recBits_length L s hs
  have hb : (i + 1) * s ≤ L.length * s := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hb
  rw [show A.length + i * s + off L[i] j + t = A.length + (i * s + (off L[i] j + t)) by omega,
    List.append_assoc, getD_append_right', getD_append_left' (by rw [hlen]; omega),
    getD_flatMap_block L recBits s hs hi (by omega), recBits_field _ _ hj _ ht]

/-! ## Claims -/

/-- Rename the variables of an item. -/
def Item.ren (f : ℕ → ℕ) : Item → Item
  | .fm φ => .fm (φ.rename f)
  | .ls xs => .ls (xs.map f)

/-- A claim, before encoding: items `src`, `dst`, depth `k`, mode `m`, `y`, and the claims of the
children. -/
structure ACl where
  src : Item
  dst : Item
  k : ℕ
  m : ℕ
  y : ℕ
  c1 : ℕ
  c2 : ℕ

instance : Inhabited ACl := ⟨⟨.ls [], .ls [], 0, 0, 0, 0, 0⟩⟩

/-- The claim at position `e`. -/
def ACl.at (L : List ACl) (e : ℕ) : ACl := L.getD e default

/-- The renaming of a claim. -/
def ACl.ren (c : ACl) : ℕ → ℕ := upk c.k (rho c.m c.y)

/-- The claim `cl` itself, with its renaming. -/
def mkCl (m y k : ℕ) (src : Item) (c1 c2 : ℕ) : ACl :=
  ⟨src, src.ren (upk k (rho m y)), k, m, y, c1, c2⟩

/-- The claims for an argument list under `k` binders, children first, the list's own last. -/
def genL (m y k : ℕ) (acc : List ACl) : List ℕ → List ACl
  | [] => acc ++ [mkCl m y k (.ls []) 0 0]
  | v :: vs =>
    let a := genL m y k acc vs
    a ++ [mkCl m y k (.ls (v :: vs)) (a.length - 1) 0]

/-- The claims for a formula under `k` binders, children first, the formula's own last. -/
def genF (m y : ℕ) : ℕ → List ACl → Formula → List ACl
  | k, acc, .atom r xs =>
    let a := genL m y k acc xs
    a ++ [mkCl m y k (.fm (.atom r xs)) (a.length - 1) 0]
  | k, acc, .neg φ =>
    let a := genF m y k acc φ
    a ++ [mkCl m y k (.fm (.neg φ)) (a.length - 1) 0]
  | k, acc, .imp φ ψ =>
    let a := genF m y k acc φ
    let b := genF m y k a ψ
    b ++ [mkCl m y k (.fm (.imp φ ψ)) (a.length - 1) (b.length - 1)]
  | k, acc, .all φ =>
    let a := genF m y (k + 1) acc φ
    a ++ [mkCl m y k (.fm (.all φ)) (a.length - 1) 0]

/-- Claim `e` is earlier than `c`, about `src`, at depth `k`, with `cl`'s mode and `y`. -/
def SubOK (L : List ACl) (c e : ℕ) (src : Item) (k : ℕ) (cl : ACl) : Prop :=
  e < c ∧ (ACl.at L e).src = src ∧ (ACl.at L e).k = k ∧ (ACl.at L e).m = cl.m ∧
    (ACl.at L e).y = cl.y

/-- What claim `c` asks of the claims of its children. -/
def ChildOK (L : List ACl) (c : ℕ) (cl : ACl) : Prop :=
  match cl.src with
  | .fm (.atom _ xs) => SubOK L c cl.c1 (.ls xs) cl.k cl
  | .fm (.neg φ) => SubOK L c cl.c1 (.fm φ) cl.k cl
  | .fm (.imp φ ψ) => SubOK L c cl.c1 (.fm φ) cl.k cl ∧ SubOK L c cl.c2 (.fm ψ) cl.k cl
  | .fm (.all φ) => SubOK L c cl.c1 (.fm φ) (cl.k + 1) cl
  | .ls [] => True
  | .ls (_ :: vs) => SubOK L c cl.c1 (.ls vs) cl.k cl

/-- **Good claims**: each is its source renamed, of mode 0 or 1, with good children's claims. -/
def ClOK (L : List ACl) : Prop :=
  ∀ c < L.length, (ACl.at L c).dst = (ACl.at L c).src.ren (ACl.at L c).ren ∧
    (ACl.at L c).m ≤ 1 ∧ ChildOK L c (ACl.at L c)

theorem at_append_left {L E : List ACl} {e : ℕ} (h : e < L.length) :
    ACl.at (L ++ E) e = ACl.at L e := by
  simp [ACl.at, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem at_last (L : List ACl) (cl : ACl) : ACl.at (L ++ [cl]) L.length = cl := by
  simp [ACl.at]

theorem subOK_append {L E : List ACl} {c e : ℕ} {src : Item} {k : ℕ} {cl : ACl}
    (hc : c ≤ L.length) (h : SubOK L c e src k cl) : SubOK (L ++ E) c e src k cl := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rw [at_append_left (by omega)]; exact h2

theorem childOK_append {L E : List ACl} {c : ℕ} {cl : ACl} (hc : c ≤ L.length)
    (h : ChildOK L c cl) : ChildOK (L ++ E) c cl := by
  unfold ChildOK at h ⊢
  split at h
  all_goals (first | trivial | exact subOK_append hc h |
    exact ⟨subOK_append hc h.1, subOK_append hc h.2⟩)

/-- **Adding a good claim keeps the claims good.** -/
theorem clOK_snoc {L : List ACl} {cl : ACl} (hL : ClOK L)
    (hd : cl.dst = cl.src.ren cl.ren) (hm : cl.m ≤ 1) (hc : ChildOK L L.length cl) :
    ClOK (L ++ [cl]) := by
  intro c hc'
  rw [List.length_append, List.length_singleton] at hc'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
  · rw [at_append_left hc']
    obtain ⟨h1, h2, h3⟩ := hL c hc'
    exact ⟨h1, h2, childOK_append (by omega) h3⟩
  · rw [at_last]
    exact ⟨hd, hm, childOK_append (le_refl _) hc⟩

/-- What a claim generator gives: it appends, ends with the claim for its item at its depth, and
keeps the claims good. -/
def GenSpec (acc G : List ACl) (src : Item) (m y k : ℕ) : Prop :=
  (∃ e, G = acc ++ e) ∧ acc.length < G.length ∧ ClOK G ∧
    (ACl.at G (G.length - 1)).src = src ∧ (ACl.at G (G.length - 1)).k = k ∧
    (ACl.at G (G.length - 1)).m = m ∧ (ACl.at G (G.length - 1)).y = y

/-- The `SubOK` for the last claim of a generator's output, from a later claim. -/
theorem subOK_of_spec {acc G : List ACl} {src : Item} {m y k : ℕ} (h : GenSpec acc G src m y k)
    (L : List ACl) (hL : ∃ e, L = G ++ e) {c : ℕ} (hc : G.length ≤ c) (cl : ACl) (hm : cl.m = m)
    (hy : cl.y = y) : SubOK L c (G.length - 1) src k cl := by
  obtain ⟨e, rfl⟩ := hL
  obtain ⟨-, hlen, -, hs, hk, hm', hy'⟩ := h
  refine ⟨by omega, ?_⟩
  rw [at_append_left (by omega)]
  exact ⟨hs, hk, hm'.trans hm.symm, hy'.trans hy.symm⟩

theorem genSpec_snoc {acc a : List ACl} (hpre : ∃ e, a = acc ++ e) (hlen : acc.length ≤ a.length)
    (hok : ClOK a) {m y k : ℕ} (hm : m ≤ 1) (src : Item) (c1 c2 : ℕ)
    (hc : ChildOK a a.length (mkCl m y k src c1 c2)) :
    GenSpec acc (a ++ [mkCl m y k src c1 c2]) src m y k := by
  obtain ⟨e, rfl⟩ := hpre
  refine ⟨⟨e ++ [mkCl m y k src c1 c2], by simp⟩, by simp, clOK_snoc hok rfl hm hc, ?_⟩
  rw [show (acc ++ e ++ [mkCl m y k src c1 c2]).length - 1 = (acc ++ e).length by simp, at_last]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem genL_spec {m y k : ℕ} (hm : m ≤ 1) :
    ∀ (acc : List ACl), ClOK acc → ∀ xs, GenSpec acc (genL m y k acc xs) (.ls xs) m y k := by
  intro acc hacc xs
  induction xs with
  | nil =>
    exact genSpec_snoc ⟨[], by simp⟩ le_rfl hacc hm _ _ _ (by simp [ChildOK, mkCl, Item.ren])
  | cons v vs ih =>
    have ⟨⟨e, he⟩, hlen, hok, _⟩ := ih
    refine genSpec_snoc ⟨e, he⟩ (by omega) hok hm _ _ _ ?_
    simp only [ChildOK, mkCl]
    exact subOK_of_spec ih _ ⟨[], by simp⟩ le_rfl _ rfl rfl

theorem genF_spec {m y : ℕ} (hm : m ≤ 1) :
    ∀ (φ : Formula) (k : ℕ) (acc : List ACl), ClOK acc →
      GenSpec acc (genF m y k acc φ) (.fm φ) m y k := by
  intro φ
  induction φ with
  | atom r xs =>
    intro k acc hacc
    have ih := genL_spec (y := y) (k := k) hm acc hacc xs
    have ⟨⟨e, he⟩, hlen, hok, _⟩ := ih
    refine genSpec_snoc ⟨e, he⟩ (by omega) hok hm _ _ _ ?_
    simp only [ChildOK, mkCl]
    exact subOK_of_spec ih _ ⟨[], by simp⟩ le_rfl _ rfl rfl
  | neg φ ihφ =>
    intro k acc hacc
    have ih := ihφ k acc hacc
    have ⟨⟨e, he⟩, hlen, hok, _⟩ := ih
    refine genSpec_snoc ⟨e, he⟩ (by omega) hok hm _ _ _ ?_
    simp only [ChildOK, mkCl]
    exact subOK_of_spec ih _ ⟨[], by simp⟩ le_rfl _ rfl rfl
  | imp φ ψ ihφ ihψ =>
    intro k acc hacc
    have i1 := ihφ k acc hacc
    have i2 := ihψ k _ i1.2.2.1
    have ⟨⟨e1, he1⟩, hlen1, _⟩ := i1
    have ⟨⟨e2, he2⟩, hlen2, hok2, _⟩ := i2
    refine genSpec_snoc ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩ (by omega) hok2 hm _ _ _ ?_
    simp only [ChildOK, mkCl]
    exact ⟨subOK_of_spec i1 _ ⟨e2, he2⟩ (by omega) _ rfl rfl,
      subOK_of_spec i2 _ ⟨[], by simp⟩ le_rfl _ rfl rfl⟩
  | all φ ihφ =>
    intro k acc hacc
    have ih := ihφ (k + 1) acc hacc
    have ⟨⟨e, he⟩, hlen, hok, _⟩ := ih
    refine genSpec_snoc ⟨e, he⟩ (by omega) hok hm _ _ _ ?_
    simp only [ChildOK, mkCl]
    exact subOK_of_spec ih _ ⟨[], by simp⟩ le_rfl _ rfl rfl

/-! ## The encoding of a derivation -/

/-- The formulas a justification mentions as substitutions. -/
def Just.items : Just → List Item
  | .prop _ a b c => [.fm a, .fm b, .fm c]
  | _ => []

/-- The claims a line adds. -/
def lineCl (acc : List ACl) : Just → List ACl
  | .allE φ y => genF 1 y 0 acc φ
  | .allD φ _ => genF 0 0 0 acc φ
  | _ => acc

/-- The claims of a derivation. -/
def clOf (dv : List (Formula × Just)) : List ACl := dv.foldl (fun acc l => lineCl acc l.2) []

/-- The root claim of line `ℓ`: the last claim it adds. -/
def root (dv : List (Formula × Just)) (ℓ : ℕ) : ℕ := (clOf (dv.take (ℓ + 1))).length - 1

/-- Every item the derivation mentions: its formulas, and its claims' items. -/
def derivItems (dv : List (Formula × Just)) : List Item :=
  dv.flatMap (fun l => .fm l.1 :: l.2.items) ++ (clOf dv).flatMap fun c => [c.src, c.dst]

/-- The table of a derivation. -/
def fTable (dv : List (Formula × Just)) : List Item := tableOf (derivItems dv)

def kindOf : Item → ℕ
  | .fm (.atom _ _) => 0
  | .fm (.neg _) => 1
  | .fm (.imp _ _) => 2
  | .fm (.all _) => 3
  | .ls [] => 5
  | .ls (_ :: _) => 4

def leftOf (T : List Item) : Item → ℕ
  | .fm (.atom r _) => r
  | .fm (.neg φ) => T.idxOf (.fm φ)
  | .fm (.imp φ _) => T.idxOf (.fm φ)
  | .fm (.all φ) => T.idxOf (.fm φ)
  | .ls [] => 0
  | .ls (v :: _) => v

def rightOf (T : List Item) : Item → ℕ
  | .fm (.atom _ xs) => T.idxOf (.ls xs)
  | .fm (.imp _ ψ) => T.idxOf (.fm ψ)
  | .ls (_ :: vs) => T.idxOf (.ls vs)
  | _ => 0

section
variable (w : ℕ) (T : List Item)

def nodeRec (it : Item) : List (ℕ × ℕ) := [(kindOf it, 3), (leftOf T it, w), (rightOf T it, w)]

def claimRec (c : ACl) : List (ℕ × ℕ) :=
  [(T.idxOf c.src, w), (T.idxOf c.dst, w), (c.k, w), (c.m, 1), (c.y, w), (c.c1, w), (c.c2, w)]

/-- A line's tag and three fields. -/
def lineVals (R : ℕ → ℕ) (ℓ : ℕ) : Just → ℕ × ℕ × ℕ × ℕ
  | .prop k a b c => (k.val, T.idxOf (.fm a), T.idxOf (.fm b), T.idxOf (.fm c))
  | .allE _ _ => (3, R ℓ, 0, 0)
  | .allD _ _ => (4, R ℓ, 0, 0)
  | .mp i j => (5, i, j, 0)
  | .gen i => (6, i, 0, 0)

def lineRec (R : ℕ → ℕ) (ℓ : ℕ) (l : Formula × Just) : List (ℕ × ℕ) :=
  [(T.idxOf (.fm l.1), w), ((lineVals T R ℓ l.2).1, 3), ((lineVals T R ℓ l.2).2.1, w),
    ((lineVals T R ℓ l.2).2.2.1, w), ((lineVals T R ℓ l.2).2.2.2, w)]

end

/-- The sizes for a derivation, with `w`-bit fields. -/
def fDims (w : ℕ) (dv : List (Formula × Just)) : FDims :=
  ⟨w, (fTable dv).length, (clOf dv).length, dv.length⟩

def nodeBits (w : ℕ) (dv : List (Formula × Just)) : List Bool :=
  ((fTable dv).map (nodeRec w (fTable dv))).flatMap recBits

def claimBits (w : ℕ) (dv : List (Formula × Just)) : List Bool :=
  ((clOf dv).map (claimRec w (fTable dv))).flatMap recBits

def lineBits (w : ℕ) (dv : List (Formula × Just)) : List Bool :=
  (dv.mapIdx (lineRec w (fTable dv) (root dv))).flatMap recBits

/-- **The encoding of a derivation.** -/
def fBits (w : ℕ) (dv : List (Formula × Just)) (t : ℕ) : Bool :=
  (nodeBits w dv ++ claimBits w dv ++ lineBits w dv).getD t false

/-! ## Reading the encoding -/

section
variable {w : ℕ} {dv : List (Formula × Just)}

theorem nodeRec_len (T : List Item) (it : Item) :
    (recBits (nodeRec w T it)).length = (fDims w dv).nodeSize := by
  simp [recBits_length, nodeRec, FDims.nodeSize, fDims]; omega

theorem claimRec_len (T : List Item) (c : ACl) :
    (recBits (claimRec w T c)).length = (fDims w dv).claimSize := by
  simp [recBits_length, claimRec, FDims.claimSize, fDims]; omega

theorem lineRec_len (T : List Item) (R : ℕ → ℕ) (ℓ : ℕ) (l : Formula × Just) :
    (recBits (lineRec w T R ℓ l)).length = (fDims w dv).lineSize := by
  simp [recBits_length, lineRec, FDims.lineSize, fDims]; omega

theorem nodeBits_len : (nodeBits w dv).length = (fDims w dv).claimBase := by
  rw [nodeBits, flatMap_recBits_length _ _ (fun r hr => by
    obtain ⟨it, -, rfl⟩ := List.mem_map.1 hr; exact nodeRec_len (dv := dv) _ it)]
  simp [FDims.claimBase, fDims]

theorem claimBits_len :
    (nodeBits w dv ++ claimBits w dv).length = (fDims w dv).lineBase := by
  rw [List.length_append, nodeBits_len, claimBits, flatMap_recBits_length _ _ (fun r hr => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr; exact claimRec_len (dv := dv) _ c)]
  simp [FDims.lineBase, fDims]

/-- Reading a field of a record of the encoding. -/
theorem read_gen (A B : List Bool) (L : List (List (ℕ × ℕ))) (s : ℕ)
    (hs : ∀ r ∈ L, (recBits r).length = s) (hx : ∀ t, fBits w dv t = (A ++ L.flatMap recBits ++
        B).getD t false)
    {i : ℕ} (hi : i < L.length) {j : ℕ} (hj : j < L[i].length) (hoff : off L[i] j + L[i][j].2 ≤ s)
    {p : ℕ} (hp : p = A.length + i * s + off L[i] j) :
    fld (fBits w dv) p L[i][j].2 = L[i][j].1 % 2 ^ L[i][j].2 := by
  have hx' : fBits w dv = fun t => (A ++ L.flatMap recBits ++ B).getD t false := funext hx
  rw [hx', hp]
  exact field_read A B L s hs hi hj hoff

theorem hsN : ∀ r ∈ (fTable dv).map (nodeRec w (fTable dv)), (recBits r).length = (fDims w
    dv).nodeSize :=
  fun r hr => by obtain ⟨it, -, rfl⟩ := List.mem_map.1 hr; exact nodeRec_len (dv := dv) _ it

theorem hsC : ∀ r ∈ (clOf dv).map (claimRec w (fTable dv)), (recBits r).length = (fDims w
    dv).claimSize :=
  fun r hr => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr; exact claimRec_len (dv := dv) _ c

theorem hsL : ∀ r ∈ dv.mapIdx (lineRec w (fTable dv) (root dv)), (recBits r).length = (fDims w
    dv).lineSize :=
  fun r hr => by
    obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem hr
    rw [List.getElem_mapIdx]; exact lineRec_len (dv := dv) _ _ _ _

theorem hxN (t : ℕ) : fBits w dv t =
    ([] ++ ((fTable dv).map (nodeRec w (fTable dv))).flatMap recBits ++
      (claimBits w dv ++ lineBits w dv)).getD t false := by
  simp [fBits, nodeBits, List.append_assoc]

theorem hxC (t : ℕ) : fBits w dv t =
    (nodeBits w dv ++ ((clOf dv).map (claimRec w (fTable dv))).flatMap recBits ++
      lineBits w dv).getD t false := rfl

theorem hxL (t : ℕ) : fBits w dv t =
    (nodeBits w dv ++ claimBits w dv ++ (dv.mapIdx (lineRec w (fTable dv) (root dv))).flatMap
        recBits ++
      []).getD t false := by
  simp [fBits, lineBits]

variable (w dv)

theorem kind_read {n : ℕ} (hn : n < (fTable dv).length) :
    (fDims w dv).kind (fBits w dv) n = kindOf (fTable dv)[n] % 2 ^ 3 := by
  have := read_gen _ _ _ _ (hsN (w := w) (dv := dv)) (hxN (w := w) (dv := dv)) (i := n) (by simpa
      using hn) (j := 0) (by simp [nodeRec])
    (by simp [nodeRec, off, FDims.nodeSize, fDims]) (p := n * (fDims w dv).nodeSize)
    (by simp [off])
  simpa [nodeRec, FDims.kind] using this

theorem left_read {n : ℕ} (hn : n < (fTable dv).length) :
    (fDims w dv).left (fBits w dv) n = leftOf (fTable dv) (fTable dv)[n] % 2 ^ w := by
  have := read_gen _ _ _ _ (hsN (w := w) (dv := dv)) (hxN (w := w) (dv := dv)) (i := n) (by simpa
      using hn) (j := 1) (by simp [nodeRec])
    (by simp [nodeRec, off, FDims.nodeSize, fDims]; omega) (p := n * (fDims w dv).nodeSize + 3)
    (by simp [off, nodeRec])
  simpa [nodeRec, fDims, FDims.left] using this

theorem right_read {n : ℕ} (hn : n < (fTable dv).length) :
    (fDims w dv).right (fBits w dv) n = rightOf (fTable dv) (fTable dv)[n] % 2 ^ w := by
  have := read_gen _ _ _ _ (hsN (w := w) (dv := dv)) (hxN (w := w) (dv := dv)) (i := n) (by simpa
      using hn) (j := 2) (by simp [nodeRec])
    (by simp [nodeRec, off, FDims.nodeSize, fDims]; omega)
    (p := n * (fDims w dv).nodeSize + 3 + w) (by simp [off, nodeRec]; omega)
  simpa [nodeRec, fDims, FDims.right, Nat.add_assoc] using this

theorem claim_read {c : ℕ} (hc : c < (clOf dv).length) :
    (fDims w dv).cA (fBits w dv) c = (fTable dv).idxOf (clOf dv)[c].src % 2 ^ w ∧
    (fDims w dv).cB (fBits w dv) c = (fTable dv).idxOf (clOf dv)[c].dst % 2 ^ w ∧
    (fDims w dv).cK (fBits w dv) c = (clOf dv)[c].k % 2 ^ w ∧
    (fDims w dv).cM (fBits w dv) c = (clOf dv)[c].m % 2 ^ 1 ∧
    (fDims w dv).cY (fBits w dv) c = (clOf dv)[c].y % 2 ^ w ∧
    (fDims w dv).c1 (fBits w dv) c = (clOf dv)[c].c1 % 2 ^ w ∧
    (fDims w dv).c2 (fBits w dv) c = (clOf dv)[c].c2 % 2 ^ w := by
  have hi : c < ((clOf dv).map (claimRec w (fTable dv))).length := by simpa using hc
  have hb := nodeBits_len (w := w) (dv := dv)
  have hz : (fDims w dv).claimSize = 1 + 6 * w := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 0) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega) (p := (fDims w dv).claimBase + c * (fDims w
          dv).claimSize)
      (by simp [off, hb])
    simpa [claimRec, fDims, FDims.cA] using this
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 1) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega)
      (p := (fDims w dv).claimBase + c * (fDims w dv).claimSize + w) (by simp [off, hb, claimRec])
    simpa [claimRec, fDims, FDims.cB] using this
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 2) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega)
      (p := (fDims w dv).claimBase + c * (fDims w dv).claimSize + 2 * w)
      (by simp [off, hb, claimRec]; omega)
    simpa [claimRec, fDims, FDims.cK] using this
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 3) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega)
      (p := (fDims w dv).claimBase + c * (fDims w dv).claimSize + 3 * w)
      (by simp [off, hb, claimRec]; omega)
    simpa [claimRec, fDims, FDims.cM] using this
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 4) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega)
      (p := (fDims w dv).claimBase + c * (fDims w dv).claimSize + 3 * w + 1)
      (by simp [off, hb, claimRec]; omega)
    simpa [claimRec, fDims, FDims.cY] using this
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 5) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega)
      (p := (fDims w dv).claimBase + c * (fDims w dv).claimSize + 4 * w + 1)
      (by simp [off, hb, claimRec]; omega)
    simpa [claimRec, fDims, FDims.c1] using this
  · have := read_gen _ _ _ _ (hsC (w := w) (dv := dv)) (hxC (w := w) (dv := dv)) hi (j := 6) (by
        simp [claimRec])
      (by simp [claimRec, off, hz]; omega)
      (p := (fDims w dv).claimBase + c * (fDims w dv).claimSize + 5 * w + 1)
      (by simp [off, hb, claimRec]; omega)
    simpa [claimRec, fDims, FDims.c2] using this

theorem line_read {ℓ : ℕ} (hℓ : ℓ < dv.length) :
    (fDims w dv).fptr (fBits w dv) ℓ = (fTable dv).idxOf (.fm dv[ℓ].1) % 2 ^ w ∧
    (fDims w dv).tag (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).1 % 2 ^ 3 ∧
    (fDims w dv).fa (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).2.1 % 2 ^ w ∧
    (fDims w dv).fb (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).2.2.1 % 2 ^ w ∧
    (fDims w dv).fc (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).2.2.2 % 2 ^ w := by
  have hi : ℓ < (dv.mapIdx (lineRec w (fTable dv) (root dv))).length := by simpa using hℓ
  have hb := claimBits_len (w := w) (dv := dv)
  have hz : (fDims w dv).lineSize = 3 + 4 * w := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := read_gen _ _ _ _ (hsL (w := w) (dv := dv)) (hxL (w := w) (dv := dv)) hi (j := 0) (by
        simp [lineRec])
      (by simp [lineRec, off, hz]; omega) (p := (fDims w dv).lineBase + ℓ * (fDims w dv).lineSize)
      (by simp [off, hb])
    simpa [lineRec, fDims, FDims.fptr] using this
  · have := read_gen _ _ _ _ (hsL (w := w) (dv := dv)) (hxL (w := w) (dv := dv)) hi (j := 1) (by
        simp [lineRec])
      (by simp [lineRec, off, hz]; omega)
      (p := (fDims w dv).lineBase + ℓ * (fDims w dv).lineSize + w) (by simp [off, hb, lineRec])
    simpa [lineRec, fDims, FDims.tag] using this
  · have := read_gen _ _ _ _ (hsL (w := w) (dv := dv)) (hxL (w := w) (dv := dv)) hi (j := 2) (by
        simp [lineRec])
      (by simp [lineRec, off, hz]; omega)
      (p := (fDims w dv).lineBase + ℓ * (fDims w dv).lineSize + w + 3)
      (by simp [off, hb, lineRec]; omega)
    simpa [lineRec, fDims, FDims.fa] using this
  · have := read_gen _ _ _ _ (hsL (w := w) (dv := dv)) (hxL (w := w) (dv := dv)) hi (j := 3) (by
        simp [lineRec])
      (by simp [lineRec, off, hz]; omega)
      (p := (fDims w dv).lineBase + ℓ * (fDims w dv).lineSize + 2 * w + 3)
      (by simp [off, hb, lineRec]; omega)
    simpa [lineRec, fDims, FDims.fb] using this
  · have := read_gen _ _ _ _ (hsL (w := w) (dv := dv)) (hxL (w := w) (dv := dv)) hi (j := 4) (by
        simp [lineRec])
      (by simp [lineRec, off, hz]; omega)
      (p := (fDims w dv).lineBase + ℓ * (fDims w dv).lineSize + 3 * w + 3)
      (by simp [off, hb, lineRec]; omega)
    simpa [lineRec, fDims, FDims.fc] using this

end

/-! ## The claims of a derivation -/

theorem lineCl_spec (acc : List ACl) (h : ClOK acc) :
    ∀ j : Just, ClOK (lineCl acc j) ∧ ∃ e, lineCl acc j = acc ++ e
  | .allE φ y => by
    obtain ⟨⟨e, he⟩, -, hok, -⟩ := genF_spec (m := 1) (y := y) le_rfl φ 0 acc h
    exact ⟨hok, e, he⟩
  | .allD φ _ => by
    obtain ⟨⟨e, he⟩, -, hok, -⟩ := genF_spec (m := 0) (y := 0) (by omega) φ 0 acc h
    exact ⟨hok, e, he⟩
  | .prop _ _ _ _ | .mp _ _ | .gen _ => ⟨h, [], by simp [lineCl]⟩

theorem foldl_spec : ∀ (L : List (Formula × Just)) (acc : List ACl), ClOK acc →
    ClOK (L.foldl (fun acc l => lineCl acc l.2) acc) ∧
      ∃ e, L.foldl (fun acc l => lineCl acc l.2) acc = acc ++ e
  | [], acc, h => ⟨h, [], by simp⟩
  | l :: L, acc, h => by
    obtain ⟨h1, e1, he1⟩ := lineCl_spec acc h l.2
    obtain ⟨h2, e2, he2⟩ := foldl_spec L _ h1
    refine ⟨h2, e1 ++ e2, ?_⟩
    rw [List.foldl_cons, he2, he1, List.append_assoc]

theorem clOK_nil : ClOK [] := fun c hc => by simp at hc

theorem clOK_clOf (dv : List (Formula × Just)) : ClOK (clOf dv) := (foldl_spec dv [] clOK_nil).1

theorem clOf_prefix (dv : List (Formula × Just)) (n : ℕ) : ∃ e, clOf dv = clOf (dv.take n) ++ e :=
    by
  have h := foldl_spec (dv.drop n) (clOf (dv.take n)) (clOK_clOf _)
  obtain ⟨e, he⟩ := h.2
  refine ⟨e, ?_⟩
  rw [← he, clOf, clOf, ← List.foldl_append, List.take_append_drop]

theorem clOf_take_succ {dv : List (Formula × Just)} {ℓ : ℕ} (h : ℓ < dv.length) :
    clOf (dv.take (ℓ + 1)) = lineCl (clOf (dv.take ℓ)) dv[ℓ].2 := by
  rw [clOf, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h]
  rfl

theorem at_eq {L : List ACl} {c : ℕ} (h : c < L.length) : ACl.at L c = L[c] := by
  simp [ACl.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The root claim of a line whose claims are generated from `φ` in mode `m`. -/
theorem root_spec {dv : List (Formula × Just)} {ℓ : ℕ} (hℓ : ℓ < dv.length) {φ : Formula}
    {m y : ℕ} (hm : m ≤ 1) (hg : lineCl (clOf (dv.take ℓ)) dv[ℓ].2 = genF m y 0 (clOf (dv.take ℓ))
        φ) :
    root dv ℓ < (clOf dv).length ∧ (ACl.at (clOf dv) (root dv ℓ)).src = .fm φ ∧
      (ACl.at (clOf dv) (root dv ℓ)).k = 0 ∧ (ACl.at (clOf dv) (root dv ℓ)).m = m ∧
      (ACl.at (clOf dv) (root dv ℓ)).y = y := by
  have hs := genF_spec (y := y) hm φ 0 (clOf (dv.take ℓ)) (clOK_clOf _)
  rw [← hg, ← clOf_take_succ hℓ] at hs
  obtain ⟨-, hlen, -, h1, h2, h3, h4⟩ := hs
  obtain ⟨e, he⟩ := clOf_prefix dv (ℓ + 1)
  have hr : root dv ℓ < (clOf (dv.take (ℓ + 1))).length := by unfold root; omega
  refine ⟨by rw [he, List.length_append]; omega, ?_⟩
  rw [he, at_append_left hr]
  exact ⟨h1, h2, h3, h4⟩

/-- A claim's items are in the table. -/
theorem src_mem {dv : List (Formula × Just)} {c : ℕ} (hc : c < (clOf dv).length) :
    (clOf dv)[c].src ∈ fTable dv ∧ (clOf dv)[c].dst ∈ fTable dv := by
  have hm : (clOf dv)[c] ∈ clOf dv := List.getElem_mem hc
  constructor <;> refine mem_foldl _ _ _ (Or.inr (List.mem_append_right _ ?_)) <;>
    exact List.mem_flatMap.2 ⟨_, hm, by simp⟩

theorem good_fTable (dv : List (Formula × Just)) : Good (fTable dv) := good_foldl _ _ good_nil

theorem child_mem {dv : List (Formula × Just)} {i c : Item} (h : i ∈ fTable dv)
    (hc : c ∈ i.children) : c ∈ fTable dv := ((good_fTable dv).2 i h c hc).1

theorem child_lt {dv : List (Formula × Just)} {i c : Item} (h : i ∈ fTable dv)
    (hc : c ∈ i.children) : (fTable dv).idxOf c < (fTable dv).idxOf i :=
  ((good_fTable dv).2 i h c hc).2

/-! ## Sizes -/

/-- The table, claims and lines, and every number, within `w` bits. -/
structure Fits (w : ℕ) (dv : List (Formula × Just)) : Prop where
  table : (fTable dv).length ≤ 2 ^ w
  claims : (clOf dv).length ≤ 2 ^ w
  lines : dv.length ≤ 2 ^ w
  rels : ∀ r xs, Item.fm (.atom r xs) ∈ fTable dv → r < 2 ^ w
  vars : ∀ v vs, Item.ls (v :: vs) ∈ fTable dv → v < 2 ^ w
  depth : ∀ c ∈ clOf dv, c.k < 2 ^ w ∧ c.y < 2 ^ w

section
variable {w : ℕ} {dv : List (Formula × Just)}

theorem idx_lt {i : Item} (h : i ∈ fTable dv) : (fTable dv).idxOf i < (fTable dv).length :=
  List.idxOf_lt_length_of_mem h

theorem idx_w (hf : Fits w dv) {i : Item} (h : i ∈ fTable dv) : (fTable dv).idxOf i < 2 ^ w :=
  lt_of_lt_of_le (idx_lt h) hf.table

theorem getElem_idx {i : Item} (h : i ∈ fTable dv) :
    (fTable dv)[(fTable dv).idxOf i]'(idx_lt h) = i := List.getElem_idxOf _

theorem kind_at {i : Item} (h : i ∈ fTable dv) :
    (fDims w dv).kind (fBits w dv) ((fTable dv).idxOf i) = kindOf i := by
  rw [kind_read w dv (idx_lt h), getElem_idx h]
  apply Nat.mod_eq_of_lt
  rcases i with (_ | _ | _ | _) | (_ | _) <;> simp [kindOf]

theorem left_at (hf : Fits w dv) {i : Item} (h : i ∈ fTable dv) :
    (fDims w dv).left (fBits w dv) ((fTable dv).idxOf i) = leftOf (fTable dv) i := by
  rw [left_read w dv (idx_lt h), getElem_idx h]
  apply Nat.mod_eq_of_lt
  rcases i with (⟨r, xs⟩ | φ | ⟨φ, ψ⟩ | φ) | (_ | ⟨v, vs⟩)
  · exact hf.rels r xs h
  · exact idx_w hf (child_mem h (by simp [Item.children]))
  · exact idx_w hf (child_mem h (by simp [Item.children]))
  · exact idx_w hf (child_mem h (by simp [Item.children]))
  · simp [leftOf]
  · exact hf.vars v vs h

theorem right_at (hf : Fits w dv) {i : Item} (h : i ∈ fTable dv) :
    (fDims w dv).right (fBits w dv) ((fTable dv).idxOf i) = rightOf (fTable dv) i := by
  rw [right_read w dv (idx_lt h), getElem_idx h]
  apply Nat.mod_eq_of_lt
  rcases i with (⟨r, xs⟩ | φ | ⟨φ, ψ⟩ | φ) | (_ | ⟨v, vs⟩)
  · exact idx_w hf (child_mem h (by simp [Item.children]))
  · simp [rightOf]
  · exact idx_w hf (child_mem h (by simp [Item.children]))
  · simp [rightOf]
  · simp [rightOf]
  · exact idx_w hf (child_mem h (by simp [Item.children]))

theorem idxOf_getElem_of_nodup {L : List Item} (hL : L.Nodup) {n : ℕ} (hn : n < L.length) :
    L.idxOf L[n] = n := by
  have hm : L.idxOf L[n] < L.length := List.idxOf_lt_length_of_mem (List.getElem_mem hn)
  exact (hL.getElem_inj_iff).1 (List.getElem_idxOf hm)

/-- **The table is well formed.** -/
theorem tableOK_deriv (hf : Fits w dv) : (fDims w dv).tableOK (fBits w dv) = true := by
  simp only [FDims.tableOK, List.all_eq_true, List.mem_range]
  intro n hn
  have hnT : n < (fTable dv).length := by simpa [fDims] using hn
  set i := (fTable dv)[n] with hi
  have hmem : i ∈ fTable dv := List.getElem_mem hnT
  have hidx : (fTable dv).idxOf i = n := idxOf_getElem_of_nodup (good_fTable dv).1 hnT
  rw [← hidx]
  simp only [FDims.nodeOK, kind_at (w := w) hmem, left_at hf hmem, right_at hf hmem,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases i with (⟨r, xs⟩ | φ | ⟨φ, ψ⟩ | φ) | (_ | ⟨v, vs⟩)
  · have := child_lt hmem (c := .ls xs) (by simp [Item.children])
    simpa [kindOf, rightOf] using this
  · have := child_lt hmem (c := .fm φ) (by simp [Item.children])
    simp [kindOf, rightOf, leftOf]; omega
  · have h1 := child_lt hmem (c := .fm φ) (by simp [Item.children])
    have h2 := child_lt hmem (c := .fm ψ) (by simp [Item.children])
    simp [kindOf, rightOf, leftOf]; omega
  · have := child_lt hmem (c := .fm φ) (by simp [Item.children])
    simp [kindOf, rightOf, leftOf]; omega
  · simp [kindOf]
  · have := child_lt hmem (c := .ls vs) (by simp [Item.children])
    simpa [kindOf, rightOf] using this

end

/-! ## The claims pass their check -/

section
variable {w : ℕ} {dv : List (Formula × Just)}

theorem kindOf_ren (f : ℕ → ℕ) : ∀ i : Item, kindOf (i.ren f) = kindOf i
  | .fm (.atom _ _) | .fm (.neg _) | .fm (.imp _ _) | .fm (.all _) | .ls [] | .ls (_ :: _) => rfl

/-- The fields of a claim, as numbers. -/
theorem claim_fields (hf : Fits w dv) {c : ℕ} (hc : c < (clOf dv).length) :
    (fDims w dv).cA (fBits w dv) c = (fTable dv).idxOf (clOf dv)[c].src ∧
    (fDims w dv).cB (fBits w dv) c = (fTable dv).idxOf (clOf dv)[c].dst ∧
    (fDims w dv).cK (fBits w dv) c = (clOf dv)[c].k ∧
    (fDims w dv).cM (fBits w dv) c = (clOf dv)[c].m ∧
    (fDims w dv).cY (fBits w dv) c = (clOf dv)[c].y := by
  obtain ⟨rA, rB, rK, rM, rY, -, -⟩ := claim_read w dv hc
  obtain ⟨hs, hd⟩ := src_mem hc
  have dk := hf.depth _ (List.getElem_mem hc)
  have hm := (clOK_clOf dv c hc).2.1
  rw [at_eq hc] at hm
  rw [rA, rB, rK, rM, rY, Nat.mod_eq_of_lt (idx_w hf hs), Nat.mod_eq_of_lt (idx_w hf hd),
    Nat.mod_eq_of_lt dk.1, Nat.mod_eq_of_lt dk.2, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A child's claim passes `sub`. -/
theorem sub_ok (hf : Fits w dv) {c : ℕ} (hc : c < (clOf dv).length) {e : ℕ} {src : Item}
    {k : ℕ} (hs : SubOK (clOf dv) c e src k (clOf dv)[c]) :
    (fDims w dv).sub (fBits w dv) c (e % 2 ^ w) ((fTable dv).idxOf src)
      ((fTable dv).idxOf (src.ren (upk k (rho (clOf dv)[c].m (clOf dv)[c].y)))) k = true := by
  obtain ⟨he, hsrc, hk, hm, hy⟩ := hs
  have heC : e < (clOf dv).length := by omega
  rw [at_eq heC] at hsrc hk hm hy
  have hew : e % 2 ^ w = e := Nat.mod_eq_of_lt (by have := hf.claims; omega)
  have hdst := (clOK_clOf dv e heC).1
  rw [at_eq heC] at hdst
  obtain ⟨eA, eB, eK, eM, eY⟩ := claim_fields hf heC
  obtain ⟨-, -, -, cM', cY'⟩ := claim_fields hf hc
  simp only [FDims.sub, hew, eA, eB, eK, eM, eY, cM', cY', hdst, hsrc, hk, hm, hy, ACl.ren, he,
      beq_self_eq_true, Bool.and_self, decide_true]

/-- **Every claim passes its check.** -/
theorem claimOK_deriv (hf : Fits w dv) {c : ℕ} (hc : c < (clOf dv).length) :
    (fDims w dv).claimOK (fBits w dv) c = true := by
  have hok := clOK_clOf dv c hc
  rw [at_eq hc] at hok
  obtain ⟨hdst, -, hch⟩ := hok
  obtain ⟨hsT, hdT⟩ := src_mem hc
  obtain ⟨rA, rB, rK, rM, rY⟩ := claim_fields hf hc
  obtain ⟨-, -, -, -, -, r1, r2⟩ := claim_read w dv hc
  have hsub := fun {e src k} (hs : SubOK (clOf dv) c e src k (clOf dv)[c]) => sub_ok hf hc hs
  unfold FDims.claimOK
  simp only [rA, rB, rK, rM, rY, r1, r2]
  have hM : ∀ {i : Item}, i ∈ fTable dv → decide ((fTable dv).idxOf i < (fDims w dv).M) = true :=
    fun h => by simp [fDims, idx_lt h]
  rw [hM hsT, hM hdT, kind_at hsT, kind_at hdT, hdst, kindOf_ren]
  simp only [Bool.true_and, beq_self_eq_true]
  rw [hdst] at hdT
  generalize (clOf dv)[c] = cl at hch hsT hdT hsub
  obtain ⟨src, dst, k, m, y, c1, c2⟩ := cl
  dsimp only [ACl.ren] at hch hsT hdT hsub ⊢
  rcases src with (⟨r, xs⟩ | φ | ⟨φ, ψ⟩ | φ) | (_ | ⟨v, vs⟩)
  · have h := hsub hch
    simp only [Item.ren, Formula.rename] at h hdT ⊢
    simp only [kindOf, left_at hf hsT, right_at hf hsT, left_at hf hdT, right_at hf hdT, leftOf,
      rightOf, beq_self_eq_true, Bool.true_and]
    exact h
  · have h := hsub hch
    simp only [Item.ren, Formula.rename] at h hdT ⊢
    simp only [kindOf, left_at hf hsT, left_at hf hdT, leftOf]
    exact h
  · have h1 := hsub hch.1
    have h2 := hsub hch.2
    simp only [Item.ren, Formula.rename] at h1 h2 hdT ⊢
    simp only [kindOf, left_at hf hsT, right_at hf hsT, left_at hf hdT, right_at hf hdT, leftOf,
      rightOf, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  · have h := hsub hch
    simp only [Item.ren, Formula.rename] at h hdT ⊢
    simp only [kindOf, left_at hf hsT, left_at hf hdT, leftOf]
    exact h
  · simp [kindOf]
  · have h := hsub hch
    simp only [Item.ren, List.map_cons] at h hdT ⊢
    simp only [kindOf, left_at hf hsT, right_at hf hsT, left_at hf hdT, right_at hf hdT, leftOf,
      rightOf, Bool.and_eq_true, beq_iff_eq]
    exact ⟨upk_rho m y k v, h⟩

theorem claimsOK_deriv (hf : Fits w dv) : (fDims w dv).claimsOK (fBits w dv) = true := by
  simp only [FDims.claimsOK, List.all_eq_true, List.mem_range]
  intro c hc
  exact claimOK_deriv hf (by simpa [fDims] using hc)

end

/-! ## The lines pass their check -/

/-- The checks of `checkDeriv`, line by line. -/
theorem checkDeriv_lines : ∀ (prev : List Formula) (dv : List (Formula × Just)),
    checkDeriv prev dv = true → ∀ ℓ (hℓ : ℓ < dv.length),
      FOL.lineOK (prev ++ (dv.take ℓ).map Prod.fst) dv[ℓ].1 dv[ℓ].2 = true
  | _, [], _, ℓ, hℓ => by simp at hℓ
  | prev, (f, j) :: rest, h, ℓ, hℓ => by
    simp only [checkDeriv, Bool.and_eq_true] at h
    cases ℓ with
    | zero => simpa using h.1
    | succ ℓ =>
      have := checkDeriv_lines (prev ++ [f]) rest h.2 ℓ (by simpa using hℓ)
      simpa [List.take_succ_cons, List.append_assoc] using this

section
variable {w : ℕ} {dv : List (Formula × Just)}

theorem prev_get {ℓ k : ℕ} {q : Formula} (hk : ((dv.take ℓ).map Prod.fst)[k]? = some q) :
    k < ℓ ∧ ∃ hkN : k < dv.length, dv[k].1 = q := by
  rw [List.getElem?_map, List.getElem?_take] at hk
  split_ifs at hk with h1
  · simp only [Option.map_eq_some_iff] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    obtain ⟨hkN, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    exact ⟨h1, hkN, rfl⟩
  · simp at hk

theorem mem_line {ℓ : ℕ} (hℓ : ℓ < dv.length) : Item.fm dv[ℓ].1 ∈ fTable dv := by
  refine mem_foldl _ _ _ (Or.inr (List.mem_append_left _ ?_))
  exact List.mem_flatMap.2 ⟨dv[ℓ], List.getElem_mem hℓ, List.mem_cons_self⟩

theorem mem_prop {ℓ : ℕ} (hℓ : ℓ < dv.length) {k : Fin 3} {a b c : Formula}
    (hj : dv[ℓ].2 = .prop k a b c) :
    Item.fm a ∈ fTable dv ∧ Item.fm b ∈ fTable dv ∧ Item.fm c ∈ fTable dv := by
  refine ⟨?_, ?_, ?_⟩ <;> refine mem_foldl _ _ _ (Or.inr (List.mem_append_left _ ?_)) <;>
    exact List.mem_flatMap.2 ⟨dv[ℓ], List.getElem_mem hℓ, by simp [hj, Just.items]⟩

theorem imp_at (hf : Fits w dv) {φ ψ : Formula} (h : Item.fm (.imp φ ψ) ∈ fTable dv) :
    (fDims w dv).kind (fBits w dv) ((fTable dv).idxOf (.fm (.imp φ ψ))) = 2 ∧
    (fDims w dv).left (fBits w dv) ((fTable dv).idxOf (.fm (.imp φ ψ))) =
      (fTable dv).idxOf (.fm φ) ∧
    (fDims w dv).right (fBits w dv) ((fTable dv).idxOf (.fm (.imp φ ψ))) =
      (fTable dv).idxOf (.fm ψ) ∧
    Item.fm φ ∈ fTable dv ∧ Item.fm ψ ∈ fTable dv :=
  ⟨kind_at h, left_at hf h, right_at hf h, child_mem h (by simp [Item.children]),
    child_mem h (by simp [Item.children])⟩

theorem neg_at (hf : Fits w dv) {φ : Formula} (h : Item.fm (.neg φ) ∈ fTable dv) :
    (fDims w dv).kind (fBits w dv) ((fTable dv).idxOf (.fm (.neg φ))) = 1 ∧
    (fDims w dv).left (fBits w dv) ((fTable dv).idxOf (.fm (.neg φ))) =
      (fTable dv).idxOf (.fm φ) ∧ Item.fm φ ∈ fTable dv :=
  ⟨kind_at h, left_at hf h, child_mem h (by simp [Item.children])⟩

theorem all_at (hf : Fits w dv) {φ : Formula} (h : Item.fm (.all φ) ∈ fTable dv) :
    (fDims w dv).kind (fBits w dv) ((fTable dv).idxOf (.fm (.all φ))) = 3 ∧
    (fDims w dv).left (fBits w dv) ((fTable dv).idxOf (.fm (.all φ))) =
      (fTable dv).idxOf (.fm φ) ∧ Item.fm φ ∈ fTable dv :=
  ⟨kind_at h, left_at hf h, child_mem h (by simp [Item.children])⟩

theorem isImp_at (hf : Fits w dv) {φ ψ : Formula} (h : Item.fm (.imp φ ψ) ∈ fTable dv) :
    (fDims w dv).isImp (fBits w dv) ((fTable dv).idxOf (.fm (.imp φ ψ)))
      ((fTable dv).idxOf (.fm φ)) ((fTable dv).idxOf (.fm ψ)) = true := by
  obtain ⟨h1, h2, h3, -⟩ := imp_at hf h
  simp [FDims.isImp, h1, h2, h3]

theorem isNeg_at (hf : Fits w dv) {φ : Formula} (h : Item.fm (.neg φ) ∈ fTable dv) :
    (fDims w dv).isNeg (fBits w dv) ((fTable dv).idxOf (.fm (.neg φ)))
      ((fTable dv).idxOf (.fm φ)) = true := by
  obtain ⟨h1, h2, -⟩ := neg_at hf h
  simp [FDims.isNeg, h1, h2]

/-- The fields of a line, as numbers. -/
theorem line_fields (hf : Fits w dv) {ℓ : ℕ} (hℓ : ℓ < dv.length) :
    (fDims w dv).fptr (fBits w dv) ℓ = (fTable dv).idxOf (.fm dv[ℓ].1) ∧
    (fDims w dv).tag (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).1 % 2 ^ 3 ∧
    (fDims w dv).fa (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).2.1 % 2 ^ w ∧
    (fDims w dv).fb (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).2.2.1 % 2 ^ w ∧
    (fDims w dv).fc (fBits w dv) ℓ = (lineVals (fTable dv) (root dv) ℓ dv[ℓ].2).2.2.2 % 2 ^ w := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := line_read w dv hℓ
  rw [Nat.mod_eq_of_lt (idx_w hf (mem_line hℓ))] at r0
  exact ⟨r0, r1, r2, r3, r4⟩

/-- **Every line passes its check.** -/
theorem lineOK_deriv (hf : Fits w dv) (hd : checkDeriv [] dv = true) {ℓ : ℕ}
    (hℓ : ℓ < dv.length) : (fDims w dv).lineOK (fBits w dv) ℓ = true := by
  have hline := checkDeriv_lines [] dv hd ℓ hℓ
  rw [List.nil_append] at hline
  obtain ⟨hfp, htag, hfa, hfb, hfc⟩ := line_fields hf hℓ
  have hfT := mem_line hℓ
  have hfM : (fDims w dv).fptr (fBits w dv) ℓ < (fDims w dv).M := by
    rw [hfp]; simpa [fDims] using idx_lt hfT
  unfold FDims.lineOK
  simp only [hfM, decide_true, Bool.true_and]
  rw [hfp]
  have hlw : dv.length < 2 ^ w + 1 := by have := hf.lines; omega
  generalize hj : dv[ℓ].2 = jst at hline htag hfa hfb hfc
  cases jst with
  | prop k a b c =>
    obtain ⟨haT, hbT, hcT⟩ := mem_prop hℓ hj
    simp only [lineVals] at htag hfa hfb hfc
    rw [Nat.mod_eq_of_lt (idx_w hf haT)] at hfa
    rw [Nat.mod_eq_of_lt (idx_w hf hbT)] at hfb
    rw [Nat.mod_eq_of_lt (idx_w hf hcT)] at hfc
    simp only [FOL.lineOK, decide_eq_true_eq] at hline
    rw [htag, hfa, hfb, hfc]
    generalize dv[ℓ].1 = f at hline hfT
    subst hline
    fin_cases k
    · -- K
      simp only [propAx, schema, axK, ofForm, sub3, fA, fB] at hfT ⊢
      simp only [Nat.reducePow, Nat.zero_mod, ↓reduceIte, one_ne_zero, Bool.and_eq_true] at hfT ⊢
      obtain ⟨-, -, h3, -, h5⟩ := imp_at hf hfT
      rw [h3, isImp_at hf hfT, isImp_at hf h5]; simp
    · -- S
      simp only [propAx, schema, axS, ofForm, sub3, fA, fB, fC] at hfT ⊢
      simp only [Nat.reducePow, Nat.one_mod, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, Bool.and_eq_true, beq_iff_eq] at hfT ⊢
      obtain ⟨k1, l1, r1, hp, hq⟩ := imp_at hf hfT
      obtain ⟨-, -, r2, -, hr⟩ := imp_at hf hp
      obtain ⟨k3, l3, r3, hq1, hq2⟩ := imp_at hf hq
      rw [k1, l1, r1, r2, isImp_at hf hp, isImp_at hf hr, k3, l3, r3, isImp_at hf hq1,
        isImp_at hf hq2]; simp
    · -- CP
      simp only [propAx, schema, axCP, ofForm, sub3, fA, fB] at hfT ⊢
      simp only [Nat.reducePow, Nat.reduceMod, one_ne_zero, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq] at hfT ⊢
      obtain ⟨k1, l1, r1, hp, hq⟩ := imp_at hf hfT
      obtain ⟨k2, l2, r2, hp1, hp2⟩ := imp_at hf hp
      rw [k1, l1, k2, l2, r2, isNeg_at hf hp1, isNeg_at hf hp2, r1, isImp_at hf hq]; simp
  | allE φ y =>
    obtain ⟨hr, hsrc, hk, hm, hy⟩ := root_spec (y := y) (φ := φ) hℓ (le_refl 1)
      (by rw [hj]; rfl)
    have hdst := (clOK_clOf dv _ hr).1
    rw [at_eq hr] at hsrc hk hm hy hdst
    obtain ⟨cA', cB', cK', cM', -⟩ := claim_fields hf hr
    simp only [lineVals] at htag hfa
    rw [Nat.mod_eq_of_lt (by have := hf.claims; omega)] at hfa
    simp only [FOL.lineOK, allEAx] at hline
    rw [htag, hfa]
    generalize dv[ℓ].1 = f at hline hfT
    replace hline := of_decide_eq_true hline
    subst hline
    obtain ⟨k1, l1, r1, hp, -⟩ := imp_at hf hfT
    obtain ⟨k2, l2, -⟩ := all_at hf hp
    simp only [show (3 : ℕ) % 2 ^ 3 = 3 by rfl, k1, l1, k2, l2, r1, cA', cB', cK', cM', hdst,
      hsrc, hk, hm, hy, ACl.ren, upk, Item.ren, beq_self_eq_true, Bool.and_true]
    simp [rho, fDims, hr]
  | allD φ ψ =>
    obtain ⟨hr, hsrc, hk, hm, hy⟩ := root_spec (y := 0) (φ := φ) (m := 0) hℓ (by omega)
      (by rw [hj]; rfl)
    have hdst := (clOK_clOf dv _ hr).1
    rw [at_eq hr] at hsrc hk hm hy hdst
    obtain ⟨cA', cB', cK', cM', -⟩ := claim_fields hf hr
    simp only [lineVals] at htag hfa
    rw [Nat.mod_eq_of_lt (by have := hf.claims; omega)] at hfa
    simp only [FOL.lineOK, allDAx] at hline
    rw [htag, hfa]
    generalize dv[ℓ].1 = f at hline hfT
    replace hline := of_decide_eq_true hline
    subst hline
    obtain ⟨k1, l1, r1, hp, hq⟩ := imp_at hf hfT
    obtain ⟨k2, l2, hp1⟩ := all_at hf hp
    obtain ⟨k3, l3, r3, -, -⟩ := imp_at hf hp1
    obtain ⟨k4, l4, r4, -, hq2⟩ := imp_at hf hq
    obtain ⟨k5, l5, -⟩ := all_at hf hq2
    simp only [show (4 : ℕ) % 2 ^ 3 = 4 by rfl, k1, l1, k2, l2, k3, l3, r3, r1, k4, l4, r4, k5,
      l5, cA', cB', cK', cM', hdst, hsrc, hk, hm, hy, ACl.ren, upk, Item.ren, beq_self_eq_true,
      Bool.and_true]
    simp [rho, Formula.lift, fDims, hr]
  | mp i j =>
    simp only [FOL.lineOK] at hline
    split at hline
    · rename_i p pq hp hpq
      obtain ⟨hi, hiN, rfl⟩ := prev_get hp
      obtain ⟨hj', hjN, rfl⟩ := prev_get hpq
      simp only [decide_eq_true_eq] at hline
      simp only [lineVals] at htag hfa hfb
      rw [Nat.mod_eq_of_lt (by omega)] at hfa hfb
      rw [htag, hfa, hfb]
      simp only [show (5 : ℕ) % 2 ^ 3 = 5 by rfl, hi, hj', decide_true, Bool.true_and]
      rw [(line_fields hf hjN).1, (line_fields hf hiN).1]
      have hjT := mem_line (dv := dv) hjN
      rw [hline] at hjT ⊢
      exact isImp_at hf hjT
    · simp at hline
  | gen i =>
    simp only [FOL.lineOK] at hline
    split at hline
    · rename_i p hp
      obtain ⟨hi, hiN, rfl⟩ := prev_get hp
      simp only [decide_eq_true_eq] at hline
      simp only [lineVals] at htag hfa
      rw [Nat.mod_eq_of_lt (by omega)] at hfa
      rw [htag, hfa]
      rw [(line_fields hf hiN).1]
      generalize dv[ℓ].1 = f at hline hfT
      subst hline
      obtain ⟨k1, l1, -⟩ := all_at hf hfT
      simp [k1, l1, hi]
    · simp at hline

end

/-! ## Completeness -/

section
variable {w : ℕ} {dv : List (Formula × Just)}

theorem isArgs_idx (hf : Fits w dv) : ∀ xs, Item.ls xs ∈ fTable dv →
    (fDims w dv).isArgs (fBits w dv) xs ((fTable dv).idxOf (.ls xs)) = true
  | [], h => by simp [FDims.isArgs, kind_at h, kindOf]
  | v :: vs, h => by
    have hc := child_mem h (c := .ls vs) (by simp [Item.children])
    simp [FDims.isArgs, kind_at h, left_at hf h, right_at hf h, kindOf, leftOf, rightOf,
      isArgs_idx hf vs hc]

/-- At a formula's address, the table holds that formula. -/
theorem isForm_idx (hf : Fits w dv) : ∀ φ, Item.fm φ ∈ fTable dv →
    (fDims w dv).isForm (fBits w dv) φ ((fTable dv).idxOf (.fm φ)) = true := by
  intro φ
  induction φ with
  | atom r xs =>
    intro h
    have hc := child_mem h (c := .ls xs) (by simp [Item.children])
    simp [FDims.isForm, kind_at h, left_at hf h, right_at hf h, kindOf, leftOf, rightOf,
      isArgs_idx hf xs hc]
  | neg φ ih =>
    intro h
    obtain ⟨k1, l1, hc⟩ := neg_at hf h
    simp [FDims.isForm, k1, l1, ih hc]
  | imp φ ψ ihφ ihψ =>
    intro h
    obtain ⟨k1, l1, r1, h1, h2⟩ := imp_at hf h
    simp [FDims.isForm, k1, l1, r1, ihφ h1, ihψ h2]
  | all φ ih =>
    intro h
    obtain ⟨k1, l1, hc⟩ := all_at hf h
    simp [FDims.isForm, k1, l1, ih hc]

/-- **Completeness**: a derivation that the first-order `checkDeriv` accepts, within the sizes,
has an encoding that `encCheck` accepts. -/
theorem encCheck_complete (hf : Fits w dv) (hd : checkDeriv [] dv = true) :
    (fDims w dv).encCheck (fBits w dv) = true := by
  simp only [FDims.encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨tableOK_deriv hf, claimsOK_deriv hf⟩,
    fun ℓ hℓ => lineOK_deriv hf hd (by simpa [fDims] using hℓ)⟩

/-- **Completeness for a given formula**: a derivation of `φ` (its last line) that `checkDeriv`
accepts, within the sizes, has an encoding that the check for `φ` accepts. -/
theorem encCheckFor_complete (hf : Fits w dv) (hd : checkDeriv [] dv = true) (hne : dv ≠ [])
    {φ : Formula} (hlast : (dv.getLast hne).1 = φ) :
    (fDims w dv).encCheckFor (fBits w dv) φ = true := by
  have hpos : 0 < dv.length := List.length_pos_of_ne_nil hne
  have hl : dv.length - 1 < dv.length := by omega
  have e : dv[dv.length - 1] = dv.getLast hne := (List.getLast_eq_getElem hne).symm
  simp only [FDims.encCheckFor, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨encCheck_complete hf hd, by simpa [fDims] using hpos⟩, ?_⟩
  have hN : (fDims w dv).N - 1 = dv.length - 1 := by simp [fDims]
  rw [hN, (line_fields hf hl).1, e, hlast]
  rw [← hlast, ← e]
  exact isForm_idx hf _ (mem_line hl)

end

/-! ## A width that fits -/

/-- The number an item stores in a field: a relation symbol or a variable. -/
def itemNum : Item → ℕ
  | .fm (.atom r _) => r
  | .ls (v :: _) => v
  | _ => 0

/-- A width that fits a derivation. -/
def fitW (dv : List (Formula × Just)) : ℕ :=
  (fTable dv).length + (clOf dv).length + dv.length + ((fTable dv).map itemNum).sum +
    ((clOf dv).map fun c => c.k + c.y).sum

theorem le_sum_of_mem' {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **Every derivation fits `fitW`.** -/
theorem fits_fitW (dv : List (Formula × Just)) : Fits (fitW dv) dv := by
  have hw := Nat.lt_two_pow_self (n := fitW dv)
  have hI : ∀ i ∈ fTable dv, itemNum i ≤ fitW dv := fun i hi => by
    have := le_sum_of_mem' (List.mem_map.2 ⟨i, hi, rfl⟩) (l := (fTable dv).map itemNum)
    unfold fitW; omega
  have hC : ∀ c ∈ clOf dv, c.k + c.y ≤ fitW dv := fun c hc => by
    have := le_sum_of_mem' (List.mem_map.2 ⟨c, hc, rfl⟩) (l := (clOf dv).map fun c => c.k + c.y)
    unfold fitW; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (fTable dv).length ≤ fitW dv := by unfold fitW; omega
    omega
  · have : (clOf dv).length ≤ fitW dv := by unfold fitW; omega
    omega
  · have : dv.length ≤ fitW dv := by unfold fitW; omega
    omega
  · intro r xs h; have := hI _ h; simp only [itemNum] at this; omega
  · intro v vs h; have := hI _ h; simp only [itemNum] at this; omega
  · intro c hc; have := hC c hc; omega

theorem last_of_getLast? {dv : List (Formula × Just)} {φ : Formula}
    (h : (dv.map Prod.fst).getLast? = some φ) : ∃ hne : dv ≠ [], (dv.getLast hne).1 = φ := by
  have hne : dv ≠ [] := by rintro rfl; simp at h
  refine ⟨hne, ?_⟩
  rw [List.getLast?_eq_some_getLast (by simpa using hne), List.getLast_map] at h
  exact Option.some.inj h

/-- **The encoded checker accepts exactly the provable formulas**: `φ` is provable exactly when
some encoding, of some sizes, passes the check for `φ`. -/
theorem provable_iff_enc {φ : Formula} :
    Provable φ ↔ ∃ (d : FDims) (x : ℕ → Bool), d.encCheckFor x φ = true := by
  constructor
  · intro h
    obtain ⟨dv, hd, hl⟩ := provable_iff_deriv.1 h
    obtain ⟨hne, hlast⟩ := last_of_getLast? hl
    exact ⟨_, _, encCheckFor_complete (fits_fitW dv) hd hne hlast⟩
  · rintro ⟨d, x, h⟩
    exact d.encCheckFor_provable x h

/-- **Valid in every structure, if accepted**; and for provable formulas, always accepted. -/
theorem valid_of_enc {φ : Formula} {d : FDims} {x : ℕ → Bool} (h : d.encCheckFor x φ = true) :
    Valid φ := d.encCheckFor_valid x h

end FOL
end Ant
