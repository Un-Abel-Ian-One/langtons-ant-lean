import Lpl.DerivEncoding

/-!
# Every derivation has an accepted encoding

**`encCheck_complete`**: a derivation that `checkDeriv` accepts, within the sizes (lines `≤ 2^w`,
distinct formulas `≤ 2^w`, variable indices `< 2^w`), has an encoding that `encCheck` accepts and
that decodes to exactly that derivation. With `encCheck_checkDeriv`, the encoded checker accepts
exactly the derivations (as far as they fit).

The table stores every formula the derivation mentions, closed under subformulas, each **once**
and children before parents (`addForm` only ever appends, so a formula's address never changes);
a node's fields are its children's addresses. Then the formula at a formula's address is that
formula (`form_idx`), and every check of `checkDeriv` becomes a pointer check of `encCheck`.
-/

namespace Ant

open Dims

theorem dite_pos' {c : Prop} [Decidable c] {α : Type} {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := by simp [h]

/-! ## Reading bits back -/

theorem bitsOf_length (n k : ℕ) : (bitsOf n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bitsOf, ih]

/-- Reading `k` bits where `bitsOf n k` was written gives `n mod 2^k`. -/
theorem fld_bitsOf (x : ℕ → Bool) (n k o : ℕ)
    (h : ∀ t < k, x (o + t) = (bitsOf n k).getD t false) : fld x o k = n % 2 ^ k := by
  induction k generalizing n o with
  | zero => simp [fld, Nat.mod_one]
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [bitsOf, add_zero, List.getD_cons_zero] at h0
    have ih' := ih (n / 2) (o + 1) fun t ht => by
      have := h (t + 1) (by omega)
      simpa [bitsOf, Nat.add_assoc, Nat.add_comm 1 t] using this
    simp only [fld, h0, ih']
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mod_mul, Nat.mul_comm 2 ((n / 2) % 2 ^ k)]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2]

theorem getD_append_left' {α : Type} {A B : List α} {k : ℕ} (h : k < A.length) (d : α) :
    (A ++ B).getD k d = A.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (A B : List α) (k : ℕ) (d : α) :
    (A ++ B).getD (A.length + k) d = B.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Block `i` of a concatenation of blocks of length `s`. -/
theorem getD_flatMap_block {α : Type} (L : List α) (f : α → List Bool) (s : ℕ)
    (hs : ∀ a ∈ L, (f a).length = s) {i t : ℕ} (hi : i < L.length) (ht : t < s) :
    (L.flatMap f).getD (i * s + t) false = (f L[i]).getD t false := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    have ha := hs a List.mem_cons_self
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact getD_append_left' (by omega) _
    | succ i =>
      have e : (i + 1) * s + t = (f a).length + (i * s + t) := by rw [ha]; ring
      rw [e, getD_append_right', ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
        (by simpa using hi)]
      simp

/-! ## The table: every formula once, children first -/

/-- A formula's children. -/
def Form.children : Form → List Form
  | .var _ => []
  | .neg f => [f]
  | .and f g => [f, g]
  | .or f g => [f, g]
  | .imp f g => [f, g]

/-- Add a formula after its subformulas, each only if not yet there. -/
def addForm (acc : List Form) : Form → List Form
  | .var n => if Form.var n ∈ acc then acc else acc ++ [.var n]
  | .neg f => let a := addForm acc f; if Form.neg f ∈ a then a else a ++ [.neg f]
  | .and f g =>
    let a := addForm (addForm acc f) g; if Form.and f g ∈ a then a else a ++ [.and f g]
  | .or f g =>
    let a := addForm (addForm acc f) g; if Form.or f g ∈ a then a else a ++ [.or f g]
  | .imp f g =>
    let a := addForm (addForm acc f) g; if Form.imp f g ∈ a then a else a ++ [.imp f g]

/-- No formula twice, and every formula's children come earlier. -/
def Good (L : List Form) : Prop :=
  L.Nodup ∧ ∀ ψ ∈ L, ∀ c ∈ ψ.children, c ∈ L ∧ L.idxOf c < L.idxOf ψ

theorem addForm_prefix (acc : List Form) (φ : Form) : ∃ e, addForm acc φ = acc ++ e := by
  induction φ generalizing acc with
  | var n => unfold addForm; split_ifs <;> simp
  | neg f ih =>
    obtain ⟨e, he⟩ := ih acc
    unfold addForm; dsimp only; rw [he]
    split_ifs
    · exact ⟨e, rfl⟩
    · exact ⟨e ++ [_], by simp; rfl⟩
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    obtain ⟨e1, h1⟩ := ihf acc
    obtain ⟨e2, h2⟩ := ihg (addForm acc f)
    unfold addForm; dsimp only; rw [h2, h1]
    split_ifs
    · exact ⟨e1 ++ e2, by simp⟩
    · exact ⟨e1 ++ e2 ++ [_], by simp; rfl⟩

theorem mem_addForm_of_mem {acc : List Form} {ψ : Form} (φ : Form) (h : ψ ∈ acc) :
    ψ ∈ addForm acc φ := by
  obtain ⟨e, he⟩ := addForm_prefix acc φ
  rw [he]; exact List.mem_append_left _ h

theorem mem_addForm_self (acc : List Form) (φ : Form) : φ ∈ addForm acc φ := by
  cases φ <;> (unfold addForm; (try dsimp only); split_ifs with h <;> simp_all)

/-- In a list without duplicates, positions of earlier members do not move when appending. -/
theorem idxOf_append_of_mem {L E : List Form} {ψ : Form} (h : ψ ∈ L) :
    (L ++ E).idxOf ψ = L.idxOf ψ := by
  simp [List.idxOf_append, h]

theorem good_append {a : List Form} {φ : Form} (ha : Good a) (hφ : φ ∉ a)
    (hc : ∀ c ∈ φ.children, c ∈ a) : Good (a ++ [φ]) := by
  refine ⟨List.nodup_append.2 ⟨ha.1, List.nodup_singleton _, ?_⟩, ?_⟩
  · intro y hy z hz hyz
    rw [List.mem_singleton] at hz
    exact hφ (hz ▸ hyz ▸ hy)
  intro ψ hψ c hcψ
  rcases List.mem_append.1 hψ with hψ | hψ
  · obtain ⟨h1, h2⟩ := ha.2 ψ hψ c hcψ
    refine ⟨List.mem_append_left _ h1, ?_⟩
    rw [idxOf_append_of_mem h1, idxOf_append_of_mem hψ]; exact h2
  · rw [List.mem_singleton] at hψ; subst hψ
    have h1 := hc c hcψ
    refine ⟨List.mem_append_left _ h1, ?_⟩
    rw [idxOf_append_of_mem h1, List.idxOf_append]
    simp [hφ, List.idxOf_lt_length_of_mem h1]

/-- **Adding keeps the table good.** -/
theorem good_addForm {acc : List Form} (h : Good acc) (φ : Form) : Good (addForm acc φ) := by
  induction φ generalizing acc with
  | var n =>
    unfold addForm; split_ifs with hm
    · exact h
    · exact good_append h hm (by simp [Form.children])
  | neg f ih =>
    unfold addForm; simp only
    split_ifs with hm
    · exact ih h
    · exact good_append (ih h) hm (by simp [Form.children, mem_addForm_self])
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    unfold addForm; simp only
    split_ifs with hm
    · exact ihg (ihf h)
    · refine good_append (ihg (ihf h)) hm ?_
      simp only [Form.children, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · exact mem_addForm_of_mem _ (mem_addForm_self _ _)
      · exact mem_addForm_self _ _

theorem good_nil : Good [] := ⟨List.nodup_nil, by simp⟩

/-- The table of a list of formulas. -/
def tableOf (fs : List Form) : List Form := fs.foldl addForm []

theorem good_foldl (fs : List Form) : ∀ acc, Good acc → Good (fs.foldl addForm acc) := by
  induction fs with
  | nil => intro acc h; exact h
  | cons f fs ih => intro acc h; exact ih _ (good_addForm h f)

theorem mem_foldl (fs : List Form) : ∀ acc, ∀ ψ, (ψ ∈ acc ∨ ψ ∈ fs) → ψ ∈ fs.foldl addForm acc := by
  induction fs with
  | nil => intro acc ψ h; simpa using h
  | cons f fs ih =>
    intro acc ψ h
    apply ih
    rcases h with h | h
    · exact Or.inl (mem_addForm_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (mem_addForm_self _ _)
      · exact Or.inr h

/-! ## Reading an encoding -/

namespace Dims

variable (d : Dims) (nodes : List (ℕ × ℕ × ℕ)) (lines : List (ℕ × ℕ × ℕ × ℕ × ℕ))

def nodeBits (n : ℕ × ℕ × ℕ) : List Bool := bitsOf n.1 3 ++ bitsOf n.2.1 d.w ++ bitsOf n.2.2 d.w

def lineBits (l : ℕ × ℕ × ℕ × ℕ × ℕ) : List Bool :=
  bitsOf l.1 d.w ++ bitsOf l.2.1 2 ++ bitsOf l.2.2.1 d.w ++ bitsOf l.2.2.2.1 d.w ++
    bitsOf l.2.2.2.2 d.w

theorem encode_eq : d.encode nodes lines = nodes.flatMap d.nodeBits ++ lines.flatMap d.lineBits :=
  rfl

theorem nodeBits_length (n : ℕ × ℕ × ℕ) : (d.nodeBits n).length = d.nodeSize := by
  simp [nodeBits, nodeSize, bitsOf_length]; ring

theorem lineBits_length (l : ℕ × ℕ × ℕ × ℕ × ℕ) : (d.lineBits l).length = d.lineSize := by
  simp [lineBits, lineSize, bitsOf_length]; ring

theorem flatMap_length_mul {α : Type} (L : List α) (f : α → List Bool) (s : ℕ)
    (hs : ∀ a, (f a).length = s) : (L.flatMap f).length = L.length * s := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, hs, ih]; ring

/-- The bits of the encoding. -/
def bitsAt (i : ℕ) : Bool := (d.encode nodes lines).getD i false

theorem bitsAt_node (hM : nodes.length = d.M) {n t : ℕ} (hn : n < d.M) (ht : t < d.nodeSize) :
    d.bitsAt nodes lines (n * d.nodeSize + t) = (d.nodeBits nodes[n]).getD t false := by
  unfold bitsAt
  rw [encode_eq, getD_append_left' ?_]
  · exact getD_flatMap_block _ _ _ (fun a _ => d.nodeBits_length a) (by omega) ht
  · rw [flatMap_length_mul _ _ _ (d.nodeBits_length)]
    have : (n + 1) * d.nodeSize ≤ nodes.length * d.nodeSize := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem bitsAt_line (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ t : ℕ} (hℓ : ℓ < d.N)
    (ht : t < d.lineSize) :
    d.bitsAt nodes lines (d.lineBase + ℓ * d.lineSize + t) =
      (d.lineBits lines[ℓ]).getD t false := by
  unfold bitsAt
  rw [encode_eq]
  have hA : (nodes.flatMap d.nodeBits).length = d.lineBase := by
    rw [flatMap_length_mul _ _ _ (d.nodeBits_length), hM]; rfl
  rw [show d.lineBase + ℓ * d.lineSize + t =
    (nodes.flatMap d.nodeBits).length + (ℓ * d.lineSize + t) by omega, getD_append_right']
  exact getD_flatMap_block _ _ _ (fun a _ => d.lineBits_length a) (by omega) ht

theorem getD_skip (A B : List Bool) {m : ℕ} (h : A.length = m) (t : ℕ) :
    (A ++ B).getD (m + t) false = B.getD t false := by
  subst h; exact getD_append_right' A B t false

theorem getD_keep (A B : List Bool) {t : ℕ} (h : t < A.length) :
    (A ++ B).getD t false = A.getD t false := getD_append_left' h false

theorem kind_encode (hM : nodes.length = d.M) {n : ℕ} (hn : n < d.M) :
    d.kind (d.bitsAt nodes lines) n = nodes[n].1 % 2 ^ 3 := by
  unfold kind
  refine fld_bitsOf _ _ _ _ fun t ht => ?_
  rw [d.bitsAt_node nodes lines hM hn (by unfold nodeSize; omega), nodeBits, List.append_assoc,
    getD_keep _ _ (by rw [bitsOf_length]; exact ht)]

theorem left_encode (hM : nodes.length = d.M) {n : ℕ} (hn : n < d.M) :
    d.left (d.bitsAt nodes lines) n = nodes[n].2.1 % 2 ^ d.w := by
  unfold left
  refine fld_bitsOf _ _ _ _ fun t ht => ?_
  rw [Nat.add_assoc, d.bitsAt_node nodes lines hM hn (by unfold nodeSize; omega), nodeBits,
    List.append_assoc, getD_skip _ _ (bitsOf_length _ _),
    getD_keep _ _ (by rw [bitsOf_length]; exact ht)]

theorem right_encode (hM : nodes.length = d.M) {n : ℕ} (hn : n < d.M) :
    d.right (d.bitsAt nodes lines) n = nodes[n].2.2 % 2 ^ d.w := by
  unfold right
  refine fld_bitsOf _ _ _ _ fun t ht => ?_
  rw [show n * d.nodeSize + 3 + d.w + t = n * d.nodeSize + (3 + d.w + t) by omega,
    d.bitsAt_node nodes lines hM hn (by unfold nodeSize; omega), nodeBits,
    show 3 + d.w + t = (bitsOf nodes[n].1 3 ++ bitsOf nodes[n].2.1 d.w).length + t by
      simp [bitsOf_length], getD_append_right']

/-- A line field at offset `o` of width `k`, read where `B` was written after `A`. -/
theorem line_field (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ : ℕ} (hℓ : ℓ < d.N)
    (A B C : List Bool) (hsplit : d.lineBits lines[ℓ] = A ++ B ++ C) {k : ℕ} (hB : B.length = k)
    (hlen : A.length + k ≤ d.lineSize) (n : ℕ) (hBn : B = bitsOf n k) :
    fld (d.bitsAt nodes lines) (d.lineBase + ℓ * d.lineSize + A.length) k = n % 2 ^ k := by
  refine fld_bitsOf _ _ _ _ fun t ht => ?_
  rw [Nat.add_assoc, d.bitsAt_line nodes lines hM hN hℓ (by omega), hsplit, List.append_assoc,
    getD_append_right', getD_keep _ _ (by omega), hBn]

theorem fptr_encode (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    d.fptr (d.bitsAt nodes lines) ℓ = lines[ℓ].1 % 2 ^ d.w := by
  have := d.line_field nodes lines hM hN hℓ [] (bitsOf lines[ℓ].1 d.w)
    (bitsOf lines[ℓ].2.1 2 ++ bitsOf lines[ℓ].2.2.1 d.w ++ bitsOf lines[ℓ].2.2.2.1 d.w ++
      bitsOf lines[ℓ].2.2.2.2 d.w) (by simp [lineBits, List.append_assoc]) (bitsOf_length _ _)
    (by simp [lineSize]; omega) _ rfl
  simpa [fptr] using this

theorem tag_encode (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    d.tag (d.bitsAt nodes lines) ℓ = lines[ℓ].2.1 % 2 ^ 2 := by
  have := d.line_field nodes lines hM hN hℓ (bitsOf lines[ℓ].1 d.w) (bitsOf lines[ℓ].2.1 2)
    (bitsOf lines[ℓ].2.2.1 d.w ++ bitsOf lines[ℓ].2.2.2.1 d.w ++ bitsOf lines[ℓ].2.2.2.2 d.w)
    (by simp [lineBits, List.append_assoc]) (bitsOf_length _ _)
    (by simp [lineSize, bitsOf_length]; omega) _ rfl
  simpa [tag, bitsOf_length] using this

theorem fa_encode (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    d.fa (d.bitsAt nodes lines) ℓ = lines[ℓ].2.2.1 % 2 ^ d.w := by
  have := d.line_field nodes lines hM hN hℓ (bitsOf lines[ℓ].1 d.w ++ bitsOf lines[ℓ].2.1 2)
    (bitsOf lines[ℓ].2.2.1 d.w) (bitsOf lines[ℓ].2.2.2.1 d.w ++ bitsOf lines[ℓ].2.2.2.2 d.w)
    (by simp [lineBits, List.append_assoc]) (bitsOf_length _ _)
    (by simp [lineSize, bitsOf_length]; omega) _ rfl
  simpa [fa, bitsOf_length, Nat.add_assoc] using this

theorem fb_encode (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    d.fb (d.bitsAt nodes lines) ℓ = lines[ℓ].2.2.2.1 % 2 ^ d.w := by
  have := d.line_field nodes lines hM hN hℓ
    (bitsOf lines[ℓ].1 d.w ++ bitsOf lines[ℓ].2.1 2 ++ bitsOf lines[ℓ].2.2.1 d.w)
    (bitsOf lines[ℓ].2.2.2.1 d.w) (bitsOf lines[ℓ].2.2.2.2 d.w)
    (by simp [lineBits, List.append_assoc]) (bitsOf_length _ _)
    (by simp [lineSize, bitsOf_length]; omega) _ rfl
  simp only [List.length_append, bitsOf_length] at this
  rw [fb, show d.lineBase + ℓ * d.lineSize + 2 * d.w + 2 =
    d.lineBase + ℓ * d.lineSize + (d.w + 2 + d.w) by omega]
  exact this

theorem fc_encode (hM : nodes.length = d.M) (hN : lines.length = d.N) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    d.fc (d.bitsAt nodes lines) ℓ = lines[ℓ].2.2.2.2 % 2 ^ d.w := by
  have := d.line_field nodes lines hM hN hℓ
    (bitsOf lines[ℓ].1 d.w ++ bitsOf lines[ℓ].2.1 2 ++ bitsOf lines[ℓ].2.2.1 d.w ++
      bitsOf lines[ℓ].2.2.2.1 d.w) (bitsOf lines[ℓ].2.2.2.2 d.w) []
    (by simp [lineBits, List.append_assoc]) (bitsOf_length _ _)
    (by simp [lineSize, bitsOf_length]; omega) _ rfl
  simp only [List.length_append, bitsOf_length] at this
  rw [fc, show d.lineBase + ℓ * d.lineSize + 3 * d.w + 2 =
    d.lineBase + ℓ * d.lineSize + (d.w + 2 + d.w + d.w) by omega]
  exact this

end Dims

/-! ## The encoding of a derivation -/

/-- The formulas a justification mentions. -/
def Just.forms : Just → List Form
  | .ax _ a b c => [a, b, c]
  | .mp _ _ => []

/-- Every formula a derivation mentions. -/
def derivForms (dv : List (Form × Just)) : List Form := dv.flatMap fun l => l.1 :: l.2.forms

/-- Its table: every formula it mentions, with subformulas, each once, children first. -/
def derivTable (dv : List (Form × Just)) : List Form := tableOf (derivForms dv)

/-- A node: kind and children's addresses (a variable's index). -/
def nodeOf (T : List Form) : Form → ℕ × ℕ × ℕ
  | .var n => (0, n, 0)
  | .neg f => (1, T.idxOf f, 0)
  | .and f g => (2, T.idxOf f, T.idxOf g)
  | .or f g => (3, T.idxOf f, T.idxOf g)
  | .imp f g => (4, T.idxOf f, T.idxOf g)

/-- A line: formula pointer, tag, three fields. -/
def lineOf (T : List Form) (l : Form × Just) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match l.2 with
  | .ax k a b c => (T.idxOf l.1, k.val, T.idxOf a, T.idxOf b, T.idxOf c)
  | .mp i j => (T.idxOf l.1, 3, i, j, 0)

/-- The sizes for a derivation, with `w`-bit fields. -/
def derivDims (w : ℕ) (dv : List (Form × Just)) : Dims := ⟨w, (derivTable dv).length, dv.length⟩

/-- **The encoding of a derivation.** -/
def derivBits (w : ℕ) (dv : List (Form × Just)) : ℕ → Bool :=
  (derivDims w dv).bitsAt ((derivTable dv).map (nodeOf (derivTable dv)))
    (dv.map (lineOf (derivTable dv)))

theorem good_derivTable (dv : List (Form × Just)) : Good (derivTable dv) :=
  good_foldl _ _ good_nil

theorem mem_derivTable {dv : List (Form × Just)} {ψ : Form} (h : ψ ∈ derivForms dv) :
    ψ ∈ derivTable dv := mem_foldl _ _ _ (Or.inr h)

/-- The checks of `checkDeriv`, line by line. -/
theorem checkDeriv_lines : ∀ (prev : List Form) (dv : List (Form × Just)),
    checkDeriv prev dv = true → ∀ ℓ (hℓ : ℓ < dv.length),
      Ant.lineOK (prev ++ (dv.take ℓ).map Prod.fst) dv[ℓ].1 dv[ℓ].2 = true
  | _, [], _, ℓ, hℓ => by simp at hℓ
  | prev, (f, j) :: rest, h, ℓ, hℓ => by
    simp only [checkDeriv, Bool.and_eq_true] at h
    cases ℓ with
    | zero => simpa using h.1
    | succ ℓ =>
      have := checkDeriv_lines (prev ++ [f]) rest h.2 ℓ (by simpa using hℓ)
      simpa [List.take_succ_cons, List.append_assoc] using this

section

variable (w : ℕ) (dv : List (Form × Just))

/-- The table, and its size and variables within `w` bits. -/
structure Fits : Prop where
  table : (derivTable dv).length ≤ 2 ^ w
  lines : dv.length ≤ 2 ^ w
  vars : ∀ n, Form.var n ∈ derivTable dv → n < 2 ^ w

variable {w dv}

theorem idx_lt {ψ : Form} (h : ψ ∈ derivTable dv) :
    (derivTable dv).idxOf ψ < (derivTable dv).length := List.idxOf_lt_length_of_mem h

/-- The node at a formula's address. -/
theorem node_at {ψ : Form} (h : ψ ∈ derivTable dv) :
    ((derivTable dv).map (nodeOf (derivTable dv)))[(derivTable dv).idxOf ψ]'(by
      simpa using idx_lt h) = nodeOf (derivTable dv) ψ := by
  simp [List.getElem_idxOf]

theorem kind_at {ψ : Form} (h : ψ ∈ derivTable dv) :
    (derivDims w dv).kind (derivBits w dv) ((derivTable dv).idxOf ψ) =
      (nodeOf (derivTable dv) ψ).1 := by
  rw [derivBits, Dims.kind_encode _ _ _ (by simp [derivDims]) (by simpa [derivDims] using idx_lt h),
    node_at h]
  cases ψ <;> simp [nodeOf]

theorem left_at (hf : Fits w dv) {ψ : Form} (h : ψ ∈ derivTable dv) :
    (derivDims w dv).left (derivBits w dv) ((derivTable dv).idxOf ψ) =
      (nodeOf (derivTable dv) ψ).2.1 := by
  rw [derivBits, Dims.left_encode _ _ _ (by simp [derivDims]) (by simpa [derivDims] using idx_lt h),
    node_at h]
  have hg := (good_derivTable dv).2 ψ h
  cases ψ with
  | var n => exact Nat.mod_eq_of_lt (hf.vars n h)
  | neg f | and f g | or f g | imp f g =>
    have := (hg f (by simp [Form.children])).1
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (idx_lt this) hf.table)

theorem right_at (hf : Fits w dv) {ψ : Form} (h : ψ ∈ derivTable dv) :
    (derivDims w dv).right (derivBits w dv) ((derivTable dv).idxOf ψ) =
      (nodeOf (derivTable dv) ψ).2.2 := by
  rw [derivBits,
    Dims.right_encode _ _ _ (by simp [derivDims]) (by simpa [derivDims] using idx_lt h),
    node_at h]
  have hg := (good_derivTable dv).2 ψ h
  cases ψ with
  | var n | neg f => simp [nodeOf]
  | and f g | or f g | imp f g =>
    have := (hg g (by simp [Form.children])).1
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (idx_lt this) hf.table)

/-- **The formula at a formula's address is that formula.** -/
theorem form_idx (hf : Fits w dv) : ∀ ψ, ψ ∈ derivTable dv →
    (derivDims w dv).form (derivBits w dv) ((derivTable dv).idxOf ψ) = ψ := by
  intro ψ
  induction ψ with
  | var n =>
    intro h
    rw [Dims.form]
    have hk := kind_at (w := w) h
    have hl := left_at hf h
    simp only [nodeOf] at hk hl
    split_ifs <;> simp_all
  | neg f ih =>
    intro h
    have hg := (good_derivTable dv).2 _ h f (by simp [Form.children])
    rw [Dims.form_neg _ _ (by rw [kind_at (w := w) h]; rfl) (by rw [left_at hf h]; exact hg.2)
      (by rw [right_at hf h]; simp [nodeOf]; omega), left_at hf h]
    simp [nodeOf, ih hg.1]
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro h
    have h1 := (good_derivTable dv).2 _ h f (by simp [Form.children])
    have h2 := (good_derivTable dv).2 _ h g (by simp [Form.children])
    have hk := kind_at (w := w) h
    have hl := left_at hf h
    have hr := right_at hf h
    simp only [nodeOf] at hk hl hr
    rw [Dims.form, dite_pos' ⟨by rw [hl]; exact h1.2, by rw [hr]; exact h2.2⟩, hk, hl, hr]
    simp [ihf h1.1, ihg h2.1]

theorem child_mem {ψ c : Form} (h : ψ ∈ derivTable dv) (hc : c ∈ ψ.children) :
    c ∈ derivTable dv := ((good_derivTable dv).2 ψ h c hc).1

theorem imp_left_mem {f g : Form} (h : Form.imp f g ∈ derivTable dv) : f ∈ derivTable dv :=
  child_mem h (by simp [Form.children])

theorem imp_right_mem {f g : Form} (h : Form.imp f g ∈ derivTable dv) : g ∈ derivTable dv :=
  child_mem h (by simp [Form.children])

theorem neg_mem {f : Form} (h : Form.neg f ∈ derivTable dv) : f ∈ derivTable dv :=
  child_mem h (by simp [Form.children])

theorem right_imp (hf : Fits w dv) {f g : Form} (h : Form.imp f g ∈ derivTable dv) :
    (derivDims w dv).right (derivBits w dv) ((derivTable dv).idxOf (.imp f g)) =
      (derivTable dv).idxOf g := by
  rw [right_at hf h]; rfl

theorem left_imp (hf : Fits w dv) {f g : Form} (h : Form.imp f g ∈ derivTable dv) :
    (derivDims w dv).left (derivBits w dv) ((derivTable dv).idxOf (.imp f g)) =
      (derivTable dv).idxOf f := by
  rw [left_at hf h]; rfl

theorem kind_imp {f g : Form} (h : Form.imp f g ∈ derivTable dv) :
    (derivDims w dv).kind (derivBits w dv) ((derivTable dv).idxOf (.imp f g)) = 4 := by
  rw [kind_at (w := w) h]; rfl

theorem isImp_at (hf : Fits w dv) {f g : Form} (h : Form.imp f g ∈ derivTable dv) :
    (derivDims w dv).isImp (derivBits w dv) ((derivTable dv).idxOf (.imp f g))
      ((derivTable dv).idxOf f) ((derivTable dv).idxOf g) = true := by
  simp [Dims.isImp, kind_imp (w := w) h, left_imp hf h, right_imp hf h]

theorem isNeg_at (hf : Fits w dv) {f : Form} (h : Form.neg f ∈ derivTable dv) :
    (derivDims w dv).isNeg (derivBits w dv) ((derivTable dv).idxOf (.neg f))
      ((derivTable dv).idxOf f) = true := by
  simp [Dims.isNeg, kind_at (w := w) h, left_at hf h, nodeOf]

theorem idxOf_getElem_of_nodup {L : List Form} (hL : L.Nodup) {n : ℕ} (hn : n < L.length) :
    L.idxOf L[n] = n := by
  have hm : L.idxOf L[n] < L.length := List.idxOf_lt_length_of_mem (List.getElem_mem hn)
  exact (hL.getElem_inj_iff).1 (List.getElem_idxOf hm)

/-- **The table is a DAG.** -/
theorem tableOK_deriv (hf : Fits w dv) :
    (derivDims w dv).tableOK (derivBits w dv) = true := by
  simp only [Dims.tableOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq]
  intro n hn
  have hnT : n < (derivTable dv).length := by simpa [derivDims] using hn
  set ψ := (derivTable dv)[n] with hψ
  have hmem : ψ ∈ derivTable dv := List.getElem_mem hnT
  have hidx : (derivTable dv).idxOf ψ = n := idxOf_getElem_of_nodup (good_derivTable dv).1 hnT
  rw [← hidx, kind_at (w := w) hmem, left_at hf hmem, right_at hf hmem]
  have hg := (good_derivTable dv).2 ψ hmem
  cases hc : ψ with
  | var m => simp [nodeOf]
  | neg f =>
    rw [hc] at hg
    have := (hg f (by simp [Form.children])).2
    right; simp [nodeOf]; omega
  | and f g | or f g | imp f g =>
    rw [hc] at hg
    have h1 := (hg f (by simp [Form.children])).2
    have h2 := (hg g (by simp [Form.children])).2
    right; simp [nodeOf]; omega

theorem mem_derivForms_line {ℓ : ℕ} (hℓ : ℓ < dv.length) : dv[ℓ].1 ∈ derivForms dv := by
  simp only [derivForms, List.mem_flatMap]
  exact ⟨dv[ℓ], List.getElem_mem hℓ, List.mem_cons_self⟩

theorem mem_derivForms_ax {ℓ : ℕ} (hℓ : ℓ < dv.length) {k : Fin 3} {a b c : Form}
    (hj : dv[ℓ].2 = .ax k a b c) : a ∈ derivForms dv ∧ b ∈ derivForms dv ∧ c ∈ derivForms dv := by
  simp only [derivForms, List.mem_flatMap]
  refine ⟨⟨dv[ℓ], List.getElem_mem hℓ, ?_⟩, ⟨dv[ℓ], List.getElem_mem hℓ, ?_⟩,
    ⟨dv[ℓ], List.getElem_mem hℓ, ?_⟩⟩ <;> simp [hj, Just.forms]

theorem idx_mod (hf : Fits w dv) {ψ : Form} (h : ψ ∈ derivTable dv) :
    (derivTable dv).idxOf ψ % 2 ^ w = (derivTable dv).idxOf ψ :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (idx_lt h) hf.table)

theorem fptr_deriv (hf : Fits w dv) {ℓ : ℕ} (hℓ : ℓ < dv.length) :
    (derivDims w dv).fptr (derivBits w dv) ℓ = (derivTable dv).idxOf dv[ℓ].1 := by
  rw [derivBits, Dims.fptr_encode _ _ _ (by simp [derivDims]) (by simp [derivDims])
    (by simpa [derivDims] using hℓ)]
  simp only [List.getElem_map, lineOf]
  have := idx_mod hf (mem_derivTable (mem_derivForms_line hℓ))
  split <;> exact this

theorem fields_deriv {ℓ : ℕ} (hℓ : ℓ < dv.length) :
    (derivDims w dv).tag (derivBits w dv) ℓ = (lineOf (derivTable dv) dv[ℓ]).2.1 % 2 ^ 2 ∧
    (derivDims w dv).fa (derivBits w dv) ℓ = (lineOf (derivTable dv) dv[ℓ]).2.2.1 % 2 ^ w ∧
    (derivDims w dv).fb (derivBits w dv) ℓ = (lineOf (derivTable dv) dv[ℓ]).2.2.2.1 % 2 ^ w ∧
    (derivDims w dv).fc (derivBits w dv) ℓ = (lineOf (derivTable dv) dv[ℓ]).2.2.2.2 % 2 ^ w := by
  have hM : ((derivTable dv).map (nodeOf (derivTable dv))).length = (derivDims w dv).M := by
    simp [derivDims]
  have hN : (dv.map (lineOf (derivTable dv))).length = (derivDims w dv).N := by simp [derivDims]
  have hℓ' : ℓ < (derivDims w dv).N := by simpa [derivDims] using hℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [derivBits, Dims.tag_encode _ _ _ hM hN hℓ']; simp
  · rw [derivBits, Dims.fa_encode _ _ _ hM hN hℓ']; simp [derivDims]
  · rw [derivBits, Dims.fb_encode _ _ _ hM hN hℓ']; simp [derivDims]
  · rw [derivBits, Dims.fc_encode _ _ _ hM hN hℓ']; simp [derivDims]

theorem prev_get {ℓ k : ℕ} {q : Form} (hk : ((dv.take ℓ).map Prod.fst)[k]? = some q) :
    k < ℓ ∧ ∃ hkN : k < dv.length, dv[k].1 = q := by
  rw [List.getElem?_map, List.getElem?_take] at hk
  split_ifs at hk with h1
  · simp only [Option.map_eq_some_iff] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    obtain ⟨hkN, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    exact ⟨h1, hkN, rfl⟩
  · simp at hk

/-- What `checkDeriv` asks of a modus ponens line. -/
theorem mp_facts {ℓ i j : ℕ} {f : Form}
    (h : Ant.lineOK ((dv.take ℓ).map Prod.fst) f (.mp i j) = true) :
    i < ℓ ∧ j < ℓ ∧ ∃ (hiN : i < dv.length) (hjN : j < dv.length),
      dv[j].1 = .imp dv[i].1 f := by
  simp only [Ant.lineOK] at h
  split at h
  · rename_i p pq hp hpq
    obtain ⟨h1, hiN, rfl⟩ := prev_get hp
    obtain ⟨h2, hjN, rfl⟩ := prev_get hpq
    simp only [decide_eq_true_eq] at h
    exact ⟨h1, h2, hiN, hjN, h⟩
  · simp at h

/-- **Every line passes `encCheck`'s line check.** -/
theorem lineOK_deriv (hf : Fits w dv) (hd : checkDeriv [] dv = true) {ℓ : ℕ}
    (hℓ : ℓ < dv.length) : (derivDims w dv).lineOK (derivBits w dv) ℓ = true := by
  have hline := checkDeriv_lines [] dv hd ℓ hℓ
  rw [List.nil_append] at hline
  obtain ⟨htag, hfa, hfb, -⟩ := fields_deriv (w := w) hℓ
  have hfT := mem_derivTable (mem_derivForms_line hℓ)
  have hfp := fptr_deriv hf hℓ
  have hfM : (derivDims w dv).fptr (derivBits w dv) ℓ < (derivDims w dv).M := by
    rw [hfp]; simpa [derivDims] using idx_lt hfT
  unfold Dims.lineOK
  simp only [hfM, decide_true, Bool.true_and]
  generalize hj : dv[ℓ].2 = jst at hline htag hfa hfb
  cases jst with
  | ax k a b c =>
    obtain ⟨ha, hb, -⟩ := mem_derivForms_ax hℓ hj
    have haT := mem_derivTable ha
    have hbT := mem_derivTable hb
    simp only [lineOf, hj] at htag hfa hfb
    rw [idx_mod hf haT] at hfa
    rw [idx_mod hf hbT] at hfb
    simp only [Ant.lineOK, decide_eq_true_eq] at hline
    rw [hfp, htag, hfa, hfb]
    fin_cases k
    · -- K
      replace hline : dv[ℓ].1 = .imp a (.imp b a) := by
        simpa [schema, axK, Form.subst, sub3, fA, fB] using hline
      simp only [Nat.zero_mod]
      rw [hline] at hfT ⊢
      rw [right_imp hf hfT, isImp_at hf hfT, isImp_at hf (imp_right_mem hfT)]; rfl
    · -- S
      replace hline : dv[ℓ].1 = .imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)) := by
        simpa [schema, axS, Form.subst, sub3, fA, fB, fC] using hline
      obtain ⟨-, -, hc⟩ := mem_derivForms_ax hℓ hj
      have hcT := mem_derivTable hc
      have hfc := (fields_deriv (w := w) hℓ).2.2.2
      simp only [lineOf, hj] at hfc
      rw [idx_mod hf hcT] at hfc
      rw [hfc, hline]
      rw [hline] at hfT
      have hp := imp_left_mem hfT
      have hq := imp_right_mem hfT
      rw [kind_imp (w := w) hfT, left_imp hf hfT, right_imp hf hfT, right_imp hf hp,
        isImp_at hf hp, isImp_at hf (imp_right_mem hp), kind_imp (w := w) hq, left_imp hf hq,
        right_imp hf hq, isImp_at hf (imp_left_mem hq), isImp_at hf (imp_right_mem hq)]; rfl
    · -- CP
      replace hline : dv[ℓ].1 = .imp (.imp (.neg b) (.neg a)) (.imp a b) := by
        simpa [schema, axCP, Form.subst, sub3, fA, fB] using hline
      rw [hline] at hfT ⊢
      have hp := imp_left_mem hfT
      have hq := imp_right_mem hfT
      rw [kind_imp (w := w) hfT, left_imp hf hfT, kind_imp (w := w) hp, left_imp hf hp,
        right_imp hf hp, isNeg_at hf (imp_left_mem hp), isNeg_at hf (imp_right_mem hp),
        right_imp hf hfT, isImp_at hf hq]; rfl
  | mp i j =>
    obtain ⟨hi, hj', hiN, hjN, hpq⟩ := mp_facts hline
    simp only [lineOf, hj] at htag hfa hfb
    have hiw : i % 2 ^ w = i := Nat.mod_eq_of_lt (by have := hf.lines; omega)
    have hjw : j % 2 ^ w = j := Nat.mod_eq_of_lt (by have := hf.lines; omega)
    rw [htag, hfa, hfb, hiw, hjw]
    simp only [hi, hj', decide_true, Bool.true_and]
    have hjT := mem_derivTable (mem_derivForms_line hjN)
    rw [fptr_deriv hf hjN, fptr_deriv hf hiN, hfp, hpq]
    rw [hpq] at hjT
    exact isImp_at hf hjT

/-- **Decoding gives the derivation back.** -/
theorem decode_deriv (hf : Fits w dv) (hd : checkDeriv [] dv = true) :
    (derivDims w dv).decode (derivBits w dv) = dv := by
  apply List.ext_getElem (by simp [Dims.decode, derivDims])
  intro ℓ h1 hℓ
  simp only [Dims.decode, List.getElem_map, List.getElem_range]
  rw [fptr_deriv hf hℓ, form_idx hf _ (mem_derivTable (mem_derivForms_line hℓ))]
  obtain ⟨htag, hfa, hfb, hfc⟩ := fields_deriv (w := w) hℓ
  have hline := checkDeriv_lines [] dv hd ℓ hℓ
  rw [List.nil_append] at hline
  refine Prod.ext rfl ?_
  change (derivDims w dv).just (derivBits w dv) ℓ = dv[ℓ].2
  unfold Dims.just
  generalize hj : dv[ℓ].2 = jst at hline htag hfa hfb hfc
  cases jst with
  | ax k a b c =>
    obtain ⟨ha, hb, hc⟩ := mem_derivForms_ax hℓ hj
    simp only [lineOf, hj] at htag hfa hfb hfc
    rw [idx_mod hf (mem_derivTable ha)] at hfa
    rw [idx_mod hf (mem_derivTable hb)] at hfb
    rw [idx_mod hf (mem_derivTable hc)] at hfc
    rw [htag, hfa, hfb, hfc, form_idx hf _ (mem_derivTable ha), form_idx hf _ (mem_derivTable hb),
      form_idx hf _ (mem_derivTable hc)]
    fin_cases k <;> rfl
  | mp i j =>
    obtain ⟨hi, hj', -, -, -⟩ := mp_facts hline
    simp only [lineOf, hj] at htag hfa hfb
    rw [htag, hfa, hfb, Nat.mod_eq_of_lt (show i < 2 ^ w by have := hf.lines; omega),
      Nat.mod_eq_of_lt (show j < 2 ^ w by have := hf.lines; omega)]
    rfl

/-- **Completeness**: a derivation that `checkDeriv` accepts, within the sizes, has an encoding
that `encCheck` accepts and that decodes to it. -/
theorem encCheck_complete (hf : Fits w dv) (hd : checkDeriv [] dv = true) :
    (derivDims w dv).encCheck (derivBits w dv) = true ∧
      (derivDims w dv).decode (derivBits w dv) = dv := by
  refine ⟨?_, decode_deriv hf hd⟩
  simp only [Dims.encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨tableOK_deriv hf, fun ℓ hℓ => lineOK_deriv hf hd (by simpa [derivDims] using hℓ)⟩

/-- At a formula's address, the table holds that formula. -/
theorem isForm_idx (hf : Fits w dv) : ∀ ψ, ψ ∈ derivTable dv →
    (derivDims w dv).isForm (derivBits w dv) ψ ((derivTable dv).idxOf ψ) = true := by
  intro ψ
  induction ψ with
  | var n =>
    intro h
    have hk := kind_at (w := w) h
    have hl := left_at hf h
    simp only [nodeOf] at hk hl
    simp [Dims.isForm, hk, hl]
  | neg f ih =>
    intro h
    have hk := kind_at (w := w) h
    have hl := left_at hf h
    simp only [nodeOf] at hk hl
    simp [Dims.isForm, hk, hl, ih (neg_mem h)]
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro h
    have hk := kind_at (w := w) h
    have hl := left_at hf h
    have hr := right_at hf h
    simp only [nodeOf] at hk hl hr
    simp [Dims.isForm, hk, hl, hr, ihf (child_mem h (by simp [Form.children])),
      ihg (child_mem h (by simp [Form.children]))]

/-- **Completeness for a given formula**: a derivation of `φ` (its last line) that `checkDeriv`
accepts, within the sizes, has an encoding that the check for `φ` accepts. -/
theorem encCheckFor_complete (hf : Fits w dv) (hd : checkDeriv [] dv = true) (hne : dv ≠ [])
    {φ : Form} (hlast : (dv.getLast hne).1 = φ) :
    (derivDims w dv).encCheckFor (derivBits w dv) φ = true := by
  have hpos : 0 < dv.length := List.length_pos_of_ne_nil hne
  have hl : dv.length - 1 < dv.length := by omega
  have e : dv[dv.length - 1] = dv.getLast hne := (List.getLast_eq_getElem hne).symm
  simp only [Dims.encCheckFor, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨(encCheck_complete hf hd).1, by simpa [derivDims] using hpos⟩, ?_⟩
  have hN : (derivDims w dv).N - 1 = dv.length - 1 := by simp [derivDims]
  rw [hN, fptr_deriv hf hl, e, hlast]
  rw [← hlast, ← e]
  exact isForm_idx hf _ (mem_derivTable (mem_derivForms_line hl))

end

end Ant
