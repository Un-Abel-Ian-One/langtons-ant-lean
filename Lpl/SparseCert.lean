import Lpl.DagCert

/-!
# Sparse optimality certificates

A graph certificate (`Lpl/DagCert.lean`) gives every formula without a node the **cap**, the
largest cost, so every formula cheaper than the target, every axiom instance included, must be a
node: for a menu of `m` formulas that is at least `m³` nodes. A **sparse** certificate turns this
around: a formula without a node has value **1**, the smallest possible size of a proof tree,
and only formulas whose value matters are nodes. Most of the universe never needs to be written
down.

Values above 1 must then be justified against every way a formula can be derived, and that is
made finite by the shape of proofs:

* **`MenuTree.onSpine`**: a formula with a proof tree from the menu lies on the **right spine**
  of an axiom instance from the menu (`g` is on the spine of `x₁ → (x₂ → … → g)`). Modus ponens
  only ever moves one step down a spine.
* So a step `p, p → q ⊢ q` has `p → q` on the spine of an instance, and for a given `q` there are
  few possibilities: `q` a menu formula; `q = b → a` (K); `q = a → c` or `(a → b) → (a → c)` (S);
  `q = a → b` (CP), for menu formulas `a, b, c`; or `p → q` on the spine of a menu formula.
  `PairsOK` checks Knuth's inequality `val q ≤ val p + val (p → q) + 1` in each case. Every
  value is at least 1, so when `val q ≤ val p + 2` the step needs no node for `p → q`;
  otherwise the nodes of `p` and `p → q` are found by `find` and checked to be the right ones,
  so `find` needs no proof (`hashedFind` looks them up in a hash table).
* A node of value 2 or more must not be an axiom instance (`IsK`, `IsS`, `IsCP`).

**`sparse_lower_bound`**: under these conditions every proof tree from the menu has size at least
the value of its conclusion (`gval`). The theorems certified this way are word for word those of
graph certificates.

Standard axioms only.
-/

namespace Ant

/-! ## Proofs move down right spines -/

/-- `s` lies on the right spine of `g`: `g = x₁ → (x₂ → … → (xₖ → s))`, `k ≥ 0`. -/
inductive OnSpine (s : Form) : Form → Prop
  | refl : OnSpine s s
  | step {x y : Form} : OnSpine s y → OnSpine s (.imp x y)

theorem OnSpine.cases_imp {s x y : Form} (h : OnSpine s (.imp x y)) :
    s = .imp x y ∨ OnSpine s y := by
  cases h with
  | refl => exact Or.inl rfl
  | step h => exact Or.inr h

theorem OnSpine.imp_shape {P Q D : Form} (h : OnSpine (.imp P Q) D) : ∃ X Y, D = .imp X Y := by
  induction h with
  | refl => exact ⟨P, Q, rfl⟩
  | step _ _ => exact ⟨_, _, rfl⟩

theorem OnSpine.of_imp {x y g : Form} (h : OnSpine (.imp x y) g) : OnSpine y g := by
  induction h with
  | refl => exact .step .refl
  | step _ ih => exact .step ih

/-- **Every formula with a proof tree lies on the right spine of an axiom instance.** -/
theorem MenuTree.onSpine {menu : List Form} {f : Form} {n : ℕ} (h : MenuTree menu f n) :
    ∃ k a b c, a ∈ menu ∧ b ∈ menu ∧ c ∈ menu ∧ OnSpine f ((schema k).subst (sub3 a b c)) := by
  induction h with
  | ax k a b c ha hb hc => exact ⟨k, a, b, c, ha, hb, hc, .refl⟩
  | mp _ _ _ ihpq =>
    obtain ⟨k, a, b, c, ha, hb, hc, hs⟩ := ihpq
    exact ⟨k, a, b, c, ha, hb, hc, hs.of_imp⟩

theorem MenuTree.one_le {menu : List Form} {f : Form} {n : ℕ} (h : MenuTree menu f n) : 1 ≤ n := by
  induction h <;> omega

/-! ## The graph -/

/-- The conditions on the graph alone (as in `DagCert`). -/
structure GraphOK (look : ℕ → Option Node) (len : ℕ) (size : ℕ → ℕ) : Prop where
  none_ge : ∀ i, len ≤ i → look i = none
  wf : ∀ i < len, NodeWF look i
  size_ok : ∀ i < len, SizeOK look size i
  sorted : ∀ i, i + 1 < len → KeyLt (nodeKey look size i) (nodeKey look size (i + 1))

variable {look : ℕ → Option Node} {len : ℕ} {size val : ℕ → ℕ}

namespace GraphOK

theorem key_lt (hg : GraphOK look len size) :
    ∀ {i i' : ℕ}, i < i' → i' < len → KeyLt (nodeKey look size i) (nodeKey look size i')
  | i, i' + 1, hlt, hn => by
    by_cases h : i = i'
    · subst h; exact hg.sorted i hn
    · exact (hg.key_lt (by omega) (by omega)).trans (hg.sorted i' hn)

theorem eq_of_key_eq (hg : GraphOK look len size) {i i' : ℕ} (hi : i < len) (hi' : i' < len)
    (h : nodeKey look size i = nodeKey look size i') : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (h ▸ hg.key_lt hlt hi') (KeyLt.irrefl _)
  · exact heq
  · exact absurd (h ▸ hg.key_lt hgt hi) (KeyLt.irrefl _)

theorem size_denote (hg : GraphOK look len size) : ∀ i, i < len → (denote look i).size = size i
  | i, hi => by
    have hwf := hg.wf i hi
    have hs := hg.size_ok i hi
    unfold NodeWF at hwf
    unfold SizeOK at hs
    cases hn : look i with
    | none => simp [hn] at hwf
    | some nd =>
      rw [hn] at hwf hs
      cases nd with
      | var n => rw [denote_var hn]; simp only at hs; simp only [Form.size]; exact hs.symm
      | neg j =>
        rw [denote_neg hn hwf, Form.size, hg.size_denote j (by omega), hs]
      | imp j k =>
        rw [denote_imp hn hwf.1 hwf.2, Form.size, hg.size_denote j (by omega),
          hg.size_denote k (by omega), hs]

/-- **No formula appears twice in the graph.** -/
theorem denote_inj (hg : GraphOK look len size) :
    ∀ m i i', i + i' < m → i < len → i' < len → denote look i = denote look i' → i = i'
  | 0, _, _, h, _, _, _ => absurd h (by omega)
  | m + 1, i, i', hm, hi, hi', h => by
    apply hg.eq_of_key_eq hi hi'
    have hsz : size i = size i' := by
      rw [← hg.size_denote i hi, ← hg.size_denote i' hi', h]
    have hwf := hg.wf i hi
    have hwf' := hg.wf i' hi'
    unfold NodeWF at hwf hwf'
    unfold nodeKey
    cases hn : look i with
    | none => simp [hn] at hwf
    | some nd =>
      cases hn' : look i' with
      | none => simp [hn'] at hwf'
      | some nd' =>
        rw [hn] at hwf; rw [hn'] at hwf'
        cases nd <;> cases nd' <;> simp only [hsz]
        · rw [denote_var hn, denote_var hn'] at h; cases h; rfl
        · rw [denote_var hn, denote_neg hn' hwf'] at h; cases h
        · rw [denote_var hn, denote_imp hn' hwf'.1 hwf'.2] at h; cases h
        · rw [denote_neg hn hwf, denote_var hn'] at h; cases h
        · rename_i j j'
          rw [denote_neg hn hwf, denote_neg hn' hwf'] at h
          injection h with h
          rw [hg.denote_inj m j j' (by omega) (by omega) (by omega) h]
        · rw [denote_neg hn hwf, denote_imp hn' hwf'.1 hwf'.2] at h; cases h
        · rw [denote_imp hn hwf.1 hwf.2, denote_var hn'] at h; cases h
        · rw [denote_imp hn hwf.1 hwf.2, denote_neg hn' hwf'] at h; cases h
        · rename_i j k j' k'
          rw [denote_imp hn hwf.1 hwf.2, denote_imp hn' hwf'.1 hwf'.2] at h
          injection h with h1 h2
          rw [hg.denote_inj m j j' (by omega) (by omega) (by omega) h1,
            hg.denote_inj m k k' (by omega) (by omega) (by omega) h2]

theorem inj (hg : GraphOK look len size) {i i' : ℕ} (hi : i < len) (hi' : i' < len)
    (h : denote look i = denote look i') : i = i' :=
  hg.denote_inj _ i i' (Nat.lt_succ_self _) hi hi' h

theorem lt_of_some (hg : GraphOK look len size) {i : ℕ} {nd : Node} (h : look i = some nd) :
    i < len := by
  by_contra hge; rw [hg.none_ge i (by omega)] at h; cases h

/-- An implication node: its node, children, and their formulas. -/
theorem denote_of_imp (hg : GraphOK look len size) {i j k : ℕ} (h : look i = some (.imp j k)) :
    denote look i = .imp (denote look j) (denote look k) ∧ j < len ∧ k < len := by
  have hi := hg.lt_of_some h
  have hwf := hg.wf i hi
  unfold NodeWF at hwf; rw [h] at hwf
  exact ⟨denote_imp h hwf.1 hwf.2, by omega, by omega⟩

theorem denote_of_neg (hg : GraphOK look len size) {i j : ℕ} (h : look i = some (.neg j)) :
    denote look i = .neg (denote look j) ∧ j < len := by
  have hi := hg.lt_of_some h
  have hwf := hg.wf i hi
  unfold NodeWF at hwf; rw [h] at hwf
  exact ⟨denote_neg h hwf, by omega⟩

/-- A node whose formula is an implication is an implication node. -/
theorem imp_of_denote (hg : GraphOK look len size) {i : ℕ} (hi : i < len) {X Y : Form}
    (h : denote look i = .imp X Y) :
    ∃ j k, look i = some (.imp j k) ∧ denote look j = X ∧ denote look k = Y ∧ j < len ∧
      k < len := by
  have hwf := hg.wf i hi
  unfold NodeWF at hwf
  cases hn : look i with
  | none => rw [hn] at hwf; exact hwf.elim
  | some nd =>
    rw [hn] at hwf
    cases nd with
    | var _ => rw [denote_var hn] at h; cases h
    | neg _ => rw [denote_neg hn hwf] at h; cases h
    | imp j k =>
      rw [denote_imp hn hwf.1 hwf.2] at h
      injection h with h1 h2
      exact ⟨j, k, rfl, h1, h2, by omega, by omega⟩

theorem neg_of_denote (hg : GraphOK look len size) {i : ℕ} (hi : i < len) {X : Form}
    (h : denote look i = .neg X) : ∃ j, look i = some (.neg j) ∧ denote look j = X ∧ j < len := by
  have hwf := hg.wf i hi
  unfold NodeWF at hwf
  cases hn : look i with
  | none => rw [hn] at hwf; exact hwf.elim
  | some nd =>
    rw [hn] at hwf
    cases nd with
    | var _ => rw [denote_var hn] at h; cases h
    | neg j =>
      rw [denote_neg hn hwf] at h
      injection h with h1
      exact ⟨j, rfl, h1, by omega⟩
    | imp _ _ => rw [denote_imp hn hwf.1 hwf.2] at h; cases h

end GraphOK

/-! ## Values -/

open Classical in
/-- The value of a formula: the value of its node, or 1 if it has none. -/
noncomputable def gval (look : ℕ → Option Node) (len : ℕ) (val : ℕ → ℕ) (f : Form) : ℕ :=
  if h : ∃ i, i < len ∧ denote look i = f then val (Nat.find h) else 1

theorem gval_eq (hg : GraphOK look len size) {i : ℕ} (hi : i < len) :
    gval look len val (denote look i) = val i := by
  unfold gval
  split
  · rename_i h
    have hspec := Nat.find_spec h
    rw [hg.inj hspec.1 hi hspec.2]
  · rename_i h; exact absurd ⟨i, hi, rfl⟩ h

theorem gval_of_none {f : Form} (h : ¬ ∃ i, i < len ∧ denote look i = f) :
    gval look len val f = 1 := by
  unfold gval
  split
  · exact absurd ‹_› h
  · rfl

/-! ## The checks -/

/-- Knuth's inequality for `q` with premises `p` and `p → q`: either it holds whatever the value
of `p → q` (at least 1), or node `find p q` is `p → q` and it holds with its value. -/
def PairOK (look : ℕ → Option Node) (val : ℕ → ℕ) (find : ℕ → ℕ → ℕ) (p q : ℕ) : Prop :=
  val q ≤ val p + 2 ∨ (look (find p q) = some (.imp p q) ∧ val q ≤ val p + val (find p q) + 1)

instance {look : ℕ → Option Node} {val : ℕ → ℕ} {find : ℕ → ℕ → ℕ} {p q : ℕ} :
    Decidable (PairOK look val find p q) := by
  unfold PairOK; infer_instance

/-- `i` a menu formula: from `m` and `m → i`, for every menu formula `m` (K, S, CP). -/
def MenuPairs (look : ℕ → Option Node) (val : ℕ → ℕ) (menu : List ℕ) (find : ℕ → ℕ → ℕ)
    (i : ℕ) : Prop :=
  i ∈ menu → ∀ m ∈ menu, PairOK look val find m i

/-- Node `i = u → w`, with `u, w` from the menu. K: from `w` and `w → (u → w)`. S: from `u → b`
and `(u → b) → (u → w)`, for every menu formula `b`. CP: from `¬w → ¬u` and
`(¬w → ¬u) → (u → w)`. -/
def ImpPairs (look : ℕ → Option Node) (val : ℕ → ℕ) (menu : List ℕ) (find : ℕ → ℕ → ℕ)
    (fneg : ℕ → ℕ) (i u w : ℕ) : Prop :=
  u ∈ menu → w ∈ menu →
    PairOK look val find w i ∧
    (∀ b ∈ menu, look (find u b) = some (.imp u b) ∧ PairOK look val find (find u b) i) ∧
    (look (fneg w) = some (.neg w) ∧ look (fneg u) = some (.neg u) ∧
      look (find (fneg w) (fneg u)) = some (.imp (fneg w) (fneg u)) ∧
      PairOK look val find (find (fneg w) (fneg u)) i)

/-- Node `i = (a → b) → (a → c)`, menu formulas `a, b, c`. S: from `a → (b → c)` and the
instance. -/
def SPair (look : ℕ → Option Node) (val : ℕ → ℕ) (menu : List ℕ) (find : ℕ → ℕ → ℕ)
    (i a b c : ℕ) : Prop :=
  a ∈ menu → b ∈ menu → c ∈ menu →
    look (find b c) = some (.imp b c) ∧ look (find a (find b c)) = some (.imp a (find b c)) ∧
    PairOK look val find (find a (find b c)) i

instance {look : ℕ → Option Node} {val : ℕ → ℕ} {menu : List ℕ} {find : ℕ → ℕ → ℕ} {i : ℕ} :
    Decidable (MenuPairs look val menu find i) := by
  unfold MenuPairs; infer_instance

instance {look : ℕ → Option Node} {val : ℕ → ℕ} {menu : List ℕ} {find : ℕ → ℕ → ℕ}
    {fneg : ℕ → ℕ} {i u w : ℕ} : Decidable (ImpPairs look val menu find fneg i u w) := by
  unfold ImpPairs; infer_instance

instance {look : ℕ → Option Node} {val : ℕ → ℕ} {menu : List ℕ} {find : ℕ → ℕ → ℕ}
    {i a b c : ℕ} : Decidable (SPair look val menu find i a b c) := by
  unfold SPair; infer_instance

/-- Knuth's inequality for node `i`, for every way it can be the conclusion of a step whose
major premise is on the spine of an axiom instance (spines of menu formulas: `spineOK`). -/
def PairsOK (look : ℕ → Option Node) (val : ℕ → ℕ) (menu : List ℕ) (find : ℕ → ℕ → ℕ)
    (fneg : ℕ → ℕ) (i : ℕ) : Prop :=
  MenuPairs look val menu find i ∧
  (match look i with
   | some (.imp u w) =>
     ImpPairs look val menu find fneg i u w ∧
     (match look u, look w with
      | some (.imp a b), some (.imp a' c) => a' = a → SPair look val menu find i a b c
      | _, _ => True)
   | _ => True)

instance {look : ℕ → Option Node} {val : ℕ → ℕ} {menu : List ℕ} {find : ℕ → ℕ → ℕ}
    {fneg : ℕ → ℕ} {i : ℕ} : Decidable (PairsOK look val menu find fneg i) := by
  unfold PairsOK; (repeat' split) <;> infer_instance

/-- Node `i` is an instance of K with menu formulas. -/
def IsK (look : ℕ → Option Node) (menu : List ℕ) (i : ℕ) : Prop :=
  match look i with
  | some (.imp a t) =>
    a ∈ menu ∧ (match look t with
      | some (.imp b a') => a' = a ∧ b ∈ menu
      | _ => False)
  | _ => False

/-- Node `i` is an instance of S with menu formulas. -/
def IsS (look : ℕ → Option Node) (menu : List ℕ) (i : ℕ) : Prop :=
  match look i with
  | some (.imp t u) =>
    (match look t, look u with
     | some (.imp a v), some (.imp v1 w1) =>
       a ∈ menu ∧ (match look v with
         | some (.imp b c) => b ∈ menu ∧ c ∈ menu ∧
             look v1 = some (.imp a b) ∧ look w1 = some (.imp a c)
         | _ => False)
     | _, _ => False)
  | _ => False

/-- Node `i` is an instance of CP with menu formulas. -/
def IsCP (look : ℕ → Option Node) (menu : List ℕ) (i : ℕ) : Prop :=
  match look i with
  | some (.imp t u) =>
    (match look t with
     | some (.imp v w) =>
       (match look v, look w with
        | some (.neg b), some (.neg a) => a ∈ menu ∧ b ∈ menu ∧ look u = some (.imp a b)
        | _, _ => False)
     | _ => False)
  | _ => False

instance {look : ℕ → Option Node} {menu : List ℕ} {i : ℕ} : Decidable (IsK look menu i) := by
  unfold IsK; (repeat' split) <;> infer_instance

instance {look : ℕ → Option Node} {menu : List ℕ} {i : ℕ} : Decidable (IsS look menu i) := by
  unfold IsS; (repeat' split) <;> infer_instance

instance {look : ℕ → Option Node} {menu : List ℕ} {i : ℕ} : Decidable (IsCP look menu i) := by
  unfold IsCP; (repeat' split) <;> infer_instance

/-- Knuth's inequality along the spine of node `s` (for menu formulas), with `fuel` steps. -/
def spineOK (look : ℕ → Option Node) (val : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, s =>
    match look s with
    | some (.imp p q) => (!(decide (4 ≤ val q)) || decide (val q ≤ val p + val s + 1)) &&
        spineOK look val fuel q
    | _ => true

/-- **The conditions of a sparse certificate.** -/
structure SparseCert (look : ℕ → Option Node) (len : ℕ) (size val : ℕ → ℕ) (menu : List ℕ)
    (find : ℕ → ℕ → ℕ) (fneg : ℕ → ℕ) : Prop extends GraphOK look len size where
  menu_lt : ∀ m ∈ menu, m < len
  val_pos : ∀ i < len, 1 ≤ val i
  not_inst : ∀ i < len, 2 ≤ val i → ¬ IsK look menu i ∧ ¬ IsS look menu i ∧ ¬ IsCP look menu i
  pairs : ∀ i < len, 4 ≤ val i → PairsOK look val menu find fneg i
  spine : ∀ m ∈ menu, spineOK look val len m = true

/-! ## The lower bound -/

variable {menu : List ℕ} {find : ℕ → ℕ → ℕ} {fneg : ℕ → ℕ}

theorem SparseCert.mem_menu (hc : SparseCert look len size val menu find fneg) {X : Form}
    (h : X ∈ menu.map (denote look)) : ∃ m, m ∈ menu ∧ m < len ∧ denote look m = X := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨m, hm, hc.menu_lt m hm, rfl⟩

/-- A menu formula's node is in the menu. -/
theorem SparseCert.node_mem (hc : SparseCert look len size val menu find fneg) {i : ℕ}
    (hi : i < len) (h : denote look i ∈ menu.map (denote look)) : i ∈ menu := by
  obtain ⟨m, hm, hml, he⟩ := hc.mem_menu h
  rwa [hc.inj hi hml he.symm]

/-- Every formula has value at least 1. -/
theorem SparseCert.one_le_gval (hc : SparseCert look len size val menu find fneg) (f : Form) :
    1 ≤ gval look len val f := by
  unfold gval
  split
  · rename_i h; exact hc.val_pos _ (Nat.find_spec h).1
  · exact le_rfl

/-- From a passing `PairOK`: the inequality for the formulas. -/
theorem SparseCert.of_pair (hc : SparseCert look len size val menu find fneg) {p q : ℕ}
    (hp : p < len) (h : PairOK look val find p q) :
    val q ≤ gval look len val (denote look p) +
      gval look len val (.imp (denote look p) (denote look q)) + 1 := by
  rw [gval_eq hc.toGraphOK hp]
  rcases h with h | ⟨hx, hv⟩
  · have := hc.one_le_gval (.imp (denote look p) (denote look q))
    omega
  · obtain ⟨hd, -, -⟩ := hc.denote_of_imp hx
    rw [← hd, gval_eq hc.toGraphOK (hc.lt_of_some hx)]
    exact hv

/-- Along the spine of a node: a step whose major premise is on it satisfies the inequality. -/
theorem SparseCert.spine_step (hc : SparseCert look len size val menu find fneg) :
    ∀ (fuel s : ℕ), s < fuel → spineOK look val fuel s = true → ∀ {P Q : Form},
      OnSpine (.imp P Q) (denote look s) → ∀ {q : ℕ}, q < len → denote look q = Q →
      4 ≤ val q →
      val q ≤ gval look len val P + gval look len val (.imp P Q) + 1
  | 0, _, h, _, _, _, _, _, _, _, _ => absurd h (by omega)
  | fuel + 1, s, hs, hok, P, Q, hsp, q, hq, hqQ, h4 => by
    have hslen : s < len := by
      by_contra hge
      have hnone := hc.none_ge s (by omega)
      unfold denote at hsp; rw [hnone] at hsp
      cases hsp
    obtain ⟨X, Y, hXY⟩ := hsp.imp_shape
    obtain ⟨j, k, hlook, hj, hk, hjl, hkl⟩ := hc.imp_of_denote hslen hXY
    have hwf := hc.wf s hslen
    unfold NodeWF at hwf; rw [hlook] at hwf
    unfold spineOK at hok; rw [hlook] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hok
    have hds : denote look s = .imp (denote look j) (denote look k) := (hc.denote_of_imp hlook).1
    rw [hds] at hsp
    rcases hsp.cases_imp with he | h'
    · -- the step's major premise is node `s` itself
      injection he with hP hQ
      have hkq : k = q := hc.inj hkl hq (hQ.symm.trans hqQ.symm)
      rw [hP, hQ, ← hds, gval_eq hc.toGraphOK hslen, gval_eq hc.toGraphOK hjl]
      subst hkq
      rcases hok.1 with h | h
      · omega
      · exact h
    · have hk' : k < fuel := by omega
      exact hc.spine_step fuel k hk' hok.2 h' hq hqQ h4

/-- **A sparse certificate is a lower bound**: every proof tree from the menu has size at least
the value of its conclusion. -/
theorem sparse_lower_bound (hc : SparseCert look len size val menu find fneg) {f : Form} {n : ℕ}
    (h : MenuTree (menu.map (denote look)) f n) : gval look len val f ≤ n := by
  have hg := hc.toGraphOK
  induction h with
  | ax k a b c ha hb hc' =>
    by_cases hex : ∃ i, i < len ∧ denote look i = (schema k).subst (sub3 a b c)
    · obtain ⟨i, hi, hdi⟩ := hex
      rw [← hdi, gval_eq hg hi]
      by_contra hv
      have hni := hc.not_inst i hi (by omega)
      obtain ⟨ma, hma, hmal, rfl⟩ := hc.mem_menu ha
      obtain ⟨mb, hmb, hmbl, rfl⟩ := hc.mem_menu hb
      obtain ⟨mc, hmc, hmcl, rfl⟩ := hc.mem_menu hc'
      fin_cases k
      · -- K: a → (b → a)
        obtain ⟨j1, t, hl, hj1, ht, hj1l, htl⟩ := hg.imp_of_denote hi hdi
        obtain ⟨j2, j3, hlt, hj2, hj3, hj2l, hj3l⟩ := hg.imp_of_denote htl ht
        have e1 := hg.inj hj1l hmal hj1
        have e2 := hg.inj hj2l hmbl hj2
        have e3 := hg.inj hj3l hmal hj3
        subst e1 e2 e3
        exact hni.1 (by simp [IsK, hl, hlt, hma, hmb])
      · -- S: (a → (b → c)) → ((a → b) → (a → c))
        obtain ⟨t, u, hl, ht, hu, htl, hul⟩ := hg.imp_of_denote hi hdi
        obtain ⟨a1, v, hlt, ha1, hv', ha1l, hvl⟩ := hg.imp_of_denote htl ht
        obtain ⟨b1, c1, hlv, hb1, hc1, hb1l, hc1l⟩ := hg.imp_of_denote hvl hv'
        obtain ⟨v1, w1, hlu, hv1, hw1, hv1l, hw1l⟩ := hg.imp_of_denote hul hu
        obtain ⟨a2, b2, hlv1, ha2, hb2, ha2l, hb2l⟩ := hg.imp_of_denote hv1l hv1
        obtain ⟨a3, c2, hlw1, ha3, hc2, ha3l, hc2l⟩ := hg.imp_of_denote hw1l hw1
        have e1 := hg.inj ha1l hmal ha1
        have e2 := hg.inj hb1l hmbl hb1
        have e3 := hg.inj hc1l hmcl hc1
        have e4 := hg.inj ha2l hmal ha2
        have e5 := hg.inj hb2l hmbl hb2
        have e6 := hg.inj ha3l hmal ha3
        have e7 := hg.inj hc2l hmcl hc2
        subst e1 e2 e3 e4 e5 e6 e7
        exact hni.2.1 (by simp [IsS, hl, hlt, hlu, hlv, hma, hmb, hmc, hlv1, hlw1])
      · -- CP: (¬b → ¬a) → (a → b)
        obtain ⟨t, u, hl, ht, hu, htl, hul⟩ := hg.imp_of_denote hi hdi
        obtain ⟨v, w, hlt, hv', hw', hvl, hwl⟩ := hg.imp_of_denote htl ht
        obtain ⟨b1, hlv, hb1, hb1l⟩ := hg.neg_of_denote hvl hv'
        obtain ⟨a1, hlw, ha1, ha1l⟩ := hg.neg_of_denote hwl hw'
        obtain ⟨a2, b2, hlu, ha2, hb2, ha2l, hb2l⟩ := hg.imp_of_denote hul hu
        have e1 := hg.inj hb1l hmbl hb1
        have e2 := hg.inj ha1l hmal ha1
        have e3 := hg.inj ha2l hmal ha2
        have e4 := hg.inj hb2l hmbl hb2
        subst e1 e2 e3 e4
        exact hni.2.2 (by simp [IsCP, hl, hlt, hlv, hlw, hma, hmb, hlu])
    · rw [gval_of_none hex]
  | @mp p q m n hp hpq ihp ihpq =>
    have hm := hp.one_le
    have hn := hpq.one_le
    by_cases hex : ∃ i, i < len ∧ denote look i = q
    · obtain ⟨iq, hiq, rfl⟩ := hex
      rw [gval_eq hg hiq]
      by_cases h4 : val iq < 4
      · omega
      have hpo := hc.pairs iq hiq (by omega)
      -- the major premise lies on the spine of an instance
      suffices val iq ≤ gval look len val p + gval look len val (.imp p (denote look iq)) + 1 by
        omega
      obtain ⟨k, A, B, C, hA, hB, hC, hsp⟩ := hpq.onSpine
      obtain ⟨ma, hma, hmal, rfl⟩ := hc.mem_menu hA
      obtain ⟨mb, hmb, hmbl, rfl⟩ := hc.mem_menu hB
      obtain ⟨mc, hmc, hmcl, rfl⟩ := hc.mem_menu hC
      -- a node for `p` with a passing `PairOK` gives the inequality
      have fin : ∀ pn, pn < len → denote look pn = p → PairOK look val find pn iq →
          val iq ≤ gval look len val p + gval look len val (.imp p (denote look iq)) + 1 := by
        rintro pn hpn rfl hpair; exact hc.of_pair hpn hpair
      -- `q` a menu formula
      have menuq : ∀ mm ∈ menu, denote look mm = denote look iq → ∀ mp' ∈ menu,
          denote look mp' = p →
          val iq ≤ gval look len val p + gval look len val (.imp p (denote look iq)) + 1 := by
        intro mm hmm hmq mp' hmp' hpe
        have e := hg.inj (hc.menu_lt mm hmm) hiq hmq
        subst e
        exact fin mp' (hc.menu_lt mp' hmp') hpe (hpo.1 hmm mp' hmp')
      -- a step on the spine of a menu formula
      have spine : ∀ x ∈ menu, OnSpine (.imp p (denote look iq)) (denote look x) →
          val iq ≤ gval look len val p + gval look len val (.imp p (denote look iq)) + 1 :=
        fun x hx hs => hc.spine_step len x (hc.menu_lt x hx) (hc.spine x hx) hs hiq rfl (by omega)
      fin_cases k
      · -- K: a → (b → a)
        have hsp : OnSpine (.imp p (denote look iq))
            (.imp (denote look ma) (.imp (denote look mb) (denote look ma))) := hsp
        rcases hsp.cases_imp with he | hsp
        · -- p = a, q = b → a
          injection he with hpA hq
          obtain ⟨u, w, hl, hu, hw, hul, hwl⟩ := hg.imp_of_denote hiq hq
          have eu := hg.inj hul hmbl hu
          have ew := hg.inj hwl hmal hw
          subst eu ew
          have h2 := hpo.2
          simp only [hl] at h2
          exact fin w hwl hpA.symm (h2.1 hmb hma).1
        · rcases hsp.cases_imp with he | hsp
          · -- p = b, q = a
            injection he with hpB hqA
            exact menuq ma hma hqA.symm mb hmb hpB.symm
          · exact spine ma hma hsp
      · -- S: (a → (b → c)) → ((a → b) → (a → c))
        have hsp : OnSpine (.imp p (denote look iq))
            (.imp (.imp (denote look ma) (.imp (denote look mb) (denote look mc)))
              (.imp (.imp (denote look ma) (denote look mb))
                (.imp (denote look ma) (denote look mc)))) := hsp
        rcases hsp.cases_imp with he | hsp
        · -- p = a → (b → c), q = (a → b) → (a → c)
          injection he with hp' hq
          obtain ⟨u, w, hl, hu, hw, hul, hwl⟩ := hg.imp_of_denote hiq hq
          obtain ⟨a1, b1, hlu, ha1, hb1, ha1l, hb1l⟩ := hg.imp_of_denote hul hu
          obtain ⟨a2, c1, hlw, ha2, hc1, ha2l, hc1l⟩ := hg.imp_of_denote hwl hw
          rw [hg.inj ha1l hmal ha1, hg.inj hb1l hmbl hb1] at hlu
          rw [hg.inj ha2l hmal ha2, hg.inj hc1l hmcl hc1] at hlw
          have h2 := hpo.2
          simp only [hl, hlu, hlw] at h2
          have hS : SPair look val menu find iq ma mb mc := by
            exact h2.2 trivial
          obtain ⟨ht, hpn, hpair⟩ := hS hma hmb hmc
          refine fin _ (hg.lt_of_some hpn) ?_ hpair
          rw [(hg.denote_of_imp hpn).1, (hg.denote_of_imp ht).1, hp']
        · rcases hsp.cases_imp with he | hsp
          · -- p = a → b, q = a → c
            injection he with hp' hq
            obtain ⟨u, w, hl, hu, hw, hul, hwl⟩ := hg.imp_of_denote hiq hq
            have eu := hg.inj hul hmal hu
            have ew := hg.inj hwl hmcl hw
            subst eu ew
            have h2 := hpo.2
            simp only [hl] at h2
            obtain ⟨hfl, hpair⟩ := (h2.1 hma hmc).2.1 mb hmb
            refine fin _ (hg.lt_of_some hfl) ?_ hpair
            rw [(hg.denote_of_imp hfl).1, hp']
          · rcases hsp.cases_imp with he | hsp
            · -- p = a, q = c
              injection he with hpA hqC
              exact menuq mc hmc hqC.symm ma hma hpA.symm
            · exact spine mc hmc hsp
      · -- CP: (¬b → ¬a) → (a → b)
        have hsp : OnSpine (.imp p (denote look iq))
            (.imp (.imp (.neg (denote look mb)) (.neg (denote look ma)))
              (.imp (denote look ma) (denote look mb))) := hsp
        rcases hsp.cases_imp with he | hsp
        · -- p = ¬b → ¬a, q = a → b
          injection he with hp' hq
          obtain ⟨u, w, hl, hu, hw, hul, hwl⟩ := hg.imp_of_denote hiq hq
          have eu := hg.inj hul hmal hu
          have ew := hg.inj hwl hmbl hw
          subst eu ew
          have h2 := hpo.2
          simp only [hl] at h2
          obtain ⟨hnw, hnu, hfl, hpair⟩ := (h2.1 hma hmb).2.2
          refine fin _ (hg.lt_of_some hfl) ?_ hpair
          rw [(hg.denote_of_imp hfl).1, (hg.denote_of_neg hnw).1, (hg.denote_of_neg hnu).1, hp']
        · rcases hsp.cases_imp with he | hsp
          · -- p = a, q = b
            injection he with hpA hqB
            exact menuq mb hmb hqB.symm ma hma hpA.symm
          · exact spine mb hmb hsp
    · rw [gval_of_none hex]; omega

/-! ## Assembling a certificate from checks -/

/-- Everything required of one node. -/
def SNodeOK (look : ℕ → Option Node) (len : ℕ) (size val : ℕ → ℕ) (menu : List ℕ)
    (find : ℕ → ℕ → ℕ) (fneg : ℕ → ℕ) (i : ℕ) : Prop :=
  1 ≤ val i ∧ NodeWF look i ∧ SizeOK look size i ∧
    (i + 1 < len → KeyLt (nodeKey look size i) (nodeKey look size (i + 1))) ∧
    (2 ≤ val i → ¬ IsK look menu i ∧ ¬ IsS look menu i ∧ ¬ IsCP look menu i) ∧
    (4 ≤ val i → PairsOK look val menu find fneg i)

instance {look : ℕ → Option Node} {len : ℕ} {size val : ℕ → ℕ} {menu : List ℕ}
    {find : ℕ → ℕ → ℕ} {fneg : ℕ → ℕ} {i : ℕ} :
    Decidable (SNodeOK look len size val menu find fneg i) := by
  unfold SNodeOK; infer_instance

/-- **A sparse certificate from its checks.** -/
theorem SparseCert.of_checks (hnone : ∀ i, len ≤ i → look i = none)
    (hall : ∀ i < len, SNodeOK look len size val menu find fneg i)
    (hmenu : ∀ m ∈ menu, m < len ∧ spineOK look val len m = true) :
    SparseCert look len size val menu find fneg where
  none_ge := hnone
  val_pos i hi := (hall i hi).1
  wf i hi := (hall i hi).2.1
  size_ok i hi := (hall i hi).2.2.1
  sorted i hi := (hall i (by omega)).2.2.2.1 hi
  menu_lt m hm := (hmenu m hm).1
  not_inst i hi := (hall i hi).2.2.2.2.1
  pairs i hi := (hall i hi).2.2.2.2.2
  spine m hm := (hmenu m hm).2

/-- **The optimality theorem from a certificate**: every proof tree of the formula of node `t`
has size at least its value. -/
theorem SparseCert.optimal (hc : SparseCert look len size val menu find fneg) {t : ℕ}
    (ht : t < len) {n : ℕ} (h : MenuTree (menu.map (denote look)) (denote look t) n) :
    val t ≤ n := by
  have := sparse_lower_bound hc h
  rwa [gval_eq hc.toGraphOK ht] at this

/-! ## Checking ranges of nodes -/

/-- `f` holds at `lo, lo + 1, …, lo + n - 1`: a plain Boolean loop, which Lean's kernel runs much
faster than the decision procedure for `∀ i, lo ≤ i → i < hi → P i`. -/
def allR (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => f lo && allR f (lo + 1) n

theorem allR_spec {f : ℕ → Bool} : ∀ {lo n : ℕ}, allR f lo n = true →
    ∀ i, lo ≤ i → i < lo + n → f i = true
  | _, 0, _, _, _, h2 => absurd h2 (by omega)
  | lo, n + 1, h, i, h1, h2 => by
    simp only [allR, Bool.and_eq_true] at h
    by_cases e : i = lo
    · subst e; exact h.1
    · exact allR_spec h.2 i (by omega) (by omega)

theorem forall_of_allR {P : ℕ → Prop} [DecidablePred P] {lo hi : ℕ}
    (h : allR (fun i => decide (P i)) lo (hi - lo) = true) : ∀ i, lo ≤ i → i < hi → P i :=
  fun i h1 h2 => of_decide_eq_true (allR_spec h i h1 (by omega))

/-! ## Packing -/

def nthN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthN xs n

def nthL : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthL xs n

/-- Entry `idx` of a table packed `bits` bits per entry, 500 entries per number and 32 numbers
per group: the same layout as `slot`, read with plain recursion, shifts and masks, which the
kernel evaluates about twice as fast. -/
def fslot (Ns : List (List ℕ)) (bits idx : ℕ) : ℕ :=
  (nthN (nthL Ns (idx / 16000)) (idx / 500 % 32) >>> (bits * (idx % 500))) &&& (2 ^ bits - 1)

/-- A node packed into 64 bits: kind (2 bits), children (22 + 22, so up to 4,194,304 nodes),
size (10), value (8). -/
def spUnpack (w : ℕ) : Node :=
  match w &&& 3 with
  | 0 => .var (w >>> 2 &&& 4194303)
  | 1 => .neg (w >>> 2 &&& 4194303)
  | _ => .imp (w >>> 2 &&& 4194303) (w >>> 24 &&& 4194303)

def spLook (Ns : List (List ℕ)) (len : ℕ) (i : ℕ) : Option Node :=
  if i < len then some (spUnpack (fslot Ns 64 i)) else none

def spSize (Ns : List (List ℕ)) (i : ℕ) : ℕ := fslot Ns 64 i >>> 46 &&& 1023

def spVal (Ns : List (List ℕ)) (i : ℕ) : ℕ := fslot Ns 64 i >>> 56 &&& 255

theorem spLook_none (Ns : List (List ℕ)) (len : ℕ) : ∀ i, len ≤ i → spLook Ns len i = none := by
  intro i hi; simp [spLook, show ¬ i < len by omega]

/-- Linear probing for node `nd` in a hash table of node indices (22 bits each, `P` slots),
starting at slot `h`. Each answer is checked by `look` before it is used. -/
def hprobe (Hs : List (List ℕ)) (P : ℕ) (look : ℕ → Option Node) (nd : Node) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, h =>
    let x := fslot Hs 22 (h % P)
    if look x = some nd then x else hprobe Hs P look nd fuel (h + 1)

/-- Where the search for `j → k` and for `¬j` starts: the indices mixed by multiplying with
large odd constants and keeping middle bits, so that nearby indices spread out. -/
def hashImp (j k : ℕ) : ℕ := ((j * 2654435761 + k * 40503 + 1) * 2246822519) >>> 17
def hashNeg (j : ℕ) : ℕ := ((j * 2654435761 + 7) * 2246822519) >>> 17

/-- The node `j → k`, from the hash table. -/
def hashedFind (Ns Hs : List (List ℕ)) (len P j k : ℕ) : ℕ :=
  hprobe Hs P (spLook Ns len) (.imp j k) 64 (hashImp j k)

/-- The node `¬j`, from the hash table. -/
def hashedFneg (Ns Hs : List (List ℕ)) (len P j : ℕ) : ℕ :=
  hprobe Hs P (spLook Ns len) (.neg j) 64 (hashNeg j)

end Ant
