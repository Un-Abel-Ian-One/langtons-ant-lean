import Lpl.ProofSearch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Optimality certificates on a shared graph of formulas

Writing every formula of a certificate out in full is expensive. Here formulas are stored the
way a search program stores them, as a **shared graph** (a DAG): node `i` is a variable, or `¬`
of an earlier node, or an implication between two earlier nodes. Every subformula appears once,
and every check is arithmetic on node numbers.

The graph is given by functions: `look i` (the node), `size i` (its formula's size) and `cost i`,
for `i < len`. A concrete certificate packs these into a few large numbers, which Lean's kernel
reads with fast arithmetic (`Lpl/DnElimCert.lean`).

* `denote look i`: the formula of node `i`.
* `DagCert`: the certificate conditions, all finite:
  * children come before their parents, and the recorded sizes are the formulas' sizes;
  * the nodes are **strictly increasing** in a key (size, kind, children), so no formula appears
    twice (`denote_inj`);
  * every cost is at most the cap, and Knuth's inequality holds at every implication node whose
    premise and itself are cheaper than the cap;
  * every axiom instance from the menu is a node of cost at most 1 (`Shape`).
* `fcost`: the cost of a formula, read from its node (the cap if it has none).
* **`dag_lower_bound`**: under these conditions every proof tree from the menu has size at least
  the cost of its conclusion.
* `DagCert.of_checks`: assembles a certificate from per-node and per-instance checks.

Standard axioms only.
-/

namespace Ant

/-- A node of the shared graph. -/
inductive Node
  | var (n : ℕ)
  | neg (j : ℕ)
  | imp (j k : ℕ)
  deriving DecidableEq

def Form.size : Form → ℕ
  | .var _ => 1
  | .neg f => f.size + 1
  | .and f g => f.size + g.size + 1
  | .or f g => f.size + g.size + 1
  | .imp f g => f.size + g.size + 1

/-- The formula of node `i`. -/
def denote (look : ℕ → Option Node) (i : ℕ) : Form :=
  match look i with
  | some (.var n) => .var n
  | some (.neg j) => if _h : j < i then .neg (denote look j) else .var 0
  | some (.imp j k) => if _h : j < i ∧ k < i then .imp (denote look j) (denote look k) else .var 0
  | none => .var 0
termination_by i
decreasing_by all_goals omega

variable {look : ℕ → Option Node} {len : ℕ} {size cost : ℕ → ℕ} {cap : ℕ} {menu : List ℕ}

theorem denote_var {i n : ℕ} (h : look i = some (.var n)) : denote look i = .var n := by
  rw [denote, h]

theorem denote_neg {i j : ℕ} (h : look i = some (.neg j)) (hj : j < i) :
    denote look i = .neg (denote look j) := by
  rw [denote, h]; simp [hj]

theorem denote_imp {i j k : ℕ} (h : look i = some (.imp j k)) (hj : j < i) (hk : k < i) :
    denote look i = .imp (denote look j) (denote look k) := by
  rw [denote, h]; simp [hj, hk]

/-! ## The conditions on the graph -/

/-- Node `i` exists, and its children come before it. -/
def NodeWF (look : ℕ → Option Node) (i : ℕ) : Prop :=
  match look i with
  | some (.var _) => True
  | some (.neg j) => j < i
  | some (.imp j k) => j < i ∧ k < i
  | none => False

instance {look : ℕ → Option Node} {i : ℕ} : Decidable (NodeWF look i) := by
  unfold NodeWF; split <;> infer_instance

/-- The recorded size of node `i` is the size of its formula. -/
def SizeOK (look : ℕ → Option Node) (size : ℕ → ℕ) (i : ℕ) : Prop :=
  match look i with
  | some (.var _) => size i = 1
  | some (.neg j) => size i = size j + 1
  | some (.imp j k) => size i = size j + size k + 1
  | none => False

instance {look : ℕ → Option Node} {size : ℕ → ℕ} {i : ℕ} : Decidable (SizeOK look size i) := by
  unfold SizeOK; split <;> infer_instance

/-- The key of a node: its size, its kind and its children. -/
def nodeKey (look : ℕ → Option Node) (size : ℕ → ℕ) (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match look i with
  | some (.var n) => (size i, 0, n, 0)
  | some (.neg j) => (size i, 1, j, 0)
  | some (.imp j k) => (size i, 2, j, k)
  | none => (0, 0, 0, 0)

/-- Lexicographic order on keys. -/
def KeyLt (a b : ℕ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

instance (a b : ℕ × ℕ × ℕ × ℕ) : Decidable (KeyLt a b) := by unfold KeyLt; infer_instance

theorem KeyLt.trans {a b c : ℕ × ℕ × ℕ × ℕ} (h1 : KeyLt a b) (h2 : KeyLt b c) : KeyLt a c := by
  unfold KeyLt at *; omega

theorem KeyLt.irrefl (a : ℕ × ℕ × ℕ × ℕ) : ¬ KeyLt a a := by unfold KeyLt; omega

/-- Knuth's inequality at an implication node (when the premise and the node are cheaper than
the cap). -/
def ImpNodeOK (look : ℕ → Option Node) (cost : ℕ → ℕ) (cap : ℕ) (i : ℕ) : Prop :=
  match look i with
  | some (.imp j k) => cost j < cap → cost i < cap → cost k ≤ cost j + cost i + 1
  | _ => True

instance {look : ℕ → Option Node} {cost : ℕ → ℕ} {cap i : ℕ} :
    Decidable (ImpNodeOK look cost cap i) := by
  unfold ImpNodeOK; split <;> infer_instance

/-- Node `x` is the instance of schema `k` with nodes `a, b, c` substituted. -/
def Shape (look : ℕ → Option Node) : Fin 3 → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, a, b, _, x =>       -- K: a → (b → a)
    match look x with
    | some (.imp a' t) => a' = a ∧ look t = some (.imp b a)
    | _ => False
  | 1, a, b, c, x =>       -- S: (a → (b → c)) → ((a → b) → (a → c))
    match look x with
    | some (.imp t u) =>
      (match look t with
        | some (.imp a' v) => a' = a ∧ look v = some (.imp b c)
        | _ => False) ∧
      (match look u with
        | some (.imp v w) => look v = some (.imp a b) ∧ look w = some (.imp a c)
        | _ => False)
    | _ => False
  | 2, a, b, _, x =>       -- CP: (¬b → ¬a) → (a → b)
    match look x with
    | some (.imp t u) =>
      (match look t with
        | some (.imp v w) => look v = some (.neg b) ∧ look w = some (.neg a)
        | _ => False) ∧ look u = some (.imp a b)
    | _ => False

instance {look : ℕ → Option Node} {k : Fin 3} {a b c x : ℕ} : Decidable (Shape look k a b c x) := by
  unfold Shape; (repeat' split) <;> infer_instance

/-- **The certificate conditions.** -/
structure DagCert (look : ℕ → Option Node) (len : ℕ) (size cost : ℕ → ℕ) (cap : ℕ)
    (menu : List ℕ) : Prop where
  none_ge : ∀ i, len ≤ i → look i = none
  wf : ∀ i < len, NodeWF look i
  size_ok : ∀ i < len, SizeOK look size i
  sorted : ∀ i, i + 1 < len → KeyLt (nodeKey look size i) (nodeKey look size (i + 1))
  le_cap : ∀ i < len, cost i ≤ cap
  imp : ∀ i < len, ImpNodeOK look cost cap i
  inst : ∀ (k : Fin 3), ∀ a ∈ menu, ∀ b ∈ menu, ∀ c ∈ menu,
    ∃ x < len, Shape look k a b c x ∧ cost x ≤ 1

/-! ## No formula appears twice -/

theorem key_lt_of_lt (hc : DagCert look len size cost cap menu) :
    ∀ {i i' : ℕ}, i < i' → i' < len → KeyLt (nodeKey look size i) (nodeKey look size i')
  | i, i' + 1, hlt, hn => by
    by_cases h : i = i'
    · subst h; exact hc.sorted i hn
    · exact (key_lt_of_lt hc (by omega) (by omega)).trans (hc.sorted i' hn)

theorem eq_of_key_eq (hc : DagCert look len size cost cap menu) {i i' : ℕ} (hi : i < len)
    (hi' : i' < len) (h : nodeKey look size i = nodeKey look size i') : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (h ▸ key_lt_of_lt hc hlt hi') (KeyLt.irrefl _)
  · exact heq
  · exact absurd (h ▸ key_lt_of_lt hc hgt hi) (KeyLt.irrefl _)

theorem size_denote (hc : DagCert look len size cost cap menu) :
    ∀ i, i < len → (denote look i).size = size i
  | i, hi => by
    have hwf := hc.wf i hi
    have hs := hc.size_ok i hi
    unfold NodeWF at hwf
    unfold SizeOK at hs
    cases hn : look i with
    | none => simp [hn] at hwf
    | some nd =>
      rw [hn] at hwf hs
      cases nd with
      | var n => rw [denote_var hn]; simp only at hs; simp only [Form.size]; exact hs.symm
      | neg j =>
        rw [denote_neg hn hwf, Form.size, size_denote hc j (by omega), hs]
      | imp j k =>
        rw [denote_imp hn hwf.1 hwf.2, Form.size, size_denote hc j (by omega),
          size_denote hc k (by omega), hs]

/-- **No formula appears twice in the graph.** -/
theorem denote_inj (hc : DagCert look len size cost cap menu) :
    ∀ m i i', i + i' < m → i < len → i' < len → denote look i = denote look i' → i = i'
  | 0, _, _, h, _, _, _ => absurd h (by omega)
  | m + 1, i, i', hm, hi, hi', h => by
    apply eq_of_key_eq hc hi hi'
    have hsz : size i = size i' := by
      rw [← size_denote hc i hi, ← size_denote hc i' hi', h]
    have hwf := hc.wf i hi
    have hwf' := hc.wf i' hi'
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
          rw [denote_inj hc m j j' (by omega) (by omega) (by omega) h]
        · rw [denote_neg hn hwf, denote_imp hn' hwf'.1 hwf'.2] at h; cases h
        · rw [denote_imp hn hwf.1 hwf.2, denote_var hn'] at h; cases h
        · rw [denote_imp hn hwf.1 hwf.2, denote_neg hn' hwf'] at h; cases h
        · rename_i j k j' k'
          rw [denote_imp hn hwf.1 hwf.2, denote_imp hn' hwf'.1 hwf'.2] at h
          injection h with h1 h2
          rw [denote_inj hc m j j' (by omega) (by omega) (by omega) h1,
            denote_inj hc m k k' (by omega) (by omega) (by omega) h2]

/-! ## Costs of formulas, and the lower bound -/

open Classical in
/-- The cost of a formula: the cost of its node, or the cap if it has none. -/
noncomputable def fcost (look : ℕ → Option Node) (len : ℕ) (cost : ℕ → ℕ) (cap : ℕ)
    (f : Form) : ℕ :=
  if h : ∃ i, i < len ∧ denote look i = f then cost (Nat.find h) else cap

theorem fcost_eq (hc : DagCert look len size cost cap menu) {i : ℕ} (hi : i < len) :
    fcost look len cost cap (denote look i) = cost i := by
  have hex : ∃ i', i' < len ∧ denote look i' = denote look i := ⟨i, hi, rfl⟩
  unfold fcost
  split
  · rename_i h
    have hspec := Nat.find_spec h
    rw [denote_inj hc _ _ _ (Nat.lt_succ_self _) hspec.1 hi hspec.2]
  · exact absurd hex ‹_›

theorem fcost_le (hc : DagCert look len size cost cap menu) (f : Form) :
    fcost look len cost cap f ≤ cap := by
  unfold fcost
  split
  · rename_i h; exact hc.le_cap _ (Nat.find_spec h).1
  · exact le_rfl

theorem exists_node_of_fcost_lt {f : Form} (h : fcost look len cost cap f < cap) :
    ∃ i, i < len ∧ denote look i = f := by
  unfold fcost at h
  split at h
  · assumption
  · exact absurd h (lt_irrefl _)

theorem shape_denote (hc : DagCert look len size cost cap menu) {k : Fin 3} {a b c x : ℕ}
    (h : Shape look k a b c x) :
    denote look x = (schema k).subst (sub3 (denote look a) (denote look b) (denote look c)) := by
  have wf : ∀ i, look i ≠ none → NodeWF look i := fun i hi =>
    hc.wf i (by by_contra hge; exact hi (hc.none_ge i (by omega)))
  have imp_wf : ∀ {i j k : ℕ}, look i = some (.imp j k) → j < i ∧ k < i := fun {i j k} hn => by
    have := wf i (by simp [hn]); unfold NodeWF at this; rw [hn] at this; exact this
  have neg_wf : ∀ {i j : ℕ}, look i = some (.neg j) → j < i := fun {i j} hn => by
    have := wf i (by simp [hn]); unfold NodeWF at this; rw [hn] at this; exact this
  have dimp : ∀ {i j k : ℕ}, look i = some (.imp j k) →
      denote look i = .imp (denote look j) (denote look k) := fun hn =>
    denote_imp hn (imp_wf hn).1 (imp_wf hn).2
  have dneg : ∀ {i j : ℕ}, look i = some (.neg j) → denote look i = .neg (denote look j) :=
    fun hn => denote_neg hn (neg_wf hn)
  fin_cases k
  · simp only [Shape] at h
    split at h
    · rename_i a' t hxn
      obtain ⟨rfl, ht⟩ := h
      rw [dimp hxn, dimp ht]; rfl
    · exact h.elim
  · simp only [Shape] at h
    split at h
    · rename_i t u hxn
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i a' v htn
        obtain ⟨rfl, hv⟩ := h1
        split at h2
        · rename_i v' w hun
          obtain ⟨hv', hw⟩ := h2
          rw [dimp hxn, dimp htn, dimp hv, dimp hun, dimp hv', dimp hw]; rfl
        · exact h2.elim
      · exact h1.elim
    · exact h.elim
  · simp only [Shape] at h
    split at h
    · rename_i t u hxn
      obtain ⟨h1, hu⟩ := h
      split at h1
      · rename_i v w htn
        obtain ⟨hv, hw⟩ := h1
        rw [dimp hxn, dimp htn, dneg hv, dneg hw, dimp hu]; rfl
      · exact h1.elim
    · exact h.elim

/-- **A graph certificate is a lower bound**: every proof tree from the menu has size at least
the cost of its conclusion. -/
theorem dag_lower_bound (hc : DagCert look len size cost cap menu) {f : Form} {n : ℕ}
    (h : MenuTree (menu.map (denote look)) f n) : fcost look len cost cap f ≤ n := by
  induction h with
  | ax k a b c ha hb hc' =>
    obtain ⟨ia, hia, rfl⟩ := List.mem_map.1 ha
    obtain ⟨ib, hib, rfl⟩ := List.mem_map.1 hb
    obtain ⟨ic, hic, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨x, hx, hshape, hcost⟩ := hc.inst k ia hia ib hib ic hic
    rw [← shape_denote hc hshape, fcost_eq hc hx]
    exact hcost
  | @mp p q m n _ _ ihp ihpq =>
    have hq := fcost_le hc q
    by_cases hp : fcost look len cost cap p < cap
    · by_cases hg : fcost look len cost cap (.imp p q) < cap
      · obtain ⟨j, hj, rfl⟩ := exists_node_of_fcost_lt hp
        obtain ⟨i, hi, hdi⟩ := exists_node_of_fcost_lt hg
        have hwf := hc.wf i hi
        unfold NodeWF at hwf
        cases hn : look i with
        | none => rw [hn] at hwf; exact hwf.elim
        | some nd =>
          rw [hn] at hwf
          cases nd with
          | var _ => rw [denote_var hn] at hdi; cases hdi
          | neg _ => rw [denote_neg hn hwf] at hdi; cases hdi
          | imp j' k' =>
            simp only at hwf
            rw [denote_imp hn hwf.1 hwf.2] at hdi
            injection hdi with h1 h2
            have hjj : j' = j := denote_inj hc _ _ _ (Nat.lt_succ_self _) (by omega) hj h1
            have hk' : k' < len := by omega
            have e : Form.imp (denote look j) q = denote look i := by
              rw [denote_imp hn hwf.1 hwf.2, hjj, h2]
            rw [e, fcost_eq hc hi] at ihpq hg
            rw [fcost_eq hc hj] at ihp hp
            rw [← h2, fcost_eq hc hk']
            have := hc.imp i hi
            unfold ImpNodeOK at this
            rw [hn] at this
            simp only at this
            rw [hjj] at this
            have := this hp hg
            omega
      · omega
    · omega

/-! ## Assembling a certificate from checks -/

/-- Everything required of one node. -/
def NodeOK (look : ℕ → Option Node) (len : ℕ) (size cost : ℕ → ℕ) (cap : ℕ) (i : ℕ) : Prop :=
  NodeWF look i ∧ SizeOK look size i ∧ cost i ≤ cap ∧ ImpNodeOK look cost cap i ∧
    (i + 1 < len → KeyLt (nodeKey look size i) (nodeKey look size (i + 1)))

instance {look : ℕ → Option Node} {len : ℕ} {size cost : ℕ → ℕ} {cap i : ℕ} :
    Decidable (NodeOK look len size cost cap i) := by
  unfold NodeOK; infer_instance

/-- The axiom instance of schema `k` with menu entries `ia, ib, ic` is node `instX k ia ib ic`,
with cost at most 1. -/
def InstOK (look : ℕ → Option Node) (len : ℕ) (cost : ℕ → ℕ) (menu : List ℕ)
    (instX : ℕ → ℕ → ℕ → ℕ → ℕ) (k : Fin 3) (ia ib ic : ℕ) : Prop :=
  instX k ia ib ic < len ∧
    Shape look k (menu.getD ia 0) (menu.getD ib 0) (menu.getD ic 0) (instX k ia ib ic) ∧
    cost (instX k ia ib ic) ≤ 1

instance {look : ℕ → Option Node} {len : ℕ} {cost : ℕ → ℕ} {menu : List ℕ}
    {instX : ℕ → ℕ → ℕ → ℕ → ℕ} {k : Fin 3} {ia ib ic : ℕ} :
    Decidable (InstOK look len cost menu instX k ia ib ic) := by
  unfold InstOK; infer_instance

/-- **A certificate from its checks.** -/
theorem DagCert.of_checks {instX : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hnone : ∀ i, len ≤ i → look i = none)
    (hall : ∀ i < len, NodeOK look len size cost cap i)
    (hinst : ∀ (k : Fin 3), ∀ ia < menu.length, ∀ ib < menu.length, ∀ ic < menu.length,
      InstOK look len cost menu instX k ia ib ic) :
    DagCert look len size cost cap menu where
  none_ge := hnone
  wf i hi := (hall i hi).1
  size_ok i hi := (hall i hi).2.1
  sorted i hi := (hall i (by omega)).2.2.2.2 hi
  le_cap i hi := (hall i hi).2.2.1
  imp i hi := (hall i hi).2.2.2.1
  inst k a ha b hb c hc := by
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hx, hs, hcost⟩ := hinst k ia hia ib hib ic hic
    refine ⟨instX k ia ib ic, hx, ?_, hcost⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia,
      List.getElem?_eq_getElem hib, List.getElem?_eq_getElem hic] using hs

/-! ## Packing a graph into numbers -/

/-- Entry `idx` of a table packed `bits` bits per entry, 500 entries per number and 32 numbers
per group. Keeping each number small keeps the kernel's intermediate results small, and the two
levels keep list lookups short. -/
def slot (Ns : List (List ℕ)) (bits idx : ℕ) : ℕ :=
  (Ns.getD (idx / 16000) []).getD (idx / 500 % 32) 0 / 2 ^ (bits * (idx % 500)) % 2 ^ bits

/-- A node packed into 64 bits: kind (2 bits), first child (20), second child (20), size (12),
cost (8). -/
def unpackNode (w : ℕ) : Node :=
  match w % 4 with
  | 0 => .var (w / 4 % 2 ^ 20)
  | 1 => .neg (w / 4 % 2 ^ 20)
  | _ => .imp (w / 4 % 2 ^ 20) (w / 2 ^ 22 % 2 ^ 20)

def packedLook (Ns : List (List ℕ)) (len : ℕ) (i : ℕ) : Option Node :=
  if i < len then some (unpackNode (slot Ns 64 i)) else none

def packedSize (Ns : List (List ℕ)) (i : ℕ) : ℕ := slot Ns 64 i / 2 ^ 42 % 2 ^ 12

def packedCost (Ns : List (List ℕ)) (cap : ℕ) (i : ℕ) : ℕ := min (slot Ns 64 i / 2 ^ 54 % 256) cap

theorem packedLook_none (Ns : List (List ℕ)) (len : ℕ) :
    ∀ i, len ≤ i → packedLook Ns len i = none := by
  intro i hi; simp [packedLook, show ¬ i < len by omega]

end Ant
