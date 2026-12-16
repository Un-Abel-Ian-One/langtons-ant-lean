import Lpl.SparseTree

/-!
# Condensed detachment: most general theorems

The shortest-proof certificates of `Lpl/ProofSearch.lean` and `LplCerts/` are relative to a
**menu**: they bound proof trees whose axiom instances substitute menu formulas only. Here the
menu goes away. `PTree f n`: a proof tree of `f` of size `n` (one node per axiom instance and per
step of modus ponens) in which **any** formulas may be substituted into the axioms.

The tool is Meredith's **condensed detachment**. A proof tree has a *shape*: which schema at each
leaf, and how the leaves are combined. Among the formulas proved by trees of one shape there is a
most general one, of which all others are instances, and it is computed by unification: modus
ponens with major premise `a` (proving `p → q`) and minor premise `b` (proving `p`) unifies `a`
with `b → X`, after renaming `b` apart, and proves `X` under the unifier. Here:

* `unifyF`: syntactic unification (Martelli–Montanari, with occurs check), run with fuel; it
  answers `ok σ`, `fail` or `stuck` (out of fuel). **`unifyF_complete`**: if any substitution
  unifies the equations, the answer is not `fail`, and if it is `ok σ`, every unifier factors
  through `σ`. That is all a lower bound needs; `stuck` proves nothing, and certificates check
  that it does not occur.
* `instMatch`: one-sided matching, **`isInst_iff`**: `isInst f c` holds exactly when `f` is a
  substitution instance of `c`.
* `dstep a b`: condensed detachment. **`dstep_lift`**: if instances of `a` and `b` are `p → q`
  and `p`, then `dstep a b` is not `fail`, and if it is `ok r`, then `q` is an instance of `r`.

Standard axioms only.
-/

namespace Ant

/-! ## Proof trees over all axiom instances -/

/-- A proof tree of `f` of size `n`, with any formulas substituted into the axioms. -/
inductive PTree : Form → ℕ → Prop
  | ax (k : Fin 3) (a b c : Form) : PTree ((schema k).subst (sub3 a b c)) 1
  | mp {p q : Form} {m n : ℕ} : PTree p m → PTree (.imp p q) n → PTree q (m + n + 1)

/-- Every proof tree has at least one node. -/
theorem PTree.pos {f : Form} {n : ℕ} (h : PTree f n) : 1 ≤ n := by
  induction h with
  | ax => exact le_refl _
  | mp => omega

/-- Every proof tree has an odd number of nodes. -/
theorem PTree.odd {f : Form} {n : ℕ} (h : PTree f n) : n % 2 = 1 := by
  induction h with
  | ax => rfl
  | mp => omega

/-- Proof trees from a menu are proof trees. -/
theorem MenuTree.toPTree {menu : List Form} {f : Form} {n : ℕ} (h : MenuTree menu f n) :
    PTree f n := by
  induction h with
  | ax k a b c _ _ _ => exact .ax k a b c
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- What a proof tree proves is provable. -/
theorem PTree.provable {f : Form} {n : ℕ} (h : PTree f n) : Provable f := by
  induction h with
  | ax k a b c => exact .ax k a b c
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Every provable formula has a proof tree. -/
theorem Provable.ptree {f : Form} (h : Provable f) : ∃ n, PTree f n := by
  induction h with
  | ax k a b c => exact ⟨1, .ax k a b c⟩
  | mp _ _ ih1 ih2 =>
    obtain ⟨m, h1⟩ := ih1
    obtain ⟨n, h2⟩ := ih2
    exact ⟨m + n + 1, .mp h1 h2⟩

/-! ## Variables and substitution -/

/-- Does variable `x` occur in `f`? -/
def Form.occurs (x : ℕ) : Form → Bool
  | .var n => n == x
  | .neg f => f.occurs x
  | .and f g | .or f g | .imp f g => f.occurs x || g.occurs x

/-- One more than the largest variable of `f` (0 if none): every variable is below it. -/
def Form.varBound : Form → ℕ
  | .var n => n + 1
  | .neg f => f.varBound
  | .and f g | .or f g | .imp f g => max f.varBound g.varBound

/-- The number of symbols of `f`. -/
def Form.csize : Form → ℕ
  | .var _ => 1
  | .neg f => f.csize + 1
  | .and f g | .or f g | .imp f g => f.csize + g.csize + 1

theorem Form.lt_varBound {x : ℕ} : ∀ {f : Form}, f.occurs x = true → x < f.varBound
  | .var n, h => by simp only [Form.occurs, beq_iff_eq] at h; simp [Form.varBound, h]
  | .neg f, h => Form.lt_varBound (f := f) h
  | .and f g, h | .or f g, h | .imp f g, h => by
    simp only [Form.occurs, Bool.or_eq_true] at h
    simp only [Form.varBound]
    rcases h with h | h
    · exact lt_max_of_lt_left (Form.lt_varBound h)
    · exact lt_max_of_lt_right (Form.lt_varBound h)

/-- Substitutions that agree on the variables of `f` agree on `f`. -/
theorem Form.subst_congr {σ τ : ℕ → Form} :
    ∀ {f : Form}, (∀ n, f.occurs n = true → σ n = τ n) → f.subst σ = f.subst τ
  | .var n, h => h n (by simp [Form.occurs])
  | .neg f, h => by
    simp only [Form.subst]
    rw [Form.subst_congr (f := f) fun n hn => h n (by simpa [Form.occurs] using hn)]
  | .and f g, h | .or f g, h | .imp f g, h => by
    simp only [Form.subst]
    rw [Form.subst_congr (f := f) fun n hn => h n (by simp [Form.occurs, hn]),
      Form.subst_congr (f := g) fun n hn => h n (by simp [Form.occurs, hn])]

theorem Form.subst_subst (σ τ : ℕ → Form) :
    ∀ f : Form, (f.subst σ).subst τ = f.subst (fun n => (σ n).subst τ)
  | .var _ => rfl
  | .neg f => by simp only [Form.subst, Form.subst_subst σ τ f]
  | .and f g | .or f g | .imp f g => by
    simp only [Form.subst, Form.subst_subst σ τ f, Form.subst_subst σ τ g]

theorem Form.subst_var : ∀ f : Form, f.subst Form.var = f
  | .var _ => rfl
  | .neg f => by simp only [Form.subst, Form.subst_var f]
  | .and f g | .or f g | .imp f g => by simp only [Form.subst, Form.subst_var f, Form.subst_var g]

/-- A variable occurring in `t` is no bigger after substitution than `t`. -/
theorem Form.csize_le_of_occurs (τ : ℕ → Form) {x : ℕ} :
    ∀ {t : Form}, t.occurs x = true → (τ x).csize ≤ (t.subst τ).csize
  | .var n, h => by
    simp only [Form.occurs, beq_iff_eq] at h; subst h; exact le_refl _
  | .neg f, h => by
    simp only [Form.subst, Form.csize]; exact Nat.le_succ_of_le (Form.csize_le_of_occurs τ h)
  | .and f g, h | .or f g, h | .imp f g, h => by
    simp only [Form.occurs, Bool.or_eq_true] at h
    simp only [Form.subst, Form.csize]
    rcases h with h | h
    · have := Form.csize_le_of_occurs τ h; omega
    · have := Form.csize_le_of_occurs τ h; omega

/-- The occurs check: a variable occurring in `t`, other than `t` itself, can never equal `t`
under a substitution. -/
theorem Form.occurs_ne (τ : ℕ → Form) {x : ℕ} {t : Form} (h : t.occurs x = true)
    (hne : t ≠ .var x) : τ x ≠ t.subst τ := by
  intro heq
  have hlt : (τ x).csize < (t.subst τ).csize := by
    cases t with
    | var n => simp only [Form.occurs, beq_iff_eq] at h; exact absurd (by rw [h]) hne
    | neg f =>
      simp only [Form.occurs] at h
      simp only [Form.subst, Form.csize]; have := Form.csize_le_of_occurs τ h; omega
    | and f g | or f g | imp f g =>
      simp only [Form.occurs, Bool.or_eq_true] at h
      simp only [Form.subst, Form.csize]
      rcases h with h | h
      · have := Form.csize_le_of_occurs τ h; omega
      · have := Form.csize_le_of_occurs τ h; omega
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Substitute `t` for the variable `x` only. -/
def single (x : ℕ) (t : Form) : ℕ → Form := fun n => if n = x then t else .var n

/-- If `τ` already sends `x` to (the image of) `t`, substituting `t` for `x` first changes
nothing. -/
theorem subst_single {τ : ℕ → Form} {x : ℕ} {t : Form} (h : τ x = t.subst τ) (s : Form) :
    (s.subst (single x t)).subst τ = s.subst τ := by
  rw [Form.subst_subst]
  congr 1
  funext n
  by_cases hn : n = x
  · subst hn; simp [single, h]
  · simp [single, hn, Form.subst]

/-! ## Unification -/

/-- The substitution of a list of bindings (the first binding of a variable counts). -/
def bindSubst (σ : List (ℕ × Form)) : ℕ → Form := fun y => (σ.lookup y).getD (.var y)

/-- The result of unification: a unifier, no unifier, or out of fuel. -/
inductive URes
  | ok (σ : List (ℕ × Form))
  | fail
  | stuck
  deriving DecidableEq

/-- Eliminate `x ↦ t` in the remaining equations and the bindings so far. -/
def elimStep (x : ℕ) (t : Form) (E : List (Form × Form)) (acc : List (ℕ × Form)) :
    List (Form × Form) × List (ℕ × Form) :=
  (E.map fun e => (e.1.subst (single x t), e.2.subst (single x t)),
    (x, t) :: acc.map fun p => (p.1, p.2.subst (single x t)))

/-- Syntactic unification of the equations `E`, with bindings `acc` so far, and `fuel` steps. -/
def unifyF : ℕ → List (Form × Form) → List (ℕ × Form) → URes
  | 0, _, _ => .stuck
  | _ + 1, [], acc => .ok acc
  | n + 1, (s, t) :: E, acc =>
    if s = t then unifyF n E acc else
    match s, t with
    | .var x, t =>
      if t.occurs x then .fail else
        let r := elimStep x t E acc
        unifyF n r.1 r.2
    | s, .var x =>
      if s.occurs x then .fail else
        let r := elimStep x s E acc
        unifyF n r.1 r.2
    | .neg s, .neg t => unifyF n ((s, t) :: E) acc
    | .and s₁ s₂, .and t₁ t₂ => unifyF n ((s₁, t₁) :: (s₂, t₂) :: E) acc
    | .or s₁ s₂, .or t₁ t₂ => unifyF n ((s₁, t₁) :: (s₂, t₂) :: E) acc
    | .imp s₁ s₂, .imp t₁ t₂ => unifyF n ((s₁, t₁) :: (s₂, t₂) :: E) acc
    | _, _ => .fail

/-- `τ` solves the equations `E` and respects the bindings `acc`. -/
def Solves (τ : ℕ → Form) (E : List (Form × Form)) (acc : List (ℕ × Form)) : Prop :=
  (∀ e ∈ E, e.1.subst τ = e.2.subst τ) ∧ ∀ p ∈ acc, τ p.1 = p.2.subst τ

theorem Solves.elim {τ : ℕ → Form} {x : ℕ} {t : Form} {E : List (Form × Form)}
    {acc : List (ℕ × Form)} (hx : τ x = t.subst τ) (h : Solves τ E acc) :
    Solves τ (elimStep x t E acc).1 (elimStep x t E acc).2 := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [elimStep, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    simp only [subst_single hx]
    exact h.1 e' he'
  · intro p hp
    simp only [elimStep, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · exact hx
    · simp only [subst_single hx]; exact h.2 p' hp'

theorem lookup_mem {y : ℕ} {u : Form} : ∀ {l : List (ℕ × Form)}, l.lookup y = some u → (y, u) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    by_cases hy : y = a
    · subst hy; simp [List.lookup] at h; simp [h]
    · have : (y == a) = false := by simpa using hy
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- The bindings, as a substitution, are respected by every `τ` that respects them. -/
theorem bindSubst_factor {τ : ℕ → Form} {acc : List (ℕ × Form)}
    (h : ∀ p ∈ acc, τ p.1 = p.2.subst τ) (y : ℕ) : τ y = (bindSubst acc y).subst τ := by
  unfold bindSubst
  cases hl : acc.lookup y with
  | none => rfl
  | some u =>
    simp only [Option.getD_some]
    exact h (y, u) (lookup_mem hl)

/-- **Completeness of unification.** If `τ` solves the equations and respects the bindings,
unification does not fail, and a unifier it returns is more general than `τ`. -/
theorem unifyF_complete (τ : ℕ → Form) : ∀ (fuel : ℕ) (E : List (Form × Form))
    (acc : List (ℕ × Form)), Solves τ E acc →
    unifyF fuel E acc ≠ .fail ∧
      ∀ σ, unifyF fuel E acc = .ok σ → ∀ y, τ y = (bindSubst σ y).subst τ
  | 0, _, _, _ => by simp [unifyF]
  | _ + 1, [], acc, h => by
    refine ⟨by simp [unifyF], ?_⟩
    intro σ hσ
    simp only [unifyF, URes.ok.injEq] at hσ
    subst hσ
    exact bindSubst_factor h.2
  | n + 1, (s, t) :: E, acc, h => by
    have hst : s.subst τ = t.subst τ := h.1 (s, t) (List.mem_cons_self ..)
    have hE : Solves τ E acc := ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), h.2⟩
    by_cases heq : s = t
    · simp only [unifyF, heq, ite_true]
      exact unifyF_complete τ n E acc hE
    simp only [unifyF, heq, ite_false]
    -- variable on the left
    have var_left : ∀ (x : ℕ) (u : Form), u.subst τ = τ x → Form.var x ≠ u →
        (if u.occurs x then URes.fail else
          unifyF n (elimStep x u E acc).1 (elimStep x u E acc).2) ≠ .fail ∧
        ∀ σ, (if u.occurs x then URes.fail else
          unifyF n (elimStep x u E acc).1 (elimStep x u E acc).2) = .ok σ →
          ∀ y, τ y = (bindSubst σ y).subst τ := by
      intro x u hu hne
      have hoc : u.occurs x = false := by
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        exact Form.occurs_ne τ hc (Ne.symm hne) hu.symm
      simp only [hoc, Bool.false_eq_true, ite_false]
      exact unifyF_complete τ n _ _ (hE.elim hu.symm)
    match s, t, hst, heq with
    | .var x, u, hst, heq => exact var_left x u hst.symm heq
    | .neg s', .var x, hst, heq => exact var_left x _ hst (Ne.symm heq)
    | .and s₁ s₂, .var x, hst, heq => exact var_left x _ hst (Ne.symm heq)
    | .or s₁ s₂, .var x, hst, heq => exact var_left x _ hst (Ne.symm heq)
    | .imp s₁ s₂, .var x, hst, heq => exact var_left x _ hst (Ne.symm heq)
    | .neg s', .neg t', hst, _ =>
      simp only [Form.subst, Form.neg.injEq] at hst
      exact unifyF_complete τ n _ acc
        ⟨fun e he => by
          rcases List.mem_cons.1 he with rfl | he
          · exact hst
          · exact hE.1 e he, hE.2⟩
    | .and s₁ s₂, .and t₁ t₂, hst, _ | .or s₁ s₂, .or t₁ t₂, hst, _
    | .imp s₁ s₂, .imp t₁ t₂, hst, _ =>
      simp only [Form.subst, Form.and.injEq, Form.or.injEq, Form.imp.injEq] at hst
      exact unifyF_complete τ n _ acc
        ⟨fun e he => by
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | he
          · exact hst.1
          · exact hst.2
          · exact hE.1 e he, hE.2⟩
    | .neg _, .and _ _, hst, _ | .neg _, .or _ _, hst, _ | .neg _, .imp _ _, hst, _
    | .and _ _, .neg _, hst, _ | .and _ _, .or _ _, hst, _ | .and _ _, .imp _ _, hst, _
    | .or _ _, .neg _, hst, _ | .or _ _, .and _ _, hst, _ | .or _ _, .imp _ _, hst, _
    | .imp _ _, .neg _, hst, _ | .imp _ _, .and _ _, hst, _ | .imp _ _, .or _ _, hst, _ =>
      simp [Form.subst] at hst

/-! ## Matching -/

/-- One-sided matching: extend the bindings `m` so that the pattern `c` becomes `f`. -/
def instMatch : Form → Form → List (ℕ × Form) → Option (List (ℕ × Form))
  | .var x, f, m =>
    match m.lookup x with
    | some g => if g = f then some m else none
    | none => some ((x, f) :: m)
  | .neg c, .neg f, m => instMatch c f m
  | .and c₁ c₂, .and f₁ f₂, m | .or c₁ c₂, .or f₁ f₂, m | .imp c₁ c₂, .imp f₁ f₂, m =>
    (instMatch c₁ f₁ m).bind fun m' => instMatch c₂ f₂ m'
  | _, _, _ => none

/-- Is `f` an instance of `c`? -/
def isInst (f c : Form) : Bool := (instMatch c f []).isSome

/-- `m'` extends `m`. -/
def Extends (m m' : List (ℕ × Form)) : Prop := ∀ x g, m.lookup x = some g → m'.lookup x = some g

theorem Extends.refl (m : List (ℕ × Form)) : Extends m m := fun _ _ h => h

theorem Extends.trans {m₁ m₂ m₃ : List (ℕ × Form)} (h₁ : Extends m₁ m₂) (h₂ : Extends m₂ m₃) :
    Extends m₁ m₃ := fun x g h => h₂ x g (h₁ x g h)

/-- **Matching is sound**: the bindings found, and any extension of them, turn `c` into `f`. -/
theorem instMatch_sound (c : Form) : ∀ (f : Form) (m m' : List (ℕ × Form)),
    instMatch c f m = some m' →
      Extends m m' ∧ ∀ m'', Extends m' m'' → c.subst (bindSubst m'') = f := by
  induction c with
  | var x =>
    intro f m m' h
    simp only [instMatch] at h
    cases hl : m.lookup x with
    | some g =>
      rw [hl] at h
      simp only at h
      split_ifs at h with hg
      cases h
      refine ⟨Extends.refl _, fun m'' he => ?_⟩
      simp [Form.subst, bindSubst, he x g hl, hg]
    | none =>
      rw [hl] at h
      cases h
      refine ⟨fun y g hy => ?_, fun m'' he => ?_⟩
      · have : (y == x) = false := by
          simp only [beq_eq_false_iff_ne]; rintro rfl; rw [hl] at hy; cases hy
        simp [List.lookup, this, hy]
      · simp [Form.subst, bindSubst, he x f (by simp [List.lookup])]
  | neg c ih =>
    intro f m m' h
    cases f <;> simp only [instMatch, reduceCtorEq] at h
    obtain ⟨he, hs⟩ := ih _ m m' h
    exact ⟨he, fun m'' h'' => by rw [Form.subst, hs m'' h'']⟩
  | and c₁ c₂ ih₁ ih₂ | or c₁ c₂ ih₁ ih₂ | imp c₁ c₂ ih₁ ih₂ =>
    intro f m m' h
    cases f <;> simp only [instMatch, reduceCtorEq, Option.bind_eq_some_iff] at h
    obtain ⟨m₁, h₁, h₂⟩ := h
    obtain ⟨he₁, hs₁⟩ := ih₁ _ m m₁ h₁
    obtain ⟨he₂, hs₂⟩ := ih₂ _ m₁ m' h₂
    refine ⟨he₁.trans he₂, fun m'' h'' => ?_⟩
    simp only [Form.subst, hs₁ m'' (he₂.trans h''), hs₂ m'' h'']

/-- **Matching is complete**: if some substitution consistent with the bindings turns `c` into
`f`, matching succeeds, with bindings still consistent with it. -/
theorem instMatch_complete (ρ : ℕ → Form) (c : Form) : ∀ (m : List (ℕ × Form)),
    (∀ x g, m.lookup x = some g → ρ x = g) →
      ∃ m', instMatch c (c.subst ρ) m = some m' ∧ ∀ x g, m'.lookup x = some g → ρ x = g := by
  induction c with
  | var x =>
    intro m hm
    simp only [instMatch, Form.subst]
    cases hl : m.lookup x with
    | some g => exact ⟨m, by simp [hm x g hl], hm⟩
    | none =>
      refine ⟨(x, ρ x) :: m, rfl, fun y g hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simpa [List.lookup] using hy
      · have : (y == x) = false := by simpa using hyx
        simp only [List.lookup, this] at hy; exact hm y g hy
  | neg c ih =>
    intro m hm
    simp only [Form.subst, instMatch]
    exact ih m hm
  | and c₁ c₂ ih₁ ih₂ | or c₁ c₂ ih₁ ih₂ | imp c₁ c₂ ih₁ ih₂ =>
    intro m hm
    obtain ⟨m₁, h₁, hm₁⟩ := ih₁ m hm
    obtain ⟨m₂, h₂, hm₂⟩ := ih₂ m₁ hm₁
    exact ⟨m₂, by simp only [Form.subst, instMatch, h₁, Option.bind_some, h₂], hm₂⟩

/-- **`isInst f c` decides whether `f` is an instance of `c`.** -/
theorem isInst_iff (f c : Form) : isInst f c = true ↔ ∃ ρ, c.subst ρ = f := by
  constructor
  · intro h
    unfold isInst at h
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 h
    exact ⟨_, (instMatch_sound c f [] m' hm').2 m' (Extends.refl _)⟩
  · rintro ⟨ρ, rfl⟩
    obtain ⟨m', h, _⟩ := instMatch_complete ρ c [] (by simp [List.lookup])
    simp [isInst, h]

/-! ## Condensed detachment -/

/-- Rename the variables of `f` up by `k`. -/
def shiftF (k : ℕ) (f : Form) : Form := f.subst fun n => .var (n + k)

theorem occurs_shiftF {k n : ℕ} :
    ∀ {f : Form}, f.occurs n = true → (shiftF k f).occurs (n + k) = true
  | .var m, h => by
    simp only [Form.occurs, beq_iff_eq] at h; subst h; simp [shiftF, Form.subst, Form.occurs]
  | .neg f, h => by
    simp only [Form.occurs] at h
    have := occurs_shiftF (k := k) h
    simpa [shiftF, Form.subst, Form.occurs] using this
  | .and f g, h | .or f g, h | .imp f g, h => by
    simp only [Form.occurs, Bool.or_eq_true] at h
    rcases h with h | h
    · have := occurs_shiftF (k := k) h
      simp only [shiftF] at this
      simp [shiftF, Form.subst, Form.occurs, this]
    · have := occurs_shiftF (k := k) h
      simp only [shiftF] at this
      simp [shiftF, Form.subst, Form.occurs, this]

/-- The result of a detachment: a most general conclusion, none possible, or out of fuel. -/
inductive DRes
  | ok (r : Form)
  | fail
  | stuck

/-- **Condensed detachment** `D(a, b)`: major premise `a`, minor premise `b`. Rename `b` apart from
`a`, unify `a` with `b → X` for a fresh variable `X`, and conclude `X` under the unifier. -/
def dstep (fuel : ℕ) (a b : Form) : DRes :=
  let k := a.varBound
  let b' := shiftF k b
  let x := max k b'.varBound
  match unifyF fuel [(a, .imp b' (.var x))] [] with
  | .ok σ => .ok (bindSubst σ x)
  | .fail => .fail
  | .stuck => .stuck

/-- **The lifting lemma.** If instances of `a` and `b` are `p → q` and `p` (so modus ponens
applies to them), then the detachment `D(a, b)` does not fail, and `q` is an instance of its
result. -/
theorem dstep_lift (fuel : ℕ) {a b p q : Form} {τ₁ τ₂ : ℕ → Form} (h₁ : a.subst τ₁ = .imp p q)
    (h₂ : b.subst τ₂ = p) :
    dstep fuel a b ≠ .fail ∧ ∀ r, dstep fuel a b = .ok r → ∃ ρ, r.subst ρ = q := by
  set k := a.varBound with hk
  set b' := shiftF k b with hb'
  set x := max k b'.varBound with hx
  let τ : ℕ → Form := fun y => if y < k then τ₁ y else if y = x then q else τ₂ (y - k)
  have ha : a.subst τ = a.subst τ₁ :=
    Form.subst_congr fun n hn => by
      have : n < k := by rw [hk]; exact Form.lt_varBound hn
      simp [τ, this]
  have hb : b'.subst τ = p := by
    rw [← h₂, hb', shiftF, Form.subst_subst]
    apply Form.subst_congr
    intro n hn
    have h1 : n + k < b'.varBound := Form.lt_varBound (occurs_shiftF hn)
    have h2 : n + k ≠ x := by omega
    simp [τ, Form.subst, h2]
  have hxq : τ x = q := by
    have : ¬ x < k := by omega
    simp [τ, this]
  have hsol : Solves τ [(a, .imp b' (.var x))] [] := by
    refine ⟨fun e he => ?_, fun p hp => by simp at hp⟩
    simp only [List.mem_singleton] at he
    subst he
    simp only [Form.subst, ha, h₁, hb, hxq]
  obtain ⟨hnf, hok⟩ := unifyF_complete τ fuel _ _ hsol
  refine ⟨fun h => hnf ?_, fun r hr => ⟨τ, ?_⟩⟩
  · simp only [dstep, ← hk, ← hb', ← hx] at h
    split at h <;> simp_all
  · simp only [dstep, ← hk, ← hb', ← hx] at hr
    split at hr
    · rename_i σ hσ
      cases hr
      rw [← hok σ hσ x, hxq]
    · cases hr
    · cases hr

/-! ## Closure certificates -/

/-- Decode a formula from its preorder tokens, 6 bits each, lowest first: 0 is `¬`, 1 `→`,
2 `∧`, 3 `∨`, and `4 + n` the variable `n`. Returns the formula and the rest of the code. -/
def decodeF : ℕ → ℕ → Option (Form × ℕ)
  | 0, _ => none
  | fuel + 1, c =>
    let t := c % 64
    let c := c / 64
    if t = 0 then (decodeF fuel c).map fun r => (.neg r.1, r.2)
    else if 4 ≤ t then some (.var (t - 4), c)
    else match decodeF fuel c with
      | none => none
      | some (f, c) => match decodeF fuel c with
        | none => none
        | some (g, c) => some (if t = 1 then .imp f g else if t = 2 then .and f g else .or f g, c)

/-- The formula coded by `c`. Every number codes some formula, so no proof about the coding is
needed: a certificate's formulas are whatever its numbers decode to. -/
def fm (c : ℕ) : Form := ((decodeF 256 c).map Prod.fst).getD (.var 0)

/-- A closure certificate: kept formulas `K 0, K 1, …`, sorted by size, level `l` (the
formulas of proof size `2l + 1`) running from `st l` to `st (l + 1)`; a hint for every pair; and
the fuel for unification. -/
structure CDCert where
  K : ℕ → Form
  st : ℕ → ℕ
  hint : ℕ → ℕ → ℕ
  fuel : ℕ

/-- The check of one pair: major `ga` of level `i`, minor `gb` of level `j`. Either no
detachment is possible, or its result is an instance of the hinted formula `h`, of level at most
`i + j + 1`. -/
def CDCert.pairOKF (C : CDCert) (lvl : ℕ) (a b : Form) (h : ℕ) : Bool :=
  match dstep C.fuel a b with
  | .fail => true
  | .stuck => false
  | .ok r => decide (h < C.st (lvl + 1)) && isInst r (C.K h)

/-- The check of one pair, by indices. -/
def CDCert.pairOK (C : CDCert) (lvl ga gb h : ℕ) : Bool := C.pairOKF lvl (C.K ga) (C.K gb) h

/-- `f` is an instance of a kept formula of level at most `l`. -/
def CDCert.Covers (C : CDCert) (l : ℕ) (f : Form) : Prop :=
  ∃ g < C.st (l + 1), ∃ ρ, (C.K g).subst ρ = f

/-- The conditions of a closure certificate up to level `top`. -/
structure CDCert.Valid (C : CDCert) (top : ℕ) : Prop where
  st_zero : C.st 0 = 0
  st_mono : ∀ l, l ≤ top → C.st l ≤ C.st (l + 1)
  axioms : ∀ k : Fin 3, ∃ g < C.st 1, isInst (schema k) (C.K g) = true
  pairs : ∀ i j, i + j + 1 ≤ top → ∀ ga, C.st i ≤ ga → ga < C.st (i + 1) →
    ∀ gb, C.st j ≤ gb → gb < C.st (j + 1) → ∃ h, C.pairOK (i + j + 1) ga gb h = true

theorem CDCert.Valid.st_le {C : CDCert} {top : ℕ} (hC : C.Valid top) :
    ∀ {l l'}, l ≤ l' → l' ≤ top + 1 → C.st l ≤ C.st l' := by
  intro l l' h h'
  induction l' with
  | zero => simp_all
  | succ l' ih =>
    rcases Nat.lt_or_ge l (l' + 1) with hl | hl
    · exact (ih (by omega) (by omega)).trans (hC.st_mono l' (by omega))
    · rw [show l = l' + 1 by omega]

/-- A kept formula below the start of level `l + 1` lies in some level `i ≤ l`. -/
theorem CDCert.Valid.level {C : CDCert} {top : ℕ} (hC : C.Valid top) {g l : ℕ} (hl : l ≤ top)
    (hg : g < C.st (l + 1)) : ∃ i ≤ l, C.st i ≤ g ∧ g < C.st (i + 1) := by
  induction l with
  | zero => exact ⟨0, le_refl _, by rw [hC.st_zero]; omega, hg⟩
  | succ l ih =>
    by_cases h : g < C.st (l + 1)
    · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) h
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨l + 1, le_refl _, by omega, hg⟩

/-- **Closure.** Every formula with a proof tree of size `n ≤ 2 top + 1` is an instance of a
kept formula of level at most `(n - 1) / 2`, that is, of proof size at most `n`. -/
theorem CDCert.Valid.covers {C : CDCert} {top : ℕ} (hC : C.Valid top) :
    ∀ {f : Form} {n : ℕ}, PTree f n → n ≤ 2 * top + 1 → C.Covers ((n - 1) / 2) f := by
  intro f n hf
  induction hf with
  | ax k a b c =>
    intro _
    obtain ⟨g, hg, hi⟩ := hC.axioms k
    obtain ⟨ρ, hρ⟩ := (isInst_iff _ _).1 hi
    refine ⟨g, by simpa using hg, fun n => (ρ n).subst (sub3 a b c), ?_⟩
    rw [← Form.subst_subst, hρ]
  | @mp p q m n hp hpq ihp ihpq =>
    intro hn
    obtain ⟨gb, hgb, ρb, hρb⟩ := ihp (by omega)
    obtain ⟨ga, hga, ρa, hρa⟩ := ihpq (by omega)
    have hm1 := hp.pos
    have hn1 := hpq.pos
    obtain ⟨j, hj, hj1, hj2⟩ := hC.level (l := (m - 1) / 2) (by omega) hgb
    obtain ⟨i, hi, hi1, hi2⟩ := hC.level (l := (n - 1) / 2) (by omega) hga
    obtain ⟨h, hh⟩ := hC.pairs i j (by omega) ga hi1 hi2 gb hj1 hj2
    obtain ⟨hnf, hok⟩ := dstep_lift C.fuel hρa hρb
    unfold CDCert.pairOK CDCert.pairOKF at hh
    cases hd : dstep C.fuel (C.K ga) (C.K gb) with
    | fail => exact absurd hd hnf
    | stuck => rw [hd] at hh; cases hh
    | ok r =>
      rw [hd] at hh
      obtain ⟨ρ, hρ⟩ := hok r hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨σ, hσ⟩ := (isInst_iff _ _).1 hh.2
      refine ⟨h, lt_of_lt_of_le hh.1 (hC.st_le (by omega) (by omega)), fun x => (σ x).subst ρ, ?_⟩
      rw [← Form.subst_subst, hσ, hρ]

/-- **Lower bound.** If `f` is an instance of no kept formula of level at most `l`, every proof
tree of `f` has size greater than `2 l + 1`, whatever formulas its axiom instances use. -/
theorem CDCert.Valid.lower_bound {C : CDCert} {top l : ℕ} (hC : C.Valid top) (hl : l ≤ top)
    {f : Form} (hf : ∀ g < C.st (l + 1), isInst f (C.K g) = false) {n : ℕ} (h : PTree f n) :
    2 * l + 3 ≤ n := by
  by_contra hlt
  have hodd := h.odd
  obtain ⟨g, hg, ρ, hρ⟩ := hC.covers h (by omega)
  have hg' : g < C.st (l + 1) := lt_of_lt_of_le hg (hC.st_le (by omega) (by omega))
  have := hf g hg'
  rw [show isInst f (C.K g) = true from (isInst_iff _ _).2 ⟨ρ, hρ⟩] at this
  cases this

/-! ## Checking a certificate -/

/-- All pairs of a block: majors of level `i`, minors of level `j`. -/
def CDCert.BlockOK (C : CDCert) (i j : ℕ) : Prop :=
  ∀ ga, C.st i ≤ ga → ga < C.st (i + 1) → ∀ gb, C.st j ≤ gb → gb < C.st (j + 1) →
    ∃ h, C.pairOK (i + j + 1) ga gb h = true

/-- The pairs of major `a` with the `c` minors from `gb` on; their hints from position `p` on. -/
def CDCert.rowOK (C : CDCert) (H : ℕ → ℕ) (lvl : ℕ) (a : Form) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | gb, c + 1, p => C.pairOKF lvl a (C.K gb) (H p) && C.rowOK H lvl a (gb + 1) c (p + 1)

theorem CDCert.rowOK_spec (C : CDCert) (H : ℕ → ℕ) (lvl : ℕ) (a : Form) :
    ∀ c gb p, C.rowOK H lvl a gb c p = true →
      ∀ g, gb ≤ g → g < gb + c → ∃ h, C.pairOKF lvl a (C.K g) h = true := by
  intro c
  induction c with
  | zero => intro _ _ _ g h1 h2; omega
  | succ c ih =>
    intro gb p h g h1 h2
    simp only [CDCert.rowOK, Bool.and_eq_true] at h
    by_cases hg : g = gb
    · subst hg; exact ⟨_, h.1⟩
    · exact ih (gb + 1) (p + 1) h.2 g (by omega) (by omega)

/-- A rectangle of pairs: the majors `ga, …, ga + c - 1` (of level `i`) against the minors
`gb, …, gb + d - 1` (of level `j`), with their hints from position `p` on, row by row. -/
def CDCert.jobOK (C : CDCert) (H : ℕ → ℕ) (i j gb d : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | ga, c + 1, p =>
    C.rowOK H (i + j + 1) (C.K ga) gb d p && C.jobOK H i j gb d (ga + 1) c (p + d)

theorem CDCert.jobOK_spec (C : CDCert) (H : ℕ → ℕ) (i j gb d : ℕ) :
    ∀ c ga p, C.jobOK H i j gb d ga c p = true → ∀ g, ga ≤ g → g < ga + c →
      ∀ g', gb ≤ g' → g' < gb + d → ∃ h, C.pairOK (i + j + 1) g g' h = true := by
  intro c
  induction c with
  | zero => intro _ _ _ g h1 h2; omega
  | succ c ih =>
    intro ga p h g h1 h2 g' h3 h4
    simp only [CDCert.jobOK, Bool.and_eq_true] at h
    by_cases hg : g = ga
    · subst hg
      exact C.rowOK_spec H _ _ _ _ _ h.1 g' h3 h4
    · exact ih (ga + 1) _ h.2 g (by omega) (by omega) g' h3 h4

/-- `f` is an instance of none of the kept formulas below `n`. -/
def CDCert.noneBelow (C : CDCert) (f : Form) (n : ℕ) : Bool :=
  (List.range n).all fun g => !isInst f (C.K g)

theorem CDCert.noneBelow_spec {C : CDCert} {f : Form} {n : ℕ} (h : C.noneBelow f n = true) :
    ∀ g < n, isInst f (C.K g) = false := by
  intro g hg
  simp only [CDCert.noneBelow, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  exact h g hg

/-- `f` is an instance of none of the kept formulas `lo, …, lo + n - 1`. -/
def CDCert.noneIn (C : CDCert) (f : Form) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun g => !isInst f (C.K g)

theorem CDCert.noneIn_spec {C : CDCert} {f : Form} {lo n : ℕ} (h : C.noneIn f lo n = true) :
    ∀ g, lo ≤ g → g < lo + n → isInst f (C.K g) = false := by
  intro g h1 h2
  simp only [CDCert.noneIn, List.all_eq_true, List.mem_range'_1, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  exact h g ⟨h1, h2⟩

/-! ## Proof terms, for upper bounds -/

/-- A proof tree written out: axiom instances and modus ponens (minor premise first). -/
inductive DTerm
  | ax (k : Fin 3) (a b c : Form)
  | mp (minor major : DTerm)

/-- What a proof term proves, if its steps fit together. -/
def DTerm.concl : DTerm → Option Form
  | .ax k a b c => some ((schema k).subst (sub3 a b c))
  | .mp t u =>
    match t.concl, u.concl with
    | some p, some (.imp p' q) => if p = p' then some q else none
    | _, _ => none

/-- The number of nodes of a proof term. -/
def DTerm.size : DTerm → ℕ
  | .ax .. => 1
  | .mp t u => t.size + u.size + 1

/-- A proof term that fits together is a proof tree of its size. -/
theorem DTerm.ptree : ∀ (t : DTerm) {f : Form}, t.concl = some f → PTree f t.size
  | .ax k a b c, f, h => by
    simp only [DTerm.concl, Option.some.injEq] at h; subst h; exact .ax k a b c
  | .mp t u, f, h => by
    simp only [DTerm.concl] at h
    split at h
    · rename_i p p' q ht hu
      split_ifs at h with hpp
      cases h; subst hpp
      exact .mp (DTerm.ptree t ht) (DTerm.ptree u hu)
    · cases h

end Ant
