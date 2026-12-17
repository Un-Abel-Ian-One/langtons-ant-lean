import Lpl.Auto
import Lpl.DerivEncoding

/-!
# A register language, compiled to layered automata

To build branching programs by hand would be hopeless; instead, a small language. A machine has
two registers (values below `V`) and a guard flag. A **command** reads a `k`-bit field at an
address computed from the registers, and applies an **action** to the field's value and the
registers: new registers, or failure. Loads, setting the guard, and checks under the guard
("this field equals that register", "this field is below a constant", …) are all such actions.
A program is a list of commands; it **succeeds** if none fails (`execAll`).

Compiled to an automaton (`RegProg.toAuto`), a state packs the registers, the guard and a scratch
value, and one more state means "failed": a command is `k` steps that read the field bit by bit
into the scratch value, and a step that applies the action. **`RegProg.accepts_toAuto`**: the
automaton accepts exactly when the program succeeds, provided fields fit (`2^k ≤ V`) and actions
keep registers below `V`. The width is `2 V³ + 1`: with `V = 2^w`, polynomial in the table size.
-/

namespace Ant

/-- Two registers and the guard. -/
structure Regs where
  r0 : ℕ
  r1 : ℕ
  g : Bool

/-- A command: read `k` bits at `addr r0 r1`, then act on the value. -/
structure Cmd where
  addr : ℕ → ℕ → ℕ
  k : ℕ
  act : ℕ → Regs → Option Regs

namespace RegProg

/-- One command. -/
def exec (x : ℕ → Bool) (c : Cmd) (R : Regs) : Option Regs := c.act (fld x (c.addr R.r0 R.r1) c.k) R

/-- **A program succeeds** if no command fails. -/
def execAll (x : ℕ → Bool) : List Cmd → Regs → Option Regs
  | [], R => some R
  | c :: cs, R => match exec x c R with
    | none => none
    | some R' => execAll x cs R'

/-- The registers are below `V`. -/
def Fits (V : ℕ) (R : Regs) : Prop := R.r0 < V ∧ R.r1 < V

variable (V : ℕ)

/-! ## States -/

/-- A live state: registers, guard and scratch value. -/
def enc (R : Regs) (sc : ℕ) : ℕ := V * (2 * (V * R.r0 + R.r1) + (if R.g then 1 else 0)) + sc

/-- The failed state. -/
def dead : ℕ := 2 * V * V * V

def decR (s : ℕ) : Regs := ⟨s / V / 2 / V, s / V / 2 % V, s / V % 2 == 1⟩

def decS (s : ℕ) : ℕ := s % V

variable {V}

theorem divmod {V a c : ℕ} (hV : 0 < V) (h : c < V) : (V * a + c) / V = a ∧ (V * a + c) % V = c :=
  ⟨by rw [Nat.mul_add_div hV, Nat.div_eq_of_lt h, Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩

theorem dec_enc {R : Regs} {sc : ℕ} (hR : Fits V R) (hs : sc < V) :
    decR V (enc V R sc) = R ∧ decS V (enc V R sc) = sc := by
  obtain ⟨r0, r1, g⟩ := R
  obtain ⟨h0, h1⟩ := hR
  have hV : 0 < V := by simp at h0; omega
  have hgb : (if g then 1 else 0) < 2 := by split <;> omega
  obtain ⟨d1, m1⟩ := divmod (a := 2 * (V * r0 + r1) + (if g then 1 else 0)) hV hs
  obtain ⟨d2, m2⟩ := divmod (a := V * r0 + r1) (by norm_num : 0 < 2) hgb
  obtain ⟨d3, m3⟩ := divmod (a := r0) hV h1
  refine ⟨?_, ?_⟩
  · simp only [decR, enc, d1, d2, d3, m2, m3]
    cases g <;> simp
  · simp only [decS, enc, m1]

theorem enc_lt {R : Regs} {sc : ℕ} (hR : Fits V R) (hs : sc < V) : enc V R sc < dead V := by
  obtain ⟨r0, r1, g⟩ := R
  obtain ⟨h0, h1⟩ := hR
  simp only [enc, dead]
  have hgb : (if g then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : V * r0 + r1 < V * V := by nlinarith
  have h3 : 2 * (V * r0 + r1) + (if g then 1 else 0) < 2 * V * V := by nlinarith
  nlinarith

theorem dec_fits {s : ℕ} (hs : s < dead V) : Fits V (decR V s) ∧ decS V s < V := by
  have hV : 0 < V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · simp [dead, h] at hs
    · exact h
  refine ⟨⟨?_, Nat.mod_lt _ hV⟩, Nat.mod_lt _ hV⟩
  simp only [decR, dead] at *
  rw [Nat.div_lt_iff_lt_mul hV, Nat.div_lt_iff_lt_mul (by norm_num), Nat.div_lt_iff_lt_mul hV]
  nlinarith

variable (V)

/-- A live state, or `dead` if the registers or scratch do not fit. -/
def encOrDead (R : Regs) (sc : ℕ) : ℕ :=
  if R.r0 < V ∧ R.r1 < V ∧ sc < V then enc V R sc else dead V

/-! ## Compiling -/

/-- Step `t` of reading a field: the bit goes into the scratch value. -/
def bitStep (c : Cmd) (t : ℕ) : (ℕ → ℕ) × (ℕ → Bool → ℕ) :=
  (fun s => if s = dead V then 0 else c.addr (decR V s).r0 (decR V s).r1 + t,
   fun s b => if s = dead V then dead V
     else encOrDead V (decR V s) (decS V s + if b then 2 ^ t else 0))

/-- The last step: act on the value. -/
def commitStep (c : Cmd) : (ℕ → ℕ) × (ℕ → Bool → ℕ) :=
  (fun _ => 0,
   fun s _ => if s = dead V then dead V else
     match c.act (decS V s) (decR V s) with
     | none => dead V
     | some R' => encOrDead V R' 0)

def compileCmd (c : Cmd) : List ((ℕ → ℕ) × (ℕ → Bool → ℕ)) :=
  (List.range c.k).map (bitStep V c) ++ [commitStep V c]

/-- **The automaton of a program.** -/
def toAuto (cs : List Cmd) : Auto := ⟨dead V + 1, cs.flatMap (compileCmd V), fun s => s != dead V⟩

/-! ## Correctness -/

variable {V}

theorem fld_top (x : ℕ → Bool) (o t : ℕ) :
    fld x o (t + 1) = fld x o t + (if x (o + t) then 2 ^ t else 0) := by
  induction t generalizing o with
  | zero => simp [fld]
  | succ t ih =>
    rw [fld, ih (o + 1), fld]
    rw [show o + 1 + t = o + (t + 1) by omega, pow_succ]
    split_ifs <;> ring

theorem fld_lt (x : ℕ → Bool) (o t : ℕ) : fld x o t < 2 ^ t := by
  induction t generalizing o with
  | zero => simp [fld]
  | succ t ih =>
    have := ih (o + 1)
    simp only [fld, pow_succ]
    split <;> omega

theorem runFrom_append (x : ℕ → Bool) (A B : List ((ℕ → ℕ) × (ℕ → Bool → ℕ))) (s : ℕ) :
    Auto.runFrom x (A ++ B) s = Auto.runFrom x B (Auto.runFrom x A s) := by
  induction A generalizing s with
  | nil => rfl
  | cons a A ih => exact ih _

theorem runFrom_dead (x : ℕ → Bool) (cs : List Cmd) :
    Auto.runFrom x (cs.flatMap (compileCmd V)) (dead V) = dead V := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, runFrom_append]
    have : Auto.runFrom x (compileCmd V c) (dead V) = dead V := by
      simp only [compileCmd, runFrom_append]
      have hb : ∀ n, Auto.runFrom x ((List.range n).map (bitStep V c)) (dead V) = dead V := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [List.range_succ, List.map_append, runFrom_append, ihn]
          simp [Auto.runFrom, bitStep]
      rw [hb]; simp [Auto.runFrom, commitStep]
    rw [this, ih]

/-- The bit steps read the field into the scratch value. -/
theorem runFrom_bits (x : ℕ → Bool) (c : Cmd) {R : Regs} (hR : Fits V R) (hk : 2 ^ c.k ≤ V) :
    ∀ n, n ≤ c.k → Auto.runFrom x ((List.range n).map (bitStep V c)) (enc V R 0) =
      enc V R (fld x (c.addr R.r0 R.r1) n) := by
  intro n
  induction n with
  | zero => intro _; simp [Auto.runFrom, fld]
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.map_append, runFrom_append, ih (by omega)]
    have hlt : fld x (c.addr R.r0 R.r1) n < V :=
      lt_of_lt_of_le (fld_lt _ _ _) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk)
    have hlt' : fld x (c.addr R.r0 R.r1) (n + 1) < V :=
      lt_of_lt_of_le (fld_lt _ _ _) (le_trans (Nat.pow_le_pow_right (by norm_num) hn) hk)
    have hne : enc V R (fld x (c.addr R.r0 R.r1) n) ≠ dead V := (enc_lt hR hlt).ne
    obtain ⟨e1, e2⟩ := dec_enc hR hlt
    simp only [List.map_cons, List.map_nil, Auto.runFrom, bitStep, hne, ↓reduceIte, e1, e2]
    rw [← fld_top]
    simp only [encOrDead, hR.1, hR.2, hlt', and_self, ↓reduceIte]

/-- **One command, compiled.** -/
theorem runFrom_cmd (x : ℕ → Bool) (c : Cmd) {R : Regs} (hR : Fits V R) (hk : 2 ^ c.k ≤ V)
    (hact : ∀ v, v < 2 ^ c.k → ∀ R', c.act v R = some R' → Fits V R') :
    Auto.runFrom x (compileCmd V c) (enc V R 0) =
      match exec x c R with
      | none => dead V
      | some R' => enc V R' 0 := by
  have hV : 0 < V := lt_of_lt_of_le (Nat.two_pow_pos _) hk
  rw [compileCmd, runFrom_append, runFrom_bits x c hR hk c.k le_rfl]
  have hlt : fld x (c.addr R.r0 R.r1) c.k < V := lt_of_lt_of_le (fld_lt _ _ _) hk
  obtain ⟨e1, e2⟩ := dec_enc hR hlt
  simp only [Auto.runFrom, commitStep, (enc_lt hR hlt).ne, ↓reduceIte, e1, e2, exec]
  split
  · rfl
  · rename_i R' h
    have hf := hact _ (fld_lt _ _ _) _ h
    simp only [encOrDead, hf.1, hf.2, hV, and_self, ↓reduceIte]

/-- A command fits: its field fits the scratch value, and its action keeps registers below `V`. -/
def CmdOK (V : ℕ) (c : Cmd) : Prop :=
  2 ^ c.k ≤ V ∧ ∀ v, v < 2 ^ c.k → ∀ R R', Fits V R → c.act v R = some R' → Fits V R'

/-- **The automaton accepts exactly when the program succeeds**, from registers that fit. -/
theorem runFrom_prog (x : ℕ → Bool) :
    ∀ (cs : List Cmd), (∀ c ∈ cs, CmdOK V c) →
    ∀ R, Fits V R → (Auto.runFrom x (cs.flatMap (compileCmd V)) (enc V R 0) ≠ dead V ↔
      (execAll x cs R).isSome)
  | [], _, R, hR => by
    have hV : 0 < V := by have := hR.1; omega
    simp [Auto.runFrom, execAll, (enc_lt hR hV).ne]
  | c :: cs, hcs, R, hR => by
    obtain ⟨hk, hact⟩ := hcs c List.mem_cons_self
    rw [List.flatMap_cons, runFrom_append,
      runFrom_cmd x c hR hk (fun v hv R' h => hact v hv R R' hR h)]
    simp only [execAll]
    split
    · simp [runFrom_dead]
    · rename_i R' h
      exact runFrom_prog x cs (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) R'
        (hact _ (fld_lt _ _ _) _ _ hR h)

/-- **The automaton of a program accepts exactly when the program succeeds**, started with
both registers 0 and the guard off. -/
theorem accepts_toAuto (x : ℕ → Bool) (cs : List Cmd) (hV : 0 < V)
    (hcs : ∀ c ∈ cs, CmdOK V c) :
    (toAuto V cs).accepts x = (execAll x cs ⟨0, 0, false⟩).isSome := by
  have h := runFrom_prog x cs hcs ⟨0, 0, false⟩ ⟨hV, hV⟩
  have e : enc V ⟨0, 0, false⟩ 0 = 0 := by simp [enc]
  rw [e] at h
  simp only [Auto.accepts, toAuto]
  by_cases hs : (execAll x cs ⟨0, 0, false⟩).isSome
  · simp [hs, h.2 hs]
  · simp only [hs, Bool.false_eq_true, iff_false, not_not] at h ⊢
    simp [h]

/-- The automaton stays within its states. -/
theorem closed_toAuto (cs : List Cmd) : (toAuto V cs).Closed := by
  intro st hst s hs b
  change s < dead V + 1 at hs
  change st.2 s b < dead V + 1
  simp only [toAuto, List.mem_flatMap, compileCmd, List.mem_append, List.mem_map,
    List.mem_range, List.mem_singleton] at hst
  obtain ⟨c, -, hst⟩ := hst
  have hdl : ∀ R sc, encOrDead V R sc < dead V + 1 := by
    intro R sc; unfold encOrDead; split_ifs with h
    · exact Nat.lt_succ_of_lt (enc_lt ⟨h.1, h.2.1⟩ h.2.2)
    · omega
  rcases hst with ⟨t, -, rfl⟩ | rfl
  · simp only [bitStep]; split_ifs <;> first | omega | exact hdl _ _
  · simp only [commitStep]; split_ifs
    · omega
    · split
      · omega
      · exact hdl _ _

/-- **The branching program of a register program**: it computes 1 exactly when the program
succeeds. -/
def toProgram (V : ℕ) (cs : List Cmd) : Program := (toAuto V cs).toProgram

theorem eval_toProgram (cs : List Cmd) (hV : 0 < V) (hcs : ∀ c ∈ cs, CmdOK V c)
    (xs : List Bool) :
    (toProgram V cs).eval xs =
      if (execAll (fun n => xs.getD n false) cs ⟨0, 0, false⟩).isSome then 1 else 0 := by
  rw [toProgram, Auto.eval_toProgram _ (closed_toAuto cs) (by simp [toAuto]),
    accepts_toAuto _ cs hV hcs]

end RegProg

end Ant
