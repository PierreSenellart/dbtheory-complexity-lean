import Proof.Sweep
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex

/-!
# A sweep machine evaluating a prenex QBF

For `∃ x₁ ∀ y₁ ⋯ ∃ xₘ ∀ yₘ ψ` with `ψ` in CNF, registers `1, …, 2m` hold the values of the
quantified positions, and a depth-first evaluation with short-circuits needs only the control
(level and returned value) besides the registers.
-/

namespace Hard

open Cslib.Logic.PL Cslib.Complexity

/-- Quantifier positions: `(true, x)` for `∃ x`, `(false, y)` for `∀ y`. -/
def qf (ps : List (ℕ × ℕ)) : List (Bool × ℕ) := ps.flatMap fun p => [(true, p.1), (false, p.2)]

/-- The value of quantifier positions followed by `ψ`. -/
def qeval (ψ : CNF ℕ) : List (Bool × ℕ) → (ℕ → Bool) → Bool
  | [], σ => CNF.eval σ ψ
  | (e, v) :: rest, σ =>
    if e then qeval ψ rest (Function.update σ v false) || qeval ψ rest (Function.update σ v true)
    else qeval ψ rest (Function.update σ v false) && qeval ψ rest (Function.update σ v true)

theorem eval_rounds_eq_qeval (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) (σ : ℕ → Bool) :
    (QBF.rounds ps (QBF.ofCNF ψ)).eval σ = qeval ψ (qf ps) σ := by
  induction ps generalizing σ with
  | nil => simp [QBF.rounds, qf, qeval]
  | cons p ps ih =>
    simp only [QBF.rounds, List.foldr_cons, qf, List.flatMap_cons, List.cons_append,
      List.nil_append, qeval, ↓reduceIte, Bool.false_eq_true] at ih ⊢
    simp only [QBF.eval_ex, QBF.eval_all, ih]

theorem length_qf (ps : List (ℕ × ℕ)) : (qf ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [qf, List.flatMap_cons, List.length_append] at ih ⊢; simp; omega

theorem map_snd_qf (ps : List (ℕ × ℕ)) : (qf ps).map Prod.snd = QBF.roundVars ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [qf, QBF.roundVars, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; rfl

section Machine

variable (ps : List (ℕ × ℕ)) (ψ : CNF ℕ)

/-- Number of quantifier positions. -/
def nQ : ℕ := 2 * ps.length

def qvar (q : ℕ) : ℕ := (QBF.roundVars ps).getD q 0

def qexList : List Bool := ps.flatMap fun _ => [true, false]

def qex (q : ℕ) : Bool := (qexList ps).getD q true

/-- The last quantifier position, below `ℓ`, of the variable `u`. -/
def lastposUpTo (ℓ u : ℕ) : Option ℕ :=
  (List.range ℓ).reverse.find? fun q => qvar ps q == u

def lastpos (u : ℕ) : Option ℕ := lastposUpTo ps (nQ ps) u

/-- A literal of clause `k` reads register `j` and is true when the register holds `bit`. -/
def lit (k j : ℕ) (bit : Bool) : Bool :=
  (ψ.getD k []).any fun l => l.2 == bit && lastpos ps l.1 == some (j - 1)

/-- Short-circuit at level `ℓ ≥ 1` (position `ℓ - 1`) after the value `v`. -/
def sc (ℓ : ℕ) (v : Bool) : Bool := if qex ps (ℓ - 1) then v else !v

def nL : ℕ := ψ.length

def clBase : ℕ := nQ ps + 1
def upBase : ℕ := nQ ps + 1 + (nL ψ + 1)
def doneBase : ℕ := nQ ps + 1 + (nL ψ + 1) + 2 * (nQ ps + 1)

def cDn (ℓ : ℕ) : ℕ := ℓ
def cCl (k : ℕ) : ℕ := clBase ps + k
def cUp (ℓ : ℕ) (v : Bool) : ℕ := upBase ps ψ + (if v then nQ ps + 1 else 0) + ℓ

/-- The level of an `Up` control. -/
def upL (c : ℕ) : ℕ :=
  if c < upBase ps ψ + (nQ ps + 1) then c - upBase ps ψ else c - upBase ps ψ - (nQ ps + 1)

/-- The value of an `Up` control. -/
def upV (c : ℕ) : Bool := decide (upBase ps ψ + (nQ ps + 1) ≤ c)
def cDone (v : Bool) : ℕ := doneBase ps ψ + Sweep.bnat v

def qcell (c j : ℕ) (a bit : Bool) : Bool × Bool :=
  if c ≤ nQ ps then
    (if c < nQ ps ∧ j = c + 1 then (false, false) else (a, bit))
  else if c < upBase ps ψ then
    (if c - clBase ps < nL ψ then (a || lit ps ψ (c - clBase ps) j bit, bit) else (a, bit))
  else if c < doneBase ps ψ then
    (if 1 ≤ upL ps ψ c ∧ j = upL ps ψ c then
      (bit, bit || !sc ps (upL ps ψ c) (upV ps ψ c))
    else (a, bit))
  else (a, bit)

def qfin (c : ℕ) (a : Bool) : ℕ :=
  if c ≤ nQ ps then
    (if c < nQ ps then c + 1 else cCl ps 0)
  else if c < upBase ps ψ then
    (if c - clBase ps < nL ψ then (if a then c + 1 else cUp ps ψ (nQ ps) false)
      else cUp ps ψ (nQ ps) true)
  else if c < doneBase ps ψ then
    (if upL ps ψ c = 0 then cDone ps ψ (upV ps ψ c)
    else if !a && !sc ps (upL ps ψ c) (upV ps ψ c) then upL ps ψ c
    else c - 1)
  else c

def machine : Hard.Sweep :=
  ⟨nQ ps + 1, doneBase ps ψ + 2, qcell ps ψ, qfin ps ψ, cDn 0, cDone ps ψ true⟩

end Machine

/-! ### Rounds of a sweep machine -/

namespace Sweep

variable {M : Sweep}

/-- The accumulator and registers after the first `t` registers of a round in control `c`. -/
def roundFold (M : Sweep) (c t : ℕ) (b : ℕ → Bool) : Bool × (ℕ → Bool) :=
  (List.range t).foldl (fun ab j =>
    ((M.cell c (j + 1) ab.1 (ab.2 (j + 1))).1,
      Function.update ab.2 (j + 1) (M.cell c (j + 1) ab.1 (ab.2 (j + 1))).2)) (false, b)

theorem roundFold_succ (c t : ℕ) (b : ℕ → Bool) : M.roundFold c (t + 1) b =
    ((M.cell c (t + 1) (M.roundFold c t b).1 ((M.roundFold c t b).2 (t + 1))).1,
      Function.update (M.roundFold c t b).2 (t + 1)
        (M.cell c (t + 1) (M.roundFold c t b).1 ((M.roundFold c t b).2 (t + 1))).2) := by
  simp only [roundFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem iterate_round (c : ℕ) (b : ℕ → Bool) : ∀ t, t < M.n →
    M.step^[t] ⟨c, 0, false, b⟩ = ⟨c, t, (M.roundFold c t b).1, (M.roundFold c t b).2⟩
  | 0, _ => rfl
  | t + 1, h => by
    rw [Function.iterate_succ_apply', iterate_round c b t (by omega)]
    simp only [step, h, ↓reduceIte, roundFold_succ]

theorem iterate_round_full (hn : 1 ≤ M.n) (c : ℕ) (b : ℕ → Bool) :
    M.step^[M.n] ⟨c, 0, false, b⟩ =
      ⟨M.fin c (M.roundFold c M.n b).1, 0, false, (M.roundFold c M.n b).2⟩ := by
  obtain ⟨t, ht⟩ : ∃ t, M.n = t + 1 := ⟨M.n - 1, by omega⟩
  rw [ht, Function.iterate_succ_apply', iterate_round c b t (by omega)]
  simp only [step, show ¬ t + 1 < M.n by omega, ↓reduceIte, roundFold_succ]

theorem iterate_round_c (c : ℕ) (b : ℕ → Bool) (t : ℕ) (h : t < M.n) :
    (M.step^[t] ⟨c, 0, false, b⟩).c = c := by
  rw [iterate_round c b t h]

/-- Rounds that change nothing. -/
theorem roundFold_id (c : ℕ) (b : ℕ → Bool) (hid : ∀ j a bit, M.cell c j a bit = (a, bit)) :
    ∀ t, M.roundFold c t b = (false, b)
  | 0 => rfl
  | t + 1 => by rw [roundFold_succ, roundFold_id c b hid t, hid]; simp

/-- Rounds that read and write one register. -/
theorem roundFold_single (c j₀ : ℕ) (hj₀ : 1 ≤ j₀) (f g : Bool → Bool) (b : ℕ → Bool)
    (hid : ∀ j a bit, j ≠ j₀ → M.cell c j a bit = (a, bit))
    (h₀ : ∀ a bit, M.cell c j₀ a bit = (f bit, g bit)) :
    ∀ t, j₀ ≤ t → M.roundFold c t b = (f (b j₀), Function.update b j₀ (g (b j₀))) := by
  have hpre : ∀ t, t < j₀ → M.roundFold c t b = (false, b) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih => rw [roundFold_succ, ih (by omega), hid _ _ _ (by omega)]; simp
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨t, rfl⟩ : ∃ t, j₀ = t + 1 := ⟨j₀ - 1, by omega⟩
    rw [roundFold_succ, hpre t (by omega), h₀]
  | succ t ht ih =>
    rw [roundFold_succ, ih, hid _ _ _ (by omega)]
    simp only [Prod.mk.injEq, true_and]
    rw [Function.update_of_ne (by omega)]
    have e : b (t + 1) = (Function.update b j₀ (g (b j₀))) (t + 1) := by
      rw [Function.update_of_ne (by omega)]
    rw [e]
    exact Function.update_eq_self _ _

/-- Rounds that accumulate a disjunction. -/
theorem roundFold_any (c : ℕ) (h : ℕ → Bool → Bool) (b : ℕ → Bool)
    (hc : ∀ j a bit, M.cell c j a bit = (a || h j bit, bit)) :
    ∀ t, M.roundFold c t b = ((List.range t).any (fun j => h (j + 1) (b (j + 1))), b)
  | 0 => rfl
  | t + 1 => by
    rw [roundFold_succ, roundFold_any c h b hc t, hc]
    simp [List.range_succ, List.any_append]

/-- Reaching a configuration with good controls on the way. -/
def GReach (M : Sweep) (good : ℕ → Prop) (m m' : Cfg) : Prop :=
  ∃ t, M.step^[t] m = m' ∧ ∀ t' < t, good (M.step^[t'] m).c

theorem GReach.refl (good : ℕ → Prop) (m : Cfg) : M.GReach good m m :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem GReach.trans {good : ℕ → Prop} {m₁ m₂ m₃ : Cfg} (h₁ : M.GReach good m₁ m₂)
    (h₂ : M.GReach good m₂ m₃) : M.GReach good m₁ m₃ := by
  obtain ⟨t₁, e₁, g₁⟩ := h₁
  obtain ⟨t₂, e₂, g₂⟩ := h₂
  refine ⟨t₂ + t₁, by rw [Function.iterate_add_apply, e₁, e₂], fun t' ht' => ?_⟩
  by_cases h : t' < t₁
  · exact g₁ t' h
  · have := g₂ (t' - t₁) (by omega)
    rwa [← e₁, ← Function.iterate_add_apply, show t' - t₁ + t₁ = t' by omega] at this

theorem GReach.round (hn : 1 ≤ M.n) {good : ℕ → Prop} (c : ℕ) (hc : good c) (b : ℕ → Bool) :
    M.GReach good ⟨c, 0, false, b⟩
      ⟨M.fin c (M.roundFold c M.n b).1, 0, false, (M.roundFold c M.n b).2⟩ :=
  ⟨M.n, iterate_round_full hn c b, fun t ht => by rw [iterate_round_c c b t ht]; exact hc⟩

end Sweep

/-! ### Correctness of the QBF machine -/

section Correct

variable (ps : List (ℕ × ℕ)) (ψ : CNF ℕ)

/-- The assignment given by the registers `1, …, ℓ` to the variables of the first `ℓ` positions. -/
def sig (ℓ : ℕ) (b : ℕ → Bool) : ℕ → Bool :=
  (List.range ℓ).foldl (fun σ q => Function.update σ (qvar ps q) (b (q + 1))) (fun _ => false)

/-- The value of the formula below level `ℓ`, under the registers `1, …, ℓ`. -/
def V (ℓ : ℕ) (b : ℕ → Bool) : Bool := qeval ψ ((qf ps).drop ℓ) (sig ps ℓ b)

variable {ps ψ}

theorem sig_succ (ℓ : ℕ) (b : ℕ → Bool) :
    sig ps (ℓ + 1) b = Function.update (sig ps ℓ b) (qvar ps ℓ) (b (ℓ + 1)) := by
  simp only [sig, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sig_congr (ℓ : ℕ) {b b' : ℕ → Bool} (h : ∀ j, 1 ≤ j → j ≤ ℓ → b j = b' j) :
    sig ps ℓ b = sig ps ℓ b' := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [sig_succ, sig_succ, ih (fun j h1 h2 => h j h1 (by omega)), h (ℓ + 1) (by omega) le_rfl]

theorem lastposUpTo_succ (ℓ u : ℕ) : lastposUpTo ps (ℓ + 1) u =
    if qvar ps ℓ = u then some ℓ else lastposUpTo ps ℓ u := by
  simp only [lastposUpTo, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.find?_cons]
  by_cases h : qvar ps ℓ = u
  · simp [h]
  · have : (qvar ps ℓ == u) = false := by simpa using h
    simp only [this, h, ↓reduceIte]

theorem sig_apply (ℓ : ℕ) (b : ℕ → Bool) (u : ℕ) :
    sig ps ℓ b u = match lastposUpTo ps ℓ u with
      | some q => b (q + 1)
      | none => false := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [sig_succ, lastposUpTo_succ]
    by_cases h : qvar ps ℓ = u
    · subst h; simp
    · rw [Function.update_of_ne (Ne.symm h), ih]; simp [h]

theorem lastposUpTo_spec (ℓ u : ℕ) :
    (∀ q, lastposUpTo ps ℓ u = some q → q < ℓ ∧ qvar ps q = u) ∧
      ((∃ q < ℓ, qvar ps q = u) → (lastposUpTo ps ℓ u).isSome) := by
  induction ℓ with
  | zero => simp [lastposUpTo]
  | succ ℓ ih =>
    rw [lastposUpTo_succ]
    split_ifs with h
    · exact ⟨fun q hq => by simp at hq; subst hq; exact ⟨by omega, h⟩, fun _ => rfl⟩
    · refine ⟨fun q hq => ⟨(ih.1 q hq).1.trans (by omega), (ih.1 q hq).2⟩, fun ⟨q, hq, hqu⟩ => ?_⟩
      apply ih.2 ⟨q, ?_, hqu⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · exact hq
      · exact absurd hqu h

theorem qf_getElem (q : ℕ) (hq : q < (qf ps).length) :
    (qf ps)[q] = (qex ps q, qvar ps q) := by
  induction ps generalizing q with
  | nil => simp [qf] at hq
  | cons p ps ih =>
    simp only [qf, List.flatMap_cons, List.cons_append, List.nil_append] at hq ⊢
    simp only [qex, qvar, qexList, QBF.roundVars, List.flatMap_cons, List.cons_append,
      List.nil_append]
    match q, hq with
    | 0, _ => rfl
    | 1, _ => rfl
    | q + 2, hq =>
      simp only [List.getElem_cons_succ, List.getD_cons_succ]
      exact ih q (by simp only [qf, List.length_cons] at hq ⊢; omega)

theorem V_succ (ℓ : ℕ) (hℓ : ℓ < nQ ps) (b : ℕ → Bool) :
    V ps ψ ℓ b = if qex ps ℓ then
        (V ps ψ (ℓ + 1) (Function.update b (ℓ + 1) false) ||
          V ps ψ (ℓ + 1) (Function.update b (ℓ + 1) true))
      else (V ps ψ (ℓ + 1) (Function.update b (ℓ + 1) false) &&
          V ps ψ (ℓ + 1) (Function.update b (ℓ + 1) true)) := by
  have hlen : ℓ < (qf ps).length := by rw [length_qf]; exact hℓ
  have hs : ∀ x, sig ps (ℓ + 1) (Function.update b (ℓ + 1) x) =
      Function.update (sig ps ℓ b) (qvar ps ℓ) x := by
    intro x
    rw [sig_succ, Function.update_self,
      sig_congr ℓ (b' := b) (fun j _ h2 => Function.update_of_ne (by omega) _ _)]
  simp only [V, List.drop_eq_getElem_cons hlen, qf_getElem ℓ hlen, qeval, hs]

theorem V_nQ (b : ℕ → Bool) : V ps ψ (nQ ps) b = CNF.eval (sig ps (nQ ps) b) ψ := by
  simp only [V, nQ, ← length_qf, List.drop_length, qeval]

/-- With every variable quantified, a clause is true when some register makes one of its
literals true. -/
theorem clause_eval (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) (k : ℕ) (hk : k < nL ψ)
    (b : ℕ → Bool) :
    Clause.eval (sig ps (nQ ps) b) (ψ.getD k []) =
      (List.range (nQ ps + 1)).any (fun j => lit ps ψ k (j + 1) (b (j + 1))) := by
  have hmem : ψ.getD k [] ∈ ψ := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  rw [Bool.eq_iff_iff]
  simp only [Clause.eval, List.any_eq_true, lit, Literal.eval, beq_iff_eq, List.mem_range,
    Bool.and_eq_true]
  constructor
  · rintro ⟨l, hl, hv⟩
    have hu := hcl _ hmem l hl
    rw [← map_snd_qf, List.mem_map] at hu
    obtain ⟨x, hmemq, hxu⟩ := hu
    obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hmemq
    have hq' : q < nQ ps := by rw [length_qf] at hq; exact hq
    have hqv : qvar ps q = l.1 := by
      have := qf_getElem q hq
      rw [hqe] at this
      rw [← hxu, this]
    have hsome := (lastposUpTo_spec (ps := ps) (nQ ps) l.1).2 ⟨q, hq', hqv⟩
    obtain ⟨q', hq'e⟩ := Option.isSome_iff_exists.mp hsome
    have hq'lt := ((lastposUpTo_spec (ps := ps) (nQ ps) l.1).1 q' hq'e).1
    refine ⟨q', by omega, l, hl, ?_, ?_⟩
    · rw [sig_apply, hq'e] at hv; simpa using hv.symm
    · simp [lastpos, hq'e]
  · rintro ⟨j, hj, l, hl, hb, hpos⟩
    refine ⟨l, hl, ?_⟩
    rw [sig_apply]
    simp only [lastpos, Nat.add_sub_cancel] at hpos
    rw [hpos]
    simp [hb]

variable (ps ψ) in
/-- The controls before the end of the evaluation. -/
def Good (c : ℕ) : Prop := c < doneBase ps ψ

theorem machine_n : (machine ps ψ).n = nQ ps + 1 := rfl

theorem machine_cell : (machine ps ψ).cell = qcell ps ψ := rfl

theorem machine_fin : (machine ps ψ).fin = qfin ps ψ := rfl

theorem upL_cUp (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (v : Bool) : upL ps ψ (cUp ps ψ ℓ v) = ℓ := by
  cases v <;> simp only [upL, cUp, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

theorem upV_cUp (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (v : Bool) : upV ps ψ (cUp ps ψ ℓ v) = v := by
  cases v <;> simp only [upV, cUp, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem cell_up (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (v : Bool) (j : ℕ) (a bit : Bool) :
    qcell ps ψ (cUp ps ψ ℓ v) j a bit =
      if 1 ≤ ℓ ∧ j = ℓ then (bit, bit || !sc ps ℓ v) else (a, bit) := by
  have h1 : ¬ cUp ps ψ ℓ v ≤ nQ ps := by simp only [cUp, upBase]; split_ifs <;> omega
  have h2 : ¬ cUp ps ψ ℓ v < upBase ps ψ := by simp only [cUp]; split_ifs <;> omega
  have h3 : cUp ps ψ ℓ v < doneBase ps ψ := by
    simp only [cUp, upBase, doneBase]; split_ifs <;> omega
  simp only [qcell, h1, h2, h3, ↓reduceIte, upL_cUp ℓ hℓ, upV_cUp ℓ hℓ]

theorem fin_up (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (v a : Bool) :
    qfin ps ψ (cUp ps ψ ℓ v) a = if ℓ = 0 then cDone ps ψ v
      else if !a && !sc ps ℓ v then cDn ℓ else cUp ps ψ (ℓ - 1) v := by
  have h1 : ¬ cUp ps ψ ℓ v ≤ nQ ps := by simp only [cUp, upBase]; split_ifs <;> omega
  have h2 : ¬ cUp ps ψ ℓ v < upBase ps ψ := by simp only [cUp]; split_ifs <;> omega
  have h3 : cUp ps ψ ℓ v < doneBase ps ψ := by
    simp only [cUp, upBase, doneBase]; split_ifs <;> omega
  simp only [qfin, h1, h2, h3, ↓reduceIte, upL_cUp ℓ hℓ, upV_cUp ℓ hℓ]
  split_ifs <;> first | rfl | (simp only [cUp]; split_ifs <;> omega)

theorem cell_cl (k : ℕ) (hk : k ≤ nL ψ) (j : ℕ) (a bit : Bool) :
    qcell ps ψ (cCl ps k) j a bit =
      if k < nL ψ then (a || lit ps ψ k j bit, bit) else (a, bit) := by
  have h1 : ¬ cCl ps k ≤ nQ ps := by simp only [cCl, clBase]; omega
  have h2 : cCl ps k < upBase ps ψ := by simp only [cCl, clBase, upBase]; omega
  have h4 : cCl ps k - clBase ps = k := by simp only [cCl]; omega
  simp only [qcell, h1, h2, ↓reduceIte, h4]

theorem fin_cl (k : ℕ) (hk : k ≤ nL ψ) (a : Bool) :
    qfin ps ψ (cCl ps k) a = if k < nL ψ then (if a then cCl ps (k + 1)
      else cUp ps ψ (nQ ps) false) else cUp ps ψ (nQ ps) true := by
  have h1 : ¬ cCl ps k ≤ nQ ps := by simp only [cCl, clBase]; omega
  have h2 : cCl ps k < upBase ps ψ := by simp only [cCl, clBase, upBase]; omega
  have h4 : cCl ps k - clBase ps = k := by simp only [cCl]; omega
  simp only [qfin, h1, h2, ↓reduceIte, h4]
  split_ifs <;> first | rfl | (simp only [cCl]; omega)

theorem cell_dn (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (j : ℕ) (a bit : Bool) :
    qcell ps ψ (cDn ℓ) j a bit = if ℓ < nQ ps ∧ j = ℓ + 1 then (false, false) else (a, bit) := by
  unfold qcell cDn; rw [if_pos hℓ]

theorem fin_dn (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (a : Bool) :
    qfin ps ψ (cDn ℓ) a = if ℓ < nQ ps then cDn (ℓ + 1) else cCl ps 0 := by
  unfold qfin cDn; rw [if_pos hℓ]

theorem fin_done (v a : Bool) : qfin ps ψ (cDone ps ψ v) a = cDone ps ψ v := by
  have hb := Sweep.bnat_lt v
  have h1 : ¬ cDone ps ψ v ≤ nQ ps := by simp only [cDone, doneBase]; omega
  have h2 : ¬ cDone ps ψ v < upBase ps ψ := by simp only [cDone, doneBase, upBase]; omega
  have h3 : ¬ cDone ps ψ v < doneBase ps ψ := by simp only [cDone]; omega
  simp only [qfin, h1, h2, h3, ↓reduceIte]

theorem good_up (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) (v : Bool) : Good ps ψ (cUp ps ψ ℓ v) := by
  simp only [Good, cUp, upBase, doneBase]; split_ifs <;> omega

theorem good_cl (k : ℕ) (hk : k ≤ nL ψ) : Good ps ψ (cCl ps k) := by
  simp only [Good, cCl, clBase, doneBase]; omega

theorem good_dn (ℓ : ℕ) (hℓ : ℓ ≤ nQ ps) : Good ps ψ (cDn ℓ) := by
  simp only [Good, cDn, doneBase]; omega

/-- The clause phase evaluates the clauses from `k` on. -/
theorem clause_phase (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) (b : ℕ → Bool) :
    ∀ d k, k + d = nL ψ → (machine ps ψ).GReach (Good ps ψ) ⟨cCl ps k, 0, false, b⟩
      ⟨cUp ps ψ (nQ ps) ((ψ.drop k).all (Clause.eval (sig ps (nQ ps) b))), 0, false, b⟩ := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hr := Sweep.GReach.round (M := machine ps ψ) (by simp [machine_n]) (good := Good ps ψ)
      (cCl ps k) (good_cl (ps := ps) (ψ := ψ) k (by omega)) b
    rw [Sweep.roundFold_id _ b (fun j a bit => by
      rw [machine_cell, cell_cl (ps := ps) (ψ := ψ) k (by omega)]; simp [show ¬ k < nL ψ by omega])] at hr
    simp only [machine_fin, fin_cl (ps := ps) (ψ := ψ) k (by omega), show ¬ k < nL ψ by omega, ↓reduceIte] at hr
    simpa [List.drop_eq_nil_of_le (show ψ.length ≤ k by simp only [nL] at hk; omega)] using hr
  | succ d ih =>
    intro k hk
    have hkL : k < nL ψ := by omega
    have hr := Sweep.GReach.round (M := machine ps ψ) (by simp [machine_n]) (good := Good ps ψ)
      (cCl ps k) (good_cl (ps := ps) (ψ := ψ) k (by omega)) b
    rw [Sweep.roundFold_any _ (fun j bit => lit ps ψ k j bit) b (fun j a bit => by
      rw [machine_cell, cell_cl (ps := ps) (ψ := ψ) k (by omega)]; simp [hkL])] at hr
    simp only [machine_fin, fin_cl (ps := ps) (ψ := ψ) k (by omega), hkL, ↓reduceIte, machine_n] at hr
    rw [← clause_eval hcl k hkL b] at hr
    have hdrop : ψ.drop k = ψ.getD k [] :: ψ.drop (k + 1) := by
      rw [List.getD_eq_getElem _ _ hkL]; exact List.drop_eq_getElem_cons hkL
    rw [hdrop, List.all_cons]
    cases hc : Clause.eval (sig ps (nQ ps) b) (ψ.getD k [])
    · simp only [hc, ↓reduceIte, Bool.false_and] at hr ⊢
      exact hr
    · simp only [hc, ↓reduceIte, Bool.true_and] at hr ⊢
      exact hr.trans (ih (k + 1) (by omega))

theorem V_congr (ℓ : ℕ) {b b' : ℕ → Bool} (h : ∀ j, 1 ≤ j → j ≤ ℓ → b j = b' j) :
    V ps ψ ℓ b = V ps ψ ℓ b' := by
  simp only [V, sig_congr ℓ h]

/-- **Depth-first evaluation**: from `Down ℓ`, the machine returns `Up ℓ` with the value of the
formula below level `ℓ`, keeping the registers `1, …, ℓ`. -/
theorem main_down (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) :
    ∀ d ℓ, ℓ + d = nQ ps → ∀ b, ∃ b', (machine ps ψ).GReach (Good ps ψ) ⟨cDn ℓ, 0, false, b⟩
      ⟨cUp ps ψ ℓ (V ps ψ ℓ b), 0, false, b'⟩ ∧ ∀ j, 1 ≤ j → j ≤ ℓ → b' j = b j := by
  have hn : 1 ≤ (machine ps ψ).n := by simp [machine_n]
  intro d
  induction d with
  | zero =>
    intro ℓ hℓ b
    simp only [add_zero] at hℓ
    subst hℓ
    refine ⟨b, ?_, fun _ _ _ => rfl⟩
    have hr := Sweep.GReach.round hn (good := Good ps ψ) (cDn (nQ ps))
      (good_dn (ps := ps) (ψ := ψ) _ le_rfl) b
    rw [Sweep.roundFold_id _ b (fun j a bit => by
      rw [machine_cell, cell_dn (ps := ps) (ψ := ψ) _ le_rfl]; simp)] at hr
    simp only [machine_fin, fin_dn (ps := ps) (ψ := ψ) _ le_rfl, lt_irrefl, ↓reduceIte] at hr
    refine hr.trans ?_
    have := clause_phase hcl b (nL ψ) 0 (by omega)
    rw [V_nQ, CNF.eval]
    simpa using this
  | succ d ih =>
    intro ℓ hℓ b
    have hℓQ : ℓ < nQ ps := by omega
    -- the round of `Down ℓ`
    have hr1 := Sweep.GReach.round hn (good := Good ps ψ) (cDn ℓ)
      (good_dn (ps := ps) (ψ := ψ) _ hℓQ.le) b
    rw [Sweep.roundFold_single _ (ℓ + 1) (by omega) (fun _ => false) (fun _ => false) b
      (fun j a bit hj => by
        rw [machine_cell, cell_dn (ps := ps) (ψ := ψ) _ hℓQ.le]; simp [hj])
      (fun a bit => by
        rw [machine_cell, cell_dn (ps := ps) (ψ := ψ) _ hℓQ.le]; simp [hℓQ])
      _ (by rw [machine_n]; omega)] at hr1
    simp only [machine_fin, fin_dn (ps := ps) (ψ := ψ) _ hℓQ.le, hℓQ, ↓reduceIte] at hr1
    set b₁ := Function.update b (ℓ + 1) false with hb₁
    obtain ⟨b₂, hr2, hag2⟩ := ih (ℓ + 1) (by omega) b₁
    set v₀ := V ps ψ (ℓ + 1) b₁ with hv₀
    -- the round of `Up (ℓ + 1) v₀`
    have hb₂ : b₂ (ℓ + 1) = false := by rw [hag2 _ (by omega) le_rfl, hb₁]; simp
    have hupround : ∀ (v : Bool) (b' : ℕ → Bool), (machine ps ψ).GReach (Good ps ψ)
        ⟨cUp ps ψ (ℓ + 1) v, 0, false, b'⟩
        ⟨qfin ps ψ (cUp ps ψ (ℓ + 1) v) (b' (ℓ + 1)), 0, false,
          Function.update b' (ℓ + 1) (b' (ℓ + 1) || !sc ps (ℓ + 1) v)⟩ := by
      intro v b'
      have hr := Sweep.GReach.round hn (good := Good ps ψ) (cUp ps ψ (ℓ + 1) v)
        (good_up (ps := ps) (ψ := ψ) _ (by omega) v) b'
      rwa [Sweep.roundFold_single _ (ℓ + 1) (by omega) id (fun bit => bit || !sc ps (ℓ + 1) v) b'
        (fun j a bit hj => by
          rw [machine_cell, cell_up (ps := ps) (ψ := ψ) _ (by omega)]; simp [hj])
        (fun a bit => by
          rw [machine_cell, cell_up (ps := ps) (ψ := ψ) _ (by omega)]; simp)
        _ (by rw [machine_n]; omega)] at hr
    have hr3 := hupround v₀ b₂
    rw [hb₂, fin_up (ps := ps) (ψ := ψ) _ (by omega)] at hr3
    have hVℓ := V_succ (ps := ps) (ψ := ψ) ℓ hℓQ b
    have hsc : sc ps (ℓ + 1) v₀ = if qex ps ℓ then v₀ else !v₀ := by simp [sc]
    cases hs : sc ps (ℓ + 1) v₀
    · -- no short-circuit: evaluate the second child
      simp only [hs, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_or,
        show ℓ + 1 ≠ 0 by omega, Bool.not_true] at hr3
      set b₃ := Function.update b₂ (ℓ + 1) true with hb₃
      obtain ⟨b₄, hr4, hag4⟩ := ih (ℓ + 1) (by omega) b₃
      set v₁ := V ps ψ (ℓ + 1) b₃ with hv₁
      have hb₄ : b₄ (ℓ + 1) = true := by rw [hag4 _ (by omega) le_rfl, hb₃]; simp
      have hr5 := hupround v₁ b₄
      rw [hb₄, fin_up (ps := ps) (ψ := ψ) _ (by omega)] at hr5
      simp only [show ℓ + 1 ≠ 0 by omega, ↓reduceIte, Bool.not_true, Bool.false_and,
        Bool.true_or, Bool.false_eq_true, Nat.add_sub_cancel] at hr5
      refine ⟨Function.update b₄ (ℓ + 1) true, hr1.trans (hr2.trans (hr3.trans (hr4.trans ?_))),
        ?_⟩
      · have : V ps ψ ℓ b = v₁ := by
          rw [hVℓ, hv₁, V_congr (ℓ + 1) (b := b₃) (b' := Function.update b (ℓ + 1) true)
            (fun j hj1 hj2 => ?_)]
          · rw [hsc] at hs
            split_ifs at hs ⊢ with hq
            · rw [← hb₁, ← hv₀, hs, Bool.false_or]
            · rw [← hb₁, ← hv₀]; simp at hs; rw [hs, Bool.true_and]
          · rw [hb₃]
            by_cases hj : j = ℓ + 1
            · subst hj; simp
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, hag2 j hj1 hj2, hb₁,
                Function.update_of_ne hj]
        rw [this]; exact hr5
      · intro j hj1 hj2
        rw [Function.update_of_ne (by omega), hag4 j hj1 (by omega), hb₃,
          Function.update_of_ne (by omega), hag2 j hj1 (by omega), hb₁,
          Function.update_of_ne (by omega)]
    · -- short-circuit
      simp only [hs, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, show ℓ + 1 ≠ 0 by omega, Nat.add_sub_cancel] at hr3
      have : V ps ψ ℓ b = v₀ := by
        rw [hVℓ, ← hb₁, ← hv₀]
        rw [hsc] at hs
        split_ifs at hs ⊢ with hq
        · rw [hs, Bool.true_or]
        · simp at hs; rw [hs, Bool.false_and]
      refine ⟨Function.update b₂ (ℓ + 1) false, hr1.trans (hr2.trans (this ▸ hr3)),
        fun j hj1 hj2 => ?_⟩
      rw [Function.update_of_ne (by omega), hag2 j hj1 (by omega), hb₁,
        Function.update_of_ne (by omega)]

theorem done_absorb (v : Bool) : ∀ u (m : Sweep.Cfg), m.c = cDone ps ψ v →
    ((machine ps ψ).step^[u] m).c = cDone ps ψ v
  | 0, m, h => h
  | u + 1, m, h => by
    rw [Function.iterate_succ_apply]
    apply done_absorb v u
    unfold Sweep.step
    split_ifs
    · exact h
    · simp only [machine_fin, h, fin_done]

theorem qfin_lt (c : ℕ) (hc : c < doneBase ps ψ + 2) (a : Bool) :
    qfin ps ψ c a < doneBase ps ψ + 2 := by
  have hb1 := Sweep.bnat_lt true
  have hb2 := Sweep.bnat_lt false
  have hu : upBase ps ψ = nQ ps + 1 + (nL ψ + 1) := rfl
  have hd : doneBase ps ψ = nQ ps + 1 + (nL ψ + 1) + 2 * (nQ ps + 1) := rfl
  have hcl : clBase ps = nQ ps + 1 := rfl
  unfold qfin
  by_cases h1 : c ≤ nQ ps
  · simp only [h1, ↓reduceIte]
    split_ifs <;> (try simp only [cCl]) <;> omega
  by_cases h2 : c < upBase ps ψ
  · simp only [h1, h2, ↓reduceIte]
    split_ifs <;> (try simp only [cUp, Bool.false_eq_true, ↓reduceIte]) <;> omega
  by_cases h3 : c < doneBase ps ψ
  · have hupL : upL ps ψ c ≤ c := by unfold upL; split_ifs <;> omega
    have hbv := Sweep.bnat_lt (upV ps ψ c)
    simp only [h1, h2, h3, ↓reduceIte]
    split_ifs <;> (try simp only [cDone]) <;> omega
  · simp only [h1, h2, h3, ↓reduceIte]; exact hc

theorem machine_wf : (machine ps ψ).WF := by
  refine ⟨by simp [machine_n], ?_, ?_, ?_⟩
  · simp [machine, cDn]
  · have := Sweep.bnat_lt true; simp only [machine, cDone]; omega
  · intro c hc a
    exact qfin_lt c hc a

/-- **The machine decides the formula**, for formulas whose variables are all quantified. -/
theorem accepts_iff (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) :
    (machine ps ψ).Accepts ↔
      (QBF.rounds ps (QBF.ofCNF ψ)).eval (fun _ => false) = true := by
  have hn : 1 ≤ (machine ps ψ).n := by simp [machine_n]
  obtain ⟨b', hr, -⟩ := main_down hcl (nQ ps) 0 (by omega) (fun _ => false)
  set v := V ps ψ 0 (fun _ => false) with hv
  have hr2 := Sweep.GReach.round hn (good := Good ps ψ) (cUp ps ψ 0 v)
    (good_up (ps := ps) (ψ := ψ) _ (by omega) v) b'
  rw [Sweep.roundFold_id _ b' (fun j a bit => by
    rw [machine_cell, cell_up (ps := ps) (ψ := ψ) _ (by omega)]; simp)] at hr2
  simp only [machine_fin, fin_up (ps := ps) (ψ := ψ) _ (by omega : 0 ≤ nQ ps), ↓reduceIte] at hr2
  obtain ⟨t, ht, hgood⟩ := hr.trans hr2
  have hval : v = (QBF.rounds ps (QBF.ofCNF ψ)).eval (fun _ => false) := by
    rw [hv, eval_rounds_eq_qeval]; rfl
  rw [← hval]
  have htraj : ∀ s, (machine ps ψ).traj s =
      (machine ps ψ).step^[s] ⟨cDn 0, 0, false, fun _ => false⟩ := fun s => rfl
  have hacc : (machine ps ψ).cAcc = cDone ps ψ true := rfl
  constructor
  · rintro ⟨s, hc, -, -⟩
    rw [htraj, hacc] at hc
    by_cases hs : s < t
    · have := hgood s hs
      simp only [Good] at this
      rw [hc] at this
      simp only [Good, cDone] at this; omega
    · have := done_absorb (ps := ps) (ψ := ψ) v (s - t)
        ((machine ps ψ).step^[t] ⟨cDn 0, 0, false, fun _ => false⟩) (by rw [ht])
      rw [← Function.iterate_add_apply, show s - t + t = s by omega] at this
      rw [this] at hc
      simp only [cDone] at hc
      exact (Sweep.bnat_inj (by omega)).symm
  · intro hvt
    refine ⟨t, ?_, ?_, ?_⟩ <;> rw [htraj, ht]
    rw [hvt, hacc]

end Correct

end Hard
