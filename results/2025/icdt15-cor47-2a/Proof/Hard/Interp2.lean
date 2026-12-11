import Proof.Hard.Interp

/-!
# Hardness, part 6: the relation formulas and the interpretation
-/

namespace HInterp

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem SK.np_le (σ : SK) : σ.np ≤ 2 := by cases σ <;> simp [SK.np]

noncomputable def ltRF (τ τ' : OT) : Lw.Formula (Fin 2 × Fin 4) :=
  match τ, τ' with
  | .idx k, .idx k' =>
    if k.key < k'.key then ⊤ else if k = k' ∧ k.np = 1 then ltF (0, 0) (1, 0) else ⊥
  | _, _ => ⊥

noncomputable def bitRF (τ τ' : OT) : Lw.Formula (Fin 2 × Fin 4) :=
  match τ, τ' with
  | .num ν, .idx k =>
    if k = .tb ν then ⊤ else if k = .c0 ∧ 0 < ν.np then eqF (1, 0) (0, 0)
      else if k = .c1 ∧ 1 < ν.np then eqF (1, 0) (0, 1) else ⊥
  | _, _ => ⊥

noncomputable def relRF (τ τ' : OT) : Lw.Formula (Fin 2 × Fin 4) :=
  match relSpec τ with
  | some (σ, o) =>
    if τ' = .num (.sym σ) then
      (if 0 < σ.np then eqF (1, 0) (0, ix o) else ⊤) ⊓
        (if 1 < σ.np then eqF (1, 1) (0, ix (o + 1)) else ⊤)
    else ⊥
  | none => ⊥

noncomputable def argRF (τ τi τn : OT) : Lw.Formula (Fin 3 × Fin 4) :=
  match τi with
  | .idx k =>
    match posOf k with
    | some p =>
      match argSpec τ p with
      | some (ν, o) =>
        if τn = .num ν then
          (match o with
            | some c => eqF (2, 0) (0, ix c)
            | none => ⊤)
        else ⊥
      | none => ⊥
    | none => ⊥
  | _ => ⊥

/-- The defining formulas of the relations. -/
noncomputable def relFormula : ∀ {n}, Spec.L.Relations n → (Fin n → OT) → Lw.Formula (Fin n × Fin 4)
  | _, .idx => fun τs => if (τs 0).isIdx then ⊤ else ⊥
  | _, .num => fun τs => if (τs 0).isNum then ⊤ else ⊥
  | _, .qatom => fun τs => if (τs 0).isQA then ⊤ else ⊥
  | _, .catom => fun τs => if (τs 0).isCA then ⊤ else ⊥
  | _, .ex => fun τs => if (τs 0).isEx then ⊤ else ⊥
  | _, .fact => fun τs => if (τs 0).isFct then ⊤ else ⊥
  | _, .lt => fun τs => ltRF (τs 0) (τs 1)
  | _, .bit => fun τs => bitRF (τs 0) (τs 1)
  | _, .rel => fun τs => relRF (τs 0) (τs 1)
  | _, .qhead => fun _ => ⊥
  | _, .chead => fun _ => ⊥
  | _, .factOf => fun τs => if (τs 0).isFct ∧ τs 1 = .ex then eqF (0, 0) (1, 0) else ⊥
  | _, .arg => fun τs => argRF (τs 0) (τs 1) (τs 2)
  | _, .tup => fun _ => ⊥

/-- **The interpretation.** -/
noncomputable def I : RelFOInterpretation Lw Spec.L OT 4 where
  relFormula := relFormula
  domFormula := fun τ => domF τ id

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

section Realize

variable {n : ℕ} (V : Fin n × Fin 4 → A)

theorem realize_ltRF (V : Fin 2 × Fin 4 → A) (τ τ' : OT) :
    (ltRF τ τ').Realize V ↔ LtS τ (fun k => V (0, k)) τ' (fun k => V (1, k)) := by
  cases τ <;> cases τ' <;> simp only [ltRF, LtS, Formula.realize_bot] <;> try exact Iff.rfl
  rename_i k k'
  by_cases h1 : k.key < k'.key
  · simp [h1]
  · by_cases h2 : k = k' ∧ k.np = 1
    · obtain ⟨rfl, h2⟩ := h2
      simp [h1, h2]
    · simp only [h1, h2, if_false, Formula.realize_bot, false_or, false_iff]
      exact fun h => h2 ⟨h.1, h.2.1⟩

theorem realize_bitRF (V : Fin 2 × Fin 4 → A) (τ τ' : OT) :
    (bitRF τ τ').Realize V ↔ BitS τ (fun k => V (0, k)) τ' (fun k => V (1, k)) := by
  cases τ <;> cases τ' <;> simp only [bitRF, BitS, Formula.realize_bot] <;> try exact Iff.rfl
  rename_i ν k
  by_cases h1 : k = .tb ν
  · simp [h1]
  · by_cases h2 : k = .c0 ∧ 0 < ν.np
    · obtain ⟨rfl, h2⟩ := h2
      simp [h2]
    · by_cases h3 : k = .c1 ∧ 1 < ν.np
      · obtain ⟨rfl, h3⟩ := h3
        simp [h3]
      · simp only [h1, h2, h3, if_false, Formula.realize_bot, false_or, false_iff]
        rintro (h | h)
        · exact h2 ⟨h.1, h.2.1⟩
        · exact h3 ⟨h.1, h.2.1⟩

theorem realize_relRF (V : Fin 2 × Fin 4 → A) (τ τ' : OT) :
    (relRF τ τ').Realize V ↔ RelS τ (fun k => V (0, k)) τ' (fun k => V (1, k)) := by
  unfold relRF RelS
  rcases h : relSpec τ with _ | ⟨σ, o⟩
  · simp
  · simp only
    by_cases hτ : τ' = .num (.sym σ)
    · simp only [hτ, if_true, true_and, Formula.realize_inf, realize_ite, realize_eqF]
      have hnp := SK.np_le σ
      constructor
      · rintro ⟨h0, h1⟩ k hk
        fin_cases k
        · simpa [hk] using h0
        · have : 1 < σ.np := hk
          simpa [this] using h1
        · exact absurd hk (by simp; omega)
        · exact absurd hk (by simp; omega)
      · intro hk
        refine ⟨?_, ?_⟩
        · split_ifs with h0
          · simpa using hk 0 h0
          · simp
        · split_ifs with h1
          · exact hk 1 h1
          · simp
    · simp [hτ]

theorem realize_argRF (V : Fin 3 × Fin 4 → A) (τ τi τn : OT) :
    (argRF τ τi τn).Realize V ↔ ArgS τ (fun k => V (0, k)) τi τn (fun k => V (2, k)) := by
  unfold argRF ArgS
  cases τi with
  | idx k =>
    simp only
    rcases hp : posOf k with _ | p
    · simp
    · simp only
      rcases ha : argSpec τ p with _ | ⟨ν, o⟩
      · simp
      · simp only
        by_cases hτ : τn = .num ν
        · simp only [hτ, if_true, true_and]
          cases o with
          | none => simp
          | some c => simp
        · simp [hτ]
  | _ => simp

end Realize

/-! ### The produced structure -/

/-- The produced structure. -/
abbrev Out (A : Type) [Language.wtile.Structure A] [LinearOrder A] : Type := I.MapRel A

theorem condD_of (e : Out A) : condD e.1.1 e.1.2 := (realize_domF e.1.1 id).mp e.2

theorem idx_iff (e : Out A) : Idx e ↔ e.1.1.isIdx := by
  show (if (e.1.1).isIdx then ⊤ else ⊥ : Lw.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]
theorem num_iff (e : Out A) : Num e ↔ e.1.1.isNum := by
  show (if (e.1.1).isNum then ⊤ else ⊥ : Lw.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]
theorem qatom_iff (e : Out A) : QAtom e ↔ e.1.1.isQA := by
  show (if (e.1.1).isQA then ⊤ else ⊥ : Lw.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]
theorem catom_iff (e : Out A) : CAtom e ↔ e.1.1.isCA := by
  show (if (e.1.1).isCA then ⊤ else ⊥ : Lw.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]
theorem ex_iff (e : Out A) : Ex e ↔ e.1.1.isEx := by
  show (if (e.1.1).isEx then ⊤ else ⊥ : Lw.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]
theorem fct_iff (e : Out A) : Fct e ↔ e.1.1.isFct := by
  show (if (e.1.1).isFct then ⊤ else ⊥ : Lw.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem lt_iff (a b : Out A) : Lt a b ↔ LtS a.1.1 a.1.2 b.1.1 b.1.2 := by
  show (ltRF (a.1.1) (b.1.1)).Realize (fun p => (![a, b] p.1).1.2 p.2) ↔ _
  rw [realize_ltRF]; rfl
theorem bit_iff (a b : Out A) : Bit a b ↔ BitS a.1.1 a.1.2 b.1.1 b.1.2 := by
  show (bitRF (a.1.1) (b.1.1)).Realize (fun p => (![a, b] p.1).1.2 p.2) ↔ _
  rw [realize_bitRF]; rfl
theorem rel_iff (a b : Out A) : Rel a b ↔ RelS a.1.1 a.1.2 b.1.1 b.1.2 := by
  show (relRF (a.1.1) (b.1.1)).Realize (fun p => (![a, b] p.1).1.2 p.2) ↔ _
  rw [realize_relRF]; rfl
theorem arg_iff (a b c : Out A) : Arg a b c ↔ ArgS a.1.1 a.1.2 b.1.1 c.1.1 c.1.2 := by
  show (argRF (a.1.1) (b.1.1) (c.1.1)).Realize (fun p => (![a, b, c] p.1).1.2 p.2) ↔ _
  rw [realize_argRF]; rfl
theorem factOf_iff (a b : Out A) : FactOf a b ↔ FactOfS a.1.1 a.1.2 b.1.1 b.1.2 := by
  show (if (a.1.1).isFct ∧ b.1.1 = .ex then eqF (0, 0) (1, 0) else ⊥ : Lw.Formula _).Realize
    (fun p => (![a, b] p.1).1.2 p.2) ↔ _
  unfold FactOfS
  split_ifs with h
  · simp [h]
  · simp only [Formula.realize_bot, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1⟩
theorem qhead_iff (a b : Out A) : ¬QHead a b := by
  show ¬(⊥ : Lw.Formula _).Realize _
  simp
theorem chead_iff (a b : Out A) : ¬CHead a b := by
  show ¬(⊥ : Lw.Formula _).Realize _
  simp
theorem tup_iff (a b c : Out A) : ¬Tup a b c := by
  show ¬(⊥ : Lw.Formula _).Realize _
  simp

end HInterp
