import Proof.MemKernel

/-!
# Membership: what the kernel says over the expansion
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

/-- The expanded structure, at its own vocabulary. -/
@[instance_reducible]
noncomputable def xStr : Proof.XL.Structure (xExp.Map A) := xExp.mapStructure A

attribute [local instance] xStr

/-- The expanded universe. -/
abbrev XM (A : Type) [Spec.L.Structure A] [LinearOrder A] := xExp.Map A

theorem rm {n : ℕ} (r : Proof.XL.Relations n) (xs : Fin n → XM A) :
    RelMap r xs ↔ @Sentence.Realize _ A (repStr fun i => (xs i).1.2)
      (relS r fun i => (xs i).1.1) := Iff.rfl

section RelS

variable (τ1 : Fin 1 → XT) (τ2 : Fin 2 → XT) (τ3 : Fin 3 → XT)
  (ρ1 : Fin 1 → xBlock.Assignment A) (ρ2 : Fin 2 → xBlock.Assignment A)
  (ρ3 : Fin 3 → xBlock.Assignment A)

theorem rs_bad : @Sentence.Realize _ A (repStr ρ1) (relS rBad τ1) ↔
    τ1 0 = .s ∧ (¬WF A ∨ ¬WFMs A) := by
  simp only [relS]; split_ifs with h
  · rw [realize_badS]; simp [h]
  · simp [h, Sentence.Realize]

theorem rs_isC : @Sentence.Realize _ A (repStr ρ1) (relS rIsC τ1) ↔ τ1 0 = .c := by
  simp only [relS]; split_ifs with h
  · simp [h, Sentence.Realize]
  · simp [h, Sentence.Realize]

theorem rs_argOf : @Sentence.Realize _ A (repStr ρ3) (relS rArgOf τ3) ↔
    (τ3 0 = .v ∧ τ3 1 = .c ∧ τ3 2 = .s) ∧ ArgOfP (ρ3 0) (ρ3 1) (ρ3 2) := by
  simp only [relS]; split_ifs with h
  · rw [realize_argOfS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_tupOf : @Sentence.Realize _ A (repStr ρ2) (relS rTupOf τ2) ↔
    (τ2 0 = .v ∧ τ2 1 = .s) ∧ TupOfP (ρ2 0) (ρ2 1) := by
  simp only [relS]; split_ifs with h
  · rw [realize_tupOfS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_eqv : @Sentence.Realize _ A (repStr ρ2) (relS rEqv τ2) ↔
    (τ2 0 = .v ∧ τ2 1 = .v) ∧ EqvP (ρ2 0) (ρ2 1) := by
  simp only [relS]; split_ifs with h
  · rw [realize_eqvS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_nb : @Sentence.Realize _ A (repStr ρ1) (relS rNb τ1) ↔ τ1 0 = .s ∧ NbP (ρ1 0) := by
  simp only [relS]; split_ifs with h
  · rw [realize_nbS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_fact : @Sentence.Realize _ A (repStr ρ3) (relS rFact τ3) ↔
    (τ3 0 = .c ∧ τ3 1 = .s ∧ τ3 2 = .s) ∧ FactP (ρ3 0) (ρ3 1) (ρ3 2) := by
  simp only [relS]; split_ifs with h
  · rw [realize_factS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_argAt : @Sentence.Realize _ A (repStr ρ3) (relS rArgAt τ3) ↔
    (τ3 0 = .s ∧ τ3 1 = .s ∧ τ3 2 = .s) ∧ ArgAtP (ρ3 0) (ρ3 1) (ρ3 2) := by
  simp only [relS]; split_ifs with h
  · rw [realize_argAtS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_tupAt : @Sentence.Realize _ A (repStr ρ3) (relS rTupAt τ3) ↔
    (τ3 0 = .s ∧ τ3 1 = .s ∧ τ3 2 = .s) ∧ TupAtP (ρ3 0) (ρ3 1) (ρ3 2) := by
  simp only [relS]; split_ifs with h
  · rw [realize_tupAtS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

theorem rs_samev : @Sentence.Realize _ A (repStr ρ2) (relS rSamev τ2) ↔
    (τ2 0 = .s ∧ τ2 1 = .s) ∧ SamevP (ρ2 0) (ρ2 1) := by
  simp only [relS]; split_ifs with h
  · rw [realize_samevS]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Sentence.Realize, Formula.realize_bot, false_iff]; exact fun h' => h h'.1

end RelS

theorem rm_bad (x : XM A) : RelMap rBad ![x] ↔ x.1.1 = .s ∧ (¬WF A ∨ ¬WFMs A) :=
  (rm _ _).trans (rs_bad _ _)
theorem rm_isC (x : XM A) : RelMap rIsC ![x] ↔ x.1.1 = .c := (rm _ _).trans (rs_isC _ _)
theorem rm_argOf (f c s : XM A) : RelMap rArgOf ![f, c, s] ↔
    (f.1.1 = .v ∧ c.1.1 = .c ∧ s.1.1 = .s) ∧ ArgOfP f.1.2 c.1.2 s.1.2 :=
  (rm _ _).trans (rs_argOf _ _)
theorem rm_tupOf (f s : XM A) : RelMap rTupOf ![f, s] ↔
    (f.1.1 = .v ∧ s.1.1 = .s) ∧ TupOfP f.1.2 s.1.2 := (rm _ _).trans (rs_tupOf _ _)
theorem rm_eqv (f f' : XM A) : RelMap rEqv ![f, f'] ↔
    (f.1.1 = .v ∧ f'.1.1 = .v) ∧ EqvP f.1.2 f'.1.2 := (rm _ _).trans (rs_eqv _ _)
theorem rm_nb (s : XM A) : RelMap rNb ![s] ↔ s.1.1 = .s ∧ NbP s.1.2 := (rm _ _).trans (rs_nb _ _)
theorem rm_fact (c sb sa : XM A) : RelMap rFact ![c, sb, sa] ↔
    (c.1.1 = .c ∧ sb.1.1 = .s ∧ sa.1.1 = .s) ∧ FactP c.1.2 sb.1.2 sa.1.2 :=
  (rm _ _).trans (rs_fact _ _)
theorem rm_argAt (so sa sp : XM A) : RelMap rArgAt ![so, sa, sp] ↔
    (so.1.1 = .s ∧ sa.1.1 = .s ∧ sp.1.1 = .s) ∧ ArgAtP so.1.2 sa.1.2 sp.1.2 :=
  (rm _ _).trans (rs_argAt _ _)
theorem rm_tupAt (so sb sp : XM A) : RelMap rTupAt ![so, sb, sp] ↔
    (so.1.1 = .s ∧ sb.1.1 = .s ∧ sp.1.1 = .s) ∧ TupAtP so.1.2 sb.1.2 sp.1.2 :=
  (rm _ _).trans (rs_tupAt _ _)
theorem rm_samev (so so' : XM A) : RelMap rSamev ![so, so'] ↔
    (so.1.1 = .s ∧ so'.1.1 = .s) ∧ SamevP so.1.2 so'.1.2 := (rm _ _).trans (rs_samev _ _)

/-! ### The kernel -/

variable (ρH : xBlock.Assignment (XM A))

/-- The structure of the kernel. -/
noncomputable abbrev kStr : KL.Structure (XM A) := @sumStructure _ _ (XM A) xStr (xBlock.structure ρH)

section KR

variable {γ : Type} {v : γ → XM A}

theorem realize_x1F (r : Proof.XL.Relations 1) (x : γ) :
    @Formula.Realize _ _ (kStr ρH) _ (x1F r x) v ↔ RelMap r ![v x] := by
  let := kStr ρH
  rw [x1F, Formula.realize_rel₁, Term.realize_var]; rfl

theorem realize_x2F (r : Proof.XL.Relations 2) (x y : γ) :
    @Formula.Realize _ _ (kStr ρH) _ (x2F r x y) v ↔ RelMap r ![v x, v y] := by
  let := kStr ρH
  rw [x2F, Formula.realize_rel₂, Term.realize_var, Term.realize_var]; rfl

theorem realize_x3F (r : Proof.XL.Relations 3) (x y z : γ) :
    @Formula.Realize _ _ (kStr ρH) _ (x3F r x y z) v ↔ RelMap r ![v x, v y, v z] := by
  let := kStr ρH
  rw [x3F, realize_rel₃]; rfl

theorem realize_hF (x y : γ) :
    @Formula.Realize _ _ (kStr ρH) _ (hF x y) v ↔ Rr ρH (v x) (v y) := by
  let := kStr ρH
  rw [hF, Formula.realize_rel₂, Term.realize_var, Term.realize_var]
  exact relMap_xSym ρH _ _

end KR

/-- The kernel, read. -/
def KernelP : Prop :=
  (∃ s : XM A, RelMap rBad ![s]) ∨
  (¬∀ f s : XM A, RelMap rTupOf ![f, s] →
      ∃ c f' s', RelMap rArgOf ![f', c, s'] ∧
        RelMap rEqv ![f, f']) ∨
  (∃ sb : XM A, RelMap rNb ![sb] ∧
    (∀ f : XM A, ((∃ c s, RelMap rArgOf ![f, c, s]) ∨
      (∃ s, RelMap rTupOf ![f, s])) → ∃ so, Rr ρH f so) ∧
    (∀ f f' so so' : XM A, Rr ρH f so ∧ Rr ρH f' so' ∧ RelMap rEqv ![f, f'] →
      RelMap rSamev ![so, so']) ∧
    (∀ c : XM A, RelMap rIsC ![c] →
      ∃ sa, RelMap rFact ![c, sb, sa] ∧
        ∀ f sp so, RelMap rArgOf ![f, c, sp] ∧ Rr ρH f so →
          ∃ so', RelMap rArgAt ![so', sa, sp] ∧
            RelMap rSamev ![so, so']) ∧
    (∀ f sp so : XM A, RelMap rTupOf ![f, sp] ∧ Rr ρH f so →
      ∃ so', RelMap rTupAt ![so', sb, sp] ∧
        RelMap rSamev ![so, so']))

theorem realize_kernel : @Sentence.Realize _ _ (kStr ρH) kernel ↔ KernelP ρH := by
  let := kStr ρH
  simp only [kernel, badF, homF, safeF, funcF, consF, factsF, tupleF, Sentence.Realize,
    Formula.realize_sup, Formula.realize_not, Formula.realize_inf, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
    realize_x1F, realize_x2F, realize_x3F, realize_hF,
    forall_fin_one'', exists_fin_one'', Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  rfl

end

end Proof
