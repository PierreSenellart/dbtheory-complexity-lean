import Proof.MemSem

/-!
# Membership: the expansion, and the `Σ₁` kernel read over it
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The singleton assignment of an element. -/
def sgA {A : Type} (u : A) : xBlock.Assignment A :=
  fun _ w => (show Fin 2 → A from w) 0 = u ∧ (show Fin 2 → A from w) 1 = u

theorem rr_sgA {A : Type} (u x y : A) : Rr (sgA u) x y ↔ (x = u ∧ y = u) := Iff.rfl

/-- **The expansion.** -/
noncomputable def xExp : ExpExpansion Spec.L where
  Tag := XT
  B := xBlock
  E := Proof.XL
  dom := domX
  relSentence := relS
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨u⟩ := ‹Nonempty A›
    exact ⟨.s, sgA u, (realize_domS (sgA u)).mpr ⟨u, fun x y => rr_sgA u x y⟩⟩

/-! ### The kernel -/

/-- The symbols of the expanded vocabulary. -/
abbrev rBad : Proof.XL.Relations 1 := XRel.bad
abbrev rIsC : Proof.XL.Relations 1 := XRel.isC
abbrev rArgOf : Proof.XL.Relations 3 := XRel.argOf
abbrev rTupOf : Proof.XL.Relations 2 := XRel.tupOf
abbrev rEqv : Proof.XL.Relations 2 := XRel.eqv
abbrev rNb : Proof.XL.Relations 1 := XRel.nb
abbrev rFact : Proof.XL.Relations 3 := XRel.fact
abbrev rArgAt : Proof.XL.Relations 3 := XRel.argAt
abbrev rTupAt : Proof.XL.Relations 3 := XRel.tupAt
abbrev rSamev : Proof.XL.Relations 2 := XRel.samev


/-- The vocabulary of the kernel: the expanded vocabulary and the guessed relation. -/
abbrev KL : FirstOrder.Language.{0, 0} := Proof.XL.sum xBlock.lang

section KernelF

variable {γ : Type}

abbrev xs1 (r : Proof.XL.Relations 1) : KL.Relations 1 := Sum.inl r
abbrev xs2 (r : Proof.XL.Relations 2) : KL.Relations 2 := Sum.inl r
abbrev xs3 (r : Proof.XL.Relations 3) : KL.Relations 3 := Sum.inl r
abbrev hs : KL.Relations 2 := Sum.inr xSym

noncomputable def x1F (r : Proof.XL.Relations 1) (x : γ) : KL.Formula γ :=
  Relations.formula₁ (xs1 r) (Term.var x)
noncomputable def x2F (r : Proof.XL.Relations 2) (x y : γ) : KL.Formula γ :=
  Relations.formula₂ (xs2 r) (Term.var x) (Term.var y)
noncomputable def x3F (r : Proof.XL.Relations 3) (x y z : γ) : KL.Formula γ :=
  Relations.formula (xs3 r) ![Term.var x, Term.var y, Term.var z]
noncomputable def hF (x y : γ) : KL.Formula γ := Relations.formula₂ hs (Term.var x) (Term.var y)

/-- Product safety. -/
noncomputable def safeF : KL.Sentence :=
  fo% ∀ f, ∀ s, (x2F rTupOf)⟨f, s⟩ → ∃ c, ∃ f', ∃ s', (x3F rArgOf)⟨f', c, s'⟩ ∧ (x2F rEqv)⟨f, f'⟩

/-- The guess is defined on the product elements that matter. -/
noncomputable def funcF : KL.Sentence :=
  fo% ∀ f, ((∃ c, ∃ s, (x3F rArgOf)⟨f, c, s⟩) ∨ (∃ s, (x2F rTupOf)⟨f, s⟩)) → ∃ so, hF⟨f, so⟩

/-- The guess is consistent. -/
noncomputable def consF : KL.Sentence :=
  fo% ∀ f, ∀ f', ∀ so, ∀ so', hF⟨f, so⟩ ∧ hF⟨f', so'⟩ ∧ (x2F rEqv)⟨f, f'⟩ →
    (x2F rSamev)⟨so, so'⟩

/-- Every product fact goes to a fact of `sb`. -/
noncomputable def factsF (sb : γ) : KL.Formula γ :=
  fo%[sb] ∀ c, (x1F rIsC)⟨c⟩ → ∃ sa, (x3F rFact)⟨c, sb, sa⟩ ∧
    ∀ f, ∀ sp, ∀ so, (x3F rArgOf)⟨f, c, sp⟩ ∧ hF⟨f, so⟩ →
      ∃ so', (x3F rArgAt)⟨so', sa, sp⟩ ∧ (x2F rSamev)⟨so, so'⟩

/-- The product tuple goes to the tuple of `sb`. -/
noncomputable def tupleF (sb : γ) : KL.Formula γ :=
  fo%[sb] ∀ f, ∀ sp, ∀ so, (x2F rTupOf)⟨f, sp⟩ ∧ hF⟨f, so⟩ →
    ∃ so', (x3F rTupAt)⟨so', sb, sp⟩ ∧ (x2F rSamev)⟨so, so'⟩

/-- Some element witnesses `bad`. -/
noncomputable def badF : KL.Sentence :=
  (show KL.Formula (Empty ⊕ Fin 1) from x1F rBad (Sum.inr 0)).iExs (Fin 1)

/-- A homomorphism to some negative block. -/
noncomputable def homF : KL.Sentence :=
  (show KL.Formula (Empty ⊕ Fin 1) from
    x1F rNb (Sum.inr 0) ⊓ (funcF.relabel Sum.inl ⊓ (consF.relabel Sum.inl ⊓
      (factsF (Sum.inr 0) ⊓ tupleF (Sum.inr 0))))).iExs (Fin 1)

/-- **The kernel.** -/
noncomputable def kernel : KL.Sentence := badF ⊔ (∼safeF ⊔ homF)

end KernelF

/-- **The `Σ₁` problem over the expansion.** -/
noncomputable def memQ : DecisionProblem Proof.XL where
  Holds := fun M _ => SORealize Proof.XL M [xBlock] kernel true
  iso_invariant := fun e => sorealize_iso e _ _ _

end Proof
