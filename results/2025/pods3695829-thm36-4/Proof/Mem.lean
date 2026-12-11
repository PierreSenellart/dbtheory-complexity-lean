import Proof.MemKernel4
import Proof.MemComp5

/-!
# `WhyMultiplicity_UN[Q]` is in NP

The kernel is the conjunction of the clauses; it holds in a structure expanded by an
assignment of the block exactly when the assignment is a certificate. A certificate exists
exactly on the well-formed yes-instances: one direction unfolds the certificate into an
unambiguous proof tree (`ProofDC.Mem.sound`), the other compresses an unambiguous proof
tree into a certificate (`ProofDC.Mem.cert_rhoC`).
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable (q : Param)

/-- The first-order kernel. -/
noncomputable def kernel : (Lk q).Sentence :=
  kValid q ⊓ (kLin q ⊓ (kTupEx q ⊓ (kTupUniq q ⊓ (kTupDom q ⊓ (kBag q ⊓ (kRkEx q ⊓
    (kRkUniq q ⊓ (kRkBij q ⊓ (kAccBase q ⊓ (kAccStep q ⊓ (kRoot q ⊓ (kReach q ⊓
    (kChDom q ⊓ (kChFact q ⊓ (kChReach q ⊓ (kChBefore q ⊓ (kTrans q ⊓ (kIrrefl q ⊓
    (kPsBase q ⊓ (kPsStep q ⊓ kPsLast q))))))))))))))))))))

variable {q}

theorem realize_kernel {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) :
    @Sentence.Realize _ A (expS ρ) (kernel q) ↔ Cert ρ := by
  letI := expS ρ
  unfold Sentence.Realize
  simp only [kernel, Formula.realize_inf, realize_kValid, realize_kLin, realize_kTupEx,
    realize_kTupUniq, realize_kTupDom, realize_kBag, realize_kRkEx, realize_kRkUniq,
    realize_kRkBij, realize_kAccBase, realize_kAccStep, realize_kRoot, realize_kReach,
    realize_kChDom, realize_kChFact, realize_kChReach, realize_kChBefore, realize_kTrans,
    realize_kIrrefl, realize_kPsBase, realize_kPsStep, realize_kPsLast]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩

/-- **Membership in NP**, for every query: an existential second-order definition. -/
theorem mem_NP (q : Param) : (wellFormed q ⊓ problem q) ∈ NP := by
  show SigmaSODefinable 1 _
  refine ⟨[blk q], rfl, kernel q, fun A _ _ _ => ?_⟩
  change _ ↔ ∃ ρ : (blk q).Assignment A, @Sentence.Realize _ A (expS ρ) (kernel q)
  simp only [realize_kernel]
  classical
  letI : Fintype A := Fintype.ofFinite A
  let ν : A → ℕ := fun a => (Fintype.equivFin A a : ℕ)
  have hν : Function.Injective ν := fun a b h => (Fintype.equivFin A).injective (Fin.ext h)
  rw [DecisionProblem.min_holds, wellFormed_iff, problem_iff_readG A ν hν]
  constructor
  · rintro ⟨hwf, hval, T, hT, hbag⟩
    exact ⟨rhoC (q := q) T ν, cert_rhoC hT hν hbag hval hwf⟩
  · rintro ⟨ρ, hc⟩
    exact ⟨hc.valid, sound ν hν hc⟩

end ProofDC.Mem
