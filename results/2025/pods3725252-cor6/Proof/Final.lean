import Proof.Member
import Proof.Hardness

/-!
# Corollary 6: MCS Counting is `#P`-complete, even on binary strings

Membership: the witnesses of `MCSProof.kernel` on a well-formed structure are in
bijection with its maximal common subsequences. Hardness:
`MCSProof.mcs_oneCallHard`.
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity

/-- The assignments of the block, as triples of relations. -/
def assignEquiv (A : Type) :
    KB.Assignment A ≃ (A → Prop) × (A → A → Prop) × (A → A → Prop) where
  toFun ρ := (fun x => ρ none (fun _ => x), fun x y => ρ (some true) ![x, y],
    fun x y => ρ (some false) ![x, y])
  invFun t := fun i => match i with
    | none => fun w => t.1 (w 0)
    | some true => fun w => t.2.1 (w 0) (w 1)
    | some false => fun w => t.2.2 (w 0) (w 1)
  left_inv ρ := by
    funext i w
    rcases i with _ | _ | _
    · exact congrArg (ρ none) (funext fun j => congrArg w (Subsingleton.elim _ _))
    · exact congrArg (ρ (some false)) (funext fun j => by fin_cases j <;> rfl)
    · exact congrArg (ρ (some true)) (funext fun j => by fin_cases j <;> rfl)
  right_inv t := rfl

theorem realize_kernel_assign {A : Type} [Spec.L.Structure A] [LinearOrder A]
    (ρ : KB.Assignment A) :
    (@Sentence.Realize KL A (@sumStructure _ _ A _ (KB.structure ρ)) kernel) ↔
      KSem (assignEquiv A ρ).1 (assignEquiv A ρ).2.1 (assignEquiv A ρ).2.2 := by
  let := KB.structure ρ
  rw [realize_kernel]
  have hP : (aP : A → Prop) = (assignEquiv A ρ).1 := funext fun x => by
    show ρ none _ = ρ none _
    congr 1
    funext j
    have : Fin.cast rfl j = (0 : Fin 1) := Subsingleton.elim _ _
    rw [this]
    rfl
  have hF : (aF : A → A → Prop) = (assignEquiv A ρ).2.1 := funext fun x => funext fun y => by
    show ρ (some true) _ = ρ (some true) _
    rfl
  have hG : (aG : A → A → Prop) = (assignEquiv A ρ).2.2 := funext fun x => funext fun y => by
    show ρ (some false) _ = ρ (some false) _
    rfl
  rw [hP, hF, hG]
  exact Iff.rfl

theorem exists_firstDl {A : Type} [Spec.L.Structure A] [Finite A] [Nonempty A]
    (hwf : Spec.IsWF A) : ∃ s₀ : A, FirstDlR Spec.Le Spec.Delim s₀ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hd : ∃ d : A, Spec.Delim d := by
    by_cases ha : Spec.Delim a
    · exact ⟨a, ha⟩
    · obtain ⟨y, hy, -⟩ := hwf.2.1 a ha
      exact ⟨y, hy⟩
  obtain ⟨m, hm, hmin⟩ := exists_min (slo hwf) hd
  refine ⟨m, hm, fun t ht => ?_⟩
  by_contra hle
  have htm : Spec.Le t m := (hwf.1.2.2.2 m t).resolve_left hle
  have hne : t ≠ m := fun e => hle (e ▸ hwf.1.1 t)
  exact hmin t ht ⟨htm, hne⟩

/-- **MCS Counting on binary strings is in `#P`.** -/
theorem mcs_mem_sharpP : Spec.problem.restrict Spec.wfSentence ∈ SharpP := by
  show SharpPDefinable _
  refine ⟨KB, kernel ⊓ kernelLift KB Spec.wfSentence, fun A _ _ _ _ => ?_⟩
  unfold witnessCount
  by_cases hw : A ⊨ Spec.wfSentence
  · rw [CountingProblem.restrict_of_realize _ _ _ hw]
    have hwf := Spec.realize_wfSentence.mp hw
    obtain ⟨s₀, hs₀⟩ := exists_firstDl hwf
    show Set.ncard _ = _
    rw [← Nat.card_coe_set_eq]
    symm
    have e1 : {ρ : KB.Assignment A // @Sentence.Realize KL A
        (@sumStructure _ _ A _ (KB.structure ρ)) (kernel ⊓ kernelLift KB Spec.wfSentence)} ≃
        {t : (A → Prop) × (A → A → Prop) × (A → A → Prop) // KSem t.1 t.2.1 t.2.2} :=
      Equiv.subtypeEquiv (assignEquiv A) fun ρ => by
        let := KB.structure ρ
        rw [Sentence.Realize, Formula.realize_inf, ← Sentence.Realize, ← Sentence.Realize,
          realize_kernelLift KB Spec.wfSentence A ρ, realize_kernel_assign]
        exact and_iff_left hw
    have e2 : {t : (A → Prop) × (A → A → Prop) × (A → A → Prop) // KSem t.1 t.2.1 t.2.2} ≃
        {X : Problem.BinString // Spec.IsMCSOf A X} :=
      Equiv.ofBijective (fun t => ⟨(sortedL t.1.1).map ltrS, (ksem_imp hwf hs₀ t.2).1⟩)
        ⟨fun t t' h => by
          have h' : (sortedL t.1.1).map ltrS = (sortedL t'.1.1).map ltrS := congrArg Subtype.val h
          obtain ⟨-, h1, h2, h3⟩ := ksem_imp hwf hs₀ t.2
          obtain ⟨-, h1', h2', h3'⟩ := ksem_imp hwf hs₀ t'.2
          rw [h'] at h1 h2 h3
          exact Subtype.ext (Prod.ext (h1.trans h1'.symm) (Prod.ext (h2.trans h2'.symm)
            (h3.trans h3'.symm))),
        fun X => ⟨⟨(WP s₀ X.1, WF s₀ X.1, WG s₀ X.1), (mcs_imp hwf hs₀ X.2).1⟩,
          Subtype.ext (mcs_imp hwf hs₀ X.2).2⟩⟩
    exact Nat.card_congr (e1.trans e2)
  · rw [CountingProblem.restrict_of_not_realize _ _ _ hw]
    symm
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨ρ, hρ⟩
    let := KB.structure ρ
    rw [Sentence.Realize, Formula.realize_inf, ← Sentence.Realize, ← Sentence.Realize,
      realize_kernelLift KB Spec.wfSentence A ρ] at hρ
    exact hw hρ.2

end MCSProof

/-- **Corollary 6**: MCS Counting is `#P`-complete, even on binary strings. -/
theorem MCSProof.main : MainStatement :=
  DescriptiveComplexity.CountingClass.OneCallComplete.of_mem MCSProof.mcs_mem_sharpP
    MCSProof.mcs_oneCallHard
