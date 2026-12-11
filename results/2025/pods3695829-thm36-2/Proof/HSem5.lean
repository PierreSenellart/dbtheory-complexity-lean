import Proof.HSem4

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem binNum_single {B : Type} (Le : B → B → Prop) (Posn b : B → Prop) (x0 : B)
    (h : ∀ x, Posn x ∧ b x ↔ x = x0) : binNum Le Posn b = 2 ^ bitRank Le Posn x0 := by
  have : {p | Posn p ∧ b p} = ({x0} : Set B) := by ext x; simp [h x]
  rw [binNum, this, finsum_mem_singleton]

instance instFiniteOut [Finite A] : Finite (Out A) := RelFOInterpretation.mapRel_finite _ _

section PosBin

variable [Finite A] (hwf : QsatWf A) (m : A) (hm : ∀ y, m ≤ y)
include hwf hm

theorem rank_pB : bitRank (LeRel qH) (IsPos qH) (pB (A := A) m hm) = 0 := by
  unfold bitRank
  rw [Set.ncard_eq_zero (hs := Set.toFinite _)]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hle hne
  rw [leRel_iff] at hle
  rcases hle with ⟨h, -⟩ | ⟨-, h, -⟩
  · exact hne (pB_unique m hm h)
  · simp [pB, mkOut, tg] at h

theorem rank_pU (u : A) (hu : Univ u) :
    bitRank (LeRel qH) (IsPos qH) (pU u hu : Out A) = 1 + Set.ncard {u' | Univ u' ∧ QPrec u' u} := by
  unfold bitRank
  have hset : {q : Out A | IsPos qH q ∧ LeRel qH q (pU u hu) ∧ q ≠ pU u hu} =
      insert (pB m hm) {q : Out A | tg q = .posU ∧ QPrec (co q 0) u} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, isPos_iff, leRel_iff]
    have htu : tg (pU u hu : Out A) = .posU := rfl
    have hcu : co (pU u hu : Out A) 0 = u := rfl
    rw [htu, hcu]
    constructor
    · rintro ⟨-, h, hne⟩
      rcases h with ⟨h1, -⟩ | ⟨h1, -, h2 | h2⟩
      · exact Or.inl (pB_unique m hm h1)
      · exact absurd ((pU_eq h1).trans (by simp only [h2])) hne
      · exact Or.inr ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · refine ⟨Or.inl rfl, Or.inl ⟨rfl, Or.inr rfl⟩, fun h => ?_⟩
        have := congrArg (fun q : Out A => tg q) h
        simp [pB, pU, mkOut, tg] at this
      · refine ⟨Or.inr h1, Or.inr ⟨h1, rfl, Or.inr h2⟩, fun he => ?_⟩
        rw [he, hcu] at h2
        exact hwf.irrefl u h2
  rw [hset, Set.ncard_insert_of_notMem]
  · have himg : {q : Out A | tg q = .posU ∧ QPrec (co q 0) u} =
        (fun u' => (pU u'.1 u'.2.1 : Out A)) '' {u' : {u' : A // Univ u' ∧ QPrec u' u} | True} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_image, true_and, Subtype.exists]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨co q 0, ⟨coord_univ q h1, h2⟩, (pU_eq h1).symm⟩
      · rintro ⟨u', ⟨hu', h2⟩, rfl⟩
        exact ⟨rfl, h2⟩
    rw [himg, Set.ncard_image_of_injective]
    · rw [add_comm]
      congr 1
      rw [Set.setOf_true, Set.ncard_univ]
      exact Nat.card_coe_set_eq {u' : A | Univ u' ∧ QPrec u' u}
    · intro a b h
      have := congrArg (fun q : Out A => co q 0) h
      exact Subtype.ext this
  · simp only [Set.mem_ofPred_eq, not_and]
    intro h; simp [pB, mkOut, tg] at h

end PosBin

end Hard
