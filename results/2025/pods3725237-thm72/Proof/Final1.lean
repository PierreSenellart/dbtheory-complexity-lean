import Proof.Rels
import Proof.Rep
import Proof.Image

/-!
# The output structure: well-formedness and the instance it represents
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] (m : A) (hm : ∀ a : A, m ≤ a)

omit [Language.wtile.Structure A] [LinearOrder A] in
theorem rkL_inj {l1 l2 : LTg} (h : rkL l1 = rkL l2) : l1 = l2 := by
  cases l1 <;> cases l2 <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> simp_all [rkL]

theorem before_irrefl (x : Out A) : ¬CVBefore x x := by
  rw [before_iff]
  rintro ⟨l1, l2, h1, h2, h | ⟨-, h⟩⟩
  · rw [h1] at h2; cases h2; omega
  · exact lt_irrefl _ h

theorem before_trans (x y z : Out A) (h1 : CVBefore x y) (h2 : CVBefore y z) : CVBefore x z := by
  rw [before_iff] at h1 h2 ⊢
  obtain ⟨l1, l2, e1, e2, h⟩ := h1
  obtain ⟨l2', l3, e2', e3, h'⟩ := h2
  rw [e2] at e2'; cases e2'
  refine ⟨l1, l3, e1, e3, ?_⟩
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
  · exact Or.inl (by omega)
  · exact Or.inl h
  · exact Or.inl h'
  · exact Or.inr ⟨rfl, lt_trans h h'⟩

include hm

theorem before_total (x y : Out A) (hx : CVLetter x) (hy : CVLetter y) :
    x = y ∨ CVBefore x y ∨ CVBefore y x := by
  rw [before_iff, before_iff]
  obtain ⟨l1, -, rfl⟩ := (letter_iff m hm x).mp hx
  obtain ⟨l2, -, rfl⟩ := (letter_iff m hm y).mp hy
  rcases lt_trichotomy (rkL (ltT (lam m l1).1)) (rkL (ltT (lam m l2).1)) with h | h | h
  · exact Or.inr (Or.inl ⟨_, _, tag_lam m l1, tag_lam m l2, Or.inl h⟩)
  · have ht := rkL_inj h
    rcases lt_trichotomy (lam m l1).2 (lam m l2).2 with h' | h' | h'
    · exact Or.inr (Or.inl ⟨_, _, tag_lam m l1, tag_lam m l2, Or.inr ⟨ht, h'⟩⟩)
    · left
      have e1 := tag_lam m l1
      have e2 := tag_lam m l2
      rw [ht] at e1
      congr 1
      exact Prod.ext (e1.trans e2.symm) h'
    · exact Or.inr (Or.inr ⟨_, _, tag_lam m l2, tag_lam m l1, Or.inr ⟨ht.symm, h'⟩⟩)
  · exact Or.inr (Or.inr ⟨_, _, tag_lam m l2, tag_lam m l1, Or.inl h⟩)

theorem goodShape_out [Fintype (Out A)] [Nonempty (Out A)] :
    GoodShape (mk (.disj, m) : Out A) where
  disj := disj_iff m hm
  noPos p := not_posOf m hm p _
  bnd := by
    refine natCard_eq_of_bij _ ![mk (.bnd false, m), mk (.bnd true, m)] ?_ fun x => ?_
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | (have := congrArg Prod.fst h; simp [mk] at this)
    · rw [bnd_iff m hm]
      constructor
      · rintro ⟨b, rfl⟩
        cases b
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
  ar := by
    refine natCard_eq_of_bij _ (Fin.elim0 : Fin 0 → Out A) (fun a => a.elim0) fun x => ?_
    exact ⟨fun h => absurd h (not_ar m hm x), fun ⟨i, _⟩ => i.elim0⟩
  src α hα := by
    obtain ⟨-, a, pa, rfl, hp⟩ := (atomOf_iff m hm α _).mp hα
    exact ⟨_, (src_iff m hm a pa _).mpr ⟨hp, rfl⟩, fun y hy => ((src_iff m hm a pa y).mp hy).2⟩
  tgt α hα := by
    obtain ⟨-, a, pa, rfl, hp⟩ := (atomOf_iff m hm α _).mp hα
    exact ⟨_, (tgt_iff m hm a pa _).mpr ⟨hp, rfl⟩, fun y hy => ((tgt_iff m hm a pa y).mp hy).2⟩

theorem represents_out [Fintype (Out A)] [Nonempty (Out A)] :
    Represents (Out A) (inst (nL (Out A)) (gammaOf (mk (.disj, m) : Out A))) :=
  represents_gammaOf (goodShape_out m hm)

theorem wfProp_out [Fintype (Out A)] [Nonempty (Out A)] : WFProp (Out A) := by
  obtain ⟨h4, h5, h6, h7⟩ := wf_of_represents (represents_out m hm)
  exact ⟨before_irrefl, before_trans, before_total m hm, h4, h5, h6, h7⟩

end VM
