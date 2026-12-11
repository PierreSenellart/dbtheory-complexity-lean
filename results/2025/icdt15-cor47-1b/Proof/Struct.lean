import Proof.Member

/-!
# Membership in coNP

A well-formed finite structure is isomorphic to the canonical structure of its word, so the
kernel of `Proof.Member`, together with the negation of well-formedness, defines the
complement of `Spec.wellFormed b ⊓ Spec.problem b` by a `Σ₁` sentence.
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

section Iso

variable {A : Type} [lang.Structure A] [Fintype A]

theorem rank_lt_card (hirr : ∀ x : A, ¬ Lt x x) (x : A) : rank (Lt (A := A)) x < Fintype.card A := by
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨x, Finset.mem_univ _, ?_⟩
  simp [hirr x]

theorem rank_lt_rank (htr : ∀ x y z : A, Lt x y → Lt y z → Lt x z) (hirr : ∀ x : A, ¬ Lt x x)
    {x y : A} (h : Lt x y) : rank (Lt (A := A)) x < rank (Lt (A := A)) y := by
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact htr z x y hz h
  · simp [h]
  · simp [hirr x]

/-- A well-formed finite structure is isomorphic to the canonical structure of its word. -/
theorem exists_equiv (hirr : ∀ x : A, ¬ Lt x x) (htr : ∀ x y z : A, Lt x y → Lt y z → Lt x z)
    (htot : ∀ x y : A, Lt x y ∨ x = y ∨ Lt y x) (hex : ∀ x : A, ∃ c, Has c x)
    (huniq : ∀ (x : A) (c d : Letter), Has c x → Has d x → c = d) :
    Nonempty (@Language.Equiv lang A (Fin (word A).length) _ (canonStr (word A))) := by
  letI := canonStr (word A)
  have hw : word A = wordOf (Lt (A := A)) (Has (A := A)) := word_eq A
  have hlen : (word A).length = Fintype.card A := by rw [hw, wordOf]; simp
  have hlt : ∀ x y : A, Lt x y ↔ rank (Lt (A := A)) x < rank (Lt (A := A)) y := by
    intro x y
    refine ⟨rank_lt_rank htr hirr, fun h => ?_⟩
    rcases htot x y with h' | rfl | h'
    · exact h'
    · omega
    · have := rank_lt_rank htr hirr h'; omega
  have hinj : Function.Injective (fun x : A => rank (Lt (A := A)) x) := by
    intro x y hxy
    rcases htot x y with h' | h' | h'
    · have := (hlt x y).mp h'; simp only at hxy; omega
    · exact h'
    · have := (hlt y x).mp h'; simp only at hxy; omega
  let e : A → Fin (word A).length := fun x => ⟨rank (Lt (A := A)) x, hlen ▸ rank_lt_card hirr x⟩
  have he_inj : Function.Injective e := fun x y h => hinj (congrArg Fin.val h)
  have he_bij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨he_inj, by simp [hlen]⟩
  have hletter : ∀ (x : A) (c : Letter), (word A).get (e x) = c ↔ Has c x := by
    intro x c
    obtain ⟨c₀, hc₀⟩ := hex x
    have hget : (word A).get (e x) = c₀ := by
      rw [List.get_eq_getElem]
      have key : ∀ (l : List Letter), l = wordOf (Lt (A := A)) (Has (A := A)) →
          ∀ (i : ℕ) (hi : i < l.length), i = rank (Lt (A := A)) x → l[i] = c₀ := by
        rintro l rfl i hi rfl
        simp only [wordOf, List.getElem_map, List.getElem_range]
        apply letterOf_eq
        intro d
        constructor
        · rintro ⟨y, hy, hd⟩
          have : y = x := hinj hy
          subst this
          exact huniq y d c₀ hd hc₀
        · rintro rfl
          exact ⟨x, rfl, hc₀⟩
      exact key _ hw _ _ rfl
    rw [hget]
    constructor
    · rintro rfl; exact hc₀
    · intro hc; exact huniq x c₀ c hc₀ hc
  refine ⟨{ toEquiv := Equiv.ofBijective e he_bij
            map_fun' := fun {n} f => isEmptyElim f
            map_rel' := ?_ }⟩
  intro n r x
  cases r with
  | letter c =>
    change (word A).get (e (x 0)) = c ↔ RelMap (letterSym c) x
    rw [hletter]
    unfold Has
    have : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [← this]
  | lt =>
    change e (x 0) < e (x 1) ↔ RelMap ltSym x
    have : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [this]
    change _ ↔ Lt (x 0) (x 1)
    rw [hlt]
    simp [e, Fin.lt_def]

end Iso

/-- The `Σ₁` sentence defining the complement. -/
def complSentence (b : ℕ) : (Lk b).Sentence :=
  ∼(LHom.sumInl.onSentence (wfSentence b)) ⊔ kernel b

theorem compl_sigmaSODefinable (b : ℕ) :
    SigmaSODefinable 1 (Spec.wellFormed b ⊓ Spec.problem b)ᶜ := by
  refine ⟨[blockB b], rfl, complSentence b, ?_⟩
  intro A _ _ _
  have hlift : ∀ ρ : (blockB b).Assignment A,
      @Sentence.Realize (lang.sum (blockB b).lang) A
          (@sumStructure lang (blockB b).lang A _ ((blockB b).structure ρ))
          (LHom.sumInl.onSentence (wfSentence b)) ↔ A ⊨ wfSentence b := by
    intro ρ
    let := (blockB b).structure ρ
    exact LHom.sumInl.realize_onSentence (M := A) (wfSentence b)
  have key : ∀ ρ : (blockB b).Assignment A,
      @Sentence.Realize (lang.sum (blockB b).lang) A
          (@sumStructure lang (blockB b).lang A _ ((blockB b).structure ρ)) (complSentence b) ↔
        ¬ (A ⊨ wfSentence b) ∨ @Sentence.Realize (lang.sum (blockB b).lang) A
          (@sumStructure lang (blockB b).lang A _ ((blockB b).structure ρ)) (kernel b) := by
    intro ρ
    letI := (blockB b).structure ρ
    rw [← hlift ρ]
    unfold complSentence Sentence.Realize
    rw [Formula.realize_sup, Formula.realize_not]
  change ¬ (A ⊨ wfSentence b ∧ Problem.IsYes b (parse (word A))) ↔
    ∃ ρ : (blockB b).Assignment A, @Sentence.Realize (lang.sum (blockB b).lang) A
      (@sumStructure lang (blockB b).lang A _ ((blockB b).structure ρ)) (complSentence b)
  simp only [key]
  by_cases hwf : A ⊨ wfSentence b
  · simp only [hwf, not_true_eq_false, false_or, true_and]
    have := Fintype.ofFinite A
    rw [realize_wfSentence] at hwf
    obtain ⟨e⟩ := exists_equiv (A := A) (fun x => (hwf x x x).1)
      (fun x y z h1 h2 => (hwf x y z).2.1 ⟨h1, h2⟩) (fun x y => (hwf x y x).2.2.1)
      (fun x => (hwf x x x).2.2.2.1)
      (fun x c d hc hd => by
        by_contra hne
        exact (hwf x x x).2.2.2.2 ⟨(c, d), hne⟩ ⟨hc, hd⟩)
    letI := canonStr (word A)
    have hiso := sorealize_iso e [blockB b] (kernel b) true
    have h1 : SORealize lang A [blockB b] (kernel b) true ↔
        ∃ ρ : (blockB b).Assignment A, @Formula.Realize (lang.sum (blockB b).lang) A
          (@sumStructure lang (blockB b).lang A _ ((blockB b).structure ρ)) _ (kernel b)
            default := Iff.rfl
    have h2 : SORealize lang (Fin (word A).length) [blockB b] (kernel b) true ↔
        ∃ ρ, Sat b (word A) ρ (kernel b) default := Iff.rfl
    exact ((h1.symm.trans (hiso.trans (h2.trans (kernel_iff _ _))))).symm
  · simp only [hwf, false_and, not_false_eq_true, true_or, exists_const]

/-- **Membership in coNP.** -/
theorem mem_coNP (b : ℕ) : (Spec.wellFormed b ⊓ Spec.problem b) ∈ DescriptiveComplexity.coNP :=
  (mem_piP_iff 1 _).mpr (compl_sigmaSODefinable b)

end Proof

end
