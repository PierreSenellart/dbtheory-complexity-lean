import Proof.FourLegged
import Proof.Reverse

/-!
# The case analysis of the proof of Theorem 6.1

We pick a maximal-gap word (Definition 6.4) and follow the paper's case distinction. Every case
ends with a gadget, either directly (Lemma 6.6, Claims 6.10 and 6.13) or through the
four-legged theorem (Claims 6.5, 6.8, 6.9 and 6.12). Claim 6.13's gadget works without the
letter-distinctness assumptions, so Claims 6.11 and 6.14 are not needed.
-/

namespace Res

open Problem

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)}

/-- A maximal-gap word `β a γ a δ` (Definition 6.4). -/
structure MaxGap (Lg : Finset (List ℕ)) (β : List ℕ) (a : ℕ) (γ δ : List ℕ) : Prop where
  mem : β ++ a :: γ ++ a :: δ ∈ Lg
  gap : ∀ w ∈ Lg, ∀ β' a' γ' δ', w = β' ++ a' :: γ' ++ a' :: δ' → γ'.length ≤ γ.length
  len : ∀ w ∈ Lg, ∀ β' a' γ' δ', w = β' ++ a' :: γ' ++ a' :: δ' → γ'.length = γ.length →
    w.length ≤ (β ++ a :: γ ++ a :: δ).length

open Classical in
theorem exists_maxGap (h : ∃ α ∈ Lg, HasRepeatedLetter α) :
    ∃ β a γ δ, MaxGap Lg β a γ δ := by
  set M := Lg.sup List.length
  have hM : ∀ w ∈ Lg, w.length ≤ M := fun w hw => Finset.le_sup (f := List.length) hw
  let P : ℕ → Prop := fun g =>
    ∃ w ∈ Lg, ∃ β a γ δ, w = β ++ a :: γ ++ a :: δ ∧ γ.length = g
  have hPle : ∀ g, P g → g ≤ M := by
    rintro g ⟨w, hw, β, a, γ, δ, rfl, rfl⟩
    have := hM _ hw
    simp only [List.length_append, List.length_cons] at this
    omega
  obtain ⟨α, hα, a0, β0, γ0, δ0, rfl⟩ := h
  have hP0 : P γ0.length := ⟨_, hα, β0, a0, γ0, δ0, rfl, rfl⟩
  set g := Nat.findGreatest P M with hg
  have hPg : P g := Nat.findGreatest_spec (hPle _ hP0) hP0
  have hgmax : ∀ g', P g' → g' ≤ g := fun g' h' => Nat.le_findGreatest (hPle _ h') h'
  let Q : ℕ → Prop := fun n =>
    ∃ w ∈ Lg, ∃ β a γ δ, w = β ++ a :: γ ++ a :: δ ∧ γ.length = g ∧ w.length = n
  have hQle : ∀ n, Q n → n ≤ M := by
    rintro n ⟨w, hw, -, -, -, -, -, -, rfl⟩
    exact hM w hw
  obtain ⟨w1, hw1, β1, a1, γ1, δ1, hw1e, hγ1⟩ := hPg
  have hQ0 : Q w1.length := ⟨w1, hw1, β1, a1, γ1, δ1, hw1e, hγ1, rfl⟩
  set n := Nat.findGreatest Q M with hn
  have hQn : Q n := Nat.findGreatest_spec (hQle _ hQ0) hQ0
  have hnmax : ∀ n', Q n' → n' ≤ n := fun n' h' => Nat.le_findGreatest (hQle _ h') h'
  obtain ⟨w, hw, β, a, γ, δ, rfl, hγ, hwn⟩ := hQn
  refine ⟨β, a, γ, δ, hw, ?_, ?_⟩
  · intro w' hw' β' a' γ' δ' he
    rw [hγ]
    exact hgmax _ ⟨w', hw', β', a', γ', δ', he, rfl⟩
  · intro w' hw' β' a' γ' δ' he hl
    rw [hwn]
    exact hnmax _ ⟨w', hw', β', a', γ', δ', he, hl.trans hγ, rfl⟩

theorem maxGap_rev {β : List ℕ} {a : ℕ} {γ δ : List ℕ} (hM : MaxGap Lg β a γ δ) :
    MaxGap (Lg.image List.reverse) δ.reverse a γ.reverse β.reverse := by
  refine ⟨Finset.mem_image.mpr ⟨_, hM.mem, by simp⟩, ?_, ?_⟩
  · intro w hw β' a' γ' δ' he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have := hM.gap v hv δ'.reverse a' γ'.reverse β'.reverse (by
      rw [← List.reverse_reverse v, he]; simp)
    simpa using this
  · intro w hw β' a' γ' δ' he hl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have := hM.len v hv δ'.reverse a' γ'.reverse β'.reverse (by
      rw [← List.reverse_reverse v, he]; simp) (by simpa using hl)
    simp only [List.length_reverse, List.length_append, List.length_cons] at this ⊢
    omega

/-- The non-overlapping case (Claims 6.12 and 6.13): `α = a γ2 η γ1 a` and `γ1 a γ2` in `L`. -/
theorem gadget_nonoverlap (H : LangHyp Sg Lg) {a : ℕ} {γ1 γ2 η : List ℕ}
    (hα : a :: (γ2 ++ η ++ γ1 ++ [a]) ∈ Lg) (hu : γ1 ++ a :: γ2 ∈ Lg) (h1ne : γ1 ≠ [])
    (h2ne : γ2 ≠ []) : Nonempty (Gadget Sg Lg) := by
  obtain ⟨γ1', x', rfl⟩ := exists_concat h1ne
  by_cases h1' : γ1' = []
  · subst h1'
    obtain ⟨y', χ, rfl⟩ := List.exists_cons_of_ne_nil h2ne
    by_cases hχ : χ = []
    · subst hχ
      exact ⟨gadget12 H (a := a) (x := y') (y := x') (et := η) (by simpa using hα)
        (by simpa using hu)⟩
    · refine fourLegged_gadget H (x := y') (A := [a]) (B := χ ++ η ++ [x', a])
        (C := [x', a]) (D := χ) (by simp) (by simp) (by simp) hχ (by simpa using hα)
        (by simpa using hu) ?_
      exact not_mem_strict H.red hα (p := []) (s := η ++ [x', a]) (by simp) (by simp)
  · refine fourLegged_gadget H (x := x') (A := γ1') (B := a :: γ2)
      (C := a :: (γ2 ++ η ++ γ1')) (D := [a]) h1' (by simp) (by simp) (by simp)
      (by simpa using hu) (by simpa using hα) ?_
    exact not_mem_strict H.red hα (p := a :: (γ2 ++ η)) (s := []) (by simp) (by simp)

/-- The case `β = ε` of the proof of Theorem 6.1. -/
theorem gadget_beta_nil (H : LangHyp Sg Lg) {a : ℕ} {γ δ : List ℕ} (hM : MaxGap Lg [] a γ δ) :
    Nonempty (Gadget Sg Lg) := by
  have hα : a :: (γ ++ a :: δ) ∈ Lg := by simpa using hM.mem
  by_cases hS : NoInfix Lg (γ ++ a :: γ)
  · -- Lemma 6.6
    by_cases hδ : δ = []
    · subst hδ
      exact ⟨gadget7 H hα hS⟩
    · by_cases hγ : γ = []
      · subst hγ
        exact ⟨gadget8e H (by simpa using hα) hδ⟩
      · exact ⟨gadget8 H hα hγ hδ hS⟩
  simp only [NoInfix, not_forall, not_not] at hS
  obtain ⟨u, hu, huL⟩ := hS
  rcases infix_middle hu with hu' | hu' | ⟨γ1, A2, γ2, D2, hγA, hγD, h1ne, h2ne, rfl⟩
  · -- inside `a γ`: a strict infix of `α`
    exfalso
    obtain ⟨p, s, hps⟩ := hu'
    refine not_mem_strict H.red hα (p := p) (s := s ++ a :: δ) ?_ (by simp) huL
    rw [show a :: (γ ++ a :: δ) = (a :: γ) ++ a :: δ by simp, ← hps]
    simp
  · -- inside `γ a`: a strict infix of `α`
    exfalso
    obtain ⟨p, s, hps⟩ := hu'
    refine not_mem_strict H.red hα (p := a :: p) (s := s ++ δ) ?_ (by simp) huL
    rw [show a :: (γ ++ a :: δ) = a :: ((γ ++ [a]) ++ δ) by simp, ← hps]
    simp
  -- Claim 6.7: `u = γ1 a γ2`
  by_cases hδ : δ ≠ []
  · -- Claim 6.8: four-legged
    refine fourLegged_gadget H (x := a) (A := γ1) (B := γ2) (C := a :: γ) (D := δ) h1ne h2ne
      (by simp) hδ huL (by simpa using hα) ?_
    refine not_mem_strict H.red hα (p := a :: A2) (s := []) ?_ (by simp)
    rw [hγA]
    simp
  simp only [ne_eq, not_not] at hδ
  subst hδ
  have hγ := hγA.symm.trans hγD
  rcases List.append_eq_append_iff.mp hγ with ⟨η, hγ2, hγ1⟩ | ⟨η, hA2, hD2⟩
  · -- `γ2 = A2 η`, `γ1 = η D2`
    by_cases hη : η = []
    · -- no overlap after all: `γ = γ2 γ1`
      subst hη
      simp only [List.append_nil, List.nil_append] at hγ2 hγ1
      subst hγ2 hγ1
      subst hγA
      exact gadget_nonoverlap H (η := []) (by simpa using hα) huL h1ne h2ne
    · -- overlapping case (Claims 6.9 and 6.10)
      subst hγ2 hγ1 hγA
      rcases D2 with _ | ⟨x', σ⟩
      · rcases A2 with _ | ⟨x', σ⟩
        · -- `α = a η a` and `η a η` in `L`: the maximal gap forces `|η| = 1`
          obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hη
          have hlen := hM.len _ huL [] h (t ++ [a]) t (by simp) (by simp)
          simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append,
            List.append_nil] at hlen
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ht
          exact ⟨gadget9 H (a := a) (b := h) (by simpa using hα) (by simpa using huL)⟩
        · refine fourLegged_gadget H (x := x') (A := [a]) (B := σ ++ η ++ [a])
            (C := η ++ [a]) (D := σ ++ η) (by simp) (by simp) (by simp) (by simp [hη])
            (by simpa using hα) (by simpa using huL) ?_
          exact not_mem_strict H.red hα (p := []) (s := [a]) (by simp) (by simp)
      · refine fourLegged_gadget H (x := x') (A := η) (B := σ ++ a :: (A2 ++ η))
          (C := a :: (A2 ++ η)) (D := σ ++ [a]) hη (by simp) (by simp) (by simp)
          (by simpa using huL) (by simpa using hα) ?_
        exact not_mem_strict H.red hα (p := a :: A2) (s := []) (by simp) (by simp)
  · -- non-overlapping case: `A2 = γ2 η`, `D2 = η γ1`
    subst hA2 hγA
    exact gadget_nonoverlap H (η := η) (by simpa using hα) huL h1ne h2ne

theorem langHyp (q : Param) : LangHyp q.alphabet q.lang :=
  ⟨q.reduced, Spec.nil_not_mem_lang q, q.lang_sub⟩

/-- **The language or its reversal has a gadget.** -/
theorem exists_gadget (q : Param) :
    Nonempty (Gadget q.alphabet q.lang) ∨ Nonempty (Gadget q.rev.alphabet q.rev.lang) := by
  obtain ⟨β, a, γ, δ, hM⟩ := exists_maxGap q.repeated
  by_cases hβ : β = []
  · subst hβ
    exact Or.inl (gadget_beta_nil (langHyp q) hM)
  by_cases hδ : δ = []
  · subst hδ
    have hM' := maxGap_rev hM
    change MaxGap q.rev.lang _ _ _ _ at hM'
    exact Or.inr (gadget_beta_nil (langHyp q.rev) (a := a) (γ := γ.reverse)
      (δ := β.reverse) (by simpa using hM'))
  · -- Claim 6.5: four-legged
    left
    refine fourLegged_gadget (langHyp q) (x := a) (A := β ++ a :: γ) (B := δ) (C := β)
      (D := γ ++ a :: δ) (by simp) hδ hβ (by simp) (by simpa using hM.mem)
      (by simpa using hM.mem) ?_
    intro hmem
    have := hM.gap _ hmem β a (γ ++ a :: γ) δ (by simp)
    simp only [List.length_append, List.length_cons] at this
    omega

end Res
