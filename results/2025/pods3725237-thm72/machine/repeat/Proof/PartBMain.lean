import Proof.Specs
import CslibFrontier.Computability.WordRAM.OfTuring.Space

/-!
# Part B: the automata encode acceptance by the machine

For a machine running in space `s` on `x` and `2 ^ (N - 1) ≥ s + 1`, the machine accepts `x`
(halts with output `[true]`) iff some word of `K` has no factor in all the automata `G j ∪ F`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

theorem matchSteps_congr {f f' : ℕ → Ltr k Q} {p q : ℕ} (P₀ : Pred k Q)
    (steps : List (Pred k Q × Pred k Q)) (h : ∀ i, p ≤ i → i < q → f i = f' i) :
    MatchSteps f p P₀ steps q ↔ MatchSteps f' p P₀ steps q := by
  induction steps generalizing p P₀ with
  | nil =>
    simp only [MatchSteps]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi1 hi2 => h i hi1 hi2 ▸ h2 i hi1 hi2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi1 hi2 => (h i hi1 hi2).symm ▸ h2 i hi1 hi2⟩
  | cons st rest ih =>
    obtain ⟨C, S⟩ := st
    simp only [MatchSteps]
    constructor
    · rintro ⟨j, hj, h1, h2, h3⟩
      have hjq := h3.le
      refine ⟨j, hj, fun i hi1 hi2 => ?_, ?_, ?_⟩
      · rw [← h i hi1 (by omega)]; exact h1 i hi1 hi2
      · rw [← h j hj (by omega)]; exact h2
      · exact (ih S (fun i hi1 hi2 => h i (by omega) hi2)).mp h3
    · rintro ⟨j, hj, h1, h2, h3⟩
      have hjq := h3.le
      refine ⟨j, hj, fun i hi1 hi2 => ?_, ?_, ?_⟩
      · rw [h i hi1 (by omega)]; exact h1 i hi1 hi2
      · rw [h j hj (by omega)]; exact h2
      · exact (ih S (fun i hi1 hi2 => h i (by omega) hi2)).mpr h3

/-! ## Factors of coded words -/

theorem factor_map {w : List (Ltr k Q)} {pre u suf : List ℕ}
    (h : w.map Ltr.code = pre ++ u ++ suf) :
    u = ((w.drop pre.length).take u.length).map Ltr.code ∧ pre.length + u.length ≤ w.length := by
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_append] at hl
  refine ⟨?_, by omega⟩
  have := congrArg (fun l => (l.drop pre.length).take u.length) h
  simp only [List.append_assoc, List.drop_left, List.take_left'] at this
  calc u = ((w.map Ltr.code).drop pre.length).take u.length := this.symm
    _ = _ := by rw [List.map_take, List.map_drop]

theorem factor_of {w : List (Ltr k Q)} {p m : ℕ} :
    w.map Ltr.code = (w.take p).map Ltr.code ++ ((w.drop p).take m).map Ltr.code ++
      (w.drop (p + m)).map Ltr.code := by
  rw [← List.map_append, ← List.map_append, List.append_assoc, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

section Bridge

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

theorem schain_letters (n : ℕ) (P₀ : Pred k Q) (steps : List (Pred k Q × Pred k Q)) :
    (schain n P₀ steps).Letters (· < n₀ k Q n) := by
  have hc : ∀ P : Pred k Q, ∀ a ∈ cls k Q n P, a < n₀ k Q n := by
    intro P a ha
    obtain ⟨s, hs, -, rfl⟩ := mem_cls.mp ha
    exact code_lt hs
  refine ⟨hc P₀, fun st hst => ?_⟩
  simp only [schain, List.mem_map] at hst
  obtain ⟨st', -, rfl⟩ := hst
  exact ⟨hc _, hc _⟩

theorem len_schain (n : ℕ) (P₀ : Pred k Q) (steps : List (Pred k Q × Pred k Q)) :
    (schain n P₀ steps).len = steps.length := by
  simp [schain, Chain.len]

theorem mem_autL_iff {j : ℕ} (hj : j < N) {u : List (Ltr k Q)} (hu : ∀ s ∈ u, s.Valid x.length) :
    u.map Ltr.code ∈ (autL M x N j).language ↔
      ∃ st ∈ gSpecs M x N j ++ fSpecs M x N, SLang pFalse st u := by
  unfold autL
  rw [mem_union_language]
  · simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨st, hst, rfl⟩, hl⟩
      exact ⟨st, hst, (lang_schain_map_iff pFalse st hu).mp hl⟩
    · rintro ⟨st, hst, hl⟩
      exact ⟨_, ⟨st, hst, rfl⟩, (lang_schain_map_iff pFalse st hu).mpr hl⟩
  · intro ch hch
    simp only [List.mem_map] at hch
    obtain ⟨st, hst, rfl⟩ := hch
    rw [len_schain]
    unfold stride
    rcases List.mem_append.mp hst with h | h
    · have := length_gSpecs M x hj h; omega
    · have := length_fSpecs M x h; omega

theorem mem_autK_iff (hN : 0 < N) (w : List ℕ) :
    w ∈ (autK M x N).language ↔
      ∃ w' : List (Ltr k Q), (∀ s ∈ w', s.Valid x.length) ∧ w = w'.map Ltr.code ∧
        SLang pFalse (kSteps M N) w' := by
  unfold autK
  rw [mem_union_language]
  · simp only [List.mem_singleton, exists_eq_left]
    exact lang_schain_iff pFalse (kSteps M N) w
  · intro ch hch
    simp only [List.mem_singleton] at hch
    subst hch
    rw [len_schain]
    have := length_kSteps M hN
    unfold stride; omega

/-- **Bridge** from factor containment on codes to positional errors on letters. -/
theorem notFC_iff (hN : 0 < N) :
    ¬ PartA.FactorContained (autK M x N) (autLs M x N) ↔
      ∃ w : List (Ltr k Q), (∀ s ∈ w, s.Valid x.length) ∧ SLang pFalse (kSteps M N) w ∧
        ∀ p q, p ≤ q → q ≤ w.length →
          (¬ ∃ st ∈ fSpecs M x N, MatchSteps (at' w) p pFalse st q) ∧
          ¬ (∀ j < N, ∃ st ∈ gSpecs M x N j, MatchSteps (at' w) p pFalse st q) := by
  unfold PartA.FactorContained
  push Not
  constructor
  · rintro ⟨wc, hwc, hno⟩
    obtain ⟨w, hv, rfl, hK⟩ := (mem_autK_iff M x hN wc).mp hwc
    refine ⟨w, hv, hK, fun p q hpq hq => ?_⟩
    obtain ⟨L, hL, hnot⟩ := hno _ _ _ (factor_of (p := p) (m := q - p))
    simp only [autLs, List.mem_map, List.mem_range] at hL
    obtain ⟨j, hj, rfl⟩ := hL
    have hu : ∀ s ∈ (w.drop p).take (q - p), s.Valid x.length :=
      fun s hs => hv s (List.mem_of_mem_drop (List.mem_of_mem_take hs))
    rw [mem_autL_iff M x hj hu] at hnot
    push Not at hnot
    have key : ∀ st, SLang pFalse st ((w.drop p).take (q - p)) ↔
        MatchSteps (at' w) p pFalse st q := by
      intro st
      rw [slang_factor_iff w pFalse st p (q - p) (by omega), show p + (q - p) = q by omega]
    refine ⟨fun st hst hm => hnot st (List.mem_append_right _ hst) ((key st).mpr hm),
      j, hj, fun st hst hm => hnot st (List.mem_append_left _ hst) ((key st).mpr hm)⟩
  · rintro ⟨w, hv, hK, herr⟩
    refine ⟨w.map Ltr.code, (mem_autK_iff M x hN _).mpr ⟨w, hv, rfl, hK⟩, fun pre u suf he => ?_⟩
    obtain ⟨hueq, hlen⟩ := factor_map he
    set p := pre.length
    set m := u.length
    obtain ⟨hF, j, hj, hGj⟩ := herr p (p + m) (by omega) (by omega)
    refine ⟨autL M x N j, by simp [autLs]; exact ⟨j, hj, rfl⟩, ?_⟩
    rw [hueq]
    have hu : ∀ s ∈ (w.drop p).take m, s.Valid x.length :=
      fun s hs => hv s (List.mem_of_mem_drop (List.mem_of_mem_take hs))
    rw [mem_autL_iff M x hj hu]
    rintro ⟨st, hst, hsl⟩
    rw [slang_factor_iff w pFalse st p m hlen] at hsl
    rcases List.mem_append.mp hst with h | h
    · exact hGj st h hsl
    · exact hF st h hsl

/-- The hypotheses of Part A hold. -/
theorem hyp (hN : 0 < N) : PartA.Hyp (alpha k Q x) (autK M x N) (autLs M x N) where
  K_over := union_overAlphabet (fun ch hch => by
    simp only [List.mem_singleton] at hch; subst hch; exact schain_letters _ _ _)
  Ls_over := by
    intro L hL
    simp only [autLs, List.mem_map, List.mem_range] at hL
    obtain ⟨j, -, rfl⟩ := hL
    exact union_overAlphabet (fun ch hch => by
      simp only [List.mem_map] at hch
      obtain ⟨st, -, rfl⟩ := hch
      exact schain_letters _ _ _)
  nil_not_mem := by
    intro h
    obtain ⟨w', -, he, hK⟩ := (mem_autK_iff M x hN []).mp h
    have : w' = [] := List.map_eq_nil_iff.mp he.symm
    subst this
    simp only [kSteps, List.cons_append, SLang] at hK
    obtain ⟨u₁, a, u₂, he', -⟩ := hK
    simp at he'
  witness := by
    refine ⟨[Ltr.code (Ltr.start : Ltr k Q), Ltr.code (Ltr.start : Ltr k Q)], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
      subst ha
      exact code_lt (n := x.length) (s := (Ltr.start : Ltr k Q)) trivial
    · intro L hL
      simp only [autLs, List.mem_map, List.mem_range] at hL
      obtain ⟨j, hj, rfl⟩ := hL
      have := (mem_autL_iff M x hj (u := [Ltr.start, Ltr.start]) (by simp [Valid])).mpr
        ⟨fS1, List.mem_append_right _ (fS1_mem M x), ⟨[], .start, [.start], rfl, by simp,
          Or.inl trivial, [], .start, [], rfl, by simp, by simp [IsContent], by simp [SLang]⟩⟩
      simpa using this

end Bridge

end PartB
