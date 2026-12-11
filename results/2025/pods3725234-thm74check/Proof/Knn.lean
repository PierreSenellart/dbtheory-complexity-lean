import Spec

/-!
# A characterization of the optimistic `k`-NN classifier

For `k = 2p + 1`, when the positive examples are exactly `p + 1` points and
every negative example comes with `p + 1` negative examples (itself possibly
among them) at the same distance, the classifier outputs `1` at `z` exactly
when every positive example is at most as far from `z` as every negative one.
This is the special case of Proposition 1 of the paper used in the proof of
Theorem 7.4.
-/

namespace KnnProof

open Spec

variable {M : Type} [Finite M]

theorem knnPosOn_iff (p : ℕ) (Pos Neg Comp : M → Prop) (One : M → M → Prop)
    (z : M → Prop)
    (hPos : {a | Pos a}.ncard = p + 1)
    (hdisj : ∀ a, Pos a → ¬Neg a)
    (hgrp : ∀ w, Neg w → ∃ G : Set M, G.ncard = p + 1 ∧
      ∀ g ∈ G, Neg g ∧ hdist Comp One z g = hdist Comp One z w)
    (hne : ∃ w, Neg w) :
    KnnPosOn (2 * p + 1) Pos Neg Comp One z ↔
      ∀ y w, Pos y → Neg w → hdist Comp One z y ≤ hdist Comp One z w := by
  set P : Set M := {a | Pos a} with hPdef
  constructor
  · rintro ⟨T, hT, hcard, hmaj, hd⟩ y w hy hw
    have hTP : {a | a ∈ T ∧ Pos a} = P := by
      refine Set.eq_of_subset_of_ncard_le (fun a ha => ha.2) ?_ (Set.toFinite _)
      omega
    have hPT : P ⊆ T := fun a ha => by
      rw [← hTP] at ha
      exact ha.1
    have hdiff : (T \ P).ncard = p := by
      rw [Set.ncard_sdiff hPT (Set.toFinite _)]
      omega
    obtain ⟨G, hGc, hG⟩ := hgrp w hw
    by_contra hlt
    push Not at hlt
    have hsub : G ⊆ T \ P := by
      intro g hg
      obtain ⟨hgN, hgd⟩ := hG g hg
      refine ⟨?_, fun hgP => hdisj g hgP hgN⟩
      by_contra hgT
      have := hd y (hPT hy) g (Or.inr hgN) hgT
      omega
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro h
    obtain ⟨w0, hw0, hmin⟩ := Set.exists_min_image {w | Neg w} (hdist Comp One z)
      (Set.toFinite _) hne
    obtain ⟨G, hGc, hG⟩ := hgrp w0 hw0
    obtain ⟨B, hBG, -, hBc⟩ := Set.exists_subset_ncard_eq (s := G) (k := p) (by omega)
    have hdisjPB : Disjoint P B := by
      rw [Set.disjoint_left]
      intro a haP haB
      exact hdisj a haP (hG a (hBG haB)).1
    refine ⟨P ∪ B, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (hG a (hBG ha)).1
    · rw [Set.ncard_union_eq hdisjPB (Set.toFinite _) (Set.toFinite _), hBc, hPos]
      omega
    · have : {a | a ∈ P ∪ B ∧ Pos a} = P := by
        ext a
        constructor
        · rintro ⟨-, ha⟩
          exact ha
        · intro ha
          exact ⟨Or.inl ha, ha⟩
      rw [this, hPos]
      omega
    · intro y hy w hw hwT
      have hwN : Neg w := by
        rcases hw with hw | hw
        · exact absurd (Or.inl hw) hwT
        · exact hw
      rcases hy with hy | hy
      · exact h y w hy hwN
      · rw [(hG y (hBG hy)).2]
        exact hmin w hwN

end KnnProof
