import Proof.Iso

/-!
# The reduction from 3-colourability

The structure interpreted in a graph `A` is isomorphic to the encoding of
`instA A`, which is a yes-instance iff `A` is 3-colourable.
-/

set_option linter.unusedSectionVars false

namespace Thm14

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-! ### The number of bit positions suffices -/

theorem size_pow (j : ℕ) : Nat.size (2 ^ j) = j + 1 := by
  rw [Nat.size_pow]

theorem size_pow_one (j : ℕ) (hj : 1 ≤ j) : Nat.size (2 ^ j + 1) = j + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.one_lt_two_pow (n := j) (by omega)
    rw [pow_succ]; omega
  · rw [← size_pow]
    exact Nat.size_le_size (by omega)

theorem mem_labels_patT {n : ℕ} {l : PLabel} (hl : l ∈ (patT n).labels) :
    l = .lab 2 ∨ l = .lab 0 ∨ ∃ k < n * n, (l = .ivar (wv k) ∨ l = .ivar (wv k + 1)) ∨
      ∃ w < n, l = .tvar (xv n w) := by
  rw [patT, OTree.labels, patDs, labelsList_map, List.mem_cons, List.mem_flatMap] at hl
  rcases hl with rfl | ⟨k, hk, hl⟩
  · exact Or.inl rfl
  · have hk := List.mem_range.mp hk
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp at hk
      · exact h
    rw [labels_patD] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨k, hk, Or.inl (Or.inl rfl)⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨k, hk, Or.inr ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hk, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨k, hk, Or.inr ⟨k % n, Nat.mod_lt _ hn, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨k, hk, Or.inl (Or.inr rfl)⟩)

theorem mem_labels_dataT {n : ℕ} {G : ℕ → ℕ → Bool} {a : ℕ} (ha : a ∈ (dataT n G).labels) :
    a < 4 := by
  rw [dataT, OTree.labels, dataDs, labelsList_map, List.mem_cons, List.mem_flatMap] at ha
  rcases ha with rfl | ⟨k, -, ha⟩
  · omega
  · rw [dataD, OTree.labels, dataPs, labelsList_map, List.mem_cons, List.mem_flatMap] at ha
    rcases ha with rfl | ⟨c, hc, ha⟩
    · omega
    · have hc := List.mem_range.mp hc
      simp only [dataP, leaf, OTree.labels, OTree.labelsList, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · unfold pLabel; split_ifs <;> omega
      · omega
      · omega

theorem maxBits_inst (n : ℕ) (G : ℕ → ℕ → Bool) : maxBits (inst n G) ≤ 2 + n * n := by
  apply maxBits_le_of_allLabelsSpec
  intro l hl
  have hpat : ∀ l ∈ (patT n).labels, Nat.size (labelIdx l) ≤ 2 + n * n := by
    intro l hl
    rcases mem_labels_patT hl with rfl | rfl | ⟨k, hk, (rfl | rfl) | ⟨w, hw, rfl⟩⟩
    · simp only [labelIdx]
      have : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by norm_num)
      omega
    · simp [labelIdx]
    · simp only [labelIdx, wv, size_pow]; omega
    · simp only [labelIdx, wv]; rw [size_pow_one _ (by omega)]; omega
    · simp only [labelIdx, xv, size_pow]
      have : n * w + n ≤ n * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw
      omega
  have hdat : ∀ a ∈ (dataT n G).labels, Nat.size a ≤ 2 + n * n := by
    intro a ha
    have := mem_labels_dataT ha
    have : Nat.size a ≤ 2 := Nat.size_le.mpr (by simpa using this)
    omega
  simp only [allLabelsSpec, inst, List.mem_append, List.mem_map] at hl
  rcases hl with ((hl | hl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · exact hpat l hl
  · exact hpat l hl
  · exact hdat a ha
  · exact hdat a ha

/-! ### The isomorphism -/

section IsoA

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem dom_of (x : interp.MapRel A) : Dom x.1.1 x.1.2 := (realize_domF _ _).mp x.2

/-- The map from the interpreted structure to the encoding. -/
noncomputable def φv (x : interp.MapRel A) : Univ (instA A) (mA A) :=
  ⟨φ x.1.1 x.1.2, (mem_elems _ _ _).mpr (φ_valid (dom_of x))⟩

theorem φv_bijective : Function.Bijective (φv (A := A)) := by
  constructor
  · intro x y hxy
    have := congrArg Subtype.val hxy
    obtain ⟨h1, h2⟩ := φ_inj (dom_of x) (dom_of y) this
    exact Subtype.ext (Prod.ext h1 h2)
  · rintro ⟨e, he⟩
    obtain ⟨t, a, hd, rfl⟩ := φ_surj ((mem_elems _ _ _).mp he)
    exact ⟨⟨(t, a), (realize_domF t a).mpr hd⟩, rfl⟩

/-- The interpreted structure is isomorphic to the encoding of `instA A`. -/
noncomputable def isoA : interp.MapRel A ≃[Spec.L] Univ (instA A) (mA A) where
  toEquiv := Equiv.ofBijective φv φv_bijective
  map_fun' f := isEmptyElim f
  map_rel' := by
    intro r R x
    change relRaw (instA A) R (fun j => φ (x j).1.1 (x j).1.2) = true ↔
      (relF R fun i => (x i).1.1).Realize fun p => (x p.1).1.2 p.2
    cases R with
    | body => exact (tree_iff .body).symm
    | head => exact (tree_iff .head).symm
    | source => exact (tree_iff .source).symm
    | target => exact (tree_iff .target).symm
    | root => exact root_iff.symm
    | pos => exact pos_iff.symm
    | lab => exact (kind_iff _ labP_isLab (dom_of (x 0))).symm
    | nvar => exact (kind_iff _ labP_isNVar (dom_of (x 0))).symm
    | tvar => exact (kind_iff _ labP_isTVar (dom_of (x 0))).symm
    | ivar => exact (kind_iff _ labP_isIVar (dom_of (x 0))).symm
    | firstChild => exact (fc_iff (dom_of (x 0)) (dom_of (x 1)) (fun _ => rfl) (fun _ => rfl)).symm
    | nextSibling =>
      exact (ns_iff (dom_of (x 0)) (dom_of (x 1)) (fun _ => rfl) (fun _ => rfl)).symm
    | succ => exact (succ_iff (dom_of (x 0)) (dom_of (x 1)) (fun _ => rfl) (fun _ => rfl)).symm
    | bit => exact (bit_iff (dom_of (x 0)) (dom_of (x 1)) (fun _ => rfl) (fun _ => rfl)).symm

/-- 3-colourability of `A` is 3-colourability of the graph read on ranks. -/
theorem threeColorable_iff : ThreeColorable A ↔ Colorable (Nat.card A) (gA A) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun w => if h : w < Nat.card A then (c (ofRank w h)).val else 0, ?_, ?_⟩
    · intro w
      dsimp only
      split_ifs
      · exact (c _).isLt
      · omega
    · intro u hu v hv hg
      simp only [hu, hv, dite_true]
      intro heq
      apply hc (ofRank u hu) (ofRank v hv)
      · have := (gA_ι (ofRank u hu) (ofRank v hv)).mp
        simp only [ι_ofRank] at this
        exact this hg
      · exact Fin.ext heq
  · rintro ⟨c, hc3, hc⟩
    refine ⟨fun x => ⟨c (ι x), hc3 _⟩, fun x y hxy heq => ?_⟩
    exact hc (ι x) (ι_lt x) (ι y) (ι_lt y) ((gA_ι x y).mpr hxy) (congrArg Fin.val heq)

theorem correct : ThreeCol A ↔ (wellFormed ⊓ problem) (interp.MapRel A) := by
  have hn : 0 < Nat.card A := Nat.card_pos
  have hy : ThreeCol A ↔ IsYes (instA A) :=
    (threeColorable_iff).trans (isYes_iff hn).symm
  rw [hy, DecisionProblem.min_holds]
  have hm : maxBits (instA A) ≤ mA A := maxBits_inst _ _
  constructor
  · intro h
    exact ⟨(wellFormed.iso_invariant isoA).mpr (wellFormed_univ _ _),
      ⟨instA A, mA A, hm, h, ⟨isoA⟩⟩⟩
  · rintro ⟨-, J, m, hJ, hyJ, ⟨g⟩⟩
    rw [eq_of_iso (g.comp isoA.symm) hm hJ]
    exact hyJ

end IsoA

/-- The reduction. -/
noncomputable def reduction : ThreeCol ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := Tg
  dim := 2
  toRelInterpretation := interp
  dom_nonempty _ _ _ _ _ :=
    ⟨.inr .pp, fun _ => Classical.arbitrary _, Formula.realize_top.mpr trivial⟩
  correct _ _ _ _ _ := correct

end Thm14
