import Proof.Sem

/-!
# Correctness of the reduction
-/

open FirstOrder Language Structure DescriptiveComplexity Set

namespace Proof

open Classical

variable {H B : ℕ} {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

section Main

variable (m : A) (hm : ∀ a, m ≤ a)

/-- The edge relation on the dimensions: the edges of the input graph, and the extra edge
`{X, Y}`. -/
def SE (u v : Spec.Dims (M H B A)) : Prop :=
  (∃ a b, Edge a b ∧ u = DV a ∧ v = DV b) ∨ (u = DX m hm ∧ v = DY m hm) ∨
    (u = DY m hm ∧ v = DX m hm)

theorem SE_irrefl (u v : Spec.Dims (M H B A)) (h : SE m hm u v) : u ≠ v := by
  rcases h with ⟨a, b, he, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using he.2
  · simp
  · simp

theorem SE_symm (u v : Spec.Dims (M H B A)) (h : SE m hm u v) : SE m hm v u := by
  rcases h with ⟨a, b, he, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨b, a, he.symm, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem SE_XY : SE (H := H) (B := B) m hm (DX m hm) (DY m hm) := Or.inr (Or.inl ⟨rfl, rfl⟩)

variable (hB : H + 4 < 2 ^ B)

include hB in
theorem image_pos :
    Spec.vecVal '' {x : M H B A | Spec.MSPos x} = Sp H (SE m hm) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, pos_iff] at hx
    rcases x with ⟨⟨t, c⟩, hc⟩
    cases t <;> simp [MTag.isPos] at hx
    · rename_i h
      have he : Edge (c 0) (c 1) := (realize_dom _ c).mp hc
      have hx : (⟨(.pos h, c), hc⟩ : M H B A) = posPt h (c 0) (c 1) he :=
        tg_inj rfl (fin2_eq c)
      rw [hx, vecVal_posPt m hm hB]
      exact ⟨h, h.2, _, _, Or.inl ⟨_, _, he, rfl, rfl⟩, rfl⟩
    · rename_i h
      rw [eq_spt m hm ⟨(.posX h, c), hc⟩ rfl]
      erw [vecVal_posX m hm hB]
      exact ⟨h, h.2, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    · rename_i h
      rw [eq_spt m hm ⟨(.posY h, c), hc⟩ rfl]
      erw [vecVal_posY m hm hB]
      exact ⟨h, h.2, _, _, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
  · rintro ⟨h, hh, u, v, hE, rfl⟩
    rcases hE with ⟨a, b, he, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨posPt ⟨h, hh⟩ a b he, (pos_iff _).mpr rfl, vecVal_posPt m hm hB _ a b he⟩
    · exact ⟨spt m hm (.posX ⟨h, hh⟩) rfl, (pos_iff _).mpr rfl, vecVal_posX m hm hB _⟩
    · exact ⟨spt m hm (.posY ⟨h, hh⟩) rfl, (pos_iff _).mpr rfl, vecVal_posY m hm hB _⟩

include hB in
theorem image_neg :
    Spec.vecVal '' {x : M H B A | Spec.MSNeg x} = Sn H (SE m hm) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, neg_iff] at hx
    rcases x with ⟨⟨t, c⟩, hc⟩
    cases t <;> simp [MTag.isNeg] at hx
    · rename_i h
      have he : Edge (c 0) (c 1) := (realize_dom _ c).mp hc
      have hx : (⟨(.neg h, c), hc⟩ : M H B A) = negPt h (c 0) (c 1) he :=
        tg_inj rfl (fin2_eq c)
      rw [hx, vecVal_negPt m hm hB]
      exact ⟨h, h.2, _, _, Or.inl ⟨_, _, he, rfl, rfl⟩, rfl⟩
    · rename_i h
      rw [eq_spt m hm ⟨(.negX h, c), hc⟩ rfl]
      erw [vecVal_negX m hm hB]
      exact ⟨h, h.2, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
  · rintro ⟨h, hh, u, v, hE, rfl⟩
    rcases hE with ⟨a, b, he, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨negPt ⟨h, hh⟩ a b he, (neg_iff _).mpr rfl, vecVal_negPt m hm hB _ a b he⟩
    · exact ⟨spt m hm (.negX ⟨h, hh⟩) rfl, (neg_iff _).mpr rfl, vecVal_negX m hm hB _⟩
    · refine ⟨spt m hm (.negX ⟨h, hh⟩) rfl, (neg_iff _).mpr rfl, ?_⟩
      rw [vecVal_negX m hm hB, negVec_symm]

theorem inp_unique (x : M H B A) : Spec.MSInp x ↔ x = spt m hm .inp rfl := by
  rw [inp_iff]
  constructor
  · intro h
    rcases x with ⟨⟨t, c⟩, hc⟩
    cases t <;> simp [MTag.isInp] at h
    exact eq_spt m hm _ rfl
  · rintro rfl; rfl

include hm in
theorem ncard_ell [Finite A] :
    {x : M H B A | Spec.MSEll x}.ncard = {a : A | MGMarked a}.ncard + 1 := by
  have hset : {x : M H B A | Spec.MSEll x} =
      (dV '' {a : A | MGMarked a}) ∪ {spt m hm .dimX rfl} := by
    ext x
    simp only [Set.mem_ofPred_eq, ell_iff, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro (⟨ht, hmk⟩ | ht)
      · exact Or.inl ⟨co x 0, hmk, (eq_dV x ht).symm⟩
      · right
        have := eq_spt m hm x (by rw [ht]; rfl)
        rw [this]; congr
    · rintro (⟨a, ha, rfl⟩ | rfl)
      · exact Or.inl ⟨rfl, ha⟩
      · exact Or.inr rfl
  have hdis : Disjoint (dV '' {a : A | MGMarked a}) {spt (H := H) (B := B) m hm .dimX rfl} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨a, -, h⟩
    have := congrArg tg h
    simp [dV, spt, tg] at this
  rw [hset, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ dV_injective, Set.ncard_singleton]

/-- Vertex covers of the dimension graph with one more element are vertex covers of the input
graph. -/
theorem cover_iff [Finite A] :
    (∃ X : Set (Spec.Dims (M H B A)), X.ncard ≤ {a : A | MGMarked a}.ncard + 1 ∧
      ∀ u v, SE m hm u v → u ∈ X ∨ v ∈ X) ↔ CoverOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  have hfinD : Finite (Spec.Dims (M H B A)) := by
    have : Finite (M H B A) := (interp H B).mapRel_finite A
    exact Subtype.finite
  constructor
  · rintro ⟨X, hX, hcov⟩
    refine ⟨fun a => DV a ∈ X, fun x y hxy hadj => hcov _ _ (Or.inl ⟨x, y, ⟨Or.inl hadj, hxy⟩,
      rfl, rfl⟩), ?_⟩
    obtain ⟨w, hwX, hw⟩ : ∃ w ∈ X, w = DX m hm ∨ w = DY m hm := by
      rcases hcov _ _ (SE_XY m hm) with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    have hsub : (DV '' {a : A | DV a ∈ X}) ∪ {w} ⊆ X := by
      rintro _ (⟨a, ha, rfl⟩ | rfl)
      · exact ha
      · exact hwX
    have hdis : Disjoint (DV '' {a : A | DV a ∈ X}) {w} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨a, -, rfl⟩
      rcases hw with h | h
      · exact DV_ne_DX m hm a h
      · exact DV_ne_DY m hm a h
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (fun a b h => DV_inj.mp h), Set.ncard_singleton] at this
    show {x | DV x ∈ X}.ncard ≤ _
    omega
  · rintro ⟨C, hC, hcard⟩
    refine ⟨(DV '' {a : A | C a}) ∪ {DX m hm}, ?_, ?_⟩
    · calc _ ≤ (DV '' {a : A | C a}).ncard + ({DX m hm} : Set (Spec.Dims (M H B A))).ncard :=
            Set.ncard_union_le _ _
        _ = {a : A | C a}.ncard + 1 := by
            rw [Set.ncard_image_of_injective _ (fun a b h => DV_inj.mp h), Set.ncard_singleton]
        _ ≤ _ := by
            have : {a : A | C a}.ncard ≤ {a : A | MGMarked a}.ncard := hcard
            omega
    · rintro u v (⟨a, b, ⟨hab, hne⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases hab with hab | hab
        · rcases hC a b hne hab with h | h
          · exact Or.inl (Or.inl ⟨a, h, rfl⟩)
          · exact Or.inr (Or.inl ⟨b, h, rfl⟩)
        · rcases hC b a (Ne.symm hne) hab with h | h
          · exact Or.inr (Or.inl ⟨b, h, rfl⟩)
          · exact Or.inl (Or.inl ⟨a, h, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)

theorem isVec_iff (x : M H B A) : Spec.IsVec x ↔ (tg x).isVec = true := by
  rw [Spec.IsVec, pos_iff, neg_iff, inp_iff, MTag.isVec]
  simp [Bool.or_eq_true, or_assoc]

include hm hB in
theorem holds_iff [Finite A] (k p : ℕ) (hk : Odd k) (hkH : k + 1 = 2 * H) (hp : 0 < p) :
    Spec.Holds (M H B A) k p ↔ CoverOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  have hfinM : Finite (M H B A) := (interp H B).mapRel_finite A
  have : Fintype (Spec.Dims (M H B A)) := by
    have : Finite (Spec.Dims (M H B A)) := Subtype.finite
    exact Fintype.ofFinite _
  rw [← cover_iff m hm]
  unfold Spec.Holds
  simp only [inp_unique m hm, exists_eq_left]
  rw [image_pos m hm hB, image_neg m hm hB, vecVal_inp m hm hB, ncard_ell m hm,
    gYes_zero_iff k p H (SE m hm) hk hkH hp (SE_irrefl m hm) (SE_symm m hm) _ _ (SE_XY m hm)]
  constructor
  · rintro ⟨-, -, -, h⟩; exact h
  · intro h
    refine ⟨hfinM, ?_, Nat.succ_pos _, h⟩
    intro v d hv hd
    rw [has_iff, (isVec_iff v).mp hv, (dim_iff d).mp hd]
    rfl

/-! ### Well-formedness -/

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem smallP_tags {tv td : MTag H B} {a b c : A} (h : SmallP tv td a b c) :
    tv.isVec = true ∧ td.isDim = true := by
  cases tv <;> cases td <;>
    simp_all [SmallP, MTag.isVec, MTag.isDim, MTag.isPos, MTag.isNeg, MTag.isInp]

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem bigP_tags {tv td : MTag H B} {a b c : A} (h : BigP tv td a b c) :
    tv.isVec = true ∧ td.isDim = true := by
  cases tv <;> cases td <;>
    simp_all [BigP, MTag.isVec, MTag.isDim, MTag.isPos, MTag.isNeg, MTag.isInp]

include hm in
theorem co_single (x : M H B A) (ht : (tg x).isSingle = true) : co x = ![m, m] := by
  have := congrArg co (eq_spt m hm x ht)
  simpa [spt, co] using this

include hm in
theorem single_eq (x y : M H B A) (ht : tg x = tg y) (hs : (tg x).isSingle = true) : x = y :=
  tg_inj ht (by rw [co_single m hm x hs, co_single m hm y (ht ▸ hs)])

theorem posn_cases (x : M H B A) (h : Spec.MSPosn x) : ∃ i, tg x = .posn i := by
  rw [posn_iff] at h
  rcases x with ⟨⟨t, w⟩, hw⟩
  cases t <;> simp [MTag.isPosn] at h
  exact ⟨_, rfl⟩

include hm hB in
theorem wf : (M H B A) ⊨ Spec.wfAll := by
  rw [Spec.realize_wfAll]
  refine ⟨⟨spt m hm .inp rfl, (inp_unique m hm _).mpr rfl, fun y hy => (inp_unique m hm y).mp hy⟩,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a ha => ?_, fun a b c h => ?_, fun a b h => ?_, fun a b h => ?_⟩
    · obtain ⟨i, hi⟩ := posn_cases a ha
      exact (le_iff a a).mpr ⟨i, i, hi, hi, le_rfl⟩
    · obtain ⟨-, -, -, hab, hbc⟩ := h
      rw [le_iff] at hab hbc ⊢
      obtain ⟨i, j, hi, hj, hij⟩ := hab
      obtain ⟨j', l, hj', hl, hjl⟩ := hbc
      rw [hj, MTag.posn.injEq] at hj'
      subst hj'
      exact ⟨i, l, hi, hl, hij.trans hjl⟩
    · obtain ⟨-, -, hab, hba⟩ := h
      rw [le_iff] at hab hba
      obtain ⟨i, j, hi, hj, hij⟩ := hab
      obtain ⟨j', i', hj', hi', hji⟩ := hba
      rw [hj, MTag.posn.injEq] at hj'
      rw [hi, MTag.posn.injEq] at hi'
      subst hj' hi'
      have hij' : i = j := le_antisymm hij hji
      subst hij'
      exact single_eq m hm a b (hi.trans hj.symm) (by rw [hi]; rfl)
    · obtain ⟨ha, hb⟩ := h
      obtain ⟨i, hi⟩ := posn_cases a ha
      obtain ⟨j, hj⟩ := posn_cases b hb
      rcases le_total i j with h | h
      · exact Or.inl ((le_iff a b).mpr ⟨i, j, hi, hj, h⟩)
      · exact Or.inr ((le_iff b a).mpr ⟨j, i, hj, hi, h⟩)
  · intro a
    unfold Spec.SortOf
    rw [pos_iff, neg_iff, inp_iff, dim_iff, posn_iff]
    cases tg a <;> simp [MTag.isPos, MTag.isNeg, MTag.isInp, MTag.isDim, MTag.isPosn]
  · refine ⟨fun a h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b c h => ?_⟩
    · rw [ell_iff] at h
      rw [dim_iff]
      rcases h with ⟨h, -⟩ | h <;> rw [h] <;> rfl
    · rw [le_iff] at h
      obtain ⟨i, j, hi, hj, -⟩ := h
      rw [posn_iff, posn_iff, hi, hj]
      exact ⟨rfl, rfl⟩
    · rcases h with h | h
      · rw [has_iff, Bool.and_eq_true] at h
        exact ⟨(isVec_iff a).mpr h.1, (dim_iff b).mpr h.2⟩
      · exact absurd h (not_minus a b)
    · rcases h with h | h
      · rw [num_iff] at h
        obtain ⟨i, hi, h⟩ := h
        have := h.elim (fun h => smallP_tags h.1) (fun h => bigP_tags h.2.1)
        exact ⟨(isVec_iff a).mpr this.1, (dim_iff b).mpr this.2,
          (posn_iff c).mpr (by rw [hi]; rfl)⟩
      · rw [den_iff] at h
        obtain ⟨i, hi, h1, h2, -⟩ := h
        exact ⟨(isVec_iff a).mpr h1, (dim_iff b).mpr h2, (posn_iff c).mpr (by rw [hi]; rfl)⟩
  · rintro v d ⟨hv, hd⟩
    rw [isVec_iff] at hv
    rw [dim_iff] at hd
    have hl := lvl_le (tg v)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (x := (tg v).lvl + 3) (by omega)
    have hiB : i < B := by
      have h1 := Nat.ge_two_pow_of_testBit hi
      have h2 : 2 ^ i < 2 ^ B := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    exact ⟨posnPt m hm ⟨i, hiB⟩, (posn_iff _).mpr rfl,
      (den_iff _ _ _).mpr ⟨⟨i, hiB⟩, rfl, hv, hd, hi⟩⟩

end Main

end Proof
