import Proof.Cover
import Proof.Knn

/-!
# Correctness of the reduction, on the semantic predicates
-/

namespace VCRed

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The classifier only reads the point on the components. -/
theorem knnPosOn_congr {B : Type} {k : ℕ} {Pos Neg Comp : B → Prop} {One : B → B → Prop}
    {z z' : B → Prop} (h : ∀ c, Comp c → (z c ↔ z' c)) :
    KnnPosOn k Pos Neg Comp One z ↔ KnnPosOn k Pos Neg Comp One z' := by
  have : hdist Comp One z = hdist Comp One z' := funext (hdist_congr h)
  unfold KnnPosOn
  rw [this]

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

theorem vector_cases {v : M p A} (hv : Pos' v ∨ Neg' v) : ∃ t, v.1 = .vec t ∧ VecP t v.2 := by
  obtain ⟨t, w⟩ := v
  rcases t with _ | _ | _ | (_ | _ | _) | _ <;>
    simp only [Pos', Neg', PosC, NegC, or_false, false_or, or_self] at hv ⊢ <;>
    exact ⟨_, rfl, hv⟩

theorem not_pos_and_neg (v : M p A) : Pos' v → ¬Neg' v := by
  obtain ⟨t, w⟩ := v
  rcases t with _ | _ | _ | (_ | _ | _) | _ <;> simp [Pos', Neg', PosC, NegC]

omit [Language.markedGraph.Structure A] in
theorem minVec_iff {m : A} (hm : ∀ y, m ≤ y) (w : Fin 2 → A) :
    (w 0 = w 1 ∧ ∀ y, w 0 ≤ y) ↔ w = ![m, m] := by
  constructor
  · rintro ⟨h01, hmin⟩
    have : w 0 = m := le_antisymm (hmin m) (hm (w 0))
    rw [fin2_eta h01, this]
  · rintro rfl
    simpa using hm

/-- The positive vectors. -/
def posVec (m : A) : Option (Fin p) → M p A
  | none => (.vec .posA, ![m, m])
  | some h => (.vec (.posB h), ![m, m])

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem posVec_injective (m : A) : Function.Injective (posVec (p := p) m) := by
  rintro (_ | h) (_ | h') e <;> simp_all [posVec]

theorem pos_set {m : A} (hm : ∀ y, m ≤ y) :
    {a : M p A | Pos' a} = Set.range (posVec m) := by
  ext ⟨t, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rcases t with _ | _ | _ | (_ | _ | h) | _
  rotate_left 4
  · simp only [Pos', PosC, VecP]
    rw [minVec_iff hm]
    constructor
    · rintro rfl
      exact ⟨none, rfl⟩
    · rintro ⟨(_ | h), e⟩ <;> simp_all [posVec]
  · simp only [Pos', PosC, VecP]
    rw [minVec_iff hm]
    constructor
    · rintro rfl
      exact ⟨some h, rfl⟩
    · rintro ⟨(_ | h'), e⟩ <;> simp_all [posVec]
  all_goals
    simp only [Pos', PosC, false_iff, not_exists]
    rintro (_ | h) <;> simp [posVec]

theorem ncard_pos [Finite A] {m : A} (hm : ∀ y, m ≤ y) :
    {a : M p A | Pos' a}.ncard = p + 1 := by
  rw [pos_set hm, Set.ncard_range_of_injective (posVec_injective m), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem ncard_group [Finite A] (w : Fin 2 → A) :
    (Set.range fun h : Fin (p + 1) => ((Tg.vec (VT.neg h), w) : M p A)).ncard = p + 1 := by
  rw [Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro h h' e
  simpa using e

theorem knn_zOf_iff [Finite A] [Nonempty A] (hp : 1 ≤ p) (Z : A → Prop)
    (hE : ∃ u v : A, u ≠ v ∧ MGAdj u v) :
    KnnPosOn (2 * p + 1) (Pos' (p := p) (A := A)) Neg' Comp' One' (zOf Z) ↔ Cond Z := by
  obtain ⟨m, hm⟩ : ∃ m : A, ∀ y, m ≤ y := by
    obtain ⟨m, hm⟩ := Finite.exists_min (fun x : A => x)
    exact ⟨m, hm⟩
  have hgrp : ∀ w : M p A, Neg' w → ∃ G : Set (M p A), G.ncard = p + 1 ∧
      ∀ g ∈ G, Neg' g ∧ hdist Comp' One' (zOf Z) g = hdist Comp' One' (zOf Z) w := by
    rintro ⟨t, w⟩ hw
    rcases t with _ | _ | _ | (h | _ | _) | _ <;> simp only [Neg', NegC] at hw
    refine ⟨_, ncard_group w, ?_⟩
    rintro _ ⟨h', rfl⟩
    exact ⟨hw, by rw [hdist_neg Z h' w hw, hdist_neg Z h w hw]⟩
  have hne : ∃ w : M p A, Neg' w := by
    obtain ⟨u, v, huv, hadj⟩ := hE
    exact ⟨(.vec (.neg 0), ![u, v]), by simp [Neg', NegC, VecP, huv, hadj]⟩
  rw [KnnProof.knnPosOn_iff p _ _ _ _ _ (ncard_pos hm) not_pos_and_neg hgrp hne]
  constructor
  · intro h u v huv hadj
    have hw : VecP (VT.neg (0 : Fin (p + 1))) ![u, v] := by simp [VecP, huv, hadj]
    have hA : VecP (VT.posA : VT p) ![m, m] := by simpa [VecP] using hm
    have hB : VecP (VT.posB (⟨0, hp⟩ : Fin p)) ![m, m] := by simpa [VecP] using hm
    have h1 := h (.vec .posA, ![m, m]) (.vec (.neg 0), ![u, v]) hA hw
    have h2 := h (.vec (.posB ⟨0, hp⟩), ![m, m]) (.vec (.neg 0), ![u, v]) hB hw
    rw [hdist_posA Z _ hA, hdist_neg Z _ _ hw] at h1
    rw [hdist_posB Z _ _ hB, hdist_neg Z _ _ hw] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    exact ⟨by omega, by omega⟩
  · rintro hC ⟨ty, wy⟩ ⟨tw, ww⟩ hy hw
    rcases tw with _ | _ | _ | (h | _ | _) | _ <;> simp only [Neg', NegC] at hw
    obtain ⟨h1, h2⟩ := hC (ww 0) (ww 1) hw.1 hw.2
    rcases ty with _ | _ | _ | (_ | _ | h') | _ <;> simp only [Pos', PosC] at hy
    · rw [hdist_posA Z _ hy, hdist_neg Z _ _ hw]
      omega
    · rw [hdist_posB Z _ _ hy, hdist_neg Z _ _ hw]
      omega

theorem wf_holds [Nonempty A] :
    WFOn (Pos' (p := p) (A := A)) Neg' Comp' InX' One' (fun _ c => Comp' c) := by
  refine ⟨?_, ?_, fun _ _ _ => Iff.rfl, ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨(.vc, ![a, a]), by simp [Comp', CompC]⟩
  · rintro ⟨t, w⟩ h
    rcases t with _ | _ | _ | _ | _ <;> simp_all [InX', InXC, Comp']
  · rintro ⟨t1, w1⟩ ⟨t2, w2⟩ hv hw h
    obtain ⟨tv, hvt, hvP⟩ := vector_cases hv
    obtain ⟨tw, hwt, hwP⟩ := vector_cases hw
    simp only at hvt hwt hvP hwP
    subst hvt hwt
    have hc : Comp' ((Tg.idc tv, w1) : M p A) := hvP
    have h1 : One' ((Tg.vec tv, w1) : M p A) (Tg.idc tv, w1) := by
      rcases tv with _ | _ | _ <;> simp [One', OneC]
    have h2 := (h _ hc).mp h1
    have e : tw = tv ∧ w2 0 = w1 0 ∧ w2 1 = w1 1 := by
      rcases tv with _ | _ | _ <;> rcases tw with _ | _ | _ <;> simp only [One', OneC] at h2 <;>
        exact ⟨by simp_all, h2.2⟩
    obtain ⟨rfl, e0, e1⟩ := e
    have : w1 = w2 := by
      funext i
      fin_cases i
      · exact e0.symm
      · exact e1.symm
    rw [this]

theorem main_sem [Finite A] [Nonempty A] (hp : 1 ≤ p) :
    ¬HasSmallVertexCover A ↔
      WFOn (Pos' (p := p) (A := A)) Neg' Comp' InX' One' (fun _ c => Comp' c) ∧
        CheckOn (2 * p + 1) (Pos' (p := p) (A := A)) Neg' Comp' XOne' InX' One' := by
  rw [and_iff_right wf_holds]
  obtain ⟨m, hm⟩ : ∃ m : A, ∀ y, m ≤ y := by
    obtain ⟨m, hm⟩ := Finite.exists_min (fun x : A => x)
    exact ⟨m, hm⟩
  unfold HasSmallVertexCover CheckOn
  have hfin : Finite (M p A) := inferInstance
  simp only [show Finite A from inferInstance, hfin, true_and]
  by_cases hE : ∃ u v : A, u ≠ v ∧ MGAdj u v
  · have hk : 2 * p + 1 ≤ {a : M p A | Pos' a ∨ Neg' a}.ncard := by
      obtain ⟨u, v, huv, hadj⟩ := hE
      have hsub : {a | Pos' a} ∪
          Set.range (fun h : Fin (p + 1) => ((Tg.vec (VT.neg h), ![u, v]) : M p A)) ⊆
          {a | Pos' a ∨ Neg' a} := by
        rintro a (ha | ⟨h, rfl⟩)
        · exact Or.inl ha
        · exact Or.inr (by simp [Neg', NegC, VecP, huv, hadj])
      have hdisj : Disjoint {a : M p A | Pos' a}
          (Set.range (fun h : Fin (p + 1) => ((Tg.vec (VT.neg h), ![u, v]) : M p A))) :=
        Set.disjoint_left.mpr (by
          rintro a ha ⟨h, rfl⟩
          simp [Pos', PosC] at ha)
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_union_eq hdisj, ncard_pos hm, ncard_group] at this
      omega
    simp only [hk, true_and]
    have hx : ¬KnnPosOn (2 * p + 1) (Pos' (p := p) (A := A)) Neg' Comp' One' XOne' := by
      rw [knnPosOn_congr (z' := zOf (fun _ => True)) (fun c _ => ?_), knn_zOf_iff hp _ hE]
      · obtain ⟨u, v, huv, hadj⟩ := hE
        intro hC
        have := (cond_edge_iff _ huv).mp (hC u v huv hadj)
        exact this.1 ⟨trivial, trivial⟩
      · obtain ⟨t, w⟩ := c
        cases t <;> simp [XOne', XOneC, zOf]
    rw [← exists_cond_iff hE]
    unfold SufficientOn
    constructor
    · rintro hno z hz
      have hzK : ¬KnnPosOn (2 * p + 1) (Pos' (p := p) (A := A)) Neg' Comp' One' z := by
        rw [knnPosOn_congr (agree_zOf z hz), knn_zOf_iff hp _ hE]
        exact fun h => hno ⟨_, h⟩
      exact iff_of_false hx hzK
    · rintro hS ⟨Z, hZ⟩
      exact hx ((hS (zOf Z) (zOf_agree Z)).mpr ((knn_zOf_iff hp Z hE).mpr hZ))
  · have hcov : CoverOn (MGAdj (A := A)) MGMarked :=
      ⟨fun _ => False, fun x y hxy hadj => absurd ⟨x, y, hxy, hadj⟩ hE, by simp⟩
    simp only [hcov, not_true, false_iff, not_and]
    intro hk
    have : {a : M p A | Pos' a ∨ Neg' a} = {a | Pos' a} := by
      ext ⟨t, w⟩
      constructor
      · rintro (h | h)
        · exact h
        · exfalso
          rcases t with _ | _ | _ | (_ | _ | _) | _ <;> simp only [Neg', NegC] at h
          exact hE ⟨_, _, h.1, h.2⟩
      · exact Or.inl
    rw [this, ncard_pos hm] at hk
    omega

end VCRed
