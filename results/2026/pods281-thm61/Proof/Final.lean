import Proof.Tuples

/-!
# Reading the interpreted structure: `k`, the threshold, well-formedness; the reductions
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

theorem realize_ite_top_bot {L : Language} {α M : Type} [L.Structure M] {p : Prop} [Decidable p]
    {v : α → M} : (if p then (⊤ : L.Formula α) else ⊥).Realize v ↔ p := by
  split <;> simp_all

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable {q : Problem.Param} {prov : Bool}

/-! ### `k` -/

theorem relMap_kSet (xs : Fin (q.query.head.length + 1) → BB q prov A) :
    RelMap (L := Spec.L q) Spec.Rel.kSet xs ↔
      (tg (xs 0)).isIdpX = true ∧ ∀ i, i ≠ 0 → tg (xs i) = .mark :=
  realize_ite_top_bot

theorem kValue_eq : Spec.kValue q (BB q prov A) = (Xs A).card := by
  unfold Spec.kValue
  have : {x : Fin (Spec.arity q) → BB q prov A | RelMap (L := Spec.L q) Spec.Rel.kSet x} =
      {xs : Fin (q.query.head.length + 1) → BB q prov A |
        (tg (xs 0)).isIdpX = true ∧ ∀ i, i ≠ 0 → tg (xs i) = .mark} :=
    Set.ext fun xs => relMap_kSet xs
  rw [this]
  exact (ncard_marked (r := q.query.head.length) (P := fun t => t.isIdpX = true)).trans ncard_idpX

/-! ### The threshold -/

theorem relMap_thSet (h : Spec.IsWeighted q = false)
    (xs : Fin (q.query.head.length + 1) → BB q prov A) :
    RelMap (L := Spec.L q) (Spec.Rel.thSet h) xs ↔
      ((tg (xs 0)).isFill = true ∨ (prov = true ∧ (tg (xs 0)).isIdpX = true)) ∧
        ∀ i, i ≠ 0 → tg (xs i) = .mark :=
  realize_ite_top_bot

theorem ncard_th :
    Set.ncard {x : BB q prov A | (tg x).isFill = true ∨ (prov = true ∧ (tg x).isIdpX = true)} =
      3 * (Xs A).card + (Ys A).card + (Zs A).card + (if prov then (Xs A).card else 0) := by
  cases prov
  · simp only [Bool.false_eq_true, false_and, or_false, if_false, add_zero]
    exact ncard_fill
  · simp only [true_and, if_true]
    rw [Set.setOf_or, Set.ncard_union_eq, ncard_fill, ncard_idpX]
    · rw [Set.disjoint_left]
      intro x h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rcases hx : tg x with _ | _ | ⟨c, d⟩ | _ | _ | _ | _ <;> rw [hx] at h1 h2 <;>
        simp_all [Tg.isFill, Tg.isIdpX]

theorem thValue_count (hw : Spec.IsWeighted q = false) :
    Spec.thValue q (BB q prov A) =
      ((3 * (Xs A).card + (Ys A).card + (Zs A).card + (if prov then (Xs A).card else 0) : ℕ) : ℚ) := by
  unfold Spec.thValue
  rw [dif_neg (by rw [hw]; decide)]
  have : {x : Fin (Spec.arity q) → BB q prov A |
        RelMap (L := Spec.L q) (Spec.Rel.thSet (Bool.eq_false_iff.mpr (by rw [hw]; decide))) x} =
      {xs : Fin (q.query.head.length + 1) → BB q prov A |
        ((tg (xs 0)).isFill = true ∨ (prov = true ∧ (tg (xs 0)).isIdpX = true)) ∧
          ∀ i, i ≠ 0 → tg (xs i) = .mark} :=
    Set.ext fun xs => relMap_thSet hw xs
  rw [this]
  congr 1
  exact (ncard_marked (r := q.query.head.length)
    (P := fun t => t.isFill = true ∨ (prov = true ∧ t.isIdpX = true))).trans ncard_th

theorem binNum_min {b : BB q prov A → Prop} (hb : ∀ p, b p ↔ tg p = .fill .x1 true) :
    binNum (Spec.Le q) (Spec.Pos q) b = 1 := by
  have hset : {p | Spec.Pos q p ∧ b p} = {minEl q prov} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hb, ← eq_minEl_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨pos_minEl, rfl⟩
  rw [binNum, hset, finsum_mem_singleton]
  change 2 ^ rk q prov (minEl q prov) = 1
  rw [rk_minEl, pow_zero]

theorem thValue_weighted (hw : Spec.IsWeighted q = true) :
    Spec.thValue q (BB q prov A) = 1 := by
  unfold Spec.thValue
  rw [dif_pos hw]
  have h1 : Spec.binOf q (BB q prov A) (Spec.Rel.thPos hw) = 1 :=
    binNum_min fun p => realize_ite_top_bot
  have h2 : Spec.binOf q (BB q prov A) (Spec.Rel.thDen hw) = 1 :=
    binNum_min fun p => realize_ite_top_bot
  have h3 : Spec.binOf q (BB q prov A) (Spec.Rel.thNeg hw) = 0 := by
    rw [Spec.binOf, binNum_congr (b' := fun _ => False), binNum_bot]
    intro p
    exact iff_of_false (fun h => h) id
  rw [h1, h2, h3]
  norm_num

/-! ### Well-formedness -/

theorem wf : Spec.WF q (BB q prov A) := by
  refine ⟨isLinOrd_le, fun x => ?_, fun x y h => ?_, fun x hx => ?_, fun x y z hy hz => ?_,
    fun x y h => ?_, ?_⟩
  · rw [pos_iff, tup_iff, ent_iff]
    rcases tg x <;> simp [Tg.isPos, Tg.isTup, Tg.isEnt]
  · rw [ofRel_iff] at h
    obtain ⟨h1, h2, -⟩ := h
    rw [ent_iff, tup_iff, h2]
    refine ⟨h1, ?_⟩
    rcases hx : tg x <;> rw [hx] at h1 <;> simp_all [Tg.isEnt, Tg.tupOf, Tg.isTup]
  · rw [ent_iff] at hx
    have hd : Dom (tg x).tupOf (co x) := by
      have := dom x
      rcases hxt : tg x <;> rw [hxt] at hx this <;> simp_all [Tg.isEnt, Tg.tupOf] <;> exact this
    refine ⟨mkPt q prov (tg x).tupOf (co x), ?_⟩
    rw [ofRel_iff, mkPt_tg hd, mkPt_co hd]
    exact ⟨hx, rfl, rfl⟩
  · rw [ofRel_iff] at hy hz
    exact BB.ext (hy.2.1.trans hz.2.1.symm) (hy.2.2.symm.trans hz.2.2)
  · rw [bit_iff] at h
    rw [tup_iff, ent_iff, pos_iff]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inr h1, by rw [h2]; rfl⟩
    · refine ⟨Or.inr h1, ?_⟩
      rw [h2]
      rcases hx : tg x <;> rw [hx] at h1 <;> simp_all [Tg.isEnt, Tg.idpOf, Tg.isPos]
    · refine ⟨Or.inl ?_, by rw [h2]; rfl⟩
      rcases hx : tg x <;> rw [hx] at h1 <;> simp_all [Tg.isTupU, Tg.isTup]
  · unfold Spec.ThWF
    split
    · next hw =>
      refine ⟨fun x hx => ?_, ⟨minEl q prov, ?_⟩⟩
      · have e1 : RelMap (L := Spec.L q) (Spec.Rel.thPos hw) ![x] ↔ tg x = .fill .x1 true :=
          realize_ite_top_bot
        have e2 : RelMap (L := Spec.L q) (Spec.Rel.thNeg hw) ![x] ↔ False :=
          ⟨fun h => h, False.elim⟩
        have e3 : RelMap (L := Spec.L q) (Spec.Rel.thDen hw) ![x] ↔ tg x = .fill .x1 true :=
          realize_ite_top_bot
        rw [e1, e2, e3, false_or, or_self] at hx
        rw [pos_iff, hx]; rfl
      · exact (realize_ite_top_bot (L := Lin)).mpr tg_minEl
    · trivial

theorem wellFormed_holds : Spec.wellFormed q (BB q prov A) :=
  (Spec.realize_wfSentence q _).mpr wf

/-! ### The instance read from the structure -/

theorem represents_unique {B : Type} [(Spec.L q).Structure B] {x y : Problem.Instance}
    (hx : Spec.Represents q B x) (hy : Spec.Represents q B y) : x = y := by
  obtain ⟨D, k, th⟩ := x
  obtain ⟨D', k', th'⟩ := y
  obtain ⟨hD, hk, hth⟩ := hx
  obtain ⟨hD', hk', hth'⟩ := hy
  have h1 : D = D' := Finset.ext fun τ => (hD τ).trans (hD' τ).symm
  have h2 : k = k' := hk.trans hk'.symm
  have h3 : th = th' := hth.trans hth'.symm
  subst h1 h2 h3
  rfl

theorem problem_iff {B : Type} [(Spec.L q).Structure B] {x : Problem.Instance}
    (hx : Spec.Represents q B x) : Spec.problem q B ↔ Problem.IsYes q x :=
  ⟨fun ⟨y, hy, h⟩ => represents_unique hx hy ▸ h, fun h => ⟨x, hx, h⟩⟩

theorem represents {th : ℚ} (hth : th = Spec.thValue q (BB q prov A)) :
    Spec.Represents q (BB q prov A) (inst (val q prov) (Xs A) (Ys A) (Zs A) (Ts A) th) :=
  ⟨fun τ => mem_db_iff τ, kValue_eq.symm, hth⟩

theorem good : Good (val q prov) (Xs A) (Ys A) (Zs A) (Ts A) :=
  ⟨Ts_hT, fun p hp p' hp' he => val_inj (mem_vals.mp hp) (mem_vals.mp hp') he⟩

theorem factorization_vals :
    ∀ p ∈ vals (Xs A) (Ys A) (Zs A),
      (val q prov p.1 p.2).factorization 2 = 3 * (Xs A).card + (Ys A).card + (Zs A).card := by
  intro p hp
  rw [factorization_val (mem_vals.mp hp), rk_markEl, ncard_fill]

/-! ### The reductions -/

/-- A reduction from 3-dimensional matching, from its correctness on the interpreted
structures. -/
noncomputable def mkRed (q : Problem.Param) (prov : Bool)
    (hcorr : ∀ (A : Type) [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A]
      [Nonempty A], HasThreeDimMatching A ↔ Spec.problem q (BB q prov A)) :
    ThreeDimMatching ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := Tg
  dim := 3
  toRelInterpretation := interpQ q prov
  dom_nonempty A _ _ _ _ := by
    letI := Fintype.ofFinite A
    exact ⟨.mark, c0 A, realize_domF.mpr (show Dom (A := A) Tg.mark (c0 A) from allBot_iff.mpr rfl)⟩
  correct A _ _ _ _ := by
    letI := Fintype.ofFinite A
    rw [DecisionProblem.min_holds]
    exact (hcorr A).trans ⟨fun h => ⟨wellFormed_holds, h⟩, fun h => h.2⟩

theorem hard_elem : NP.Hard (Spec.wellFormed (param .elem) ⊓ Spec.problem (param .elem)) :=
  NP.hard_of_relOrderedReduction
    (mkRed (param .elem) false fun A _ _ _ _ => by
      have hth : ((3 * (Xs A).card + (Ys A).card + (Zs A).card : ℕ) : ℚ) =
          Spec.thValue (param .elem) (BB (param .elem) false A) := by
        rw [thValue_count rfl]; simp
      rw [problem_iff (represents hth), (good.isYes_elem Xs_nonempty)]
      exact pm_iff.symm)
    threeDimMatching_NP_hard

theorem hard_pos : NP.Hard (Spec.wellFormed (param .pos) ⊓ Spec.problem (param .pos)) :=
  NP.hard_of_relOrderedReduction
    (mkRed (param .pos) false fun A _ _ _ _ => by
      have hth : ((3 * (Xs A).card + (Ys A).card + (Zs A).card : ℕ) : ℚ) =
          Spec.thValue (param .pos) (BB (param .pos) false A) := by
        rw [thValue_count rfl]; simp
      rw [problem_iff (represents hth), (good.isYes_pos Xs_nonempty)]
      exact pm_iff.symm)
    threeDimMatching_NP_hard

theorem hard_prov :
    NP.Hard (Spec.wellFormed (param .provenance) ⊓ Spec.problem (param .provenance)) :=
  NP.hard_of_relOrderedReduction
    (mkRed (param .provenance) true fun A _ _ _ _ => by
      have hth : ((4 * (Xs A).card + (Ys A).card + (Zs A).card : ℕ) : ℚ) =
          Spec.thValue (param .provenance) (BB (param .provenance) true A) := by
        rw [thValue_count rfl, if_pos rfl]
        congr 1
        ring
      rw [problem_iff (represents hth), (good.isYes_prov Xs_nonempty)]
      exact pm_iff.symm)
    threeDimMatching_NP_hard

theorem hard_elemW :
    NP.Hard (Spec.wellFormed (param (.elemW wE)) ⊓ Spec.problem (param (.elemW wE))) :=
  NP.hard_of_relOrderedReduction
    (mkRed (param (.elemW wE)) false fun A _ _ _ _ => by
      rw [problem_iff (represents (thValue_weighted rfl).symm),
        (good.isYes_elemW Xs_nonempty factorization_vals)]
      exact pm_iff.symm)
    threeDimMatching_NP_hard

theorem hard_posW :
    NP.Hard (Spec.wellFormed (param (.posW wP)) ⊓ Spec.problem (param (.posW wP))) :=
  NP.hard_of_relOrderedReduction
    (mkRed (param (.posW wP)) false fun A _ _ _ _ => by
      rw [problem_iff (represents (thValue_weighted rfl).symm),
        (good.isYes_posW Xs_nonempty factorization_vals)]
      exact pm_iff.symm)
    threeDimMatching_NP_hard

end Proof
