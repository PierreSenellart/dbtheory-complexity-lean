import Proof.HardCorrect
import DescriptiveComplexity.Hierarchy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The hardness reduction: Knapsack ≤ʳᶠᵒ[≤] k-Counterfactual Explanation

The interpreted structure is well formed exactly when the input order is linear, and then
it is a yes-instance exactly when some set of items weighs exactly the target.
-/

namespace CF.Hard

open FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.IPRed HT
open Classical

section Shape

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

theorem numF_cond {t₀ t₁ t₂ : HT k} {v : Fin 3 × Fin 1 → A} (h : (numF t₀ t₁ t₂).Realize v) :
    isPt t₀ = true ∧ isCoord t₁ = true ∧ isBit t₂ = true := by
  rcases t₀ with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [numF] at h <;> try exact absurd h (by simp)
  all_goals
    refine ⟨rfl, ?_⟩
    rcases t₁ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases t₂ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp_all [numG, numH, numP, isCoord, isBit]

theorem ellNum_cond {t : HT k} {v : Fin 1 × Fin 1 → A} (h : (ellNumF t).Realize v) :
    isBit t = true := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [ellNumF, isBit]

end Shape

namespace Setting

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
variable (S : Setting k A)

theorem rk_inj {o o' : Out k A} (ho : isBit (tg o) = true) (ho' : isBit (tg o') = true)
    (h : S.rk o = S.rk o') : o = o' := by
  obtain ⟨u, rfl⟩ := S.exists_eo ho
  obtain ⟨u', rfl⟩ := S.exists_eo ho'
  rw [S.rk_eo, S.rk_eo] at h
  rw [Fin.ext h]

include S in
theorem shapeWF : Spec.ShapeWF (Out k A) := by
  have hle_bits : ∀ o o' : Out k A, Spec.CFLe o o' → isBit (tg o) = true ∧ isBit (tg o') = true :=
    fun o o' h => ((cfLe_iff o o').mp h).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [cfPos_iff, cfNeg_iff, cfQuery_iff, cfCoord_iff, cfBitpos_iff]
    rcases tg a with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp [isPos, isNeg, isQ, isCoord, isBit]
    exact lt_or_ge _ _
  · intro a
    simp only [cfPos_iff, cfNeg_iff, cfQuery_iff, cfCoord_iff, cfBitpos_iff]
    rcases tg a with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp [isPos, isNeg, isQ, isCoord, isBit]
  · intro a b h
    rw [cfBitpos_iff, cfBitpos_iff]
    exact hle_bits a b h
  · intro a ha
    rw [cfBitpos_iff] at ha
    rw [S.cfLe_iff_rk ha ha]
  · rintro a b c ⟨h1, h2⟩
    obtain ⟨ha, hb⟩ := hle_bits a b h1
    obtain ⟨-, hc⟩ := hle_bits b c h2
    rw [S.cfLe_iff_rk ha hb] at h1
    rw [S.cfLe_iff_rk hb hc] at h2
    rw [S.cfLe_iff_rk ha hc]
    omega
  · rintro a b ⟨h1, h2⟩
    obtain ⟨ha, hb⟩ := hle_bits a b h1
    rw [S.cfLe_iff_rk ha hb] at h1
    rw [S.cfLe_iff_rk hb ha] at h2
    exact S.rk_inj ha hb (le_antisymm h1 h2)
  · rintro a b ⟨ha, hb⟩
    rw [cfBitpos_iff] at ha hb
    rw [S.cfLe_iff_rk ha hb, S.cfLe_iff_rk hb ha]
    omega
  · intro p c h
    rw [cfEntry_iff] at h
    simp only [cfPos_iff, cfNeg_iff, cfQuery_iff, cfCoord_iff]
    refine ⟨?_, h.2⟩
    have h1 := h.1
    rcases hto : tg p with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rw [hto] at h1 <;> simp [isPt, isPos, isNeg, isQ] at h1 ⊢
    exact lt_or_ge _ _
  · intro p c h
    rw [cfSgn_iff] at h
    rw [cfEntry_iff, h.1, h.2]
    exact ⟨rfl, rfl⟩
  · intro p c b h
    rw [cfNumBit_iff] at h
    obtain ⟨h1, h2, h3⟩ := numF_cond h
    rw [cfEntry_iff, cfBitpos_iff]
    exact ⟨⟨h1, h2⟩, h3⟩
  · intro p c b h
    rw [cfDenBit_iff] at h
    rw [cfEntry_iff, cfBitpos_iff, h.2.2]
    exact ⟨⟨h.1, h.2.1⟩, rfl⟩
  · intro b h
    rw [cfEllNum_iff] at h
    rw [cfBitpos_iff]
    exact ellNum_cond h
  · intro b h
    rw [cfEllDen_iff] at h
    rw [cfBitpos_iff, h]
    rfl
  · intro p c h
    rw [cfEntry_iff] at h
    exact ⟨S.cPE 0, (cfDenBit_iff _ _ _).mpr ⟨h.1, h.2, rfl⟩⟩
  · exact ⟨S.cPE 0, (cfEllDen_iff _).mpr rfl⟩

include S in
theorem coreWF : Spec.CoreWF (Out k A) := by
  refine ⟨⟨S.xE, (cfQuery_iff _).mpr rfl, fun y hy => ?_⟩, ⟨S.c0aE, (cfCoord_iff _).mpr rfl⟩,
    fun p c ⟨hp, hc⟩ => ?_⟩
  · rw [cfQuery_iff] at hy
    have hpt : isPt (tg y) = true := by
      rcases hto : tg y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        rw [hto] at hy <;> simp [isQ] at hy <;> rfl
    rw [S.eq_ptOf hpt]
    rcases hto : tg y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rw [hto] at hy <;> simp [isQ] at hy
    rfl
  · rw [cfEntry_iff]
    refine ⟨?_, (cfCoord_iff _).mp hc⟩
    simp only [cfPos_iff, cfNeg_iff, cfQuery_iff] at hp
    rcases hto : tg p with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rw [hto] at hp <;> simp [isPt, isPos, isNeg, isQ] at hp ⊢

/-! ### The problem -/

variable (hk : k + 1 = 2 * ((k + 1) / 2))

theorem isPt_of_pos {o : Out k A} (h : Spec.CFPos o) : isPt (tg o) = true := by
  rw [cfPos_iff] at h
  rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rw [hto] at h <;> simp [isPos] at h <;> rfl

theorem isPt_of_neg {o : Out k A} (h : Spec.CFNeg o) : isPt (tg o) = true := by
  rw [cfNeg_iff] at h
  rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rw [hto] at h <;> simp [isNeg] at h <;> rfl

include S hk in
theorem card_pos : Nat.card {o : Out k A // Spec.CFPos o} = (k + 1) / 2 := by
  have hr : 1 ≤ (k + 1) / 2 := by omega
  have hrange : Spec.posSet (Out k A) = Set.range (fun o : {o : Out k A // Spec.CFPos o} =>
      Spec.vecOf o.1) := by
    ext v
    exact ⟨fun ⟨o, ho, hv⟩ => ⟨⟨o, ho⟩, hv⟩, fun ⟨o, hv⟩ => ⟨o.1, o.2, hv⟩⟩
  have hinj : Function.Injective (fun o : {o : Out k A // Spec.CFPos o} => Spec.vecOf o.1) :=
    fun o o' h => Subtype.ext (S.vecOf_inj (isPt_of_pos o.2) (isPt_of_pos o'.2) h)
  rw [← Set.ncard_range_of_injective hinj, ← hrange, S.posSet_eq hk,
    Set.ncard_image_of_injective _ (Spec.reindex _).injective, SpV_ncard S.hyp hr]

include S hk in
theorem card_neg : Nat.card {o : Out k A // Spec.CFNeg o} = (k + 1) / 2 := by
  have hr : 1 ≤ (k + 1) / 2 := by omega
  have hrange : Spec.negSet (Out k A) = Set.range (fun o : {o : Out k A // Spec.CFNeg o} =>
      Spec.vecOf o.1) := by
    ext v
    exact ⟨fun ⟨o, ho, hv⟩ => ⟨⟨o, ho⟩, hv⟩, fun ⟨o, hv⟩ => ⟨o.1, o.2, hv⟩⟩
  have hinj : Function.Injective (fun o : {o : Out k A // Spec.CFNeg o} => Spec.vecOf o.1) :=
    fun o o' h => Subtype.ext (S.vecOf_inj (isPt_of_neg o.2) (isPt_of_neg o'.2) h)
  rw [← Set.ncard_range_of_injective hinj, ← hrange, S.negSet_eq hk,
    Set.ncard_image_of_injective _ (Spec.reindex _).injective, SnV_ncard S.hyp hr]

theorem subsetSum_iff :
    (∃ Sf : Finset (Itm A), ∑ i ∈ Sf, S.wt i = S.tv) ↔
      ∃ T : A → Prop, (∀ i, T i → BWItem i) ∧
        (∑ᶠ i ∈ {i | T i}, BWWeight i) = BWTarget A := by
  have hW : ∀ a : A, BWWeight a = S.iv (BWBit a) := fun a => S.binNum_eq_iv _
  have hT : BWTarget A = S.tv := S.binNum_eq_iv _
  have key : ∀ Sf : Finset (Itm A),
      (∑ᶠ a ∈ Subtype.val '' (Sf : Set (Itm A)), BWWeight a) = ∑ i ∈ Sf, S.wt i := by
    intro Sf
    rw [finsum_mem_image Subtype.val_injective.injOn, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun i _ => hW i.1
  constructor
  · rintro ⟨Sf, hSf⟩
    refine ⟨fun a => ∃ hh : BWItem a, (⟨a, hh⟩ : Itm A) ∈ Sf, fun i ⟨hh, _⟩ => hh, ?_⟩
    have hset : {a : A | ∃ hh : BWItem a, (⟨a, hh⟩ : Itm A) ∈ Sf} =
        Subtype.val '' (Sf : Set (Itm A)) := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨hh, hm⟩ => ⟨⟨a, hh⟩, hm, rfl⟩, fun ⟨i, hi, he⟩ => he ▸ ⟨i.2, hi⟩⟩
    rw [hset, key, hSf, hT]
  · rintro ⟨T, hTi, hsum⟩
    refine ⟨Finset.univ.filter fun i : Itm A => T i.1, ?_⟩
    have hset : {a : A | T a} =
        Subtype.val '' ((Finset.univ.filter fun i : Itm A => T i.1 : Finset _) : Set (Itm A)) := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨fun hh => ⟨⟨a, hTi a hh⟩, hh, rfl⟩, fun ⟨i, hi, he⟩ => he ▸ hi⟩
    rw [← key, ← hset, hsum, hT]

include S hk in
theorem cfHolds_iff : Spec.CFHolds k (Out k A) ↔
    ∃ T : A → Prop, (∀ i, T i → BWItem i) ∧ (∑ᶠ i ∈ {i | T i}, BWWeight i) = BWTarget A := by
  have hr : 1 ≤ (k + 1) / 2 := by omega
  have H := S.hyp
  rw [← S.subsetSum_iff, ← gadget_iff H hk]
  unfold Spec.CFHolds
  have hell : (Spec.ellVal (Out k A) : ℝ) = ellV S.tv S.P (Lv k) := S.ellVal_eq
  have hellpos : 0 < Spec.ellVal (Out k A) := by
    have := ell_pos H
    rw [← hell] at this
    exact_mod_cast this
  have hunion : k ≤ (Spec.posSet (Out k A) ∪ Spec.negSet (Out k A)).ncard := by
    rw [S.posSet_eq hk, S.negSet_eq hk, ← Set.image_union,
      Set.ncard_image_of_injective _ (Spec.reindex _).injective,
      Set.ncard_union_eq (SpV_SnV_disjoint H) SpV_finite SnV_finite, SpV_ncard H hr,
      SnV_ncard H hr]
    omega
  have hquery : ∀ o : Out k A, Spec.CFQuery o ↔ o = S.xE := by
    intro o
    rw [cfQuery_iff]
    constructor
    · intro h
      have hpt : isPt (tg o) = true := by
        rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          rw [hto] at h <;> simp [isQ] at h <;> rfl
      rw [S.eq_ptOf hpt]
      rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        rw [hto] at h <;> simp [isQ] at h
      rfl
    · rintro rfl
      rfl
  have hx : Spec.vecOf S.xE = Spec.reindex S.coEquiv (0 : Hard.Co (Itm A) → ℝ) :=
    S.vecOf_ptOf HT.x rfl
  have hcf : (∃ x : Out k A, Spec.CFQuery x ∧ ∃ y : Spec.Coords (Out k A) → ℝ,
      Spec.dist1 (Spec.vecOf x) y ≤ (Spec.ellVal (Out k A) : ℝ) ∧
      ¬ (Spec.knnPos k (Spec.posSet (Out k A)) (Spec.negSet (Out k A)) (Spec.vecOf x) ↔
        Spec.knnPos k (Spec.posSet (Out k A)) (Spec.negSet (Out k A)) y)) ↔
      ∃ y : Hard.Co (Itm A) → ℝ, Spec.dist1 (0 : Hard.Co (Itm A) → ℝ) y ≤
        ellV S.tv S.P (Lv k) ∧
      ¬ (Spec.knnPos k (SpV S.wt S.tv S.P (Lv k) ((k + 1) / 2)) (SnV S.wt S.P (Lv k) ((k + 1) / 2))
          0 ↔
        Spec.knnPos k (SpV S.wt S.tv S.P (Lv k) ((k + 1) / 2))
          (SnV S.wt S.P (Lv k) ((k + 1) / 2)) y) := by
    rw [← Spec.exists_counterfactual_reindex S.coEquiv, ← hx, ← S.posSet_eq hk,
      ← S.negSet_eq hk, ← hell]
    constructor
    · rintro ⟨x, hxq, h⟩
      rwa [(hquery x).mp hxq] at h
    · intro h
      exact ⟨S.xE, (hquery _).mpr rfl, h⟩
  rw [hcf]
  constructor
  · rintro ⟨-, -, -, -, -, -, h⟩
    exact h
  · intro h
    exact ⟨S.card_pos hk, S.card_neg hk,
      fun a b ha hb hv => S.vecOf_inj (isPt_of_pos ha) (isPt_of_pos hb) hv,
      fun a b ha hb hv => S.vecOf_inj (isPt_of_neg ha) (isPt_of_neg hb) hv,
      hunion, hellpos, h⟩

end Setting

/-! ### The reduction -/

section Red

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

theorem not_coreWF_of_not_lin (h : ¬ IsLinOrd (BWLe (A := A))) : ¬ Spec.CoreWF (Out k A) := by
  rintro ⟨⟨x, hx, -⟩, -⟩
  rw [cfQuery_iff] at hx
  have hd := dom_iff x
  rcases hto : tg x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rw [hto] at hx <;> simp [isQ] at hx
  rw [hto] at hd
  simp only [domF, Formula.realize_inf, realize_linSent] at hd
  exact h hd.2

/-- **Correctness of the reduction**, for an odd `k`. -/
theorem correct (hk : k + 1 = 2 * ((k + 1) / 2)) :
    HasSubsetSum A ↔ (Spec.CoreWF (Out k A) ∧ Spec.ShapeWF (Out k A)) ∧
      Spec.CFHolds k (Out k A) := by
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · obtain ⟨P, ein, hein⟩ := exists_binEnum (Posn := BWPosn (A := A)) hlin
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, IsBot a₀ := Finite.exists_min (id : A → A)
    let S : Setting k A := ⟨P, ein, hein, a₀, ha₀, hlin⟩
    rw [S.cfHolds_iff hk, HasSubsetSum]
    simp only [‹Finite A›, hlin, true_and]
    exact ⟨fun h => ⟨⟨S.coreWF, S.shapeWF⟩, h⟩, fun h => h.2⟩
  · refine iff_of_false (fun h => hlin h.2.1) ?_
    rintro ⟨⟨hc, -⟩, -⟩
    exact not_coreWF_of_not_lin hlin hc

end Red

/-- **Knapsack reduces to k-Counterfactual Explanation(ℝ, D₁)** with
`|S⁺| = |S⁻| = (k+1)/2`, for every odd `k`. -/
noncomputable def knapsackRed (q : Problem.Param) :
    Knapsack ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := HT q.val
  dim := 1
  toRelInterpretation := hInterp q.val
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, IsBot a₀ := Finite.exists_min (id : A → A)
    exact ⟨HT.g, fun _ => a₀, show (domF q.val HT.g).Realize _ by simpa [domF] using ha₀⟩
  correct := fun A _ _ _ _ => by
    have hk : q.val + 1 = 2 * ((q.val + 1) / 2) := by
      obtain ⟨m, hm⟩ := q.2
      omega
    rw [DecisionProblem.min_holds, Spec.wellFormed_iff]
    exact correct hk

/-- **NP-hardness.** -/
theorem np_hard (q : Problem.Param) : NP.Hard (Spec.wellFormed q ⊓ Spec.problem q) :=
  NP.hard_of_relOrderedReduction (knapsackRed q) knapsack_NP_hard

end CF.Hard
