import Proof.HardEntries

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Correctness of the hardness reduction

The coordinates of the interpreted structure are the gadget's coordinates (`coEquiv`), its
points carry the gadget's vectors (`vecOf_pt`), so its sets `S⁺`, `S⁻` are the gadget's
(`posSet_eq`, `negSet_eq`) and the counterfactual question is the gadget's
(`cfHolds_iff`).
-/

namespace CF.Hard

open FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.IPRed HT

noncomputable instance instFintypeItm (A : Type) [Language.binWeights.Structure A] [Finite A] :
    Fintype (Setting.Itm A) := Fintype.ofFinite _

open Classical

namespace Setting

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
variable (S : Setting k A)

/-! ### The coordinates -/

theorem coE_injective : Function.Injective (S.coE) := by
  intro d d' h
  have ht := congrArg tg h
  have he := congrArg el h
  rcases d with i | i | c <;> rcases d' with i' | i' | c'
  · simp only [coE, el_itCE] at he
    exact congrArg _ (Subtype.ext he)
  · simp [coE] at ht
  · fin_cases c' <;> simp [coE] at ht
  · simp [coE] at ht
  · simp only [coE, el_prCE] at he
    exact congrArg _ (congrArg _ (Subtype.ext he))
  · fin_cases c' <;> simp [coE] at ht
  · fin_cases c <;> simp [coE] at ht
  · fin_cases c <;> simp [coE] at ht
  · fin_cases c <;> fin_cases c' <;> simp [coE] at ht ⊢

theorem exists_coE {o : Out k A} (ho : isCoord (tg o) = true) : ∃ d, S.coE d = o := by
  rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rw [hto] at ho <;> simp [isCoord] at ho
  · exact ⟨.inl ⟨el o, item_of_tg (Or.inl hto)⟩, out_ext (by simp [coE, hto]) rfl⟩
  · exact ⟨.inr (.inl ⟨el o, item_of_tg (Or.inr hto)⟩), out_ext (by simp [coE, hto]) rfl⟩
  · refine ⟨.inr (.inr 0), out_ext (by simp [coE, hto]) ?_⟩
    exact (el_of_min (by simp [hto]) (by simp [hto]) (by simp [hto]) (by simp [hto]) S.ha₀).symm
  · refine ⟨.inr (.inr 1), out_ext (by simp [coE, hto]) ?_⟩
    exact (el_of_min (by simp [hto]) (by simp [hto]) (by simp [hto]) (by simp [hto]) S.ha₀).symm
  · refine ⟨.inr (.inr 2), out_ext (by simp [coE, hto]) ?_⟩
    exact (el_of_min (by simp [hto]) (by simp [hto]) (by simp [hto]) (by simp [hto]) S.ha₀).symm

/-- The coordinates, as an equivalence with the gadget's. -/
noncomputable def coEquiv : Hard.Co (Itm A) ≃ Spec.Coords (Out k A) :=
  Equiv.ofBijective (fun d => ⟨S.coE d, (cfCoord_iff _).mpr (S.isCoord_coE d)⟩)
    ⟨fun d d' h => S.coE_injective (congrArg Subtype.val h), fun c => by
      obtain ⟨d, hd⟩ := S.exists_coE ((cfCoord_iff _).mp c.2)
      exact ⟨d, Subtype.ext hd⟩⟩

theorem coEquiv_apply (d : Hard.Co (Itm A)) : (S.coEquiv d).1 = S.coE d := rfl

/-! ### The points -/

/-- The point of a point tag. -/
def ptOf : HT k → Out k A
  | HT.g => S.gE
  | HT.h => S.hE
  | HT.x => S.xE
  | HT.p j => S.pE j
  | _ => S.gE

theorem eq_ptOf {o : Out k A} (ho : isPt (tg o) = true) : o = S.ptOf (tg o) := by
  have hel : el o = S.a₀ := by
    refine el_of_min ?_ ?_ ?_ ?_ S.ha₀ <;> intro h <;> rw [h] at ho <;> simp [isPt] at ho
  rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rw [hto] at ho <;> simp [isPt] at ho <;> exact out_ext (by simp [ptOf, hto]) hel

/-- The gadget vector of a point tag. -/
noncomputable def pvec : HT k → Hard.Co (Itm A) → ℝ
  | HT.g => gV S.wt S.tv S.P (Lv k)
  | HT.h => hV S.wt S.P (Lv k)
  | HT.p j => pV (j : ℕ)
  | _ => 0

theorem vecOf_ptOf (t : HT k) (ht : isPt t = true) :
    Spec.vecOf (S.ptOf t) = Spec.reindex S.coEquiv (S.pvec t) := by
  funext c
  obtain ⟨d, rfl⟩ := S.coEquiv.surjective c
  rw [Spec.reindex_apply, Equiv.symm_apply_apply, Spec.vecOf, coEquiv_apply]
  rcases t with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [isPt] at ht
  · exact S.vec_g d
  · exact S.vec_h d
  · simpa [ptOf, pvec] using S.vec_x d
  · exact S.vec_p j d

theorem vecOf_pt {o : Out k A} (ho : isPt (tg o) = true) :
    Spec.vecOf o = Spec.reindex S.coEquiv (S.pvec (tg o)) := by
  conv_lhs => rw [S.eq_ptOf ho]
  exact S.vecOf_ptOf _ ho

/-- The standing hypotheses of the gadget hold. -/
theorem hyp : Hyp S.wt S.tv S.P k (Lv k) where
  hw i := S.iv_lt _
  ht := S.iv_lt _
  hL := by unfold Lv; positivity
  hkL := by
    unfold Lv
    have : k < 2 ^ (k + 2) := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 * k : ℕ) < 2 ^ (k + 2) := by
      have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have := Nat.lt_two_pow_self (n := k)
      omega
    exact_mod_cast this

theorem pvec_injective {t t' : HT k} (ht : isPt t = true) (ht' : isPt t' = true)
    (h : S.pvec t = S.pvec t') : t = t' := by
  have H := S.hyp
  have hL := H.hL
  have hM : 0 < Mv S.P := by unfold Mv; positivity
  have c2 : ∀ {u v : Hard.Co (Itm A) → ℝ}, u = v → u (.inr (.inr 2)) = v (.inr (.inr 2)) :=
    fun h => congrFun h _
  have c0 : ∀ {u v : Hard.Co (Itm A) → ℝ}, u = v → u (.inr (.inr 0)) = v (.inr (.inr 0)) :=
    fun h => congrFun h _
  have hLM : 0 < Lv k * Mv S.P := mul_pos hL hM
  rcases t with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [isPt] at ht <;>
    rcases t' with _ | _ | _ | j' | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp [isPt] at ht' <;> simp only [pvec] at h <;>
  first
  | rfl
  | exact absurd h (g_ne_h H)
  | exact absurd h.symm (g_ne_h H)
  | exact absurd h (pV_ne_g H _)
  | exact absurd h.symm (pV_ne_g H _)
  | exact absurd h (pV_ne_h H _)
  | exact absurd h.symm (pV_ne_h H _)
  | (have := c2 h
     simp only [gV, hV, pV, Pi.zero_apply, Fin.isValue, ↓reduceIte] at this
     linarith)
  | (have := c0 h
     simp only [gV, hV, pV, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at this
     linarith)
  | (have := pV_inj h
     simp only [HT.p.injEq]
     exact Fin.ext this)

include S in
theorem vecOf_inj {o o' : Out k A} (ho : isPt (tg o) = true) (ho' : isPt (tg o') = true)
    (h : Spec.vecOf o = Spec.vecOf o') : o = o' := by
  rw [S.vecOf_pt ho, S.vecOf_pt ho'] at h
  have ht := S.pvec_injective ho ho' ((Spec.reindex S.coEquiv).injective h)
  rw [S.eq_ptOf ho, S.eq_ptOf ho', ht]

/-! ### The sets `S⁺` and `S⁻` -/

variable (hk : k + 1 = 2 * ((k + 1) / 2))

include hk in
theorem posSet_eq : Spec.posSet (Out k A) =
    Spec.reindex S.coEquiv '' SpV S.wt S.tv S.P (Lv k) ((k + 1) / 2) := by
  ext v
  constructor
  · rintro ⟨o, ho, rfl⟩
    rw [cfPos_iff] at ho
    have hpt : isPt (tg o) = true := by
      rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        rw [hto] at ho <;> simp [isPos] at ho <;> rfl
    rw [S.vecOf_pt hpt]
    refine ⟨S.pvec (tg o), ?_, rfl⟩
    rcases hto : tg o with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rw [hto] at ho <;> simp [isPos] at ho
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨j, ?_, rfl⟩
      simp only [Set.mem_Iio]
      omega
  · rintro ⟨u, hu, rfl⟩
    rcases hu with rfl | ⟨j, hj, rfl⟩
    · exact ⟨S.gE, (cfPos_iff _).mpr rfl, S.vecOf_ptOf HT.g rfl⟩
    · simp only [Set.mem_Iio] at hj
      have hjk : j < k - 1 := by omega
      refine ⟨S.pE ⟨j, hjk⟩, (cfPos_iff _).mpr ?_, S.vecOf_ptOf (HT.p ⟨j, hjk⟩) rfl⟩
      simp [isPos]
      omega

include hk in
theorem negSet_eq : Spec.negSet (Out k A) =
    Spec.reindex S.coEquiv '' SnV S.wt S.P (Lv k) ((k + 1) / 2) := by
  ext v
  constructor
  · rintro ⟨o, ho, rfl⟩
    rw [cfNeg_iff] at ho
    have hpt : isPt (tg o) = true := by
      rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        rw [hto] at ho <;> simp [isNeg] at ho <;> rfl
    rw [S.vecOf_pt hpt]
    refine ⟨S.pvec (tg o), ?_, rfl⟩
    rcases hto : tg o with _ | _ | _ | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rw [hto] at ho <;> simp [isNeg] at ho
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨j, ?_, rfl⟩
      simp only [Set.mem_Ico]
      have := j.2
      omega
  · rintro ⟨u, hu, rfl⟩
    rcases hu with rfl | ⟨j, hj, rfl⟩
    · exact ⟨S.hE, (cfNeg_iff _).mpr rfl, S.vecOf_ptOf HT.h rfl⟩
    · simp only [Set.mem_Ico] at hj
      have hjk : j < k - 1 := by omega
      refine ⟨S.pE ⟨j, hjk⟩, (cfNeg_iff _).mpr ?_, S.vecOf_ptOf (HT.p ⟨j, hjk⟩) rfl⟩
      simp [isNeg]
      omega

end Setting

end CF.Hard
