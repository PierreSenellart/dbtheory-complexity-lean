import Proof.Glue

/-!
# From the walk to the timed CEA: events and predicates
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

section Event

variable (ρ σ : wB.Assignment A)

/-- The value of the constant of node `b`. -/
noncomputable def cval (b : A) : ℚ := (sval (R1 sNeg b) (N1 ρ .CA b) : ℚ) / cQ ρ

/-- A value below every constant. -/
noncomputable def lowv : ℚ := -(((∑ b, num3 (N1 ρ .CA b) : ℕ) : ℚ) + 1) / cQ ρ

/-- The guessed value of the attribute of node `a`. -/
noncomputable def valAt (a : A) : Option ℚ :=
  if V1 σ .EU a then none
  else if V1 σ .EB a then some (lowv ρ)
  else if hp : ∃ b, V2 σ .EP a b then some (cval ρ (Classical.choose hp))
  else if hg : ∃ b, V2 σ .EG a b then some (cval ρ (Classical.choose hg) + 1 / (2 * cQ ρ))
  else none

/-- An event type different from every type of the structure. -/
noncomputable def freshT : ℕ := 1 + ∑ m, numOf (CP A) sIdBit (pos h m)

/-- The event guessed by a step. -/
noncomputable def evOf : Event where
  type := if hm : ∃ m, V1 σ .TY m then numOf (CP A) sIdBit (pos h (Classical.choose hm))
    else freshT h
  val := fun nm => if hn : ∃ a, Kd .pAttr a ∧ numOf (CP A) sIdBit (pos h a) = nm then
    valAt ρ σ (Classical.choose hn) else none

theorem evOf_valid : (evOf h ρ σ).Valid := by
  apply Set.Finite.subset ((Finset.univ.image fun a : A => numOf (CP A) sIdBit (pos h a)).finite_toSet)
  intro nm hnm
  simp only [Set.mem_setOf_eq, evOf] at hnm
  split_ifs at hnm with hn
  · obtain ⟨a, -, ha⟩ := hn
    simp [← ha]
  · simp at hnm

theorem holds_below (c : Cmp) {u w : ℚ} (huw : u < w) : c.holds u w ↔ c = .lt ∨ c = .le := by
  cases c <;> simp [Cmp.holds, huw, huw.le, huw.ne, not_le.mpr huw, not_lt.mpr huw.le]

theorem holds_half (c : Cmp) {Q : ℚ} (hQ : 0 < Q) (x y : ℤ) :
    c.holds ((x : ℚ) / Q + 1 / (2 * Q)) ((y : ℚ) / Q) ↔
      ((c = .gt ∨ c = .ge) ∧ (y < x ∨ y = x)) ∨ ((c = .lt ∨ c = .le) ∧ x < y) := by
  have e : (x : ℚ) / Q + 1 / (2 * Q) = ((2 * x + 1 : ℤ) : ℚ) / (2 * Q) := by
    push_cast; field_simp
  have e' : (y : ℚ) / Q = ((2 * y : ℤ) : ℚ) / (2 * Q) := by push_cast; field_simp
  rw [e, e', holds_div _ (by positivity)]
  cases c
  · simp only [Cmp.holds, Int.cast_inj]
    constructor
    · intro hh; omega
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> rcases h1 with h1 | h1 <;> cases h1
  · simp only [Cmp.holds, Int.cast_lt]
    constructor
    · intro hh; exact Or.inr ⟨by simp, by omega⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · rcases h1 with h1 | h1 <;> cases h1
      · omega
  · simp only [Cmp.holds, Int.cast_le]
    constructor
    · intro hh; exact Or.inr ⟨by simp, by omega⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · rcases h1 with h1 | h1 <;> cases h1
      · omega
  · simp only [Cmp.holds, ge_iff_le, Int.cast_le]
    constructor
    · intro hh; exact Or.inl ⟨by simp, by omega⟩
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · omega
      · rcases h1 with h1 | h1 <;> cases h1
  · simp only [Cmp.holds, gt_iff_lt, Int.cast_lt]
    constructor
    · intro hh; exact Or.inl ⟨by simp, by omega⟩
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · omega
      · rcases h1 with h1 | h1 <;> cases h1

include h in
theorem sameId_trans {a b c : A} (h1 : SameId a b) (h2 : SameId b c) : SameId a c :=
  fun x => (h1 x).trans (h2 x)

include h in
theorem type_atom (hE : EventSem σ) (n : A) (hn : Kd .pType n) :
    Pred.Sat (evOf h ρ σ) (treeP A (pos h n)) ↔ ∃ m, V1 σ .TY m ∧ SameId m n := by
  rw [treeP_type (pos h n) (by rw [el_pos]; exact hn)]
  simp only [Pred.Sat, evOf]
  split_ifs with hm
  · set m := Classical.choose hm
    have hmm : V1 σ .TY m := Classical.choose_spec hm
    rw [← sameId_iff h]
    constructor
    · intro hs; exact ⟨m, hmm, hs⟩
    · rintro ⟨m', hm', hs⟩
      exact sameId_trans h (hE.2.2.2 m m' hmm hm') hs
  · simp only [not_exists] at hm
    simp only [hm, false_and, exists_false, iff_false]
    intro he
    have : numOf (CP A) sIdBit (pos h n) ≤ ∑ m, numOf (CP A) sIdBit (pos h m) :=
      Finset.single_le_sum (f := fun m => numOf (CP A) sIdBit (pos h m)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ n)
    simp only [freshT] at he
    omega

include h in
theorem valAt_congr (hE : EventSem σ) {a b : A} (ha : Kd .pAttr a) (hb : Kd .pAttr b)
    (hs : SameId a b) : valAt ρ σ a = valAt ρ σ b := by
  obtain ⟨e1, e2, e3, e4⟩ := hE.1 a b ha hb hs
  have f1 : V1 σ .EU a = V1 σ .EU b := propext e1
  have f2 : V1 σ .EB a = V1 σ .EB b := propext e2
  have f3 : V2 σ .EP a = V2 σ .EP b := funext fun x => propext (e3 x)
  have f4 : V2 σ .EG a = V2 σ .EG b := funext fun x => propext (e4 x)
  simp only [valAt, f1, f2, f3, f4]

include h in
theorem evOf_val (hE : EventSem σ) (n : A) (hn : Kd .pAttr n) :
    (evOf h ρ σ).val (numOf (CP A) sIdBit (pos h n)) = valAt ρ σ n := by
  simp only [evOf]
  have hex : ∃ a, Kd .pAttr a ∧ numOf (CP A) sIdBit (pos h a) = numOf (CP A) sIdBit (pos h n) :=
    ⟨n, hn, rfl⟩
  rw [dif_pos hex]
  obtain ⟨ha, he⟩ := Classical.choose_spec hex
  exact valAt_congr h ρ σ hE ha hn ((sameId_iff h _ _).mpr he)

include h in
theorem cst_eq (hc : ConstOK h ρ) (n : A) (hn : Kd .pAttr n) :
    (((if r1 (CP A) sNeg (pos h n) = true then -(numOf (CP A) sNumBit (pos h n) : ℤ)
      else (numOf (CP A) sNumBit (pos h n) : ℤ)) : ℤ) : ℚ) / (numOf (CP A) sDenBit (pos h n) : ℚ) =
      (sval (R1 sNeg n) (N1 ρ .CA n) : ℚ) / cQ ρ := by
  have hneg : r1 (CP A) sNeg (pos h n) = true ↔ R1 sNeg n := by rw [r1_CP_iff, el_pos]
  have e := const_div (num := numOf (CP A) sNumBit (pos h n)) (hc.den n (Or.inl hn)) hc.Qpos
  rw [hc.num n (Or.inl hn)] at e
  simp only [sval]
  by_cases hs : R1 sNeg n
  · simp only [hneg.mpr hs, if_true, hs]
    push_cast
    simp only [neg_div]
    rw [e]; rfl
  · have : ¬ (r1 (CP A) sNeg (pos h n) = true) := fun hh => hs (hneg.mp hh)
    simp only [this, if_false, hs]
    push_cast
    rw [e]; rfl

include h in
theorem lowv_lt (hc : ConstOK h ρ) (n : A) : lowv ρ < cval ρ n := by
  have hQ : (0 : ℚ) < cQ ρ := by exact_mod_cast hc.Qpos
  simp only [lowv, cval]
  rw [div_lt_div_iff_of_pos_right hQ]
  have hle : num3 (N1 ρ .CA n) ≤ ∑ b, num3 (N1 ρ .CA b) :=
    Finset.single_le_sum (f := fun b => num3 (N1 ρ .CA b)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ n)
  have : -((num3 (N1 ρ .CA n) : ℤ) : ℚ) ≤ (sval (R1 sNeg n) (N1 ρ .CA n) : ℚ) := by
    simp only [sval]; split_ifs
    · exact le_rfl
    · push_cast; have : (0 : ℚ) ≤ num3 (N1 ρ .CA n) := by positivity
      linarith
  have : ((num3 (N1 ρ .CA n) : ℕ) : ℚ) ≤ ((∑ b, num3 (N1 ρ .CA b) : ℕ) : ℚ) := by exact_mod_cast hle
  push_cast at *
  linarith

include h in
theorem attr_atom (hc : ConstOK h ρ) (hE : EventSem σ) (n : A) (hn : Kd .pAttr n) :
    Pred.Sat (evOf h ρ σ) (treeP A (pos h n)) ↔ ¬ V1 σ .EU n ∧ AttrSem ρ σ n := by
  have hQ : (0 : ℚ) < cQ ρ := by exact_mod_cast hc.Qpos
  rw [treeP_attr h (pos h n) (by rw [el_pos]; exact hn)]
  simp only [Pred.Sat]
  rw [evOf_val h ρ σ hE n hn, cst_eq h ρ hc n hn]
  have hop := opIs_iff h (Or.inl hn)
  simp only [AttrSem]
  rcases hE.2.1 n hn with ⟨hu, hb, hp, hg⟩ | ⟨hu, hb, hp, hg⟩ | ⟨hu, hb, ⟨b, -, hpb, hpu⟩, hg⟩ |
      ⟨hu, hb, hp, ⟨b, -, hgb, hgu⟩⟩
  · have hv : valAt ρ σ n = none := by simp [valAt, hu]
    rw [hv]
    simp [hu]
  · have hv : valAt ρ σ n = some (lowv ρ) := by simp [valAt, hu, hb]
    rw [hv]
    simp only [Option.some.injEq, exists_eq_left']
    have hlt : lowv ρ < (sval (R1 sNeg n) (N1 ρ .CA n) : ℚ) / cQ ρ := lowv_lt h ρ hc n
    constructor
    · intro hh
      exact ⟨hu, Or.inl ⟨hb, (hop _).mpr ((holds_below _ hlt).mp hh)⟩⟩
    · rintro ⟨-, (⟨-, hP⟩ | ⟨b, hb', -⟩ | ⟨b, hb', -⟩)⟩
      · exact (holds_below _ hlt).mpr ((hop _).mp hP)
      · exact absurd hb' (hp b)
      · exact absurd hb' (hg b)
  · have hex : ∃ b, V2 σ .EP n b := ⟨b, hpb⟩
    have hch : Classical.choose hex = b := hpu _ (Classical.choose_spec hex)
    have hv : valAt ρ σ n = some (cval ρ b) := by
      simp only [valAt, hu, hb, if_false, dif_pos hex, hch]
    rw [hv]
    simp only [Option.some.injEq, exists_eq_left', cval]
    constructor
    · intro hh
      refine ⟨hu, Or.inr (Or.inl ⟨b, hpb, ?_⟩)⟩
      rw [hop, scmp_iff h, ← holds_div _ hQ]
      exact hh
    · rintro ⟨-, (⟨hb', -⟩ | ⟨b', hb', hP⟩ | ⟨b', hb', -⟩)⟩
      · exact absurd hb' hb
      · rw [hpu b' hb', hop, scmp_iff h, ← holds_div _ hQ] at hP
        exact hP
      · exact absurd hb' (hg b')
  · have hnp : ¬ ∃ b, V2 σ .EP n b := fun ⟨b', hb'⟩ => hp b' hb'
    have hex : ∃ b, V2 σ .EG n b := ⟨b, hgb⟩
    have hch : Classical.choose hex = b := hgu _ (Classical.choose_spec hex)
    have hv : valAt ρ σ n = some (cval ρ b + 1 / (2 * cQ ρ)) := by
      simp only [valAt, hu, hb, if_false, dif_neg hnp, dif_pos hex, hch]
    rw [hv]
    simp only [Option.some.injEq, exists_eq_left', cval]
    constructor
    · intro hh
      refine ⟨hu, Or.inr (Or.inr ⟨b, hgb, ?_⟩)⟩
      rw [hop, slt_iff h, seq_iff h, slt_iff h]
      exact (holds_half _ hQ _ _).mp hh
    · rintro ⟨-, (⟨hb', -⟩ | ⟨b', hb', -⟩ | ⟨b', hb', hP⟩)⟩
      · exact absurd hb' hb
      · exact absurd hb' (hp b')
      · rw [hgu b' hb', hop, slt_iff h, seq_iff h, slt_iff h] at hP
        exact (holds_half _ hQ _ _).mpr hP

include h in
theorem pred_tree (hc : ConstOK h ρ) (hE : EventSem σ) (hP : PredSem ρ σ)
    (k : Fin (CP A).card) (hk : IsPN (el A k)) :
    V1 σ .PT (el A k) ↔ Pred.Sat (evOf h ρ σ) (treeP A k) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP (el A k)
  rcases hk with hk | hk | hk | hk | hk
  · rw [treeP_other k (by
      intro hh
      rcases hh with hh | hh | hh | hh <;> exact absurd (kd_unique h hk hh) (by decide))]
    simp [Pred.Sat, p1 hk]
  · have := type_atom h ρ σ hE (el A k) hk
    rw [pos_el] at this
    rw [p2 hk, this]
  · have := attr_atom h ρ σ hc hE (el A k) hk
    rw [pos_el] at this
    rw [p3 hk, this]
  · obtain ⟨-, -, l1, l2, -, s1, s2⟩ := fe_bin h k (Or.inl hk)
    have i1 := pred_tree hc hE hP (lc h k) (pn_child h (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      (Or.inl s1))
    have i2 := pred_tree hc hE hP (rc h k) (pn_child h (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      (Or.inr s2))
    have fa := forall_children h (el A k) (Or.inl hk)
    simp only [pos_el] at fa
    rw [treeP_inter h k hk, p4 hk, fa (fun l r => V1 σ .PT l ∧ V1 σ .PT r), i1, i2]
    rfl
  · obtain ⟨-, -, l1, -⟩ := fe_compl h k hk
    have i1 := pred_tree hc hE hP (lc h k) (pn_child h (Or.inr (Or.inr (Or.inr (Or.inr hk))))
      (Or.inl (fe_compl h k hk).2.2.2))
    have fa := forall_child h (el A k) hk
    simp only [pos_el] at fa
    rw [treeP_compl h k hk, p5 hk, fa (fun c => ¬ V1 σ .PT c), i1]
    rfl
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

end Event

end Proof
