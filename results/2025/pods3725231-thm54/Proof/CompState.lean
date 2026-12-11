import Proof.CompBase

/-!
# Completeness of the walk: the states built from a grid path
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

/-! ### Event guesses -/

section EventG

/-- The signed constant of an attribute node, in the completeness constants. -/
noncomputable def cvS (b : A) : ℚ :=
  ((if R1 sNeg b then -(Cst h b : ℤ) else (Cst h b : ℤ) : ℤ) : ℚ) / Qst h

/-- Some attribute constant equals `v`. -/
def HasEq (v : ℚ) : Prop := ∃ b, Kd .pAttr b ∧ cvS h b = v
/-- Some attribute constant is below `v`. -/
def HasBelow (v : ℚ) : Prop := ∃ b, Kd .pAttr b ∧ cvS h b < v

theorem exists_max_below {v : ℚ} (hv : HasBelow h v) :
    ∃ b, Kd .pAttr b ∧ cvS h b < v ∧ ∀ b', Kd .pAttr b' → cvS h b' < v → cvS h b' ≤ cvS h b := by
  obtain ⟨b0, hb0, hlt0⟩ := hv
  have hne : (Finset.univ.filter fun b : A => Kd .pAttr b ∧ cvS h b < v).Nonempty :=
    ⟨b0, by simp [hb0, hlt0]⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ (cvS h) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hmax
  exact ⟨b, hb.1, hb.2, fun b' h1 h2 => hmax b' ⟨h1, h2⟩⟩

/-- The constant equal to `v`. -/
noncomputable def eqB (v : ℚ) : A := if hv : HasEq h v then Classical.choose hv else initE h
/-- The largest constant below `v`. -/
noncomputable def belowB (v : ℚ) : A :=
  if hv : HasBelow h v then Classical.choose (exists_max_below h hv) else initE h

theorem eqB_spec {v : ℚ} (hv : HasEq h v) : Kd .pAttr (eqB h v) ∧ cvS h (eqB h v) = v := by
  simp only [eqB, hv, dif_pos]; exact Classical.choose_spec hv

theorem belowB_spec {v : ℚ} (hv : HasBelow h v) :
    Kd .pAttr (belowB h v) ∧ cvS h (belowB h v) < v ∧
      ∀ b', Kd .pAttr b' → cvS h b' < v → cvS h b' ≤ cvS h (belowB h v) := by
  simp only [belowB, hv, dif_pos]; exact Classical.choose_spec (exists_max_below h hv)

variable (ev : Event)

/-- The value of the attribute of node `a` in `ev`. -/
noncomputable def evv (a : A) : Option ℚ := ev.val (numOf (CP A) sIdBit (pos h a))

/-- The guess `EU`. -/
def EUg (a : A) : Prop := evv h ev a = none
/-- The guess `EB`. -/
def EBg (a : A) : Prop := ∃ v, evv h ev a = some v ∧ ¬ HasEq h v ∧ ¬ HasBelow h v
/-- The guess `EP`. -/
def EPg (a b : A) : Prop := ∃ v, evv h ev a = some v ∧ HasEq h v ∧ b = eqB h v
/-- The guess `EG`. -/
def EGg (a b : A) : Prop := ∃ v, evv h ev a = some v ∧ ¬ HasEq h v ∧ HasBelow h v ∧ b = belowB h v
/-- The guess `TY`. -/
def TYg (m : A) : Prop := Kd .pType m ∧ numOf (CP A) sIdBit (pos h m) = ev.type

/-- The assignment holding the event guesses. -/
noncomputable def σE : wB.Assignment A := fun i =>
  match i with
  | .EU => fun (x : Fin 1 → A) => EUg h ev (x 0)
  | .EB => fun (x : Fin 1 → A) => EBg h ev (x 0)
  | .EP => fun (x : Fin 2 → A) => EPg h ev (x 0) (x 1)
  | .EG => fun (x : Fin 2 → A) => EGg h ev (x 0) (x 1)
  | .TY => fun (x : Fin 1 → A) => TYg h ev (x 0)
  | _ => fun _ => False

theorem σE_EU (a : A) : V1 (σE h ev) .EU a ↔ EUg h ev a := Iff.rfl
theorem σE_EB (a : A) : V1 (σE h ev) .EB a ↔ EBg h ev a := Iff.rfl
theorem σE_EP (a b : A) : V2 (σE h ev) .EP a b ↔ EPg h ev a b := Iff.rfl
theorem σE_EG (a b : A) : V2 (σE h ev) .EG a b ↔ EGg h ev a b := Iff.rfl
theorem σE_TY (m : A) : V1 (σE h ev) .TY m ↔ TYg h ev m := Iff.rfl

theorem evv_congr {a a' : A} (hs : SameId a a') : evv h ev a = evv h ev a' := by
  simp only [evv, (sameId_iff h a a').mp hs]

theorem eventSem_σE : EventSem (σE h ev) := by
  refine ⟨fun a a' _ _ hs => ?_, fun a ha => ?_, fun m hm => ?_, fun m m' hm hm' => ?_⟩
  · simp only [σE_EU, σE_EB, σE_EP, σE_EG, EUg, EBg, EPg, EGg, evv_congr h ev hs]
    exact ⟨trivial, trivial, fun _ => trivial, fun _ => trivial⟩
  · simp only [σE_EU, σE_EB, σE_EP, σE_EG, EUg, EBg, EPg, EGg]
    cases hv : evv h ev a with
    | none => left; simp
    | some v =>
      simp only [reduceCtorEq, false_and, exists_false, not_false_eq_true, Option.some.injEq,
        exists_eq_left', true_and]
      by_cases he : HasEq h v
      · right; right; left
        simp only [he, not_true_eq_false, false_and, and_false, not_false_eq_true, true_and,
          implies_true, and_true]
        exact ⟨eqB h v, (eqB_spec h he).1, rfl, fun b' hb' => hb'⟩
      · by_cases hb : HasBelow h v
        · right; right; right
          simp only [he, hb, not_true_eq_false, not_false_eq_true, false_and, and_false,
            implies_true, true_and]
          exact ⟨belowB h v, (belowB_spec h hb).1, rfl, fun b' hb' => hb'⟩
        · right; left
          simp [he, hb]
  · exact hm.1
  · rw [sameId_iff h]; rw [σE_TY] at hm hm'; rw [hm.2, hm'.2]

end EventG

/-! ### The constants assignment -/

section PcFacts

variable (h4 : 4 ≤ nA A)
include h4

theorem Qst_lt : Qst h < 2 ^ (nA A ^ 3) :=
  lt_of_le_of_lt (Qst_le h) (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
    (room h4))

theorem Cst_lt (a : A) : Cst h a < 2 ^ (nA A ^ 3) :=
  lt_of_le_of_lt (Cst_le h a) (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
    (room h4))

theorem qst_lt (a : A) : qst h a < 2 ^ (nA A ^ 3) := lt_of_le_of_lt (qst_le h a) (Qst_lt h h4)

theorem cQ_Pc : cQ (Pc0 h) = Qst h := by
  rw [cQ, N0_QB h (Pc0 h) (fun _ => Iff.rfl), num3_nb h (Qst_lt h h4)]

theorem cC_Pc (a : A) : cC (Pc0 h) a = Cst h a := by
  rw [cC, N1_CA h (Pc0 h) (fun _ => Iff.rfl), num3_nb h (Cst_lt h h4 a)]

theorem cq_Pc (a : A) : cq (Pc0 h) a = qst h a := by
  rw [cq, N1_QA h (Pc0 h) (fun _ => Iff.rfl), num3_nb h (qst_lt h h4 a)]

theorem constOK_Pc : ConstOK h (Pc0 h) := by
  refine ⟨by rw [cQ_Pc h h4]; exact Qst_pos h, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have hm : a ∈ atoms A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    rw [cq_Pc h h4, cQ_Pc h h4]; exact dn_qst h hm
  · rw [cq_Pc h h4, cC_Pc h h4]; rfl
  · have hm : a ∈ atoms A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ha⟩
    rw [cC_Pc h h4]; exact Nat.eq_zero_of_dvd_of_lt (by
      have := Gr_dvd_Cst h hm
      exact (Nat.dvd_iff_mod_eq_zero).mp this ▸ dvd_zero _) (Nat.mod_lt _ (by positivity))

theorem cval_Pc (b : A) : cval (Pc0 h) b = cvS h b := by
  simp only [cval, cvS, sval, cQ_Pc h h4, N1_CA h (Pc0 h) (fun _ => Iff.rfl),
    num3_nb h (Cst_lt h h4 b)]

end PcFacts

/-! ### Agreement of events -/

section Agree

variable (h4 : 4 ≤ nA A)
include h4

omit h4 in
theorem same_holds (c : Cmp) {u w x : ℚ} (h1 : u < x ↔ w < x) (h2 : u = x ↔ w = x) :
    c.holds u x ↔ c.holds w x := by
  have h3 : x < u ↔ x < w := by
    constructor
    · intro hh
      rcases lt_trichotomy w x with hw | hw | hw
      · exact absurd (h1.mpr hw) (not_lt.mpr hh.le)
      · exact absurd (h2.mpr hw) (ne_of_gt hh)
      · exact hw
    · intro hh
      rcases lt_trichotomy u x with hu | hu | hu
      · exact absurd (h1.mp hu) (not_lt.mpr hh.le)
      · exact absurd (h2.mp hu) (ne_of_gt hh)
      · exact hu
  cases c <;> simp only [Cmp.holds, le_iff_lt_or_eq, ge_iff_le, gt_iff_lt, h1, h2, h3, eq_comm]

omit h4 in
theorem cvS_int (b : A) : ∃ s : ℤ, cvS h b = (s : ℚ) / Qst h := ⟨_, rfl⟩

theorem attr_agree (ev : Event) (n : A) (hn : Kd .pAttr n) :
    Pred.Sat (evOf h (Pc0 h) (σE h ev)) (treeP A (pos h n)) ↔ Pred.Sat ev (treeP A (pos h n)) := by
  have hc := constOK_Pc h h4
  have hQ : (0 : ℚ) < Qst h := by exact_mod_cast Qst_pos h
  rw [treeP_attr h (pos h n) (by rw [el_pos]; exact hn)]
  simp only [Pred.Sat]
  rw [evOf_val h (Pc0 h) (σE h ev) (eventSem_σE h ev) n hn, cst_eq h (Pc0 h) hc n hn]
  have hcv : (sval (R1 sNeg n) (N1 (Pc0 h) .CA n) : ℚ) / cQ (Pc0 h) = cvS h n := cval_Pc h h4 n
  rw [hcv]
  change (∃ v, valAt (Pc0 h) (σE h ev) n = some v ∧ _) ↔ (∃ v, evv h ev n = some v ∧ _)
  cases hv : evv h ev n with
  | none =>
    have : valAt (Pc0 h) (σE h ev) n = none := by
      simp [valAt, σE_EU, EUg, hv]
    simp [this]
  | some v =>
    simp only [Option.some.injEq, exists_eq_left']
    have nEU : ¬ V1 (σE h ev) .EU n := by simp [σE_EU, EUg, hv]
    by_cases he : HasEq h v
    · have hex : ∃ b, V2 (σE h ev) .EP n b := ⟨eqB h v, ⟨v, hv, he, rfl⟩⟩
      have nEB : ¬ V1 (σE h ev) .EB n := by
        intro hh; obtain ⟨v', hv', he', -⟩ := (σE_EB h ev n).mp hh
        rw [hv] at hv'; cases hv'; exact he' he
      have hch : Classical.choose hex = eqB h v := by
        obtain ⟨v', hv', -, e⟩ := (σE_EP h ev n _).mp (Classical.choose_spec hex)
        rw [hv] at hv'; cases hv'; exact e
      have : valAt (Pc0 h) (σE h ev) n = some v := by
        simp only [valAt, nEU, nEB, if_false, dif_pos hex, hch, cval_Pc h h4, (eqB_spec h he).2]
      simp only [this, Option.some.injEq, exists_eq_left']
    · by_cases hb : HasBelow h v
      · set b := belowB h v
        have nEP : ¬ ∃ b, V2 (σE h ev) .EP n b := by
          rintro ⟨b', hb'⟩; obtain ⟨v', hv', he', -⟩ := (σE_EP h ev n b').mp hb'
          rw [hv] at hv'; cases hv'; exact he he'
        have hex : ∃ b, V2 (σE h ev) .EG n b := ⟨b, ⟨v, hv, he, hb, rfl⟩⟩
        have nEB : ¬ V1 (σE h ev) .EB n := by
          intro hh; obtain ⟨v', hv', -, hb'⟩ := (σE_EB h ev n).mp hh
          rw [hv] at hv'; cases hv'; exact hb' hb
        have hch : Classical.choose hex = b := by
          obtain ⟨v', hv', -, -, e⟩ := (σE_EG h ev n _).mp (Classical.choose_spec hex)
          rw [hv] at hv'; cases hv'; exact e
        have : valAt (Pc0 h) (σE h ev) n = some (cvS h b + 1 / (2 * Qst h)) := by
          simp only [valAt, nEU, nEB, if_false, dif_neg nEP, dif_pos hex, hch, cval_Pc h h4,
            cQ_Pc h h4]
        simp only [this, Option.some.injEq, exists_eq_left']
        obtain ⟨hbA, hblt, hmax⟩ := belowB_spec h hb
        obtain ⟨sb, hsb⟩ := cvS_int h b
        obtain ⟨sn, hsn⟩ := cvS_int h n
        symm
        apply same_holds
        · constructor
          · intro hvn
            have : cvS h b < cvS h n := hblt.trans hvn
            rw [hsb, hsn, div_lt_div_iff_of_pos_right hQ] at this
            have h1 : sb + 1 ≤ sn := by exact_mod_cast this
            rw [hsb, hsn]
            have : ((sb : ℚ) + 1 / 2) < sn := by
              have : (sb : ℚ) + 1 ≤ sn := by exact_mod_cast h1
              linarith
            calc (sb : ℚ) / Qst h + 1 / (2 * Qst h) = ((sb : ℚ) + 1 / 2) / Qst h := by
                  field_simp
              _ < (sn : ℚ) / Qst h := by rw [div_lt_div_iff_of_pos_right hQ]; exact this
          · intro hwn
            have hbn : cvS h b < cvS h n := by
              have : (0 : ℚ) < 1 / (2 * Qst h) := by positivity
              linarith
            by_contra hc'
            rcases lt_or_eq_of_le (not_lt.mp hc') with h1 | h1
            · exact absurd (hmax n hn h1) (not_le.mpr hbn)
            · exact he ⟨n, hn, h1⟩
        · constructor
          · intro e; exact absurd ⟨n, hn, e.symm⟩ he
          · intro e
            exfalso
            rw [hsb, hsn] at e
            have : (2 * sb + 1 : ℚ) = 2 * sn := by
              field_simp at e; linarith
            have : (2 * sb + 1 : ℤ) = 2 * sn := by exact_mod_cast this
            omega
      · have nEP : ¬ ∃ b, V2 (σE h ev) .EP n b := by
          rintro ⟨b', hb'⟩; obtain ⟨v', hv', he', -⟩ := (σE_EP h ev n b').mp hb'
          rw [hv] at hv'; cases hv'; exact he he'
        have nEG : ¬ ∃ b, V2 (σE h ev) .EG n b := by
          rintro ⟨b', hb'⟩; obtain ⟨v', hv', -, hb'', -⟩ := (σE_EG h ev n b').mp hb'
          rw [hv] at hv'; cases hv'; exact hb hb''
        have hEB : V1 (σE h ev) .EB n := ⟨v, hv, he, hb⟩
        have : valAt (Pc0 h) (σE h ev) n = some (lowv (Pc0 h)) := by
          simp only [valAt, nEU, hEB, if_false, if_true]
        simp only [this, Option.some.injEq, exists_eq_left']
        have h1 : lowv (Pc0 h) < cvS h n := by rw [← cval_Pc h h4]; exact lowv_lt h _ hc n
        have h2 : v < cvS h n := by
          rcases lt_trichotomy v (cvS h n) with h3 | h3 | h3
          · exact h3
          · exact absurd ⟨n, hn, h3.symm⟩ he
          · exact absurd ⟨n, hn, h3⟩ hb
        rw [holds_below _ h1, holds_below _ h2]

theorem type_agree (ev : Event) (n : A) (hn : Kd .pType n) :
    Pred.Sat (evOf h (Pc0 h) (σE h ev)) (treeP A (pos h n)) ↔ Pred.Sat ev (treeP A (pos h n)) := by
  rw [type_atom h (Pc0 h) (σE h ev) (eventSem_σE h ev) n hn,
    treeP_type (pos h n) (by rw [el_pos]; exact hn)]
  simp only [Pred.Sat, σE_TY, TYg]
  constructor
  · rintro ⟨m, ⟨-, hm⟩, hs⟩
    rw [← hm, ← (sameId_iff h m n).mp hs]
  · intro he
    exact ⟨n, ⟨hn, he.symm⟩, fun x => Iff.rfl⟩

theorem pred_agree (ev : Event) (k : Fin (CP A).card) (hk : IsPN (el A k)) :
    Pred.Sat (evOf h (Pc0 h) (σE h ev)) (treeP A k) ↔ Pred.Sat ev (treeP A k) := by
  rcases hk with hk | hk | hk | hk | hk
  · rw [treeP_other k (by
      intro hh
      rcases hh with hh | hh | hh | hh <;> exact absurd (kd_unique h hk hh) (by decide))]
    simp [Pred.Sat]
  · have := type_agree h h4 ev (el A k) hk
    rwa [pos_el] at this
  · have := attr_agree h h4 ev (el A k) hk
    rwa [pos_el] at this
  · obtain ⟨-, -, l1, l2, -, s1, s2⟩ := fe_bin h k (Or.inl hk)
    have i1 := pred_agree ev (lc h k) (pn_child h (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      (Or.inl s1))
    have i2 := pred_agree ev (rc h k) (pn_child h (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      (Or.inr s2))
    rw [treeP_inter h k hk]
    simp only [Pred.Sat, i1, i2]
  · obtain ⟨-, -, l1, s1⟩ := fe_compl h k hk
    have i1 := pred_agree ev (lc h k) (pn_child h (Or.inr (Or.inr (Or.inr (Or.inr hk))))
      (Or.inl s1))
    rw [treeP_compl h k hk]
    simp only [Pred.Sat, i1]
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

end Agree

end Proof
