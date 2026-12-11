import Proof.Interp

/-!
# Correctness of the interpretation

The interpreted structure is well formed, its normal bound is the one of `Proof.Core`, its
constants are `1` (literal rows) and `0` (other rows), and its threshold is `2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace NDProof

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-! ### Points -/

instance M_finite [Finite A] : Finite (M A) := RelFOInterpretation.mapRel_finite _ _

theorem eta1 (w : Fin 1 → A) : w = fun _ => w 0 :=
  funext fun i => congrArg w (Subsingleton.elim i 0)

theorem M_ext {p q : M A} (ht : p.1.1 = q.1.1) (hw : p.1.2 0 = q.1.2 0) : p = q := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  obtain ⟨⟨t', w'⟩, hd'⟩ := q
  simp only at ht hw
  subst ht
  have : w = w' := by rw [eta1 w, eta1 w', hw]
  subst this
  rfl

/-- The literal `(x, b)`. -/
def litPt (x : A) (b : Bool) : M A := ⟨(.lit b, fun _ => x), by simp [interp]⟩

/-- The constraint `(∅, {(x, b)}, 1)`. -/
def rowLitPt (x : A) (b : Bool) : M A := ⟨(.rowLit b, fun _ => x), by simp [interp]⟩

/-- The constraint `({(x, true), (x, false)}, [n], 0)`. -/
def rowPairPt (x : A) : M A := ⟨(.rowPair, fun _ => x), by simp [interp]⟩

/-- The constraint `(litsOf c s, [n], 0)`. -/
def rowClPt (c : Cl A) (s : Bool) : M A := ⟨(.rowCl s, fun _ => c.1), by simpa [interp] using c.2⟩

/-- The first bit position, on a minimum `m`. -/
def pos0Pt (m : A) (hm : ∀ a, m ≤ a) : M A :=
  ⟨(.pos0, fun _ => m), by simpa [interp] using hm⟩

/-- The second bit position, on a minimum `m`. -/
def pos1Pt (m : A) (hm : ∀ a, m ≤ a) : M A :=
  ⟨(.pos1, fun _ => m), by simpa [interp] using hm⟩

theorem dom_rowCl {q : M A} {s : Bool} (h : q.1.1 = .rowCl s) :
    RelMap satIsClause ![q.1.2 0] := by
  have := q.2
  rw [h] at this
  simpa [interp] using this

theorem dom_pos0 {q : M A} (h : q.1.1 = .pos0) : ∀ a, q.1.2 0 ≤ a := by
  have := q.2
  rw [h] at this
  simpa [interp] using this

theorem dom_pos1 {q : M A} (h : q.1.1 = .pos1) : ∀ a, q.1.2 0 ≤ a := by
  have := q.2
  rw [h] at this
  simpa [interp] using this

/-! ### Well-formedness -/

theorem wf_M : WF (M A) := by
  unfold WF
  simp only [ndVar_iff, ndCon_iff, ndPos_iff, ndInX_iff, ndInY_iff, ndCNum_iff, ndCDen_iff,
    ndBNum_iff, ndBDen_iff, ndLe_iff]
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_,
    fun x => ?_, fun x y => ?_, fun x => ?_, fun x y z => ?_, fun x y => ?_, fun x y => ?_⟩
  · rcases x with ⟨⟨t, w⟩, hd⟩
    cases t <;> simp [isVarT, isConT, isPosT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    cases t <;> cases t' <;> simp [inXS, isVarT, isConT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    cases t <;> cases t' <;> simp [inYS, isVarT, isConT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    cases t <;> cases t' <;> simp [cNumS, isPosT, isConT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    cases t <;> cases t' <;> simp [cDenS, isPosT, isConT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    cases t <;> simp [bNumS, isPosT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    cases t <;> simp [bDenS, isPosT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    cases t <;> cases t' <;> simp [leS, isPosT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    cases t <;> simp [leS, isPosT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    rcases z with ⟨⟨t'', w''⟩, hd''⟩
    cases t <;> cases t' <;> cases t'' <;> simp [leS]
  · rintro ⟨h1, h2⟩
    have hmin : ∀ q : M A, isPosT q.1.1 → ∀ a, q.1.2 0 ≤ a := by
      intro q hq
      rcases hq' : q.1.1 with _ | _ | _ | _ | _ | _
      all_goals rw [hq'] at hq
      all_goals simp [isPosT] at hq
      · exact dom_pos0 hq'
      · exact dom_pos1 hq'
    have hx : isPosT x.1.1 := by
      rcases ht : x.1.1 <;> rcases ht' : y.1.1 <;> simp_all [leS, isPosT]
    have hy : isPosT y.1.1 := by
      rcases ht : x.1.1 <;> rcases ht' : y.1.1 <;> simp_all [leS, isPosT]
    refine M_ext ?_ (le_antisymm (hmin x hx _) (hmin y hy _))
    rcases ht : x.1.1 <;> rcases ht' : y.1.1 <;> simp_all [leS, isPosT]
  · rcases x with ⟨⟨t, w⟩, hd⟩
    rcases y with ⟨⟨t', w'⟩, hd'⟩
    cases t <;> cases t' <;> simp [leS, isPosT]

/-! ### Bit positions and numbers -/

@[simp] theorem tb10 : Nat.testBit 1 0 = true := by decide
@[simp] theorem tb11 : Nat.testBit 1 1 = false := by decide
@[simp] theorem tb20 : Nat.testBit 2 0 = false := by decide
@[simp] theorem tb21 : Nat.testBit 2 1 = true := by decide

section Numbers

variable (m : A) (hm : ∀ a, m ≤ a)

/-- The enumeration of the two bit positions. -/
def posEnum : Fin 2 → M A := ![pos0Pt m hm, pos1Pt m hm]

theorem binEnum_pos : BinEnum (NDLe (A := M A)) NDPos (posEnum m hm) where
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd (congrArg (fun q : M A => q.1.1) h) (by simp [posEnum, pos0Pt, pos1Pt])
  posn_iff := by
    intro q
    rw [ndPos_iff]
    constructor
    · intro hq
      rcases ht : q.1.1 with _ | _ | _ | _ | _ | _
      all_goals rw [ht] at hq
      all_goals simp [isPosT] at hq
      · exact ⟨0, M_ext (by simp [posEnum, pos0Pt, ht])
          (le_antisymm (dom_pos0 ht m) (hm _))⟩
      · exact ⟨1, M_ext (by simp [posEnum, pos1Pt, ht])
          (le_antisymm (dom_pos1 ht m) (hm _))⟩
    · rintro ⟨p, rfl⟩
      fin_cases p <;> simp [posEnum, pos0Pt, pos1Pt, isPosT]
  le_iff := by
    intro p p'
    rw [ndLe_iff]
    fin_cases p <;> fin_cases p' <;> simp [posEnum, pos0Pt, pos1Pt, leS]

theorem numOf_eq (b : M A → Prop) (w : ℕ) (hw : w < 4)
    (hb0 : b (pos0Pt m hm) ↔ w.testBit 0) (hb1 : b (pos1Pt m hm) ↔ w.testBit 1) :
    numOf b = w := by
  unfold numOf
  refine (binEnum_pos m hm).binNum_eq_of_testBit w (by simpa using hw) b fun p => ?_
  fin_cases p
  · simpa [posEnum] using hb0
  · simpa [posEnum] using hb1

end Numbers

theorem exists_min_A [Finite A] [Nonempty A] : ∃ m : A, ∀ a, m ≤ a := Finite.exists_min id

theorem numOf_cDen [Finite A] [Nonempty A] (c : M A) (hc : isConT c.1.1) :
    numOf (NDCDen c) = 1 := by
  obtain ⟨m, hm⟩ := exists_min_A (A := A)
  refine numOf_eq m hm _ 1 (by norm_num) ?_ ?_
  · rw [ndCDen_iff]
    rcases ht : c.1.1 <;> rw [ht] at hc <;> simp_all [isConT, cDenS, pos0Pt]
  · rw [ndCDen_iff]
    rcases ht : c.1.1 <;> rw [ht] at hc <;> simp_all [isConT, cDenS, pos1Pt]

theorem numOf_bNum [Finite A] [Nonempty A] : numOf (NDBNum (A := M A)) = 2 := by
  obtain ⟨m, hm⟩ := exists_min_A (A := A)
  refine numOf_eq m hm _ 2 (by norm_num) ?_ ?_
  · rw [ndBNum_iff]; simp [bNumS, pos0Pt]
  · rw [ndBNum_iff]; simp [bNumS, pos1Pt]

theorem numOf_bDen [Finite A] [Nonempty A] : numOf (NDBDen (A := M A)) = 1 := by
  obtain ⟨m, hm⟩ := exists_min_A (A := A)
  refine numOf_eq m hm _ 1 (by norm_num) ?_ ?_
  · rw [ndBDen_iff]; simp [bDenS, pos0Pt]
  · rw [ndBDen_iff]; simp [bDenS, pos1Pt]

theorem threshold_eq [Finite A] [Nonempty A] : thresholdOf (M A) = 2 := by
  unfold thresholdOf
  rw [numOf_bNum, numOf_bDen]
  norm_num

/-! ### The constraints -/

/-- The constraint element of each index. -/
def conOf : Kappa A → ConT (M A)
  | .inl (x, b) => ⟨rowLitPt x b, (ndCon_iff _).mpr trivial⟩
  | .inr (.inl x) => ⟨rowPairPt x, (ndCon_iff _).mpr trivial⟩
  | .inr (.inr (c, s)) => ⟨rowClPt c s, (ndCon_iff _).mpr trivial⟩

theorem conOf_surj (j : ConT (M A)) : ∃ i, conOf i = j := by
  obtain ⟨q, hq⟩ := j
  rw [ndCon_iff] at hq
  rcases ht : q.1.1 with b | b | _ | s | _ | _
  all_goals rw [ht] at hq
  all_goals simp [isConT] at hq
  · exact ⟨.inl (q.1.2 0, b), Subtype.ext (M_ext (by simp [conOf, rowLitPt, ht]) rfl)⟩
  · exact ⟨.inr (.inl (q.1.2 0)), Subtype.ext (M_ext (by simp [conOf, rowPairPt, ht]) rfl)⟩
  · exact ⟨.inr (.inr (⟨q.1.2 0, dom_rowCl ht⟩, s)),
      Subtype.ext (M_ext (by simp [conOf, rowClPt, ht]) rfl)⟩

theorem conOf_isCon (i : Kappa A) : isConT (conOf i).1.1.1 := by
  rcases i with ⟨x, b⟩ | x | ⟨c, s⟩ <;> simp [conOf, rowLitPt, rowPairPt, rowClPt, isConT]

theorem numOf_cNum [Finite A] [Nonempty A] (i : Kappa A) :
    (numOf (NDCNum (conOf i).1) : ℝ) / (numOf (NDCDen (conOf i).1) : ℝ) = kc A i := by
  rw [numOf_cDen _ (conOf_isCon i)]
  obtain ⟨m, hm⟩ := exists_min_A (A := A)
  rcases i with ⟨x, b⟩ | x | ⟨c, s⟩
  · rw [numOf_eq m hm _ 1 (by norm_num) (by rw [ndCNum_iff]; simp [conOf, rowLitPt, pos0Pt, cNumS])
      (by rw [ndCNum_iff]; simp [conOf, rowLitPt, pos1Pt, cNumS])]
    simp [kc]
  · rw [numOf_eq m hm _ 0 (by norm_num)
      (by rw [ndCNum_iff]; simp [conOf, rowPairPt, pos0Pt, cNumS])
      (by rw [ndCNum_iff]; simp [conOf, rowPairPt, pos1Pt, cNumS])]
    simp [kc]
  · rw [numOf_eq m hm _ 0 (by norm_num)
      (by rw [ndCNum_iff]; simp [conOf, rowClPt, pos0Pt, cNumS])
      (by rw [ndCNum_iff]; simp [conOf, rowClPt, pos1Pt, cNumS])]
    simp [kc]

/-! ### The variables -/

theorem litPt_injective : Function.Injective fun l : A × Bool => litPt (A := A) l.1 l.2 := by
  rintro ⟨x, b⟩ ⟨y, b'⟩ h
  have h1 := congrArg (fun q : M A => q.1.1) h
  have h2 := congrArg (fun q : M A => q.1.2 0) h
  simp [litPt] at h1 h2
  rw [h1, h2]

/-- The variables of the output are the literals. -/
noncomputable def varEquiv : A × Bool ≃ VarT (M A) :=
  Equiv.ofBijective (fun l => ⟨litPt l.1 l.2, (ndVar_iff _).mpr trivial⟩)
    ⟨fun l l' h => litPt_injective (congrArg Subtype.val h), fun v => by
      obtain ⟨q, hq⟩ := v
      rw [ndVar_iff] at hq
      rcases ht : q.1.1 with b | _ | _ | _ | _ | _
      all_goals rw [ht] at hq
      all_goals simp [isVarT] at hq
      exact ⟨(q.1.2 0, b), Subtype.ext (M_ext (by simp [litPt, ht]) rfl)⟩⟩

@[simp] theorem varEquiv_apply (l : A × Bool) : (varEquiv l).1 = litPt l.1 l.2 := rfl

section Transport

variable [Fintype A] [DecidableEq A]

theorem filter_inX (iV : Fintype (VarT (M A))) (i : Kappa A) [DecidableEq (VarT (M A))]
    [DecidablePred fun v : VarT (M A) => NDInX (conOf i).1 v.1] :
    (Finset.univ.filter fun v : VarT (M A) => NDInX (conOf i).1 v.1) =
      varEquiv.finsetCongr (kX A i) := by
  ext v
  obtain ⟨⟨y, b⟩, rfl⟩ := varEquiv.surjective v
  rw [Finset.mem_filter, Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    varEquiv_apply, ndInX_iff]
  rcases i with ⟨x, b'⟩ | x | ⟨c, s⟩
  · simp [conOf, rowLitPt, litPt, inXS, kX]
  · cases b <;> simp [conOf, rowPairPt, litPt, inXS, kX, eq_comm]
  · simp only [conOf, rowClPt, litPt, inXS, kX, mem_litsOf, Finset.mem_univ, true_and]
    by_cases hb : b = s <;> simp [hb]

theorem filter_inY (iV : Fintype (VarT (M A))) (i : Kappa A) [DecidableEq (VarT (M A))]
    [DecidablePred fun v : VarT (M A) => NDInY (conOf i).1 v.1] :
    (Finset.univ.filter fun v : VarT (M A) => NDInY (conOf i).1 v.1) =
      varEquiv.finsetCongr (kY A i) := by
  ext v
  obtain ⟨⟨y, b⟩, rfl⟩ := varEquiv.surjective v
  rw [Finset.mem_filter, Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    varEquiv_apply, ndInY_iff]
  rcases i with ⟨x, b'⟩ | x | ⟨c, s⟩
  · simp [conOf, rowLitPt, litPt, inYS, kY, eq_comm, and_comm]
  · simp [conOf, rowPairPt, litPt, inYS, kY]
  · simp [conOf, rowClPt, litPt, inYS, kY]

theorem bound_aux [Finite A] [Nonempty A] (iV : Fintype (VarT (M A)))
    (dV : DecidableEq (VarT (M A)))
    (dX : ∀ c : ConT (M A), DecidablePred fun v : VarT (M A) => NDInX c.1 v.1)
    (dY : ∀ c : ConT (M A), DecidablePred fun v : VarT (M A) => NDInY c.1 v.1) :
    gBound (A × Bool) (kX A) (kY A) (kc A) =
      gBound (VarT (M A)) (fun c : ConT (M A) => Finset.univ.filter fun v : VarT (M A) =>
        NDInX c.1 v.1) (fun c : ConT (M A) => Finset.univ.filter fun v : VarT (M A) =>
        NDInY c.1 v.1) (fun c => cOf c.1) := by
  apply gBound_transport varEquiv
  · intro i
    exact ⟨conOf i, filter_inX _ i, filter_inY _ i, numOf_cNum i⟩
  · intro j
    obtain ⟨i, rfl⟩ := conOf_surj j
    exact ⟨i, filter_inX _ i, filter_inY _ i, numOf_cNum i⟩

theorem boundOf_eq [Finite A] [Nonempty A] :
    boundOf (M A) = gBound (A × Bool) (kX A) (kY A) (kc A) := by
  unfold boundOf
  exact (bound_aux _ _ _ _).symm

end Transport

end NDProof
