import Proof.WF

/-!
# Decoding a well-formed structure

For a finite structure `A` satisfying the well-formedness sentence, we
describe the timed CEA that `Spec.decode` reads from (any presentation of) `A`:
its states, clocks, transitions, predicates and clock conditions, in terms of
the elements of `A` and of their ranks along `lt`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedVariables false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A]

/-- The presentation of `A` along an arbitrary enumeration. -/
noncomputable abbrev S0 (A : Type) [L.Structure A] [Fintype A] : FinPresentation L :=
  FinPresentation.ofStructure (L := L) A

/-- The presentation of `A` along `lt`. -/
noncomputable abbrev CP (A : Type) [L.Structure A] [Fintype A] : FinPresentation L :=
  canon (S0 A)

theorem wf_S0 (h : WFP A) : Fin (S0 A).card ⊨ wfSentence := by
  have e := FinPresentation.equivOfStructure (L := L) A
  have hA : A ⊨ wfSentence := wfP_iff.mpr h
  exact (StrongHomClass.realize_sentence e wfSentence).mp hA

theorem lin_S0 (h : WFP A) : isLinB (S0 A) = true := isLinB_of_wf _ (wf_S0 h)

/-- The enumeration underlying `S0 A`. -/
noncomputable def eqv (A : Type) [L.Structure A] [Fintype A] : A ≃ Fin (S0 A).card :=
  Fintype.equivFin A

/-- The element at a position of `CP A`. -/
noncomputable def el (A : Type) [L.Structure A] [Fintype A] (k : Fin (CP A).card) : A :=
  (eqv A).symm (unrank (S0 A) k)

theorem CP_relBool {n : ℕ} (R : L.Relations n) (x : Fin n → Fin (CP A).card) :
    (CP A).relBool R x = decide (RelMap R (el A ∘ x)) := by
  rw [canon_relBool]
  rfl

theorem r1_CP (R : L.Relations 1) (k : Fin (CP A).card) :
    r1 (CP A) R k = decide (R1 R (el A k)) := by
  simp only [r1, CP_relBool]
  congr 2
  funext j; fin_cases j; rfl

theorem r2_CP (R : L.Relations 2) (k k' : Fin (CP A).card) :
    r2 (CP A) R k k' = decide (R2 R (el A k) (el A k')) := by
  simp only [r2, CP_relBool]
  congr 2
  funext j; fin_cases j <;> rfl

theorem r1_CP_iff (R : L.Relations 1) (k : Fin (CP A).card) :
    r1 (CP A) R k = true ↔ R1 R (el A k) := by
  rw [r1_CP]; exact decide_eq_true_iff

theorem r2_CP_iff (R : L.Relations 2) (k k' : Fin (CP A).card) :
    r2 (CP A) R k k' = true ↔ R2 R (el A k) (el A k') := by
  rw [r2_CP]; exact decide_eq_true_iff

/-- The position of an element. -/
noncomputable def pos (h : WFP A) (a : A) : Fin (CP A).card :=
  ⟨rank (S0 A) (eqv A a), rank_lt (lin_S0 h) _⟩

theorem el_pos (h : WFP A) (a : A) : el A (pos h a) = a := by
  have e : unrank (S0 A) ⟨rank (S0 A) (eqv A a), rank_lt (lin_S0 h) _⟩ = eqv A a :=
    unrank_eq (lin_S0 h) rfl
  exact (congrArg (eqv A).symm e).trans ((eqv A).symm_apply_apply a)

theorem pos_el (h : WFP A) (k : Fin (CP A).card) : pos h (el A k) = k := by
  apply Fin.ext
  simp only [el, pos]
  rw [Equiv.apply_symm_apply]
  exact rank_unrank (lin_S0 h) k

theorem el_injective (h : WFP A) : Function.Injective (el A) := by
  intro i j hij
  rw [← pos_el h i, ← pos_el h j, hij]

theorem pos_injective (h : WFP A) : Function.Injective (pos h) := by
  intro a b hab
  rw [← el_pos h a, ← el_pos h b, hab]

/-- The enumeration of `A` along `lt`, as an equivalence. -/
noncomputable def elE (h : WFP A) : Fin (CP A).card ≃ A where
  toFun := el A
  invFun := pos h
  left_inv := pos_el h
  right_inv := el_pos h

theorem card_CP : (CP A).card = Fintype.card A := rfl

private theorem rank_mono (h : WFP A) (a b : Fin (S0 A).card) (hab : ltB (S0 A) a b = true) :
    rank (S0 A) a < rank (S0 A) b := by
  have hl := isLinB_iff.mp (lin_S0 h)
  refine Finset.card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (hl c a b).2.1 hc hab
  · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
    simp [(hl a a a).1] at this

theorem lt_el_iff (h : WFP A) (i j : Fin (CP A).card) : Lt (el A i) (el A j) ↔ i < j := by
  have key : ∀ i j : Fin (CP A).card, Lt (el A i) (el A j) → i < j := by
    intro i j hij
    have hb : ltB (S0 A) (unrank (S0 A) i) (unrank (S0 A) j) = true := by
      simp only [ltB]
      change decide (RelMap sLt _) = true
      rw [decide_eq_true_iff]
      convert hij using 2
      rename_i x; fin_cases x <;> rfl
    have := rank_mono h _ _ hb
    have e1 := rank_unrank (lin_S0 h) i
    have e2 := rank_unrank (lin_S0 h) j
    exact Fin.lt_def.mpr (by omega)
  refine ⟨key i j, fun hij => ?_⟩
  rcases h.total (el A i) (el A j) with h1 | h1 | h1
  · exact h1
  · exact absurd (el_injective h h1) (ne_of_lt hij)
  · exact absurd (key j i h1) (not_lt.mpr hij.le)

theorem lt_iff_pos (h : WFP A) (a b : A) : Lt a b ↔ pos h a < pos h b := by
  rw [← lt_el_iff h, el_pos, el_pos]

/-! ### The decoded instance -/

variable (A) in
/-- The timed CEA decoded from `A`. -/
noncomputable def TA : Instance := decodeOrd (CP A)

theorem decode_S0 (h : WFP A) : decode (S0 A) = some (TA A) := by
  simp [decode, lin_S0 h, TA]

theorem problem_iff (h : WFP A) : problem A ↔ IsYes (TA A) := by
  constructor
  · rintro ⟨S, ⟨f⟩, T, hT, hY⟩
    have e : Fin (S0 A).card ≃[L] Fin S.card :=
      f.comp (FinPresentation.equivOfStructure (L := L) A).symm
    rw [← decode_iso (S0 A) S e, decode_S0 h] at hT
    cases hT
    exact hY
  · intro hY
    exact ⟨S0 A, ⟨FinPresentation.equivOfStructure (L := L) A⟩, TA A, decode_S0 h, hY⟩

/-- A downward-closed set of positions is an initial segment. -/
theorem mem_iff_lt_card {n : ℕ} (s : Finset (Fin n))
    (hs : ∀ i j : Fin n, j < i → i ∈ s → j ∈ s) (k : Fin n) : k ∈ s ↔ k.val < s.card := by
  constructor
  · intro hk
    have : Finset.Iic k ⊆ s := fun j hj => by
      rcases lt_or_eq_of_le (Finset.mem_Iic.mp hj) with hj | hj
      · exact hs k j hj hk
      · exact hj ▸ hk
    have := Finset.card_le_card this
    simp only [Fin.card_Iic] at this
    omega
  · intro hk
    by_contra hn
    have : s ⊆ Finset.Iio k := fun j hj => by
      rw [Finset.mem_Iio]
      by_contra hjk
      rcases lt_or_eq_of_le (not_lt.mp hjk) with h1 | h1
      · exact hn (hs j k h1 hj)
      · exact hn (h1 ▸ hj)
    have := Finset.card_le_card this
    simp only [Fin.card_Iio] at this
    omega

/-- A relation closed downward along `lt` holds exactly below its cardinality. -/
theorem seg_iff (h : WFP A) (R : L.Relations 1)
    (hR : ∀ a b : A, Lt a b → R1 R b → R1 R a) (a : A) :
    R1 R a ↔ (pos h a).val < (Finset.univ.filter fun k => r1 (CP A) R k).card := by
  have := mem_iff_lt_card (Finset.univ.filter fun k => r1 (CP A) R k) (fun i j hji hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r1_CP_iff] at hi ⊢
    exact hR _ _ ((lt_el_iff h j i).mpr hji) hi) (pos h a)
  rw [← this]
  simp [r1_CP_iff, el_pos]

theorem state_iff (h : WFP A) (a : A) : R1 sState a ↔ (pos h a).val < (TA A).numStates :=
  seg_iff h sState (fun a b hab hb => ((h.pre a b hab).2.1 hb)) a

theorem var_iff (h : WFP A) (a : A) : R1 sVar a ↔ (pos h a).val < (TA A).numVars :=
  seg_iff h sVar (fun a b hab hb => ((h.pre a b hab).2.2.1 hb)) a

theorem clock_iff (h : WFP A) (a : A) : R1 sClock a ↔ (pos h a).val < (TA A).numClocks :=
  seg_iff h sClock (fun a b hab hb => ((h.pre a b hab).2.2.2 hb)) a

/-- The unique `y` with `R x y`, when there is one. -/
noncomputable def uq (R : L.Relations 2) (x : A) : A :=
  if hx : ∃ y, R2 R x y then Classical.choose hx else x

theorem uq_spec {R : L.Relations 2} {x : A} (hu : Uniq R x) :
    R2 R x (uq R x) ∧ ∀ z, R2 R x z → z = uq R x := by
  obtain ⟨y, hy, hy'⟩ := hu
  have hx : ∃ y, R2 R x y := ⟨y, hy⟩
  have : R2 R x (uq R x) := by
    rw [uq, dite_cond_eq_true (eq_true hx)]; exact Classical.choose_spec hx
  exact ⟨this, fun z hz => (hy' z hz).trans (hy' _ this).symm⟩

theorem firstE_uq (h : WFP A) {R : L.Relations 2} {x : A} (hu : Uniq R x) :
    firstE (CP A) (r2 (CP A) R (pos h x)) = some (pos h (uq R x)) := by
  apply firstE_eq
  intro c
  rw [r2_CP_iff, el_pos]
  constructor
  · intro hc
    have := (uq_spec hu).2 _ hc
    rw [← this, pos_el]
  · rintro rfl
    rw [el_pos]
    exact (uq_spec hu).1

theorem firstE_none (h : WFP A) {R : L.Relations 2} {x : A} (hn : ∀ y, ¬ R2 R x y) :
    firstE (CP A) (r2 (CP A) R (pos h x)) = none := by
  simp only [firstE, List.find?_eq_none, List.mem_finRange, r2_CP, el_pos, true_implies]
  intro c
  simpa using hn (el A c)

theorem firstN_uq (h : WFP A) {R : L.Relations 2} {x : A} (hu : Uniq R x) :
    firstN (CP A) (r2 (CP A) R (pos h x)) = (pos h (uq R x)).val := by
  simp [firstN, firstE_uq h hu]

theorem setOf_eq' (h : WFP A) (R : L.Relations 2) (x : A) :
    Spec.setOf (CP A) R (pos h x) =
      (Finset.univ.filter fun y => R2 R x y).image fun y => (pos h y).val := by
  ext v
  simp only [Spec.setOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [r2_CP_iff, el_pos] at hc
    exact ⟨el A c, hc, by rw [pos_el]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨pos h y, ?_, rfl⟩
    rw [r2_CP_iff, el_pos, el_pos]; exact hy

theorem numOf_eq' (h : WFP A) (R : L.Relations 2) (x : A) :
    numOf (CP A) R (pos h x) = ∑ y ∈ Finset.univ.filter (fun y => R2 R x y), 2 ^ (pos h y).val := by
  simp only [numOf]
  refine Finset.sum_equiv (elE h) (fun c => ?_) (fun c _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, r2_CP_iff, el_pos]
    rfl
  · simp only [elE, Equiv.coe_fn_mk, pos_el]

theorem trans_mem_iff (τ : Transition) :
    τ ∈ (TA A).trans ↔ ∃ k, r1 (CP A) (sKind .trans) k = true ∧ decT (CP A) k = τ := by
  simp [TA, decodeOrd]

/-! ### Trees -/

section Trees

variable (A)

/-- The predicate rooted at a position, read without a budget. -/
noncomputable def treeP (k : Fin (CP A).card) : Pred :=
  if r1 (CP A) (sKind .pType) k then .typeIs (numOf (CP A) sIdBit k)
  else if r1 (CP A) (sKind .pAttr) k then
    .attr (numOf (CP A) sIdBit k) (cmpOf (CP A) k)
      (if r1 (CP A) sNeg k then -(numOf (CP A) sNumBit k : ℤ) else (numOf (CP A) sNumBit k : ℤ))
      (numOf (CP A) sDenBit k)
  else if r1 (CP A) (sKind .pInter) k then
    match firstE (CP A) (r2 (CP A) sLeft k), firstE (CP A) (r2 (CP A) sRight k) with
    | some l, some r =>
      if hl : k < l then if hr : k < r then .inter (treeP l) (treeP r) else .top else .top
    | _, _ => .top
  else if r1 (CP A) (sKind .pCompl) k then
    match firstE (CP A) (r2 (CP A) sLeft k) with
    | some c => if hc : k < c then .compl (treeP c) else .top
    | none => .top
  else .top
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

/-- The clock condition rooted at a position, read without a budget. -/
noncomputable def treeG (k : Fin (CP A).card) : ClockCond :=
  if r1 (CP A) (sKind .cAtom) k then
    .atom (firstN (CP A) (r2 (CP A) sAclock k)) (cmpOf (CP A) k) (numOf (CP A) sNumBit k)
      (numOf (CP A) sDenBit k)
  else if r1 (CP A) (sKind .cAnd) k then
    match firstE (CP A) (r2 (CP A) sLeft k), firstE (CP A) (r2 (CP A) sRight k) with
    | some l, some r =>
      if hl : k < l then if hr : k < r then .and (treeG l) (treeG r) else .top else .top
    | _, _ => .top
  else if r1 (CP A) (sKind .cOr) k then
    match firstE (CP A) (r2 (CP A) sLeft k), firstE (CP A) (r2 (CP A) sRight k) with
    | some l, some r =>
      if hl : k < l then if hr : k < r then .or (treeG l) (treeG r) else .top else .top
    | _, _ => .top
  else .top
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

/-- The nodes below a position (the position, and those below its children). -/
noncomputable def desc (k : Fin (CP A).card) : Finset (Fin (CP A).card) :=
  insert k
    ((match firstE (CP A) (r2 (CP A) sLeft k) with
      | some l => if hl : k < l then desc l else ∅
      | none => ∅) ∪
    (match firstE (CP A) (r2 (CP A) sRight k) with
      | some r => if hr : k < r then desc r else ∅
      | none => ∅))
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

end Trees

section TreeFacts

variable (h : WFP A)
include h

omit [Fintype A] in
theorem kd_unique {a : A} {k k' : Kind} (hk : Kd k a) (hk' : Kd k' a) : k = k' :=
  h.sortU a k k' hk hk'

omit [Fintype A] in
theorem not_kd {a : A} {k k' : Kind} (hk : Kd k a) (hne : k' ≠ k) : ¬ Kd k' a :=
  fun hk' => hne (kd_unique h hk' hk)

/-- The left child of a position. -/
noncomputable def lc (k : Fin (CP A).card) : Fin (CP A).card := pos h (uq sLeft (el A k))
/-- The right child of a position. -/
noncomputable def rc (k : Fin (CP A).card) : Fin (CP A).card := pos h (uq sRight (el A k))

theorem lt_of_left {k c : Fin (CP A).card} (hc : R2 sLeft (el A k) (el A c)) : k < c :=
  (lt_el_iff h k c).mp ((h.binary _ _).2.2.2.2.2.2.1 hc).1

theorem lt_of_right {k c : Fin (CP A).card} (hc : R2 sRight (el A k) (el A c)) : k < c :=
  (lt_el_iff h k c).mp ((h.binary _ _).2.2.2.2.2.2.2.1 hc).1

theorem fe_bin (k : Fin (CP A).card) (hk : Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k)) :
    firstE (CP A) (r2 (CP A) sLeft k) = some (lc h k) ∧
    firstE (CP A) (r2 (CP A) sRight k) = some (rc h k) ∧
    k < lc h k ∧ k < rc h k ∧ lc h k ≠ rc h k ∧
    R2 sLeft (el A k) (el A (lc h k)) ∧ R2 sRight (el A k) (el A (rc h k)) := by
  obtain ⟨hl, hr⟩ := (h.children (el A k)).1 hk
  have e1 := firstE_uq h hl
  have e2 := firstE_uq h hr
  rw [pos_el] at e1 e2
  have s1 := (uq_spec hl).1
  have s2 := (uq_spec hr).1
  have s1' : R2 sLeft (el A k) (el A (lc h k)) := by simp only [lc, el_pos]; exact s1
  have s2' : R2 sRight (el A k) (el A (rc h k)) := by simp only [rc, el_pos]; exact s2
  refine ⟨e1, e2, lt_of_left h s1', lt_of_right h s2', fun heq => ?_, s1', s2'⟩
  rw [heq] at s1'
  exact h.side _ _ ⟨s1', s2'⟩

theorem fe_compl (k : Fin (CP A).card) (hk : Kd .pCompl (el A k)) :
    firstE (CP A) (r2 (CP A) sLeft k) = some (lc h k) ∧
    firstE (CP A) (r2 (CP A) sRight k) = none ∧ k < lc h k ∧
    R2 sLeft (el A k) (el A (lc h k)) := by
  obtain ⟨hl, hr⟩ := (h.children (el A k)).2.1 hk
  have e1 := firstE_uq h hl
  have e2 := firstE_none h hr
  rw [pos_el] at e1 e2
  have s1' : R2 sLeft (el A k) (el A (lc h k)) := by simp only [lc, el_pos]; exact (uq_spec hl).1
  exact ⟨e1, e2, lt_of_left h s1', s1'⟩

theorem no_left_right (k : Fin (CP A).card)
    (hk : ¬ (Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k) ∨ Kd .pCompl (el A k))) :
    firstE (CP A) (r2 (CP A) sLeft k) = none ∧ firstE (CP A) (r2 (CP A) sRight k) = none := by
  have hnone : ∀ y, ¬ R2 sLeft (el A k) y ∧ ¬ R2 sRight (el A k) y := by
    intro y
    obtain ⟨kk, hkk⟩ := h.sort (el A k)
    have leafOrNot : IsLeaf (el A k) ∨ ¬ (IsPN (el A k) ∨ IsGN (el A k)) := by
      cases kk
      all_goals first
        | (left; simp only [IsLeaf]; tauto)
        | (right; simp only [IsPN, IsGN, not_or]
           refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> exact not_kd h hkk (by decide))

    rcases leafOrNot with hl | hn
    · exact (h.children (el A k)).2.2 hl y
    · refine ⟨fun h1 => hn ?_, fun h1 => hn ?_⟩
      · rcases ((h.binary _ _).2.2.2.2.2.2.1 h1).2 with h2 | h2
        · exact Or.inl h2.1
        · exact Or.inr h2.1
      · rcases ((h.binary _ _).2.2.2.2.2.2.2.1 h1).2 with h2 | h2
        · exact Or.inl h2.1
        · exact Or.inr h2.1
  refine ⟨?_, ?_⟩
  · have := firstE_none h (R := sLeft) (x := el A k) (fun y => (hnone y).1)
    rwa [pos_el] at this
  · have := firstE_none h (R := sRight) (x := el A k) (fun y => (hnone y).2)
    rwa [pos_el] at this

macro "kdne" h:term "," hk:term : tactic =>
  `(tactic| exact fun hh => absurd (kd_unique $h $hk hh) (by decide))

omit h in
/-- The kind of a position, as a decision of the `r1` tests. -/
theorem r1_kind (k : Fin (CP A).card) (kk : Kind) :
    r1 (CP A) (sKind kk) k = decide (Kd kk (el A k)) := r1_CP _ _

theorem treeP_inter (k : Fin (CP A).card) (hk : Kd .pInter (el A k)) :
    treeP A k = .inter (treeP A (lc h k)) (treeP A (rc h k)) := by
  obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k (Or.inl hk)
  have n1 : ¬ Kd .pType (el A k) := by kdne h, hk
  have n2 : ¬ Kd .pAttr (el A k) := by kdne h, hk
  rw [treeP]; simp [r1_kind, n1, n2, hk, e1, e2, l1, l2]

theorem treeP_compl (k : Fin (CP A).card) (hk : Kd .pCompl (el A k)) :
    treeP A k = .compl (treeP A (lc h k)) := by
  obtain ⟨e1, e2, l1, -⟩ := fe_compl h k hk
  have n1 : ¬ Kd .pType (el A k) := by kdne h, hk
  have n2 : ¬ Kd .pAttr (el A k) := by kdne h, hk
  have n3 : ¬ Kd .pInter (el A k) := by kdne h, hk
  rw [treeP]; simp [r1_kind, n1, n2, n3, hk, e1, l1]

omit h in
theorem treeP_type (k : Fin (CP A).card) (hk : Kd .pType (el A k)) :
    treeP A k = .typeIs (numOf (CP A) sIdBit k) := by
  rw [treeP]; simp [r1_kind, hk]

theorem treeP_attr (k : Fin (CP A).card) (hk : Kd .pAttr (el A k)) :
    treeP A k = .attr (numOf (CP A) sIdBit k) (cmpOf (CP A) k)
      (if r1 (CP A) sNeg k then -(numOf (CP A) sNumBit k : ℤ) else (numOf (CP A) sNumBit k : ℤ))
      (numOf (CP A) sDenBit k) := by
  have n1 : ¬ Kd .pType (el A k) := by kdne h, hk
  rw [treeP]; simp [r1_kind, n1, hk]

omit h in
theorem treeP_other (k : Fin (CP A).card)
    (hk : ¬ (Kd .pType (el A k) ∨ Kd .pAttr (el A k) ∨ Kd .pInter (el A k) ∨ Kd .pCompl (el A k))) :
    treeP A k = .top := by
  simp only [not_or] at hk
  rw [treeP]; simp [r1_kind, hk]

theorem treeG_and (k : Fin (CP A).card) (hk : Kd .cAnd (el A k)) :
    treeG A k = .and (treeG A (lc h k)) (treeG A (rc h k)) := by
  obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inl hk))
  have n1 : ¬ Kd .cAtom (el A k) := by kdne h, hk
  rw [treeG]; simp [r1_kind, n1, hk, e1, e2, l1, l2]

theorem treeG_or (k : Fin (CP A).card) (hk : Kd .cOr (el A k)) :
    treeG A k = .or (treeG A (lc h k)) (treeG A (rc h k)) := by
  obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inr hk))
  have n1 : ¬ Kd .cAtom (el A k) := by kdne h, hk
  have n2 : ¬ Kd .cAnd (el A k) := by kdne h, hk
  rw [treeG]; simp [r1_kind, n1, n2, hk, e1, e2, l1, l2]

omit h in
theorem treeG_atom (k : Fin (CP A).card) (hk : Kd .cAtom (el A k)) :
    treeG A k = .atom (firstN (CP A) (r2 (CP A) sAclock k)) (cmpOf (CP A) k)
      (numOf (CP A) sNumBit k) (numOf (CP A) sDenBit k) := by
  rw [treeG]; simp [r1_kind, hk]

omit h in
theorem treeG_other (k : Fin (CP A).card)
    (hk : ¬ (Kd .cAtom (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k))) :
    treeG A k = .top := by
  simp only [not_or] at hk
  rw [treeG]; simp [r1_kind, hk]

theorem desc_bin (k : Fin (CP A).card)
    (hk : Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k)) :
    desc A k = insert k (desc A (lc h k) ∪ desc A (rc h k)) := by
  obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k hk
  rw [desc]; simp [e1, e2, l1, l2]

theorem desc_compl (k : Fin (CP A).card) (hk : Kd .pCompl (el A k)) :
    desc A k = insert k (desc A (lc h k)) := by
  obtain ⟨e1, e2, l1, -⟩ := fe_compl h k hk
  rw [desc]; simp [e1, e2, l1]

theorem desc_leaf (k : Fin (CP A).card)
    (hk : ¬ (Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k) ∨ Kd .pCompl (el A k))) :
    desc A k = {k} := by
  obtain ⟨e1, e2⟩ := no_left_right h k hk
  rw [desc]; simp [e1, e2]

omit h in
/-- The four shapes of a position. -/
theorem shape (k : Fin (CP A).card) :
    (Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k)) ∨ Kd .pCompl (el A k) ∨
    ¬ (Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k) ∨ Kd .pCompl (el A k)) := by
  tauto

/-- `y` is the parent of `z` through a left or right edge. -/
abbrev ChildE (y z : Fin (CP A).card) : Prop :=
  R2 sLeft (el A y) (el A z) ∨ R2 sRight (el A y) (el A z)

theorem child_unique {y y' z : Fin (CP A).card} (hy : ChildE y z) (hy' : ChildE y' z) :
    y = y' := by
  have : el A y = el A y' := h.parent _ _ (el A z)
    (by rcases hy with hy | hy <;> simp [Par, hy])
    (by rcases hy' with hy | hy <;> simp [Par, hy])
  exact el_injective h this

theorem child_lt {y z : Fin (CP A).card} (hy : ChildE y z) : y < z := by
  rcases hy with hy | hy
  · exact lt_of_left h hy
  · exact lt_of_right h hy

theorem desc_ge (k : Fin (CP A).card) : ∀ z ∈ desc A k, k ≤ z := by
  intro z hz
  rcases shape k with hk | hk | hk
  · obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k hk
    rw [desc_bin h k hk] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    rcases Finset.mem_union.mp hz with hz | hz
    · exact l1.le.trans (desc_ge (lc h k) z hz)
    · exact l2.le.trans (desc_ge (rc h k) z hz)
  · obtain ⟨-, -, l1, -⟩ := fe_compl h k hk
    rw [desc_compl h k hk] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · exact l1.le.trans (desc_ge (lc h k) z hz)
  · rw [desc_leaf h k hk] at hz
    rw [Finset.mem_singleton.mp hz]
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem desc_parent (k : Fin (CP A).card) :
    ∀ z ∈ desc A k, z = k ∨ ∃ y ∈ desc A k, ChildE y z := by
  intro z hz
  rcases shape k with hk | hk | hk
  · obtain ⟨-, -, l1, l2, -, s1, s2⟩ := fe_bin h k hk
    rw [desc_bin h k hk] at hz ⊢
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inl rfl
    right
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases desc_parent (lc h k) z hz with rfl | ⟨y, hy, hyz⟩
      · exact ⟨k, Finset.mem_insert_self _ _, Or.inl s1⟩
      · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_left _ hy), hyz⟩
    · rcases desc_parent (rc h k) z hz with rfl | ⟨y, hy, hyz⟩
      · exact ⟨k, Finset.mem_insert_self _ _, Or.inr s2⟩
      · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ hy), hyz⟩
  · obtain ⟨-, -, l1, s1⟩ := fe_compl h k hk
    rw [desc_compl h k hk] at hz ⊢
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inl rfl
    right
    rcases desc_parent (lc h k) z hz with rfl | ⟨y, hy, hyz⟩
    · exact ⟨k, Finset.mem_insert_self _ _, Or.inl s1⟩
    · exact ⟨y, Finset.mem_insert_of_mem hy, hyz⟩
  · rw [desc_leaf h k hk] at hz
    exact Or.inl (Finset.mem_singleton.mp hz)
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem desc_disj_aux (k : Fin (CP A).card)
    (hk : Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k)) (z : Fin (CP A).card) :
    z ∈ desc A (lc h k) → z ∈ desc A (rc h k) → False := by
  obtain ⟨-, -, l1, l2, hne, s1, s2⟩ := fe_bin h k hk
  intro h1 h2
  rcases desc_parent h _ z h1 with e1 | ⟨y1, hy1, c1⟩ <;>
    rcases desc_parent h _ z h2 with e2 | ⟨y2, hy2, c2⟩
  · exact hne (e1.symm.trans e2)
  · subst e1
    have := child_unique h c2 (Or.inl s1)
    subst this
    exact absurd (desc_ge h _ _ hy2) (not_le.mpr l2)
  · subst e2
    have := child_unique h c1 (Or.inr s2)
    subst this
    exact absurd (desc_ge h _ _ hy1) (not_le.mpr l1)
  · have := child_unique h c1 c2
    subst this
    exact desc_disj_aux k hk y1 hy1 hy2
termination_by z.val
decreasing_by exact child_lt h c1

theorem card_desc_bin (k : Fin (CP A).card)
    (hk : Kd .pInter (el A k) ∨ Kd .cAnd (el A k) ∨ Kd .cOr (el A k)) :
    (desc A k).card = 1 + (desc A (lc h k)).card + (desc A (rc h k)).card := by
  obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k hk
  rw [desc_bin h k hk, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint]
  · omega
  · exact Finset.disjoint_left.mpr fun z h1 h2 => desc_disj_aux h k hk z h1 h2
  · intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact absurd (desc_ge h _ _ hm) (not_le.mpr l1)
    · exact absurd (desc_ge h _ _ hm) (not_le.mpr l2)

theorem card_desc_compl (k : Fin (CP A).card) (hk : Kd .pCompl (el A k)) :
    (desc A k).card = 1 + (desc A (lc h k)).card := by
  obtain ⟨-, -, l1, -⟩ := fe_compl h k hk
  rw [desc_compl h k hk, Finset.card_insert_of_notMem]
  · omega
  · intro hm
    exact absurd (desc_ge h _ _ hm) (not_le.mpr l1)

theorem pcnt_le_desc (k : Fin (CP A).card) : pcnt (treeP A k) ≤ (desc A k).card := by
  by_cases hi : Kd .pInter (el A k)
  · rw [treeP_inter h k hi, card_desc_bin h k (Or.inl hi)]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inl hi)
    have := pcnt_le_desc (lc h k)
    have := pcnt_le_desc (rc h k)
    simp only [pcnt]; omega
  by_cases hc : Kd .pCompl (el A k)
  · rw [treeP_compl h k hc, card_desc_compl h k hc]
    obtain ⟨-, -, l1, -⟩ := fe_compl h k hc
    have := pcnt_le_desc (lc h k)
    simp only [pcnt]; omega
  have : 1 ≤ (desc A k).card := Finset.card_pos.mpr ⟨k, by rw [desc]; simp⟩
  by_cases ht : Kd .pType (el A k)
  · rw [treeP_type k ht]; simpa [pcnt] using this
  by_cases ha : Kd .pAttr (el A k)
  · rw [treeP_attr h k ha]; simpa [pcnt] using this
  rw [treeP_other k (by tauto)]; simpa [pcnt] using this
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem gcnt_le_desc (k : Fin (CP A).card) : gcnt (treeG A k) ≤ (desc A k).card := by
  by_cases ha : Kd .cAnd (el A k)
  · rw [treeG_and h k ha, card_desc_bin h k (Or.inr (Or.inl ha))]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inl ha))
    have := gcnt_le_desc (lc h k)
    have := gcnt_le_desc (rc h k)
    simp only [gcnt]; omega
  by_cases ho : Kd .cOr (el A k)
  · rw [treeG_or h k ho, card_desc_bin h k (Or.inr (Or.inr ho))]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inr ho))
    have := gcnt_le_desc (lc h k)
    have := gcnt_le_desc (rc h k)
    simp only [gcnt]; omega
  have : 1 ≤ (desc A k).card := Finset.card_pos.mpr ⟨k, by rw [desc]; simp⟩
  by_cases ht : Kd .cAtom (el A k)
  · rw [treeG_atom k ht]; simpa [gcnt] using this
  rw [treeG_other k (by tauto)]; simpa [gcnt] using this
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

open Coding in
theorem decPF_tree (k : Fin (CP A).card) : ∀ f m : ℕ, pcnt (treeP A k) ≤ f → pcnt (treeP A k) ≤ m →
    (Budget.fixAux (decPF (CP A)) f k).raw m = some (treeP A k, m - pcnt (treeP A k)) := by
  intro f m hf hm
  have hp := pcnt_pos (treeP A k)
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Budget.raw_fixAux_succ]
  by_cases ht : Kd .pType (el A k)
  · rw [treeP_type k ht]; simp [decPF, r1_kind, ht, pcnt]
  by_cases ha : Kd .pAttr (el A k)
  · rw [treeP_attr h k ha]; simp [decPF, r1_kind, ht, ha, pcnt]
  by_cases hi : Kd .pInter (el A k)
  · obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k (Or.inl hi)
    have hk := treeP_inter h k hi
    rw [hk] at hf hm ⊢
    simp only [pcnt] at hf hm
    have i1 := decPF_tree (lc h k) f m (by omega) (by omega)
    have i2 := decPF_tree (rc h k) f (m - pcnt (treeP A (lc h k))) (by omega) (by omega)
    simp only [decPF, r1_kind, ht, ha, hi, decide_false, decide_true, Bool.false_eq_true,
      if_false, if_true, e1, e2]
    simp only [bind, i1, i2, Budget.raw_pure, pcnt]
    congr 2
    omega
  by_cases hc : Kd .pCompl (el A k)
  · obtain ⟨e1, e2, l1, -⟩ := fe_compl h k hc
    have hk := treeP_compl h k hc
    rw [hk] at hf hm ⊢
    simp only [pcnt] at hf hm
    have i1 := decPF_tree (lc h k) f m (by omega) (by omega)
    simp only [decPF, r1_kind, ht, ha, hi, hc, decide_false, decide_true, Bool.false_eq_true,
      if_false, if_true, e1]
    simp only [bind, i1, Budget.raw_pure, pcnt]
    congr 2
    omega
  · rw [treeP_other k (by tauto)]
    simp [decPF, r1_kind, ht, ha, hi, hc, pcnt]
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

open Coding in
theorem decGF_tree (k : Fin (CP A).card) : ∀ f m : ℕ, gcnt (treeG A k) ≤ f → gcnt (treeG A k) ≤ m →
    (Budget.fixAux (decGF (CP A)) f k).raw m = some (treeG A k, m - gcnt (treeG A k)) := by
  intro f m hf hm
  have hp := gcnt_pos (treeG A k)
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Budget.raw_fixAux_succ]
  by_cases ht : Kd .cAtom (el A k)
  · rw [treeG_atom k ht]; simp [decGF, r1_kind, ht, gcnt]
  by_cases ha : Kd .cAnd (el A k)
  · obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inl ha))
    have hk := treeG_and h k ha
    rw [hk] at hf hm ⊢
    simp only [gcnt] at hf hm
    have i1 := decGF_tree (lc h k) f m (by omega) (by omega)
    have i2 := decGF_tree (rc h k) f (m - gcnt (treeG A (lc h k))) (by omega) (by omega)
    simp only [decGF, r1_kind, ht, ha, decide_false, decide_true, Bool.false_eq_true,
      if_false, if_true, e1, e2]
    simp only [bind, i1, i2, Budget.raw_pure, gcnt]
    congr 2
    omega
  by_cases ho : Kd .cOr (el A k)
  · obtain ⟨e1, e2, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inr ho))
    have hk := treeG_or h k ho
    rw [hk] at hf hm ⊢
    simp only [gcnt] at hf hm
    have i1 := decGF_tree (lc h k) f m (by omega) (by omega)
    have i2 := decGF_tree (rc h k) f (m - gcnt (treeG A (lc h k))) (by omega) (by omega)
    simp only [decGF, r1_kind, ht, ha, ho, decide_false, decide_true, Bool.false_eq_true,
      if_false, if_true, e1, e2]
    simp only [bind, i1, i2, Budget.raw_pure, gcnt]
    congr 2
    omega
  · rw [treeG_other k (by tauto)]
    simp [decGF, r1_kind, ht, ha, ho, gcnt]
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem decP_eq (k : Fin (CP A).card) : decP (CP A) k = treeP A k := by
  have hb : pcnt (treeP A k) ≤ (CP A).card :=
    (pcnt_le_desc h k).trans ((Finset.card_le_univ _).trans (by simp))
  have e := decPF_tree h k (CP A).card (CP A).card hb hb
  simp only [decP, Coding.Budget.run, decPB_eq, Coding.Budget.raw_fix, e]
  rfl

theorem decG_eq (k : Fin (CP A).card) : decG (CP A) k = treeG A k := by
  have hb : gcnt (treeG A k) ≤ (CP A).card :=
    (gcnt_le_desc h k).trans ((Finset.card_le_univ _).trans (by simp))
  have e := decGF_tree h k (CP A).card (CP A).card hb hb
  simp only [decG, Coding.Budget.run, decGB_eq, Coding.Budget.raw_fix, e]
  rfl

end TreeFacts

/-! ### The decoded transitions and well-formedness -/

section Inst

variable (h : WFP A)
include h

/-- The transition decoded from a transition element. -/
noncomputable def trE (t : A) : Transition where
  src := (pos h (uq sSrc t)).val
  pred := treeP A (pos h (uq sPRoot t))
  guard := treeG A (pos h (uq sGRoot t))
  labels := (Finset.univ.filter fun y => R2 sLabel t y).image fun y => (pos h y).val
  resets := (Finset.univ.filter fun y => R2 sReset t y).image fun y => (pos h y).val
  dst := (pos h (uq sDst t)).val

theorem decT_eq (t : A) (ht : Kd .trans t) : decT (CP A) (pos h t) = trE h t := by
  obtain ⟨hs, hd, hp, hg⟩ := h.fields t ht
  simp only [decT, trE, firstN_uq h hs, firstN_uq h hd, firstE_uq h hp, firstE_uq h hg,
    decP_eq h, decG_eq h, setOf_eq' h]

theorem mem_trans_iff (τ : Transition) :
    τ ∈ (TA A).trans ↔ ∃ t, Kd .trans t ∧ τ = trE h t := by
  rw [trans_mem_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [r1_kind] at hk
    have hk' : Kd .trans (el A k) := of_decide_eq_true hk
    refine ⟨el A k, hk', ?_⟩
    rw [← decT_eq h _ hk', pos_el]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨pos h t, ?_, decT_eq h t ht⟩
    rw [r1_kind, el_pos]; exact decide_eq_true ht

omit [Fintype A] in
/-- The initial element. -/
noncomputable def initE : A := Classical.choose h.init

omit [Fintype A] in
theorem initE_spec : R1 sInit (initE h) ∧ ∀ b, R1 sInit b → b = initE h :=
  Classical.choose_spec h.init

theorem init_eq : (TA A).init = (pos h (initE h)).val := by
  show firstN (CP A) (r1 (CP A) sInit) = _
  refine firstN_eq _ _ _ (pos h (initE h)).isLt ?_
  intro c
  rw [r1_CP_iff]
  constructor
  · intro hc
    rw [← (initE_spec h).2 _ hc, pos_el]
  · intro hc
    have : c = pos h (initE h) := Fin.ext hc
    rw [this, el_pos]; exact (initE_spec h).1

theorem final_eq : (TA A).final =
    (Finset.univ.filter fun a => R1 sFinal a).image fun a => (pos h a).val := by
  ext v
  simp only [TA, decodeOrd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    r1_CP_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨el A c, hc, by rw [pos_el]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨pos h a, by rwa [el_pos], rfl⟩

omit h in
theorem cmpOf_eq (k : Fin (CP A).card) (c : Cmp) (hc : R1 (sOp c) (el A k))
    (hu : ∀ c', R1 (sOp c') (el A k) → c' = c) : cmpOf (CP A) k = c := by
  have hn : ∀ c', c' ≠ c → r1 (CP A) (sOp c') k = false := by
    intro c' hne
    rw [r1_CP]
    exact decide_eq_false fun hh => hne (hu c' hh)
  have hy : r1 (CP A) (sOp c) k = true := by rw [r1_CP]; exact decide_eq_true hc
  cases c <;> simp [cmpOf, hy, hn]

theorem numOf_pos (k : Fin (CP A).card) (R : L.Relations 2) (hb : ∃ b, R2 R (el A k) b) :
    0 < numOf (CP A) R k := by
  obtain ⟨b, hb⟩ := hb
  have := numOf_eq' h R (el A k)
  rw [pos_el] at this
  rw [this]
  exact Finset.sum_pos (fun _ _ => by positivity) ⟨b, by simpa using hb⟩

theorem treeP_wf (k : Fin (CP A).card) : (treeP A k).WellFormed := by
  by_cases hi : Kd .pInter (el A k)
  · rw [treeP_inter h k hi]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inl hi)
    exact ⟨treeP_wf (lc h k), treeP_wf (rc h k)⟩
  by_cases hc : Kd .pCompl (el A k)
  · rw [treeP_compl h k hc]
    obtain ⟨-, -, l1, -⟩ := fe_compl h k hc
    exact treeP_wf (lc h k)
  by_cases ht : Kd .pType (el A k)
  · rw [treeP_type k ht]; trivial
  by_cases ha : Kd .pAttr (el A k)
  · rw [treeP_attr h k ha]
    exact (numOf_pos h k sDenBit ((h.atoms _).1 (Or.inl ha)).2.2).ne'
  rw [treeP_other k (by tauto)]; trivial
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem treeG_wf (k : Fin (CP A).card) : (treeG A k).WellFormed ∧
    (treeG A k).clocks ⊆ Finset.range (TA A).numClocks := by
  by_cases ha : Kd .cAnd (el A k)
  · rw [treeG_and h k ha]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inl ha))
    have i1 := treeG_wf (lc h k)
    have i2 := treeG_wf (rc h k)
    exact ⟨⟨i1.1, i2.1⟩, Finset.union_subset i1.2 i2.2⟩
  by_cases ho : Kd .cOr (el A k)
  · rw [treeG_or h k ho]
    obtain ⟨-, -, l1, l2, -⟩ := fe_bin h k (Or.inr (Or.inr ho))
    have i1 := treeG_wf (lc h k)
    have i2 := treeG_wf (rc h k)
    exact ⟨⟨i1.1, i2.1⟩, Finset.union_subset i1.2 i2.2⟩
  by_cases ht : Kd .cAtom (el A k)
  · rw [treeG_atom k ht]
    have hu := (h.atoms _).2 ht
    refine ⟨(numOf_pos h k sDenBit ((h.atoms _).1 (Or.inr ht)).2.2).ne', ?_⟩
    have e := firstN_uq h hu
    rw [pos_el] at e
    simp only [ClockCond.clocks, Finset.singleton_subset_iff, Finset.mem_range, e]
    exact (clock_iff h _).mp ((h.binary _ _).2.2.2.2.2.2.2.2.1 (uq_spec hu).1).2
  rw [treeG_other k (by tauto)]
  exact ⟨trivial, by simp [ClockCond.clocks]⟩
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

theorem TA_wf : (TA A).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · rw [init_eq h]
    exact (state_iff h _).mp ((h.index _).2.2.2.1 (initE_spec h).1)
  · intro f hf
    rw [final_eq h] at hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact (state_iff h _).mp ((h.index _).2.2.2.2 (Finset.mem_filter.mp ha).2)
  · intro τ hτ
    obtain ⟨t, ht, rfl⟩ := (mem_trans_iff h τ).mp hτ
    obtain ⟨hs, hd, hp, hg⟩ := h.fields t ht
    refine ⟨?_, ?_, ?_, ?_, (treeG_wf h _).2, (treeG_wf h _).1, treeP_wf h _⟩
    · exact (state_iff h _).mp ((h.binary _ _).1 (uq_spec hs).1).2
    · exact (state_iff h _).mp ((h.binary _ _).2.1 (uq_spec hd).1).2
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr ((var_iff h _).mp ((h.binary _ _).2.2.1
        (Finset.mem_filter.mp hy).2).2)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr ((clock_iff h _).mp ((h.binary _ _).2.2.2.1
        (Finset.mem_filter.mp hy).2).2)

theorem problem_iff_sync : problem A ↔ HasSynchronousResets (TA A) := by
  rw [problem_iff h]
  exact ⟨fun hy => hy.2, fun hs => ⟨TA_wf h, hs⟩⟩

end Inst

end Proof
