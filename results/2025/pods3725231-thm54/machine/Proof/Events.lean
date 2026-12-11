import Proof.Runs

/-!
# Small witness events

An event satisfying some predicates of an instance can be replaced by one of bounded size:
its type is one of the types tested by the instance or a fresh one, and its attribute values are
rounded to the grid of half the inverse of the product of the denominators, which preserves the
comparisons with the constants of the instance.
-/

namespace Memb

open Problem Hard

def _root_.Problem.Pred.attrs : Pred → List (ℕ × Cmp × ℤ × ℕ)
  | .top => []
  | .typeIs _ => []
  | .attr A op num den => [(A, op, num, den)]
  | .inter P₁ P₂ => P₁.attrs ++ P₂.attrs
  | .compl P => P.attrs

def _root_.Problem.Pred.types : Pred → List ℕ
  | .top => []
  | .typeIs R => [R]
  | .attr .. => []
  | .inter P₁ P₂ => P₁.types ++ P₂.types
  | .compl P => P.types

/-- Events that agree on the atoms of a predicate satisfy it together. -/
theorem sat_congr {e e' : Event} {P : Pred} (ht : ∀ R ∈ P.types, e.type = R ↔ e'.type = R)
    (ha : ∀ a ∈ P.attrs, (∃ v, e.val a.1 = some v ∧ a.2.1.holds v ((a.2.2.1 : ℚ) / a.2.2.2)) ↔
      (∃ v, e'.val a.1 = some v ∧ a.2.1.holds v ((a.2.2.1 : ℚ) / a.2.2.2))) :
    Pred.Sat e P ↔ Pred.Sat e' P := by
  induction P with
  | top => exact Iff.rfl
  | typeIs R => exact ht R (by simp [Pred.types])
  | attr A op num den => exact ha (A, op, num, den) (by simp [Pred.attrs])
  | inter P₁ P₂ ih₁ ih₂ =>
    simp only [Pred.Sat]
    rw [ih₁ (fun R h => ht R (by simp [Pred.types, h])) (fun a h => ha a (by simp [Pred.attrs, h])),
      ih₂ (fun R h => ht R (by simp [Pred.types, h])) (fun a h => ha a (by simp [Pred.attrs, h]))]
  | compl P ih =>
    simp only [Pred.Sat]
    rw [ih (fun R h => ht R (by simp [Pred.types, h])) (fun a h => ha a (by simp [Pred.attrs, h]))]

/-! ### Rounding to a grid -/

/-- Rounding of a value: beyond `±Cb` to `±(Cb + 1)`, on the grid `ℤ / Dp` unchanged, and
otherwise to the middle of its cell of the grid. -/
def gridRound (Dp Cb : ℕ) (v : ℚ) : ℚ :=
  if (Cb : ℚ) < v then Cb + 1 else if v < -(Cb : ℚ) then -((Cb : ℚ) + 1) else
    if (⌊v * Dp⌋ : ℚ) = v * Dp then v else (⌊v * Dp⌋ + 1 / 2) / Dp

theorem gridRound_spec {Dp Cb : ℕ} (hDp : 0 < Dp) (v : ℚ) (c : ℚ) (hc : ∃ m : ℤ, c * Dp = m)
    (hcb : |c| ≤ Cb) : (v < c ↔ gridRound Dp Cb v < c) ∧ (v = c ↔ gridRound Dp Cb v = c) := by
  have hD : (0 : ℚ) < Dp := by exact_mod_cast hDp
  obtain ⟨m, hm⟩ := hc
  rw [abs_le] at hcb
  unfold gridRound
  split_ifs with h1 h2 h3
  · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith,
      fun h => by linarith⟩⟩
  · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith,
      fun h => by linarith⟩⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · -- `v * Dp` lies strictly between two consecutive integers
    have hfl := Int.floor_le (v * Dp)
    have hlt := Int.lt_floor_add_one (v * Dp)
    have hne : (⌊v * Dp⌋ : ℚ) < v * Dp := lt_of_le_of_ne hfl h3
    have key : ∀ w : ℚ, w * Dp > ⌊v * Dp⌋ → w * Dp < ⌊v * Dp⌋ + 1 →
        (w < c ↔ ⌊v * Dp⌋ < m) ∧ w ≠ c := by
      intro w hw1 hw2
      have hcm : c = m / Dp := by field_simp; linarith
      constructor
      · constructor
        · intro hwc
          have : w * Dp < c * Dp := by nlinarith
          rw [hm] at this
          have : (⌊v * Dp⌋ : ℚ) < m := by linarith
          exact_mod_cast this
        · intro hlt'
          have : (⌊v * Dp⌋ : ℚ) + 1 ≤ m := by exact_mod_cast hlt'
          have : w * Dp < c * Dp := by rw [hm]; linarith
          exact lt_of_mul_lt_mul_right this hD.le
      · intro hwc
        rw [hwc, hm] at hw1 hw2
        have h1 : ⌊v * Dp⌋ < m := by exact_mod_cast hw1
        have h2 : m < ⌊v * Dp⌋ + 1 := by exact_mod_cast hw2
        omega
    have kv := key v hne hlt
    have kw := key ((⌊v * Dp⌋ + 1 / 2) / Dp) (by field_simp; linarith) (by field_simp; linarith)
    exact ⟨kv.1.trans kw.1.symm, ⟨fun h => absurd h kv.2, fun h => absurd h kw.2⟩⟩

theorem gridRound_cmp {Dp Cb : ℕ} (hDp : 0 < Dp) (v : ℚ) (c : ℚ) (hc : ∃ m : ℤ, c * Dp = m)
    (hcb : |c| ≤ Cb) (op : Cmp) : op.holds v c ↔ op.holds (gridRound Dp Cb v) c := by
  obtain ⟨h1, h2⟩ := gridRound_spec hDp v c hc hcb
  cases op <;> simp only [Cmp.holds, ge_iff_le, gt_iff_lt]
  · exact h2
  · exact h1
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]
  · rw [← not_lt, ← not_lt, h1]
  · rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, h1, ne_comm, ne_comm (a := c),
      Ne, Ne, h2]

theorem gridRound_int {Dp Cb : ℕ} (hDp : 0 < Dp) (v : ℚ) :
    ∃ k : ℤ, gridRound Dp Cb v = k / (2 * Dp) ∧ |k| ≤ 2 * Dp * (Cb + 1) := by
  have hD : (0 : ℚ) < Dp := by exact_mod_cast hDp
  unfold gridRound
  split_ifs with h1 h2 h3
  · refine ⟨2 * Dp * (Cb + 1), by push_cast; field_simp, by
      rw [abs_of_nonneg (by positivity)]⟩
  · refine ⟨-(2 * Dp * (Cb + 1)), by push_cast; field_simp, by
      rw [abs_neg, abs_of_nonneg (by positivity)]⟩
  · refine ⟨2 * ⌊v * Dp⌋, ?_, ?_⟩
    · push_cast; rw [h3]; field_simp
    · have h1' := not_lt.mp h1
      have h2' := not_lt.mp h2
      have hu : (⌊v * Dp⌋ : ℚ) ≤ Cb * Dp := by rw [h3]; nlinarith
      have hl : -((Cb : ℚ) * Dp) ≤ ⌊v * Dp⌋ := by rw [h3]; nlinarith
      rw [abs_le]
      constructor
      · have : (-(2 * Dp * (Cb + 1)) : ℚ) ≤ 2 * ⌊v * Dp⌋ := by nlinarith
        exact_mod_cast this
      · have : (2 * ⌊v * Dp⌋ : ℚ) ≤ 2 * Dp * (Cb + 1) := by nlinarith
        exact_mod_cast this
  · refine ⟨2 * ⌊v * Dp⌋ + 1, ?_, ?_⟩
    · push_cast; field_simp
    · have h1' := not_lt.mp h1
      have h2' := not_lt.mp h2
      have hD1 : (1 : ℚ) ≤ Dp := by exact_mod_cast hDp
      have hu : v * Dp ≤ Cb * Dp := mul_le_mul_of_nonneg_right h1' hD.le
      have hl : -(Cb : ℚ) * Dp ≤ v * Dp := mul_le_mul_of_nonneg_right h2' hD.le
      have hfl := Int.floor_le (v * Dp)
      have hlt := Int.lt_floor_add_one (v * Dp)
      rw [abs_le]
      constructor
      · have : (-(2 * Dp * (Cb + 1)) : ℚ) ≤ 2 * ⌊v * Dp⌋ + 1 := by nlinarith
        exact_mod_cast this
      · have : (2 * ⌊v * Dp⌋ + 1 : ℚ) ≤ 2 * Dp * (Cb + 1) := by nlinarith
        exact_mod_cast this

/-! ### Witness events of an instance -/

def aAtoms (T : Instance) : List (ℕ × Cmp × ℤ × ℕ) := T.trans.flatMap fun τ => τ.pred.attrs

def tTypes (T : Instance) : List ℕ := T.trans.flatMap fun τ => τ.pred.types

def Dp (T : Instance) : ℕ := ((aAtoms T).map fun a => a.2.2.2).prod

def Cb (T : Instance) : ℕ := ((aAtoms T).map fun a => a.2.2.1.natAbs).sum

def slotNames (T : Instance) : List ℕ := (aAtoms T).map (·.1)

/-- The value of a slot: absent, or `± mag / (den + 1)`. -/
def slotVal (pr sg mg dn : ℕ) : Option ℚ :=
  if pr = 0 then none else some ((if sg = 0 then (mg : ℚ) else -(mg : ℚ)) / (dn + 1))

/-- The event of a type and slot data: an attribute takes the value of its first slot. -/
def evOf (names : List ℕ) (ty : ℕ) (data : ℕ → ℕ × ℕ × ℕ × ℕ) : Event :=
  ⟨ty, fun A => match (List.range names.length).find? (fun s => names.getD s 0 == A) with
    | none => none
    | some s => slotVal (data s).1 (data s).2.1 (data s).2.2.1 (data s).2.2.2⟩

theorem evOf_valid (names : List ℕ) (ty : ℕ) (data : ℕ → ℕ × ℕ × ℕ × ℕ) :
    (evOf names ty data).Valid := by
  apply (names.toFinset.finite_toSet).subset
  intro A hA
  simp only [Set.mem_setOf_eq, evOf] at hA
  simp only [Finset.coe_sort_coe, List.coe_toFinset, Set.mem_setOf_eq]
  split at hA
  · simp at hA
  · rename_i s hs
    have := List.find?_some hs
    have hmem := List.mem_of_find?_eq_some hs
    simp only [beq_iff_eq] at this
    rw [List.mem_range] at hmem
    rw [← this, List.getD_eq_getElem _ _ hmem]
    exact List.getElem_mem _

theorem evOf_val_of_mem {names : List ℕ} {ty : ℕ} {data data' : ℕ → ℕ × ℕ × ℕ × ℕ} {A : ℕ}
    (hA : A ∈ names) (hdata : ∀ s, names.getD s 0 = A → data s = data' A) :
    (evOf names ty data).val A = slotVal (data' A).1 (data' A).2.1 (data' A).2.2.1
      (data' A).2.2.2 := by
  simp only [evOf]
  split
  · rename_i hs
    exfalso
    obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem hA
    have := List.find?_eq_none.mp hs s (List.mem_range.mpr hs')
    simp [List.getElem?_eq_getElem hs'] at this
  · rename_i s hs
    have := List.find?_some hs
    simp only [beq_iff_eq] at this
    rw [hdata s this]

theorem attrs_wf {P : Pred} (h : P.WellFormed) : ∀ a ∈ P.attrs, 0 < a.2.2.2 := by
  induction P with
  | top | typeIs _ => simp [Pred.attrs]
  | attr A op num den =>
    simp only [Pred.attrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl; exact Nat.pos_of_ne_zero h
  | inter P₁ P₂ ih₁ ih₂ =>
    simp only [Pred.attrs, List.mem_append]
    rintro a (ha | ha)
    · exact ih₁ h.1 a ha
    · exact ih₂ h.2 a ha
  | compl P ih => exact ih h

theorem Dp_pos {T : Instance} (hT : T.WellFormed) : 0 < Dp T := by
  unfold Dp
  apply List.prod_pos
  intro d hd
  simp only [List.mem_map, aAtoms, List.mem_flatMap] at hd
  obtain ⟨a, ⟨τ, hτ, ha⟩, rfl⟩ := hd
  exact attrs_wf (hT.2.2 τ hτ).2.2.2.2.2.2 a ha

/-- The slot data of an event. -/
def slotData (T : Instance) (e : Event) (s : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match e.val ((slotNames T).getD s 0) with
  | none => (0, 0, 0, 0)
  | some v =>
    let k := (gridRound (Dp T) (Cb T) v * (2 * Dp T)).floor
    (1, if k < 0 then 1 else 0, k.natAbs, 2 * Dp T - 1)

/-- The type of the witness event. -/
def witType (T : Instance) (e : Event) : ℕ :=
  if e.type ∈ tTypes T then e.type else (tTypes T).sum + 1

theorem witType_le (T : Instance) (e : Event) : witType T e ≤ (tTypes T).sum + 1 := by
  unfold witType
  split_ifs with h
  · exact (List.le_sum_of_mem h).trans (Nat.le_succ _)
  · exact le_rfl

theorem slotData_bound (T : Instance) (hT : T.WellFormed) (e : Event) (s : ℕ) :
    (slotData T e s).1 ≤ 1 ∧ (slotData T e s).2.1 ≤ 1 ∧
      (slotData T e s).2.2.1 ≤ 2 * Dp T * (Cb T + 1) ∧ (slotData T e s).2.2.2 ≤ 2 * Dp T := by
  unfold slotData
  split
  · simp
  · rename_i v _
    obtain ⟨k, hk, hkb⟩ := gridRound_int (Cb := Cb T) (Dp_pos hT) v
    have hD : (0 : ℚ) < 2 * Dp T := by have := Dp_pos hT; positivity
    have hk' : (gridRound (Dp T) (Cb T) v * (2 * Dp T)).floor = k := by
      rw [hk, div_mul_cancel₀ _ hD.ne']; simp
    simp only [hk']
    refine ⟨le_rfl, by split_ifs <;> simp, ?_, by omega⟩
    have : (k.natAbs : ℤ) ≤ 2 * Dp T * (Cb T + 1) := by rw [Int.natCast_natAbs]; exact hkb
    exact_mod_cast this

theorem slotVal_slotData (T : Instance) (hT : T.WellFormed) (e : Event) (s : ℕ) :
    slotVal (slotData T e s).1 (slotData T e s).2.1 (slotData T e s).2.2.1
      (slotData T e s).2.2.2 = (e.val ((slotNames T).getD s 0)).map (gridRound (Dp T) (Cb T)) := by
  unfold slotData
  split
  · rename_i h; rw [h]; simp [slotVal]
  · rename_i v h
    rw [h]
    obtain ⟨k, hk, -⟩ := gridRound_int (Cb := Cb T) (Dp_pos hT) v
    have hD : (0 : ℚ) < 2 * Dp T := by have := Dp_pos hT; positivity
    have hk' : (gridRound (Dp T) (Cb T) v * (2 * Dp T)).floor = k := by
      rw [hk, div_mul_cancel₀ _ hD.ne']; simp
    rw [hk']
    simp only [slotVal, one_ne_zero, if_false, Option.map_some, hk]
    have h1 : ((2 * Dp T - 1 : ℕ) : ℚ) + 1 = 2 * Dp T := by
      have := Dp_pos hT
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1]
    congr 1
    congr 1
    by_cases hneg : k < 0
    · simp only [hneg, if_true, one_ne_zero, if_false, Nat.cast_natAbs]
      rw [abs_of_neg hneg]; push_cast; ring
    · simp only [hneg, if_false, if_true, Nat.cast_natAbs]
      rw [abs_of_nonneg (not_lt.mp hneg)]

/-- **Small witness events.** -/
theorem small_event {T : Instance} (hT : T.WellFormed) (e : Event) :
    ∀ τ ∈ T.trans, (Pred.Sat e τ.pred ↔
      Pred.Sat (evOf (slotNames T) (witType T e) (slotData T e)) τ.pred) := by
  intro τ hτ
  apply sat_congr
  · intro R hR
    have hR' : R ∈ tTypes T := by simp only [tTypes, List.mem_flatMap]; exact ⟨τ, hτ, hR⟩
    simp only [evOf, witType]
    split_ifs with h
    · exact Iff.rfl
    · constructor
      · rintro rfl; exact absurd hR' h
      · intro e'
        have := List.le_sum_of_mem hR'
        omega
  · intro a ha
    have ha' : a ∈ aAtoms T := by simp only [aAtoms, List.mem_flatMap]; exact ⟨τ, hτ, ha⟩
    have hA : a.1 ∈ slotNames T := List.mem_map.mpr ⟨a, ha', rfl⟩
    rw [show (evOf (slotNames T) (witType T e) (slotData T e)).val a.1 =
        (e.val a.1).map (gridRound (Dp T) (Cb T)) from by
      rw [evOf_val_of_mem (data' := fun _ => slotData T e (List.idxOf a.1 (slotNames T))) hA]
      · rw [slotVal_slotData T hT, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hA),
          List.getElem_idxOf]
      · intro s hs
        unfold slotData
        rw [hs, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hA), List.getElem_idxOf]]
    have hden := attrs_wf (hT.2.2 τ hτ).2.2.2.2.2.2 a ha
    have hc : ∃ m : ℤ, ((a.2.2.1 : ℚ) / a.2.2.2) * Dp T = m := by
      have hdvd : a.2.2.2 ∣ Dp T := List.dvd_prod (List.mem_map.mpr ⟨a, ha', rfl⟩)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨a.2.2.1 * q, ?_⟩
      rw [hq]; push_cast
      have : (a.2.2.2 : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
      field_simp
    have hcb : |(a.2.2.1 : ℚ) / a.2.2.2| ≤ Cb T := by
      have h1 : |(a.2.2.1 : ℚ)| ≤ (a.2.2.1.natAbs : ℚ) := by
        rw [Nat.cast_natAbs]; simp
      have h2 : a.2.2.1.natAbs ≤ Cb T := List.le_sum_of_mem
        (List.mem_map.mpr ⟨a, ha', rfl⟩)
      have hd1 : (1 : ℚ) ≤ a.2.2.2 := by exact_mod_cast hden
      rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < a.2.2.2)]
      calc |(a.2.2.1 : ℚ)| / a.2.2.2 ≤ |(a.2.2.1 : ℚ)| :=
            div_le_self (abs_nonneg _) hd1
        _ ≤ _ := h1.trans (by exact_mod_cast h2)
    constructor
    · rintro ⟨v, hv, hop⟩
      exact ⟨_, by rw [hv]; rfl, (gridRound_cmp (Dp_pos hT) v _ hc hcb _).mp hop⟩
    · rintro ⟨v', hv', hop⟩
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hv'
      exact ⟨v, hv, (gridRound_cmp (Dp_pos hT) v _ hc hcb _).mpr hop⟩

end Memb
