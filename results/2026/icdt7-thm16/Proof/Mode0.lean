import Proof.Orig

/-!
# The effect when the fresh part of the weight vector is zero
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

/-! ### Cardinalities -/

theorem card_congr_pred {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

theorem card_false {α : Type} {P : α → Prop} (h : ∀ x, ¬P x) : Nat.card {x // P x} = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun x => h x.1 x.2⟩)

theorem card_true {α : Type} {P : α → Prop} (h : ∀ x, P x) : Nat.card {x // P x} = Nat.card α :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)

theorem card_mono {α : Type} [Finite α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun x => ⟨x.1, h x.1 x.2⟩)
    (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))

theorem card_lt {α : Type} [Finite α] {P Q : α → Prop} (h : ∀ x, P x → Q x) (a : α) (hQ : Q a)
    (hP : ¬P a) : Nat.card {x // P x} < Nat.card {x // Q x} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simpa using hQ, by simpa using hP⟩
  · intro x; simpa using h x

@[simp] theorem card_false' {α : Type} : Nat.card {_x : α // False} = 0 := card_false fun _ h => h
@[simp] theorem card_true' {α : Type} : Nat.card {_x : α // True} = Nat.card α :=
  card_true fun _ => trivial

theorem card_or_le {α : Type} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x ∨ Q x} ≤ Nat.card {x // P x} + Nat.card {x // Q x} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_or]
  exact Finset.card_union_le _ _

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]
  [Finite A] [Nonempty A]

variable (A) in
/-- The number of edges. -/
noncomputable def nE : ℕ := Nat.card (Edge A)
/-- The number of edges before an edge. -/
noncomputable def idx (e : Edge A) : ℕ := Nat.card {e' : Edge A // e' < e}
/-- The number of uncovered edges. -/
noncomputable def nU (u : B q A → Bool) : ℕ := Nat.card {e : Edge A // Unc u e}
/-- The number of uncovered edges before an edge. -/
noncomputable def nUlt (u : B q A → Bool) (e : Edge A) : ℕ :=
  Nat.card {e' : Edge A // Unc u e' ∧ e' < e}
/-- The number of uncovered edges up to an edge. -/
noncomputable def nUle (u : B q A → Bool) (e : Edge A) : ℕ :=
  Nat.card {e' : Edge A // Unc u e' ∧ e' ≤ e}

theorem idx_lt (e : Edge A) : idx e + 1 ≤ nE A :=
  card_lt (P := fun e' => e' < e) (Q := fun _ => True) (fun _ _ => trivial) e trivial
    (lt_irrefl e) |>.trans_eq (card_true fun _ => trivial)

theorem nU_le (u : B q A → Bool) : nU u ≤ nE A :=
  (card_mono (Q := fun _ => True) fun _ _ => trivial).trans_eq (card_true fun _ => trivial)

theorem nUlt_le (u : B q A → Bool) (e : Edge A) : nUlt u e ≤ nU u := card_mono fun _ h => h.1
theorem nUle_le (u : B q A → Bool) (e : Edge A) : nUle u e ≤ nU u := card_mono fun _ h => h.1

theorem nU_pos (u : B q A → Bool) (e : Edge A) (h : Unc u e) : 0 < nU u :=
  Nat.card_pos_iff.mpr ⟨⟨⟨e, h⟩⟩, inferInstance⟩

/-! ### Generic rank formulas -/

section Generic

variable {p : Problem.Param} (hp : ZF p) (u : B q A → Bool)
include hp

theorem rankV_zero (a : B q A) (ha : Zero u a) :
    rankV p u a = Nat.card {b // Spec.IsRow q b ∧ (Zero u b ∧ KLt b a)} + 1 := by
  unfold rankV
  congr 1
  refine card_congr_pred fun b => and_congr_right fun _ => ?_
  by_cases hb : Zero u b
  · rw [pv_zero_zero hp u b a hb ha]; simp [hb]
  · exact iff_of_false (not_pv_nonzero_zero hp u b a hb ha) (fun h => hb h.1)

theorem rankV_ge (a : B q A) (ha : ¬Zero u a) :
    Nat.card {b // Spec.IsRow q b ∧ Zero u b} + 1 ≤ rankV p u a := by
  unfold rankV
  have := card_mono (P := fun b => Spec.IsRow q b ∧ Zero u b)
    (Q := fun b => Spec.IsRow q b ∧ PV p u b a)
    (fun b h => ⟨h.1, pv_zero_nonzero hp u b a h.2 ha⟩)
  omega

theorem rankV_le (a : B q A) (ha : Spec.IsRow q a) :
    rankV p u a ≤ Nat.card {b : B q A // Spec.IsRow q b} := by
  unfold rankV
  have := card_lt (P := fun b => Spec.IsRow q b ∧ PV p u b a) (Q := fun b => Spec.IsRow q b)
    (fun b h => h.1) a ha (fun h => not_pv_self hp u a h.2)
  omega

omit hp in
theorem rankV_maxAsc (a : B q A) (ha : ¬Zero u a) :
    rankV .maxAsc u a = Nat.card {b // Spec.IsRow q b ∧ (Zero u b ∨ KLt b a)} + 1 := by
  unfold rankV
  congr 1
  refine card_congr_pred fun b => and_congr_right fun _ => ?_
  unfold PV Spec.AheadBy
  have ha' : Spec.HasOne q u a := not_not.mp ha
  unfold Zero
  tauto

end Generic

theorem card_rows_all : Nat.card {b : B q A // Spec.IsRow q b} = 3 * nE A + 1 := by
  have := card_rows (q := q) (A := A) (fun _ => True)
  rw [card_congr_pred (P := fun b => Spec.IsRow q b) (Q := fun b => Spec.IsRow q b ∧ True)
    (fun b => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩), this]
  simp only [card_true', if_true, nE]
  ring

/-! ### Ranks in the original order -/

section Orig

variable {p : Problem.Param} (hp : Cons q p)
include hp

theorem r1_c (e : Edge A) : rankV p (fun _ => true) (cRow (q := q) e) = 2 * nE A + 2 + idx e := by
  unfold rankV
  rw [card_rows]
  have hz := hp.1
  rw [card_congr_pred (fun e' => pv_cc_one hp e e'),
    card_true (fun e' => pv_zero_nonzero hz _ _ _ (zero_o _ e') (not_zero_c_one e)),
    if_pos (pv_tc_one hp e),
    card_true (fun e' => pv_zero_nonzero hz _ _ _ (zero_o2 _ e') (not_zero_c_one e))]
  unfold idx nE
  ring

theorem r1_o (e : Edge A) : rankV p (fun _ => true) (oRow (q := q) e) = idx e + 1 := by
  rw [rankV_zero hp.1 _ _ (zero_o _ e), card_rows]
  simp [not_zero_c_one, zero_o, zero_o2, idx]

theorem r1_o2 (e : Edge A) :
    rankV p (fun _ => true) (o2Row (q := q) e) =
      nE A + (if tFull q = true then 0 else 1) + idx e + 1 := by
  rw [rankV_zero hp.1 _ _ (zero_o2 _ e), card_rows]
  simp only [not_zero_c_one, zero_o, zero_o2, zero_t_one, klt_co2, klt_oo2, klt_to2, klt_o2o2,
    false_and, true_and, and_true, card_false', card_true']
  unfold idx nE
  cases tFull q <;> simp

theorem r1_t : rankV p (fun _ => true) (tRow (q := q) (A := A)) =
    if tFull q = true then 2 * nE A + 1 else nE A + 1 := by
  by_cases hT : tFull q = true
  · rw [if_pos hT]
    unfold rankV
    rw [card_rows]
    have hz := hp.1
    have hnz : ¬Zero (fun _ => true) (tRow (q := q) (A := A)) := by rw [zero_t_one]; simp [hT]
    rw [card_false (fun e' => not_pv_ct_one hp hT e'),
      card_true (fun e' => pv_zero_nonzero hz _ _ _ (zero_o _ e') hnz),
      if_neg (not_pv_self hz _ _),
      card_true (fun e' => pv_zero_nonzero hz _ _ _ (zero_o2 _ e') hnz)]
    unfold nE
    ring
  · rw [if_neg hT]
    rw [rankV_zero hp.1 _ _ (zero_t_one.mpr (by simpa using hT)), card_rows]
    simp [not_zero_c_one, zero_o, zero_o2, nE]

end Orig

/-! ### Ranks when the fresh part is zero -/

section Mode0

variable {p : Problem.Param} (hp : ZF p) (u : B q A → Bool) (hY : ¬Ynz u)
include hp hY

theorem r0_c (e : Edge A) (he : Unc u e) : rankV p u (cRow (q := q) e) = nUlt u e + idx e + 1 := by
  rw [rankV_zero hp u _ ((zero_c u hY e).mpr he), card_rows]
  simp [zero_c u hY, zero_o, zero_o2, zero_t u hY, nUlt, idx]

theorem r0_o (e : Edge A) : rankV p u (oRow (q := q) e) = nUle u e + idx e + 1 := by
  rw [rankV_zero hp u _ (zero_o u e), card_rows]
  simp [zero_c u hY, zero_o, zero_o2, zero_t u hY, nUle, idx]

theorem r0_t : rankV p u (tRow (q := q) (A := A)) = nU u + nE A + 1 := by
  rw [rankV_zero hp u _ (zero_t u hY), card_rows]
  simp [zero_c u hY, zero_o, zero_o2, zero_t u hY, nU, nE]

theorem r0_o2 (e : Edge A) :
    rankV p u (o2Row (q := q) e) = nU u + nE A + 1 + idx e + 1 := by
  rw [rankV_zero hp u _ (zero_o2 u e), card_rows]
  simp [zero_c u hY, zero_o, zero_o2, zero_t u hY, nU, nE, idx]

theorem nzero0 : Nat.card {b // Spec.IsRow q b ∧ Zero u b} = nU u + 2 * nE A + 1 := by
  rw [card_rows]
  simp [zero_c u hY, zero_o, zero_o2, zero_t u hY, nU, nE]
  ring

theorem r0_c_cov (e : Edge A) (he : ¬Unc u e) :
    nU u + 2 * nE A + 2 ≤ rankV p u (cRow (q := q) e) ∧
      rankV p u (cRow (q := q) e) ≤ 3 * nE A + 1 := by
  have hnz : ¬Zero u (cRow (q := q) e) := by rw [zero_c u hY]; exact he
  have h1 := rankV_ge hp u _ hnz
  have h2 := rankV_le hp u (cRow (q := q) e) ((isRow_iff _).mpr rfl)
  rw [nzero0 hp u hY] at h1
  rw [card_rows_all] at h2
  omega

omit hp in
theorem r0_c_cov_max (e : Edge A) (he : ¬Unc u e) :
    rankV .maxAsc u (cRow (q := q) e) =
      Nat.card {e' : Edge A // Unc u e' ∨ e' < e} + 2 * nE A + 2 := by
  have hnz : ¬Zero u (cRow (q := q) e) := by rw [zero_c u hY]; exact he
  rw [rankV_maxAsc u _ hnz, card_rows]
  simp [zero_c u hY, zero_o, zero_o2, zero_t u hY, nE]
  ring

end Mode0

/-! ### The effect -/

theorem exists_min_unc (u : B q A → Bool) (h : nU u ≠ 0) : ∃ e, Unc u e ∧ nUlt u e = 0 := by
  classical
  have : Fintype (Edge A) := Fintype.ofFinite _
  have hne : (Finset.univ.filter (Unc u)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    exact h (card_false fun e he => hc (Finset.mem_univ e) he)
  refine ⟨(Finset.univ.filter (Unc u)).min' hne, ?_, card_false fun e' he' => ?_⟩
  · have := Finset.min'_mem _ hne
    simpa using this
  · have := Finset.min'_le (Finset.univ.filter (Unc u)) e' (by simpa using he'.1)
    exact absurd he'.2 (not_lt.mpr this)

theorem effect0 [Fintype (B q A)] (u : B q A → Bool) (hY : ¬Ynz u) :
    Spec.effect q u = if nU u = 0 then (if tFull q = true then nE A else 0) else 2 * nE A + 1 := by
  have hp := cons_vp q
  have hz := hp.1
  have hpt := hp.2
  have hnU := nU_le u
  apply le_antisymm
  · rw [effect_le_iff]
    intro a ha
    rw [isRow_iff] at ha
    unfold D
    rcases row_cases a ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩
    · rw [r1_c hp]
      have hi := idx_lt e
      by_cases he : Unc u e
      · rw [r0_c hz u hY e he]
        have := nU_pos u e he
        have := nUlt_le u e
        rw [if_neg (by omega)]
        omega
      · by_cases hT : tFull q = true
        · obtain ⟨h1, h2⟩ := r0_c_cov hz u hY e he
          split_ifs <;> omega
        · have hv : vp q = .maxAsc := hpt.mpr (by simpa using hT)
          rw [hv, r0_c_cov_max u hY e he]
          have k1 := card_or_le (fun e' : Edge A => Unc u e') (fun e' => e' < e)
          have k2 := card_mono (P := fun e' : Edge A => e' < e)
            (Q := fun e' => Unc u e' ∨ e' < e) (fun _ h => Or.inr h)
          change _ ≤ nU u + idx e at k1
          change idx e ≤ _ at k2
          rw [if_neg hT]
          split_ifs <;> omega
    · rw [r1_o hp, r0_o hz u hY]
      have := nUle_le u e
      split_ifs <;> omega
    · rw [r1_t hp, r0_t hz u hY]
      split_ifs <;> omega
    · rw [r1_o2 hp, r0_o2 hz u hY]
      have := idx_lt e
      split_ifs <;> omega
  · by_cases h0 : nU u = 0
    · rw [if_pos h0]
      split_ifs with hT
      · refine le_trans (le_of_eq ?_) (le_effect u tRow ((isRow_iff _).mpr rfl))
        unfold D
        rw [r1_t hp, r0_t hz u hY, if_pos hT]
        omega
      · exact Nat.zero_le _
    · rw [if_neg h0]
      obtain ⟨e, he, he0⟩ := exists_min_unc u h0
      refine le_trans (le_of_eq ?_) (le_effect u (cRow e) ((isRow_iff _).mpr rfl))
      unfold D
      rw [r1_c hp, r0_c hz u hY e he, he0]
      omega

end Thm16
