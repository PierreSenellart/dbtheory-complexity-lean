import Proof.Num
import Proof.GridPath

/-!
# From the walk to the timed CEA: shared lemmas

Under `WFP A`: the numbers of the input as `num1`, the constants of the walk,
and the trees of guards and predicates read through the guessed truth values.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)
include h

open Classical

/-! ### Input numbers -/

theorem num1_eq_sum (X : A → Prop) :
    num1 h X = ∑ y ∈ Finset.univ.filter X, 2 ^ (pos h y).val := by
  simp only [num1, bv]
  rw [Finset.sum_range (fun i => if bits1 h X i then 2 ^ i else 0), Finset.sum_filter]
  refine Fintype.sum_equiv (elE h) _ _ (fun i => ?_)
  simp only [elE, Equiv.coe_fn_mk]
  have : (i : ℕ) = (pos h (el A i)).val := by rw [pos_el]
  rw [this, bits1_pos h]
  by_cases hx : X (el A i) <;> simp [hx]

theorem num1_numOf (R : L.Relations 2) (a : A) :
    num1 h (fun e => R2 R a e) = numOf (CP A) R (pos h a) := by
  rw [num1_eq_sum, numOf_eq']

theorem num1_inj {X Y : A → Prop} : num1 h X = num1 h Y ↔ ∀ e, X e ↔ Y e := by
  simp only [num1]
  rw [bv_eq_iff]
  constructor
  · intro hq e
    have := hq (pos h e).val (pos_lt h e)
    rw [bits1_pos h, bits1_pos h] at this
    exact decide_eq_decide.mp this
  · intro hq i hi
    have e1 := bits1_pos h X (elN i hi)
    have e2 := bits1_pos h Y (elN i hi)
    rw [pos_elN h hi] at e1 e2
    rw [e1, e2]
    exact decide_eq_decide.mpr (hq _)

theorem sameId_iff (a b : A) :
    SameId a b ↔ numOf (CP A) sIdBit (pos h a) = numOf (CP A) sIdBit (pos h b) := by
  rw [← num1_numOf h, ← num1_numOf h, num1_inj h]
  rfl

theorem num1_lt (X : A → Prop) : num1 h X < 2 ^ nA A := bv_lt _ _

/-! ### The constants of the walk -/

section Const

variable (ρ : wB.Assignment A)

/-- `Q`. -/
noncomputable def cQ : ℕ := num3 (N0 ρ .QB)
/-- `q_a`. -/
noncomputable def cq (a : A) : ℕ := num3 (N1 ρ .QA a)
/-- `C_a`. -/
noncomputable def cC (a : A) : ℕ := num3 (N1 ρ .CA a)

/-- The facts the walk's constants satisfy. -/
structure ConstOK : Prop where
  Qpos : 0 < cQ ρ
  den : ∀ a, Kd .pAttr a ∨ Kd .cAtom a → numOf (CP A) sDenBit (pos h a) * cq ρ a = cQ ρ
  num : ∀ a, Kd .pAttr a ∨ Kd .cAtom a → numOf (CP A) sNumBit (pos h a) * cq ρ a = cC ρ a
  mod : ∀ a, Kd .cAtom a → cC ρ a % 2 ^ nA A = 0

theorem constOK_of (hc : ConstSem ρ) : ConstOK h ρ := by
  obtain ⟨hq, ha⟩ := hc
  refine ⟨?_, fun a hk => ?_, fun a hk => ?_, fun a hk => ?_⟩
  · rw [cQ]
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    obtain ⟨p, hp⟩ := hq
    exact (nz_iff h _).mpr h0 p hp
  · rw [← num1_numOf h]
    exact horner_sem h _ _ _ _ _ (ha a hk).1
  · rw [← num1_numOf h]
    exact horner_sem h _ _ _ _ _ (ha a hk).2.1
  · rw [cC, ← lozero_iff h]
    exact (ha a (Or.inr hk)).2.2 hk

end Const

/-! ### Valuations -/

/-- The valuation encoded by a state, in units of `1 / Q`. -/
noncomputable def encV (ρ : wB.Assignment A) (Q : ℕ) : Valuation := fun z =>
  if hz : z < nA A then
    (if V1 ρ .DF (elN z hz) then some ((num3 (N1 ρ .VL (elN z hz)) : ℚ) / Q) else none)
  else none

omit h in
theorem encV_ge (ρ : wB.Assignment A) (Q : ℕ) {z : ℕ} (hz : ¬ z < nA A) : encV ρ Q z = none := by
  simp [encV, hz]

theorem encV_pos (ρ : wB.Assignment A) (Q : ℕ) (w : A) :
    encV ρ Q (pos h w).val = if V1 ρ .DF w then some ((num3 (N1 ρ .VL w) : ℚ) / Q) else none := by
  simp only [encV, dif_pos (pos_lt h w), elN_pos h]

/-! ### Comparisons in units of `1 / Q` -/

omit h in
theorem holds_div (c : Cmp) {Q : ℚ} (hQ : 0 < Q) (x y : ℚ) :
    c.holds (x / Q) (y / Q) ↔ c.holds x y := by
  cases c <;> simp only [Cmp.holds, div_lt_div_iff_of_pos_right hQ,
    div_le_div_iff_of_pos_right hQ, ge_iff_le, gt_iff_lt, div_left_inj' hQ.ne']

omit h in
theorem const_div {num den q Q : ℕ} (hd : den * q = Q) (hQ : 0 < Q) :
    (num : ℚ) / den = ((num * q : ℕ) : ℚ) / Q := by
  have hq : (q : ℚ) ≠ 0 := by
    intro h0; rw [Nat.cast_eq_zero] at h0; rw [h0, mul_zero] at hd; omega
  have hden : (den : ℚ) ≠ 0 := by
    intro h0; rw [Nat.cast_eq_zero] at h0; rw [h0, zero_mul] at hd; omega
  rw [← hd]; push_cast; field_simp

theorem opIs_iff {n : A} (hn : Kd .pAttr n ∨ Kd .cAtom n) (P : Cmp → Prop) :
    OpIs n P ↔ P (cmpOf (CP A) (pos h n)) := by
  obtain ⟨⟨c, hc⟩, hu, -⟩ := (h.atoms n).1 hn
  have e : cmpOf (CP A) (pos h n) = c :=
    cmpOf_eq (pos h n) c (by rw [el_pos]; exact hc) (fun c' hc' => hu c' c (by
      rwa [el_pos] at hc') hc)
  rw [e]
  constructor
  · intro hP; exact hP c hc
  · intro hP c' hc'; rw [hu c' c hc' hc]; exact hP

/-! ### Guards, locally -/

section GuardLocal

variable (ρ σ : wB.Assignment A)

/-- The delayed valuation of a step. -/
noncomputable def delV : Valuation :=
  (encV ρ (cQ ρ)).add ((num3 (N0 σ .DL) : ℚ) / cQ ρ)

theorem delV_pos (w : A) : delV ρ σ (pos h w).val =
    if V1 ρ .DF w then some (((num3 (N1 ρ .VL w) : ℚ) + num3 (N0 σ .DL)) / cQ ρ) else none := by
  simp only [delV, Valuation.add, encV_pos h]
  split_ifs <;> simp [add_div]

theorem guard_atom (hc : ConstOK h ρ)
    (hsum : ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) = num3 (N1 ρ .VL w) + num3 (N0 σ .DL))
    (n : A) (hn : Kd .cAtom n) :
    ((treeG A (pos h n)).eval (delV ρ σ) ↔ ∀ z, R2 sAclock n z → V1 ρ .DF z ∧
        OpIs n fun c => NCmp c (N1 σ .SM z) (N1 ρ .CA n)) ∧
    ((∀ z ∈ (treeG A (pos h n)).clocks, (delV ρ σ z).isSome) ↔
      ∀ z, R2 sAclock n z → V1 ρ .DF z) := by
  have hu := (h.atoms n).2 hn
  set zc := uq sAclock n
  have hzc := (uq_spec hu).1
  have hall : ∀ z, R2 sAclock n z ↔ z = zc := fun z =>
    ⟨fun hz => (uq_spec hu).2 z hz, fun e => e ▸ hzc⟩
  have ht := treeG_atom (pos h n) (by rw [el_pos]; exact hn)
  have hfn : firstN (CP A) (r2 (CP A) sAclock (pos h n)) = (pos h zc).val := firstN_uq h hu
  rw [ht, hfn]
  simp only [hall, forall_eq, ClockCond.eval, ClockCond.clocks, Finset.mem_singleton]
  rw [delV_pos h]
  constructor
  · rw [opIs_iff h (Or.inr hn)]
    split_ifs with hdf
    · simp only [Option.some.injEq, exists_eq_left', true_and, hdf]
      have e : ((num3 (N1 ρ .VL zc) : ℚ) + num3 (N0 σ .DL)) = (num3 (N1 σ .SM zc) : ℚ) := by
        rw [hsum zc hdf]; push_cast; ring
      rw [ncmp_iff h, e, const_div (hc.den n (Or.inr hn)) hc.Qpos,
        hc.num n (Or.inr hn), holds_div _ (by exact_mod_cast hc.Qpos)]
      rfl
    · simp [hdf]
  · split_ifs with hdf <;> simp [hdf]

/-- `∀` over the two (unique) children of a binary node. -/
theorem forall_children (n : A)
    (hk : Kd .pInter n ∨ Kd .cAnd n ∨ Kd .cOr n) (P : A → A → Prop) :
    (∀ l r, R2 sLeft n l → R2 sRight n r → P l r) ↔
      P (el A (lc h (pos h n))) (el A (rc h (pos h n))) := by
  have hk' : Kd .pInter (el A (pos h n)) ∨ Kd .cAnd (el A (pos h n)) ∨ Kd .cOr (el A (pos h n)) := by
    rwa [el_pos]
  obtain ⟨hl, hr⟩ := (h.children n).1 hk
  have el1 : el A (lc h (pos h n)) = uq sLeft n := by simp [lc, el_pos]
  have el2 : el A (rc h (pos h n)) = uq sRight n := by simp [rc, el_pos]
  rw [el1, el2]
  constructor
  · intro hP; exact hP _ _ (uq_spec hl).1 (uq_spec hr).1
  · intro hP l r h1 h2
    rw [(uq_spec hl).2 l h1, (uq_spec hr).2 r h2]; exact hP

/-- `∀` over the (unique) child of a complement node. -/
theorem forall_child (n : A) (hk : Kd .pCompl n) (P : A → Prop) :
    (∀ c, R2 sLeft n c → P c) ↔ P (el A (lc h (pos h n))) := by
  obtain ⟨hl, -⟩ := (h.children n).2.1 hk
  have el1 : el A (lc h (pos h n)) = uq sLeft n := by simp [lc, el_pos]
  rw [el1]
  constructor
  · intro hP; exact hP _ (uq_spec hl).1
  · intro hP c h1; rw [(uq_spec hl).2 c h1]; exact hP

theorem gn_child {x y : A} (hx : IsGN x) (hy : R2 sLeft x y ∨ R2 sRight x y) : IsGN y := by
  have hb := h.binary x y
  have : (IsPN x ∧ IsPN y) ∨ (IsGN x ∧ IsGN y) := by
    rcases hy with hy | hy
    · exact (hb.2.2.2.2.2.2.1 hy).2
    · exact (hb.2.2.2.2.2.2.2.1 hy).2
  rcases this with ⟨hpx, -⟩ | ⟨-, hgy⟩
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, Kd k x ∧ (k = .pTop ∨ k = .pType ∨ k = .pAttr ∨ k = .pInter ∨ k = .pCompl) := by
      rcases hpx with h1 | h1 | h1 | h1 | h1 <;> exact ⟨_, h1, by simp⟩
    obtain ⟨k', hk'⟩ : ∃ k', Kd k' x ∧ (k' = .cTop ∨ k' = .cAtom ∨ k' = .cAnd ∨ k' = .cOr) := by
      rcases hx with h1 | h1 | h1 | h1 <;> exact ⟨_, h1, by simp⟩
    have := h.sortU x k k' hk.1 hk'.1
    rcases hk.2 with rfl | rfl | rfl | rfl | rfl <;> rcases hk'.2 with rfl | rfl | rfl | rfl <;>
      exact absurd this (by decide)
  · exact hgy

theorem pn_child {x y : A} (hx : IsPN x) (hy : R2 sLeft x y ∨ R2 sRight x y) : IsPN y := by
  have hb := h.binary x y
  have : (IsPN x ∧ IsPN y) ∨ (IsGN x ∧ IsGN y) := by
    rcases hy with hy | hy
    · exact (hb.2.2.2.2.2.2.1 hy).2
    · exact (hb.2.2.2.2.2.2.2.1 hy).2
  rcases this with ⟨-, hpy⟩ | ⟨hgx, -⟩
  · exact hpy
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, Kd k x ∧ (k = .pTop ∨ k = .pType ∨ k = .pAttr ∨ k = .pInter ∨ k = .pCompl) := by
      rcases hx with h1 | h1 | h1 | h1 | h1 <;> exact ⟨_, h1, by simp⟩
    obtain ⟨k', hk'⟩ : ∃ k', Kd k' x ∧ (k' = .cTop ∨ k' = .cAtom ∨ k' = .cAnd ∨ k' = .cOr) := by
      rcases hgx with h1 | h1 | h1 | h1 <;> exact ⟨_, h1, by simp⟩
    have := h.sortU x k k' hk.1 hk'.1
    rcases hk.2 with rfl | rfl | rfl | rfl | rfl <;> rcases hk'.2 with rfl | rfl | rfl | rfl <;>
      exact absurd this (by decide)

theorem guard_tree (hc : ConstOK h ρ)
    (hsum : ∀ w, V1 ρ .DF w → num3 (N1 σ .SM w) = num3 (N1 ρ .VL w) + num3 (N0 σ .DL))
    (hG : GuardSem ρ σ) (k : Fin (CP A).card) (hk : IsGN (el A k)) :
    (V1 σ .GT (el A k) ↔ (treeG A k).eval (delV ρ σ)) ∧
      (V1 σ .GD (el A k) ↔ ∀ z ∈ (treeG A k).clocks, (delV ρ σ z).isSome) := by
  obtain ⟨g1, g2, g3, g4⟩ := hG (el A k)
  rcases hk with hk | hk | hk | hk
  · rw [treeG_other k (by
      intro hh
      rcases hh with hh | hh | hh <;> exact absurd (kd_unique h hk hh) (by decide))]
    simp [ClockCond.eval, ClockCond.clocks, (g1 hk).1, (g1 hk).2]
  · have := guard_atom h ρ σ hc hsum (el A k) hk
    rw [pos_el] at this
    exact ⟨(g2 hk).2.trans this.1.symm, (g2 hk).1.trans this.2.symm⟩
  · obtain ⟨-, -, l1, l2, -, s1, s2⟩ := fe_bin h k (Or.inr (Or.inl hk))
    have i1 := guard_tree hc hsum hG (lc h k) (gn_child h (Or.inr (Or.inr (Or.inl hk))) (Or.inl s1))
    have i2 := guard_tree hc hsum hG (rc h k) (gn_child h (Or.inr (Or.inr (Or.inl hk))) (Or.inr s2))
    have fa := forall_children h (el A k) (Or.inr (Or.inl hk))
    simp only [pos_el] at fa
    rw [treeG_and h k hk]
    simp only [ClockCond.eval, ClockCond.clocks, Finset.mem_union]
    rw [(g3 hk).1, (g3 hk).2, fa (fun l r => V1 σ .GT l ∧ V1 σ .GT r),
      fa (fun l r => V1 σ .GD l ∧ V1 σ .GD r), i1.1, i2.1, i1.2, i2.2]
    exact ⟨Iff.rfl, ⟨fun ⟨a, b⟩ z hz => hz.elim (a z) (b z),
      fun hh => ⟨fun z hz => hh z (Or.inl hz), fun z hz => hh z (Or.inr hz)⟩⟩⟩
  · obtain ⟨-, -, l1, l2, -, s1, s2⟩ := fe_bin h k (Or.inr (Or.inr hk))
    have i1 := guard_tree hc hsum hG (lc h k) (gn_child h (Or.inr (Or.inr (Or.inr hk))) (Or.inl s1))
    have i2 := guard_tree hc hsum hG (rc h k) (gn_child h (Or.inr (Or.inr (Or.inr hk))) (Or.inr s2))
    have fa := forall_children h (el A k) (Or.inr (Or.inr hk))
    simp only [pos_el] at fa
    rw [treeG_or h k hk]
    simp only [ClockCond.eval, ClockCond.clocks, Finset.mem_union]
    rw [(g4 hk).1, (g4 hk).2, fa (fun l r => V1 σ .GT l ∨ V1 σ .GT r),
      fa (fun l r => V1 σ .GD l ∧ V1 σ .GD r), i1.1, i2.1, i1.2, i2.2]
    exact ⟨Iff.rfl, ⟨fun ⟨a, b⟩ z hz => hz.elim (a z) (b z),
      fun hh => ⟨fun z hz => hh z (Or.inl hz), fun z hz => hh z (Or.inr hz)⟩⟩⟩
termination_by (CP A).card - k.val
decreasing_by all_goals (have := Fin.lt_def.mp ‹_›; omega)

end GuardLocal

end Proof
