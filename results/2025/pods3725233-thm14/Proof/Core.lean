import Spec
import DescriptiveComplexity.Problems.NaeSat

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# The core of the reduction: NAE-SAT and the normal bound

For a CNF formula on the finite set of variables `A`, the variables of the degree constraints are
the literals `A × Bool` (`(x, true)` is `x`, `(x, false)` is `¬x`). A set `W` of literals is read
as the set of *false* literals. The constraints are:

* `(∅, {ℓ}, 1)` for each literal `ℓ`;
* `({x, ¬x}, [n], 0)` for each variable `x` (not both literals false);
* `(lits C, [n], 0)` and `(lits' C, [n], 0)` for each clause `C`, where `lits C` is the set of
  literals of `C` and `lits' C` the set of their complements (not all literals of `C` false, not
  all true).

Then the normal bound is at least `2` iff the formula is not-all-equal satisfiable.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace NDProof

/-! ### Generic facts on normal functions -/

section Normal

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The index set of the step functions. -/
abbrev SW (α : Type) [Fintype α] [DecidableEq α] : Finset (Finset α) :=
  (Finset.univ : Finset (Finset α)).filter (· ≠ Finset.univ)

theorem gStep_univ {W : Finset α} (hW : W ≠ Finset.univ) : gStep α W Finset.univ = 1 := by
  unfold gStep
  rw [if_neg]
  intro h
  exact hW (Finset.univ_subset_iff.mp h)

theorem gStep_empty (W : Finset α) : gStep α W ∅ = 0 := by
  simp [gStep]

theorem gStep_single (W : Finset α) (l : α) : gStep α W {l} = if l ∈ W then 0 else 1 := by
  simp [gStep]

variable {h : Finset α → ℝ} {coef : Finset α → ℝ}

theorem normal_univ (hsum : ∀ X, h X = ∑ W ∈ SW α, coef W * gStep α W X) :
    h Finset.univ = ∑ W ∈ SW α, coef W := by
  rw [hsum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [gStep_univ (Finset.mem_filter.mp hW).2, mul_one]

theorem normal_diff_univ (hsum : ∀ X, h X = ∑ W ∈ SW α, coef W * gStep α W X)
    (X : Finset α) :
    h Finset.univ - h X = ∑ W ∈ SW α, coef W * (if X ⊆ W then 1 else 0) := by
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [gStep_univ (Finset.mem_filter.mp hW).2]
  unfold gStep
  split_ifs <;> ring

theorem normal_diff_single (hsum : ∀ X, h X = ∑ W ∈ SW α, coef W * gStep α W X) (l : α) :
    h {l} - h ∅ = ∑ W ∈ SW α, coef W * (if l ∈ W then 0 else 1) := by
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [gStep_single, gStep_empty]
  ring

/-- A forbidding constraint `(X, [n], 0)` kills the coefficients of all `W ⊇ X`. -/
theorem coef_eq_zero_of_forbid (hpos : ∀ W, 0 ≤ coef W)
    (hsum : ∀ X, h X = ∑ W ∈ SW α, coef W * gStep α W X) {X : Finset α}
    (hX : h Finset.univ - h X ≤ 0) {W : Finset α} (hW : W ∈ SW α) (hXW : X ⊆ W) :
    coef W = 0 := by
  rw [normal_diff_univ hsum] at hX
  have hle : coef W * (if X ⊆ W then 1 else 0) ≤
      ∑ W ∈ SW α, coef W * (if X ⊆ W then 1 else 0) :=
    Finset.single_le_sum (f := fun W => coef W * (if X ⊆ W then 1 else 0))
      (fun W _ => mul_nonneg (hpos W) (by split_ifs <;> norm_num)) hW
  rw [if_pos hXW, mul_one] at hle
  exact le_antisymm (hle.trans hX) (hpos W)

end Normal

/-! ### The instance built from a CNF formula -/

section Core

variable (A : Type) [Language.sat.Structure A]

/-- The clauses of the formula. -/
abbrev Cl : Type := {c : A // RelMap satIsClause ![c]}

/-- The index type of the constraints. -/
abbrev Kappa : Type := (A × Bool) ⊕ A ⊕ (Cl A × Bool)

variable [Fintype A] [DecidableEq A]

open Classical in
/-- `litsOf c true` is the set of literals of the clause `c`; `litsOf c false` is the set of their
complements. -/
noncomputable def litsOf (c : A) (s : Bool) : Finset (A × Bool) :=
  Finset.univ.filter fun l =>
    (l.2 = s ∧ RelMap satPosIn ![c, l.1]) ∨ (l.2 ≠ s ∧ RelMap satNegIn ![c, l.1])

theorem mem_litsOf {c : A} {s : Bool} {l : A × Bool} :
    l ∈ litsOf A c s ↔
      (l.2 = s ∧ RelMap satPosIn ![c, l.1]) ∨ (l.2 ≠ s ∧ RelMap satNegIn ![c, l.1]) := by
  simp [litsOf]

/-- The sets `X` of the constraints. -/
noncomputable def kX : Kappa A → Finset (A × Bool)
  | .inl _ => ∅
  | .inr (.inl x) => {(x, true), (x, false)}
  | .inr (.inr (c, s)) => litsOf A c.1 s

/-- The sets `Y` of the constraints. -/
noncomputable def kY : Kappa A → Finset (A × Bool)
  | .inl l => {l}
  | .inr _ => Finset.univ

/-- The constants of the constraints. -/
noncomputable def kc : Kappa A → ℝ
  | .inl _ => 1
  | .inr _ => 0

variable {A}

/-- A set of (false) literals avoiding all forbidden sets. -/
def Good (W : Finset (A × Bool)) : Prop :=
  (∀ x : A, ¬ ({(x, true), (x, false)} : Finset (A × Bool)) ⊆ W) ∧
    ∀ c : Cl A, ∀ s : Bool, ¬ litsOf A c.1 s ⊆ W

open Classical in
/-- The false literals of an assignment. -/
noncomputable def falseLits (ν : A → Prop) : Finset (A × Bool) :=
  Finset.univ.filter fun l => ¬ (ν l.1 ↔ l.2 = true)

theorem mem_falseLits {ν : A → Prop} {l : A × Bool} :
    l ∈ falseLits ν ↔ ¬ (ν l.1 ↔ l.2 = true) := by
  simp [falseLits]

theorem falseLits_not (ν : A → Prop) : falseLits (fun x => ¬ν x) = (falseLits ν)ᶜ := by
  ext ⟨x, b⟩
  rw [Finset.mem_compl, mem_falseLits, mem_falseLits]
  cases b <;> simp

theorem good_falseLits {ν : A → Prop} (hν : NAEProper ν) : Good (falseLits ν) := by
  constructor
  · intro x hx
    have h1 := hx (by simp : ((x, true) : A × Bool) ∈ ({(x, true), (x, false)} : Finset _))
    have h2 := hx (by simp : ((x, false) : A × Bool) ∈ ({(x, true), (x, false)} : Finset _))
    rw [mem_falseLits] at h1 h2
    simp at h1 h2
    exact h1 h2
  · intro c s hs
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hν c.1 c.2
    cases s with
    | true =>
      rcases hx with ⟨hp, hT⟩ | ⟨hn, hT⟩
      · have := hs ((mem_litsOf A).mpr (Or.inl ⟨rfl, hp⟩) : ((x, true) : A × Bool) ∈ _)
        rw [mem_falseLits] at this
        simp [hT] at this
      · have := hs ((mem_litsOf A).mpr (Or.inr ⟨by simp, hn⟩) : ((x, false) : A × Bool) ∈ _)
        rw [mem_falseLits] at this
        simp [hT] at this
    | false =>
      rcases hy with ⟨hp, hT⟩ | ⟨hn, hT⟩
      · have := hs ((mem_litsOf A).mpr (Or.inl ⟨rfl, hp⟩) : ((y, false) : A × Bool) ∈ _)
        rw [mem_falseLits] at this
        simp [hT] at this
      · have := hs ((mem_litsOf A).mpr (Or.inr ⟨by simp, hn⟩) : ((y, true) : A × Bool) ∈ _)
        rw [mem_falseLits] at this
        simp [hT] at this

theorem falseLits_ne_univ [Nonempty A] (ν : A → Prop) : falseLits ν ≠ Finset.univ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty A›
  by_cases hx : ν x
  · have : ((x, true) : A × Bool) ∈ falseLits ν := h ▸ Finset.mem_univ _
    rw [mem_falseLits] at this
    simp [hx] at this
  · have : ((x, false) : A × Bool) ∈ falseLits ν := h ▸ Finset.mem_univ _
    rw [mem_falseLits] at this
    simp [hx] at this

/-- The value of a good set on each constraint. -/
theorem good_diff {W : Finset (A × Bool)} (hW : Good W) (hWu : W ≠ Finset.univ)
    {W' : Finset (A × Bool)} (hW' : Good W') (hWu' : W' ≠ Finset.univ)
    (hc : ∀ l, l ∈ W' ↔ l ∉ W) (i : Kappa A) :
    (gStep _ W (kY A i) + gStep _ W' (kY A i)) - (gStep _ W (kX A i) + gStep _ W' (kX A i)) ≤
      kc A i := by
  rcases i with l | x | ⟨c, s⟩
  · simp only [kY, kX, kc, gStep_single, gStep_empty, hc]
    split_ifs <;> norm_num
  · simp only [kY, kX, kc, gStep_univ hWu, gStep_univ hWu']
    unfold gStep
    rw [if_neg (hW.1 x), if_neg (hW'.1 x)]
    norm_num
  · simp only [kY, kX, kc, gStep_univ hWu, gStep_univ hWu']
    unfold gStep
    rw [if_neg (hW.2 c s), if_neg (hW'.2 c s)]
    norm_num

theorem two_le_of_nae [Nonempty A] (hA : NAESatisfiable A) :
    (2 : EReal) ≤ gBound (A × Bool) (kX A) (kY A) (kc A) := by
  obtain ⟨ν, hν⟩ := hA
  set W := falseLits ν with hWdef
  have hW : Good W := good_falseLits hν
  have hW' : Good Wᶜ := by rw [hWdef, ← falseLits_not]; exact good_falseLits hν.not
  have hWu : W ≠ Finset.univ := falseLits_ne_univ ν
  have hWu' : Wᶜ ≠ Finset.univ := by rw [hWdef, ← falseLits_not]; exact falseLits_ne_univ _
  refine le_sSup ⟨fun Z => gStep _ W Z + gStep _ Wᶜ Z, ⟨fun V =>
    (if V = W then 1 else 0) + (if V = Wᶜ then 1 else 0), fun V => by positivity, fun Z => ?_⟩,
    fun i => good_diff hW hWu hW' hWu' (fun l => Finset.mem_compl) i, ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos, if_pos]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWu'⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWu⟩
  · simp only [gStep_univ hWu, gStep_univ hWu']
    norm_num
    rfl

/-- For a good set and an unsatisfiable formula, some variable has both literals outside the
set. -/
theorem exists_both_of_good {W : Finset (A × Bool)} (hW : Good W) (hA : ¬ NAESatisfiable A) :
    ∃ x : A, (x, true) ∉ W ∧ (x, false) ∉ W := by
  by_contra hcon
  push Not at hcon
  have hone : ∀ x : A, ((x, false) ∈ W ↔ (x, true) ∉ W) := by
    intro x
    constructor
    · intro hf ht
      apply hW.1 x
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ht
      · exact hf
    · intro ht
      exact hcon x ht
  apply hA
  refine ⟨fun x => (x, true) ∉ W, fun c hc => ⟨?_, ?_⟩⟩
  · obtain ⟨l, hl, hlW⟩ := Finset.not_subset.mp (hW.2 ⟨c, hc⟩ true)
    rw [mem_litsOf] at hl
    obtain ⟨x, b⟩ := l
    rcases hl with ⟨hb, hp⟩ | ⟨hb, hn⟩
    · simp only at hb
      subst hb
      exact ⟨x, Or.inl ⟨hp, hlW⟩⟩
    · simp only [ne_eq, Bool.not_eq_true] at hb
      subst hb
      exact ⟨x, Or.inr ⟨hn, fun h => hlW ((hone x).mpr h)⟩⟩
  · obtain ⟨l, hl, hlW⟩ := Finset.not_subset.mp (hW.2 ⟨c, hc⟩ false)
    rw [mem_litsOf] at hl
    obtain ⟨x, b⟩ := l
    rcases hl with ⟨hb, hp⟩ | ⟨hb, hn⟩
    · simp only at hb
      subst hb
      exact ⟨x, Or.inl ⟨hp, fun h => hlW ((hone x).mpr h)⟩⟩
    · simp only [ne_eq, Bool.not_eq_false] at hb
      subst hb
      exact ⟨x, Or.inr ⟨hn, hlW⟩⟩

/-- The number of literals outside `W`, as a sum over variables. -/
theorem sum_out_eq (W : Finset (A × Bool)) :
    ∑ l : A × Bool, (if l ∈ W then (0 : ℝ) else 1) =
      ∑ x : A, ((if (x, true) ∈ W then (0 : ℝ) else 1) + (if (x, false) ∈ W then 0 else 1)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]

theorem card_succ_le_out {W : Finset (A × Bool)} (hW : Good W) (hA : ¬ NAESatisfiable A) :
    (Fintype.card A : ℝ) + 1 ≤ ∑ l : A × Bool, (if l ∈ W then (0 : ℝ) else 1) := by
  rw [sum_out_eq]
  obtain ⟨x₀, ht, hf⟩ := exists_both_of_good hW hA
  have hge : ∀ x : A, (1 : ℝ) ≤
      (if (x, true) ∈ W then (0 : ℝ) else 1) + (if (x, false) ∈ W then 0 else 1) := by
    intro x
    have := hW.1 x
    by_cases h1 : (x, true) ∈ W
    · by_cases h2 : (x, false) ∈ W
      · exfalso
        apply this
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> assumption
      · simp [h1, h2]
    · split_ifs <;> norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), if_neg ht, if_neg hf]
  have hrest : ((Finset.univ.erase x₀).card : ℝ) ≤ ∑ x ∈ Finset.univ.erase x₀,
      ((if (x, true) ∈ W then (0 : ℝ) else 1) + (if (x, false) ∈ W then 0 else 1)) := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase x₀) _ 1 fun x _ => hge x
    simpa using this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hrest
  have hpos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨x₀⟩
  push_cast [hpos] at hrest
  linarith

theorem bound_of_not_nae (hA : ¬ NAESatisfiable A) :
    gBound (A × Bool) (kX A) (kY A) (kc A) ≤
      (((2 * Fintype.card A : ℝ) / (Fintype.card A + 1) : ℝ) : EReal) := by
  refine sSup_le fun x ⟨h, ⟨coef, hpos, hsum⟩, hfeas, hx⟩ => ?_
  rw [hx, EReal.coe_le_coe_iff]
  set N : ℝ := (Fintype.card A : ℝ) with hNdef
  have hN : 0 < N + 1 := by positivity
  rw [le_div_iff₀ hN]
  -- the allowed sets
  have hgood : ∀ W ∈ SW (A × Bool), coef W ≠ 0 → Good W := by
    intro W hW hne
    constructor
    · intro x hx
      have hf := hfeas (Sum.inr (Sum.inl x))
      simp only [kX, kY, kc] at hf
      exact hne (coef_eq_zero_of_forbid hpos hsum hf hW hx)
    · intro c s hx
      have hf := hfeas (Sum.inr (Sum.inr (c, s)))
      simp only [kX, kY, kc] at hf
      exact hne (coef_eq_zero_of_forbid hpos hsum hf hW hx)
  -- the sum of the literal constraints
  have hsumle : ∑ l : A × Bool, (h {l} - h ∅) ≤ 2 * N := by
    have : ∑ l : A × Bool, (h {l} - h ∅) ≤ ∑ _l : A × Bool, (1 : ℝ) :=
      Finset.sum_le_sum fun l _ => by simpa [kX, kY, kc] using hfeas (Sum.inl l)
    simpa [Fintype.card_prod, Fintype.card_bool, N, mul_comm] using this
  have hswap : ∑ l : A × Bool, (h {l} - h ∅) =
      ∑ W ∈ SW (A × Bool), coef W * ∑ l : A × Bool, (if l ∈ W then (0 : ℝ) else 1) := by
    simp_rw [normal_diff_single hsum, Finset.mul_sum]
    exact Finset.sum_comm
  have hlow : (∑ W ∈ SW (A × Bool), coef W) * (N + 1) ≤
      ∑ W ∈ SW (A × Bool), coef W * ∑ l : A × Bool, (if l ∈ W then (0 : ℝ) else 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun W hW => ?_
    by_cases hc : coef W = 0
    · simp [hc]
    · exact mul_le_mul_of_nonneg_left (card_succ_le_out (hgood W hW hc) hA) (hpos W)
  rw [normal_univ hsum]
  linarith

theorem nae_of_two_le (h2 : (2 : EReal) ≤ gBound (A × Bool) (kX A) (kY A) (kc A)) :
    NAESatisfiable A := by
  by_contra hA
  have := h2.trans (bound_of_not_nae hA)
  have h2' : ((2 : ℝ) : EReal) ≤ (((2 * Fintype.card A : ℝ) / (Fintype.card A + 1) : ℝ) : EReal) :=
    this
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (by positivity)] at h2'
  linarith

/-- **The core equivalence.** -/
theorem nae_iff [Nonempty A] :
    NAESatisfiable A ↔ (2 : EReal) ≤ gBound (A × Bool) (kX A) (kY A) (kc A) :=
  ⟨two_le_of_nae, nae_of_two_le⟩

end Core

end NDProof
