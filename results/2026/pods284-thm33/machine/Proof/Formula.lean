import Proof.SatGraph
import Proof.Comb

/-!
# The values of `count` on the instances of the reduction, and their inversion
-/

set_option linter.deprecated false

namespace Proof

open Problem Cslib.Logic.PL Cslib.Complexity Finset

theorem Wit.valid (p : Param) (w : Wit p.Q) (g : GData) (hg : g.WF) : Valid p (w.inst g) := by
  have hF : ∀ atm ∈ p.Q.body, ∀ a b, Fact.OverSchema p.schema (w.F atm a b) := by
    intro atm hatm a b
    unfold Fact.OverSchema
    rw [w.F_length]
    exact p.Q_over_schema atm hatm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · rcases (w.mem_endo g x).1 hx with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
      · exact hF _ w.hR _ _
      · exact hF _ w.hT _ _
    · rcases (w.mem_exo g x).1 hx with rfl | ⟨e, -, atm, hatm, rfl⟩
      · exact hF _ w.hT _ _
      · exact hF _ ((w.mem_others).1 hatm).1 _ _
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [List.mem_toFinset] at hx hx'
    rcases (w.mem_endo g x).1 hx with ⟨a, -, rfl⟩ | ⟨b, hb, rfl⟩
    · exact w.Fi_not_mem_exo g a hx'
    · have := (w.Fj_mem_exo_iff g b).1 hx'
      rcases hb with rfl | hb
      · omega
      · have := hg.twins4 b hb; omega
  · exact (w.mem_endo g _).2 (Or.inl ⟨1, Or.inl rfl, rfl⟩)

/-- The number of vertices of the graph. -/
def Lp (φ : CNF ℕ) : ℕ := 2 * φ.numVars + Kc φ * (φ.numVars + φ.length)

/-- The number of free twins of `X`. -/
def FX (φ : CNF ℕ) (X : Finset ℕ) : ℕ := Kc φ * (freeB φ X).card

theorem FX_le (φ : CNF ℕ) (X : Finset ℕ) : FX φ X ≤ Kc φ * (φ.numVars + φ.length) := by
  unfold FX
  rw [← card_basesL]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

theorem card_le_of_sub {φ : CNF ℕ} {X : Finset ℕ} (hX : X ∈ (litsL φ).toFinset.powerset) :
    X.card ≤ 2 * φ.numVars := by
  rw [← card_litsL]; exact Finset.card_le_card (Finset.mem_powerset.1 hX)

/-- **The count of the `M`-th query.** -/
theorem count_inst (p : Param) (w : Wit p.Q) (φ : CNF ℕ) (M : ℕ) :
    count p (w.inst (gdata φ M)) =
      ∑ X ∈ (litsL φ).toFinset.powerset, ∑ y ∈ range (FX φ X + 1),
        (FX φ X).choose y * ((X.card + y + 1).factorial * (Lp φ + M - X.card - y).factorial) := by
  rw [count_eq p _ (w.valid p (gdata φ M) (gdata_wf φ M)),
    w.pivCount_inst (gdata φ M) (gdata_wf φ M)]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hfilter : ((gdata φ M).twins.toFinset.powerset.filter
      fun Y => ∀ a ∈ X, ∀ b ∈ Y, (a, b) ∉ (gdata φ M).edges) = (freeT φ X).powerset := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩ b hb
      simp only [freeT, Finset.mem_filter]
      exact ⟨h1 hb, fun a ha => h2 a ha b hb⟩
    · intro h
      exact ⟨fun b hb => (Finset.mem_filter.1 (h hb)).1,
        fun a ha b hb => (Finset.mem_filter.1 (h hb)).2 a ha⟩
  rw [← Finset.sum_filter, hfilter,
    Finset.sum_powerset_apply_card (f := fun y => (X.card + y + 1).factorial *
      ((gdata φ M).lits.toFinset.card + (gdata φ M).twins.toFinset.card + (gdata φ M).M
        - X.card - y).factorial)]
  simp only [gdata]
  rw [card_freeT, card_litsL, card_twinsL]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_eq_mul, FX, Lp]

/-- The number of independent pairs of each size `s`. -/
noncomputable def Is (φ : CNF ℕ) (s : ℕ) : ℕ :=
  ∑ X ∈ (litsL φ).toFinset.powerset, ∑ y ∈ range (FX φ X + 1),
    if X.card + y = s then (FX φ X).choose y else 0

/-- Sums over pairs `(X, y)` as sums over `s = |X| + y`. -/
theorem sum_Is {R : Type*} [AddCommMonoid R] (φ : CNF ℕ) (h : ℕ → R) :
    ∑ s ∈ range (Lp φ + 1), Is φ s • h s =
      ∑ X ∈ (litsL φ).toFinset.powerset, ∑ y ∈ range (FX φ X + 1),
        (FX φ X).choose y • h (X.card + y) := by
  unfold Is
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  rw [if_pos]
  rw [Finset.mem_range] at hy ⊢
  have := card_le_of_sub hX
  have := FX_le φ X
  unfold Lp
  omega

theorem count_eq_Is (p : Param) (w : Wit p.Q) (φ : CNF ℕ) (M : ℕ) :
    count p (w.inst (gdata φ M)) =
      ∑ s ∈ range (Lp φ + 1), Is φ s * ((s + 1).factorial * (Lp φ + M - s).factorial) := by
  rw [count_inst]
  have := sum_Is (R := ℕ) φ (fun s => (s + 1).factorial * (Lp φ + M - s).factorial)
  simp only [smul_eq_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun y _ => ?_
  congr 3
  omega

/-- The unknowns of the Pascal system. -/
noncomputable def dj (φ : CNF ℕ) (j : ℕ) : ℕ :=
  Is φ (Lp φ - j) * ((Lp φ - j + 1).factorial * j.factorial)

theorem count_div (p : Param) (w : Wit p.Q) (φ : CNF ℕ) (M : ℕ) :
    ((count p (w.inst (gdata φ M)) / M.factorial : ℕ) : ℤ) =
      ∑ j ∈ range (Lp φ + 1), (dj φ j : ℤ) * ((j + M).choose j : ℤ) := by
  have key : count p (w.inst (gdata φ M)) = M.factorial *
      ∑ j ∈ range (Lp φ + 1), dj φ j * (j + M).choose j := by
    rw [count_eq_Is, ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold dj
    have h1 : Lp φ + 1 - 1 - j = Lp φ - j := by omega
    have h2 : Lp φ + M - (Lp φ - j) = j + M := by omega
    rw [h1, h2, ← Nat.add_choose_mul_factorial_mul_factorial j M, ← Nat.choose_symm_add]
    ring
  rw [key, Nat.mul_div_cancel_left _ (Nat.factorial_pos M)]
  push_cast
  rfl

/-- `(-1)^k` without powers. -/
def sgn (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

theorem sgn_eq (k : ℕ) : sgn k = (-1) ^ k := by
  unfold sgn
  rcases Nat.even_or_odd k with h | h
  · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow]
  · rw [if_neg (by rw [Nat.odd_iff] at h; omega), h.neg_one_pow]

/-! ## The post-processing -/

def postU (cs : List ℕ) (i : ℕ) : ℤ :=
  ((List.range (i + 1)).map fun M =>
    sgn (i - M) * (i.choose M : ℤ) * ((cs.getD M 0 / M.factorial : ℕ) : ℤ)).sum

def postD (L : ℕ) (cs : List ℕ) (j : ℕ) : ℤ :=
  ((List.range (L + 1)).map fun i => sgn (i - j) * (i.choose j : ℤ) * postU cs i).sum

def postI (L : ℕ) (cs : List ℕ) (s : ℕ) : ℕ :=
  (postD L cs (L - s)).toNat / ((s + 1).factorial * (L - s).factorial)

def postT (v L : ℕ) (cs : List ℕ) : ℤ :=
  ((List.range (2 * v + 1)).map fun e => (e.choose v : ℤ) *
    ((List.range (L + 1)).map fun s => (postI L cs s : ℤ) * (s.choose e : ℤ) * sgn (s - e)).sum).sum

/-- The post-processing: `#SAT` from the counts of the queries `M = 0, …, Lp`. -/
def post (q : CNF ℕ × List ℕ) : ℕ := (postT q.1.numVars (Lp q.1) q.2).toNat

theorem list_sum_range {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- **Correctness of the post-processing.** -/
theorem post_correct (p : Param) (w : Wit p.Q) (φ : CNF ℕ) :
    post (φ, (List.range (Lp φ + 1)).map fun M => count p (w.inst (gdata φ M))) =
      SharpSAT φ := by
  classical
  set L := Lp φ
  set cs := (List.range (L + 1)).map fun M => count p (w.inst (gdata φ M))
  have hG : ∀ M ≤ L, ((cs.getD M 0 / M.factorial : ℕ) : ℤ) =
      ∑ j ∈ range (L + 1), (dj φ j : ℤ) * ((j + M).choose j : ℤ) := by
    intro M hM
    have : cs.getD M 0 = count p (w.inst (gdata φ M)) := by
      simp only [cs]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    rw [this]
    exact count_div p w φ M
  have hD : ∀ j ≤ L, postD L cs j = (dj φ j : ℤ) := by
    intro j hj
    rw [pascal_inv L (fun j => (dj φ j : ℤ)) (fun M => ((cs.getD M 0 / M.factorial : ℕ) : ℤ))
      hG j hj]
    unfold postD postU
    rw [list_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [list_sum_range, sgn_eq]
    congr 1
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [sgn_eq]
  have hI : ∀ s ≤ L, postI L cs s = Is φ s := by
    intro s hs
    unfold postI
    rw [hD (L - s) (by omega), Int.toNat_natCast]
    unfold dj
    rw [show L - (L - s) = s by omega]
    exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hT : postT φ.numVars L cs =
      ∑ X ∈ (litsL φ).toFinset.powerset, if FX φ X = 0 ∧ X.card = φ.numVars then 1 else 0 := by
    unfold postT
    rw [list_sum_range]
    have step : ∀ e ∈ range (2 * φ.numVars + 1),
        (e.choose φ.numVars : ℤ) * ((List.range (L + 1)).map fun s =>
          (postI L cs s : ℤ) * (s.choose e : ℤ) * sgn (s - e)).sum =
        ∑ X ∈ (litsL φ).toFinset.powerset, (e.choose φ.numVars : ℤ) *
          ∑ y ∈ range (FX φ X + 1), ((FX φ X).choose y : ℤ) * ((X.card + y).choose e) *
            (-1) ^ (X.card + y - e) := by
      intro e _
      rw [list_sum_range, ← Finset.mul_sum]
      congr 1
      have hrw : ∀ s ∈ range (L + 1), (postI L cs s : ℤ) * (s.choose e : ℤ) * sgn (s - e) =
          Is φ s • ((s.choose e : ℤ) * (-1) ^ (s - e)) := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [hI s (by omega), sgn_eq, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hrw, sum_Is (R := ℤ) φ (fun s => (s.choose e : ℤ) * (-1) ^ (s - e))]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun y _ => ?_
      rw [nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl step, Finset.sum_comm]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hx := card_le_of_sub hX
    have hF : FX φ X = 0 ∨ 2 * φ.numVars < FX φ X := by
      unfold FX Kc
      rcases Nat.eq_zero_or_pos (freeB φ X).card with h | h
      · left; simp [h]
      · right; nlinarith
    rw [← T_term X.card (FX φ X) φ.numVars hx hF]
  unfold post
  simp only
  rw [hT, ← card_dominating, Finset.card_filter]
  have hc : (∑ X ∈ (litsL φ).toFinset.powerset,
      if FX φ X = 0 ∧ X.card = φ.numVars then (1 : ℤ) else 0) =
      ((∑ X ∈ (litsL φ).toFinset.powerset,
        if X.card = φ.numVars ∧ freeB φ X = ∅ then 1 else 0 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun X _ => ?_
    have : FX φ X = 0 ↔ freeB φ X = ∅ := by
      unfold FX Kc
      rw [← Finset.card_eq_zero]
      constructor
      · intro h; rcases Nat.mul_eq_zero.1 h with h | h
        · omega
        · exact h
      · intro h; rw [h]; ring
    simp only [this, and_comm]
  rw [hc, Int.toNat_natCast]

end Proof
