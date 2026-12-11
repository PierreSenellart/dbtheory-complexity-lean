import Proof.IPGenSem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Coefficients and right-hand sides of the program

Each coefficient of the program is a single place value (or a sum of two), read off by
`binNum_single` and its variants; the right-hand sides likewise.
-/

namespace CF.IPGen

open FirstOrder Language Structure DescriptiveComplexity
open Classical

attribute [local instance] ftA

variable {L : FirstOrder.Language.{0, 0}} {S : Sys L}
variable {A : Type} [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Decoding bit patterns of positions -/

section Decode

theorem binNum_single (t : Out S A) (ht : IPPosn t) (b : Out S A → Prop)
    (hb : ∀ p, IPPosn p → (b p ↔ p = t)) : binNum IPLe IPPosn b = 2 ^ R t := by
  classical
  obtain ⟨i₀, hi₀, hR⟩ := epos_R ht
  rw [binEnum_pos.binNum_eq_sum, Finset.sum_eq_single i₀]
  · rw [if_pos ((hb _ (ipPosn_pe _ _ _ |> fun h => by simpa [epos] using h)).mpr hi₀.symm), hR]
  · intro i _ hi
    rw [if_neg]
    rw [hb _ (by simpa [epos] using ipPosn_pe (S := S) _ _ _), hi₀]
    exact fun h => hi (binEnum_pos.injective h)
  · simp

theorem binNum_zero (b : Out S A → Prop) (hb : ∀ p, IPPosn p → ¬ b p) :
    binNum IPLe IPPosn b = 0 := by
  classical
  rw [binEnum_pos.binNum_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (hb _ (by simpa [epos] using ipPosn_pe (S := S) _ _ _))]

theorem binNum_ite_single (c : Prop) (t : Out S A) (ht : IPPosn t) (b : Out S A → Prop)
    (hb : ∀ p, IPPosn p → (b p ↔ c ∧ p = t)) :
    binNum IPLe IPPosn b = if c then 2 ^ R t else 0 := by
  by_cases hc : c
  · rw [if_pos hc]
    exact binNum_single t ht b fun p hp => by rw [hb p hp]; simp [hc]
  · rw [if_neg hc]
    exact binNum_zero b fun p hp h => hc ((hb p hp).mp h).1

theorem binNum_two (c c' : Prop) (t t' : Out S A) (ht : IPPosn t) (ht' : IPPosn t') (hne : t ≠ t')
    (b : Out S A → Prop) (hb : ∀ p, IPPosn p → (b p ↔ (c ∧ p = t) ∨ (c' ∧ p = t'))) :
    binNum IPLe IPPosn b = (if c then 2 ^ R t else 0) + (if c' then 2 ^ R t' else 0) := by
  classical
  have hsplit : binNum IPLe IPPosn b = binNum IPLe IPPosn (fun p => c ∧ p = t) +
      binNum IPLe IPPosn (fun p => c' ∧ p = t') := by
    rw [binEnum_pos.binNum_eq_sum, binEnum_pos.binNum_eq_sum, binEnum_pos.binNum_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : IPPosn (epos (S := S) (A := A) i) := by
      simpa [epos] using ipPosn_pe (S := S) _ _ _
    rw [hb _ hp]
    by_cases h1 : c ∧ epos i = t <;> by_cases h2 : c' ∧ epos i = t'
    · exact absurd (h1.2.symm.trans h2.2) hne
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (by tauto), if_neg h1, if_neg h2]
  rw [hsplit, binNum_ite_single c t ht _ (fun _ _ => Iff.rfl),
    binNum_ite_single c' t' ht' _ (fun _ _ => Iff.rfl)]

/-- The number of positions carrying numbers. -/
noncomputable abbrev W (S : Sys L) (A : Type) [Finite A] : ℕ := S.mN * (NA A * NA A)

/-- The place value `M`. -/
noncomputable def Mv (S : Sys L) (A : Type) [Finite A] : ℕ := 2 ^ (W S A - 1)

/-- The lowest position. -/
noncomputable def minpos : Out S A := pe 0 (m0 A) (m0 A)

/-- The position of place value `M`. -/
noncomputable def mpos : Out S A :=
  pe ⟨S.mN - 1, by have := S.hmN; omega⟩ (m1 A) (m1 A)

theorem R_minpos : R (minpos (S := S) (A := A)) = 0 := by
  simp [minpos, prk, ra_m0]

theorem R_mpos : R (mpos (S := S) (A := A)) = W S A - 1 := by
  have hn := NA_pos (A := A)
  have hm := S.hmN
  simp only [mpos, R_pe, prk, ra_m1, W]
  have h1 : (S.mN - 1) * (NA A * NA A) + (NA A - 1) * NA A + (NA A - 1) + 1 =
      S.mN * (NA A * NA A) := by
    obtain ⟨m, hm'⟩ : ∃ m, S.mN = m + 1 := ⟨S.mN - 1, by omega⟩
    obtain ⟨n, hn'⟩ : ∃ n, NA A = n + 1 := ⟨NA A - 1, by omega⟩
    rw [hm', hn']
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem W_ge_two : 2 ≤ W S A := by
  have hn := NA_pos (A := A)
  have hm := S.hmN
  unfold W
  nlinarith

theorem minpos_ne_mpos : (minpos : Out S A) ≠ mpos := by
  intro h
  have := congrArg R h
  rw [R_minpos, R_mpos] at this
  have := W_ge_two (S := S) (A := A)
  omega

/-- The positions below `W`, minus possibly the lowest one. -/
theorem binNum_range (c : Prop) (b : Out S A → Prop)
    (hb : ∀ p, IPPosn p → (b p ↔ R p < W S A ∧ ¬ (c ∧ p = minpos))) :
    binNum IPLe IPPosn b = 2 ^ W S A - 1 - (if c then 1 else 0) := by
  classical
  have hW : W S A ≤ T S A := by
    unfold W T
    exact Nat.mul_le_mul_right _ (by omega)
  rw [binEnum_pos.binNum_eq_sum]
  have h1 : ∀ i : Fin (T S A), b (epos i) ↔ (i : ℕ) < W S A ∧ ¬ (c ∧ (i : ℕ) = 0) := by
    intro i
    have hp : IPPosn (epos (S := S) (A := A) i) := by
      simpa [epos] using ipPosn_pe (S := S) _ _ _
    rw [hb _ hp, R_epos]
    refine and_congr Iff.rfl (not_congr (and_congr Iff.rfl ?_))
    constructor
    · intro h
      have := congrArg R h
      rwa [R_epos, R_minpos] at this
    · intro h
      obtain ⟨i₀, hi₀, hR⟩ := epos_R (ipPosn_pe (S := S) (A := A) 0 (m0 A) (m0 A))
      rw [← minpos, R_minpos] at hR
      rw [show i = i₀ from Fin.ext (by rw [h, hR])]
      exact hi₀.symm
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < W S A ∧ ¬(c ∧ i = 0) then 2 ^ i else 0)]
  rw [← Finset.sum_range_add_sum_Ico _ hW]
  have h2 : ∑ i ∈ Finset.Ico (W S A) (T S A),
      (if i < W S A ∧ ¬(c ∧ i = 0) then 2 ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_Ico] at hi
      rw [if_neg (by omega)]
  rw [h2, add_zero]
  have h3 : ∑ i ∈ Finset.range (W S A), (if i < W S A ∧ ¬(c ∧ i = 0) then 2 ^ i else 0) =
      ∑ i ∈ Finset.range (W S A), 2 ^ i - (if c then 1 else 0) := by
    have hW2 := W_ge_two (S := S) (A := A)
    rw [Finset.sum_range_eq_add_Ico _ (by omega), Finset.sum_range_eq_add_Ico _ (by omega)]
    have h4 : ∑ i ∈ Finset.Ico 1 (W S A), (if i < W S A ∧ ¬(c ∧ i = 0) then 2 ^ i else 0) =
        ∑ i ∈ Finset.Ico 1 (W S A), 2 ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_Ico] at hi
        rw [if_pos ⟨by omega, by omega⟩]
    rw [h4]
    by_cases hc : c
    · simp only [hc, true_and, not_true_eq_false, and_false, if_false, if_true, pow_zero]
      omega
    · simp only [hc, false_and, not_false_eq_true, and_true, if_false, pow_zero]
      rw [if_pos (by omega)]
      omega
  rw [h3, Nat.geomSum_eq (le_refl 2)]
  simp

end Decode

/-! ### The abstract system -/

section Abstract

variable (S) (A)

/-- Incidence of a number in a row. -/
def Inc (ρ : S.RF) (f : S.NF) (ι idx : Fin 3 → A) : Prop := (S.inc ρ f).Realize (pr2 ι idx)
/-- Incidence of the complement of a number in a row. -/
def IncC (ρ : S.RF) (f : S.NF) (ι idx : Fin 3 → A) : Prop := (S.incC ρ f).Realize (pr2 ι idx)
/-- A bit with coefficient `1`. -/
def B1 (ρ : S.RF) (g : S.BF) (ι idx : Fin 3 → A) : Prop := (S.b1 ρ g).Realize (pr2 ι idx)
/-- A bit with coefficient `M`. -/
def BM (ρ : S.RF) (g : S.BF) (ι idx : Fin 3 → A) : Prop := (S.bM ρ g).Realize (pr2 ι idx)
/-- A complemented bit with coefficient `M`. -/
def BCM (ρ : S.RF) (g : S.BF) (ι idx : Fin 3 → A) : Prop := (S.bCM ρ g).Realize (pr2 ι idx)
/-- The rows that exist. -/
def Dom (ρ : S.RF) (ι : Fin 3 → A) : Prop := (S.dom ρ).Realize ι
/-- The unit part of a right-hand side. -/
def R1 (ρ : S.RF) (ι : Fin 3 → A) : Prop := (S.r1 ρ).Realize ι

/-- The left-hand side of a row of the abstract system. -/
noncomputable def lhs (val : S.NF → (Fin 3 → A) → ℕ) (bt : S.BF → (Fin 3 → A) → Prop)
    (ρ : S.RF) (ι : Fin 3 → A) : ℕ :=
  (∑ f, ∑ idx, ((if Inc S A ρ f ι idx then val f idx else 0) +
    (if IncC S A ρ f ι idx then 2 ^ W S A - 1 - val f idx else 0))) +
  ∑ g, ∑ idx, ((if B1 S A ρ g ι idx ∧ bt g idx then 1 else 0) +
    (if BM S A ρ g ι idx ∧ bt g idx then Mv S A else 0) +
    (if BCM S A ρ g ι idx ∧ ¬ bt g idx then Mv S A else 0))

/-- The right-hand side of a row of the abstract system. -/
noncomputable def rhs (ρ : S.RF) (ι : Fin 3 → A) : ℕ :=
  if S.rW ρ then 2 ^ W S A - 1 - (if R1 S A ρ ι then 1 else 0)
  else (if R1 S A ρ ι then 1 else 0) + (if S.rM ρ then Mv S A else 0)

/-- **The abstract system has a solution.** -/
def Solv : Prop :=
  ∃ (val : S.NF → (Fin 3 → A) → ℕ) (bt : S.BF → (Fin 3 → A) → Prop),
    (∀ f idx, val f idx < 2 ^ W S A) ∧ ∀ ρ ι, Dom S A ρ ι → lhs S A val bt ρ ι = rhs S A ρ ι

end Abstract

/-! ### Coefficients -/

section Coef

/-- The row element of a row of the system. -/
noncomputable def rowE (ρ : S.RF) (ι : Fin 3 → A) : Out S A := ot S (Tg.row ρ) (mkv ι (m0 A) (m0 A))

theorem pe_inj {j j' : Fin (S.mN + 1)} {a b a' b' : A} :
    pe (S := S) j a b = pe j' a' b' ↔ j = j' ∧ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h1 := congrArg (fun o : Out S A => o.1) h
    have h2 := congrArg (fun o : Out S A => o.2 3) h
    have h3 := congrArg (fun o : Out S A => o.2 4) h
    simp only [pe, ot_fst, Tg.pos.injEq] at h1
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem pe_eq_minpos {j : Fin (S.mN + 1)} {a b : A} :
    pe (S := S) j a b = minpos ↔ j.val = 0 ∧ (∀ c, a ≤ c) ∧ ∀ c, b ≤ c := by
  rw [minpos, pe_inj]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, m0_le, m0_le⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨Fin.ext h1, eq_m0 h2, eq_m0 h3⟩

theorem pe_eq_mpos {j : Fin (S.mN + 1)} {a b : A} :
    pe (S := S) j a b = mpos ↔ j.val + 1 = S.mN ∧ (∀ c, c ≤ a) ∧ ∀ c, c ≤ b := by
  rw [mpos, pe_inj]
  have := S.hmN
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨by simp; omega, le_m1, le_m1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨Fin.ext (by simp; omega), eq_m1 h2, eq_m1 h3⟩

@[simp] theorem vv3_0 (r j p : Out S A) (k : Fin 5) : vv3 r j p (0, k) = r.2 k := rfl
@[simp] theorem vv3_1 (r j p : Out S A) (k : Fin 5) : vv3 r j p (1, k) = j.2 k := rfl
@[simp] theorem vv3_2 (r j p : Out S A) (k : Fin 5) : vv3 r j p (2, k) = p.2 k := rfl
@[simp] theorem vv2_0 (r p : Out S A) (k : Fin 5) : vv2 r p (0, k) = r.2 k := rfl
@[simp] theorem vv2_1 (r p : Out S A) (k : Fin 5) : vv2 r p (1, k) = p.2 k := rfl

theorem pr2_vv3 (r j p : Out S A) :
    pr2 (fun k => vv3 r j p (iv 0 k)) (fun k => vv3 r j p (iv 1 k)) = pr2 (ix r.2) (ix j.2) := rfl

theorem rowE_canon (ρ : S.RF) (ι : Fin 3 → A) :
    (∀ c, (rowE (S := S) ρ ι).2 3 ≤ c) ∧ ∀ c, (rowE (S := S) ρ ι).2 4 ≤ c :=
  ⟨m0_le, m0_le⟩

@[simp] theorem ix_rowE (ρ : S.RF) (ι : Fin 3 → A) : ix (rowE (S := S) ρ ι).2 = ι := ix_mkv _ _ _

@[simp] theorem pe_snd (j : Fin (S.mN + 1)) (a b : A) (k : Fin 5) :
    (pe (S := S) j a b).2 k = mkv (z3 A) a b k := rfl

theorem coefVal_num (ρ : S.RF) (ι : Fin 3 → A) (f : S.NF) (j : Fin S.mN) (v : Fin 5 → A) :
    IPCoefVal (rowE ρ ι) (ot S (Tg.num f j) v) =
      if Inc S A ρ f ι (ix v) then 2 ^ prk j.castSucc (v 3) (v 4) else 0 := by
  unfold IPCoefVal
  rw [binNum_ite_single _ (pe j.castSucc (v 3) (v 4)) (ipPosn_pe _ _ _), R_pe]
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipCoef_iff _ _ _).trans ?_
  rw [pe_inj]
  show (coefF S (Tg.row ρ) (Tg.num f j) (Tg.pos jp)).Realize
    (vv3 (rowE ρ ι) (ot S (Tg.num f j) v) (pe jp a b)) ↔ _
  simp only [coefF]
  split_ifs with h
  · subst h
    simp only [Formula.realize_inf, realize_canonF, realize_rel2, realize_posAtF, pr2_vv3]
    simp only [ix_rowE, ot_snd]
    constructor
    · rintro ⟨-, hinc, -, ha, hb⟩
      exact ⟨hinc, trivial, ha, hb⟩
    · rintro ⟨hinc, -, ha, hb⟩
      exact ⟨⟨m0_le, m0_le⟩, hinc, ⟨m0_le, m0_le, m0_le⟩, ha, hb⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    intro _ h'
    exact absurd h' h

theorem coefVal_cnum (ρ : S.RF) (ι : Fin 3 → A) (f : S.NF) (j : Fin S.mN) (v : Fin 5 → A) :
    IPCoefVal (rowE ρ ι) (ot S (Tg.cnum f j) v) =
      if IncC S A ρ f ι (ix v) then 2 ^ prk j.castSucc (v 3) (v 4) else 0 := by
  unfold IPCoefVal
  rw [binNum_ite_single _ (pe j.castSucc (v 3) (v 4)) (ipPosn_pe _ _ _), R_pe]
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipCoef_iff _ _ _).trans ?_
  rw [pe_inj]
  show (coefF S (Tg.row ρ) (Tg.cnum f j) (Tg.pos jp)).Realize
    (vv3 (rowE ρ ι) (ot S (Tg.cnum f j) v) (pe jp a b)) ↔ _
  simp only [coefF]
  split_ifs with h
  · subst h
    simp only [Formula.realize_inf, realize_canonF, realize_rel2, realize_posAtF, pr2_vv3]
    simp only [ix_rowE, ot_snd]
    constructor
    · rintro ⟨-, hinc, -, ha, hb⟩
      exact ⟨hinc, trivial, ha, hb⟩
    · rintro ⟨hinc, -, ha, hb⟩
      exact ⟨⟨m0_le, m0_le⟩, hinc, ⟨m0_le, m0_le, m0_le⟩, ha, hb⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    intro _ h'
    exact absurd h' h

theorem two_pow_R_minpos : 2 ^ R (minpos (S := S) (A := A)) = 1 := by rw [R_minpos]; rfl
theorem two_pow_R_mpos : 2 ^ R (mpos (S := S) (A := A)) = Mv S A := by rw [R_mpos]; rfl

theorem minPos_iff (jp : Fin (S.mN + 1)) (a b : A) {n : ℕ} (i : Fin n) (w : Fin n × Fin 5 → A)
    (hw : ∀ k, w (i, k) = (pe (S := S) jp a b).2 k) :
    (minPosF (L := L) jp i).Realize w ↔ pe (S := S) jp a b = minpos := by
  rw [realize_minPosF, pe_eq_minpos]
  simp only [hw, pe_snd]
  constructor
  · rintro ⟨h1, -, h3, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩; exact ⟨h1, ⟨m0_le, m0_le, m0_le⟩, h3, h4⟩

theorem mPos_iff (jp : Fin (S.mN + 1)) (a b : A) {n : ℕ} (i : Fin n) (w : Fin n × Fin 5 → A)
    (hw : ∀ k, w (i, k) = (pe (S := S) jp a b).2 k) :
    (mPosF (L := L) jp i).Realize w ↔ pe (S := S) jp a b = mpos := by
  rw [realize_mPosF, pe_eq_mpos]
  simp only [hw, pe_snd]
  constructor
  · rintro ⟨h1, -, h3, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩; exact ⟨h1, ⟨m0_le, m0_le, m0_le⟩, h3, h4⟩

theorem coefVal_bit (ρ : S.RF) (ι : Fin 3 → A) (g : S.BF) (idx : Fin 3 → A) :
    IPCoefVal (rowE ρ ι) (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) =
      (if B1 S A ρ g ι idx then 1 else 0) + (if BM S A ρ g ι idx then Mv S A else 0) := by
  unfold IPCoefVal
  rw [binNum_two _ _ minpos mpos (ipPosn_pe _ _ _) (ipPosn_pe _ _ _) minpos_ne_mpos,
    two_pow_R_minpos, two_pow_R_mpos]
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipCoef_iff _ _ _).trans ?_
  show (coefF S (Tg.row ρ) (Tg.bit g) (Tg.pos jp)).Realize
    (vv3 (rowE ρ ι) (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) (pe jp a b)) ↔ _
  simp only [coefF, Formula.realize_inf, Formula.realize_sup, realize_canonF, realize_rel2,
    pr2_vv3, ix_rowE, ot_snd, ix_mkv]
  rw [minPos_iff jp a b 2 _ (fun k => rfl), mPos_iff jp a b 2 _ (fun k => rfl)]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h
    exact ⟨⟨m0_le, m0_le⟩, ⟨m0_le, m0_le⟩, h⟩

theorem coefVal_cbit (ρ : S.RF) (ι : Fin 3 → A) (g : S.BF) (idx : Fin 3 → A) :
    IPCoefVal (rowE ρ ι) (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) =
      if BCM S A ρ g ι idx then Mv S A else 0 := by
  unfold IPCoefVal
  rw [binNum_ite_single _ mpos (ipPosn_pe _ _ _), two_pow_R_mpos]
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipCoef_iff _ _ _).trans ?_
  show (coefF S (Tg.row ρ) (Tg.cbit g) (Tg.pos jp)).Realize
    (vv3 (rowE ρ ι) (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) (pe jp a b)) ↔ _
  simp only [coefF, Formula.realize_inf, realize_canonF, realize_rel2,
    pr2_vv3, ix_rowE, ot_snd, ix_mkv]
  rw [mPos_iff jp a b 2 _ (fun k => rfl)]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h
    exact ⟨⟨m0_le, m0_le⟩, ⟨m0_le, m0_le⟩, h⟩

/-- A complement row. -/
def crowE (f : S.NF) (j : Fin S.mN) (w : Fin 5 → A) : Out S A := ot S (Tg.crow f j) w

/-- A complement row of a bit. -/
noncomputable def cbrowE (g : S.BF) (idx : Fin 3 → A) : Out S A :=
  ot S (Tg.cbrow g) (mkv idx (m0 A) (m0 A))

theorem coefVal_crow (f : S.NF) (j : Fin S.mN) (w : Fin 5 → A) (t : Tg S.NF S.BF S.RF S.mN)
    (v : Fin 5 → A) :
    IPCoefVal (crowE f j w) (ot S t v) =
      if (t = Tg.num f j ∨ t = Tg.cnum f j) ∧ v = w then 1 else 0 := by
  unfold IPCoefVal
  rw [binNum_ite_single ((t = Tg.num f j ∨ t = Tg.cnum f j) ∧ v = w) minpos (ipPosn_pe _ _ _),
    two_pow_R_minpos]
  · split_ifs <;> rfl
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipCoef_iff _ _ _).trans ?_
  show (coefF S (Tg.crow f j) t (Tg.pos jp)).Realize
    (vv3 (crowE f j w) (ot S t v) (pe jp a b)) ↔ _
  rcases t with _ | ⟨f', j'⟩ | ⟨f', j'⟩ | _ | _ | _ | _ | _ <;>
    simp only [coefF, Formula.realize_bot, reduceCtorEq, false_or, or_false, false_and, iff_false,
      not_false_eq_true, Tg.num.injEq, Tg.cnum.injEq]
  all_goals
    split_ifs with h
    · simp only [Formula.realize_inf, realize_eqTupF, h, and_self, true_and]
      rw [minPos_iff jp a b 2 _ (fun k => rfl)]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨funext fun k => (congrFun h1 k).symm, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨funext fun k => (congrFun h1 k).symm, h2⟩
    · simp only [Formula.realize_bot, false_iff, not_and]
      intro h'
      exact absurd h'.1 h

theorem coefVal_cbrow (g : S.BF) (idx : Fin 3 → A) (t : Tg S.NF S.BF S.RF S.mN)
    (v : Fin 5 → A) :
    IPCoefVal (cbrowE g idx) (ot S t v) =
      if (t = Tg.bit g ∨ t = Tg.cbit g) ∧ v = mkv idx (m0 A) (m0 A) then 1 else 0 := by
  unfold IPCoefVal
  rw [binNum_ite_single ((t = Tg.bit g ∨ t = Tg.cbit g) ∧ v = mkv idx (m0 A) (m0 A)) minpos
    (ipPosn_pe _ _ _), two_pow_R_minpos]
  · split_ifs <;> rfl
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipCoef_iff _ _ _).trans ?_
  show (coefF S (Tg.cbrow g) t (Tg.pos jp)).Realize
    (vv3 (cbrowE g idx) (ot S t v) (pe jp a b)) ↔ _
  rcases t with _ | ⟨f', j'⟩ | ⟨f', j'⟩ | g' | g' | _ | _ | _ <;>
    simp only [coefF, Formula.realize_bot, reduceCtorEq, false_or, or_false, false_and, iff_false,
      not_false_eq_true, Tg.bit.injEq, Tg.cbit.injEq]
  all_goals
    split_ifs with h
    · simp only [Formula.realize_inf, realize_eqTupF, realize_canonF, h, true_and]
      rw [minPos_iff jp a b 2 _ (fun k => rfl)]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨funext fun k => (congrFun h1 k).symm, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨m0_le, m0_le⟩, funext fun k => (congrFun h1 k).symm, h2⟩
    · simp only [Formula.realize_bot, false_iff, not_and]
      intro h'
      exact absurd h'.1 h

theorem coefVal_row_other (ρ : S.RF) (ι : Fin 3 → A) (t : Tg S.NF S.BF S.RF S.mN)
    (ht : (∀ j, t ≠ .pos j) ∨ True) (v : Fin 5 → A)
    (h1 : ∀ f j, t ≠ .num f j) (h2 : ∀ f j, t ≠ .cnum f j) (h3 : ∀ g, t ≠ .bit g)
    (h4 : ∀ g, t ≠ .cbit g) : IPCoefVal (rowE ρ ι) (ot S t v) = 0 := by
  unfold IPCoefVal
  refine binNum_zero _ fun p hp => ?_
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine fun h => ?_
  have h' := (ipCoef_iff _ _ _).mp h
  change (coefF S (Tg.row ρ) t (Tg.pos jp)).Realize _ at h'
  rcases t with _ | ⟨f', j'⟩ | ⟨f', j'⟩ | g' | g' | _ | _ | _
  · exact h'
  · exact h1 _ _ rfl
  · exact h2 _ _ rfl
  · exact h3 _ rfl
  · exact h4 _ rfl
  · exact h'
  · exact h'
  · exact h'

/-! ### Right-hand sides -/

theorem rhsVal_row (ρ : S.RF) (ι : Fin 3 → A) : IPRhsVal (rowE ρ ι) = rhs S A ρ ι := by
  unfold IPRhsVal rhs
  by_cases hW : S.rW ρ
  · rw [if_pos hW]
    refine binNum_range (R1 S A ρ ι) _ fun p hp => ?_
    obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
    refine (ipRhs_iff _ _).trans ?_
    show (rhsF S (Tg.row ρ) (Tg.pos jp)).Realize (vv2 (rowE ρ ι) (pe jp a b)) ↔ _
    simp only [rhsF, hW, if_true, Formula.realize_inf, realize_canonF, R_pe]
    have hlt : prk jp a b < W S A ↔ jp.val < S.mN := by
      have := ra_lt a
      have := ra_lt b
      have hx : ra a * NA A + ra b < NA A * NA A := by nlinarith
      unfold prk W
      constructor
      · intro h
        by_contra hc
        have : S.mN * (NA A * NA A) ≤ jp.val * (NA A * NA A) := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro h
        have : (jp.val + 1) * (NA A * NA A) ≤ S.mN * (NA A * NA A) := Nat.mul_le_mul_right _ h
        nlinarith
    rw [hlt]
    split_ifs with hj
    · simp only [Formula.realize_inf, Formula.realize_not, realize_canonPF, realize_rel1]
      rw [minPos_iff jp a b 1 _ (fun k => rfl)]
      simp only [vv2_0, vv2_1, pe_snd]
      have : (fun k => (rowE (S := S) ρ ι).2 (iv (0 : Fin 2) k).2) = ι := by
        funext k; fin_cases k <;> rfl
      constructor
      · rintro ⟨-, -, h⟩
        refine ⟨hj, ?_⟩
        rwa [R1, ← this]
      · rintro ⟨-, h⟩
        refine ⟨⟨m0_le, m0_le⟩, ⟨m0_le, m0_le, m0_le⟩, ?_⟩
        rwa [R1, ← this] at h
    · simp only [Formula.realize_bot, and_false, false_iff, not_and]
      intro h; exact absurd h hj
  · rw [if_neg hW]
    rw [binNum_two (R1 S A ρ ι) (S.rM ρ = true) minpos mpos (ipPosn_pe _ _ _) (ipPosn_pe _ _ _)
      minpos_ne_mpos, two_pow_R_minpos, two_pow_R_mpos]
    · congr 1
      by_cases h : S.rM ρ <;> simp [h]
    intro p hp
    obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
    refine (ipRhs_iff _ _).trans ?_
    show (rhsF S (Tg.row ρ) (Tg.pos jp)).Realize (vv2 (rowE ρ ι) (pe jp a b)) ↔ _
    have hW' : S.rW ρ = false := by simpa using hW
    simp only [rhsF, hW', Bool.false_eq_true, if_false, Formula.realize_inf, realize_canonF,
      Formula.realize_sup, realize_rel1]
    rw [minPos_iff jp a b 1 _ (fun k => rfl)]
    have : (fun k => (vv2 (rowE (S := S) ρ ι) (pe jp a b)) (iv (0 : Fin 2) k)) = ι := by
      funext k; fin_cases k <;> rfl
    rw [this]
    by_cases hM : S.rM ρ
    · simp only [hM, if_true]
      rw [mPos_iff jp a b 1 _ (fun k => rfl)]
      constructor
      · rintro ⟨-, h⟩; simpa [R1] using h
      · intro h; exact ⟨⟨m0_le, m0_le⟩, by simpa [R1] using h⟩
    · simp only [hM, Bool.false_eq_true, if_false, Formula.realize_bot, or_false, false_and]
      constructor
      · rintro ⟨-, h⟩; simpa [R1] using h
      · intro h; exact ⟨⟨m0_le, m0_le⟩, by simpa [R1] using h⟩

theorem rhsVal_crow (f : S.NF) (j : Fin S.mN) (w : Fin 5 → A) : IPRhsVal (crowE f j w) = 1 := by
  unfold IPRhsVal
  rw [binNum_single minpos (ipPosn_pe _ _ _), two_pow_R_minpos]
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipRhs_iff _ _).trans ?_
  show (rhsF S (Tg.crow f j) (Tg.pos jp)).Realize (vv2 (crowE f j w) (pe jp a b)) ↔ _
  simp only [rhsF]
  exact minPos_iff jp a b 1 _ (fun k => rfl)

theorem rhsVal_cbrow (g : S.BF) (idx : Fin 3 → A) : IPRhsVal (cbrowE g idx) = 1 := by
  unfold IPRhsVal
  rw [binNum_single minpos (ipPosn_pe _ _ _), two_pow_R_minpos]
  intro p hp
  obtain ⟨jp, a, b, rfl⟩ := eq_pe' hp
  refine (ipRhs_iff _ _).trans ?_
  show (rhsF S (Tg.cbrow g) (Tg.pos jp)).Realize (vv2 (cbrowE g idx) (pe jp a b)) ↔ _
  simp only [rhsF, Formula.realize_inf, realize_canonF]
  rw [minPos_iff jp a b 1 _ (fun k => rfl)]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨m0_le, m0_le⟩, h⟩

end Coef

end CF.IPGen
