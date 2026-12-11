import Proof.MembPoly

/-!
# The reduction in case II with `Avg`
-/

open Turing.MultiTapeTM Finset Cslib.Complexity

namespace Problem

section
variable (p : Param) (D : IIData p.case.val.1)

/-- The membership pairs of the average construction, as a list. -/
def membAL (A : List (List Bool)) (d pp : ℕ) : List (ℤ × ℤ) :=
  membL A.length (edgeList A) 1 d pp (elA A.length) (fun j => ((2 * A.length + j : ℕ) : ℤ))

theorem elA_poly : ComputableInPolyTime (fun q : ℕ × ℕ => elA q.1 q.2 0)
    (encPair encUnary encUnary) encIntBin := by
  unfold elA
  have hc : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 < 2 * q.1)) (encPair encUnary encUnary)
      encBool := by polytime
  have h1 : ComputableInPolyTime (fun q : ℕ × ℕ => (q.2 : ℤ)) (encPair encUnary encUnary)
      encIntBin := by polytime
  have h := ComputableInPolyTime.ite' hc h1 (ComputableInPolyTime.const (-1 : ℤ))
  convert h using 2 with q
  simp

theorem membAL_poly : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => membAL x.1 x.2.1 x.2.2)
    (encPair encBoolTable (encPair encUnary encUnary)) (encList (encPair encIntBin encIntBin)) := by
  unfold membAL
  have hEL : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => edgeList x.1)
      (encPair encBoolTable (encPair encUnary encUnary)) (encList (encPair encUnary encUnary)) :=
    edgeList_poly.comp (ComputableInPolyTime.fst _ _)
  have hel : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ × ℕ) × ℕ) × ℕ =>
      elA q.1.1.1.length q.1.2 q.2) (encPair (encPair (encPair encBoolTable (encPair encUnary encUnary))
        encUnary) encUnary) encIntBin := by
    have hg : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ × ℕ) × ℕ) × ℕ =>
        (q.1.1.1.length, q.1.2)) (encPair (encPair (encPair encBoolTable (encPair encUnary encUnary))
          encUnary) encUnary) (encPair encUnary encUnary) := by polytime
    have h := elA_poly.comp hg
    convert h using 2
    rfl
  have hpad : ComputableInPolyTime (fun q : (List (List Bool) × ℕ × ℕ) × ℕ =>
      ((2 * q.1.1.length + q.2 : ℕ) : ℤ))
      (encPair (encPair encBoolTable (encPair encUnary encUnary)) encUnary) encIntBin := by polytime
  exact membL_poly (by polytime) (ComputableInPolyTime.const 1) (by polytime) (by polytime) hEL hel hpad

theorem instIIA_eq (A : List (List Bool)) (d pp : ℕ) :
    instIIA D A d pp = instII D (membAL A d pp).toFinset (setsPL A.length (edgeList A) d).toFinset
      ([0] : List ℤ).toFinset 1 := by
  unfold instIIA membAL
  rw [membL_toFinset, setsPL_toFinset, edgeList_toFinset]
  rfl

/-- The instances queried in the average construction. -/
def instsA (A : List (List Bool)) : List Instance :=
  (List.range ((edgeList A).length + 1)).flatMap fun d =>
    (List.range (2 * A.length + 1)).map fun pp => instIIA D A d pp

theorem instsA_poly : ComputableInPolyTime (instsA p D) encBoolTable (encList Spec.enc) := by
  have hset : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ =>
      setsPL x.1.length (edgeList x.1) x.2.1) (encPair encBoolTable (encPair encUnary encUnary))
      (encList encIntBin) :=
    setsPL_poly.comp (g := fun x : List (List Bool) × ℕ × ℕ => (x.1, x.2.1)) (by polytime)
  have h1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => instIIA D x.1 x.2.1 x.2.2)
      (encPair encBoolTable (encPair encUnary encUnary)) Spec.enc := by
    have := instII_poly D 1 membAL_poly hset
      (ComputableInPolyTime.const (([0] : List ℤ)) : ComputableInPolyTime
        (fun _ : List (List Bool) × ℕ × ℕ => ([0] : List ℤ))
        (encPair encBoolTable (encPair encUnary encUnary)) (encList encIntBin))
    convert this using 1
    funext x
    exact instIIA_eq p D x.1 x.2.1 x.2.2
  have hr : ComputableInPolyTime (fun A : List (List Bool) => List.range ((edgeList A).length + 1))
      encBoolTable (encList encUnary) := by
    have := edgeList_poly
    polytime
  have hinner : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
      (List.range (2 * x.1.length + 1)).map fun pp => instIIA D x.1 x.2 pp)
      (encPair encBoolTable encUnary) (encList Spec.enc) := by
    have hr2 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => List.range (2 * x.1.length + 1))
        (encPair encBoolTable encUnary) (encList encUnary) := by polytime
    have hb : ComputableInPolyTime (fun y : (List (List Bool) × ℕ) × ℕ => instIIA D y.1.1 y.1.2 y.2)
        (encPair (encPair encBoolTable encUnary) encUnary) Spec.enc :=
      h1.comp (g := fun y : (List (List Bool) × ℕ) × ℕ => (y.1.1, y.1.2, y.2)) (by polytime)
    exact ComputableInPolyTime.mapWithInput (f := fun (x : List (List Bool) × ℕ) pp =>
      instIIA D x.1 x.2 pp) hr2 hb
  exact ComputableInPolyTime.flatMapWithInput (f := fun A d =>
    (List.range (2 * A.length + 1)).map fun pp => instIIA D A d pp) hr hinner

end

/-- The number of bits read per value, average construction. -/
def WA (A : List (List Bool)) : ℕ :=
  4 * ((2 * (edgeList A).length + 1) * (2 * (edgeList A).length + 1) +
    (2 * (2 * A.length) + 1) * (2 * A.length + 1) + (2 * A.length + 1) + (edgeList A).length) + 4

theorem WA_poly : ComputableInPolyTime WA encBoolTable encUnary := by
  have hn : ComputableInPolyTime (fun A : List (List Bool) => A.length) encBoolTable encUnary :=
    ComputableInPolyTime.length_list _
  have hs : ComputableInPolyTime (fun A : List (List Bool) => (edgeList A).length) encBoolTable
      encUnary := (ComputableInPolyTime.length_list _).comp edgeList_poly
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => (2 * p.2 + 1) * (2 * p.2 + 1))
      (encPair encUnary encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => (2 * (2 * p.1) + 1) * (2 * p.1 + 1))
      (encPair encUnary encUnary) encUnary := by polytime
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 1 + p.2)
      (encPair encUnary encUnary) encUnary := by polytime
  have h4 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 4 * (q.1.1 + q.1.2 + q.2) + 4)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by polytime
  have h := h4.comp ((h1.prod h2).prod h3)
  have h' := h.comp (hn.prod hs)
  convert h' using 1
  funext A
  simp only [Function.comp, WA]
  ring

/-- The scaled values `N_d(p)`, in integers. -/
def NlistA (M s d : ℕ) (vals : List ℚ) : List ℤ :=
  (List.range (M + 1)).map fun pp =>
    (vals.getD (d * (M + 1) + pp) 0 * ((((List.range (M + 1)).map fun c => c + 1 + pp).prod : ℕ) : ℚ) *
      ((s + d + 1).factorial : ℚ)).num

/-- The scaled values `P(d)` of the average construction, in integers. -/
def PlistA (M s : ℕ) (vals : List ℚ) : List ℤ :=
  (List.range (s + 1)).map fun d =>
    (Rat.divInt (recoverPZ M (NlistA M s d vals)) (d.factorial : ℤ)).num

/-- The post-processing of the average construction. -/
def postA (x : List (List Bool) × List ℚ) : ℕ :=
  if x.1.length ≤ (edgeList x.1).length then
    (recoverDZ (edgeList x.1).length (PlistA (2 * x.1.length) (edgeList x.1).length x.2)
      x.1.length).natAbs
  else 0

theorem recoverP_smul (M : ℕ) (c : ℚ) (N : ℕ → ℚ) :
    recoverP M (fun p => c * N p) = c * recoverP M N := by
  unfold recoverP
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  ring

abbrev encMSD := encPair (encPair encUnary (encPair encUnary encUnary)) (encList encRat)

theorem NlistA_poly : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List ℚ =>
    NlistA x.1.1 x.1.2.1 x.1.2.2 x.2) encMSD (encList encIntBin) := by
  unfold NlistA
  have hr : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List ℚ => List.range (x.1.1 + 1)) encMSD
      (encList encUnary) := by polytime
  have hget : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
      q.1.2.getD (q.1.1.2.2 * (q.1.1.1 + 1) + q.2) 0) (encPair encMSD encUnary) encRat :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (by polytime) 0
  have hprodN : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
      ((List.range (q.1.1.1 + 1)).map fun c => c + 1 + q.2).prod) (encPair encMSD encUnary) encNat := by
    have hl : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
        (List.range (q.1.1.1 + 1)).map fun c => c + 1 + q.2) (encPair encMSD encUnary)
        (encList encNat) := by
      have hr' : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ => List.range (q.1.1.1 + 1))
          (encPair encMSD encUnary) (encList encUnary) := by polytime
      have hb : ComputableInPolyTime (fun y : (((ℕ × ℕ × ℕ) × List ℚ) × ℕ) × ℕ => y.2 + 1 + y.1.2)
          (encPair (encPair encMSD encUnary) encUnary) encNat := by polytime
      exact ComputableInPolyTime.mapWithInput (f := fun (q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ) c =>
        c + 1 + q.2) hr' hb
    exact ComputableInPolyTime.binary_prod.comp hl
  have hprodQ : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
      ((((List.range (q.1.1.1 + 1)).map fun c => c + 1 + q.2).prod : ℕ) : ℚ))
      (encPair encMSD encUnary) encRat :=
    ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.intBin_natCast.comp hprodN)
  have hfac : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
      (((q.1.1.2.1 + q.1.1.2.2 + 1).factorial : ℕ) : ℚ)) (encPair encMSD encUnary) encRat := by
    have h : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
        (q.1.1.2.1 + q.1.1.2.2 + 1).factorial) (encPair encMSD encUnary) encNat :=
      ComputableInPolyTime.binary_factorial.comp (by polytime)
    exact ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.intBin_natCast.comp h)
  have hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
      (q.1.2.getD (q.1.1.2.2 * (q.1.1.1 + 1) + q.2) 0 *
        ((((List.range (q.1.1.1 + 1)).map fun c => c + 1 + q.2).prod : ℕ) : ℚ) *
        (((q.1.1.2.1 + q.1.1.2.2 + 1).factorial : ℕ) : ℚ)).num) (encPair encMSD encUnary) encIntBin :=
    ComputableInPolyTime.rat_num.comp (g := fun q : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ =>
      q.1.2.getD (q.1.1.2.2 * (q.1.1.1 + 1) + q.2) 0 *
        ((((List.range (q.1.1.1 + 1)).map fun c => c + 1 + q.2).prod : ℕ) : ℚ) *
        (((q.1.1.2.1 + q.1.1.2.2 + 1).factorial : ℕ) : ℚ))
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' hget hprodQ) hfac)
  have h := ComputableInPolyTime.mapWithInput (f := fun (x : (ℕ × ℕ × ℕ) × List ℚ) (pp : ℕ) =>
      (x.2.getD (x.1.2.2 * (x.1.1 + 1) + pp) 0 *
        ((((List.range (x.1.1 + 1)).map fun c => c + 1 + pp).prod : ℕ) : ℚ) *
        (((x.1.2.1 + x.1.2.2 + 1).factorial : ℕ) : ℚ)).num) hr hbody
  convert h using 3 with x pp

abbrev encMS := encPair (encPair encUnary encUnary) (encList encRat)

theorem PlistA_poly : ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℚ => PlistA x.1.1 x.1.2 x.2)
    encMS (encList encIntBin) := by
  unfold PlistA
  have hr : ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℚ => List.range (x.1.2 + 1)) encMS
      (encList encUnary) := by polytime
  have hN : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × ℕ => NlistA q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair encMS encUnary) (encList encIntBin) :=
    NlistA_poly.comp (g := fun q : ((ℕ × ℕ) × List ℚ) × ℕ => ((q.1.1.1, q.1.1.2, q.2), q.1.2))
      (by polytime)
  have hR : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × ℕ =>
      recoverPZ q.1.1.1 (NlistA q.1.1.1 q.1.1.2 q.2 q.1.2)) (encPair encMS encUnary) encIntBin :=
    recoverPZ_poly.comp (g := fun q : ((ℕ × ℕ) × List ℚ) × ℕ =>
      (q.1.1.1, NlistA q.1.1.1 q.1.1.2 q.2 q.1.2)) ((by polytime : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List ℚ) × ℕ => q.1.1.1) (encPair encMS encUnary) encUnary).prod hN)
  have hf : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × ℕ => ((q.2.factorial : ℕ) : ℤ))
      (encPair encMS encUnary) encIntBin := by polytime
  have hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℚ) × ℕ =>
      (Rat.divInt (recoverPZ q.1.1.1 (NlistA q.1.1.1 q.1.1.2 q.2 q.1.2)) (q.2.factorial : ℤ)).num)
      (encPair encMS encUnary) encIntBin :=
    ComputableInPolyTime.rat_num.comp (ComputableInPolyTime.rat_divInt' hR hf)
  exact ComputableInPolyTime.mapWithInput (f := fun (x : (ℕ × ℕ) × List ℚ) d =>
    (Rat.divInt (recoverPZ x.1.1 (NlistA x.1.1 x.1.2 d x.2)) (d.factorial : ℤ)).num) hr hbody

theorem postA_poly : ComputableInPolyTime postA (encPair encBoolTable (encList encRat)) encNat := by
  unfold postA
  have hs : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => (edgeList x.1).length)
      (encPair encBoolTable (encList encRat)) encUnary :=
    (ComputableInPolyTime.length_list _).comp (edgeList_poly.comp (ComputableInPolyTime.fst _ _))
  have hn : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => x.1.length)
      (encPair encBoolTable (encList encRat)) encUnary := by polytime
  have hP : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      PlistA (2 * x.1.length) (edgeList x.1).length x.2) (encPair encBoolTable (encList encRat))
      (encList encIntBin) :=
    PlistA_poly.comp (g := fun x : List (List Bool) × List ℚ =>
      ((2 * x.1.length, (edgeList x.1).length), x.2))
      (((by polytime : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => 2 * x.1.length)
        (encPair encBoolTable (encList encRat)) encUnary).prod hs).prod (ComputableInPolyTime.snd _ _))
  have hR : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      recoverDZ (edgeList x.1).length (PlistA (2 * x.1.length) (edgeList x.1).length x.2) x.1.length)
      (encPair encBoolTable (encList encRat)) encIntBin :=
    recoverDZ_poly.comp (g := fun x : List (List Bool) × List ℚ =>
      (((edgeList x.1).length, PlistA (2 * x.1.length) (edgeList x.1).length x.2), x.1.length))
      ((hs.prod hP).prod hn)
  have hc : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      decide (x.1.length ≤ (edgeList x.1).length)) (encPair encBoolTable (encList encRat)) encBool := by
    polytime
  have h := ComputableInPolyTime.ite' hc (ComputableInPolyTime.intBin_natAbs.comp hR)
    (ComputableInPolyTime.const 0)
  convert h using 2 with x
  simp only [decide_eq_true_eq, Function.comp]

theorem getD_flatMap_block {α β : Type*} (L : List α) (W : ℕ) (f : α → List β) (dflt : β)
    (hf : ∀ a, (f a).length = W) (i j : ℕ) (hi : i < L.length) (hj : j < W) :
    (L.flatMap f).getD (i * W + j) dflt = (f L[i]).getD j dflt := by
  have h := drop_take_flatMap W f hf L i hi
  have : (L.flatMap f).getD (i * W + j) dflt = (((L.flatMap f).drop (i * W)).take W).getD j dflt := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
      List.getElem?_drop]
  rw [this, h]

theorem recoverP_congr (M : ℕ) (N N' : ℕ → ℚ) (h : ∀ e ≤ M, N e = N' e) :
    recoverP M N = recoverP M N' := by
  unfold recoverP
  congr 1
  apply sum_congr rfl
  intro e he
  rw [h e (Nat.lt_succ_iff.1 (mem_range.1 he))]

/-- The natural numerators of the coefficients `gA`. -/
def gN (A : List (List Bool)) (d c : ℕ) : ℕ :=
  ∑ k ∈ range ((edges A).card + 1), k.factorial * ((edges A).card + d + 1 - k - 1).factorial *
    (((edges A).powersetCard k).filter fun S => (vset A.length S).card = c).card

theorem gA_mul (A : List (List Bool)) (d c : ℕ) :
    gA A d c * ((edges A).card + d + 1).factorial = gN A d c := by
  unfold gA gN
  rw [sum_mul]
  push_cast
  apply sum_congr rfl
  intro k _
  rw [mul_right_comm, shapCoeff_mul_factorial]
  push_cast; ring

theorem gA_le (A : List (List Bool)) (d c : ℕ) : gA A d c ≤ 2 ^ (edges A).card := by
  unfold gA
  have h := (shap_sum_props (edges A).card ((edges A).card + d + 1) (by omega)
    (fun k => (((edges A).powersetCard k).filter fun S => (vset A.length S).card = c).card)).2.2
  refine h.trans ?_
  have : ∑ k ∈ range ((edges A).card + 1),
      ((((edges A).powersetCard k).filter fun S => (vset A.length S).card = c).card : ℚ) ≤
      ∑ k ∈ range ((edges A).card + 1), (((edges A).card.choose k : ℕ) : ℚ) := by
    apply sum_le_sum; intro k _
    rw [← card_powersetCard]; exact_mod_cast card_filter_le _ _
  refine this.trans ?_
  rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

theorem gA_nonneg (A : List (List Bool)) (d c : ℕ) : 0 ≤ gA A d c :=
  (shap_sum_props (edges A).card ((edges A).card + d + 1) (by omega) _).2.1

theorem prodList_eq (M pp : ℕ) :
    ((((List.range (M + 1)).map fun c => c + 1 + pp).prod : ℕ) : ℚ) =
      ∏ c ∈ range (M + 1), ((c : ℚ) + 1 + pp) := by
  rw [prod_range_list]; push_cast; rfl

theorem shapley_mul_prod (pa : Param) (D : IIData pa.case.val.1) (hτ : pa.tau = tauII D)
    (hα : pa.case.val.2 = Agg.avg) (A : List (List Bool)) (d pp : ℕ) :
    shapley pa (instIIA D A d pp) * (∏ c ∈ range (2 * A.length + 1), ((c : ℚ) + 1 + pp)) *
        ((edges A).card + d + 1).factorial =
      ((∑ c ∈ range (2 * A.length + 1), gN A d c *
        ∏ c' ∈ (range (2 * A.length + 1)).erase c, (c' + 1 + pp) : ℕ) : ℚ) := by
  rw [shapley_instIIA pa D hτ hα, ← eval_Npoly_nat]
  unfold Npoly
  rw [Polynomial.eval_finsetSum, sum_mul]
  push_cast
  apply sum_congr rfl
  intro c _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, ← gA_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  rw [mul_right_comm]
  congr 1
  apply prod_congr rfl
  intro c' _; ring

/-- **The reduction for `Avg`.** -/
theorem perm_oracle_IIA (pa : Param) (D : IIData pa.case.val.1) (hτ : pa.tau = tauII D)
    (hα : pa.case.val.2 = Agg.avg) :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count pa)) ZeroOnePermanent
      encBoolTable encNat := by
  apply reduction pa (instsA pa D) WA postA (instsA_poly pa D) WA_poly postA_poly
  · intro A I hI
    unfold instsA at hI
    simp only [List.mem_flatMap, List.mem_map] at hI
    obtain ⟨d, _, pp, _, rfl⟩ := hI
    exact valid_instIIA pa D A d pp
  · intro A I hI
    unfold instsA at hI
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hI
    obtain ⟨d, hd, pp, hpp, rfl⟩ := hI
    rw [length_edgeList] at hd
    set s := (edges A).card
    set M := 2 * A.length
    have hsh := shapley_mul_prod pa D hτ hα A d pp
    have hdef := shapley_instIIA pa D hτ hα A d pp
    set r := shapley pa (instIIA D A d pp)
    have hpos : ∀ c ∈ range (M + 1), (0 : ℚ) < (c : ℚ) + 1 + pp := fun c _ => by positivity
    have h0 : 0 ≤ r := by
      rw [hdef]; exact sum_nonneg fun c hc => div_nonneg (gA_nonneg A d c) (hpos c hc).le
    have hle : r ≤ (M + 1) * 2 ^ s := by
      rw [hdef]
      calc ∑ c ∈ range (M + 1), gA A d c / ((c : ℚ) + 1 + pp)
          ≤ ∑ c ∈ range (M + 1), (2 : ℚ) ^ s := sum_le_sum fun c hc => by
            rw [div_le_iff₀ (hpos c hc)]
            have h1 := gA_le A d c
            have h2 : (1 : ℚ) ≤ (c : ℚ) + 1 + pp := by have : (0:ℚ) ≤ c + pp := by positivity
                                                       linarith
            nlinarith [gA_nonneg A d c]
        _ = (M + 1) * 2 ^ s := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    set Pn := ((List.range (M + 1)).map fun c => c + 1 + pp).prod
    have hPn : (Pn : ℚ) = ∏ c ∈ range (M + 1), ((c : ℚ) + 1 + pp) := prodList_eq M pp
    have hPnle : Pn ≤ 2 ^ ((2 * M + 1) * (M + 1)) := by
      have : Pn ≤ (2 * M + 1) ^ (M + 1) := by
        have := List.prod_le_pow_card ((List.range (M + 1)).map fun c => c + 1 + pp) (2 * M + 1)
          (by intro x hx; simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨c, hc, rfl⟩ := hx; omega)
        simpa using this
      refine this.trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have hfac : (s + d + 1).factorial ≤ 2 ^ ((2 * s + 1) * (2 * s + 1)) :=
      (factorial_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num) (by
        have : s + d + 1 ≤ 2 * s + 1 := by omega
        nlinarith))
    set L := (2 * s + 1) * (2 * s + 1) + (2 * M + 1) * (M + 1) + (M + 1) + s
    have hD : (s + d + 1).factorial * Pn ≤ 2 ^ L := by
      calc (s + d + 1).factorial * Pn ≤ 2 ^ ((2 * s + 1) * (2 * s + 1)) * 2 ^ ((2 * M + 1) * (M + 1)) :=
            Nat.mul_le_mul hfac hPnle
        _ = 2 ^ ((2 * s + 1) * (2 * s + 1) + (2 * M + 1) * (M + 1)) := by rw [← pow_add]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hR : |r| ≤ 2 ^ L := by
      rw [abs_of_nonneg h0]
      refine hle.trans ?_
      have h1 : ((M : ℚ) + 1) ≤ 2 ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      calc ((M : ℚ) + 1) * 2 ^ s ≤ 2 ^ (M + 1) * 2 ^ s := by gcongr
        _ = 2 ^ (M + 1 + s) := by rw [← pow_add]
        _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
    have hint : ∃ z : ℤ, r * (((s + d + 1).factorial * Pn : ℕ) : ℚ) = z := by
      refine ⟨((∑ c ∈ range (2 * A.length + 1), gN A d c *
        ∏ c' ∈ (range (2 * A.length + 1)).erase c, (c' + 1 + pp) : ℕ) : ℤ), ?_⟩
      rw [Int.cast_natCast, ← hsh]
      push_cast
      rw [hPn]
      ring
    have := ratCode_lt r L _ (Nat.mul_pos (Nat.factorial_pos _) (by
      apply List.prod_pos; intro x hx; simp only [List.mem_map] at hx
      obtain ⟨c, _, rfl⟩ := hx; omega)) hD hint hR
    unfold WA
    rw [length_edgeList]
    exact this
  · intro A
    unfold postA instsA
    simp only
    rw [length_edgeList]
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    set vals := (List.range ((edges A).card + 1)).flatMap fun d =>
      (List.range ((2 * A.length) + 1)).map fun pp => shapley pa (instIIA D A d pp)
    split_ifs with hn
    · have hval : ∀ d ≤ (edges A).card, ∀ e ≤ (2 * A.length), vals.getD (d * ((2 * A.length) + 1) + e) 0 =
          shapley pa (instIIA D A d e) := by
        intro d hd e he
        rw [getD_flatMap_block _ ((2 * A.length) + 1) _ 0 (fun _ => by simp) d e (by simp; omega) (by omega)]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
        simp only [List.getElem_range]
      have hN : ∀ d ≤ (edges A).card, ∀ e ≤ (2 * A.length), (((NlistA (2 * A.length) (edges A).card d vals).getD e 0 : ℤ) : ℚ) =
          (((edges A).card + d + 1).factorial : ℚ) * (shapley pa (instIIA D A d e) *
            ∏ c ∈ range ((2 * A.length) + 1), ((c : ℚ) + 1 + e)) := by
        intro d hd e he
        unfold NlistA
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
          hval d hd e he, prodList_eq]
        have := shapley_mul_prod pa D hτ hα A d e
        rw [this, Rat.num_natCast, Int.cast_natCast, ← this]
        ring
      have hR : ∀ d ≤ (edges A).card, recoverPZ (2 * A.length) (NlistA (2 * A.length) (edges A).card d vals) =
          ((∑ k ∈ range ((edges A).card + 1), k.factorial * ((edges A).card + d - k).factorial * coverCount A k : ℕ) : ℤ) := by
        intro d hd
        apply recoverPZ_spec
        rw [recoverP_congr (2 * A.length) _ (fun e => (((edges A).card + d + 1).factorial : ℚ) * (shapley pa (instIIA D A d e) *
            ∏ c ∈ range ((2 * A.length) + 1), ((c : ℚ) + 1 + e))) (fun e he => hN d hd e he),
          recoverP_smul, recoverP_instIIA pa D hτ hα A d, mul_sum]
        push_cast
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        rw [← mul_assoc, mul_comm (((edges A).card + d + 1).factorial : ℚ), shapCoeff_mul_factorial,
          show (edges A).card + d + 1 - k - 1 = (edges A).card + d - k by omega]
        push_cast; ring
      have hP : ∀ d ≤ (edges A).card, (((PlistA (2 * A.length) (edges A).card vals).getD d 0 : ℤ) : ℚ) =
          Pd (edges A).card (fun k => (coverCount A k : ℚ)) d := by
        intro d hd
        unfold PlistA
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, hR d hd]
        have h1 : Rat.divInt ((∑ k ∈ range ((edges A).card + 1), k.factorial * ((edges A).card + d - k).factorial *
            coverCount A k : ℕ) : ℤ) (d.factorial : ℤ) = Pd (edges A).card (fun k => (coverCount A k : ℚ)) d := by
          rw [Rat.divInt_eq_div]
          unfold Pd
          push_cast
          rw [sum_div]
          apply sum_congr rfl
          intro k _
          ring
        rw [h1, Pd_nat, Rat.num_natCast]
        push_cast; rfl
      have hz : recoverDZ (edges A).card (PlistA (2 * A.length) (edges A).card vals) A.length = (ZeroOnePermanent A : ℤ) := by
        apply recoverDZ_spec
        rw [recoverD_congr (edges A).card _ (Pd (edges A).card (fun k => (coverCount A k : ℚ))) (fun e he => hP e he)]
        rw [recoverD_Pd _ _ hn, coverCount_eq_perm]
        exact (Int.cast_natCast _).symm
      rw [hz, Int.natAbs_natCast]
    · rw [← coverCount_eq_perm, coverCount_eq_zero (by omega)]

end Problem
