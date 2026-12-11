import Proof.Transport

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The one-call reductions from #Knapsack

For each effect function, a one-call reduction from #Knapsack (parsimoniously `#P`-hard in the
library) to the problem restricted to the well-formed structures:

* the interpretation `interp` with the rows `ktSpec` (global effects) or `locSpec z` (local
  effects, `z = 0` for `e_pos` and `z = k - 1` for `e^k_top`);
* a post-processing term multiplying by `1` if the order `le` of the instance is linear, by `0`
  otherwise (#Knapsack counts nothing then), and recovering `N` from the count by the identities
  `count = 4 · 2^ℓ + N` (`e_kτ`), `count + N = 6 · 2^ℓ` (`e_Ham`), `count + 2N = 8 · 2^ℓ`
  (`e_pos`) and `count = 2N` (`e^k_top`), `ℓ` being the number of items.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Cor11

open Tg

/-! ### The order of the instance is linear, as a sentence -/

/-- “`le` is a linear order”, as a formula without free variables. -/
noncomputable def linF : bwOrd.Formula (Fin 0) :=
  fo% (∀ x, bleSym(x, x)) ∧ (∀ x y z, bleSym(x, y) → bleSym(y, z) → bleSym(x, z)) ∧
    (∀ x y, bleSym(x, y) → bleSym(y, x) → x ≐ y) ∧ (∀ x y, bleSym(x, y) ∨ bleSym(y, x))

private theorem fin_cons_two' {α : Type} {n : ℕ} (x : α) (p : Fin (n + 2) → α) :
    (Fin.cons x p : Fin (n + 3) → α) 2 = p 1 := rfl

theorem realize_linF {A : Type} [Language.binWeights.Structure A] [LinearOrder A]
    (v : Fin 0 → A) : linF.Realize v ↔ IsLinOrd (BWLe (A := A)) := by
  simp only [linF, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two']
  exact Iff.rfl

/-- `1` if the order of the instance is linear, `0` otherwise. -/
noncomputable def linT : PolyTerm Language.binWeights :=
  PolyTerm.card (PolyTerm.cardInterp linF)

/-- The number of items. -/
noncomputable def itemsT : PolyTerm Language.binWeights :=
  PolyTerm.count (itemF (0 : Fin 1))

section Facts

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

open Classical in
theorem eval_linT : linT.eval A = if IsLinOrd (BWLe (A := A)) then 1 else 0 := by
  change Nat.card ((PolyTerm.cardInterp linF).MapRel A) = _
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))⟩,
      ⟨⟨((), finZeroElim), (realize_linF _).mpr h⟩⟩⟩
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun x => h ((realize_linF _).mp x.2)⟩

theorem eval_itemsT : itemsT.eval A = Nat.card (Items A) := by
  rw [itemsT, PolyTerm.eval_count_one]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => realize_itemF)

variable [Finite A]

theorem exists_bot [Nonempty A] : ∃ a₀ : A, IsBot a₀ := by
  obtain ⟨a, ha⟩ := Finite.exists_min (id : A → A)
  exact ⟨a, ha⟩

theorem weight_lt (hlin : IsLinOrd (BWLe (A := A))) (a : A) : BWWeight a < 2 ^ posCount A :=
  binNum_lt_two_pow hlin _ BWPosn rfl _

theorem target_lt (hlin : IsLinOrd (BWLe (A := A))) : BWTarget A < 2 ^ posCount A :=
  binNum_lt_two_pow hlin _ BWPosn rfl _

theorem sum_lt_bigH [Fintype (Items A)] (hlin : IsLinOrd (BWLe (A := A))) :
    2 * (∑ i : Items A, BWWeight i.1) < bigH A := by
  have h1 : (∑ i : Items A, BWWeight i.1) ≤ Fintype.card (Items A) * 2 ^ posCount A := by
    calc (∑ i : Items A, BWWeight i.1) ≤ ∑ _i : Items A, 2 ^ posCount A :=
          Finset.sum_le_sum fun i _ => (weight_lt hlin i.1).le
      _ = Fintype.card (Items A) * 2 ^ posCount A := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h2 : Fintype.card (Items A) < 2 ^ Nat.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt (Finite.card_subtype_le _) Nat.lt_two_pow_self
  have h3 : Fintype.card (Items A) * 2 ^ posCount A < 2 ^ Nat.card A * 2 ^ posCount A :=
    Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  rw [bigH, pow_add, pow_add, pow_one]
  calc 2 * (∑ i : Items A, BWWeight i.1) < 2 * (2 ^ Nat.card A * 2 ^ posCount A) := by omega
    _ = 2 * 2 ^ posCount A * 2 ^ Nat.card A := by ring

theorem target_lt_bigH (hlin : IsLinOrd (BWLe (A := A))) : 2 * BWTarget A + 1 < bigH A := by
  have h := target_lt hlin
  have h2 : 2 ^ posCount A ≤ 2 ^ posCount A * 2 ^ Nat.card A :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [bigH, pow_add, pow_add, pow_one]
  calc 2 * BWTarget A + 1 < 2 * 2 ^ posCount A := by omega
    _ ≤ 2 * (2 ^ posCount A * 2 ^ Nat.card A) := Nat.mul_le_mul_left _ h2
    _ = 2 * 2 ^ posCount A * 2 ^ Nat.card A := by ring

theorem sharpKnapsack_of_not_lin (hlin : ¬IsLinOrd (BWLe (A := A))) : SharpKnapsack A = 0 := by
  change Nat.card {S : A → Prop // KnapsackSol A S} = 0
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun S => hlin S.2.2.1⟩

/-- The weight of the set of items selected by `v`, as a sum over a set. -/
theorem finsum_sel [Fintype (Items A)] (v : Items A → Fin 2) :
    (∑ᶠ a ∈ {a : A | ∃ h : BWItem a, v ⟨a, h⟩ = 1}, BWWeight a) =
      selW (fun i : Items A => BWWeight i.1) v := by
  classical
  have hb : (∑ᶠ i ∈ {i : Items A | v i = 1}, BWWeight i.1) =
      ∑ᶠ a ∈ {a : A | ∃ h : BWItem a, v ⟨a, h⟩ = 1}, BWWeight a := by
    refine finsum_mem_eq_of_bijOn Subtype.val ⟨?_, ?_, ?_⟩ fun i _ => rfl
    · intro i hi
      exact ⟨i.2, hi⟩
    · intro i _ j _ h
      exact Subtype.ext h
    · rintro a ⟨h, hv⟩
      exact ⟨⟨a, h⟩, hv, rfl⟩
  rw [← hb, show {i : Items A | v i = 1} = ↑(Finset.univ.filter fun i => v i = 1) by
    ext i; simp, finsum_mem_coe_finset, Finset.sum_filter, selW]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : v i = 0 ∨ v i = 1 := by generalize v i = c; fin_cases c <;> simp
  rcases this with h | h <;> simp [h]

/-- **The number of solutions** of the instance is the number of sets of items of weight `T`. -/
theorem solCount_eq [Fintype (Items A)] [DecidableEq (Items A)]
    (hlin : IsLinOrd (BWLe (A := A))) :
    solCount (fun i : Items A => BWWeight i.1) (BWTarget A) = SharpKnapsack A := by
  classical
  rw [solCount, ← Nat.card_eq_fintype_card]
  change _ = Nat.card {S : A → Prop // KnapsackSol A S}
  have hS : ∀ (S : {S : A → Prop // KnapsackSol A S}) (a : A),
      (∃ h : BWItem a, (if S.1 a then (1 : Fin 2) else 0) = 1) ↔ S.1 a := by
    intro S a
    constructor
    · rintro ⟨-, h⟩
      by_contra hn
      rw [if_neg hn] at h
      exact absurd h (by decide)
    · intro h
      exact ⟨S.2.2.2.1 a h, by rw [if_pos h]⟩
  have hinv : ∀ S : {S : A → Prop // KnapsackSol A S},
      selW (fun i : Items A => BWWeight i.1) (fun i => if S.1 i.1 then 1 else 0) = BWTarget A := by
    intro S
    rw [← finsum_sel]
    have hset : {a : A | ∃ h : BWItem a, (fun i : Items A => if S.1 i.1 then (1 : Fin 2) else 0)
        ⟨a, h⟩ = 1} = {a | S.1 a} := by
      ext a; exact hS S a
    rw [hset]
    exact S.2.2.2.2
  refine Nat.card_congr
    { toFun := fun v => ⟨fun a => ∃ h : BWItem a, v.1 ⟨a, h⟩ = 1,
        ⟨inferInstance, hlin, fun a ⟨h, _⟩ => h, by rw [finsum_sel]; exact v.2⟩⟩
      invFun := fun S => ⟨fun i => if S.1 i.1 then 1 else 0, hinv S⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    refine Subtype.ext (funext fun i => ?_)
    simp only
    have : v.1 i = 0 ∨ v.1 i = 1 := by generalize v.1 i = c; fin_cases c <;> simp
    rcases this with h | h
    · have hn : ¬∃ h' : BWItem i.1, v.1 ⟨i.1, h'⟩ = 1 := by
        rintro ⟨hh, h'⟩
        rw [show (⟨i.1, hh⟩ : Items A) = i from Subtype.ext rfl, h] at h'
        exact absurd h' (by decide)
      rw [if_neg hn, h]
    · rw [if_pos ⟨i.2, h⟩, h]
  · intro S
    exact Subtype.ext (funext fun a => propext (hS S a))

end Facts

/-! ### The reductions -/

section Reductions

variable {n : ℕ} {spec : Fin n → RowSpec} {sel : Fin n → Bool}

theorem restrict_out {A : Type} [Language.binWeights.Structure A] [LinearOrder A]
    (q : Problem.Param) (hlin : IsLinOrd (BWLe (A := A)))
    (hsel : ∀ r r', sel r = true → sel r' = true → r = r') :
    ((problem q).restrict (wfSentence q)) ((interp n spec sel).MapRel A) =
      sCount ((interp n spec sel).MapRel A) q := by
  rw [CountingProblem.restrict_of_realize _ _ _
    ((realize_wfSentence q _).mpr (out_wf hlin hsel))]
  rfl

/-- A one-call reduction from #Knapsack built on `interp n spec sel`. -/
noncomputable def mkRed (q : Problem.Param) (n : ℕ) (spec : Fin n → RowSpec)
    (sel : Fin n → Bool) (post : PostTerm Language.binWeights)
    (h : ∀ (A : Type) [Language.binWeights.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      SharpKnapsack A =
        post.eval A (((problem q).restrict (wfSentence q)) ((interp n spec sel).MapRel A))) :
    SharpKnapsack ≤ᶜ[≤] (problem q).restrict (wfSentence q) where
  Tag := Tg n
  dim := 1
  toRelInterpretation := interp n spec sel
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨a₀, h₀⟩ := exists_bot (A := A)
    exact ⟨(low : Tg n), fun _ => a₀, (realize_domF (n := n) low _).mpr h₀⟩
  post := post
  correct := h

/-- The post-processing term of Kendall's tau: `count - 4 · 2^ℓ`. -/
noncomputable def postKT : PostTerm Language.binWeights :=
  .mul (.poly linT) (.sub .oracle (.mul (.poly (.num 4)) (.pow2 itemsT)))

/-- The post-processing term of the Hamming distance: `6 · 2^ℓ - count`. -/
noncomputable def postHam : PostTerm Language.binWeights :=
  .mul (.poly linT) (.sub (.mul (.poly (.num 6)) (.pow2 itemsT)) .oracle)

/-- The post-processing term of the position: `(8 · 2^ℓ - count) / 2`. -/
noncomputable def postPos : PostTerm Language.binWeights :=
  .mul (.poly linT) (.div (.sub (.mul (.poly (.num 8)) (.pow2 itemsT)) .oracle) (.poly (.num 2)))

/-- The post-processing term of top-`k` membership: `count / 2`. -/
noncomputable def postTop : PostTerm Language.binWeights :=
  .mul (.poly linT) (.div .oracle (.poly (.num 2)))

theorem redKT_correct (A : Type) [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    SharpKnapsack A = postKT.eval A (((problem .kendallTau).restrict (wfSentence .kendallTau))
      ((interp 3 ktSpec fun _ => false).MapRel A)) := by
  classical
  letI : Fintype (Items A) := Fintype.ofFinite _
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · obtain ⟨a₀, h₀⟩ := exists_bot (A := A)
    rw [restrict_out _ hlin (by simp), sCount_out a₀ h₀,
      kt_count (sum_lt_bigH hlin) (target_lt_bigH hlin), solCount_eq hlin]
    simp only [postKT, PostTerm.eval, PolyTerm.eval, eval_linT, if_pos hlin, eval_itemsT,
      Nat.card_eq_fintype_card, one_mul]
    omega
  · rw [sharpKnapsack_of_not_lin hlin]
    simp [postKT, PostTerm.eval, eval_linT, hlin]

theorem redHam_correct (A : Type) [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    SharpKnapsack A = postHam.eval A (((problem .hamming).restrict (wfSentence .hamming))
      ((interp 3 ktSpec fun _ => false).MapRel A)) := by
  classical
  letI : Fintype (Items A) := Fintype.ofFinite _
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · obtain ⟨a₀, h₀⟩ := exists_bot (A := A)
    have hc := ham_count (sum_lt_bigH hlin) (target_lt_bigH hlin)
      (fun _ : Fin 3 => false = true)
    rw [solCount_eq hlin] at hc
    rw [restrict_out _ hlin (by simp), sCount_out a₀ h₀]
    simp only [postHam, PostTerm.eval, PolyTerm.eval, eval_linT, if_pos hlin, eval_itemsT,
      Nat.card_eq_fintype_card, one_mul]
    omega
  · rw [sharpKnapsack_of_not_lin hlin]
    simp [postHam, PostTerm.eval, eval_linT, hlin]

instance (z : ℕ) : DecidablePred (locSel z) :=
  fun r => inferInstanceAs (Decidable ((r : ℕ) = z + 1))

theorem decide_locSel (z : ℕ) : (fun r : Fin (z + 3) => decide (locSel z r) = true) = locSel z := by
  funext r; simp

theorem locSel_unique (z : ℕ) (r r' : Fin (z + 3)) (h : decide (locSel z r) = true)
    (h' : decide (locSel z r') = true) : r = r' := by
  have h1 : (r : ℕ) = z + 1 := of_decide_eq_true h
  have h2 : (r' : ℕ) = z + 1 := of_decide_eq_true h'
  exact Fin.ext (h1.trans h2.symm)

theorem redPos_correct (A : Type) [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    SharpKnapsack A = postPos.eval A (((problem .position).restrict (wfSentence .position))
      ((interp (0 + 3) (locSpec 0) fun r => decide (locSel 0 r)).MapRel A)) := by
  classical
  letI : Fintype (Items A) := Fintype.ofFinite _
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · obtain ⟨a₀, h₀⟩ := exists_bot (A := A)
    have hc : aCount .position (fun a b : Fin (0 + 3) => a < b) (locSel 0)
        (valA (locSpec 0) (fun i : Items A => BWWeight i.1) (BWTarget A) (bigH A)) +
        2 * solCount (fun i : Items A => BWWeight i.1) (BWTarget A) =
          8 * 2 ^ Fintype.card (Items A) := pos_count
    rw [solCount_eq hlin] at hc
    rw [restrict_out _ hlin (locSel_unique 0), sCount_out a₀ h₀, decide_locSel]
    simp only [postPos, PostTerm.eval, PolyTerm.eval, eval_linT, if_pos hlin, eval_itemsT,
      Nat.card_eq_fintype_card, one_mul]
    omega
  · rw [sharpKnapsack_of_not_lin hlin]
    simp [postPos, PostTerm.eval, eval_linT, hlin]

theorem redTop_correct (k : ℕ+) (A : Type) [Language.binWeights.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] :
    SharpKnapsack A = postTop.eval A (((problem (.topK k)).restrict (wfSentence (.topK k)))
      ((interp ((k : ℕ) - 1 + 3) (locSpec ((k : ℕ) - 1))
        fun r => decide (locSel ((k : ℕ) - 1) r)).MapRel A)) := by
  classical
  letI : Fintype (Items A) := Fintype.ofFinite _
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · obtain ⟨a₀, h₀⟩ := exists_bot (A := A)
    rw [restrict_out _ hlin (locSel_unique _), sCount_out a₀ h₀, decide_locSel, topK_count,
      solCount_eq hlin]
    simp only [postTop, PostTerm.eval, PolyTerm.eval, eval_linT, if_pos hlin, one_mul]
    omega
  · rw [sharpKnapsack_of_not_lin hlin]
    simp [postTop, PostTerm.eval, eval_linT, hlin]

/-- **The one-call reduction from #Knapsack**, for each effect function. -/
noncomputable def red : ∀ q : Problem.Param,
    SharpKnapsack ≤ᶜ[≤] (problem q).restrict (wfSentence q)
  | .kendallTau => mkRed .kendallTau 3 ktSpec (fun _ => false) postKT redKT_correct
  | .hamming => mkRed .hamming 3 ktSpec (fun _ => false) postHam redHam_correct
  | .position => mkRed .position (0 + 3) (locSpec 0) (fun r => decide (locSel 0 r)) postPos
      redPos_correct
  | .topK k => mkRed (.topK k) ((k : ℕ) - 1 + 3) (locSpec ((k : ℕ) - 1))
      (fun r => decide (locSel ((k : ℕ) - 1) r)) postTop (redTop_correct k)

end Reductions

end Cor11
