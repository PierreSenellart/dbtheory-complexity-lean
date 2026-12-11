import Proof.WF

/-!
# The one-call reduction from #Knapsack, and Theorem 9
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

/-- The input order `le` is linear, as a formula. -/
noncomputable def linF : SL.Formula (Fin 1) :=
  fo% ((∀ x, bleS(x, x)) ∧ ∀ x y z, bleS(x, y) → bleS(y, z) → bleS(x, z)) ∧
    (∀ x y, bleS(x, y) → bleS(y, x) → x ≐ y) ∧ ∀ x y, bleS(x, y) ∨ bleS(y, x)

section Realize

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

theorem realize_linF (v : Fin 1 → A) : linF.Realize v ↔ IsLinOrd (BWLe (A := A)) := by
  rw [linF, IsLinOrd]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, and_assoc]
  refine and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩ (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨fun h a b c => h ![a, b, c], fun h i => h (i 0) (i 1) (i 2)⟩
  · exact ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩
  · exact ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩

end Realize

/-- `1` if the input order is linear, `0` otherwise. -/
noncomputable def indTerm : PolyTerm Language.binWeights :=
  .count (linF ⊓ botF (L := Language.binWeights) (0 : Fin 1))

open Classical in
theorem eval_indTerm {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    indTerm.eval A = if IsLinOrd (BWLe (A := A)) then 1 else 0 := by
  rw [indTerm, PolyTerm.eval_count_one]
  have : ∀ a : A, (linF ⊓ botF (L := Language.binWeights) (0 : Fin 1)).Realize (fun _ => a) ↔
      IsLinOrd (BWLe (A := A)) ∧ IsBot a := fun a => by
    rw [Formula.realize_inf, realize_linF, realize_botF]
  simp only [this]
  obtain ⟨a₀, h₀⟩ : ∃ a₀ : A, IsBot a₀ := by
    obtain ⟨a⟩ := ‹Nonempty A›
    have := Finite.exists_min (id : A → A)
    obtain ⟨m, hm⟩ := this
    exact ⟨m, fun b => hm b⟩
  split_ifs with hlin
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨a₀, hlin, h₀⟩, fun b => Subtype.ext ?_⟩
    exact isBot_eq b.2.2 h₀
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun b => hlin b.2.1⟩

/-- The post-processing: `[linear] * ((oracle - 1) % 2 ^ (2 |A|))`. -/
noncomputable def post : PostTerm Language.binWeights :=
  .mul (.poly indTerm) (.mod (.sub .oracle (.poly (.num 1))) (.pow2 (.add .univ .univ)))

theorem sharpKnapsack_eq {A : Type} [Language.binWeights.Structure A] [Finite A]
    (hlin : IsLinOrd (BWLe (A := A))) :
    SharpKnapsack A = Nat.card {S : S1 A // wt S.1 = BWTarget A} := by
  change Nat.card {S : A → Prop // KnapsackSol A S} = _
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun S => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun S : A → Prop => ∀ a, S a → BWItem a)
      (fun S => wt S = BWTarget A)).symm)
  unfold KnapsackSol
  exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨‹_›, hlin, h1, h2⟩⟩

open Classical in
theorem correct (A : Type) [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    SharpKnapsack A = post.eval A ((Spec.problem.restrict Spec.wfSentence) (interp.MapRel A)) := by
  change _ = indTerm.eval A * ((_ - 1) % 2 ^ (PolyTerm.univ.eval A + PolyTerm.univ.eval A))
  rw [eval_indTerm, PolyTerm.eval_univ]
  split_ifs with hlin
  · obtain ⟨a₀, h₀⟩ : ∃ a₀ : A, IsBot a₀ := by
      obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
      exact ⟨m, fun b => hm b⟩
    rw [CountingProblem.restrict_of_realize _ _ _ ((Spec.realize_wfSentence _).mpr
      (wf_out hlin h₀)), problem_eq_card h₀, card_cond, sharpKnapsack_eq hlin, one_mul]
    set e := Nat.card {S : S1 A // wt S.1 = BWTarget A}
    set N := Nat.card A
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨a₀⟩, inferInstance⟩)
    have he : e < 2 ^ (N + N) := by
      have h1 : e ≤ Nat.card (A → Prop) :=
        (Nat.card_le_card_of_injective (fun S => S.1.1) fun S T h =>
          Subtype.ext (Subtype.ext h))
      have hP : Nat.card Prop = 2 := by simp
      rw [Nat.card_fun, hP] at h1
      calc e ≤ 2 ^ N := h1
        _ < 2 ^ (N + N) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    change e = (_ + (e + 1) - 1) % 2 ^ (N + N)
    rw [show ∀ x : ℕ, x + (e + 1) - 1 = x + e from fun x => by omega, ← pow_add,
      Nat.mul_add_mod_of_lt he]
  · rw [zero_mul]
    change Nat.card {S : A → Prop // KnapsackSol A S} = 0
    rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun S => hlin S.2.2.1⟩

end ThmNine

open ThmNine in
/-- **#Knapsack reduces with one call to the counting problem of Theorem 9.** -/
noncomputable def sharpKnapsack_oneCall_prec :
    SharpKnapsack ≤ᶜ[≤] Spec.problem.restrict Spec.wfSentence where
  Tag := Tg
  dim := 1
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.pad1, fun _ => Classical.arbitrary A,
      (realize_domF (A := A) Tg.pad1 (fun _ => Classical.arbitrary A)).mpr trivial⟩
  post := post
  correct := fun A _ _ _ _ => correct A
