import Spec
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Problems.Knapsack.Chain

/-!
# Membership in NP

`Proof.wellFormed_problem_sigma`: the well-formed yes-instances of the membership problem are
`Σ₁`-definable. The certificate is the paper's: a proper subset `V` of `[n]` whose constraint
is violated (here the unary relation `w`), together with the running sums (`ps`) and carries
(`cy`) of the ripple-carry addition, along the order of the slots, of the numerators of the
constraints cut by `V`. The kernel checks well-formedness, that `V ⊊ [n]`, the addition (with
the library's `DescriptiveComplexity.IsChain`), and that the total is below the denominator
(with the first-order comparison of `DescriptiveComplexity.binNum_lt_iff`).
-/

namespace Proof
open FirstOrder Language Structure DescriptiveComplexity Spec

fo_block memBlock over Spec.L dc into memLang with mb where
  w : 1
  ps : 2
  cy : 2

section Builders
variable {α : Type}
def slotF (x : α) : memLang.Formula α := Relations.formula₁ mbSlotSym (Term.var x)
def posF (x : α) : memLang.Formula α := Relations.formula₁ mbPosSym (Term.var x)
def inNF (x : α) : memLang.Formula α := Relations.formula₁ mbInNSym (Term.var x)
def denF (x : α) : memLang.Formula α := Relations.formula₁ mbDenSym (Term.var x)
def wF (x : α) : memLang.Formula α := Relations.formula₁ mbWSym (Term.var x)
def leF (x y : α) : memLang.Formula α := Relations.formula₂ mbLeSym (Term.var x) (Term.var y)
def inXF (x y : α) : memLang.Formula α := Relations.formula₂ mbInXSym (Term.var x) (Term.var y)
def inYF (x y : α) : memLang.Formula α := Relations.formula₂ mbInYSym (Term.var x) (Term.var y)
def numF (x y : α) : memLang.Formula α := Relations.formula₂ mbNumSym (Term.var x) (Term.var y)
def psF (x y : α) : memLang.Formula α := Relations.formula₂ mbPsSym (Term.var x) (Term.var y)
def cyF (x y : α) : memLang.Formula α := Relations.formula₂ mbCySym (Term.var x) (Term.var y)
def eqF (x y : α) : memLang.Formula α := Term.equal (Term.var x) (Term.var y)

noncomputable def cutF (i : α) : memLang.Formula α :=
  fo%[i] (∀ v, inXF⟨i, v⟩ → wF⟨v⟩) ∧ ∃ v, inYF⟨i, v⟩ ∧ ¬ wF⟨v⟩
noncomputable def selF (i : α) : memLang.Formula α := slotF i ⊓ cutF i
noncomputable def addF (i p : α) : memLang.Formula α := selF i ⊓ numF i p
def xor3F (x y z : memLang.Formula α) : memLang.Formula α := x.iff (y.iff z)
def maj3F (x y z : memLang.Formula α) : memLang.Formula α := (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))
noncomputable def minItemF (i : α) : memLang.Formula α :=
  fo%[i] slotF⟨i⟩ ∧ ∀ y, slotF⟨y⟩ → leF⟨i, y⟩
noncomputable def maxItemF (i : α) : memLang.Formula α :=
  fo%[i] slotF⟨i⟩ ∧ ∀ y, slotF⟨y⟩ → leF⟨y, i⟩
noncomputable def succItemF (i j : α) : memLang.Formula α :=
  fo%[i, j] slotF⟨i⟩ ∧ slotF⟨j⟩ ∧ leF⟨i, j⟩ ∧ ¬ eqF⟨i, j⟩ ∧
    ∀ y, slotF⟨y⟩ → leF⟨i, y⟩ → leF⟨y, j⟩ → eqF⟨y, i⟩ ∨ eqF⟨y, j⟩
noncomputable def minPosF (p : α) : memLang.Formula α :=
  fo%[p] posF⟨p⟩ ∧ ∀ q, posF⟨q⟩ → leF⟨p, q⟩
noncomputable def maxPosF (p : α) : memLang.Formula α :=
  fo%[p] posF⟨p⟩ ∧ ∀ q, posF⟨q⟩ → leF⟨q, p⟩
noncomputable def succPosF (p q : α) : memLang.Formula α :=
  fo%[p, q] posF⟨p⟩ ∧ posF⟨q⟩ ∧ leF⟨p, q⟩ ∧ ¬ eqF⟨p, q⟩ ∧
    ∀ r, posF⟨r⟩ → leF⟨p, r⟩ → leF⟨r, q⟩ → eqF⟨r, p⟩ ∨ eqF⟨r, q⟩
end Builders

noncomputable def wfClause : memLang.Sentence := LHom.sumInl.onSentence wfSentence
noncomputable def wSubClause : memLang.Sentence := fo% ∀ x, wF⟨x⟩ → inNF⟨x⟩
noncomputable def wMissClause : memLang.Sentence := fo% ∃ x, inNF⟨x⟩ ∧ ¬ wF⟨x⟩
noncomputable def baseClause : memLang.Sentence :=
  fo% ∀ i p, minItemF⟨i⟩ → posF⟨p⟩ → (psF⟨i, p⟩ ↔ addF⟨i, p⟩)
noncomputable def sumClause : memLang.Sentence :=
  fo% ∀ i j p, succItemF⟨i, j⟩ → posF⟨p⟩ →
    (psF⟨j, p⟩ ↔ xor3F⦃psF⟨i, p⟩, addF⟨j, p⟩, cyF⟨j, p⟩⦄)
noncomputable def carryClause : memLang.Sentence :=
  fo% ∀ i j p q, succItemF⟨i, j⟩ → succPosF⟨p, q⟩ →
    (cyF⟨j, q⟩ ↔ maj3F⦃psF⟨i, p⟩, addF⟨j, p⟩, cyF⟨j, p⟩⦄)
noncomputable def bottomClause : memLang.Sentence :=
  fo% ∀ i j p, succItemF⟨i, j⟩ → minPosF⟨p⟩ → ¬ cyF⟨j, p⟩
noncomputable def topClause : memLang.Sentence :=
  fo% ∀ i j p, succItemF⟨i, j⟩ → maxPosF⟨p⟩ → ¬ maj3F⦃psF⟨i, p⟩, addF⟨j, p⟩, cyF⟨j, p⟩⦄
noncomputable def finalClause : memLang.Sentence :=
  fo% ∀ i, maxItemF⟨i⟩ → ∃ p, posF⟨p⟩ ∧ ¬ psF⟨i, p⟩ ∧ denF⟨p⟩ ∧
    ∀ q, posF⟨q⟩ → leF⟨p, q⟩ → ¬ eqF⟨q, p⟩ → (psF⟨i, q⟩ ↔ denF⟨q⟩)

noncomputable def memKernel : memLang.Sentence :=
  wfClause ⊓ (wSubClause ⊓ (wMissClause ⊓ ((baseClause ⊓ (sumClause ⊓ (carryClause ⊓
    (bottomClause ⊓ topClause)))) ⊓ finalClause)))

section Realize
variable {A : Type} [Spec.L.Structure A] (ρ : memBlock.Assignment A)

def Wv (a : A) : Prop := ρ .w ![a]
def PSv (i p : A) : Prop := ρ .ps ![i, p]
def CYv (i p : A) : Prop := ρ .cy ![i, p]
def Selv (i : A) : Prop := DCSlot i ∧ Cut (Wv ρ) i

theorem realize_memKernel :
    (@Sentence.Realize memLang A
        (@sumStructure _ _ A _ (memBlock.structure ρ)) memKernel) ↔
      WF A ∧ (∀ x, Wv ρ x → DCInN x) ∧ (∃ x, DCInN x ∧ ¬ Wv ρ x) ∧
        IsChain DCLe DCSlot DCLe DCPos (Selv ρ) DCNum (PSv ρ) (CYv ρ) ∧
        (∀ i, MaxPos DCLe DCSlot i → ∃ p, DCPos p ∧ ¬ PSv ρ i p ∧ DCDen p ∧
          ∀ q, DCPos q → DCLe p q → q ≠ p → (PSv ρ i q ↔ DCDen q)) := by
  let := memBlock.structure ρ
  have hwf : (A ⊨ wfClause) ↔ WF A := by
    rw [wfClause, LHom.realize_onSentence, realize_wfSentence]
  rw [memKernel, Sentence.Realize, Formula.realize_inf, ← Sentence.Realize, hwf]
  simp only [wSubClause, wMissClause, baseClause, sumClause, carryClause, bottomClause,
    topClause, finalClause, slotF, posF, inNF, denF, wF, leF, inXF, inYF, numF, psF, cyF, eqF,
    cutF, selF, addF, xor3F, maj3F, minItemF, maxItemF, succItemF, minPosF, maxPosF, succPosF,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_not, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, Language.relMap_sumInl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi]
  exact Iff.rfl
end Realize


section Semantics
variable {A : Type} [Spec.L.Structure A]

theorem isLinOrd_of_WF (h : WF A) : IsLinOrd (DCLe (A := A)) :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

omit [Spec.L.Structure A] in
theorem exists_maxPos' [Finite A] {Le : A → A → Prop} (hlin : IsLinOrd Le) {P : A → Prop}
    (hne : ∃ a, P a) : ∃ a, MaxPos Le P a := by
  let := hlin.toLinearOrder
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image {a | P a} id (Set.toFinite _) hne
  exact ⟨a, ha, fun b hb => hmax b hb⟩

omit [Spec.L.Structure A] in
theorem partSum_max' {Le : A → A → Prop} {Item S : A → Prop} {w : A → ℕ}
    (hS : ∀ i, S i → Item i) {i : A} (hi : MaxPos Le Item i) :
    PartSum Le S w i = ∑ᶠ j ∈ {j : A | S j}, w j := by
  have hset : {j : A | S j ∧ Le j i} = {j : A | S j} := by
    ext j
    exact ⟨fun h => h.1, fun h => ⟨h, hi.2 j (hS j h)⟩⟩
  rw [PartSum, hset]

example (s : Set A) (f : A → ℕ) (hs : s.Finite) (a : A) (ha : a ∈ s) : f a ≤ ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hs.mem_toFinset.mpr ha)
end Semantics

section Mem

theorem binNum_pos_of_mem {A : Type} [Finite A] {Le : A → A → Prop} {Posn b : A → Prop} {x : A}
    (hx : Posn x) (hb : b x) : 0 < binNum Le Posn b := by
  have h : 2 ^ bitRank Le Posn x ≤ binNum Le Posn b := by
    unfold binNum
    have hs : ({p | Posn p ∧ b p} : Set A).Finite := Set.toFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hs]
    exact Finset.single_le_sum (f := fun p => 2 ^ bitRank Le Posn p)
      (fun _ _ => Nat.zero_le _) (hs.mem_toFinset.mpr ⟨hx, hb⟩)
  exact lt_of_lt_of_le (Nat.two_pow_pos _) h

theorem wellFormed_problem_sigma : SigmaSODefinable 1 (wellFormed ⊓ problem) := by
  refine ⟨[memBlock], rfl, memKernel, ?_⟩
  intro A _ _ _
  rw [DecisionProblem.min_holds]
  change (A ⊨ wfSentence ∧ NotInDelta A) ↔ ∃ ρ : memBlock.Assignment A,
    @Sentence.Realize memLang A (@sumStructure _ _ A _ (memBlock.structure ρ)) memKernel
  constructor
  · rintro ⟨hwfS, W, hW, ⟨v, hv, hnv⟩, hsum⟩
    have hWF := realize_wfSentence.mp hwfS
    have hlin := isLinOrd_of_WF hWF
    have hS : ∀ i, (DCSlot i ∧ Cut W i) → DCSlot i := fun i h => h.1
    have hbound : (∑ᶠ j ∈ {j : A | DCSlot j ∧ Cut W j}, binNum DCLe DCPos (DCNum j)) <
        2 ^ ({p : A | DCPos p} : Set A).ncard :=
      lt_trans hsum (binNum_lt_two_pow hlin _ DCPos rfl DCDen)
    obtain ⟨PS, Cy, hchain⟩ := exists_chain (wt := DCNum) hlin hlin hS hbound
    have hfin : ∀ i, MaxPos DCLe DCSlot i → ∃ p, DCPos p ∧ ¬ PS i p ∧ DCDen p ∧
        ∀ q, DCPos q → DCLe p q → q ≠ p → (PS i q ↔ DCDen q) := by
      intro i hi
      have h1 := chain_sound hlin hlin hS hchain i hi.1
      rw [partSum_max' hS hi] at h1
      have hlt : binNum (DCLe (A := A)) DCPos (PS i) < binNum (DCLe (A := A)) DCPos DCDen := by
        rw [h1]; exact hsum
      exact (binNum_lt_iff hlin _ DCPos rfl (PS i) DCDen).mp hlt
    refine ⟨fun idx => match idx with
      | .w => fun x : Fin 1 → A => W (x 0)
      | .ps => fun x : Fin 2 → A => PS (x 0) (x 1)
      | .cy => fun x : Fin 2 → A => Cy (x 0) (x 1), ?_⟩
    exact (realize_memKernel _).mpr ⟨hWF, hW, ⟨v, hv, hnv⟩, hchain, hfin⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hWF, hW, hmiss, hchain, hfinal⟩ := (realize_memKernel ρ).mp hρ
    refine ⟨realize_wfSentence.mpr hWF, Wv ρ, hW, hmiss, ?_⟩
    have hlin := isLinOrd_of_WF hWF
    have hS : ∀ i, Selv ρ i → DCSlot i := fun i h => h.1
    by_cases hslots : ∃ i : A, DCSlot i
    · obtain ⟨i, hi⟩ := exists_maxPos' hlin hslots
      have h1 := chain_sound hlin hlin hS hchain i hi.1
      rw [partSum_max' hS hi] at h1
      have h2 := (binNum_lt_iff hlin _ DCPos rfl (PSv ρ i) DCDen).mpr (hfinal i hi)
      rw [h1] at h2
      exact h2
    · have hempty : {s : A | DCSlot s ∧ Cut (Wv ρ) s} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hslots ⟨s, h.1⟩
      rw [cutSum, hempty, finsum_mem_empty]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hdenPos, -, -, -, ⟨x, hx⟩⟩ := hWF
      exact binNum_pos_of_mem (hdenPos x hx) hx

end Mem
end Proof
