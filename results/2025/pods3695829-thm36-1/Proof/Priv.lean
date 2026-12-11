module

public import DescriptiveComplexity.Numbers.BinRel
public import DescriptiveComplexity.Problems.Knapsack.Chain
import all DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.Problems.Knapsack.Chain

/-!
# Re-exported private lemmas of the library

Some arithmetic lemmas of the library are private; this module re-exports them.
-/

@[expose] public section

namespace Proof

open DescriptiveComplexity

theorem exists_binNum' {A : Type} [Finite A] {Le : A → A → Prop} (hlin : IsLinOrd Le) :
    ∀ (n : ℕ) (Posn : A → Prop), ({p : A | Posn p} : Set A).ncard = n →
      ∀ k < 2 ^ n, ∃ b : A → Prop, binNum Le Posn b = k :=
  exists_binNum hlin

theorem exists_maxPos' {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}
    (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) : ∃ p, MaxPos Le Posn p :=
  exists_maxPos hlin hne

theorem exists_minPos' {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}
    (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) : ∃ p, MinPos Le Posn p :=
  exists_minPos hlin hne

theorem partSum_max' {A : Type} {ILe : A → A → Prop} {IItem : A → Prop} {S : A → Prop}
    {w : A → ℕ} (hS : ∀ i, S i → IItem i) {i : A} (hi : MaxPos ILe IItem i) :
    PartSum ILe S w i = ∑ᶠ j ∈ {j : A | S j}, w j :=
  partSum_max hS hi

theorem bitRank_lt' {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}
    (hlin : IsLinOrd Le) {p q : A} (hp : Posn p) (hle : Le p q) (hne : p ≠ q) :
    bitRank Le Posn p < bitRank Le Posn q :=
  bitRank_lt hlin hp hle hne

end Proof
