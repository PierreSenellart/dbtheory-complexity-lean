import Spec
import DescriptiveComplexity.OccurrenceFormulas
import DescriptiveComplexity.Problems.Sat.Hardness

/-!
# The first-order interpretation of a CNF formula as an instance

From a linearly ordered CNF structure `A` with `N` elements (all elements are variables,
and the clauses are the elements marked `isClause`), the interpretation builds, on the
universe `RT × A²`, the encoded instance `(I, k, th)` of `Spec`:

* the word `I` lists, for every element `c` (in increasing order), the letters at the tuples
  `(P, c, x)` for all `x` and then `(Q, c, x)` for all `x`: the letter at `(P, c, x)` says
  that `x` occurs positively in `c` (or that `c` is not a clause), the letter at `(Q, c, x)`
  that it occurs negatively (or that `c` is not a clause); then comes the trailer, at the
  tuples `(T, x, min)`: `false` for `x = min` and `true` otherwise;
* `k = 2 ^ N + 1`: its bits are at the ranks `0` and `N`, i.e. at `(P, min, min)` and
  `(Q, min, min)`;
* `th = 0 / 1`.

The order is lexicographic on the key `(group, a, sub, b)` of a tuple, with group `0` for
`P` and `Q` and `1` for `T`, and `sub` = `0` for `P` and `T` and `1` for `Q`.

## Departure from the paper's reduction

The fixed part (schema, ultrametric, tree) is the paper's. The paper's reduction then asks for
`k = n + 2` elements and a threshold `3^{-n} + ∑_{i ≤ n} 3^{-i}`. Here `k` is written in
binary (`Problem.size` counts it so), and a first-order reduction with an order can only set
bits of `k` at first-order definable ranks. Writing `n + 2` for `n` growing with the input
needs its low-order bits, i.e. arithmetic modulo powers of two of a count (already parity),
which is not first-order definable even with an order. This is an informal argument, not
proved in Lean. So the reduction instead takes `k = 2 ^ N + 1`, whose two bits sit at the
definable ranks `0` and `N`, and the threshold `0`. Since `|⟦φ⟧| = 2 ^ N + #models(φ)`, a
`k`-subset exists iff `φ` is satisfiable, and the threshold is then always met.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity SatOcc

/-- The tags. -/
inductive RT | P | Q | T
  deriving DecidableEq

instance : Fintype RT := ⟨⟨{.P, .Q, .T}, by simp⟩, fun x => by cases x <;> simp⟩
instance : Nonempty RT := ⟨.P⟩

/-- `x` is the minimum, as a formula. -/
noncomputable def minF {α : Type} (x : α) : satOrd.Formula α :=
  (leF (Sum.inl x) (Sum.inr ())).iAlls Unit

@[simp]
theorem realize_minF {A : Type} [Language.sat.Structure A] [LinearOrder A] {α : Type}
    {v : α → A} {x : α} : (minF x).Realize v ↔ ∀ z : A, v x ≤ z := by
  simp only [minF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h z => h (fun _ => z), fun h i => h _⟩

/-- The defining formula of the order. -/
noncomputable def leFml : RT → RT → satOrd.Formula (Fin 2 × Fin 2)
  | .P, .Q => leF (0, 0) (1, 0)
  | .Q, .P => ltF (0, 0) (1, 0)
  | .P, .T => ⊤
  | .Q, .T => ⊤
  | .T, .P => ⊥
  | .T, .Q => ⊥
  | _, _ => ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ leF (0, 1) (1, 1))

/-- The defining formula of `pos`. -/
noncomputable def posFml : RT → satOrd.Formula (Fin 1 × Fin 2)
  | .T => minF (0, 1)
  | _ => ⊤

/-- The defining formula of `bit`. -/
noncomputable def bitFml : RT → satOrd.Formula (Fin 1 × Fin 2)
  | .P => posF (0, 0) (0, 1) ⊔ ∼(clF (0, 0))
  | .Q => negF (0, 0) (0, 1) ⊔ ∼(clF (0, 0))
  | .T => ∼(minF (0, 0))

/-- The defining formula of `kBit`. -/
noncomputable def kBitFml : RT → satOrd.Formula (Fin 1 × Fin 2)
  | .T => ⊥
  | _ => minF (0, 0) ⊓ minF (0, 1)

/-- The defining formula of `denBit`. -/
noncomputable def denBitFml : RT → satOrd.Formula (Fin 1 × Fin 2)
  | .P => minF (0, 0) ⊓ minF (0, 1)
  | _ => ⊥

/-- The interpretation. -/
noncomputable def redInterp : FOInterpretation satOrd Spec.Lang RT 2 where
  relFormula {n} R :=
    match n, R with
    | _, Spec.Rel.le => fun t => leFml (t 0) (t 1)
    | _, Spec.Rel.pos => fun t => posFml (t 0)
    | _, Spec.Rel.bit => fun t => bitFml (t 0)
    | _, Spec.Rel.kBit => fun t => kBitFml (t 0)
    | _, Spec.Rel.numBit => fun _ => ⊥
    | _, Spec.Rel.neg => fun _ => ⊥
    | _, Spec.Rel.denBit => fun t => denBitFml (t 0)

section Char

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The group of a tag. -/
def grp : RT → Fin 2
  | .T => 1
  | _ => 0

/-- The sub-position of a tag. -/
def sub : RT → Fin 2
  | .Q => 1
  | _ => 0

/-- The key of a tuple. -/
def key (e : RT × (Fin 2 → A)) : Fin 2 × A × Fin 2 × A := (grp e.1, e.2 0, sub e.1, e.2 1)

/-- The order of the output, through the keys. -/
def keyLe (k k' : Fin 2 × A × Fin 2 × A) : Prop :=
  lexRel (· ≤ ·) (lexRel (· ≤ ·) (lexRel (· ≤ ·) (· ≤ ·))) k k'

theorem le_iff (t₁ t₂ : RT) (w₁ w₂ : Fin 2 → A) :
    RelMap (M := redInterp.Map A) Spec.sLe ![(t₁, w₁), (t₂, w₂)] ↔
      keyLe (key (t₁, w₁)) (key (t₂, w₂)) := by
  rw [FOInterpretation.relMap_map]
  cases t₁ <;> cases t₂ <;>
    simp [redInterp, leFml, keyLe, key, lexRel, grp, sub, lt_iff_le_and_ne] <;>
    first | tauto | (by_cases h : w₁ 0 = w₂ 0 <;> simp_all)

theorem pos_iff (t : RT) (w : Fin 2 → A) :
    RelMap (M := redInterp.Map A) Spec.sPos ![(t, w)] ↔ (t = .T → ∀ z, w 1 ≤ z) := by
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [redInterp, posFml]

theorem bit_iff (t : RT) (w : Fin 2 → A) :
    RelMap (M := redInterp.Map A) Spec.sBit ![(t, w)] ↔
      match t with
      | .P => PosIn (w 0) (w 1) ∨ ¬ IsCl (w 0)
      | .Q => NegIn (w 0) (w 1) ∨ ¬ IsCl (w 0)
      | .T => ¬ ∀ z, w 0 ≤ z := by
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [redInterp, bitFml]

theorem kBit_iff (t : RT) (w : Fin 2 → A) :
    RelMap (M := redInterp.Map A) Spec.sKBit ![(t, w)] ↔
      t ≠ .T ∧ (∀ z, w 0 ≤ z) ∧ ∀ z, w 1 ≤ z := by
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [redInterp, kBitFml]

theorem denBit_iff (t : RT) (w : Fin 2 → A) :
    RelMap (M := redInterp.Map A) Spec.sDenBit ![(t, w)] ↔
      t = .P ∧ (∀ z, w 0 ≤ z) ∧ ∀ z, w 1 ≤ z := by
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [redInterp, denBitFml]

theorem numBit_iff (e : redInterp.Map A) :
    ¬ RelMap (M := redInterp.Map A) Spec.sNumBit ![e] := by
  rw [FOInterpretation.relMap_map]
  simp [redInterp]

theorem neg_iff (e : redInterp.Map A) :
    ¬ RelMap (M := redInterp.Map A) Spec.sNeg ![e] := by
  rw [FOInterpretation.relMap_map]
  simp [redInterp]

end Char

end Proof
