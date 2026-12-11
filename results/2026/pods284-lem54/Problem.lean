import Mathlib

/-!
# Shapley value of a fact for the aggregate queries `Avg ∘ τ_ReLU ∘ Q_xyy` and
`Qnt_q ∘ τ_{>0} ∘ Q_xyy` (Standke & Kimelfeld, Lemma 5.4)

The CQ is `Q_xyy(x) ← R(x, y), S(y)` over the schema `{R/2, S/1}`.
Constants are rational numbers. The Shapley value is a rational number; `count` returns the
natural number `Nat.pair (Encodable.encode v.num) v.den` that encodes it (see the notes).
-/

namespace Problem

/-- The fixed aggregate query `A`: either `Avg ∘ τ_ReLU ∘ Q_xyy`, or `Qnt_q ∘ τ_{>0} ∘ Q_xyy`
for a rational `q` with `0 < q < 1`. -/
inductive Param : Type
  | avg : Param
  | qnt (q : Set.Ioo (0 : ℚ) 1) : Param

/-- A fact over the schema `{R/2, S/1}`; constants are rational numbers. -/
inductive Fact : Type
  | R (a b : ℚ) : Fact
  | S (b : ℚ) : Fact
  deriving DecidableEq

/-- The measured input: a database `D = Dⁿ ∪ Dˣ`, given by its endogenous facts `endo`
and its exogenous facts `exo`, together with the fact `fact` whose Shapley value is asked for.
The paper requires `Dⁿ ∩ Dˣ = ∅` and `fact ∈ Dⁿ`. -/
structure Instance : Type where
  endo : Finset Fact
  exo : Finset Fact
  fact : Fact

/-- Length of the binary representation of a rational number:
sign bit, plus bits of the absolute value of the numerator, plus bits of the denominator. -/
def ratSize (r : ℚ) : ℕ := 1 + Nat.size r.num.natAbs + Nat.size r.den

/-- Size of a fact: one unit for the relation symbol plus the sizes of its constants. -/
def factSize : Fact → ℕ
  | .R a b => 1 + ratSize a + ratSize b
  | .S b => 1 + ratSize b

/-- Size of an instance: total size of all facts of the database plus the size of the
distinguished fact. -/
def size (I : Instance) : ℕ :=
  (I.endo.sum factSize) + (I.exo.sum factSize) + factSize I.fact

/-- The answers of `Q_xyy(x) ← R(x, y), S(y)` on a database `D`, as a set:
`{a | ∃ b, R(a, b) ∈ D ∧ S(b) ∈ D}`. -/
def answers (D : Finset Fact) : Finset ℚ :=
  D.biUnion fun g =>
    match g with
    | .R a b => if Fact.S b ∈ D then {a} else ∅
    | .S _ => ∅

/-- `τ_ReLU(a) = a` if `a > 0`, and `0` otherwise. -/
def tauReLU (a : ℚ) : ℚ := if 0 < a then a else 0

/-- `τ_{>0}(a) = 1` if `a > 0`, and `0` otherwise. -/
def tauPos (a : ℚ) : ℚ := if 0 < a then 1 else 0

/-- Average of a finite bag of numbers, with `Avg(∅) = 0`. -/
def avg (B : Multiset ℚ) : ℚ :=
  if B.card = 0 then 0 else B.sum / (B.card : ℚ)

/-- `q`-quantile of a finite bag: `Qnt_q(B) = ½ (x_{⌈q|B|⌉} + x_{⌊q|B|+1⌋})`, where `x_i` is
the `i`-th element (1-indexed) of `B` sorted in ascending order; `Qnt_q(∅) = 0`. -/
def qnt (q : ℚ) (B : Multiset ℚ) : ℚ :=
  if B.card = 0 then 0 else
    let l := B.sort (· ≤ ·)
    let x : ℕ → ℚ := fun i => l.getD (i - 1) 0
    let n : ℚ := B.card
    (x (Int.ceil (q * n)).toNat + x (Int.floor (q * n + 1)).toNat) / 2

/-- The aggregate query `A(D) = α({{τ(t) | t ∈ Q_xyy(D)}})`. -/
def aggQuery : Param → Finset Fact → ℚ
  | .avg, D => avg ((answers D).val.map tauReLU)
  | .qnt q, D => qnt q.1 ((answers D).val.map tauPos)

/-- Utility of a coalition `C ⊆ Dⁿ`: `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`. -/
def utility (p : Param) (exo C : Finset Fact) : ℚ :=
  aggQuery p (C ∪ exo) - aggQuery p exo

/-- `Shapley(f, A)[D] = Σ_{C ⊆ Dⁿ \ {f}} |C|! (|Dⁿ| − |C| − 1)! / |Dⁿ|! · (ν(C ∪ {f}) − ν(C))`. -/
def shapley (p : Param) (endo exo : Finset Fact) (f : Fact) : ℚ :=
  ∑ C ∈ (endo.erase f).powerset,
    ((C.card.factorial * (endo.card - C.card - 1).factorial : ℕ) : ℚ)
        / (endo.card.factorial : ℚ)
      * (utility p exo (insert f C) - utility p exo C)

/-- Encoding of a rational number `v = num/den` (lowest terms, `den > 0`) as a natural number:
the Cantor-style pairing `Nat.pair` of the zigzag code of `num` and of `den`. -/
def encodeRat (v : ℚ) : ℕ := Nat.pair (Encodable.encode v.num) v.den

/-- The number asked for: the encoding of `Shapley(f, A)[D]`, or `0` when the input violates
the paper's requirements (`Dⁿ` and `Dˣ` disjoint, `f ∈ Dⁿ`). -/
def count (p : Param) (I : Instance) : ℕ :=
  if I.fact ∈ I.endo ∧ Disjoint I.endo I.exo then
    encodeRat (shapley p I.endo I.exo I.fact)
  else 0

end Problem
