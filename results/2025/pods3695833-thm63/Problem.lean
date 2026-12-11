import Mathlib

/-!
# DiversityImplicit[δ_sum-min] (decision variant), data complexity

Arenas, Merkl, Pichler, Riveros, "Towards Tractability of the Diversity of Query Answers:
Ultrametrics to the Rescue", Section 6 (implicit schemas, implicit ultrametric trees,
the sum-min diversity function) and Section 2 (diversity problems and their decision variants).

The fixed part (`Param`) is an implicit schema `(ℐ, ⟦·⟧)` together with an ultrametric `u`
over a common universe `𝒰`, which admit an implicit ultrametric tree.
The measured part (`Instance`) is an implicit representation `I`, a number `k`, and a
threshold `th`.

Elements of the universe, implicit representations, and IDs of balls are all represented
as binary words (`List Bool`).
-/

namespace Problem

open Turing

/-! ## Ultrametrics, balls and ultrametric trees (Sections 2 and 4) -/

/-- `u` is an ultrametric over the universe `U` (Sections 2 and 4): a metric with values in
`ℚ≥0` (`u a b = 0 ↔ a = b`, symmetry, triangle inequality) that also satisfies the strong
triangle inequality `u(a, c) ≤ max {u(a, b), u(b, c)}`. -/
def IsUltrametricOn (U : Set (List Bool)) (u : List Bool → List Bool → ℚ≥0) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, u a b = 0 ↔ a = b) ∧
  (∀ a ∈ U, ∀ b ∈ U, u a b = u b a) ∧
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, u a c ≤ u a b + u b c) ∧
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, u a c ≤ max (u a b) (u b c))

/-- The closed ball `B_S(a, r) = {b ∈ S | u(a, b) ≤ r}` (Section 4). -/
def ball (u : List Bool → List Bool → ℚ≥0) (S : Finset (List Bool)) (a : List Bool)
    (r : ℚ≥0) : Finset (List Bool) :=
  S.filter (fun b => u a b ≤ r)

/-- `B ∈ 𝔅_S`: `B` is a ball of `u` over `S`, i.e. `B = B_S(a, r)` for some `a ∈ S` and
`r ∈ ℚ≥0` (Section 4). -/
def IsBall (u : List Bool → List Bool → ℚ≥0) (S : Finset (List Bool))
    (B : Finset (List Bool)) : Prop :=
  ∃ a ∈ S, ∃ r : ℚ≥0, B = ball u S a r

/-- `(B, B')` is an edge of the ultrametric tree `T_S` (Section 4), i.e. `B' ∈ children(B)`:
both are balls of `u` over `S`, `B' ⊊ B`, and no ball `B''` satisfies `B' ⊊ B'' ⊊ B`
(so that `B = parent(B')`). -/
def IsChildBall (u : List Bool → List Bool → ℚ≥0) (S : Finset (List Bool))
    (B B' : Finset (List Bool)) : Prop :=
  IsBall u S B ∧ IsBall u S B' ∧ B' ⊂ B ∧
    ¬ ∃ B'', IsBall u S B'' ∧ B' ⊂ B'' ∧ B'' ⊂ B

/-! ## Machines (used for the algorithms Root, Children, Member of Section 6) -/

/-- The input word encoding a pair `(I, id)`: the bits of `I`, a separator `none`, then the
bits of `id`. -/
def pairWord (I id : List Bool) : List (Option Bool) :=
  I.map some ++ none :: id.map some

/-- The configuration of the machine `tm` after `t` steps on the input word `x`
(`none` if the machine halted strictly before step `t`). -/
def runAt (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (t : ℕ) : Option tm.Cfg :=
  (flip Option.bind tm.step)^[t] (some (initList tm x))

/-- A configuration is halting when it has no current label. -/
def IsHalted {tm : FinTM2} (c : tm.Cfg) : Prop :=
  (show Turing.TM2.Cfg tm.Γ tm.Λ tm.σ from c).l = none

/-- The content of the output stack of a configuration, in chronological order of writing
(the first symbol written comes first). -/
def outputWord {tm : FinTM2} (c : tm.Cfg) : List (tm.Γ tm.k₁) :=
  ((show Turing.TM2.Cfg tm.Γ tm.Λ tm.σ from c).stk tm.k₁).reverse

/-- The items that have been completely output in a word over `Option Bool`: each item is a
binary word terminated by the end-of-item marker `none`. A trailing unterminated part is not
(yet) an output item. -/
def outputItems (w : List (Option Bool)) : List (List Bool) :=
  ((w.splitOn none).dropLast).map List.reduceOption

/-- The items output by an enumeration machine (output alphabet identified with
`Option Bool`) up to configuration `c`. -/
def itemsAt (M : TM2ComputableAux (Option Bool) (Option Bool)) (c : M.tm.Cfg) :
    List (List Bool) :=
  outputItems ((outputWord c).map M.outputAlphabet)

/-! ## Implicit schemas and implicit ultrametric trees (Section 6) -/

/-- An implicit schema `(ℐ, ⟦·⟧)` over `U` and an ultrametric `u` over `U` admit an implicit
ultrametric tree (Section 6): there are IDs for balls (binary words, decoded by `idBall I`)
and three algorithms, given here as multi-stack Turing machines, with a polynomial `p`,
such that for every `I ∈ ℐ`, with `|I|` the length of `I`:

1. `Root(I)` halts within `p(|I|)` steps and outputs an ID of the root `⟦I⟧` of `T_⟦I⟧`;
2. for every ID `id` of a ball `B ∈ 𝔅_⟦I⟧`, `Children(I, B)` enumerates the children of `B`
   in `T_⟦I⟧` with delay `p(|I|)`: it only appends to its output stack, each output is an ID
   terminated by the end-of-item marker, from every non-halting time point a further
   complete output or halting happens within `p(|I|)` steps, and at halting the output IDs
   represent exactly the children of `B`, each one exactly once;
3. for every ID `id` of a ball `B ∈ 𝔅_⟦I⟧`, `Member(I, B)` halts within `p(|I|)` steps and
   outputs an element of `B`. -/
def AdmitsImplicitUltrametricTree (reprs : Set (List Bool))
    (sem : List Bool → Finset (List Bool)) (u : List Bool → List Bool → ℚ≥0) : Prop :=
  ∃ (idBall : List Bool → List Bool → Finset (List Bool))
    (Root : TM2ComputableAux Bool Bool)
    (Children : TM2ComputableAux (Option Bool) (Option Bool))
    (Member : TM2ComputableAux (Option Bool) Bool)
    (p : Polynomial ℕ),
    ∀ I ∈ reprs,
      -- Root
      (∃ out : List (Root.tm.Γ Root.tm.k₁),
        Nonempty (TM2OutputsInTime Root.tm (I.map Root.inputAlphabet.symm) (some out)
          (p.eval I.length)) ∧
        idBall I (out.map Root.outputAlphabet) = sem I) ∧
      ∀ id : List Bool, IsBall u (sem I) (idBall I id) →
        -- Children: polynomial-delay enumeration
        (let x := (pairWord I id).map Children.inputAlphabet.symm
         (∀ t c c', runAt Children.tm x t = some c → runAt Children.tm x (t + 1) = some c' →
            outputWord c <+: outputWord c') ∧
         (∀ t c, runAt Children.tm x t = some c → ¬ IsHalted c →
            ∃ t' c', t < t' ∧ t' ≤ t + p.eval I.length ∧ runAt Children.tm x t' = some c' ∧
              (IsHalted c' ∨ (itemsAt Children c).length < (itemsAt Children c').length)) ∧
         (∃ t c, runAt Children.tm x t = some c ∧ IsHalted c ∧
            ((itemsAt Children c).map (idBall I)).Nodup ∧
            ∀ B', B' ∈ (itemsAt Children c).map (idBall I) ↔
              IsChildBall u (sem I) (idBall I id) B')) ∧
        -- Member
        (∃ out : List (Member.tm.Γ Member.tm.k₁),
          Nonempty (TM2OutputsInTime Member.tm ((pairWord I id).map Member.inputAlphabet.symm)
            (some out) (p.eval I.length)) ∧
          out.map Member.outputAlphabet ∈ idBall I id)

/-! ## Computability of the ultrametric (Section 2)

Added by the experimenters on 2026-11-20 (see Problem.NOTES.md). -/

/-- The natural number written by a binary word, least significant digit first. -/
def natOfBits (l : List Bool) : ℕ :=
  l.foldr (fun b n => 2 * n + (if b then 1 else 0)) 0

/-- The ultrametric `u` can be computed in polynomial time on `U` (Section 2: the paper
assumes that the value of a metric on a pair of elements can be computed efficiently): a
multi-stack Turing machine, on the word of a pair `(a, b)` of elements of `U`, halts
within `q(|a| + |b|)` steps, having output two items, a numerator and a denominator written
in binary, whose quotient is `u(a, b)`. -/
def IsPolyTimeComputableOn (U : Set (List Bool)) (u : List Bool → List Bool → ℚ≥0) : Prop :=
  ∃ (Dist : TM2ComputableAux (Option Bool) (Option Bool)) (q : Polynomial ℕ),
    ∀ a ∈ U, ∀ b ∈ U,
      ∃ out : List (Dist.tm.Γ Dist.tm.k₁),
        Nonempty (TM2OutputsInTime Dist.tm ((pairWord a b).map Dist.inputAlphabet.symm)
          (some out) (q.eval (a.length + b.length))) ∧
        ∃ n d : List Bool, outputItems (out.map Dist.outputAlphabet) = [n, d] ∧
          natOfBits d ≠ 0 ∧ u a b = (natOfBits n : ℚ≥0) / (natOfBits d : ℚ≥0)

/-- The fixed part of the input: an implicit schema `(ℐ, ⟦·⟧)` and an ultrametric `u` over a
common (infinite) universe `𝒰`, which admit an implicit ultrametric tree (Section 6).
Elements of `𝒰` and implicit representations are binary words; the size `|I|` of an
implicit representation is its length. -/
structure Param where
  /-- the universe `𝒰` -/
  U : Set (List Bool)
  /-- the set `ℐ` of implicit representations -/
  reprs : Set (List Bool)
  /-- the map `⟦·⟧`, sending `I ∈ ℐ` to a finite subset of `𝒰` -/
  sem : List Bool → Finset (List Bool)
  /-- the ultrametric `u` -/
  u : List Bool → List Bool → ℚ≥0
  U_infinite : U.Infinite
  u_ultrametric : IsUltrametricOn U u
  sem_subset : ∀ I ∈ reprs, ↑(sem I) ⊆ U
  sem_nonempty : ∀ I ∈ reprs, (sem I).Nonempty
  u_polyTime : IsPolyTimeComputableOn U u
  admits_tree : AdmitsImplicitUltrametricTree reprs sem u

/-! ## The sum-min diversity function (Section 6) -/

/-- `d(a, T) = min_{b ∈ T} u(a, b)` (Section 2), for a non-empty finite set `T`
(and `0` for the empty set). -/
def distToSet (u : List Bool → List Bool → ℚ≥0) (a : List Bool) (T : Finset (List Bool)) :
    ℚ≥0 :=
  if h : T.Nonempty then T.inf' h (u a) else 0

/-- The sum-min diversity function of `u` (Section 6): `δ(S) = 0` if `|S| = 1`, and otherwise
`δ_sum-min(S) = ∑_{a ∈ S} d(a, S ∖ {a})`. -/
def deltaSumMin (u : List Bool → List Bool → ℚ≥0) (S : Finset (List Bool)) : ℚ≥0 :=
  if S.card = 1 then 0 else ∑ a ∈ S, distToSet u a (S.erase a)

/-! ## The problem -/

/-- The measured part of the input: an implicit representation `I` (a binary word),
the number `k`, and the rational threshold `th = thNum / thDen`. -/
structure Instance where
  /-- the implicit representation `I` -/
  repr : List Bool
  /-- the size `k` of the requested subset -/
  k : ℕ
  /-- numerator of the threshold `th` -/
  thNum : ℤ
  /-- denominator of the threshold `th` -/
  thDen : ℕ

/-- Size of an instance: the length of `I` plus the binary lengths of `k`, of the numerator
(with one sign bit) and of the denominator of `th`. -/
def size (x : Instance) : ℕ :=
  x.repr.length + Nat.size x.k + (Nat.size x.thNum.natAbs + 1) + Nat.size x.thDen

/-- Yes-instances of the decision variant of `DiversityImplicit[δ_sum-min]` for the fixed
implicit schema and ultrametric `p`: `I ∈ ℐ`, `k > 1`, the threshold is a well-formed
fraction, and there is `S' ⊆ ⟦I⟧` with `|S'| = k` and `δ_sum-min(S') ≥ th`. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  x.repr ∈ p.reprs ∧ 1 < x.k ∧ x.thDen ≠ 0 ∧
    ∃ S' ⊆ p.sem x.repr, S'.card = x.k ∧
      ((x.thNum : ℚ) / (x.thDen : ℚ)) ≤ ((deltaSumMin p.u S' : ℚ≥0) : ℚ)

end Problem
