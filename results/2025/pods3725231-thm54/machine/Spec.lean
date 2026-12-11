import Problem
import Coding
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 5.4

Theorem 5.4 of García and Riveros, "Complex Event Recognition under Time Constraints"
(PODS 2025): deciding whether a timed CEA has synchronous resets is PSPACE-complete.

The instances of `Problem` are encoded as bit strings with the library's standard encodings:
binary naturals (`encNat`), binary integers with a sign bit (`encIntBin`), unary naturals
(`encUnary`), framed tuples (`enc_structure`, built from `encPair`), framed lists (`encList`)
and tagged sums of framed fields (`enc_inductive`). `MainStatement` is the library's
PSPACE-completeness (`Cslib.Complexity.PSPACEComplete`: membership in `PSPACE` and hardness
under polynomial-time many-one reductions) of the yes-instances `Problem.IsYes`, for the
encoding `Spec.enc`.

The words are those of `encInstance`. `Spec.enc` computes them with `encB` (`encB_eq`), which
computes the token streams of predicates and clock conditions by a recursion on a budget
(`Coding.Budget.fix`) started with the size of the instance. `Spec.dec` is a decoder, with
`Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-- Comparison symbols, by constructor index `i` in `eq, lt, le, ge, gt`: `i` ones followed by a
zero, except `gt`, which is four ones. -/
enc_inductive encCmp : Cmp where
  | eq | lt | le | ge | gt

/-- Predicates, as their syntax trees in prefix order. A node is one framed word holding the
constructor tag (constructor index `i` in `top, typeIs, attr, inter, compl` as `i` ones followed
by a zero, `compl` as four ones) and the framed tuple of its non-recursive fields (type and
attribute names and the denominator in binary, the comparison by `encCmp`, the numerator as a
sign bit followed by the binary absolute value); it is followed by the encodings of its
subpredicates. -/
enc_inductive encPred : Pred where
  | top
  | typeIs : encNat
  | attr : encNat, encCmp, encIntBin, encNat
  | inter : _, _
  | compl : _

/-- Clock conditions, as their syntax trees in prefix order. A node is one framed word holding the
constructor tag (constructor index `i` in `top, atom, and, or` as `i` ones followed by a zero,
`or` as three ones) and the framed tuple of its non-recursive fields (clock, numerator and
denominator in binary, the comparison by `encCmp`); it is followed by the encodings of its
subconditions. -/
enc_inductive encClockCond : ClockCond where
  | top
  | atom : encNat, encCmp, encNat, encNat
  | and : _, _
  | or : _, _

/-- Finite sets of naturals, as the framed list of their elements in increasing order, each in
binary. -/
def encFinsetNat : Finset ℕ ↪ List Bool :=
  ⟨fun s => encList encNat (s.sort (· ≤ ·)), fun s t h => by
    have h' := (encList encNat).injective h
    rw [← Finset.sort_toFinset s (· ≤ ·), ← Finset.sort_toFinset t (· ≤ ·), h']⟩

/-- A transition `(p, P, γ, L, Z, q)`, as the framed tuple of its fields. -/
enc_structure encTransition : Transition where
  src : encNat, pred : encPred, guard : encClockCond, labels : encFinsetNat,
  resets : encFinsetNat, dst : encNat

/-- A timed CEA, as the framed tuple of its fields: `|Q|`, `|X|` and `|Z|` in unary, the list of
transitions, the initial state in binary, and the set of final states. -/
enc_structure encInstance : Instance where
  numStates : encUnary, numVars : encUnary, numClocks : encUnary,
  trans : (encList encTransition), init : encNat, final : encFinsetNat

/-! ### Length bounds

Linear bounds, in both directions, between the length of each encoding and the corresponding
size of `Problem`. -/

theorem bits_length_le_natSize (n : ℕ) : n.bits.length ≤ natSize n := by
  rw [Nat.size_eq_bits_len]; unfold natSize; omega

theorem natSize_le_bits_length (n : ℕ) : natSize n ≤ n.bits.length + 1 := by
  rw [Nat.size_eq_bits_len]; unfold natSize; omega

theorem one_le_natSize (n : ℕ) : 1 ≤ natSize n := by
  unfold natSize; omega

theorem length_encCmp (c : Cmp) :
    1 ≤ (encCmpPayload (encCmp_toSum c)).length ∧ (encCmpPayload (encCmp_toSum c)).length ≤ 4 := by
  cases c <;> simp [encCmpPayload, encCmp_toSum]

theorem length_encPred_le : ∀ P : Pred, (encPred P).length ≤ 20 * P.size
  | .top => by simp [encPredTokenEncoding, Pred.size]
  | .typeIs R => by
    have := bits_length_le_natSize R
    simp [encPredTokenEncoding, Pred.size]; omega
  | .attr A op num den => by
    have := bits_length_le_natSize A
    have := bits_length_le_natSize num.natAbs
    have := bits_length_le_natSize den
    have := length_encCmp op
    simp [encPredTokenEncoding, Pred.size, intSize]; omega
  | .inter P₁ P₂ => by
    have := length_encPred_le P₁
    have := length_encPred_le P₂
    simp [encPredTokenEncoding, Pred.size]; omega
  | .compl P => by
    have := length_encPred_le P
    simp [encPredTokenEncoding, Pred.size]; omega

theorem size_le_length_encPred : ∀ P : Pred, P.size ≤ (encPred P).length
  | .top => by simp [encPredTokenEncoding, Pred.size]
  | .typeIs R => by
    have := natSize_le_bits_length R
    simp [encPredTokenEncoding, Pred.size]; omega
  | .attr A op num den => by
    have := natSize_le_bits_length A
    have := natSize_le_bits_length num.natAbs
    have := natSize_le_bits_length den
    have := length_encCmp op
    simp [encPredTokenEncoding, Pred.size, intSize]; omega
  | .inter P₁ P₂ => by
    have := size_le_length_encPred P₁
    have := size_le_length_encPred P₂
    simp [encPredTokenEncoding, Pred.size]; omega
  | .compl P => by
    have := size_le_length_encPred P
    simp [encPredTokenEncoding, Pred.size]; omega

theorem length_encClockCond_le : ∀ γ : ClockCond, (encClockCond γ).length ≤ 20 * γ.size
  | .top => by simp [encClockCondTokenEncoding, ClockCond.size]
  | .atom z op num den => by
    have := bits_length_le_natSize z
    have := bits_length_le_natSize num
    have := bits_length_le_natSize den
    have := one_le_natSize z
    have := length_encCmp op
    simp [encClockCondTokenEncoding, ClockCond.size]; omega
  | .and γ₁ γ₂ => by
    have := length_encClockCond_le γ₁
    have := length_encClockCond_le γ₂
    simp [encClockCondTokenEncoding, ClockCond.size]; omega
  | .or γ₁ γ₂ => by
    have := length_encClockCond_le γ₁
    have := length_encClockCond_le γ₂
    simp [encClockCondTokenEncoding, ClockCond.size]; omega

theorem size_le_length_encClockCond :
    ∀ γ : ClockCond, γ.size ≤ (encClockCond γ).length
  | .top => by simp [encClockCondTokenEncoding, ClockCond.size]
  | .atom z op num den => by
    have := natSize_le_bits_length z
    have := natSize_le_bits_length num
    have := natSize_le_bits_length den
    have := length_encCmp op
    simp [encClockCondTokenEncoding, ClockCond.size]; omega
  | .and γ₁ γ₂ => by
    have := size_le_length_encClockCond γ₁
    have := size_le_length_encClockCond γ₂
    simp [encClockCondTokenEncoding, ClockCond.size]; omega
  | .or γ₁ γ₂ => by
    have := size_le_length_encClockCond γ₁
    have := size_le_length_encClockCond γ₂
    simp [encClockCondTokenEncoding, ClockCond.size]; omega

theorem length_encFinsetNat (s : Finset ℕ) :
    (encFinsetNat s).length = s.sum (fun n => 2 * n.bits.length + 1) := by
  change (encList encNat (s.sort (· ≤ ·))).length = _
  simp only [length_encList, encNat_apply]
  rw [Finset.sum, ← Finset.sort_eq s (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]

theorem length_encFinsetNat_le (s : Finset ℕ) :
    (encFinsetNat s).length ≤ 3 * s.sum natSize := by
  rw [length_encFinsetNat, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := bits_length_le_natSize n
  have := one_le_natSize n
  omega

theorem sum_natSize_le_length_encFinsetNat (s : Finset ℕ) :
    s.sum natSize ≤ (encFinsetNat s).length := by
  rw [length_encFinsetNat]
  refine Finset.sum_le_sum fun n _ => ?_
  have := natSize_le_bits_length n
  omega

theorem length_encTransition_le (τ : Transition) :
    (encTransition τ).length ≤ 40 * τ.size := by
  have := bits_length_le_natSize τ.src
  have := bits_length_le_natSize τ.dst
  have := length_encPred_le τ.pred
  have := length_encClockCond_le τ.guard
  have := length_encFinsetNat_le τ.labels
  have := length_encFinsetNat_le τ.resets
  simp only [encTransition_apply, length_encPair, encNat_apply, Transition.size]
  omega

theorem size_le_length_encTransition (τ : Transition) :
    τ.size ≤ (encTransition τ).length := by
  have := natSize_le_bits_length τ.src
  have := natSize_le_bits_length τ.dst
  have := size_le_length_encPred τ.pred
  have := size_le_length_encClockCond τ.guard
  have := sum_natSize_le_length_encFinsetNat τ.labels
  have := sum_natSize_le_length_encFinsetNat τ.resets
  simp only [encTransition_apply, length_encPair, encNat_apply, Transition.size]
  omega

theorem length_encList_encTransition_le (l : List Transition) :
    (encList encTransition l).length ≤ 81 * (l.map Transition.size).sum := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    have := length_encTransition_le τ
    have : 1 ≤ τ.size := by unfold Transition.size; omega
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    omega

theorem sum_size_le_length_encList_encTransition (l : List Transition) :
    (l.map Transition.size).sum ≤ (encList encTransition l).length := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    have := size_le_length_encTransition τ
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    omega

theorem length_encInstance_le (T : Instance) :
    (encInstance T).length ≤ 200 * (size T + 1) := by
  have := bits_length_le_natSize T.init
  have := length_encList_encTransition_le T.trans
  have := length_encFinsetNat_le T.final
  simp only [encInstance_apply, length_encPair, encUnary_apply, List.length_replicate,
    encNat_apply, size]
  omega

theorem size_le_length_encInstance (T : Instance) :
    size T ≤ (encInstance T).length := by
  have := natSize_le_bits_length T.init
  have := sum_size_le_length_encList_encTransition T.trans
  have := sum_natSize_le_length_encFinsetNat T.final
  simp only [encInstance_apply, length_encPair, encUnary_apply, List.length_replicate,
    encNat_apply, size]
  omega

/-! ### The encoder

`encB` computes the same words as `encInstance` (theorem `encB_eq`). The token streams of
predicates and of clock conditions, which `encPred_tokens` and `encClockCond_tokens` compute by
a recursion with two recursive calls, are computed here by a recursion on a budget
(`Coding.Budget.fix`), started with the size of the instance as budget. -/

open Coding

/-- The tokens of `encPred`: one per node of a predicate. -/
abbrev PredTok := Unit ⊕ ℕ ⊕ ℕ × Cmp × ℤ × ℕ ⊕ Unit ⊕ Unit

/-- The tokens of `encClockCond`: one per node of a clock condition. -/
abbrev ClockTok := Unit ⊕ ℕ × Cmp × ℕ × ℕ ⊕ Unit ⊕ Unit

/-- The framing `frame w` of the library: every bit `b` of `w` becomes `true, b`, and a final
`false` is appended. -/
def frameW (w : List Bool) : List Bool := w.flatMap (fun b => [true, b]) ++ [false]

theorem frameW_eq (w : List Bool) : frameW w = frame w := rfl

/-- One step of the computation of the tokens of a predicate in prefix order. -/
def predTokStep (rec : Pred → Budget (List PredTok)) : Pred → Budget (List PredTok)
  | .top => pure [Sum.inl ()]
  | .typeIs R => pure [Sum.inr (Sum.inl R)]
  | .attr A op num den => pure [Sum.inr (Sum.inr (Sum.inl (A, op, num, den)))]
  | .inter P₁ P₂ => do
      let l₁ ← rec P₁
      let l₂ ← rec P₂
      pure (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) :: (l₁ ++ l₂))
  | .compl P => do
      let l ← rec P
      pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) :: l)

/-- One step of the computation of the tokens of a clock condition in prefix order. -/
def clockTokStep (rec : ClockCond → Budget (List ClockTok)) : ClockCond → Budget (List ClockTok)
  | .top => pure [Sum.inl ()]
  | .atom z op num den => pure [Sum.inr (Sum.inl (z, op, num, den))]
  | .and γ₁ γ₂ => do
      let l₁ ← rec γ₁
      let l₂ ← rec γ₂
      pure (Sum.inr (Sum.inr (Sum.inl ())) :: (l₁ ++ l₂))
  | .or γ₁ γ₂ => do
      let l₁ ← rec γ₁
      let l₂ ← rec γ₂
      pure (Sum.inr (Sum.inr (Sum.inr ())) :: (l₁ ++ l₂))

/-- `encPred`, with the token stream computed on the budget `n`. -/
def encPredB (n : ℕ) (P : Pred) : List Bool :=
  encList encPredTokenEncoding ((Budget.run (Budget.fix predTokStep P) n).getD [])

/-- `encClockCond`, with the token stream computed on the budget `n`. -/
def encClockCondB (n : ℕ) (γ : ClockCond) : List Bool :=
  encList encClockCondTokenEncoding ((Budget.run (Budget.fix clockTokStep γ) n).getD [])

/-- `encTransition`, with the predicate and the guard encoded on the budget `n`. -/
def encTransitionB (n : ℕ) (τ : Transition) : List Bool :=
  frameW (encNat τ.src) ++ (frameW (encPredB n τ.pred) ++ (frameW (encClockCondB n τ.guard) ++
    (frameW (encFinsetNat τ.labels) ++ (frameW (encFinsetNat τ.resets) ++ encNat τ.dst))))

/-- The budget of the encoding of an instance: its size `Problem.size`. -/
def sizeBudget : Instance → ℕ := Problem.size

/-- `encInstance`, with the predicates and guards encoded on the budget `sizeBudget T`, that is,
`Problem.size T`. -/
def encB (T : Instance) : List Bool :=
  frameW (encUnary T.numStates) ++ (frameW (encUnary T.numVars) ++
    (frameW (encUnary T.numClocks) ++
      (frameW (T.trans.flatMap (fun τ => frameW (encTransitionB (sizeBudget T) τ))) ++
        (frameW (encNat T.init) ++ encFinsetNat T.final))))

theorem predTokStep_fixAux : ∀ (P : Pred) (k m : ℕ), (encPred_tokens P).length ≤ k →
    (encPred_tokens P).length ≤ m →
    (Budget.fixAux predTokStep k P).raw m =
      some (encPred_tokens P, m - (encPred_tokens P).length) := by
  intro P
  induction P with
  | top =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encPred_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encPred_tokens] at hm; omega⟩
    simp [predTokStep, encPred_tokens]
  | typeIs R =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encPred_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encPred_tokens] at hm; omega⟩
    simp [predTokStep, encPred_tokens]
  | attr A op num den =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encPred_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encPred_tokens] at hm; omega⟩
    simp [predTokStep, encPred_tokens]
  | inter P₁ P₂ ih₁ ih₂ =>
    intro k m hk hm
    simp only [encPred_tokens.eq_4, List.append_nil, List.length_cons, List.length_append] at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Budget.raw_fixAux_succ, predTokStep, Budget.raw_bind]
    rw [ih₁ k m (by omega) (by omega)]
    simp only
    rw [ih₂ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | compl P ih =>
    intro k m hk hm
    simp only [encPred_tokens.eq_5, List.append_nil, List.length_cons] at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Budget.raw_fixAux_succ, predTokStep, Budget.raw_bind]
    rw [ih k m (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem clockTokStep_fixAux : ∀ (γ : ClockCond) (k m : ℕ), (encClockCond_tokens γ).length ≤ k →
    (encClockCond_tokens γ).length ≤ m →
    (Budget.fixAux clockTokStep k γ).raw m =
      some (encClockCond_tokens γ, m - (encClockCond_tokens γ).length) := by
  intro γ
  induction γ with
  | top =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encClockCond_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encClockCond_tokens] at hm; omega⟩
    simp [clockTokStep, encClockCond_tokens]
  | atom z op num den =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encClockCond_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encClockCond_tokens] at hm; omega⟩
    simp [clockTokStep, encClockCond_tokens]
  | and γ₁ γ₂ ih₁ ih₂ =>
    intro k m hk hm
    simp only [encClockCond_tokens.eq_3, List.append_nil, List.length_cons, List.length_append]
      at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Budget.raw_fixAux_succ, clockTokStep, Budget.raw_bind]
    rw [ih₁ k m (by omega) (by omega)]
    simp only
    rw [ih₂ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | or γ₁ γ₂ ih₁ ih₂ =>
    intro k m hk hm
    simp only [encClockCond_tokens.eq_4, List.append_nil, List.length_cons, List.length_append]
      at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Budget.raw_fixAux_succ, clockTokStep, Budget.raw_bind]
    rw [ih₁ k m (by omega) (by omega)]
    simp only
    rw [ih₂ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem length_encPred_tokens_le_size : ∀ P : Pred, (encPred_tokens P).length ≤ P.size
  | .top => by simp [encPred_tokens, Pred.size]
  | .typeIs R => by simp [encPred_tokens, Pred.size]
  | .attr A op num den => by simp [encPred_tokens, Pred.size]; omega
  | .inter P₁ P₂ => by
    have := length_encPred_tokens_le_size P₁
    have := length_encPred_tokens_le_size P₂
    simp only [encPred_tokens.eq_4, List.append_nil, List.length_cons, List.length_append,
      Pred.size]
    omega
  | .compl P => by
    have := length_encPred_tokens_le_size P
    simp only [encPred_tokens.eq_5, List.append_nil, List.length_cons, Pred.size]
    omega

theorem length_encClockCond_tokens_le_size :
    ∀ γ : ClockCond, (encClockCond_tokens γ).length ≤ γ.size
  | .top => by simp [encClockCond_tokens, ClockCond.size]
  | .atom z op num den => by simp [encClockCond_tokens, ClockCond.size]; omega
  | .and γ₁ γ₂ => by
    have := length_encClockCond_tokens_le_size γ₁
    have := length_encClockCond_tokens_le_size γ₂
    simp only [encClockCond_tokens.eq_3, List.append_nil, List.length_cons, List.length_append,
      ClockCond.size]
    omega
  | .or γ₁ γ₂ => by
    have := length_encClockCond_tokens_le_size γ₁
    have := length_encClockCond_tokens_le_size γ₂
    simp only [encClockCond_tokens.eq_4, List.append_nil, List.length_cons, List.length_append,
      ClockCond.size]
    omega

theorem encPredB_eq (n : ℕ) (P : Pred) (h : P.size ≤ n) : encPredB n P = encPred P := by
  have h' := (length_encPred_tokens_le_size P).trans h
  simp [encPredB, Budget.run, Budget.raw_fix, predTokStep_fixAux P n n h' h', encPred_apply]

theorem encClockCondB_eq (n : ℕ) (γ : ClockCond) (h : γ.size ≤ n) :
    encClockCondB n γ = encClockCond γ := by
  have h' := (length_encClockCond_tokens_le_size γ).trans h
  simp [encClockCondB, Budget.run, Budget.raw_fix, clockTokStep_fixAux γ n n h' h',
    encClockCond_apply]

theorem encTransitionB_eq (n : ℕ) (τ : Transition) (h : τ.size ≤ n) :
    encTransitionB n τ = encTransition τ := by
  have h₁ : τ.pred.size ≤ n := by unfold Transition.size at h; omega
  have h₂ : τ.guard.size ≤ n := by unfold Transition.size at h; omega
  simp only [encTransitionB, encPredB_eq n _ h₁, encClockCondB_eq n _ h₂, frameW_eq,
    encTransition_apply, encPair_apply]

theorem flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem encB_eq (T : Instance) : encB T = encInstance T := by
  have hτ : ∀ τ ∈ T.trans, τ.size ≤ sizeBudget T := by
    intro τ hτ
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Transition.size) hτ)
    unfold sizeBudget Problem.size; omega
  have hl : T.trans.flatMap (fun τ => frameW (encTransitionB (sizeBudget T) τ)) =
      encList encTransition T.trans := by
    show _ = T.trans.flatMap (frame ∘ encTransition)
    exact flatMap_congr' _ _ _ fun τ h => by
      simp only [Function.comp_apply, encTransitionB_eq _ τ (hτ τ h), frameW_eq]
  rw [encB, hl]
  simp only [frameW_eq, encInstance_apply, encPair_apply]

/-! ### The decoder -/

/-- Reads a framed word at the front of a word: the word and what follows it. -/
def unframe : List Bool → Option (List Bool × List Bool)
  | false :: r => some ([], r)
  | true :: b :: r => (unframe r).map fun p => (b :: p.1, p.2)
  | _ => none

theorem unframe_frame (w r : List Bool) : unframe (frame w ++ r) = some (w, r) := by
  induction w with
  | nil => simp [frame, unframe]
  | cons b w ih =>
    have : frame (b :: w) ++ r = true :: b :: (frame w ++ r) := by simp [frame]
    rw [this, unframe, ih]
    rfl

/-- A natural number from its binary expansion, least significant bit first. -/
def decNat (w : List Bool) : ℕ := w.foldr (fun b m => Nat.bit b m) 0

theorem decNat_bits (n : ℕ) : decNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [decNat]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    simp only [decNat, List.foldr_cons] at ih ⊢
    rw [ih]

/-- An integer: a sign bit, then the binary expansion of its absolute value. -/
def decIntBin : List Bool → Option ℤ
  | [] => none
  | s :: w => some (if s then -(decNat w : ℤ) else (decNat w : ℤ))

theorem decIntBin_encIntBin (z : ℤ) : decIntBin (encIntBin z) = some z := by
  simp only [encIntBin_apply, decIntBin, decNat_bits, Option.some.injEq]
  split_ifs with h <;> simp at h <;> omega

/-- A comparison symbol, by the tag of `encCmp`. -/
def decCmp : List Bool → Option Cmp
  | false :: _ => some .eq
  | true :: false :: _ => some .lt
  | true :: true :: false :: _ => some .le
  | true :: true :: true :: false :: _ => some .ge
  | true :: true :: true :: true :: _ => some .gt
  | _ => none

theorem decCmp_encCmp (c : Cmp) : decCmp (encCmp c) = some c := by
  cases c <;> rfl

/-- A token of `encPred`. -/
def decPredTok : List Bool → Option PredTok
  | false :: _ => some (Sum.inl ())
  | true :: false :: w => some (Sum.inr (Sum.inl (decNat w)))
  | true :: true :: false :: w => do
      let (a, r) ← unframe w
      let (c, r) ← unframe r
      let (z, r) ← unframe r
      let op ← decCmp c
      let num ← decIntBin z
      some (Sum.inr (Sum.inr (Sum.inl (decNat a, op, num, decNat r))))
  | true :: true :: true :: false :: _ => some (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
  | true :: true :: true :: true :: _ => some (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | _ => none

theorem decPredTok_enc (t : PredTok) : decPredTok (encPredTokenEncoding t) = some t := by
  rcases t with _ | R | ⟨A, op, num, den⟩ | _ | _
  · rfl
  · simp [decPredTok, decNat_bits]
  · have : encPredTokenEncoding (Sum.inr (Sum.inr (Sum.inl (A, op, num, den)))) =
        true :: true :: false :: (frame A.bits ++ (frame (encCmp op) ++
          (frame (encIntBin num) ++ den.bits))) := rfl
    rw [this]
    simp only [decPredTok, unframe_frame, Option.bind_eq_bind, Option.bind_some, decCmp_encCmp,
      decIntBin_encIntBin, decNat_bits]
  · rfl
  · rfl

/-- A token of `encClockCond`. -/
def decClockTok : List Bool → Option ClockTok
  | false :: _ => some (Sum.inl ())
  | true :: false :: w => do
      let (a, r) ← unframe w
      let (c, r) ← unframe r
      let (x, r) ← unframe r
      let op ← decCmp c
      some (Sum.inr (Sum.inl (decNat a, op, decNat x, decNat r)))
  | true :: true :: false :: _ => some (Sum.inr (Sum.inr (Sum.inl ())))
  | true :: true :: true :: _ => some (Sum.inr (Sum.inr (Sum.inr ())))
  | _ => none

theorem decClockTok_enc (t : ClockTok) : decClockTok (encClockCondTokenEncoding t) = some t := by
  rcases t with _ | ⟨z, op, num, den⟩ | _ | _
  · rfl
  · have : encClockCondTokenEncoding (Sum.inr (Sum.inl (z, op, num, den))) =
        true :: false :: (frame z.bits ++ (frame (encCmp op) ++ (frame num.bits ++ den.bits))) :=
      rfl
    rw [this]
    simp only [decClockTok, unframe_frame, Option.bind_eq_bind, Option.bind_some, decCmp_encCmp,
      decNat_bits]
  · rfl
  · rfl

/-- One step of the decoding of a list of framed words, each decoded by `d`. -/
def decListStep {α : Type} (d : List Bool → Option α) (rec : List Bool → Budget (List α))
    (w : List Bool) : Budget (List α) :=
  if w.isEmpty then pure [] else do
    let (x, r) ← Budget.ofOption (unframe w)
    let a ← Budget.ofOption (d x)
    let xs ← rec r
    pure (a :: xs)

/-- A list of framed words, each decoded by `d` (the inverse of `encList`). -/
def decList {α : Type} (d : List Bool → Option α) (w : List Bool) : Option (List α) :=
  Budget.run (Budget.fix (decListStep d) w) (w.length + 1)

theorem decListStep_fixAux {α : Type} (e : α ↪ List Bool) (d : List Bool → Option α) :
    ∀ (l : List α), (∀ a ∈ l, d (e a) = some a) → ∀ k m : ℕ, l.length + 1 ≤ k →
      l.length + 1 ≤ m →
      (Budget.fixAux (decListStep d) k (encList e l)).raw m = some (l, m - (l.length + 1)) := by
  intro l
  induction l with
  | nil =>
    intro _ k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp [decListStep]
  | cons a l ih =>
    intro hd k m hk hm
    simp only [List.length_cons] at hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hne : (frame (e a) ++ encList e l).isEmpty = false := by simp [frame]
    simp only [Budget.raw_fixAux_succ, decListStep, encList_cons, hne, Bool.false_eq_true,
      ite_false, Budget.raw_bind, unframe_frame, Budget.raw_ofOption_some,
      hd a (by simp)]
    rw [ih (fun b hb => hd b (by simp [hb])) k m (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, List.length_cons, true_and]
    omega

theorem decList_encList {α : Type} (e : α ↪ List Bool) (d : List Bool → Option α) (l : List α)
    (hd : ∀ a ∈ l, d (e a) = some a) : decList d (encList e l) = some l := by
  have hlen : l.length ≤ (encList e l).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have := ih (fun b hb => hd b (by simp [hb]))
      omega
  have h := decListStep_fixAux e d l hd ((encList e l).length + 1) ((encList e l).length + 1)
    (by omega) (by omega)
  unfold decList Budget.run
  rw [Budget.raw_fix, h]
  rfl

/-- One step of the reading of a predicate from its tokens in prefix order: the predicate
and the number of tokens that it takes. -/
def parsePredStep (rec : List PredTok → Budget (Pred × ℕ)) : List PredTok → Budget (Pred × ℕ)
  | [] => Budget.fail
  | Sum.inl () :: _ => pure (.top, 1)
  | Sum.inr (Sum.inl R) :: _ => pure (.typeIs R, 1)
  | Sum.inr (Sum.inr (Sum.inl (A, op, num, den))) :: _ => pure (.attr A op num den, 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) :: rest => do
      let (p₁, k₁) ← rec rest
      let (p₂, k₂) ← rec (rest.drop k₁)
      pure (.inter p₁ p₂, k₁ + k₂ + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) :: rest => do
      let (p, k) ← rec rest
      pure (.compl p, k + 1)

/-- One step of the reading of a clock condition from its tokens in prefix order: the clock
condition and the number of tokens that it takes. -/
def parseClockStep (rec : List ClockTok → Budget (ClockCond × ℕ)) :
    List ClockTok → Budget (ClockCond × ℕ)
  | [] => Budget.fail
  | Sum.inl () :: _ => pure (.top, 1)
  | Sum.inr (Sum.inl (z, op, num, den)) :: _ => pure (.atom z op num den, 1)
  | Sum.inr (Sum.inr (Sum.inl ())) :: rest => do
      let (g₁, k₁) ← rec rest
      let (g₂, k₂) ← rec (rest.drop k₁)
      pure (.and g₁ g₂, k₁ + k₂ + 1)
  | Sum.inr (Sum.inr (Sum.inr ())) :: rest => do
      let (g₁, k₁) ← rec rest
      let (g₂, k₂) ← rec (rest.drop k₁)
      pure (.or g₁ g₂, k₁ + k₂ + 1)

/-- A predicate (the inverse of `encPred`). -/
def decPred (w : List Bool) : Option Pred := do
  let toks ← decList decPredTok w
  let r ← Budget.run (Budget.fix parsePredStep toks) w.length
  pure r.1

/-- A clock condition (the inverse of `encClockCond`). -/
def decClockCond (w : List Bool) : Option ClockCond := do
  let toks ← decList decClockTok w
  let r ← Budget.run (Budget.fix parseClockStep toks) w.length
  pure r.1

theorem parsePredStep_fixAux : ∀ (P : Pred) (rest : List PredTok) (k m : ℕ),
    (encPred_tokens P).length ≤ k → (encPred_tokens P).length ≤ m →
    (Budget.fixAux parsePredStep k (encPred_tokens P ++ rest)).raw m =
      some ((P, (encPred_tokens P).length), m - (encPred_tokens P).length) := by
  intro P
  induction P with
  | top =>
    intro rest k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encPred_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encPred_tokens] at hm; omega⟩
    simp [parsePredStep, encPred_tokens]
  | typeIs R =>
    intro rest k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encPred_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encPred_tokens] at hm; omega⟩
    simp [parsePredStep, encPred_tokens]
  | attr A op num den =>
    intro rest k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encPred_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encPred_tokens] at hm; omega⟩
    simp [parsePredStep, encPred_tokens]
  | inter P₁ P₂ ih₁ ih₂ =>
    intro rest k m hk hm
    simp only [encPred_tokens.eq_4, List.append_nil, List.length_cons, List.length_append]
      at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.cons_append, List.append_assoc, Budget.raw_fixAux_succ, parsePredStep,
      Budget.raw_bind]
    rw [ih₁ _ k m (by omega) (by omega)]
    simp only [List.drop_left]
    rw [ih₂ _ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | compl P ih =>
    intro rest k m hk hm
    simp only [encPred_tokens.eq_5, List.append_nil, List.length_cons] at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.cons_append, Budget.raw_fixAux_succ, parsePredStep, Budget.raw_bind]
    rw [ih _ k m (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem parseClockStep_fixAux : ∀ (γ : ClockCond) (rest : List ClockTok) (k m : ℕ),
    (encClockCond_tokens γ).length ≤ k → (encClockCond_tokens γ).length ≤ m →
    (Budget.fixAux parseClockStep k (encClockCond_tokens γ ++ rest)).raw m =
      some ((γ, (encClockCond_tokens γ).length), m - (encClockCond_tokens γ).length) := by
  intro γ
  induction γ with
  | top =>
    intro rest k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encClockCond_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encClockCond_tokens] at hm; omega⟩
    simp [parseClockStep, encClockCond_tokens]
  | atom z op num den =>
    intro rest k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encClockCond_tokens] at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [encClockCond_tokens] at hm; omega⟩
    simp [parseClockStep, encClockCond_tokens]
  | and γ₁ γ₂ ih₁ ih₂ =>
    intro rest k m hk hm
    simp only [encClockCond_tokens.eq_3, List.append_nil, List.length_cons, List.length_append]
      at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.cons_append, List.append_assoc, Budget.raw_fixAux_succ, parseClockStep,
      Budget.raw_bind]
    rw [ih₁ _ k m (by omega) (by omega)]
    simp only [List.drop_left]
    rw [ih₂ _ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | or γ₁ γ₂ ih₁ ih₂ =>
    intro rest k m hk hm
    simp only [encClockCond_tokens.eq_4, List.append_nil, List.length_cons, List.length_append]
      at hk hm ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.cons_append, List.append_assoc, Budget.raw_fixAux_succ, parseClockStep,
      Budget.raw_bind]
    rw [ih₁ _ k m (by omega) (by omega)]
    simp only [List.drop_left]
    rw [ih₂ _ k _ (by omega) (by omega)]
    simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem length_le_length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

theorem decPred_encPred (P : Pred) : decPred (encPred P) = some P := by
  have hl := length_le_length_encList encPredTokenEncoding (encPred_tokens P)
  rw [← encPred_apply] at hl
  have h := parsePredStep_fixAux P [] (encPred P).length (encPred P).length hl hl
  rw [List.append_nil] at h
  have hd : decList decPredTok (encPred P) = some (encPred_tokens P) := by
    rw [encPred_apply]
    exact decList_encList _ _ _ fun t _ => decPredTok_enc t
  simp only [decPred, hd, Option.bind_eq_bind, Option.bind_some, Budget.run, Budget.raw_fix, h]
  rfl

theorem decClockCond_encClockCond (γ : ClockCond) : decClockCond (encClockCond γ) = some γ := by
  have hl := length_le_length_encList encClockCondTokenEncoding (encClockCond_tokens γ)
  rw [← encClockCond_apply] at hl
  have h := parseClockStep_fixAux γ [] (encClockCond γ).length (encClockCond γ).length hl hl
  rw [List.append_nil] at h
  have hd : decList decClockTok (encClockCond γ) = some (encClockCond_tokens γ) := by
    rw [encClockCond_apply]
    exact decList_encList _ _ _ fun t _ => decClockTok_enc t
  simp only [decClockCond, hd, Option.bind_eq_bind, Option.bind_some, Budget.run,
    Budget.raw_fix, h]
  rfl

/-- A finite set of naturals (the inverse of `encFinsetNat`). -/
def decFinset (w : List Bool) : Option (Finset ℕ) :=
  (decList (fun x => some (decNat x)) w).map List.toFinset

theorem decFinset_encFinsetNat (s : Finset ℕ) : decFinset (encFinsetNat s) = some s := by
  have : encFinsetNat s = encList encNat (s.sort (· ≤ ·)) := rfl
  rw [decFinset, this, decList_encList _ _ _ fun n _ => by simp [decNat_bits]]
  simp [Finset.sort_toFinset]

/-- A transition (the inverse of `encTransition`). -/
def decTransition (w : List Bool) : Option Transition := do
  let (a, r) ← unframe w
  let (b, r) ← unframe r
  let (c, r) ← unframe r
  let (d, r) ← unframe r
  let (e, r) ← unframe r
  let pred ← decPred b
  let guard ← decClockCond c
  let labels ← decFinset d
  let resets ← decFinset e
  pure ⟨decNat a, pred, guard, labels, resets, decNat r⟩

theorem decTransition_encTransition (τ : Transition) :
    decTransition (encTransition τ) = some τ := by
  simp only [encTransition_apply, encPair_apply, encNat_apply, decTransition, unframe_frame,
    Option.bind_eq_bind, Option.bind_some, decPred_encPred, decClockCond_encClockCond,
    decFinset_encFinsetNat, decNat_bits]
  rfl

end Spec

/-- The decoder: the inverse of `Spec.enc` on the codes of instances. -/
def Spec.dec (w : List Bool) : Option Problem.Instance := do
  let (a, r) ← Spec.unframe w
  let (b, r) ← Spec.unframe r
  let (c, r) ← Spec.unframe r
  let (d, r) ← Spec.unframe r
  let (e, r) ← Spec.unframe r
  let trans ← Spec.decList Spec.decTransition d
  let final ← Spec.decFinset r
  pure ⟨a.length, b.length, c.length, trans, Spec.decNat e, final⟩

namespace Spec

open Turing.MultiTapeTM Problem

/-! ### The encoding of instances -/

/-- The encoding of the instances (timed CEA) as bit strings: the words of `encInstance`,
computed by `encB`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨encB, fun a b h => encInstance.injective (by rwa [← encB_eq, ← encB_eq])⟩

theorem enc_apply (T : Instance) : enc T = encInstance T := encB_eq T

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  rw [enc_apply]
  simp only [encInstance_apply, encPair_apply, encUnary_apply, encNat_apply, dec, unframe_frame,
    Option.bind_eq_bind, Option.bind_some, decFinset_encFinsetNat, decNat_bits,
    List.length_replicate,
    decList_encList encTransition decTransition i.trans
      (fun τ _ => decTransition_encTransition τ)]
  rfl

/-- The encoding is polynomially bounded (linearly) in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨200, 1, fun i => by rw [pow_one, enc_apply]; exact length_encInstance_le i⟩

/-- `Problem.size` is polynomially bounded (linearly) in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by
    rw [pow_one, one_mul, enc_apply]; exact (size_le_length_encInstance i).trans (Nat.le_succ _)⟩

end Spec

/-- Theorem 5.4: deciding whether a timed CEA has synchronous resets is PSPACE-complete, for the
encoding `Spec.enc` of the instances. -/
def MainStatement : Prop := Cslib.Complexity.PSPACEComplete Spec.enc {i | Problem.IsYes i}
