import Problem
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.PSpace
import Coding

/-!
# Minimization of forest-shaped CRPQs and UCRPQs, on finite structures

The statement of Corollary 6.4, item 2, of "Minimizing Conjunctive Regular Path Queries"
(Figueira, Morvan, Romero), for the problems of `Problem.lean`.

An instance is serialized as a word over the finite alphabet `Spec.Tok` (`Spec.instToks`):
the letters of the alphabet in increasing order, the CRPQs of the query in order (each with its
output variables and its atoms, an atom with its regular expression in prefix notation and its
two variables), then the bound `k`. Every number is written in binary, most significant digit
first, without leading zeros, with digit tokens tagged by the kind of number they belong to.

The structure of an instance has the positions of its word as universe, with

* `tok t x`: the position `x` carries the token `t`;
* `lt x y`: the position `x` comes before the position `y`;
* `sub x y`: the regular expression that starts at the position `x` ends at the position `y`.

The well-formed structures (`Spec.wfSentence`) are, up to isomorphism, the words of
serialized instances (in which the letters of the alphabet may come in any order, with
repetitions, and numbers may have leading zeros), with `sub` their subterm relation. The
problem (`Spec.problem`) holds on a structure that is a word whose instance, read back by
`Spec.parseInst`, is a yes-instance.
-/

namespace Spec

/-! ## Tokens -/

/-- The number a binary digit belongs to: a letter of the alphabet, an output variable, the
source or target variable of an atom, the letter of a `char` regular expression, or the bound
`k`. -/
inductive DigitKind : Type
  | letter
  | outVar
  | srcVar
  | tgtVar
  | charLetter
  | bound
  deriving DecidableEq, Repr

/-- The tokens of the serialization of an instance. -/
inductive Tok : Type
  /-- Starts a letter of the alphabet. -/
  | letMark
  /-- Starts a CRPQ of the query. -/
  | cqMark
  /-- Starts an output variable of the current CRPQ. -/
  | outMark
  /-- Starts an atom of the current CRPQ; its regular expression follows. -/
  | atomMark
  /-- Starts the source variable of the current atom. -/
  | srcMark
  /-- Starts the target variable of the current atom. -/
  | tgtMark
  /-- Starts the bound `k`. -/
  | boundMark
  /-- The regular expression `0`. -/
  | zero
  /-- The regular expression `ε`. -/
  | eps
  /-- The regular expression of one letter, whose binary digits follow. -/
  | char
  /-- The union of the two regular expressions that follow. -/
  | plus
  /-- The concatenation of the two regular expressions that follow. -/
  | comp
  /-- The Kleene star of the regular expression that follows. -/
  | star
  /-- A binary digit of a number of kind `d`. -/
  | digit (d : DigitKind) (b : Bool)
  deriving DecidableEq, Repr

/-- All digit kinds. -/
def DigitKind.all : List DigitKind := [.letter, .outVar, .srcVar, .tgtVar, .charLetter, .bound]

theorem DigitKind.mem_all (d : DigitKind) : d ∈ DigitKind.all := by
  cases d <;> simp [DigitKind.all]

/-- All tokens. -/
def Tok.all : List Tok :=
  [.letMark, .cqMark, .outMark, .atomMark, .srcMark, .tgtMark, .boundMark,
    .zero, .eps, .char, .plus, .comp, .star] ++
  DigitKind.all.flatMap fun d => [.digit d false, .digit d true]

theorem Tok.mem_all (t : Tok) : t ∈ Tok.all := by
  cases t with
  | digit d b => cases d <;> cases b <;> simp [Tok.all, DigitKind.all]
  | _ => simp [Tok.all]

instance : Fintype Tok := ⟨Tok.all.toFinset, fun t => List.mem_toFinset.mpr (Tok.mem_all t)⟩

/-- The tokens that start a regular expression. -/
def Tok.isReg : Tok → Bool
  | .zero | .eps | .char | .plus | .comp | .star => true
  | _ => false

/-- The list starts with a digit. -/
def headDigit : List Tok → Bool
  | .digit _ _ :: _ => true
  | _ => false

/-! ## Binary numbers -/

/-- The binary digits of a natural number, most significant first, without leading zeros
(`0` is the single digit `0`). -/
def binDigits (n : ℕ) : List Bool :=
  if n < 2 then [n == 1] else binDigits (n / 2) ++ [n % 2 == 1]
termination_by n
decreasing_by omega

/-- The value of a list of binary digits read from an accumulator, most significant first. -/
def binVal (acc : ℕ) (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + b.toNat) acc

theorem binVal_binDigits (n : ℕ) : binVal 0 (binDigits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binDigits]
    split_ifs with h
    · interval_cases n <;> rfl
    · have key : ∀ (l : List Bool) (b : Bool), binVal 0 (l ++ [b]) = 2 * binVal 0 l + b.toNat :=
        fun l b => by simp [binVal]
      rw [key, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem size_eq_size_div_two {n : ℕ} (hn : n ≠ 0) : Nat.size n = Nat.size (n / 2) + 1 := by
  have h := Nat.bit_bodd_div2 n
  rw [← h, Nat.size_bit (by rw [h]; exact hn), Nat.div2_val]
  simp [Nat.bit_div_two]

theorem length_binDigits (n : ℕ) : (binDigits n).length = Problem.bits n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binDigits, Problem.bits]
    split_ifs with h
    · interval_cases n <;> simp
    · rw [List.length_append, ih (n / 2) (by omega), Problem.bits,
        size_eq_size_div_two (n := n) (by omega)]
      have : 0 < Nat.size (n / 2) := Nat.size_pos.mpr (by omega)
      simp only [List.length_singleton]
      omega

theorem binDigits_ne_nil (n : ℕ) : binDigits n ≠ [] := by
  intro h
  have := length_binDigits n
  rw [h, Problem.bits] at this
  have h2 := le_max_left 1 n.size
  simp only [List.length_nil] at this
  omega

/-! ## Serialization -/

/-- The digits of a number of kind `d`. -/
def numToks (d : DigitKind) (n : ℕ) : List Tok := (binDigits n).map (Tok.digit d)

/-- A regular expression in prefix (Polish) notation. -/
def regToks : RegularExpression ℕ → List Tok
  | .zero => [.zero]
  | .epsilon => [.eps]
  | .char a => .char :: numToks .charLetter a
  | .plus P Q => .plus :: (regToks P ++ regToks Q)
  | .comp P Q => .comp :: (regToks P ++ regToks Q)
  | .star P => .star :: regToks P

/-- An atom `x —L→ y`: its mark, its regular expression, then its source and target
variables, each after its own mark. -/
def atomToks (α : Problem.Atom) : List Tok :=
  .atomMark :: (regToks α.lang ++
    (.srcMark :: (numToks .srcVar α.src ++ (.tgtMark :: numToks .tgtVar α.tgt))))

/-- A list of numbers, each after the mark `m`. -/
def numsToks (m : Tok) (d : DigitKind) (ns : List ℕ) : List Tok :=
  ns.flatMap fun n => m :: numToks d n

/-- A CRPQ: its mark, its output variables (each after an `outMark`), then its atoms. -/
def crpqToks (γ : Problem.CRPQ) : List Tok :=
  .cqMark :: (numsToks .outMark .outVar γ.out ++ γ.atoms.flatMap atomToks)

/-- An instance: the letters of the alphabet in increasing order (each after a `letMark`),
the CRPQs of the query in order, then the bound `k` after a `boundMark`. -/
def instToks (I : Problem.Instance) : List Tok :=
  numsToks .letMark .letter (I.alphabet.sort (· ≤ ·)) ++
    (I.query.flatMap crpqToks ++ (.boundMark :: numToks .bound I.k))

/-! ## Parsing -/

/-- Reads a maximal run of digits as a binary number, from the accumulator `acc`. -/
def parseNum : ℕ → List Tok → ℕ × List Tok
  | acc, .digit _ b :: l => parseNum (2 * acc + b.toNat) l
  | acc, l => (acc, l)

/-- The value of the run of digits at the head of a list of tokens. -/
def numVal (l : List Tok) : ℕ := (parseNum 0 l).1

/-- Whether a token is a digit. -/
def Tok.isDigit : Tok → Bool
  | .digit _ _ => true
  | _ => false

/-- The number of digits at the head of a list of tokens. -/
def numLen (l : List Tok) : ℕ := (l.takeWhile Tok.isDigit).length

/-- One step of the reading of a regular expression in prefix notation: it returns the
expression and the number of tokens it spans, and calls `rec` on the lists of tokens where
its arguments start. A missing or unexpected token reads as `0`, spanning no token. -/
def regStep (rec : List Tok → Coding.Budget (RegularExpression ℕ × ℕ)) :
    List Tok → Coding.Budget (RegularExpression ℕ × ℕ)
  | .zero :: _ => pure (.zero, 1)
  | .eps :: _ => pure (.epsilon, 1)
  | .char :: l => pure (.char (numVal l), numLen l + 1)
  | .plus :: l => do
      let p ← rec l
      let r ← rec (l.drop p.2)
      pure (.plus p.1 r.1, p.2 + r.2 + 1)
  | .comp :: l => do
      let p ← rec l
      let r ← rec (l.drop p.2)
      pure (.comp p.1 r.1, p.2 + r.2 + 1)
  | .star :: l => do
      let p ← rec l
      pure (.star p.1, p.2 + 1)
  | _ => pure (.zero, 0)

/-- Reads the regular expression at the head of a list of tokens, on a budget. -/
def parseRegB : List Tok → Coding.Budget (RegularExpression ℕ × ℕ) :=
  Coding.Budget.fix regStep

/-- The regular expression at the head of a list of tokens, and the number of tokens it
spans, read with the budget `2 * l.length + 1`. The budget suffices on every list
(`parseRegB_run_isSome`), so the default `(0, 0)` is never used. -/
def readReg (l : List Tok) : RegularExpression ℕ × ℕ :=
  ((parseRegB l).run (2 * l.length + 1)).getD (.zero, 0)

/-- The `i`-th piece of the list `l` cut at the occurrences of the token `m` (empty if there
are fewer pieces). -/
def piece (m : Tok) (i : ℕ) (l : List Tok) : List Tok := (l.splitOn m).getD i []

/-- The numbers that follow the occurrences of the mark `m` in a list of tokens. -/
def parseNumList (m : Tok) (l : List Tok) : List ℕ := (l.splitOn m).tail.map numVal

/-- Reads an atom from the tokens that follow its mark: its regular expression before the
`srcMark`, its source between the `srcMark` and the `tgtMark`, its target after the
`tgtMark`. -/
def parseAtom (l : List Tok) : Problem.Atom :=
  ⟨numVal (piece .tgtMark 0 (piece .srcMark 1 l)), (readReg (piece .srcMark 0 l)).1,
    numVal (piece .tgtMark 1 (piece .srcMark 1 l))⟩

/-- Reads a CRPQ from the tokens that follow its mark: its output variables before its first
`atomMark`, then one atom after each `atomMark`. -/
def parseCQ (l : List Tok) : Problem.CRPQ :=
  ⟨parseNumList .outMark (piece .atomMark 0 l), (l.splitOn .atomMark).tail.map parseAtom⟩

/-- Reads an instance from its serialization: the part before the `boundMark` is cut at the
`cqMark`s, the first piece holding the letters of the alphabet and each other piece a CRPQ;
the bound follows the `boundMark`. -/
def parseInst (l : List Tok) : Problem.Instance :=
  ⟨(parseNumList .letMark (piece .cqMark 0 (piece .boundMark 0 l))).toFinset,
    ((piece .boundMark 0 l).splitOn .cqMark).tail.map parseCQ,
    numVal (piece .boundMark 1 l)⟩

/-! ## Parsing inverts serialization -/

theorem parseNum_nonDigit (acc : ℕ) (l : List Tok) (h : headDigit l = false) :
    parseNum acc l = (acc, l) := by
  match l, h with
  | [], _ => simp [parseNum]
  | t :: l, h =>
    cases t with
    | digit d b => simp [headDigit] at h
    | _ => simp [parseNum]

theorem parseNum_digits (d : DigitKind) (bs : List Bool) (acc : ℕ) (rest : List Tok)
    (h : headDigit rest = false) :
    parseNum acc (bs.map (Tok.digit d) ++ rest) = (binVal acc bs, rest) := by
  induction bs generalizing acc with
  | nil => simpa [binVal] using parseNum_nonDigit acc rest h
  | cons b bs ih => simp only [List.map_cons, List.cons_append, parseNum, ih, binVal,
      List.foldl_cons]

theorem parseNum_numToks (d : DigitKind) (n : ℕ) (rest : List Tok)
    (h : headDigit rest = false) : parseNum 0 (numToks d n ++ rest) = (n, rest) := by
  rw [numToks, parseNum_digits d _ 0 rest h, binVal_binDigits]

theorem numVal_numToks_append (d : DigitKind) (n : ℕ) (rest : List Tok)
    (h : headDigit rest = false) : numVal (numToks d n ++ rest) = n := by
  rw [numVal, parseNum_numToks d n rest h]

theorem numVal_numToks (d : DigitKind) (n : ℕ) : numVal (numToks d n) = n := by
  simpa using numVal_numToks_append d n [] rfl

theorem length_numToks (d : DigitKind) (n : ℕ) : (numToks d n).length = Problem.bits n := by
  simp [numToks, length_binDigits]

theorem numLen_numToks (d : DigitKind) (n : ℕ) (rest : List Tok)
    (h : headDigit rest = false) : numLen (numToks d n ++ rest) = Problem.bits n := by
  rw [numLen, ← length_numToks d n, numToks]
  have h' : rest.takeWhile Tok.isDigit = [] := by
    match rest, h with
    | [], _ => rfl
    | t :: l, h => cases t <;> simp_all [headDigit, Tok.isDigit]
  generalize binDigits n = bs
  induction bs with
  | nil => simp [h']
  | cons b bs ih => simp [List.takeWhile_cons, Tok.isDigit, ih]

theorem length_regToks (r : RegularExpression ℕ) : (regToks r).length = Problem.regSize r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char a => simp [regToks, Problem.regSize, length_numToks]; omega
  | plus P Q ihP ihQ => simp [regToks, Problem.regSize, ihP, ihQ]; omega
  | comp P Q ihP ihQ => simp [regToks, Problem.regSize, ihP, ihQ]; omega
  | star P ih => simp [regToks, Problem.regSize, ih]; omega

theorem regToks_head (r : RegularExpression ℕ) :
    ∃ t l, regToks r = t :: l ∧ t.isReg = true := by
  cases r <;> exact ⟨_, _, rfl, rfl⟩

theorem headDigit_regToks_append (r : RegularExpression ℕ) (rest : List Tok) :
    headDigit (regToks r ++ rest) = false := by
  obtain ⟨t, l, h, ht⟩ := regToks_head r
  rw [h]
  cases t <;> simp_all [headDigit, Tok.isReg]

open Coding.Budget in
/-- With a budget at least the number of its tokens, and at most the depth bound `k`, the
reading of a serialized regular expression succeeds, returns it with its number of tokens,
and spends at most that number of units. -/
theorem fixAux_regStep_regToks (r : RegularExpression ℕ) (rest : List Tok)
    (h : headDigit rest = false) (k n : ℕ) (hn : (regToks r).length ≤ n) (hk : n ≤ k) :
    ∃ m, n - (regToks r).length ≤ m ∧ m ≤ n ∧
      (fixAux regStep k (regToks r ++ rest)).raw n =
        some ((r, (regToks r).length), m) := by
  induction r generalizing rest k n with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [regToks] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨n, by simp [regToks], by omega, rfl⟩
  | epsilon =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [regToks] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨n, by simp [regToks], by omega, rfl⟩
  | char a =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [regToks] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨n, by simp only [regToks, List.length_cons]; omega, by omega, ?_⟩
    rw [raw_fixAux_succ]
    simp only [regToks, List.cons_append, regStep.eq_3, numVal_numToks_append _ _ _ h,
      numLen_numToks _ _ _ h, length_numToks, List.length_cons]
    rfl
  | plus P Q ihP ihQ =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [regToks] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [regToks, List.length_cons, List.length_append] at hn ⊢
    obtain ⟨m1, hm1, hm1', e1⟩ := ihP (regToks Q ++ rest) (headDigit_regToks_append Q rest) k n
      (by omega) (by omega)
    obtain ⟨m2, hm2, hm2', e2⟩ := ihQ rest h k m1 (by omega) (by omega)
    refine ⟨m2, by omega, by omega, ?_⟩
    rw [raw_fixAux_succ]
    simp only [List.cons_append, List.append_assoc, regStep.eq_4, raw_bind, e1, List.drop_left,
      e2]
    rfl
  | comp P Q ihP ihQ =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [regToks] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [regToks, List.length_cons, List.length_append] at hn ⊢
    obtain ⟨m1, hm1, hm1', e1⟩ := ihP (regToks Q ++ rest) (headDigit_regToks_append Q rest) k n
      (by omega) (by omega)
    obtain ⟨m2, hm2, hm2', e2⟩ := ihQ rest h k m1 (by omega) (by omega)
    refine ⟨m2, by omega, by omega, ?_⟩
    rw [raw_fixAux_succ]
    simp only [List.cons_append, List.append_assoc, regStep.eq_5, raw_bind, e1, List.drop_left,
      e2]
    rfl
  | star P ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [regToks] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [regToks, List.length_cons] at hn ⊢
    obtain ⟨m1, hm1, hm1', e1⟩ := ih rest h k n (by omega) (by omega)
    refine ⟨m1, by omega, by omega, ?_⟩
    rw [raw_fixAux_succ]
    simp only [List.cons_append, regStep.eq_6, raw_bind, e1]
    rfl

theorem readReg_regToks (r : RegularExpression ℕ) (rest : List Tok)
    (h : headDigit rest = false) : readReg (regToks r ++ rest) = (r, (regToks r).length) := by
  obtain ⟨m, -, -, e⟩ := fixAux_regStep_regToks r rest h (2 * (regToks r ++ rest).length + 1)
    (2 * (regToks r ++ rest).length + 1) (by simp; omega) le_rfl
  simp only [readReg, parseRegB, Coding.Budget.run, Coding.Budget.raw_fix, e, Option.map_some,
    Option.getD_some]

open Coding.Budget in
/-- On any list of tokens `l`, with a budget at least `2 * l.length + 1` and at most the depth
bound `k`, the reading of a regular expression succeeds; it spans `c ≤ l.length` tokens and
spends at most `2 * c + 1` units. -/
theorem fixAux_regStep_some (N : ℕ) : ∀ (l : List Tok), l.length ≤ N → ∀ k n,
    2 * l.length + 1 ≤ n → n ≤ k → ∃ e c m, c ≤ l.length ∧ n - (2 * c + 1) ≤ m ∧ m ≤ n ∧
      (fixAux regStep k l).raw n = some ((e, c), m) := by
  induction N with
  | zero =>
    intro l hl k n hn hk
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨_, 0, n, by simp, by omega, by omega, rfl⟩
  | succ N ih =>
    intro l hl k n hn hk
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [raw_fixAux_succ]
    match l with
    | [] => exact ⟨_, 0, n, by simp, by omega, by omega, rfl⟩
    | t :: l =>
      simp only [List.length_cons] at hl hn
      have hbin : ∀ (mk : RegularExpression ℕ → RegularExpression ℕ → RegularExpression ℕ),
          ∃ e c m, c ≤ l.length + 1 ∧ n + 1 - (2 * c + 1) ≤ m ∧ m ≤ n + 1 ∧
            (do
              let p ← fixAux regStep k l
              let r ← fixAux regStep k (l.drop p.2)
              pure (mk p.1 r.1, p.2 + r.2 + 1) : Coding.Budget _).raw n = some ((e, c), m) := by
        intro mk
        obtain ⟨e1, c1, m1, hc1, hm1, hm1', h1⟩ := ih l (by omega) k n (by omega) (by omega)
        obtain ⟨e2, c2, m2, hc2, hm2, hm2', h2⟩ := ih (l.drop c1) (by simp; omega) k m1
          (by simp; omega) (by omega)
        simp only [List.length_drop] at hc2
        refine ⟨mk e1 e2, c1 + c2 + 1, m2, by omega, by omega, by omega, ?_⟩
        simp only [raw_bind, h1, h2]
        rfl
      cases t with
      | zero => exact ⟨_, 1, n, by simp, by omega, by omega, rfl⟩
      | eps => exact ⟨_, 1, n, by simp, by omega, by omega, rfl⟩
      | char =>
        have : numLen l ≤ l.length := (List.takeWhile_sublist _).length_le
        exact ⟨_, numLen l + 1, n, by simp; omega, by omega, by omega, rfl⟩
      | plus => exact hbin _
      | comp => exact hbin _
      | star =>
        obtain ⟨e1, c1, m1, hc1, hm1, hm1', h1⟩ := ih l (by omega) k n (by omega) (by omega)
        refine ⟨.star e1, c1 + 1, m1, by simp; omega, by omega, by omega, ?_⟩
        simp only [regStep.eq_6, raw_bind, h1]
        rfl
      | letMark | cqMark | outMark | atomMark | srcMark | tgtMark | boundMark | digit _ _ =>
        exact ⟨_, 0, n, by simp, by omega, by omega, rfl⟩

/-- The budget of `readReg` suffices on every list of tokens: its default value is never
used. -/
theorem parseRegB_run_isSome (l : List Tok) :
    ((parseRegB l).run (2 * l.length + 1)).isSome := by
  obtain ⟨e, c, m, -, -, -, h⟩ := fixAux_regStep_some l.length l le_rfl
    (2 * l.length + 1) (2 * l.length + 1) le_rfl le_rfl
  simp only [parseRegB, Coding.Budget.run, Coding.Budget.raw_fix, h, Option.map_some,
    Option.isSome_some]

/-! ### Cutting at marks -/

theorem head_flatMap {α : Type} (g : α → List Tok) (m : Tok) (hg : ∀ x, ∃ l, g x = m :: l)
    (xs : List α) (rest : List Tok) (P : List Tok → Prop) (h1 : P rest)
    (h2 : ∀ l, P (m :: l)) : P (xs.flatMap g ++ rest) := by
  cases xs with
  | nil => simpa using h1
  | cons x xs =>
    obtain ⟨l, hl⟩ := hg x
    simp only [List.flatMap_cons, hl, List.cons_append, List.append_assoc]
    exact h2 _

theorem atomToks_cons (α : Problem.Atom) : ∃ l, atomToks α = .atomMark :: l := ⟨_, rfl⟩

theorem crpqToks_cons (γ : Problem.CRPQ) : ∃ l, crpqToks γ = .cqMark :: l := ⟨_, rfl⟩

theorem intercalate_flatMap {α : Type} (m : Tok) (g : α → List Tok) (xs : List α) :
    ∀ h : List Tok, [m].intercalate (h :: xs.map g) = h ++ xs.flatMap (fun x => m :: g x) := by
  induction xs with
  | nil => intro h; simp
  | cons x xs ih =>
    intro h
    rw [List.map_cons, List.intercalate_cons_cons, ih]
    simp

theorem splitOn_flatMap {α : Type} (m : Tok) (g : α → List Tok) (xs : List α) (h : List Tok)
    (hh : m ∉ h) (hg : ∀ x ∈ xs, m ∉ g x) :
    (h ++ xs.flatMap (fun x => m :: g x)).splitOn m = h :: xs.map g := by
  rw [← intercalate_flatMap]
  apply List.splitOn_intercalate
  · intro l hl
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨x, hx, rfl⟩
    · exact hh
    · exact hg x hx
  · simp

theorem splitOn_two (m : Tok) (a b : List Tok) (ha : m ∉ a) (hb : m ∉ b) :
    (a ++ m :: b).splitOn m = [a, b] := by
  have := splitOn_flatMap m id [b] a ha (by simpa using hb)
  simpa using this

/-- The rank of a token: a mark has a higher rank than every token of the pieces it
separates. -/
def Tok.rank : Tok → ℕ
  | .boundMark => 6
  | .cqMark => 5
  | .atomMark => 4
  | .outMark => 3
  | .letMark => 3
  | .srcMark => 2
  | .tgtMark => 1
  | _ => 0

theorem notMem_of_rank {m : Tok} {l : List Tok} (h : ∀ t ∈ l, t.rank < m.rank) : m ∉ l :=
  fun hm => lt_irrefl _ (h m hm)

theorem rank_numToks {d : DigitKind} {n : ℕ} {t : Tok} (h : t ∈ numToks d n) : t.rank = 0 := by
  simp only [numToks, List.mem_map] at h
  obtain ⟨b, -, rfl⟩ := h
  rfl

theorem rank_regToks (r : RegularExpression ℕ) {t : Tok} (h : t ∈ regToks r) : t.rank = 0 := by
  induction r with
  | zero => simp [regToks] at h; subst h; rfl
  | epsilon => simp [regToks] at h; subst h; rfl
  | char a =>
    simp only [regToks, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact rank_numToks h
  | plus P Q ihP ihQ =>
    simp only [regToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rfl
    · exact ihP h
    · exact ihQ h
  | comp P Q ihP ihQ =>
    simp only [regToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rfl
    · exact ihP h
    · exact ihQ h
  | star P ih =>
    simp only [regToks, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih h

/-- The tokens of an atom after its mark. -/
def atomBody (α : Problem.Atom) : List Tok :=
  regToks α.lang ++ (.srcMark :: (numToks .srcVar α.src ++ (.tgtMark :: numToks .tgtVar α.tgt)))

theorem atomToks_eq (α : Problem.Atom) : atomToks α = .atomMark :: atomBody α := rfl

/-- The tokens of a CRPQ after its mark. -/
def crpqBody (γ : Problem.CRPQ) : List Tok :=
  numsToks .outMark .outVar γ.out ++ γ.atoms.flatMap fun α => .atomMark :: atomBody α

theorem crpqToks_eq (γ : Problem.CRPQ) : crpqToks γ = .cqMark :: crpqBody γ := rfl

theorem rank_numsToks {m : Tok} {d : DigitKind} {ns : List ℕ} {t : Tok}
    (h : t ∈ numsToks m d ns) : t.rank ≤ m.rank := by
  simp only [numsToks, List.mem_flatMap, List.mem_cons] at h
  obtain ⟨n, -, rfl | h⟩ := h
  · exact le_rfl
  · rw [rank_numToks h]; exact Nat.zero_le _

theorem rank_atomBody {α : Problem.Atom} {t : Tok} (h : t ∈ atomBody α) : t.rank ≤ 2 := by
  simp only [atomBody, List.mem_append, List.mem_cons] at h
  rcases h with h | rfl | h | rfl | h
  · rw [rank_regToks _ h]; omega
  · rfl
  · rw [rank_numToks h]; omega
  · decide
  · rw [rank_numToks h]; omega

theorem rank_crpqBody {γ : Problem.CRPQ} {t : Tok} (h : t ∈ crpqBody γ) : t.rank ≤ 4 := by
  simp only [crpqBody, List.mem_append, List.mem_flatMap, List.mem_cons] at h
  rcases h with h | ⟨α, -, rfl | h⟩
  · exact (rank_numsToks h).trans (by decide)
  · rfl
  · exact (rank_atomBody h).trans (by omega)

theorem parseNumList_numsToks (m : Tok) (d : DigitKind) (ns : List ℕ) (hm : 0 < m.rank) :
    parseNumList m (numsToks m d ns) = ns := by
  have := splitOn_flatMap m (numToks d) ns [] (by simp)
    (fun x _ => notMem_of_rank fun t ht => by rw [rank_numToks ht]; exact hm)
  rw [List.nil_append] at this
  rw [parseNumList, numsToks, this, List.tail_cons, List.map_map]
  conv_rhs => rw [← List.map_id ns]
  exact List.map_congr_left fun n _ => numVal_numToks d n

theorem parseAtom_atomBody (α : Problem.Atom) : parseAtom (atomBody α) = α := by
  have h1 : (atomBody α).splitOn .srcMark =
      [regToks α.lang, numToks .srcVar α.src ++ (.tgtMark :: numToks .tgtVar α.tgt)] := by
    apply splitOn_two
    · exact notMem_of_rank fun t ht => by rw [rank_regToks _ ht]; decide
    · exact notMem_of_rank fun t ht => by
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with ht | rfl | ht
        · rw [rank_numToks ht]; decide
        · decide
        · rw [rank_numToks ht]; decide
  have h2 : (numToks .srcVar α.src ++ (.tgtMark :: numToks .tgtVar α.tgt)).splitOn .tgtMark =
      [numToks .srcVar α.src, numToks .tgtVar α.tgt] := by
    apply splitOn_two
    · exact notMem_of_rank fun t ht => by rw [rank_numToks ht]; decide
    · exact notMem_of_rank fun t ht => by rw [rank_numToks ht]; decide
  have h3 := readReg_regToks α.lang [] rfl
  rw [List.append_nil] at h3
  simp only [parseAtom, piece, h1, h2, List.getD_cons_zero, List.getD_cons_succ, h3,
    numVal_numToks]

theorem parseCQ_crpqBody (γ : Problem.CRPQ) : parseCQ (crpqBody γ) = γ := by
  have h1 : (crpqBody γ).splitOn .atomMark =
      numsToks .outMark .outVar γ.out :: γ.atoms.map atomBody := by
    apply splitOn_flatMap
    · exact notMem_of_rank fun t ht => (rank_numsToks ht).trans_lt (by decide)
    · exact fun α _ => notMem_of_rank fun t ht => (rank_atomBody ht).trans_lt (by decide)
  have h2 : γ.atoms.map (parseAtom ∘ atomBody) = γ.atoms := by
    conv_rhs => rw [← List.map_id γ.atoms]
    exact List.map_congr_left fun α _ => parseAtom_atomBody α
  simp only [parseCQ, piece, h1, List.getD_cons_zero, List.tail_cons,
    parseNumList_numsToks _ _ _ (by decide : 0 < Tok.rank .outMark), List.map_map, h2]

theorem parseInst_instToks (I : Problem.Instance) : parseInst (instToks I) = I := by
  have hb : instToks I = (numsToks .letMark .letter (I.alphabet.sort (· ≤ ·)) ++
      I.query.flatMap fun γ => .cqMark :: crpqBody γ) ++ (.boundMark :: numToks .bound I.k) := by
    simp only [instToks, List.append_assoc]
    rfl
  have h1 : (instToks I).splitOn .boundMark =
      [numsToks .letMark .letter (I.alphabet.sort (· ≤ ·)) ++
        I.query.flatMap fun γ => .cqMark :: crpqBody γ, numToks .bound I.k] := by
    rw [hb]
    apply splitOn_two
    · refine notMem_of_rank fun t ht => ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at ht
      rcases ht with ht | ⟨γ, -, rfl | ht⟩
      · exact (rank_numsToks ht).trans_lt (by decide)
      · decide
      · exact (rank_crpqBody ht).trans_lt (by decide)
    · exact notMem_of_rank fun t ht => by rw [rank_numToks ht]; decide
  have h2 : (numsToks .letMark .letter (I.alphabet.sort (· ≤ ·)) ++
        I.query.flatMap fun γ => .cqMark :: crpqBody γ).splitOn .cqMark =
      numsToks .letMark .letter (I.alphabet.sort (· ≤ ·)) :: I.query.map crpqBody := by
    apply splitOn_flatMap
    · exact notMem_of_rank fun t ht => (rank_numsToks ht).trans_lt (by decide)
    · exact fun γ _ => notMem_of_rank fun t ht => (rank_crpqBody ht).trans_lt (by decide)
  have h3 : I.query.map (parseCQ ∘ crpqBody) = I.query := by
    conv_rhs => rw [← List.map_id I.query]
    exact List.map_congr_left fun γ _ => parseCQ_crpqBody γ
  simp only [parseInst, piece, h1, h2, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
    parseNumList_numsToks _ _ _ (by decide : 0 < Tok.rank .letMark), List.map_map, h3,
    numVal_numToks, Finset.sort_toFinset]

/-! ## Length of the serialization -/

theorem length_numsToks (m : Tok) (d : DigitKind) (ns : List ℕ) :
    (numsToks m d ns).length = ns.length + (ns.map Problem.bits).sum := by
  induction ns with
  | nil => simp [numsToks]
  | cons n ns ih =>
    simp only [numsToks] at ih
    simp only [numsToks, List.flatMap_cons, List.length_append, List.length_cons,
      length_numToks, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem length_le_bits_sum (ns : List ℕ) : ns.length ≤ (ns.map Problem.bits).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have : 1 ≤ Problem.bits n := le_max_left _ _
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem length_atomToks (α : Problem.Atom) :
    (atomToks α).length = 3 + Problem.atomSize α := by
  simp only [atomToks, List.length_cons, List.length_append, length_regToks, length_numToks,
    Problem.atomSize]
  omega

theorem atomSize_ge (α : Problem.Atom) : 3 ≤ Problem.atomSize α := by
  have h1 : 1 ≤ Problem.bits α.src := le_max_left _ _
  have h2 : 1 ≤ Problem.bits α.tgt := le_max_left _ _
  have h3 : 1 ≤ Problem.regSize α.lang := by cases α.lang <;> simp [Problem.regSize] <;> omega
  simp only [Problem.atomSize]
  omega

theorem length_atoms_bounds (as : List Problem.Atom) :
    (as.map Problem.atomSize).sum ≤ (as.flatMap atomToks).length ∧
      (as.flatMap atomToks).length ≤ 2 * (as.map Problem.atomSize).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have := atomSize_ge a
    simp only [List.flatMap_cons, List.length_append, length_atomToks, List.map_cons,
      List.sum_cons]
    omega

theorem length_crpq_bounds (γ : Problem.CRPQ) :
    Problem.crpqSize γ ≤ (crpqToks γ).length ∧
      (crpqToks γ).length ≤ 2 * Problem.crpqSize γ := by
  have h1 := length_atoms_bounds γ.atoms
  have h2 := length_le_bits_sum γ.out
  simp only [crpqToks, List.length_cons, List.length_append, length_numsToks,
    Problem.crpqSize]
  omega

theorem length_crpqs_bounds (cs : List Problem.CRPQ) :
    (cs.map Problem.crpqSize).sum ≤ (cs.flatMap crpqToks).length ∧
      (cs.flatMap crpqToks).length ≤ 2 * (cs.map Problem.crpqSize).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := length_crpq_bounds c
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

theorem sum_sort_bits (A : Finset ℕ) :
    ((A.sort (· ≤ ·)).map Problem.bits).sum = ∑ a ∈ A, Problem.bits a := by
  rw [← Finset.sum_map_toList, ((Finset.sort_perm_toList A _).map Problem.bits).sum_eq]

theorem length_instToks_bounds (I : Problem.Instance) :
    Problem.size I ≤ (instToks I).length ∧ (instToks I).length ≤ 2 * Problem.size I := by
  have h1 := length_crpqs_bounds I.query
  have h2 := length_le_bits_sum (I.alphabet.sort (· ≤ ·))
  have h3 : 1 ≤ Problem.bits I.k := le_max_left _ _
  simp only [instToks, List.length_append, List.length_cons, length_numsToks, length_numToks,
    sum_sort_bits, Problem.size] at h2 ⊢
  omega

/-! ## The vocabulary -/

/-- The relation symbols: one unary symbol per token, the order of positions, and the
subterm relation of regular expressions. -/
inductive Rel : ℕ → Type
  /-- `tok t x`: the position `x` carries the token `t`. -/
  | tok (t : Tok) : Rel 1
  /-- `lt x y`: the position `x` comes before the position `y`. -/
  | lt : Rel 2
  /-- `sub x y`: the regular expression starting at the position `x` ends at the position
  `y`. -/
  | sub : Rel 2

/-- The vocabulary of serialized instances (the same for both problems). -/
def L (_q : Problem.Param) : FirstOrder.Language := ⟨fun _ => Empty, Rel⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

open FirstOrder Language Structure DescriptiveComplexity

section Vocabulary

variable (q : Problem.Param)

/-- The symbol `tok t`. -/
def tokR (t : Tok) : (L q).Relations 1 := Rel.tok t

/-- The symbol `lt`. -/
def ltR : (L q).Relations 2 := Rel.lt

/-- The symbol `sub`. -/
def subR : (L q).Relations 2 := Rel.sub

end Vocabulary

/-! ## The encoding -/

/-- The number of tokens of the regular expression at the head of a list of tokens. -/
def termLen (l : List Tok) : ℕ := (readReg l).2

/-- The relations of the structure of the word `w`, whose universe is its set of
positions. -/
def wordRel (w : List Tok) : ∀ {n}, Rel n → (Fin n → Fin w.length) → Bool
  | _, .tok t, x => w.get (x 0) == t
  | _, .lt, x => decide (x 0 < x 1)
  | _, .sub, x => (w.get (x 0)).isReg && ((x 1 : ℕ) + 1 == (x 0 : ℕ) + termLen (w.drop (x 0)))

/-- The encoding of an instance: the structure of the word `instToks I`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ I := Fin (instToks I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R x := wordRel (instToks I) R x
  card_le := Encoding.linear_bound (c := 2) fun I => by
    have := (length_instToks_bounds I).2
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    have := (length_instToks_bounds I).1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## The problem -/

section Problem

variable (q : Problem.Param)

/-- The structure `A` is the word `w`: `lt` orders its elements as the positions of `w`, and
each element carries exactly the token of its position. -/
def IsWord (A : Type) [(L q).Structure A] (w : List Tok) : Prop :=
  ∃ e : A ≃ Fin w.length, (∀ a b, RelMap (ltR q) ![a, b] ↔ e a < e b) ∧
    ∀ a t, RelMap (tokR q t) ![a] ↔ w.get (e a) = t

theorem IsWord.iso {A B : Type} [(L q).Structure A] [(L q).Structure B] (f : A ≃[L q] B)
    {w : List Tok} (h : IsWord q A w) : IsWord q B w := by
  obtain ⟨e, hlt, htok⟩ := h
  refine ⟨f.toEquiv.symm.trans e, fun a b => ?_, fun a t => ?_⟩
  · have := relMap_equiv₂ f.symm (ltR q) a b
    rw [this, hlt]
    rfl
  · have := relMap_equiv₁ f.symm (tokR q t) a
    rw [this, htok]
    rfl

theorem fin_orderEquiv_eq {n m : ℕ} (σ : Fin n ≃ Fin m) (h : ∀ a b, a < b ↔ σ a < σ b)
    (a : Fin n) : (σ a : ℕ) = a := by
  let o : Fin n ≃o Fin m := ⟨σ, fun {a b} => by
    rw [← not_lt, ← not_lt, ← h]⟩
  exact Fin.coe_orderIso_apply o a

theorem IsWord.unique {A : Type} [(L q).Structure A] {w w' : List Tok} (h : IsWord q A w)
    (h' : IsWord q A w') : w = w' := by
  obtain ⟨e, hlt, htok⟩ := h
  obtain ⟨e', hlt', htok'⟩ := h'
  have hσ : ∀ p, ((e.symm.trans e') p : ℕ) = p := fun p =>
    fin_orderEquiv_eq (e.symm.trans e') (fun a b => by
      simp only [Equiv.trans_apply]
      rw [← hlt', hlt]
      simp) p
  have hlen : w.length = w'.length := by
    simpa using Fintype.card_congr (e.symm.trans e')
  apply List.ext_getElem hlen
  intro i hi hi'
  have h1 := (htok (e.symm ⟨i, hi⟩) (w.get ⟨i, hi⟩)).mpr (by simp)
  have h2 := (htok' (e.symm ⟨i, hi⟩) (w.get ⟨i, hi⟩)).mp h1
  have h3 := hσ ⟨i, hi⟩
  simp only [Equiv.trans_apply] at h3
  have h4 : w'[i] = w[i] := by simpa [List.get_eq_getElem, h3] using h2
  exact h4.symm

/-- The minimization problem on finite structures: the structure is a word whose instance
(read by `parseInst`) is a yes-instance. -/
def problem : DecisionProblem (L q) where
  Holds A _ := ∃ w, IsWord q A w ∧ Problem.IsYes q (parseInst w)
  iso_invariant f := ⟨fun ⟨w, hw, hy⟩ => ⟨w, hw.iso q f, hy⟩,
    fun ⟨w, hw, hy⟩ => ⟨w, hw.iso q f.symm, hy⟩⟩

theorem problem_iff_of_isWord {A : Type} [(L q).Structure A] {w : List Tok}
    (h : IsWord q A w) : problem q A ↔ Problem.IsYes q (parseInst w) :=
  ⟨fun ⟨_, hw', hy⟩ => (h.unique q hw') ▸ hy, fun hy => ⟨w, h, hy⟩⟩

theorem isWord_encoding (I : Problem.Instance) :
    IsWord q ((encoding q).Univ I) (instToks I) :=
  ⟨Equiv.refl _, fun (a b : Fin (instToks I).length) => by
    change decide (a < b) = true ↔ a < b
    exact decide_eq_true_iff, fun a t => by
    change ((instToks I).get a == t) = true ↔ (instToks I).get a = t
    exact beq_iff_eq⟩

end Problem

/-! ## Well-formedness -/

/-- Allowed successions of tokens in a serialized instance. -/
def follows : Tok → Tok → Bool
  | .letMark, .digit .letter _ => true
  | .digit .letter _, .digit .letter _ => true
  | .digit .letter _, .letMark | .digit .letter _, .cqMark | .digit .letter _, .boundMark => true
  | .cqMark, .outMark | .cqMark, .atomMark | .cqMark, .cqMark | .cqMark, .boundMark => true
  | .outMark, .digit .outVar _ => true
  | .digit .outVar _, .digit .outVar _ => true
  | .digit .outVar _, .outMark | .digit .outVar _, .atomMark | .digit .outVar _, .cqMark
  | .digit .outVar _, .boundMark => true
  | .atomMark, t | .plus, t | .comp, t | .star, t => t.isReg
  | .zero, t | .eps, t => t.isReg || t == .srcMark
  | .char, .digit .charLetter _ => true
  | .digit .charLetter _, .digit .charLetter _ => true
  | .digit .charLetter _, t => t.isReg || t == .srcMark
  | .srcMark, .digit .srcVar _ => true
  | .digit .srcVar _, .digit .srcVar _ => true
  | .digit .srcVar _, .tgtMark => true
  | .tgtMark, .digit .tgtVar _ => true
  | .digit .tgtVar _, .digit .tgtVar _ => true
  | .digit .tgtVar _, .atomMark | .digit .tgtVar _, .cqMark | .digit .tgtVar _, .boundMark => true
  | .boundMark, .digit .bound _ => true
  | .digit .bound _, .digit .bound _ => true
  | _, _ => false

section Formulas

variable (q : Problem.Param)

/-- `y` is the successor of `x`. -/
noncomputable def succF {α : Type} (x y : α) : (L q).Formula α :=
  fo%[x, y] (ltR q)(x, y) ∧ ¬ ∃ z, (ltR q)(x, z) ∧ (ltR q)(z, y)

/-- `x` is the first position. -/
noncomputable def firstF {α : Type} (x : α) : (L q).Formula α :=
  fo%[x] ¬ ∃ z, (ltR q)(z, x)

/-- `x` is the last position. -/
noncomputable def lastF {α : Type} (x : α) : (L q).Formula α :=
  fo%[x] ¬ ∃ z, (ltR q)(x, z)

/-- `x` starts a regular expression. -/
noncomputable def regF {α : Type} (x : α) : (L q).Formula α :=
  fo%[x] ⋁ t : {t : Tok // t.isReg = true}, (tokR q t.1)(x)

/-- `x` carries a digit of kind `d`. -/
noncomputable def digitF (d : DigitKind) {α : Type} (x : α) : (L q).Formula α :=
  fo%[x] ⋁ b : Bool, (tokR q (.digit d b))(x)

/-- The universe is nonempty. -/
noncomputable def wfNonempty : (L q).Sentence := fo% ∃ x, x ≐ x

/-- `lt` is irreflexive. -/
noncomputable def wfIrrefl : (L q).Sentence := fo% ∀ x, ¬ (ltR q)(x, x)

/-- `lt` is transitive. -/
noncomputable def wfTrans : (L q).Sentence :=
  fo% ∀ x y z, (ltR q)(x, y) ∧ (ltR q)(y, z) → (ltR q)(x, z)

/-- `lt` is total. -/
noncomputable def wfTotal : (L q).Sentence :=
  fo% ∀ x y, (ltR q)(x, y) ∨ x ≐ y ∨ (ltR q)(y, x)

/-- Every position carries exactly one token. -/
noncomputable def wfOneTok : (L q).Sentence :=
  fo% ∀ x, ⋁ t : Tok, ((tokR q t)(x) ∧ ⋀ t' : {t' : Tok // t' ≠ t}, ¬ (tokR q t'.1)(x))

/-- The first token starts a letter, a CRPQ or the bound. -/
noncomputable def wfFirst : (L q).Sentence :=
  fo% ∀ x, (firstF q)⟨x⟩ →
    (tokR q .letMark)(x) ∨ (tokR q .cqMark)(x) ∨ (tokR q .boundMark)(x)

/-- The last token is a digit of the bound. -/
noncomputable def wfLast : (L q).Sentence :=
  fo% ∀ x, (lastF q)⟨x⟩ → (digitF q .bound)⟨x⟩

/-- Consecutive tokens are allowed to follow each other. -/
noncomputable def wfFollows : (L q).Sentence :=
  fo% ∀ x y, (succF q)⟨x, y⟩ →
    ⋁ p : {p : Tok × Tok // follows p.1 p.2 = true}, ((tokR q p.1.1)(x) ∧ (tokR q p.1.2)(y))

/-- `sub` only relates positions that start a regular expression. -/
noncomputable def wfSubDom : (L q).Sentence :=
  fo% ∀ x y, (subR q)(x, y) → (regF q)⟨x⟩

/-- Every regular expression ends at exactly one position. -/
noncomputable def wfSubFun : (L q).Sentence :=
  fo% ∀ x, (regF q)⟨x⟩ → ∃ y, (subR q)(x, y) ∧ ∀ z, (subR q)(x, z) → z ≐ y

/-- The expressions `0` and `ε` consist of one token. -/
noncomputable def wfSubLeaf : (L q).Sentence :=
  fo% ∀ x y, (tokR q .zero)(x) ∨ (tokR q .eps)(x) → ((subR q)(x, y) ↔ x ≐ y)

/-- A letter expression ends with the last digit of its letter. -/
noncomputable def wfSubChar : (L q).Sentence :=
  fo% ∀ x y, (tokR q .char)(x) → ((subR q)(x, y) ↔
    (ltR q)(x, y) ∧ (∀ z, (ltR q)(x, z) ∧ ¬ (ltR q)(y, z) → (digitF q .charLetter)⟨z⟩) ∧
      ∀ z, (succF q)⟨y, z⟩ → ¬ (digitF q .charLetter)⟨z⟩)

/-- A star expression ends where its argument, which follows its token, ends. -/
noncomputable def wfSubStar : (L q).Sentence :=
  fo% ∀ x y, (tokR q .star)(x) → ((subR q)(x, y) ↔ ∃ u, (succF q)⟨x, u⟩ ∧ (subR q)(u, y))

/-- A union or concatenation ends where its second argument ends; the first argument follows
its token, the second follows the first. -/
noncomputable def wfSubBin : (L q).Sentence :=
  fo% ∀ x y, (tokR q .plus)(x) ∨ (tokR q .comp)(x) → ((subR q)(x, y) ↔
    ∃ u e v, (succF q)⟨x, u⟩ ∧ (subR q)(u, e) ∧ (succF q)⟨e, v⟩ ∧ (subR q)(v, y))

/-- The regular expression of an atom, which follows its mark, is followed by the mark of its
source variable. -/
noncomputable def wfAtom : (L q).Sentence :=
  fo% ∀ x u e, (tokR q .atomMark)(x) ∧ (succF q)⟨x, u⟩ ∧ (subR q)(u, e) →
    ∃ z, (succF q)⟨e, z⟩ ∧ (tokR q .srcMark)(z)

end Formulas

/-- The well-formedness condition: the structure is (up to isomorphism) a serialized
instance, with `sub` its subterm relation. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  wfNonempty q ⊓ wfIrrefl q ⊓ wfTrans q ⊓ wfTotal q ⊓ wfOneTok q ⊓ wfFirst q ⊓ wfLast q ⊓
    wfFollows q ⊓ wfSubDom q ⊓ wfSubFun q ⊓ wfSubLeaf q ⊓ wfSubChar q ⊓ wfSubStar q ⊓
    wfSubBin q ⊓ wfAtom q

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ## Words -/

/-- The structure of a word on its positions. -/
@[reducible] def wordStr (q : Problem.Param) (w : List Tok) : (L q).Structure (Fin w.length) where
  funMap f := isEmptyElim f
  RelMap R x := wordRel w R x = true

@[simp] theorem cons_two {α : Type} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → α) 2 = c := rfl

section Word

variable (q : Problem.Param) (w : List Tok)

theorem word_lt (a b : Fin w.length) :
    @RelMap (L q) _ (wordStr q w) 2 (ltR q) ![a, b] ↔ a < b := by
  change decide (a < b) = true ↔ a < b
  exact decide_eq_true_iff

theorem word_tok (t : Tok) (a : Fin w.length) :
    @RelMap (L q) _ (wordStr q w) 1 (tokR q t) ![a] ↔ w[a] = t := by
  change (w.get a == t) = true ↔ _
  simp

theorem word_sub (a b : Fin w.length) :
    @RelMap (L q) _ (wordStr q w) 2 (subR q) ![a, b] ↔
      w[a].isReg = true ∧ (b : ℕ) + 1 = a + termLen (w.drop a) := by
  change ((w.get a).isReg && ((b : ℕ) + 1 == (a : ℕ) + termLen (w.drop a))) = true ↔ _
  simp

end Word

theorem fin_succ_iff {n : ℕ} (a b : Fin n) :
    (a < b ∧ ∀ x : Fin n, a < x → b ≤ x) ↔ (b : ℕ) = a + 1 := by
  constructor
  · rintro ⟨hab, h⟩
    have := h ⟨a + 1, by omega⟩ (by simp [Fin.lt_def])
    simp [Fin.le_def] at this
    rw [Fin.lt_def] at hab
    omega
  · intro h
    refine ⟨by rw [Fin.lt_def]; omega, fun x hx => ?_⟩
    rw [Fin.lt_def] at hx
    rw [Fin.le_def]
    omega

/-- What may follow a regular expression in a serialized instance. -/
def RegNext (rest : List Tok) : Prop := ∃ t l, rest = t :: l ∧ (t.isReg = true ∨ t = .srcMark)

theorem RegNext.noDigit {rest : List Tok} (h : RegNext rest) : headDigit rest = false := by
  obtain ⟨t, l, rfl, ht⟩ := h
  cases t <;> simp_all [headDigit, Tok.isReg]

/-- The properties of serialized instances that well-formedness checks. -/
structure GoodWord (w : List Tok) : Prop where
  ne : w ≠ []
  first : ∀ t ∈ w.head?, t = .letMark ∨ t = .cqMark ∨ t = .boundMark
  last : ∀ t ∈ w.getLast?, ∃ b, t = .digit .bound b
  follows : ∀ i (h : i + 1 < w.length), follows w[i] w[i + 1] = true
  reg : ∀ i (h : i < w.length), w[i].isReg = true →
    ∃ r rest, w.drop i = regToks r ++ rest ∧ RegNext rest
  atom : ∀ i (h : i < w.length), w[i] = .atomMark →
    ∃ r rest, w.drop i = .atomMark :: (regToks r ++ .srcMark :: rest)

theorem get_of_drop {w u : List Tok} {i : ℕ} (h : w.drop i = u) (j : ℕ) (hj : j < u.length) :
    ∃ hk : i + j < w.length, w[i + j] = u[j] := by
  subst h
  simp only [List.length_drop] at hj
  exact ⟨by omega, by simp⟩

theorem length_of_drop {w u : List Tok} {i : ℕ} (h : w.drop i = u) (hu : u ≠ []) :
    w.length = i + u.length := by
  have := congrArg List.length h
  simp only [List.length_drop] at this
  have : u.length ≠ 0 := by simpa using hu
  omega

theorem termLen_of_drop {l : List Tok} {r : RegularExpression ℕ} {rest : List Tok}
    (h : l = regToks r ++ rest) (hr : RegNext rest) : termLen l = (regToks r).length := by
  subst h
  rw [termLen, readReg_regToks r rest hr.noDigit]

theorem regToks_ne_nil (r : RegularExpression ℕ) : regToks r ≠ [] := by
  obtain ⟨t, l, h, -⟩ := regToks_head r
  simp [h]

theorem regToks_length_pos (r : RegularExpression ℕ) : 0 < (regToks r).length :=
  List.length_pos_iff.mpr (regToks_ne_nil r)

theorem drop_succ_of {w l : List Tok} {a : ℕ} {t : Tok} (h : w.drop a = t :: l) :
    w.drop (a + 1) = l := by
  rw [← List.tail_drop, h, List.tail_cons]

theorem drop_add_of {w u v : List Tok} {a : ℕ} (h : w.drop a = u ++ v) :
    w.drop (a + u.length) = v := by
  rw [← List.drop_drop, h, List.drop_left]

theorem getElem_of_drop {w l : List Tok} {a : ℕ} {t : Tok} (h : w.drop a = t :: l)
    (ha : a < w.length) : w[a] = t := by
  rw [List.drop_eq_getElem_cons ha] at h
  exact (List.cons.inj h).1

theorem lt_length_of_drop {w l : List Tok} {a : ℕ} {t : Tok} (h : w.drop a = t :: l) :
    a < w.length := by
  by_contra hc
  rw [List.drop_eq_nil_of_le (by omega)] at h
  simp at h

theorem length_eq_of_drop {w l : List Tok} {a : ℕ} {t : Tok} (h : w.drop a = t :: l) :
    w.length = a + 1 + l.length := by
  have := congrArg List.length h
  have := lt_length_of_drop h
  simp only [List.length_drop, List.length_cons] at *
  omega

theorem regToks_cons_isReg (r : RegularExpression ℕ) (rest : List Tok) :
    ∃ t l, regToks r ++ rest = t :: l ∧ t.isReg = true := by
  obtain ⟨t, l, h, ht⟩ := regToks_head r
  exact ⟨t, l ++ rest, by simp [h], ht⟩

theorem RegNext.regToks (r : RegularExpression ℕ) (rest : List Tok) :
    RegNext (regToks r ++ rest) := by
  obtain ⟨t, l, h, ht⟩ := regToks_cons_isReg r rest
  exact ⟨t, l, h, Or.inl ht⟩

/-- A regular expression at the position `a` of a word. -/
theorem termLen_at {w rest : List Tok} {a : ℕ} {r : RegularExpression ℕ}
    (h : w.drop a = regToks r ++ rest) (hr : RegNext rest) :
    termLen (w.drop a) = (regToks r).length ∧
      w.length = a + (regToks r).length + rest.length ∧ 0 < rest.length := by
  refine ⟨termLen_of_drop h hr, ?_, ?_⟩
  · have := congrArg List.length h
    obtain ⟨t, l, h', -⟩ := regToks_cons_isReg r rest
    have := lt_length_of_drop (h.trans h')
    simp only [List.length_drop, List.length_append] at *
    omega
  · obtain ⟨t, l, rfl, -⟩ := hr
    simp

/-- The token that starts a regular expression. -/
def regHead : RegularExpression ℕ → Tok
  | .zero => .zero
  | .epsilon => .eps
  | .char _ => .char
  | .plus _ _ => .plus
  | .comp _ _ => .comp
  | .star _ => .star

theorem regHead_isReg (r : RegularExpression ℕ) : (regHead r).isReg = true := by
  cases r <;> rfl

theorem regToks_eq_cons (r : RegularExpression ℕ) : ∃ l, regToks r = regHead r :: l := by
  cases r <;> exact ⟨_, rfl⟩

theorem head_of_drop {w rest : List Tok} {a : ℕ} {r : RegularExpression ℕ}
    (h : w.drop a = regToks r ++ rest) (ha : a < w.length) : w[a] = regHead r := by
  obtain ⟨l, hl⟩ := regToks_eq_cons r
  rw [hl, List.cons_append] at h
  exact getElem_of_drop h ha

theorem getElem_eq_of_drop {w u : List Tok} {a : ℕ} (h : w.drop a = u) (k : ℕ)
    (hk : k < w.length) (hak : a ≤ k) :
    w[k] = u[k - a]'(by rw [← h, List.length_drop]; omega) := by
  subst h
  simp only [List.getElem_drop]
  congr 1
  omega

section GoodWord

variable (q : Problem.Param) {w : List Tok}

local notation "⊨w " φ => @Sentence.Realize (L q) (Fin (List.length w)) (wordStr q w) φ

theorem good_nonempty (hw : GoodWord w) : ⊨w wfNonempty q := by
  simp [wfNonempty, Sentence.Realize, Fin.exists_fin_succ_pi]
  exact ⟨⟨0, List.length_pos_iff.mpr hw.ne⟩⟩

theorem good_irrefl : ⊨w wfIrrefl q := by
  simp [wfIrrefl, Sentence.Realize, word_lt]

theorem good_trans : ⊨w wfTrans q := by
  simp only [wfTrans, Sentence.Realize, Formula.realize_iAlls]
  simp [Fin.forall_fin_succ_pi, word_lt]
  exact fun a b c h1 h2 => h1.trans h2

theorem good_total : ⊨w wfTotal q := by
  simp [wfTotal, Sentence.Realize, Fin.forall_fin_succ_pi, word_lt]
  exact fun a b => lt_trichotomy a b

theorem good_oneTok : ⊨w wfOneTok q := by
  simp [wfOneTok, Sentence.Realize, Fin.forall_fin_succ_pi, word_tok]
  exact fun a t ht h => ht h.symm

theorem good_first (hw : GoodWord w) : ⊨w wfFirst q := by
  simp [wfFirst, firstF, Sentence.Realize, Fin.forall_fin_succ_pi, word_lt, word_tok]
  intro a ha
  have h0 : (a : ℕ) = 0 := by
    have := ha ⟨0, by have := a.isLt; omega⟩
    simp [Fin.le_def] at this
    exact this
  obtain ⟨t, l, hwl⟩ := List.exists_cons_of_ne_nil hw.ne
  have := hw.first t (by simp [hwl])
  simp only [h0]
  simp only [hwl, List.getElem_cons_zero]
  exact this

theorem good_last (hw : GoodWord w) : ⊨w wfLast q := by
  simp [wfLast, lastF, digitF, Sentence.Realize, Fin.forall_fin_succ_pi, word_lt, word_tok]
  intro a ha
  have h0 : (a : ℕ) = w.length - 1 := by
    have := ha ⟨w.length - 1, by have := a.isLt; omega⟩
    simp [Fin.le_def] at this
    omega
  obtain ⟨b, hb⟩ := hw.last (w.getLast hw.ne) (by simp [List.getLast?_eq_some_getLast hw.ne])
  simp only [h0]
  rw [← List.getLast_eq_getElem hw.ne, hb]
  cases b <;> simp

theorem good_follows (hw : GoodWord w) : ⊨w wfFollows q := by
  simp [wfFollows, succF, Sentence.Realize, Fin.forall_fin_succ_pi, word_lt, word_tok,
    fin_succ_iff]
  intro a b hab
  have := hw.follows a (by omega)
  simp only [hab]
  exact this

theorem good_subDom : ⊨w wfSubDom q := by
  simp [wfSubDom, regF, Sentence.Realize, Fin.forall_fin_succ_pi, word_tok, word_sub]
  exact fun _ _ h _ => h

theorem good_subFun (hw : GoodWord w) : ⊨w wfSubFun q := by
  simp [wfSubFun, regF, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi,
    word_tok, word_sub]
  intro a ha
  obtain ⟨r, rest, hd, hr⟩ := hw.reg a a.isLt ha
  obtain ⟨hl, hlen, hpos⟩ := termLen_at hd hr
  have := regToks_length_pos r
  refine ⟨⟨a + (regToks r).length - 1, by omega⟩, ⟨ha, by simp only [hl]; omega⟩,
    fun z _ hz => Fin.ext (by simp only [hl] at hz; simp only; omega)⟩

theorem good_subLeaf (hw : GoodWord w) : ⊨w wfSubLeaf q := by
  simp [wfSubLeaf, Sentence.Realize, Fin.forall_fin_succ_pi, word_tok, word_sub]
  intro a b hab
  have hreg : w[(a : ℕ)].isReg = true := by rcases hab with h | h <;> simp [h, Tok.isReg]
  obtain ⟨r, rest, hd, hr⟩ := hw.reg a a.isLt hreg
  obtain ⟨hl, hlen, hpos⟩ := termLen_at hd hr
  have h0 := head_of_drop hd a.isLt
  rw [hl]
  cases r with
  | zero =>
    simp only [regToks, List.length_singleton, Fin.ext_iff]
    exact ⟨fun ⟨_, h⟩ => by omega, fun h => ⟨hreg, by omega⟩⟩
  | epsilon =>
    simp only [regToks, List.length_singleton, Fin.ext_iff]
    exact ⟨fun ⟨_, h⟩ => by omega, fun h => ⟨hreg, by omega⟩⟩
  | _ => rcases hab with h | h <;> simp_all [regHead]

theorem good_subChar (hw : GoodWord w) : ⊨w wfSubChar q := by
  simp [wfSubChar, digitF, succF, Sentence.Realize, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, word_lt, word_tok, word_sub, fin_succ_iff]
  intro a b hab
  have hreg : w[a].isReg = true := by simp [hab, Tok.isReg]
  obtain ⟨r, rest, hd, hr⟩ := hw.reg a a.isLt hreg
  obtain ⟨hl, hlen, hpos⟩ := termLen_at hd hr
  have h0 := head_of_drop hd a.isLt
  cases r with
  | char c =>
    rw [hl]
    simp only [regToks, List.length_cons, length_numToks] at hlen ⊢
    have hm : 1 ≤ Problem.bits c := le_max_left _ _
    have hdig : ∀ k (hk : k < w.length), (a : ℕ) < k → k ≤ a + Problem.bits c →
        ∃ bb, w[k] = .digit .charLetter bb := by
      intro k hk h1 h2
      rw [getElem_eq_of_drop hd k hk (by omega)]
      obtain ⟨j, hj⟩ : ∃ j, k - a = j + 1 := ⟨k - a - 1, by omega⟩
      simp only [regToks, List.cons_append, hj, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [length_numToks]; omega)]
      simp [numToks]
    have hnext : ∀ k (hk : k < w.length), k = a + 1 + Problem.bits c →
        w[k].isReg = true ∨ w[k] = .srcMark := by
      intro k hk h1
      rw [getElem_eq_of_drop hd k hk (by omega)]
      obtain ⟨t, l, rfl, ht⟩ := hr
      have e : k - a = (numToks .charLetter c).length + 1 := by
        rw [length_numToks]; omega
      simp only [regToks, List.cons_append, e, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simpa using ht
    constructor
    · rintro ⟨-, hb⟩
      refine ⟨Fin.lt_def.mpr (by omega), fun z hz1 hz2 => ?_, fun z hz => ?_⟩
      · rw [Fin.lt_def] at hz1
        rw [Fin.le_def] at hz2
        obtain ⟨bb, hbb⟩ := hdig z z.isLt hz1 (by omega)
        cases bb <;> simp [hbb]
      · rcases hnext z z.isLt (by omega) with h | h <;> constructor <;> intro h' <;>
          simp_all [Tok.isReg]
    · rintro ⟨hlt, hdg, hnd⟩
      refine ⟨hreg, ?_⟩
      rw [Fin.lt_def] at hlt
      rcases Nat.lt_trichotomy (b : ℕ) (a + Problem.bits c) with h | h | h
      · exfalso
        obtain ⟨bb, hbb⟩ := hdig (b + 1) (by omega) (by omega) (by omega)
        have := hnd ⟨b + 1, by omega⟩ rfl
        cases bb <;> simp_all
      · omega
      · exfalso
        have h1 := hdg ⟨a + 1 + Problem.bits c, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
          (Fin.le_def.mpr (by simp; omega))
        rcases hnext (a + 1 + Problem.bits c) (by omega) rfl with h2 | h2 <;>
          rcases h1 with h1 | h1 <;> simp_all [Tok.isReg]
  | _ => simp_all [regHead]

theorem good_subStar (hw : GoodWord w) : ⊨w wfSubStar q := by
  simp [wfSubStar, succF, Sentence.Realize, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, word_lt, word_tok, word_sub, fin_succ_iff]
  intro a b hab
  have hreg : w[a].isReg = true := by simp [hab, Tok.isReg]
  obtain ⟨r, rest, hd, hr⟩ := hw.reg a a.isLt hreg
  obtain ⟨hl, hlen, hpos⟩ := termLen_at hd hr
  have h0 := head_of_drop hd a.isLt
  cases r with
  | star P =>
    rw [hl]
    simp only [regToks, List.cons_append] at hd hlen ⊢
    have d1 := drop_succ_of hd
    obtain ⟨hl1, hlen1, -⟩ := termLen_at d1 hr
    have hP := regToks_length_pos P
    simp only [List.length_cons] at hlen ⊢
    have hu : a + 1 < w.length := by omega
    have hregu : w[(a : ℕ) + 1].isReg = true := by
      rw [head_of_drop d1 hu]; exact regHead_isReg P
    constructor
    · rintro ⟨-, hb⟩
      exact ⟨⟨a + 1, hu⟩, rfl, hregu, by simp only [hl1]; omega⟩
    · rintro ⟨u, hu', hregu', hb⟩
      refine ⟨hreg, ?_⟩
      simp only [hu'] at hb
      rw [hl1] at hb
      omega
  | _ => simp_all [regHead]

theorem good_subBin (hw : GoodWord w) : ⊨w wfSubBin q := by
  simp [wfSubBin, succF, Sentence.Realize, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, word_lt, word_tok, word_sub, fin_succ_iff]
  intro a b hab
  have hreg : w[a].isReg = true := by rcases hab with h | h <;> simp [h, Tok.isReg]
  obtain ⟨r, rest, hd, hr⟩ := hw.reg a a.isLt hreg
  obtain ⟨hl, hlen, hpos⟩ := termLen_at hd hr
  have h0 := head_of_drop hd a.isLt
  have key : ∀ P Q : RegularExpression ℕ, ∀ t : Tok,
      w.drop a = t :: (regToks P ++ (regToks Q ++ rest)) →
      (w[(a : ℕ)].isReg = true ∧ (b : ℕ) + 1 = a + ((regToks P).length +
        (regToks Q).length + 1) ↔
        ∃ u : Fin w.length, (u : ℕ) = a + 1 ∧ ∃ e v : Fin w.length,
          (w[(u : ℕ)].isReg = true ∧ (e : ℕ) + 1 = u + termLen (w.drop u)) ∧
            (v : ℕ) = e + 1 ∧ w[(v : ℕ)].isReg = true ∧ (b : ℕ) + 1 = v + termLen (w.drop v)) := by
    intro P Q t hd'
    have d1 := drop_succ_of hd'
    obtain ⟨hl1, hlen1, -⟩ := termLen_at d1 (RegNext.regToks Q rest)
    have d2 := drop_add_of d1
    obtain ⟨hl2, hlen2, -⟩ := termLen_at d2 hr
    have hP := regToks_length_pos P
    have hQ := regToks_length_pos Q
    have hu : a + 1 < w.length := by omega
    have hv : a + 1 + (regToks P).length < w.length := by omega
    have hregu : w[(a : ℕ) + 1].isReg = true := by
      rw [head_of_drop d1 hu]; exact regHead_isReg P
    have hregv : w[(a : ℕ) + 1 + (regToks P).length].isReg = true := by
      rw [head_of_drop d2 hv]; exact regHead_isReg Q
    constructor
    · rintro ⟨-, hb⟩
      refine ⟨⟨a + 1, hu⟩, rfl, ⟨a + (regToks P).length, by omega⟩,
        ⟨a + 1 + (regToks P).length, hv⟩, ⟨hregu, ?_⟩, ?_, hregv, ?_⟩
      · simp only [hl1]; omega
      · simp only; omega
      · simp only [hl2]; omega
    · rintro ⟨u, hu', e, v, ⟨-, he⟩, hv', -, hb⟩
      refine ⟨hreg, ?_⟩
      simp only [hu'] at he
      rw [hl1] at he
      have hv'' : (v : ℕ) = a + 1 + (regToks P).length := by omega
      simp only [hv''] at hb
      rw [hl2] at hb
      omega
  cases r with
  | plus P Q =>
    rw [hl]
    simp only [regToks, List.cons_append, List.append_assoc, List.length_cons,
      List.length_append] at hd ⊢
    exact key P Q _ hd
  | comp P Q =>
    rw [hl]
    simp only [regToks, List.cons_append, List.append_assoc, List.length_cons,
      List.length_append] at hd ⊢
    exact key P Q _ hd
  | _ => rcases hab with h | h <;> simp_all [regHead]

theorem good_atom (hw : GoodWord w) : ⊨w wfAtom q := by
  simp [wfAtom, succF, Sentence.Realize, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, word_lt, word_tok, word_sub, fin_succ_iff]
  intro a u e ha hu _ he
  obtain ⟨r, rest, hd⟩ := hw.atom a a.isLt ha
  have d1 := drop_succ_of hd
  obtain ⟨hl1, hlen1, -⟩ := termLen_at d1 ⟨.srcMark, rest, rfl, Or.inr rfl⟩
  have d2 := drop_add_of d1
  simp only [hu] at he
  rw [hl1] at he
  have hz : a + 1 + (regToks r).length < w.length := by simp at hlen1; omega
  exact ⟨⟨a + 1 + (regToks r).length, hz⟩, by simp only; omega, getElem_of_drop d2 hz⟩

end GoodWord

/-! ## Serialized instances are good words -/

/-- The conditions checked at each suffix of a word. -/
def Cond (s : List Tok) : Prop :=
  (∀ a b l, s = a :: b :: l → follows a b = true) ∧
  (∀ t l, s = t :: l → t.isReg = true → ∃ r rest, s = regToks r ++ rest ∧ RegNext rest) ∧
  (∀ l, s = .atomMark :: l → ∃ r rest, s = .atomMark :: (regToks r ++ .srcMark :: rest))

/-- The conditions hold at every suffix of `u ++ v` that starts inside `u`. -/
def AllSuf (u v : List Tok) : Prop := ∀ i < u.length, Cond (u.drop i ++ v)

theorem allSuf_nil (v : List Tok) : AllSuf [] v := by simp [AllSuf]

theorem allSuf_cons {t : Tok} {u v : List Tok} :
    AllSuf (t :: u) v ↔ Cond (t :: (u ++ v)) ∧ AllSuf u v := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    simpa using h (i + 1) (by simp; omega)
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i => simpa using h i (by simp at hi; omega)

theorem allSuf_append {u₁ u₂ v : List Tok} :
    AllSuf (u₁ ++ u₂) v ↔ AllSuf u₁ (u₂ ++ v) ∧ AllSuf u₂ v := by
  induction u₁ with
  | nil => simp [allSuf_nil]
  | cons t u ih => simp [allSuf_cons, ih, and_assoc]

theorem cond_mk {t : Tok} {s : List Tok} (hf : ∀ b ∈ s.head?, follows t b = true)
    (hr : t.isReg = true → ∃ r rest, t :: s = regToks r ++ rest ∧ RegNext rest)
    (ha : t = .atomMark → ∃ r rest, t :: s = .atomMark :: (regToks r ++ .srcMark :: rest)) :
    Cond (t :: s) := by
  refine ⟨fun a b l h => ?_, fun t' l h ht => ?_, fun l h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hf b (by simp)
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hr ht
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ha rfl

theorem cond_simple {t : Tok} {s : List Tok} (h1 : t.isReg = false) (h2 : t ≠ .atomMark)
    (hf : ∀ b ∈ s.head?, follows t b = true) : Cond (t :: s) :=
  cond_mk hf (fun h => by simp_all) (fun h => absurd h h2)

theorem follows_digit_digit (d : DigitKind) (b b' : Bool) :
    follows (.digit d b) (.digit d b') = true := by
  cases d <;> rfl

theorem allSuf_digits (d : DigitKind) (bs : List Bool) (v : List Tok)
    (hv : ∀ t ∈ v.head?, ∀ b, follows (.digit d b) t = true) :
    AllSuf (bs.map (Tok.digit d)) v := by
  induction bs with
  | nil => exact allSuf_nil v
  | cons b bs ih =>
    rw [List.map_cons, allSuf_cons]
    refine ⟨cond_simple rfl (by simp) fun t ht => ?_, ih⟩
    cases bs with
    | nil => exact hv t (by simpa using ht) b
    | cons b' bs =>
      simp only [List.map_cons, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ht
      subst ht
      exact follows_digit_digit d b b'

theorem numToks_cons (d : DigitKind) (n : ℕ) : ∃ b l, numToks d n = .digit d b :: l := by
  obtain ⟨b, l, h⟩ := List.exists_cons_of_ne_nil (binDigits_ne_nil n)
  exact ⟨b, l.map (Tok.digit d), by simp [numToks, h]⟩

theorem head_numToks_append (d : DigitKind) (n : ℕ) (v : List Tok) (P : Tok → Prop)
    (h : ∀ b, P (.digit d b)) : ∀ t ∈ (numToks d n ++ v).head?, P t := by
  obtain ⟨b, l, hl⟩ := numToks_cons d n
  simp [hl, h]

theorem follows_regNext {t₀ : Tok} (h₀ : t₀ = .zero ∨ t₀ = .eps ∨ ∃ b, t₀ = .digit .charLetter b)
    {t : Tok} (h : t.isReg = true ∨ t = .srcMark) : follows t₀ t = true := by
  rcases h₀ with rfl | rfl | ⟨b, rfl⟩ <;> rcases h with h | rfl <;>
    first | rfl | (cases t <;> simp_all [Tok.isReg, follows])

theorem allSuf_regToks (r : RegularExpression ℕ) (v : List Tok) (hv : RegNext v) :
    AllSuf (regToks r) v := by
  induction r generalizing v with
  | zero =>
    refine allSuf_cons.mpr ⟨cond_mk (fun t ht => ?_) (fun _ => ⟨.zero, v, rfl, hv⟩)
      (fun h => by simp at h), allSuf_nil v⟩
    obtain ⟨t', l, rfl, h'⟩ := hv
    simp at ht; subst ht
    exact follows_regNext (by simp) h'
  | epsilon =>
    refine allSuf_cons.mpr ⟨cond_mk (fun t ht => ?_) (fun _ => ⟨.epsilon, v, rfl, hv⟩)
      (fun h => by simp at h), allSuf_nil v⟩
    obtain ⟨t', l, rfl, h'⟩ := hv
    simp at ht; subst ht
    exact follows_regNext (by simp) h'
  | char c =>
    refine allSuf_cons.mpr ⟨cond_mk (head_numToks_append _ _ _ _ fun _ => rfl)
      (fun _ => ⟨.char c, v, rfl, hv⟩) (fun h => by simp at h), ?_⟩
    refine allSuf_digits _ _ _ fun t ht b => ?_
    obtain ⟨t', l, rfl, h'⟩ := hv
    simp at ht; subst ht
    exact follows_regNext (by simp) h'
  | plus P Q ihP ihQ =>
    refine allSuf_cons.mpr ⟨cond_mk (fun t ht => ?_)
      (fun _ => ⟨.plus P Q, v, by simp [regToks], hv⟩) (fun h => by simp at h), ?_⟩
    · obtain ⟨l, hl⟩ := regToks_eq_cons P
      simp [hl] at ht; subst ht
      have := regHead_isReg P
      simp [follows, this]
    · exact allSuf_append.mpr ⟨ihP _ (RegNext.regToks Q v), ihQ v hv⟩
  | comp P Q ihP ihQ =>
    refine allSuf_cons.mpr ⟨cond_mk (fun t ht => ?_)
      (fun _ => ⟨.comp P Q, v, by simp [regToks], hv⟩) (fun h => by simp at h), ?_⟩
    · obtain ⟨l, hl⟩ := regToks_eq_cons P
      simp [hl] at ht; subst ht
      have := regHead_isReg P
      simp [follows, this]
    · exact allSuf_append.mpr ⟨ihP _ (RegNext.regToks Q v), ihQ v hv⟩
  | star P ih =>
    refine allSuf_cons.mpr ⟨cond_mk (fun t ht => ?_)
      (fun _ => ⟨.star P, v, by simp [regToks], hv⟩) (fun h => by simp at h), ih v hv⟩
    obtain ⟨l, hl⟩ := regToks_eq_cons P
    simp [hl] at ht; subst ht
    have := regHead_isReg P
    simp [follows, this]

/-- What may follow an atom. -/
def AtomNext (v : List Tok) : Prop :=
  ∀ t ∈ v.head?, t = .atomMark ∨ t = .cqMark ∨ t = .boundMark

theorem allSuf_atomToks (α : Problem.Atom) (v : List Tok) (hv : AtomNext v) :
    AllSuf (atomToks α) v := by
  simp only [atomToks]
  refine allSuf_cons.mpr ⟨cond_mk (fun t ht => ?_) (fun h => by simp [Tok.isReg] at h)
    (fun _ => ⟨α.lang, numToks .srcVar α.src ++ .tgtMark :: (numToks .tgtVar α.tgt ++ v),
      by simp⟩), ?_⟩
  · obtain ⟨l, hl⟩ := regToks_eq_cons α.lang
    simp [hl] at ht; subst ht
    simp [follows, regHead_isReg]
  refine allSuf_append.mpr ⟨allSuf_regToks _ _ ⟨.srcMark, _, rfl, Or.inr rfl⟩, ?_⟩
  refine allSuf_cons.mpr ⟨cond_simple rfl (by simp)
    (by rw [List.append_assoc]; exact head_numToks_append _ _ _ _ fun _ => rfl), ?_⟩
  refine allSuf_append.mpr ⟨allSuf_digits _ _ _ (fun t ht b => ?_), ?_⟩
  · simp at ht; subst ht; rfl
  refine allSuf_cons.mpr ⟨cond_simple rfl (by simp)
    (head_numToks_append _ _ _ _ fun _ => rfl), ?_⟩
  refine allSuf_digits _ _ _ (fun t ht b => ?_)
  rcases hv t (by simpa using ht) with rfl | rfl | rfl <;> rfl

theorem allSuf_atoms (as : List Problem.Atom) (v : List Tok) (hv : AtomNext v) :
    AllSuf (as.flatMap atomToks) v := by
  induction as with
  | nil => exact allSuf_nil v
  | cons a as ih =>
    rw [List.flatMap_cons, allSuf_append]
    refine ⟨allSuf_atomToks a _ ?_, ih⟩
    exact head_flatMap atomToks .atomMark atomToks_cons as v AtomNext hv
      (fun _ t ht => by simp at ht; simp [ht])

theorem allSuf_numsToks (m : Tok) (d : DigitKind) (ns : List ℕ) (v : List Tok)
    (hm1 : m.isReg = false) (hm2 : m ≠ .atomMark) (hmd : ∀ b, follows m (.digit d b) = true)
    (hdm : ∀ b, follows (.digit d b) m = true)
    (hv : ∀ t ∈ v.head?, ∀ b, follows (.digit d b) t = true) :
    AllSuf (numsToks m d ns) v := by
  induction ns with
  | nil => exact allSuf_nil v
  | cons n ns ih =>
    simp only [numsToks, List.flatMap_cons] at ih ⊢
    rw [allSuf_append, allSuf_cons]
    refine ⟨⟨cond_simple hm1 hm2 (head_numToks_append _ _ _ _ hmd), allSuf_digits _ _ _ ?_⟩, ih⟩
    exact head_flatMap (fun n => m :: numToks d n) m (fun n => ⟨_, rfl⟩) ns v
      (fun L => ∀ t ∈ L.head?, ∀ b, follows (.digit d b) t = true) hv
      (fun _ t ht b => by simp at ht; subst ht; exact hdm b)

/-- What may follow a CRPQ. -/
def CQNext (v : List Tok) : Prop := ∀ t ∈ v.head?, t = .cqMark ∨ t = .boundMark

theorem allSuf_crpqToks (γ : Problem.CRPQ) (v : List Tok) (hv : CQNext v) :
    AllSuf (crpqToks γ) v := by
  simp only [crpqToks]
  have hA : AtomNext v := fun t ht => by rcases hv t ht with h | h <;> simp [h]
  have hA' : ∀ t ∈ (γ.atoms.flatMap atomToks ++ v).head?,
      t = .atomMark ∨ t = .cqMark ∨ t = .boundMark :=
    head_flatMap atomToks .atomMark atomToks_cons γ.atoms v AtomNext hA
      (fun _ t ht => by simp at ht; simp [ht])
  refine allSuf_cons.mpr ⟨cond_simple rfl (by simp) (fun t ht => ?_), ?_⟩
  · cases hout : γ.out with
    | nil =>
      simp only [hout, numsToks, List.flatMap_nil, List.nil_append] at ht
      rcases hA' t ht with rfl | rfl | rfl <;> rfl
    | cons n ns =>
      simp [hout, numsToks] at ht; subst ht; rfl
  refine allSuf_append.mpr ⟨allSuf_numsToks _ _ _ _ rfl (by simp) (fun _ => rfl)
    (fun _ => rfl) (fun t ht b => ?_), allSuf_atoms _ _ hA⟩
  rcases hA' t ht with rfl | rfl | rfl <;> rfl

theorem allSuf_crpqs (cs : List Problem.CRPQ) (v : List Tok) (hv : CQNext v) :
    AllSuf (cs.flatMap crpqToks) v := by
  induction cs with
  | nil => exact allSuf_nil v
  | cons c cs ih =>
    rw [List.flatMap_cons, allSuf_append]
    refine ⟨allSuf_crpqToks c _ ?_, ih⟩
    exact head_flatMap crpqToks .cqMark crpqToks_cons cs v CQNext hv
      (fun _ t ht => by simp at ht; simp [ht])

theorem allSuf_instToks (I : Problem.Instance) : AllSuf (instToks I) [] := by
  simp only [instToks]
  have hk : AllSuf (Tok.boundMark :: numToks .bound I.k) [] :=
    allSuf_cons.mpr ⟨cond_simple rfl (by simp) (head_numToks_append _ _ _ _ fun _ => rfl),
      allSuf_digits _ _ _ (by simp)⟩
  have hC : CQNext (Tok.boundMark :: numToks .bound I.k) := fun t ht => by simp at ht; simp [ht]
  have hC' : ∀ t ∈ (I.query.flatMap crpqToks ++ (Tok.boundMark :: numToks .bound I.k)).head?,
      t = .cqMark ∨ t = .boundMark :=
    head_flatMap crpqToks .cqMark crpqToks_cons I.query _ CQNext hC
      (fun _ t ht => by simp at ht; simp [ht])
  refine allSuf_append.mpr ⟨allSuf_numsToks _ _ _ _ rfl (by simp) (fun _ => rfl)
    (fun _ => rfl) (fun t ht b => ?_), allSuf_append.mpr ⟨allSuf_crpqs _ _ hC, hk⟩⟩
  rcases hC' t (by simpa using ht) with rfl | rfl <;> rfl

theorem goodWord_of_allSuf {w : List Tok} (h : AllSuf w []) (hne : w ≠ [])
    (hfirst : ∀ t ∈ w.head?, t = .letMark ∨ t = .cqMark ∨ t = .boundMark)
    (hlast : ∀ t ∈ w.getLast?, ∃ b, t = .digit .bound b) : GoodWord w where
  ne := hne
  first := hfirst
  last := hlast
  follows i hi := by
    have := (h i (by omega)).1 w[i] w[i + 1] (w.drop (i + 2))
    rw [List.append_nil, List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega)] at this
    exact this rfl
  reg i hi hr := by
    have := (h i hi).2.1 w[i] (w.drop (i + 1))
    simp only [List.append_nil] at this
    exact this (List.drop_eq_getElem_cons hi) hr
  atom i hi ha := by
    have := (h i hi).2.2 (w.drop (i + 1))
    simp only [List.append_nil] at this
    exact this (by rw [List.drop_eq_getElem_cons hi, ha])

theorem goodWord_instToks (I : Problem.Instance) : GoodWord (instToks I) := by
  refine goodWord_of_allSuf (allSuf_instToks I) (by simp [instToks]) ?_ ?_
  · let P := fun L : List Tok => ∀ t ∈ L.head?, t = .letMark ∨ t = .cqMark ∨ t = .boundMark
    have hb : P (Tok.boundMark :: numToks .bound I.k) := by simp [P]
    have hc : P (I.query.flatMap crpqToks ++ (Tok.boundMark :: numToks .bound I.k)) :=
      head_flatMap crpqToks .cqMark crpqToks_cons _ _ P hb (fun l => by simp [P])
    exact head_flatMap _ .letMark (fun _ => ⟨_, rfl⟩) _ _ P hc (fun l => by simp [P])
  · intro t ht
    obtain ⟨b, l, hl⟩ := numToks_cons .bound I.k
    have hne : numToks .bound I.k ≠ [] := by simp [hl]
    have e : instToks I = (numsToks .letMark .letter (I.alphabet.sort (· ≤ ·)) ++
        I.query.flatMap crpqToks ++ [Tok.boundMark]) ++ numToks .bound I.k := by
      simp [instToks]
    rw [e, List.getLast?_append_of_ne_nil _ hne, numToks, List.getLast?_map] at ht
    obtain ⟨b', -, rfl⟩ := Option.mem_map.mp ht
    exact ⟨b', rfl⟩

theorem wf_word (q : Problem.Param) {w : List Tok} (hw : GoodWord w) :
    @Sentence.Realize (L q) (Fin w.length) (wordStr q w) (wfSentence q) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨good_nonempty q hw, good_irrefl q⟩, good_trans q⟩, good_total q⟩,
    good_oneTok q⟩, good_first q hw⟩, good_last q hw⟩, good_follows q hw⟩, good_subDom q⟩,
    good_subFun q hw⟩, good_subLeaf q hw⟩, good_subChar q hw⟩, good_subStar q hw⟩,
    good_subBin q hw⟩, good_atom q hw⟩

theorem wellFormed_encoding (q : Problem.Param) (I : Problem.Instance) :
    wellFormed q ((encoding q).Univ I) :=
  wf_word q (goodWord_instToks I)

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun I => by
  rw [DecisionProblem.min_holds, problem_iff_of_isWord q (isWord_encoding q I),
    parseInst_instToks]
  exact ⟨fun h => ⟨wellFormed_encoding q I, h⟩, And.right⟩

/-! ## The decoding -/

section Decoding

variable (q : Problem.Param) (S : FinPresentation (L q))

/-- The order of a presented structure. -/
def presLt (a b : Fin S.card) : Bool := S.relBool (ltR q) ![a, b]

/-- The tokens of a presented structure. -/
def presTok (t : Tok) (a : Fin S.card) : Bool := S.relBool (tokR q t) ![a]

/-- The presented structure is a word: `lt` is a strict linear order and every element
carries exactly one token. -/
def presOk : Bool :=
  decide ((∀ a, presLt q S a a = false) ∧
    (∀ a b c, presLt q S a b = true → presLt q S b c = true → presLt q S a c = true) ∧
    (∀ a b, presLt q S a b = true ∨ a = b ∨ presLt q S b a = true) ∧
    ∀ a, ∃ t, presTok q S t a = true ∧ ∀ t', presTok q S t' a = true → t' = t)

/-- The position of an element: the number of elements before it. -/
def rank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => presLt q S b a = true).card

/-- The element at a position. -/
def elemAt (p : ℕ) : Option (Fin S.card) := (List.finRange S.card).find? fun a => rank q S a == p

/-- The token of an element. -/
def tokAt (a : Fin S.card) : Tok := (Tok.all.find? fun t => presTok q S t a).getD .boundMark

/-- The word of a presented structure, read along `lt`. -/
def presWord : List Tok :=
  List.ofFn fun p : Fin S.card => ((elemAt q S p).map (tokAt q S)).getD .boundMark

/-- The decoder: the instance read from the word of a presented structure, when it is one. -/
def decode : Option Problem.Instance :=
  if presOk q S then some (parseInst (presWord q S)) else none

variable {q S}

theorem rank_lt_of (hirr : ∀ a, presLt q S a a = false)
    (htr : ∀ a b c, presLt q S a b = true → presLt q S b c = true → presLt q S a c = true)
    {a b : Fin S.card} (h : presLt q S a b = true) : rank q S a < rank q S b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp [hirr]⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact htr c a b hc h

theorem rank_lt_card (hirr : ∀ a, presLt q S a a = false) (a : Fin S.card) :
    rank q S a < S.card := by
  have : (Finset.univ.filter fun b => presLt q S b a = true) ⊆ Finset.univ.erase a := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    simp [hirr] at hc
  have h := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h
  have : 0 < S.card := Fin.pos a
  unfold rank
  omega

theorem isWord_presWord (h : presOk q S = true) :
    @IsWord q (Fin S.card) (FinPresentation.str S) (presWord q S) := by
  obtain ⟨hirr, htr, htot, htok⟩ := of_decide_eq_true h
  have hlt : ∀ a b, presLt q S a b = true ↔ rank q S a < rank q S b := by
    intro a b
    refine ⟨rank_lt_of hirr htr, fun hr => ?_⟩
    rcases htot a b with h1 | rfl | h1
    · exact h1
    · exact absurd hr (lt_irrefl _)
    · exact absurd (rank_lt_of hirr htr h1) (by omega)
  have hinj : ∀ a b, rank q S a = rank q S b → a = b := by
    intro a b hab
    rcases htot a b with h1 | h1 | h1
    · exact absurd ((hlt a b).mp h1) (by omega)
    · exact h1
    · exact absurd ((hlt b a).mp h1) (by omega)
  let r : Fin S.card → Fin S.card := fun a => ⟨rank q S a, rank_lt_card hirr a⟩
  have hrinj : Function.Injective r := fun a b hab => hinj a b (by simpa [r] using hab)
  have hlen : (presWord q S).length = S.card := by simp [presWord]
  let e : Fin S.card ≃ Fin (presWord q S).length :=
    (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hrinj)).trans (finCongr hlen.symm)
  have he : ∀ a, (e a : ℕ) = rank q S a := fun a => rfl
  have helem : ∀ a, elemAt q S (rank q S a) = some a := by
    intro a
    obtain ⟨b, hb⟩ : ∃ b, elemAt q S (rank q S a) = some b := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨a, List.mem_finRange a, by simp⟩)
    have := List.find?_some hb
    simp only [beq_iff_eq] at this
    rw [hb, hinj b a this]
  have htokAt : ∀ a t, presTok q S t a = true ↔ tokAt q S a = t := by
    intro a t
    obtain ⟨t₀, h₀, hu⟩ := htok a
    have hfind : Tok.all.find? (fun t => presTok q S t a) = some t₀ := by
      obtain ⟨t₁, h₁⟩ : ∃ t₁, Tok.all.find? (fun t => presTok q S t a) = some t₁ :=
        Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨t₀, Tok.mem_all t₀, h₀⟩)
      have h₂ : presTok q S t₁ a = true := List.find?_some (p := fun t => presTok q S t a) h₁
      rw [h₁, hu t₁ h₂]
    rw [tokAt, hfind, Option.getD_some]
    exact ⟨fun h' => (hu t h').symm, fun h => h ▸ h₀⟩
  refine ⟨e, fun a b => ?_, fun a t => ?_⟩
  · rw [FinPresentation.relMap_iff, Fin.lt_def, he, he]
    exact hlt a b
  · rw [FinPresentation.relMap_iff]
    change presTok q S t a = true ↔ _
    have hget : ∀ p : Fin (presWord q S).length,
        (presWord q S).get p = ((elemAt q S p).map (tokAt q S)).getD .boundMark :=
      fun p => by
        rw [List.get_eq_getElem]
        unfold presWord
        rw [List.getElem_ofFn]
    rw [htokAt, hget, he a, helem a]
    rfl

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode q S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next h =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact (problem_iff_of_isWord q (isWord_presWord h)).symm
  · exact absurd hi (by simp)

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode q S).isSome := by
  have hW' : Fin S.card ⊨ wfSentence q := hW
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf] at hW'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hW'
  have p1 : ∀ a, presLt q S a a = false := by
    have : Fin S.card ⊨ wfIrrefl q := h1
    simp [wfIrrefl, Sentence.Realize, Fin.forall_fin_succ_pi] at this
    exact this
  have p2 : ∀ a b c, presLt q S a b = true → presLt q S b c = true → presLt q S a c = true := by
    have : Fin S.card ⊨ wfTrans q := h2
    simp [wfTrans, Sentence.Realize, Fin.forall_fin_succ_pi] at this
    exact fun a b c hab hbc => this a b c hab hbc
  have p3 : ∀ a b, presLt q S a b = true ∨ a = b ∨ presLt q S b a = true := by
    have : Fin S.card ⊨ wfTotal q := h3
    simp [wfTotal, Sentence.Realize, Fin.forall_fin_succ_pi] at this
    exact this
  have p4 : ∀ a, ∃ t, presTok q S t a = true ∧ ∀ t', presTok q S t' a = true → t' = t := by
    have : Fin S.card ⊨ wfOneTok q := h4
    simp [wfOneTok, Sentence.Realize, Fin.forall_fin_succ_pi] at this
    intro a
    obtain ⟨t, ht, hu⟩ := this a
    refine ⟨t, ht, fun t' h' => by_contra fun hne => ?_⟩
    have := hu t' hne
    rw [presTok, this] at h'
    exact absurd h' (by simp)
  have : presOk q S = true := decide_eq_true ⟨p1, p2, p3, p4⟩
  simp [decode, this]

end Decoding

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound _ := decode_sound
  total _ := decode_total

/-! ## Tests -/

section Tests

/-- A small instance: the alphabet `{0, 1}`, the query `(x₀) ← x₀ —1*→ x₁ ∧ x₁ —0+ε→ x₂`,
and `k = 2`. -/
private def testInst : Problem.Instance :=
  ⟨{0, 1}, [⟨[0], [⟨0, .star (.char 1), 1⟩, ⟨1, .plus (.char 0) .epsilon, 2⟩]⟩], 2⟩

/-- The presentation of the encoding of an instance. -/
private def encPres (q : Problem.Param) (I : Problem.Instance) : FinPresentation (L q) :=
  ⟨(instToks I).length, fun R x => (encoding q).relBool I R x⟩

/-- The same presentation, with its positions listed in reverse order. -/
private def encPresRev (q : Problem.Param) (I : Problem.Instance) : FinPresentation (L q) :=
  ⟨(instToks I).length, fun R x => (encoding q).relBool I R (fun j => (x j).rev)⟩

set_option linter.hashCommand false

#guard (instToks testInst).length == 28
#guard instToks (parseInst (instToks testInst)) == instToks testInst
#guard ((decode .crpq (encPres .crpq testInst)).map instToks) == some (instToks testInst)
#guard ((decode .ucrpq (encPresRev .ucrpq testInst)).map instToks) == some (instToks testInst)
#guard termLen ((instToks testInst).drop 8) == 3
#guard termLen ((instToks testInst).drop 16) == 4

/-- A well-formed word that is not the image of an instance: the letters of the alphabet are
listed out of order, with a repetition and a leading zero. -/
private def testWord : List Tok :=
  [.letMark, .digit .letter true, .letMark, .digit .letter false,
    .letMark, .digit .letter false, .digit .letter true, .boundMark, .digit .bound true,
    .digit .bound true]

#guard (parseInst testWord).alphabet == {0, 1}
#guard (parseInst testWord).query.length == 0
#guard (parseInst testWord).k == 3

end Tests

end Spec

/-- Corollary 6.4, item 2: the CRPQ and the UCRPQ minimization problems are PSPACE-hard when
restricted to forest-shaped queries. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
