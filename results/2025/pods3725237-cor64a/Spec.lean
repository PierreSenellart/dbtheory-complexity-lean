import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Exponential.Classes

/-!
# The CRPQ and UCRPQ minimization problems on finite structures

An instance (`Problem.Instance`: an alphabet, a list of CRPQs, a bound `k`) is encoded as a
*token string*: a finite structure whose elements are the positions of the string, linearly
ordered by the binary relation `lt`, each position carrying exactly one token, read by the
unary relations `tok t`.

* Letters of the alphabet and variables are written in binary (`numToks`): least significant
  digit first, closed by a `stop` token.
* The alphabet is listed in increasing order, each letter introduced by a `letter` token.
* Each disjunct of the query is introduced by a `disj` token, followed by its output
  variables (each introduced by `out`, in order) and its atoms (each introduced by `atom`,
  followed by the source variable, the regular expression in prefix notation, and the target
  variable).
* The bound `k` is first capped at the size of the instance, `min k (Problem.size I)`
  (`cappedBound`), and then written in unary: it is the number of positions carrying the token
  `kUnit`, which are placed at the end of the string.

A token string is read back by `parse`, a total function: it runs a stack machine over the
string from right to left, and returns the instance whose alphabet is the set of letters it
collected, whose query is the list of disjuncts it collected, and whose bound is the number of
`kUnit` positions. Strings that are not encodings are read as some instance too.

The decision problem `problem q` holds on a structure when the structure spells a token string
(`Spells`) whose parse is a yes-instance of `Problem.IsYes q`. Well-formedness
(`wfSentence`) states that `lt` is a strict linear order and that every element carries
exactly one token, i.e. that the structure spells some token string.
-/

open Problem

namespace Spec

/-! ### Tokens and the encoding of instances as token strings -/

/-- The tokens of the string encoding of an instance:
* `d0`, `d1`: binary digits, least significant first; `stop` closes a number;
* `letter`: introduces a letter of the alphabet;
* `disj`: introduces a disjunct (a CRPQ) of the query;
* `out`: introduces an output variable of the current disjunct;
* `atom`: introduces an atom `x —r→ y` of the current disjunct;
* `zero`, `eps`, `chr`, `plus`, `comp`, `star`: the constructors of regular expressions,
  written in prefix notation (`chr` is followed by the letter);
* `kUnit`: one unit of the (capped) bound `k`. -/
inductive Tok : Type
  | d0 | d1 | stop | letter | disj | out | atom | zero | eps | chr | plus | comp | star | kUnit
  deriving DecidableEq, Repr

/-- The list of all tokens. -/
def allToks : List Tok :=
  [.d0, .d1, .stop, .letter, .disj, .out, .atom, .zero, .eps, .chr, .plus, .comp, .star, .kUnit]

/-- Every token is in `allToks`. -/
theorem mem_allToks (t : Tok) : t ∈ allToks := by cases t <;> simp [allToks]

/-- There are finitely many tokens. -/
instance : Fintype Tok := Fintype.ofList allToks mem_allToks

/-- The binary digits of `n`, least significant first (none for `0`). -/
def bitToks (n : ℕ) : List Tok :=
  if n = 0 then [] else (if n % 2 = 0 then Tok.d0 else Tok.d1) :: bitToks (n / 2)
termination_by n
decreasing_by omega

/-- A natural number (a letter or a variable): its binary digits, closed by `stop`. -/
def numToks (n : ℕ) : List Tok := bitToks n ++ [Tok.stop]

/-- A regular expression, in prefix notation. -/
def reToks : RegularExpression ℕ → List Tok
  | .zero => [.zero]
  | .epsilon => [.eps]
  | .char a => .chr :: numToks a
  | .plus r s => .plus :: (reToks r ++ reToks s)
  | .comp r s => .comp :: (reToks r ++ reToks s)
  | .star r => .star :: reToks r

/-- An output variable. -/
def outToks (z : ℕ) : List Tok := .out :: numToks z

/-- An atom `x —r→ y`: `atom`, then `x`, `r` and `y`. -/
def atomToks (a : ℕ × RegularExpression ℕ × ℕ) : List Tok :=
  .atom :: (numToks a.1 ++ reToks a.2.1 ++ numToks a.2.2)

/-- A CRPQ: `disj`, then its output variables in order, then its atoms in order. -/
def crpqToks (γ : CRPQ) : List Tok :=
  .disj :: (γ.outputs.flatMap outToks ++ γ.atoms.flatMap atomToks)

/-- A letter of the alphabet. -/
def letterToks (a : ℕ) : List Tok := .letter :: numToks a

/-- The bound `k` capped at the size of the instance: `min k (Problem.size I)`. -/
def cappedBound (I : Instance) : ℕ := min I.bound (Problem.size I)

/-- The token string of an instance: the letters of the alphabet in increasing order, the
disjuncts of the query in order, and `cappedBound I` copies of `kUnit`. -/
def toks (I : Instance) : List Tok :=
  (I.alphabet.sort (· ≤ ·)).flatMap letterToks ++ I.query.flatMap crpqToks ++
    List.replicate (cappedBound I) .kUnit

/-! ### Reading a token string back -/

/-- The values on the stack of the parser: numbers, regular expressions, the body of a
disjunct being read (its output variables and its atoms, read so far), CRPQs and letters. -/
inductive Item : Type
  | num (n : ℕ)
  | re (r : RegularExpression ℕ)
  | body (outs : List ℕ) (atoms : List (ℕ × RegularExpression ℕ × ℕ))
  | crpq (γ : CRPQ)
  | letter (a : ℕ)

/-- The CRPQ of a CRPQ item. -/
def Item.getCrpq? : Item → Option CRPQ
  | .crpq γ => some γ
  | _ => none

/-- The letter of a letter item. -/
def Item.getLetter? : Item → Option ℕ
  | .letter a => some a
  | _ => none

/-- One step of the parser, reading a token, the string being read from right to left (the
head of the list is the top of the stack). A digit updates the number on top of the stack
(`2n` or `2n + 1`) and `stop` pushes the number `0`; regular-expression constructors pop their
arguments and push the expression; `letter` pops a number and pushes the letter. `atom` pops
a number, an expression and a number, and adds the atom in front of the atoms of the body on
top of the stack (a new body if there is none); `out` pops a number and adds it in front of
the output variables of the body on top of the stack (a new body if there is none); `disj`
turns the body on top of the stack into the CRPQ with these outputs and atoms (the CRPQ
with no output and no atom if there is no body). `kUnit` is skipped. A token whose
arguments are missing leaves the stack unchanged. -/
def step : Tok → List Item → List Item
  | .d0, s => match s with
    | .num n :: s => .num (2 * n) :: s
    | s => s
  | .d1, s => match s with
    | .num n :: s => .num (2 * n + 1) :: s
    | s => s
  | .stop, s => .num 0 :: s
  | .zero, s => .re .zero :: s
  | .eps, s => .re .epsilon :: s
  | .chr, s => match s with
    | .num a :: s => .re (.char a) :: s
    | s => s
  | .plus, s => match s with
    | .re r :: .re r' :: s => .re (.plus r r') :: s
    | s => s
  | .comp, s => match s with
    | .re r :: .re r' :: s => .re (.comp r r') :: s
    | s => s
  | .star, s => match s with
    | .re r :: s => .re (.star r) :: s
    | s => s
  | .out, s => match s with
    | .num z :: .body os as :: s => .body (z :: os) as :: s
    | .num z :: s => .body [z] [] :: s
    | s => s
  | .atom, s => match s with
    | .num x :: .re r :: .num y :: .body os as :: s => .body os ((x, r, y) :: as) :: s
    | .num x :: .re r :: .num y :: s => .body [] [(x, r, y)] :: s
    | s => s
  | .disj, s => match s with
    | .body os as :: s => .crpq ⟨os, as⟩ :: s
    | s => .crpq ⟨[], []⟩ :: s
  | .letter, s => match s with
    | .num a :: s => .letter a :: s
    | s => s
  | .kUnit, s => s

/-- Run the parser over a token string, from right to left, from the stack `s`. -/
def run (l : List Tok) (s : List Item) : List Item := l.foldr step s

/-- The instance read from a token string: the letters and the CRPQs left on the stack by the
parser (in order), and, as the bound, the number of `kUnit` positions. -/
def parse (l : List Tok) : Instance :=
  { alphabet := ((run l []).filterMap Item.getLetter?).toFinset
    query := (run l []).filterMap Item.getCrpq?
    bound := l.count .kUnit }

/-! ### Parsing an encoded instance -/

/-- Running over the empty string. -/
@[simp] theorem run_nil (s : List Item) : run [] s = s := rfl
/-- Running over a token followed by a string. -/
@[simp] theorem run_cons (t : Tok) (l : List Tok) (s : List Item) :
    run (t :: l) s = step t (run l s) := rfl
/-- Running over a concatenation. -/
@[simp] theorem run_append (l l' : List Tok) (s : List Item) :
    run (l ++ l') s = run l (run l' s) := List.foldr_append

/-- The binary digits of `n` turn `0` into `n`. -/
theorem run_bitToks (n : ℕ) (s : List Item) : run (bitToks n) (.num 0 :: s) = .num n :: s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bitToks]
    split_ifs with h0 h2
    · subst h0; rfl
    · rw [run_cons, ih (n / 2) (by omega)]
      simp only [step]
      congr 2; omega
    · rw [run_cons, ih (n / 2) (by omega)]
      simp only [step]
      congr 2; omega

/-- A number pushes the number. -/
@[simp] theorem run_numToks (n : ℕ) (s : List Item) : run (numToks n) s = .num n :: s := by
  simp [numToks, step, run_bitToks]

/-- A regular expression pushes the expression. -/
@[simp] theorem run_reToks (r : RegularExpression ℕ) (s : List Item) :
    run (reToks r) s = .re r :: s := by
  induction r generalizing s with
  | zero => rfl
  | epsilon => rfl
  | char a => simp [reToks, step]
  | plus r r' ih ih' => simp [reToks, ih, ih', step]
  | comp r r' ih ih' => simp [reToks, ih, ih', step]
  | star r ih => simp [reToks, ih, step]

/-- A stack whose top is not a body item. -/
def NoBodyTop (s : List Item) : Prop := ∀ os as s', s ≠ .body os as :: s'

/-- The stack `s` with the body of outputs `os` and atoms `as` on top, if it is not empty. -/
def pushBody (os : List ℕ) (as : List (ℕ × RegularExpression ℕ × ℕ)) (s : List Item) :
    List Item :=
  if os = [] ∧ as = [] then s else .body os as :: s

/-- An atom read on a stack whose top is not a body starts a body. -/
theorem step_atom_noBody (x y : ℕ) (r : RegularExpression ℕ) (s : List Item) (hs : NoBodyTop s) :
    step .atom (.num x :: .re r :: .num y :: s) = .body [] [(x, r, y)] :: s := by
  rcases s with _ | ⟨it, s⟩
  · rfl
  · cases it with
    | body os as => exact absurd rfl (hs os as s)
    | _ => rfl

/-- An output variable read on a stack whose top is not a body starts a body. -/
theorem step_out_noBody (z : ℕ) (s : List Item) (hs : NoBodyTop s) :
    step .out (.num z :: s) = .body [z] [] :: s := by
  rcases s with _ | ⟨it, s⟩
  · rfl
  · cases it with
    | body os as => exact absurd rfl (hs os as s)
    | _ => rfl

/-- `disj` read on a stack whose top is not a body pushes the empty CRPQ. -/
theorem step_disj_noBody (s : List Item) (hs : NoBodyTop s) :
    step .disj s = .crpq ⟨[], []⟩ :: s := by
  rcases s with _ | ⟨it, s⟩
  · rfl
  · cases it with
    | body os as => exact absurd rfl (hs os as s)
    | _ => rfl

/-- Atoms read on a body add to its atoms. -/
theorem run_atoms_body (as : List (ℕ × RegularExpression ℕ × ℕ)) (os : List ℕ)
    (as' : List (ℕ × RegularExpression ℕ × ℕ)) (s : List Item) :
    run (as.flatMap atomToks) (.body os as' :: s) = .body os (as ++ as') :: s := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [atomToks, ih, step]

/-- Atoms read on a stack whose top is not a body push a body with these atoms. -/
theorem run_atoms (as : List (ℕ × RegularExpression ℕ × ℕ)) (s : List Item)
    (hs : NoBodyTop s) : run (as.flatMap atomToks) s = pushBody [] as s := by
  rcases List.eq_nil_or_concat as with h | ⟨L, b, rfl⟩
  · subst h; rfl
  · rw [List.concat_eq_append, List.flatMap_append, run_append]
    have : run ([b].flatMap atomToks) s = .body [] [b] :: s := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, atomToks, run_cons,
        run_append, run_numToks, run_reToks]
      exact step_atom_noBody _ _ _ _ hs
    rw [this, run_atoms_body]
    simp [pushBody]

/-- Output variables read on a body add to its outputs. -/
theorem run_outs_body (zs os : List ℕ) (as : List (ℕ × RegularExpression ℕ × ℕ))
    (s : List Item) :
    run (zs.flatMap outToks) (.body os as :: s) = .body (zs ++ os) as :: s := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [outToks, ih, step]

/-- Output variables read on a stack whose top is not a body push a body with these
outputs. -/
theorem run_outs (zs : List ℕ) (s : List Item) (hs : NoBodyTop s) :
    run (zs.flatMap outToks) s = pushBody zs [] s := by
  rcases List.eq_nil_or_concat zs with h | ⟨L, b, rfl⟩
  · subst h; rfl
  · rw [List.concat_eq_append, List.flatMap_append, run_append]
    have : run ([b].flatMap outToks) s = .body [b] [] :: s := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, outToks, run_cons,
        run_numToks]
      exact step_out_noBody _ _ hs
    rw [this, run_outs_body]
    simp [pushBody]

/-- A CRPQ pushes the CRPQ, on a stack whose top is not a body item. -/
theorem run_crpqToks (γ : CRPQ) (s : List Item) (hs : NoBodyTop s) :
    run (crpqToks γ) s = .crpq γ :: s := by
  obtain ⟨os, as⟩ := γ
  simp only [crpqToks, run_cons, run_append]
  rw [run_atoms _ _ hs]
  by_cases ha : as = []
  · subst ha
    simp only [pushBody, and_true, ite_true]
    rw [run_outs _ _ hs]
    by_cases ho : os = []
    · subst ho
      simp only [pushBody, and_self, ite_true]
      exact step_disj_noBody s hs
    · simp [pushBody, ho, step]
  · simp only [pushBody, ha, and_false, ite_false]
    rw [run_outs_body]
    simp [step]

/-- A list of CRPQs pushes the CRPQs. -/
theorem run_query (Q : List CRPQ) (s : List Item) (hs : NoBodyTop s) :
    run (Q.flatMap crpqToks) s = Q.map Item.crpq ++ s := by
  induction Q with
  | nil => rfl
  | cons γ Q ih =>
    rw [List.flatMap_cons, run_append, ih, run_crpqToks]
    · rfl
    · cases Q with
      | nil => exact hs
      | cons γ' Q => intro os as s' h; simp at h

/-- Letters push letter items. -/
@[simp] theorem run_letters (as : List ℕ) (s : List Item) :
    run (as.flatMap letterToks) s = as.map Item.letter ++ s := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [letterToks, ih, step]

/-- `kUnit` tokens are skipped. -/
@[simp] theorem run_kUnits (m : ℕ) (s : List Item) : run (List.replicate m .kUnit) s = s := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih, step]

/-- Binary digits contain no `kUnit`. -/
theorem kUnit_not_mem_bitToks (n : ℕ) : Tok.kUnit ∉ bitToks n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bitToks]
    split_ifs with h0 h2
    · simp
    · simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih _ (by omega)
    · simp only [List.mem_cons, reduceCtorEq, false_or]; exact ih _ (by omega)

/-- Numbers contain no `kUnit`. -/
theorem kUnit_not_mem_numToks (n : ℕ) : Tok.kUnit ∉ numToks n := by
  simp [numToks, kUnit_not_mem_bitToks]

/-- Regular expressions contain no `kUnit`. -/
theorem kUnit_not_mem_reToks (r : RegularExpression ℕ) : Tok.kUnit ∉ reToks r := by
  induction r with
  | zero => simp [reToks]
  | epsilon => simp [reToks]
  | char a => simp [reToks, kUnit_not_mem_numToks]
  | plus r r' ih ih' => simp [reToks, ih, ih']
  | comp r r' ih ih' => simp [reToks, ih, ih']
  | star r ih => simp [reToks, ih]

/-- Parsing the encoding of `I` gives back `I`, with its bound capped. -/
theorem parse_toks (I : Instance) :
    parse (toks I) = { I with bound := cappedBound I } := by
  have hrun : run (toks I) [] =
      (I.alphabet.sort (· ≤ ·)).map Item.letter ++ I.query.map Item.crpq := by
    simp only [toks, run_append, run_kUnits, run_letters]
    rw [run_query _ _ (fun _ _ _ h => by simp at h)]
    simp
  have hcount : (toks I).count .kUnit = cappedBound I := by
    have h1 : ((I.alphabet.sort (· ≤ ·)).flatMap letterToks).count Tok.kUnit = 0 :=
      List.count_eq_zero.mpr (by simp [letterToks, kUnit_not_mem_numToks])
    have h2 : (I.query.flatMap crpqToks).count Tok.kUnit = 0 :=
      List.count_eq_zero.mpr (by
        simp [crpqToks, outToks, atomToks, kUnit_not_mem_numToks, kUnit_not_mem_reToks])
    simp [toks, List.count_append, h1, h2]
  cases I with
  | mk A Q k =>
    simp only [parse, hrun, hcount]
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def, Item.getLetter?,
      Item.getCrpq?, Finset.sort_toFinset]

/-! ### Capping the bound -/

/-- Candidates for a bound are candidates for a larger bound. -/
theorem candidate_mono {I J : Instance} {Δ : UCRPQ} (hA : J.alphabet = I.alphabet)
    (hQ : J.query = I.query) (hk : I.bound ≤ J.bound) (h : Candidate I Δ) : Candidate J Δ := by
  unfold Candidate at *
  rw [hA, hQ]
  exact ⟨h.1, fun δ hδ => ⟨(h.2 δ hδ).1, (h.2 δ hδ).2.1.trans hk, (h.2 δ hδ).2.2⟩⟩

/-- Sizes of numbers are positive. -/
theorem one_le_natSize (n : ℕ) : 1 ≤ natSize n := by simp [natSize]

/-- The number of atoms of a CRPQ is at most its size. -/
theorem numAtoms_le_crpqSize (γ : CRPQ) : γ.numAtoms ≤ crpqSize γ := by
  have h := List.length_le_sum_of_one_le
    (γ.atoms.map (fun a => natSize a.1 + regexSize a.2.1 + natSize a.2.2))
    (by
      intro i hi
      simp only [List.mem_map] at hi
      obtain ⟨a, -, rfl⟩ := hi
      have := one_le_natSize a.1
      omega)
  simp only [List.length_map] at h
  unfold CRPQ.numAtoms crpqSize
  omega

/-- The number of atoms of a disjunct is at most the size of the instance. -/
theorem numAtoms_le_size (I : Instance) (γ : CRPQ) (hγ : γ ∈ I.query) :
    γ.numAtoms ≤ Problem.size I := by
  have h1 := numAtoms_le_crpqSize γ
  have h2 : crpqSize γ ≤ (I.query.map crpqSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hγ)
  unfold Problem.size
  omega

/-- Equivalence is reflexive. -/
theorem equiv_refl (A : Finset ℕ) (Γ : UCRPQ) : UCRPQ.Equiv A Γ Γ :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

/-- Capping the bound at the size of the instance does not change the answer. -/
theorem isYes_capped (q : Param) (I : Instance) :
    IsYes q { I with bound := cappedBound I } ↔ IsYes q I := by
  have hle : cappedBound I ≤ I.bound := min_le_left _ _
  by_cases hk : I.bound ≤ Problem.size I
  · have : cappedBound I = I.bound := min_eq_left hk
    rw [this]
  · have hcap : cappedBound I = Problem.size I := min_eq_right (by omega)
    cases q with
    | crpq =>
      simp only [IsYes]
      constructor
      · rintro ⟨hok, hlen, δ, hc, he⟩
        exact ⟨hok, hlen, δ, candidate_mono (I := { I with bound := cappedBound I }) (J := I) rfl rfl hle hc, he⟩
      · rintro ⟨hok, hlen, -⟩
        refine ⟨hok, hlen, ?_⟩
        obtain ⟨γ, hγ⟩ : ∃ γ, I.query = [γ] := List.length_eq_one_iff.mp hlen
        refine ⟨γ, ?_, ?_⟩
        · refine ⟨fun a ha b hb => by simp_all, fun δ hδ => ?_⟩
          simp only [List.mem_singleton] at hδ
          subst hδ
          have hmem : δ ∈ I.query := by simp [hγ]
          refine ⟨(hok.1 δ hmem).1, ?_, fun γ' hγ' => ?_⟩
          · show δ.numAtoms ≤ cappedBound I
            rw [hcap]; exact numAtoms_le_size I δ hmem
          · change γ' ∈ I.query at hγ'
            rw [hγ, List.mem_singleton] at hγ'
            rw [hγ']
        · rw [hγ]; exact equiv_refl _ _
    | ucrpq =>
      simp only [IsYes]
      constructor
      · rintro ⟨hok, Δ, hc, he⟩
        exact ⟨hok, Δ, candidate_mono (I := { I with bound := cappedBound I }) (J := I) rfl rfl hle hc, he⟩
      · rintro ⟨hok, -⟩
        refine ⟨hok, I.query, ⟨hok.2, fun δ hδ => ⟨(hok.1 δ hδ).1, ?_, fun γ' hγ' => ?_⟩⟩,
          equiv_refl _ _⟩
        · show δ.numAtoms ≤ cappedBound I
          rw [hcap]; exact numAtoms_le_size I δ hδ
        · exact hok.2 δ hδ γ' hγ'

/-! ### The length of the encoding -/

/-- The binary length of a positive number. -/
theorem size_div_two (n : ℕ) (h : n ≠ 0) : Nat.size n = Nat.size (n / 2) + 1 := by
  have hb : Nat.bit (n % 2 == 1) (n / 2) = n := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
  conv_lhs => rw [← hb]
  rw [Nat.size_bit (by rw [hb]; exact h)]

/-- The number of binary digits of `n` is its binary length. -/
theorem length_bitToks (n : ℕ) : (bitToks n).length = Nat.size n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bitToks]
    split_ifs with h0 h2
    · subst h0; rfl
    · rw [List.length_cons, ih _ (by omega), size_div_two n h0]
    · rw [List.length_cons, ih _ (by omega), size_div_two n h0]

/-- A number takes `natSize n` tokens. -/
@[simp] theorem length_numToks (n : ℕ) : (numToks n).length = natSize n := by
  simp [numToks, length_bitToks, natSize]

/-- A regular expression takes `regexSize r` tokens. -/
@[simp] theorem length_reToks (r : RegularExpression ℕ) : (reToks r).length = regexSize r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char a => simp [reToks, regexSize]; omega
  | plus r r' ih ih' => simp [reToks, regexSize, ih, ih']; omega
  | comp r r' ih ih' => simp [reToks, regexSize, ih, ih']; omega
  | star r ih => simp [reToks, regexSize, ih]; omega

/-- The tokens of the alphabet and of the query. -/
def mainToks (I : Instance) : List Tok :=
  (I.alphabet.sort (· ≤ ·)).flatMap letterToks ++ I.query.flatMap crpqToks

/-- The part of the size of an instance not due to the bound. -/
def mainSize (I : Instance) : ℕ := I.alphabet.sum natSize + (I.query.map crpqSize).sum

/-- Sums of lists are monotone. -/
theorem sum_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Sums of lists are additive. -/
theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- The length of the tokens of a CRPQ, against its size. -/
theorem length_crpqToks (γ : CRPQ) :
    crpqSize γ ≤ (crpqToks γ).length ∧ (crpqToks γ).length ≤ 2 * crpqSize γ := by
  have ho : (γ.outputs.flatMap outToks).length = (γ.outputs.map (fun z => 1 + natSize z)).sum := by
    simp only [List.length_flatMap, outToks, List.length_cons, length_numToks]
    congr 1; apply List.map_congr_left; intro z _; omega
  have ha : (γ.atoms.flatMap atomToks).length =
      (γ.atoms.map (fun a => 1 + (natSize a.1 + regexSize a.2.1 + natSize a.2.2))).sum := by
    simp only [List.length_flatMap, atomToks, List.length_cons, List.length_append,
      length_numToks, length_reToks]
    congr 1; apply List.map_congr_left; intro z _; omega
  have ho2 := sum_map_add γ.outputs (fun _ => 1) natSize
  have ha2 := sum_map_add γ.atoms (fun _ => 1) (fun a => natSize a.1 + regexSize a.2.1 + natSize a.2.2)
  have hol := sum_le_sum_map γ.outputs (fun _ => 1) natSize (fun z _ => one_le_natSize z)
  have hal := sum_le_sum_map γ.atoms (fun _ => 1)
    (fun a => natSize a.1 + regexSize a.2.1 + natSize a.2.2)
    (fun a _ => by have := one_le_natSize a.1; omega)
  simp only [crpqToks, List.length_cons, List.length_append, ho, ha, crpqSize]
  omega

/-- The length of the tokens of the alphabet and of the query, against their size. -/
theorem length_mainToks (I : Instance) :
    mainSize I ≤ (mainToks I).length ∧ (mainToks I).length ≤ 2 * mainSize I := by
  have hl : ((I.alphabet.sort (· ≤ ·)).flatMap letterToks).length =
      ((I.alphabet.sort (· ≤ ·)).map (fun a => 1 + natSize a)).sum := by
    simp only [List.length_flatMap, letterToks, List.length_cons, length_numToks]
    congr 1; apply List.map_congr_left; intro z _; omega
  have hsort : ∀ f : ℕ → ℕ, ((I.alphabet.sort (· ≤ ·)).map f).sum = I.alphabet.sum f := fun f => by
    rw [((Finset.sort_perm_toList I.alphabet (· ≤ ·)).map f).sum_eq, Finset.sum_map_toList]
  have hl2 := sum_map_add (I.alphabet.sort (· ≤ ·)) (fun _ => 1) natSize
  have hll := sum_le_sum_map (I.alphabet.sort (· ≤ ·)) (fun _ => 1) natSize
    (fun z _ => one_le_natSize z)
  rw [hsort natSize] at hl2 hll
  have hq : (I.query.flatMap crpqToks).length = (I.query.map (fun γ => (crpqToks γ).length)).sum :=
    List.length_flatMap
  have hq1 := sum_le_sum_map I.query crpqSize (fun γ => (crpqToks γ).length)
    (fun γ _ => (length_crpqToks γ).1)
  have hq2 := sum_le_sum_map I.query (fun γ => (crpqToks γ).length) (fun γ => 2 * crpqSize γ)
    (fun γ _ => (length_crpqToks γ).2)
  have hq3 : (I.query.map (fun γ => 2 * crpqSize γ)).sum = 2 * (I.query.map crpqSize).sum := by
    rw [List.sum_map_mul_left]
  simp only [mainToks, List.length_append, hl, hq, mainSize]
  omega

/-- The token string, split into its main part and the bound. -/
theorem toks_eq (I : Instance) : toks I = mainToks I ++ List.replicate (cappedBound I) .kUnit := rfl

/-- The size, split into its main part and the bound. -/
theorem size_eq (I : Instance) : Problem.size I = mainSize I + natSize I.bound := rfl

/-- The binary size of `n` is at most `n + 1`. -/
theorem natSize_le (n : ℕ) : natSize n ≤ n + 1 := by
  have : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold natSize; omega

/-- The token string is at most linear in the size. -/
theorem length_toks_le (I : Instance) : (toks I).length ≤ 3 * (Problem.size I + 1) := by
  have h1 := length_mainToks I
  have h2 : cappedBound I ≤ Problem.size I := min_le_right _ _
  have h3 := size_eq I
  rw [toks_eq, List.length_append, List.length_replicate]
  omega

/-- The size is at most linear in the length of the token string. -/
theorem size_le_length_toks (I : Instance) : Problem.size I ≤ 1 * ((toks I).length + 1) := by
  have h1 := length_mainToks I
  have h3 := size_eq I
  have h4 := natSize_le I.bound
  rw [toks_eq, List.length_append, List.length_replicate]
  unfold cappedBound
  rcases le_total I.bound (Problem.size I) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

/-! ### The vocabulary -/

open FirstOrder Language Structure DescriptiveComplexity

/-- The relation symbols: the binary order `lt` on positions, and one unary symbol `tok t`
per token `t`. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | tok : Tok → Rel 1
  deriving DecidableEq

/-- The vocabulary of token strings. -/
protected def Lang : FirstOrder.Language := ⟨fun _ => Empty, Rel⟩

/-- The vocabulary is relational. -/
instance : Spec.Lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary of both problems: token strings. -/
abbrev L (_q : Param) : FirstOrder.Language := Spec.Lang

/-- The vocabulary is relational. -/
instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order on positions. -/
abbrev ltR : Spec.Lang.Relations 2 := Rel.lt

/-- The positions carrying the token `t`. -/
abbrev tokR (t : Tok) : Spec.Lang.Relations 1 := Rel.tok t

section Spells

variable {A : Type} [Spec.Lang.Structure A]

/-- The structure `A` spells the token string `l`: there is a bijection from `A` onto the
positions of `l` that maps `lt` onto the order of positions, and under which an element
carries the token `t` exactly when the corresponding position of `l` holds `t`. -/
def Spells (A : Type) [Spec.Lang.Structure A] (l : List Tok) : Prop :=
  ∃ e : A ≃ Fin l.length, (∀ a b : A, RelMap ltR ![a, b] ↔ e a < e b) ∧
    ∀ (a : A) (t : Tok), RelMap (tokR t) ![a] ↔ l.get (e a) = t

/-- Spelling a string is invariant under isomorphism. -/
theorem spells_of_equiv {B : Type} [Spec.Lang.Structure B] (φ : A ≃[Spec.Lang] B) {l : List Tok}
    (h : Spells A l) : Spells B l := by
  obtain ⟨e, hlt, htok⟩ := h
  refine ⟨φ.toEquiv.symm.trans e, fun b b' => ?_, fun b t => ?_⟩
  · have := φ.map_rel ltR ![φ.symm b, φ.symm b']
    have hc : (φ ∘ ![φ.symm b, φ.symm b']) = ![b, b'] := by
      funext i; fin_cases i <;> simp
    rw [hc] at this
    rw [this, hlt]; rfl
  · have := φ.map_rel (tokR t) ![φ.symm b]
    have hc : (φ ∘ ![φ.symm b]) = ![b] := by
      funext i; fin_cases i; simp
    rw [hc] at this
    rw [this, htok]; rfl

/-- A structure spells at most one string. -/
theorem spells_unique {l l' : List Tok} (h : Spells A l) (h' : Spells A l') : l = l' := by
  obtain ⟨e, hlt, htok⟩ := h
  obtain ⟨e', hlt', htok'⟩ := h'
  let g : Fin l.length ≃ Fin l'.length := e.symm.trans e'
  have hg : ∀ i j, g i < g j ↔ i < j := fun i j => by
    simp only [g, Equiv.trans_apply]
    rw [← hlt', hlt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let o : Fin l.length ≃o Fin l'.length :=
    { toEquiv := g
      map_rel_iff' := fun {i j} => by
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hg, g.injective.eq_iff] }
  have hlen : l.length = l'.length := by
    simpa using Fintype.card_congr g
  refine List.ext_get hlen fun n h1 h2 => ?_
  have ho : o ⟨n, h1⟩ = ⟨n, h2⟩ := Fin.ext (Fin.coe_orderIso_apply o _)
  have hgo : e' (e.symm ⟨n, h1⟩) = ⟨n, h2⟩ := ho
  have := (htok (e.symm ⟨n, h1⟩) (l.get ⟨n, h1⟩)).mpr (by rw [Equiv.apply_symm_apply])
  rw [htok', hgo] at this
  exact this.symm

end Spells

/-! ### Well-formedness -/

/-- Well-formedness: `lt` is a strict linear order (irreflexive, transitive, total), and every
element carries exactly one token. -/
def WFProp (A : Type) [Spec.Lang.Structure A] : Prop :=
  (∀ a : A, ¬ RelMap ltR ![a, a]) ∧
  (∀ a b c : A, RelMap ltR ![a, b] → RelMap ltR ![b, c] → RelMap ltR ![a, c]) ∧
  (∀ a b : A, RelMap ltR ![a, b] ∨ a = b ∨ RelMap ltR ![b, a]) ∧
  (∀ a : A, ∃ t, RelMap (tokR t) ![a]) ∧
  (∀ (a : A) (t t' : Tok), RelMap (tokR t) ![a] → RelMap (tokR t') ![a] → t = t')

/-- The first-order sentence expressing `WFProp`. -/
noncomputable def wfSentence (_q : Param) : (L _q).Sentence :=
  fo% (∀ x, ¬ ltR(x, x)) ∧ (∀ x y z, ltR(x, y) ∧ ltR(y, z) → ltR(x, z)) ∧
    (∀ x y, ltR(x, y) ∨ x ≐ y ∨ ltR(y, x)) ∧ (∀ x, ⋁ t : Tok, (tokR t)(x)) ∧
    (∀ x, ⋀ t : Tok, (tokR t)(x) → ⋀ t' : {t' : Tok // t' ≠ t}, ¬ (tokR t'.1)(x))

/-- The meaning of the well-formedness sentence. -/
theorem realize_wfSentence (q : Param) (A : Type) [Spec.Lang.Structure A] :
    A ⊨ wfSentence q ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Formula.realize_iSup, Formula.realize_iInf,
    Term.realize_var, Sum.elim_inr, WFProp]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun a => h1 (fun _ => a), fun a b c hab hbc => h2 ![a, b, c] ⟨hab, hbc⟩,
      fun a b => h3 ![a, b], fun a => h4 (fun _ => a), fun a t t' ht ht' => ?_⟩
    by_contra hne
    exact h5 (fun _ => a) t ht ⟨t', Ne.symm hne⟩ ht'
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun i => h1 (i 0), fun i h => h2 (i 0) (i 1) (i 2) h.1 h.2,
      fun i => h3 (i 0) (i 1), fun i => h4 (i 0),
      fun i t ht t' ht' => t'.2 (h5 (i 0) t t'.1 ht ht').symm⟩

/-! ### The problem -/

/-- The problem on finite structures: the structure spells a token string whose parse is a
yes-instance of the minimization problem `q`. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := ∃ l : List Tok, Spells A l ∧ IsYes q (parse l)
  iso_invariant φ :=
    ⟨fun ⟨l, hs, hy⟩ => ⟨l, spells_of_equiv φ hs, hy⟩,
      fun ⟨l, hs, hy⟩ => ⟨l, spells_of_equiv φ.symm hs, hy⟩⟩

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ### The encoding -/

/-- The relations of the encoding of `I`, on the positions of `toks I`: `lt` is the order of
positions, and `tok t` holds at the positions holding `t`. -/
def encRel (I : Instance) : ∀ {n : ℕ}, Rel n → (Fin n → Fin (toks I).length) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .tok t, x => decide ((toks I).get (x 0) = t)

/-- The encoding of an instance: the token string `toks I`, its positions as universe. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ I := Fin (toks I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R x := encRel I R x
  card_le := Encoding.linear_bound (c := 3) fun I => by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using length_toks_le I
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using size_le_length_toks I

/-- The size of the encoding is the size of the instance. -/
theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-- The encoding of `I` spells `toks I`. -/
theorem spells_encoding (q : Param) (I : Instance) :
    Spells ((encoding q).Univ I) (toks I) := by
  refine ⟨Equiv.refl _, fun a b => ?_, fun a t => ?_⟩
  · change encRel I Rel.lt ![a, b] = true ↔ _
    simp only [encRel, decide_eq_true_eq]; exact Iff.rfl
  · change encRel I (Rel.tok t) ![a] = true ↔ _
    simp only [encRel, decide_eq_true_eq]; exact Iff.rfl

/-- Encoded instances are well-formed. -/
theorem wfProp_encoding (q : Param) (I : Instance) : WFProp ((encoding q).Univ I) := by
  obtain ⟨e, hlt, htok⟩ := spells_encoding q I
  refine ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b => ?_, fun a => ⟨_, (htok a _).mpr rfl⟩,
    fun a t t' ht ht' => ((htok a t).mp ht).symm.trans ((htok a t').mp ht')⟩
  · rw [hlt]; exact lt_irrefl _
  · rw [hlt] at *; exact hab.trans hbc
  · rw [hlt, hlt]
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (e.injective h))
    · exact Or.inr (Or.inr h)

/-- The encoding is faithful for the problem restricted to well-formed structures. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  rw [DecisionProblem.min_holds]
  change IsYes q I ↔ _ ∧ ∃ l : List Tok, Spells _ l ∧ IsYes q (parse l)
  have hwf : wellFormed q ((encoding q).Univ I) :=
    (realize_wfSentence q _).mpr (wfProp_encoding q I)
  constructor
  · intro h
    refine ⟨hwf, toks I, spells_encoding q I, ?_⟩
    rw [parse_toks, isYes_capped]; exact h
  · rintro ⟨-, l, hl, hy⟩
    rw [← spells_unique (spells_encoding q I) hl, parse_toks, isYes_capped] at hy
    exact hy

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.Lang)

/-- The relations of a presented structure are decidable. -/
instance decRelMapPres {n : ℕ} (R : Spec.Lang.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  decidable_of_iff _ (FinPresentation.relMap_iff S R x).symm

/-- Well-formedness of a presented structure is decidable. -/
instance decWFProp : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp; infer_instance

/-- Is the presented structure well-formed? -/
def wfB : Bool := decide (WFProp (Fin S.card))

/-- The rank of an element: the number of elements below it in `lt`. -/
def rank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => RelMap ltR ![b, a]).card

/-- The token carried by an element (the first one in `allToks`; `stop` if none). -/
def tokOf (a : Fin S.card) : Tok :=
  (allToks.find? fun t => decide (RelMap (tokR t) ![a])).getD .stop

/-- The token string spelled by a presented structure: at position `i`, the token of the element
of rank `i`. -/
def readList : List Tok :=
  List.ofFn fun i : Fin S.card =>
    match (List.finRange S.card).find? (fun a => decide (rank S a = i)) with
    | some a => tokOf S a
    | none => .stop

variable {S}

/-- `find?` returns the only element satisfying the predicate. -/
theorem find?_eq_of_unique {α : Type} {p : α → Bool} {l : List α} {a : α} (ha : a ∈ l)
    (hp : p a = true) (hu : ∀ b ∈ l, p b = true → b = a) : l.find? p = some a := by
  cases h : l.find? p with
  | none => exact absurd hp (List.find?_eq_none.mp h a ha)
  | some b =>
    rw [hu b (List.mem_of_find?_eq_some h) (List.find?_some h)]

/-- A well-formed presented structure spells `readList S`. -/
theorem spells_readList (hw : WFProp (Fin S.card)) : Spells (Fin S.card) (readList S) := by
  obtain ⟨hirr, htr, htot, hex, huniq⟩ := hw
  have hmono : ∀ a b, RelMap ltR ![a, b] → rank S a < rank S b := fun a b hab => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hab,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hirr a⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact htr c a b hc hab
  have hinj : ∀ a b, rank S a = rank S b → a = b := fun a b h => by
    rcases htot a b with hab | hab | hab
    · exact absurd h (hmono a b hab).ne
    · exact hab
    · exact absurd h (hmono b a hab).ne'
  have hlt : ∀ a, rank S a < S.card := fun a => by
    have : rank S a < (Finset.univ : Finset (Fin S.card)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨a, Finset.mem_univ _,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hirr a⟩
    simpa using this
  have hlen : (readList S).length = S.card := List.length_ofFn
  let r : Fin S.card → Fin S.card := fun a => ⟨rank S a, hlt a⟩
  have hrinj : Function.Injective r := fun a b h => hinj a b (congrArg Fin.val h)
  let e : Fin S.card ≃ Fin (readList S).length :=
    (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hrinj)).trans (finCongr hlen.symm)
  have he : ∀ a, ((e a : Fin _) : ℕ) = rank S a := fun a => rfl
  refine ⟨e, fun a b => ?_, fun a t => ?_⟩
  · rw [Fin.lt_def, he, he]
    constructor
    · exact hmono a b
    · intro h
      rcases htot a b with hab | hab | hab
      · exact hab
      · subst hab; exact absurd h (lt_irrefl _)
      · exact absurd (hmono b a hab) (by omega)
  · have key : ∀ i : Fin S.card, (i : ℕ) = rank S a →
        (match (List.finRange S.card).find? (fun b => decide (rank S b = i)) with
          | some a' => tokOf S a'
          | none => Tok.stop) = tokOf S a := fun i hi => by
      rw [find?_eq_of_unique (List.mem_finRange a) (by simp [hi])
        (fun b _ hb => hinj b a (by simpa [hi] using hb))]
    have hget : (readList S).get (e a) = tokOf S a := by
      show (readList S)[(e a : ℕ)] = _
      simp only [readList, List.getElem_ofFn]
      exact key _ (he a)
    rw [hget]
    obtain ⟨t0, ht0⟩ := hex a
    have hfind : (allToks.find? fun t => decide (RelMap (tokR t) ![a])) = some t0 :=
      find?_eq_of_unique (mem_allToks t0) (by simpa using ht0)
        (fun b _ hb => huniq a b t0 (by simpa using hb) ht0)
    rw [tokOf, hfind, Option.getD_some]
    exact ⟨fun ht => huniq a t0 t ht0 ht, fun h => h ▸ ht0⟩

end Decoder

/-- The decoder: on a well-formed presented structure, the parse of the string it spells. -/
def decode (_q : Param) (S : FinPresentation Spec.Lang) : Option Instance :=
  if wfB S then some (parse (readList S)) else none

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode q
  sound S i hi := by
    unfold decode at hi
    split at hi
    · next hw =>
      rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      have hs := spells_readList (of_decide_eq_true hw)
      change _ ↔ ∃ l : List Tok, Spells _ l ∧ IsYes q (parse l)
      exact ⟨fun h => ⟨_, hs, h⟩, fun ⟨l, hl, hy⟩ => by rw [spells_unique hs hl]; exact hy⟩
    · exact absurd hi (by simp)
  total S _ hW := by
    have : wfB S = true := decide_eq_true ((realize_wfSentence q _).mp hW)
    simp [decode, this]

end Spec

/-- Corollary 6.4, item 1: the CRPQ and UCRPQ minimization problems, restricted to input
queries of path-width at most 1, are EXPSPACE-hard. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
