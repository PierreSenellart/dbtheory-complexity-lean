import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Exponential.Classes

/-!
# Strong minimality of (U)CRPQs on finite structures

The decision problems of `Problem` (Proposition 3.10 of *Minimizing Conjunctive
Regular Path Queries*: is a CRPQ, resp. a UCRPQ, strongly minimal?), stated on
finite structures of a relational vocabulary of the library, together with an
encoding of concrete queries, its faithfulness, and a decoding of well-formed
structures back to concrete queries.

## The representation

A query `Γ : Problem.Instance` is first written as a string of tokens
(`Spec.ser`):

* a number `n` is one token `num n`;
* a list of numbers (output tuple, initial states, final states) is its
  numbers followed by `close`;
* a transition `(p, a, r)` is `item, num p, num a, num r`; the transitions
  of an NFA are followed by `close`;
* an NFA is its initial states, its final states and its transitions;
* an atom `x —A→ y` is `item, num x`, the NFA `A`, then `num y`;
* a CRPQ is its output tuple, its atoms, then `close`;
* a UCRPQ is its disjuncts followed by `stop`.

Each token is weighted by the size it accounts for (`Problem.numSize n` for
`num n`, `1` for the others), and the total weight of `ser Γ` is exactly
`Problem.size Γ` (`Spec.W_ser`).

The structure encoding `Γ` (`Spec.encoding`) has one element per token,
followed by `Problem.size Γ` *bit positions*; the relation `lt` is the order
of this sequence, the unary relations `num`, `item`, `close`, `stop` give the
kind of each token, `pos` marks the bit positions, and `bit x p` holds when the
number of the token `x` has bit `1` at the place value given by the rank of
`p` among the bit positions (the first position carrying `2 ^ 0`). Numbers –
variables, NFA states and letters, which are identifiers whose values range
up to `2 ^ size` – are thus written in binary.

## The problem

A finite structure is read (`Spec.readTable`) along its order `lt`: the
elements that are not bit positions give the token string, a `num` token
standing for the number whose binary digits are given by `bit`, and the token
string is parsed (`Spec.parse`) back into a query. `Spec.problem q` holds when
`lt` is a strict linear order along which the structure reads to a query `Γ`
with `Problem.IsYes q Γ`; a structure whose token string does not parse is a
no-instance. The well-formedness sentence `Spec.wfSentence` says that `lt` is
a strict linear order, that each element has exactly one of the five kinds
`pos`, `num`, `item`, `close`, `stop`, that `bit` relates number tokens to bit
positions, and that the tokens come before the bit positions.
-/

open Problem

namespace Spec

/-- The tokens of the string representation of a query; `junk` is never produced by
`Spec.ser`, and stands for an element of a structure carrying none of the token kinds. -/
inductive Tok : Type
  | num (n : ℕ)
  | item
  | close
  | stop
  | junk
  deriving DecidableEq

/-- A list of numbers: its numbers, then `close`. -/
def serNums (l : List ℕ) : List Tok := l.map Tok.num ++ [Tok.close]

/-- A transition `(p, a, r)`: `item, num p, num a, num r`. -/
def serTrans (t : ℕ × ℕ × ℕ) : List Tok := [Tok.item, Tok.num t.1, Tok.num t.2.1, Tok.num t.2.2]

/-- An NFA: initial states, final states, transitions, then `close`. -/
def serNFA (A : NFAData) : List Tok :=
  serNums A.initial ++ serNums A.final ++ A.trans.flatMap serTrans ++ [Tok.close]

/-- An atom `x —A→ y`: `item, num x`, the NFA `A`, then `num y`. -/
def serAtom (e : AtomData) : List Tok :=
  Tok.item :: Tok.num e.src :: (serNFA e.lang ++ [Tok.num e.tgt])

/-- A CRPQ: its output tuple, its atoms, then `close`. -/
def serCRPQ (γ : CRPQData) : List Tok :=
  serNums γ.out ++ γ.atoms.flatMap serAtom ++ [Tok.close]

/-- The token string of a query: its disjuncts, then `stop`. -/
def ser (Γ : Instance) : List Tok :=
  Γ.disjuncts.flatMap serCRPQ ++ [Tok.stop]

/-- Parse a list of numbers, returning it with the remaining tokens. -/
def parseNums : List Tok → Option (List ℕ × List Tok)
  | Tok.num n :: r => (parseNums r).map fun p => (n :: p.1, p.2)
  | Tok.close :: r => some ([], r)
  | _ => none

/-- Parse a list of transitions, returning it with the remaining tokens. -/
def parseTrans : List Tok → Option (List (ℕ × ℕ × ℕ) × List Tok)
  | Tok.item :: Tok.num a :: Tok.num b :: Tok.num c :: r =>
    (parseTrans r).map fun p => ((a, b, c) :: p.1, p.2)
  | Tok.close :: r => some ([], r)
  | _ => none

/-- Parse an NFA, returning it with the remaining tokens. -/
def parseNFA (r : List Tok) : Option (NFAData × List Tok) :=
  (parseNums r).bind fun p1 => (parseNums p1.2).bind fun p2 => (parseTrans p2.2).map
    fun p3 => (⟨p1.1, p2.1, p3.1⟩, p3.2)

/-- Parse a list of atoms, returning it with the remaining tokens; the first argument
bounds the number of atoms read. -/
def parseAtoms : ℕ → List Tok → Option (List AtomData × List Tok)
  | k + 1, Tok.item :: Tok.num s :: r =>
    (parseNFA r).bind fun p1 =>
      match p1.2 with
      | Tok.num t :: r2 => (parseAtoms k r2).map fun p2 => (⟨s, p1.1, t⟩ :: p2.1, p2.2)
      | _ => none
  | _ + 1, Tok.close :: r => some ([], r)
  | _, _ => none

/-- Parse a CRPQ, returning it with the remaining tokens; the first argument bounds
the number of its atoms. -/
def parseCRPQ (k : ℕ) (r : List Tok) : Option (CRPQData × List Tok) :=
  (parseNums r).bind fun p1 => (parseAtoms k p1.2).map fun p2 => (⟨p1.1, p2.1⟩, p2.2)

/-- Parse a list of CRPQs ended by `stop`, returning it with the remaining tokens;
the arguments bound the number of atoms of each CRPQ and the number of CRPQs. -/
def parseCRPQs (m : ℕ) : ℕ → List Tok → Option (List CRPQData × List Tok)
  | 0, _ => none
  | k + 1, r =>
    if r.head? = some Tok.stop then some ([], r.tail) else
      (parseCRPQ m r).bind fun p1 => (parseCRPQs m k p1.2).map fun p2 => (p1.1 :: p2.1, p2.2)

/-- Parse a token string as a query: defined when the whole string is the token
string of a query. -/
def parse (toks : List Tok) : Option Instance :=
  match parseCRPQs toks.length toks.length toks with
  | some (ds, []) => some ⟨ds⟩
  | _ => none

/-! ### Parsing inverts writing -/

/-- Parsing inverts writing, for lists of numbers. -/
theorem parseNums_ser' (l : List ℕ) (r : List Tok) :
    parseNums (l.map Tok.num ++ Tok.close :: r) = some (l, r) := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [parseNums, ih]

/-- Parsing inverts writing, for lists of numbers. -/
theorem parseNums_ser (l : List ℕ) (r : List Tok) :
    parseNums (serNums l ++ r) = some (l, r) := by
  simpa [serNums] using parseNums_ser' l r

/-- Parsing inverts writing, for lists of transitions. -/
theorem parseTrans_ser (l : List (ℕ × ℕ × ℕ)) (r : List Tok) :
    parseTrans (l.flatMap serTrans ++ Tok.close :: r) = some (l, r) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp [serTrans, parseTrans, ih]

/-- Parsing inverts writing, for NFAs. -/
theorem parseNFA_ser (A : NFAData) (r : List Tok) :
    parseNFA (serNFA A ++ r) = some (A, r) := by
  simp only [serNFA, List.append_assoc, parseNFA, parseNums_ser, Option.bind_some,
    List.singleton_append, parseTrans_ser, Option.map_some]

/-- A list is no longer than its concatenated nonempty images. -/
theorem length_le_flatMap {α : Type} (f : α → List Tok) (hf : ∀ a, 1 ≤ (f a).length)
    (l : List α) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hf a; omega

/-- Parsing inverts writing, for lists of atoms. -/
theorem parseAtoms_ser (l : List AtomData) (r : List Tok) (k : ℕ) (hk : l.length < k) :
    parseAtoms k (l.flatMap serAtom ++ Tok.close :: r) = some (l, r) := by
  induction l generalizing k with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rfl
  | cons e l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    simp only [List.flatMap_cons, serAtom, List.cons_append, List.append_assoc, parseAtoms,
      parseNFA_ser, Option.bind_some, List.nil_append, ih k hk, Option.map_some]

/-- Parsing inverts writing, for CRPQs. -/
theorem parseCRPQ_ser (γ : CRPQData) (r : List Tok) (k : ℕ) (hk : γ.atoms.length < k) :
    parseCRPQ k (serCRPQ γ ++ r) = some (γ, r) := by
  simp only [serCRPQ, List.append_assoc, parseCRPQ, parseNums_ser, Option.bind_some,
    List.singleton_append, parseAtoms_ser _ _ _ hk, Option.map_some]

/-- Parsing inverts writing, for lists of CRPQs. -/
theorem parseCRPQs_ser (l : List CRPQData) (r : List Tok) (m k : ℕ) (hk : l.length < k)
    (hk' : ∀ γ ∈ l, γ.atoms.length < m) :
    parseCRPQs m k (l.flatMap serCRPQ ++ Tok.stop :: r) = some (l, r) := by
  induction l generalizing k with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp [parseCRPQs]
  | cons γ l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    have hh : (List.flatMap serCRPQ (γ :: l) ++ Tok.stop :: r).head? ≠ some Tok.stop := by
      cases hγ : γ.out <;> simp [serCRPQ, serNums, hγ]
    simp only [parseCRPQs, hh, ite_false]
    rw [List.flatMap_cons, List.append_assoc,
      parseCRPQ_ser _ _ _ (hk' γ (by simp)), Option.bind_some,
      ih k hk (fun γ' h => hk' γ' (by simp [h])), Option.map_some]

/-- The image of a member is no longer than the concatenated images. -/
theorem length_le_length_flatMap {α : Type} (f : α → List Tok) (l : List α) (a : α)
    (ha : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

/-- **Parsing inverts writing**: the token string of a query parses back to it. -/
theorem parse_ser (Γ : Instance) : parse (ser Γ) = some Γ := by
  have hlen : Γ.disjuncts.length < (ser Γ).length := by
    have := length_le_flatMap serCRPQ
      (fun γ => by simp only [serCRPQ, List.length_append, List.length_singleton]; omega)
      Γ.disjuncts
    simp only [ser, List.length_append, List.length_singleton]; omega
  have hat : ∀ γ ∈ Γ.disjuncts, γ.atoms.length < (ser Γ).length := by
    intro γ hγ
    have h1 := length_le_flatMap serAtom (fun e => by simp [serAtom]) γ.atoms
    have h2 := length_le_length_flatMap serCRPQ Γ.disjuncts γ hγ
    simp only [serCRPQ, List.length_append, List.length_singleton] at h2
    simp only [ser, List.length_append, List.length_singleton]; omega
  unfold parse
  rw [show ser Γ = Γ.disjuncts.flatMap serCRPQ ++ Tok.stop :: [] from rfl] at hlen hat ⊢
  rw [parseCRPQs_ser _ _ _ _ hlen hat]

/-- The size a token accounts for: `Problem.numSize n` for `num n`, `1` otherwise. -/
def weight : Tok → ℕ
  | Tok.num n => numSize n
  | _ => 1

/-- The total weight of a token string. -/
def W (l : List Tok) : ℕ := (l.map weight).sum

/-- Weight of a concatenation. -/
@[simp] theorem W_append (l l' : List Tok) : W (l ++ l') = W l + W l' := by
  simp [W]

/-- Weight of a nonempty string. -/
@[simp] theorem W_cons (t : Tok) (l : List Tok) : W (t :: l) = weight t + W l := by
  simp [W]

/-- Weight of the empty string. -/
@[simp] theorem W_nil : W [] = 0 := rfl

/-- Weight of concatenated images. -/
theorem W_flatMap {α : Type} (f : α → List Tok) (l : List α) :
    W (l.flatMap f) = (l.map fun a => W (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- A list of numbers weighs its size. -/
theorem W_serNums (l : List ℕ) : W (serNums l) = listSize l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [serNums, listSize, List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.cons_append, W_cons, weight]
    omega

/-- An NFA weighs its size. -/
theorem W_serNFA (A : NFAData) : W (serNFA A) = A.size := by
  simp only [serNFA, W_append, W_serNums, W_flatMap, NFAData.size]
  have : ∀ t : ℕ × ℕ × ℕ, W (serTrans t) = numSize t.1 + numSize t.2.1 + numSize t.2.2 + 1 := by
    intro t; simp [serTrans, weight, W]; omega
  simp only [this]
  simp [W, weight]

/-- An atom weighs its size. -/
theorem W_serAtom (e : AtomData) : W (serAtom e) = e.size := by
  simp only [serAtom, W_cons, W_append, W_serNFA, AtomData.size, weight]
  simp [W]; omega

/-- A CRPQ weighs its size. -/
theorem W_serCRPQ (γ : CRPQData) : W (serCRPQ γ) = γ.size := by
  simp only [serCRPQ, W_append, W_serNums, W_flatMap, W_serAtom, CRPQData.size]
  simp [W, weight]

/-- **The token string of a query weighs exactly its size.** -/
theorem W_ser (Γ : Instance) : W (ser Γ) = size Γ := by
  simp only [ser, W_append, W_flatMap, W_serCRPQ, size]
  simp [W, weight]

/-- Every token weighs at least one. -/
theorem one_le_weight (t : Tok) : 1 ≤ weight t := by
  cases t <;> simp [weight, numSize]

/-- A token string is no longer than its weight. -/
theorem length_le_W (l : List Tok) : l.length ≤ W l := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.length_cons, W_cons]; have := one_le_weight t; omega

/-- A token weighs at most the string containing it. -/
theorem weight_le_W {l : List Tok} {t : Tok} (h : t ∈ l) : weight t ≤ W l :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- The token string of a query has no `junk` token. -/
theorem junk_not_mem_ser (Γ : Instance) : Tok.junk ∉ ser Γ := by
  simp [ser, serCRPQ, serAtom, serNFA, serNums, serTrans]

end Spec

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of token strings with binary numbers: the order of the elements,
bit positions, the bits of the number tokens, and the kinds of tokens. -/
fo_language ucrpqTok with ut where
  /-- `lt a b`: `a` comes strictly before `b`. -/
  lt : 2
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `bit x p`: the number token `x` has bit 1 at position `p`. -/
  bit : 2
  /-- `num x`: `x` is a number token. -/
  num : 1
  /-- `item x`: `x` is an item marker. -/
  item : 1
  /-- `close x`: `x` closes a list. -/
  close : 1
  /-- `stop x`: `x` ends the query. -/
  stop : 1

/-- The vocabulary, the same for CRPQs and UCRPQs. -/
abbrev L (_q : Problem.Param) : Language := Spec.ucrpqTok

/-- The vocabulary is relational. -/
instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs (Spec.ucrpqTok.IsRelational)

/-- The number with the given binary digits, least significant first. -/
def bitsVal : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0

/-- A table of relations over `Fin n`, with the arity explicit. -/
abbrev Table (n : ℕ) : Type := (k : ℕ) → Spec.ucrpqTok.Relations k → (Fin k → Fin n) → Bool

section Read
variable {n : ℕ} (T : Table n)

/-- The bit positions of a table, in index order. -/
def posList : List (Fin n) := (List.finRange n).filter fun p => T 1 utPos ![p]

/-- The number of an element: its bits at the bit positions, the `k`-th bit position
(in index order) carrying the place value `2 ^ k`. -/
def valOf (x : Fin n) : ℕ := bitsVal ((posList T).map fun p => T 2 utBit ![x, p])

/-- The token of an element: none for a bit position; otherwise its kind, by the first
of `num`, `item`, `close`, `stop` that holds, and `junk` if none does. -/
def tokOf (x : Fin n) : Option Tok :=
  if T 1 utPos ![x] then none else some <|
    if T 1 utNum ![x] then Tok.num (valOf T x)
    else if T 1 utItem ![x] then Tok.item
    else if T 1 utClose ![x] then Tok.close
    else if T 1 utStop ![x] then Tok.stop
    else Tok.junk

/-- The token string of a table, in index order. -/
def tokens : List Tok := (List.finRange n).filterMap (tokOf T)

/-- The query a table reads to, if its token string parses. -/
def readTable : Option Problem.Instance := parse (tokens T)

end Read

section Enc
variable (i : Problem.Instance)

/-- The `k`-th token of the token string of a query, if any. -/
def tokAt (k : ℕ) : Option Tok := (ser i)[k]?

/-- Whether a token is a number token. -/
def isNumTok : Option Tok → Bool
  | some (Tok.num _) => true
  | _ => false

/-- The `j`-th binary digit of a number token (`false` for other tokens). -/
def bitTok : Option Tok → ℕ → Bool
  | some (Tok.num n), j => n.testBit j
  | _, _ => false

/-- The relations of the encoding of a query on `Fin (N + size)`, with `N` the length
of its token string: the elements below `N` are the tokens, in order, and the others
are the bit positions, the `j`-th one carrying the place value `2 ^ j`. -/
def encRel : Table ((ser i).length + Problem.size i) := fun k R =>
  match k, R with
  | _, .lt => fun x => decide (x 0 < x 1)
  | _, .pos => fun x => decide ((ser i).length ≤ (x 0).val)
  | _, .bit => fun x =>
    decide ((ser i).length ≤ (x 1).val) && bitTok (tokAt i (x 0)) ((x 1).val - (ser i).length)
  | _, .num => fun x => isNumTok (tokAt i (x 0))
  | _, .item => fun x => tokAt i (x 0) == some Tok.item
  | _, .close => fun x => tokAt i (x 0) == some Tok.close
  | _, .stop => fun x => tokAt i (x 0) == some Tok.stop

/-- Reading the binary digits of `n` from place `c` on, over `B` places. -/
theorem bitsVal_ofFn (n c B : ℕ) :
    bitsVal (List.ofFn fun j : Fin B => n.testBit (c + j)) = n / 2 ^ c % 2 ^ B := by
  induction B generalizing c with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ B ih =>
    rw [List.ofFn_succ]
    simp only [bitsVal, List.foldr_cons] at ih ⊢
    have := ih (c + 1)
    simp only [Fin.val_succ, Fin.val_zero, Nat.add_zero] at this ⊢
    have e : (fun i : Fin B => n.testBit (c + (↑i + 1))) = fun j : Fin B => n.testBit (c + 1 + ↑j) := by
      funext j; congr 1; omega
    rw [e, this, Nat.testBit_eq_decide_div_mod_eq, pow_succ 2 c, ← Nat.div_div_eq_div_mul,
      pow_succ' 2 B, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ c) with h | h <;> simp [h]

/-- `List.finRange` as `List.ofFn`. -/
theorem finRange_eq_ofFn (n : ℕ) : List.finRange n = List.ofFn id := by
  rw [List.ofFn_eq_map, List.map_id]

/-- The bit positions of the encoding table. -/
theorem posList_encRel :
    posList (encRel i) = List.ofFn fun j : Fin (Problem.size i) => Fin.natAdd (ser i).length j := by
  rw [posList, finRange_eq_ofFn, List.ofFn_add, List.filter_append]
  simp only [id]
  have h1 : List.filter (fun p => encRel i 1 utPos ![p])
      (List.ofFn fun k : Fin (ser i).length => (Fin.castLE (by omega) k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    simp [encRel]
  have h2 : List.filter (fun p => encRel i 1 utPos ![p])
      (List.ofFn fun j : Fin (Problem.size i) => (Fin.natAdd (ser i).length j)) =
      List.ofFn fun j : Fin (Problem.size i) => Fin.natAdd (ser i).length j := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    simp [encRel]
  rw [h1, h2, List.nil_append]

/-- The numbers of a query fit in `size` binary digits. -/
theorem num_lt_two_pow {n : ℕ} (h : Tok.num n ∈ ser i) : n < 2 ^ Problem.size i := by
  have h1 := weight_le_W h
  rw [W_ser] at h1
  simp only [weight, numSize] at h1
  exact lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The token of an element of the encoding table below the token count. -/
theorem tokOf_encRel_lt (k : Fin (ser i).length) :
    tokOf (encRel i) (Fin.castLE (by omega) k) = some (ser i)[k] := by
  have hk : tokAt i k = some (ser i)[k] := List.getElem?_eq_getElem k.2
  have hmem : (ser i)[k] ∈ ser i := List.getElem_mem k.2
  have hpos : encRel i 1 utPos ![Fin.castLE (by omega) k] = false := by
    simp [encRel]
  rw [tokOf, hpos]
  simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
  generalize hs : (ser i)[k] = t at hk hmem
  cases t with
  | num n =>
    have hv : valOf (encRel i) (Fin.castLE (by omega) k) = n := by
      rw [valOf, posList_encRel, List.map_ofFn]
      have : ((fun p => encRel i 2 utBit ![Fin.castLE (by omega) k, p]) ∘
          fun j : Fin (Problem.size i) => Fin.natAdd (ser i).length j) =
          fun j : Fin (Problem.size i) => n.testBit (0 + j) := by
        funext j
        simp [encRel, hk, bitTok]
      rw [this, bitsVal_ofFn, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (num_lt_two_pow i hmem)]
    have : encRel i 1 utNum ![Fin.castLE (by omega) k] = true := by
      simp [encRel, hk, isNumTok]
    simp only [this, ite_true, hv]
  | item => simp [encRel, hk, isNumTok]
  | close => simp [encRel, hk, isNumTok]
  | stop => simp [encRel, hk, isNumTok]
  | junk => exact absurd hmem (junk_not_mem_ser i)

/-- The encoding table reads to the token string of the query. -/
theorem tokens_encRel : tokens (encRel i) = ser i := by
  rw [tokens]
  rw [finRange_eq_ofFn, List.ofFn_add, List.filterMap_append]
  simp only [id]
  have h2 : List.filterMap (tokOf (encRel i))
      (List.ofFn fun j : Fin (Problem.size i) => (Fin.natAdd (ser i).length j)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    simp [tokOf, encRel]
  rw [h2, List.append_nil, List.ofFn_eq_map, List.filterMap_map]
  rw [List.filterMap_congr (f := tokOf (encRel i) ∘ fun k => Fin.castLE (by omega) k) (g := some ∘ fun k : Fin (ser i).length => (ser i)[k])
    (fun k _ => tokOf_encRel_lt i k), List.filterMap_eq_map, ← List.ofFn_eq_map]
  exact List.ofFn_getElem

end Enc

/-! ### The problem on structures -/

section Sem

variable {A : Type} [Spec.ucrpqTok.Structure A]

/-- An enumeration of a structure along its relation `lt`: index order is `lt`. -/
def OrderEnum {n : ℕ} (e : Fin n ≃ A) : Prop :=
  ∀ a b : Fin n, a < b ↔ RelMap utLt ![e a, e b]

open Classical in
/-- The relation table of a structure along an enumeration of its elements. -/
noncomputable def tableAlong {n : ℕ} (e : Fin n → A) : Table n :=
  fun _ R x => decide (RelMap R (e ∘ x))

/-- The semantics of `Spec.problem`: the structure is enumerated along `lt` (so `lt` is
a strict linear order and the structure is finite), and the table along this enumeration
reads to a query that is a yes-instance. -/
def Holds (q : Problem.Param) (A : Type) [Spec.ucrpqTok.Structure A] : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ A), OrderEnum e ∧ ∃ i, readTable (tableAlong e) = some i ∧ IsYes q i

/-- Enumerations along `lt` are unique. -/
theorem orderEnum_unique {n : ℕ} (e e' : Fin n ≃ A) (he : OrderEnum e) (he' : OrderEnum e') :
    e = e' := by
  let g : Fin n ≃ Fin n := e.trans e'.symm
  have hg : StrictMono g := by
    intro a b hab
    have h1 := (he a b).mp hab
    have : e a = e' (g a) := by simp [g]
    have : e b = e' (g b) := by simp [g]
    rw [‹e a = _›, this] at h1
    exact (he' _ _).mpr h1
  have := Subsingleton.elim (StrictMono.orderIsoOfSurjective g hg g.surjective) (OrderIso.refl _)
  ext a
  have ha : g a = a := congrArg (fun f : Fin n ≃o Fin n => f a) this
  have : e' (g a) = e a := by simp [g]
  rw [← this, ha]

/-- `Spec.Holds`, read along any given enumeration along `lt`. -/
theorem holds_iff {q : Problem.Param} {n : ℕ} (e : Fin n ≃ A) (he : OrderEnum e) :
    Holds q A ↔ ∃ i, readTable (tableAlong e) = some i ∧ IsYes q i := by
  constructor
  · rintro ⟨m, e', he', hi⟩
    have hmn : m = n := by
      simpa using Fintype.card_congr (e'.trans e.symm)
    subst hmn
    rwa [orderEnum_unique e' e he' he] at hi
  · exact fun h => ⟨n, e, he, h⟩

omit [Spec.ucrpqTok.Structure A] in
/-- Composing a pair with a function. -/
theorem comp_vec2 {B : Type} (f : A → B) (a b : A) : f ∘ ![a, b] = ![f a, f b] := by
  funext j; fin_cases j <;> rfl

/-- `Spec.Holds` transports along isomorphisms. -/
theorem holds_map {B : Type} [Spec.ucrpqTok.Structure B] (q : Problem.Param)
    (φ : A ≃[Spec.ucrpqTok] B) (h : Holds q A) : Holds q B := by
  obtain ⟨n, e, he, hi⟩ := h
  refine ⟨n, e.trans φ.toEquiv, fun a b => ?_, ?_⟩
  · rw [he a b]
    have := φ.map_rel utLt ![e a, e b]
    rw [comp_vec2] at this
    exact this.symm
  · have : tableAlong (e.trans φ.toEquiv) = tableAlong e := by
      funext k R x
      simp only [tableAlong]
      congr 1
      exact propext (φ.map_rel R (e ∘ x))
    rwa [this]

end Sem

/-- **The problem on finite structures**: the structure is linearly ordered by `lt`, and
the (U)CRPQ it reads to along this order is a yes-instance of `Problem.IsYes q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun {_ _} _ _ φ => ⟨holds_map q φ, holds_map q φ.symm⟩

/-- **Well-formedness**: `lt` is a strict linear order, every element has exactly one
of the kinds `pos`, `num`, `item`, `close`, `stop`, `bit` relates number tokens to bit
positions, and every token comes before every bit position. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  fo% (∀ x, ¬ utLt(x, x)) ∧
    (∀ x y z, utLt(x, y) ∧ utLt(y, z) → utLt(x, z)) ∧
    (∀ x y, x ≐ y ∨ utLt(x, y) ∨ utLt(y, x)) ∧
    (∀ x, (utPos(x) ∨ utNum(x) ∨ utItem(x) ∨ utClose(x) ∨ utStop(x)) ∧
      (utPos(x) → ¬ (utNum(x) ∨ utItem(x) ∨ utClose(x) ∨ utStop(x))) ∧
      (utNum(x) → ¬ (utItem(x) ∨ utClose(x) ∨ utStop(x))) ∧
      (utItem(x) → ¬ (utClose(x) ∨ utStop(x))) ∧
      (utClose(x) → ¬ utStop(x))) ∧
    (∀ x p, utBit(x, p) → utNum(x) ∧ utPos(p)) ∧
    (∀ x p, ¬ utPos(x) ∧ utPos(p) → utLt(x, p))

fo_predicates Spec.ucrpqTok ut

/-- Well-formedness, as a property of a structure. -/
def WF (A : Type) [Spec.ucrpqTok.Structure A] : Prop :=
  (∀ x : A, ¬ UTLt x x) ∧
    (∀ x y z : A, UTLt x y ∧ UTLt y z → UTLt x z) ∧
    (∀ x y : A, x = y ∨ UTLt x y ∨ UTLt y x) ∧
    (∀ x : A, (UTPos x ∨ UTNum x ∨ UTItem x ∨ UTClose x ∨ UTStop x) ∧
      (UTPos x → ¬ (UTNum x ∨ UTItem x ∨ UTClose x ∨ UTStop x)) ∧
      (UTNum x → ¬ (UTItem x ∨ UTClose x ∨ UTStop x)) ∧
      (UTItem x → ¬ (UTClose x ∨ UTStop x)) ∧
      (UTClose x → ¬ UTStop x)) ∧
    (∀ x p : A, UTBit x p → UTNum x ∧ UTPos p) ∧
    (∀ x p : A, ¬ UTPos x ∧ UTPos p → UTLt x p)

/-- The meaning of `Spec.wfSentence`. -/
theorem realize_wfSentence {A : Type} [Spec.ucrpqTok.Structure A] (q : Problem.Param) :
    A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨fun x => h1 ![x], fun x y z => h2 ![x, y, z], fun x y => h3 ![x, y], fun x => h4 ![x],
      fun x y => h5 ![x, y], fun x y => h6 ![x, y]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1) (i 2), fun i => h3 (i 0) (i 1),
      fun i => h4 (i 0), fun i => h5 (i 0) (i 1), fun i => h6 (i 0) (i 1)⟩

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- **The encoding** of a query: its token string followed by `Problem.size` bit
positions, with the relations `Spec.encRel`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := fun i => Fin ((ser i).length + Problem.size i)
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {k} R x => encRel i k R x
  card_le := Encoding.linear_bound (c := 2) fun i => by
    have := length_le_W (ser i)
    rw [W_ser] at this
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- The size of the encoding is the size of the instance. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-- The universe of an encoded instance, enumerated in its order. -/
def encEquiv (q : Problem.Param) (i : Problem.Instance) :
    Fin ((ser i).length + Problem.size i) ≃ (encoding q).Univ i := Equiv.refl _

/-- The table of an encoded instance along its order is the encoding table. -/
theorem tableAlong_encoding (q : Problem.Param) (i : Problem.Instance) :
    tableAlong (encEquiv q i) = encRel i := by
  funext k R x
  simp only [tableAlong]
  exact Bool.decide_eq_true

/-- An encoded instance reads back to the instance. -/
theorem read_encoding (q : Problem.Param) (i : Problem.Instance) :
    readTable (tableAlong (encEquiv q i)) = some i := by
  rw [tableAlong_encoding, readTable, tokens_encRel, parse_ser]

/-- The order of an encoded instance is index order. -/
theorem orderEnum_encoding (q : Problem.Param) (i : Problem.Instance) :
    OrderEnum (encEquiv q i) := by
  intro a b
  change a < b ↔ decide (a < b) = true
  simp

/-- Only number tokens have bits. -/
theorem isNumTok_of_bitTok {o : Option Tok} {j : ℕ} (h : bitTok o j = true) :
    isNumTok o = true := by
  rcases o with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp_all [bitTok, isNumTok]

/-- An index is either past the token string or holds a token other than `junk`. -/
theorem tokAt_cases (i : Problem.Instance) (k : ℕ) :
    ((ser i).length ≤ k ∧ tokAt i k = none) ∨
      ∃ t, tokAt i k = some t ∧ t ≠ Tok.junk ∧ k < (ser i).length := by
  by_cases hk : k < (ser i).length
  · refine Or.inr ⟨(ser i)[k], List.getElem?_eq_getElem hk, fun h => ?_, hk⟩
    exact junk_not_mem_ser i (h ▸ List.getElem_mem hk)
  · exact Or.inl ⟨by omega, List.getElem?_eq_none (by omega)⟩

/-- Encoded instances are well-formed. -/
theorem wf_encoding (q : Problem.Param) (i : Problem.Instance) :
    WF ((encoding q).Univ i) := by
  have hrel : ∀ {k} (R : Spec.ucrpqTok.Relations k) (x : Fin k → (encoding q).Univ i),
      RelMap R x ↔ encRel i k R x = true := fun _ _ => Iff.rfl
  simp only [WF, UTLt, UTPos, UTNum, UTItem, UTClose, UTStop, UTBit, hrel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (x : Fin ((ser i).length + Problem.size i)); simp [encRel]
  · intro (x : Fin ((ser i).length + Problem.size i)) (y : Fin ((ser i).length + Problem.size i))
      (z : Fin ((ser i).length + Problem.size i)) h
    change decide (x < y) = true ∧ decide (y < z) = true at h
    change decide (x < z) = true
    simp only [decide_eq_true_eq] at h ⊢
    exact h.1.trans h.2
  · intro (x : Fin ((ser i).length + Problem.size i)) (y : Fin ((ser i).length + Problem.size i))
    change x = y ∨ decide (x < y) = true ∨ decide (y < x) = true
    simp only [decide_eq_true_eq]
    exact lt_trichotomy x y |>.elim
        (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
  · intro (x : Fin ((ser i).length + Problem.size i))
    rcases tokAt_cases i x with ⟨hx, ht⟩ | ⟨t, ht, hj, hx⟩
    · simp [encRel, ht, hx, isNumTok]
    · have : ¬ (ser i).length ≤ x.val := by omega
      cases t <;> simp [encRel, ht, isNumTok, this] at hj ⊢
  · intro (x : Fin ((ser i).length + Problem.size i)) (p : Fin ((ser i).length + Problem.size i)) h
    change (decide ((ser i).length ≤ p.val) && bitTok (tokAt i x.val) (p.val - (ser i).length))
      = true at h
    change isNumTok (tokAt i x.val) = true ∧ decide ((ser i).length ≤ p.val) = true
    rw [Bool.and_eq_true] at h
    exact ⟨isNumTok_of_bitTok h.2, h.1⟩
  · intro (x : Fin ((ser i).length + Problem.size i)) (p : Fin ((ser i).length + Problem.size i)) h
    change ¬ decide ((ser i).length ≤ x.val) = true ∧ decide ((ser i).length ≤ p.val) = true at h
    change decide (x < p) = true
    simp only [decide_eq_true_eq] at h ⊢
    rw [Fin.lt_def]; omega

/-- **Faithfulness**: an encoded instance is a well-formed yes-instance of the
problem on structures exactly when the query is a yes-instance. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  rw [DecisionProblem.min_holds]
  change _ ↔ _ ∧ Holds q _
  rw [wellFormed, DecisionProblem.ofSentence_holds, realize_wfSentence,
    holds_iff _ (orderEnum_encoding q i), read_encoding q i]
  simp [wf_encoding q i]

/-! ### The decoding -/

/-- The empty union is a no-instance. -/
theorem not_isYes_empty (q : Problem.Param) : ¬ IsYes q ⟨[]⟩ := by
  cases q with
  | crpq => rintro ⟨h, -⟩; simp at h
  | ucrpq =>
    rintro ⟨-, ξ, ⟨⟨γ, hγ, -⟩, -⟩, -⟩
    simp at hγ

section Dec

variable (S : FinPresentation Spec.ucrpqTok)

/-- The order of a presented structure, as a computation. -/
def ltB (a b : Fin S.card) : Bool := S.relBool utLt ![a, b]

/-- Whether the order of a presented structure is a strict linear order. -/
def isSLO : Bool :=
  decide ((∀ a, ltB S a a = false) ∧
    (∀ a b c, ltB S a b = true → ltB S b c = true → ltB S a c = true) ∧
    (∀ a b, a = b ∨ ltB S a b = true ∨ ltB S b a = true))

/-- The rank of an element: the number of elements below it. -/
def rank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => ltB S b a = true).card

/-- The element of a given rank (an arbitrary one if there is none). -/
def enum (k : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun a => rank S a == k.val).getD k

/-- The table of a presented structure along `Spec.enum`. -/
def decTable : Table S.card := fun _ R x => S.relBool R (enum S ∘ x)

/-- The decoder: `none` unless the order is a strict linear order; otherwise the query
that the structure reads to along its order, or the empty union if its token string does
not parse. -/
def dec : Option Problem.Instance :=
  if isSLO S then some ((readTable (decTable S)).getD ⟨[]⟩) else none

variable {S}

section SLO

variable (h1 : ∀ a, ltB S a a = false)
  (h2 : ∀ a b c, ltB S a b = true → ltB S b c = true → ltB S a c = true)
  (h3 : ∀ a b, a = b ∨ ltB S a b = true ∨ ltB S b a = true)

include h1 h2 in
/-- The rank is strictly monotone. -/
theorem rank_lt_rank {a b : Fin S.card} (h : ltB S a b = true) : rank S a < rank S b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp [h1]⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact h2 _ _ _ hc h

include h1 in
/-- Ranks are below the number of elements. -/
theorem rank_lt_card (a : Fin S.card) : rank S a < S.card := by
  have : rank S a < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨a, Finset.mem_univ _, by simp [h1]⟩
  simpa using this

include h1 h2 h3 in
/-- The rank is injective. -/
theorem rank_injective : Function.Injective fun a => (⟨rank S a, rank_lt_card h1 a⟩ : Fin S.card) := by
  intro a b hab
  simp only [Fin.mk.injEq] at hab
  rcases h3 a b with h | h | h
  · exact h
  · exact absurd hab (rank_lt_rank h1 h2 h).ne
  · exact absurd hab (rank_lt_rank h1 h2 h).ne'

include h1 h2 h3 in
/-- `Spec.enum` finds the element of each rank. -/
theorem rank_enum (k : Fin S.card) : rank S (enum S k) = k := by
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp (rank_injective h1 h2 h3)) k
  have hk : rank S a = k := congrArg Fin.val ha
  have hs : ((List.finRange S.card).find? fun a => rank S a == k.val).isSome :=
    List.find?_isSome.mpr ⟨a, List.mem_finRange a, by simp [hk]⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hb
  simp only [beq_iff_eq] at this
  simp [enum, hb, this]

include h1 h2 h3 in
/-- `Spec.enum` is a bijection. -/
theorem enum_bijective : Function.Bijective (enum S) := by
  have hinj : Function.Injective (enum S) := fun k k' h => by
    have := congrArg (rank S) h
    rw [rank_enum h1 h2 h3, rank_enum h1 h2 h3] at this
    exact Fin.ext this
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The enumeration of a presented structure along its order. -/
noncomputable def enumEquiv : Fin S.card ≃ Fin S.card :=
  Equiv.ofBijective _ (enum_bijective h1 h2 h3)

include h1 h2 h3 in
/-- `Spec.enum` enumerates the structure along its order. -/
theorem orderEnum_enum : OrderEnum (enumEquiv h1 h2 h3) := by
  intro a b
  change a < b ↔ ltB S (enum S a) (enum S b) = true
  constructor
  · intro hab
    rcases h3 (enum S a) (enum S b) with h | h | h
    · have := congrArg (rank S) h
      rw [rank_enum h1 h2 h3, rank_enum h1 h2 h3] at this
      exact absurd (Fin.ext this) hab.ne
    · exact h
    · have := rank_lt_rank h1 h2 h
      rw [rank_enum h1 h2 h3, rank_enum h1 h2 h3] at this
      exact absurd hab (not_lt.mpr (le_of_lt (Fin.lt_def.mpr this)))
  · intro h
    have := rank_lt_rank h1 h2 h
    rw [rank_enum h1 h2 h3, rank_enum h1 h2 h3] at this
    exact Fin.lt_def.mpr this

include h1 h2 h3 in
/-- The table along `Spec.enum`. -/
theorem tableAlong_enum : tableAlong (enumEquiv h1 h2 h3) = decTable S := by
  funext k R x
  simp only [tableAlong]
  exact Bool.decide_eq_true

end SLO

/-- Decoded queries are decided as the presented structure. -/
theorem dec_sound (q : Problem.Param) (S : FinPresentation Spec.ucrpqTok) (i : Problem.Instance)
    (hi : i ∈ dec S) : IsYes q i ↔ problem q (Fin S.card) := by
  unfold dec at hi
  split at hi
  · rename_i hS
    rw [isSLO, decide_eq_true_iff] at hS
    obtain ⟨h1, h2, h3⟩ := hS
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    change _ ↔ Holds q _
    rw [holds_iff _ (orderEnum_enum h1 h2 h3), tableAlong_enum]
    cases readTable (decTable S) with
    | none => simp [not_isYes_empty]
    | some j => simp
  · simp at hi

/-- Well-formed presented structures decode. -/
theorem dec_total (q : Problem.Param) (S : FinPresentation Spec.ucrpqTok) (_ : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (dec S).isSome := by
  rw [wellFormed, DecisionProblem.ofSentence_holds, realize_wfSentence] at hW
  obtain ⟨h1, h2, h3, -⟩ := hW
  have : isSLO S = true := by
    rw [isSLO, decide_eq_true_iff]
    refine ⟨fun a => ?_, fun a b c hab hbc => h2 a b c ⟨hab, hbc⟩, fun a b => h3 a b⟩
    have := h1 a
    simpa [UTLt, ltB] using this
  simp [dec, this]

/-- **The decoding** of well-formed structures into queries, by `Spec.dec`. -/
def decoding (q : Problem.Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := dec
  sound := dec_sound q
  total := dec_total q

end Dec

/-! ### A worked instance, run -/

/-- A one-disjunct query with output tuple `(1)` and no atoms. -/
def exampleInstance : Problem.Instance := ⟨[⟨[1], []⟩]⟩

/-- The encoding table of `Spec.exampleInstance`, presented. -/
def examplePres : FinPresentation Spec.ucrpqTok :=
  ⟨(ser exampleInstance).length + Problem.size exampleInstance,
    fun {k} R x => encRel exampleInstance k R x⟩

/-- The same structure, with its elements listed in reverse order. -/
def examplePresRev : FinPresentation Spec.ucrpqTok :=
  ⟨(ser exampleInstance).length + Problem.size exampleInstance,
    fun {k} R x => encRel exampleInstance k R (Fin.rev ∘ x)⟩

#guard ser exampleInstance = [Tok.num 1, Tok.close, Tok.close, Tok.stop]
#guard dec examplePres = some exampleInstance
#guard dec examplePresRev = some exampleInstance
#guard dec ⟨2, fun {_} _ _ => false⟩ = none

end Spec

/-- Proposition 3.10: testing whether a CRPQ, resp. a UCRPQ, is strongly minimal is
EXPSPACE-hard, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
