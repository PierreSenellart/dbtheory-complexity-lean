import Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Complexity.Classes.Space

/-!
# Encoding of the minimization instances and the statement of Corollary 6.4 (2)

Instances of `Problem.Instance` (an alphabet, a list of CRPQs and a bound `k`) are encoded as
bit strings with the library's standard codecs:

* natural numbers (letters, variables, `k`) in binary, `Turing.MultiTapeTM.encNat`;
* lists with `Turing.MultiTapeTM.encList` (each element framed);
* records as the tuple of their fields with `enc_structure` (every field but the last framed);
* regular expressions as the preorder constructor stream produced by `enc_inductive`, through
  the mirror type `Spec.Regex` of Mathlib's `RegularExpression ℕ`;
* the alphabet `A : Finset ℕ` as the list of its elements in increasing order.

`Spec.dec` reads an instance back from its code (`Spec.dec_enc`). It is built from three
structural recursions on the bit string (`Dec.ofBitsL`, `Dec.takeFrame`, `Dec.splitFrames`) and,
for regular expressions, a `List.foldr` over the framed tokens that keeps a stack of the
expressions read so far (`Dec.step`).

`MainStatement` states that, for both values of the fixed part (CRPQ and UCRPQ minimization),
the problem restricted to forest-shaped input queries is `PSPACE`-hard under polynomial-time
many-one reductions, with respect to this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## Regular expressions -/

/-- A mirror of `RegularExpression ℕ`, with the same constructors in the same order. -/
inductive Regex where
  | zero
  | epsilon
  | char (a : ℕ)
  | plus (P Q : Regex)
  | comp (P Q : Regex)
  | star (P : Regex)

/-- Preorder constructor stream of a `Regex`: each node is one framed token carrying its
constructor tag and, for `char`, the binary letter. -/
enc_inductive encRegex : Regex where
  | zero
  | epsilon
  | char : encNat
  | plus : _, _
  | comp : _, _
  | star : _

/-- From Mathlib regular expressions to the mirror type. -/
def Regex.ofRE : RegularExpression ℕ → Regex
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .plus P Q => .plus (Regex.ofRE P) (Regex.ofRE Q)
  | .comp P Q => .comp (Regex.ofRE P) (Regex.ofRE Q)
  | .star P => .star (Regex.ofRE P)

/-- From the mirror type to Mathlib regular expressions. -/
def Regex.toRE : Regex → RegularExpression ℕ
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char a
  | .plus P Q => .plus P.toRE Q.toRE
  | .comp P Q => .comp P.toRE Q.toRE
  | .star P => .star P.toRE

theorem Regex.toRE_ofRE : ∀ r : RegularExpression ℕ, (Regex.ofRE r).toRE = r
  | .zero | .epsilon | .char _ => rfl
  | .plus P Q => by simp only [Regex.ofRE, Regex.toRE, Regex.toRE_ofRE P, Regex.toRE_ofRE Q]
  | .comp P Q => by simp only [Regex.ofRE, Regex.toRE, Regex.toRE_ofRE P, Regex.toRE_ofRE Q]
  | .star P => by simp only [Regex.ofRE, Regex.toRE, Regex.toRE_ofRE P]

theorem Regex.ofRE_toRE : ∀ r : Regex, Regex.ofRE r.toRE = r
  | .zero | .epsilon | .char _ => rfl
  | .plus P Q => by simp only [Regex.ofRE, Regex.toRE, Regex.ofRE_toRE P, Regex.ofRE_toRE Q]
  | .comp P Q => by simp only [Regex.ofRE, Regex.toRE, Regex.ofRE_toRE P, Regex.ofRE_toRE Q]
  | .star P => by simp only [Regex.ofRE, Regex.toRE, Regex.ofRE_toRE P]

/-- `RegularExpression ℕ` is in bijection with the mirror type `Regex`. -/
def regexEquiv : RegularExpression ℕ ≃ Regex where
  toFun := Regex.ofRE
  invFun := Regex.toRE
  left_inv := Regex.toRE_ofRE
  right_inv := Regex.ofRE_toRE

/-- Encoding of a regular expression: the `encRegex` stream of its mirror. -/
def encRE : RegularExpression ℕ ↪ List Bool := encOfEquiv regexEquiv encRegex

/-! ## Atoms, CRPQs, alphabets and instances -/

/-- An atom `x —L→ y` as the triple (binary `x`, regular expression for `L`, binary `y`). -/
enc_structure encAtom : Problem.Atom where
  src : encNat,
  lang : encRE,
  tgt : encNat

/-- A CRPQ as the pair (list of binary output variables, list of atoms). -/
enc_structure encCRPQ : Problem.CRPQ where
  out : (encList encNat),
  atoms : (encList encAtom)

/-- A finite set of natural numbers as the list of its elements in increasing order. -/
def finsetToList : Finset ℕ ↪ List ℕ :=
  ⟨fun s => s.sort (· ≤ ·), fun s t h => by
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h⟩

/-- An alphabet as the list of its letters in increasing order, each in binary. -/
def encAlphabet : Finset ℕ ↪ List Bool := finsetToList.trans (encList encNat)

/-- An instance as the triple (alphabet, list of CRPQs, binary `k`). -/
enc_structure encInstance : Problem.Instance where
  alphabet : encAlphabet,
  query : (encList encCRPQ),
  k : encNat

/-- The encoding of the instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Length bounds -/

section Bounds

open Problem

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_frame_encNat_le (n : ℕ) : 2 * (encNat n).length + 1 ≤ 3 * bits n := by
  rw [length_encNat]; unfold bits; omega

theorem bits_le_length_frame_encNat (n : ℕ) : bits n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat]; unfold bits; omega

theorem one_le_bits (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

theorem sum_le_mul_sum {β : Type*} (l : List β) (f g : β → ℕ) (C : ℕ)
    (h : ∀ x ∈ l, f x ≤ C * g x) : (l.map f).sum ≤ C * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_le_sum' {β : Type*} (l : List β) (f g : β → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  simpa using sum_le_mul_sum l f g 1 (by simpa using h)

theorem length_encRegex_le : ∀ r : Regex, (encRegex r).length ≤ 11 * regSize r.toRE
  | .zero => by simp [encRegexTokenEncoding, Regex.toRE, regSize]
  | .epsilon => by simp [encRegexTokenEncoding, Regex.toRE, regSize]
  | .char a => by
    have := length_frame_encNat_le a
    simp only [encRegexTokenEncoding, Regex.toRE, regSize, encRegex_char_length] at this ⊢
    simp at this ⊢
    rw [Nat.size_eq_bits_len] at *
    omega
  | .plus P Q => by
    have h1 := length_encRegex_le P
    have h2 := length_encRegex_le Q
    simp [encRegexTokenEncoding, Regex.toRE, regSize]
    omega
  | .comp P Q => by
    have h1 := length_encRegex_le P
    have h2 := length_encRegex_le Q
    simp [encRegexTokenEncoding, Regex.toRE, regSize]
    omega
  | .star P => by
    have h1 := length_encRegex_le P
    simp [encRegexTokenEncoding, Regex.toRE, regSize]
    omega

theorem regSize_le_length_encRegex : ∀ r : Regex, regSize r.toRE ≤ (encRegex r).length
  | .zero => by simp [encRegexTokenEncoding, Regex.toRE, regSize]
  | .epsilon => by simp [encRegexTokenEncoding, Regex.toRE, regSize]
  | .char a => by
    have := bits_le_length_frame_encNat a
    simp only [Regex.toRE, regSize] at this ⊢
    simp at this ⊢
    omega
  | .plus P Q => by
    have h1 := regSize_le_length_encRegex P
    have h2 := regSize_le_length_encRegex Q
    simp [encRegexTokenEncoding, Regex.toRE, regSize]
    omega
  | .comp P Q => by
    have h1 := regSize_le_length_encRegex P
    have h2 := regSize_le_length_encRegex Q
    simp [encRegexTokenEncoding, Regex.toRE, regSize]
    omega
  | .star P => by
    have h1 := regSize_le_length_encRegex P
    simp [encRegexTokenEncoding, Regex.toRE, regSize]
    omega

theorem length_encRE_le (r : RegularExpression ℕ) : (encRE r).length ≤ 11 * regSize r := by
  have := length_encRegex_le (regexEquiv r)
  rwa [show (regexEquiv r).toRE = r from regexEquiv.left_inv r] at this

theorem regSize_le_length_encRE (r : RegularExpression ℕ) : regSize r ≤ (encRE r).length := by
  have := regSize_le_length_encRegex (regexEquiv r)
  rwa [show (regexEquiv r).toRE = r from regexEquiv.left_inv r] at this

theorem one_le_regSize : ∀ r : RegularExpression ℕ, 1 ≤ regSize r
  | .zero | .epsilon | .char _ | .plus _ _ | .comp _ _ | .star _ => by simp only [regSize]; omega

theorem length_encAtom (α : Atom) : (encAtom α).length =
    2 * (encNat α.src).length + 1 + (2 * (encRE α.lang).length + 1) + (encNat α.tgt).length := by
  simp [encAtom_apply]
  omega

theorem length_frame_encAtom_le (α : Atom) : 2 * (encAtom α).length + 1 ≤ 49 * atomSize α := by
  rw [length_encAtom]
  have h1 := length_frame_encNat_le α.src
  have h2 := length_frame_encNat_le α.tgt
  have h3 := length_encRE_le α.lang
  have h4 := one_le_regSize α.lang
  have h5 := one_le_bits α.src
  have h6 := one_le_bits α.tgt
  unfold atomSize
  omega

theorem atomSize_le_length_frame_encAtom (α : Atom) : atomSize α ≤ 2 * (encAtom α).length + 1 := by
  rw [length_encAtom]
  have h1 := bits_le_length_frame_encNat α.src
  have h2 := bits_le_length_frame_encNat α.tgt
  have h3 := regSize_le_length_encRE α.lang
  unfold atomSize
  omega

theorem length_encCRPQ (γ : CRPQ) : (encCRPQ γ).length =
    2 * (encList encNat γ.out).length + 1 + (encList encAtom γ.atoms).length := by
  simp [encCRPQ_apply]

theorem length_frame_encCRPQ_le (γ : CRPQ) : 2 * (encCRPQ γ).length + 1 ≤ 99 * crpqSize γ := by
  rw [length_encCRPQ, length_encList, length_encList]
  have h1 := sum_le_mul_sum γ.out _ _ 3 fun n _ => length_frame_encNat_le n
  have h2 := sum_le_mul_sum γ.atoms _ _ 49 fun α _ => length_frame_encAtom_le α
  unfold crpqSize
  omega

theorem crpqSize_le_length_frame_encCRPQ (γ : CRPQ) :
    crpqSize γ ≤ 2 * (encCRPQ γ).length + 1 := by
  rw [length_encCRPQ, length_encList, length_encList]
  have h1 := sum_le_sum' γ.out _ _ fun n _ => bits_le_length_frame_encNat n
  have h2 := sum_le_sum' γ.atoms _ _ fun α _ => atomSize_le_length_frame_encAtom α
  unfold crpqSize
  omega

theorem sum_bits_eq (A : Finset ℕ) :
    ∑ a ∈ A, bits a = ((finsetToList A).map bits).sum := by
  change _ = ((A.sort (· ≤ ·)).map bits).sum
  rw [← List.sum_toFinset _ (Finset.sort_nodup A _), Finset.sort_toFinset]

theorem length_enc (I : Instance) : (enc I).length =
    2 * (encList encNat (finsetToList I.alphabet)).length + 1 +
      (2 * (encList encCRPQ I.query).length + 1) + (encNat I.k).length := by
  simp [enc, encInstance_apply, encAlphabet]
  omega

end Bounds

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨198, 1, fun I => ?_⟩
  rw [length_enc, length_encList, length_encList, pow_one]
  have h1 := sum_le_mul_sum (finsetToList I.alphabet) _ _ 3 fun n _ => length_frame_encNat_le n
  have h2 := sum_le_mul_sum I.query _ _ 99 fun γ _ => length_frame_encCRPQ_le γ
  have h3 := length_frame_encNat_le I.k
  have h4 := sum_bits_eq I.alphabet
  unfold Problem.size
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun I => ?_⟩
  rw [length_enc, length_encList, length_encList, pow_one]
  have h1 := sum_le_sum' (finsetToList I.alphabet) _ _ fun n _ => bits_le_length_frame_encNat n
  have h2 := sum_le_sum' I.query _ _ fun γ _ => crpqSize_le_length_frame_encCRPQ γ
  have h3 := bits_le_length_frame_encNat I.k
  have h4 := sum_bits_eq I.alphabet
  unfold Problem.size
  omega

/-! ## Decoding -/

namespace Dec

/-- The number written in binary, least significant bit first, by a bit string (the
inverse of `encNat`). -/
def ofBitsL : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsL bs)

/-- The contents of the frame at the start of a bit string, and what follows the frame. -/
def takeFrame : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: r => some ([], r)
  | [true] => none
  | true :: b :: r =>
    match takeFrame r with
    | none => none
    | some (x, r') => some (b :: x, r')

/-- The contents of the successive frames of a concatenation of frames (the inverse of
`encList`, up to the decoding of the elements). -/
def splitFrames : List Bool → Option (List (List Bool))
  | [] => some []
  | false :: r => (splitFrames r).map fun l => [] :: l
  | [true] => none
  | true :: b :: r =>
    (splitFrames r).bind fun l => match l with
      | [] => none
      | x :: xs => some ((b :: x) :: xs)

theorem ofBitsL_bits (n : ℕ) : ofBitsL n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBitsL]
  | bit b n h ih => rw [Nat.bits_append_bit n b h]; simp [ofBitsL, ih]

theorem takeFrame_frame (x w : List Bool) : takeFrame (frame x ++ w) = some (x, w) := by
  induction x with
  | nil => simp [takeFrame]
  | cons b x ih => simp [frame, takeFrame] at ih ⊢; simp [ih]

theorem splitFrames_frame (x w : List Bool) :
    splitFrames (frame x ++ w) = (splitFrames w).map (x :: ·) := by
  induction x with
  | nil => simp [splitFrames]
  | cons b x ih =>
    simp [frame, splitFrames] at ih ⊢
    rw [ih]; cases splitFrames w <;> simp

theorem splitFrames_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    splitFrames (encList e l) = some (l.map e) := by
  induction l with
  | nil => simp [splitFrames]
  | cons a l ih =>
    have := splitFrames_frame (e a) (encList e l)
    simp only [ih, Option.map_some] at this
    simpa using this

/-- A token of the preorder stream of a regular expression. -/
inductive Tok where
  | zero
  | epsilon
  | char (a : ℕ)
  | plus
  | comp
  | star

/-- The token written by a framed word of the stream. -/
def decTok : List Bool → Option Tok
  | false :: _ => some .zero
  | true :: false :: _ => some .epsilon
  | true :: true :: false :: bs => some (.char (ofBitsL bs))
  | true :: true :: true :: false :: _ => some .plus
  | true :: true :: true :: true :: false :: _ => some .comp
  | true :: true :: true :: true :: true :: _ => some .star
  | _ => none

/-- One step of the reading of a preorder stream from its end: the stack of the
expressions read so far, with the expression of the next token on top. -/
def step (w : List Bool) (acc : Option (List (RegularExpression ℕ))) :
    Option (List (RegularExpression ℕ)) :=
  acc.bind fun s => match decTok w, s with
    | some .zero, s => some (RegularExpression.zero :: s)
    | some .epsilon, s => some (RegularExpression.epsilon :: s)
    | some (.char a), s => some (RegularExpression.char a :: s)
    | some .plus, P :: Q :: s => some (RegularExpression.plus P Q :: s)
    | some .comp, P :: Q :: s => some (RegularExpression.comp P Q :: s)
    | some .star, P :: s => some (RegularExpression.star P :: s)
    | _, _ => none

/-- Decoding of a regular expression. -/
def decRE (w : List Bool) : Option (RegularExpression ℕ) :=
  (splitFrames w).bind fun ws => match ws.foldr step (some []) with
    | some [r] => some r
    | _ => none

theorem foldr_tokens : ∀ (r : Regex) (L : List (List Bool)) (s : List (RegularExpression ℕ)),
    L.foldr step (some []) = some s →
    ((encRegex_tokens r).map encRegexTokenEncoding ++ L).foldr step (some []) = some (r.toRE :: s)
  | .zero, L, s, h => by simp [encRegex_tokens, h, step, decTok, Regex.toRE]
  | .epsilon, L, s, h => by simp [encRegex_tokens, h, step, decTok, Regex.toRE]
  | .char a, L, s, h => by simp [encRegex_tokens, h, step, decTok, Regex.toRE, ofBitsL_bits]
  | .plus P Q, L, s, h => by
    have hQ := foldr_tokens Q L s h
    have hP := foldr_tokens P _ _ hQ
    simp [encRegex_tokens, step, decTok, Regex.toRE, hP]
  | .comp P Q, L, s, h => by
    have hQ := foldr_tokens Q L s h
    have hP := foldr_tokens P _ _ hQ
    simp [encRegex_tokens, step, decTok, Regex.toRE, hP]
  | .star P, L, s, h => by
    have hP := foldr_tokens P L s h
    simp [encRegex_tokens, step, decTok, Regex.toRE, hP]

theorem decRE_encRE (r : RegularExpression ℕ) : decRE (encRE r) = some r := by
  have h := foldr_tokens (Regex.ofRE r) [] [] rfl
  simp only [List.append_nil, Regex.toRE_ofRE] at h
  change (splitFrames (encList encRegexTokenEncoding (encRegex_tokens (Regex.ofRE r)))).bind _ = _
  rw [splitFrames_encList]
  simp [h]

/-- Decoding of an atom: framed source, framed regular expression, target. -/
def decAtom (w : List Bool) : Option Problem.Atom := do
  let (a, r) ← takeFrame w
  let (b, t) ← takeFrame r
  let lang ← decRE b
  pure ⟨ofBitsL a, lang, ofBitsL t⟩

/-- Decoding of a CRPQ: framed list of output variables, list of atoms. -/
def decCRPQ (w : List Bool) : Option Problem.CRPQ := do
  let (a, r) ← takeFrame w
  let out ← splitFrames a
  let ws ← splitFrames r
  let atoms ← ws.mapM decAtom
  pure ⟨out.map ofBitsL, atoms⟩

theorem mapM_map {α β : Type} (f : List Bool → Option β) (e : α → List Bool) (g : α → β)
    (h : ∀ a, f (e a) = some (g a)) (l : List α) : (l.map e).mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h, ih]

theorem ofBitsL_comp_encNat : ofBitsL ∘ encNat = id := by
  funext n; simp [encNat_apply, ofBitsL_bits]

theorem decAtom_encAtom (α : Problem.Atom) : decAtom (encAtom α) = some α := by
  simp [decAtom, encAtom_apply, takeFrame_frame, decRE_encRE, ofBitsL_bits]

theorem decCRPQ_encCRPQ (γ : Problem.CRPQ) : decCRPQ (encCRPQ γ) = some γ := by
  simp [decCRPQ, encCRPQ_apply, takeFrame_frame, splitFrames_encList,
    mapM_map decAtom encAtom id decAtom_encAtom, ofBitsL_comp_encNat]

end Dec

open Dec in
/-- The decoder: an instance is read back from its code as the framed alphabet (a list of
framed binary letters), the framed list of framed CRPQs, and the binary bound `k`. -/
def dec (w : List Bool) : Option Problem.Instance := do
  let (a, r) ← takeFrame w
  let (q, k) ← takeFrame r
  let letters ← splitFrames a
  let ws ← splitFrames q
  let query ← ws.mapM decCRPQ
  pure ⟨(letters.map ofBitsL).toFinset, query, ofBitsL k⟩

open Dec in
/-- The decoder inverts the encoder. -/
theorem dec_enc : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i := by
  intro I
  simp [dec, enc, encInstance_apply, encAlphabet, takeFrame_frame, splitFrames_encList,
    mapM_map decCRPQ encCRPQ id decCRPQ_encCRPQ, ofBitsL_bits, ofBitsL_comp_encNat]
  change ({ alphabet := (I.alphabet.sort (· ≤ ·)).toFinset, query := I.query, k := I.k } :
    Problem.Instance) = I
  rw [Finset.sort_toFinset]

end Spec

/-- **Corollary 6.4 (2)** of "Minimizing Conjunctive Regular Path Queries" (Figueira, Morvan,
Romero): for each fixed part `q` (CRPQ or UCRPQ minimization), the minimization problem
restricted to forest-shaped input queries is `PSPACE`-hard under polynomial-time many-one
reductions, with respect to the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PSPACEHard Spec.enc {i | Problem.IsYes q i}
