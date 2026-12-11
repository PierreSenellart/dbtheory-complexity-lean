import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Hierarchy

/-!
# Another MCS (with `|Z| ≤ c · n`) on finite structures

The decision problem of `Problem.lean` – given a set `S` of strings and a set
`Z` of strings, with every string of `Z` a maximal common subsequence (MCS) of
`S` and `|Z| ≤ c · n`, is there an MCS of `S` outside `Z`? – stated on finite
structures of the relational vocabulary `Spec.L`, together with its encoding of
concrete instances, its first-order well-formedness condition, and a
computable decoding of structures back into concrete instances.

## The encoding

An instance `I = (S, Z)` is encoded on a universe with one element per unit of
`Problem.size I`:

* one *instance element* (the leading `1` of the size);
* one *string element* per string of `S` (marked `sStr`) and one per string of
  `Z` (marked `zStr`); a string lying in both sets gets one element of each kind;
* one *position element* per symbol occurrence, attached to its string by
  `pos`, the positions of a string being ordered by `posLt`;
* the symbol written at a position, a natural number `a`, in binary: one
  *digit element* per binary digit of `a` (`Nat.size a` of them, so none for
  `a = 0`), attached to the position by `digit`, ordered from the least to the
  most significant one by `digitLt`, the digits equal to `1` being marked by
  `one`.

The universe therefore has exactly `Problem.size I` elements.

## The semantics

On an arbitrary structure, the *rank* of a position `p` of a string element
`s` is the number of positions of `s` before `p`, and the rank of a digit is the
number of digits of the same position below it. A position *encodes* the
number `v` when the ranks of its digits are exactly `0, …, Nat.size v - 1` and
the digit of rank `j` is marked `one` iff bit `j` of `v` is set; a string
element *spells* the word `w` when the ranks of its positions are exactly
`0, …, |w| - 1` and the position of rank `i` encodes `w[i]`. A structure
*represents* the instance `(S, Z)` when `S` (resp. `Z`) is the set of words
spelled by the `sStr` (resp. `zStr`) elements, and it is a yes-instance when
the instance it represents is a yes-instance of `Problem.IsYes`.

## Well-formedness

The first-order sentence `wfSentence` states the shape of the encoded
structures: every element is exactly one of the instance element, a string of
`S`, a string of `Z`, a position of a single string, or a digit of a single
position; `posLt` (resp. `digitLt`) is a strict total order on the positions
of each string (resp. the digits of each position) and relates nothing else;
only digits are marked `one`, and the most significant digit of each position
is marked `one`. Two string elements spelling the same word are allowed.

## Decoding

The decoder reads a presented structure back as the instance whose `S`
(resp. `Z`) is the set of words spelled by its `sStr` (resp. `zStr`) elements;
it is defined on every presented structure, well-formed or not.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of Another MCS instances: string elements of `S`
and of `Z`, the positions of each string in order, and the binary digits of
the symbol written at each position, in order of significance. -/
fo_language anotherMcs with am where
  /-- `sStr s`: the element `s` is a string of `S`. -/
  sStr : 1
  /-- `zStr s`: the element `s` is a string of `Z`. -/
  zStr : 1
  /-- `pos s p`: the element `p` is a position (a symbol occurrence) of the
  string `s`. -/
  pos : 2
  /-- `posLt p q`: the position `p` comes before the position `q`. -/
  posLt : 2
  /-- `digit p b`: the element `b` is a binary digit of the symbol written at
  the position `p`. -/
  digit : 2
  /-- `digitLt b c`: the digit `b` is less significant than the digit `c`. -/
  digitLt : 2
  /-- `one b`: the digit `b` is `1` (an unmarked digit is `0`). -/
  one : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of the encoded instances. -/
abbrev L : Language := Language.anotherMcs

/-! ### Semantics on arbitrary structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- `s` is a string of `S`. -/
def IsSStr (s : A) : Prop := RelMap amSStr ![s]

/-- `s` is a string of `Z`. -/
def IsZStr (s : A) : Prop := RelMap amZStr ![s]

/-- `p` is a position of the string `s`. -/
def PosOf (s p : A) : Prop := RelMap amPos ![s, p]

/-- The position `p` comes before the position `q`. -/
def PosLt (p q : A) : Prop := RelMap amPosLt ![p, q]

/-- `b` is a binary digit of the symbol at the position `p`. -/
def DigitOf (p b : A) : Prop := RelMap amDigit ![p, b]

/-- The digit `b` is less significant than the digit `c`. -/
def DigitLt (b c : A) : Prop := RelMap amDigitLt ![b, c]

/-- The digit `b` is `1`. -/
def IsOne (b : A) : Prop := RelMap amOne ![b]

/-- The rank of the position `p` in the string `s`: the number of positions of
`s` before `p`. -/
noncomputable def posRank (s p : A) : ℕ := {q | PosOf s q ∧ PosLt q p}.ncard

/-- The rank of the digit `b` of the position `p`: the number of digits of `p`
less significant than `b`. -/
noncomputable def digitRank (p b : A) : ℕ := {c | DigitOf p c ∧ DigitLt c b}.ncard

/-- The position `p` encodes the number `v` in binary: the ranks of its digits
are exactly `0, …, Nat.size v - 1`, and the digit of rank `j` is `1` iff bit
`j` of `v` is set. -/
def Encodes (p : A) (v : ℕ) : Prop :=
  (∀ j < v.size, ∃ b, DigitOf p b ∧ digitRank p b = j) ∧
  ∀ b, DigitOf p b → digitRank p b < v.size ∧ (IsOne b ↔ v.testBit (digitRank p b) = true)

/-- The string element `s` spells the word `w`: the ranks of its positions are
exactly `0, …, |w| - 1`, and the position of rank `i` encodes the symbol
`w[i]`. -/
def Spells (s : A) (w : Str) : Prop :=
  (∀ i < w.length, ∃ p, PosOf s p ∧ posRank s p = i) ∧
  ∀ p, PosOf s p → posRank s p < w.length ∧ Encodes p (w.getD (posRank s p) 0)

/-- The structure `A` represents the instance `I`: the strings of `I.S` (resp.
`I.Z`) are exactly the words spelled by the elements marked `sStr` (resp.
`zStr`). -/
def Represents (A : Type) [L.Structure A] (I : Instance) : Prop :=
  (∀ w, w ∈ I.S ↔ ∃ s : A, IsSStr s ∧ Spells s w) ∧
  (∀ w, w ∈ I.Z ↔ ∃ s : A, IsZStr s ∧ Spells s w)

/-- The yes-instances: the structure represents an instance that is a
yes-instance of Another MCS (`Problem.IsYes`). -/
def Holds (A : Type) [L.Structure A] : Prop :=
  ∃ I, Represents A I ∧ IsYes I

/-- A number is encoded by at most one value at a given position. -/
theorem Encodes.unique {p : A} {v v' : ℕ} (h : Encodes p v) (h' : Encodes p v') : v = v' := by
  have hsize : v.size = v'.size := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨b, hb, hr⟩ := h'.1 v.size hlt
      have := (h.2 b hb).1
      omega
    · obtain ⟨b, hb, hr⟩ := h.1 v'.size hlt
      have := (h'.2 b hb).1
      omega
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < v.size
  · obtain ⟨b, hb, rfl⟩ := h.1 j hj
    exact Bool.eq_iff_iff.mpr ((h.2 b hb).2.symm.trans (h'.2 b hb).2)
  · have hj' : ¬ j < v'.size := hsize ▸ hj
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self v)
        (Nat.pow_le_pow_right two_pos (not_lt.mp hj))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self v')
        (Nat.pow_le_pow_right two_pos (not_lt.mp hj')))]

/-- A string element spells at most one word. -/
theorem Spells.unique {s : A} {w w' : Str} (h : Spells s w) (h' : Spells s w') : w = w' := by
  have hlen : w.length = w'.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨p, hp, hr⟩ := h'.1 w.length hlt
      have := (h.2 p hp).1
      omega
    · obtain ⟨p, hp, hr⟩ := h.1 w'.length hlt
      have := (h'.2 p hp).1
      omega
  apply List.ext_getElem hlen
  intro i hi hi'
  obtain ⟨p, hp, hr⟩ := h.1 i hi
  have e1 := (h.2 p hp).2
  have e2 := (h'.2 p hp).2
  rw [hr, List.getD_eq_getElem _ _ hi] at e1
  rw [hr, List.getD_eq_getElem _ _ hi'] at e2
  exact e1.unique e2

/-- A structure represents at most one instance. -/
theorem Represents.unique {I I' : Instance} (h : Represents A I) (h' : Represents A I') :
    I = I' := by
  obtain ⟨S, Z⟩ := I
  obtain ⟨S', Z'⟩ := I'
  have hS : S = S' := by
    ext w
    exact (h.1 w).trans (h'.1 w).symm
  have hZ : Z = Z' := by
    ext w
    exact (h.2 w).trans (h'.2 w).symm
  rw [hS, hZ]

/-- On a structure representing `I`, the problem holds iff `I` is a
yes-instance. -/
theorem holds_iff_of_represents {I : Instance} (h : Represents A I) : Holds A ↔ IsYes I :=
  ⟨fun ⟨_, h', hy⟩ => h'.unique h ▸ hy, fun hy => ⟨I, h, hy⟩⟩

end Semantics

/-! ### Isomorphism invariance -/

section Invariance

private theorem ncard_bij {A B : Type} {f : A → B} (hf : f.Bijective) (P : B → Prop) :
    {b | P b}.ncard = {a | P (f a)}.ncard := by
  rw [← Set.ncard_image_of_injective _ hf.injective]
  congr 1
  ext b
  constructor
  · intro hb
    obtain ⟨a, rfl⟩ := hf.surjective b
    exact ⟨a, hb, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)

include e in
private theorem posRank_map (s p : A) : posRank (e s) (e p) = posRank s p := by
  unfold posRank
  rw [ncard_bij (EquivLike.bijective e)]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, PosOf, PosLt]
  rw [← relMap_equiv₂ e, ← relMap_equiv₂ e]

include e in
private theorem digitRank_map (p b : A) : digitRank (e p) (e b) = digitRank p b := by
  unfold digitRank
  rw [ncard_bij (EquivLike.bijective e)]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, DigitOf, DigitLt]
  rw [← relMap_equiv₂ e, ← relMap_equiv₂ e]

include e in
private theorem encodes_map (p : A) (v : ℕ) : Encodes (e p) v ↔ Encodes p v := by
  have hd : ∀ b, DigitOf (e p) (e b) ↔ DigitOf p b := fun b => (relMap_equiv₂ e _ p b).symm
  have ho : ∀ b, IsOne (e b) ↔ IsOne b := fun b => (relMap_equiv₁ e _ b).symm
  simp only [Encodes, (EquivLike.surjective e).exists, (EquivLike.surjective e).forall, hd, ho,
    digitRank_map e]

include e in
private theorem spells_map (s : A) (w : Str) : Spells (e s) w ↔ Spells s w := by
  have hp : ∀ p, PosOf (e s) (e p) ↔ PosOf s p := fun p => (relMap_equiv₂ e _ s p).symm
  simp only [Spells, (EquivLike.surjective e).exists, (EquivLike.surjective e).forall, hp,
    posRank_map e, encodes_map e]

include e in
private theorem represents_map (I : Instance) : Represents B I ↔ Represents A I := by
  have hs : ∀ s, IsSStr (e s) ↔ IsSStr s := fun s => (relMap_equiv₁ e _ s).symm
  have hz : ∀ s, IsZStr (e s) ↔ IsZStr s := fun s => (relMap_equiv₁ e _ s).symm
  simp only [Represents, (EquivLike.surjective e).exists, hs, hz, spells_map e]

end Invariance

/-- **Another MCS** on finite `L`-structures: the structure represents an
instance `(S, Z)` that is a yes-instance of `Problem.IsYes` (every string of
`Z` is an MCS of `S`, `|Z| ≤ c · n`, and some MCS of `S` is not in `Z`). -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => by
    simp only [Holds, represents_map e]

end Spec

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ### The encoding -/

/-- The string elements of an instance: one per string of `S` (left) and one
per string of `Z` (right). -/
abbrev StrElt (I : Instance) : Type := {w // w ∈ I.S} ⊕ {w // w ∈ I.Z}

/-- The word of a string element. -/
def StrElt.word {I : Instance} : StrElt I → Str
  | .inl w => w.1
  | .inr w => w.1

/-- The position elements: a string element and an index into its word. -/
abbrev PosElt (I : Instance) : Type := Σ t : StrElt I, Fin t.word.length

/-- The symbol written at a position. -/
def PosElt.sym {I : Instance} (p : PosElt I) : ℕ := p.1.word.get p.2

/-- The digit elements: a position and an index into the binary digits of its
symbol (`Nat.size` of them). -/
abbrev DigElt (I : Instance) : Type := Σ p : PosElt I, Fin p.sym.size

instance (I : Instance) : DecidableEq (PosElt I) := inferInstanceAs (DecidableEq (Σ _, _))

instance (I : Instance) : DecidableEq (DigElt I) := inferInstanceAs (DecidableEq (Σ _, _))

instance (I : Instance) : Fintype (PosElt I) := inferInstanceAs (Fintype (Σ _, _))

instance (I : Instance) : Fintype (DigElt I) := inferInstanceAs (Fintype (Σ _, _))

/-- The universe of the encoded structure: the instance element, the string
elements, the position elements and the digit elements. -/
abbrev Elt (I : Instance) : Type := Unit ⊕ StrElt I ⊕ PosElt I ⊕ DigElt I

/-- The string element `t`, as an element of the universe. -/
@[match_pattern] abbrev Elt.str {I : Instance} (t : StrElt I) : Elt I := .inr (.inl t)

/-- The position element `p`, as an element of the universe. -/
@[match_pattern] abbrev Elt.pos {I : Instance} (p : PosElt I) : Elt I := .inr (.inr (.inl p))

/-- The digit element `d`, as an element of the universe. -/
@[match_pattern] abbrev Elt.dig {I : Instance} (d : DigElt I) : Elt I := .inr (.inr (.inr d))

/-- The encoder: the relations of the encoded structure, as computations. -/
def encRel (I : Instance) {n : ℕ} (R : L.Relations n) : (Fin n → Elt I) → Bool :=
  match n, R with
  | _, .sStr => fun x =>
    match x 0 with
    | .str (.inl _) => true
    | _ => false
  | _, .zStr => fun x =>
    match x 0 with
    | .str (.inr _) => true
    | _ => false
  | _, .pos => fun x =>
    match x 0, x 1 with
    | .str t, .pos p => decide (p.1 = t)
    | _, _ => false
  | _, .posLt => fun x =>
    match x 0, x 1 with
    | .pos p, .pos q => decide (p.1 = q.1 ∧ p.2.val < q.2.val)
    | _, _ => false
  | _, .digit => fun x =>
    match x 0, x 1 with
    | .pos p, .dig d => decide (d.1 = p)
    | _, _ => false
  | _, .digitLt => fun x =>
    match x 0, x 1 with
    | .dig d, .dig d' => decide (d.1 = d'.1 ∧ d.2.val < d'.2.val)
    | _, _ => false
  | _, .one => fun x =>
    match x 0 with
    | .dig d => d.1.sym.testBit d.2
    | _ => false

private theorem sum_strElt (I : Instance) (g : Str → ℕ) :
    ∑ t : StrElt I, g t.word = I.S.sum g + I.Z.sum g := by
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_coe_sort I.S g) (Finset.sum_coe_sort I.Z g)

private theorem strSize_eq (w : Str) :
    strSize w = 1 + w.length + (w.map Nat.size).sum := by
  unfold strSize
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- The universe has exactly `Problem.size I` elements. -/
theorem card_elt (I : Instance) : Fintype.card (Elt I) = Problem.size I := by
  have hdig : Fintype.card (DigElt I) = ∑ t : StrElt I, (t.word.map Nat.size).sum := by
    have h0 : Fintype.card (DigElt I) = ∑ p : PosElt I, p.sym.size := by
      simp [Fintype.card_sigma]
    rw [h0, show (∑ p : PosElt I, p.sym.size) = ∑ t : StrElt I, ∑ i : Fin t.word.length,
      (PosElt.sym (I := I) ⟨t, i⟩).size from Fintype.sum_sigma _]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [PosElt.sym]
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by simp)
  have hpos : Fintype.card (PosElt I) = ∑ t : StrElt I, t.word.length := by
    simp [Fintype.card_sigma]
  have hstr : Fintype.card (StrElt I) = ∑ t : StrElt I, 1 := by simp
  have helt : Fintype.card (Elt I) = 1 + (Fintype.card (StrElt I) +
      (Fintype.card (PosElt I) + Fintype.card (DigElt I))) := by
    simp only [Elt, Fintype.card_sum, Fintype.card_unit]
  rw [helt, hdig, hpos, hstr, Problem.size, add_assoc, ← sum_strElt I strSize]
  simp only [strSize_eq, Finset.sum_add_distrib]
  omega

/-- The encoding of Another MCS instances: the universe `Elt I` of
`Problem.size I` elements, with the relations computed by `encRel`. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := Elt
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel I R x
  card_le := Encoding.linear_bound (c := 1) fun I => by
    rw [Nat.card_eq_fintype_card, card_elt]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [Nat.card_eq_fintype_card, card_elt]
    omega

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structures -/

/-- The encoded structure on `Elt I` (that is, on `encoding.Univ I`). -/
@[reducible] def encStr (I : Instance) : L.Structure (Elt I) := encoding.str I

section Encoded

set_option linter.unusedSimpArgs false

attribute [local instance] encStr

variable {I : Instance}

private theorem enc_sStr (x : Elt I) :
    RelMap (M := Elt I) amSStr ![x] ↔ ∃ w, x = Elt.str (.inl w) := by
  change encRel I amSStr ![x] = true ↔ _
  rcases x with u | t | p | d
  · simp [encRel, Elt.str, Elt.pos, Elt.dig]
  · rcases t with w | w <;> simp [encRel, Elt.str, Elt.pos, Elt.dig]
  · simp [encRel, Elt.str, Elt.pos, Elt.dig]
  · simp [encRel, Elt.str, Elt.pos, Elt.dig]

private theorem enc_zStr (x : Elt I) :
    RelMap (M := Elt I) amZStr ![x] ↔ ∃ w, x = Elt.str (.inr w) := by
  change encRel I amZStr ![x] = true ↔ _
  rcases x with u | t | p | d
  · simp [encRel, Elt.str, Elt.pos, Elt.dig]
  · rcases t with w | w <;> simp [encRel, Elt.str, Elt.pos, Elt.dig]
  · simp [encRel, Elt.str, Elt.pos, Elt.dig]
  · simp [encRel, Elt.str, Elt.pos, Elt.dig]

private theorem enc_pos (x y : Elt I) :
    RelMap (M := Elt I) amPos ![x, y] ↔ ∃ p : PosElt I, x = Elt.str p.1 ∧ y = Elt.pos p := by
  change encRel I amPos ![x, y] = true ↔ _
  rcases x with u | t | p | d <;> rcases y with u' | t' | p' | d' <;> simp [encRel, Elt.str, Elt.pos, Elt.dig]
  constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

private theorem enc_posLt (x y : Elt I) :
    RelMap (M := Elt I) amPosLt ![x, y] ↔
      ∃ p q : PosElt I, x = Elt.pos p ∧ y = Elt.pos q ∧ p.1 = q.1 ∧ p.2.val < q.2.val := by
  change encRel I amPosLt ![x, y] = true ↔ _
  rcases x with u | t | p | d <;> rcases y with u' | t' | p' | d' <;>
    simp [encRel, Elt.str, Elt.pos, Elt.dig]

private theorem enc_digit (x y : Elt I) :
    RelMap (M := Elt I) amDigit ![x, y] ↔
      ∃ d : DigElt I, x = Elt.pos d.1 ∧ y = Elt.dig d := by
  change encRel I amDigit ![x, y] = true ↔ _
  rcases x with u | t | p | d <;> rcases y with u' | t' | p' | d' <;>
    simp [encRel, Elt.str, Elt.pos, Elt.dig]
  constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

private theorem enc_digitLt (x y : Elt I) :
    RelMap (M := Elt I) amDigitLt ![x, y] ↔
      ∃ d d' : DigElt I, x = Elt.dig d ∧ y = Elt.dig d' ∧ d.1 = d'.1 ∧ d.2.val < d'.2.val := by
  change encRel I amDigitLt ![x, y] = true ↔ _
  rcases x with u | t | p | d <;> rcases y with u' | t' | p' | d' <;>
    simp [encRel, Elt.str, Elt.pos, Elt.dig]

private theorem enc_one (x : Elt I) :
    RelMap (M := Elt I) amOne ![x] ↔
      ∃ d : DigElt I, x = Elt.dig d ∧ d.1.sym.testBit d.2 = true := by
  change encRel I amOne ![x] = true ↔ _
  rcases x with u | t | p | d <;> simp [encRel, Elt.str, Elt.pos, Elt.dig]

private theorem enc_posRank (t : StrElt I) (i : Fin t.word.length) :
    posRank (A := Elt I) (Elt.str t) (Elt.pos ⟨t, i⟩) = i.val := by
  show {q : Elt I | RelMap (M := Elt I) amPos ![Elt.str t, q] ∧
    RelMap (M := Elt I) amPosLt ![q, Elt.pos ⟨t, i⟩]}.ncard = i.val
  have hset : {q : Elt I | RelMap (M := Elt I) amPos ![Elt.str t, q] ∧
      RelMap (M := Elt I) amPosLt ![q, Elt.pos ⟨t, i⟩]} =
      (fun j : Fin t.word.length => (Elt.pos ⟨t, j⟩ : Elt I)) '' Set.Iio i := by
    ext q
    simp only [Set.mem_ofPred_eq, enc_pos, enc_posLt, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨⟨t', j⟩, hp1, rfl⟩, a, b, ha, hb, hab, hlt⟩
      simp only [Elt.str, Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at hp1 ha hb
      subst hp1 ha hb
      exact ⟨j, hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨⟨t, j⟩, rfl, rfl⟩, ⟨t, j⟩, ⟨t, i⟩, rfl, rfl, rfl, hj⟩
  rw [hset, Set.ncard_image_of_injective _ (fun j j' h => by
    simpa [Elt.pos] using h)]
  simp [Set.ncard_eq_toFinset_card']

private theorem enc_digitRank (p : PosElt I) (j : Fin p.sym.size) :
    digitRank (A := Elt I) (Elt.pos p) (Elt.dig ⟨p, j⟩) = j.val := by
  show {c : Elt I | RelMap (M := Elt I) amDigit ![Elt.pos p, c] ∧
    RelMap (M := Elt I) amDigitLt ![c, Elt.dig ⟨p, j⟩]}.ncard = j.val
  have hset : {c : Elt I | RelMap (M := Elt I) amDigit ![Elt.pos p, c] ∧
      RelMap (M := Elt I) amDigitLt ![c, Elt.dig ⟨p, j⟩]} =
      (fun k : Fin p.sym.size => (Elt.dig ⟨p, k⟩ : Elt I)) '' Set.Iio j := by
    ext c
    simp only [Set.mem_ofPred_eq, enc_digit, enc_digitLt, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨⟨p', k⟩, hp1, rfl⟩, a, b, ha, hb, hab, hlt⟩
      simp only [Elt.dig, Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at hp1 ha hb
      subst hp1 ha hb
      exact ⟨k, hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨⟨p, k⟩, rfl, rfl⟩, ⟨p, k⟩, ⟨p, j⟩, rfl, rfl, rfl, hk⟩
  rw [hset, Set.ncard_image_of_injective _ (fun k k' h => by
    simpa [Elt.dig] using h)]
  simp [Set.ncard_eq_toFinset_card']

private theorem enc_encodes (p : PosElt I) :
    Encodes (A := Elt I) (Elt.pos p) p.sym := by
  refine ⟨fun j hj => ⟨Elt.dig ⟨p, ⟨j, hj⟩⟩, (enc_digit _ _).mpr ⟨⟨p, ⟨j, hj⟩⟩, rfl, rfl⟩,
    enc_digitRank p ⟨j, hj⟩⟩, fun b hb => ?_⟩
  obtain ⟨⟨p', k⟩, hp, rfl⟩ := (enc_digit _ _).mp hb
  simp only [Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at hp
  subst hp
  rw [enc_digitRank]
  refine ⟨k.isLt, ?_⟩
  change RelMap (M := Elt I) amOne ![Elt.dig ⟨_, k⟩] ↔ _
  rw [enc_one]
  constructor
  · rintro ⟨d, hd, h⟩
    simp only [Elt.dig, Sum.inr.injEq] at hd
    subst hd
    exact h
  · intro h
    exact ⟨⟨_, k⟩, rfl, h⟩

private theorem enc_spells (t : StrElt I) :
    Spells (A := Elt I) (Elt.str t) t.word := by
  refine ⟨fun i hi => ⟨Elt.pos ⟨t, ⟨i, hi⟩⟩, (enc_pos _ _).mpr ⟨⟨t, ⟨i, hi⟩⟩, rfl, rfl⟩,
    enc_posRank t ⟨i, hi⟩⟩, fun q hq => ?_⟩
  obtain ⟨⟨t', i⟩, ht, rfl⟩ := (enc_pos _ _).mp hq
  simp only [Elt.str, Sum.inr.injEq, Sum.inl.injEq] at ht
  subst ht
  rw [enc_posRank]
  refine ⟨i.isLt, ?_⟩
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact enc_encodes ⟨t, i⟩

private theorem enc_represents (I : Instance) : Represents (Elt I) I := by
  constructor
  · intro w
    constructor
    · intro hw
      exact ⟨Elt.str (.inl ⟨w, hw⟩), (enc_sStr _).mpr ⟨_, rfl⟩, enc_spells (.inl ⟨w, hw⟩)⟩
    · rintro ⟨s, hs, hsp⟩
      obtain ⟨⟨w', hw'⟩, rfl⟩ := (enc_sStr _).mp hs
      have := hsp.unique (enc_spells (.inl ⟨w', hw'⟩))
      rw [this]
      exact hw'
  · intro w
    constructor
    · intro hw
      exact ⟨Elt.str (.inr ⟨w, hw⟩), (enc_zStr _).mpr ⟨_, rfl⟩, enc_spells (.inr ⟨w, hw⟩)⟩
    · rintro ⟨s, hs, hsp⟩
      obtain ⟨⟨w', hw'⟩, rfl⟩ := (enc_zStr _).mp hs
      have := hsp.unique (enc_spells (.inr ⟨w', hw'⟩))
      rw [this]
      exact hw'

end Encoded

/-! ### Well-formedness -/

/-- Well-formedness, string kinds: no element is a string of both `S` and
`Z`. -/
noncomputable def wfStrKinds : L.Sentence :=
  fo% ∀ x, ¬ (amSStr(x) ∧ amZStr(x))

/-- Well-formedness, positions: the owner of a position is a string, and a
position is not a string. -/
noncomputable def wfPosOwner : L.Sentence :=
  fo% ∀ s, ∀ p, amPos(s, p) → (amSStr(s) ∨ amZStr(s)) ∧ ¬ amSStr(p) ∧ ¬ amZStr(p)

/-- Well-formedness, positions: every position belongs to a single string. -/
noncomputable def wfPosUnique : L.Sentence :=
  fo% ∀ s, ∀ t, ∀ p, amPos(s, p) ∧ amPos(t, p) → s ≐ t

/-- Well-formedness, digits: the owner of a digit is a position, and a digit is
neither a string nor a position. -/
noncomputable def wfDigitOwner : L.Sentence :=
  fo% ∀ p, ∀ b, amDigit(p, b) →
    (∃ s, amPos(s, p)) ∧ ¬ amSStr(b) ∧ ¬ amZStr(b) ∧ ¬ (∃ s, amPos(s, b))

/-- Well-formedness, digits: every digit belongs to a single position. -/
noncomputable def wfDigitUnique : L.Sentence :=
  fo% ∀ p, ∀ q, ∀ b, amDigit(p, b) ∧ amDigit(q, b) → p ≐ q

/-- Well-formedness, instance element: exactly one element is neither a
string, nor a position, nor a digit. -/
noncomputable def wfInstanceElt : L.Sentence :=
  fo% ∃ r, (¬ amSStr(r) ∧ ¬ amZStr(r) ∧ ¬ (∃ s, amPos(s, r)) ∧ ¬ (∃ p, amDigit(p, r))) ∧
    ∀ y, (¬ amSStr(y) ∧ ¬ amZStr(y) ∧ ¬ (∃ s, amPos(s, y)) ∧ ¬ (∃ p, amDigit(p, y))) →
      y ≐ r

/-- Well-formedness, order of positions: `posLt` only relates positions of a
same string, and it is a strict order, total on the positions of each
string. -/
noncomputable def wfPosOrder : L.Sentence :=
  fo% (∀ p, ∀ q, amPosLt(p, q) → ∃ s, amPos(s, p) ∧ amPos(s, q)) ∧
    (∀ p, ¬ amPosLt(p, p)) ∧
    (∀ p, ∀ q, ∀ r, amPosLt(p, q) ∧ amPosLt(q, r) → amPosLt(p, r)) ∧
    (∀ s, ∀ p, ∀ q, amPos(s, p) ∧ amPos(s, q) → p ≐ q ∨ amPosLt(p, q) ∨ amPosLt(q, p))

/-- Well-formedness, order of digits: `digitLt` only relates digits of a same
position, and it is a strict order, total on the digits of each position. -/
noncomputable def wfDigitOrder : L.Sentence :=
  fo% (∀ b, ∀ c, amDigitLt(b, c) → ∃ p, amDigit(p, b) ∧ amDigit(p, c)) ∧
    (∀ b, ¬ amDigitLt(b, b)) ∧
    (∀ b, ∀ c, ∀ d, amDigitLt(b, c) ∧ amDigitLt(c, d) → amDigitLt(b, d)) ∧
    (∀ p, ∀ b, ∀ c, amDigit(p, b) ∧ amDigit(p, c) → b ≐ c ∨ amDigitLt(b, c) ∨ amDigitLt(c, b))

/-- Well-formedness, binary numbers: only digits are marked `one`, and the most
significant digit of every position is `1` (so that the digits of a position
are those of a number written without leading zeros, `Nat.size v` of them for
the number `v`). -/
noncomputable def wfDigitValues : L.Sentence :=
  fo% (∀ b, amOne(b) → ∃ p, amDigit(p, b)) ∧
    ∀ p, ∀ b, amDigit(p, b) ∧ (∀ c, amDigit(p, c) → ¬ amDigitLt(b, c)) → amOne(b)

/-- The well-formedness condition: the conjunction of the clauses above. The
structures satisfying it are, up to isomorphism, the encodings of instances in
which several string elements of the same kind may spell the same word. -/
noncomputable def wfSentence : L.Sentence :=
  wfStrKinds ⊓ wfPosOwner ⊓ wfPosUnique ⊓ wfDigitOwner ⊓ wfDigitUnique ⊓ wfInstanceElt ⊓
    wfPosOrder ⊓ wfDigitOrder ⊓ wfDigitValues

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

section EncodedWF

attribute [local instance] encStr

variable {I : Instance}

set_option linter.unusedSimpArgs false

private theorem testBit_size_sub_one {v k : ℕ} (h : v.size = k + 1) : v.testBit k = true := by
  have hlo : 2 ^ k ≤ v := Nat.lt_size.mp (by omega)
  have hhi : v < 2 ^ (k + 1) := h ▸ Nat.lt_size_self v
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (k := 1) (by omega)
    (by rw [Nat.pow_succ] at hhi; omega)]
  rfl

/-- The `fo%` sentences, read on the encoded structure. -/
local macro "wf_simp" : tactic => `(tactic| (
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]
  simp only [enc_sStr, enc_zStr, enc_pos, enc_posLt, enc_digit, enc_digitLt, enc_one]))

private theorem enc_wfStrKinds : Elt I ⊨ wfStrKinds := by
  unfold wfStrKinds; wf_simp
  rintro a ⟨⟨w, rfl⟩, w', h⟩
  simp [Elt.str] at h

private theorem enc_wfPosOwner : Elt I ⊨ wfPosOwner := by
  unfold wfPosOwner; wf_simp
  rintro s p ⟨⟨t, i⟩, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases t with w | w
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  · rintro ⟨w, h⟩
    simp [Elt.str, Elt.pos] at h
  · rintro ⟨w, h⟩
    simp [Elt.str, Elt.pos] at h

private theorem enc_wfPosUnique : Elt I ⊨ wfPosUnique := by
  unfold wfPosUnique; wf_simp
  rintro s t p ⟨⟨q, rfl, rfl⟩, q', rfl, h⟩
  simp only [Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at h
  rw [h]

private theorem enc_wfDigitOwner : Elt I ⊨ wfDigitOwner := by
  unfold wfDigitOwner; wf_simp
  rintro p b ⟨d, rfl, rfl⟩
  refine ⟨⟨_, d.1, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨w, h⟩
    simp [Elt.str, Elt.dig] at h
  · rintro ⟨w, h⟩
    simp [Elt.str, Elt.dig] at h
  · rintro ⟨s, q, -, h⟩
    simp [Elt.pos, Elt.dig] at h

private theorem enc_wfDigitUnique : Elt I ⊨ wfDigitUnique := by
  unfold wfDigitUnique; wf_simp
  rintro p q b ⟨⟨d, rfl, rfl⟩, d', rfl, h⟩
  simp only [Elt.dig, Sum.inr.injEq] at h
  rw [h]

private theorem enc_wfInstanceElt : Elt I ⊨ wfInstanceElt := by
  unfold wfInstanceElt; wf_simp
  refine ⟨Sum.inl (), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨w, h⟩
    simp [Elt.str] at h
  · rintro ⟨w, h⟩
    simp [Elt.str] at h
  · rintro ⟨s, q, -, h⟩
    simp [Elt.pos] at h
  · rintro ⟨p, d, -, h⟩
    simp [Elt.dig] at h
  · rintro y ⟨h1, h2, h3, h4⟩
    rcases y with ⟨⟩ | t | p | d
    · rfl
    · rcases t with w | w
      · exact absurd ⟨w, rfl⟩ h1
      · exact absurd ⟨w, rfl⟩ h2
    · exact absurd ⟨_, p, rfl, rfl⟩ h3
    · exact absurd ⟨_, d, rfl, rfl⟩ h4

private theorem enc_wfPosOrder : Elt I ⊨ wfPosOrder := by
  unfold wfPosOrder; wf_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p q ⟨a, b, rfl, rfl, hab, -⟩
    exact ⟨_, ⟨a, rfl, rfl⟩, ⟨b, by rw [hab], rfl⟩⟩
  · rintro p ⟨a, b, rfl, h, hab, hlt⟩
    simp only [Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at h
    subst h
    exact lt_irrefl _ hlt
  · rintro p q r ⟨⟨a, b, rfl, rfl, hab, hlt⟩, b2, c, h, rfl, hbc, hlt2⟩
    simp only [Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at h
    subst h
    exact ⟨a, c, rfl, rfl, hab.trans hbc, hlt.trans hlt2⟩
  · rintro s p q ⟨⟨⟨t, i⟩, rfl, rfl⟩, ⟨t2, j⟩, h, rfl⟩
    simp only [Elt.str, Sum.inr.injEq, Sum.inl.injEq] at h
    subst h
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ⟨⟨_, i⟩, ⟨_, j⟩, rfl, rfl, rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨⟨_, j⟩, ⟨_, i⟩, rfl, rfl, rfl, h⟩)

private theorem enc_wfDigitOrder : Elt I ⊨ wfDigitOrder := by
  unfold wfDigitOrder; wf_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro b c ⟨d, d2, rfl, rfl, hdd, -⟩
    exact ⟨_, ⟨d, rfl, rfl⟩, ⟨d2, by rw [hdd], rfl⟩⟩
  · rintro b ⟨d, d2, rfl, h, hdd, hlt⟩
    simp only [Elt.dig, Sum.inr.injEq] at h
    subst h
    exact lt_irrefl _ hlt
  · rintro b c e ⟨⟨d1, d2, rfl, rfl, h12, hlt⟩, d3, d4, h, rfl, h34, hlt2⟩
    simp only [Elt.dig, Sum.inr.injEq] at h
    subst h
    exact ⟨d1, d4, rfl, rfl, h12.trans h34, hlt.trans hlt2⟩
  · rintro p b c ⟨⟨⟨q, k⟩, rfl, rfl⟩, ⟨q2, k2⟩, h, rfl⟩
    simp only [Elt.pos, Sum.inr.injEq, Sum.inl.injEq] at h
    subst h
    rcases lt_trichotomy k k2 with h | rfl | h
    · exact Or.inr (Or.inl ⟨⟨_, k⟩, ⟨_, k2⟩, rfl, rfl, rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨⟨_, k2⟩, ⟨_, k⟩, rfl, rfl, rfl, h⟩)

private theorem enc_wfDigitValues : Elt I ⊨ wfDigitValues := by
  unfold wfDigitValues; wf_simp
  refine ⟨?_, ?_⟩
  · rintro b ⟨d, rfl, -⟩
    exact ⟨_, d, rfl, rfl⟩
  · rintro p b ⟨⟨⟨q, k⟩, rfl, rfl⟩, hmax⟩
    refine ⟨⟨q, k⟩, rfl, testBit_size_sub_one ?_⟩
    show q.sym.size = k.val + 1
    have := k.isLt
    by_contra hne
    have hk : k.val + 1 < q.sym.size := by omega
    exact hmax _ ⟨⟨q, ⟨k.val + 1, hk⟩⟩, rfl, rfl⟩
      ⟨⟨q, k⟩, ⟨q, ⟨k.val + 1, hk⟩⟩, rfl, rfl, rfl, Nat.lt_succ_self _⟩

/-- Every encoded structure is well-formed. -/
private theorem enc_wf : Elt I ⊨ wfSentence := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨enc_wfStrKinds, enc_wfPosOwner⟩, enc_wfPosUnique⟩, enc_wfDigitOwner⟩,
    enc_wfDigitUnique⟩, enc_wfInstanceElt⟩, enc_wfPosOrder⟩, enc_wfDigitOrder⟩,
    enc_wfDigitValues⟩

end EncodedWF

/-! ### Faithfulness -/

/-- The encoding is faithful: an instance is a yes-instance iff its encoded
structure is well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun I =>
  letI := encStr I
  ⟨fun h => ⟨enc_wf, (holds_iff_of_represents (enc_represents I)).mpr h⟩,
    fun h => (holds_iff_of_represents (enc_represents I)).mp h.2⟩

/-! ### The decoding -/

section Decoding

variable (S : FinPresentation L)

/-- On a presentation: `s` is a string of `S`. -/
def dSStr (s : Fin S.card) : Bool := S.relBool amSStr ![s]

/-- On a presentation: `s` is a string of `Z`. -/
def dZStr (s : Fin S.card) : Bool := S.relBool amZStr ![s]

/-- On a presentation: `p` is a position of `s`. -/
def dPos (s p : Fin S.card) : Bool := S.relBool amPos ![s, p]

/-- On a presentation: `p` comes before `q`. -/
def dPosLt (p q : Fin S.card) : Bool := S.relBool amPosLt ![p, q]

/-- On a presentation: `b` is a digit of `p`. -/
def dDigit (p b : Fin S.card) : Bool := S.relBool amDigit ![p, b]

/-- On a presentation: `b` is less significant than `c`. -/
def dDigitLt (b c : Fin S.card) : Bool := S.relBool amDigitLt ![b, c]

/-- On a presentation: the digit `b` is `1`. -/
def dOne (b : Fin S.card) : Bool := S.relBool amOne ![b]

/-- On a presentation: the rank of the position `p` in `s` (`posRank`). -/
def dPosRank (s p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => dPos S s q && dPosLt S q p).card

/-- On a presentation: the rank of the digit `b` of `p` (`digitRank`). -/
def dDigitRank (p b : Fin S.card) : ℕ :=
  (Finset.univ.filter fun c => dDigit S p c && dDigitLt S c b).card

/-- On a presentation: the position `p` encodes `v` (`Encodes`). -/
def dEncodes (p : Fin S.card) (v : ℕ) : Bool :=
  decide ((∀ j < v.size, ∃ b, dDigit S p b = true ∧ dDigitRank S p b = j) ∧
    ∀ b, dDigit S p b = true →
      dDigitRank S p b < v.size ∧ dOne S b = v.testBit (dDigitRank S p b))

/-- The number of digits of the position `p`. -/
def dNumDigits (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun b => dDigit S p b).card

/-- The bit `j` read at the position `p`: some digit of `p` of rank `j` is `1`. -/
def dBit (p : Fin S.card) (j : ℕ) : Bool :=
  decide (∃ b, dDigit S p b = true ∧ dDigitRank S p b = j ∧ dOne S b = true)

/-- The number written at the position `p`: the number whose binary digits,
from the least significant one, are the bits `dBit S p j` for
`j < dNumDigits S p`. -/
def dValue (p : Fin S.card) : ℕ :=
  Nat.ofBits fun j : Fin (dNumDigits S p) => dBit S p j

/-- The number of distinct ranks of the positions of `s`. -/
def dLength (s : Fin S.card) : ℕ :=
  ((Finset.univ.filter fun p => dPos S s p).image (dPosRank S s)).card

/-- The first position of `s` of rank `i`, if any. -/
def dPosAt (s : Fin S.card) (i : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun p => dPos S s p && dPosRank S s p == i

/-- The candidate word of `s`: its `i`-th symbol is the number written at the
first position of rank `i`. -/
def dWord (s : Fin S.card) : Str :=
  List.ofFn fun i : Fin (dLength S s) => ((dPosAt S s i).map (dValue S)).getD 0

/-- On a presentation: `s` spells `w` (`Spells`). -/
def dSpells (s : Fin S.card) (w : Str) : Bool :=
  decide ((∀ i < w.length, ∃ p, dPos S s p = true ∧ dPosRank S s p = i) ∧
    ∀ p, dPos S s p = true →
      dPosRank S s p < w.length ∧ dEncodes S p (w.getD (dPosRank S s p) 0) = true)

/-- The decoder: `S` (resp. `Z`) is the set of the candidate words of the
string elements marked `sStr` (resp. `zStr`) that do spell their candidate
word. It never fails. -/
def decode : Option Instance :=
  some ⟨(Finset.univ.filter fun s => dSStr S s && dSpells S s (dWord S s)).image (dWord S),
    (Finset.univ.filter fun s => dZStr S s && dSpells S s (dWord S s)).image (dWord S)⟩

private theorem posRank_eq (s p : Fin S.card) : posRank s p = dPosRank S s p := by
  unfold posRank dPosRank
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [PosOf, PosLt, dPos, dPosLt]

private theorem digitRank_eq (p b : Fin S.card) : digitRank p b = dDigitRank S p b := by
  unfold digitRank dDigitRank
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [DigitOf, DigitLt, dDigit, dDigitLt]

private theorem encodes_iff (p : Fin S.card) (v : ℕ) : Encodes p v ↔ dEncodes S p v = true := by
  unfold Encodes dEncodes
  rw [decide_eq_true_iff]
  simp only [digitRank_eq]
  exact and_congr Iff.rfl
    (forall_congr' fun b => imp_congr Iff.rfl (and_congr Iff.rfl Bool.eq_iff_iff.symm))

private theorem spells_iff (s : Fin S.card) (w : Str) : Spells s w ↔ dSpells S s w = true := by
  unfold Spells dSpells
  rw [decide_eq_true_iff]
  simp only [posRank_eq]
  exact and_congr Iff.rfl
    (forall_congr' fun p => imp_congr Iff.rfl (and_congr Iff.rfl (encodes_iff S p _)))

private theorem size_le_digits {p : Fin S.card} {v : ℕ} (h : Encodes p v) :
    v.size ≤ (Finset.univ.filter fun b => dDigit S p b).card := by
  calc v.size = (Finset.range v.size).card := (Finset.card_range _).symm
    _ ≤ ((Finset.univ.filter fun b => dDigit S p b).image (dDigitRank S p)).card := by
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨b, hb, hr⟩ := h.1 j (Finset.mem_range.mp hj)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
        (digitRank_eq S p b) ▸ hr⟩
    _ ≤ _ := Finset.card_image_le

private theorem dValue_eq {p : Fin S.card} {v : ℕ} (h : Encodes p v) : dValue S p = v := by
  have hv : v < 2 ^ dNumDigits S p :=
    lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right two_pos (size_le_digits S h))
  have hbit : ∀ j : Fin (dNumDigits S p), dBit S p j = v.testBit j := by
    intro j
    by_cases hj : (j : ℕ) < v.size
    · obtain ⟨b, hb, hr⟩ := h.1 j hj
      have hone := (h.2 b hb).2
      rw [hr] at hone
      rw [dBit]
      cases ht : v.testBit j
      · rw [decide_eq_false_iff_not]
        rintro ⟨c, hc, hrc, hoc⟩
        have h2 := (h.2 c hc).2
        rw [digitRank_eq, hrc, ht] at h2
        exact absurd (h2.mp hoc) (by simp)
      · rw [decide_eq_true_iff]
        refine ⟨b, hb, (digitRank_eq S p b) ▸ hr, ?_⟩
        exact hone.mpr ht
    · have hf : v.testBit j = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right two_pos (not_lt.mp hj)))
      rw [hf, dBit, decide_eq_false_iff_not]
      rintro ⟨c, hc, hrc, -⟩
      have h2 := (h.2 c hc).1
      rw [digitRank_eq, hrc] at h2
      exact hj h2
  rw [dValue, funext hbit, Nat.ofBits_testBit, Nat.mod_eq_of_lt hv]

private theorem dWord_eq {s : Fin S.card} {w : Str} (h : Spells s w) : dWord S s = w := by
  have hlen : dLength S s = w.length := by
    rw [dLength, ← Finset.card_range w.length]
    congr 1
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [← posRank_eq]
      exact (h.2 p hp).1
    · intro hi
      obtain ⟨p, hp, hr⟩ := h.1 i hi
      exact ⟨p, hp, (posRank_eq S s p) ▸ hr⟩
  apply List.ext_getElem (by rw [dWord, List.length_ofFn, hlen])
  intro i hi hi'
  simp only [dWord, List.getElem_ofFn]
  obtain ⟨p, hp, hr⟩ := h.1 i hi'
  have hpi : (dPos S s p && dPosRank S s p == i) = true := by
    have hp' : dPos S s p = true := hp
    rw [← posRank_eq, hr, hp']
    simp
  have hfind : ∃ q, dPosAt S s i = some q := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨p, List.mem_finRange p, hpi⟩)
  obtain ⟨q, hq⟩ := hfind
  have hq' : (dPos S s q && dPosRank S s q == i) = true := List.find?_some
    (p := fun p => dPos S s p && dPosRank S s p == i) hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hq'
  rw [hq, Option.map_some, Option.getD_some]
  have he := (h.2 q hq'.1).2
  rw [posRank_eq, hq'.2, List.getD_eq_getElem _ _ hi'] at he
  exact dValue_eq S he

private theorem represents_decode {I : Instance} (hI : I ∈ decode S) :
    Represents (Fin S.card) I := by
  rw [decode, Option.mem_def, Option.some.injEq] at hI
  subst hI
  constructor
  · intro w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true]
    constructor
    · rintro ⟨s, ⟨hs, hsp⟩, rfl⟩
      exact ⟨s, hs, (spells_iff S s _).mpr hsp⟩
    · rintro ⟨s, hs, hsp⟩
      refine ⟨s, ⟨hs, ?_⟩, dWord_eq S hsp⟩
      rw [dWord_eq S hsp]
      exact (spells_iff S s w).mp hsp
  · intro w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true]
    constructor
    · rintro ⟨s, ⟨hs, hsp⟩, rfl⟩
      exact ⟨s, hs, (spells_iff S s _).mpr hsp⟩
    · rintro ⟨s, hs, hsp⟩
      refine ⟨s, ⟨hs, ?_⟩, dWord_eq S hsp⟩
      rw [dWord_eq S hsp]
      exact (spells_iff S s w).mp hsp

end Decoding

/-- The computable decoding of structures into concrete instances: it decodes
every presented structure (well-formed or not), into the unique instance the
structure represents. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun S _ hI => (holds_iff_of_represents (represents_decode S hI)).symm
  total := fun _ _ _ => rfl

end Spec

namespace Spec

open FirstOrder Language DescriptiveComplexity

/-! ### A worked example -/

/-- The instance `S = {[2], [1, 2]}`, `Z = {[2]}`. -/
def exampleInstance : Problem.Instance := ⟨{[2], [1, 2]}, {[2]}⟩

/-- The encoding of `exampleInstance`, written by hand: `0` is the instance
element; `1` is the string `[2]` of `S`, with position `2`, whose symbol `2`
(binary `10`) has digits `3` (`0`) and `4` (`1`); `5` is the string `[1, 2]` of
`S`, with positions `6` (symbol `1`, digit `7`) and `8` (symbol `2`, digits `9`
and `10`); `11` is the string `[2]` of `Z`, with position `12` (digits `13` and
`14`). -/
def examplePres : FinPresentation L where
  card := 15
  relBool := fun {n} R =>
    match n, R with
    | _, .sStr => fun x => x 0 == 1 || x 0 == 5
    | _, .zStr => fun x => x 0 == 11
    | _, .pos => fun x =>
      x 0 == 1 && x 1 == 2 || x 0 == 5 && (x 1 == 6 || x 1 == 8) || x 0 == 11 && x 1 == 12
    | _, .posLt => fun x => x 0 == 6 && x 1 == 8
    | _, .digit => fun x =>
      x 0 == 2 && (x 1 == 3 || x 1 == 4) || x 0 == 6 && x 1 == 7 ||
        x 0 == 8 && (x 1 == 9 || x 1 == 10) || x 0 == 12 && (x 1 == 13 || x 1 == 14)
    | _, .digitLt => fun x => x 0 == 3 && x 1 == 4 || x 0 == 9 && x 1 == 10 ||
      x 0 == 13 && x 1 == 14
    | _, .one => fun x => x 0 == 4 || x 0 == 7 || x 0 == 10 || x 0 == 14

/- The decoder recovers the instance, and the encoded universe has
`Problem.size exampleInstance = 15` elements. -/
#guard decode examplePres = some exampleInstance
#guard Problem.size exampleInstance = 15
#guard Fintype.card (encoding.Univ exampleInstance) = 15

/- The encoded structure has four digits equal to `1`, and four pairs related
by `posLt` or `digitLt`. -/
#guard (Finset.univ.filter fun x : encoding.Univ exampleInstance =>
  encoding.relBool exampleInstance amOne ![x]).card = 4
#guard (Finset.univ.filter fun x : encoding.Univ exampleInstance × encoding.Univ exampleInstance =>
  encoding.relBool exampleInstance amPosLt ![x.1, x.2] ||
    encoding.relBool exampleInstance amDigitLt ![x.1, x.2]).card = 4

end Spec

/-- Theorem 1.1 of the paper: Another MCS, restricted to instances with
`|Z| ≤ c · n`, is NP-complete – stated on the well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
