import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Reduction
import Coding

/-!
# Statement of Corollary 4.7(2), first sentence

ten Cate, Kolaitis, Lutz, *Query Repairs*: ⪯^cod-generalization-verification is
NExpTime-complete, even for inputs consisting of positive examples only.

The instances of `Problem.Instance` are encoded as bit strings by `Spec.enc`, a prefix code
built from three ingredients:

* a natural number is written by its binary digits (least significant first, as in
  `Nat.digits 2`), each digit `b` written as the two bits `true, b`, followed by the end
  marker `false`;
* a list is written by writing each element preceded by the bit `true`, followed by the end
  marker `false`;
* a structure is written as the concatenation of the codes of its fields, in order.

A database instance (a `Finset` of facts) is written as the list of its facts sorted in the
lexicographic order on atoms (`Spec.atomLinearOrder`: by relation symbol, then by the list of
arguments). The encoding has length linear in `Problem.size` (`Spec.enc_length_le`,
`Spec.size_le_enc`).

The decoder `Spec.dec` reads a word from left to right with one parser per rule; the lists are
read by recursions written with `Coding.Budget.fix`, started with the length of the word as
budget. It inverts the encoding (`Spec.dec_enc`).
-/

namespace Spec

open Problem Function

/-! ## Prefix codes -/

/-- `e` is a prefix code: a code word followed by any bit string determines the encoded value
and the rest of the string. -/
def PrefixCode {α : Type*} (e : α → List Bool) : Prop :=
  ∀ x y : α, ∀ r s : List Bool, e x ++ r = e y ++ s → x = y ∧ r = s

theorem PrefixCode.injective {α : Type*} {e : α → List Bool} (he : PrefixCode e) :
    Injective e := fun x y h => (he x y [] [] (by simpa using h)).1

theorem PrefixCode.comp {α β : Type*} {e : β → List Bool} (he : PrefixCode e) {f : α → β}
    (hf : Injective f) : PrefixCode (fun a => e (f a)) := by
  intro x y r s h
  obtain ⟨h1, h2⟩ := he _ _ _ _ h
  exact ⟨hf h1, h2⟩

theorem PrefixCode.append {α β : Type*} {e₁ : α → List Bool} {e₂ : β → List Bool}
    (h₁ : PrefixCode e₁) (h₂ : PrefixCode e₂) :
    PrefixCode (fun p : α × β => e₁ p.1 ++ e₂ p.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ r s h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h'⟩ := h₁ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := h₂ _ _ _ _ h'
  exact ⟨rfl, rfl⟩

/-- Code of a list: each element, preceded by `true`, then the end marker `false`. -/
def encList {α : Type*} (e : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (e x ++ encList e xs)

theorem encList_prefix {α : Type*} {e : α → List Bool} (he : PrefixCode e) :
    PrefixCode (encList e) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ r s h
    cases l₂ with
    | nil => simpa [encList] using h
    | cons y ys => simp [encList] at h
  | cons x xs ih =>
    intro l₂ r s h
    cases l₂ with
    | nil => simp [encList] at h
    | cons y ys =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := he x y _ _ h
      obtain ⟨rfl, rfl⟩ := ih ys r s h'
      exact ⟨rfl, rfl⟩

theorem length_encList {α : Type*} (e : α → List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => (e x).length + 1).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons x xs ih => simp [encList, ih]; omega

/-- Bounds on the length of a list code from bounds on the lengths of the element codes. -/
theorem encList_bounds {α : Type*} (e : α → List Bool) (sz : α → ℕ) (l : List α)
    (hlo : ∀ x ∈ l, sz x ≤ (e x).length) (hhi : ∀ x ∈ l, (e x).length + 1 ≤ 4 * sz x) :
    (l.map sz).sum + 1 ≤ (encList e l).length ∧
      (encList e l).length ≤ 4 * (l.map sz).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons x xs ih =>
    have h1 := hlo x (by simp)
    have h2 := hhi x (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun y hy => hlo y (by simp [hy])) (fun y hy => hhi y (by simp [hy]))
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-! ## Natural numbers -/

/-- The single bit `b`. -/
def bitCode (b : Bool) : List Bool := [b]

theorem bitCode_prefix : PrefixCode bitCode := by
  intro x y r s h
  simpa [bitCode] using h

/-- The binary digits of `n`, least significant first (`[]` for `0`). -/
def natBits (n : ℕ) : List Bool := (Nat.digits 2 n).map (· == 1)

theorem natBits_injective : Injective natBits := by
  have key : ∀ n, (natBits n).map (fun b => if b then 1 else 0) = Nat.digits 2 n := by
    intro n
    rw [natBits, List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro d hd
    have : d < 2 := Nat.digits_lt_base (by norm_num) hd
    interval_cases d <;> rfl
  intro m n h
  have := congrArg (fun l => Nat.ofDigits 2 (l.map fun b => if b then 1 else 0)) h
  simpa only [key, Nat.ofDigits_digits] using this

/-- Code of a natural number: its binary digits, each digit `b` as `true, b`, then `false`. -/
def encNat (n : ℕ) : List Bool := encList bitCode (natBits n)

theorem encNat_prefix : PrefixCode encNat :=
  (encList_prefix bitCode_prefix).comp natBits_injective

theorem encNat_bounds (n : ℕ) :
    numSize n ≤ (encNat n).length ∧ (encNat n).length + 1 ≤ 4 * numSize n := by
  have hlen : (encNat n).length = 2 * (Nat.digits 2 n).length + 1 := by
    have h2 : ∀ l : List ℕ,
        ((l.map (· == 1)).map fun x => (bitCode x).length + 1).sum = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons d ds ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons, bitCode,
          List.length_singleton]
        omega
    rw [encNat, length_encList, natBits, h2]
  rw [hlen, numSize]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.length_digits 2 n (by norm_num) hn.ne']
    omega

/-! ## Atoms and facts -/

/-- The fields of an atom. -/
def atomKey (a : Atom) : ℕ × List ℕ := (a.rel, a.args)

theorem atomKey_injective : Injective atomKey := by
  rintro ⟨r, l⟩ ⟨r', l'⟩ h
  simp only [atomKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Code of an atom or fact: its relation symbol, then its list of arguments. -/
def encAtom (a : Atom) : List Bool := encNat a.rel ++ encList encNat a.args

theorem encAtom_prefix : PrefixCode encAtom :=
  (encNat_prefix.append (encList_prefix encNat_prefix)).comp atomKey_injective

theorem encAtom_bounds (a : Atom) :
    atomSize a ≤ (encAtom a).length ∧ (encAtom a).length + 1 ≤ 4 * atomSize a := by
  obtain ⟨h1, h2⟩ := encNat_bounds a.rel
  obtain ⟨h3, h4⟩ := encList_bounds encNat numSize a.args
    (fun x _ => (encNat_bounds x).1) (fun x _ => (encNat_bounds x).2)
  simp only [encAtom, atomSize, List.length_append]
  omega

/-- The fields of an atom, ordered lexicographically: first the relation symbol, then the list of
arguments, itself compared lexicographically. -/
def atomLex (a : Atom) : ℕ ×ₗ List ℕ := toLex (a.rel, a.args)

theorem atomLex_injective : Injective atomLex := by
  intro a b h
  exact atomKey_injective (toLex.injective h)

/-- The linear order on atoms used to list the facts of a database instance: atoms are compared
lexicographically, first by relation symbol, then by their lists of arguments (in the
lexicographic order on lists of natural numbers). -/
instance atomLinearOrder : LinearOrder Atom :=
  LinearOrder.lift' atomLex atomLex_injective

/-- The facts of a database instance, sorted by `atomLinearOrder`. -/
def sortFacts (s : Finset Fact) : List Fact := s.sort (· ≤ ·)

theorem sortFacts_injective : Injective sortFacts := by
  intro s t h
  have := congrArg List.toFinset h
  simpa [sortFacts] using this

theorem sum_sortFacts (s : Finset Fact) (f : Fact → ℕ) :
    ((sortFacts s).map f).sum = s.sum f := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·)]
  simp only [sortFacts, Multiset.map_coe, Multiset.sum_coe]

/-- Code of a database instance: the list of its facts, sorted by `atomLinearOrder`. -/
def encFacts (s : Finset Fact) : List Bool := encList encAtom (sortFacts s)

theorem encFacts_prefix : PrefixCode encFacts :=
  (encList_prefix encAtom_prefix).comp sortFacts_injective

/-! ## Queries and examples -/

/-- The fields of a CQ. -/
def cqKey (q : CQ) : List ℕ × List Atom := (q.head, q.body)

theorem cqKey_injective : Injective cqKey := by
  rintro ⟨h, b⟩ ⟨h', b'⟩ e
  simp only [cqKey, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

/-- Code of a CQ: its list of answer variables, then its list of body atoms. -/
def encCQ (q : CQ) : List Bool := encList encNat q.head ++ encList encAtom q.body

theorem encCQ_prefix : PrefixCode encCQ :=
  ((encList_prefix encNat_prefix).append (encList_prefix encAtom_prefix)).comp cqKey_injective

theorem encCQ_bounds (q : CQ) :
    cqSize q ≤ (encCQ q).length ∧ (encCQ q).length + 1 ≤ 4 * cqSize q := by
  obtain ⟨h1, h2⟩ := encList_bounds encNat numSize q.head
    (fun x _ => (encNat_bounds x).1) (fun x _ => (encNat_bounds x).2)
  obtain ⟨h3, h4⟩ := encList_bounds encAtom atomSize q.body
    (fun x _ => (encAtom_bounds x).1) (fun x _ => (encAtom_bounds x).2)
  simp only [encCQ, cqSize, List.length_append]
  omega

/-- The fields of a data example. -/
def exampleKey (e : DataExample) : Finset Fact × List ℕ := (e.facts, e.tuple)

theorem exampleKey_injective : Injective exampleKey := by
  rintro ⟨f, t⟩ ⟨f', t'⟩ e
  simp only [exampleKey, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

/-- Code of a data example: its database instance, then its tuple of values. -/
def encExample (e : DataExample) : List Bool := encFacts e.facts ++ encList encNat e.tuple

theorem encExample_prefix : PrefixCode encExample :=
  (encFacts_prefix.append (encList_prefix encNat_prefix)).comp exampleKey_injective

theorem encExample_bounds (e : DataExample) :
    exampleSize e ≤ (encExample e).length ∧ (encExample e).length + 1 ≤ 4 * exampleSize e := by
  obtain ⟨h1, h2⟩ := encList_bounds encAtom atomSize (sortFacts e.facts)
    (fun x _ => (encAtom_bounds x).1) (fun x _ => (encAtom_bounds x).2)
  obtain ⟨h3, h4⟩ := encList_bounds encNat numSize e.tuple
    (fun x _ => (encNat_bounds x).1) (fun x _ => (encNat_bounds x).2)
  rw [sum_sortFacts] at h1 h2
  simp only [encExample, encFacts, exampleSize, List.length_append]
  omega

/-! ## Instances -/

/-- The fields of an instance. -/
def instanceKey (i : Instance) : CQ × List DataExample × CQ := (i.q, i.pos, i.cand)

theorem instanceKey_injective : Injective instanceKey := by
  rintro ⟨q, p, c⟩ ⟨q', p', c'⟩ e
  simp only [instanceKey, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rfl

/-- Code of an instance: the CQ `q`, then the list of positive examples, then the candidate
`q'`. -/
def encInstance (i : Instance) : List Bool :=
  encCQ i.q ++ (encList encExample i.pos ++ encCQ i.cand)

theorem encInstance_prefix : PrefixCode encInstance :=
  (encCQ_prefix.append ((encList_prefix encExample_prefix).append encCQ_prefix)).comp
    instanceKey_injective

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨encInstance, encInstance_prefix.injective⟩

theorem enc_bounds (i : Instance) :
    Problem.size i ≤ (enc i).length ∧ (enc i).length + 1 ≤ 4 * Problem.size i := by
  obtain ⟨h1, h2⟩ := encCQ_bounds i.q
  obtain ⟨h3, h4⟩ := encList_bounds encExample exampleSize i.pos
    (fun x _ => (encExample_bounds x).1) (fun x _ => (encExample_bounds x).2)
  obtain ⟨h5, h6⟩ := encCQ_bounds i.cand
  simp only [enc, Embedding.coeFn_mk, encInstance, Problem.size, List.length_append]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨4, 1, fun i => by have := (enc_bounds i).2; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := (enc_bounds i).1; rw [pow_one]; omega⟩

/-! ## Decoding

The decoder reads a code word from left to right. A *parser* takes a bit string and returns
a decoded value together with the rest of the string. A list is read by a recursion written
with `Coding.Budget.fix`; every call of such a recursion spends one unit of a budget that is
shared by the whole decoding, and the decoding is started with the length of the input word
as its budget. -/

open Coding

/-- A parser: from a bit string, a decoded value and the rest of the string. -/
abbrev Parser (α : Type) := List Bool → Budget (α × List Bool)

/-- Reads one bit. -/
def parseBit : Parser Bool := fun w =>
  match w with
  | [] => Budget.fail
  | b :: r => pure (b, r)

/-- Reads a list written by `encList`: while the next bit is `true`, an element is read with
`p`; the bit `false` ends the list. -/
def parseList {α : Type} (p : Parser α) : Parser (List α) :=
  Budget.fix (fun rec w =>
    match w with
    | [] => Budget.fail
    | false :: r => pure ([], r)
    | true :: r => do
      let (x, r₁) ← p r
      let (xs, r₂) ← rec r₁
      pure (x :: xs, r₂))

/-- Reads a value with `p`, then reads a second value with `q` from the rest of the string. -/
def parsePair {α β : Type} (p : Parser α) (q : Parser β) : Parser (α × β) := fun w => do
  let (a, r₁) ← p w
  let (b, r₂) ← q r₁
  pure ((a, b), r₂)

/-- Reads a value with `p` and applies `f` to it. -/
def parseMap {α β : Type} (f : α → β) (p : Parser α) : Parser β := fun w => do
  let (a, r) ← p w
  pure (f a, r)

/-- The natural number with the given binary digits, least significant first. -/
def bitsToNat (l : List Bool) : ℕ := Nat.ofDigits 2 (l.map fun b => if b then 1 else 0)

/-- Reads a natural number written by `encNat`. -/
def parseNat : Parser ℕ := parseMap bitsToNat (parseList parseBit)

/-- Reads an atom or a fact written by `encAtom`. -/
def parseAtom : Parser Atom :=
  parseMap (fun p => ⟨p.1, p.2⟩) (parsePair parseNat (parseList parseNat))

/-- Decidable equality of atoms, used to collect the decoded facts in a finite set. -/
instance atomDecEq : DecidableEq Atom := fun a b =>
  decidable_of_iff (atomKey a = atomKey b) atomKey_injective.eq_iff

/-- Reads a database instance written by `encFacts`. -/
def parseFacts : Parser (Finset Fact) := parseMap List.toFinset (parseList parseAtom)

/-- Reads a CQ written by `encCQ`. -/
def parseCQ : Parser CQ :=
  parseMap (fun p => ⟨p.1, p.2⟩) (parsePair (parseList parseNat) (parseList parseAtom))

/-- Reads a data example written by `encExample`. -/
def parseExample : Parser DataExample :=
  parseMap (fun p => ⟨p.1, p.2⟩) (parsePair parseFacts (parseList parseNat))

/-- Reads an instance written by `encInstance`. -/
def parseInstance : Parser Instance :=
  parseMap (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (parsePair parseCQ (parsePair (parseList parseExample) parseCQ))

/-- The decoder: reads an instance from the whole word, with the length of the word as budget;
fails when the word is not entirely read. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match Budget.run (parseInstance w) w.length with
  | some (i, []) => some i
  | _ => none

/-! ### Correctness of the decoder -/

/-- `p` reads back the codes of `e`: on a code word followed by any string, with a budget at
least the length of the code word, it returns the encoded value and the rest of the string,
and spends at most the length of the code word. -/
def Parses {α : Type} (p : Parser α) (e : α → List Bool) : Prop :=
  ∀ x r n, (e x).length ≤ n →
    ∃ m, (p (e x ++ r)).raw n = some ((x, r), m) ∧ n ≤ m + (e x).length

theorem parseBit_parses : Parses parseBit bitCode := by
  intro x r n _
  exact ⟨n, rfl, by simp [bitCode]⟩

theorem parseList_parses {α : Type} {p : Parser α} {e : α → List Bool} (hp : Parses p e) :
    Parses (parseList p) (encList e) := by
  have key : ∀ (l : List α) (r : List Bool) (k n : ℕ),
      (encList e l).length ≤ n → (encList e l).length ≤ k →
      ∃ m, (Budget.fixAux (fun rec w =>
          match w with
          | [] => Budget.fail
          | false :: r => pure ([], r)
          | true :: r => do
            let (x, r₁) ← p r
            let (xs, r₂) ← rec r₁
            pure (x :: xs, r₂)) k (encList e l ++ r)).raw n = some ((l, r), m) ∧
        n ≤ m + (encList e l).length := by
    intro l
    induction l with
    | nil =>
      intro r k n hn hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encList] at hk; omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [encList] at hn; omega⟩
      refine ⟨n, ?_, by simp [encList]⟩
      simp [encList]
    | cons x xs ih =>
      intro r k n hn hk
      have hlen : (encList e (x :: xs)).length = (e x).length + (encList e xs).length + 1 := by
        simp [encList]
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m₁, h₁, hm₁⟩ := hp x (encList e xs ++ r) n (by omega)
      obtain ⟨m₂, h₂, hm₂⟩ := ih r k m₁ (by omega) (by omega)
      refine ⟨m₂, ?_, by omega⟩
      simp only [encList, List.cons_append, List.append_assoc, Budget.raw_fixAux_succ,
        Budget.raw_bind, h₁]
      simp only [h₂, Budget.raw_pure]
  intro l r n hn
  exact key l r n n hn hn

theorem parsePair_parses {α β : Type} {p : Parser α} {q : Parser β} {e₁ : α → List Bool}
    {e₂ : β → List Bool} (hp : Parses p e₁) (hq : Parses q e₂) :
    Parses (parsePair p q) (fun x => e₁ x.1 ++ e₂ x.2) := by
  rintro ⟨a, b⟩ r n hn
  simp only [List.length_append] at hn
  obtain ⟨m₁, h₁, hm₁⟩ := hp a (e₂ b ++ r) n (by omega)
  obtain ⟨m₂, h₂, hm₂⟩ := hq b r m₁ (by omega)
  refine ⟨m₂, ?_, by simp only [List.length_append]; omega⟩
  simp only [parsePair, List.append_assoc, Budget.raw_bind, h₁]
  simp only [h₂, Budget.raw_pure]

theorem parseMap_parses {α β : Type} {p : Parser α} {e : α → List Bool} (hp : Parses p e)
    (f : α → β) (g : β → α) (hfg : ∀ y, f (g y) = y) (e' : β → List Bool)
    (he : ∀ y, e' y = e (g y)) : Parses (parseMap f p) e' := by
  intro y r n hn
  rw [he] at hn ⊢
  obtain ⟨m, h, hm⟩ := hp (g y) r n hn
  refine ⟨m, ?_, hm⟩
  simp only [parseMap, Budget.raw_bind, h, Budget.raw_pure, hfg]

theorem bitsToNat_natBits (n : ℕ) : bitsToNat (natBits n) = n := by
  have key : (natBits n).map (fun b => if b then 1 else 0) = Nat.digits 2 n := by
    rw [natBits, List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro d hd
    have : d < 2 := Nat.digits_lt_base (by norm_num) hd
    interval_cases d <;> rfl
  rw [bitsToNat, key, Nat.ofDigits_digits]

theorem parseNat_parses : Parses parseNat encNat :=
  parseMap_parses (parseList_parses parseBit_parses) bitsToNat natBits bitsToNat_natBits encNat
    (fun _ => rfl)

theorem parseAtom_parses : Parses parseAtom encAtom :=
  parseMap_parses (parsePair_parses parseNat_parses (parseList_parses parseNat_parses))
    _ atomKey (fun _ => rfl) encAtom (fun _ => rfl)

theorem parseFacts_parses : Parses parseFacts encFacts :=
  parseMap_parses (parseList_parses parseAtom_parses) List.toFinset sortFacts
    (fun s => by simp [sortFacts]) encFacts (fun _ => rfl)

theorem parseCQ_parses : Parses parseCQ encCQ :=
  parseMap_parses
    (parsePair_parses (parseList_parses parseNat_parses) (parseList_parses parseAtom_parses))
    _ cqKey (fun _ => rfl) encCQ (fun _ => rfl)

theorem parseExample_parses : Parses parseExample encExample :=
  parseMap_parses (parsePair_parses parseFacts_parses (parseList_parses parseNat_parses))
    _ exampleKey (fun _ => rfl) encExample (fun _ => rfl)

theorem parseInstance_parses : Parses parseInstance encInstance :=
  parseMap_parses
    (parsePair_parses parseCQ_parses
      (parsePair_parses (parseList_parses parseExample_parses) parseCQ_parses))
    _ instanceKey (fun _ => rfl) encInstance (fun _ => rfl)

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  obtain ⟨m, h, -⟩ := parseInstance_parses i [] (enc i).length le_rfl
  have hrun : Budget.run (parseInstance (enc i)) (enc i).length = some (i, []) :=
    Budget.run_eq_some.2 ⟨m, by simpa [enc] using h⟩
  simp [dec, hrun]

end Spec

/-- Corollary 4.7(2), first sentence, of ten Cate, Kolaitis, Lutz, *Query Repairs*:
⪯^cod-generalization-verification, on inputs whose examples are all positive, is complete for
`NEXP` under polynomial-time many-one reductions, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.NEXP Spec.enc {i | Problem.IsYes i}
