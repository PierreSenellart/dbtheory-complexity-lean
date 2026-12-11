import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE

/-!
# Statement of Corollary 6.4, item 1, of "Minimizing Conjunctive Regular Path Queries"

Instances of `Problem` are encoded as bit strings by a self-delimiting (prefix-free) code:

* a natural number `n` is written as its binary digits (`Nat.bits n`, least significant first),
  each digit `b` preceded by a `true` marker, followed by a closing `false`;
* a list is written as its elements, each preceded by a `true` marker, followed by a closing
  `false`;
* a regular expression is written in prefix (Polish) notation, each node being a 3-bit tag
  followed by the codes of its children (a letter node is followed by the code of the letter);
* a CRPQ is the code of its list of output variables followed by the code of its list of atoms,
  an atom `(x, r, y)` being the codes of `x`, `r`, `y` in sequence;
* an instance is the code of the list of its letters in increasing order, followed by the code of
  its list of disjuncts, followed by the code of the bound `k`.

The code length and `Problem.size` are within constant factors of each other
(`Spec.enc_length_le`, `Spec.size_le_enc`).

The decoder `Spec.dec` reads a code back. It is made of one parser per part of the code, each
returning the value read and the number of bits read; the two recursive parsers (of lists and
of regular expressions) are written with `Coding.Budget.fix`, and the decoder is started with a
budget equal to the length of the word. `Spec.dec_enc` states that it inverts `Spec.enc`.
-/

namespace Spec

open Problem

/-! ## Prefix-free codes -/

/-- A code `f` is prefix-free in the strong sense used here: from `f x ++ r = f y ++ s` one
recovers `x = y` and `r = s`. -/
def PrefixFree {α : Type*} (f : α → List Bool) : Prop :=
  ∀ x y (r s : List Bool), f x ++ r = f y ++ s → x = y ∧ r = s

theorem PrefixFree.injective {α : Type*} {f : α → List Bool} (h : PrefixFree f) :
    Function.Injective f := fun x y hxy =>
  (h x y [] [] (by simpa using hxy)).1

theorem PrefixFree.comp {α β : Type*} {f : α → List Bool} (h : PrefixFree f) {g : β → α}
    (hg : Function.Injective g) : PrefixFree (fun x => f (g x)) := by
  intro x y r s hxy
  obtain ⟨h1, h2⟩ := h _ _ _ _ hxy
  exact ⟨hg h1, h2⟩

theorem PrefixFree.pair {α β : Type*} {f : α → List Bool} {g : β → List Bool}
    (hf : PrefixFree f) (hg : PrefixFree g) : PrefixFree (fun p : α × β => f p.1 ++ g p.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ r s h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h'⟩ := hf _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := hg _ _ _ _ h'
  exact ⟨rfl, rfl⟩

/-- Code of a list: each element's code preceded by `true`, then a closing `false`. -/
def encList {α : Type*} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: l => true :: (f x ++ encList f l)

theorem PrefixFree.list {α : Type*} {f : α → List Bool} (hf : PrefixFree f) :
    PrefixFree (encList f) := by
  intro l
  induction l with
  | nil =>
    intro l' r s h
    cases l' with
    | nil => simpa [encList] using h
    | cons y l' => simp [encList] at h
  | cons x l ih =>
    intro l' r s h
    cases l' with
    | nil => simp [encList] at h
    | cons y l' =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := hf _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih _ _ _ h'
      exact ⟨rfl, rfl⟩

theorem length_encList {α : Type*} (f : α → List Bool) (l : List α) :
    (encList f l).length = (l.map (fun x => (f x).length + 1)).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons x l ih => simp [encList, ih]; omega

theorem length_encList_le {α : Type*} (f : α → List Bool) (g : α → ℕ) (c : ℕ) (l : List α)
    (h : ∀ x ∈ l, (f x).length + 1 ≤ c * g x) :
    (encList f l).length ≤ c * (l.map g).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons,
      mul_add]
    omega

theorem le_length_encList {α : Type*} (f : α → List Bool) (g : α → ℕ) (l : List α)
    (h : ∀ x ∈ l, g x ≤ (f x).length) :
    (l.map g).sum + 1 ≤ (encList f l).length := by
  induction l with
  | nil => simp [encList]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-! ## Natural numbers -/

/-- Binary digits read back, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [Nat.zero_bits, ofBits]
      · rw [Nat.bit0_bits k (by omega)]
        simp [ofBits, ih k (by omega)]
    · rw [Nat.bit1_bits k]
      simp [ofBits, ih k (by omega)]
      omega

theorem bits_injective : Function.Injective Nat.bits := fun m n h => by
  rw [← ofBits_bits m, ← ofBits_bits n, h]

/-- Code of a natural number: its binary digits (least significant first), as a list of bits. -/
def encNat (n : ℕ) : List Bool := encList (fun b : Bool => [b]) n.bits

theorem prefixFree_bit : PrefixFree (fun b : Bool => [b]) := by
  intro x y r s h
  simpa using h

theorem prefixFree_encNat : PrefixFree encNat :=
  prefixFree_bit.list.comp bits_injective

theorem length_encNat (n : ℕ) : (encNat n).length = 2 * Nat.size n + 1 := by
  rw [encNat, length_encList, ← Nat.size_eq_bits_len]
  generalize n.bits = l
  induction l with
  | nil => simp
  | cons b l ih => simp at ih ⊢; omega

theorem length_encNat_add_one (n : ℕ) : (encNat n).length + 1 = 2 * natSize n := by
  rw [length_encNat, natSize]; ring

theorem natSize_le_length_encNat (n : ℕ) : natSize n ≤ (encNat n).length := by
  rw [length_encNat, natSize]; omega

/-! ## Regular expressions -/

/-- Code of a regular expression, in prefix notation with 3-bit node tags. -/
def encRegex : RegularExpression ℕ → List Bool
  | .zero => [false, false, false]
  | .epsilon => [false, false, true]
  | .char a => [false, true, false] ++ encNat a
  | .plus r s => [false, true, true] ++ (encRegex r ++ encRegex s)
  | .comp r s => [true, false, false] ++ (encRegex r ++ encRegex s)
  | .star r => [true, false, true] ++ encRegex r

theorem prefixFree_encRegex : PrefixFree encRegex := by
  intro x
  induction x with
  | zero => intro y r s h; cases y <;> simp_all [encRegex]
  | epsilon => intro y r s h; cases y <;> simp_all [encRegex]
  | char a =>
    intro y r s h
    cases y <;> simp [encRegex] at h
    obtain ⟨rfl, rfl⟩ := prefixFree_encNat _ _ _ _ h
    exact ⟨rfl, rfl⟩
  | plus r₁ r₂ ih₁ ih₂ =>
    intro y r s h
    cases y <;> simp [encRegex] at h
    obtain ⟨rfl, h'⟩ := ih₁ _ _ _ h
    obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ h'
    exact ⟨rfl, rfl⟩
  | comp r₁ r₂ ih₁ ih₂ =>
    intro y r s h
    cases y <;> simp [encRegex] at h
    obtain ⟨rfl, h'⟩ := ih₁ _ _ _ h
    obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ h'
    exact ⟨rfl, rfl⟩
  | star r₁ ih =>
    intro y r s h
    cases y <;> simp [encRegex] at h
    obtain ⟨rfl, rfl⟩ := ih _ _ _ h
    exact ⟨rfl, rfl⟩

theorem length_encRegex_le (r : RegularExpression ℕ) :
    (encRegex r).length ≤ 3 * regexSize r := by
  induction r with
  | zero => simp [encRegex, regexSize]
  | epsilon => simp [encRegex, regexSize]
  | char a =>
    have := length_encNat_add_one a
    simp [encRegex, regexSize]; omega
  | plus r s ihr ihs => simp [encRegex, regexSize]; omega
  | comp r s ihr ihs => simp [encRegex, regexSize]; omega
  | star r ih => simp [encRegex, regexSize]; omega

theorem regexSize_le_length_encRegex (r : RegularExpression ℕ) :
    regexSize r ≤ (encRegex r).length := by
  induction r with
  | zero => simp [encRegex, regexSize]
  | epsilon => simp [encRegex, regexSize]
  | char a =>
    have := natSize_le_length_encNat a
    simp [encRegex, regexSize]; omega
  | plus r s ihr ihs => simp [encRegex, regexSize]; omega
  | comp r s ihr ihs => simp [encRegex, regexSize]; omega
  | star r ih => simp [encRegex, regexSize]; omega

/-! ## CRPQs -/

/-- Code of an atom `(x, r, y)`: the codes of `x`, `r` and `y` in sequence. -/
def encAtom (a : ℕ × RegularExpression ℕ × ℕ) : List Bool :=
  encNat a.1 ++ (encRegex a.2.1 ++ encNat a.2.2)

theorem prefixFree_encAtom : PrefixFree encAtom :=
  prefixFree_encNat.pair (prefixFree_encRegex.pair prefixFree_encNat)

/-- Code of a CRPQ: the code of its output list followed by the code of its atom list. -/
def encCRPQ (γ : CRPQ) : List Bool :=
  encList encNat γ.outputs ++ encList encAtom γ.atoms

theorem prefixFree_encCRPQ : PrefixFree encCRPQ := by
  have h := (prefixFree_encNat.list.pair prefixFree_encAtom.list).comp
    (g := fun γ : CRPQ => (γ.outputs, γ.atoms))
    (by rintro ⟨o, a⟩ ⟨o', a'⟩ h; simp_all)
  exact h

theorem length_encCRPQ_le (γ : CRPQ) : (encCRPQ γ).length + 1 ≤ 3 * crpqSize γ := by
  have h1 := length_encList_le encNat natSize 3 γ.outputs
    (fun n _ => by have := length_encNat_add_one n; omega)
  have h2 := length_encList_le encAtom
    (fun a => natSize a.1 + regexSize a.2.1 + natSize a.2.2) 3 γ.atoms
    (fun a _ => by
      have := length_encNat_add_one a.1
      have := length_encNat_add_one a.2.2
      have := length_encRegex_le a.2.1
      simp only [encAtom, List.length_append]; omega)
  simp only [encCRPQ, crpqSize, List.length_append]
  omega

theorem crpqSize_le_length_encCRPQ (γ : CRPQ) : crpqSize γ ≤ (encCRPQ γ).length := by
  have h1 := le_length_encList encNat natSize γ.outputs
    (fun n _ => natSize_le_length_encNat n)
  have h2 := le_length_encList encAtom
    (fun a => natSize a.1 + regexSize a.2.1 + natSize a.2.2) γ.atoms
    (fun a _ => by
      have := natSize_le_length_encNat a.1
      have := natSize_le_length_encNat a.2.2
      have := regexSize_le_length_encRegex a.2.1
      simp only [encAtom, List.length_append]; omega)
  simp only [encCRPQ, crpqSize, List.length_append]
  omega

/-! ## Instances -/

/-- The letters of the alphabet, in increasing order. -/
def sortedAlphabet (I : Instance) : List ℕ := I.alphabet.sort (· ≤ ·)

/-- Code of an instance: the code of the sorted list of letters, then the code of the list of
disjuncts, then the code of the bound. -/
def encode (I : Instance) : List Bool :=
  encList encNat (sortedAlphabet I) ++ (encList encCRPQ I.query ++ encNat I.bound)

theorem encode_injective : Function.Injective encode := by
  have h := (prefixFree_encNat.list.pair (prefixFree_encCRPQ.list.pair prefixFree_encNat)).comp
    (g := fun I : Instance => (sortedAlphabet I, I.query, I.bound))
    (by
      rintro ⟨A, q, k⟩ ⟨A', q', k'⟩ h
      simp only [sortedAlphabet, Prod.mk.injEq] at h
      obtain ⟨hA, rfl, rfl⟩ := h
      have : A = A' := by
        rw [← Finset.sort_toFinset A (· ≤ ·), ← Finset.sort_toFinset A' (· ≤ ·), hA]
      subst this
      rfl)
  exact h.injective

/-- The encoding of instances as bit strings. -/
def enc : Instance ↪ List Bool := ⟨encode, encode_injective⟩

theorem sum_sortedAlphabet (I : Instance) :
    ((sortedAlphabet I).map natSize).sum = I.alphabet.sum natSize := by
  rw [sortedAlphabet, ← Finset.sum_map_toList]
  exact ((Finset.sort_perm_toList I.alphabet (· ≤ ·)).map natSize).sum_eq

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨3, 1, fun I => ?_⟩
  have h1 := length_encList_le encNat natSize 3 (sortedAlphabet I)
    (fun n _ => by have := length_encNat_add_one n; omega)
  have h2 := length_encList_le encCRPQ crpqSize 3 I.query
    (fun γ _ => length_encCRPQ_le γ)
  have h3 := length_encNat_add_one I.bound
  rw [sum_sortedAlphabet] at h1
  simp only [enc, Function.Embedding.coeFn_mk, encode, List.length_append, Problem.size,
    pow_one]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  have h1 := le_length_encList encNat natSize (sortedAlphabet I)
    (fun n _ => natSize_le_length_encNat n)
  have h2 := le_length_encList encCRPQ crpqSize I.query
    (fun γ _ => crpqSize_le_length_encCRPQ γ)
  have h3 := natSize_le_length_encNat I.bound
  rw [sum_sortedAlphabet] at h1
  simp only [enc, Function.Embedding.coeFn_mk, encode, List.length_append, Problem.size,
    pow_one]
  omega

/-! ## Decoder -/

open Coding

/-- A parser: from a word, the value read at its start and the number of bits read. -/
abbrev Parser (α : Type) := List Bool → Budget (α × ℕ)

/-- Reads one bit. -/
def parseBit : Parser Bool := fun l =>
  match l with
  | b :: _ => pure (b, 1)
  | [] => Budget.fail

/-- Reads a list written by `encList`, each element being read by `p`. -/
def parseList {α : Type} (p : Parser α) : Parser (List α) :=
  Budget.fix (fun rec l =>
    match l with
    | false :: _ => pure ([], 1)
    | true :: l' => do
      let (x, n) ← p l'
      let (xs, m) ← rec (l'.drop n)
      pure (x :: xs, n + m + 1)
    | [] => Budget.fail)

/-- Reads a natural number written by `encNat`. -/
def parseNat : Parser ℕ := fun l => do
  let (bs, n) ← parseList parseBit l
  pure (ofBits bs, n)

/-- Reads a regular expression written by `encRegex`. -/
def parseRegex : Parser (RegularExpression ℕ) :=
  Budget.fix (fun rec l =>
    match l with
    | false :: false :: false :: _ => pure (.zero, 3)
    | false :: false :: true :: _ => pure (.epsilon, 3)
    | false :: true :: false :: l' => do
      let (a, n) ← parseNat l'
      pure (.char a, n + 3)
    | false :: true :: true :: l' => do
      let (r, n) ← rec l'
      let (s, m) ← rec (l'.drop n)
      pure (.plus r s, n + m + 3)
    | true :: false :: false :: l' => do
      let (r, n) ← rec l'
      let (s, m) ← rec (l'.drop n)
      pure (.comp r s, n + m + 3)
    | true :: false :: true :: l' => do
      let (r, n) ← rec l'
      pure (.star r, n + 3)
    | _ => Budget.fail)

/-- Reads an atom written by `encAtom`. -/
def parseAtom : Parser (ℕ × RegularExpression ℕ × ℕ) := fun l => do
  let (x, n) ← parseNat l
  let (r, m) ← parseRegex (l.drop n)
  let (y, k) ← parseNat ((l.drop n).drop m)
  pure ((x, r, y), n + m + k)

/-- Reads a CRPQ written by `encCRPQ`. -/
def parseCRPQ : Parser CRPQ := fun l => do
  let (o, n) ← parseList parseNat l
  let (a, m) ← parseList parseAtom (l.drop n)
  pure (⟨o, a⟩, n + m)

/-- Reads an instance written by `encode`. -/
def parseInstance : Parser Instance := fun l => do
  let (A, n) ← parseList parseNat l
  let (q, m) ← parseList parseCRPQ (l.drop n)
  let (k, j) ← parseNat ((l.drop n).drop m)
  pure (⟨A.toFinset, q, k⟩, n + m + j)

/-- The decoder: reads an instance at the start of the word, with a budget of recursive calls
equal to the length of the word. -/
def dec (w : List Bool) : Option Instance :=
  ((parseInstance w).run w.length).map Prod.fst

/-! ## Correctness of the decoder -/

/-- `P` reads back the codes `f x`: on a word starting with `f x`, given a budget at least the
length of `f x`, it returns `x` and that length, and spends at most that length. -/
def Parses {α : Type} (P : Parser α) (f : α → List Bool) : Prop :=
  ∀ x rest n, (f x).length ≤ n →
    ∃ m, (P (f x ++ rest)).raw n = some ((x, (f x).length), m) ∧ n ≤ m + (f x).length

theorem parses_bit : Parses parseBit (fun b => [b]) := by
  intro b rest n _
  exact ⟨n, rfl, by simp⟩

theorem parses_list {α : Type} {p : Parser α} {f : α → List Bool} (hp : Parses p f) :
    Parses (parseList p) (encList f) := by
  -- the recursion, at any depth at least the length of the code
  have key : ∀ (l : List α) (k n : ℕ) (rest : List Bool), (encList f l).length ≤ k →
      (encList f l).length ≤ n →
      ∃ m, (Budget.fixAux (fun rec l =>
        match l with
        | false :: _ => pure ([], 1)
        | true :: l' => do
          let (x, n) ← p l'
          let (xs, m) ← rec (l'.drop n)
          pure (x :: xs, n + m + 1)
        | [] => Budget.fail) k (encList f l ++ rest)).raw n =
          some ((l, (encList f l).length), m) ∧ n ≤ m + (encList f l).length := by
    intro l
    induction l with
    | nil =>
      intro k n rest hk hn
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [encList] at hk; omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [encList] at hn; omega⟩
      refine ⟨n, ?_, by simp [encList]⟩
      simp [encList]
    | cons x l ih =>
      intro k n rest hk hn
      simp only [encList, List.length_cons, List.length_append] at hk hn
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m₁, h₁, hm₁⟩ := hp x (encList f l ++ rest) n (by omega)
      obtain ⟨m₂, h₂, hm₂⟩ := ih k m₁ rest (by omega) (by omega)
      refine ⟨m₂, ?_, ?_⟩
      · simp only [encList, List.cons_append, List.append_assoc, Budget.raw_fixAux_succ,
          Budget.raw_bind, h₁, List.drop_left, h₂, List.length_cons, List.length_append]
        simp only [Budget.raw_pure]
      · simp only [encList, List.length_cons, List.length_append]
        omega
  intro l rest n hn
  exact key l n n rest hn hn

theorem parses_nat : Parses parseNat encNat := by
  intro a rest n hn
  obtain ⟨m, h, hm⟩ := parses_list parses_bit a.bits rest n hn
  refine ⟨m, ?_, hm⟩
  simp only [parseNat, Budget.raw_bind, encNat] at h ⊢
  rw [h]
  simp [ofBits_bits]

theorem parses_regex : Parses parseRegex encRegex := by
  have key : ∀ (r : RegularExpression ℕ) (k n : ℕ) (rest : List Bool), (encRegex r).length ≤ k →
      (encRegex r).length ≤ n →
      ∃ m, (Budget.fixAux (fun rec l =>
        match l with
        | false :: false :: false :: _ => pure (.zero, 3)
        | false :: false :: true :: _ => pure (.epsilon, 3)
        | false :: true :: false :: l' => do
          let (a, n) ← parseNat l'
          pure (.char a, n + 3)
        | false :: true :: true :: l' => do
          let (r, n) ← rec l'
          let (s, m) ← rec (l'.drop n)
          pure (.plus r s, n + m + 3)
        | true :: false :: false :: l' => do
          let (r, n) ← rec l'
          let (s, m) ← rec (l'.drop n)
          pure (.comp r s, n + m + 3)
        | true :: false :: true :: l' => do
          let (r, n) ← rec l'
          pure (.star r, n + 3)
        | _ => Budget.fail) k (encRegex r ++ rest)).raw n =
          some ((r, (encRegex r).length), m) ∧ n ≤ m + (encRegex r).length := by
    intro r
    induction r with
    | zero =>
      intro k n rest hk hn
      simp only [encRegex, List.length_cons, List.length_nil] at hk hn ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact ⟨n, rfl, by omega⟩
    | epsilon =>
      intro k n rest hk hn
      simp only [encRegex, List.length_cons, List.length_nil] at hk hn ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact ⟨n, rfl, by omega⟩
    | char a =>
      intro k n rest hk hn
      simp only [encRegex, List.length_cons, List.length_nil, List.length_append] at hk hn ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m₁, h₁, hm₁⟩ := parses_nat a rest n (by omega)
      refine ⟨m₁, ?_, by omega⟩
      simp only [List.cons_append, List.nil_append, Budget.raw_fixAux_succ, Budget.raw_bind, h₁,
        Budget.raw_pure]
      congr 3
      omega
    | plus r s ihr ihs =>
      intro k n rest hk hn
      simp only [encRegex, List.length_cons, List.length_nil, List.length_append] at hk hn ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m₁, h₁, hm₁⟩ := ihr k n (encRegex s ++ rest) (by omega) (by omega)
      obtain ⟨m₂, h₂, hm₂⟩ := ihs k m₁ rest (by omega) (by omega)
      refine ⟨m₂, ?_, by omega⟩
      simp only [List.cons_append, List.nil_append, List.append_assoc, Budget.raw_fixAux_succ,
        Budget.raw_bind, h₁, List.drop_left, h₂, Budget.raw_pure]
      congr 3
      omega
    | comp r s ihr ihs =>
      intro k n rest hk hn
      simp only [encRegex, List.length_cons, List.length_nil, List.length_append] at hk hn ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m₁, h₁, hm₁⟩ := ihr k n (encRegex s ++ rest) (by omega) (by omega)
      obtain ⟨m₂, h₂, hm₂⟩ := ihs k m₁ rest (by omega) (by omega)
      refine ⟨m₂, ?_, by omega⟩
      simp only [List.cons_append, List.nil_append, List.append_assoc, Budget.raw_fixAux_succ,
        Budget.raw_bind, h₁, List.drop_left, h₂, Budget.raw_pure]
      congr 3
      omega
    | star r ih =>
      intro k n rest hk hn
      simp only [encRegex, List.length_cons, List.length_nil, List.length_append] at hk hn ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m₁, h₁, hm₁⟩ := ih k n rest (by omega) (by omega)
      refine ⟨m₁, ?_, by omega⟩
      simp only [List.cons_append, List.nil_append, Budget.raw_fixAux_succ, Budget.raw_bind, h₁,
        Budget.raw_pure]
      congr 3
      omega
  intro r rest n hn
  exact key r n n rest hn hn

theorem parses_atom : Parses parseAtom encAtom := by
  rintro ⟨x, r, y⟩ rest n hn
  simp only [encAtom, List.length_append] at hn ⊢
  obtain ⟨m₁, h₁, hm₁⟩ := parses_nat x (encRegex r ++ encNat y ++ rest) n (by omega)
  obtain ⟨m₂, h₂, hm₂⟩ := parses_regex r (encNat y ++ rest) m₁ (by omega)
  obtain ⟨m₃, h₃, hm₃⟩ := parses_nat y rest m₂ (by omega)
  refine ⟨m₃, ?_, by omega⟩
  simp only [parseAtom, List.append_assoc, Budget.raw_bind] at h₁ ⊢
  rw [h₁]
  simp only [List.drop_left, h₂, h₃, Budget.raw_pure, Nat.add_assoc]

theorem parses_crpq : Parses parseCRPQ encCRPQ := by
  rintro ⟨o, a⟩ rest n hn
  simp only [encCRPQ, List.length_append] at hn ⊢
  obtain ⟨m₁, h₁, hm₁⟩ := parses_list parses_nat o (encList encAtom a ++ rest) n (by omega)
  obtain ⟨m₂, h₂, hm₂⟩ := parses_list parses_atom a rest m₁ (by omega)
  refine ⟨m₂, ?_, by omega⟩
  simp only [parseCRPQ, List.append_assoc, Budget.raw_bind] at h₁ ⊢
  rw [h₁]
  simp only [List.drop_left, h₂, Budget.raw_pure]

theorem parseInstance_encode (I : Instance) :
    ∃ m, (parseInstance (encode I)).raw (encode I).length =
      some ((I, (encode I).length), m) := by
  obtain ⟨A, q, k⟩ := I
  have hl := List.length_append (as := encList encNat (sortedAlphabet ⟨A, q, k⟩))
    (bs := encList encCRPQ q ++ encNat k)
  simp only [List.length_append] at hl
  obtain ⟨m₁, h₁, hm₁⟩ := parses_list parses_nat (sortedAlphabet ⟨A, q, k⟩)
    (encList encCRPQ q ++ encNat k) (encode ⟨A, q, k⟩).length (by simp [encode])
  obtain ⟨m₂, h₂, hm₂⟩ := parses_list parses_crpq q (encNat k) m₁ (by simp [encode] at hm₁; omega)
  obtain ⟨m₃, h₃, hm₃⟩ := parses_nat k [] m₂ (by simp [encode] at hm₁; omega)
  rw [List.append_nil] at h₃
  refine ⟨m₃, ?_⟩
  simp only [encode] at h₁ ⊢
  simp only [parseInstance, Budget.raw_bind]
  rw [h₁]
  simp only [List.drop_left, h₂, h₃, Budget.raw_pure, sortedAlphabet, Finset.sort_toFinset,
    List.length_append, Nat.add_assoc]

theorem dec_enc : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i := by
  intro I
  obtain ⟨m, h⟩ := parseInstance_encode I
  simp [dec, enc, Budget.run, h]

end Spec

/-- Corollary 6.4, item 1: for each of the two problems (CRPQ minimization, UCRPQ minimization),
restricted to input queries of path-width at most `1`, the set of yes-instances is
`EXPSPACE`-hard under polynomial-time many-one reductions, with instances encoded by
`Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
