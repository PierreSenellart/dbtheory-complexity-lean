import Problem
import Coding
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Statement of Corollary 26 (Oriol, ICDT 2026)

"Deciding `CQ¬_HT` membership is EXPTIME-hard."

Instances (`Problem.Instance`, boolean queries with negated atoms) are encoded as bit strings by
`Spec.enc`, a prefix-free encoding of the syntax tree of the query, in which every natural number
(predicate name, variable or constant name) is written in binary. `MainStatement` says that the set
of yes-instances is hard for `EXP` under polynomial-time many-one reductions, with respect to this
encoding. `Spec.dec` is a decoder that reads a query back from its code (`Spec.dec_enc`).
-/

namespace Spec

open Problem

/-! ## Prefix-free encodings -/

/-- An encoding is prefix-free and injective: equal concatenations `f a ++ r = f b ++ s` force
`a = b` and `r = s`. -/
def PrefixFree {α : Type} (f : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r s : List Bool, f a ++ r = f b ++ s → a = b ∧ r = s

/-- A natural number in binary, least significant bit first: each bit `b` is written as the pair
`true, b`, and the number ends with a single `false`. Zero is `[false]`. -/
def encNat (n : ℕ) : List Bool :=
  if n = 0 then [false] else true :: (n % 2 == 1) :: encNat (n / 2)
decreasing_by omega

theorem encNat_zero : encNat 0 = [false] := by
  rw [encNat]; simp

theorem encNat_pos {n : ℕ} (h : n ≠ 0) :
    encNat n = true :: (n % 2 == 1) :: encNat (n / 2) := by
  rw [encNat]; simp [h]

theorem size_eq_size_div_two_add_one {n : ℕ} (h : n ≠ 0) : Nat.size n = Nat.size (n / 2) + 1 := by
  have hb : n = Nat.bit (n % 2 == 1) (n / 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [Nat.bit, h2] <;> omega
  conv_lhs => rw [hb]
  rw [Nat.size_bit (by rw [← hb]; exact h)]

theorem encNat_length (n : ℕ) : (encNat n).length = 2 * Nat.size n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [encNat_zero]
    · rw [encNat_pos h, size_eq_size_div_two_add_one h]
      simp only [List.length_cons]
      rw [ih (n / 2) (by omega)]
      ring

theorem encNat_prefixFree : PrefixFree encNat := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b r s hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simpa [encNat_zero] using hab
    · rw [encNat_pos hb] at hab; subst ha; simp [encNat_zero] at hab
    · rw [encNat_pos ha] at hab; subst hb; simp [encNat_zero] at hab
    · rw [encNat_pos ha, encNat_pos hb] at hab
      simp only [List.cons_append, List.cons.injEq, true_and] at hab
      obtain ⟨hbit, hrest⟩ := hab
      obtain ⟨hdiv, hrs⟩ := ih (a / 2) (by omega) (b / 2) r s hrest
      refine ⟨?_, hrs⟩
      have hmod : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp_all
      omega

/-- A list: each element is preceded by `true`, and the list ends with `false`. -/
def encList {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (f a ++ encList f l)

theorem encList_length {α : Type} (f : α → List Bool) (l : List α) :
    (encList f l).length = (l.map fun a => (f a).length + 1).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a l ih => simp [encList, ih]; omega

theorem encList_prefixFree {α : Type} {f : α → List Bool} (hf : PrefixFree f) :
    PrefixFree (encList f) := by
  intro l
  induction l with
  | nil =>
    intro l' r s h
    cases l' with
    | nil => simpa [encList] using h
    | cons b l' => simp [encList] at h
  | cons a l ih =>
    intro l' r s h
    cases l' with
    | nil => simp [encList] at h
    | cons b l' =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨hab, h'⟩ := hf a b _ _ h
      subst hab
      obtain ⟨hl, hrs⟩ := ih l' r s h'
      exact ⟨by rw [hl], hrs⟩

/-! ## Encoding of queries -/

/-- A term: `true` for a variable, `false` for a constant, followed by its name. -/
def encTerm : Term → List Bool
  | .var v => true :: encNat v
  | .const c => false :: encNat c

/-- An atom: its predicate name, followed by the list of its arguments. -/
def encAtom (a : Atom) : List Bool :=
  encNat a.pred ++ encList encTerm a.args

/-- A query: the list of its positive atoms, followed by the list of its negated atoms. -/
def encQuery (q : Query) : List Bool :=
  encList encAtom q.pos ++ encList encAtom q.neg

theorem encTerm_prefixFree : PrefixFree encTerm := by
  intro a b r s h
  cases a <;> cases b <;> simp only [encTerm, List.cons_append, List.cons.injEq,
    Bool.true_eq_false, Bool.false_eq_true, false_and, true_and] at h
  · obtain ⟨h1, h2⟩ := encNat_prefixFree _ _ _ _ h; exact ⟨by rw [h1], h2⟩
  · obtain ⟨h1, h2⟩ := encNat_prefixFree _ _ _ _ h; exact ⟨by rw [h1], h2⟩

theorem encAtom_prefixFree : PrefixFree encAtom := by
  intro a b r s h
  simp only [encAtom, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := encNat_prefixFree _ _ _ _ h
  obtain ⟨h3, h4⟩ := encList_prefixFree encTerm_prefixFree _ _ _ _ h2
  obtain ⟨p, args⟩ := a
  obtain ⟨p', args'⟩ := b
  simp only at h1 h3
  subst h1; subst h3
  exact ⟨rfl, h4⟩

theorem encQuery_injective : Function.Injective encQuery := by
  intro a b h
  have h' : encQuery a ++ [] = encQuery b ++ [] := by simpa using h
  simp only [encQuery, List.append_assoc] at h'
  obtain ⟨h1, h2⟩ := encList_prefixFree encAtom_prefixFree _ _ _ _ h'
  obtain ⟨h3, -⟩ := encList_prefixFree encAtom_prefixFree _ _ _ _ h2
  obtain ⟨pos, neg⟩ := a
  obtain ⟨pos', neg'⟩ := b
  simp only at h1 h3
  subst h1; subst h3
  rfl

/-- The encoding of instances: `encQuery`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨encQuery, encQuery_injective⟩

/-! ## Size bounds -/

theorem encTerm_length_le (t : Term) : (encTerm t).length ≤ 2 * t.size := by
  cases t <;> simp [encTerm, encNat_length, Term.size, bitLength] <;> omega

theorem size_le_encTerm_length (t : Term) : t.size ≤ (encTerm t).length := by
  cases t <;> simp [encTerm, encNat_length, Term.size, bitLength] <;> omega

theorem one_le_term_size (t : Term) : 1 ≤ t.size := by
  cases t <;> simp [Term.size]

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_map_mul {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

theorem encAtom_length_le (a : Atom) : (encAtom a).length ≤ 3 * a.size := by
  have h1 : (a.args.map fun t => (encTerm t).length + 1).sum ≤
      (a.args.map fun t => 3 * t.size).sum :=
    sum_map_le_sum_map _ _ _ fun t _ => by
      have := encTerm_length_le t; have := one_le_term_size t; omega
  rw [sum_map_mul] at h1
  simp only [encAtom, List.length_append, encNat_length, encList_length, Atom.size, bitLength]
  omega

theorem size_le_encAtom_length (a : Atom) : a.size ≤ (encAtom a).length := by
  have h1 : (a.args.map Term.size).sum ≤ (a.args.map fun t => (encTerm t).length + 1).sum :=
    sum_map_le_sum_map _ _ _ fun t _ => by have := size_le_encTerm_length t; omega
  simp only [encAtom, List.length_append, encNat_length, encList_length, Atom.size, bitLength]
  omega

theorem one_le_atom_size (a : Atom) : 1 ≤ a.size := by
  unfold Atom.size; omega

theorem encQuery_length_le (q : Query) : (encQuery q).length ≤ 4 * Problem.size q := by
  have hp : (q.pos.map fun a => (encAtom a).length + 1).sum ≤
      (q.pos.map fun a => 4 * a.size).sum :=
    sum_map_le_sum_map _ _ _ fun a _ => by
      have := encAtom_length_le a; have := one_le_atom_size a; omega
  have hn : (q.neg.map fun a => (encAtom a).length + 1).sum ≤
      (q.neg.map fun a => 4 * a.size).sum :=
    sum_map_le_sum_map _ _ _ fun a _ => by
      have := encAtom_length_le a; have := one_le_atom_size a; omega
  rw [sum_map_mul] at hp hn
  simp only [encQuery, List.length_append, encList_length, Problem.size]
  omega

theorem size_le_encQuery_length (q : Query) : Problem.size q ≤ (encQuery q).length := by
  have hp : (q.pos.map Atom.size).sum ≤ (q.pos.map fun a => (encAtom a).length + 1).sum :=
    sum_map_le_sum_map _ _ _ fun a _ => by have := size_le_encAtom_length a; omega
  have hn : (q.neg.map Atom.size).sum ≤ (q.neg.map fun a => (encAtom a).length + 1).sum :=
    sum_map_le_sum_map _ _ _ fun a _ => by have := size_le_encAtom_length a; omega
  simp only [encQuery, List.length_append, encList_length, Problem.size]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨4, 1, fun i => by
    show (encQuery i).length ≤ 4 * (Problem.size i + 1) ^ 1
    have := encQuery_length_le i
    rw [pow_one]
    omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by
    show Problem.size i ≤ 1 * ((encQuery i).length + 1) ^ 1
    have := size_le_encQuery_length i
    rw [pow_one]
    omega⟩

/-! ## Decoding -/

open Coding

/-- Reads the code of a natural number (`encNat`) at the front of a word: returns the number and
the rest of the word, or `none` when the front of the word is not such a code. -/
def parseNat : List Bool → Option (ℕ × List Bool)
  | false :: r => some (0, r)
  | true :: b :: r =>
    match parseNat r with
    | some (n, r') => some (2 * n + b.toNat, r')
    | none => none
  | _ => none

/-- Reads the code of a list (`encList`) at the front of a word, each element being read by `p`:
returns the list and the rest of the word. Every element read, and the final `false`, spends one
unit of the budget. -/
def parseListB {α : Type} (p : List Bool → Option (α × List Bool)) :
    List Bool → Budget (List α × List Bool) :=
  Budget.fix fun rec w =>
    match w with
    | false :: r => pure ([], r)
    | true :: r => do
      let (a, r₁) ← Budget.ofOption (p r)
      let (l, r₂) ← rec r₁
      pure (a :: l, r₂)
    | [] => Budget.fail

/-- `parseListB`, started with the length of the word plus one as budget. -/
def parseList {α : Type} (p : List Bool → Option (α × List Bool)) (w : List Bool) :
    Option (List α × List Bool) :=
  (parseListB p w).run (w.length + 1)

/-- Reads the code of a term (`encTerm`) at the front of a word. -/
def parseTerm : List Bool → Option (Term × List Bool)
  | true :: r =>
    match parseNat r with
    | some (v, r') => some (.var v, r')
    | none => none
  | false :: r =>
    match parseNat r with
    | some (c, r') => some (.const c, r')
    | none => none
  | [] => none

/-- Reads the code of an atom (`encAtom`) at the front of a word. -/
def parseAtom (w : List Bool) : Option (Atom × List Bool) :=
  match parseNat w with
  | some (p, r) =>
    match parseList parseTerm r with
    | some (args, r') => some (⟨p, args⟩, r')
    | none => none
  | none => none

/-- The decoder: reads the list of positive atoms, then the list of negated atoms, and requires
that nothing is left of the word. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match parseList parseAtom w with
  | some (pos, r) =>
    match parseList parseAtom r with
    | some (neg, []) => some (⟨pos, neg⟩ : Query)
    | _ => none
  | none => none

theorem parseNat_encNat (n : ℕ) (r : List Bool) : parseNat (encNat n ++ r) = some (n, r) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [encNat_zero, parseNat]
    · rw [encNat_pos h]
      simp only [List.cons_append, parseNat, ih (n / 2) (by omega)]
      congr 2
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem parseTerm_encTerm (t : Term) (r : List Bool) :
    parseTerm (encTerm t ++ r) = some (t, r) := by
  cases t <;> simp [encTerm, parseTerm, parseNat_encNat]

theorem parseListB_raw {α : Type} {f : α → List Bool} {p : List Bool → Option (α × List Bool)}
    (hp : ∀ a s, p (f a ++ s) = some (a, s)) (l : List α) (r : List Bool) :
    ∀ k m, l.length + 1 ≤ k → l.length + 1 ≤ m →
      (Budget.fixAux (fun rec w =>
        match w with
        | false :: r => pure ([], r)
        | true :: r => do
          let (a, r₁) ← Budget.ofOption (p r)
          let (l, r₂) ← rec r₁
          pure (a :: l, r₂)
        | [] => Budget.fail) k (encList f l ++ r)).raw m = some ((l, r), m - (l.length + 1)) := by
  induction l with
  | nil =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp [encList]
  | cons a l ih =>
    intro k m hk hm
    simp only [List.length_cons] at hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [encList, List.cons_append, List.append_assoc, Budget.raw_fixAux_succ,
      Budget.raw_bind, hp, Budget.raw_ofOption_some]
    rw [ih k m (by omega) (by omega)]
    simp only [Budget.raw_pure, List.length_cons]
    congr 2
    omega

theorem length_encList_ge {α : Type} (f : α → List Bool) (l : List α) :
    l.length + 1 ≤ (encList f l).length := by
  induction l with
  | nil => simp [encList]
  | cons a l ih => simp [encList]; omega

theorem parseList_encList {α : Type} {f : α → List Bool} {p : List Bool → Option (α × List Bool)}
    (hp : ∀ a s, p (f a ++ s) = some (a, s)) (l : List α) (r : List Bool) :
    parseList p (encList f l ++ r) = some (l, r) := by
  have h := length_encList_ge f l
  have hlen : l.length + 1 ≤ (encList f l ++ r).length + 1 := by simp; omega
  unfold parseList parseListB Budget.run
  rw [Budget.raw_fix, parseListB_raw hp l r _ _ hlen hlen]
  rfl

theorem parseAtom_encAtom (a : Atom) (r : List Bool) :
    parseAtom (encAtom a ++ r) = some (a, r) := by
  simp only [parseAtom, encAtom, List.append_assoc, parseNat_encNat,
    parseList_encList parseTerm_encTerm]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  have h : enc i = encList encAtom i.pos ++ (encList encAtom i.neg ++ []) := by
    show encQuery i = _
    simp [encQuery]
  rw [h]
  simp only [dec, parseList_encList parseAtom_encAtom]
  rfl

end Spec

/-- Corollary 26: deciding membership in `CQ¬_HT` is EXPTIME-hard, i.e. every problem in `EXP`
reduces in polynomial time to the set of queries in `CQ¬_HT`, encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes i}
