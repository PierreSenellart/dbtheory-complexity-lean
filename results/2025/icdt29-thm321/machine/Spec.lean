import Problem
import Coding
import CslibFrontier.Computability.Complexity.Classes.Space

/-!
# Statement: combined complexity of DOLLA FC-Datalog is PSPACE-complete

Instances of `Problem` (alphabet size, Boolean FC-Datalog program, word) are encoded as bit
strings by a prefix-free code built from two primitives:

* a natural number `n` is written by its binary digits (least significant first), each digit
  `b` written as `[true, b]`, followed by the terminator `[false]`;
* a list `[a₁, …, aₖ]` is written as `true :: code a₁ ++ ⋯ ++ true :: code aₖ ++ [false]`.

Records are written as the concatenation of the codes of their fields, in declaration order;
the constructors of a two-constructor inductive are distinguished by a leading tag bit.

The decoder `Spec.dec` reads a bit string back into the instance it encodes. It is built from
readers that run on a budget (`Coding.Budget`), started with the length of the bit string, and
it accepts only when the whole bit string is read.
-/

namespace Spec

open Problem

/-! ## Prefix-free codes -/

/-- A code is prefix free: a code word followed by anything determines both the encoded value
and the remainder. -/
def PrefixFree {α : Type} (f : α → List Bool) : Prop :=
  ∀ a b r s, f a ++ r = f b ++ s → a = b ∧ r = s

/-- Code of a list: each element is preceded by the bit `true`, and the list ends with `false`. -/
def encList {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (f a ++ encList f l)

theorem encList_prefixFree {α : Type} {f : α → List Bool} (hf : PrefixFree f) :
    PrefixFree (encList f) := by
  intro a
  induction a with
  | nil =>
    intro b r s h
    cases b with
    | nil => simpa [encList] using h
    | cons b l => simp [encList] at h
  | cons x l ih =>
    intro b r s h
    cases b with
    | nil => simp [encList] at h
    | cons y m =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := hf _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih _ _ _ h1
      exact ⟨rfl, rfl⟩

theorem encList_length {α : Type} (f : α → List Bool) (l : List α) :
    (encList f l).length = (l.map fun a => (f a).length + 1).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a l ih => simp [encList, ih]; omega

/-- Binary digits of a natural number, least significant first (empty for `0`). -/
def bits (n : ℕ) : List Bool := (Nat.digits 2 n).map fun d => d == 1

theorem bits_injective : Function.Injective bits := by
  have key : ∀ n, Nat.digits 2 n = (bits n).map fun b => if b then 1 else 0 := by
    intro n
    rw [bits, List.map_map]
    conv_lhs => rw [← List.map_id (Nat.digits 2 n)]
    refine List.map_congr_left fun d hd => ?_
    have := Nat.digits_lt_base (by norm_num) hd
    interval_cases d <;> rfl
  intro n m h
  rw [← Nat.ofDigits_digits 2 n, ← Nat.ofDigits_digits 2 m, key n, key m, h]

/-- Code of a natural number: its binary digits as a list of bits. -/
def encNat (n : ℕ) : List Bool := encList (fun b => [b]) (bits n)

theorem encNat_prefixFree : PrefixFree encNat := by
  intro a b r s h
  have hb : PrefixFree (fun b : Bool => [b]) := by
    intro a b r s h; simpa using h
  obtain ⟨h1, h2⟩ := encList_prefixFree hb _ _ _ _ h
  exact ⟨bits_injective h1, h2⟩

theorem digits_length_le (n : ℕ) : (Nat.digits 2 n).length ≤ bitLen n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bitLen]
  · rw [Nat.length_digits 2 n (by norm_num) hn.ne']; rfl

theorem bitLen_le_digits_length (n : ℕ) : bitLen n ≤ (Nat.digits 2 n).length + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bitLen]
  · rw [Nat.length_digits 2 n (by norm_num) hn.ne']; unfold bitLen; omega

theorem encNat_length (n : ℕ) : (encNat n).length = 2 * (Nat.digits 2 n).length + 1 := by
  rw [encNat, encList_length, bits]
  simp only [List.length_singleton, List.map_map]
  have : ∀ l : List ℕ, (l.map ((fun _ => 1 + 1) ∘ fun d => d == 1)).sum = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp at ih ⊢; omega
  rw [this]

theorem encNat_length_le (n : ℕ) : (encNat n).length ≤ 2 * bitLen n + 1 := by
  have := digits_length_le n; rw [encNat_length]; omega

theorem bitLen_le_encNat_length (n : ℕ) : bitLen n ≤ (encNat n).length := by
  have := bitLen_le_digits_length n; rw [encNat_length]; omega

theorem one_le_bitLen (n : ℕ) : 1 ≤ bitLen n := by unfold bitLen; omega

/-! ## Codes of the syntax -/

/-- Code of a term: tag bit (`false` for a variable, `true` for a letter), then the number. -/
def encTerm : Term → List Bool
  | .var x => false :: encNat x
  | .lit a => true :: encNat a

/-- Code of an atom: tag bit (`false` for a pattern equation, `true` for a relation atom), then
the variable and the pattern, or the relation symbol and the list of arguments. -/
def encAtom : Atom → List Bool
  | .eq x rhs => false :: (encNat x ++ encList encTerm rhs)
  | .rel S args => true :: (encNat S ++ encList encNat args)

/-- Code of a rule: head symbol, head arguments, body. -/
def encRule (ρ : Rule) : List Bool :=
  encNat ρ.head ++ (encList encNat ρ.headArgs ++ encList encAtom ρ.body)

/-- Code of a program: universe variable, arities, `Ans` symbol, rules. -/
def encProgram (P : Program) : List Bool :=
  encNat P.univ ++ (encList encNat P.arities ++ (encNat P.ans ++ encList encRule P.rules))

/-- Code of an instance: alphabet size, program, word. -/
def encInstance (I : Instance) : List Bool :=
  encNat I.sigma ++ (encProgram I.program ++ encList encNat I.word)

theorem encTerm_prefixFree : PrefixFree encTerm := by
  intro a b r s h
  cases a <;> cases b <;> simp only [encTerm, List.cons_append, List.cons.injEq] at h <;>
    simp at h <;> obtain ⟨rfl, rfl⟩ := encNat_prefixFree _ _ _ _ h <;> exact ⟨rfl, rfl⟩

theorem encAtom_prefixFree : PrefixFree encAtom := by
  intro a b r s h
  cases a <;> cases b <;> simp only [encAtom, List.cons_append, List.cons.injEq,
    List.append_assoc] at h <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and] at h
  · obtain ⟨rfl, h1⟩ := encNat_prefixFree _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := encList_prefixFree encTerm_prefixFree _ _ _ _ h1
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, h1⟩ := encNat_prefixFree _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := encList_prefixFree encNat_prefixFree _ _ _ _ h1
    exact ⟨rfl, rfl⟩

theorem encRule_prefixFree : PrefixFree encRule := by
  rintro ⟨h₁, a₁, b₁⟩ ⟨h₂, a₂, b₂⟩ r s h
  simp only [encRule, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefixFree _ _ _ _ h
  obtain ⟨rfl, h2⟩ := encList_prefixFree encNat_prefixFree _ _ _ _ h1
  obtain ⟨rfl, rfl⟩ := encList_prefixFree encAtom_prefixFree _ _ _ _ h2
  exact ⟨rfl, rfl⟩

theorem encProgram_prefixFree : PrefixFree encProgram := by
  rintro ⟨u₁, a₁, s₁, r₁⟩ ⟨u₂, a₂, s₂, r₂⟩ r s h
  simp only [encProgram, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefixFree _ _ _ _ h
  obtain ⟨rfl, h2⟩ := encList_prefixFree encNat_prefixFree _ _ _ _ h1
  obtain ⟨rfl, h3⟩ := encNat_prefixFree _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := encList_prefixFree encRule_prefixFree _ _ _ _ h3
  exact ⟨rfl, rfl⟩

theorem encInstance_prefixFree : PrefixFree encInstance := by
  rintro ⟨s₁, p₁, w₁⟩ ⟨s₂, p₂, w₂⟩ r s h
  simp only [encInstance, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefixFree _ _ _ _ h
  obtain ⟨rfl, h2⟩ := encProgram_prefixFree _ _ _ _ h1
  obtain ⟨rfl, rfl⟩ := encList_prefixFree encNat_prefixFree _ _ _ _ h2
  exact ⟨rfl, rfl⟩

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨encInstance, fun a b h => (encInstance_prefixFree a b [] [] (by simpa using h)).1⟩

/-! ## Decoder

Each reader takes a bit string, reads the code of a value at its start, and returns the value
with the rest of the string. The readers run on a budget (`Coding.Budget`): every call of a
recursive reader spends one unit. -/

open Coding

/-- One step of the reader of a natural number: a pair `[true, b]` is a binary digit `b`,
followed by the more significant digits; the bit `false` ends the number. -/
def natStep (rec : List Bool → Budget (ℕ × List Bool)) : List Bool → Budget (ℕ × List Bool)
  | true :: b :: s => do
      let p ← rec s
      pure (2 * p.1 + (if b then 1 else 0), p.2)
  | false :: s => pure (0, s)
  | _ => Budget.fail

/-- Reader of a natural number (inverse of `encNat`). -/
def decNat : List Bool → Budget (ℕ × List Bool) := Budget.fix natStep

/-- One step of the reader of a list: the bit `true` is followed by an element, read by
`elem`, and the rest of the list; the bit `false` ends the list. -/
def listStep {α : Type} (elem : List Bool → Budget (α × List Bool))
    (rec : List Bool → Budget (List α × List Bool)) : List Bool → Budget (List α × List Bool)
  | true :: s => do
      let p ← elem s
      let q ← rec p.2
      pure (p.1 :: q.1, q.2)
  | false :: s => pure ([], s)
  | [] => Budget.fail

/-- Reader of a list (inverse of `encList`), given the reader `elem` of an element. -/
def decList {α : Type} (elem : List Bool → Budget (α × List Bool)) :
    List Bool → Budget (List α × List Bool) :=
  Budget.fix (listStep elem)

/-- Reader of a term (inverse of `encTerm`). -/
def decTerm : List Bool → Budget (Term × List Bool)
  | false :: s => do
      let p ← decNat s
      pure (.var p.1, p.2)
  | true :: s => do
      let p ← decNat s
      pure (.lit p.1, p.2)
  | [] => Budget.fail

/-- Reader of an atom (inverse of `encAtom`). -/
def decAtom : List Bool → Budget (Atom × List Bool)
  | false :: s => do
      let p ← decNat s
      let q ← decList decTerm p.2
      pure (.eq p.1 q.1, q.2)
  | true :: s => do
      let p ← decNat s
      let q ← decList decNat p.2
      pure (.rel p.1 q.1, q.2)
  | [] => Budget.fail

/-- Reader of a rule (inverse of `encRule`). -/
def decRule (s : List Bool) : Budget (Rule × List Bool) := do
  let p ← decNat s
  let q ← decList decNat p.2
  let t ← decList decAtom q.2
  pure (⟨p.1, q.1, t.1⟩, t.2)

/-- Reader of a program (inverse of `encProgram`). -/
def decProgram (s : List Bool) : Budget (Program × List Bool) := do
  let p ← decNat s
  let q ← decList decNat p.2
  let t ← decNat q.2
  let v ← decList decRule t.2
  pure (⟨p.1, q.1, t.1, v.1⟩, v.2)

/-- Reader of an instance (inverse of `encInstance`). -/
def decInstance (s : List Bool) : Budget (Instance × List Bool) := do
  let p ← decNat s
  let q ← decProgram p.2
  let t ← decList decNat q.2
  pure (⟨p.1, q.1, t.1⟩, t.2)

/-- The decoder: reads an instance with a budget of the length of the word, and accepts when
the whole word is read. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match (decInstance w).run w.length with
  | some (i, []) => some i
  | _ => none

/-! ### Correctness of the decoder -/

/-- `p` reads the code `e a` at the start of any word, returns `a` and the rest of the word,
and spends at most the length of the code from its budget. -/
def Reads {α : Type} (p : List Bool → Budget (α × List Bool)) (e : α → List Bool) : Prop :=
  ∀ a r n, (e a).length ≤ n →
    ∃ m, (p (e a ++ r)).raw n = some ((a, r), m) ∧ m ≤ n ∧ n ≤ m + (e a).length

theorem Reads.bind {α β : Type} {p : List Bool → Budget (α × List Bool)} {e : α → List Bool}
    (hp : Reads p e) (a : α) (r : List Bool) (n : ℕ) (h : (e a).length ≤ n)
    (k : α × List Bool → Budget β) :
    ∃ m, (p (e a ++ r) >>= k).raw n = (k (a, r)).raw m ∧ m ≤ n ∧ n ≤ m + (e a).length := by
  obtain ⟨m, h1, h2, h3⟩ := hp a r n h
  exact ⟨m, by rw [Budget.raw_bind, h1], h2, h3⟩

theorem natStep_val (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    (l.map fun d => d == 1).foldr (fun b n => 2 * n + (if b then 1 else 0)) 0 =
      Nat.ofDigits 2 l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, List.foldr_cons, ih fun x hx => hl x (by simp [hx]), Nat.ofDigits_cons]
    have := hl d (by simp)
    interval_cases d
    · simp
    · simp; omega

theorem decNat_aux (l : List Bool) (r : List Bool) (k n : ℕ)
    (h : (encList (fun b => [b]) l).length ≤ n) (hk : n ≤ k) :
    ∃ m, (Budget.fixAux natStep k (encList (fun b => [b]) l ++ r)).raw n =
        some ((l.foldr (fun b n => 2 * n + (if b then 1 else 0)) 0, r), m) ∧
      m ≤ n ∧ n ≤ m + (encList (fun b => [b]) l).length := by
  induction l generalizing k n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
      have : 1 ≤ n := by simpa [encList] using h
      omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨n, rfl, by omega, by simp [encList]⟩
  | cons b l ih =>
    have hlen : (encList (fun b => [b]) (b :: l)).length =
        (encList (fun b => [b]) l).length + 2 := by simp [encList]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, h1, h2, h3⟩ := ih k n (by omega) (by omega)
    refine ⟨m, ?_, by omega, by omega⟩
    simp only [encList, List.cons_append, List.nil_append, Budget.raw_fixAux_succ]
    simp only [natStep, Budget.raw_bind, h1, Budget.raw_pure, List.foldr_cons]

theorem decNat_reads : Reads decNat encNat := by
  intro a r n h
  obtain ⟨m, h1, h2, h3⟩ := decNat_aux (bits a) r n n h le_rfl
  refine ⟨m, ?_, h2, h3⟩
  have hv : (bits a).foldr (fun b n => 2 * n + (if b then 1 else 0)) 0 = a := by
    rw [bits, natStep_val _ fun d hd => Nat.digits_lt_base (by norm_num) hd,
      Nat.ofDigits_digits]
  rw [hv] at h1
  exact h1

theorem decList_aux {α : Type} {elem : List Bool → Budget (α × List Bool)}
    {e : α → List Bool} (he : Reads elem e) (l : List α) (r : List Bool) (k n : ℕ)
    (h : (encList e l).length ≤ n) (hk : n ≤ k) :
    ∃ m, (Budget.fixAux (listStep elem) k (encList e l ++ r)).raw n = some ((l, r), m) ∧
      m ≤ n ∧ n ≤ m + (encList e l).length := by
  induction l generalizing r k n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
      have : 1 ≤ n := by simpa [encList] using h
      omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨n, rfl, by omega, by simp [encList]⟩
  | cons a l ih =>
    have hlen : (encList e (a :: l)).length = (e a).length + (encList e l).length + 1 := by
      simp [encList]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m₁, h1, h2, h3⟩ := he a (encList e l ++ r) n (by omega)
    obtain ⟨m₂, h4, h5, h6⟩ := ih r k m₁ (by omega) (by omega)
    refine ⟨m₂, ?_, by omega, by omega⟩
    simp only [encList, List.cons_append, List.append_assoc, Budget.raw_fixAux_succ]
    simp only [listStep, Budget.raw_bind, h1, h4, Budget.raw_pure]

theorem decList_reads {α : Type} {elem : List Bool → Budget (α × List Bool)}
    {e : α → List Bool} (he : Reads elem e) : Reads (decList elem) (encList e) := by
  intro l r n h
  exact decList_aux he l r n n h le_rfl

theorem decTerm_reads : Reads decTerm encTerm := by
  intro t r n h
  cases t with
  | var x =>
    obtain ⟨m, h1, h2, h3⟩ := decNat_reads x r n (by simp [encTerm] at h; omega)
    refine ⟨m, ?_, h2, by simp [encTerm]; omega⟩
    simp only [encTerm, List.cons_append, decTerm, Budget.raw_bind, h1, Budget.raw_pure]
  | lit x =>
    obtain ⟨m, h1, h2, h3⟩ := decNat_reads x r n (by simp [encTerm] at h; omega)
    refine ⟨m, ?_, h2, by simp [encTerm]; omega⟩
    simp only [encTerm, List.cons_append, decTerm, Budget.raw_bind, h1, Budget.raw_pure]

theorem decAtom_reads : Reads decAtom encAtom := by
  intro t r n h
  cases t with
  | eq x rhs =>
    simp only [encAtom, List.length_cons, List.length_append] at h
    obtain ⟨m₁, h1, h2, h3⟩ := decNat_reads x (encList encTerm rhs ++ r) n (by omega)
    obtain ⟨m₂, h4, h5, h6⟩ := decList_reads decTerm_reads rhs r m₁ (by omega)
    refine ⟨m₂, ?_, by omega, by simp [encAtom]; omega⟩
    simp only [encAtom, List.cons_append, List.append_assoc, decAtom, Budget.raw_bind, h1, h4,
      Budget.raw_pure]
  | rel S args =>
    simp only [encAtom, List.length_cons, List.length_append] at h
    obtain ⟨m₁, h1, h2, h3⟩ := decNat_reads S (encList encNat args ++ r) n (by omega)
    obtain ⟨m₂, h4, h5, h6⟩ := decList_reads decNat_reads args r m₁ (by omega)
    refine ⟨m₂, ?_, by omega, by simp [encAtom]; omega⟩
    simp only [encAtom, List.cons_append, List.append_assoc, decAtom, Budget.raw_bind, h1, h4,
      Budget.raw_pure]

theorem decRule_reads : Reads decRule encRule := by
  rintro ⟨hd, args, body⟩ r n h
  simp only [encRule, List.length_append] at h
  obtain ⟨m₁, h1, h2, h3⟩ :=
    decNat_reads hd (encList encNat args ++ encList encAtom body ++ r) n (by omega)
  obtain ⟨m₂, h4, h5, h6⟩ := decList_reads decNat_reads args (encList encAtom body ++ r) m₁
    (by omega)
  obtain ⟨m₃, h7, h8, h9⟩ := decList_reads decAtom_reads body r m₂ (by omega)
  refine ⟨m₃, ?_, by omega, by simp only [encRule, List.length_append]; omega⟩
  simp only [encRule, List.append_assoc] at h1 h4 ⊢
  simp only [decRule, Budget.raw_bind, h1, h4, h7, Budget.raw_pure]

theorem decProgram_reads : Reads decProgram encProgram := by
  rintro ⟨u, ar, ans, rules⟩ r n h
  simp only [encProgram, List.length_append] at h
  obtain ⟨m₁, h1, h2, h3⟩ := decNat_reads u
    (encList encNat ar ++ (encNat ans ++ encList encRule rules) ++ r) n (by omega)
  obtain ⟨m₂, h4, h5, h6⟩ := decList_reads decNat_reads ar
    (encNat ans ++ encList encRule rules ++ r) m₁ (by omega)
  obtain ⟨m₃, h7, h8, h9⟩ := decNat_reads ans (encList encRule rules ++ r) m₂ (by omega)
  obtain ⟨m₄, h10, h11, h12⟩ := decList_reads decRule_reads rules r m₃ (by omega)
  refine ⟨m₄, ?_, by omega, by simp only [encProgram, List.length_append]; omega⟩
  simp only [encProgram, List.append_assoc] at h1 h4 h7 ⊢
  simp only [decProgram, Budget.raw_bind, h1, h4, h7, h10, Budget.raw_pure]

theorem decInstance_reads : Reads decInstance encInstance := by
  rintro ⟨sg, P, w⟩ r n h
  simp only [encInstance, List.length_append] at h
  obtain ⟨m₁, h1, h2, h3⟩ := decNat_reads sg (encProgram P ++ encList encNat w ++ r) n
    (by omega)
  obtain ⟨m₂, h4, h5, h6⟩ := decProgram_reads P (encList encNat w ++ r) m₁ (by omega)
  obtain ⟨m₃, h7, h8, h9⟩ := decList_reads decNat_reads w r m₂ (by omega)
  refine ⟨m₃, ?_, by omega, by simp only [encInstance, List.length_append]; omega⟩
  simp only [encInstance, List.append_assoc] at h1 h4 ⊢
  simp only [decInstance, Budget.raw_bind, h1, h4, h7, Budget.raw_pure]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  obtain ⟨m, h1, -, -⟩ := decInstance_reads i [] (encInstance i).length le_rfl
  rw [List.append_nil] at h1
  have : (decInstance (enc i)).run (enc i).length = some (i, []) :=
    Budget.run_eq_some.mpr ⟨m, h1⟩
  simp only [dec, this]

/-! ## Length bounds -/

theorem encList_length_le {α : Type} (f : α → List Bool) (g : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, (f a).length + 1 ≤ 4 * g a) :
    (encList f l).length ≤ 4 * (l.map g).sum + 1 := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    omega

theorem le_encList_length {α : Type} (f : α → List Bool) (g : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, g a ≤ (f a).length + 1) :
    (l.map g).sum + 1 ≤ (encList f l).length := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    omega

theorem encNat_length_le' (n : ℕ) : (encNat n).length + 1 ≤ 4 * (1 + bitLen n) := by
  have := encNat_length_le n; omega

theorem le_encNat_length' (n : ℕ) : 1 + bitLen n ≤ (encNat n).length + 1 := by
  have := bitLen_le_encNat_length n; omega

theorem encTerm_length_le (t : Term) : (encTerm t).length + 1 ≤ 4 * t.size := by
  cases t <;> simp only [encTerm, Term.size, List.length_cons] <;>
    rename_i n <;> have := encNat_length_le n <;> omega

theorem le_encTerm_length (t : Term) : t.size ≤ (encTerm t).length := by
  cases t <;> simp only [encTerm, Term.size, List.length_cons] <;>
    rename_i n <;> have := bitLen_le_encNat_length n <;> omega

theorem encAtom_length_le (a : Atom) : (encAtom a).length + 1 ≤ 4 * a.size := by
  cases a with
  | eq x rhs =>
    have h1 := encNat_length_le x
    have h2 := encList_length_le encTerm Term.size rhs fun t _ => encTerm_length_le t
    simp only [encAtom, Atom.size, List.length_cons, List.length_append]
    omega
  | rel S args =>
    have h1 := encNat_length_le S
    have h2 := encList_length_le encNat (fun y => 1 + bitLen y) args
      fun y _ => encNat_length_le' y
    simp only [encAtom, Atom.size, List.length_cons, List.length_append]
    omega

theorem le_encAtom_length (a : Atom) : a.size ≤ (encAtom a).length := by
  cases a with
  | eq x rhs =>
    have h1 := bitLen_le_encNat_length x
    have h2 := le_encList_length encTerm Term.size rhs fun t _ => by
      have := le_encTerm_length t; omega
    simp only [encAtom, Atom.size, List.length_cons, List.length_append]
    omega
  | rel S args =>
    have h1 := bitLen_le_encNat_length S
    have h2 := le_encList_length encNat (fun y => 1 + bitLen y) args
      fun y _ => le_encNat_length' y
    simp only [encAtom, Atom.size, List.length_cons, List.length_append]
    omega

theorem encRule_length_le (ρ : Rule) : (encRule ρ).length + 1 ≤ 4 * ρ.size := by
  have h1 := encNat_length_le ρ.head
  have h2 := encList_length_le encNat (fun y => 1 + bitLen y) ρ.headArgs
    fun y _ => encNat_length_le' y
  have h3 := encList_length_le encAtom Atom.size ρ.body fun a _ => encAtom_length_le a
  simp only [encRule, Rule.size, List.length_append]
  omega

theorem le_encRule_length (ρ : Rule) : ρ.size ≤ (encRule ρ).length := by
  have h1 := bitLen_le_encNat_length ρ.head
  have h2 := le_encList_length encNat (fun y => 1 + bitLen y) ρ.headArgs
    fun y _ => le_encNat_length' y
  have h3 := le_encList_length encAtom Atom.size ρ.body fun a _ => by
    have := le_encAtom_length a; omega
  simp only [encRule, Rule.size, List.length_append]
  omega

theorem encProgram_length_le (P : Program) : (encProgram P).length + 1 ≤ 4 * P.size := by
  have h1 := encNat_length_le P.univ
  have h1' := one_le_bitLen P.univ
  have h2 := encList_length_le encNat (fun y => 1 + bitLen y) P.arities
    fun y _ => encNat_length_le' y
  have h3 := encNat_length_le P.ans
  have h3' := one_le_bitLen P.ans
  have h4 := encList_length_le encRule Rule.size P.rules fun a _ => encRule_length_le a
  simp only [encProgram, Program.size, List.length_append]
  omega

theorem le_encProgram_length (P : Program) : P.size ≤ (encProgram P).length := by
  have h1 := bitLen_le_encNat_length P.univ
  have h2 := le_encList_length encNat (fun y => 1 + bitLen y) P.arities
    fun y _ => le_encNat_length' y
  have h3 := bitLen_le_encNat_length P.ans
  have h4 := le_encList_length encRule Rule.size P.rules fun a _ => by
    have := le_encRule_length a; omega
  simp only [encProgram, Program.size, List.length_append]
  omega

theorem encInstance_length_le (I : Instance) : (encInstance I).length ≤ 4 * size I := by
  have h1 := encNat_length_le I.sigma
  have h1' := one_le_bitLen I.sigma
  have h2 := encProgram_length_le I.program
  have h3 := encList_length_le encNat (fun y => 1 + bitLen y) I.word
    fun y _ => encNat_length_le' y
  simp only [encInstance, size, List.length_append]
  omega

theorem le_encInstance_length (I : Instance) : size I ≤ (encInstance I).length := by
  have h1 := bitLen_le_encNat_length I.sigma
  have h2 := le_encProgram_length I.program
  have h3 := le_encList_length encNat (fun y => 1 + bitLen y) I.word
    fun y _ => le_encNat_length' y
  simp only [encInstance, size, List.length_append]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨4, 1, fun i => (encInstance_length_le i).trans (by simp)⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => (le_encInstance_length i).trans (by
    show (encInstance i).length ≤ 1 * ((encInstance i).length + 1) ^ 1
    rw [pow_one, one_mul]; omega)⟩

end Spec

/-- **Theorem 3.21** (combined complexity of DOLLA FC-Datalog): the model checking problem
"given a Boolean DOLLA FC-Datalog program `P` and a word `w`, is `w ∈ L(P)`?", with both `P` and
`w` part of the input, is PSPACE-complete under polynomial-time reductions, for the encoding
`Spec.enc` of instances. -/
def MainStatement : Prop := Cslib.Complexity.PSPACEComplete Spec.enc {i | Problem.IsYes i}
