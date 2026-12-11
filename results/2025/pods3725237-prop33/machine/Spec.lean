import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE

/-!
# Statement of Proposition 3.3 (non-redundancy of (U)CRPQs is ExpSpace-complete)

An instance (a UCRPQ, i.e. a list of CRPQs whose atoms carry NFAs) is encoded as a bit
string by a self-delimiting serialisation:

* a natural number `n` is the list of its binary digits (`Nat.bits n`, least significant
  first, no leading zero; `0` has no digit), written as a list of bits (see below);
* a list `[x₁, …, xₖ]` is written `1 code(x₁) 1 code(x₂) … 1 code(xₖ) 0`: each element
  is preceded by the flag bit `1`, and the list is closed by the flag bit `0`;
* a structure (pair, triple, NFA, atom, CRPQ) is the concatenation of the codes of its
  fields, in the order of declaration.

The encoding length is linear in `Problem.size` in both directions.

The decoder `Spec.dec` reads such a word back by one parser per type of the instance.
Its only recursion, the parser of a list (`Spec.parseList`), is written with
`Coding.Budget.fix`. The decoder runs it with a budget of one recursive call per bit of
the input word, and returns an instance only when the whole word is read.
`Spec.dec_enc` shows that it inverts `Spec.enc`.
-/

namespace Spec

open Problem

/-! ## Prefix-free codes -/

/-- A code is prefix-free (and injective): a codeword followed by anything determines the
codeword's source and the rest. -/
def PrefixFree {α : Type} (f : α → List Bool) : Prop :=
  ∀ x y : α, ∀ r s : List Bool, f x ++ r = f y ++ s → x = y ∧ r = s

/-- Code of a list: every element is preceded by the flag `true`, and the list is ended by
the flag `false`. -/
def listCode {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (f x ++ listCode f xs)

/-- Code of a natural number: the list of its binary digits (least significant first),
each digit coded by itself. -/
def natCode (n : ℕ) : List Bool :=
  listCode (fun b => [b]) n.bits

/-- Code of a transition `(p, a, q)` of an NFA. -/
def transCode (t : ℕ × ℕ × ℕ) : List Bool :=
  natCode t.1 ++ (natCode t.2.1 ++ natCode t.2.2)

/-- Code of an NFA: initial states, final states, transitions. -/
def nfaCode (A : NFA) : List Bool :=
  listCode natCode A.initial ++ (listCode natCode A.final ++ listCode transCode A.trans)

/-- Code of an atom: source variable, NFA, target variable. -/
def atomCode (a : Atom) : List Bool :=
  natCode a.src ++ (nfaCode a.lang ++ natCode a.tgt)

/-- Code of a CRPQ: output variables, then atoms. -/
def crpqCode (γ : CRPQ) : List Bool :=
  listCode natCode γ.outputs ++ listCode atomCode γ.atoms

/-- Code of an instance: the list of its disjuncts. -/
def instCode (Γ : Instance) : List Bool :=
  listCode crpqCode Γ

/-! ## Prefix-freeness -/

theorem prefixFree_single : PrefixFree (fun b : Bool => [b]) := by
  intro x y r s h
  simpa using h

theorem prefixFree_listCode {α : Type} {f : α → List Bool} (hf : PrefixFree f) :
    PrefixFree (listCode f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r s h
    cases ys with
    | nil => simpa [listCode] using h
    | cons y ys => simp [listCode] at h
  | cons x xs ih =>
    intro ys r s h
    cases ys with
    | nil => simp [listCode] at h
    | cons y ys =>
      simp only [listCode, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨e1, h1⟩ := hf _ _ _ _ h
      obtain ⟨e2, e3⟩ := ih _ _ _ h1
      subst e1 e2 e3
      exact ⟨rfl, rfl⟩

theorem bits_injective : Function.Injective Nat.bits := by
  intro n m h
  have h' : Nat.digits 2 n = Nat.digits 2 m := by
    rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h]
  rw [← Nat.ofDigits_digits 2 n, ← Nat.ofDigits_digits 2 m, h']

theorem prefixFree_natCode : PrefixFree natCode := by
  intro x y r s h
  obtain ⟨hxy, hrs⟩ := prefixFree_listCode prefixFree_single _ _ _ _ h
  exact ⟨bits_injective hxy, hrs⟩

theorem prefixFree_transCode : PrefixFree transCode := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ r s h
  simp only [transCode, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := prefixFree_natCode _ _ _ _ h
  obtain ⟨e2, h2⟩ := prefixFree_natCode _ _ _ _ h1
  obtain ⟨e3, e4⟩ := prefixFree_natCode _ _ _ _ h2
  subst e1 e2 e3 e4
  exact ⟨rfl, rfl⟩

theorem prefixFree_nfaCode : PrefixFree nfaCode := by
  rintro ⟨i, f, t⟩ ⟨i', f', t'⟩ r s h
  simp only [nfaCode, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := prefixFree_listCode prefixFree_natCode _ _ _ _ h
  obtain ⟨e2, h2⟩ := prefixFree_listCode prefixFree_natCode _ _ _ _ h1
  obtain ⟨e3, e4⟩ := prefixFree_listCode prefixFree_transCode _ _ _ _ h2
  subst e1 e2 e3 e4
  exact ⟨rfl, rfl⟩

theorem prefixFree_atomCode : PrefixFree atomCode := by
  rintro ⟨x, A, y⟩ ⟨x', A', y'⟩ r s h
  simp only [atomCode, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := prefixFree_natCode _ _ _ _ h
  obtain ⟨e2, h2⟩ := prefixFree_nfaCode _ _ _ _ h1
  obtain ⟨e3, e4⟩ := prefixFree_natCode _ _ _ _ h2
  subst e1 e2 e3 e4
  exact ⟨rfl, rfl⟩

theorem prefixFree_crpqCode : PrefixFree crpqCode := by
  rintro ⟨o, a⟩ ⟨o', a'⟩ r s h
  simp only [crpqCode, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := prefixFree_listCode prefixFree_natCode _ _ _ _ h
  obtain ⟨e2, e3⟩ := prefixFree_listCode prefixFree_atomCode _ _ _ _ h1
  subst e1 e2 e3
  exact ⟨rfl, rfl⟩

theorem instCode_injective : Function.Injective instCode := by
  intro x y h
  exact (prefixFree_listCode prefixFree_crpqCode x y [] [] (by simpa [instCode] using h)).1

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨instCode, instCode_injective⟩

/-! ## Decoder -/

open Coding

/-- A parser: reads a value at the start of a word, and returns it with the rest of the
word, or fails. -/
abbrev Parser (α : Type) : Type := List Bool → Budget (α × List Bool)

/-- One bit. -/
def parseBit : Parser Bool := fun w =>
  match w with
  | b :: r => pure (b, r)
  | [] => Budget.fail

/-- The parser of `listCode f`, given a parser `p` of `f`: flag `true` and an element, as
long as the flag is `true`; flag `false` ends the list. -/
def parseList {α : Type} (p : Parser α) : Parser (List α) :=
  Budget.fix fun rec w =>
    match w with
    | false :: r => pure ([], r)
    | true :: r => do
      let (x, r1) ← p r
      let (xs, r2) ← rec r1
      pure (x :: xs, r2)
    | [] => Budget.fail

/-- The number with the given binary digits, least significant first. -/
def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsList bs)

/-- The parser of `natCode`. -/
def parseNat : Parser ℕ := fun w => do
  let (bs, r) ← parseList parseBit w
  pure (ofBitsList bs, r)

/-- The parser of `transCode`. -/
def parseTrans : Parser (ℕ × ℕ × ℕ) := fun w => do
  let (p, r1) ← parseNat w
  let (a, r2) ← parseNat r1
  let (q, r3) ← parseNat r2
  pure ((p, a, q), r3)

/-- The parser of `nfaCode`. -/
def parseNFA : Parser NFA := fun w => do
  let (i, r1) ← parseList parseNat w
  let (f, r2) ← parseList parseNat r1
  let (t, r3) ← parseList parseTrans r2
  pure (⟨i, f, t⟩, r3)

/-- The parser of `atomCode`. -/
def parseAtom : Parser Atom := fun w => do
  let (x, r1) ← parseNat w
  let (A, r2) ← parseNFA r1
  let (y, r3) ← parseNat r2
  pure (⟨x, A, y⟩, r3)

/-- The parser of `crpqCode`. -/
def parseCRPQ : Parser CRPQ := fun w => do
  let (o, r1) ← parseList parseNat w
  let (a, r2) ← parseList parseAtom r1
  pure (⟨o, a⟩, r2)

/-- The decoder: parses an instance from the whole word, with a budget of one recursive
call per bit of the word, and fails if bits are left over. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match (parseList parseCRPQ w).run w.length with
  | some (Γ, []) => some Γ
  | _ => none

/-! ## The decoder inverts the encoder -/

/-- `p` reads back the codeword `c x` at the start of any word `c x ++ r`, given a budget
of at least the length of the codeword, and spends at most that length. -/
def Parses {α : Type} (p : Parser α) (c : α → List Bool) : Prop :=
  ∀ x r n, (c x).length ≤ n →
    ∃ m, (p (c x ++ r)).raw n = some ((x, r), m) ∧ n ≤ m + (c x).length ∧ m ≤ n

theorem parses_bit : Parses parseBit (fun b => [b]) := by
  intro b r n _
  exact ⟨n, rfl, by simp, le_rfl⟩

theorem parses_fix {α : Type} {p : Parser α} {f : α → List Bool} (hp : Parses p f)
    (F : Parser (List α) → Parser (List α))
    (hnil : ∀ rec r, F rec (false :: r) = pure ([], r))
    (hcons : ∀ rec r, F rec (true :: r) = (do
      let (x, r1) ← p r
      let (xs, r2) ← rec r1
      pure (x :: xs, r2))) :
    Parses (Budget.fix F) (listCode f) := by
  suffices h : ∀ xs r k n, (listCode f xs).length ≤ n → n ≤ k →
      ∃ m, (Budget.fixAux F k (listCode f xs ++ r)).raw n = some ((xs, r), m) ∧
        n ≤ m + (listCode f xs).length ∧ m ≤ n by
    intro xs r n hn
    rw [Budget.raw_fix]
    exact h xs r n n hn le_rfl
  intro xs
  induction xs with
  | nil =>
    intro r k n hn hk
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [listCode] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨n, ?_, by simp [listCode], by omega⟩
    simp only [listCode, List.cons_append, List.nil_append, Budget.raw_fixAux_succ, hnil]
    rfl
  | cons x xs ih =>
    intro r k n hn hk
    simp only [listCode, List.length_cons, List.length_append] at hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m1, h1, h1a, h1b⟩ := hp x (listCode f xs ++ r) n (by omega)
    obtain ⟨m2, h2, h2a, h2b⟩ := ih r k m1 (by omega) (by omega)
    refine ⟨m2, ?_, ?_, by omega⟩
    · simp only [listCode, List.cons_append, List.append_assoc, Budget.raw_fixAux_succ, hcons,
        Budget.raw_bind, h1, h2]
      rfl
    · simp only [listCode, List.length_cons, List.length_append]
      omega

theorem parses_list {α : Type} {p : Parser α} {f : α → List Bool} (hp : Parses p f) :
    Parses (parseList p) (listCode f) :=
  parses_fix hp _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem ofBitsList_bits (n : ℕ) : ofBitsList n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [Nat.bit0_bits m (by omega), ofBitsList, ih m (by omega)]
        rfl
    · rw [Nat.bit1_bits, ofBitsList, ih m (by omega)]
      rfl

theorem parses_nat : Parses parseNat natCode := by
  intro x r n hn
  obtain ⟨m, h, ha, hb⟩ := parses_list parses_bit x.bits r n hn
  refine ⟨m, ?_, ha, hb⟩
  simp only [parseNat, natCode, Budget.raw_bind, h, ofBitsList_bits]
  rfl

theorem parses_trans : Parses parseTrans transCode := by
  rintro ⟨a, b, c⟩ r n hn
  simp only [transCode, List.length_append] at hn ⊢
  obtain ⟨m1, h1, h1a, h1b⟩ := parses_nat a (natCode b ++ (natCode c ++ r)) n (by omega)
  obtain ⟨m2, h2, h2a, h2b⟩ := parses_nat b (natCode c ++ r) m1 (by omega)
  obtain ⟨m3, h3, h3a, h3b⟩ := parses_nat c r m2 (by omega)
  refine ⟨m3, ?_, by omega, by omega⟩
  simp only [parseTrans, List.append_assoc, Budget.raw_bind, h1, h2, h3]
  rfl

theorem parses_nfa : Parses parseNFA nfaCode := by
  rintro ⟨i, f, t⟩ r n hn
  simp only [nfaCode, List.length_append] at hn ⊢
  obtain ⟨m1, h1, h1a, h1b⟩ := parses_list parses_nat i
    (listCode natCode f ++ (listCode transCode t ++ r)) n (by omega)
  obtain ⟨m2, h2, h2a, h2b⟩ := parses_list parses_nat f (listCode transCode t ++ r) m1
    (by omega)
  obtain ⟨m3, h3, h3a, h3b⟩ := parses_list parses_trans t r m2 (by omega)
  refine ⟨m3, ?_, by omega, by omega⟩
  simp only [parseNFA, List.append_assoc, Budget.raw_bind, h1, h2, h3]
  rfl

theorem parses_atom : Parses parseAtom atomCode := by
  rintro ⟨x, A, y⟩ r n hn
  simp only [atomCode, List.length_append] at hn ⊢
  obtain ⟨m1, h1, h1a, h1b⟩ := parses_nat x (nfaCode A ++ (natCode y ++ r)) n (by omega)
  obtain ⟨m2, h2, h2a, h2b⟩ := parses_nfa A (natCode y ++ r) m1 (by omega)
  obtain ⟨m3, h3, h3a, h3b⟩ := parses_nat y r m2 (by omega)
  refine ⟨m3, ?_, by omega, by omega⟩
  simp only [parseAtom, List.append_assoc, Budget.raw_bind, h1, h2, h3]
  rfl

theorem parses_crpq : Parses parseCRPQ crpqCode := by
  rintro ⟨o, a⟩ r n hn
  simp only [crpqCode, List.length_append] at hn ⊢
  obtain ⟨m1, h1, h1a, h1b⟩ := parses_list parses_nat o (listCode atomCode a ++ r) n (by omega)
  obtain ⟨m2, h2, h2a, h2b⟩ := parses_list parses_atom a r m1 (by omega)
  refine ⟨m2, ?_, by omega, by omega⟩
  simp only [parseCRPQ, List.append_assoc, Budget.raw_bind, h1, h2]
  rfl

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro Γ
  obtain ⟨m, h, -, -⟩ :=
    parses_list parses_crpq Γ [] (instCode Γ).length (by simp [instCode])
  rw [List.append_nil] at h
  have hrun : (parseList parseCRPQ (instCode Γ)).run (instCode Γ).length = some (Γ, []) :=
    Budget.run_eq_some.mpr ⟨m, h⟩
  show (match (parseList parseCRPQ (instCode Γ)).run (instCode Γ).length with
    | some (Γ, []) => some Γ
    | _ => none) = some Γ
  rw [hrun]

/-! ## Length bounds -/

theorem length_listCode {α : Type} (f : α → List Bool) (l : List α) :
    (listCode f l).length = 1 + (l.map fun x => (f x).length + 1).sum := by
  induction l with
  | nil => simp [listCode]
  | cons x xs ih => simp [listCode, ih]; omega

/-- Upper bound for a list code, from an upper bound on its elements. -/
theorem length_listCode_le {α : Type} (f : α → List Bool) (g : α → ℕ) (l : List α)
    (h : ∀ x ∈ l, (f x).length + 1 ≤ 4 * g x) :
    (listCode f l).length ≤ 1 + 4 * (l.map g).sum := by
  induction l with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [listCode, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons]
    omega

/-- Lower bound for a list code, from a lower bound on its elements. -/
theorem le_length_listCode {α : Type} (f : α → List Bool) (g : α → ℕ) (l : List α)
    (h : ∀ x ∈ l, g x + 1 ≤ 2 * (f x).length) :
    (l.map g).sum + 2 ≤ 2 * (listCode f l).length := by
  induction l with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [listCode, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons]
    omega

theorem length_natCode (n : ℕ) : (natCode n).length = 2 * n.size + 1 := by
  rw [natCode, length_listCode, ← Nat.size_eq_bits_len]
  generalize n.bits = l
  induction l with
  | nil => simp
  | cons b l ih => simp; omega

theorem natCode_upper (n : ℕ) : (natCode n).length + 1 ≤ 4 * bits n := by
  rw [length_natCode, bits]; omega

theorem natCode_lower (n : ℕ) : bits n + 1 ≤ 2 * (natCode n).length := by
  rw [length_natCode, bits]; omega

theorem transCode_upper (t : ℕ × ℕ × ℕ) :
    (transCode t).length + 1 ≤ 4 * (bits t.1 + bits t.2.1 + bits t.2.2) := by
  have := natCode_upper t.1
  have := natCode_upper t.2.1
  have := natCode_upper t.2.2
  simp only [transCode, List.length_append]
  omega

theorem transCode_lower (t : ℕ × ℕ × ℕ) :
    bits t.1 + bits t.2.1 + bits t.2.2 + 1 ≤ 2 * (transCode t).length := by
  have := natCode_lower t.1
  have := natCode_lower t.2.1
  have := natCode_lower t.2.2
  simp only [transCode, List.length_append]
  omega

theorem nfaCode_upper (A : NFA) : (nfaCode A).length + 1 ≤ 4 * A.size := by
  have h1 := length_listCode_le natCode bits A.initial (fun n _ => natCode_upper n)
  have h2 := length_listCode_le natCode bits A.final (fun n _ => natCode_upper n)
  have h3 := length_listCode_le transCode _ A.trans (fun t _ => transCode_upper t)
  simp only [nfaCode, NFA.size, List.length_append]
  omega

theorem nfaCode_lower (A : NFA) : A.size + 1 ≤ 2 * (nfaCode A).length := by
  have h1 := le_length_listCode natCode bits A.initial (fun n _ => natCode_lower n)
  have h2 := le_length_listCode natCode bits A.final (fun n _ => natCode_lower n)
  have h3 := le_length_listCode transCode _ A.trans (fun t _ => transCode_lower t)
  simp only [nfaCode, NFA.size, List.length_append]
  omega

theorem atomCode_upper (a : Atom) : (atomCode a).length + 1 ≤ 4 * a.size := by
  have := natCode_upper a.src
  have := natCode_upper a.tgt
  have := nfaCode_upper a.lang
  simp only [atomCode, Atom.size, List.length_append]
  omega

theorem atomCode_lower (a : Atom) : a.size + 1 ≤ 2 * (atomCode a).length := by
  have := natCode_lower a.src
  have := natCode_lower a.tgt
  have := nfaCode_lower a.lang
  simp only [atomCode, Atom.size, List.length_append]
  omega

theorem crpqCode_upper (γ : CRPQ) : (crpqCode γ).length + 1 ≤ 4 * γ.size := by
  have h1 := length_listCode_le natCode bits γ.outputs (fun n _ => natCode_upper n)
  have h2 := length_listCode_le atomCode Atom.size γ.atoms (fun a _ => atomCode_upper a)
  simp only [crpqCode, CRPQ.size, List.length_append]
  omega

theorem crpqCode_lower (γ : CRPQ) : γ.size + 1 ≤ 2 * (crpqCode γ).length := by
  have h1 := le_length_listCode natCode bits γ.outputs (fun n _ => natCode_lower n)
  have h2 := le_length_listCode atomCode Atom.size γ.atoms (fun a _ => atomCode_lower a)
  simp only [crpqCode, CRPQ.size, List.length_append]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun Γ => ?_⟩
  have h := length_listCode_le crpqCode CRPQ.size Γ (fun γ _ => crpqCode_upper γ)
  change (instCode Γ).length ≤ _
  simp only [instCode, Problem.size, pow_one] at h ⊢
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun Γ => ?_⟩
  have h := le_length_listCode crpqCode CRPQ.size Γ (fun γ _ => crpqCode_lower γ)
  change _ ≤ 2 * ((instCode Γ).length + 1) ^ 1
  simp only [instCode, Problem.size, pow_one] at h ⊢
  omega

end Spec

/-- Proposition 3.3: for each class of queries (CRPQs, UCRPQs), testing non-redundancy is
complete for `EXPSPACE` under polynomial-time many-one reductions, instances being encoded
by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
