import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Corollary 4.3, item 2: `MA^Datalog_dec` and `MA^sp-Datalog_dec` are EXP-complete

The instances `⟨Q, I, a⟩` of `Problem` are encoded as bit strings by `Spec.enc`, built from the
library's primitive codecs:
* `encNat`: a natural number as its binary digits, least significant first;
* `encPair e₁ e₂`: the framed first component followed by the second;
* `encSum e₁ e₂`: one tag bit followed by the payload;
* `encList e`: the concatenation of the framed elements.

Each syntactic type is first sent injectively to a nesting of products, sums and lists of
natural numbers, which is then encoded with these codecs. The encoding is linear in
`Problem.size` in both directions (`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ### Auxiliary length bounds for the codecs -/

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

/-- Upper bound for a natural number. -/
theorem encNat_upper (n : ℕ) : (encNat n).length + 1 ≤ 2 * numSize n := by
  rw [length_encNat]; unfold numSize; omega

/-- Lower bound for a natural number. -/
theorem encNat_lower (n : ℕ) : numSize n ≤ 1 * ((encNat n).length + 1) := by
  rw [length_encNat]; unfold numSize; omega

/-- Upper bound for a list, from an upper bound for its elements. -/
theorem encList_upper {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (A : ℕ)
    (h : ∀ a, (e a).length + 1 ≤ A * f a) (l : List α) :
    (encList e l).length + 1 ≤ (2 * A + 1) * listSize f l := by
  unfold listSize
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a
    simp only [encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    nlinarith

/-- Lower bound for a list, from a lower bound for its elements. -/
theorem encList_lower {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (A : ℕ)
    (h : ∀ a, f a ≤ A * ((e a).length + 1)) (l : List α) :
    listSize f l ≤ (A + 1) * ((encList e l).length + 1) := by
  unfold listSize
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a
    simp only [encList_cons, List.length_append, length_frame, List.map_cons,
      List.sum_cons] at ih ⊢
    nlinarith

/-! ### Terms -/

/-- A term as a sum: `var x ↦ inl x`, `const c ↦ inr c`. -/
def termToSum : Term → ℕ ⊕ ℕ
  | .var x => .inl x
  | .const c => .inr c

theorem termToSum_injective : Function.Injective termToSum := by
  intro a b h; cases a <;> cases b <;> simp_all [termToSum]

/-- Terms: a tag bit (`false` for a variable, `true` for a constant) and the binary number. -/
def encTerm : Term ↪ List Bool :=
  (⟨termToSum, termToSum_injective⟩ : Term ↪ ℕ ⊕ ℕ).trans (encSum encNat encNat)

theorem encTerm_upper (t : Term) : (encTerm t).length + 1 ≤ 2 * t.size := by
  cases t with
  | var x =>
    have := encNat_upper x
    simp only [encTerm, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, termToSum,
      encSum_inl, List.length_cons, Term.size]; omega
  | const c =>
    have := encNat_upper c
    simp only [encTerm, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, termToSum,
      encSum_inr, List.length_cons, Term.size]; omega

theorem encTerm_lower (t : Term) : t.size ≤ 1 * ((encTerm t).length + 1) := by
  cases t with
  | var x =>
    have := encNat_lower x
    simp only [encTerm, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, termToSum,
      encSum_inl, List.length_cons, Term.size]; omega
  | const c =>
    have := encNat_lower c
    simp only [encTerm, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, termToSum,
      encSum_inr, List.length_cons, Term.size]; omega

/-! ### Intensional relation symbols -/

/-- An IDB symbol as the pair `(name, arity)`. -/
def idbToPair (S : IdbSym) : ℕ × ℕ := (S.name, S.arity)

theorem idbToPair_injective : Function.Injective idbToPair := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp_all [idbToPair]

/-- IDB symbols: the framed binary name followed by the binary arity. -/
def encIdb : IdbSym ↪ List Bool :=
  (⟨idbToPair, idbToPair_injective⟩ : IdbSym ↪ ℕ × ℕ).trans (encPair encNat encNat)

theorem encIdb_length (S : IdbSym) :
    (encIdb S).length = 2 * (encNat S.name).length + 1 + (encNat S.arity).length := by
  simp only [encIdb, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, idbToPair,
    length_encPair]

theorem encIdb_upper (S : IdbSym) : (encIdb S).length + 1 ≤ 4 * S.size := by
  have := encNat_upper S.name; have := encNat_upper S.arity
  rw [encIdb_length]; unfold IdbSym.size; omega

theorem encIdb_lower (S : IdbSym) : S.size ≤ 1 * ((encIdb S).length + 1) := by
  have := encNat_lower S.name; have := encNat_lower S.arity
  rw [encIdb_length]; unfold IdbSym.size; omega

/-! ### Literals -/

/-- The sum type that literals are sent to, one summand per constructor, in declaration order. -/
abbrev LiteralSum : Type :=
  (ℕ × List Term) ⊕ ((IdbSym × List Term) ⊕ ((Term × Term) ⊕ ((ℕ × List Term) ⊕ (Term × Term))))

/-- A literal as an element of `LiteralSum`. -/
def literalToSum : Literal → LiteralSum
  | .edb R ts => .inl (R, ts)
  | .idb S ts => .inr (.inl (S, ts))
  | .eq s t => .inr (.inr (.inl (s, t)))
  | .negEdb R ts => .inr (.inr (.inr (.inl (R, ts))))
  | .neq s t => .inr (.inr (.inr (.inr (s, t))))

theorem literalToSum_injective : Function.Injective literalToSum := by
  intro a b h; cases a <;> cases b <;> simp_all [literalToSum]

/-- Encoding of `LiteralSum`: nested tags, then the framed first field and the second field. -/
def encLiteralSum : LiteralSum ↪ List Bool :=
  encSum (encPair encNat (encList encTerm))
    (encSum (encPair encIdb (encList encTerm))
      (encSum (encPair encTerm encTerm)
        (encSum (encPair encNat (encList encTerm)) (encPair encTerm encTerm))))

/-- Literals: the constructor tag (`false`, `true false`, `true true false`,
`true true true false`, `true true true true`) followed by the fields. -/
def encLiteral : Literal ↪ List Bool :=
  (⟨literalToSum, literalToSum_injective⟩ : Literal ↪ LiteralSum).trans encLiteralSum

theorem encLiteral_upper (l : Literal) : (encLiteral l).length + 1 ≤ 8 * l.size := by
  cases l with
  | edb R ts =>
    have := encNat_upper R; have := encList_upper encTerm Term.size 2 encTerm_upper ts
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | idb S ts =>
    have := encIdb_upper S; have := encList_upper encTerm Term.size 2 encTerm_upper ts
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | eq s t =>
    have := encTerm_upper s; have := encTerm_upper t
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | negEdb R ts =>
    have := encNat_upper R; have := encList_upper encTerm Term.size 2 encTerm_upper ts
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | neq s t =>
    have := encTerm_upper s; have := encTerm_upper t
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega

theorem encLiteral_lower (l : Literal) : l.size ≤ 2 * ((encLiteral l).length + 1) := by
  cases l with
  | edb R ts =>
    have := encNat_lower R; have := encList_lower encTerm Term.size 1 encTerm_lower ts
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | idb S ts =>
    have := encIdb_lower S; have := encList_lower encTerm Term.size 1 encTerm_lower ts
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | eq s t =>
    have := encTerm_lower s; have := encTerm_lower t
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | negEdb R ts =>
    have := encNat_lower R; have := encList_lower encTerm Term.size 1 encTerm_lower ts
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inl, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega
  | neq s t =>
    have := encTerm_lower s; have := encTerm_lower t
    simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, literalToSum, encSum_inr, List.length_cons,
      length_encPair, Literal.size] at *; omega

/-! ### Rules and programs -/

/-- A rule as the triple `(head symbol, head variables, body)`. -/
def ruleToTuple (r : Rule) : IdbSym × (List ℕ × List Literal) := (r.headSym, r.headVars, r.body)

theorem ruleToTuple_injective : Function.Injective ruleToTuple := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp_all [ruleToTuple]

/-- Rules: the framed head symbol, the framed list of head variables, then the list of body
literals. -/
def encRule : Rule ↪ List Bool :=
  (⟨ruleToTuple, ruleToTuple_injective⟩ : Rule ↪ IdbSym × (List ℕ × List Literal)).trans
    (encPair encIdb (encPair (encList encNat) (encList encLiteral)))

theorem encRule_length (r : Rule) :
    (encRule r).length = 2 * (encIdb r.headSym).length + 1 +
      (2 * (encList encNat r.headVars).length + 1 + (encList encLiteral r.body).length) := by
  simp only [encRule, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, ruleToTuple,
    length_encPair]

theorem encRule_upper (r : Rule) : (encRule r).length + 1 ≤ 17 * r.size := by
  have := encIdb_upper r.headSym
  have := encList_upper encNat numSize 2 encNat_upper r.headVars
  have := encList_upper encLiteral Literal.size 8 encLiteral_upper r.body
  rw [encRule_length]; unfold Rule.size; omega

theorem encRule_lower (r : Rule) : r.size ≤ 3 * ((encRule r).length + 1) := by
  have := encIdb_lower r.headSym
  have := encList_lower encNat numSize 1 encNat_lower r.headVars
  have := encList_lower encLiteral Literal.size 2 encLiteral_lower r.body
  rw [encRule_length]; unfold Rule.size; omega

/-- A program as the pair `(rules, answer predicate)`. -/
def programToPair (P : Program) : List Rule × IdbSym := (P.rules, P.ans)

theorem programToPair_injective : Function.Injective programToPair := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp_all [programToPair]

/-- Programs: the framed list of rules followed by the answer predicate. -/
def encProgram : Program ↪ List Bool :=
  (⟨programToPair, programToPair_injective⟩ : Program ↪ List Rule × IdbSym).trans
    (encPair (encList encRule) encIdb)

theorem encProgram_length (P : Program) :
    (encProgram P).length = 2 * (encList encRule P.rules).length + 1 + (encIdb P.ans).length := by
  simp only [encProgram, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    programToPair, length_encPair]

theorem encProgram_upper (P : Program) : (encProgram P).length + 1 ≤ 70 * P.size := by
  have := encList_upper encRule Rule.size 17 encRule_upper P.rules
  have := encIdb_upper P.ans
  rw [encProgram_length]; unfold Program.size; omega

theorem encProgram_lower (P : Program) : P.size ≤ 4 * ((encProgram P).length + 1) := by
  have := encList_lower encRule Rule.size 3 encRule_lower P.rules
  have := encIdb_lower P.ans
  rw [encProgram_length]; unfold Program.size; omega

/-! ### Facts and inputs -/

/-- Facts `(R, c)`: the framed binary index `R` followed by the list of binary constants. -/
def encFact : Fact ↪ List Bool := encPair encNat (encList encNat)

theorem encFact_upper (f : Fact) : (encFact f).length + 1 ≤ 5 * factSize f := by
  have := encNat_upper f.1
  have := encList_upper encNat numSize 2 encNat_upper f.2
  simp only [encFact, length_encPair]; unfold factSize; omega

theorem encFact_lower (f : Fact) : factSize f ≤ 2 * ((encFact f).length + 1) := by
  have := encNat_lower f.1
  have := encList_lower encNat numSize 1 encNat_lower f.2
  simp only [encFact, length_encPair]; unfold factSize; omega

/-- An input as the triple `(query, instance, tuple)`. -/
def instanceToTuple (x : Problem.Instance) : Program × (List Fact × List ℕ) :=
  (x.query, x.inst, x.tuple)

theorem instanceToTuple_injective : Function.Injective instanceToTuple := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp_all [instanceToTuple]

/-- The encoding of an input `⟨Q, I, a⟩`: the framed encoding of the program `Q`, the framed
list of the facts of `I` (in the given order, duplicates kept), then the list of the constants
of `a`. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨instanceToTuple, instanceToTuple_injective⟩ :
      Problem.Instance ↪ Program × (List Fact × List ℕ)).trans
    (encPair encProgram (encPair (encList encFact) (encList encNat)))

theorem enc_length (x : Problem.Instance) :
    (enc x).length = 2 * (encProgram x.query).length + 1 +
      (2 * (encList encFact x.inst).length + 1 + (encList encNat x.tuple).length) := by
  simp only [enc, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, instanceToTuple,
    length_encPair]

theorem enc_upper (x : Problem.Instance) : (enc x).length + 1 ≤ 140 * Problem.size x := by
  have := encProgram_upper x.query
  have := encList_upper encFact factSize 5 encFact_upper x.inst
  have := encList_upper encNat numSize 2 encNat_upper x.tuple
  rw [enc_length]; unfold Problem.size; omega

theorem enc_lower (x : Problem.Instance) : Problem.size x ≤ 4 * ((enc x).length + 1) := by
  have := encProgram_lower x.query
  have := encList_lower encFact factSize 2 encFact_lower x.inst
  have := encList_lower encNat numSize 1 encNat_lower x.tuple
  rw [enc_length]; unfold Problem.size; omega

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨140, 1, fun i => by have := enc_upper i; rw [pow_one]; omega⟩

/-- `Problem.size` is at most linear in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨4, 1, fun i => by rw [pow_one]; exact enc_lower i⟩

end Spec

/-- Corollary 4.3, item 2: for every fixed part `q` (query class `Datalog` or `sp-Datalog`,
and fixed EDB schema `Σ`), `MA^L_dec` is EXP-complete under polynomial-time many-one
reductions, with inputs encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes q i}
