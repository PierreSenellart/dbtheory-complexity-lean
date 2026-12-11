import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

namespace Spec

open Problem

/-! ## Tokens and serialization -/

/-- The alphabet of serialized instances: the two binary digits, the end of a number,
the start of a list entry, and the end of a list. -/
inductive Tok
  | d0
  | d1
  | endN
  | item
  | endL
  deriving DecidableEq, Repr

instance : Fintype Tok :=
  ⟨{.d0, .d1, .endN, .item, .endL}, fun t => by cases t <;> simp⟩

/-- The token of a binary digit. -/
def tokOfBool : Bool → Tok
  | false => .d0
  | true => .d1

/-- A natural number: its binary digits, least significant first (no leading zero, none at
all for `0`), then `endN`. -/
def serNat (n : ℕ) : List Tok := n.bits.map tokOfBool ++ [.endN]

/-- A list: each entry is preceded by `item`, and the list is closed by `endL`. -/
def serList {α : Type} (s : α → List Tok) (l : List α) : List Tok :=
  l.flatMap (fun a => .item :: s a) ++ [.endL]

/-- A fact or atom: its relation symbol, then the list of its arguments. -/
def serFact (f : Fact) : List Tok := serNat f.rel ++ serList serNat f.args

/-- A data example: the list of its facts, then its tuple. -/
def serEx (e : DataExample) : List Tok := serList serFact e.facts ++ serList serNat e.tuple

/-- A CQ: the list of its answer variables, then the list of its body atoms. -/
def serCQ (c : CQ) : List Tok := serList serNat c.head ++ serList serFact c.body

/-- An annotated CQ: the query, the list of positive examples, the list of negative
examples. -/
def ser (x : Instance) : List Tok :=
  serCQ x.query ++ serList serEx x.examples.pos ++ serList serEx x.examples.neg

/-! ## Parsing -/

/-- Reading a number from a list of binary digits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBits l)

/-- Parse a number (binary digits up to `endN`), returning the rest of the input. -/
def pNat : List Tok → Option (ℕ × List Tok)
  | .endN :: r => some (0, r)
  | .d0 :: r => (pNat r).map fun p => (Nat.bit false p.1, p.2)
  | .d1 :: r => (pNat r).map fun p => (Nat.bit true p.1, p.2)
  | _ => none

/-- Parse a list (entries introduced by `item`, closed by `endL`) with the given entry
parser, reading at most `fuel - 1` entries. -/
def pList {α : Type} (p : List Tok → Option (α × List Tok)) :
    ℕ → List Tok → Option (List α × List Tok)
  | 0, _ => none
  | _ + 1, .endL :: r => some ([], r)
  | n + 1, .item :: r =>
    match p r with
    | some (a, r') => (pList p n r').map fun q => (a :: q.1, q.2)
    | none => none
  | _ + 1, _ => none

/-- Parse a fact. -/
def pFact (fuel : ℕ) (w : List Tok) : Option (Fact × List Tok) :=
  match pNat w with
  | some (rel, w) =>
    match pList pNat fuel w with
    | some (args, w) => some (⟨rel, args⟩, w)
    | none => none
  | none => none

/-- Parse a data example. -/
def pEx (fuel : ℕ) (w : List Tok) : Option (DataExample × List Tok) :=
  match pList (pFact fuel) fuel w with
  | some (facts, w) =>
    match pList pNat fuel w with
    | some (tuple, w) => some (⟨facts, tuple⟩, w)
    | none => none
  | none => none

/-- Parse a CQ. -/
def pCQ (fuel : ℕ) (w : List Tok) : Option (CQ × List Tok) :=
  match pList pNat fuel w with
  | some (head, w) =>
    match pList (pFact fuel) fuel w with
    | some (body, w) => some (⟨head, body⟩, w)
    | none => none
  | none => none

/-- Parse an annotated CQ. -/
def pInst (fuel : ℕ) (w : List Tok) : Option (Instance × List Tok) :=
  match pCQ fuel w with
  | some (query, w) =>
    match pList (pEx fuel) fuel w with
    | some (pos, w) =>
      match pList (pEx fuel) fuel w with
      | some (neg, w) => some (⟨query, ⟨pos, neg⟩⟩, w)
      | none => none
    | none => none
  | none => none

/-- Parse a whole word as an annotated CQ: `none` unless the word is read entirely. -/
def parse (w : List Tok) : Option Instance :=
  match pInst (w.length + 1) w with
  | some (x, []) => some x
  | _ => none

/-! ## Round trip -/

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBits]
  | bit b n h ih => rw [Nat.bits_append_bit n b h, ofBits, ih]

theorem pNat_bits (bs : List Bool) (r : List Tok) :
    pNat (bs.map tokOfBool ++ .endN :: r) = some (ofBits bs, r) := by
  induction bs with
  | nil => simp [pNat, ofBits]
  | cons b bs ih => cases b <;> simp [pNat, tokOfBool, ofBits, ih]

theorem pNat_ser (n : ℕ) (r : List Tok) : pNat (serNat n ++ r) = some (n, r) := by
  simpa [serNat, ofBits_bits] using pNat_bits n.bits r

theorem length_serList {α : Type} (s : α → List Tok) (l : List α) :
    (serList s l).length = listSize (fun a => (s a).length) l + 1 := by
  induction l with
  | nil => simp [serList, listSize]
  | cons a l ih =>
    simp only [serList, List.flatMap_cons, List.length_append, List.length_cons,
      listSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem length_le_serList {α : Type} (s : α → List Tok) (l : List α) :
    l.length < (serList s l).length := by
  rw [length_serList, listSize]; omega

theorem le_serList {α : Type} (s : α → List Tok) (l : List α) (a : α) (h : a ∈ l) :
    (s a).length ≤ (serList s l).length := by
  rw [length_serList, listSize]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (s a).length) h)
  omega

theorem pList_ser {α : Type} (p : List Tok → Option (α × List Tok)) (s : α → List Tok)
    (l : List α) (hp : ∀ a ∈ l, ∀ r, p (s a ++ r) = some (a, r)) (n : ℕ)
    (hn : l.length < n) (r : List Tok) :
    pList p n (serList s l ++ r) = some (l, r) := by
  induction l generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp [serList, pList]
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 := hp a (by simp) (l.flatMap (fun a => .item :: s a) ++ [.endL] ++ r)
    have h2 := ih (fun b hb => hp b (by simp [hb])) n (by simp at hn; omega)
    simp only [serList, List.flatMap_cons, List.cons_append, List.append_assoc,
      List.nil_append] at h1 h2 ⊢
    simp [pList, h1, h2]

theorem pFact_ser (fuel : ℕ) (f : Fact) (hf : (serFact f).length ≤ fuel) (r : List Tok) :
    pFact fuel (serFact f ++ r) = some (f, r) := by
  have h := pList_ser pNat serNat f.args (fun a _ r => pNat_ser a r) fuel
    (by have := length_le_serList serNat f.args; simp [serFact] at hf; omega) r
  simp [pFact, serFact, List.append_assoc, pNat_ser, h]

theorem pEx_ser (fuel : ℕ) (e : DataExample) (he : (serEx e).length ≤ fuel) (r : List Tok) :
    pEx fuel (serEx e ++ r) = some (e, r) := by
  have h1 := pList_ser (pFact fuel) serFact e.facts
    (fun a ha r => pFact_ser fuel a (by
      have := le_serList serFact e.facts a ha; simp [serEx] at he; omega) r) fuel
    (by have := length_le_serList serFact e.facts; simp [serEx] at he; omega)
    (serList serNat e.tuple ++ r)
  have h2 := pList_ser pNat serNat e.tuple (fun a _ r => pNat_ser a r) fuel
    (by have := length_le_serList serNat e.tuple; simp [serEx] at he; omega) r
  simp [pEx, serEx, List.append_assoc, h1, h2]

theorem pCQ_ser (fuel : ℕ) (c : CQ) (hc : (serCQ c).length ≤ fuel) (r : List Tok) :
    pCQ fuel (serCQ c ++ r) = some (c, r) := by
  have h1 := pList_ser pNat serNat c.head (fun a _ r => pNat_ser a r) fuel
    (by have := length_le_serList serNat c.head; simp [serCQ] at hc; omega)
    (serList serFact c.body ++ r)
  have h2 := pList_ser (pFact fuel) serFact c.body
    (fun a ha r => pFact_ser fuel a (by
      have := le_serList serFact c.body a ha; simp [serCQ] at hc; omega) r) fuel
    (by have := length_le_serList serFact c.body; simp [serCQ] at hc; omega) r
  simp [pCQ, serCQ, List.append_assoc, h1, h2]

theorem pInst_ser (fuel : ℕ) (x : Instance) (hx : (ser x).length ≤ fuel) (r : List Tok) :
    pInst fuel (ser x ++ r) = some (x, r) := by
  have h0 := pCQ_ser fuel x.query (by simp [ser] at hx; omega)
    (serList serEx x.examples.pos ++ serList serEx x.examples.neg ++ r)
  have h1 := pList_ser (pEx fuel) serEx x.examples.pos
    (fun a ha r => pEx_ser fuel a (by
      have := le_serList serEx x.examples.pos a ha; simp [ser] at hx; omega) r) fuel
    (by have := length_le_serList serEx x.examples.pos; simp [ser] at hx; omega)
    (serList serEx x.examples.neg ++ r)
  have h2 := pList_ser (pEx fuel) serEx x.examples.neg
    (fun a ha r => pEx_ser fuel a (by
      have := le_serList serEx x.examples.neg a ha; simp [ser] at hx; omega) r) fuel
    (by have := length_le_serList serEx x.examples.neg; simp [ser] at hx; omega) r
  simp only [List.append_assoc] at h0 h1
  simp [pInst, ser, List.append_assoc, h0, h1, h2]

theorem parse_ser (x : Instance) : parse (ser x) = some x := by
  have h := pInst_ser ((ser x).length + 1) x (by omega) []
  rw [List.append_nil] at h
  simp [parse, h]

theorem ser_injective : Function.Injective ser := fun x y h => by
  have := parse_ser x
  rw [h, parse_ser y] at this
  exact (Option.some.inj this).symm

/-! ## Length of the serialization against `Problem.size` -/

theorem length_serNat (n : ℕ) : (serNat n).length = n.size + 1 := by
  simp [serNat, Nat.size_eq_bits_len]

theorem natSize_le_serNat (n : ℕ) :
    natSize n ≤ (serNat n).length ∧ (serNat n).length ≤ 2 * natSize n := by
  rw [length_serNat, natSize]; omega

theorem listSize_bounds {α : Type} (f g : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, f a ≤ g a ∧ g a ≤ 2 * f a) :
    listSize f l ≤ listSize g l ∧ listSize g l ≤ 2 * listSize f l := by
  induction l with
  | nil => simp [listSize]
  | cons a l ih =>
    have ha := h a (by simp)
    have ihl := ih (fun b hb => h b (by simp [hb]))
    simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at ihl ⊢
    omega

theorem size_serFact (f : Fact) :
    f.size ≤ (serFact f).length ∧ (serFact f).length ≤ 2 * f.size := by
  have h1 := natSize_le_serNat f.rel
  have h2 := listSize_bounds natSize (fun a => (serNat a).length) f.args
    (fun a _ => natSize_le_serNat a)
  simp only [serFact, List.length_append, length_serList, Fact.size]
  omega

theorem size_serEx (e : DataExample) :
    e.size ≤ (serEx e).length ∧ (serEx e).length ≤ 2 * e.size := by
  have h1 := listSize_bounds Fact.size (fun a => (serFact a).length) e.facts
    (fun a _ => size_serFact a)
  have h2 := listSize_bounds natSize (fun a => (serNat a).length) e.tuple
    (fun a _ => natSize_le_serNat a)
  simp only [serEx, List.length_append, length_serList, DataExample.size]
  omega

theorem size_serCQ (c : CQ) :
    c.size ≤ (serCQ c).length ∧ (serCQ c).length ≤ 2 * c.size := by
  have h1 := listSize_bounds natSize (fun a => (serNat a).length) c.head
    (fun a _ => natSize_le_serNat a)
  have h2 := listSize_bounds Fact.size (fun a => (serFact a).length) c.body
    (fun a _ => size_serFact a)
  simp only [serCQ, List.length_append, length_serList, CQ.size]
  omega

theorem size_ser (x : Instance) :
    Problem.size x ≤ (ser x).length ∧ (ser x).length ≤ 2 * Problem.size x + 2 := by
  have h0 := size_serCQ x.query
  have h1 := listSize_bounds DataExample.size (fun a => (serEx a).length) x.examples.pos
    (fun a _ => size_serEx a)
  have h2 := listSize_bounds DataExample.size (fun a => (serEx a).length) x.examples.neg
    (fun a _ => size_serEx a)
  simp only [ser, List.length_append, length_serList, Problem.size]
  omega

/-! ## The vocabulary: word structures -/

open FirstOrder Language Structure DescriptiveComplexity

/-- The relation symbols: a binary order `lt` on positions, and one unary predicate per
token, marking the positions that carry it. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | tok : Tok → Rel 1

/-- The vocabulary of word structures over the alphabet `Tok` (the same for every value of
the fixed part). -/
def L (_q : Param) : Language := ⟨fun _ => Empty, Rel⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstanceAs (IsEmpty Empty))

/-- The order symbol. -/
abbrev ltR (q : Param) : (L q).Relations 2 := Rel.lt

/-- The predicate of the positions carrying the token `t`. -/
abbrev tokR (q : Param) (t : Tok) : (L q).Relations 1 := Rel.tok t

variable {q : Param}

/-- `Spells A w`: the structure `A` is the word structure of `w`, i.e. there is a
bijection `e` from `A` onto the positions of `w` such that `lt` is the order of the
positions and the elements carrying the token `t` are those whose position holds `t`. -/
def Spells (A : Type) [(L q).Structure A] (w : List Tok) : Prop :=
  ∃ e : A ≃ Fin w.length,
    (∀ a b, RelMap (ltR q) ![a, b] ↔ e a < e b) ∧
    ∀ a t, RelMap (tokR q t) ![a] ↔ w.get (e a) = t

theorem spells_of_equiv {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (φ : A ≃[L q] B) {w : List Tok} (h : Spells (q := q) A w) : Spells (q := q) B w := by
  obtain ⟨e, hlt, htok⟩ := h
  refine ⟨φ.toEquiv.symm.trans e, fun a b => ?_, fun a t => ?_⟩
  · have h1 := Language.Equiv.map_rel φ (ltR q) ![φ.symm a, φ.symm b]
    have h2 : (φ ∘ ![φ.symm a, φ.symm b]) = ![a, b] := by
      funext i; fin_cases i <;> simp
    rw [h2] at h1
    rw [h1, hlt]; rfl
  · have h1 := Language.Equiv.map_rel φ (tokR q t) ![φ.symm a]
    have h2 : (φ ∘ ![φ.symm a]) = ![a] := by
      funext i; fin_cases i; simp
    rw [h2] at h1
    rw [h1, htok]; rfl

/-! ## The problem and the well-formedness condition -/

/-- The problem on finite structures: the structure is the word structure of the
serialization of a yes-instance of ⪯^edit-dist-specialization-existence (for the given
fixed part). -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := ∃ x, IsYes q x ∧ Spells (q := q) A (ser x)
  iso_invariant φ := ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, spells_of_equiv φ h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, spells_of_equiv φ.symm h⟩⟩

/-- Well-formedness: the structure is a word structure, i.e. `lt` is a strict linear
order and every element carries exactly one token. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  fo% (∀ x, ¬ (ltR q)(x, x)) ∧
    (∀ x y z, (ltR q)(x, y) ∧ (ltR q)(y, z) → (ltR q)(x, z)) ∧
    (∀ x y, (ltR q)(x, y) ∨ x ≐ y ∨ (ltR q)(y, x)) ∧
    (∀ x, ⋁ t : Tok, (tokR q t)(x)) ∧
    ∀ x, ⋀ t : Tok, ⋀ t' : Tok,
      if t = t' then ⊤ᶠ else ¬ ((tokR q t)(x) ∧ (tokR q t')(x))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_ite_formula {α : Type} {A : Type} [(L q).Structure A] {c : Prop}
    [Decidable c] (φ ψ : (L q).Formula α) (v : α → A) :
    (if c then φ else ψ).Realize v ↔ if c then φ.Realize v else ψ.Realize v := by
  split <;> rfl

theorem realize_wfSentence (A : Type) [(L q).Structure A] :
    (wfSentence q).Realize A ↔
      (∀ a : A, ¬ RelMap (ltR q) ![a, a]) ∧
      (∀ a b c : A, RelMap (ltR q) ![a, b] → RelMap (ltR q) ![b, c] → RelMap (ltR q) ![a, c]) ∧
      (∀ a b : A, RelMap (ltR q) ![a, b] ∨ a = b ∨ RelMap (ltR q) ![b, a]) ∧
      (∀ a : A, ∃ t, RelMap (tokR q t) ![a]) ∧
      (∀ (a : A) t t', t ≠ t' → ¬ (RelMap (tokR q t) ![a] ∧ RelMap (tokR q t') ![a])) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iSup, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, realize_ite_formula, Formula.realize_top]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun a => by simpa using h1 ![a], fun a b c hab hbc => ?_, fun a b => ?_,
      fun a => by simpa using h4 ![a], fun a t t' hne => ?_⟩
    · simpa using h2 ![a, b, c] ⟨by simpa using hab, by simpa using hbc⟩
    · simpa using h3 ![a, b]
    · simpa [hne] using h5 ![a] t t'
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun i => h1 (i 0), fun i h => h2 (i 0) (i 1) (i 2) h.1 h.2, fun i => h3 (i 0) (i 1),
      fun i => h4 (i 0), fun i t t' => ?_⟩
    by_cases hne : t = t'
    · simp [hne]
    · simpa [hne] using h5 (i 0) t t' hne

/-! ## The encoding -/

/-- The encoder: on the positions of `ser x`, `lt` is the order of positions and the
predicate of `t` marks the positions holding `t`. -/
def encRel (x : Instance) : ∀ {n : ℕ}, Rel n → (Fin n → Fin (ser x).length) → Bool
  | _, .lt, v => decide (v 0 < v 1)
  | _, .tok t, v => decide ((ser x).get (v 0) = t)

/-- The encoding of an annotated CQ: the word structure of its serialization `ser x`,
whose universe is the set of positions of the word. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ x := Fin (ser x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R v := encRel x R v
  card_le := Encoding.linear_bound (c := 2) fun x => by
    have := (size_ser x).2
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun x => by
    have := (size_ser x).1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

theorem spells_encoding (x : Instance) :
    Spells (q := q) ((encoding q).Univ x) (ser x) := by
  refine ⟨Equiv.refl _, fun a b => ?_, fun a t => ?_⟩
  · change encRel x Rel.lt ![a, b] = true ↔ _
    exact decide_eq_true_iff
  · change encRel x (Rel.tok t) ![a] = true ↔ _
    exact decide_eq_true_iff

theorem wellFormed_of_spells {A : Type} [(L q).Structure A] {w : List Tok}
    (h : Spells (q := q) A w) : wellFormed q A := by
  obtain ⟨e, hlt, htok⟩ := h
  change (wfSentence q).Realize A
  rw [realize_wfSentence]
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b => ?_, fun a => ?_, fun a t t' hne => ?_⟩
  · rw [hlt]; exact lt_irrefl _
  · rw [hlt, hlt, hlt]; exact lt_trans
  · rw [hlt, hlt]
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (e.injective h))
    · exact Or.inr (Or.inr h)
  · exact ⟨_, (htok a _).mpr rfl⟩
  · rw [htok, htok]
    rintro ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)

theorem wellFormed_encoding (x : Instance) : wellFormed q ((encoding q).Univ x) :=
  wellFormed_of_spells (spells_encoding x)

/-! ## Uniqueness of the spelled word -/

/-- In the word structure of `w`, the number of elements below `b` is the position of
`b`. -/
theorem card_below {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A] {w : List Tok}
    (e : A ≃ Fin w.length) (hlt : ∀ a b, RelMap (ltR q) ![a, b] ↔ e a < e b) (b : A)
    [DecidablePred (fun a => RelMap (ltR q) ![a, b])] :
    (Finset.univ.filter fun a => RelMap (ltR q) ![a, b]).card = (e b : ℕ) := by
  have h : (Finset.univ.filter fun a => RelMap (ltR q) ![a, b]).map e.toEmbedding =
      Finset.Iio (e b) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_Iio, hlt]
    exact ⟨fun ⟨a, ha, hk⟩ => hk ▸ ha, fun hk => ⟨e.symm k, by simpa using hk, by simp⟩⟩
  rw [← Finset.card_map e.toEmbedding, h, Fin.card_Iio]

theorem spells_unique {A : Type} [(L q).Structure A] [Finite A] {w w' : List Tok}
    (h : Spells (q := q) A w) (h' : Spells (q := q) A w') : w = w' := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨e, hlt, htok⟩ := h
  obtain ⟨e', hlt', htok'⟩ := h'
  have hee : ∀ a, (e a : ℕ) = e' a := fun a => by
    rw [← card_below e hlt, ← card_below e' hlt']
  have hlen : w.length = w'.length := by
    have h1 := Fintype.card_congr e
    have h2 := Fintype.card_congr e'
    simp only [Fintype.card_fin] at h1 h2
    omega
  refine List.ext_getElem hlen fun k hk hk' => ?_
  set a := e.symm ⟨k, hk⟩
  have hk1 : (e a : ℕ) = k := by simp [a]
  have h1 : w.get (e a) = w[k] := by simp [a]
  have h2 : w'.get (e' a) = w'[k] := by
    simp only [List.get_eq_getElem]
    congr 1
    rw [← hee, hk1]
  rw [← h1, ← h2]
  exact ((htok' a _).mp ((htok a _).mpr rfl)).symm

/-- The encoding is faithful. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  constructor
  · intro hx
    exact ⟨wellFormed_encoding x, x, hx, spells_encoding x⟩
  · rintro ⟨_, y, hy, hs⟩
    rwa [ser_injective (spells_unique (spells_encoding x) hs)]

/-! ## The decoder -/

/-- The position of an element of a presented structure: the number of elements below it
for `lt`. -/
def rank (S : FinPresentation (L q)) (i : Fin S.card) : ℕ :=
  (Finset.univ.filter fun j => S.relBool (ltR q) ![j, i] = true).card

/-- All tokens. -/
def allToks : List Tok := [.d0, .d1, .endN, .item, .endL]

/-- The token read at position `k` of a presented structure: the first token carried by
an element of rank `k` (`d0` if there is none). -/
def readTok (S : FinPresentation (L q)) (k : ℕ) : Tok :=
  (allToks.find? fun t =>
    decide (∃ i : Fin S.card, rank S i = k ∧ S.relBool (tokR q t) ![i] = true)).getD .d0

/-- The word read from a presented structure, position by position. -/
def word (S : FinPresentation (L q)) : List Tok := (List.range S.card).map (readTok S)

/-- The presented structure is the word structure of `w`, the rank being the position. -/
def Check (S : FinPresentation (L q)) (w : List Tok) : Prop :=
  S.card = w.length ∧ (∀ i, rank S i < S.card) ∧ (∀ i j, rank S i = rank S j → i = j) ∧
    (∀ i j, S.relBool (ltR q) ![i, j] = true ↔ rank S i < rank S j) ∧
    ∀ i t, S.relBool (tokR q t) ![i] = true ↔ w.getD (rank S i) .d0 = t

instance (S : FinPresentation (L q)) (w : List Tok) : Decidable (Check S w) := by
  unfold Check; infer_instance

/-- A fixed no-instance: its query has arity `q.arity + 1`. -/
def junk (q : Param) : Instance := ⟨⟨List.replicate (q.arity + 1) 0, []⟩, ⟨[], []⟩⟩

theorem junk_not_yes : ¬ IsYes q (junk q) := by
  rintro ⟨⟨h, -⟩, -⟩
  simp [junk] at h

/-- The decoder: parse the word read from the structure; if the structure is the word
structure of the serialization of the parsed instance, return that instance, and
otherwise the fixed no-instance `junk q`. -/
def decode (q : Param) (S : FinPresentation (L q)) : Instance :=
  match parse (word S) with
  | some x => if Check S (ser x) then x else junk q
  | none => junk q

theorem spells_of_check {S : FinPresentation (L q)} {w : List Tok} (h : Check S w) :
    Spells (q := q) (Fin S.card) w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let f : Fin S.card → Fin w.length := fun i => ⟨rank S i, by have := h2 i; omega⟩
  have hinj : Function.Injective f := fun i j hij => h3 i j (by simpa [f] using hij)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [h1]⟩
  refine ⟨Equiv.ofBijective f hbij, fun a b => ?_, fun a t => ?_⟩
  · change S.relBool (ltR q) ![a, b] = true ↔ _
    rw [h4, Fin.lt_def]
    rfl
  · change S.relBool (tokR q t) ![a] = true ↔ _
    have : rank S a < w.length := by have := h2 a; omega
    rw [h5, List.getD_eq_getElem _ _ this]
    exact Iff.rfl

theorem check_of_spells {S : FinPresentation (L q)} {w : List Tok}
    (h : Spells (q := q) (Fin S.card) w) : Check S w ∧ word S = w := by
  obtain ⟨e, hlt, htok⟩ := h
  have hrank : ∀ i, rank S i = e i := fun i => by
    rw [rank]
    convert card_below (A := Fin S.card) e hlt i
  have hcard : S.card = w.length := by
    simpa using Fintype.card_congr e
  have hget : ∀ i, w.getD (rank S i) .d0 = w.get (e i) := fun i => by
    rw [hrank, List.getD_eq_getElem]; rfl
  refine ⟨⟨hcard, fun i => ?_, fun i j hij => ?_, fun i j => ?_, fun i t => ?_⟩, ?_⟩
  · rw [hrank]; have := (e i).isLt; omega
  · rw [hrank, hrank] at hij
    exact e.injective (Fin.ext hij)
  · rw [hrank, hrank]; exact hlt i j
  · rw [hget]; exact htok i t
  · refine List.ext_getElem (by simp [word, hcard]) fun k hk hk' => ?_
    have hkS : k < S.card := by simpa [word] using hk
    simp only [word, List.getElem_map, List.getElem_range]
    have hP : ∀ t, decide (∃ i : Fin S.card, rank S i = k ∧
        S.relBool (tokR q t) ![i] = true) = decide (t = w[k]) := fun t => by
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨i, hi, ht⟩
        have := (htok i t).mp ht
        rw [hrank] at hi
        subst hi
        exact this.symm
      · rintro rfl
        refine ⟨e.symm ⟨k, hk'⟩, by simp [hrank], (htok _ _).mpr ?_⟩
        simp
    rw [readTok]
    simp only [hP]
    cases w[k] <;> rfl

theorem decode_sound (S : FinPresentation (L q)) :
    IsYes q (decode q S) ↔ problem q (Fin S.card) := by
  unfold decode
  split
  · next x hx =>
    split_ifs with hc
    · constructor
      · exact fun h => ⟨x, h, spells_of_check hc⟩
      · rintro ⟨y, hy, hs⟩
        rwa [ser_injective (spells_unique (spells_of_check hc) hs)]
    · refine iff_of_false junk_not_yes ?_
      rintro ⟨y, -, hs⟩
      obtain ⟨hc', hw⟩ := check_of_spells hs
      rw [hw, parse_ser] at hx
      cases hx
      exact hc hc'
  · next hx =>
    refine iff_of_false junk_not_yes ?_
    rintro ⟨y, -, hs⟩
    obtain ⟨-, hw⟩ := check_of_spells hs
    rw [hw, parse_ser] at hx
    cases hx

/-- The decoding of presented structures into annotated CQs. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec S := some (decode q S)
  sound S i hi := by
    cases hi
    exact decode_sound S
  total _ _ _ := rfl

end Spec

open DescriptiveComplexity in
/-- Theorem 5.15 (item 2, second sentence, with the closing sentence of the theorem) for
⪯^edit-dist-specialization-existence: coNP membership for every fixed part, and
coNP-hardness for some fixed part, of the problem restricted to well-formed structures. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.coNP) ∧
  (∃ q, DescriptiveComplexity.coNP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
