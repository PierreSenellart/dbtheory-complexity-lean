import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.DetLogSpace

/-!
# APPROX(q, Σ, ε) on finite structures (Corollary 5.2, first item)

The concrete problems of `Problem.lean` – a list of annotated facts, on which the fixed solver
of APPROX(q, Σ, ε) returns `0` – stated on finite structures of a relational vocabulary of the
library, with a faithful encoding, a first-order well-formedness condition, a computable
decoding, and the hardness claim `MainStatement`.

## The encoding

An instance whose facts all use a relation symbol of `q` with the arity it has in `q` is
encoded on the universe `Fin (k + W)`, where `k` is the number of facts and `W` the number of
bit positions (the largest binary length of an annotation or of a data value, and at least
`1`):

* the elements `0, …, k - 1` are the facts, in the order of the list;
* the elements `k, …, k + W - 1` are the bit positions `0, …, W - 1`;
* `le` is the order of `Fin (k + W)`;
* `fact x`: `x` is a fact;
* `atom j x`: the fact `x` uses the relation symbol of the atom at position `j` of `q`;
* `arg j t x y`: the fact `x` uses the relation symbol of the atom `j`, and the bit at the
  position `y` of the data value of its attribute `t` is `1`;
* `ann x y`: the bit at the position `y` of the annotation of the fact `x` is `1`.

Every other instance (some fact uses a relation symbol outside `q`, or has the wrong arity)
is encoded on `Fin (size + 1)` with every relation empty.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The vocabulary -/

/-- The relation symbols of the vocabulary of `q`, indexed by their arity. -/
inductive Rel (q : Problem.Param) : ℕ → Type
  /-- `le x y`: the linear order of the universe (facts first, then the bit positions in
  increasing order of place value). -/
  | le : Rel q 2
  /-- `fact x`: `x` is a fact (the other elements are bit positions). -/
  | fact : Rel q 1
  /-- `atom j x`: the fact `x` uses the relation symbol of the atom at position `j` of `q`. -/
  | atom (j : Fin q.q.length) : Rel q 1
  /-- `arg j t x y`: the fact `x` uses the relation symbol of the atom `j`, and the data value
  of its attribute `t` has the bit `1` at the bit position `y`. -/
  | arg (j : Fin q.q.length) (t : Fin (q.q.atom j).arity) : Rel q 2
  /-- `ann x y`: the annotation of the fact `x` has the bit `1` at the bit position `y`. -/
  | ann : Rel q 2

/-- The relational vocabulary of the encoded instances of APPROX(q, Σ, ε). -/
def L (q : Problem.Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

variable (q : Problem.Param)

/-- The symbol `le`. -/
abbrev sLe : (L q).Relations 2 := Rel.le
/-- The symbol `fact`. -/
abbrev sFact : (L q).Relations 1 := Rel.fact
/-- The symbol `atom j`. -/
abbrev sAtom (j : Fin q.q.length) : (L q).Relations 1 := Rel.atom j
/-- The symbol `arg j t`. -/
abbrev sArg (j : Fin q.q.length) (t : Fin (q.q.atom j).arity) : (L q).Relations 2 :=
  Rel.arg j t
/-- The symbol `ann`. -/
abbrev sAnn : (L q).Relations 2 := Rel.ann

/-! ## The encoding -/

section Encoding

open Problem

/-- Every fact of the list uses a relation symbol of `q`, with the arity it has in `q` (the
first condition of `Problem.Instance.WellFormed`). -/
def Shaped (D : Instance) : Prop :=
  ∀ f ∈ D, ∃ a ∈ q.q, a.rel = f.rel ∧ f.args.length = a.arity

instance : DecidablePred (Shaped q) := fun D => by unfold Shaped; infer_instance

/-- The numbers of a fact written in binary in the encoding: its annotation and its data
values. -/
def nums (f : Fact) : List ℕ := f.ann :: f.args

/-- The number of bit positions of the encoding: the largest binary length of an annotation
or of a data value of the instance, and at least `1`. -/
def width (D : Instance) : ℕ := (D.flatMap nums).foldr (fun n m => max (Nat.size n) m) 1

/-- The number of elements of the encoding of an instance. -/
def card (D : Instance) : ℕ := if Shaped q D then D.length + width D else Problem.size D + 1

/-- The relations of the encoding of an instance all of whose facts are shaped by `q`, on
tuples of natural numbers (the elements of `Fin (k + W)`); every relation is empty outside
`Fin (k + W)`. -/
def shapedRel (D : Instance) : ∀ {m}, Rel q m → (Fin m → ℕ) → Bool
  | _, .le, x => decide (x 0 ≤ x 1 ∧ x 1 < D.length + width D)
  | _, .fact, x => decide (x 0 < D.length)
  | _, .atom j, x => (D[x 0]?).any fun f => decide (f.rel = (q.q.atom j).rel)
  | _, .arg j t, x => decide (D.length ≤ x 1 ∧ x 1 < D.length + width D) &&
      (D[x 0]?).any fun f => decide (f.rel = (q.q.atom j).rel) &&
        ((f.args[t.val]?).getD 0).testBit (x 1 - D.length)
  | _, .ann, x => decide (D.length ≤ x 1 ∧ x 1 < D.length + width D) &&
      (D[x 0]?).any fun f => f.ann.testBit (x 1 - D.length)

/-- The relations of the encoding of an instance, on tuples of natural numbers: those of
`shapedRel` if every fact is shaped by `q`, and empty otherwise. -/
def encRel (D : Instance) {m : ℕ} (R : Rel q m) (x : Fin m → ℕ) : Bool :=
  if Shaped q D then shapedRel q D R x else false

/-! ### Bounds on the numbers of the encoding -/

section FoldMax

variable {α : Type} (g : α → ℕ)

private theorem foldMax_ge_init (a : ℕ) (l : List α) :
    a ≤ l.foldr (fun n m => max (g n) m) a := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans ih (le_max_right _ _)

private theorem foldMax_ge_mem (a : ℕ) {l : List α} {x : α} (hx : x ∈ l) :
    g x ≤ l.foldr (fun n m => max (g n) m) a := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem foldMax_le (a M : ℕ) (l : List α) (ha : a ≤ M) (hl : ∀ x ∈ l, g x ≤ M) :
    l.foldr (fun n m => max (g n) m) a ≤ M := by
  induction l with
  | nil => exact ha
  | cons y l ih =>
    exact max_le (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem foldMax_cases (a : ℕ) (l : List α) :
    l.foldr (fun n m => max (g n) m) a = a ∨
      ∃ x ∈ l, g x = l.foldr (fun n m => max (g n) m) a := by
  induction l with
  | nil => exact Or.inl rfl
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases le_total (g y) (l.foldr (fun n m => max (g n) m) a) with h | h
    · rw [max_eq_right h]
      rcases ih with h' | ⟨x, hx, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h'⟩
    · rw [max_eq_left h]
      exact Or.inr ⟨y, List.mem_cons_self, rfl⟩

end FoldMax

theorem one_le_width (D : Instance) : 1 ≤ width D := foldMax_ge_init _ _ _

theorem size_le_width {D : Instance} {n : ℕ} (hn : n ∈ D.flatMap nums) :
    Nat.size n ≤ width D := foldMax_ge_mem _ _ hn

theorem width_le {D : Instance} {M : ℕ} (hM : 1 ≤ M) (h : ∀ n ∈ D.flatMap nums, Nat.size n ≤ M) :
    width D ≤ M := foldMax_le _ _ _ _ hM h

theorem width_cases (D : Instance) :
    width D = 1 ∨ ∃ n ∈ D.flatMap nums, Nat.size n = width D := foldMax_cases _ _ _

theorem lt_two_pow_width {D : Instance} {n : ℕ} (hn : n ∈ D.flatMap nums) :
    n < 2 ^ width D := Nat.size_le.mp (size_le_width hn)

theorem mem_nums_flatMap {D : Instance} {f : Fact} (hf : f ∈ D) {n : ℕ} (hn : n ∈ nums f) :
    n ∈ D.flatMap nums := List.mem_flatMap.mpr ⟨f, hf, hn⟩

theorem fact_size_le_size {D : Instance} {f : Fact} (hf : f ∈ D) : f.size ≤ Problem.size D :=
  List.le_sum_of_mem (List.mem_map_of_mem hf)

theorem size_le_binLen (n : ℕ) : Nat.size n ≤ binLen n := le_max_left _ _

theorem binLen_le_fact_size_of_mem_nums {f : Fact} {n : ℕ} (hn : n ∈ nums f) :
    binLen n ≤ f.size := by
  unfold Fact.size
  rcases List.mem_cons.mp hn with rfl | hn
  · omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := binLen) hn)
    omega

theorem length_le_size (D : Instance) : D.length ≤ Problem.size D := by
  unfold Problem.size
  induction D with
  | nil => simp
  | cons f D ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ f.size := by unfold Fact.size; omega
    omega

theorem width_le_size (D : Instance) : width D ≤ Problem.size D + 1 := by
  refine width_le (by omega) fun n hn => ?_
  obtain ⟨f, hf, hn⟩ := List.mem_flatMap.mp hn
  have := size_le_binLen n
  have := binLen_le_fact_size_of_mem_nums hn
  have := fact_size_le_size hf
  omega

theorem binLen_le_width {D : Instance} {n : ℕ} (hn : n ∈ D.flatMap nums) : binLen n ≤ width D :=
  max_le (size_le_width hn) (one_le_width D)

/-- The constant of the polynomial bound of the size of an instance shaped by `q` in the
number of elements of its encoding. -/
def sizeConst : ℕ := 2 + (q.q.map fun a => binLen a.rel).sum + (q.q.map Atom.arity).sum

theorem fact_size_le {D : Instance} {f : Fact} (hf : f ∈ D) (hs : Shaped q D) :
    f.size ≤ sizeConst q * (width D + 1) := by
  obtain ⟨a, ha, hrel, harity⟩ := hs f hf
  have hR : binLen f.rel ≤ (q.q.map fun a => binLen a.rel).sum := by
    rw [← hrel]; exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => binLen a.rel) ha)
  have hA : a.arity ≤ (q.q.map Atom.arity).sum := List.le_sum_of_mem (List.mem_map_of_mem ha)
  have hargs : (f.args.map binLen).sum ≤ f.args.length * width D := by
    have := List.sum_le_length_nsmul (f.args.map binLen) (width D) (fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
      exact binLen_le_width (mem_nums_flatMap hf (List.mem_cons_of_mem _ hn)))
    simpa using this
  have hann : binLen f.ann ≤ width D :=
    binLen_le_width (mem_nums_flatMap hf List.mem_cons_self)
  have h1 : f.args.length * width D ≤ (q.q.map Atom.arity).sum * width D :=
    Nat.mul_le_mul_right _ (harity ▸ hA)
  unfold Fact.size sizeConst
  nlinarith

theorem size_le_of_shaped {D : Instance} (hs : Shaped q D) :
    Problem.size D ≤ sizeConst q * (D.length + width D + 1) ^ 2 := by
  have h := List.sum_le_length_nsmul (D.map Fact.size) (sizeConst q * (width D + 1)) (fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact fact_size_le q hf hs)
  simp only [List.length_map, smul_eq_mul] at h
  unfold Problem.size
  refine le_trans h ?_
  have : D.length * (width D + 1) ≤ (D.length + width D + 1) ^ 2 := by nlinarith
  nlinarith

end Encoding

/-- **The encoding** of the instances of APPROX(q, Σ, ε) (see the module docstring): facts
and bit positions on `Fin (k + W)`, numbers written in binary, and an empty structure on
`Fin (size + 1)` for an instance with a fact that is not shaped by `q`. The declared size is
`Problem.size`. -/
def encoding : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ D := Fin (card q D)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool D {_} R x := encRel q D R fun i => (x i).val
  card_le := Encoding.linear_bound (c := 2) fun D => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, card]
    have := length_le_size D
    have := width_le_size D
    split <;> omega
  le_card := ⟨sizeConst q, 2, fun D => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, card]
    split
    · next hs => exact size_le_of_shaped q hs
    · have : 1 ≤ sizeConst q := by unfold sizeConst; omega
      have : Problem.size D + 1 + 1 ≤ (Problem.size D + 1 + 1) ^ 2 := by nlinarith
      nlinarith⟩

theorem encoding_size : (encoding q).size = Problem.size := rfl

/-! ## The well-formedness condition -/

section Semantics

variable {q} {A : Type} [(L q).Structure A]

/-- `le x y`, read on a structure. -/
def Le (x y : A) : Prop := RelMap (sLe q) ![x, y]
/-- `fact x`, read on a structure. -/
def IsFact (x : A) : Prop := RelMap (sFact q) ![x]
/-- `atom j x`, read on a structure. -/
def IsAtom (j : Fin q.q.length) (x : A) : Prop := RelMap (sAtom q j) ![x]
/-- `arg j t x y`, read on a structure. -/
def Arg (j : Fin q.q.length) (t : Fin (q.q.atom j).arity) (x y : A) : Prop :=
  RelMap (sArg q j t) ![x, y]
/-- `ann x y`, read on a structure. -/
def Ann (x y : A) : Prop := RelMap (sAnn q) ![x, y]

variable (q A) in
/-- The well-formedness condition, read on a structure: `le` is a linear order; the facts
come first; every fact uses exactly one relation symbol of `q`; the bits are those of facts
at bit positions; there is a bit position, and the last one is used by some number unless
it is the only one; some annotation is non-zero; and no two facts have the same relation
symbol and the same data values. -/
structure WF : Prop where
  refl : ∀ x : A, Le (q := q) x x
  trans : ∀ x y z : A, Le (q := q) x y → Le (q := q) y z → Le (q := q) x z
  antisymm : ∀ x y : A, Le (q := q) x y → Le (q := q) y x → x = y
  total : ∀ x y : A, Le (q := q) x y ∨ Le (q := q) y x
  factDown : ∀ x y : A, IsFact (q := q) y → Le (q := q) x y → IsFact (q := q) x
  atomFact : ∀ (j : Fin q.q.length) (x : A), IsAtom j x → IsFact (q := q) x
  factAtom : ∀ x : A, IsFact (q := q) x → ∃ j : Fin q.q.length, IsAtom j x
  atomUniq : ∀ (p : {p : Fin q.q.length × Fin q.q.length // p.1 ≠ p.2}) (x : A),
    ¬ (IsAtom p.1.1 x ∧ IsAtom p.1.2 x)
  argDom : ∀ (jt : Σ j : Fin q.q.length, Fin (q.q.atom j).arity) (x y : A),
    Arg jt.1 jt.2 x y → IsAtom jt.1 x ∧ ¬ IsFact (q := q) y
  annDom : ∀ x y : A, Ann (q := q) x y → IsFact (q := q) x ∧ ¬ IsFact (q := q) y
  somePos : ∃ y : A, ¬ IsFact (q := q) y
  topUsed : ∀ y : A, ¬ IsFact (q := q) y → (∀ z, Le (q := q) z y) →
    (∃ z, ¬ IsFact (q := q) z ∧ z ≠ y) →
      ∃ x, Ann (q := q) x y ∨ ∃ jt : Σ j : Fin q.q.length, Fin (q.q.atom j).arity,
        Arg jt.1 jt.2 x y
  someAnn : ∃ x y : A, Ann (q := q) x y
  noDup : ∀ x x' : A, IsFact (q := q) x → IsFact (q := q) x' → x ≠ x' →
    (∀ j : Fin q.q.length, IsAtom j x ↔ IsAtom j x') →
      ∃ y, ∃ jt : Σ j : Fin q.q.length, Fin (q.q.atom j).arity,
        ¬ (Arg jt.1 jt.2 x y ↔ Arg jt.1 jt.2 x' y)

end Semantics

section Formulas

variable {n : ℕ}

/-- The atomic formula `le(a, b)`. -/
def leF (a b : Fin n) : (L q).BoundedFormula Empty n := Relations.boundedFormula₂ (sLe q) &a &b
/-- The atomic formula `fact(a)`. -/
def factF (a : Fin n) : (L q).BoundedFormula Empty n := Relations.boundedFormula₁ (sFact q) &a
/-- The atomic formula `atom j (a)`. -/
def atomF (j : Fin q.q.length) (a : Fin n) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (sAtom q j) &a
/-- The atomic formula `arg j t (a, b)`. -/
def argF (jt : Σ j : Fin q.q.length, Fin (q.q.atom j).arity) (a b : Fin n) :
    (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₂ (sArg q jt.1 jt.2) &a &b
/-- The atomic formula `ann(a, b)`. -/
def annF (a b : Fin n) : (L q).BoundedFormula Empty n := Relations.boundedFormula₂ (sAnn q) &a &b

variable {q} {A : Type} [(L q).Structure A] (v : Empty → A) (xs : Fin n → A)

@[simp] theorem realize_leF (a b : Fin n) : (leF q a b).Realize v xs ↔ Le (q := q) (xs a) (xs b) := by
  simp [leF, Le]
@[simp] theorem realize_factF (a : Fin n) : (factF q a).Realize v xs ↔ IsFact (q := q) (xs a) := by
  simp [factF, IsFact]
@[simp] theorem realize_atomF (j) (a : Fin n) : (atomF q j a).Realize v xs ↔ IsAtom j (xs a) := by
  simp [atomF, IsAtom]
@[simp] theorem realize_argF (jt) (a b : Fin n) :
    (argF q jt a b).Realize v xs ↔ Arg jt.1 jt.2 (xs a) (xs b) := by
  simp [argF, Arg]
@[simp] theorem realize_annF (a b : Fin n) : (annF q a b).Realize v xs ↔ Ann (q := q) (xs a) (xs b) := by
  simp [annF, Ann]

end Formulas

/-- The conjuncts of the well-formedness sentence, in the order of the fields of `WF`. -/
noncomputable def wfConjuncts : List (L q).Sentence :=
  [ ∀' leF q 0 0,
    ∀' ∀' ∀' ((leF q 0 1 ⊓ leF q 1 2) ⟹ leF q 0 2),
    ∀' ∀' ((leF q 0 1 ⊓ leF q 1 0) ⟹ (&0 =' &1)),
    ∀' ∀' (leF q 0 1 ⊔ leF q 1 0),
    ∀' ∀' ((factF q 1 ⊓ leF q 0 1) ⟹ factF q 0),
    ∀' BoundedFormula.iInf (fun j => atomF q j 0 ⟹ factF q 0),
    ∀' (factF q 0 ⟹ BoundedFormula.iSup (fun j => atomF q j 0)),
    ∀' BoundedFormula.iInf (fun p : {p : Fin q.q.length × Fin q.q.length // p.1 ≠ p.2} =>
      ∼ (atomF q p.1.1 0 ⊓ atomF q p.1.2 0)),
    ∀' ∀' BoundedFormula.iInf (fun jt => argF q jt 0 1 ⟹ (atomF q jt.1 0 ⊓ ∼(factF q 1))),
    ∀' ∀' (annF q 0 1 ⟹ (factF q 0 ⊓ ∼(factF q 1))),
    ∃' ∼(factF q 0),
    ∀' (∼(factF q 0) ⟹ (∀' leF q 1 0) ⟹ (∃' (∼(factF q 1) ⊓ ∼ (&1 =' &0))) ⟹
      ∃' (annF q 1 0 ⊔ BoundedFormula.iSup (fun jt => argF q jt 1 0))),
    ∃' ∃' annF q 0 1,
    ∀' ∀' (factF q 0 ⟹ factF q 1 ⟹ ∼ (&0 =' &1) ⟹
      BoundedFormula.iInf (fun j => atomF q j 0 ⇔ atomF q j 1) ⟹
      ∃' BoundedFormula.iSup (fun jt => ∼ (argF q jt 0 2 ⇔ argF q jt 1 2))) ]

/-- **The well-formedness sentence**: the conjunction of `wfConjuncts`, read on structures as
`WF` (`realize_wfSentence`). The encodings of the well-formed instances
(`Problem.Instance.WellFormed`) satisfy it (`enc_wf`), and every finite nonempty structure
satisfying it is isomorphic to the encoding of the instance that `dec` reads from it
(`dec_total`, `dec_equiv`). -/
noncomputable def wfSentence : (L q).Sentence := (wfConjuncts q).foldr (· ⊓ ·) ⊤

/-- The structures satisfying the well-formedness sentence. -/
noncomputable def wellFormed : DecisionProblem (L q) := DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence {A : Type} [(L q).Structure A] :
    A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, wfConjuncts, List.foldr_cons, List.foldr_nil, Sentence.Realize,
    Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_top, and_true]
  simp only [Fin.snoc, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_iInf,
    BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual, realize_leF, realize_factF,
    realize_atomF, realize_argF, realize_annF]
  simp
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, fun j x hx => h6 x j hx, h7,
      fun p x ⟨ha, hb⟩ => h8 x p.1.1 p.1.2 p.2 ha hb, fun jt x y h => h9 x y jt h, h10, h11,
      fun y hy htop ⟨z, hz, hzy⟩ => by
        obtain ⟨x, hx⟩ := h12 y hy htop z hz hzy
        exact ⟨x, hx.imp id fun ⟨j, t, h⟩ => ⟨⟨j, t⟩, h⟩⟩,
      h13, fun x x' hx hx' hne hat => by
        obtain ⟨y, j, t, h⟩ := h14 x x' hx hx' hne hat
        exact ⟨y, ⟨j, t⟩, h⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    refine ⟨h1, h2, h3, h4, h5, fun x j hx => h6 j x hx, h7,
      fun x j j' hne ha hb => h8 ⟨(j, j'), hne⟩ x ⟨ha, hb⟩, fun x y jt h => h9 jt x y h, h10, h11,
      fun y hy htop z hz hzy => ?_, h13, fun x x' hx hx' hne hat => ?_⟩
    · obtain ⟨x, hx⟩ := h12 y hy htop ⟨z, hz, hzy⟩
      exact ⟨x, hx.imp id fun ⟨jt, h⟩ => ⟨jt.1, jt.2, h⟩⟩
    · obtain ⟨y, jt, h⟩ := h14 x x' hx hx' hne hat
      exact ⟨y, jt.1, jt.2, h⟩

/-! ## The problem on finite structures -/

/-- **The problem on finite structures**: the structures isomorphic to the encoding of a
yes-instance, that is, of a well-formed list of annotated facts on which the fixed solver of
APPROX(q, Σ, ε) returns `0`. -/
def problem : DecisionProblem (L q) where
  Holds A _ := ∃ D, Problem.IsYes q D ∧ Nonempty (A ≃[L q] (encoding q).Univ D)
  iso_invariant e :=
    ⟨fun ⟨D, h, ⟨g⟩⟩ => ⟨D, h, ⟨g.comp e.symm⟩⟩, fun ⟨D, h, ⟨g⟩⟩ => ⟨D, h, ⟨g.comp e⟩⟩⟩

/-! ## Binary numbers -/

/-- The number whose binary digits at the positions `0, …, w - 1` are `bits 0, …,
bits (w - 1)` (least significant first). -/
def ofBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | w + 1, bits => Nat.bit (bits 0) (ofBits w fun b => bits (b + 1))

theorem ofBits_lt (w : ℕ) (bits : ℕ → Bool) : ofBits w bits < 2 ^ w := by
  induction w generalizing bits with
  | zero => simp [ofBits]
  | succ w ih => exact Nat.bit_lt_two_pow_succ_iff.mpr (ih _)

theorem testBit_ofBits (w : ℕ) (bits : ℕ → Bool) (b : ℕ) :
    (ofBits w bits).testBit b = (decide (b < w) && bits b) := by
  induction w generalizing bits b with
  | zero => simp [ofBits]
  | succ w ih =>
    cases b with
    | zero => simp [ofBits]
    | succ b =>
      simp only [ofBits, Nat.testBit_bit_succ, ih]
      simp

theorem ofBits_eq {w n : ℕ} {bits : ℕ → Bool} (hn : n < 2 ^ w)
    (h : ∀ b < w, bits b = n.testBit b) : ofBits w bits = n := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_ofBits]
  by_cases hb : b < w
  · simp [hb, h b hb]
  · simp only [hb, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem testBit_size_sub_one {n : ℕ} (hn : n ≠ 0) : n.testBit (n.size - 1) = true := by
  have h1 : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
  · exact Nat.lt_size.mp (by omega)
  · rw [Nat.sub_add_cancel h1]; exact Nat.lt_size_self n

theorem lt_size_of_testBit {n b : ℕ} (h : n.testBit b = true) : b < n.size :=
  Nat.lt_size.mpr (Nat.ge_two_pow_of_testBit h)

/-! ## Self-join-freeness -/

theorem atom_mem (j : Fin q.q.length) : q.q.atom j ∈ q.q := List.get_mem _ _

theorem rel_inj {j j' : Fin q.q.length} (h : (q.q.atom j).rel = (q.q.atom j').rel) : j = j' := by
  have hn := q.selfJoinFree
  unfold Problem.Query.SelfJoinFree at hn
  have : (q.q.map Problem.Atom.rel)[j.val]'(by simp) = (q.q.map Problem.Atom.rel)[j'.val]'(by simp) := by
    simpa [Problem.Query.atom] using h
  exact Fin.ext ((hn.getElem_inj_iff).mp this)

theorem exists_atom_of_mem {a : Problem.Atom} (ha : a ∈ q.q) : ∃ j, q.q.atom j = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨⟨i, hi⟩, rfl⟩

theorem atom_eq_of_mem {a : Problem.Atom} (ha : a ∈ q.q) {j : Fin q.q.length}
    (h : a.rel = (q.q.atom j).rel) : q.q.atom j = a := by
  obtain ⟨j', rfl⟩ := exists_atom_of_mem q ha
  rw [rel_inj q h]

/-- For an instance shaped by `q`, the fact at a position uses the relation symbol of an atom
of `q`, with its arity. -/
theorem shaped_atom {D : Problem.Instance} (hs : Shaped q D) (i : ℕ) (hi : i < D.length) :
    ∃ j : Fin q.q.length, D[i].rel = (q.q.atom j).rel ∧ D[i].args.length = (q.q.atom j).arity := by
  obtain ⟨a, ha, hrel, harity⟩ := hs D[i] (List.getElem_mem hi)
  obtain ⟨j, rfl⟩ := exists_atom_of_mem q ha
  exact ⟨j, hrel.symm, harity⟩

theorem shaped_arity {D : Problem.Instance} (hs : Shaped q D) {i : ℕ} (hi : i < D.length)
    {j : Fin q.q.length} (h : D[i].rel = (q.q.atom j).rel) :
    D[i].args.length = (q.q.atom j).arity := by
  obtain ⟨j', h', ha⟩ := shaped_atom q hs i hi
  rw [rel_inj q (h.symm.trans h')]
  exact ha

/-! ## Reading an instance back from a table of relations -/

/-- A table of relations of the vocabulary, on tuples of natural numbers. -/
abbrev Raw : Type := ∀ {m : ℕ}, Rel q m → (Fin m → ℕ) → Bool

/-- The fact read at the element `x` of a table on `n` elements whose first `k` elements are
the facts: the atom of `q` whose relation symbol the fact uses, and the numbers written on the
`n - k` bit positions. -/
def readFact (n k : ℕ) (r : Raw q) (x : ℕ) : Problem.Fact :=
  match (List.finRange q.q.length).find? (fun j => r (Rel.atom j) ![x]) with
  | some j =>
    { rel := (q.q.atom j).rel
      args := List.ofFn fun t : Fin (q.q.atom j).arity =>
        ofBits (n - k) fun b => r (Rel.arg j t) ![x, k + b]
      ann := ofBits (n - k) fun b => r Rel.ann ![x, k + b] }
  | none => ⟨0, [], 0⟩

/-- The number of facts of a table on `n` elements. -/
def numFacts (n : ℕ) (r : Raw q) : ℕ := ((List.range n).filter fun x => r Rel.fact ![x]).length

theorem numFacts_eq_countP (n : ℕ) (r : Raw q) :
    numFacts q n r = (List.range n).countP fun x => r Rel.fact ![x] :=
  (List.countP_eq_length_filter).symm

/-- The instance read from a table on `n` elements: its facts, in the order of the
elements. -/
def readRaw (n : ℕ) (r : Raw q) : Problem.Instance :=
  (List.range (numFacts q n r)).map (readFact q n (numFacts q n r) r)

theorem length_readRaw (n : ℕ) (r : Raw q) : (readRaw q n r).length = numFacts q n r := by
  simp [readRaw]

theorem getElem_readRaw (n : ℕ) (r : Raw q) (i : ℕ) (hi : i < (readRaw q n r).length) :
    (readRaw q n r)[i] = readFact q n (numFacts q n r) r i := by
  simp [readRaw]

theorem countP_lt (a n : ℕ) : (List.range n).countP (fun x => decide (x < a)) = min a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < a <;> simp [h] <;> omega

theorem readFact_of_find {n k : ℕ} {r : Raw q} {x : ℕ} {j : Fin q.q.length}
    (h : (List.finRange q.q.length).find? (fun j => r (Rel.atom j) ![x]) = some j) :
    readFact q n k r x =
      { rel := (q.q.atom j).rel
        args := List.ofFn fun t : Fin (q.q.atom j).arity =>
          ofBits (n - k) fun b => r (Rel.arg j t) ![x, k + b]
        ann := ofBits (n - k) fun b => r Rel.ann ![x, k + b] } := by
  unfold readFact
  rw [h]

theorem find_atom_shaped {D : Problem.Instance} (hs : Shaped q D) {i : ℕ} (hi : i < D.length) :
    ∃ j, (List.finRange q.q.length).find? (fun j => shapedRel q D (Rel.atom j) ![i]) = some j ∧
      D[i].rel = (q.q.atom j).rel := by
  obtain ⟨j, hj, -⟩ := shaped_atom q hs i hi
  cases hf : (List.finRange q.q.length).find? (fun j => shapedRel q D (Rel.atom j) ![i]) with
  | none =>
    have := List.find?_eq_none.mp hf j (List.mem_finRange j)
    simp [shapedRel, hi, hj] at this
  | some j' =>
    have := List.find?_some hf
    simp only [shapedRel, Matrix.cons_val_zero, List.getElem?_eq_getElem hi, Option.any_some,
      decide_eq_true_eq] at this
    exact ⟨j', rfl, this⟩

/-- Reading the table of the encoding of an instance shaped by `q` gives the instance back. -/
theorem readRaw_shapedRel {D : Problem.Instance} (hs : Shaped q D) :
    readRaw q (D.length + width D) (shapedRel q D) = D := by
  have hk : numFacts q (D.length + width D) (shapedRel q D) = D.length := by
    rw [numFacts_eq_countP]
    rw [show (fun x => shapedRel q D Rel.fact ![x]) = (fun x => decide (x < D.length)) from
      funext fun x => rfl, countP_lt]
    omega
  apply List.ext_getElem
  · rw [length_readRaw, hk]
  intro i h1 h2
  rw [getElem_readRaw, hk]
  obtain ⟨j, hfind, hrel⟩ := find_atom_shaped q hs h2
  rw [readFact_of_find q hfind, Nat.add_sub_cancel_left]
  have hW : ∀ n ∈ nums D[i], n < 2 ^ width D := fun n hn =>
    lt_two_pow_width (mem_nums_flatMap (List.getElem_mem h2) hn)
  rcases hD : D[i] with ⟨rel, args, ann⟩
  rw [hD] at hrel hW
  simp only at hrel
  have harity := shaped_arity q hs h2 (j := j) (by rw [hD]; exact hrel)
  rw [hD] at harity
  simp only at harity
  simp only [Problem.Fact.mk.injEq]
  refine ⟨hrel.symm, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [harity]
    intro t ht1 ht2
    simp only [List.getElem_ofFn]
    apply ofBits_eq (hW _ (List.mem_cons_of_mem _ (List.getElem_mem ht2)))
    intro b hb
    simp [shapedRel, h2, hD, hb, hrel, List.getElem?_eq_getElem ht2]
  · apply ofBits_eq (hW _ List.mem_cons_self)
    intro b hb
    simp [shapedRel, h2, hD, hb]

/-! ## The encoded structures -/

/-- The structure of the encoding of an instance, on `Fin (card q D)`. -/
abbrev encStr (D : Problem.Instance) : (L q).Structure (Fin (card q D)) := (encoding q).str D

theorem card_of_shaped {D : Problem.Instance} (hs : Shaped q D) :
    card q D = D.length + width D := by simp [card, hs]

theorem enc_relMap {D : Problem.Instance} (hs : Shaped q D) {m : ℕ} (R : Rel q m)
    (x : Fin m → Fin (card q D)) :
    @RelMap (L q) _ (encStr q D) m R x ↔ shapedRel q D R (fun i => (x i).val) = true := by
  change encRel q D R _ = true ↔ _
  simp [encRel, hs]

theorem enc_relMap_unshaped {D : Problem.Instance} (hs : ¬ Shaped q D) {m : ℕ} (R : Rel q m)
    (x : Fin m → Fin (card q D)) : ¬ @RelMap (L q) _ (encStr q D) m R x := by
  change ¬ encRel q D R _ = true
  simp [encRel, hs]

section ShapedRel

variable {D : Problem.Instance} (xs : Fin 2 → ℕ) (x : Fin 1 → ℕ)

theorem shapedRel_le_iff :
    shapedRel q D Rel.le xs = true ↔ xs 0 ≤ xs 1 ∧ xs 1 < D.length + width D := by
  simp [shapedRel]

theorem shapedRel_fact_iff : shapedRel q D Rel.fact x = true ↔ x 0 < D.length := by
  simp [shapedRel]

theorem shapedRel_atom_iff (j : Fin q.q.length) :
    shapedRel q D (Rel.atom j) x = true ↔
      ∃ h : x 0 < D.length, D[x 0].rel = (q.q.atom j).rel := by
  simp only [shapedRel]
  by_cases h : x 0 < D.length
  · simp [h]
  · simp [h]

theorem shapedRel_arg_iff (j : Fin q.q.length) (t : Fin (q.q.atom j).arity) :
    shapedRel q D (Rel.arg j t) xs = true ↔
      D.length ≤ xs 1 ∧ xs 1 < D.length + width D ∧ ∃ h : xs 0 < D.length,
        D[xs 0].rel = (q.q.atom j).rel ∧
          ((D[xs 0].args[t.val]?).getD 0).testBit (xs 1 - D.length) = true := by
  simp only [shapedRel]
  by_cases h : xs 0 < D.length
  · simp [h, and_assoc]
  · simp [h]

theorem shapedRel_ann_iff :
    shapedRel q D Rel.ann xs = true ↔
      D.length ≤ xs 1 ∧ xs 1 < D.length + width D ∧ ∃ h : xs 0 < D.length,
        D[xs 0].ann.testBit (xs 1 - D.length) = true := by
  simp only [shapedRel]
  by_cases h : xs 0 < D.length
  · simp [h, and_assoc]
  · simp [h]

end ShapedRel

/-- Every relation of `shapedRel` is empty outside `Fin (k + W)`. -/
theorem shapedRel_support {D : Problem.Instance} {m : ℕ} (R : Rel q m) (xs : Fin m → ℕ)
    (h : shapedRel q D R xs = true) : ∀ i, xs i < D.length + width D := by
  have hW := one_le_width D
  cases R with
  | le =>
    simp only [shapedRel, decide_eq_true_eq] at h
    intro i; fin_cases i <;> simp <;> omega
  | fact =>
    simp only [shapedRel, decide_eq_true_eq] at h
    intro i; fin_cases i; simp; omega
  | atom j =>
    simp only [shapedRel] at h
    have : xs 0 < D.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    intro i; fin_cases i; simp; omega
  | arg j t =>
    simp only [shapedRel, Bool.and_eq_true, decide_eq_true_eq] at h
    have : xs 0 < D.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    intro i; fin_cases i <;> simp <;> omega
  | ann =>
    simp only [shapedRel, Bool.and_eq_true, decide_eq_true_eq] at h
    have : xs 0 < D.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    intro i; fin_cases i <;> simp <;> omega

/-- **The encoding is injective up to isomorphism**: an instance whose encoding is isomorphic
to that of an instance shaped by `q` is that instance. -/
theorem enc_inj {D D' : Problem.Instance} (hs' : Shaped q D')
    (e : @Language.Equiv (L q) (Fin (card q D)) (Fin (card q D')) (encStr q D) (encStr q D')) :
    D = D' := by
  let _ := encStr q D
  let _ := encStr q D'
  have hN' := card_of_shaped q hs'
  have hW' := one_le_width D'
  by_cases hs : Shaped q D
  swap
  · exfalso
    let y : Fin (card q D') := ⟨0, by omega⟩
    have h := e.map_rel (sLe q) ![e.symm y, e.symm y]
    have h1 : @RelMap (L q) _ (encStr q D') 2 (sLe q) (e ∘ ![e.symm y, e.symm y]) := by
      have : (e ∘ ![e.symm y, e.symm y]) = ![y, y] := by
        funext i; fin_cases i <;> simp [Language.Equiv.apply_symm_apply]
      rw [this, enc_relMap q hs']
      simp [shapedRel, y]; omega
    exact enc_relMap_unshaped q hs _ _ (h.mp h1)
  have hN := card_of_shaped q hs
  have hle : ∀ a b : Fin (card q D), e a ≤ e b ↔ a ≤ b := by
    intro a b
    have h := e.map_rel (sLe q) ![a, b]
    have h1 : (e ∘ ![a, b]) = ![e a, e b] := by funext i; fin_cases i <;> simp
    rw [h1] at h
    change @RelMap (L q) _ (encStr q D') 2 (sLe q) _ ↔ @RelMap (L q) _ (encStr q D) 2 (sLe q) _ at h
    rw [enc_relMap q hs', enc_relMap q hs] at h
    rw [shapedRel_le_iff, shapedRel_le_iff] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have := (e b).isLt
    have := b.isLt
    rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
    constructor
    · intro h'; exact (h.mp ⟨h', by omega⟩).1
    · intro h'; exact (h.mpr ⟨h', by omega⟩).1
  let o : Fin (card q D) ≃o Fin (card q D') :=
    { toEquiv := e.toEquiv, map_rel_iff' := fun {a b} => hle a b }
  have hval : ∀ a : Fin (card q D), (e a : ℕ) = a := fun a => Fin.coe_orderIso_apply o a
  have hcard : card q D = card q D' := by
    simpa using Fintype.card_congr e.toEquiv
  have hrel : ∀ (m : ℕ) (R : Rel q m) (xs : Fin m → ℕ), shapedRel q D R xs = shapedRel q D' R xs := by
    intro m R xs
    by_cases h : ∀ i, xs i < card q D
    · let x : Fin m → Fin (card q D) := fun i => ⟨xs i, h i⟩
      have h1 := e.map_rel R x
      change @RelMap (L q) _ (encStr q D') m R _ ↔ @RelMap (L q) _ (encStr q D) m R _ at h1
      rw [enc_relMap q hs', enc_relMap q hs] at h1
      simp only [Function.comp_apply, hval, x] at h1
      exact Bool.eq_iff_iff.mpr h1.symm
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Bool.eq_iff_iff]
      constructor
      · intro h1; have := shapedRel_support q R xs h1 i; omega
      · intro h1; have := shapedRel_support q R xs h1 i; omega
  have hfun : (@shapedRel q D) = (@shapedRel q D') := by
    funext m R xs; exact hrel m R xs
  rw [← readRaw_shapedRel q hs, ← readRaw_shapedRel q hs', ← hN, ← hN', hcard]
  exact congrArg (readRaw q (card q D')) hfun

theorem eq_of_testBit_lt {a a' W : ℕ} (ha : a < 2 ^ W) (ha' : a' < 2 ^ W)
    (h : ∀ b < W, a.testBit b = a'.testBit b) : a = a' := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W
  · exact h b hb
  · have hle : 2 ^ W ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

section EncodedWF

variable {q} {D : Problem.Instance} (hs : Shaped q D)
include hs

theorem enc_Le (x y : Fin (card q D)) : @Le q _ (encStr q D) x y ↔ x ≤ y := by
  unfold Le
  rw [enc_relMap q hs, shapedRel_le_iff]
  have : y.val < D.length + width D := lt_of_lt_of_eq y.isLt (card_of_shaped q hs)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.le_iff_val_le_val]
  omega

theorem enc_IsFact (x : Fin (card q D)) : @IsFact q _ (encStr q D) x ↔ x.val < D.length := by
  unfold IsFact
  rw [enc_relMap q hs, shapedRel_fact_iff]
  simp

theorem enc_IsAtom (j : Fin q.q.length) (x : Fin (card q D)) :
    @IsAtom q _ (encStr q D) j x ↔ ∃ h : x.val < D.length, D[x.val].rel = (q.q.atom j).rel := by
  unfold IsAtom
  rw [enc_relMap q hs, shapedRel_atom_iff]
  simp

theorem enc_Arg (j : Fin q.q.length) (t : Fin (q.q.atom j).arity) (x y : Fin (card q D)) :
    @Arg q _ (encStr q D) j t x y ↔ D.length ≤ y.val ∧ ∃ h : x.val < D.length,
      D[x.val].rel = (q.q.atom j).rel ∧
        ((D[x.val].args[t.val]?).getD 0).testBit (y.val - D.length) = true := by
  unfold Arg
  rw [enc_relMap q hs, shapedRel_arg_iff]
  have : y.val < D.length + width D := lt_of_lt_of_eq y.isLt (card_of_shaped q hs)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, this, h3⟩

theorem enc_Ann (x y : Fin (card q D)) :
    @Ann q _ (encStr q D) x y ↔ D.length ≤ y.val ∧ ∃ h : x.val < D.length,
      D[x.val].ann.testBit (y.val - D.length) = true := by
  unfold Ann
  rw [enc_relMap q hs, shapedRel_ann_iff]
  have : y.val < D.length + width D := lt_of_lt_of_eq y.isLt (card_of_shaped q hs)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, this, h3⟩

end EncodedWF

/-- The encoding of a well-formed instance satisfies the well-formedness condition. -/
theorem enc_wf {D : Problem.Instance} (hD : D.WellFormed q.q) :
    @WF q (Fin (card q D)) (encStr q D) := by
  let _ := encStr q D
  have hs : Shaped q D := hD.1
  have hN := card_of_shaped q hs
  have hW := one_le_width D
  have hLe := enc_Le hs
  have hF := enc_IsFact hs
  have hA := enc_IsAtom hs
  have hArg := enc_Arg hs
  have hAnn := enc_Ann hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hLe]
  · intro x y z; rw [hLe, hLe, hLe]; exact le_trans
  · intro x y; rw [hLe, hLe]; exact le_antisymm
  · intro x y; rw [hLe, hLe]; exact le_total x y
  · intro x y; rw [hF, hF, hLe, Fin.le_iff_val_le_val]; omega
  · intro j x; rw [hA, hF]; exact fun ⟨h, _⟩ => h
  · intro x; rw [hF]; intro hx
    obtain ⟨j, hj, -⟩ := shaped_atom q hs x hx
    exact ⟨j, (hA j x).mpr ⟨hx, hj⟩⟩
  · rintro ⟨⟨j, j'⟩, hne⟩ x ⟨h1, h2⟩
    rw [hA] at h1 h2
    obtain ⟨hx, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    exact hne (rel_inj q (h1.symm.trans h2))
  · rintro ⟨j, t⟩ x y h
    rw [hArg] at h
    obtain ⟨hy, hx, hrel, -⟩ := h
    rw [hA, hF]
    exact ⟨⟨hx, hrel⟩, by omega⟩
  · intro x y h
    rw [hAnn] at h
    obtain ⟨hy, hx, -⟩ := h
    rw [hF, hF]
    exact ⟨hx, by omega⟩
  · refine ⟨⟨D.length, by omega⟩, ?_⟩
    rw [hF]; simp
  · intro y hy htop ⟨z, hz, hzy⟩
    rw [hF] at hy hz
    have hytop : y.val = card q D - 1 := by
      have := htop ⟨card q D - 1, by omega⟩
      rw [hLe] at this
      have h' : card q D - 1 ≤ y.val := this
      have := y.isLt
      omega
    have hzy' : z.val ≠ y.val := fun h => hzy (Fin.ext h)
    have hz' := z.isLt
    have hW2 : 2 ≤ width D := by omega
    rcases width_cases D with h1 | ⟨n, hn, hsize⟩
    · omega
    obtain ⟨f, hf, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have hn0 : n ≠ 0 := by rintro rfl; simp at hsize; omega
    have hbit := testBit_size_sub_one hn0
    rw [hsize] at hbit
    have hyb : y.val - D.length = width D - 1 := by omega
    refine ⟨⟨i, by omega⟩, ?_⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · left
      rw [hAnn]
      exact ⟨by omega, hi, by rw [hyb]; exact hbit⟩
    · right
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hn
      obtain ⟨j, hj, harity⟩ := shaped_atom q hs i hi
      refine ⟨⟨j, ⟨t, by omega⟩⟩, ?_⟩
      rw [hArg]
      refine ⟨by omega, hi, hj, ?_⟩
      simp only
      rw [List.getElem?_eq_getElem ht, Option.getD_some, hyb]
      exact hbit
  · obtain ⟨f, hf, hann⟩ := hD.2.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have hsz : Nat.size D[i].ann ≤ width D :=
      size_le_width (mem_nums_flatMap hf List.mem_cons_self)
    have hpos : 0 < Nat.size D[i].ann := Nat.size_pos.mpr (Nat.pos_of_ne_zero hann)
    refine ⟨⟨i, by omega⟩, ⟨D.length + (Nat.size D[i].ann - 1), by omega⟩, ?_⟩
    rw [hAnn]
    refine ⟨by simp, hi, ?_⟩
    simp only [Nat.add_sub_cancel_left]
    exact testBit_size_sub_one hann
  · intro x x' hx hx' hne hat
    by_contra hcon
    have hall : ∀ y (jt : Σ j : Fin q.q.length, Fin (q.q.atom j).arity),
        (Arg jt.1 jt.2 x y ↔ Arg jt.1 jt.2 x' y) := by
      intro y jt
      by_contra h
      exact hcon ⟨y, jt, h⟩
    rw [hF] at hx hx'
    obtain ⟨j, hj, harity⟩ := shaped_atom q hs x hx
    have hj' : D[x'.val].rel = (q.q.atom j).rel := by
      obtain ⟨_, h⟩ := (hA j x').mp ((hat j).mp ((hA j x).mpr ⟨hx, hj⟩))
      exact h
    have harity' := shaped_arity q hs hx' hj'
    have hargs : D[x.val].args = D[x'.val].args := by
      apply List.ext_getElem (by rw [harity, harity'])
      intro t ht ht'
      apply eq_of_testBit_lt (W := width D)
      · exact lt_two_pow_width (mem_nums_flatMap (List.getElem_mem hx)
          (List.mem_cons_of_mem _ (List.getElem_mem ht)))
      · exact lt_two_pow_width (mem_nums_flatMap (List.getElem_mem hx')
          (List.mem_cons_of_mem _ (List.getElem_mem ht')))
      intro b hb
      have h := hall ⟨D.length + b, by omega⟩ ⟨j, ⟨t, by omega⟩⟩
      simp only at h
      rw [hArg, hArg] at h
      simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem ht,
        List.getElem?_eq_getElem ht', Option.getD_some] at h
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h1; exact (h.mp ⟨by omega, hx, hj, h1⟩).2.2.2
      · intro h1; exact (h.mpr ⟨by omega, hx', hj', h1⟩).2.2.2
    have hnd := hD.2.1
    have : (D.map fun f : Problem.Fact => (f.rel, f.args))[x.val]'(by simpa using hx) =
        (D.map fun f : Problem.Fact => (f.rel, f.args))[x'.val]'(by simpa using hx') := by
      simp only [List.getElem_map, hj, hj', hargs]
    exact hne (Fin.ext ((hnd.getElem_inj_iff).mp this))

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is well formed
and a yes-instance of `problem q`. -/
theorem faithful : (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro D
  constructor
  · intro h
    refine ⟨?_, D, h, ⟨Language.Equiv.refl (L q) _⟩⟩
    exact (realize_wfSentence q).mpr (enc_wf q h.1)
  · rintro ⟨-, D', h', ⟨e⟩⟩
    rw [enc_inj q h'.1.1 e]
    exact h'

/-! ## The decoder -/

section Rank

variable {n : ℕ} (r : Fin n → Fin n → Bool)

/-- `r` is (the characteristic function of) a linear order. -/
def IsLinB : Prop :=
  ∀ x y z : Fin n, r x x = true ∧ (r x y = true → r y z = true → r x z = true) ∧
    (r x y = true → r y x = true → x = y) ∧ (r x y = true ∨ r y x = true)

instance : Decidable (IsLinB r) := by unfold IsLinB; infer_instance

/-- The rank of an element for `r`: the number of elements strictly below it. -/
def rankB (x : Fin n) : ℕ := (Finset.univ.filter fun y => r y x = true ∧ y ≠ x).card

variable {r}

theorem rankB_lt_rankB (hr : IsLinB r) {x y : Fin n} (hxy : r x y = true) (hne : x ≠ y) :
    rankB r x < rankB r y := by
  unfold rankB
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, by simp [hxy, hne], by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨(hr z x y).2.1 hz.1 hxy, fun hzy => ?_⟩
    subst hzy
    exact hz.2 ((hr z x x).2.2.1 hz.1 hxy)

theorem rankB_lt (x : Fin n) : rankB r x < n := by
  unfold rankB
  calc (Finset.univ.filter fun y => r y x = true ∧ y ≠ x).card
      < (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨x, Finset.mem_univ _, by simp⟩
    _ = n := by simp

theorem r_iff_rankB_le (hr : IsLinB r) (x y : Fin n) : r x y = true ↔ rankB r x ≤ rankB r y := by
  constructor
  · intro h
    by_cases hxy : x = y
    · rw [hxy]
    · exact (rankB_lt_rankB hr h hxy).le
  · intro h
    by_contra hc
    have hyx : r y x = true := ((hr x y y).2.2.2).resolve_left hc
    have hne : y ≠ x := by rintro rfl; exact hc ((hr y y y).1)
    have := rankB_lt_rankB hr hyx hne
    omega

theorem rankB_injective (hr : IsLinB r) : Function.Injective (rankB r) := by
  intro x y h
  by_contra hne
  rcases (hr x y y).2.2.2 with hxy | hyx
  · have := rankB_lt_rankB hr hxy hne; omega
  · have := rankB_lt_rankB hr hyx (Ne.symm hne); omega

/-- The rank, as an element of `Fin n`. -/
def rankFin (x : Fin n) : Fin n := ⟨rankB r x, rankB_lt x⟩

theorem rankFin_bijective (hr : IsLinB r) : Function.Bijective (rankFin (r := r)) := by
  have hinj : Function.Injective (rankFin (r := r)) := fun x y h =>
    rankB_injective hr (congrArg Fin.val h)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The element of rank `i`, as a computation (`i` itself if there is none). -/
def unrankB (r : Fin n → Fin n → Bool) (i : Fin n) : Fin n :=
  ((List.finRange n).find? fun x => rankB r x == i.val).getD i

theorem rankB_unrankB (hr : IsLinB r) (i : Fin n) : rankB r (unrankB r i) = i.val := by
  obtain ⟨x, hx⟩ := (rankFin_bijective hr).2 i
  unfold unrankB
  cases hf : (List.finRange n).find? (fun x => rankB r x == i.val) with
  | none =>
    have := List.find?_eq_none.mp hf x (List.mem_finRange x)
    simp only [beq_iff_eq] at this
    exact absurd (congrArg Fin.val hx) this
  | some y =>
    have := List.find?_some hf
    simpa using this

theorem unrankB_rankFin (hr : IsLinB r) (x : Fin n) : unrankB r (rankFin (r := r) x) = x :=
  rankB_injective hr (by rw [rankB_unrankB hr]; rfl)

end Rank

section Decoder

variable (S : FinPresentation (L q))

/-- The order of a presentation, as a computation. -/
def leB (x y : Fin S.card) : Bool := S.relBool (sLe q) ![x, y]

/-- The presentation `S` with its elements renumbered by their rank for `le` (when `le` is a
linear order): the element of rank `i` becomes `i`. -/
def sortPres : FinPresentation (L q) where
  card := S.card
  relBool R x := S.relBool R fun i => unrankB (leB q S) (x i)

/-- The table of relations of a presentation, on tuples of natural numbers: a number `x` stands
for the element `x % S.card` (so the elements of `Fin S.card` stand for themselves); the table
is empty when the presentation has no element. -/
def rawOf : Raw q := fun R xs =>
  if h : 0 < S.card then S.relBool R (fun i => ⟨xs i % S.card, Nat.mod_lt _ h⟩) else false

/-- The presentation `S` is literally the encoding of `D`: same number of elements, same
relations. -/
def MatchesSym (D : Problem.Instance) : Prop :=
  S.card = card q D ∧
  (∀ x y : Fin S.card, S.relBool (sLe q) ![x, y] = encRel q D Rel.le ![x.val, y.val]) ∧
  (∀ x : Fin S.card, S.relBool (sFact q) ![x] = encRel q D Rel.fact ![x.val]) ∧
  (∀ (j : Fin q.q.length) (x : Fin S.card),
    S.relBool (sAtom q j) ![x] = encRel q D (Rel.atom j) ![x.val]) ∧
  (∀ (j : Fin q.q.length) (t : Fin (q.q.atom j).arity) (x y : Fin S.card),
    S.relBool (sArg q j t) ![x, y] = encRel q D (Rel.arg j t) ![x.val, y.val]) ∧
  (∀ x y : Fin S.card, S.relBool (sAnn q) ![x, y] = encRel q D Rel.ann ![x.val, y.val])

instance (D : Problem.Instance) : Decidable (MatchesSym q S D) := by
  unfold MatchesSym; infer_instance

/-- **The decoder**: if the order of the presentation is linear, renumber the elements by
rank, read the instance off the renumbered table, and return it if the renumbered
presentation is exactly its encoding; otherwise return nothing. -/
def dec : Option Problem.Instance :=
  if IsLinB (leB q S) then
    if MatchesSym q (sortPres q S) (readRaw q S.card (rawOf q (sortPres q S))) then
      some (readRaw q S.card (rawOf q (sortPres q S)))
    else none
  else none

end Decoder

theorem encRel_of_shaped {D : Problem.Instance} (hs : Shaped q D) {m : ℕ} (R : Rel q m)
    (xs : Fin m → ℕ) : encRel q D R xs = shapedRel q D R xs := by
  simp [encRel, hs]

theorem vec1_eta {α : Type} (x : Fin 1 → α) : x = ![x 0] := by
  funext i; fin_cases i; rfl

theorem vec2_eta {α : Type} (x : Fin 2 → α) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

/-- A presentation that is literally the encoding of `D` agrees with it on every relation. -/
theorem relBool_of_matches {T : FinPresentation (L q)} {D : Problem.Instance}
    (h : MatchesSym q T D) {m : ℕ} (R : Rel q m) (x : Fin m → Fin T.card) :
    T.relBool R x = encRel q D R (fun i => (x i).val) := by
  obtain ⟨-, hle, hfact, hatom, harg, hann⟩ := h
  cases R with
  | le => rw [vec2_eta x]; exact hle _ _
  | fact => rw [vec1_eta x]; exact hfact _
  | atom j => rw [vec1_eta x]; exact hatom j _
  | arg j t => rw [vec2_eta x]; exact harg j t _ _
  | ann => rw [vec2_eta x]; exact hann _ _

/-- A presentation that is literally the encoding of `D` is isomorphic to it. -/
theorem equiv_of_matches {T : FinPresentation (L q)} {D : Problem.Instance}
    (h : MatchesSym q T D) :
    Nonempty (@Language.Equiv (L q) (Fin T.card) (Fin (card q D)) (FinPresentation.str T)
      (encStr q D)) := by
  let _ := encStr q D
  refine ⟨{ toEquiv := finCongr h.1
            map_fun' := fun {_} f => isEmptyElim f
            map_rel' := fun {_} R x => ?_ }⟩
  change encRel q D R _ = true ↔ T.relBool R x = true
  rw [relBool_of_matches q h R x]
  rfl

/-- Renumbering by rank is an isomorphism, when the order is linear. -/
theorem sortPres_equiv (S : FinPresentation (L q)) (hr : IsLinB (leB q S)) :
    Nonempty (@Language.Equiv (L q) (Fin (sortPres q S).card) (Fin S.card)
      (FinPresentation.str (sortPres q S)) (FinPresentation.str S)) :=
  ⟨{ toFun := unrankB (leB q S)
     invFun := rankFin (r := leB q S)
     left_inv := fun i => Fin.ext (rankB_unrankB hr i)
     right_inv := unrankB_rankFin hr
     map_fun' := fun {_} f => isEmptyElim f
     map_rel' := fun {_} _ _ => Iff.rfl }⟩

/-- After the renumbering, the order is that of `Fin`. -/
theorem sortPres_le (S : FinPresentation (L q)) (hr : IsLinB (leB q S))
    (x y : Fin (sortPres q S).card) :
    (sortPres q S).relBool (sLe q) ![x, y] = true ↔ x ≤ y := by
  have : (sortPres q S).relBool (sLe q) ![x, y] =
      leB q S (unrankB (leB q S) x) (unrankB (leB q S) y) := by
    change S.relBool (sLe q) _ = S.relBool (sLe q) _
    congr 1
    funext i; fin_cases i <;> rfl
  have h1 := rankB_unrankB hr x
  have h2 := rankB_unrankB hr y
  rw [this, r_iff_rankB_le hr, Fin.le_iff_val_le_val]
  omega

section Sorted

variable {q} (T : FinPresentation (L q))

theorem rawOf_one (R : Rel q 1) (x : Fin T.card) : rawOf q T R ![x.val] = T.relBool R ![x] := by
  unfold rawOf
  split
  case isFalse h => exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) h
  congr 1; funext i; fin_cases i; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem rawOf_two (R : Rel q 2) (x y : Fin T.card) :
    rawOf q T R ![x.val, y.val] = T.relBool R ![x, y] := by
  unfold rawOf
  split
  case isFalse h => exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) h
  congr 1; funext i; fin_cases i
  · exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt y.isLt)

theorem countP_down (p : ℕ → Bool) (n : ℕ)
    (hp : ∀ x y, y < n → p y = true → x ≤ y → p x = true) :
    (List.range n).countP p ≤ n ∧ ∀ x < n, (p x = true ↔ x < (List.range n).countP p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun x y hy => hp x y (by omega))
    rw [List.range_succ, List.countP_append]
    by_cases hn : p n = true
    · have hall : ∀ x < n, p x = true := fun x hx => hp x n (by omega) hn hx.le
      have hc : (List.range n).countP p = n := by
        apply le_antisymm ih1
        by_contra hlt
        have := (ih2 ((List.range n).countP p) (by omega)).mp (hall _ (by omega))
        omega
      simp only [List.countP_cons, List.countP_nil, hn, ite_true, hc]
      refine ⟨le_rfl, fun x hx => ?_⟩
      by_cases hxn : x < n
      · simp [hall x hxn]; omega
      · have : x = n := by omega
        subst this; simp [hn]
    · simp only [List.countP_cons, List.countP_nil, hn]
      refine ⟨by simp; omega, fun x hx => ?_⟩
      by_cases hxn : x < n
      · simpa using ih2 x hxn
      · have : x = n := by omega
        subst this; simp [hn]; omega

variable (hwf : @WF q (Fin T.card) (FinPresentation.str T))
include hwf

theorem pres_atom_unique {x : Fin T.card} {j j' : Fin q.q.length} (h : IsAtom j x)
    (h' : IsAtom j' x) : j = j' := by
  by_contra hne
  exact hwf.atomUniq ⟨(j, j'), hne⟩ x ⟨h, h'⟩

theorem pres_find_atom (x : Fin T.card) (hx : IsFact (q := q) x) :
    ∃ j0, (List.finRange q.q.length).find? (fun j => rawOf q T (Rel.atom j) ![x.val]) = some j0 ∧
      IsAtom j0 x := by
  obtain ⟨j, hj⟩ := hwf.factAtom x hx
  cases hf : (List.finRange q.q.length).find? (fun j => rawOf q T (Rel.atom j) ![x.val]) with
  | none =>
    have := List.find?_eq_none.mp hf j (List.mem_finRange j)
    rw [rawOf_one] at this
    exact absurd hj this
  | some j0 =>
    have := List.find?_some hf
    rw [rawOf_one] at this
    exact ⟨j0, rfl, this⟩

variable (hle : ∀ x y : Fin T.card, T.relBool (sLe q) ![x, y] = true ↔ x ≤ y)
include hle

theorem pres_fact_iff :
    numFacts q T.card (rawOf q T) ≤ T.card ∧
      ∀ x : Fin T.card, IsFact (q := q) x ↔ x.val < numFacts q T.card (rawOf q T) := by
  rw [numFacts_eq_countP]
  have hp : ∀ x y, y < T.card → rawOf q T Rel.fact ![y] = true → x ≤ y →
      rawOf q T Rel.fact ![x] = true := by
    intro x y hy h hxy
    have hy' := rawOf_one T Rel.fact ⟨y, hy⟩
    simp only at hy'
    rw [hy'] at h
    have hx' := rawOf_one T Rel.fact ⟨x, by omega⟩
    simp only at hx'
    rw [hx']
    exact hwf.factDown ⟨x, by omega⟩ ⟨y, hy⟩ h ((hle _ _).mpr (by simpa using hxy))
  obtain ⟨h1, h2⟩ := countP_down _ T.card hp
  refine ⟨h1, fun x => ?_⟩
  have := h2 x.val x.isLt
  rw [rawOf_one] at this
  exact this

theorem pres_numFacts_lt : numFacts q T.card (rawOf q T) < T.card := by
  obtain ⟨y, hy⟩ := hwf.somePos
  have h := (pres_fact_iff T hwf hle).2 y
  have := y.isLt
  by_contra hc
  exact hy (h.mpr (by omega))

theorem pres_find_of_lt (x : Fin T.card) (hx : x.val < numFacts q T.card (rawOf q T)) :
    ∃ j0, (List.finRange q.q.length).find? (fun j => rawOf q T (Rel.atom j) ![x.val]) = some j0 ∧
      IsAtom j0 x :=
  pres_find_atom T hwf x (((pres_fact_iff T hwf hle).2 x).mpr hx)

theorem pres_shaped : Shaped q (readRaw q T.card (rawOf q T)) := by
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  have hi' := hi
  rw [length_readRaw] at hi'
  obtain ⟨j0, hfind, -⟩ := pres_find_of_lt T hwf hle ⟨i, by
    have := (pres_fact_iff T hwf hle).1; omega⟩ hi'
  rw [getElem_readRaw, readFact_of_find q hfind]
  exact ⟨q.q.atom j0, atom_mem q j0, rfl, by simp⟩

omit hwf hle in
theorem readFact_nums_lt {n k : ℕ} {r : Raw q} {x m : ℕ} (hm : m ∈ nums (readFact q n k r x)) :
    m < 2 ^ (n - k) := by
  unfold readFact at hm
  split at hm
  · simp only [nums, List.mem_cons, List.mem_ofFn] at hm
    rcases hm with rfl | ⟨t, rfl⟩
    · exact ofBits_lt _ _
    · exact ofBits_lt _ _
  · simp only [nums, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact Nat.two_pow_pos _

theorem pres_width :
    width (readRaw q T.card (rawOf q T)) = T.card - numFacts q T.card (rawOf q T) := by
  have hk := pres_numFacts_lt T hwf hle
  have hF := (pres_fact_iff T hwf hle).2
  apply le_antisymm
  · refine width_le (by omega) fun m hm => ?_
    obtain ⟨f, hf, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    rw [getElem_readRaw] at hm
    exact Nat.size_le.mpr (readFact_nums_lt hm)
  by_cases h1 : T.card - numFacts q T.card (rawOf q T) = 1
  · rw [h1]; exact one_le_width _
  set k := numFacts q T.card (rawOf q T) with hkdef
  let y : Fin T.card := ⟨T.card - 1, by omega⟩
  have hyF : ¬ IsFact (q := q) y := by rw [hF]; simp [y]; omega
  have htop : ∀ z, Le (q := q) z y := fun z => (hle z y).mpr (by
    rw [Fin.le_iff_val_le_val]; have := z.isLt; simp [y]; omega)
  have hz : ∃ z, ¬ IsFact (q := q) z ∧ z ≠ y :=
    ⟨⟨k, hk⟩, by rw [hF]; simp, fun h => by
      have := congrArg Fin.val h; simp [y] at this; omega⟩
  have hyk : k + (T.card - k - 1) = T.card - 1 := by omega
  obtain ⟨x, hx⟩ := hwf.topUsed y hyF htop hz
  rcases hx with hann | ⟨⟨j, t⟩, harg⟩
  · have hxk := (hF x).mp (hwf.annDom x y hann).1
    obtain ⟨j0, hfind, -⟩ := pres_find_of_lt T hwf hle x hxk
    have hmem : (readFact q T.card k (rawOf q T) x.val).ann ∈
        (readRaw q T.card (rawOf q T)).flatMap nums := by
      refine List.mem_flatMap.mpr ⟨_, ?_, List.mem_cons_self⟩
      rw [← getElem_readRaw q T.card (rawOf q T) x.val (by rw [length_readRaw]; exact hxk)]
      exact List.getElem_mem _
    refine le_trans ?_ (size_le_width hmem)
    rw [readFact_of_find q hfind]
    simp only
    have hb : (ofBits (T.card - k) fun b => rawOf q T Rel.ann ![x.val, k + b]).testBit
        (T.card - k - 1) = true := by
      rw [testBit_ofBits, hyk]
      simp only [decide_eq_true (by omega : T.card - k - 1 < T.card - k), Bool.true_and]
      have := rawOf_two T Rel.ann x y
      simp only [y] at this
      rw [this]; exact hann
    have := lt_size_of_testBit hb
    omega
  · have hjx := (hwf.argDom ⟨j, t⟩ x y harg).1
    have hxk := (hF x).mp (hwf.atomFact j x hjx)
    obtain ⟨j0, hfind, hj0⟩ := pres_find_of_lt T hwf hle x hxk
    obtain rfl := pres_atom_unique T hwf hjx hj0
    have hmem : (readFact q T.card k (rawOf q T) x.val).args[t.val]'(by
        rw [readFact_of_find q hfind]; simp) ∈
        (readRaw q T.card (rawOf q T)).flatMap nums := by
      refine List.mem_flatMap.mpr ⟨_, ?_, List.mem_cons_of_mem _ (List.getElem_mem _)⟩
      rw [← getElem_readRaw q T.card (rawOf q T) x.val (by rw [length_readRaw]; exact hxk)]
      exact List.getElem_mem _
    refine le_trans ?_ (size_le_width hmem)
    have heq : (readFact q T.card k (rawOf q T) x.val).args[t.val]'(by
        rw [readFact_of_find q hfind]; simp) =
        ofBits (T.card - k) fun b => rawOf q T (Rel.arg j t) ![x.val, k + b] := by
      simp only [readFact_of_find q hfind, List.getElem_ofFn]
    rw [heq]
    have hb : (ofBits (T.card - k) fun b => rawOf q T (Rel.arg j t) ![x.val, k + b]).testBit
        (T.card - k - 1) = true := by
      rw [testBit_ofBits, hyk]
      simp only [decide_eq_true (by omega : T.card - k - 1 < T.card - k), Bool.true_and]
      have := rawOf_two T (Rel.arg j t) x y
      simp only [y] at this
      rw [this]; exact harg
    have := lt_size_of_testBit hb
    omega

/-- **A well-formed presentation whose order is that of `Fin` is literally the encoding of
the instance read from it.** -/
theorem matches_of_sorted : MatchesSym q T (readRaw q T.card (rawOf q T)) := by
  have hk := pres_numFacts_lt T hwf hle
  have hF := (pres_fact_iff T hwf hle).2
  have hs := pres_shaped T hwf hle
  have hW := pres_width T hwf hle
  have hlen := length_readRaw q T.card (rawOf q T)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_of_shaped q hs]; omega
  · intro x y
    rw [encRel_of_shaped q hs, Bool.eq_iff_iff, hle, shapedRel_le_iff]
    have := y.isLt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.le_iff_val_le_val]
    omega
  · intro x
    rw [encRel_of_shaped q hs, Bool.eq_iff_iff, shapedRel_fact_iff, hlen]
    exact hF x
  · intro j x
    rw [encRel_of_shaped q hs, Bool.eq_iff_iff, shapedRel_atom_iff]
    simp only [Matrix.cons_val_zero]
    constructor
    · intro hjx
      have hxk := (hF x).mp (hwf.atomFact j x hjx)
      obtain ⟨j0, hfind, hj0⟩ := pres_find_of_lt T hwf hle x hxk
      obtain rfl := pres_atom_unique T hwf hjx hj0
      have hD' := getElem_readRaw q T.card (rawOf q T) x.val (by omega)
      rw [readFact_of_find q hfind] at hD'
      exact ⟨by omega, by rw [hD']⟩
    · rintro ⟨hxl, hrel⟩
      obtain ⟨j0, hfind, hj0⟩ := pres_find_of_lt T hwf hle x (by omega)
      have hD' := getElem_readRaw q T.card (rawOf q T) x.val hxl
      rw [readFact_of_find q hfind] at hD'
      rw [hD'] at hrel
      rw [← rel_inj q hrel]
      exact hj0
  · intro j t x y
    rw [encRel_of_shaped q hs, Bool.eq_iff_iff, shapedRel_arg_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy := y.isLt
    constructor
    · intro harg
      obtain ⟨hjx, hyF⟩ := hwf.argDom ⟨j, t⟩ x y harg
      have hxk := (hF x).mp (hwf.atomFact j x hjx)
      have hyk : numFacts q T.card (rawOf q T) ≤ y.val := by
        by_contra hc; exact hyF ((hF y).mpr (by omega))
      obtain ⟨j0, hfind, hj0⟩ := pres_find_of_lt T hwf hle x hxk
      obtain rfl := pres_atom_unique T hwf hjx hj0
      have hD' := getElem_readRaw q T.card (rawOf q T) x.val (by omega)
      rw [readFact_of_find q hfind] at hD'
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hD']
      refine ⟨rfl, ?_⟩
      simp only [List.getElem?_ofFn, t.isLt, dite_true, Option.getD_some, testBit_ofBits]
      rw [hlen, show numFacts q T.card (rawOf q T) + (y.val - numFacts q T.card (rawOf q T)) =
        y.val by omega, rawOf_two]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, harg⟩
    · rintro ⟨hyk, -, hxl, hrel, hbit⟩
      obtain ⟨j0, hfind, hj0⟩ := pres_find_of_lt T hwf hle x (by omega)
      have hD' := getElem_readRaw q T.card (rawOf q T) x.val hxl
      rw [readFact_of_find q hfind] at hD'
      rw [hD'] at hrel hbit
      obtain rfl := rel_inj q hrel
      simp only [List.getElem?_ofFn, t.isLt, dite_true, Option.getD_some, testBit_ofBits] at hbit
      rw [hlen, show numFacts q T.card (rawOf q T) + (y.val - numFacts q T.card (rawOf q T)) =
        y.val by omega, rawOf_two] at hbit
      simp only [Bool.and_eq_true] at hbit
      exact hbit.2
  · intro x y
    rw [encRel_of_shaped q hs, Bool.eq_iff_iff, shapedRel_ann_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy := y.isLt
    constructor
    · intro hann
      obtain ⟨hxF, hyF⟩ := hwf.annDom x y hann
      have hxk := (hF x).mp hxF
      have hyk : numFacts q T.card (rawOf q T) ≤ y.val := by
        by_contra hc; exact hyF ((hF y).mpr (by omega))
      obtain ⟨j0, hfind, -⟩ := pres_find_of_lt T hwf hle x hxk
      have hD' := getElem_readRaw q T.card (rawOf q T) x.val (by omega)
      rw [readFact_of_find q hfind] at hD'
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hD']
      simp only [testBit_ofBits]
      rw [hlen, show numFacts q T.card (rawOf q T) + (y.val - numFacts q T.card (rawOf q T)) =
        y.val by omega, rawOf_two]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hann⟩
    · rintro ⟨hyk, -, hxl, hbit⟩
      obtain ⟨j0, hfind, -⟩ := pres_find_of_lt T hwf hle x (by omega)
      have hD' := getElem_readRaw q T.card (rawOf q T) x.val hxl
      rw [readFact_of_find q hfind] at hD'
      rw [hD'] at hbit
      simp only [testBit_ofBits] at hbit
      rw [hlen, show numFacts q T.card (rawOf q T) + (y.val - numFacts q T.card (rawOf q T)) =
        y.val by omega, rawOf_two] at hbit
      simp only [Bool.and_eq_true] at hbit
      exact hbit.2

end Sorted

/-! ## The decoding -/

/-- A decoded instance is the instance whose encoding the presented structure is isomorphic
to. -/
theorem dec_equiv {S : FinPresentation (L q)} {D : Problem.Instance} (h : D ∈ dec q S) :
    Nonempty (@Language.Equiv (L q) (Fin S.card) (Fin (card q D)) (FinPresentation.str S)
      (encStr q D)) := by
  let _ := encStr q D
  unfold dec at h
  split at h
  · next hr =>
    split at h
    · next hm =>
      rw [Option.mem_def, Option.some.injEq] at h
      subst h
      obtain ⟨φ⟩ := sortPres_equiv q S hr
      obtain ⟨ψ⟩ := equiv_of_matches q hm
      exact ⟨ψ.comp φ.symm⟩
    · simp at h
  · simp at h

theorem dec_sound (S : FinPresentation (L q)) (D : Problem.Instance) (h : D ∈ dec q S) :
    Problem.IsYes q D ↔ problem q (Fin S.card) := by
  let _ := encStr q D
  obtain ⟨e⟩ := dec_equiv q h
  constructor
  · intro hy
    exact ⟨D, hy, ⟨e⟩⟩
  · rintro ⟨D', hy', ⟨e'⟩⟩
    let _ := encStr q D'
    have e'' : @Language.Equiv (L q) (Fin S.card) (Fin (card q D')) (FinPresentation.str S)
        (encStr q D') := e'
    rw [enc_inj q hy'.1.1 (e''.comp e.symm)]
    exact hy'

theorem dec_total (S : FinPresentation (L q)) (_hpos : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (dec q S).isSome := by
  have hwf : WF q (Fin S.card) := (realize_wfSentence q).mp hW
  have hr : IsLinB (leB q S) := fun x y z =>
    ⟨hwf.refl x, hwf.trans x y z, hwf.antisymm x y, hwf.total x y⟩
  obtain ⟨φ⟩ := sortPres_equiv q S hr
  have hwfT : WF q (Fin (sortPres q S).card) :=
    (realize_wfSentence q).mp (((wellFormed q).iso_invariant φ).mpr hW)
  have hm : MatchesSym q (sortPres q S) (readRaw q S.card (rawOf q (sortPres q S))) :=
    matches_of_sorted (sortPres q S) hwfT (sortPres_le q S hr)
  unfold dec
  simp [hr, hm]

/-- **The decoding** of well-formed structures into instances (`dec`): every well-formed
nonempty presented structure decodes, and the decoded instance is a yes-instance exactly when
the structure is a yes-instance of `problem q`. -/
def decoding : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := dec q
  sound := dec_sound q
  total := dec_total q

end Spec

/-- **Corollary 5.2, first item**: for every closed self-join-free conjunctive query `q` with
one key constraint per relation whose attack graph contains a cycle, every `ε ≥ 1`, and every
solver of APPROX(q, Σ, ε), the problem on well-formed encoded instances is L-hard under
first-order reductions. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.LOGSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
