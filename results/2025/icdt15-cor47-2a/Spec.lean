import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes

/-!
# ⪯^cod-generalization-verification on finite structures

The decision problem of `Problem.lean` (ten Cate, Kolaitis, Lutz, *Query Repairs*,
Corollary 4.7(2), first sentence, for inputs whose examples are all positive), stated with the
DescriptiveComplexity library:

* `Spec.L`: the relational vocabulary `Language.codGen`, with six sorts of elements (indices,
  numbers, atoms of `q`, atoms of `q'`, examples, facts) and relations for the binary
  representation of the numbers and for the lists and sets of an instance;
* `Spec.encoding`: the encoding of an instance `x` on the universe `Spec.U x`, numbers in
  binary along `bnd x` ordered indices; `Spec.encoding_size`: its size is `Problem.size`;
* `Spec.Reads A x`: the structure `A` represents the instance `x`, up to the order of the
  atoms of the bodies and of the examples;
* `Spec.problem`: the structures representing a yes-instance;
* `Spec.wfSentence`, `Spec.WFProp`: the well-formedness condition, as a first-order sentence
  and as the Lean proposition it expresses (`Spec.realize_wfSentence`), and
  `Spec.wellFormed`, the structures satisfying it;
* `Spec.faithful`: the encoding is faithful for `wellFormed ⊓ problem`;
* `Spec.decoding`: the computable decoding (`Spec.decode`) of well-formed presented
  structures into instances;
* `MainStatement`: NExpTime-completeness of `Spec.wellFormed ⊓ Spec.problem`.

`Spec.NOTES.md` describes the encoding and the choices made in it.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of ⪯^cod-generalization-verification instances. -/
fo_language codGen with cg where
  /-- `idx i`: `i` is an index (a bit position or a list position). -/
  idx : 1
  /-- `num n`: `n` is a natural number occurring in the instance. -/
  num : 1
  /-- `qatom a`: `a` is an entry of the body of the input CQ `q`. -/
  qatom : 1
  /-- `catom a`: `a` is an entry of the body of the candidate CQ `q'`. -/
  catom : 1
  /-- `ex e`: `e` is an entry of the list of positive examples. -/
  ex : 1
  /-- `fact f`: `f` is a fact of one of the positive examples. -/
  fact : 1
  /-- `lt i j`: the index `i` comes before the index `j`. -/
  lt : 2
  /-- `bit n i`: bit number `i` of the binary representation of `n` is `1`. -/
  bit : 2
  /-- `rel a n`: the atom or fact `a` has relation symbol `n`. -/
  rel : 2
  /-- `qhead i n`: the `i`-th answer variable of `q` is `n`. -/
  qhead : 2
  /-- `chead i n`: the `i`-th answer variable of `q'` is `n`. -/
  chead : 2
  /-- `factOf f e`: the fact `f` belongs to the database of the example `e`. -/
  factOf : 2
  /-- `arg a i n`: the `i`-th argument of the atom or fact `a` is `n`. -/
  arg : 3
  /-- `tup e i n`: the `i`-th entry of the tuple of the example `e` is `n`. -/
  tup : 3

end FirstOrder.Language

deriving instance DecidableEq for Problem.Atom
deriving instance DecidableEq for Problem.DataExample
deriving instance DecidableEq for Problem.CQ
deriving instance DecidableEq for Problem.Instance

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of the instances: `Language.codGen`. -/
abbrev L : Language := Language.codGen

section Read

variable {A : Type} [L.Structure A]

/-- `i` is an index. -/
def Idx (a : A) : Prop := RelMap cgIdx ![a]
/-- `n` is a number. -/
def Num (a : A) : Prop := RelMap cgNum ![a]
/-- `a` is an atom of `q`. -/
def QAtom (a : A) : Prop := RelMap cgQatom ![a]
/-- `a` is an atom of `q'`. -/
def CAtom (a : A) : Prop := RelMap cgCatom ![a]
/-- `e` is an example. -/
def Ex (a : A) : Prop := RelMap cgEx ![a]
/-- `f` is a fact. -/
def Fct (a : A) : Prop := RelMap cgFact ![a]
/-- `i` comes before `j`. -/
def Lt (a b : A) : Prop := RelMap cgLt ![a, b]
/-- Bit `i` of `n` is set. -/
def Bit (a b : A) : Prop := RelMap cgBit ![a, b]
/-- `a` has relation symbol `n`. -/
def Rel (a b : A) : Prop := RelMap cgRel ![a, b]
/-- The `i`-th answer variable of `q` is `n`. -/
def QHead (a b : A) : Prop := RelMap cgQhead ![a, b]
/-- The `i`-th answer variable of `q'` is `n`. -/
def CHead (a b : A) : Prop := RelMap cgChead ![a, b]
/-- `f` is a fact of `e`. -/
def FactOf (a b : A) : Prop := RelMap cgFactOf ![a, b]
/-- The `i`-th argument of `a` is `n`. -/
def Arg (a b c : A) : Prop := RelMap cgArg ![a, b, c]
/-- The `i`-th tuple entry of `e` is `n`. -/
def Tup (a b c : A) : Prop := RelMap cgTup ![a, b, c]

/-- The position of an index: the number of indices before it. -/
noncomputable def rank (i : A) : ℕ := Nat.card {j : A // Idx j ∧ Lt j i}

/-- The number element `n` represents the natural number `m`: its bits, read along the
positions of the indices, are those of `m`. -/
def NumIs (n : A) (m : ℕ) : Prop :=
  Num n ∧ (∀ i, Idx i → (Bit n i ↔ m.testBit (rank i) = true)) ∧
    ∀ b, m.testBit b = true → ∃ i : A, Idx i ∧ rank i = b

/-- The binary relation `R` (from indices to numbers) represents the list `l`. -/
def ListIs (R : A → A → Prop) (l : List ℕ) : Prop :=
  (∀ i n : A, R i n → Idx i ∧ ∃ m, l[rank i]? = some m ∧ NumIs n m) ∧
    ∀ j < l.length, ∃ i n : A, Idx i ∧ rank i = j ∧ R i n

/-- The element `a` represents the atom (or fact) `α`. -/
def AtomIs (a : A) (α : Problem.Atom) : Prop :=
  (∃ n : A, Rel a n) ∧ (∀ n : A, Rel a n → NumIs n α.rel) ∧ ListIs (Arg a) α.args

/-- The elements satisfying `S` represent the list of atoms `body`, up to order: each
represents an atom, and each atom has as many occurrences in `body` as representatives. -/
def BodyIs (S : A → Prop) (body : List Problem.Atom) : Prop :=
  (∀ a : A, S a → ∃ α, AtomIs a α) ∧ ∀ α, body.count α = Nat.card {a // S a ∧ AtomIs a α}

/-- The element `e` represents the data example `d`. -/
def ExIs (e : A) (d : Problem.DataExample) : Prop :=
  (∀ f, f ∈ d.facts ↔ ∃ g : A, FactOf g e ∧ AtomIs g f) ∧ ListIs (Tup e) d.tuple

/-- The example elements represent the list of examples `pos`, up to order. -/
def PosIs (pos : List Problem.DataExample) : Prop :=
  (∀ e : A, Ex e → ∃ d, ExIs e d) ∧ ∀ d, pos.count d = Nat.card {e : A // Ex e ∧ ExIs e d}

variable (A) in
/-- The structure `A` represents the instance `x`, up to the order of the lists of atoms
and of examples. -/
def Reads (x : Problem.Instance) : Prop :=
  ListIs (QHead (A := A)) x.q.head ∧ BodyIs (QAtom (A := A)) x.q.body ∧
    PosIs (A := A) x.pos ∧ ListIs (CHead (A := A)) x.cand.head ∧
      BodyIs (CAtom (A := A)) x.cand.body

end Read

/-! ### Transport along isomorphisms -/

section Transport

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)
include e

private theorem rm1 (r : L.Relations 1) (a : A) : RelMap r ![e a] ↔ RelMap r ![a] :=
  (relMap_equiv₁ e r a).symm

private theorem rm2 (r : L.Relations 2) (a b : A) :
    RelMap r ![e a, e b] ↔ RelMap r ![a, b] :=
  (relMap_equiv₂ e r a b).symm

private theorem rm3 (r : L.Relations 3) (a b c : A) :
    RelMap r ![e a, e b, e c] ↔ RelMap r ![a, b, c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h

private theorem idx_e (a : A) : Idx (e a) ↔ Idx a := rm1 e _ a
private theorem num_e (a : A) : Num (e a) ↔ Num a := rm1 e _ a
private theorem qatom_e (a : A) : QAtom (e a) ↔ QAtom a := rm1 e _ a
private theorem catom_e (a : A) : CAtom (e a) ↔ CAtom a := rm1 e _ a
private theorem ex_e (a : A) : Ex (e a) ↔ Ex a := rm1 e _ a
private theorem lt_e (a b : A) : Lt (e a) (e b) ↔ Lt a b := rm2 e _ a b
private theorem bit_e (a b : A) : Bit (e a) (e b) ↔ Bit a b := rm2 e _ a b
private theorem rel_e (a b : A) : Rel (e a) (e b) ↔ Rel a b := rm2 e _ a b
private theorem qhead_e (a b : A) : QHead (e a) (e b) ↔ QHead a b := rm2 e _ a b
private theorem chead_e (a b : A) : CHead (e a) (e b) ↔ CHead a b := rm2 e _ a b
private theorem factOf_e (a b : A) : FactOf (e a) (e b) ↔ FactOf a b := rm2 e _ a b
private theorem arg_e (a b c : A) : Arg (e a) (e b) (e c) ↔ Arg a b c := rm3 e _ a b c
private theorem tup_e (a b c : A) : Tup (e a) (e b) (e c) ↔ Tup a b c := rm3 e _ a b c

private theorem rank_e (i : A) : rank (e i) = rank i := by
  unfold rank
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun j => ?_).symm
  exact (and_congr (idx_e e j) (lt_e e j i)).symm

private theorem forall_e {p : B → Prop} : (∀ b, p b) ↔ ∀ a, p (e a) :=
  (e.toEquiv.forall_congr_right).symm

private theorem exists_e {p : B → Prop} : (∃ b, p b) ↔ ∃ a, p (e a) :=
  (e.toEquiv.exists_congr_right).symm

private theorem numIs_e (n : A) (m : ℕ) : NumIs (e n) m ↔ NumIs n m := by
  simp only [NumIs, forall_e e, exists_e e, num_e, idx_e, bit_e, rank_e]

private theorem listIs_e {RA : A → A → Prop} {RB : B → B → Prop}
    (h : ∀ a b, RB (e a) (e b) ↔ RA a b) (l : List ℕ) : ListIs RB l ↔ ListIs RA l := by
  simp only [ListIs, forall_e e, exists_e e, h, idx_e, rank_e, numIs_e]

private theorem atomIs_e (a : A) (α : Problem.Atom) : AtomIs (e a) α ↔ AtomIs a α := by
  simp only [AtomIs, forall_e e, exists_e e, rel_e, numIs_e]
  rw [listIs_e e (fun b c => arg_e e a b c)]

private theorem bodyIs_e {SA : A → Prop} {SB : B → Prop} (h : ∀ a, SB (e a) ↔ SA a)
    (body : List Problem.Atom) : BodyIs SB body ↔ BodyIs SA body := by
  have hc : ∀ α, Nat.card {b // SB b ∧ AtomIs b α} = Nat.card {a // SA a ∧ AtomIs a α} :=
    fun α => Nat.card_congr (e.toEquiv.subtypeEquiv fun a => by
      exact (and_congr (h a) (atomIs_e e a α)).symm).symm
  simp only [BodyIs, forall_e e, h, atomIs_e, hc]

private theorem exIs_e (x : A) (d : Problem.DataExample) : ExIs (e x) d ↔ ExIs x d := by
  simp only [ExIs, exists_e e, factOf_e, atomIs_e]
  rw [listIs_e e (fun b c => tup_e e x b c)]

private theorem posIs_e (pos : List Problem.DataExample) : PosIs (A := B) pos ↔ PosIs (A := A) pos := by
  have hc : ∀ d, Nat.card {b : B // Ex b ∧ ExIs b d} = Nat.card {a : A // Ex a ∧ ExIs a d} :=
    fun d => Nat.card_congr (e.toEquiv.subtypeEquiv fun a => by
      exact (and_congr (ex_e e a) (exIs_e e a d)).symm).symm
  simp only [PosIs, forall_e e, ex_e, exIs_e, hc]

theorem reads_e (x : Problem.Instance) : Reads B x ↔ Reads A x := by
  unfold Reads
  rw [listIs_e e (qhead_e e), bodyIs_e e (qatom_e e), posIs_e e, listIs_e e (chead_e e),
    bodyIs_e e (catom_e e)]

end Transport


section Unique

variable {A : Type} [L.Structure A]

theorem numIs_unique {n : A} {m m' : ℕ} (h : NumIs n m) (h' : NumIs n m') : m = m' := by
  have key : ∀ {m m' : ℕ} (b : ℕ), NumIs n m → NumIs n m' → m.testBit b = true →
      m'.testBit b = true := by
    intro m m' b h h' hb
    obtain ⟨i, hi, rfl⟩ := h.2.2 b hb
    exact (h'.2.1 i hi).mp ((h.2.1 i hi).mpr hb)
  exact Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.mpr ⟨key b h h', key b h' h⟩

theorem listIs_unique {R : A → A → Prop} {l l' : List ℕ} (h : ListIs R l)
    (h' : ListIs R l') : l = l' := by
  have hlen : ∀ {l l' : List ℕ}, ListIs R l → ListIs R l' → l'.length ≤ l.length := by
    intro l l' h h'
    by_contra hc
    push Not at hc
    obtain ⟨i, n, -, hr, hR⟩ := h'.2 l.length hc
    obtain ⟨-, m, hm, -⟩ := h.1 i n hR
    rw [hr] at hm
    simp at hm
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l.length
  · obtain ⟨i, n, -, hr, hR⟩ := h.2 j hj
    obtain ⟨-, m, hm, hn⟩ := h.1 i n hR
    obtain ⟨-, m', hm', hn'⟩ := h'.1 i n hR
    rw [hr] at hm hm'
    rw [hm, hm', numIs_unique hn hn']
  · have : l'.length ≤ l.length := hlen h h'
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem atomIs_unique {a : A} {α β : Problem.Atom} (h : AtomIs a α) (h' : AtomIs a β) :
    α = β := by
  obtain ⟨n, hn⟩ := h.1
  obtain ⟨r, args⟩ := α
  obtain ⟨r', args'⟩ := β
  have h1 : r = r' := numIs_unique (h.2.1 n hn) (h'.2.1 n hn)
  have h2 : args = args' := listIs_unique h.2.2 h'.2.2
  rw [h1, h2]

theorem exIs_unique {e : A} {d d' : Problem.DataExample} (h : ExIs e d) (h' : ExIs e d') :
    d = d' := by
  obtain ⟨F, t⟩ := d
  obtain ⟨F', t'⟩ := d'
  have h1 : F = F' := Finset.ext fun f => (h.1 f).trans (h'.1 f).symm
  have h2 : t = t' := listIs_unique h.2 h'.2
  rw [h1, h2]

theorem bodyIs_perm {S : A → Prop} {b b' : List Problem.Atom} (h : BodyIs S b)
    (h' : BodyIs S b') : b.Perm b' :=
  List.perm_iff_count.mpr fun α => (h.2 α).trans (h'.2 α).symm

theorem posIs_perm {p p' : List Problem.DataExample} (h : PosIs (A := A) p)
    (h' : PosIs (A := A) p') : p.Perm p' :=
  List.perm_iff_count.mpr fun d => (h.2 d).trans (h'.2 d).symm

end Unique

/-- Two instances that differ only in the order of the atoms of the bodies and of the
examples. -/
def Similar (x y : Problem.Instance) : Prop :=
  x.q.head = y.q.head ∧ x.q.body.Perm y.q.body ∧ x.pos.Perm y.pos ∧
    x.cand.head = y.cand.head ∧ x.cand.body.Perm y.cand.body

theorem reads_similar {A : Type} [L.Structure A] {x y : Problem.Instance} (hx : Reads A x)
    (hy : Reads A y) : Similar x y :=
  ⟨listIs_unique hx.1 hy.1, bodyIs_perm hx.2.1 hy.2.1, posIs_perm hx.2.2.1 hy.2.2.1,
    listIs_unique hx.2.2.2.1 hy.2.2.2.1, bodyIs_perm hx.2.2.2.2 hy.2.2.2.2⟩

theorem isYes_similar {x y : Problem.Instance} (h : Similar x y) :
    Problem.IsYes x ↔ Problem.IsYes y := by
  obtain ⟨⟨qh, qb⟩, pos, ⟨ch, cb⟩⟩ := x
  obtain ⟨⟨qh', qb'⟩, pos', ⟨ch', cb'⟩⟩ := y
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  subst h1 h4
  simp only [Problem.IsYes, Problem.WellFormed, Problem.IsCodGeneralization,
    Problem.InLanguage, Problem.InSchema, Problem.InAnnotated, Problem.GenCond,
    Problem.FitsPos, Problem.Contained, Problem.CodLT, Problem.CodLE, Problem.denot,
    Problem.CQ.Answers, Problem.CQ.Safe, h2.mem_iff, h3.mem_iff, h5.mem_iff]

/-- The problem on finite structures: the structure represents a yes-instance. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ x, Reads A x ∧ Problem.IsYes x
  iso_invariant e := exists_congr fun x => and_congr (reads_e e x).symm Iff.rfl

theorem problem_iff_of_reads {A : Type} [L.Structure A] {x : Problem.Instance}
    (h : Reads A x) : problem A ↔ Problem.IsYes x :=
  ⟨fun ⟨_, hy, hyes⟩ => (isYes_similar (reads_similar hy h)).mp hyes, fun hx => ⟨x, h, hx⟩⟩


/-! ### Numbers and the number of indices of an instance -/

/-- The numbers of an atom: its relation symbol and its arguments. -/
def atomNums (α : Atom) : List ℕ := α.rel :: α.args

/-- The numbers of a CQ, with repetitions. -/
def cqNums (q : CQ) : List ℕ := q.head ++ q.body.flatMap atomNums

/-- The numbers of a data example. -/
def exNums (d : DataExample) : Finset ℕ :=
  d.facts.biUnion (fun f => (atomNums f).toFinset) ∪ d.tuple.toFinset

/-- The union of a list of finite sets. -/
def unionAll : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | s :: l => s ∪ unionAll l

/-- The set of numbers occurring in an instance. -/
def nums (x : Instance) : Finset ℕ :=
  (cqNums x.q).toFinset ∪ unionAll (x.pos.map exNums) ∪ (cqNums x.cand).toFinset

/-- The maximum of `f` over a list (`0` for the empty list). -/
def lmax {β : Type} (f : β → ℕ) : List β → ℕ
  | [] => 0
  | b :: l => max (f b) (lmax f l)

/-- The number of indices a list of numbers needs: its length, and the bit length of each
of its entries. -/
def lbnd (l : List ℕ) : ℕ := max l.length (lmax Nat.size l)

/-- The number of indices an atom needs. -/
def atomBnd (α : Atom) : ℕ := max α.rel.size (lbnd α.args)

/-- The number of indices a CQ needs. -/
def cqBnd (q : CQ) : ℕ := max (lbnd q.head) (lmax atomBnd q.body)

/-- The number of indices a data example needs. -/
def exBnd (d : DataExample) : ℕ := max (lbnd d.tuple) (d.facts.sup atomBnd)

/-- The number of indices of the encoding of an instance: the maximum of the bit lengths of
its numbers and of the lengths of its lists of numbers. -/
def bnd (x : Instance) : ℕ := max (cqBnd x.q) (max (lmax exBnd x.pos) (cqBnd x.cand))

section Lemmas

theorem le_lmax {β : Type} {f : β → ℕ} {l : List β} {b : β} (h : b ∈ l) : f b ≤ lmax f l := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem lt_lmax_iff {β : Type} {f : β → ℕ} {l : List β} {k : ℕ} :
    k < lmax f l ↔ ∃ b ∈ l, k < f b := by
  induction l with
  | nil => simp [lmax]
  | cons c l ih => simp [lmax, lt_max_iff, ih]

theorem lmax_le_iff {β : Type} {f : β → ℕ} {l : List β} {k : ℕ} :
    lmax f l ≤ k ↔ ∀ b ∈ l, f b ≤ k := by
  rw [← not_lt, lt_lmax_iff]
  push Not
  rfl

theorem mem_unionAll {l : List (Finset ℕ)} {n : ℕ} : n ∈ unionAll l ↔ ∃ s ∈ l, n ∈ s := by
  induction l with
  | nil => simp [unionAll]
  | cons s l ih => simp [unionAll, ih]

theorem card_unionAll_le (l : List (Finset ℕ)) : (unionAll l).card ≤ (l.map Finset.card).sum := by
  induction l with
  | nil => simp [unionAll]
  | cons s l ih =>
    simp only [unionAll, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem mem_cqNums {q : CQ} {n : ℕ} :
    n ∈ cqNums q ↔ n ∈ q.head ∨ ∃ α ∈ q.body, n = α.rel ∨ n ∈ α.args := by
  simp [cqNums, atomNums, List.mem_flatMap]

theorem mem_exNums {d : DataExample} {n : ℕ} :
    n ∈ exNums d ↔ (∃ f ∈ d.facts, n = f.rel ∨ n ∈ f.args) ∨ n ∈ d.tuple := by
  simp [exNums, atomNums]

theorem mem_nums {x : Instance} {n : ℕ} :
    n ∈ nums x ↔ n ∈ cqNums x.q ∨ (∃ d ∈ x.pos, n ∈ exNums d) ∨ n ∈ cqNums x.cand := by
  simp [nums, mem_unionAll]

theorem size_le_numSize (n : ℕ) : n.size ≤ numSize n :=
  Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)

theorem numSize_le_size_succ (n : ℕ) : numSize n ≤ n.size + 1 := by
  unfold numSize
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have : Nat.log 2 n < n.size := Nat.lt_size.mpr this
    omega

theorem one_le_numSize (n : ℕ) : 1 ≤ numSize n := by simp [numSize]

theorem length_le_sum_numSize (l : List ℕ) : l.length ≤ (l.map numSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := one_le_numSize a; omega

theorem le_sum_numSize {l : List ℕ} {n : ℕ} (h : n ∈ l) : numSize n ≤ (l.map numSize).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem lbnd_le (l : List ℕ) : lbnd l ≤ (l.map numSize).sum := by
  refine max_le (length_le_sum_numSize l) (lmax_le_iff.mpr fun n hn => ?_)
  exact (size_le_numSize n).trans (le_sum_numSize hn)

theorem atomBnd_le (α : Atom) : atomBnd α ≤ atomSize α := by
  unfold atomBnd atomSize
  have := lbnd_le α.args
  have := size_le_numSize α.rel
  omega

theorem lmax_le_sum {β : Type} {f g : β → ℕ} {l : List β} (h : ∀ b ∈ l, f b ≤ g b) :
    lmax f l ≤ (l.map g).sum :=
  lmax_le_iff.mpr fun b hb => (h b hb).trans (List.le_sum_of_mem (List.mem_map_of_mem hb))

theorem cqBnd_le (q : CQ) : cqBnd q ≤ cqSize q := by
  unfold cqBnd cqSize
  have := lbnd_le q.head
  have := lmax_le_sum (l := q.body) (fun α _ => atomBnd_le α)
  omega

theorem exBnd_le (d : DataExample) : exBnd d ≤ exampleSize d := by
  unfold exBnd exampleSize
  have := lbnd_le d.tuple
  have : d.facts.sup atomBnd ≤ d.facts.sum atomSize :=
    Finset.sup_le fun f hf => (atomBnd_le f).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf)
  omega

theorem bnd_le_size (x : Instance) : bnd x ≤ size x := by
  unfold bnd size
  have := cqBnd_le x.q
  have := cqBnd_le x.cand
  have := lmax_le_sum (l := x.pos) (fun d _ => exBnd_le d)
  omega

theorem length_atomNums_le (α : Atom) : (atomNums α).length ≤ atomSize α := by
  unfold atomNums atomSize
  have := length_le_sum_numSize α.args
  simp only [List.length_cons]
  omega

theorem length_cqNums_le (q : CQ) : (cqNums q).length ≤ cqSize q := by
  unfold cqNums cqSize
  rw [List.length_append, List.length_flatMap]
  have h1 := length_le_sum_numSize q.head
  have h2 : (q.body.map fun α => (atomNums α).length).sum ≤ (q.body.map atomSize).sum :=
    List.sum_le_sum fun α _ => length_atomNums_le α
  omega

theorem card_exNums_le (d : DataExample) : (exNums d).card ≤ exampleSize d := by
  unfold exNums exampleSize
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (d.facts.biUnion fun f => (atomNums f).toFinset).card ≤ d.facts.sum atomSize :=
    (Finset.card_biUnion_le (s := d.facts) (t := fun f => (atomNums f).toFinset)).trans
    (Finset.sum_le_sum fun f _ => (List.toFinset_card_le _).trans (length_atomNums_le f))
  have h2 := (List.toFinset_card_le d.tuple).trans (length_le_sum_numSize d.tuple)
  omega

theorem card_nums_le (x : Instance) : (nums x).card ≤ size x := by
  unfold nums size
  refine (Finset.card_union_le _ _).trans ?_
  have h0 := Finset.card_union_le (cqNums x.q).toFinset (unionAll (x.pos.map exNums))
  have h1 := (List.toFinset_card_le (cqNums x.q)).trans (length_cqNums_le x.q)
  have h2 := (List.toFinset_card_le (cqNums x.cand)).trans (length_cqNums_le x.cand)
  have h3 : (unionAll (x.pos.map exNums)).card ≤ (x.pos.map exampleSize).sum := by
    refine (card_unionAll_le _).trans ?_
    rw [List.map_map]
    exact List.sum_le_sum fun d _ => card_exNums_le d
  omega

end Lemmas


/-! ### The universe of an encoded instance -/

/-- The universe of the encoding of `x`: the indices `0, …, bnd x - 1`, the numbers of `x`,
the entries of the body of `q`, the entries of the body of `q'`, the examples, and the facts
of each example. -/
abbrev U (x : Instance) : Type :=
  Fin (bnd x) ⊕ {n : ℕ // n ∈ nums x} ⊕ Fin x.q.body.length ⊕ Fin x.cand.body.length ⊕
    Fin x.pos.length ⊕ (Σ k : Fin x.pos.length, {f : Atom // f ∈ x.pos[k].facts})

variable {x : Instance}

/-- The position of an index element. -/
def idxOf : U x → Option ℕ
  | .inl k => some k.1
  | _ => none

/-- The value of a number element. -/
def numOf : U x → Option ℕ
  | .inr (.inl n) => some n.1
  | _ => none

/-- The atom represented by an atom or fact element. -/
def atomOf : U x → Option Atom
  | .inr (.inr (.inl k)) => some x.q.body[k]
  | .inr (.inr (.inr (.inl k))) => some x.cand.body[k]
  | .inr (.inr (.inr (.inr (.inr f)))) => some f.2.1
  | _ => none

/-- The position in the list of examples of an example element. -/
def exOf : U x → Option ℕ
  | .inr (.inr (.inr (.inr (.inl k)))) => some k.1
  | _ => none

/-- The position in the list of examples of the example of a fact element. -/
def factEx : U x → Option ℕ
  | .inr (.inr (.inr (.inr (.inr f)))) => some f.1.1
  | _ => none

/-- Atom elements of `q`. -/
def isQA : U x → Bool
  | .inr (.inr (.inl _)) => true
  | _ => false

/-- Atom elements of `q'`. -/
def isCA : U x → Bool
  | .inr (.inr (.inr (.inl _))) => true
  | _ => false

/-- A list of numbers, read as a relation from positions to values. -/
def listBool (l : List ℕ) (i n : Option ℕ) : Bool :=
  match i, n with
  | some i, some n => l[i]? == some n
  | _, _ => false

/-- The encoder: the relations of the encoding of `x`. -/
def relBool (x : Instance) : ∀ {n}, L.Relations n → (Fin n → U x) → Bool
  | _, .idx => fun v => (idxOf (v 0)).isSome
  | _, .num => fun v => (numOf (v 0)).isSome
  | _, .qatom => fun v => isQA (v 0)
  | _, .catom => fun v => isCA (v 0)
  | _, .ex => fun v => (exOf (v 0)).isSome
  | _, .fact => fun v => (factEx (v 0)).isSome
  | _, .lt => fun v =>
    match idxOf (v 0), idxOf (v 1) with
    | some i, some j => decide (i < j)
    | _, _ => false
  | _, .bit => fun v =>
    match numOf (v 0), idxOf (v 1) with
    | some n, some i => n.testBit i
    | _, _ => false
  | _, .rel => fun v =>
    match atomOf (v 0), numOf (v 1) with
    | some α, some n => α.rel == n
    | _, _ => false
  | _, .qhead => fun v => listBool x.q.head (idxOf (v 0)) (numOf (v 1))
  | _, .chead => fun v => listBool x.cand.head (idxOf (v 0)) (numOf (v 1))
  | _, .factOf => fun v =>
    match factEx (v 0), exOf (v 1) with
    | some k, some k' => k == k'
    | _, _ => false
  | _, .arg => fun v =>
    match atomOf (v 0) with
    | some α => listBool α.args (idxOf (v 1)) (numOf (v 2))
    | none => false
  | _, .tup => fun v =>
    match exOf (v 0) with
    | some k => listBool (x.pos[k]?.map DataExample.tuple |>.getD []) (idxOf (v 1)) (numOf (v 2))
    | none => false

/-! ### Size bounds -/

/-- The total number of facts of the examples. -/
def nfacts (x : Instance) : ℕ := (x.pos.map fun d => d.facts.card).sum

theorem card_U (x : Instance) :
    Nat.card (U x) = bnd x + (nums x).card + x.q.body.length + x.cand.body.length +
      x.pos.length + nfacts x := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_sigma, nfacts]
  have : ∑ k : Fin x.pos.length, x.pos[k].facts.card = (x.pos.map fun d => d.facts.card).sum := by
    simpa [Fin.getElem_fin] using Fin.sum_univ_fun_getElem x.pos (fun d => d.facts.card)
  rw [this]
  ring

theorem one_le_atomSize (α : Atom) : 1 ≤ atomSize α := by unfold atomSize; omega

theorem length_le_sum_atomSize (l : List Atom) : l.length ≤ (l.map atomSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]; have := one_le_atomSize a; omega

theorem card_facts_le (d : DataExample) : d.facts.card + 1 ≤ exampleSize d := by
  unfold exampleSize
  have : d.facts.card * 1 ≤ d.facts.sum atomSize :=
    Finset.card_nsmul_le_sum _ _ _ fun f _ => one_le_atomSize f
  omega

theorem length_add_nfacts_le (l : List DataExample) :
    l.length + (l.map fun d => d.facts.card).sum ≤ (l.map exampleSize).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := card_facts_le d
    omega

theorem card_U_le (x : Instance) : Nat.card (U x) ≤ 3 * (size x + 1) := by
  rw [card_U]
  have h1 := bnd_le_size x
  have h2 := card_nums_le x
  have h3 := length_le_sum_atomSize x.q.body
  have h4 := length_le_sum_atomSize x.cand.body
  have h5 := length_add_nfacts_le x.pos
  unfold size cqSize at *
  unfold nfacts
  omega

/-! Upper bounds on the size, from the number of indices. -/

theorem numSize_le_of_size_le {n β : ℕ} (h : n.size ≤ β) : numSize n ≤ β + 1 :=
  (numSize_le_size_succ n).trans (by omega)

theorem sum_numSize_le {l : List ℕ} {β : ℕ} (h : lbnd l ≤ β) :
    (l.map numSize).sum ≤ β * (β + 1) := by
  have hl : l.length ≤ β := (le_max_left _ _).trans h
  have hs : ∀ n ∈ l.map numSize, n ≤ β + 1 := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    exact numSize_le_of_size_le ((le_lmax hn).trans ((le_max_right _ _).trans h))
  have := List.sum_le_length_nsmul _ _ hs
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ hl)

theorem atomSize_le {α : Atom} {β : ℕ} (h : atomBnd α ≤ β) :
    atomSize α ≤ 2 + β + β * (β + 1) := by
  unfold atomSize
  have h1 := numSize_le_of_size_le ((le_max_left _ _).trans h)
  have h2 := sum_numSize_le ((le_max_right _ _).trans h)
  omega

theorem cqSize_le {q : CQ} {β : ℕ} (h : cqBnd q ≤ β) :
    cqSize q ≤ 1 + β * (β + 1) + q.body.length * (2 + β + β * (β + 1)) := by
  unfold cqSize
  have h1 := sum_numSize_le ((le_max_left _ _).trans h)
  have hs : ∀ n ∈ q.body.map atomSize, n ≤ 2 + β + β * (β + 1) := by
    intro m hm
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hm
    exact atomSize_le ((le_lmax hα).trans ((le_max_right _ _).trans h))
  have := List.sum_le_length_nsmul _ _ hs
  rw [List.length_map, smul_eq_mul] at this
  omega

theorem exampleSize_le {d : DataExample} {β : ℕ} (h : exBnd d ≤ β) :
    exampleSize d ≤ 1 + d.facts.card * (2 + β + β * (β + 1)) + β * (β + 1) := by
  unfold exampleSize
  have h1 := sum_numSize_le ((le_max_left _ _).trans h)
  have := Finset.sum_le_card_nsmul d.facts atomSize (2 + β + β * (β + 1)) fun f hf =>
    atomSize_le ((Finset.le_sup hf).trans ((le_max_right _ _).trans h))
  rw [smul_eq_mul] at this
  omega

theorem sum_exampleSize_le {l : List DataExample} {β : ℕ} (h : ∀ d ∈ l, exBnd d ≤ β) :
    (l.map exampleSize).sum ≤ l.length * (1 + β * (β + 1)) +
      (l.map fun d => d.facts.card).sum * (2 + β + β * (β + 1)) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := exampleSize_le (h d List.mem_cons_self)
    have h2 := ih fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    nlinarith

theorem size_le_card (x : Instance) : size x ≤ 18 * (Nat.card (U x) + 1) ^ 3 := by
  have hc := card_U x
  set K := Nat.card (U x)
  set β := bnd x
  have hq := cqSize_le (q := x.q) (β := β) (le_max_left _ _)
  have hc' := cqSize_le (q := x.cand) (β := β) ((le_max_right _ _).trans (le_max_right _ _))
  have he := sum_exampleSize_le (l := x.pos) (β := β) fun d hd =>
    (le_lmax hd).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hβ : β ≤ K := by omega
  have hnq : x.q.body.length ≤ K := by omega
  have hnc : x.cand.body.length ≤ K := by omega
  have hne : x.pos.length ≤ K := by omega
  have hnf : nfacts x ≤ K := by omega
  unfold size
  unfold nfacts at hnf
  set B := K + 1
  have hβB : β ≤ B := by omega
  have hB : 1 ≤ B := by omega
  have hββ : β * (β + 1) ≤ B * B := Nat.mul_le_mul hβB (by omega)
  have hC : 2 + β + β * (β + 1) ≤ 4 * (B * B) := by nlinarith
  have e1 : x.q.body.length * (2 + β + β * (β + 1)) ≤ B * (4 * (B * B)) :=
    Nat.mul_le_mul (by omega) hC
  have e2 : x.cand.body.length * (2 + β + β * (β + 1)) ≤ B * (4 * (B * B)) :=
    Nat.mul_le_mul (by omega) hC
  have e3 : x.pos.length * (1 + β * (β + 1)) ≤ B * (1 + B * B) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e4 : (x.pos.map fun d => d.facts.card).sum * (2 + β + β * (β + 1)) ≤ B * (4 * (B * B)) :=
    Nat.mul_le_mul (by omega) hC
  have hB3 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB
  have hB1 : 1 ≤ B * B * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hBB : B ≤ B * B := Nat.le_mul_of_pos_right _ hB
  rw [pow_three]
  nlinarith


/-- Decidable equality on the universe of an encoded instance. -/
instance (x : Instance) : DecidableEq (U x) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

/-- The encoding of instances as finite `L`-structures. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := U
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R => relBool x R
  card_le := ⟨3, 1, fun x => by rw [pow_one]; exact card_U_le x⟩
  le_card := ⟨18, 3, size_le_card⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-- The structure of an encoded instance, on its universe `U x`. -/
instance (x : Instance) : L.Structure (U x) := encoding.str x

/-! ### Where the numbers and lists of an instance fit -/

section Fits

theorem size_le_lbnd {l : List ℕ} {n : ℕ} (h : n ∈ l) : n.size ≤ lbnd l :=
  (le_lmax h).trans (le_max_right _ _)
theorem length_le_lbnd (l : List ℕ) : l.length ≤ lbnd l := le_max_left _ _
theorem atomBnd_rel (α : Atom) : α.rel.size ≤ atomBnd α := le_max_left _ _
theorem atomBnd_args (α : Atom) : lbnd α.args ≤ atomBnd α := le_max_right _ _
theorem cqBnd_head (q : CQ) : lbnd q.head ≤ cqBnd q := le_max_left _ _
theorem cqBnd_body {q : CQ} {α : Atom} (h : α ∈ q.body) : atomBnd α ≤ cqBnd q :=
  (le_lmax h).trans (le_max_right _ _)
theorem exBnd_tuple (d : DataExample) : lbnd d.tuple ≤ exBnd d := le_max_left _ _
theorem exBnd_fact {d : DataExample} {f : Atom} (h : f ∈ d.facts) : atomBnd f ≤ exBnd d :=
  (Finset.le_sup (f := atomBnd) h).trans (le_max_right _ _)
theorem bnd_q (x : Instance) : cqBnd x.q ≤ bnd x := le_max_left _ _
theorem bnd_cand (x : Instance) : cqBnd x.cand ≤ bnd x :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem bnd_pos {x : Instance} {d : DataExample} (h : d ∈ x.pos) : exBnd d ≤ bnd x :=
  (le_lmax h).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem size_le_cqBnd {q : CQ} {n : ℕ} (h : n ∈ cqNums q) : n.size ≤ cqBnd q := by
  rcases mem_cqNums.mp h with h | ⟨α, hα, rfl | h⟩
  · exact (size_le_lbnd h).trans (cqBnd_head q)
  · exact (atomBnd_rel α).trans (cqBnd_body hα)
  · exact (size_le_lbnd h).trans ((atomBnd_args α).trans (cqBnd_body hα))

theorem size_le_exBnd {d : DataExample} {n : ℕ} (h : n ∈ exNums d) : n.size ≤ exBnd d := by
  rcases mem_exNums.mp h with ⟨f, hf, rfl | h⟩ | h
  · exact (atomBnd_rel f).trans (exBnd_fact hf)
  · exact (size_le_lbnd h).trans ((atomBnd_args f).trans (exBnd_fact hf))
  · exact (size_le_lbnd h).trans (exBnd_tuple d)

theorem size_le_bnd {x : Instance} {n : ℕ} (h : n ∈ nums x) : n.size ≤ bnd x := by
  rcases mem_nums.mp h with h | ⟨d, hd, h⟩ | h
  · exact (size_le_cqBnd h).trans (bnd_q x)
  · exact (size_le_exBnd h).trans (bnd_pos hd)
  · exact (size_le_cqBnd h).trans (bnd_cand x)

/-- A list of numbers fits in the encoding of `x`. -/
def ListFits (x : Instance) (l : List ℕ) : Prop := (∀ n ∈ l, n ∈ nums x) ∧ l.length ≤ bnd x

/-- An atom fits in the encoding of `x`. -/
def AtomFits (x : Instance) (α : Atom) : Prop := α.rel ∈ nums x ∧ ListFits x α.args

theorem qhead_fits (x : Instance) : ListFits x x.q.head :=
  ⟨fun _ h => mem_nums.mpr (Or.inl (mem_cqNums.mpr (Or.inl h))),
    (length_le_lbnd _).trans ((cqBnd_head _).trans (bnd_q x))⟩

theorem chead_fits (x : Instance) : ListFits x x.cand.head :=
  ⟨fun _ h => mem_nums.mpr (Or.inr (Or.inr (mem_cqNums.mpr (Or.inl h)))),
    (length_le_lbnd _).trans ((cqBnd_head _).trans (bnd_cand x))⟩

theorem qbody_fits {x : Instance} {α : Atom} (hα : α ∈ x.q.body) : AtomFits x α :=
  ⟨mem_nums.mpr (Or.inl (mem_cqNums.mpr (Or.inr ⟨α, hα, Or.inl rfl⟩))),
    fun _ h => mem_nums.mpr (Or.inl (mem_cqNums.mpr (Or.inr ⟨α, hα, Or.inr h⟩))),
    (length_le_lbnd _).trans ((atomBnd_args α).trans ((cqBnd_body hα).trans (bnd_q x)))⟩

theorem cbody_fits {x : Instance} {α : Atom} (hα : α ∈ x.cand.body) : AtomFits x α :=
  ⟨mem_nums.mpr (Or.inr (Or.inr (mem_cqNums.mpr (Or.inr ⟨α, hα, Or.inl rfl⟩)))),
    fun _ h => mem_nums.mpr (Or.inr (Or.inr (mem_cqNums.mpr (Or.inr ⟨α, hα, Or.inr h⟩)))),
    (length_le_lbnd _).trans ((atomBnd_args α).trans ((cqBnd_body hα).trans (bnd_cand x)))⟩

theorem fact_fits {x : Instance} {d : DataExample} {f : Atom} (hd : d ∈ x.pos)
    (hf : f ∈ d.facts) : AtomFits x f :=
  ⟨mem_nums.mpr (Or.inr (Or.inl ⟨d, hd, mem_exNums.mpr (Or.inl ⟨f, hf, Or.inl rfl⟩)⟩)),
    fun _ h => mem_nums.mpr (Or.inr (Or.inl ⟨d, hd, mem_exNums.mpr (Or.inl ⟨f, hf, Or.inr h⟩)⟩)),
    (length_le_lbnd _).trans ((atomBnd_args f).trans ((exBnd_fact hf).trans (bnd_pos hd)))⟩

theorem tuple_fits {x : Instance} {d : DataExample} (hd : d ∈ x.pos) : ListFits x d.tuple :=
  ⟨fun _ h => mem_nums.mpr (Or.inr (Or.inl ⟨d, hd, mem_exNums.mpr (Or.inr h)⟩)),
    (length_le_lbnd _).trans ((exBnd_tuple d).trans (bnd_pos hd))⟩

end Fits

/-! ### The relations of the encoding -/

section Enc

variable {x : Instance}

theorem listBool_iff {l : List ℕ} {i n : Option ℕ} :
    listBool l i n = true ↔ ∃ i' n', i = some i' ∧ n = some n' ∧ l[i']? = some n' := by
  cases i <;> cases n <;> simp [listBool]

theorem idx_enc (a : U x) : Idx a ↔ (idxOf a).isSome = true := Iff.rfl
theorem num_enc (a : U x) : Num a ↔ (numOf a).isSome = true := Iff.rfl
theorem qatom_enc (a : U x) : QAtom a ↔ isQA a = true := Iff.rfl
theorem catom_enc (a : U x) : CAtom a ↔ isCA a = true := Iff.rfl
theorem ex_enc (a : U x) : Ex a ↔ (exOf a).isSome = true := Iff.rfl
theorem fct_enc (a : U x) : Fct a ↔ (factEx a).isSome = true := Iff.rfl

theorem lt_enc (a b : U x) :
    Lt a b ↔ ∃ i j, idxOf a = some i ∧ idxOf b = some j ∧ i < j := by
  change relBool x cgLt ![a, b] = true ↔ _
  simp only [relBool]
  split <;> simp_all

theorem bit_enc (a b : U x) :
    Bit a b ↔ ∃ n i, numOf a = some n ∧ idxOf b = some i ∧ n.testBit i = true := by
  change relBool x cgBit ![a, b] = true ↔ _
  simp only [relBool]
  split <;> simp_all

theorem rel_enc (a b : U x) :
    Rel a b ↔ ∃ α n, atomOf a = some α ∧ numOf b = some n ∧ α.rel = n := by
  change relBool x cgRel ![a, b] = true ↔ _
  simp only [relBool]
  split <;> simp_all; omega

theorem qhead_enc (a b : U x) :
    QHead a b ↔ ∃ i n, idxOf a = some i ∧ numOf b = some n ∧ x.q.head[i]? = some n :=
  listBool_iff

theorem chead_enc (a b : U x) :
    CHead a b ↔ ∃ i n, idxOf a = some i ∧ numOf b = some n ∧ x.cand.head[i]? = some n :=
  listBool_iff

theorem factOf_enc (a b : U x) :
    FactOf a b ↔ ∃ k, factEx a = some k ∧ exOf b = some k := by
  change relBool x cgFactOf ![a, b] = true ↔ _
  simp only [relBool]
  split <;> simp_all; omega

theorem arg_enc (a b c : U x) :
    Arg a b c ↔ ∃ α i n, atomOf a = some α ∧ idxOf b = some i ∧ numOf c = some n ∧
      α.args[i]? = some n := by
  show (match atomOf a with
    | some α => listBool α.args (idxOf b) (numOf c)
    | none => false) = true ↔ _
  split
  · next α hα => simp [hα, listBool_iff]
  · next hα => simp [hα]

theorem tup_enc (a b c : U x) :
    Tup a b c ↔ ∃ k d i n, exOf a = some k ∧ x.pos[k]? = some d ∧ idxOf b = some i ∧
      numOf c = some n ∧ d.tuple[i]? = some n := by
  show (match exOf a with
    | some k => listBool (x.pos[k]?.map DataExample.tuple |>.getD []) (idxOf b) (numOf c)
    | none => false) = true ↔ _
  split
  · next k hk =>
    rcases h : x.pos[k]? with _ | d <;> simp [hk, h, listBool_iff]
  · next hk => simp [hk]

end Enc


theorem count_eq_card {β : Type} [DecidableEq β] (l : List β) (a : β) :
    l.count a = Fintype.card {k : Fin l.length // l[k] = a} := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.count_cons, ih]
    simp only [Fintype.card_subtype, List.length_cons]
    simp only [Fin.univ_succ, Finset.filter_cons, Finset.filter_map]
    split_ifs with h1 <;> simp_all

theorem card_fin_lt (n i : ℕ) (h : i ≤ n) : (Finset.univ.filter fun k : Fin n => k.1 < i).card = i := by
  have : (Finset.univ.filter fun k : Fin n => k.1 < i).map Fin.valEmbedding = Finset.range i := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

/-- The number of elements of an embedded family satisfying a property. -/
theorem card_emb {β : Type} {n : ℕ} (ι : Fin n → β) (hι : Function.Injective ι)
    (S P : β → Prop) (g : Fin n → Prop) (hS : ∀ a, S a ↔ ∃ k, ι k = a)
    (hP : ∀ k, P (ι k) ↔ g k) : Nat.card {a // S a ∧ P a} = Nat.card {k // g k} := by
  refine Nat.card_congr (Equiv.ofBijective (fun k => ⟨ι k.1, (hS _).mpr ⟨k.1, rfl⟩,
    (hP k.1).mpr k.2⟩) ⟨fun k k' h => ?_, fun a => ?_⟩).symm
  · exact Subtype.ext (hι (congrArg Subtype.val h))
  · obtain ⟨k, hk⟩ := (hS a.1).mp a.2.1
    refine ⟨⟨k, (hP k).mp (hk ▸ a.2.2)⟩, Subtype.ext ?_⟩
    exact hk

theorem testBit_lt_size {m b : ℕ} (h : m.testBit b = true) : b < m.size := by
  by_contra hb
  push Not at hb
  have : m < 2 ^ b := lt_of_lt_of_le (Nat.lt_size_self m) (Nat.pow_le_pow_right (by norm_num) hb)
  rw [Nat.testBit_lt_two_pow this] at h
  exact absurd h (by simp)

section Enc

variable {x : Instance}

theorem idxOf_some {a : U x} {i : ℕ} :
    idxOf a = some i ↔ ∃ h : i < bnd x, a = Sum.inl ⟨i, h⟩ := by
  rcases a with k | a
  · simp only [idxOf, Option.some.injEq, Sum.inl.injEq]
    constructor
    · rintro rfl; exact ⟨k.2, rfl⟩
    · rintro ⟨h, rfl⟩; rfl
  · simp [idxOf]

theorem numOf_some {a : U x} {n : ℕ} :
    numOf a = some n ↔ ∃ h : n ∈ nums x, a = Sum.inr (Sum.inl ⟨n, h⟩) := by
  rcases a with k | m | a
  · simp [numOf]
  · simp only [numOf, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq]
    constructor
    · rintro rfl; exact ⟨m.2, rfl⟩
    · rintro ⟨h, rfl⟩; rfl
  · simp [numOf]

theorem exOf_some {a : U x} {k : ℕ} :
    exOf a = some k ↔ ∃ h : k < x.pos.length,
      a = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, h⟩)))) := by
  rcases a with _ | _ | _ | _ | m | _
  · simp [exOf]
  · simp [exOf]
  · simp [exOf]
  · simp [exOf]
  · simp only [exOf, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq]
    constructor
    · rintro rfl; exact ⟨m.2, rfl⟩
    · rintro ⟨h, rfl⟩; rfl
  · simp [exOf]

theorem factEx_some {a : U x} {k : ℕ} :
    factEx a = some k ↔ ∃ f : (Σ k : Fin x.pos.length, {f : Atom // f ∈ x.pos[k].facts}),
      f.1.1 = k ∧ a = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr f)))) := by
  rcases a with _ | _ | _ | _ | _ | f
  · simp [factEx]
  · simp [factEx]
  · simp [factEx]
  · simp [factEx]
  · simp [factEx]
  · simp [factEx]

theorem isQA_true {a : U x} :
    isQA a = true ↔ ∃ k, a = Sum.inr (Sum.inr (Sum.inl k)) := by
  rcases a with _ | _ | _ | _ <;> simp [isQA]

theorem isCA_true {a : U x} :
    isCA a = true ↔ ∃ k, a = Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) := by
  rcases a with _ | _ | _ | _ | _ <;> simp [isCA]

theorem atomOf_fits {a : U x} {α : Atom} (h : atomOf a = some α) :
    AtomFits x α := by
  rcases a with _ | _ | k | k | _ | f
  · simp [atomOf] at h
  · simp [atomOf] at h
  · simp only [atomOf, Option.some.injEq] at h
    exact h ▸ qbody_fits (List.getElem_mem _)
  · simp only [atomOf, Option.some.injEq] at h
    exact h ▸ cbody_fits (List.getElem_mem _)
  · simp [atomOf] at h
  · simp only [atomOf, Option.some.injEq] at h
    exact h ▸ fact_fits (List.getElem_mem _) f.2.2

theorem rank_enc {a : U x} {i : ℕ} (h : idxOf a = some i) : rank a = i := by
  classical
  obtain ⟨hi, rfl⟩ := idxOf_some.mp h
  unfold rank
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun j : U x =>
      Idx j ∧ Lt j (Sum.inl ⟨i, hi⟩ : U x)) =
      (Finset.univ.filter fun k : Fin (bnd x) => k.1 < i).map
        ⟨fun k => (Sum.inl k : U x), Sum.inl_injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, idx_enc, lt_enc]
    rcases j with k | j
    · simp only [idxOf, Option.isSome_some, Option.some.injEq, true_and, Sum.inl.injEq]
      constructor
      · rintro ⟨_, _, rfl, rfl, hk⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k', hk', rfl⟩; exact ⟨_, _, rfl, rfl, hk'⟩
    · simp [idxOf]
  rw [this, Finset.card_map, card_fin_lt _ _ hi.le]

theorem numIs_enc {a : U x} {m : ℕ} (h : numOf a = some m) : NumIs a m := by
  refine ⟨by simp [num_enc, h], fun i hi => ?_, fun b hb => ?_⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((idx_enc i).mp hi)
    rw [rank_enc hk, bit_enc]
    simp [h, hk]
  · have hm : m ∈ nums x := (numOf_some.mp h).1
    have hb' : b < bnd x := lt_of_lt_of_le (testBit_lt_size hb) (size_le_bnd hm)
    exact ⟨Sum.inl ⟨b, hb'⟩, rfl, rank_enc rfl⟩

theorem listIs_enc {R : U x → U x → Prop} {l : List ℕ}
    (hl : ListFits x l)
    (hR : ∀ a b, R a b ↔ ∃ i n, idxOf a = some i ∧ numOf b = some n ∧ l[i]? = some n) :
    ListIs R l := by
  refine ⟨fun i n h => ?_, fun j hj => ?_⟩
  · obtain ⟨i', n', hi, hn, hl'⟩ := (hR i n).mp h
    exact ⟨by simp [idx_enc, hi], n', by rw [rank_enc hi]; exact hl', numIs_enc hn⟩
  · have hjb : j < bnd x := lt_of_lt_of_le hj hl.2
    exact ⟨Sum.inl ⟨j, hjb⟩, Sum.inr (Sum.inl ⟨l[j], hl.1 _ (List.getElem_mem hj)⟩), rfl,
      rank_enc rfl, (hR _ _).mpr ⟨j, l[j], rfl, rfl, by simp [hj]⟩⟩

theorem atomIs_enc {a : U x} {α : Atom} (h : atomOf a = some α) : AtomIs a α := by
  have hf := atomOf_fits h
  refine ⟨⟨Sum.inr (Sum.inl ⟨α.rel, hf.1⟩), (rel_enc _ _).mpr ⟨α, α.rel, h, rfl, rfl⟩⟩,
    fun n hn => ?_, listIs_enc hf.2 fun b c => ?_⟩
  · obtain ⟨β, m, hβ, hm, hrel⟩ := (rel_enc _ _).mp hn
    rw [h, Option.some.injEq] at hβ
    subst hβ
    rw [hrel]
    exact numIs_enc hm
  · rw [arg_enc]
    simp [h]

theorem atomIs_enc_iff {a : U x} {α β : Atom} (h : atomOf a = some α) :
    AtomIs a β ↔ α = β :=
  ⟨fun hb => atomIs_unique (atomIs_enc h) hb, fun hb => hb ▸ atomIs_enc h⟩

theorem bodyIs_q : BodyIs (QAtom (A := U x)) x.q.body := by
  refine ⟨fun a ha => ?_, fun α => ?_⟩
  · obtain ⟨k, rfl⟩ := isQA_true.mp ha
    exact ⟨_, atomIs_enc rfl⟩
  · rw [count_eq_card, ← Nat.card_eq_fintype_card]
    refine (card_emb (fun k => (Sum.inr (Sum.inr (Sum.inl k)) : U x))
      (fun k k' h => by simpa using h) QAtom (fun a => AtomIs a α) (fun k => x.q.body[k] = α)
      (fun a => by rw [qatom_enc, isQA_true]; exact exists_congr fun k => eq_comm)
      (fun k => atomIs_enc_iff rfl)).symm

theorem bodyIs_c : BodyIs (CAtom (A := U x)) x.cand.body := by
  refine ⟨fun a ha => ?_, fun α => ?_⟩
  · obtain ⟨k, rfl⟩ := isCA_true.mp ha
    exact ⟨_, atomIs_enc rfl⟩
  · rw [count_eq_card, ← Nat.card_eq_fintype_card]
    refine (card_emb (fun k => (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : U x))
      (fun k k' h => by simpa using h) CAtom (fun a => AtomIs a α)
      (fun k => x.cand.body[k] = α)
      (fun a => by rw [catom_enc, isCA_true]; exact exists_congr fun k => eq_comm)
      (fun k => atomIs_enc_iff rfl)).symm

theorem exIs_enc (k : Fin x.pos.length) :
    ExIs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : U x) x.pos[k] := by
  refine ⟨fun f => ⟨fun hf => ?_, fun ⟨g, hg, hgf⟩ => ?_⟩,
    listIs_enc (tuple_fits (List.getElem_mem _)) fun b c => ?_⟩
  · refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, f, hf⟩)))), ?_, atomIs_enc rfl⟩
    exact (factOf_enc _ _).mpr ⟨k.1, rfl, rfl⟩
  · obtain ⟨k', hk', he⟩ := (factOf_enc _ _).mp hg
    simp only [exOf, Option.some.injEq] at he
    obtain ⟨⟨k'', f', hf'⟩, hk'', rfl⟩ := factEx_some.mp hk'
    have hkk : k'' = k := Fin.ext (hk''.trans he.symm)
    subst hkk
    have := (atomIs_enc_iff (a := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      ⟨k'', f', hf'⟩)))) : U x)) rfl).mp hgf
    exact this ▸ hf'
  · rw [tup_enc]
    simp [exOf]

theorem exIs_enc_iff (k : Fin x.pos.length) (d : DataExample) :
    ExIs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : U x) d ↔
      x.pos[k] = d :=
  ⟨fun h => exIs_unique (exIs_enc k) h, fun h => h ▸ exIs_enc k⟩

theorem posIs_enc : PosIs (A := U x) x.pos := by
  refine ⟨fun a ha => ?_, fun d => ?_⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((ex_enc a).mp ha)
    obtain ⟨h, rfl⟩ := exOf_some.mp hk
    exact ⟨_, exIs_enc ⟨k, h⟩⟩
  · rw [count_eq_card, ← Nat.card_eq_fintype_card]
    refine (card_emb (fun k => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) :
      U x)) (fun k k' h => by simpa using h) Ex (fun a => ExIs a d) (fun k => x.pos[k] = d)
      (fun a => ?_)
      (fun k => exIs_enc_iff k d)).symm
    rw [ex_enc, Option.isSome_iff_exists]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨h, rfl⟩ := exOf_some.mp hk
      exact ⟨⟨k, h⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.1, rfl⟩

theorem reads_enc (x : Instance) : Reads (U x) x :=
  ⟨listIs_enc (qhead_fits x) (qhead_enc (x := x)), bodyIs_q, posIs_enc,
    listIs_enc (chead_fits x) (chead_enc (x := x)), bodyIs_c⟩

end Enc


/-! ### Well-formedness -/

section WF

variable (A : Type) [L.Structure A]

/-- The well-formedness condition, as a Lean proposition: the conjunction of the clauses
of `wfSentence`, in the same order. -/
def WFProp : Prop :=
  -- every element has exactly one sort
  (∀ a : A, Idx a ∨ Num a ∨ QAtom a ∨ CAtom a ∨ Ex a ∨ Fct a) ∧
  (∀ a : A, (Idx a → ¬Num a ∧ ¬QAtom a ∧ ¬CAtom a ∧ ¬Ex a ∧ ¬Fct a) ∧
    (Num a → ¬QAtom a ∧ ¬CAtom a ∧ ¬Ex a ∧ ¬Fct a) ∧ (QAtom a → ¬CAtom a ∧ ¬Ex a ∧ ¬Fct a) ∧
    (CAtom a → ¬Ex a ∧ ¬Fct a) ∧ (Ex a → ¬Fct a)) ∧
  -- `lt` is a strict linear order on the indices
  (∀ i j : A, Lt i j → Idx i ∧ Idx j) ∧
  (∀ i : A, ¬Lt i i) ∧
  (∀ i j k : A, Lt i j → Lt j k → Lt i k) ∧
  (∀ i j : A, Idx i → Idx j → Lt i j ∨ i = j ∨ Lt j i) ∧
  -- bits: distinct numbers have distinct binary representations
  (∀ n i : A, Bit n i → Num n ∧ Idx i) ∧
  (∀ n n' : A, Num n → Num n' → (∀ i : A, Idx i → (Bit n i ↔ Bit n' i)) → n = n') ∧
  -- every atom or fact has exactly one relation symbol
  (∀ a n : A, Rel a n → (QAtom a ∨ CAtom a ∨ Fct a) ∧ Num n) ∧
  (∀ a n n' : A, Rel a n → Rel a n' → n = n') ∧
  (∀ a : A, QAtom a ∨ CAtom a ∨ Fct a → ∃ n : A, Rel a n) ∧
  -- the heads of `q` and `q'` are lists of numbers
  (∀ i n : A, QHead i n → Idx i ∧ Num n) ∧
  (∀ i n n' : A, QHead i n → QHead i n' → n = n') ∧
  (∀ i n j : A, QHead i n → Lt j i → ∃ n' : A, QHead j n') ∧
  (∀ i n : A, CHead i n → Idx i ∧ Num n) ∧
  (∀ i n n' : A, CHead i n → CHead i n' → n = n') ∧
  (∀ i n j : A, CHead i n → Lt j i → ∃ n' : A, CHead j n') ∧
  -- the arguments of an atom or fact form a list of numbers
  (∀ a i n : A, Arg a i n → (QAtom a ∨ CAtom a ∨ Fct a) ∧ Idx i ∧ Num n) ∧
  (∀ a i n n' : A, Arg a i n → Arg a i n' → n = n') ∧
  (∀ a i n j : A, Arg a i n → Lt j i → ∃ n' : A, Arg a j n') ∧
  -- the tuple of an example is a list of numbers
  (∀ e i n : A, Tup e i n → Ex e ∧ Idx i ∧ Num n) ∧
  (∀ e i n n' : A, Tup e i n → Tup e i n' → n = n') ∧
  (∀ e i n j : A, Tup e i n → Lt j i → ∃ n' : A, Tup e j n') ∧
  -- every fact belongs to exactly one example, whose facts are pairwise distinct
  (∀ f e : A, FactOf f e → Fct f ∧ Ex e) ∧
  (∀ f e e' : A, FactOf f e → FactOf f e' → e = e') ∧
  (∀ f : A, Fct f → ∃ e : A, FactOf f e) ∧
  (∀ f f' e : A, FactOf f e → FactOf f' e → (∀ n : A, Rel f n ↔ Rel f' n) →
    (∀ i n : A, Arg f i n ↔ Arg f' i n) → f = f') ∧
  -- every number occurs in the instance
  (∀ n : A, Num n → (∃ a : A, Rel a n) ∨ (∃ i : A, QHead i n) ∨ (∃ i : A, CHead i n) ∨
    (∃ a i : A, Arg a i n) ∨ (∃ e i : A, Tup e i n)) ∧
  -- every index is at most a position in use
  (∀ i : A, Idx i → ∃ j : A, ¬Lt j i ∧ ((∃ n : A, Bit n j) ∨ (∃ n : A, QHead j n) ∨
    (∃ n : A, CHead j n) ∨ (∃ a n : A, Arg a j n) ∨ (∃ e n : A, Tup e j n)))

end WF

/-- The well-formedness sentence: the conjunction of the clauses of `WFProp`, written as
first-order sentences over `L`, in the same order. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ a, cgIdx(a) ∨ cgNum(a) ∨ cgQatom(a) ∨ cgCatom(a) ∨ cgEx(a) ∨ cgFact(a)) ⊓
  ((fo% ∀ a, (cgIdx(a) → ¬ cgNum(a) ∧ ¬ cgQatom(a) ∧ ¬ cgCatom(a) ∧ ¬ cgEx(a) ∧ ¬ cgFact(a)) ∧
    (cgNum(a) → ¬ cgQatom(a) ∧ ¬ cgCatom(a) ∧ ¬ cgEx(a) ∧ ¬ cgFact(a)) ∧
    (cgQatom(a) → ¬ cgCatom(a) ∧ ¬ cgEx(a) ∧ ¬ cgFact(a)) ∧
    (cgCatom(a) → ¬ cgEx(a) ∧ ¬ cgFact(a)) ∧ (cgEx(a) → ¬ cgFact(a))) ⊓
  ((fo% ∀ i j, cgLt(i, j) → cgIdx(i) ∧ cgIdx(j)) ⊓
  ((fo% ∀ i, ¬ cgLt(i, i)) ⊓
  ((fo% ∀ i j k, cgLt(i, j) → cgLt(j, k) → cgLt(i, k)) ⊓
  ((fo% ∀ i j, cgIdx(i) → cgIdx(j) → cgLt(i, j) ∨ i ≐ j ∨ cgLt(j, i)) ⊓
  ((fo% ∀ n i, cgBit(n, i) → cgNum(n) ∧ cgIdx(i)) ⊓
  ((fo% ∀ n n', cgNum(n) → cgNum(n') → (∀ i, cgIdx(i) → (cgBit(n, i) ↔ cgBit(n', i))) →
    n ≐ n') ⊓
  ((fo% ∀ a n, cgRel(a, n) → (cgQatom(a) ∨ cgCatom(a) ∨ cgFact(a)) ∧ cgNum(n)) ⊓
  ((fo% ∀ a n n', cgRel(a, n) → cgRel(a, n') → n ≐ n') ⊓
  ((fo% ∀ a, cgQatom(a) ∨ cgCatom(a) ∨ cgFact(a) → ∃ n, cgRel(a, n)) ⊓
  ((fo% ∀ i n, cgQhead(i, n) → cgIdx(i) ∧ cgNum(n)) ⊓
  ((fo% ∀ i n n', cgQhead(i, n) → cgQhead(i, n') → n ≐ n') ⊓
  ((fo% ∀ i n j, cgQhead(i, n) → cgLt(j, i) → ∃ n', cgQhead(j, n')) ⊓
  ((fo% ∀ i n, cgChead(i, n) → cgIdx(i) ∧ cgNum(n)) ⊓
  ((fo% ∀ i n n', cgChead(i, n) → cgChead(i, n') → n ≐ n') ⊓
  ((fo% ∀ i n j, cgChead(i, n) → cgLt(j, i) → ∃ n', cgChead(j, n')) ⊓
  ((fo% ∀ a i n, cgArg(a, i, n) → (cgQatom(a) ∨ cgCatom(a) ∨ cgFact(a)) ∧ cgIdx(i) ∧
    cgNum(n)) ⊓
  ((fo% ∀ a i n n', cgArg(a, i, n) → cgArg(a, i, n') → n ≐ n') ⊓
  ((fo% ∀ a i n j, cgArg(a, i, n) → cgLt(j, i) → ∃ n', cgArg(a, j, n')) ⊓
  ((fo% ∀ e i n, cgTup(e, i, n) → cgEx(e) ∧ cgIdx(i) ∧ cgNum(n)) ⊓
  ((fo% ∀ e i n n', cgTup(e, i, n) → cgTup(e, i, n') → n ≐ n') ⊓
  ((fo% ∀ e i n j, cgTup(e, i, n) → cgLt(j, i) → ∃ n', cgTup(e, j, n')) ⊓
  ((fo% ∀ f e, cgFactOf(f, e) → cgFact(f) ∧ cgEx(e)) ⊓
  ((fo% ∀ f e e', cgFactOf(f, e) → cgFactOf(f, e') → e ≐ e') ⊓
  ((fo% ∀ f, cgFact(f) → ∃ e, cgFactOf(f, e)) ⊓
  ((fo% ∀ f f' e, cgFactOf(f, e) → cgFactOf(f', e) → (∀ n, cgRel(f, n) ↔ cgRel(f', n)) →
    (∀ i n, cgArg(f, i, n) ↔ cgArg(f', i, n)) → f ≐ f') ⊓
  ((fo% ∀ n, cgNum(n) → (∃ a, cgRel(a, n)) ∨ (∃ i, cgQhead(i, n)) ∨ (∃ i, cgChead(i, n)) ∨
    (∃ a i, cgArg(a, i, n)) ∨ (∃ e i, cgTup(e, i, n))) ⊓
  (fo% ∀ i, cgIdx(i) → ∃ j, ¬ cgLt(j, i) ∧ ((∃ n, cgBit(n, j)) ∨ (∃ n, cgQhead(j, n)) ∨
    (∃ n, cgChead(j, n)) ∨ (∃ a n, cgArg(a, j, n)) ∨ (∃ e n, cgTup(e, j, n)))))))))))))))))))))))))))))))

@[simp] private theorem cons_two {A : Type} {n : ℕ} (a b c : A) (f : Fin n → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (n + 3) → A) 2 = c := rfl
@[simp] private theorem cons_three {A : Type} {n : ℕ} (a b c d : A) (f : Fin n → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f))) : Fin (n + 4) → A) 3 = d := rfl

theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two, cons_three]
  exact Iff.rfl

/-- Well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence


section EncWF

variable {x : Instance}

theorem elem_idx {a : U x} (h : Idx a) : ∃ k, ∃ hk : k < bnd x, a = Sum.inl ⟨k, hk⟩ := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((idx_enc a).mp h)
  exact ⟨k, idxOf_some.mp hk⟩

theorem elem_num {a : U x} (h : Num a) :
    ∃ m, ∃ hm : m ∈ nums x, a = Sum.inr (Sum.inl ⟨m, hm⟩) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((num_enc a).mp h)
  exact ⟨m, numOf_some.mp hm⟩

theorem idxOf_inj {a b : U x} {k : ℕ} (ha : idxOf a = some k) (hb : idxOf b = some k) :
    a = b := by
  obtain ⟨_, rfl⟩ := idxOf_some.mp ha
  obtain ⟨_, rfl⟩ := idxOf_some.mp hb
  rfl

theorem numOf_inj {a b : U x} {k : ℕ} (ha : numOf a = some k) (hb : numOf b = some k) :
    a = b := by
  obtain ⟨_, rfl⟩ := numOf_some.mp ha
  obtain ⟨_, rfl⟩ := numOf_some.mp hb
  rfl

theorem exOf_inj {a b : U x} {k : ℕ} (ha : exOf a = some k) (hb : exOf b = some k) :
    a = b := by
  obtain ⟨_, rfl⟩ := exOf_some.mp ha
  obtain ⟨_, rfl⟩ := exOf_some.mp hb
  rfl

theorem atomLike_iff {a : U x} : (QAtom a ∨ CAtom a ∨ Fct a) ↔ ∃ α, atomOf a = some α := by
  rw [qatom_enc, catom_enc, fct_enc]
  rcases a with _ | _ | _ | _ | _ | _ <;> simp [isQA, isCA, factEx, atomOf]

theorem listRel_wf {R : U x → U x → Prop} {l : List ℕ} (hl : ListFits x l)
    (hR : ∀ a b, R a b ↔ ∃ i n, idxOf a = some i ∧ numOf b = some n ∧ l[i]? = some n) :
    (∀ i n, R i n → Idx i ∧ Num n) ∧ (∀ i n n', R i n → R i n' → n = n') ∧
      (∀ i n j, R i n → Lt j i → ∃ n', R j n') := by
  refine ⟨fun i n h => ?_, fun i n n' h h' => ?_, fun i n j h hj => ?_⟩
  · obtain ⟨i', n', hi, hn, -⟩ := (hR i n).mp h
    exact ⟨(idx_enc i).mpr (by simp [hi]), (num_enc n).mpr (by simp [hn])⟩
  · obtain ⟨i₁, m₁, hi₁, hn₁, hl₁⟩ := (hR i n).mp h
    obtain ⟨i₂, m₂, hi₂, hn₂, hl₂⟩ := (hR i n').mp h'
    rw [hi₁, Option.some.injEq] at hi₂
    subst hi₂
    rw [hl₁, Option.some.injEq] at hl₂
    subst hl₂
    exact numOf_inj hn₁ hn₂
  · obtain ⟨k, m, hk, -, hlk⟩ := (hR i n).mp h
    obtain ⟨k₂, k₁, hj', hk₁, hlt⟩ := (lt_enc j i).mp hj
    rw [hk, Option.some.injEq] at hk₁
    subst hk₁
    have hkl : k < l.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hlk
      exact absurd hlk (by simp)
    have hk₂ : k₂ < l.length := by omega
    exact ⟨Sum.inr (Sum.inl ⟨l[k₂], hl.1 _ (List.getElem_mem hk₂)⟩),
      (hR _ _).mpr ⟨k₂, l[k₂], hj', rfl, by simp [hk₂]⟩⟩

theorem listRel_last {R : U x → U x → Prop} {l : List ℕ} (hl : ListFits x l)
    (hR : ∀ a b, R a b ↔ ∃ i n, idxOf a = some i ∧ numOf b = some n ∧ l[i]? = some n)
    {k : ℕ} (hk : k < l.length) :
    ∃ j, ∃ hj : j < bnd x, k ≤ j ∧ ∃ n, R (Sum.inl ⟨j, hj⟩) n := by
  have hj : l.length - 1 < bnd x := by have := hl.2; omega
  have hj' : l.length - 1 < l.length := by omega
  exact ⟨l.length - 1, hj, by omega,
    Sum.inr (Sum.inl ⟨l[l.length - 1], hl.1 _ (List.getElem_mem hj')⟩),
    (hR _ _).mpr ⟨_, _, rfl, rfl, by simp [hj']⟩⟩

theorem arg_rel {a : U x} {α : Atom} (h : atomOf a = some α) (b c : U x) :
    Arg a b c ↔ ∃ i n, idxOf b = some i ∧ numOf c = some n ∧ α.args[i]? = some n := by
  rw [arg_enc]
  simp [h]

theorem tup_rel (k : Fin x.pos.length) (b c : U x) :
    Tup (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : U x) b c ↔
      ∃ i n, idxOf b = some i ∧ numOf c = some n ∧ x.pos[k].tuple[i]? = some n := by
  rw [tup_enc]
  simp [exOf]

theorem topBit {m : ℕ} (h : 0 < m.size) : m.testBit (m.size - 1) = true := by
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
  · exact Nat.lt_size.mp (by omega)
  · rw [Nat.sub_add_cancel h]; exact Nat.lt_size_self m

end EncWF


section EncWF2

variable {x : Instance}

theorem list_split {l : List ℕ} {k : ℕ} (hl : ListFits x l) (hk : k < lbnd l) :
    (∃ m ∈ nums x, k < m.size) ∨ k < l.length := by
  unfold lbnd at hk
  rcases lt_max_iff.mp hk with h | h
  · exact Or.inr h
  · obtain ⟨m, hm, hk⟩ := lt_lmax_iff.mp h
    exact Or.inl ⟨m, hl.1 m hm, hk⟩

theorem atom_split {a : U x} {α : Atom} {k : ℕ} (ha : atomOf a = some α) (hk : k < atomBnd α) :
    (∃ m ∈ nums x, k < m.size) ∨ ∃ a : U x, ∃ α, atomOf a = some α ∧ k < α.args.length := by
  have hf := atomOf_fits ha
  unfold atomBnd at hk
  rcases lt_max_iff.mp hk with h | h
  · exact Or.inl ⟨α.rel, hf.1, h⟩
  · rcases list_split hf.2 h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a, α, ha, h⟩

theorem lt_bnd {k : ℕ} (h : k < bnd x) :
    (∃ m ∈ nums x, k < m.size) ∨ k < x.q.head.length ∨ k < x.cand.head.length ∨
      (∃ a : U x, ∃ α, atomOf a = some α ∧ k < α.args.length) ∨
      (∃ i : Fin x.pos.length, k < x.pos[i].tuple.length) := by
  unfold bnd at h
  rcases lt_max_iff.mp h with h | h
  · unfold cqBnd at h
    rcases lt_max_iff.mp h with h | h
    · rcases list_split (qhead_fits x) h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨α, hα, hk⟩ := lt_lmax_iff.mp h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
      rcases atom_split (a := (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩)) : U x)) rfl hk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases lt_max_iff.mp h with h | h
  · obtain ⟨d, hd, hk⟩ := lt_lmax_iff.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    unfold exBnd at hk
    rcases lt_max_iff.mp hk with h | h
    · rcases list_split (tuple_fits hd) h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, h⟩)))
    · obtain ⟨f, hf, hk⟩ := Finset.lt_sup_iff.mp h
      rcases atom_split (a := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          ⟨⟨i, hi⟩, f, hf⟩)))) : U x)) rfl hk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · unfold cqBnd at h
    rcases lt_max_iff.mp h with h | h
    · rcases list_split (chead_fits x) h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨α, hα, hk⟩ := lt_lmax_iff.mp h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
      rcases atom_split (a := (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩))) : U x)) rfl hk with
        h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem wf_enc (x : Instance) : WFProp (U x) := by
  have hqh := listRel_wf (qhead_fits x) (qhead_enc (x := x))
  have hch := listRel_wf (chead_fits x) (chead_enc (x := x))
  refine ⟨fun a => ?_, fun a => ?_, fun i j h => ?_, fun i h => ?_, fun i j k h1 h2 => ?_,
    fun i j hi hj => ?_, fun n i h => ?_, fun n n' hn hn' hb => ?_, fun a n h => ?_,
    fun a n n' h h' => ?_, fun a ha => ?_, hqh.1, hqh.2.1, hqh.2.2, hch.1, hch.2.1, hch.2.2,
    fun a i n h => ?_, fun a i n n' h h' => ?_, fun a i n j h hj => ?_,
    fun e i n h => ?_, fun e i n n' h h' => ?_, fun e i n j h hj => ?_,
    fun f e h => ?_, fun f e e' h h' => ?_, fun f hf => ?_, fun f f' e h h' hrel harg => ?_,
    fun n hn => ?_, fun i hi => ?_⟩
  · rw [idx_enc, num_enc, qatom_enc, catom_enc, ex_enc, fct_enc]
    rcases a with _ | _ | _ | _ | _ | _ <;> simp [idxOf, numOf, isQA, isCA, exOf, factEx]
  · rw [idx_enc, num_enc, qatom_enc, catom_enc, ex_enc, fct_enc]
    rcases a with _ | _ | _ | _ | _ | _ <;> simp [idxOf, numOf, isQA, isCA, exOf, factEx]
  · obtain ⟨a, b, ha, hb, -⟩ := (lt_enc i j).mp h
    exact ⟨(idx_enc i).mpr (by simp [ha]), (idx_enc j).mpr (by simp [hb])⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := (lt_enc i i).mp h
    rw [ha, Option.some.injEq] at hb
    omega
  · obtain ⟨a, b, ha, hb, hab⟩ := (lt_enc _ _).mp h1
    obtain ⟨b', c, hb', hc, hbc⟩ := (lt_enc _ _).mp h2
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    exact (lt_enc _ _).mpr ⟨a, c, ha, hc, by omega⟩
  · obtain ⟨a, ha, rfl⟩ := elem_idx hi
    obtain ⟨b, hb, rfl⟩ := elem_idx hj
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl ((lt_enc _ _).mpr ⟨a, b, rfl, rfl, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((lt_enc _ _).mpr ⟨b, a, rfl, rfl, h⟩))
  · obtain ⟨m, k, hm, hk, -⟩ := (bit_enc n i).mp h
    exact ⟨(num_enc n).mpr (by simp [hm]), (idx_enc i).mpr (by simp [hk])⟩
  · obtain ⟨m, hm, rfl⟩ := elem_num hn
    obtain ⟨m', hm', rfl⟩ := elem_num hn'
    have : m = m' := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      by_cases hi : i < bnd x
      · have := hb (Sum.inl ⟨i, hi⟩) ((idx_enc _).mpr rfl)
        rw [bit_enc, bit_enc] at this
        simp only [numOf, idxOf, Option.some.injEq, exists_and_left,
          exists_eq_left'] at this
        exact Bool.eq_iff_iff.mpr this
      · have h1 : m.testBit i = false := by
          by_contra hc
          exact hi (lt_of_lt_of_le (testBit_lt_size (by simpa using hc)) (size_le_bnd hm))
        have h2 : m'.testBit i = false := by
          by_contra hc
          exact hi (lt_of_lt_of_le (testBit_lt_size (by simpa using hc)) (size_le_bnd hm'))
        rw [h1, h2]
    subst this
    rfl
  · obtain ⟨α, m, ha, hn, -⟩ := (rel_enc a n).mp h
    exact ⟨atomLike_iff.mpr ⟨α, ha⟩, (num_enc n).mpr (by simp [hn])⟩
  · obtain ⟨α, m, ha, hn, hr⟩ := (rel_enc a n).mp h
    obtain ⟨α', m', ha', hn', hr'⟩ := (rel_enc a n').mp h'
    rw [ha, Option.some.injEq] at ha'
    subst ha'
    rw [← hr'] at hn'
    rw [← hr] at hn
    exact numOf_inj hn hn'
  · obtain ⟨α, hα⟩ := atomLike_iff.mp ha
    exact ⟨Sum.inr (Sum.inl ⟨α.rel, (atomOf_fits hα).1⟩),
      (rel_enc _ _).mpr ⟨α, α.rel, hα, rfl, rfl⟩⟩
  · obtain ⟨α, k, m, ha, hi, hn, -⟩ := (arg_enc a i n).mp h
    exact ⟨atomLike_iff.mpr ⟨α, ha⟩, (idx_enc i).mpr (by simp [hi]),
      (num_enc n).mpr (by simp [hn])⟩
  · obtain ⟨α, -, -, ha, -⟩ := (arg_enc a i n).mp h
    exact (listRel_wf (atomOf_fits ha).2 (arg_rel ha)).2.1 i n n' h h'
  · obtain ⟨α, -, -, ha, -⟩ := (arg_enc a i n).mp h
    exact (listRel_wf (atomOf_fits ha).2 (arg_rel ha)).2.2 i n j h hj
  · obtain ⟨k, d, j, m, he, -, hi, hn, -⟩ := (tup_enc e i n).mp h
    exact ⟨(ex_enc e).mpr (by simp [he]), (idx_enc i).mpr (by simp [hi]),
      (num_enc n).mpr (by simp [hn])⟩
  · obtain ⟨k, -, -, -, he, -⟩ := (tup_enc e i n).mp h
    obtain ⟨hk, rfl⟩ := exOf_some.mp he
    exact (listRel_wf (tuple_fits (List.getElem_mem hk)) (tup_rel ⟨k, hk⟩)).2.1 i n n' h h'
  · obtain ⟨k, -, -, -, he, -⟩ := (tup_enc e i n).mp h
    obtain ⟨hk, rfl⟩ := exOf_some.mp he
    exact (listRel_wf (tuple_fits (List.getElem_mem hk)) (tup_rel ⟨k, hk⟩)).2.2 i n j h hj
  · obtain ⟨k, hf, he⟩ := (factOf_enc f e).mp h
    exact ⟨(fct_enc f).mpr (by simp [hf]), (ex_enc e).mpr (by simp [he])⟩
  · obtain ⟨k, hf, he⟩ := (factOf_enc f e).mp h
    obtain ⟨k', hf', he'⟩ := (factOf_enc f e').mp h'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    exact exOf_inj he he'
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((fct_enc f).mp hf)
    obtain ⟨g, -, rfl⟩ := factEx_some.mp hk
    exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl g.1)))),
      (factOf_enc _ _).mpr ⟨g.1.1, rfl, rfl⟩⟩
  · obtain ⟨k, hf, he⟩ := (factOf_enc f e).mp h
    obtain ⟨k', hf', he'⟩ := (factOf_enc f' e).mp h'
    rw [he, Option.some.injEq] at he'
    subst he'
    obtain ⟨⟨i, φ, hφ⟩, hi, rfl⟩ := factEx_some.mp hf
    obtain ⟨⟨i', φ', hφ'⟩, hi', rfl⟩ := factEx_some.mp hf'
    have hii : i = i' := Fin.ext (hi.trans hi'.symm)
    subst hii
    have hR : (Rel (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, φ, hφ⟩)))) : U x)) =
        Rel (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, φ', hφ'⟩)))) : U x) :=
      funext fun n => propext (hrel n)
    have hA : (Arg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, φ, hφ⟩)))) : U x)) =
        Arg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, φ', hφ'⟩)))) : U x) :=
      funext fun j => funext fun n => propext (harg j n)
    have h1 := atomIs_enc (x := x)
      (a := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, φ, hφ⟩))))) rfl
    unfold AtomIs at h1
    rw [hR, hA] at h1
    have hφφ : φ = φ' := atomIs_unique h1 (atomIs_enc rfl)
    subst hφφ
    rfl
  · obtain ⟨m, hm, rfl⟩ := elem_num hn
    rcases mem_nums.mp hm with h | ⟨d, hd, h⟩ | h
    · rcases mem_cqNums.mp h with h | ⟨α, hα, rfl | h⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr (Or.inl ⟨Sum.inl ⟨j, lt_of_lt_of_le hj (qhead_fits x).2⟩,
          (qhead_enc _ _).mpr ⟨j, _, rfl, rfl, by simp [hj]⟩⟩)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
        exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩)), (rel_enc _ _).mpr ⟨_, _, rfl, rfl, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩)),
          Sum.inl ⟨i, lt_of_lt_of_le hi (qbody_fits (List.getElem_mem hj)).2.2⟩,
          (arg_enc _ _ _).mpr ⟨_, i, _, rfl, rfl, rfl, by simp [hi]⟩⟩)))
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      rcases mem_exNums.mp h with ⟨f, hf, rfl | h⟩ | h
      · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨k, hk⟩, f, hf⟩)))),
          (rel_enc _ _).mpr ⟨_, _, rfl, rfl, rfl⟩⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨k, hk⟩, f, hf⟩)))),
          Sum.inl ⟨i, lt_of_lt_of_le hi (fact_fits hd hf).2.2⟩,
          (arg_enc _ _ _).mpr ⟨_, i, _, rfl, rfl, rfl, by simp [hi]⟩⟩)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩)))),
          Sum.inl ⟨i, lt_of_lt_of_le hi (tuple_fits hd).2⟩,
          (tup_rel ⟨k, hk⟩ _ _).mpr ⟨i, _, rfl, rfl, by simp [hi]⟩⟩)))
    · rcases mem_cqNums.mp h with h | ⟨α, hα, rfl | h⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr (Or.inr (Or.inl ⟨Sum.inl ⟨j, lt_of_lt_of_le hj (chead_fits x).2⟩,
          (chead_enc _ _).mpr ⟨j, _, rfl, rfl, by simp [hj]⟩⟩))
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
        exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩))),
          (rel_enc _ _).mpr ⟨_, _, rfl, rfl, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hα
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩))),
          Sum.inl ⟨i, lt_of_lt_of_le hi (cbody_fits (List.getElem_mem hj)).2.2⟩,
          (arg_enc _ _ _).mpr ⟨_, i, _, rfl, rfl, rfl, by simp [hi]⟩⟩)))
  · obtain ⟨k, hk, rfl⟩ := elem_idx hi
    have hnl : ∀ j (hj : j < bnd x), k ≤ j →
        ¬Lt (Sum.inl ⟨j, hj⟩ : U x) (Sum.inl ⟨k, hk⟩) := by
      intro j hj hkj hlt
      obtain ⟨a, b, ha, hb, hab⟩ := (lt_enc _ _).mp hlt
      simp only [idxOf, Option.some.injEq] at ha hb
      omega
    rcases lt_bnd hk with ⟨m, hm, hkm⟩ | h | h | ⟨a, α, ha, h⟩ | ⟨i, h⟩
    · have hj : m.size - 1 < bnd x := by have := size_le_bnd hm; omega
      exact ⟨Sum.inl ⟨m.size - 1, hj⟩, hnl _ hj (by omega), Or.inl ⟨Sum.inr (Sum.inl ⟨m, hm⟩),
        (bit_enc _ _).mpr ⟨m, _, rfl, rfl, topBit (by omega)⟩⟩⟩
    · obtain ⟨j, hj, hkj, n, hn⟩ := listRel_last (qhead_fits x) (qhead_enc (x := x)) h
      exact ⟨_, hnl j hj hkj, Or.inr (Or.inl ⟨n, hn⟩)⟩
    · obtain ⟨j, hj, hkj, n, hn⟩ := listRel_last (chead_fits x) (chead_enc (x := x)) h
      exact ⟨_, hnl j hj hkj, Or.inr (Or.inr (Or.inl ⟨n, hn⟩))⟩
    · obtain ⟨j, hj, hkj, n, hn⟩ := listRel_last (atomOf_fits ha).2 (arg_rel ha) h
      exact ⟨_, hnl j hj hkj, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, n, hn⟩)))⟩
    · obtain ⟨j, hj, hkj, n, hn⟩ :=
        listRel_last (tuple_fits (List.getElem_mem i.2)) (tup_rel i) h
      exact ⟨_, hnl j hj hkj, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, n, hn⟩)))⟩

end EncWF2


/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and represents a yes-instance. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun x => by
  change Problem.IsYes x ↔ wellFormed (U x) ∧ problem (U x)
  rw [problem_iff_of_reads (reads_enc x)]
  exact ⟨fun h => ⟨(realize_wfSentence _).mpr (wf_enc x), h⟩, And.right⟩

/-! ### The decoder -/

/-- The number with the given bits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBits bs)

theorem testBit_ofBits (bs : List Bool) (r : ℕ) : (ofBits bs).testBit r = bs.getD r false := by
  induction bs generalizing r with
  | nil => simp [ofBits]
  | cons b bs ih =>
    cases r with
    | zero => simp [ofBits]
    | succ r => simp [ofBits, Nat.testBit_bit_succ, ih]

section Decoder

variable (S : FinPresentation L)

instance decRelMap {n : ℕ} (R : L.Relations n) (v : Fin n → Fin S.card) :
    Decidable (RelMap R v) :=
  inferInstanceAs (Decidable (S.relBool R v = true))

instance : DecidablePred (Idx (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (Num (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (QAtom (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (CAtom (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (Ex (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (Fct (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidableRel (Lt (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (Bit (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (Rel (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (QHead (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (CHead (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (FactOf (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance (a : Fin S.card) : DecidableRel (Arg a) := fun _ _ => decRelMap S _ _
instance (e : Fin S.card) : DecidableRel (Tup e) := fun _ _ => decRelMap S _ _

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
instance decWF : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp
  infer_instance

/-- The position of an index of a presented structure. -/
def dRank (i : Fin S.card) : ℕ := (Finset.univ.filter fun j => Idx j ∧ Lt j i).card

/-- The value of a number element of a presented structure. -/
def dVal (n : Fin S.card) : ℕ :=
  ofBits ((List.range (S.card + 1)).map fun r => decide (∃ i, Idx i ∧ dRank S i = r ∧ Bit n i))

/-- The list of numbers represented by a relation from indices to numbers. -/
def dList (R : Fin S.card → Fin S.card → Prop) [DecidableRel R] : List ℕ :=
  (List.range (Finset.univ.filter fun i => Idx i ∧ ∃ n, R i n).card).map fun r =>
    match (List.finRange S.card).find? (fun n => decide (∃ i, Idx i ∧ dRank S i = r ∧ R i n)) with
    | some n => dVal S n
    | none => 0

/-- The relation symbol of an atom or fact element. -/
def dRel (a : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun n => decide (Rel a n)) with
  | some n => dVal S n
  | none => 0

/-- The atom represented by an atom or fact element. -/
def dAtom (a : Fin S.card) : Atom := ⟨dRel S a, dList S (Arg a)⟩

/-- The data example represented by an example element. -/
def dEx (e : Fin S.card) : DataExample :=
  ⟨(Finset.univ.filter fun g => FactOf g e).image (dAtom S), dList S (Tup e)⟩

/-- The atoms represented by the elements satisfying `P`. -/
def dBody (P : Fin S.card → Prop) [DecidablePred P] : List Atom :=
  (List.finRange S.card).filterMap fun a => if P a then some (dAtom S a) else none

/-- The instance represented by a presented structure. -/
def dInst : Instance :=
  ⟨⟨dList S QHead, dBody S QAtom⟩,
    (List.finRange S.card).filterMap (fun e => if Ex e then some (dEx S e) else none),
    ⟨dList S CHead, dBody S CAtom⟩⟩

/-- The decoder: the instance represented by a well-formed presented structure, and `none`
on the others. -/
def decode : Option Instance := if WFProp (Fin S.card) then some (dInst S) else none

end Decoder


theorem card_eq_length_filter (N : ℕ) (p : Fin N → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange N).filter (fun a => decide (p a))).length := by
  have : (Finset.univ.filter p) = ((List.finRange N).filter (fun a => decide (p a))).toFinset := by
    ext a; simp
  rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]

theorem count_filterMap {α β : Type} [DecidableEq β] (l : List α) (f : α → Option β) (b : β) :
    (l.filterMap f).count b = l.countP (fun a => f a == some b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons, List.countP_cons]
    rcases h : f a with _ | c
    · simp [ih]
    · simp [List.count_cons, ih]

section DecoderProofs

variable (S : FinPresentation L)


theorem rank_eq (i : (Fin S.card)) : rank i = dRank S i := by
  classical
  unfold rank dRank
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem dRank_le (i : (Fin S.card)) : dRank S i ≤ S.card :=
  (Finset.card_filter_le _ _).trans (by simp)

variable {S}

variable (hW : WFProp (Fin S.card))
include hW

theorem dRank_inj {i j : (Fin S.card)} (hi : Idx i) (hj : Idx j) (h : dRank S i = dRank S j) : i = j := by
  obtain ⟨-, -, hlt, hirr, htr, htot, -⟩ := hW
  have key : ∀ i j : (Fin S.card), Lt i j → dRank S i < dRank S j := by
    intro i j hij
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.mpr ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.1, htr _ _ _ hk.2 hij⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hlt _ _ hij).1, hij⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => hirr i
  rcases htot i j hi hj with h' | h' | h'
  · exact absurd h (key _ _ h').ne
  · exact h'
  · exact absurd h (key _ _ h').ne'

theorem downset_ranks (D : Finset (Fin S.card)) (hD : ∀ i ∈ D, Idx i)
    (hdown : ∀ i ∈ D, ∀ j, Lt j i → j ∈ D) :
    (∀ i ∈ D, dRank S i < D.card) ∧ ∀ r < D.card, ∃ i ∈ D, dRank S i = r := by
  have hirr : ∀ i : (Fin S.card), ¬Lt i i := hW.2.2.2.1
  have h1 : ∀ i ∈ D, dRank S i < D.card := by
    intro i hi
    have hsub : (Finset.univ.filter fun j => Idx j ∧ Lt j i) ⊆ D.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨fun h => hirr i (h ▸ hj.2), hdown i hi j hj.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at this
    have : 0 < D.card := Finset.card_pos.mpr ⟨i, hi⟩
    unfold dRank
    omega
  refine ⟨h1, fun r hr => ?_⟩
  have himg : D.image (dRank S) = Finset.range D.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (h1 i hi)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      intro i hi j hj h
      exact dRank_inj hW (hD i hi) (hD j hj) h
  have : r ∈ D.image (dRank S) := himg ▸ Finset.mem_range.mpr hr
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp this
  exact ⟨i, hi, rfl⟩

omit hW in
theorem testBit_dVal (n : (Fin S.card)) (r : ℕ) :
    (dVal S n).testBit r = true ↔ r < S.card + 1 ∧ ∃ i, Idx i ∧ dRank S i = r ∧ Bit n i := by
  unfold dVal
  rw [testBit_ofBits]
  by_cases hr : r < S.card + 1
  · simp [List.getD_eq_getElem?_getD, hr]
  · simp [List.getD_eq_getElem?_getD, hr]

theorem numIs_dVal {n : (Fin S.card)} (hn : Num n) : NumIs n (dVal S n) := by
  refine ⟨hn, fun i hi => ?_, fun b hb => ?_⟩
  · rw [rank_eq, testBit_dVal]
    constructor
    · intro h
      exact ⟨by have := dRank_le S i; omega, i, hi, rfl, h⟩
    · rintro ⟨-, i', hi', hr, hb⟩
      rw [dRank_inj hW hi' hi hr] at hb
      exact hb
  · obtain ⟨-, i, hi, hr, -⟩ := (testBit_dVal n b).mp hb
    exact ⟨i, hi, (rank_eq S i).trans hr⟩

theorem dList_entry {R : (Fin S.card) → (Fin S.card) → Prop} [DecidableRel R]
    (hfun : ∀ i n n', R i n → R i n' → n = n') {r : ℕ}
    (hr : r < (Finset.univ.filter fun i => Idx i ∧ ∃ n, R i n).card) {i n : (Fin S.card)}
    (hi : Idx i) (hri : dRank S i = r) (hR : R i n) :
    (dList S R)[r]? = some (dVal S n) := by
  unfold dList
  rw [List.getElem?_map, List.getElem?_range hr, Option.map_some]
  congr 1
  split
  · next n' hn' =>
    have := List.find?_some hn'
    simp only [decide_eq_true_eq] at this
    obtain ⟨i', hi', hri', hR'⟩ := this
    rw [dRank_inj hW hi' hi (hri'.trans hri.symm)] at hR'
    rw [hfun i n' n hR' hR]
  · next hn' =>
    have := List.find?_eq_none.mp hn' n (List.mem_finRange n)
    simp only [decide_eq_true_eq, not_exists, not_and] at this
    exact absurd hR (this i hi hri)

theorem listIs_dList {R : (Fin S.card) → (Fin S.card) → Prop} [DecidableRel R]
    (htyp : ∀ i n, R i n → Idx i ∧ Num n) (hfun : ∀ i n n', R i n → R i n' → n = n')
    (hdown : ∀ i n j, R i n → Lt j i → ∃ n', R j n') : ListIs R (dList S R) := by
  set D := Finset.univ.filter fun i : (Fin S.card) => Idx i ∧ ∃ n, R i n with hDdef
  have hD : ∀ i ∈ D, Idx i := fun i hi => (Finset.mem_filter.mp hi).2.1
  have hdown' : ∀ i ∈ D, ∀ j, Lt j i → j ∈ D := by
    intro i hi j hj
    obtain ⟨-, -, n, hn⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hW.2.2.1 j i hj).1, hdown i n j hn hj⟩
  obtain ⟨h1, h2⟩ := downset_ranks hW D hD hdown'
  have hlen : (dList S R).length = D.card := by simp [dList, D]
  refine ⟨fun i n hR => ?_, fun j hj => ?_⟩
  · have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htyp i n hR).1, n, hR⟩
    refine ⟨(htyp i n hR).1, dVal S n, ?_, numIs_dVal hW (htyp i n hR).2⟩
    rw [rank_eq]
    exact dList_entry hW hfun (h1 i hiD) (htyp i n hR).1 rfl hR
  · rw [hlen] at hj
    obtain ⟨i, hi, hri⟩ := h2 j hj
    obtain ⟨-, hidx, n, hn⟩ := Finset.mem_filter.mp hi
    exact ⟨i, n, hidx, (rank_eq S i).trans hri, hn⟩

end DecoderProofs


section DecoderProofs2

variable {S : FinPresentation L} (hW : WFProp (Fin S.card))
include hW

theorem atomIs_dAtom {a : Fin S.card} (ha : QAtom a ∨ CAtom a ∨ Fct a) : AtomIs a (dAtom S a) := by
  obtain ⟨-, -, -, -, -, -, -, -, hr1, hr2, hr3, -, -, -, -, -, -, ha1, ha2, ha3, -⟩ := id hW
  refine ⟨hr3 a ha, fun n hn => ?_, listIs_dList hW (fun i n h => (ha1 a i n h).2) (ha2 a) (ha3 a)⟩
  have : dRel S a = dVal S n := by
    unfold dRel
    split
    · next n' hn' =>
      have := List.find?_some hn'
      simp only [decide_eq_true_eq] at this
      rw [hr2 a n' n this hn]
    · next hn' =>
      have := List.find?_eq_none.mp hn' n (List.mem_finRange n)
      simp only [decide_eq_true_eq] at this
      exact absurd hn this
  show NumIs n (dRel S a)
  rw [this]
  exact numIs_dVal hW (hr1 a n hn).2

theorem atomIs_dAtom_iff {a : Fin S.card} (ha : QAtom a ∨ CAtom a ∨ Fct a) {α : Atom} :
    AtomIs a α ↔ dAtom S a = α :=
  ⟨fun h => atomIs_unique (atomIs_dAtom hW ha) h, fun h => h ▸ atomIs_dAtom hW ha⟩

theorem bodyIs_dBody {P : Fin S.card → Prop} [DecidablePred P]
    (hP : ∀ a, P a → QAtom a ∨ CAtom a ∨ Fct a) : BodyIs P (dBody S P) := by
  classical
  refine ⟨fun a ha => ⟨_, atomIs_dAtom hW (hP a ha)⟩, fun α => ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_congr (q := fun a => P a ∧ dAtom S a = α)
      (fun a _ => and_congr_right fun h => atomIs_dAtom_iff hW (hP a h)),
    card_eq_length_filter, dBody, count_filterMap, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases h : P a
  · simp only [h, ite_true]
    rw [Bool.eq_iff_iff]; simp
  · simp [h]

theorem exIs_dEx {e : Fin S.card} : ExIs e (dEx S e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht1, ht2, ht3, hf1, -⟩ :=
    id hW
  refine ⟨fun f => ?_, listIs_dList hW (fun i n h => (ht1 e i n h).2) (ht2 e) (ht3 e)⟩
  simp only [dEx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, atomIs_dAtom hW (Or.inr (Or.inr (hf1 g e hg).1))⟩
  · rintro ⟨g, hg, hga⟩
    exact ⟨g, hg, (atomIs_dAtom_iff hW (Or.inr (Or.inr (hf1 g e hg).1))).mp hga⟩

theorem posIs_dInst : PosIs (A := Fin S.card) (dInst S).pos := by
  classical
  refine ⟨fun e _ => ⟨_, exIs_dEx hW⟩, fun d => ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_congr (q := fun e => Ex e ∧ dEx S e = d)
      (fun e _ => and_congr_right fun _ =>
        ⟨fun h => exIs_unique (exIs_dEx hW) h, fun h => h ▸ exIs_dEx hW⟩),
    card_eq_length_filter, dInst, count_filterMap, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases h : Ex e
  · simp only [h, ite_true]
    rw [Bool.eq_iff_iff]; simp
  · simp [h]

theorem reads_dInst : Reads (Fin S.card) (dInst S) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hq1, hq2, hq3, hc1, hc2, hc3, -⟩ := id hW
  exact ⟨listIs_dList hW hq1 hq2 hq3, bodyIs_dBody hW fun a h => Or.inl h, posIs_dInst hW,
    listIs_dList hW hc1 hc2 hc3, bodyIs_dBody hW fun a h => Or.inr (Or.inl h)⟩

end DecoderProofs2

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split at hi
    · next h =>
      rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact (problem_iff_of_reads (reads_dInst h)).symm
    · exact absurd hi (by simp)
  total S _ hW := by
    have h := (realize_wfSentence _).mp hW
    unfold decode
    simp [h]

/-! ### Examples

The encoder and the decoder are computations; they are run below on small instances. -/

/-- `q(x₀) :− R₁(x₀)`, no example, and the candidate `q' = q`. -/
def x0 : Instance := ⟨⟨[0], [⟨1, [0]⟩]⟩, [], ⟨[0], [⟨1, [0]⟩]⟩⟩

/-- `q(x₁, x₀) :− R₂(x₀, x₁)`, the positive example `({R₂(2, 3)}, (3, 2))`, and the
candidate `q' = q`. -/
def x1 : Instance :=
  ⟨⟨[1, 0], [⟨2, [0, 1]⟩]⟩, [⟨{⟨2, [2, 3]⟩}, [3, 2]⟩], ⟨[1, 0], [⟨2, [0, 1]⟩]⟩⟩

/-- A presentation of the encoding of `x0`: element `0` is the index `0`, elements `1` and `2`
are the numbers `0` and `1`, elements `3` and `4` are the atoms of `q` and `q'`. -/
def pres0 : FinPresentation L where
  card := 5
  relBool := fun {n} R =>
    match n, R with
    | _, .idx => fun v => v 0 == 0
    | _, .num => fun v => v 0 == 1 || v 0 == 2
    | _, .qatom => fun v => v 0 == 3
    | _, .catom => fun v => v 0 == 4
    | _, .ex => fun _ => false
    | _, .fact => fun _ => false
    | _, .lt => fun _ => false
    | _, .bit => fun v => v 0 == 2 && v 1 == 0
    | _, .rel => fun v => (v 0 == 3 || v 0 == 4) && v 1 == 2
    | _, .qhead => fun v => v 0 == 0 && v 1 == 1
    | _, .chead => fun v => v 0 == 0 && v 1 == 1
    | _, .factOf => fun _ => false
    | _, .arg => fun v => (v 0 == 3 || v 0 == 4) && v 1 == 0 && v 2 == 1
    | _, .tup => fun _ => false

/-- A presentation of the encoding of `x1`, its elements in an arbitrary order: `0`, `3`, `6`,
`9` are the numbers `3`, `0`, `2`, `1`; `4` and `1` are the indices `0` and `1`; `5` and `8`
are the atoms of `q` and `q'`; `7` is the example and `2` its fact. -/
def pres1 : FinPresentation L where
  card := 10
  relBool := fun {n} R =>
    let m1 (l : List ℕ) (v : Fin 1 → Fin 10) := l.contains (v 0).1
    let m2 (l : List (ℕ × ℕ)) (v : Fin 2 → Fin 10) := l.contains ((v 0).1, (v 1).1)
    let m3 (l : List (ℕ × ℕ × ℕ)) (v : Fin 3 → Fin 10) :=
      l.contains ((v 0).1, (v 1).1, (v 2).1)
    match n, R with
    | _, .idx => m1 [1, 4]
    | _, .num => m1 [0, 3, 6, 9]
    | _, .qatom => m1 [5]
    | _, .catom => m1 [8]
    | _, .ex => m1 [7]
    | _, .fact => m1 [2]
    | _, .lt => m2 [(4, 1)]
    | _, .bit => m2 [(0, 4), (0, 1), (6, 1), (9, 4)]
    | _, .rel => m2 [(5, 6), (8, 6), (2, 6)]
    | _, .qhead => m2 [(4, 9), (1, 3)]
    | _, .chead => m2 [(4, 9), (1, 3)]
    | _, .factOf => m2 [(2, 7)]
    | _, .arg => m3 [(5, 4, 3), (5, 1, 9), (8, 4, 3), (8, 1, 9), (2, 4, 6), (2, 1, 0)]
    | _, .tup => m3 [(7, 4, 0), (7, 1, 6)]

/-- `pres1` without its order on the indices: not well-formed. -/
def pres1NoOrder : FinPresentation L where
  card := 10
  relBool := fun {n} R =>
    match n, R with
    | _, .lt => fun _ => false
    | _, R => pres1.relBool R

section
set_option linter.hashCommand false

#guard encoding.relBool x0 cgQhead
  (![Sum.inl ⟨0, by decide⟩, Sum.inr (Sum.inl ⟨0, by decide⟩)] : Fin 2 → U x0)
#guard !encoding.relBool x0 cgQhead
  (![Sum.inl ⟨0, by decide⟩, Sum.inr (Sum.inl ⟨1, by decide⟩)] : Fin 2 → U x0)
#guard encoding.relBool x0 cgBit
  (![Sum.inr (Sum.inl ⟨1, by decide⟩), Sum.inl ⟨0, by decide⟩] : Fin 2 → U x0)
#guard !encoding.relBool x0 cgBit
  (![Sum.inr (Sum.inl ⟨0, by decide⟩), Sum.inl ⟨0, by decide⟩] : Fin 2 → U x0)
#guard decoding.dec pres0 == some x0
#guard decoding.dec pres1 == some x1
#guard decoding.dec pres1NoOrder == none

end

end Spec

/-! ### The statement

Corollary 4.7(2), first sentence, for inputs consisting of positive examples only:
⪯^cod-generalization-verification is NExpTime-complete, on well-formed structures. -/

def MainStatement : Prop := DescriptiveComplexity.NEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
