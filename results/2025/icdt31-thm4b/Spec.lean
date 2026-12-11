import Problem
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.LogSpace

/-!
# Answering linear datalog^○◇ queries: the problem on finite structures

For a fixed linear datalog^○◇ query `q = (π, G)` (`Problem.Param`), this file defines

* the vocabulary `Spec.L q` in which instances `(D, d̄, ℓ)` of the answering problem are
  written as finite structures;
* the decision problem `Spec.problem q` on such structures;
* the first-order well-formedness sentence `Spec.wfSentence q`;
* the encoding `Spec.encoding q` of concrete instances, its faithfulness, and the decoding
  `Spec.decoding q` of structures back into concrete instances;

and states Theorem 4 (second claim, linear queries, data complexity) of Artale, Gnatenko,
Ryzhikov and Zakharyaschev as `MainStatement`.

## The vocabulary

A structure has four sorts of elements, each marked by a unary relation:

* **bit positions** (`pos`), linearly ordered by `posLt`; the position of rank `i` carries
  the binary digit of weight `2 ^ i` of every number of the instance;
* **objects** (`obj`), the elements of the active domain `Δ_D`; `objBit o p` says that the
  digit at position `p` of the name of `o` is `1`;
* **time points** (`tm`), one per slice of `D`, linearly ordered by `tmLt`: the time point of
  rank `j` stands for the timestamp `l + j`;
* **junk** elements (`junk`), present only in the encodings of syntactically invalid
  instances.

The integers `l` (first timestamp) and `ℓ` (query timestamp) are written in binary as
differences of two natural numbers (`startPos`, `startNeg`, `nowPos`, `nowNeg`, unary
relations on positions), the entries of the tuple `d̄` in binary by `tupleBit i`, and each
relation symbol `R` of `EDB(π)` of arity `m` is an `(m+1)`-ary relation `atom R`:
`atom R (t, o₁, …, oₘ)` says that `R(o₁, …, oₘ)` belongs to the slice of `t`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

set_option autoImplicit false

variable {q : Param}

/-! ## The extensional relations of the query -/

/-- The relation symbols of `EDB(π)`, without repetition: those occurring in a rule body and
in no rule head. -/
def edbList (q : Param) : List RelSym :=
  ((q.1.prog.flatMap fun r => r.body.map fun b => b.atom.rel).filter
    fun R => !(q.1.prog.any fun r => r.head.rel == R)).dedup

theorem mem_edbList (q : Param) (R : RelSym) : R ∈ edbList q ↔ IsEDB q.1.prog R := by
  simp only [edbList, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq, IsEDB, IsIDB]
  constructor
  · rintro ⟨⟨r, hr, b, hb, rfl⟩, h⟩
    exact ⟨⟨r, hr, b, hb, rfl⟩, fun ⟨r', hr', he⟩ => h r' hr' he⟩
  · rintro ⟨⟨r, hr, b, hb, rfl⟩, h⟩
    exact ⟨⟨r, hr, b, hb, rfl⟩, fun r' hr' he => h ⟨r', hr', he⟩⟩

/-- The arity of the goal predicate `G`, i.e. the length of the answer tuples. -/
abbrev goalArity (q : Param) : ℕ := q.1.goal.arity

/-- The arity of the `j`-th relation symbol of `EDB(π)`. -/
abbrev edbArity (q : Param) (j : Fin (edbList q).length) : ℕ := (edbList q)[j].arity

/-! ## The vocabulary -/

/-- The relation symbols of the vocabulary `L q`, indexed by their arity. -/
inductive Rel (q : Param) : ℕ → Type
  /-- `pos x`: `x` is a bit position. -/
  | pos : Rel q 1
  /-- `obj x`: `x` is an object of the active domain. -/
  | obj : Rel q 1
  /-- `tm x`: `x` is a time point (a slice of the temporal database). -/
  | tm : Rel q 1
  /-- `junk x`: `x` witnesses that the encoded instance is syntactically invalid. -/
  | junk : Rel q 1
  /-- `posLt p p'`: the position `p` is below the position `p'`. -/
  | posLt : Rel q 2
  /-- `tmLt t t'`: the time point `t` is before the time point `t'`. -/
  | tmLt : Rel q 2
  /-- `objBit o p`: the binary digit at position `p` of the name of the object `o` is `1`. -/
  | objBit : Rel q 2
  /-- `startPos p`: the digit at `p` of the natural number `a` is `1`, where the first
  timestamp is `l = a - b`. -/
  | startPos : Rel q 1
  /-- `startNeg p`: the digit at `p` of the natural number `b` is `1`, where the first
  timestamp is `l = a - b`. -/
  | startNeg : Rel q 1
  /-- `nowPos p`: the digit at `p` of the natural number `a` is `1`, where the query
  timestamp is `ℓ = a - b`. -/
  | nowPos : Rel q 1
  /-- `nowNeg p`: the digit at `p` of the natural number `b` is `1`, where the query
  timestamp is `ℓ = a - b`. -/
  | nowNeg : Rel q 1
  /-- `tupleBit i p`: the digit at `p` of the `i`-th entry of the tuple `d̄` is `1`. -/
  | tupleBit (i : Fin (goalArity q)) : Rel q 1
  /-- `atom j (t, o₁, …, oₘ)`: the atom `R(o₁, …, oₘ)`, with `R` the `j`-th relation symbol of
  `EDB(π)`, belongs to the slice of the time point `t`. -/
  | atom (j : Fin (edbList q).length) : Rel q (edbArity q j + 1)

/-- The vocabulary of the structures encoding instances for the query `q`: purely
relational, with the symbols of `Spec.Rel q`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ## Reading an instance off a structure -/

section Reading

variable {A : Type} [(L q).Structure A]

/-- A unary relation of `L q`, as a predicate. -/
def Rel1 (r : Rel q 1) (x : A) : Prop := RelMap (L := L q) r ![x]

/-- A binary relation of `L q`, as a predicate. -/
def Rel2 (r : Rel q 2) (x y : A) : Prop := RelMap (L := L q) r ![x, y]

variable (q A) in
/-- The rank of a position: the number of positions below it. -/
noncomputable def posRank (p : A) : ℕ :=
  Nat.card {p' : A // Rel1 (q := q) .pos p' ∧ Rel2 (q := q) .posLt p' p}

variable (q) in
/-- `BitVal X v`: `v` is the natural number whose binary digit of weight `2 ^ i` is `1`
exactly when some position of rank `i` satisfies `X`. -/
def BitVal (X : A → Prop) (v : ℕ) : Prop :=
  ∀ i, v.testBit i = true ↔ ∃ p, Rel1 (q := q) .pos p ∧ posRank q A p = i ∧ X p

variable (q A) in
/-- The index of a time point: the number of time points before it. -/
noncomputable def tmIndex (t : A) : ℕ :=
  Nat.card {t' : A // Rel1 (q := q) .tm t' ∧ Rel2 (q := q) .tmLt t' t}

variable (q A) in
/-- The number of time points. -/
noncomputable def tmCount : ℕ := Nat.card {t : A // Rel1 (q := q) .tm t}

variable (q A) in
/-- `AtomAt q A j g`: the ground atom `g` is in the slice of index `j`, i.e. `g` is
`R(v₁, …, vₘ)` where `atom R (t, o₁, …, oₘ)` holds for a time point `t` of index `j` and
objects `oᵢ` whose names are the numbers `vᵢ`. -/
def AtomAt (j : ℕ) (g : GroundAtom) : Prop :=
  ∃ (r : Fin (edbList q).length) (x : Fin (edbArity q r + 1) → A) (v : Fin (edbArity q r) → ℕ),
    RelMap (L := L q) (Rel.atom r) x ∧ Rel1 (q := q) .tm (x 0) ∧ tmIndex q A (x 0) = j ∧
    (∀ i, BitVal q (Rel2 (q := q) .objBit (x i.succ)) (v i)) ∧
    g = ⟨(edbList q)[r], List.ofFn v⟩

variable (q A) in
/-- `Presents q A I`: the structure `A` presents the concrete instance `I`. The first
timestamp, the query timestamp and the entries of the tuple are read in binary on the
positions, the slices are indexed by the time points in their order, and each slice contains
the atoms that the `atom` relations place at its time point, the objects being replaced by
their names. A structure presents at most one instance (`Spec.Presents.unique`), and every
presented finite structure presents one (`Spec.d_presents`). -/
structure Presents (I : Instance) : Prop where
  /-- The first timestamp `l` is `a - b`, with `a` and `b` written by `startPos` and
  `startNeg`. -/
  start : ∃ a b, BitVal q (Rel1 (q := q) (A := A) .startPos) a ∧
    BitVal q (Rel1 (q := q) (A := A) .startNeg) b ∧ I.db.start = (a : ℤ) - b
  /-- The query timestamp `ℓ` is `a - b`, with `a` and `b` written by `nowPos` and
  `nowNeg`. -/
  time : ∃ a b, BitVal q (Rel1 (q := q) (A := A) .nowPos) a ∧
    BitVal q (Rel1 (q := q) (A := A) .nowNeg) b ∧ I.time = (a : ℤ) - b
  /-- There is one slice per time point. -/
  length : I.db.slices.length = tmCount q A
  /-- The slice of index `j` contains the atoms placed at the time point of index `j`. -/
  slice : ∀ (j : ℕ) (S : Finset GroundAtom), I.db.slices[j]? = some S →
    ∀ g, g ∈ S ↔ AtomAt q A j g
  /-- The tuple has one entry per argument of the goal predicate, written by `tupleBit`. -/
  tuple : ∃ v : Fin (goalArity q) → ℕ,
    (∀ i, BitVal q (Rel1 (q := q) (A := A) (.tupleBit i)) (v i)) ∧ I.tuple = List.ofFn v

/-- A number is determined by its binary digits. -/
theorem BitVal.unique {X : A → Prop} {a b : ℕ} (ha : BitVal q X a) (hb : BitVal q X b) :
    a = b :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((ha i).trans (hb i).symm)

/-- A structure presents at most one instance. -/
theorem Presents.unique {I J : Instance} (hI : Presents q A I) (hJ : Presents q A J) :
    I = J := by
  obtain ⟨a, b, ha, hb, hs⟩ := hI.start
  obtain ⟨a', b', ha', hb', hs'⟩ := hJ.start
  obtain ⟨c, d, hc, hd, ht⟩ := hI.time
  obtain ⟨c', d', hc', hd', ht'⟩ := hJ.time
  obtain ⟨v, hv, htu⟩ := hI.tuple
  obtain ⟨v', hv', htu'⟩ := hJ.tuple
  have hstart : I.db.start = J.db.start := by rw [hs, hs', ha.unique ha', hb.unique hb']
  have htime : I.time = J.time := by rw [ht, ht', hc.unique hc', hd.unique hd']
  have htuple : I.tuple = J.tuple := by
    rw [htu, htu']
    congr 1
    funext i
    exact (hv i).unique (hv' i)
  have hslices : I.db.slices = J.db.slices := by
    apply List.ext_getElem (hI.length.trans hJ.length.symm)
    intro j h1 h2
    ext g
    rw [hI.slice j _ (List.getElem?_eq_getElem h1), hJ.slice j _ (List.getElem?_eq_getElem h2)]
  obtain ⟨⟨s, sl⟩, tu, ti⟩ := I
  obtain ⟨⟨s', sl'⟩, tu', ti'⟩ := J
  simp only at hstart htime htuple hslices
  subst hstart htime htuple hslices
  rfl

/-! ### Transport along isomorphisms -/

section Iso

variable {B : Type} [(L q).Structure B] (e : A ≃[L q] B)
include e

theorem rel1_map (r : Rel q 1) (x : A) : Rel1 r (e x) ↔ Rel1 r x := by
  unfold Rel1
  rw [show (![e x] : Fin 1 → B) = e ∘ ![x] by funext i; fin_cases i; rfl]
  exact e.map_rel (r := r) ![x]

theorem rel2_map (r : Rel q 2) (x y : A) : Rel2 r (e x) (e y) ↔ Rel2 r x y := by
  unfold Rel2
  rw [show (![e x, e y] : Fin 2 → B) = e ∘ ![x, y] by funext i; fin_cases i <;> rfl]
  exact e.map_rel (r := r) ![x, y]

theorem posRank_map (p : A) : posRank q B (e p) = posRank q A p :=
  (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun _ =>
    (and_congr (rel1_map e _ _) (rel2_map e _ _ _)).symm)).symm

theorem tmIndex_map (t : A) : tmIndex q B (e t) = tmIndex q A t :=
  (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun _ =>
    (and_congr (rel1_map e _ _) (rel2_map e _ _ _)).symm)).symm

theorem tmCount_map : tmCount q B = tmCount q A :=
  (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun _ => (rel1_map e _ _).symm)).symm

theorem BitVal.map {X : A → Prop} {Y : B → Prop} (hXY : ∀ x, Y (e x) ↔ X x) {v : ℕ}
    (h : BitVal q X v) : BitVal q Y v := by
  intro i
  rw [h i]
  constructor
  · rintro ⟨p, hp, hr, hx⟩
    exact ⟨e p, (rel1_map e _ _).mpr hp, (posRank_map e p).trans hr, (hXY p).mpr hx⟩
  · rintro ⟨p, hp, hr, hx⟩
    refine ⟨e.symm p, ?_, ?_, ?_⟩
    · rw [← rel1_map e, e.apply_symm_apply]
      exact hp
    · rw [← posRank_map e, e.apply_symm_apply]
      exact hr
    · rw [← hXY, e.apply_symm_apply]
      exact hx

theorem AtomAt.map {j : ℕ} {g : GroundAtom} (h : AtomAt q A j g) : AtomAt q B j g := by
  obtain ⟨r, x, v, hx, ht, hi, hv, rfl⟩ := h
  exact ⟨r, e ∘ x, v, (e.map_rel _ x).mpr hx, (rel1_map e _ _).mpr ht,
    (tmIndex_map e _).trans hi, fun i => (hv i).map e (fun p => rel2_map e _ _ _), rfl⟩

theorem Presents.map {I : Instance} (h : Presents q A I) : Presents q B I where
  start := by
    obtain ⟨a, b, ha, hb, hs⟩ := h.start
    exact ⟨a, b, ha.map e (rel1_map e _), hb.map e (rel1_map e _), hs⟩
  time := by
    obtain ⟨a, b, ha, hb, hs⟩ := h.time
    exact ⟨a, b, ha.map e (rel1_map e _), hb.map e (rel1_map e _), hs⟩
  length := h.length.trans (tmCount_map e).symm
  slice j S hS g := by
    rw [h.slice j S hS g]
    exact ⟨AtomAt.map e, AtomAt.map e.symm⟩
  tuple := by
    obtain ⟨v, hv, ht⟩ := h.tuple
    exact ⟨v, fun i => (hv i).map e (rel1_map e _), ht⟩

end Iso

end Reading

/-! ## The problem -/

/-- The answering problem for the query `q` on structures: the structure has no junk
element, and the instance it presents (`Spec.Presents`) is a yes-instance, i.e. `D` is a
temporal database over `EDB(π)`, `d̄` is a tuple of objects of `D` of the arity of `G`,
`ℓ ∈ tem(D)`, and `D, π, ℓ ⊨ G(d̄)`. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := (∀ x : A, ¬ Rel1 (q := q) .junk x) ∧ ∃ I, Presents q A I ∧ IsYes q I
  iso_invariant {A B} _ _ e := by
    constructor
    · rintro ⟨hj, I, hI, hy⟩
      refine ⟨fun y hy' => hj (e.symm y) ?_, I, hI.map e, hy⟩
      rwa [← rel1_map e, e.apply_symm_apply]
    · rintro ⟨hj, I, hI, hy⟩
      refine ⟨fun x hx => hj (e x) ((rel1_map e _ _).mpr hx), I, hI.map e.symm, hy⟩

/-! ## The encoding -/

/-- The objects occurring in the atoms of a list of slices. -/
def objsOf (l : List (Finset GroundAtom)) : Finset ℕ :=
  l.foldr (fun S acc => S.biUnion (fun a => a.args.toFinset) ∪ acc) ∅

theorem mem_objsOf {l : List (Finset GroundAtom)} {d : ℕ} :
    d ∈ objsOf l ↔ ∃ S ∈ l, ∃ a ∈ S, d ∈ a.args := by
  induction l with
  | nil => simp [objsOf]
  | cons S l ih =>
    simp only [objsOf, List.foldr_cons, Finset.mem_union, Finset.mem_biUnion,
      List.mem_toFinset, List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [ih]

/-- The active domain `Δ_D` of the temporal database of an instance. -/
def objSet (I : Instance) : Finset ℕ := objsOf I.db.slices

theorem mem_objSet {I : Instance} {d : ℕ} : d ∈ objSet I ↔ I.db.InDomain d :=
  mem_objsOf

/-- The natural numbers written in binary on the positions, besides the names of the
objects: the two parts `l⁺ = max(l, 0)` and `l⁻ = max(-l, 0)` of the first timestamp, the two
parts of the query timestamp, and the entries of the tuple. -/
def numbers (I : Instance) : List ℕ :=
  [I.db.start.toNat, (-I.db.start).toNat, I.time.toNat, (-I.time).toNat] ++ I.tuple

/-- The number of positions: the largest binary length (`Nat.size`) of a number of the
instance or of the name of an object. -/
def width (I : Instance) : ℕ := ((numbers I).toFinset ∪ objSet I).sup Nat.size

theorem size_le_width {I : Instance} {n : ℕ} (h : n ∈ numbers I ∨ n ∈ objSet I) :
    Nat.size n ≤ width I :=
  Finset.le_sup (f := Nat.size) (by simpa [Finset.mem_union, List.mem_toFinset] using h)

theorem lt_width_of_testBit {I : Instance} {n i : ℕ} (h : n ∈ numbers I ∨ n ∈ objSet I)
    (hb : n.testBit i = true) : i < width I :=
  lt_of_lt_of_le (Nat.lt_size.mpr (Nat.ge_two_pow_of_testBit hb)) (size_le_width h)

variable (q) in
/-- Syntactic validity of an instance for the query `q`: every atom of `D` is over a
relation symbol of `EDB(π)` with as many arguments as its arity, and the tuple has the
arity of the goal predicate. Exactly the conditions of `Problem.IsYes` that the relations of
`L q` cannot express. -/
def Valid (I : Instance) : Prop :=
  (∀ S ∈ I.db.slices, ∀ a ∈ S, a.rel ∈ edbList q ∧ a.args.length = a.rel.arity) ∧
    I.tuple.length = goalArity q

instance (I : Instance) : Decidable (Valid q I) := by
  unfold Valid
  infer_instance

variable (q) in
/-- The number of junk elements: none for a valid instance, `Problem.size I` otherwise. -/
def junkCount (I : Instance) : ℕ := if Valid q I then 0 else size I

variable (q) in
/-- The universe of the encoding of an instance: `width I` positions, the objects of `Δ_D`
(the elements of `Spec.objSet I`), one time point per slice, and the junk elements. -/
abbrev Univ (I : Instance) : Type :=
  Fin (width I) ⊕ ({d // d ∈ objSet I} ⊕ (Fin I.db.slices.length ⊕ Fin (junkCount q I)))

section Encoder

variable {I : Instance}

/-- The name of an element of the universe, if it is an object. -/
def objName? : Univ q I → Option ℕ
  | .inr (.inl d) => some d.1
  | _ => none

/-- The binary digit of `n` at an element of the universe, if it is a position. -/
def bitAt (n : ℕ) : Univ q I → Bool
  | .inl p => n.testBit p
  | _ => false

/-- Whether an element is a position. -/
def isPos : Univ q I → Bool
  | .inl _ => true
  | _ => false

/-- Whether an element is an object. -/
def isObj : Univ q I → Bool
  | .inr (.inl _) => true
  | _ => false

/-- Whether an element is a time point. -/
def isTm : Univ q I → Bool
  | .inr (.inr (.inl _)) => true
  | _ => false

/-- Whether an element is a junk element. -/
def isJunk : Univ q I → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

/-- Comparison of two positions. -/
def posLtBool : Univ q I → Univ q I → Bool
  | .inl a, .inl b => decide (a < b)
  | _, _ => false

/-- Comparison of two time points. -/
def tmLtBool : Univ q I → Univ q I → Bool
  | .inr (.inr (.inl a)), .inr (.inr (.inl b)) => decide (a < b)
  | _, _ => false

/-- The digit at a position of the name of an object. -/
def objBitBool : Univ q I → Univ q I → Bool
  | .inr (.inl d), .inl p => d.1.testBit p
  | _, _ => false

variable (q I) in
/-- Whether the slice of the time point `t` contains the atom `R(o₁, …, oₘ)`, with `R` the
`j`-th relation symbol of `EDB(π)` and `o₁, …, oₘ` the names of the objects `y`. -/
def atomBool (j : Fin (edbList q).length) (t : Fin I.db.slices.length)
    (y : Fin (edbArity q j) → Univ q I) : Bool :=
  decide (∃ g ∈ I.db.slices[t], g.rel = (edbList q)[j] ∧
    g.args.map some = List.ofFn fun i => objName? (y i))

/-- The atoms at a time point. -/
def atomAtBool (j : Fin (edbList q).length) : Univ q I → (Fin (edbArity q j) → Univ q I) → Bool
  | .inr (.inr (.inl t)), y => atomBool q I j t y
  | _, _ => false

variable (q I) in
/-- The encoder: the relations of `L q` on the universe `Spec.Univ q I`. -/
def encRel : {n : ℕ} → Rel q n → (Fin n → Univ q I) → Bool
  | _, .pos, x => isPos (x 0)
  | _, .obj, x => isObj (x 0)
  | _, .tm, x => isTm (x 0)
  | _, .junk, x => isJunk (x 0)
  | _, .posLt, x => posLtBool (x 0) (x 1)
  | _, .tmLt, x => tmLtBool (x 0) (x 1)
  | _, .objBit, x => objBitBool (x 0) (x 1)
  | _, .startPos, x => bitAt I.db.start.toNat (x 0)
  | _, .startNeg, x => bitAt (-I.db.start).toNat (x 0)
  | _, .nowPos, x => bitAt I.time.toNat (x 0)
  | _, .nowNeg, x => bitAt (-I.time).toNat (x 0)
  | _, .tupleBit i, x => bitAt (I.tuple.getD i 0) (x 0)
  | _, .atom j, x => atomAtBool j (x 0) (fun i => x i.succ)

end Encoder

/-! ### Size bounds -/

section SizeBounds

/-- The encoding length of a list of slices, as counted by `Problem.size`. -/
def slicesBits (l : List (Finset GroundAtom)) : ℕ :=
  (l.map fun S => 1 + S.sum GroundAtom.bits).sum

theorem length_le_slicesBits (l : List (Finset GroundAtom)) : l.length ≤ slicesBits l := by
  induction l with
  | nil => simp [slicesBits]
  | cons S l ih =>
    simp only [slicesBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem slice_le_slicesBits {l : List (Finset GroundAtom)} {S : Finset GroundAtom}
    (hS : S ∈ l) : 1 + S.sum GroundAtom.bits ≤ slicesBits l :=
  List.le_sum_of_mem (List.mem_map_of_mem hS)

theorem length_le_sum_natBits (l : List ℕ) : l.length ≤ (l.map natBits).sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, natBits]
    omega

theorem natBits_le_bits {a : GroundAtom} {d : ℕ} (h : d ∈ a.args) : natBits d ≤ a.bits := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := natBits) h)
  unfold GroundAtom.bits
  omega

theorem length_le_bits (a : GroundAtom) : a.args.length ≤ a.bits := by
  have := length_le_sum_natBits a.args
  unfold GroundAtom.bits
  omega

theorem bits_le_sum {S : Finset GroundAtom} {a : GroundAtom} (ha : a ∈ S) :
    a.bits ≤ S.sum GroundAtom.bits :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha

theorem card_objsOf_le (l : List (Finset GroundAtom)) : (objsOf l).card ≤ slicesBits l := by
  induction l with
  | nil => simp [objsOf]
  | cons S l ih =>
    have h1 : (S.biUnion fun a => a.args.toFinset).card ≤ S.sum GroundAtom.bits :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ =>
        (List.toFinset_card_le _).trans (length_le_bits a))
    have h2 : (objsOf (S :: l)).card ≤ (S.biUnion fun a => a.args.toFinset).card +
        (objsOf l).card := Finset.card_union_le _ _
    simp only [slicesBits, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem size_eq (I : Instance) : size I = intBits I.db.start + slicesBits I.db.slices +
    (I.tuple.map natBits).sum + intBits I.time := rfl

theorem natSize_le_intBits {z : ℤ} {n : ℕ} (h : n = z.toNat ∨ n = (-z).toNat) :
    Nat.size n ≤ intBits z := by
  unfold intBits
  have : n ≤ z.natAbs := by omega
  have := Nat.size_le_size this
  omega

theorem natSize_le_size {I : Instance} {n : ℕ} (h : n ∈ numbers I ∨ n ∈ objSet I) :
    Nat.size n ≤ size I := by
  rw [size_eq]
  rcases h with h | h
  · simp only [numbers, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with h | h | h | h | h
    · have := natSize_le_intBits (z := I.db.start) (.inl h)
      omega
    · have := natSize_le_intBits (z := I.db.start) (.inr h)
      omega
    · have := natSize_le_intBits (z := I.time) (.inl h)
      omega
    · have := natSize_le_intBits (z := I.time) (.inr h)
      omega
    · have : Nat.size n + 1 ≤ (I.tuple.map natBits).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := natBits) h)
      omega
  · obtain ⟨S, hS, a, ha, hd⟩ := mem_objSet.mp h
    have h1 := natBits_le_bits hd
    have h2 := bits_le_sum ha
    have h3 := slice_le_slicesBits hS
    unfold natBits at h1
    omega

theorem width_le_size (I : Instance) : width I ≤ size I :=
  Finset.sup_le fun n hn => natSize_le_size (by simpa [Finset.mem_union] using hn)

theorem natCard_univ (I : Instance) : Nat.card (Univ q I) =
    width I + (objSet I).card + I.db.slices.length + junkCount q I := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  omega

theorem junkCount_le (I : Instance) : junkCount q I ≤ size I := by
  unfold junkCount
  split_ifs <;> omega

theorem card_le_size : ∃ c d : ℕ, ∀ I, Nat.card (Univ q I) ≤ c * (size I + 1) ^ d := by
  refine ⟨4, 1, fun I => ?_⟩
  rw [natCard_univ, pow_one]
  have h1 := width_le_size I
  have h2 := card_objsOf_le I.db.slices
  have h3 := length_le_slicesBits I.db.slices
  have h4 := junkCount_le (q := q) I
  have h5 := size_eq I
  unfold objSet at *
  omega

variable (q) in
/-- The sum of the encoding lengths of the names and arities of the symbols of `EDB(π)`. -/
def symBits : ℕ := ((edbList q).map fun R => natBits R.name + natBits R.arity).sum

variable (q) in
/-- The sum of the arities of the symbols of `EDB(π)`. -/
def arSum : ℕ := ((edbList q).map RelSym.arity).sum

theorem slice_card_le {I : Instance} (hv : Valid q I) {S : Finset GroundAtom}
    (hS : S ∈ I.db.slices) :
    S.card ≤ ((edbList q).length + 1) * ((objSet I).card + 1) ^ arSum q := by
  classical
  let f : GroundAtom → Option (Fin (edbList q).length) × (Fin (arSum q) → Option (objSet I)) :=
    fun a => (if h : (edbList q).idxOf a.rel < (edbList q).length then some ⟨_, h⟩ else none,
      fun i => match a.args[(i : ℕ)]? with
        | some d => if h : d ∈ objSet I then some ⟨d, h⟩ else none
        | none => none)
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    obtain ⟨hra, hla⟩ := hv.1 S hS a ha
    obtain ⟨hrb, hlb⟩ := hv.1 S hS b hb
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [f, List.idxOf_lt_length_of_mem hra, List.idxOf_lt_length_of_mem hrb, dite_true,
      Option.some.injEq, Fin.mk.injEq] at h1 h2
    have hrel : a.rel = b.rel := by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hra),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hrb)]
      simp only [h1]
    have hM : a.rel.arity ≤ arSum q := List.le_sum_of_mem (List.mem_map_of_mem hra)
    have har : a.rel.arity = b.rel.arity := by rw [hrel]
    have hargs : a.args = b.args := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < arSum q
      · have := congrFun h2 ⟨i, hi⟩
        simp only at this
        rcases ha' : a.args[i]? with _ | d <;> rcases hb' : b.args[i]? with _ | d'
        · rfl
        · have : i < b.args.length := (List.getElem?_eq_some_iff.mp hb').1
          have : a.args.length ≤ i := List.getElem?_eq_none_iff.mp ha'
          omega
        · have : i < a.args.length := (List.getElem?_eq_some_iff.mp ha').1
          have : b.args.length ≤ i := List.getElem?_eq_none_iff.mp hb'
          omega
        · rw [ha', hb'] at this
          have hda : d ∈ objSet I := mem_objSet.mpr ⟨S, hS, a, ha, List.mem_of_getElem? ha'⟩
          have hdb : d' ∈ objSet I := mem_objSet.mpr ⟨S, hS, b, hb, List.mem_of_getElem? hb'⟩
          simp only [hda, hdb, dite_true, Option.some.injEq, Subtype.mk.injEq] at this
          rw [this]
      · rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]
    obtain ⟨ra, aa⟩ := a
    obtain ⟨rb, ab⟩ := b
    simp only at hrel hargs
    rw [hrel, hargs]
  calc S.card ≤ (Finset.univ : Finset (Option (Fin (edbList q).length) ×
        (Fin (arSum q) → Option (objSet I)))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = _ := by simp [Fintype.card_option]

theorem atom_bits_le {I : Instance} (hv : Valid q I) {S : Finset GroundAtom}
    (hS : S ∈ I.db.slices) {a : GroundAtom} (ha : a ∈ S) :
    a.bits ≤ symBits q + arSum q * (width I + 1) := by
  obtain ⟨hr, hl⟩ := hv.1 S hS a ha
  have h1 : natBits a.rel.name + natBits a.rel.arity ≤ symBits q :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun R => natBits R.name + natBits R.arity) hr)
  have h2 : a.rel.arity ≤ arSum q := List.le_sum_of_mem (List.mem_map_of_mem hr)
  have h3 : (a.args.map natBits).sum ≤ a.args.length * (width I + 1) := by
    have := List.sum_le_length_nsmul (a.args.map natBits) (width I + 1) (by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have := size_le_width (.inr (mem_objSet.mpr ⟨S, hS, a, ha, hd⟩))
      unfold natBits
      omega)
    simpa using this
  have h4 : a.args.length * (width I + 1) ≤ arSum q * (width I + 1) :=
    Nat.mul_le_mul_right _ (hl ▸ h2)
  unfold GroundAtom.bits
  omega

theorem size_le_card : ∃ c d : ℕ, ∀ I, size I ≤ c * (Nat.card (Univ q I) + 1) ^ d := by
  refine ⟨6 + goalArity q + ((edbList q).length + 1) * (symBits q + arSum q), arSum q + 2,
    fun I => ?_⟩
  set X := Nat.card (Univ q I) + 1 with hXdef
  set Q := ((edbList q).length + 1) * (symBits q + arSum q) with hQ
  have hN := natCard_univ (q := q) I
  have hX1 : 1 ≤ X := by omega
  have hXd : X ≤ X ^ (arSum q + 2) := by
    simpa using Nat.pow_le_pow_right hX1 (show 1 ≤ arSum q + 2 by omega)
  by_cases hv : Valid q I
  · have hw : width I + 1 ≤ X := by omega
    have ho : (objSet I).card + 1 ≤ X := by omega
    have hn : I.db.slices.length ≤ X := by omega
    -- the timestamps
    have hl : intBits I.db.start ≤ width I + 2 := by
      have := size_le_width (I := I) (n := I.db.start.natAbs) (.inl (by
        have : I.db.start.natAbs = I.db.start.toNat ∨ I.db.start.natAbs = (-I.db.start).toNat := by omega
        rcases this with h | h <;> simp [numbers, h]))
      unfold intBits
      omega
    have hl' : intBits I.time ≤ width I + 2 := by
      have := size_le_width (I := I) (n := I.time.natAbs) (.inl (by
        have : I.time.natAbs = I.time.toNat ∨ I.time.natAbs = (-I.time).toNat := by omega
        rcases this with h | h <;> simp [numbers, h]))
      unfold intBits
      omega
    -- the tuple
    have ht : (I.tuple.map natBits).sum ≤ goalArity q * X := by
      have := List.sum_le_length_nsmul (I.tuple.map natBits) (width I + 1) (by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        have := size_le_width (I := I) (n := d) (.inl (by simp [numbers, hd]))
        unfold natBits
        omega)
      simp only [List.length_map, hv.2, smul_eq_mul] at this
      exact this.trans (Nat.mul_le_mul_left _ hw)
    -- the slices
    have hS : ∀ S ∈ I.db.slices, 1 + S.sum GroundAtom.bits ≤ 1 + Q * X ^ (arSum q + 1) := by
      intro S hS
      have h1 : S.sum GroundAtom.bits ≤ S.card * (symBits q + arSum q * (width I + 1)) := by
        simpa using Finset.sum_le_card_nsmul S GroundAtom.bits _ fun a ha => atom_bits_le hv hS ha
      have h2 := slice_card_le hv hS
      have h3 : symBits q + arSum q * (width I + 1) ≤ (symBits q + arSum q) * X := by
        nlinarith
      have h4 : ((objSet I).card + 1) ^ arSum q ≤ X ^ arSum q := Nat.pow_le_pow_left ho _
      calc 1 + S.sum GroundAtom.bits
          ≤ 1 + S.card * (symBits q + arSum q * (width I + 1)) := by omega
        _ ≤ 1 + (((edbList q).length + 1) * X ^ arSum q) * ((symBits q + arSum q) * X) := by
          gcongr
          exact h2.trans (Nat.mul_le_mul_left _ h4)
        _ = 1 + Q * X ^ (arSum q + 1) := by rw [hQ]; ring
    have hsb : slicesBits I.db.slices ≤ X * (1 + Q * X ^ (arSum q + 1)) := by
      have := List.sum_le_length_nsmul (I.db.slices.map fun S => 1 + S.sum GroundAtom.bits)
        (1 + Q * X ^ (arSum q + 1)) (by
          intro x hx
          obtain ⟨S, hS', rfl⟩ := List.mem_map.mp hx
          exact hS S hS')
      simp only [List.length_map, smul_eq_mul] at this
      exact this.trans (Nat.mul_le_mul_right _ hn)
    have hsb' : X * (1 + Q * X ^ (arSum q + 1)) = X + Q * X ^ (arSum q + 2) := by ring
    have hk : goalArity q * X ≤ goalArity q * X ^ (arSum q + 2) := Nat.mul_le_mul_left _ hXd
    rw [size_eq]
    nlinarith
  · have hj : junkCount q I = size I := by simp [junkCount, hv]
    have : size I ≤ X := by omega
    nlinarith

end SizeBounds

variable (q) in
/-- The encoding of the instances of the answering problem for `q` as `L q`-structures:
universe `Spec.Univ q I`, relations computed by `Spec.encRel q I`. -/
def encoding : Encoding (L q) Instance where
  size := size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel q I R x
  card_le := card_le_size
  le_card := size_le_card

variable (q) in
/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : (encoding q).size = Problem.size := rfl

/-! ### The encoded structures -/

section EncodedFacts

variable {I : Instance}

/-- The encoded structure, on `Spec.Univ q I`. -/
instance encStr (I : Instance) : (L q).Structure (Univ q I) := (encoding q).str I

theorem natCard_sum_subtype {α β : Type} [Finite α] [Finite β] (P : α ⊕ β → Prop) :
    Nat.card {x // P x} = Nat.card {a // P (.inl a)} + Nat.card {b // P (.inr b)} := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]

theorem natCard_subtype_false {α : Type} (P : α → Prop) (h : ∀ a, ¬ P a) :
    Nat.card {a // P a} = 0 := by
  have : IsEmpty {a // P a} := ⟨fun x => h x.1 x.2⟩
  exact Nat.card_of_isEmpty

theorem natCard_sum_inl {α β : Type} [Finite α] [Finite β] {P : α ⊕ β → Prop}
    (h : ∀ b, ¬ P (.inr b)) : Nat.card {x // P x} = Nat.card {a // P (.inl a)} := by
  rw [natCard_sum_subtype, natCard_subtype_false _ h, add_zero]

theorem natCard_sum_inr {α β : Type} [Finite α] [Finite β] {P : α ⊕ β → Prop}
    (h : ∀ a, ¬ P (.inl a)) : Nat.card {x // P x} = Nat.card {b // P (.inr b)} := by
  rw [natCard_sum_subtype, natCard_subtype_false _ h, zero_add]

theorem natCard_fin_lt {w : ℕ} (p : Fin w) : Nat.card {a : Fin w // a < p} = p := by
  have : Nat.card {a : Fin w // a < p} = Nat.card (Set.Iio p) := rfl
  rw [this, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  simp

theorem enc_relMap {n : ℕ} (r : Rel q n) (x : Fin n → Univ q I) :
    RelMap (L := L q) r x ↔ encRel q I r x = true := Iff.rfl

theorem enc_rel1 (r : Rel q 1) (x : Univ q I) :
    Rel1 r x ↔ encRel q I r ![x] = true := Iff.rfl

theorem enc_rel2 (r : Rel q 2) (x y : Univ q I) :
    Rel2 r x y ↔ encRel q I r ![x, y] = true := Iff.rfl

theorem enc_posRank (p : Fin (width I)) :
    posRank q (Univ q I) (.inl p) = p := by
  unfold posRank
  rw [natCard_sum_inl]
  · have h : ∀ a : Fin (width I), (Rel1 (q := q) .pos (A := Univ q I) (.inl a) ∧
        Rel2 (q := q) .posLt (A := Univ q I) (.inl a) (.inl p)) ↔ a < p := by
      intro a
      simp [enc_rel1, enc_rel2, encRel, isPos, posLtBool]
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), natCard_fin_lt]
  · intro b hb
    simp [enc_rel1, encRel, isPos] at hb

theorem enc_tmIndex (t : Fin I.db.slices.length) :
    tmIndex q (Univ q I) (.inr (.inr (.inl t))) = t := by
  unfold tmIndex
  rw [natCard_sum_inr, natCard_sum_inr, natCard_sum_inl]
  · have h : ∀ a : Fin I.db.slices.length,
        (Rel1 (q := q) .tm (A := Univ q I) (.inr (.inr (.inl a))) ∧
        Rel2 (q := q) .tmLt (A := Univ q I) (.inr (.inr (.inl a))) (.inr (.inr (.inl t))))
          ↔ a < t := by
      intro a
      simp [enc_rel1, enc_rel2, encRel, isTm, tmLtBool]
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), natCard_fin_lt]
  all_goals
    intro b hb
    simp [enc_rel1, encRel, isTm] at hb

theorem enc_tmCount : tmCount q (Univ q I) = I.db.slices.length := by
  unfold tmCount
  rw [natCard_sum_inr, natCard_sum_inr, natCard_sum_inl]
  · have h : ∀ a : Fin I.db.slices.length,
        Rel1 (q := q) .tm (A := Univ q I) (.inr (.inr (.inl a))) ↔ True := by
      intro a
      simp [enc_rel1, encRel, isTm]
    rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans (Equiv.subtypeUnivEquiv fun _ => trivial)),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  all_goals
    intro b hb
    simp [enc_rel1, encRel, isTm] at hb

/-- A number all of whose digits lie on positions is read back from the positions of the
encoding. -/
theorem enc_bitVal {X : Univ q I → Prop} {n : ℕ} (hn : ∀ i, n.testBit i = true → i < width I)
    (hX : ∀ x, X x → isPos x = true) (hXp : ∀ p : Fin (width I), X (.inl p) ↔ n.testBit p = true) :
    BitVal q X n := by
  intro i
  constructor
  · intro h
    exact ⟨.inl ⟨i, hn i h⟩, rfl, enc_posRank _, (hXp _).mpr h⟩
  · rintro ⟨x, -, hr, hxX⟩
    cases x with
    | inl p =>
      rw [enc_posRank] at hr
      subst hr
      exact (hXp p).mp hxX
    | inr y => exact absurd (hX _ hxX) (by simp [isPos])

theorem enc_bitVal_number {n : ℕ} (hn : n ∈ numbers I) {X : Univ q I → Prop}
    (hX : ∀ x, X x ↔ bitAt n x = true) : BitVal q X n :=
  enc_bitVal (fun _ h => lt_width_of_testBit (.inl hn) h)
    (fun x hx => by
      cases x with
      | inl => rfl
      | inr y => exact absurd ((hX _).mp hx) (by simp [bitAt]))
    (fun p => by rw [hX]; rfl)

theorem enc_bitVal_obj (d : {d // d ∈ objSet I}) :
    BitVal q (Rel2 (q := q) .objBit (A := Univ q I) (.inr (.inl d))) d.1 :=
  enc_bitVal (fun _ h => lt_width_of_testBit (.inr d.2) h)
    (fun x hx => by cases x <;> simp_all [enc_rel2, encRel, objBitBool, isPos])
    (fun p => Iff.rfl)

theorem objName_of_bitVal {y : Univ q I} {c w : ℕ} (hc : objName? y = some c)
    (hw : BitVal q (Rel2 (q := q) .objBit y) w) : w = c := by
  rcases y with p | d | t | k
  · simp [objName?] at hc
  · simp only [objName?, Option.some.injEq] at hc
    subst hc
    exact hw.unique (enc_bitVal_obj d)
  · simp [objName?] at hc
  · simp [objName?] at hc

theorem args_eq_ofFn {m : ℕ} {y : Fin m → Univ q I} {w : Fin m → ℕ}
    (hw : ∀ i, BitVal q (Rel2 (q := q) .objBit (y i)) (w i)) {l : List ℕ}
    (hl : l.map some = List.ofFn fun i => objName? (y i)) : l = List.ofFn w := by
  have key : ∀ i, objName? (y i) = some (w i) := by
    intro i
    have h1 : (l.map some)[(i : ℕ)]? = some (objName? (y i)) := by
      rw [hl, List.getElem?_ofFn]
      simp
    rw [List.getElem?_map] at h1
    cases hli : l[(i : ℕ)]? with
    | none => simp [hli] at h1
    | some c =>
      simp only [hli, Option.map_some, Option.some.injEq] at h1
      rw [← h1, objName_of_bitVal h1.symm (hw i)]
  apply List.map_injective_iff.mpr (Option.some_injective ℕ)
  rw [hl, List.map_ofFn]
  congr 1
  funext i
  exact key i

theorem enc_slice (hv : Valid q I) {j : ℕ} {S : Finset GroundAtom}
    (hS : I.db.slices[j]? = some S) (g : GroundAtom) :
    g ∈ S ↔ AtomAt q (Univ q I) j g := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hS
  constructor
  · intro hg
    obtain ⟨hrel, hlen⟩ := hv.1 _ (List.getElem_mem hj) g hg
    let r : Fin (edbList q).length := ⟨(edbList q).idxOf g.rel, List.idxOf_lt_length_of_mem hrel⟩
    have hr : (edbList q)[r] = g.rel := List.getElem_idxOf _
    have hlen' : g.args.length = edbArity q r := by rw [hlen, edbArity, hr]
    have hi : ∀ i : Fin (edbArity q r), (i : ℕ) < g.args.length :=
      fun i => lt_of_lt_of_eq i.isLt hlen'.symm
    have hmem : ∀ i : Fin (edbArity q r), g.args[(i : ℕ)]'(hi i) ∈ objSet I :=
      fun i => mem_objSet.mpr ⟨_, List.getElem_mem hj, g, hg, List.getElem_mem _⟩
    have hofFn : g.args = List.ofFn fun i : Fin (edbArity q r) => g.args[(i : ℕ)]'(hi i) := by
      apply List.ext_getElem (by simp [hlen'])
      intro n h1 h2
      simp
    refine ⟨r, Fin.cons (.inr (.inr (.inl ⟨j, hj⟩)))
      (fun i => .inr (.inl ⟨g.args[(i : ℕ)]'(hi i), hmem i⟩)),
      fun i => g.args[(i : ℕ)]'(hi i), ?_, rfl, enc_tmIndex _, fun i => enc_bitVal_obj _, ?_⟩
    · refine (enc_relMap _ _).mpr ?_
      simp only [encRel, Fin.cons_zero, Fin.cons_succ, atomAtBool, atomBool, decide_eq_true_eq]
      refine ⟨g, hg, hr.symm, ?_⟩
      conv_lhs => rw [hofFn]
      simp only [List.map_ofFn, objName?]
      rfl
    · obtain ⟨rel, args⟩ := g
      simp only at hr hofFn ⊢
      rw [← hr, ← hofFn]
  · rintro ⟨r, x, v, hx, -, hi, hw, rfl⟩
    have hx' : atomAtBool r (x 0) (fun i => x i.succ) = true := hx
    rcases h0 : x 0 with p | d | t | k
    · rw [h0] at hx'
      simp [atomAtBool] at hx'
    · rw [h0] at hx'
      simp [atomAtBool] at hx'
    · rw [h0, enc_tmIndex] at hi
      subst hi
      rw [h0] at hx'
      simp only [atomAtBool, atomBool, decide_eq_true_eq] at hx'
      obtain ⟨g', hg', hrel, hargs⟩ := hx'
      have := args_eq_ofFn (fun i => hw i) hargs
      obtain ⟨rel', args'⟩ := g'
      simp only at hrel this
      subst hrel this
      exact hg'
    · rw [h0] at hx'
      simp [atomAtBool] at hx'

theorem enc_presents (hv : Valid q I) : Presents q (Univ q I) I where
  start := ⟨_, _, enc_bitVal_number (by simp [numbers]) fun _ => Iff.rfl,
    enc_bitVal_number (by simp [numbers]) fun _ => Iff.rfl, (Int.toNat_sub_toNat_neg _).symm⟩
  time := ⟨_, _, enc_bitVal_number (by simp [numbers]) fun _ => Iff.rfl,
    enc_bitVal_number (by simp [numbers]) fun _ => Iff.rfl, (Int.toNat_sub_toNat_neg _).symm⟩
  length := enc_tmCount.symm
  slice _ _ hS g := enc_slice hv hS g
  tuple := by
    have hi : ∀ i : Fin (goalArity q), (i : ℕ) < I.tuple.length :=
      fun i => lt_of_lt_of_eq i.isLt hv.2.symm
    refine ⟨fun i => I.tuple[(i : ℕ)]'(hi i), fun i => ?_, ?_⟩
    · refine enc_bitVal_number (by simp [numbers]) fun x => ?_
      show encRel q I (Rel.tupleBit i) ![x] = true ↔ _
      simp [encRel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi i)]
    · apply List.ext_getElem (by simp [hv.2])
      intro n h1 h2
      simp

end EncodedFacts

/-! ## Well-formedness -/

section WellFormed

variable (q)

/-- The symbol `pos`, as a symbol of `L q`. -/
def sPos : (L q).Relations 1 := Rel.pos
/-- The symbol `obj`, as a symbol of `L q`. -/
def sObj : (L q).Relations 1 := Rel.obj
/-- The symbol `tm`, as a symbol of `L q`. -/
def sTm : (L q).Relations 1 := Rel.tm
/-- The symbol `junk`, as a symbol of `L q`. -/
def sJunk : (L q).Relations 1 := Rel.junk
/-- The symbol `posLt`, as a symbol of `L q`. -/
def sPosLt : (L q).Relations 2 := Rel.posLt
/-- The symbol `tmLt`, as a symbol of `L q`. -/
def sTmLt : (L q).Relations 2 := Rel.tmLt
/-- The symbol `objBit`, as a symbol of `L q`. -/
def sObjBit : (L q).Relations 2 := Rel.objBit
/-- The symbols `startPos`, `startNeg`, `nowPos`, `nowNeg` and `tupleBit i`, which write
numbers on the positions, as symbols of `L q`. -/
def sNum : Option (Fin (goalArity q)) ⊕ Fin 3 → (L q).Relations 1
  | .inl none => Rel.startPos
  | .inl (some i) => Rel.tupleBit i
  | .inr 0 => Rel.startNeg
  | .inr 1 => Rel.nowPos
  | .inr 2 => Rel.nowNeg
/-- The symbol `atom j`, as a symbol of `L q`. -/
def sAtom (j : Fin (edbList q).length) : (L q).Relations (edbArity q j + 1) := Rel.atom j

/-- Every element has exactly one of the four sorts. -/
noncomputable def sortsClause : (L q).Sentence :=
  fo% ∀ x, ((sPos q)(x) ∨ (sObj q)(x) ∨ (sTm q)(x) ∨ (sJunk q)(x)) ∧
    ¬((sPos q)(x) ∧ (sObj q)(x)) ∧ ¬((sPos q)(x) ∧ (sTm q)(x)) ∧
    ¬((sPos q)(x) ∧ (sJunk q)(x)) ∧ ¬((sObj q)(x) ∧ (sTm q)(x)) ∧
    ¬((sObj q)(x) ∧ (sJunk q)(x)) ∧ ¬((sTm q)(x) ∧ (sJunk q)(x))

/-- `lt` is a strict linear order on the elements of sort `srt`, and relates only them. -/
noncomputable def orderClause (srt : (L q).Relations 1) (lt : (L q).Relations 2) :
    (L q).Sentence :=
  fo% (∀ x y, (lt)(x, y) → (srt)(x) ∧ (srt)(y)) ∧ (∀ x, ¬ (lt)(x, x)) ∧
    (∀ x y z, (lt)(x, y) ∧ (lt)(y, z) → (lt)(x, z)) ∧
    (∀ x y, (srt)(x) ∧ (srt)(y) → (lt)(x, y) ∨ x ≐ y ∨ (lt)(y, x))

/-- `objBit` relates objects to positions; the numbers are written on positions. -/
noncomputable def bitsClause : (L q).Sentence :=
  fo% (∀ x y, (sObjBit q)(x, y) → (sObj q)(x) ∧ (sPos q)(y)) ∧
    ⋀ k, ∀ x, (sNum q k)(x) → (sPos q)(x)

/-- The atom relations relate a time point to objects. -/
noncomputable def atomClause (j : Fin (edbList q).length) : (L q).Sentence :=
  Formula.iAlls (Fin (edbArity q j + 1))
    ((Relations.formula (sAtom q j) fun i => Term.var (Sum.inr i)).imp
      (Relations.formula₁ (sTm q) (Term.var (Sum.inr 0)) ⊓
        Formula.iInf fun i : Fin (edbArity q j) =>
          Relations.formula₁ (sObj q) (Term.var (Sum.inr i.succ))))

/-- Two distinct objects have distinct names. -/
noncomputable def namesClause : (L q).Sentence :=
  fo% ∀ x y, (sObj q)(x) ∧ (sObj q)(y) ∧ ¬ x ≐ y →
    ∃ p, ¬ ((sObjBit q)(x, p) ↔ (sObjBit q)(y, p))

/-- The well-formedness sentence: the four sorts partition the universe, positions and time
points are linearly ordered, every relation relates elements of the right sorts, and
distinct objects have distinct names. -/
noncomputable def wfSentence : (L q).Sentence :=
  sortsClause q ⊓ orderClause q (sPos q) (sPosLt q) ⊓ orderClause q (sTm q) (sTmLt q) ⊓
    bitsClause q ⊓ Formula.iInf (atomClause q) ⊓ namesClause q

/-- The structures satisfying the well-formedness sentence. -/
noncomputable def wellFormed : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

variable {q} {A : Type} [(L q).Structure A]

theorem realize_sortsClause : A ⊨ sortsClause q ↔ ∀ x : A,
    (Rel1 (q := q) .pos x ∨ Rel1 (q := q) .obj x ∨ Rel1 (q := q) .tm x ∨ Rel1 (q := q) .junk x) ∧
    ¬(Rel1 (q := q) .pos x ∧ Rel1 (q := q) .obj x) ∧ ¬(Rel1 (q := q) .pos x ∧ Rel1 (q := q) .tm x) ∧
    ¬(Rel1 (q := q) .pos x ∧ Rel1 (q := q) .junk x) ∧ ¬(Rel1 (q := q) .obj x ∧ Rel1 (q := q) .tm x) ∧
    ¬(Rel1 (q := q) .obj x ∧ Rel1 (q := q) .junk x) ∧ ¬(Rel1 (q := q) .tm x ∧ Rel1 (q := q) .junk x) := by
  simp only [sortsClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]
  rfl

theorem fin_cons3_two {α : Type} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → α) 2 = c := rfl

theorem realize_orderClause (srt : (L q).Relations 1) (lt : (L q).Relations 2) :
    A ⊨ orderClause q srt lt ↔
      (∀ x y : A, RelMap lt ![x, y] → RelMap srt ![x] ∧ RelMap srt ![y]) ∧
      (∀ x : A, ¬ RelMap lt ![x, x]) ∧
      (∀ x y z : A, RelMap lt ![x, y] ∧ RelMap lt ![y, z] → RelMap lt ![x, z]) ∧
      (∀ x y : A, RelMap srt ![x] ∧ RelMap srt ![y] →
        RelMap lt ![x, y] ∨ x = y ∨ RelMap lt ![y, x]) := by
  simp only [orderClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  simp [fin_cons3_two]

theorem realize_bitsClause : A ⊨ bitsClause q ↔
    (∀ x y : A, RelMap (sObjBit q) ![x, y] → RelMap (sObj q) ![x] ∧ RelMap (sPos q) ![y]) ∧
    (∀ k (x : A), RelMap (sNum q k) ![x] → RelMap (sPos q) ![x]) := by
  simp only [bitsClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
    Formula.realize_iInf, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  rfl

theorem realize_atomClause (j : Fin (edbList q).length) : A ⊨ atomClause q j ↔
    ∀ x : Fin (edbArity q j + 1) → A, RelMap (sAtom q j) x →
      RelMap (sTm q) ![x 0] ∧ ∀ i : Fin (edbArity q j), RelMap (sObj q) ![x i.succ] := by
  simp only [atomClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_rel, Formula.realize_rel₁, Term.realize_var,
    Formula.realize_iInf, Sum.elim_inr]

theorem realize_namesClause : A ⊨ namesClause q ↔
    ∀ x y : A, RelMap (sObj q) ![x] ∧ RelMap (sObj q) ![y] ∧ x ≠ y →
      ∃ p : A, ¬ (RelMap (sObjBit q) ![x, p] ↔ RelMap (sObjBit q) ![y, p]) := by
  simp only [namesClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
    Formula.realize_iExs, Formula.realize_not, Formula.realize_iff, Formula.realize_equal,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi]
  simp

theorem realize_wfSentence : A ⊨ wfSentence q ↔
    A ⊨ sortsClause q ∧ A ⊨ orderClause q (sPos q) (sPosLt q) ∧
      A ⊨ orderClause q (sTm q) (sTmLt q) ∧ A ⊨ bitsClause q ∧
      (∀ j, A ⊨ atomClause q j) ∧ A ⊨ namesClause q := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iInf]
  tauto

end WellFormed

/-! ### The encoded structures are well-formed -/

section EncodedWF

variable {I : Instance}

theorem isSome_of_map_some {m : ℕ} {f : Fin m → Option ℕ} {l : List ℕ}
    (hl : l.map some = List.ofFn f) (i : Fin m) : (f i).isSome := by
  have h1 : (l.map some)[(i : ℕ)]? = some (f i) := by
    rw [hl, List.getElem?_ofFn]
    simp
  rw [List.getElem?_map] at h1
  cases hli : l[(i : ℕ)]? with
  | none => simp [hli] at h1
  | some c =>
    simp only [hli, Option.map_some, Option.some.injEq] at h1
    rw [← h1]
    rfl

theorem enc_wf : Univ q I ⊨ wfSentence q := by
  rw [realize_wfSentence, realize_sortsClause, realize_orderClause, realize_orderClause,
    realize_bitsClause, realize_namesClause]
  simp only [realize_atomClause, enc_relMap, sPos, sObj, sTm, sPosLt, sTmLt, sObjBit, sAtom,
    enc_rel1]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    rcases x with p | d | t | k <;> simp [encRel, isPos, isObj, isTm, isJunk]
  · intro x y h
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      simp_all [encRel, isPos, posLtBool]
  · intro x
    rcases x with p | d | t | k <;> simp [encRel, posLtBool]
  · intro x y z
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      rcases z with p'' | d'' | t'' | k'' <;> simp [encRel, posLtBool]
    exact lt_trans
  · intro x y
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      simp [encRel, isPos, posLtBool]
    exact lt_trichotomy p p'
  · intro x y h
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      simp_all [encRel, isTm, tmLtBool]
  · intro x
    rcases x with p | d | t | k <;> simp [encRel, tmLtBool]
  · intro x y z
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      rcases z with p'' | d'' | t'' | k'' <;> simp [encRel, tmLtBool]
    exact lt_trans
  · intro x y
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      simp [encRel, isTm, tmLtBool]
    exact lt_trichotomy t t'
  · intro x y h
    rcases x with p | d | t | k <;> rcases y with p' | d' | t' | k' <;>
      simp_all [encRel, isPos, isObj, objBitBool]
  · intro k x h
    rcases x with p | y
    · rfl
    · exfalso
      have h' := (enc_relMap _ _).mp h
      rcases k with (_ | i) | i
      · simp [sNum, encRel, bitAt] at h'
      · simp [sNum, encRel, bitAt] at h'
      · fin_cases i <;> simp [sNum, encRel, bitAt] at h'
  · intro j x hx
    have hx' : atomAtBool j (x 0) (fun i => x i.succ) = true := hx
    rcases h0 : x 0 with p | d | t | k
    · rw [h0] at hx'
      simp [atomAtBool] at hx'
    · rw [h0] at hx'
      simp [atomAtBool] at hx'
    · rw [h0] at hx'
      simp only [atomAtBool, atomBool, decide_eq_true_eq] at hx'
      obtain ⟨g', -, -, hargs⟩ := hx'
      refine ⟨rfl, fun i => ?_⟩
      have := isSome_of_map_some hargs i
      show isObj (x i.succ) = true
      revert this
      generalize x i.succ = y
      rcases y with p | d | t | k <;> simp [objName?, isObj]
    · rw [h0] at hx'
      simp [atomAtBool] at hx'
  · intro x y ⟨hx, hy, hne⟩
    rcases x with p | d | t | k <;> simp [encRel, isObj] at hx
    rcases y with p' | d' | t' | k' <;> simp [encRel, isObj] at hy
    have hne' : d.1 ≠ d'.1 := fun h => hne (by rw [Subtype.ext h])
    obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne hne'
    have hiw : i < width I := by
      cases hb : d.1.testBit i
      · have hb' : d'.1.testBit i = true := by simp_all
        exact lt_width_of_testBit (.inr d'.2) hb'
      · exact lt_width_of_testBit (.inr d.2) hb
    refine ⟨.inl ⟨i, hiw⟩, ?_⟩
    simpa [encRel, objBitBool] using hi

end EncodedWF

/-! ### Faithfulness -/

section Faithful

theorem valid_of_isYes {I : Instance} (h : IsYes q I) : Valid q I :=
  ⟨fun S hS a ha => ⟨(mem_edbList q _).mpr (h.1.2 S hS a ha).1, (h.1.2 S hS a ha).2⟩, h.2.1⟩

theorem size_pos (I : Instance) : 0 < size I := by
  unfold size intBits
  omega

theorem problem_enc_iff (I : Instance) : problem q (Univ q I) ↔ IsYes q I := by
  by_cases hv : Valid q I
  · have hj : junkCount q I = 0 := by simp [junkCount, hv]
    constructor
    · rintro ⟨-, I', hI', hy⟩
      rwa [hI'.unique (enc_presents hv)] at hy
    · intro hy
      refine ⟨fun x hx => ?_, I, enc_presents hv, hy⟩
      rcases x with p | d | t | k
      · simp [enc_rel1, encRel, isJunk] at hx
      · simp [enc_rel1, encRel, isJunk] at hx
      · simp [enc_rel1, encRel, isJunk] at hx
      · exact absurd k.isLt (by omega)
  · constructor
    · rintro ⟨hj, -⟩
      have hk : 0 < junkCount q I := by
        simpa [junkCount, hv] using size_pos I
      exact (hj (.inr (.inr (.inr ⟨0, hk⟩))) rfl).elim
    · intro hy
      exact absurd (valid_of_isYes hy) hv

variable (q) in
/-- **The encoding is faithful**: an instance is a yes-instance exactly when its encoding is
a well-formed yes-instance of `Spec.problem q`. -/
theorem faithful : (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := fun I =>
  (problem_enc_iff I).symm.trans ⟨fun h => ⟨enc_wf, h⟩, And.right⟩

end Faithful

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation (L q))

/-- A relation symbol of `Spec.Rel q`, as a symbol of `L q`. -/
def asRel {n : ℕ} (r : Rel q n) : (L q).Relations n := r

/-- A unary relation of a presented structure. -/
def dRel1 (r : Rel q 1) (x : Fin S.card) : Bool := S.relBool (asRel r) ![x]

/-- A binary relation of a presented structure. -/
def dRel2 (r : Rel q 2) (x y : Fin S.card) : Bool := S.relBool (asRel r) ![x, y]

/-- The rank of a position of a presented structure. -/
def dRank (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p' => dRel1 S .pos p' && dRel2 S .posLt p' p).card

/-- Whether some position of rank `i` satisfies `X`. -/
def dHasBit (X : Fin S.card → Bool) (i : ℕ) : Bool :=
  (List.finRange S.card).any fun p => dRel1 S .pos p && X p && dRank S p == i

/-- The number written by the positions satisfying `X`: the sum of `2 ^ i` over the ranks
`i ≤ S.card` of the positions satisfying `X` (every rank is at most `S.card`). -/
def dVal (X : Fin S.card → Bool) : ℕ :=
  ∑ i ∈ (Finset.range (S.card + 1)).filter (fun i => dHasBit S X i = true), 2 ^ i

/-- The index of a time point of a presented structure. -/
def dTmIndex (t : Fin S.card) : ℕ :=
  (Finset.univ.filter fun t' => dRel1 S .tm t' && dRel2 S .tmLt t' t).card

/-- The number of time points of a presented structure. -/
def dTmCount : ℕ := (Finset.univ.filter fun t => dRel1 S .tm t).card

/-- The slice of index `j` of a presented structure. -/
def dSlice (j : ℕ) : Finset GroundAtom :=
  Finset.univ.biUnion fun r : Fin (edbList q).length =>
    ((Finset.univ : Finset (Fin (edbArity q r + 1) → Fin S.card)).filter fun x =>
        S.relBool (asRel (Rel.atom r)) x && dRel1 S .tm (x 0) && dTmIndex S (x 0) == j).image
      fun x => ⟨(edbList q)[r], List.ofFn fun i => dVal S (dRel2 S .objBit (x i.succ))⟩

/-- The instance presented by a presented structure (`Spec.Presents`). -/
def dInst : Instance where
  db := ⟨(dVal S (dRel1 S .startPos) : ℤ) - dVal S (dRel1 S .startNeg),
    List.ofFn fun j : Fin (dTmCount S) => dSlice S j⟩
  tuple := List.ofFn fun i => dVal S (dRel1 S (.tupleBit i))
  time := (dVal S (dRel1 S .nowPos) : ℤ) - dVal S (dRel1 S .nowNeg)

/-- A fixed no-instance: an empty temporal database (no slices). -/
def noInstance : Instance := ⟨⟨0, []⟩, [], 0⟩

/-- The decoder: the fixed no-instance `Spec.noInstance` if the structure has a junk element,
and otherwise the instance it presents. -/
def dec : Option Instance :=
  if (List.finRange S.card).any (dRel1 S .junk) then some noInstance else some (dInst S)

theorem d_rel1 (r : Rel q 1) (x : Fin S.card) : Rel1 r x ↔ dRel1 S r x = true := Iff.rfl

theorem d_rel2 (r : Rel q 2) (x y : Fin S.card) : Rel2 r x y ↔ dRel2 S r x y = true := Iff.rfl

theorem d_posRank (p : Fin S.card) : posRank q (Fin S.card) p = dRank S p := by
  rw [posRank, dRank, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [d_rel1, d_rel2])

theorem d_tmIndex (t : Fin S.card) : tmIndex q (Fin S.card) t = dTmIndex S t := by
  rw [tmIndex, dTmIndex, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [d_rel1, d_rel2])

theorem d_tmCount : tmCount q (Fin S.card) = dTmCount S := by
  rw [tmCount, dTmCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [d_rel1])

theorem dRank_le (p : Fin S.card) : dRank S p ≤ S.card :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem testBit_sum_two_pow (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, 2 ^ i).testBit j = true ↔ j ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

theorem d_bitVal (X : Fin S.card → Bool) : BitVal q (fun p => X p = true) (dVal S X) := by
  intro i
  rw [dVal, testBit_sum_two_pow]
  simp only [Finset.mem_filter, Finset.mem_range, dHasBit, List.any_eq_true, List.mem_finRange,
    true_and, Bool.and_eq_true, beq_iff_eq, d_rel1, d_posRank]
  constructor
  · rintro ⟨-, p, ⟨hp, hx⟩, hr⟩
    exact ⟨p, hp, hr, hx⟩
  · rintro ⟨p, hp, hr, hx⟩
    exact ⟨hr ▸ Nat.lt_succ_of_le (dRank_le S p), p, ⟨hp, hx⟩, hr⟩

theorem d_presents : Presents q (Fin S.card) (dInst S) where
  start := ⟨_, _, d_bitVal S _, d_bitVal S _, rfl⟩
  time := ⟨_, _, d_bitVal S _, d_bitVal S _, rfl⟩
  length := by simp [dInst, d_tmCount]
  slice j T hT g := by
    simp only [dInst, List.getElem?_ofFn] at hT
    obtain ⟨hj, rfl⟩ : ∃ hj : j < dTmCount S, dSlice S j = T := by
      by_cases hj : j < dTmCount S
      · simp [hj] at hT
        exact ⟨hj, hT⟩
      · simp [hj] at hT
    simp only [dSlice, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨r, x, ⟨⟨hx, ht⟩, hi⟩, rfl⟩
      exact ⟨r, x, _, hx, ht, (d_tmIndex S _).trans hi, fun i => d_bitVal S _, rfl⟩
    · rintro ⟨r, x, v, hx, ht, hi, hv, rfl⟩
      refine ⟨r, x, ⟨⟨hx, ht⟩, (d_tmIndex S _).symm.trans hi⟩, ?_⟩
      congr 2
      funext i
      exact (d_bitVal S _).unique (hv i)
  tuple := ⟨_, fun i => d_bitVal S _, rfl⟩

theorem not_isYes_noInstance : ¬ IsYes q noInstance := fun h => by
  have := h.1.1
  simp [noInstance] at this

theorem dec_sound (I : Instance) (hI : I ∈ dec S) : IsYes q I ↔ problem q (Fin S.card) := by
  unfold dec at hI
  split_ifs at hI with hj
  · rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    obtain ⟨x, -, hx⟩ := List.any_eq_true.mp hj
    exact ⟨fun h => (not_isYes_noInstance h).elim, fun h => (h.1 x hx).elim⟩
  · rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    have hnj : ∀ x : Fin S.card, ¬ Rel1 (q := q) .junk x := fun x hx =>
      hj (List.any_eq_true.mpr ⟨x, List.mem_finRange x, hx⟩)
    constructor
    · intro h
      exact ⟨hnj, _, d_presents S, h⟩
    · rintro ⟨-, I', hI', h⟩
      rwa [hI'.unique (d_presents S)] at h

end Decoder

variable (q) in
/-- **The decoding**: every presented structure is read back as a concrete instance, the
instance it presents, or a fixed no-instance when it has a junk element. -/
def decoding : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := dec
  sound := dec_sound
  total S _ _ := by
    unfold dec
    split_ifs <;> rfl

end Spec

open DescriptiveComplexity in
/-- Theorem 4 (second claim) of Artale, Gnatenko, Ryzhikov and Zakharyaschev, for linear
queries in data complexity: for every linear datalog^○◇ query `(π, G)`, answering it on
well-formed structures is in NL, and for some linear query it is NL-hard. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL) ∧
  (∃ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q))
