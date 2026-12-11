import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy

/-!
# Theorem 6.1 on finite structures

The problems `CQEval[Σ, V, Q]` of `Problem.lean`, stated over finite relational structures
with the `DescriptiveComplexity` library.

An instance `(D, k, th)` is a structure whose universe has three sorts:

* *bit positions*, carrying the binary numbers of the instance (relation names, data values,
  and the threshold of the weighted cases), with place values given by the linear order `le`;
* *tuple objects*, one per tuple `R(a₁, …, a_n)` of `D`, whose number is the relation name `R`;
* *entry objects*, one per entry `aⱼ` of a tuple, attached to their tuple by `entOf`, whose
  number is the data value `aⱼ`; the entries of a tuple are listed in the order `le`.

The number `k` is the number of marked `(|x̄| + 1)`-tuples (`kSet`), where `x̄` is the head of
the fixed query. The threshold is the number of marked `(|x̄| + 1)`-tuples (`thSet`) for the
counting volume assignments (`V_elem`, `V_pos`, `V_{Q,D}`), and the rational number
`(P - M) / D` written in binary by three sets of positions (`thPos`, `thNeg`, `thDen`) for
the weighted ones (`V^w_elem`, `V^w_pos`).

See `Spec.NOTES.md` for the encoding and its choices.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The vocabulary -/

/-- Whether the volume assignment is one of the two weighted ones, whose threshold is a
rational number written in binary. -/
def IsWeighted (q : Problem.Param) : Bool :=
  match q.volume with
  | .elemW _ => true
  | .posW _ => true
  | _ => false

/-- The arity of the marked sets carrying `k` and the threshold: the length of the head of
the query, plus one. -/
def arity (q : Problem.Param) : ℕ := q.query.head.length + 1

/-- The relation symbols, for marked sets of arity `r`; `w` tells whether the threshold is
written in binary (`true`) or as the size of a marked set (`false`). -/
inductive Rel (r : ℕ) (w : Bool) : ℕ → Type where
  /-- `le x y`: the linear order of the universe. -/
  | le : Rel r w 2
  /-- `pos p`: `p` is a bit position. -/
  | pos : Rel r w 1
  /-- `tup t`: `t` is a tuple object, a tuple of the database. -/
  | tup : Rel r w 1
  /-- `ent e`: `e` is an entry object, an entry of a tuple of the database. -/
  | ent : Rel r w 1
  /-- `entOf e t`: the entry `e` belongs to the tuple `t`. -/
  | entOf : Rel r w 2
  /-- `bit x p`: the number carried by `x` (the relation name of a tuple object, the data
  value of an entry object) has a `1` at the bit position `p`. -/
  | bit : Rel r w 2
  /-- `kSet x̄`: the `r`-tuple `x̄` is marked; `k` is the number of marked `r`-tuples. -/
  | kSet : Rel r w r
  /-- `thSet x̄` (counting volume assignments): the `r`-tuple `x̄` is marked; the threshold
  is the number of marked `r`-tuples. -/
  | thSet : w = false → Rel r w r
  /-- `thPos p` (weighted volume assignments): bit `p` of the number `P`, where the
  threshold is `(P - M) / D`. -/
  | thPos : w = true → Rel r w 1
  /-- `thNeg p` (weighted volume assignments): bit `p` of the number `M`. -/
  | thNeg : w = true → Rel r w 1
  /-- `thDen p` (weighted volume assignments): bit `p` of the number `D`. -/
  | thDen : w = true → Rel r w 1

/-- The relational language with the relation symbols `Rel r w`. -/
abbrev lang (r : ℕ) (w : Bool) : Language := ⟨fun _ => Empty, Rel r w⟩

instance (r : ℕ) (w : Bool) : (lang r w).IsRelational :=
  fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary of the instances of `CQEval[Σ, V, Q]`. -/
abbrev L (q : Problem.Param) : Language := lang (arity q) (IsWeighted q)

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (lang (arity q) (IsWeighted q)).IsRelational

/-! ## Reading a structure as an instance -/

section Reading

variable (q : Problem.Param) {A : Type} [(L q).Structure A]

/-- The order `le`. -/
def Le (x y : A) : Prop := RelMap (L := L q) Rel.le ![x, y]

/-- `x` is a bit position. -/
def Pos (x : A) : Prop := RelMap (L := L q) Rel.pos ![x]

/-- `x` is a tuple object. -/
def Tup (x : A) : Prop := RelMap (L := L q) Rel.tup ![x]

/-- `x` is an entry object. -/
def Ent (x : A) : Prop := RelMap (L := L q) Rel.ent ![x]

/-- `e` is an entry object of the tuple `t`. -/
def EntryOf (t e : A) : Prop := Ent q e ∧ RelMap (L := L q) Rel.entOf ![e, t]

/-- The bit relation `bit x p`. -/
def Bit (x p : A) : Prop := RelMap (L := L q) Rel.bit ![x, p]

/-- The number carried by `x`: `∑ 2 ^ i` over the bit positions `p` with `bit x p`, `i` being
the number of bit positions below `p`. -/
noncomputable def num (x : A) : ℕ := binNum (Le q) (Pos q) (Bit q x)

/-- The index (from `0`) of the entry `e` in the tuple `t`: the number of entries of `t`
below `e`. -/
noncomputable def erank (t e : A) : ℕ := bitRank (Le q) (EntryOf q t) e

/-- The number of entries of the tuple `t`. -/
noncomputable def ecount (t : A) : ℕ := Set.ncard {e | EntryOf q t e}

/-- The tuple object `t` reads as the tuple `τ = R(a₀, …, a_{n-1})`: `R` is the number of
`t`, `n` is the number of entries of `t`, and the entry of index `j` carries the number
`aⱼ`. -/
def TupleReads (t : A) (τ : Problem.Tuple) : Prop :=
  τ.1 = num q t ∧ τ.2.length = ecount q t ∧
    ∀ e, EntryOf q t e → τ.2[erank q t e]? = some (num q e)

variable (A) in
/-- The number `k`: the number of marked `r`-tuples of `kSet`. -/
noncomputable def kValue : ℕ := Set.ncard {x : Fin (arity q) → A | RelMap (L := L q) Rel.kSet x}

variable (A) in
/-- The number written in binary by a set of bit positions. -/
noncomputable def binOf (R : (L q).Relations 1) : ℕ := binNum (Le q (A := A)) (Pos q) (fun p => RelMap R ![p])

variable (A) in
/-- The threshold: the number of marked `r`-tuples of `thSet` for the counting volume
assignments, and `(P - M) / D` for the weighted ones, `P`, `M`, `D` being the numbers
written by `thPos`, `thNeg`, `thDen`. -/
noncomputable def thValue : ℚ :=
  if h : IsWeighted q = true then
    (((binOf q A (Rel.thPos h) : ℤ) - (binOf q A (Rel.thNeg h) : ℤ) : ℚ) /
      (binOf q A (Rel.thDen h) : ℚ))
  else
    (Set.ncard {x : Fin (arity q) → A |
      RelMap (L := L q) (Rel.thSet (Bool.eq_false_iff.mpr h)) x} : ℚ)

variable (A) in
/-- The structure `A` reads as the instance `x`: the database of `x` is the set of tuples
read by the tuple objects, and `k` and the threshold are those of `A`. -/
def Represents (x : Problem.Instance) : Prop :=
  (∀ τ, τ ∈ x.db ↔ ∃ t : A, Tup q t ∧ TupleReads q t τ) ∧ x.k = kValue q A ∧ x.th = thValue q A

end Reading

/-! ## Invariance under isomorphisms -/

section Iso

variable {q : Problem.Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]
  (e : A ≃[L q] B)

include e

private theorem rel₁ (R : (L q).Relations 1) (a : A) :
    RelMap R ![a] ↔ RelMap R ![e a] := relMap_equiv₁ e R a

private theorem rel₂ (R : (L q).Relations 2) (a b : A) :
    RelMap R ![a, b] ↔ RelMap R ![e a, e b] := relMap_equiv₂ e R a b

private theorem num_iso (x : A) : num q (e x) = num q x :=
  (binNum_equiv e.toEquiv (fun a b => rel₂ e Rel.le a b) (fun a => rel₁ e Rel.pos a)
    (fun a => rel₂ e Rel.bit x a)).symm

private theorem entryOf_iso (t x : A) : EntryOf q t x ↔ EntryOf q (e t) (e x) :=
  and_congr (rel₁ e Rel.ent x) (rel₂ e Rel.entOf x t)

private theorem erank_iso (t x : A) : erank q (e t) (e x) = erank q t x := by
  unfold erank bitRank
  refine (ncard_setOf_equiv e.toEquiv fun y => ?_).symm
  change (EntryOf q t y ∧ Le q y x ∧ y ≠ x) ↔
    (EntryOf q (e t) (e y) ∧ Le q (e y) (e x) ∧ e y ≠ e x)
  rw [entryOf_iso e t y]
  exact and_congr_right fun _ => and_congr (rel₂ e Rel.le y x)
    ⟨fun h h' => h (e.injective h'), fun h h' => h (congrArg e h')⟩

private theorem ecount_iso (t : A) : ecount q (e t) = ecount q t := by
  unfold ecount
  exact (ncard_setOf_equiv e.toEquiv fun y => entryOf_iso e t y).symm

private theorem tupleReads_iso (t : A) (τ : Problem.Tuple) :
    TupleReads q t τ ↔ TupleReads q (e t) τ := by
  unfold TupleReads
  rw [num_iso, ecount_iso]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => ?_⟩)
  · obtain ⟨y, rfl⟩ := e.surjective y
    rw [erank_iso, num_iso]
    exact h y ((entryOf_iso e t y).mpr hy)
  · rw [← erank_iso e, ← num_iso e]
    exact h (e y) ((entryOf_iso e t y).mp hy)

private theorem setOf_tuple_iso {n : ℕ} (R : (L q).Relations n) :
    Set.ncard {x : Fin n → A | RelMap R x} = Set.ncard {x : Fin n → B | RelMap R x} :=
  ncard_setOf_equiv ((Equiv.refl (Fin n)).arrowCongr e.toEquiv) fun x => (e.map_rel R x).symm

private theorem binOf_iso (R : (L q).Relations 1) : binOf q A R = binOf q B R :=
  binNum_equiv e.toEquiv (fun a b => rel₂ e Rel.le a b) (fun a => rel₁ e Rel.pos a)
    (fun a => rel₁ e R a)

private theorem represents_iso (x : Problem.Instance) :
    Represents q A x ↔ Represents q B x := by
  unfold Represents kValue thValue
  rw [setOf_tuple_iso e Rel.kSet]
  refine and_congr (forall_congr' fun τ => iff_congr Iff.rfl ⟨?_, ?_⟩) (and_congr Iff.rfl ?_)
  · rintro ⟨t, ht, hr⟩
    exact ⟨e t, (rel₁ e Rel.tup t).mp ht, (tupleReads_iso e t τ).mp hr⟩
  · rintro ⟨t, ht, hr⟩
    obtain ⟨t, rfl⟩ := e.surjective t
    exact ⟨t, (rel₁ e Rel.tup t).mpr ht, (tupleReads_iso e t τ).mpr hr⟩
  · split
    · next h => rw [binOf_iso e, binOf_iso e, binOf_iso e]
    · next h => rw [setOf_tuple_iso e]

end Iso

/-! ## The problem -/

/-- The problem `CQEval[Σ, V, Q]` (decision variant) on finite structures: the structure
reads as an instance (`Represents`) that is a yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ x, Represents q A x ∧ Problem.IsYes q x
  iso_invariant e := exists_congr fun x => and_congr (represents_iso e x) Iff.rfl

/-! ## Well-formedness -/

section WF

variable (q : Problem.Param) (A : Type) [(L q).Structure A]

/-- The relation `entOf e t`. -/
def OfRel (e t : A) : Prop := RelMap (L := L q) Rel.entOf ![e, t]

/-- Well-formedness of the threshold: for the weighted volume assignments, `thPos`,
`thNeg`, `thDen` mark bit positions only, and the denominator is not zero; nothing for the
counting ones. -/
def ThWF : Prop :=
  if h : IsWeighted q = true then
    (∀ x : A, RelMap (L := L q) (Rel.thPos h) ![x] ∨ RelMap (L := L q) (Rel.thNeg h) ![x] ∨
        RelMap (L := L q) (Rel.thDen h) ![x] → Pos q x) ∧
      ∃ x : A, RelMap (L := L q) (Rel.thDen h) ![x]
  else True

/-- Well-formedness, as a statement about the structure: `le` is a linear order; every
element is exactly one of a bit position, a tuple object, an entry object; `entOf` relates
entry objects to tuple objects, every entry object to exactly one tuple object; `bit` relates
tuple and entry objects to bit positions; and `ThWF`. -/
def WF : Prop :=
  IsLinOrd (Le q (A := A)) ∧
    (∀ x : A, (Pos q x ∨ Tup q x ∨ Ent q x) ∧ ¬(Pos q x ∧ Tup q x) ∧ ¬(Pos q x ∧ Ent q x) ∧
      ¬(Tup q x ∧ Ent q x)) ∧
    (∀ x y : A, OfRel q A x y → Ent q x ∧ Tup q y) ∧
    (∀ x : A, Ent q x → ∃ y, OfRel q A x y) ∧
    (∀ x y z : A, OfRel q A x y → OfRel q A x z → y = z) ∧
    (∀ x y : A, Bit q x y → (Tup q x ∨ Ent q x) ∧ Pos q y) ∧
    ThWF q A

/-- The first-order sentence of `ThWF`. -/
noncomputable def thWFSentence : (L q).Sentence :=
  if h : IsWeighted q = true then
    (fo% ∀ x, (Rel.thPos h)(x) ∨ (Rel.thNeg h)(x) ∨ (Rel.thDen h)(x) → Rel.pos(x)) ⊓
      (fo% ∃ x, (Rel.thDen h)(x))
  else ⊤

/-- The well-formedness sentence: the first-order sentence of `WF`. -/
noncomputable def wfSentence : (L q).Sentence :=
  (fo% ∀ x, Rel.le(x, x)) ⊓
  ((fo% ∀ x y z, Rel.le(x, y) → Rel.le(y, z) → Rel.le(x, z)) ⊓
  ((fo% ∀ x y, Rel.le(x, y) → Rel.le(y, x) → x ≐ y) ⊓
  ((fo% ∀ x y, Rel.le(x, y) ∨ Rel.le(y, x)) ⊓
  ((fo% ∀ x, (Rel.pos(x) ∨ Rel.tup(x) ∨ Rel.ent(x)) ∧ ¬ (Rel.pos(x) ∧ Rel.tup(x)) ∧
      ¬ (Rel.pos(x) ∧ Rel.ent(x)) ∧ ¬ (Rel.tup(x) ∧ Rel.ent(x))) ⊓
  ((fo% ∀ x y, Rel.entOf(x, y) → Rel.ent(x) ∧ Rel.tup(y)) ⊓
  ((fo% ∀ x, Rel.ent(x) → ∃ y, Rel.entOf(x, y)) ⊓
  ((fo% ∀ x y z, Rel.entOf(x, y) → Rel.entOf(x, z) → y ≐ z) ⊓
  ((fo% ∀ x y, Rel.bit(x, y) → (Rel.tup(x) ∨ Rel.ent(x)) ∧ Rel.pos(y)) ⊓
  thWFSentence q))))))))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

private theorem forall_fin1 {P : (Fin 1 → A) → Prop} : (∀ i, P i) ↔ ∀ x, P ![x] :=
  ⟨fun h x => h _, fun h i => by
    have := h (i 0)
    convert this using 2
    ext j
    fin_cases j
    rfl⟩

private theorem forall_fin2 {P : (Fin 2 → A) → Prop} : (∀ i, P i) ↔ ∀ x y, P ![x, y] :=
  ⟨fun h x y => h _, fun h i => by
    have := h (i 0) (i 1)
    convert this using 2
    ext j
    fin_cases j <;> rfl⟩

private theorem forall_fin3 {P : (Fin 3 → A) → Prop} : (∀ i, P i) ↔ ∀ x y z, P ![x, y, z] :=
  ⟨fun h x y z => h _, fun h i => by
    have := h (i 0) (i 1) (i 2)
    convert this using 2
    ext j
    fin_cases j <;> rfl⟩

private theorem exists_fin1 {P : (Fin 1 → A) → Prop} : (∃ i, P i) ↔ ∃ x, P ![x] :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by
    convert h using 2
    ext j
    fin_cases j
    rfl⟩, fun ⟨x, h⟩ => ⟨_, h⟩⟩

theorem realize_wfSentence : A ⊨ wfSentence q ↔ WF q A := by
  have hth : A ⊨ thWFSentence q ↔ ThWF q A := by
    unfold thWFSentence ThWF
    split
    · simp only [Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
        Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₁,
        Term.realize_var, Sum.elim_inr, forall_fin1, exists_fin1, Matrix.cons_val_zero, Pos]
    · simp only [Sentence.Realize, Formula.realize_top]
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf] at hth ⊢
  rw [hth]
  simp only [Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    forall_fin1, forall_fin2, forall_fin3, exists_fin1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WF, IsLinOrd, Le, Pos, Tup, Ent,
    OfRel, Bit, and_assoc]

end WF

/-! ## The encoding -/

/-- The order in which the encoder lists the tuples of a database: by their code under
`Encodable.encode`. -/
def TupleLe (a b : Problem.Tuple) : Prop := Encodable.encode a ≤ Encodable.encode b

instance : DecidableRel TupleLe := fun _ _ => Nat.decLe _ _

instance : IsTrans Problem.Tuple TupleLe := ⟨fun _ _ _ => le_trans⟩

instance : Std.Antisymm TupleLe :=
  ⟨fun _ _ h₁ h₂ => Encodable.encode_injective (le_antisymm h₁ h₂)⟩

instance : Std.Total TupleLe := ⟨fun _ _ => le_total _ _⟩

/-- The tuples of the database of an instance, listed in the order `TupleLe`. -/
def tuples (i : Problem.Instance) : List Problem.Tuple := i.db.sort TupleLe

/-- The number of bit positions: the size of the instance, plus one. -/
def nPos (i : Problem.Instance) : ℕ := Problem.size i + 1

/-- The entry objects of an instance: pairs of a tuple index and an index in that tuple. -/
abbrev Entries (i : Problem.Instance) : Type :=
  (j : Fin (tuples i).length) × Fin ((tuples i).get j).2.length

/-- The universe of the encoding: bit positions, tuple objects, entry objects. -/
abbrev Univ (i : Problem.Instance) : Type :=
  Fin (nPos i) ⊕ Fin (tuples i).length ⊕ Entries i

/-- The number of entry objects. -/
def nEnt (i : Problem.Instance) : ℕ := ∑ j : Fin (tuples i).length, ((tuples i).get j).2.length

/-- The number of elements of the universe. -/
def nUniv (i : Problem.Instance) : ℕ := nPos i + ((tuples i).length + nEnt i)

/-- The numbering of the universe that defines its linear order: bit positions first, then
tuple objects, then entry objects, these grouped by tuple and ordered by index. -/
def code (i : Problem.Instance) : Univ i ≃ Fin (nUniv i) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv)).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

/-- The numbering of the `n`-tuples of elements, in base `nUniv i`. -/
def tupleCode (i : Problem.Instance) {n : ℕ} : (Fin n → Univ i) ≃ Fin (nUniv i ^ n) :=
  ((Equiv.refl (Fin n)).arrowCongr (code i)).trans finFunctionFinEquiv

/-- The threshold, rounded up to an integer and then to a natural number (negative values
become `0`): the encoder marks the `arity q`-tuples whose number is below it, so that the
number of marked tuples of `thSet` is its minimum with the number of `arity q`-tuples. -/
def thCount (th : ℚ) : ℕ := ⌈th⌉.toNat

/-- The encoder: the relations of the structure encoding an instance. -/
def encRel (q : Problem.Param) (i : Problem.Instance) :
    ∀ {n : ℕ}, (L q).Relations n → (Fin n → Univ i) → Bool
  | _, Rel.le => fun x => decide (code i (x 0) ≤ code i (x 1))
  | _, Rel.pos => fun x => (x 0).isLeft
  | _, Rel.tup => fun x =>
    match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, Rel.ent => fun x =>
    match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, Rel.entOf => fun x =>
    match x 0, x 1 with
    | .inr (.inr e), .inr (.inl t) => decide (e.1 = t)
    | _, _ => false
  | _, Rel.bit => fun x =>
    match x 0, x 1 with
    | .inr (.inl t), .inl p => ((tuples i).get t).1.testBit p
    | .inr (.inr e), .inl p => (((tuples i).get e.1).2.get e.2).testBit p
    | _, _ => false
  | _, Rel.kSet => fun x => decide ((tupleCode i x : ℕ) < i.k)
  | _, Rel.thSet _ => fun x => decide ((tupleCode i x : ℕ) < thCount i.th)
  | _, Rel.thPos _ => fun x =>
    match x 0 with
    | .inl p => i.th.num.toNat.testBit p
    | _ => false
  | _, Rel.thNeg _ => fun x =>
    match x 0 with
    | .inl p => (-i.th.num).toNat.testBit p
    | _ => false
  | _, Rel.thDen _ => fun x =>
    match x 0 with
    | .inl p => i.th.den.testBit p
    | _ => false

/-! ### Size bounds -/

section Size

private theorem sum_tuples (i : Problem.Instance) (f : Problem.Tuple → ℕ) :
    ((tuples i).map f).sum = ∑ t ∈ i.db, f t := by
  rw [← Finset.sum_map_toList]
  exact ((Finset.sort_perm_toList i.db TupleLe).map f).sum_eq

private theorem sum_fin_tuples (i : Problem.Instance) (f : Problem.Tuple → ℕ) :
    ∑ j : Fin (tuples i).length, f ((tuples i).get j) = ((tuples i).map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map _ f

private theorem length_le_sum_bitLen (l : List ℕ) : l.length ≤ (l.map Problem.bitLen).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ Problem.bitLen a := le_max_left _ _
    omega

private theorem univ_le_size (i : Problem.Instance) :
    (tuples i).length + nEnt i ≤ Problem.size i := by
  have h1 : (tuples i).length + nEnt i = ∑ t ∈ i.db, (1 + t.2.length) := by
    rw [nEnt, sum_fin_tuples i (fun t => t.2.length), sum_tuples, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, mul_one, tuples, Finset.length_sort]
  have h2 : ∑ t ∈ i.db, (1 + t.2.length) ≤ ∑ t ∈ i.db, Problem.tupleSize t :=
    Finset.sum_le_sum fun t _ => by
      have := length_le_sum_bitLen t.2
      simp only [Problem.tupleSize]
      omega
  rw [h1]
  refine h2.trans ?_
  simp only [Problem.size]
  omega

theorem card_univ (i : Problem.Instance) : Fintype.card (Univ i) = nUniv i := by
  rw [Fintype.card_congr (code i), Fintype.card_fin]

end Size

/-- The encoding of the instances of `CQEval[Σ, V, Q]`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => encRel q i R
  card_le := Encoding.linear_bound (c := 2) fun i => by
    rw [Nat.card_eq_fintype_card, card_univ, nUniv, nPos]
    have := univ_le_size i
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    rw [Nat.card_eq_fintype_card, card_univ, nUniv, nPos]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### The encoded structures, read back -/

section Encoded

variable (q : Problem.Param) (i : Problem.Instance)

/-- The bit position of index `p`. -/
def posPt (p : Fin (nPos i)) : (encoding q).Univ i := Sum.inl p

/-- The tuple object of the `j`-th tuple. -/
def tupPt (j : Fin (tuples i).length) : (encoding q).Univ i := Sum.inr (Sum.inl j)

/-- The entry object of an entry. -/
def entPt (e : Entries i) : (encoding q).Univ i := Sum.inr (Sum.inr e)

/-- The instance read back from its encoding: `k` and, for the counting volume assignments,
the threshold are capped at the number of `arity q`-tuples of the universe. -/
def cap : Problem.Instance where
  db := i.db
  k := min (nUniv i ^ arity q) i.k
  th := if IsWeighted q = true then i.th else ((min (nUniv i ^ arity q) (thCount i.th) : ℕ) : ℚ)

variable {q i}

private theorem pt_cases (x : (encoding q).Univ i) :
    (∃ p, x = posPt q i p) ∨ (∃ j, x = tupPt q i j) ∨ ∃ e, x = entPt q i e := by
  rcases x with p | j | e
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr ⟨e, rfl⟩)

private theorem code_posPt (p : Fin (nPos i)) : (code i (posPt q i p) : ℕ) = p := rfl

private theorem code_tupPt (j : Fin (tuples i).length) :
    (code i (tupPt q i j) : ℕ) = nPos i + j := rfl

private theorem code_entPt (e : Entries i) :
    (code i (entPt q i e) : ℕ) = nPos i + ((tuples i).length + finSigmaFinEquiv e) := rfl

@[simp] private theorem tupPt_ne_posPt (j : Fin (tuples i).length) (p : Fin (nPos i)) :
    tupPt q i j ≠ posPt q i p := Sum.inr_ne_inl

@[simp] private theorem entPt_ne_posPt (e : Entries i) (p : Fin (nPos i)) :
    entPt q i e ≠ posPt q i p := Sum.inr_ne_inl

@[simp] private theorem posPt_ne_tupPt (p : Fin (nPos i)) (j : Fin (tuples i).length) :
    posPt q i p ≠ tupPt q i j := Sum.inl_ne_inr

@[simp] private theorem entPt_ne_tupPt (e : Entries i) (j : Fin (tuples i).length) :
    entPt q i e ≠ tupPt q i j := fun h => Sum.inr_ne_inl (Sum.inr.inj h)

@[simp] private theorem posPt_ne_entPt (p : Fin (nPos i)) (e : Entries i) :
    posPt q i p ≠ entPt q i e := Sum.inl_ne_inr

@[simp] private theorem tupPt_ne_entPt (j : Fin (tuples i).length) (e : Entries i) :
    tupPt q i j ≠ entPt q i e := fun h => Sum.inl_ne_inr (Sum.inr.inj h)

@[simp] private theorem posPt_inj {p p' : Fin (nPos i)} : posPt q i p = posPt q i p' ↔ p = p' :=
  ⟨fun h => Sum.inl.inj h, fun h => h ▸ rfl⟩

@[simp] private theorem tupPt_inj {j j' : Fin (tuples i).length} :
    tupPt q i j = tupPt q i j' ↔ j = j' :=
  ⟨fun h => Sum.inl.inj (Sum.inr.inj h), fun h => h ▸ rfl⟩

@[simp] private theorem entPt_inj {e e' : Entries i} : entPt q i e = entPt q i e' ↔ e = e' :=
  ⟨fun h => Sum.inr.inj (Sum.inr.inj h), fun h => h ▸ rfl⟩

private theorem le_iff (x y : (encoding q).Univ i) : Le q x y ↔ code i x ≤ code i y := by
  change decide (code i x ≤ code i y) = true ↔ _
  exact decide_eq_true_iff

private theorem pos_iff (x : (encoding q).Univ i) : Pos q x ↔ ∃ p, x = posPt q i p := by
  rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
  · exact iff_of_true rfl ⟨p, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by simp)
  · exact iff_of_false (fun h => Bool.noConfusion h) (by simp)

private theorem tup_iff (x : (encoding q).Univ i) : Tup q x ↔ ∃ j, x = tupPt q i j := by
  rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by simp)
  · exact iff_of_true rfl ⟨j, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by simp)

private theorem ent_iff (x : (encoding q).Univ i) : Ent q x ↔ ∃ e, x = entPt q i e := by
  rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by simp)
  · exact iff_of_false (fun h => Bool.noConfusion h) (by simp)
  · exact iff_of_true rfl ⟨e, rfl⟩

private theorem entryOf_iff (j : Fin (tuples i).length) (x : (encoding q).Univ i) :
    EntryOf q (tupPt q i j) x ↔ ∃ j', x = entPt q i ⟨j, j'⟩ := by
  rcases pt_cases x with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨⟨j', j''⟩, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h.1) (by simp)
  · exact iff_of_false (fun h => Bool.noConfusion h.1) (by simp)
  · change (true = true ∧ decide (j' = j) = true) ↔ _
    constructor
    · rintro ⟨-, h⟩
      obtain rfl := of_decide_eq_true h
      exact ⟨j'', rfl⟩
    · rintro ⟨k, h⟩
      have h' := entPt_inj.mp h
      obtain rfl := congrArg Sigma.fst h'
      exact ⟨rfl, decide_eq_true rfl⟩

private theorem bit_tupPt (j : Fin (tuples i).length) (p : Fin (nPos i)) :
    Bit q (tupPt q i j) (posPt q i p) ↔ ((tuples i).get j).1.testBit p := Iff.rfl

private theorem bit_entPt (e : Entries i) (p : Fin (nPos i)) :
    Bit q (entPt q i e) (posPt q i p) ↔ (((tuples i).get e.1).2.get e.2).testBit p := Iff.rfl

/-- The bit positions, enumerated in increasing order. -/
private theorem posEnum : BinEnum (Le q) (Pos q) (posPt q i) where
  injective _ _ h := posPt_inj.mp h
  posn_iff x := pos_iff x
  le_iff p p' := by rw [le_iff, Fin.le_def, code_posPt, code_posPt, Fin.le_def]

/-- The entries of the `j`-th tuple, enumerated in increasing order. -/
private theorem entEnum (j : Fin (tuples i).length) :
    BinEnum (Le q) (EntryOf q (tupPt q i j)) (fun j' => entPt q i ⟨j, j'⟩) where
  injective a b h := by simpa using entPt_inj.mp h
  posn_iff x := entryOf_iff j x
  le_iff a b := by
    rw [le_iff, Fin.le_def, code_entPt, code_entPt, finSigmaFinEquiv_apply,
      finSigmaFinEquiv_apply, Fin.le_def]
    simp only
    omega

private theorem bitLen_lt (n : ℕ) : n < 2 ^ Problem.bitLen n :=
  lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

private theorem lt_of_bitLen_le {n : ℕ} (h : Problem.bitLen n ≤ Problem.size i) :
    n < 2 ^ nPos i :=
  lt_of_lt_of_le (bitLen_lt n) (Nat.pow_le_pow_right (by norm_num) (by rw [nPos]; omega))

private theorem get_mem_db (j : Fin (tuples i).length) : (tuples i).get j ∈ i.db :=
  (Finset.mem_sort TupleLe).mp (List.get_mem _ _)

private theorem tupleSize_le {t : Problem.Tuple} (ht : t ∈ i.db) :
    Problem.tupleSize t ≤ Problem.size i := by
  have := Finset.single_le_sum (f := Problem.tupleSize) (fun _ _ => Nat.zero_le _) ht
  simp only [Problem.size]
  omega

private theorem name_lt (j : Fin (tuples i).length) : ((tuples i).get j).1 < 2 ^ nPos i := by
  refine lt_of_bitLen_le ((?_ : _ ≤ Problem.tupleSize _).trans (tupleSize_le (get_mem_db j)))
  simp only [Problem.tupleSize]
  omega

private theorem value_lt (e : Entries i) :
    ((tuples i).get e.1).2.get e.2 < 2 ^ nPos i := by
  refine lt_of_bitLen_le ((?_ : _ ≤ Problem.tupleSize _).trans (tupleSize_le (get_mem_db e.1)))
  have := List.single_le_sum (l := ((tuples i).get e.1).2.map Problem.bitLen)
    (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := Problem.bitLen) (List.get_mem _ e.2))
  simp only [Problem.tupleSize]
  omega

private theorem num_tupPt (j : Fin (tuples i).length) :
    num q (tupPt q i j) = ((tuples i).get j).1 :=
  posEnum.binNum_eq_of_testBit _ (name_lt j) _ fun p => bit_tupPt j p

private theorem num_entPt (e : Entries i) :
    num q (entPt q i e) = ((tuples i).get e.1).2.get e.2 :=
  posEnum.binNum_eq_of_testBit _ (value_lt e) _ fun p => bit_entPt e p

private theorem erank_entPt (j : Fin (tuples i).length) (j' : Fin ((tuples i).get j).2.length) :
    erank q (tupPt q i j) (entPt q i ⟨j, j'⟩) = j' :=
  (entEnum j).bitRank_eq j'

private theorem ecount_tupPt (j : Fin (tuples i).length) :
    ecount q (tupPt q i j) = ((tuples i).get j).2.length := by
  have hset : {x | EntryOf q (tupPt q i j) x} = Set.range (fun j' => entPt q i ⟨j, j'⟩) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, entryOf_iff j x, eq_comm]
  rw [ecount, hset, Set.ncard_range_of_injective (entEnum j).injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem tupleReads_tupPt (j : Fin (tuples i).length) (τ : Problem.Tuple) :
    TupleReads q (tupPt q i j) τ ↔ τ = (tuples i).get j := by
  unfold TupleReads
  rw [num_tupPt, ecount_tupPt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext h1 (List.ext_getElem? fun n => ?_)
    by_cases hn : n < ((tuples i).get j).2.length
    · have := h3 _ ((entryOf_iff j _).mpr ⟨⟨n, hn⟩, rfl⟩)
      rw [erank_entPt, num_entPt] at this
      rw [this]
      simp
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    obtain ⟨j', rfl⟩ := (entryOf_iff j x).mp hx
    rw [erank_entPt, num_entPt]
    simp

private theorem ncard_fin_lt (M k : ℕ) : Set.ncard {y : Fin M | (y : ℕ) < k} = min M k := by
  rw [← Fin.card_filter_val_lt, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

private theorem ncard_tupleCode_lt (k : ℕ) (R : (L q).Relations (arity q))
    (hR : ∀ x : Fin (arity q) → (encoding q).Univ i,
      RelMap R x ↔ (tupleCode i x : ℕ) < k) :
    Set.ncard {x : Fin (arity q) → (encoding q).Univ i | RelMap R x} =
      min (nUniv i ^ arity q) k := by
  rw [← ncard_fin_lt]
  refine (ncard_setOf_equiv (tupleCode i).symm fun y => ?_).symm
  have h := hR ((tupleCode i).symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem kValue_enc : kValue q ((encoding q).Univ i) = min (nUniv i ^ arity q) i.k :=
  ncard_tupleCode_lt _ _ fun _ => decide_eq_true_iff

private theorem binOf_enc (R : (L q).Relations 1) (n : ℕ) (hn : n < 2 ^ nPos i)
    (hR : ∀ p, RelMap R ![posPt q i p] ↔ n.testBit p) : binOf q ((encoding q).Univ i) R = n :=
  posEnum.binNum_eq_of_testBit _ hn _ hR

private theorem thValue_enc : thValue q ((encoding q).Univ i) = (cap q i).th := by
  unfold thValue cap
  split
  · next h =>
    have hsize : 1 + Problem.bitLen i.th.num.natAbs ≤ Problem.size i := by
      simp only [Problem.size]
      omega
    have hden : Problem.bitLen i.th.den ≤ Problem.size i := by
      simp only [Problem.size]
      omega
    have hnum : i.th.num.natAbs < 2 ^ nPos i := lt_of_bitLen_le (by omega)
    rw [binOf_enc (Rel.thPos h) i.th.num.toNat (lt_of_le_of_lt (by omega) hnum) fun _ => Iff.rfl,
      binOf_enc (Rel.thNeg h) (-i.th.num).toNat (lt_of_le_of_lt (by omega) hnum) fun _ => Iff.rfl,
      binOf_enc (Rel.thDen h) i.th.den (lt_of_bitLen_le hden) fun _ => Iff.rfl]
    rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
    exact Rat.num_div_den i.th
  · next h =>
    rw [ncard_tupleCode_lt _ _ fun _ => decide_eq_true_iff]

private theorem represents_enc : Represents q ((encoding q).Univ i) (cap q i) := by
  refine ⟨fun τ => ?_, kValue_enc.symm, thValue_enc.symm⟩
  change τ ∈ i.db ↔ _
  constructor
  · intro hτ
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort TupleLe).mpr hτ)
    exact ⟨tupPt q i j, (tup_iff _).mpr ⟨j, rfl⟩, (tupleReads_tupPt j τ).mpr hj.symm⟩
  · rintro ⟨t, ht, hr⟩
    obtain ⟨j, rfl⟩ := (tup_iff t).mp ht
    rw [(tupleReads_tupPt j τ).mp hr]
    exact get_mem_db j

end Encoded

/-! ### Capping `k` and the threshold does not change the answer -/

section Cap

/-- The data values of a database. -/
def values (D : Problem.Database) : Finset ℕ := D.biUnion fun t => t.2.toFinset

private theorem answer_spec {Q : Problem.CQ} (hQ : ∀ x ∈ Q.head, ∃ b ∈ Q.body, x ∈ b.2)
    {D : Problem.Database} {a : List ℕ} (ha : a ∈ Q.answers D) :
    a.length = Q.head.length ∧ ∀ v ∈ a, v ∈ values D := by
  obtain ⟨h, hh, rfl⟩ := ha
  refine ⟨List.length_map _, fun v hv => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  obtain ⟨b, hb, hxb⟩ := hQ x hx
  exact Finset.mem_biUnion.mpr ⟨(b.1, b.2.map h), hh b hb,
    List.mem_toFinset.mpr (List.mem_map_of_mem hxb)⟩

private theorem card_le_of_answers {Q : Problem.CQ} (hQ : ∀ x ∈ Q.head, ∃ b ∈ Q.body, x ∈ b.2)
    {D : Problem.Database} {S : Finset (List ℕ)} (hS : (S : Set (List ℕ)) ⊆ Q.answers D) :
    S.card ≤ (values D).card ^ Q.head.length := by
  classical
  let g : (Fin Q.head.length → values D) → List ℕ := fun f => List.ofFn fun j => (f j : ℕ)
  have hsub : S ⊆ Finset.univ.image g := by
    intro a ha
    obtain ⟨hlen, hv⟩ := answer_spec hQ (hS ha)
    refine Finset.mem_image.mpr ⟨fun j => ⟨a[j.1]'(by omega), hv _ (List.getElem_mem _)⟩,
      Finset.mem_univ _, ?_⟩
    exact List.ext_getElem (by simp [g, hlen]) fun n _ _ => by simp [g]
  calc S.card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin Q.head.length → values D)).card := Finset.card_image_le
    _ = (values D).card ^ Q.head.length := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private theorem diversity_le {q : Problem.Param} (hw : IsWeighted q = false)
    {D : Problem.Database} {S : Finset (List ℕ)} (hS : (S : Set (List ℕ)) ⊆ q.query.answers D) :
    ∃ n : ℕ, Problem.diversity q.volume q.query D S = n ∧
      n ≤ (values D).card * (q.query.head.length + 1) + D.card := by
  have hQ := q.query_isOver.2
  unfold Problem.diversity
  cases hv : q.volume with
  | elemW w => simp [IsWeighted, hv] at hw
  | posW w => simp [IsWeighted, hv] at hw
  | elem =>
    refine ⟨_, rfl, ?_⟩
    have hsub : S.biUnion Problem.ballElem ⊆ values D := by
      intro v hv'
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv'
      exact (answer_spec hQ (hS ha)).2 v (List.mem_toFinset.mp hva)
    have := Finset.card_le_card hsub
    have : (values D).card ≤ (values D).card * (q.query.head.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  | pos =>
    refine ⟨_, rfl, ?_⟩
    have hsub : S.biUnion Problem.ballPos ⊆
        values D ×ˢ Finset.range (q.query.head.length + 1) := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hlen, hva⟩ := answer_spec hQ (hS ha)
      simp only [Problem.ballPos, List.mem_toFinset, List.mem_map, List.mem_finRange,
        true_and] at hxa
      obtain ⟨j, rfl⟩ := hxa
      refine Finset.mem_product.mpr ⟨hva _ (List.get_mem _ _), Finset.mem_range.mpr ?_⟩
      have := j.2
      simp only
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range] at this
    omega
  | provenance =>
    refine ⟨_, rfl, ?_⟩
    have hsub : (⋃ a ∈ (S : Set (List ℕ)), Problem.ballProv q.query D a) ⊆ (D : Set _) := by
      intro t ht
      simp only [Set.mem_iUnion] at ht
      obtain ⟨a, -, h, hh, -, b, hb, rfl⟩ := ht
      exact hh b hb
    have := Set.ncard_le_ncard hsub D.finite_toSet
    rw [Set.ncard_coe_finset] at this
    omega

private theorem mul_lt_pow {a N m : ℕ} (ha : a < N) (hN : 2 ≤ N) : a * (m + 1) < N ^ (m + 1) := by
  have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ m ≤ N ^ m := Nat.pow_le_pow_left hN m
  calc a * (m + 1) < N * (m + 1) := Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos _)
    _ ≤ N * N ^ m := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = N ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem values_card_le (i : Problem.Instance) : (values i.db).card ≤ nEnt i := by
  rw [nEnt, sum_fin_tuples i (fun t => t.2.length), sum_tuples]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => List.toFinset_card_le _)

private theorem two_le_nPos (i : Problem.Instance) : 2 ≤ nPos i := by
  have : 1 ≤ Problem.bitLen i.k := le_max_left _ _
  simp only [nPos, Problem.size]
  omega

private theorem db_card (i : Problem.Instance) : i.db.card = (tuples i).length := by
  rw [tuples, Finset.length_sort]

private theorem isYes_cap (q : Problem.Param) (i : Problem.Instance) :
    Problem.IsYes q (cap q i) ↔ Problem.IsYes q i := by
  have hQ := q.query_isOver.2
  have hF := values_card_le i
  have hP := two_le_nPos i
  have hT := db_card i
  have hN : 2 ≤ nUniv i := by rw [nUniv]; omega
  have hcount : ∀ S : Finset (List ℕ), (S : Set (List ℕ)) ⊆ q.query.answers i.db →
      S.card < nUniv i ^ arity q := fun S hS =>
    calc S.card ≤ (values i.db).card ^ q.query.head.length := card_le_of_answers hQ hS
      _ ≤ nUniv i ^ q.query.head.length := Nat.pow_le_pow_left (by rw [nUniv]; omega) _
      _ < nUniv i ^ arity q := Nat.pow_lt_pow_right (by omega) (by rw [arity]; omega)
  have hdiv : ∀ S : Finset (List ℕ), (S : Set (List ℕ)) ⊆ q.query.answers i.db →
      IsWeighted q = false → ∃ n : ℕ, Problem.diversity q.volume q.query i.db S = n ∧
        n < nUniv i ^ arity q := fun S hS hw => by
    obtain ⟨n, hn, hle⟩ := diversity_le hw hS
    refine ⟨n, hn, lt_of_le_of_lt (hle.trans ?_)
      (mul_lt_pow (a := (values i.db).card + i.db.card) (by rw [nUniv]; omega) hN)⟩
    rw [Nat.add_mul]
    have : i.db.card ≤ i.db.card * (q.query.head.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  unfold Problem.IsYes
  change (i.db.IsOver q.schema ∧ 1 ≤ min (nUniv i ^ arity q) i.k ∧ ∃ S : Finset (List ℕ),
      (S : Set (List ℕ)) ⊆ q.query.answers i.db ∧ S.card = min (nUniv i ^ arity q) i.k ∧
        ((cap q i).th : ℝ) ≤ Problem.diversity q.volume q.query i.db S) ↔ _
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hk, S, hS, hcard, hth⟩
    have hlt := hcount S hS
    have hmin : min (nUniv i ^ arity q) i.k = i.k := by omega
    rw [hmin] at hk hcard
    refine ⟨hk, S, hS, hcard, ?_⟩
    unfold cap at hth
    split at hth
    · exact hth
    · next hw =>
      obtain ⟨n, hn, hnlt⟩ := hdiv S hS (Bool.eq_false_iff.mpr hw)
      rw [hn] at hth ⊢
      dsimp only at hth
      have h1 : min (nUniv i ^ arity q) (thCount i.th) ≤ n := by exact_mod_cast hth
      have h2 : thCount i.th ≤ n := by omega
      have h3 : i.th ≤ (n : ℚ) := by
        have h4 : ⌈i.th⌉ ≤ (n : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast h2)
        exact Int.ceil_le.mp h4
      exact_mod_cast h3
  · rintro ⟨hk, S, hS, hcard, hth⟩
    have hlt := hcount S hS
    have hmin : min (nUniv i ^ arity q) i.k = i.k := by omega
    rw [hmin]
    refine ⟨hk, S, hS, hcard, ?_⟩
    unfold cap
    split
    · exact hth
    · next hw =>
      obtain ⟨n, hn, -⟩ := hdiv S hS (Bool.eq_false_iff.mpr hw)
      rw [hn] at hth ⊢
      dsimp only
      have h3 : i.th ≤ (n : ℚ) := by exact_mod_cast hth
      have h4 : thCount i.th ≤ n := Int.toNat_le.mpr (Int.ceil_le.mpr (by exact_mod_cast h3))
      have h5 : min (nUniv i ^ arity q) (thCount i.th) ≤ n := le_trans (min_le_right _ _) h4
      exact_mod_cast h5

end Cap

/-! ### Faithfulness of the problem -/

private theorem represents_unique {q : Problem.Param} {A : Type} [(L q).Structure A]
    {x y : Problem.Instance} (hx : Represents q A x) (hy : Represents q A y) : x = y := by
  obtain ⟨D, k, th⟩ := x
  obtain ⟨D', k', th'⟩ := y
  obtain ⟨hD, hk, hth⟩ := hx
  obtain ⟨hD', hk', hth'⟩ := hy
  have h1 : D = D' := Finset.ext fun τ => (hD τ).trans (hD' τ).symm
  have h2 : k = k' := hk.trans hk'.symm
  have h3 : th = th' := hth.trans hth'.symm
  subst h1 h2 h3
  rfl

private theorem problem_enc (q : Problem.Param) (i : Problem.Instance) :
    problem q ((encoding q).Univ i) ↔ Problem.IsYes q i := by
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [represents_unique hx represents_enc] at hy
    exact (isYes_cap q i).mp hy
  · intro h
    exact ⟨cap q i, represents_enc, (isYes_cap q i).mpr h⟩

private theorem wf_enc (q : Problem.Param) (i : Problem.Instance) :
    WF q ((encoding q).Univ i) := by
  have hcode : ∀ x y : (encoding q).Univ i, code i x = code i y → x = y :=
    fun x y h => (code i).injective h
  refine ⟨⟨fun x => (le_iff x x).mpr le_rfl, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_,
    fun x y => ?_⟩, fun x => ?_, fun x y h => ?_, fun x hx => ?_, fun x y z hy hz => ?_,
    fun x y h => ?_, ?_⟩
  · exact (le_iff x z).mpr (le_trans ((le_iff x y).mp hxy) ((le_iff y z).mp hyz))
  · exact hcode x y (le_antisymm ((le_iff x y).mp hxy) ((le_iff y x).mp hyx))
  · rcases le_total (code i x) (code i y) with h | h
    · exact Or.inl ((le_iff x y).mpr h)
    · exact Or.inr ((le_iff y x).mpr h)
  · rw [pos_iff, tup_iff, ent_iff]
    rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩ <;> simp
  · rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
    · exact absurd h (fun h => Bool.noConfusion h)
    · exact absurd h (fun h => Bool.noConfusion h)
    · rcases pt_cases y with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e', rfl⟩
      · exact absurd h (fun h => Bool.noConfusion h)
      · exact ⟨(ent_iff _).mpr ⟨e, rfl⟩, (tup_iff _).mpr ⟨j, rfl⟩⟩
      · exact absurd h (fun h => Bool.noConfusion h)
  · obtain ⟨e, rfl⟩ := (ent_iff x).mp hx
    exact ⟨tupPt q i e.1, decide_eq_true rfl⟩
  · rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
    · exact absurd hy (fun h => Bool.noConfusion h)
    · exact absurd hy (fun h => Bool.noConfusion h)
    · rcases pt_cases y with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e', rfl⟩
      · exact absurd hy (fun h => Bool.noConfusion h)
      · rcases pt_cases z with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨e'', rfl⟩
        · exact absurd hz (fun h => Bool.noConfusion h)
        · have h1 : e.1 = j := of_decide_eq_true hy
          have h2 : e.1 = j' := of_decide_eq_true hz
          rw [← h1, ← h2]
        · exact absurd hz (fun h => Bool.noConfusion h)
      · exact absurd hy (fun h => Bool.noConfusion h)
  · rw [pos_iff, tup_iff, ent_iff]
    rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
    · exact absurd h (fun h => Bool.noConfusion h)
    · rcases pt_cases y with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨e', rfl⟩
      · exact ⟨Or.inl ⟨j, rfl⟩, p, rfl⟩
      · exact absurd h (fun h => Bool.noConfusion h)
      · exact absurd h (fun h => Bool.noConfusion h)
    · rcases pt_cases y with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨e', rfl⟩
      · exact ⟨Or.inr ⟨e, rfl⟩, p, rfl⟩
      · exact absurd h (fun h => Bool.noConfusion h)
      · exact absurd h (fun h => Bool.noConfusion h)
  · unfold ThWF
    split
    · next hw =>
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [pos_iff]
        rcases pt_cases x with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨e, rfl⟩
        · exact ⟨p, rfl⟩
        · exact absurd hx (by rintro (h | h | h) <;> exact Bool.noConfusion h)
        · exact absurd hx (by rintro (h | h | h) <;> exact Bool.noConfusion h)
      · obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero i.th.den_nz
        have hden : Problem.bitLen i.th.den ≤ Problem.size i := by
          simp only [Problem.size]
          omega
        have hlt : p < nPos i := by
          by_contra hge
          have : i.th.den < 2 ^ p :=
            lt_of_lt_of_le (lt_of_bitLen_le hden) (Nat.pow_le_pow_right (by norm_num) (by omega))
          rw [Nat.testBit_eq_false_of_lt this] at hp
          exact Bool.noConfusion hp
        exact ⟨posPt q i ⟨p, hlt⟩, hp⟩
    · trivial

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun i =>
  ⟨fun h => ⟨(realize_wfSentence q _).mpr (wf_enc q i), (problem_enc q i).mpr h⟩,
    fun h => (problem_enc q i).mp h.2⟩

/-! ## The decoding -/

section Decoder

variable {q : Problem.Param} (S : FinPresentation (L q))

/-- `le x y`, computed. -/
def leB (x y : Fin S.card) : Bool := S.relBool Rel.le ![x, y]

/-- `x` is a bit position, computed. -/
def posB (x : Fin S.card) : Bool := S.relBool Rel.pos ![x]

/-- `x` is a tuple object, computed. -/
def tupB (x : Fin S.card) : Bool := S.relBool Rel.tup ![x]

/-- `e` is an entry object of `t`, computed. -/
def entryOfB (t e : Fin S.card) : Bool := S.relBool Rel.ent ![e] && S.relBool Rel.entOf ![e, t]

/-- Is the presented order linear? -/
def isLinB : Bool :=
  decide (∀ a b c : Fin S.card, leB S a a = true ∧ (leB S a b = true → leB S b c = true →
    leB S a c = true) ∧ (leB S a b = true → leB S b a = true → a = b) ∧
      (leB S a b = true ∨ leB S b a = true))

/-- The number of elements of `P` strictly below `p`, computed. -/
def rankB (P : Fin S.card → Bool) (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun x => P x = true ∧ leB S x p = true ∧ x ≠ p).card

/-- The number written in binary by the set of bit positions `b`, computed. -/
def numOfB (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => posB S p = true ∧ b p = true), 2 ^ rankB S (posB S) p

/-- The number carried by `x`, computed. -/
def numB (x : Fin S.card) : ℕ := numOfB S fun p => S.relBool Rel.bit ![x, p]

/-- The number of entries of `t`, computed. -/
def ecountB (t : Fin S.card) : ℕ := (Finset.univ.filter fun e => entryOfB S t e = true).card

/-- The number carried by the entry of index `j` of `t` (`0` if there is none). -/
def valB (t : Fin S.card) (j : ℕ) : ℕ :=
  match (List.finRange S.card).find? (fun e => entryOfB S t e && rankB S (entryOfB S t) e == j) with
  | some e => numB S e
  | none => 0

/-- The tuple read by the tuple object `t`, computed. -/
def readTuple (t : Fin S.card) : Problem.Tuple :=
  (numB S t, List.ofFn fun j : Fin (ecountB S t) => valB S t j)

/-- The instance read from a presented structure, computed. -/
def readInstance : Problem.Instance where
  db := (Finset.univ.filter fun t => tupB S t = true).image (readTuple S)
  k := (Finset.univ.filter fun x : Fin (arity q) → Fin S.card => S.relBool Rel.kSet x = true).card
  th :=
    if h : IsWeighted q = true then
      (((numOfB S fun p => S.relBool (Rel.thPos h) ![p] : ℕ) : ℤ) -
        ((numOfB S fun p => S.relBool (Rel.thNeg h) ![p] : ℕ) : ℤ) : ℚ) /
        ((numOfB S fun p => S.relBool (Rel.thDen h) ![p] : ℕ) : ℚ)
    else
      ((Finset.univ.filter fun x : Fin (arity q) → Fin S.card =>
        S.relBool (Rel.thSet (Bool.eq_false_iff.mpr h)) x = true).card : ℚ)

/-- The decoder: the instance read from a presented structure whose order is linear, and
`none` on the others. -/
def decode : Option Problem.Instance := if isLinB S then some (readInstance S) else none

/-! ### Correctness of the decoder -/

private theorem isLinB_iff : isLinB S = true ↔ IsLinOrd (Le q (A := Fin S.card)) := by
  rw [isLinB, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun a => (h a a a).1, fun a b c => (h a b c).2.1, fun a b => (h a b b).2.2.1,
      fun a b => (h a b b).2.2.2⟩
  · rintro ⟨hr, ht, ha, hto⟩ a b c
    exact ⟨hr a, ht a b c, ha a b, hto a b⟩

private theorem rankB_eq (P : Fin S.card → Bool) (p : Fin S.card) :
    rankB S P p = bitRank (Le q) (fun x => P x = true) p := by
  rw [bitRank, rankB, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rfl

private theorem numOfB_eq (b : Fin S.card → Bool) :
    numOfB S b = binNum (Le q) (Pos q) (fun p => b p = true) := by
  rw [binNum, numOfB,
    show {p | Pos q p ∧ b p = true} =
      ↑(Finset.univ.filter fun p => posB S p = true ∧ b p = true) by
      ext x
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rfl,
    finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [rankB_eq]; rfl

private theorem numB_eq (x : Fin S.card) : numB S x = num q x := numOfB_eq S _

private theorem entryOfB_iff (t e : Fin S.card) : entryOfB S t e = true ↔ EntryOf q t e := by
  rw [entryOfB, Bool.and_eq_true]
  rfl

private theorem erankB_eq (t e : Fin S.card) : rankB S (entryOfB S t) e = erank q t e := by
  rw [rankB_eq, erank]
  congr 1
  funext x
  exact propext (entryOfB_iff S t x)

private theorem ecountB_eq (t : Fin S.card) : ecountB S t = ecount q t := by
  rw [ecount, ecountB, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, entryOfB_iff]

private theorem ncard_eq_card {n : ℕ} (R : (L q).Relations n) :
    Set.ncard {x : Fin n → Fin S.card | RelMap R x} =
      (Finset.univ.filter fun x : Fin n → Fin S.card => S.relBool R x = true).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rfl

variable {S}

private theorem erank_lt_of_le (hlin : IsLinOrd (Le q (A := Fin S.card))) {t e e' : Fin S.card}
    (he : EntryOf q t e) (hle : Le q e e') (hne : e ≠ e') : erank q t e < erank q t e' := by
  refine Set.ncard_lt_ncard ⟨fun _ ⟨hz, hze, hzne⟩ => ⟨hz, hlin.2.1 _ _ _ hze hle, ?_⟩,
    fun h => ?_⟩ (Set.toFinite _)
  · rintro rfl
    exact hzne (hlin.2.2.1 _ _ hze hle)
  · obtain ⟨-, -, h⟩ := h ⟨he, hle, hne⟩
    exact h rfl

private theorem erank_injective (hlin : IsLinOrd (Le q (A := Fin S.card))) {t e e' : Fin S.card}
    (he : EntryOf q t e) (he' : EntryOf q t e') (h : erank q t e = erank q t e') : e = e' := by
  by_contra hne
  rcases hlin.2.2.2 e e' with hle | hle
  · exact absurd h (erank_lt_of_le hlin he hle hne).ne
  · exact absurd h (erank_lt_of_le hlin he' hle (Ne.symm hne)).ne'

private theorem erank_lt_ecount {t e : Fin S.card} (he : EntryOf q t e) :
    erank q t e < ecount q t :=
  Set.ncard_lt_ncard ⟨fun _ hz => hz.1, fun h => (h he).2.2 rfl⟩ (Set.toFinite _)

private theorem valB_eq (hlin : IsLinOrd (Le q (A := Fin S.card))) {t e : Fin S.card}
    (he : EntryOf q t e) : valB S t (erank q t e) = num q e := by
  unfold valB
  split
  · next e' h =>
    have h' := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq, entryOfB_iff, erankB_eq] at h'
    rw [erank_injective hlin h'.1 he h'.2, numB_eq]
  · next h =>
    have := List.find?_eq_none.mp h e (List.mem_finRange e)
    simp only [Bool.and_eq_true, beq_iff_eq, entryOfB_iff, erankB_eq, not_and] at this
    exact absurd trivial (this he)

private theorem tupleReads_readTuple (hlin : IsLinOrd (Le q (A := Fin S.card))) (t : Fin S.card) :
    TupleReads q t (readTuple S t) := by
  refine ⟨numB_eq S t, by simp [readTuple, ecountB_eq], fun e he => ?_⟩
  have hlt : erank q t e < ecountB S t := by rw [ecountB_eq]; exact erank_lt_ecount he
  simp only [readTuple, List.getElem?_ofFn]
  rw [dite_eq_left hlt, valB_eq hlin he]

private theorem readTuple_of_tupleReads (hlin : IsLinOrd (Le q (A := Fin S.card)))
    {t : Fin S.card} {τ : Problem.Tuple} (h : TupleReads q t τ) : τ = readTuple S t := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨-, h2', h3'⟩ := tupleReads_readTuple hlin t
  refine Prod.ext (h1.trans (numB_eq S t).symm) (List.ext_getElem? fun n => ?_)
  by_cases hn : n < ecount q t
  · have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.univ.filter (EntryOf q t))
      (t := Finset.range (ecount q t)) (fun e _ => erank q t e)
      (fun e he => Finset.mem_range.mpr (erank_lt_ecount (Finset.mem_filter.mp he).2))
      (fun e e' he he' h => erank_injective hlin (Finset.mem_filter.mp he).2
        (Finset.mem_filter.mp he').2 h)
      (by
        rw [Finset.card_range, ecount, ← Set.ncard_coe_finset]
        exact le_of_eq (congrArg Set.ncard (by ext; simp)))
      n (Finset.mem_range.mpr hn)
    obtain ⟨e, he, rfl⟩ := hsurj
    rw [h3 e (Finset.mem_filter.mp he).2, h3' e (Finset.mem_filter.mp he).2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem represents_read (hlin : IsLinOrd (Le q (A := Fin S.card))) :
    Represents q (Fin S.card) (readInstance S) := by
  refine ⟨fun τ => ?_, ?_, ?_⟩
  · simp only [readInstance, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, tupleReads_readTuple hlin t⟩
    · rintro ⟨t, ht, hr⟩
      exact ⟨t, ht, (readTuple_of_tupleReads hlin hr).symm⟩
  · rw [kValue, ncard_eq_card]
    rfl
  · unfold thValue readInstance
    split
    · next h =>
      rw [numOfB_eq, numOfB_eq, numOfB_eq]
      rfl
    · next h =>
      rw [ncard_eq_card]

theorem decode_sound (S : FinPresentation (L q)) (x : Problem.Instance) (hx : x ∈ decode S) :
    Problem.IsYes q x ↔ problem q (Fin S.card) := by
  unfold decode at hx
  split at hx
  · next hlin =>
    rw [Option.mem_def, Option.some.injEq] at hx
    subst hx
    have hrep := represents_read ((isLinB_iff S).mp hlin)
    constructor
    · exact fun h => ⟨_, hrep, h⟩
    · rintro ⟨y, hy, h⟩
      rwa [represents_unique hrep hy]
  · exact absurd hx (by simp)

theorem decode_total (S : FinPresentation (L q)) (_ : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have hlin := ((realize_wfSentence q (Fin S.card)).mp hW).1
  unfold decode
  simp only [(isLinB_iff S).mpr hlin, ↓reduceIte, Option.isSome_some]

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- Theorem 6.1, as claimed: for each of the five kinds of volume assignment, some schema,
volume assignment of that kind, and query give a problem that is NP-hard on well-formed
structures. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
