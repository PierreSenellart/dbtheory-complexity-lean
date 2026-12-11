import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Exponential.Classes

/-!
# ⪯^edit-dist-generalization-existence on finite structures

An annotated CQ `(q, E)` is encoded as a finite structure of the vocabulary
`Language.cqGen`. The query `q` is stored as one more data example, the
canonical example `(body, head)`, marked by `query`; the positive and negative
examples are marked by `posEx` and `negEx`.

* Positions `0, …, M - 1` are elements, ordered by `lt`. They index both the
  arguments of atoms and tuples, and the bits of names.
* Every number occurring in the instance (relation symbol, variable or value)
  is an element, whose binary representation is given by `bit`: `bit(x, p)`
  holds when the bit of rank `p` of the name of `x` is `1`.
* Every atom of the query body and every fact of an example is an element,
  attached to its example by `factOf`, to its relation symbol by `sym`, and to
  its arguments by `arg(f, p, x)` ("argument number `p` of `f` is `x`").
* `tup(e, p, x)`: entry number `p` of the tuple of the example `e` is `x`.

A structure is read back as an instance by `Spec.readWith`, in a way that does
not depend on the enumeration of its elements; `Spec.problem` holds when that
instance is a yes-instance.
-/

namespace FirstOrder.Language

/-- The relational language of encoded annotated CQs. -/
fo_language cqGen with cg where
  /-- `isPos p`: `p` is a position (an argument index and a bit index). -/
  isPos : 1
  /-- `query e`: `e` is the canonical example of the query. -/
  query : 1
  /-- `posEx e`: `e` is a positive example. -/
  posEx : 1
  /-- `negEx e`: `e` is a negative example. -/
  negEx : 1
  /-- `lt p p'`: position `p` comes before position `p'`. -/
  lt : 2
  /-- `bit x p`: the bit of rank `p` of the name of `x` is `1`. -/
  bit : 2
  /-- `sym f s`: the relation symbol of the atom (or fact) `f` is the name of `s`. -/
  sym : 2
  /-- `factOf f e`: `f` is an atom of the example `e`. -/
  factOf : 2
  /-- `arg f p x`: the argument of rank `p` of the atom `f` is the name of `x`. -/
  arg : 3
  /-- `tup e p x`: the entry of rank `p` of the tuple of `e` is the name of `x`. -/
  tup : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of encoded annotated CQs. -/
abbrev L : Language := Language.cqGen

/-! ### Auxiliary data of a concrete instance -/

/-- The maximum of a list of natural numbers (`0` for the empty list). -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lmax {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ≤ lmax l
  | _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_lmax h).trans (le_max_right _ _)

theorem lmax_le {b : ℕ} : ∀ {l : List ℕ}, (∀ a ∈ l, a ≤ b) → lmax l ≤ b
  | [], _ => Nat.zero_le _
  | _ :: _, h => max_le (h _ List.mem_cons_self)
      (lmax_le fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The empty data example. -/
def emptyEx : DataExample := ⟨[], []⟩

/-- The examples of an instance, the canonical example `(body, head)` of the
query first (index `0`), then the positive examples (indices `1, …, |E⁺|`),
then the negative ones. -/
def exList (i : Instance) : List DataExample :=
  ⟨i.query.body, i.query.head⟩ :: (i.pos ++ i.neg)

/-- The example of index `j` (the empty example out of range). -/
def exAt (i : Instance) (j : ℕ) : DataExample := ((exList i)[j]?).getD emptyEx

/-- All atoms and facts of the instance, each with the index of its example. -/
def factPairs (i : Instance) : List (ℕ × Atom) :=
  (exList i).zipIdx.flatMap fun p => p.1.facts.map fun a => (p.2, a)

/-- The atom or fact of index `t`, with the index of its example. -/
def factAt (i : Instance) (t : ℕ) : ℕ × Atom := (factPairs i).getD t (0, ⟨0, []⟩)

/-- All numbers occurring in the instance: relation symbols, variables, values. -/
def allNums (i : Instance) : List ℕ :=
  (exList i).flatMap fun e => e.tuple ++ e.facts.flatMap fun a => a.rel :: a.args

/-- The number of positions: the largest of the binary lengths of the numbers,
of the arities of the atoms and facts, and of the lengths of the tuples. -/
def numPos (i : Instance) : ℕ :=
  lmax ((allNums i).map bitLen ++ (factPairs i).map (fun p => p.2.args.length) ++
    (exList i).map fun e => e.tuple.length)

/-! ### The encoder -/

/-- The elements of an encoded instance, before restriction to the instance:
positions, names (numbers), examples (by index in `exList`) and atoms/facts (by
index in `factPairs`). -/
inductive Elem
  /-- The position `k`. -/
  | pos (k : ℕ)
  /-- The element whose name is the number `n`. -/
  | nm (n : ℕ)
  /-- The example of index `j` in `exList`. -/
  | ex (j : ℕ)
  /-- The atom or fact of index `t` in `factPairs`. -/
  | fact (t : ℕ)
  deriving DecidableEq

/-- The elements of the encoding of `i`. -/
def elems (i : Instance) : Finset Elem :=
  (Finset.range (numPos i)).image Elem.pos ∪ (allNums i).toFinset.image Elem.nm ∪
    (Finset.range (exList i).length).image Elem.ex ∪
    (Finset.range (factPairs i).length).image Elem.fact

/-- The relations of the encoding of `i`, on `Elem`. -/
def relE (i : Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → Elem) → Bool
  | _, .isPos, x => match x 0 with
    | .pos _ => true
    | _ => false
  | _, .query, x => match x 0 with
    | .ex j => decide (j = 0)
    | _ => false
  | _, .posEx, x => match x 0 with
    | .ex j => decide (1 ≤ j ∧ j ≤ i.pos.length)
    | _ => false
  | _, .negEx, x => match x 0 with
    | .ex j => decide (i.pos.length < j)
    | _ => false
  | _, .lt, x => match x 0, x 1 with
    | .pos a, .pos b => decide (a < b)
    | _, _ => false
  | _, .bit, x => match x 0, x 1 with
    | .nm n, .pos k => n.testBit k
    | _, _ => false
  | _, .sym, x => match x 0, x 1 with
    | .fact t, .nm n => decide ((factAt i t).2.rel = n)
    | _, _ => false
  | _, .factOf, x => match x 0, x 1 with
    | .fact t, .ex j => decide ((factAt i t).1 = j)
    | _, _ => false
  | _, .arg, x => match x 0, x 1, x 2 with
    | .fact t, .pos k, .nm n => decide ((factAt i t).2.args[k]? = some n)
    | _, _, _ => false
  | _, .tup, x => match x 0, x 1, x 2 with
    | .ex j, .pos k, .nm n => decide ((exAt i j).tuple[k]? = some n)
    | _, _, _ => false

/-! ### Facts about the encoder data -/

section Data

variable (i : Instance)

/-- The valid elements of the encoding of `i`. -/
def Valid : Elem → Prop
  | .pos k => k < numPos i
  | .nm n => n ∈ allNums i
  | .ex j => j < (exList i).length
  | .fact t => t < (factPairs i).length

theorem mem_elems (x : Elem) : x ∈ elems i ↔ Valid i x := by
  cases x <;> simp [elems, Valid]

theorem mem_factPairs (p : ℕ × Atom) :
    p ∈ factPairs i ↔ ∃ e, (exList i)[p.1]? = some e ∧ p.2 ∈ e.facts := by
  obtain ⟨j, a⟩ := p
  simp only [factPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e, j'⟩, hmem, b, hb, rfl, rfl⟩
    exact ⟨e, List.mem_zipIdx_iff_getElem?.mp hmem, hb⟩
  · rintro ⟨e, he, ha⟩
    exact ⟨(e, j), List.mem_zipIdx_iff_getElem?.mpr he, a, ha, rfl, rfl⟩

theorem length_factPairs :
    (factPairs i).length = ((exList i).map fun e => e.facts.length).sum := by
  simp only [factPairs, List.length_flatMap, List.length_map]
  rw [show (fun p : DataExample × ℕ => p.1.facts.length) = (fun e => e.facts.length) ∘ Prod.fst
    from rfl, ← List.map_map, List.zipIdx_map_fst]

theorem mem_allNums {n : ℕ} : n ∈ allNums i ↔
    ∃ e ∈ exList i, n ∈ e.tuple ∨ ∃ a ∈ e.facts, n = a.rel ∨ n ∈ a.args := by
  simp [allNums]

theorem getElem?_exList {j : ℕ} (h : j < (exList i).length) :
    (exList i)[j]? = some (exAt i j) := by
  simp [exAt, List.getElem?_eq_getElem h]

theorem exAt_mem {j : ℕ} (h : j < (exList i).length) : exAt i j ∈ exList i :=
  List.mem_of_getElem? (getElem?_exList i h)

theorem factAt_mem {t : ℕ} (h : t < (factPairs i).length) : factAt i t ∈ factPairs i := by
  simp only [factAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem factAt_spec {t : ℕ} (h : t < (factPairs i).length) :
    (factAt i t).1 < (exList i).length ∧ (factAt i t).2 ∈ (exAt i (factAt i t).1).facts := by
  obtain ⟨e, he, ha⟩ := (mem_factPairs i _).mp (factAt_mem i h)
  have hlt : (factAt i t).1 < (exList i).length := (List.getElem?_eq_some_iff.mp he).1
  rw [getElem?_exList i hlt, Option.some.injEq] at he
  exact ⟨hlt, he ▸ ha⟩

theorem exists_index {e : DataExample} (he : e ∈ exList i) :
    ∃ j, j < (exList i).length ∧ exAt i j = e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  refine ⟨j, hj, ?_⟩
  have := getElem?_exList i hj
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at this
  exact this.symm

theorem bitLen_le_numPos {n : ℕ} (h : n ∈ allNums i) : bitLen n ≤ numPos i :=
  le_lmax (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)))

theorem args_length_le {e : DataExample} (he : e ∈ exList i) {a : Atom} (ha : a ∈ e.facts) :
    a.args.length ≤ numPos i := by
  obtain ⟨j, hj, rfl⟩ := exists_index i he
  have : (j, a) ∈ factPairs i := (mem_factPairs i _).mpr ⟨exAt i j, getElem?_exList i hj, ha⟩
  exact le_lmax (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨_, this, rfl⟩)))

theorem tuple_length_le {e : DataExample} (he : e ∈ exList i) : e.tuple.length ≤ numPos i :=
  le_lmax (List.mem_append_right _ (List.mem_map_of_mem he))

theorem tuple_mem_allNums {e : DataExample} (he : e ∈ exList i) {n : ℕ} (hn : n ∈ e.tuple) :
    n ∈ allNums i :=
  (mem_allNums i).mpr ⟨e, he, Or.inl hn⟩

theorem rel_mem_allNums {e : DataExample} (he : e ∈ exList i) {a : Atom} (ha : a ∈ e.facts) :
    a.rel ∈ allNums i :=
  (mem_allNums i).mpr ⟨e, he, Or.inr ⟨a, ha, Or.inl rfl⟩⟩

theorem arg_mem_allNums {e : DataExample} (he : e ∈ exList i) {a : Atom} (ha : a ∈ e.facts)
    {n : ℕ} (hn : n ∈ a.args) : n ∈ allNums i :=
  (mem_allNums i).mpr ⟨e, he, Or.inr ⟨a, ha, Or.inr hn⟩⟩

/-! #### Sizes -/

theorem size_eq : size i = ((exList i).map DataExample.size).sum := by
  simp [Problem.size, exList, CQ.size, DataExample.size, List.sum_append]
  omega

theorem one_le_bitLen (n : ℕ) : 1 ≤ bitLen n := Nat.succ_le_succ (Nat.zero_le _)

theorem bitLen_rel_le (a : Atom) : bitLen a.rel ≤ a.size := by
  unfold Atom.size; omega

theorem args_bitLen_le (a : Atom) : (a.args.map bitLen).sum ≤ a.size := by
  unfold Atom.size; omega

theorem length_args_le (a : Atom) : 1 + a.args.length ≤ a.size := by
  have := List.length_le_sum_of_one_le (a.args.map bitLen) (by simp [one_le_bitLen])
  simp only [List.length_map] at this
  unfold Atom.size; omega

theorem bitLen_arg_le (a : Atom) {n : ℕ} (hn : n ∈ a.args) : bitLen n ≤ a.size :=
  (List.le_sum_of_mem (List.mem_map_of_mem hn)).trans (args_bitLen_le a)

theorem tuple_bitLen_le (e : DataExample) : (e.tuple.map bitLen).sum ≤ e.size := by
  unfold DataExample.size; omega

theorem facts_size_le (e : DataExample) : (e.facts.map Atom.size).sum ≤ e.size := by
  unfold DataExample.size; omega

theorem atom_size_le (e : DataExample) {a : Atom} (ha : a ∈ e.facts) : a.size ≤ e.size :=
  (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans (facts_size_le e)

theorem bitLen_tuple_le (e : DataExample) {n : ℕ} (hn : n ∈ e.tuple) : bitLen n ≤ e.size :=
  (List.le_sum_of_mem (List.mem_map_of_mem hn)).trans (tuple_bitLen_le e)

theorem length_tuple_le (e : DataExample) : e.tuple.length ≤ e.size := by
  have := List.length_le_sum_of_one_le (e.tuple.map bitLen) (by simp [one_le_bitLen])
  simp only [List.length_map] at this
  exact this.trans (tuple_bitLen_le e)

theorem length_facts_le (e : DataExample) : e.facts.length ≤ e.size := by
  have := List.length_le_sum_of_one_le (e.facts.map Atom.size)
    (by simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; unfold Atom.size; omega)
  simp only [List.length_map] at this
  exact this.trans (facts_size_le e)

theorem one_le_size (e : DataExample) : 1 ≤ e.size := by unfold DataExample.size; omega

theorem ex_size_le {e : DataExample} (he : e ∈ exList i) : e.size ≤ size i := by
  rw [size_eq]; exact List.le_sum_of_mem (List.mem_map_of_mem he)

theorem numPos_le : numPos i ≤ size i := by
  apply lmax_le
  intro m hm
  simp only [List.mem_append, List.mem_map] at hm
  rcases hm with (⟨n, hn, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨e, he, rfl⟩
  · obtain ⟨e, he, hn | ⟨a, ha, rfl | hn⟩⟩ := (mem_allNums i).mp hn
    · exact (bitLen_tuple_le e hn).trans (ex_size_le i he)
    · exact (bitLen_rel_le a).trans ((atom_size_le e ha).trans (ex_size_le i he))
    · exact (bitLen_arg_le a hn).trans ((atom_size_le e ha).trans (ex_size_le i he))
  · obtain ⟨e, he, ha⟩ := (mem_factPairs i p).mp hp
    have he' := List.mem_of_getElem? he
    have := length_args_le p.2
    exact le_trans (by omega) ((atom_size_le e ha).trans (ex_size_le i he'))
  · exact (length_tuple_le e).trans (ex_size_le i he)

end Data

/-- The number of positions is at most the size of the instance. -/
theorem Bound.numPos_le_size : ∀ i : Instance, numPos i ≤ Problem.size i :=
  fun i => numPos_le i

section Data

variable (i : Instance)

theorem length_exList_le : (exList i).length ≤ size i := by
  rw [size_eq]
  have := List.length_le_sum_of_one_le ((exList i).map DataExample.size)
    (by simp only [List.mem_map]; rintro _ ⟨e, -, rfl⟩; exact one_le_size e)
  simpa using this

theorem length_factPairs_le : (factPairs i).length ≤ size i := by
  rw [length_factPairs, size_eq]
  exact List.sum_le_sum fun e _ => length_facts_le e

theorem length_allNums_le : (allNums i).length ≤ size i := by
  rw [size_eq]
  simp only [allNums, List.length_flatMap, List.length_append, List.length_cons]
  apply List.sum_le_sum
  intro e _
  have h1 : (e.facts.map fun a => a.args.length + 1).sum ≤ (e.facts.map Atom.size).sum :=
    List.sum_le_sum fun a _ => by have := length_args_le a; omega
  have h2 := List.length_le_sum_of_one_le (e.tuple.map bitLen) (by simp [one_le_bitLen])
  simp only [List.length_map] at h2
  unfold DataExample.size
  omega

theorem card_elems_le : (elems i).card ≤ 4 * size i := by
  have h1 := Finset.card_union_le ((Finset.range (numPos i)).image Elem.pos ∪
    (allNums i).toFinset.image Elem.nm ∪ (Finset.range (exList i).length).image Elem.ex)
    ((Finset.range (factPairs i).length).image Elem.fact)
  have h2 := Finset.card_union_le ((Finset.range (numPos i)).image Elem.pos ∪
    (allNums i).toFinset.image Elem.nm) ((Finset.range (exList i).length).image Elem.ex)
  have h3 := Finset.card_union_le ((Finset.range (numPos i)).image Elem.pos)
    ((allNums i).toFinset.image Elem.nm)
  have c1 := (Finset.card_image_le (s := Finset.range (numPos i)) (f := Elem.pos)).trans
    (Finset.card_range _).le
  have c2 := (Finset.card_image_le (s := (allNums i).toFinset) (f := Elem.nm)).trans
    (List.toFinset_card_le _)
  have c3 := (Finset.card_image_le (s := Finset.range (exList i).length) (f := Elem.ex)).trans
    (Finset.card_range _).le
  have c4 := (Finset.card_image_le (s := Finset.range (factPairs i).length)
    (f := Elem.fact)).trans (Finset.card_range _).le
  have := numPos_le i
  have := length_allNums_le i
  have := length_exList_le i
  have := length_factPairs_le i
  unfold elems
  omega

theorem le_card_elems :
    numPos i ≤ (elems i).card ∧ (exList i).length ≤ (elems i).card ∧
      (factPairs i).length ≤ (elems i).card := by
  refine ⟨?_, ?_, ?_⟩
  · calc numPos i = ((Finset.range (numPos i)).image Elem.pos).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Elem.pos.inj h), Finset.card_range]
      _ ≤ _ := Finset.card_le_card (fun x hx => by unfold elems; simp only [Finset.mem_union]; tauto)
  · calc (exList i).length = ((Finset.range (exList i).length).image Elem.ex).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Elem.ex.inj h), Finset.card_range]
      _ ≤ _ := Finset.card_le_card (fun x hx => by unfold elems; simp only [Finset.mem_union]; tauto)
  · calc (factPairs i).length = ((Finset.range (factPairs i).length).image Elem.fact).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Elem.fact.inj h), Finset.card_range]
      _ ≤ _ := Finset.card_le_card (fun x hx => by unfold elems; simp only [Finset.mem_union]; tauto)

theorem ex_size_le_poly {e : DataExample} (he : e ∈ exList i) :
    e.size ≤ (1 + e.facts.length) * (1 + numPos i + numPos i * numPos i) := by
  set M := numPos i
  have ht : (e.tuple.map bitLen).sum ≤ M * M := by
    have := List.sum_le_length_nsmul (e.tuple.map bitLen) M (by
      simp only [List.mem_map]
      rintro _ ⟨n, hn, rfl⟩
      exact bitLen_le_numPos i (tuple_mem_allNums i he hn))
    simp only [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ (tuple_length_le i he))
  have hf : (e.facts.map Atom.size).sum ≤ e.facts.length * (1 + M + M * M) := by
    have := List.sum_le_length_nsmul (e.facts.map Atom.size) (1 + M + M * M) (by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      have h1 := bitLen_le_numPos i (rel_mem_allNums i he ha)
      have h2 : (a.args.map bitLen).sum ≤ M * M := by
        have := List.sum_le_length_nsmul (a.args.map bitLen) M (by
          simp only [List.mem_map]
          rintro _ ⟨n, hn, rfl⟩
          exact bitLen_le_numPos i (arg_mem_allNums i he ha hn))
        simp only [List.length_map, smul_eq_mul] at this
        exact this.trans (Nat.mul_le_mul_right _ (args_length_le i he ha))
      unfold Atom.size
      omega)
    simpa using this
  unfold DataExample.size
  nlinarith

theorem size_le_card : size i ≤ 2 * ((elems i).card + 1) ^ 3 := by
  obtain ⟨hM, hX, hF⟩ := le_card_elems i
  set c := (elems i).card
  set M := numPos i
  have hs : size i ≤ ((exList i).length + (factPairs i).length) * (1 + M + M * M) := by
    rw [size_eq, length_factPairs]
    calc ((exList i).map DataExample.size).sum
        ≤ ((exList i).map fun e => (1 + e.facts.length) * (1 + M + M * M)).sum :=
          List.sum_le_sum fun e he => ex_size_le_poly i he
      _ = _ := by
          rw [List.sum_map_mul_right, List.sum_map_add]
          simp
  have : ((exList i).length + (factPairs i).length) * (1 + M + M * M) ≤
      (c + c) * (1 + c + c * c) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  nlinarith

end Data

/-! ### Reading a structure as an instance -/

section Reader

variable {α : Type} (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → α) → Bool) (U : Multiset α)

/-- Some element of `U` satisfies `b`. -/
def mAny (b : α → Bool) : Bool := decide (0 < U.countP fun x => b x = true)

/-- The rank of a position: the number of elements before it. -/
def rank (p : α) : ℕ := (U.filter fun y => rel cgLt ![y, p] = true).card

/-- The name of an element: the sum of `2 ^ rank p` over its bits `p`. -/
def nameOf (x : α) : ℕ :=
  ((U.filter fun p => rel cgBit ![x, p] = true).map fun p => 2 ^ rank rel U p).sum

/-- The relation symbol of an atom: the (sum of the) name(s) of its symbol(s). -/
def symName (f : α) : ℕ :=
  ((U.filter fun s => rel cgSym ![f, s] = true).map (nameOf rel U)).sum

/-- The length of a tuple given by `T p x` ("entry `p` is `x`"): the number of
positions that carry an entry. -/
def tLen (T : α → α → Bool) : ℕ := (U.filter fun p => mAny U (T p) = true).card

/-- The entry of rank `k` of a tuple given by `T`: the (sum of the) name(s) of
the element(s) at a position of rank `k`. -/
def tAt (T : α → α → Bool) (k : ℕ) : ℕ :=
  ((U.filter fun x => mAny U (fun p => decide (rank rel U p = k) && T p x) = true).map
    (nameOf rel U)).sum

/-- The tuple given by `T`. -/
def tRead (T : α → α → Bool) : List ℕ := (List.range (tLen U T)).map (tAt rel U T)

/-- The atom (or fact) represented by an element. -/
def atomOf (f : α) : Atom := ⟨symName rel U f, tRead rel U fun p x => rel cgArg ![f, p, x]⟩

/-- The data example whose facts are the elements satisfying `F` and whose
tuple is given by `T`. -/
def exRead (els : List α) (F : α → Bool) (T : α → α → Bool) : DataExample :=
  ⟨(els.filter F).map (atomOf rel U), tRead rel U T⟩

/-- The data example represented by an element. -/
def exOf (els : List α) (e : α) : DataExample :=
  exRead rel U els (fun f => rel cgFactOf ![f, e]) fun p x => rel cgTup ![e, p, x]

/-- The query: the canonical example given by all the elements marked `query`. -/
def queryOf (els : List α) : CQ :=
  let d := exRead rel U els
    (fun f => mAny U fun e => rel cgQuery ![e] && rel cgFactOf ![f, e])
    (fun p x => mAny U fun e => rel cgQuery ![e] && rel cgTup ![e, p, x])
  ⟨d.tuple, d.facts⟩

/-- The instance read from a structure, with numbers computed over the multiset
`U` of its elements and lists enumerated along `els`. -/
def build (els : List α) : Instance :=
  ⟨queryOf rel U els, (els.filter fun e => rel cgPosEx ![e]).map (exOf rel U els),
    (els.filter fun e => rel cgNegEx ![e]).map (exOf rel U els)⟩

end Reader

/-- The instance read from a structure along an enumeration `els` of its
elements. -/
def readWith {α : Type} (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → α) → Bool)
    (els : List α) : Instance :=
  build rel (els : Multiset α) els

/-! ### The encoding -/

/-- The universe of the encoding of `i`. -/
abbrev Univ (i : Instance) : Type := {x : Elem // x ∈ elems i}

/-- The encoder: the relations of the encoding of `i`. -/
def encRel (i : Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → Univ i) → Bool :=
  fun R x => relE i R fun j => (x j).1

/-- The encoding of annotated CQs as finite `Spec.L`-structures. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R x => encRel i R x
  card_le := Encoding.linear_bound (c := 4) fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := card_elems_le i
    omega
  le_card := ⟨2, 3, fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact size_le_card i⟩

theorem encoding_size : encoding.size = Problem.size := rfl

section RelE

variable (i : Instance)

theorem relE_isPos (x : Fin 1 → Elem) : relE i cgIsPos x = true ↔ ∃ k, x 0 = .pos k := by
  cases h : x 0 <;> simp [relE, h]

theorem relE_query (x : Fin 1 → Elem) : relE i cgQuery x = true ↔ x 0 = .ex 0 := by
  cases h : x 0 <;> simp [relE, h]

theorem relE_posEx (x : Fin 1 → Elem) :
    relE i cgPosEx x = true ↔ ∃ j, x 0 = .ex j ∧ 1 ≤ j ∧ j ≤ i.pos.length := by
  cases h : x 0 <;> simp [relE, h]

theorem relE_negEx (x : Fin 1 → Elem) :
    relE i cgNegEx x = true ↔ ∃ j, x 0 = .ex j ∧ i.pos.length < j := by
  cases h : x 0 <;> simp [relE, h]

theorem relE_lt (x : Fin 2 → Elem) :
    relE i cgLt x = true ↔ ∃ a b, x 0 = .pos a ∧ x 1 = .pos b ∧ a < b := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [relE, h0, h1]

theorem relE_bit (x : Fin 2 → Elem) :
    relE i cgBit x = true ↔ ∃ n k, x 0 = .nm n ∧ x 1 = .pos k ∧ n.testBit k = true := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [relE, h0, h1]

theorem relE_sym (x : Fin 2 → Elem) :
    relE i cgSym x = true ↔ ∃ t n, x 0 = .fact t ∧ x 1 = .nm n ∧ (factAt i t).2.rel = n := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [relE, h0, h1, eq_comm]

theorem relE_factOf (x : Fin 2 → Elem) :
    relE i cgFactOf x = true ↔ ∃ t j, x 0 = .fact t ∧ x 1 = .ex j ∧ (factAt i t).1 = j := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [relE, h0, h1, eq_comm]

theorem relE_arg (x : Fin 3 → Elem) :
    relE i cgArg x = true ↔ ∃ t k n, x 0 = .fact t ∧ x 1 = .pos k ∧ x 2 = .nm n ∧
      (factAt i t).2.args[k]? = some n := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [relE, h0, h1, h2]

theorem relE_tup (x : Fin 3 → Elem) :
    relE i cgTup x = true ↔ ∃ j k n, x 0 = .ex j ∧ x 1 = .pos k ∧ x 2 = .nm n ∧
      (exAt i j).tuple[k]? = some n := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [relE, h0, h1, h2]

theorem encRel1 {R : L.Relations 1} (a : Univ i) : encRel i R ![a] = relE i R ![a.1] := by
  unfold encRel; congr 1; funext k; fin_cases k; rfl

theorem encRel2 {R : L.Relations 2} (a b : Univ i) :
    encRel i R ![a, b] = relE i R ![a.1, b.1] := by
  unfold encRel; congr 1; funext k; fin_cases k <;> rfl

theorem encRel3 {R : L.Relations 3} (a b c : Univ i) :
    encRel i R ![a, b, c] = relE i R ![a.1, b.1, c.1] := by
  unfold encRel; congr 1; funext k; fin_cases k <;> rfl

end RelE

/-! ### Instances that differ only in the order and multiplicity of list entries -/

/-- Two data examples with the same tuple and the same set of facts. -/
def ExEq (e e' : DataExample) : Prop := e.tuple = e'.tuple ∧ ∀ a, a ∈ e.facts ↔ a ∈ e'.facts

/-- Two lists of data examples with the same examples up to `ExEq`. -/
def Corr (l l' : List DataExample) : Prop :=
  (∀ e ∈ l, ∃ e' ∈ l', ExEq e e') ∧ ∀ e' ∈ l', ∃ e ∈ l, ExEq e e'

/-- Two instances with the same head, the same set of body atoms, and the same
positive and negative examples up to `ExEq`. -/
def InstEq (i j : Instance) : Prop :=
  i.query.head = j.query.head ∧ (∀ a, a ∈ i.query.body ↔ a ∈ j.query.body) ∧
    Corr i.pos j.pos ∧ Corr i.neg j.neg

theorem ExEq.symm {e e' : DataExample} (h : ExEq e e') : ExEq e' e :=
  ⟨h.1.symm, fun a => (h.2 a).symm⟩

theorem Corr.symm {l l' : List DataExample} (h : Corr l l') : Corr l' l :=
  ⟨fun e he => let ⟨e', h1, h2⟩ := h.2 e he; ⟨e', h1, h2.symm⟩,
    fun e he => let ⟨e', h1, h2⟩ := h.1 e he; ⟨e', h1, h2.symm⟩⟩

theorem Corr.append {l l' m m' : List DataExample} (h : Corr l l') (h' : Corr m m') :
    Corr (l ++ m) (l' ++ m') := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e', h1, h2⟩ := h.1 e he
      exact ⟨e', List.mem_append_left _ h1, h2⟩
    · obtain ⟨e', h1, h2⟩ := h'.1 e he
      exact ⟨e', List.mem_append_right _ h1, h2⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e', h1, h2⟩ := h.2 e he
      exact ⟨e', List.mem_append_left _ h1, h2⟩
    · obtain ⟨e', h1, h2⟩ := h'.2 e he
      exact ⟨e', List.mem_append_right _ h1, h2⟩

theorem InstEq.symm {i j : Instance} (h : InstEq i j) : InstEq j i :=
  ⟨h.1.symm, fun a => (h.2.1 a).symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem ExEq.toFin_eq {e e' : DataExample} (h : ExEq e e') : e.toFin = e'.toFin := by
  unfold DataExample.toFin
  rw [h.1]
  congr 1
  ext a
  simp [h.2 a]

theorem Corr.mem_flatMap {l l' : List DataExample} (h : Corr l l') {a : Atom}
    (ha : a ∈ l.flatMap DataExample.facts) : a ∈ l'.flatMap DataExample.facts := by
  obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
  obtain ⟨e', he', hee⟩ := h.1 e he
  exact List.mem_flatMap.mpr ⟨e', he', (hee.2 a).mp hae⟩

section InstEq

variable {i j : Instance}

theorem InstEq.canonical (h : InstEq i j) : i.query.canonical = j.query.canonical := by
  unfold CQ.canonical
  rw [h.1]
  congr 1
  ext a
  simp [h.2.1 a]

theorem InstEq.mem_allAtoms (h : InstEq i j) {a : Atom} (ha : a ∈ i.allAtoms) :
    a ∈ j.allAtoms := by
  unfold Instance.allAtoms at *
  rcases List.mem_append.mp ha with ha | ha
  · exact List.mem_append_left _ ((h.2.1 a).mp ha)
  · exact List.mem_append_right _ ((h.2.2.1.append h.2.2.2).mem_flatMap ha)

theorem InstEq.schema_sub (h : InstEq i j) {s : ℕ × ℕ} (hs : s ∈ i.schema) :
    s ∈ j.schema := by
  rcases hs with ⟨α, hα, hs⟩ | ⟨e, he, f, hf, hs⟩
  · exact Or.inl ⟨α, (h.2.1 α).mp hα, hs⟩
  · obtain ⟨e', he', hee⟩ := (h.2.2.1.append h.2.2.2).1 e he
    exact Or.inr ⟨e', he', f, (hee.2 f).mp hf, hs⟩

theorem InstEq.schema (h : InstEq i j) : i.schema = j.schema :=
  Set.ext fun _ => ⟨h.schema_sub, h.symm.schema_sub⟩

theorem InstEq.wellFormed (h : InstEq i j) (hw : i.WellFormed) : j.WellFormed := by
  obtain ⟨hsafe, hnd, har, hlen⟩ := hw
  refine ⟨fun x hx => ?_, h.1 ▸ hnd, fun α hα β hβ hr =>
    har α (h.symm.mem_allAtoms hα) β (h.symm.mem_allAtoms hβ) hr, fun e he => ?_⟩
  · obtain ⟨α, hα, hxα⟩ := hsafe x (h.1 ▸ hx)
    exact ⟨α, (h.2.1 α).mp hα, hxα⟩
  · obtain ⟨e', he', hee⟩ := (h.2.2.1.append h.2.2.2).2 e he
    rw [← hee.1, hlen e' he', h.1]

theorem InstEq.candidate (h : InstEq i j) (q' : CQ) : i.Candidate q' ↔ j.Candidate q' := by
  unfold Instance.Candidate
  rw [h.schema, h.1]

theorem Corr.answers_iff {l l' : List DataExample} (h : Corr l l') (q : CQ) (P : Prop → Prop) :
    (∀ e ∈ l, P (q.Answers e)) ↔ ∀ e ∈ l', P (q.Answers e) := by
  constructor
  · intro H e' he'
    obtain ⟨e, he, hee⟩ := h.2 e' he'
    have := H e he
    unfold CQ.Answers at *
    rwa [hee.toFin_eq] at this
  · intro H e he
    obtain ⟨e', he', hee⟩ := h.1 e he
    have := H e' he'
    unfold CQ.Answers at *
    rwa [← hee.toFin_eq] at this

theorem InstEq.fitsAbove (h : InstEq i j) (q' : CQ) : i.FitsAbove q' ↔ j.FitsAbove q' := by
  unfold Instance.FitsAbove Fits CQ.Contained
  have h1 := h.2.2.1.answers_iff q' id
  have h2 := h.2.2.2.answers_iff q' Not
  simp only [id] at h1
  rw [h1, h2]
  unfold CQ.Answers
  rw [h.canonical]

theorem InstEq.editDist (h : InstEq i j) (q' : CQ) :
    Problem.editDist i.query q' = Problem.editDist j.query q' := by
  unfold Problem.editDist EditCost
  rw [h.canonical, h.1]

theorem InstEq.isGeneralization (h : InstEq i j) (q' : CQ) :
    i.IsGeneralization q' ↔ j.IsGeneralization q' := by
  unfold Instance.IsGeneralization
  simp only [h.candidate, h.fitsAbove, h.editDist]

theorem InstEq.isYes (h : InstEq i j) (hy : IsYes i) : IsYes j := by
  obtain ⟨hw, q', hq'⟩ := hy
  exact ⟨h.wellFormed hw, q', (h.isGeneralization q').mp hq'⟩

end InstEq

/-! ### The reader commutes with relabelings and ignores the enumeration -/

section Transport

variable {α β : Type} (f : α → β)
  (relA : ∀ {n : ℕ}, L.Relations n → (Fin n → α) → Bool)
  (relB : ∀ {n : ℕ}, L.Relations n → (Fin n → β) → Bool)
  (hf : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → α), relB R (f ∘ x) = relA R x)

include hf

theorem hf1 (R : L.Relations 1) (a : α) : relB R ![f a] = relA R ![a] := by
  rw [← hf]; congr 1; funext k; fin_cases k; rfl

theorem hf2 (R : L.Relations 2) (a b : α) : relB R ![f a, f b] = relA R ![a, b] := by
  rw [← hf]; congr 1; funext k; fin_cases k <;> rfl

theorem hf3 (R : L.Relations 3) (a b c : α) :
    relB R ![f a, f b, f c] = relA R ![a, b, c] := by
  rw [← hf]; congr 1; funext k; fin_cases k <;> rfl

omit hf in
theorem mAny_iff {γ : Type} (U : Multiset γ) (b : γ → Bool) :
    mAny U b = true ↔ ∃ x ∈ U, b x = true := by
  simp [mAny, Multiset.countP_pos]

omit hf in
theorem mAny_map (U : Multiset α) (b : β → Bool) : mAny (U.map f) b = mAny U (b ∘ f) := by
  rw [Bool.eq_iff_iff, mAny_iff, mAny_iff]
  simp

variable (U : Multiset α)

theorem rank_map (p : α) : rank relB (U.map f) (f p) = rank relA U p := by
  simp only [rank, Multiset.filter_map, Multiset.card_map, Function.comp_def,
    hf2 f relA relB hf]

theorem nameOf_map (x : α) : nameOf relB (U.map f) (f x) = nameOf relA U x := by
  simp only [nameOf, Multiset.filter_map, Multiset.map_map, Function.comp_def,
    hf2 f relA relB hf, rank_map f relA relB hf]

theorem symName_map (x : α) : symName relB (U.map f) (f x) = symName relA U x := by
  simp only [symName, Multiset.filter_map, Multiset.map_map, Function.comp_def,
    hf2 f relA relB hf, nameOf_map f relA relB hf]

omit hf in
theorem tLen_map (TA : α → α → Bool) (TB : β → β → Bool)
    (hT : ∀ p x, TB (f p) (f x) = TA p x) : tLen (U.map f) TB = tLen U TA := by
  simp only [tLen, Multiset.filter_map, Multiset.card_map, Function.comp_def, mAny_map, hT]

theorem tAt_map (TA : α → α → Bool) (TB : β → β → Bool)
    (hT : ∀ p x, TB (f p) (f x) = TA p x) (k : ℕ) :
    tAt relB (U.map f) TB k = tAt relA U TA k := by
  simp only [tAt, Multiset.filter_map, Multiset.map_map, Function.comp_def, mAny_map,
    hT, rank_map f relA relB hf, nameOf_map f relA relB hf]

theorem tRead_map (TA : α → α → Bool) (TB : β → β → Bool)
    (hT : ∀ p x, TB (f p) (f x) = TA p x) :
    tRead relB (U.map f) TB = tRead relA U TA := by
  unfold tRead
  rw [tLen_map f U TA TB hT]
  congr 1
  funext k
  exact tAt_map f relA relB hf U TA TB hT k

theorem atomOf_map (x : α) : atomOf relB (U.map f) (f x) = atomOf relA U x := by
  simp only [atomOf, symName_map f relA relB hf]
  rw [tRead_map f relA relB hf U _ _ (fun p y => hf3 f relA relB hf _ _ _ _)]

theorem exRead_map (els : List α) (FA : α → Bool) (FB : β → Bool) (hF : ∀ x, FB (f x) = FA x)
    (TA : α → α → Bool) (TB : β → β → Bool) (hT : ∀ p x, TB (f p) (f x) = TA p x) :
    exRead relB (U.map f) (els.map f) FB TB = exRead relA U els FA TA := by
  simp only [exRead, List.filter_map, List.map_map, Function.comp_def, hF,
    atomOf_map f relA relB hf, tRead_map f relA relB hf U TA TB hT]

theorem exOf_map (els : List α) (e : α) :
    exOf relB (U.map f) (els.map f) (f e) = exOf relA U els e :=
  exRead_map f relA relB hf U els _ _ (fun _ => hf2 f relA relB hf _ _ _) _ _
    (fun _ _ => hf3 f relA relB hf _ _ _ _)

theorem queryOf_map (els : List α) :
    queryOf relB (U.map f) (els.map f) = queryOf relA U els := by
  unfold queryOf
  rw [exRead_map f relA relB hf U els]
  · intro x
    simp only [mAny_map, Function.comp_def, hf1 f relA relB hf, hf2 f relA relB hf]
  · intro p x
    simp only [mAny_map, Function.comp_def, hf1 f relA relB hf, hf3 f relA relB hf]

theorem build_map (els : List α) :
    build relB (U.map f) (els.map f) = build relA U els := by
  simp only [build, queryOf_map f relA relB hf, List.filter_map, List.map_map,
    Function.comp_def, hf1 f relA relB hf, exOf_map f relA relB hf]

theorem readWith_map (els : List α) :
    readWith relB (els.map f) = readWith relA els := by
  unfold readWith
  rw [← Multiset.map_coe]
  exact build_map f relA relB hf _ els

end Transport

section Enum

variable {α : Type} (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → α) → Bool) (U : Multiset α)

theorem exOf_exEq {els els' : List α} (h : ∀ x, x ∈ els ↔ x ∈ els') (e : α) :
    ExEq (exOf rel U els e) (exOf rel U els' e) :=
  ⟨rfl, fun a => by simp [exOf, exRead, h]⟩

theorem corr_of_mem {els els' : List α} (h : ∀ x, x ∈ els ↔ x ∈ els') (P : α → Bool) :
    Corr ((els.filter P).map (exOf rel U els)) ((els'.filter P).map (exOf rel U els')) := by
  constructor
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    refine ⟨exOf rel U els' e, List.mem_map.mpr ⟨e, ?_, rfl⟩, exOf_exEq rel U h e⟩
    simp only [List.mem_filter] at he ⊢
    exact ⟨(h e).mp he.1, he.2⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    refine ⟨exOf rel U els e, List.mem_map.mpr ⟨e, ?_, rfl⟩, exOf_exEq rel U h e⟩
    simp only [List.mem_filter] at he ⊢
    exact ⟨(h e).mpr he.1, he.2⟩

theorem build_instEq {els els' : List α} (h : ∀ x, x ∈ els ↔ x ∈ els') :
    InstEq (build rel U els) (build rel U els') :=
  ⟨rfl, fun a => by simp [build, queryOf, exRead, h], corr_of_mem rel U h _,
    corr_of_mem rel U h _⟩

/-- Two enumerations without repetition of all elements read equivalent instances. -/
theorem readWith_instEq {els els' : List α} (hn : els.Nodup) (hn' : els'.Nodup)
    (hc : ∀ x, x ∈ els) (hc' : ∀ x, x ∈ els') :
    InstEq (readWith rel els) (readWith rel els') := by
  have hp : els.Perm els' :=
    (List.perm_ext_iff_of_nodup hn hn').mpr fun x => iff_of_true (hc x) (hc' x)
  unfold readWith
  rw [Multiset.coe_eq_coe.mpr hp]
  exact build_instEq rel _ fun x => iff_of_true (hc x) (hc' x)

end Enum

/-! ### The problem on structures -/

/-- The relations of a structure, as Booleans (decided classically). -/
noncomputable def classRel (A : Type) [L.Structure A] :
    ∀ {n : ℕ}, L.Relations n → (Fin n → A) → Bool :=
  fun R x => @decide (RelMap R x) (Classical.propDecidable _)

theorem classRel_eq_of_iff {A : Type} [L.Structure A] {n : ℕ} (R : L.Relations n)
    (x : Fin n → A) {b : Bool} (h : RelMap R x ↔ b = true) : classRel A R x = b := by
  unfold classRel
  cases b <;> simp_all

/-- The yes-instances on structures: some enumeration without repetition of all
the elements reads a yes-instance (by `Spec.readWith_instEq`, all such
enumerations then do). -/
def Holds (A : Type) [L.Structure A] : Prop :=
  ∃ els : List A, els.Nodup ∧ (∀ x, x ∈ els) ∧ IsYes (readWith (classRel A) els)

theorem holds_of_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)
    (h : Holds A) : Holds B := by
  obtain ⟨els, hn, hc, hy⟩ := h
  refine ⟨els.map e, hn.map e.injective, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact List.mem_map_of_mem (hc x)
  · rwa [readWith_map e (classRel A) (classRel B)]
    intro n R x
    exact classRel_eq_of_iff R _ ((e.map_rel R x).trans
      (by unfold classRel; simp))

/-- **⪯^edit-dist-generalization-existence**, on structures of `Spec.L`: the
structure, read as an annotated CQ by `Spec.readWith`, is a yes-instance. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-! ### Well-formedness -/

/-- Well-formedness: `lt` is a strict linear order on the positions; bits,
arguments and tuple entries are at positions; every atom has exactly one
relation symbol, and at most one argument (resp. tuple entry) per position, the
positions in use forming an initial segment; exactly one element is marked
`query`, and no element carries two of the marks `query`, `posEx`, `negEx`. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x y, cgLt(x, y) → cgIsPos(x) ∧ cgIsPos(y)) ⊓
  (fo% ∀ x, ¬ cgLt(x, x)) ⊓
  (fo% ∀ x y z, cgLt(x, y) ∧ cgLt(y, z) → cgLt(x, z)) ⊓
  (fo% ∀ x y, cgIsPos(x) ∧ cgIsPos(y) → x ≐ y ∨ cgLt(x, y) ∨ cgLt(y, x)) ⊓
  (fo% ∀ x p, cgBit(x, p) → cgIsPos(p)) ⊓
  (fo% ∀ f s t, cgSym(f, s) ∧ cgSym(f, t) → s ≐ t) ⊓
  (fo% ∀ f e, cgFactOf(f, e) → ∃ s, cgSym(f, s)) ⊓
  (fo% ∀ f p x, cgArg(f, p, x) → cgIsPos(p)) ⊓
  (fo% ∀ f p x y, cgArg(f, p, x) ∧ cgArg(f, p, y) → x ≐ y) ⊓
  (fo% ∀ f p x q, cgArg(f, p, x) ∧ cgLt(q, p) → ∃ y, cgArg(f, q, y)) ⊓
  (fo% ∀ e p x, cgTup(e, p, x) → cgIsPos(p)) ⊓
  (fo% ∀ e p x y, cgTup(e, p, x) ∧ cgTup(e, p, y) → x ≐ y) ⊓
  (fo% ∀ e p x q, cgTup(e, p, x) ∧ cgLt(q, p) → ∃ y, cgTup(e, q, y)) ⊓
  (fo% ∃ e, cgQuery(e) ∧ ∀ d, cgQuery(d) → d ≐ e) ⊓
  (fo% ∀ e, ¬ (cgQuery(e) ∧ cgPosEx(e)) ∧ ¬ (cgQuery(e) ∧ cgNegEx(e)) ∧
    ¬ (cgPosEx(e) ∧ cgNegEx(e)))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

section WF

variable {A : Type}

/-- `wfSentence`, unfolded. -/
def WFProp (A : Type) [L.Structure A] : Prop :=
  (∀ x y : A, RelMap cgLt ![x, y] → RelMap cgIsPos ![x] ∧ RelMap cgIsPos ![y]) ∧
  (∀ x : A, ¬ RelMap cgLt ![x, x]) ∧
  (∀ x y z : A, RelMap cgLt ![x, y] ∧ RelMap cgLt ![y, z] → RelMap cgLt ![x, z]) ∧
  (∀ x y : A, RelMap cgIsPos ![x] ∧ RelMap cgIsPos ![y] →
    x = y ∨ RelMap cgLt ![x, y] ∨ RelMap cgLt ![y, x]) ∧
  (∀ x p : A, RelMap cgBit ![x, p] → RelMap cgIsPos ![p]) ∧
  (∀ f s t : A, RelMap cgSym ![f, s] ∧ RelMap cgSym ![f, t] → s = t) ∧
  (∀ f e : A, RelMap cgFactOf ![f, e] → ∃ s, RelMap cgSym ![f, s]) ∧
  (∀ f p x : A, RelMap cgArg ![f, p, x] → RelMap cgIsPos ![p]) ∧
  (∀ f p x y : A, RelMap cgArg ![f, p, x] ∧ RelMap cgArg ![f, p, y] → x = y) ∧
  (∀ f p x q : A, RelMap cgArg ![f, p, x] ∧ RelMap cgLt ![q, p] →
    ∃ y, RelMap cgArg ![f, q, y]) ∧
  (∀ e p x : A, RelMap cgTup ![e, p, x] → RelMap cgIsPos ![p]) ∧
  (∀ e p x y : A, RelMap cgTup ![e, p, x] ∧ RelMap cgTup ![e, p, y] → x = y) ∧
  (∀ e p x q : A, RelMap cgTup ![e, p, x] ∧ RelMap cgLt ![q, p] →
    ∃ y, RelMap cgTup ![e, q, y]) ∧
  (∃ e : A, RelMap cgQuery ![e] ∧ ∀ d, RelMap cgQuery ![d] → d = e) ∧
  (∀ e : A, ¬ (RelMap cgQuery ![e] ∧ RelMap cgPosEx ![e]) ∧
    ¬ (RelMap cgQuery ![e] ∧ RelMap cgNegEx ![e]) ∧
    ¬ (RelMap cgPosEx ![e] ∧ RelMap cgNegEx ![e]))

theorem forall_fin1 {P : (Fin 1 → A) → Prop} : (∀ v, P v) ↔ ∀ a, P ![a] :=
  ⟨fun h _ => h _, fun h v => by
    have : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [this]; exact h _⟩

theorem exists_fin1 {P : (Fin 1 → A) → Prop} : (∃ v, P v) ↔ ∃ a, P ![a] :=
  ⟨fun ⟨v, hv⟩ => ⟨v 0, by
    have : v = ![v 0] := by funext i; fin_cases i; rfl
    rwa [this] at hv⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem forall_fin2 {P : (Fin 2 → A) → Prop} : (∀ v, P v) ↔ ∀ a b, P ![a, b] :=
  ⟨fun h _ _ => h _, fun h v => by
    have : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _⟩

theorem forall_fin3 {P : (Fin 3 → A) → Prop} : (∀ v, P v) ↔ ∀ a b c, P ![a, b, c] :=
  ⟨fun h _ _ _ => h _, fun h v => by
    have : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _⟩

theorem forall_fin4 {P : (Fin 4 → A) → Prop} : (∀ v, P v) ↔ ∀ a b c d, P ![a, b, c, d] :=
  ⟨fun h _ _ _ _ => h _, fun h v => by
    have : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _⟩

theorem realize_wfSentence [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, WFProp, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, forall_fin1, forall_fin2, forall_fin3,
    forall_fin4, exists_fin1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, and_assoc]

end WF

/-! ### The decoder -/

/-- The decoder: read the presented structure along the enumeration
`0, 1, …, card - 1` of its elements. Every presented structure decodes. -/
def dec (S : FinPresentation L) : Option Instance :=
  some (readWith S.relBool (List.finRange S.card))

theorem classRel_fin (S : FinPresentation L) :
    (fun {n} R x => classRel (Fin S.card) (n := n) R x) = fun {n} R x => S.relBool (n := n) R x := by
  funext n R x
  exact classRel_eq_of_iff R x Iff.rfl

/-- The decoding of structures into concrete instances. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := dec
  sound := by
    intro S i hi
    simp only [dec, Option.mem_def, Option.some.injEq] at hi
    subst hi
    change _ ↔ Holds (Fin S.card)
    constructor
    · intro hy
      refine ⟨List.finRange S.card, List.nodup_finRange _, List.mem_finRange, ?_⟩
      rwa [classRel_fin]
    · rintro ⟨els, hn, hc, hy⟩
      rw [classRel_fin] at hy
      exact (readWith_instEq _ hn (List.nodup_finRange _) hc List.mem_finRange).isYes hy
  total := fun _ _ _ => rfl

/-! ### Reading an encoded instance gives the instance back -/

section Count

variable {α : Type} [Fintype α]

theorem sum_filter_eq {m : ℕ} (P : α → Prop) [DecidablePred P] (Q : Fin m → Prop)
    [DecidablePred Q] (f : Fin m → α) (hf : Function.Injective f)
    (hP : ∀ y, P y ↔ ∃ a, Q a ∧ y = f a) (g : α → ℕ) :
    (((Finset.univ : Finset α).val.filter P).map g).sum = ∑ a ∈ Finset.univ.filter Q, g (f a) := by
  have h : Finset.univ.filter P = (Finset.univ.filter Q).map ⟨f, hf⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, hP]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  change ∑ y ∈ Finset.univ.filter P, g y = _
  rw [h, Finset.sum_map]
  rfl

theorem card_filter_eq {m : ℕ} (P : α → Prop) [DecidablePred P] (Q : Fin m → Prop)
    [DecidablePred Q] (f : Fin m → α) (hf : Function.Injective f)
    (hP : ∀ y, P y ↔ ∃ a, Q a ∧ y = f a) :
    ((Finset.univ : Finset α).val.filter P).card = (Finset.univ.filter Q).card := by
  have := sum_filter_eq P Q f hf hP (fun _ => 1)
  simpa using this

theorem sum_filter_single (P : α → Prop) [DecidablePred P] (x₀ : α) (hP : ∀ y, P y ↔ y = x₀)
    (g : α → ℕ) : (((Finset.univ : Finset α).val.filter P).map g).sum = g x₀ := by
  have h : Finset.univ.filter P = {x₀} := by
    ext y; simp [hP]
  change ∑ y ∈ Finset.univ.filter P, g y = _
  rw [h, Finset.sum_singleton]

theorem coe_eq_univ {els : List α} (hn : els.Nodup) (hc : ∀ x, x ∈ els) :
    (els : Multiset α) = (Finset.univ : Finset α).val :=
  (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hn) Finset.univ.nodup).mpr
    fun x => iff_of_true (Multiset.mem_coe.mpr (hc x)) (Finset.mem_univ x)

end Count

theorem sum_testBit {n M : ℕ} (h : n < 2 ^ M) :
    ∑ a ∈ (Finset.univ : Finset (Fin M)).filter (fun a : Fin M => n.testBit (a : ℕ) = true),
      2 ^ (a : ℕ) = n := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k => if n.testBit k = true then 2 ^ k else 0),
    ← Finset.sum_filter]
  have hs : (Finset.range M).filter (fun k => n.testBit k = true) = n.bitIndices.toFinset := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    constructor
    · exact And.right
    · intro hk
      refine ⟨?_, hk⟩
      by_contra hMk
      have : n < 2 ^ k := h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_eq_false_of_lt this] at hk
      exact Bool.false_ne_true hk
  rw [hs, List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]

theorem lt_two_pow_of_bitLen_le {n M : ℕ} (h : bitLen n ≤ M) : n < 2 ^ M :=
  (Nat.lt_pow_succ_log_self (by norm_num) n).trans_le (Nat.pow_le_pow_right (by norm_num) h)

section ReadEnc

variable (i : Instance)

/-- The position `k`. -/
def mkPos (k : ℕ) (h : k < numPos i) : Univ i := ⟨.pos k, (mem_elems i _).mpr h⟩
/-- The element named `n`. -/
def mkNm (n : ℕ) (h : n ∈ allNums i) : Univ i := ⟨.nm n, (mem_elems i _).mpr h⟩
/-- The example of index `j`. -/
def mkEx (j : ℕ) (h : j < (exList i).length) : Univ i := ⟨.ex j, (mem_elems i _).mpr h⟩
/-- The atom or fact of index `t`. -/
def mkFact (t : ℕ) (h : t < (factPairs i).length) : Univ i := ⟨.fact t, (mem_elems i _).mpr h⟩

theorem eq_mkPos {y : Univ i} {k : ℕ} (h : y.1 = .pos k) : ∃ hk, y = mkPos i k hk :=
  ⟨by have := (mem_elems i _).mp y.2; rwa [h] at this, Subtype.ext h⟩

theorem eq_mkNm {y : Univ i} {n : ℕ} (h : y.1 = .nm n) : ∃ hn, y = mkNm i n hn :=
  ⟨by have := (mem_elems i _).mp y.2; rwa [h] at this, Subtype.ext h⟩

theorem eq_mkEx {y : Univ i} {j : ℕ} (h : y.1 = .ex j) : ∃ hj, y = mkEx i j hj :=
  ⟨by have := (mem_elems i _).mp y.2; rwa [h] at this, Subtype.ext h⟩

theorem eq_mkFact {y : Univ i} {t : ℕ} (h : y.1 = .fact t) : ∃ ht, y = mkFact i t ht :=
  ⟨by have := (mem_elems i _).mp y.2; rwa [h] at this, Subtype.ext h⟩

/-- The multiset of all elements of the encoding of `i`. -/
abbrev UE : Multiset (Univ i) := (Finset.univ : Finset (Univ i)).val

theorem rank_mkPos (k : ℕ) (hk : k < numPos i) : rank (encRel i) (UE i) (mkPos i k hk) = k := by
  unfold rank
  rw [card_filter_eq (m := k) _ (fun _ => True) (fun a => mkPos i a (a.2.trans hk))
    (fun a b h => Fin.ext (by simpa [mkPos] using congrArg Subtype.val h))]
  · simp
  · intro y
    dsimp only
    rw [encRel2, relE_lt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mkPos, true_and]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      cases hb
      exact ⟨⟨a, hab⟩, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, k, rfl, rfl, a.2⟩

theorem nameOf_mkNm (n : ℕ) (hn : n ∈ allNums i) : nameOf (encRel i) (UE i) (mkNm i n hn) = n := by
  unfold nameOf
  rw [sum_filter_eq (m := numPos i) _ (fun a => n.testBit a = true) (fun a => mkPos i a a.2)
    (fun a b h => Fin.ext (by simpa [mkPos] using congrArg Subtype.val h))]
  · simp only [rank_mkPos]
    exact sum_testBit (lt_two_pow_of_bitLen_le (bitLen_le_numPos i hn))
  · intro y
    dsimp only
    rw [encRel2, relE_bit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mkNm]
    constructor
    · rintro ⟨n', k, hn', hk, hb⟩
      cases hn'
      obtain ⟨hk', rfl⟩ := eq_mkPos i hk
      exact ⟨⟨k, hk'⟩, hb, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨n, a, rfl, rfl, ha⟩

theorem factAt_eq {t : ℕ} (ht : t < (factPairs i).length) : factAt i t = (factPairs i)[t] := by
  simp [factAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem rel_factAt_mem {t : ℕ} (ht : t < (factPairs i).length) :
    (factAt i t).2.rel ∈ allNums i :=
  rel_mem_allNums i (exAt_mem i (factAt_spec i ht).1) (factAt_spec i ht).2

theorem args_factAt_mem {t : ℕ} (ht : t < (factPairs i).length) {n : ℕ}
    (hn : n ∈ (factAt i t).2.args) : n ∈ allNums i :=
  arg_mem_allNums i (exAt_mem i (factAt_spec i ht).1) (factAt_spec i ht).2 hn

theorem symName_mkFact (t : ℕ) (ht : t < (factPairs i).length) :
    symName (encRel i) (UE i) (mkFact i t ht) = (factAt i t).2.rel := by
  unfold symName
  rw [sum_filter_single _ (mkNm i _ (rel_factAt_mem i ht)), nameOf_mkNm]
  intro y
  dsimp only
  rw [encRel2, relE_sym]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mkFact, mkNm, Elem.fact.injEq]
  constructor
  · rintro ⟨t', n, rfl, hy, rfl⟩
    exact Subtype.ext hy
  · rintro rfl
    exact ⟨t, _, rfl, rfl, rfl⟩

theorem tRead_of (T : Univ i → Univ i → Bool) (l : List ℕ) (hl : ∀ n ∈ l, n ∈ allNums i)
    (hlen : l.length ≤ numPos i)
    (hT : ∀ p x, T p x = true ↔ ∃ k n, p.1 = .pos k ∧ x.1 = .nm n ∧ l[k]? = some n) :
    tRead (encRel i) (UE i) T = l := by
  have hlen' : tLen (UE i) T = l.length := by
    unfold tLen
    rw [card_filter_eq (m := l.length) _ (fun _ => True)
      (fun a => mkPos i a (a.2.trans_le hlen))
      (fun a b h => Fin.ext (by simpa [mkPos] using congrArg Subtype.val h))]
    · simp
    · intro p
      rw [mAny_iff]
      simp only [Finset.mem_val, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨k, n, hp, -, hk⟩ := (hT p x).mp hx
        obtain ⟨-, rfl⟩ := eq_mkPos i hp
        exact ⟨⟨k, (List.getElem?_eq_some_iff.mp hk).1⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨mkNm i l[a] (hl _ (List.getElem_mem _)),
          (hT _ _).mpr ⟨a, _, rfl, rfl, List.getElem?_eq_getElem _⟩⟩
  have hat : ∀ k (hk : k < l.length), tAt (encRel i) (UE i) T k = l[k] := by
    intro k hk
    unfold tAt
    rw [sum_filter_single _ (mkNm i l[k] (hl _ (List.getElem_mem _))), nameOf_mkNm]
    intro y
    rw [mAny_iff]
    simp only [Finset.mem_val, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hrk, hT'⟩
      obtain ⟨k', n, hp, hy, hk'⟩ := (hT p y).mp hT'
      obtain ⟨hpk, rfl⟩ := eq_mkPos i hp
      rw [rank_mkPos] at hrk
      subst hrk
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hk'
      subst hk'
      exact Subtype.ext hy
    · rintro rfl
      exact ⟨mkPos i k (hk.trans_le hlen), rank_mkPos i _ _,
        (hT _ _).mpr ⟨k, _, rfl, rfl, List.getElem?_eq_getElem _⟩⟩
  unfold tRead
  apply List.ext_getElem
  · simp [hlen']
  · intro k h1 _
    simp only [List.getElem_map, List.getElem_range]
    exact hat k (by simpa [hlen'] using h1)

theorem atomOf_mkFact (t : ℕ) (ht : t < (factPairs i).length) :
    atomOf (encRel i) (UE i) (mkFact i t ht) = (factAt i t).2 := by
  unfold atomOf
  rw [symName_mkFact, tRead_of i _ (factAt i t).2.args (fun n hn => args_factAt_mem i ht hn)
    (args_length_le i (exAt_mem i (factAt_spec i ht).1) (factAt_spec i ht).2)]
  intro p x
  dsimp only
  rw [encRel3, relE_arg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mkFact, Elem.fact.injEq]
  constructor
  · rintro ⟨t', k, n, rfl, hp, hx, h⟩
    exact ⟨k, n, hp, hx, h⟩
  · rintro ⟨k, n, hp, hx, h⟩
    exact ⟨t, k, n, rfl, hp, hx, h⟩

theorem zero_lt_length_exList : 0 < (exList i).length := by simp [exList]

theorem exAt_zero : exAt i 0 = ⟨i.query.body, i.query.head⟩ := by simp [exAt, exList]

theorem mem_facts_exOf (els : List (Univ i)) (hc : ∀ x, x ∈ els) (j : ℕ)
    (hj : j < (exList i).length) (a : Atom) :
    a ∈ (els.filter fun f => encRel i cgFactOf ![f, mkEx i j hj]).map (atomOf (encRel i) (UE i))
      ↔ a ∈ (exAt i j).facts := by
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨f, ⟨-, hf⟩, rfl⟩
    rw [encRel2, relE_factOf] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mkEx, Elem.ex.injEq] at hf
    obtain ⟨t, j', hf, rfl, rfl⟩ := hf
    obtain ⟨ht, rfl⟩ := eq_mkFact i hf
    rw [atomOf_mkFact]
    exact (factAt_spec i ht).2
  · intro ha
    have hm : (j, a) ∈ factPairs i := (mem_factPairs i _).mpr ⟨_, getElem?_exList i hj, ha⟩
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hm
    have hft : factAt i t = (j, a) := by rw [factAt_eq i ht, hteq]
    refine ⟨mkFact i t ht, ⟨hc _, ?_⟩, by rw [atomOf_mkFact, hft]⟩
    rw [encRel2, relE_factOf]
    exact ⟨t, j, rfl, rfl, by rw [hft]⟩

theorem exOf_mkEx (els : List (Univ i)) (hc : ∀ x, x ∈ els) (j : ℕ)
    (hj : j < (exList i).length) :
    ExEq (exOf (encRel i) (UE i) els (mkEx i j hj)) (exAt i j) := by
  refine ⟨?_, mem_facts_exOf i els hc j hj⟩
  unfold exOf exRead
  dsimp only
  rw [tRead_of i _ (exAt i j).tuple (fun n hn => tuple_mem_allNums i (exAt_mem i hj) hn)
    (tuple_length_le i (exAt_mem i hj))]
  intro p x
  rw [encRel3, relE_tup]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mkEx, Elem.ex.injEq]
  constructor
  · rintro ⟨j', k, n, rfl, hp, hx, h⟩
    exact ⟨k, n, hp, hx, h⟩
  · rintro ⟨k, n, hp, hx, h⟩
    exact ⟨j, k, n, rfl, hp, hx, h⟩

theorem queryOf_enc (els : List (Univ i)) :
    queryOf (encRel i) (UE i) els =
      ⟨(exOf (encRel i) (UE i) els (mkEx i 0 (zero_lt_length_exList i))).tuple,
        (exOf (encRel i) (UE i) els (mkEx i 0 (zero_lt_length_exList i))).facts⟩ := by
  have hq : ∀ e : Univ i, encRel i cgQuery ![e] = true ↔ e = mkEx i 0 (zero_lt_length_exList i) := by
    intro e
    rw [encRel1, relE_query]
    simp only [Matrix.cons_val_zero, mkEx]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  have hF : (fun f => mAny (UE i) fun e => encRel i cgQuery ![e] && encRel i cgFactOf ![f, e]) =
      fun f => encRel i cgFactOf ![f, mkEx i 0 (zero_lt_length_exList i)] := by
    funext f
    rw [Bool.eq_iff_iff, mAny_iff]
    simp only [Finset.mem_val, Finset.mem_univ, true_and, Bool.and_eq_true, hq]
    exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  have hT : (fun p x => mAny (UE i) fun e => encRel i cgQuery ![e] && encRel i cgTup ![e, p, x]) =
      fun p x => encRel i cgTup ![mkEx i 0 (zero_lt_length_exList i), p, x] := by
    funext p x
    rw [Bool.eq_iff_iff, mAny_iff]
    simp only [Finset.mem_val, Finset.mem_univ, true_and, Bool.and_eq_true, hq]
    exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  simp only [queryOf, exOf, hF, hT]

theorem length_exList : (exList i).length = 1 + i.pos.length + i.neg.length := by
  simp [exList]; omega

theorem exAt_pos {m : ℕ} (hm : m < i.pos.length) : exAt i (m + 1) = i.pos[m] := by
  simp [exAt, exList, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]

theorem exAt_neg {m : ℕ} (hm : m < i.neg.length) :
    exAt i (i.pos.length + m + 1) = i.neg[m] := by
  simp [exAt, exList, List.getElem?_append_right, List.getElem?_eq_getElem hm]

theorem corr_pos (els : List (Univ i)) (hc : ∀ x, x ∈ els) :
    Corr ((els.filter fun e => encRel i cgPosEx ![e]).map (exOf (encRel i) (UE i) els)) i.pos := by
  constructor
  · intro d hd
    simp only [List.mem_map, List.mem_filter] at hd
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hd
    rw [encRel1, relE_posEx] at hy
    obtain ⟨j, hy, h1, h2⟩ := hy
    obtain ⟨hj, rfl⟩ := eq_mkEx i hy
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm : m < i.pos.length := by omega
    exact ⟨_, List.getElem_mem hm, exAt_pos i hm ▸ exOf_mkEx i els hc _ hj⟩
  · intro d hd
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
    have hj : m + 1 < (exList i).length := by rw [length_exList]; omega
    refine ⟨exOf (encRel i) (UE i) els (mkEx i (m + 1) hj), ?_,
      exAt_pos i hm ▸ exOf_mkEx i els hc _ hj⟩
    refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hc _, ?_⟩, rfl⟩
    rw [encRel1, relE_posEx]
    exact ⟨m + 1, rfl, by omega, by omega⟩

theorem corr_neg (els : List (Univ i)) (hc : ∀ x, x ∈ els) :
    Corr ((els.filter fun e => encRel i cgNegEx ![e]).map (exOf (encRel i) (UE i) els)) i.neg := by
  constructor
  · intro d hd
    simp only [List.mem_map, List.mem_filter] at hd
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hd
    rw [encRel1, relE_negEx] at hy
    obtain ⟨j, hy, h1⟩ := hy
    obtain ⟨hj, rfl⟩ := eq_mkEx i hy
    obtain ⟨m, rfl⟩ : ∃ m, j = i.pos.length + m + 1 := ⟨j - i.pos.length - 1, by omega⟩
    have hm : m < i.neg.length := by rw [length_exList] at hj; omega
    exact ⟨_, List.getElem_mem hm, exAt_neg i hm ▸ exOf_mkEx i els hc _ hj⟩
  · intro d hd
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
    have hj : i.pos.length + m + 1 < (exList i).length := by rw [length_exList]; omega
    refine ⟨exOf (encRel i) (UE i) els (mkEx i _ hj), ?_, exAt_neg i hm ▸ exOf_mkEx i els hc _ hj⟩
    refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hc _, ?_⟩, rfl⟩
    rw [encRel1, relE_negEx]
    exact ⟨_, rfl, by omega⟩

/-- Reading the encoding of `i` along any enumeration of its elements gives back
`i`, up to the order and multiplicity of list entries. -/
theorem build_enc (els : List (Univ i)) (hc : ∀ x, x ∈ els) :
    InstEq (build (encRel i) (UE i) els) i := by
  have h0 := exOf_mkEx i els hc 0 (zero_lt_length_exList i)
  rw [exAt_zero] at h0
  refine ⟨?_, fun a => ?_, corr_pos i els hc, corr_neg i els hc⟩
  · simp only [build, queryOf_enc]
    exact h0.1
  · simp only [build, queryOf_enc]
    exact h0.2 a

end ReadEnc

/-! ### Encoded instances are well-formed, and the encoding is faithful -/

section Faithful

variable (i : Instance)

theorem relMap1 {R : L.Relations 1} (a : encoding.Univ i) :
    RelMap R ![a] ↔ relE i R ![a.1] = true := by
  exact iff_of_eq (congrArg (· = true) (encRel1 i (a : Univ i)))

theorem relMap2 {R : L.Relations 2} (a b : encoding.Univ i) :
    RelMap R ![a, b] ↔ relE i R ![a.1, b.1] = true := by
  exact iff_of_eq (congrArg (· = true) (encRel2 i (a : Univ i) (b : Univ i)))

theorem relMap3 {R : L.Relations 3} (a b c : encoding.Univ i) :
    RelMap R ![a, b, c] ↔ relE i R ![a.1, b.1, c.1] = true := by
  exact iff_of_eq (congrArg (· = true) (encRel3 i (a : Univ i) (b : Univ i) (c : Univ i)))

theorem valid_of (x : encoding.Univ i) : Valid i x.1 := (mem_elems i _).mp x.2

theorem encoding_wf : wellFormed (encoding.Univ i) := by
  change encoding.Univ i ⊨ wfSentence
  rw [realize_wfSentence]
  simp only [WFProp, relMap1, relMap2, relMap3, relE_isPos, relE_query, relE_posEx, relE_negEx,
    relE_lt, relE_bit, relE_sym, relE_factOf, relE_arg, relE_tup, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨a, b, ha, hb, -⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro x ⟨a, b, ha, hb, hab⟩
    rw [ha] at hb
    cases hb
    exact lt_irrefl _ hab
  · rintro x y z ⟨⟨a, b, ha, hb, hab⟩, ⟨b', c, hb', hc, hbc⟩⟩
    rw [hb] at hb'
    cases hb'
    exact ⟨a, c, ha, hc, hab.trans hbc⟩
  · rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inr (Or.inl ⟨a, b, ha, hb, h⟩)
    · exact Or.inl (Subtype.ext (ha.trans hb.symm))
    · exact Or.inr (Or.inr ⟨b, a, hb, ha, h⟩)
  · rintro x p ⟨n, k, -, hk, -⟩
    exact ⟨k, hk⟩
  · rintro f s t ⟨⟨t1, n1, hf1, hs, rfl⟩, ⟨t2, n2, hf2, ht, rfl⟩⟩
    rw [hf1] at hf2
    cases hf2
    exact Subtype.ext (hs.trans ht.symm)
  · rintro f e ⟨t, j, hf, -, -⟩
    obtain ⟨ht, rfl⟩ := eq_mkFact i hf
    exact ⟨mkNm i _ (rel_factAt_mem i ht), t, _, rfl, rfl, rfl⟩
  · rintro f p x ⟨t, k, n, -, hk, -, -⟩
    exact ⟨k, hk⟩
  · rintro f p x y ⟨⟨t1, k1, n1, hf1, hp1, hx, h1⟩, ⟨t2, k2, n2, hf2, hp2, hy, h2⟩⟩
    rw [hf1] at hf2
    cases hf2
    rw [hp1] at hp2
    cases hp2
    rw [h1] at h2
    cases h2
    exact Subtype.ext (hx.trans hy.symm)
  · rintro f p x q ⟨⟨t, k, n, hf, hp, -, h⟩, ⟨k', k2, hq, hp', hlt⟩⟩
    rw [hp] at hp'
    cases hp'
    obtain ⟨ht, rfl⟩ := eq_mkFact i hf
    have hk : k < (factAt i t).2.args.length := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨mkNm i _ (args_factAt_mem i ht (List.getElem_mem (hlt.trans hk))),
      t, k', _, rfl, hq, rfl, List.getElem?_eq_getElem _⟩
  · rintro e p x ⟨j, k, n, -, hk, -, -⟩
    exact ⟨k, hk⟩
  · rintro e p x y ⟨⟨j1, k1, n1, he1, hp1, hx, h1⟩, ⟨j2, k2, n2, he2, hp2, hy, h2⟩⟩
    rw [he1] at he2
    cases he2
    rw [hp1] at hp2
    cases hp2
    rw [h1] at h2
    cases h2
    exact Subtype.ext (hx.trans hy.symm)
  · rintro e p x q ⟨⟨j, k, n, he, hp, -, h⟩, ⟨k', k2, hq, hp', hlt⟩⟩
    rw [hp] at hp'
    cases hp'
    obtain ⟨hj, rfl⟩ := eq_mkEx i he
    have hk : k < (exAt i j).tuple.length := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨mkNm i _ (tuple_mem_allNums i (exAt_mem i hj) (List.getElem_mem (hlt.trans hk))),
      j, k', _, rfl, hq, rfl, List.getElem?_eq_getElem _⟩
  · exact ⟨mkEx i 0 (zero_lt_length_exList i), rfl, fun d hd => Subtype.ext hd⟩
  · rintro e
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h0, ⟨j, hj, h1, -⟩⟩
      rw [h0] at hj
      cases hj
      omega
    · rintro ⟨h0, ⟨j, hj, h1⟩⟩
      rw [h0] at hj
      cases hj
      omega
    · rintro ⟨⟨j, hj, -, h2⟩, ⟨j', hj', h3⟩⟩
      rw [hj] at hj'
      cases hj'
      omega

theorem classRel_encoding :
    (fun {n} R x => classRel (encoding.Univ i) (n := n) R x) =
      fun {n} R x => encRel i (n := n) R x := by
  funext n R x
  exact classRel_eq_of_iff R x Iff.rfl

theorem readWith_encoding {els : List (encoding.Univ i)} (hn : els.Nodup) (hc : ∀ x, x ∈ els) :
    InstEq (readWith (classRel (encoding.Univ i)) els) i := by
  rw [classRel_encoding]
  unfold readWith
  rw [coe_eq_univ hn hc]
  exact build_enc i els hc

end Faithful

/-- **The encoding is faithful** for the problem restricted to well-formed
structures. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro i
  rw [DecisionProblem.min_holds]
  constructor
  · intro hy
    refine ⟨encoding_wf i, Finset.univ.toList, Finset.nodup_toList _,
      fun x => Finset.mem_toList.mpr (Finset.mem_univ x), ?_⟩
    exact (readWith_encoding i (Finset.nodup_toList _)
      (fun x => Finset.mem_toList.mpr (Finset.mem_univ x))).symm.isYes hy
  · rintro ⟨-, els, hn, hc, hy⟩
    exact (readWith_encoding i hn hc).isYes hy

end Spec

/-- **Theorem 5.15, item 2, for generalizations**: ⪯^edit-dist-generalization-existence
is coNExpTime-complete. -/
def MainStatement : Prop :=
  DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
