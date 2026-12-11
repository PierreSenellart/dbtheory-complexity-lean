import Problem
import DescriptiveComplexity.LogSpace
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# The evaluation problem for PGQext, as a problem on finite structures

Corollary 6.4 of the paper (the evaluation problem for PGQext is NL-complete, in data
complexity), stated with the DescriptiveComplexity library.

An instance `(D, ā)` of `Problem.Instance` (a list of finite relations of lists of naturals,
and a candidate tuple) is encoded by a finite structure of the fixed vocabulary
`Language.pgqDb`, the same for every query. The universe has three sorts:

* one *value* element for each number occurring in `D` or in `ā`;
* `Problem.size x` *position* elements `0 < 1 < ⋯`, linearly ordered by `lt`; the position of
  rank `j` stands for the index `j` (of a bit, of a relation, of an entry of a tuple, of an
  entry of `ā`);
* one *tuple* element for each pair `(r, t)` with `t ∈ D[r]`.

A number is written in binary: `bit v p` holds when bit `rank p` of the number of `v` is `1`.
The number of relations of `D` is the number of positions marked by `rel`; `inRel t p` puts
the tuple `t` in the relation of index `rank p`; `entry t p v` says that the entry of index
`rank p` of `t` is `v`; `cand p v` says the same of `ā`.

`decodeWith` reads an instance back off any finite structure; `problem q` holds on a finite
structure when the instance it stands for is a yes-instance; `wfSentence q` cuts out the
structures that are well formed.
-/

namespace FirstOrder

namespace Language

/-- The relational vocabulary of evaluation instances `(D, ā)`. -/
fo_language pgqDb with pq where
  /-- `val v`: `v` is a value element. -/
  val : 1
  /-- `pos p`: `p` is a position element. -/
  pos : 1
  /-- `tup t`: `t` is a tuple element. -/
  tup : 1
  /-- `lt p p'`: `p` precedes `p'` in the order of positions. -/
  lt : 2
  /-- `bit v p`: bit `rank p` of the number written by the value `v` is `1`. -/
  bit : 2
  /-- `rel p`: the database has a relation of index `rank p`. -/
  rel : 1
  /-- `inRel t p`: the tuple `t` belongs to the relation of index `rank p`. -/
  inRel : 2
  /-- `entry t p v`: entry number `rank p` of the tuple `t` is `v`. -/
  entry : 3
  /-- `cand p v`: entry number `rank p` of the candidate tuple is `v`. -/
  cand : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary (the same for every query). -/
abbrev L (_q : Problem.Param) : Language := Language.pgqDb

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.pgqDb.IsRelational

/-! ### The encoder -/

/-- The numbers occurring in the tuples of a list of relations. -/
def dbVals : List (Finset (List ℕ)) → Finset ℕ
  | [] => ∅
  | R :: D => R.biUnion List.toFinset ∪ dbVals D

/-- The numbers occurring in an instance: in the database or in the candidate tuple. -/
def vals (x : Problem.Instance) : Finset ℕ := dbVals x.db ∪ x.tuple.toFinset

/-- Tuple elements: a relation index and a tuple of that relation. -/
abbrev Tups (x : Problem.Instance) : Type :=
  (r : Fin x.db.length) × {t : List ℕ // t ∈ x.db.get r}

/-- The universe of the encoding: value elements, `size x` positions, tuple elements. -/
abbrev Univ (x : Problem.Instance) : Type :=
  {v : ℕ // v ∈ vals x} ⊕ Fin (Problem.size x) ⊕ Tups x

/-- The relations of the encoding of an instance. -/
def relBool (x : Problem.Instance) : ∀ {n : ℕ}, Language.pgqDb.Relations n →
    (Fin n → Univ x) → Bool
  | _, .val, a => match a 0 with
    | .inl _ => true
    | _ => false
  | _, .pos, a => match a 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .tup, a => match a 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .lt, a => match a 0, a 1 with
    | .inr (.inl p), .inr (.inl p') => decide (p < p')
    | _, _ => false
  | _, .bit, a => match a 0, a 1 with
    | .inl v, .inr (.inl p) => v.1.testBit p.1
    | _, _ => false
  | _, .rel, a => match a 0 with
    | .inr (.inl p) => decide (p.1 < x.db.length)
    | _ => false
  | _, .inRel, a => match a 0, a 1 with
    | .inr (.inr t), .inr (.inl p) => decide (t.1.1 = p.1)
    | _, _ => false
  | _, .entry, a => match a 0, a 1, a 2 with
    | .inr (.inr t), .inr (.inl p), .inl v => decide (t.2.1[p.1]? = some v.1)
    | _, _, _ => false
  | _, .cand, a => match a 0, a 1 with
    | .inr (.inl p), .inl v => decide (x.tuple[p.1]? = some v.1)
    | _, _ => false

/-! ### The decoder -/

section Decode

variable {α : Type} [Fintype α] (rb : ∀ {n : ℕ}, Language.pgqDb.Relations n → (Fin n → α) → Bool)

/-- The rank of an element: the number of its `lt`-predecessors. -/
def rank (a : α) : ℕ := (Finset.univ.filter fun b => rb pqLt ![b, a] = true).card

/-- The number of an element: the sum of `2 ^ rank p` over its `bit`s `p`. -/
def value (v : α) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => rb pqBit ![v, p] = true), 2 ^ rank rb p

/-- The list described by a binary relation `E p v` ("entry number `rank p` is `v`"): its
length is the number of pairs in `E`, its entry `j` the sum of the numbers of the `v` with
`E p v` and `rank p = j`. -/
def readList (E : α → α → Bool) : List ℕ :=
  (List.range (Finset.univ.filter fun pv : α × α => E pv.1 pv.2 = true).card).map fun j =>
    ∑ pv ∈ Finset.univ.filter (fun pv : α × α => E pv.1 pv.2 = true ∧ rank rb pv.1 = j),
      value rb pv.2

/-- The relation of index `r`: the lists read off the tuples `t` with `inRel t p` and
`rank p = r`. -/
def readRel (r : ℕ) : Finset (List ℕ) :=
  (Finset.univ.filter fun tp : α × α => rb pqInRel ![tp.1, tp.2] = true ∧ rank rb tp.2 = r).image
    fun tp => readList rb fun p v => rb pqEntry ![tp.1, p, v]

/-- The instance read off a finite structure given by its relations: as many relations as
`rel` marks elements, and the candidate tuple read off `cand`. -/
def decodeWith : Problem.Instance where
  db := (List.range (Finset.univ.filter fun p => rb pqRel ![p] = true).card).map (readRel rb)
  tuple := readList rb fun p v => rb pqCand ![p, v]

end Decode


/-! ### Invariance of the decoder -/

section Invariance

open Finset

variable {α β : Type} [Fintype α] [Fintype β]

theorem sum_filter_equiv {M : Type} [AddCommMonoid M] (e : α ≃ β) {P : α → Prop}
    {P' : β → Prop} [DecidablePred P] [DecidablePred P'] {f : α → M} {f' : β → M}
    (hP : ∀ a, P' (e a) ↔ P a) (hf : ∀ a, P a → f' (e a) = f a) :
    ∑ b ∈ univ.filter P', f' b = ∑ a ∈ univ.filter P, f a := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
  by_cases h : P a
  · simp [h, (hP a).2 h, hf a h]
  · simp [h, mt (hP a).1 h]

theorem card_filter_equiv (e : α ≃ β) {P : α → Prop} {P' : β → Prop} [DecidablePred P]
    [DecidablePred P'] (hP : ∀ a, P' (e a) ↔ P a) :
    (univ.filter P').card = (univ.filter P).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones]
  exact sum_filter_equiv e hP fun _ _ => rfl

theorem image_filter_equiv {γ : Type} [DecidableEq γ] (e : α ≃ β) {P : α → Prop}
    {P' : β → Prop} [DecidablePred P] [DecidablePred P'] {g : α → γ} {g' : β → γ}
    (hP : ∀ a, P' (e a) ↔ P a) (hg : ∀ a, P a → g' (e a) = g a) :
    (univ.filter P').image g' = (univ.filter P).image g := by
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : P (e.symm b) := (hP _).1 (by simpa using hb)
    refine ⟨e.symm b, hb', ?_⟩
    rw [← hg _ hb']
    simp
  · rintro ⟨a, ha, rfl⟩
    exact ⟨e a, (hP a).2 ha, hg a ha⟩

variable (rb : ∀ {n : ℕ}, Language.pgqDb.Relations n → (Fin n → α) → Bool)
  (rb' : ∀ {n : ℕ}, Language.pgqDb.Relations n → (Fin n → β) → Bool) (e : α ≃ β)
  (h : ∀ {n : ℕ} (R : Language.pgqDb.Relations n) (x : Fin n → α), rb' R (e ∘ x) = rb R x)

omit [Fintype α] [Fintype β] in
include h in
theorem rb_equiv₁ (R : Language.pgqDb.Relations 1) (a : α) : rb' R ![e a] = rb R ![a] := by
  rw [← h]
  congr 1
  funext i
  fin_cases i
  rfl

omit [Fintype α] [Fintype β] in
include h in
theorem rb_equiv₂ (R : Language.pgqDb.Relations 2) (a b : α) :
    rb' R ![e a, e b] = rb R ![a, b] := by
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Fintype α] [Fintype β] in
include h in
theorem rb_equiv₃ (R : Language.pgqDb.Relations 3) (a b c : α) :
    rb' R ![e a, e b, e c] = rb R ![a, b, c] := by
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

include h in
theorem rank_equiv (a : α) : rank rb' (e a) = rank rb a :=
  card_filter_equiv e fun b => by beta_reduce; rw [rb_equiv₂ rb rb' e h]

include h in
theorem value_equiv (v : α) : value rb' (e v) = value rb v :=
  sum_filter_equiv e (fun p => by beta_reduce; rw [rb_equiv₂ rb rb' e h])
    fun p _ => by rw [rank_equiv rb rb' e h]

include h in
theorem readList_equiv (E : α → α → Bool) (E' : β → β → Bool)
    (hE : ∀ p v, E' (e p) (e v) = E p v) : readList rb' E' = readList rb E := by
  unfold readList
  have hc := card_filter_equiv (e.prodCongr e) (P := fun pv : α × α => E pv.1 pv.2 = true)
    (P' := fun pv : β × β => E' pv.1 pv.2 = true) fun pv => by simp [hE]
  rw [hc]
  congr 1
  funext j
  exact sum_filter_equiv (e.prodCongr e) (fun pv => by simp [hE, rank_equiv rb rb' e h])
    fun pv _ => by simp [value_equiv rb rb' e h]

include h in
theorem readRel_equiv (r : ℕ) : readRel rb' r = readRel rb r :=
  image_filter_equiv (e.prodCongr e) (fun tp => by simp [rb_equiv₂ rb rb' e h, rank_equiv rb rb' e h])
    fun tp _ => readList_equiv rb rb' e h _ _ fun p v => by
      simp [rb_equiv₃ rb rb' e h]

include h in
theorem decodeWith_equiv : decodeWith rb' = decodeWith rb := by
  unfold decodeWith
  have hc := card_filter_equiv e (P := fun p => rb pqRel ![p] = true)
    (P' := fun p => rb' pqRel ![p] = true) fun p => by rw [rb_equiv₁ rb rb' e h]
  rw [hc]
  congr 1
  · congr 1
    funext r
    exact readRel_equiv rb rb' e h r
  · exact readList_equiv rb rb' e h _ _ fun p v => rb_equiv₂ rb rb' e h _ p v

end Invariance


/-! ### Size facts -/

section Size

open Problem

theorem bitLength_pos (v : ℕ) : 1 ≤ bitLength v := by simp [bitLength]

theorem lt_two_pow_bitLength (v : ℕ) : v < 2 ^ bitLength v := Nat.lt_log2_self

theorem length_lt_tupleSize (t : List ℕ) : t.length < tupleSize t := by
  have : t.length ≤ (t.map bitLength).sum := by
    simpa using List.length_le_sum_of_one_le (t.map bitLength)
      (by simp only [List.mem_map]; rintro _ ⟨v, _, rfl⟩; exact bitLength_pos v)
  unfold tupleSize; omega

theorem bitLength_lt_tupleSize {t : List ℕ} {v : ℕ} (h : v ∈ t) : bitLength v < tupleSize t := by
  have : bitLength v ≤ (t.map bitLength).sum := List.le_sum_of_mem (List.mem_map_of_mem h)
  unfold tupleSize; omega

/-- The size of the database part of an instance. -/
def dbSize (D : List (Finset (List ℕ))) : ℕ := (D.map fun R => 1 + ∑ t ∈ R, tupleSize t).sum

theorem size_eq (x : Instance) : size x = dbSize x.db + tupleSize x.tuple := rfl

theorem length_le_dbSize (D : List (Finset (List ℕ))) : D.length ≤ dbSize D := by
  induction D with
  | nil => simp [dbSize]
  | cons R D ih => simp only [dbSize, List.map_cons, List.sum_cons, List.length_cons] at *; omega

theorem tupleSize_lt_dbSize {D : List (Finset (List ℕ))} {R : Finset (List ℕ)} {t : List ℕ}
    (hR : R ∈ D) (ht : t ∈ R) : tupleSize t < dbSize D := by
  have h1 : tupleSize t ≤ ∑ t ∈ R, tupleSize t := Finset.single_le_sum (by simp) ht
  have h2 : 1 + ∑ t ∈ R, tupleSize t ≤ dbSize D :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun R => 1 + ∑ t ∈ R, tupleSize t) hR)
  omega

theorem mem_dbVals {D : List (Finset (List ℕ))} {v : ℕ} :
    v ∈ dbVals D ↔ ∃ R ∈ D, ∃ t ∈ R, v ∈ t := by
  induction D with
  | nil => simp [dbVals]
  | cons R D ih => simp [dbVals, ih]

theorem card_dbVals_le (D : List (Finset (List ℕ))) : (dbVals D).card ≤ dbSize D := by
  induction D with
  | nil => simp [dbVals, dbSize]
  | cons R D ih =>
    have h1 : (R.biUnion List.toFinset).card ≤ ∑ t ∈ R, tupleSize t :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
        (List.toFinset_card_le t).trans (length_lt_tupleSize t).le)
    have h2 := Finset.card_union_le (R.biUnion List.toFinset) (dbVals D)
    simp only [dbVals, dbSize, List.map_cons, List.sum_cons] at *
    omega

theorem card_vals_le (x : Instance) : (vals x).card ≤ size x := by
  have h1 := card_dbVals_le x.db
  have h2 := Finset.card_union_le (dbVals x.db) x.tuple.toFinset
  have h3 := (List.toFinset_card_le x.tuple).trans (length_lt_tupleSize x.tuple).le
  rw [size_eq]; unfold vals; omega

theorem lt_two_pow_size {x : Instance} {v : ℕ} (hv : v ∈ vals x) : v < 2 ^ size x := by
  refine (lt_two_pow_bitLength v).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [size_eq]
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨R, hR, t, ht, hvt⟩ := mem_dbVals.mp h
    have := bitLength_lt_tupleSize hvt
    have := tupleSize_lt_dbSize hR ht
    omega
  · have := bitLength_lt_tupleSize (List.mem_toFinset.mp h)
    omega

theorem db_length_le (x : Instance) : x.db.length ≤ size x := by
  have := length_le_dbSize x.db; rw [size_eq]; omega

theorem tuple_length_le (x : Instance) : x.tuple.length ≤ size x := by
  have := length_lt_tupleSize x.tuple; rw [size_eq]; omega

theorem length_le_of_mem_db {x : Instance} {R : Finset (List ℕ)} {t : List ℕ} (hR : R ∈ x.db)
    (ht : t ∈ R) : t.length ≤ size x := by
  have := length_lt_tupleSize t; have := tupleSize_lt_dbSize hR ht; rw [size_eq]; omega

theorem card_tups_le (x : Instance) : Fintype.card (Tups x) ≤ size x := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  have h : ∑ r : Fin x.db.length, (x.db.get r).card ≤ dbSize x.db := by
    unfold dbSize
    rw [← Fin.sum_univ_fun_getElem x.db (fun R => 1 + ∑ t ∈ R, tupleSize t)]
    refine Finset.sum_le_sum fun r _ => ?_
    have : (x.db.get r).card ≤ ∑ t ∈ x.db.get r, tupleSize t := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun t _ => (Nat.zero_lt_of_lt (length_lt_tupleSize t))
    simp only [List.get_eq_getElem] at *
    omega
  rw [size_eq]; omega

end Size

/-! ### Decoding an encoded instance -/

section Roundtrip

open Finset

theorem bitsum (k v : ℕ) (h : v < 2 ^ k) :
    ∑ j ∈ range k, (if v.testBit j then 2 ^ j else 0) = v := by
  induction k generalizing v with
  | zero => simp at h; simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have h2 : v / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact h)
    have e : ∀ j, (if v.testBit (j + 1) then 2 ^ (j + 1) else 0) =
        2 * (if (v / 2).testBit j then 2 ^ j else 0) := by
      intro j; rw [Nat.testBit_add_one]; split_ifs <;> ring
    simp only [e, ← Finset.mul_sum, ih _ h2, Nat.testBit_zero, pow_zero]
    simp only [decide_eq_true_eq]
    split_ifs with h0 <;> omega

theorem sum_range_lt (P m : ℕ) : ∑ j ∈ range P, (if j < m then 1 else 0) = min P m := by
  induction P with
  | zero => simp
  | succ P ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

variable (x : Problem.Instance)

theorem sum_univ_enc {M : Type} [AddCommMonoid M] (f : Univ x → M) :
    ∑ a, f a = ∑ v, f (Sum.inl v) + (∑ p, f (Sum.inr (Sum.inl p)) + ∑ t, f (Sum.inr (Sum.inr t))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

theorem sum_fin_lt (P m : ℕ) (h : m ≤ P) : ∑ p : Fin P, (if p.1 < m then 1 else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then 1 else 0), sum_range_lt]; omega

theorem sum_vals_ite {M : Type} [AddCommMonoid M] (o : Option ℕ) (ho : ∀ w, o = some w → w ∈ vals x)
    (f : ℕ → M) : ∑ v : {v // v ∈ vals x}, (if o = some v.1 then f v.1 else 0) = o.elim 0 f := by
  cases o with
  | none => simp
  | some w =>
    rw [Fintype.sum_eq_single ⟨w, ho w rfl⟩]
    · simp
    · intro v hv
      have : ¬ (some w = some v.1) := fun h => hv (Subtype.ext (Option.some_inj.mp h).symm)
      simp [this]

theorem rank_enc (p : Fin (Problem.size x)) : rank (relBool x) (Sum.inr (Sum.inl p)) = p.1 := by
  unfold rank
  rw [Finset.card_filter, sum_univ_enc]
  simp [relBool]
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

theorem value_enc (v : {v // v ∈ vals x}) : value (relBool x) (Sum.inl v) = v.1 := by
  unfold value
  rw [Finset.sum_filter, sum_univ_enc]
  simp [relBool, rank_enc]
  rw [Fin.sum_univ_eq_sum_range (fun j => if v.1.testBit j then 2 ^ j else 0)]
  exact bitsum _ _ (lt_two_pow_size v.2)

/-- The relation `E p v` of the encoding describing a list `l`. -/
def listRel (l : List ℕ) : Univ x → Univ x → Bool
  | .inr (.inl p), .inl v => decide (l[p.1]? = some v.1)
  | _, _ => false

theorem sum_listRel {M : Type} [AddCommMonoid M] (l : List ℕ) (F : Univ x → Univ x → M) :
    ∑ a, ∑ b, (if listRel x l a b = true then F a b else 0) =
      ∑ p : Fin (Problem.size x), ∑ v : {v // v ∈ vals x},
        (if l[p.1]? = some v.1 then F (Sum.inr (Sum.inl p)) (Sum.inl v) else 0) := by
  simp only [sum_univ_enc, listRel, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
    add_zero, zero_add, decide_eq_true_eq]

theorem readList_enc (l : List ℕ) (hl : ∀ w ∈ l, w ∈ vals x) (hlen : l.length ≤ Problem.size x) :
    readList (relBool x) (listRel x l) = l := by
  have hmem : ∀ (p : ℕ) w, l[p]? = some w → w ∈ vals x := fun p w h => hl w (List.mem_of_getElem? h)
  have hcount : (Finset.univ.filter fun pv : Univ x × Univ x =>
      listRel x l pv.1 pv.2 = true).card = l.length := by
    rw [Finset.card_filter, Fintype.sum_prod_type, sum_listRel]
    rw [← sum_fin_lt _ _ hlen]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_vals_ite x _ (hmem p.1) (fun _ => 1)]
    rcases lt_or_ge p.1 l.length with h | h
    · simp [h]
    · simp [Nat.not_lt.mpr h]
  apply List.ext_getElem
  · simp [readList, hcount]
  intro j hj _
  have hjl : j < l.length := by simpa [readList, hcount] using hj
  simp only [readList, List.getElem_map, List.getElem_range]
  rw [Finset.sum_filter]
  simp only [ite_and]
  rw [Fintype.sum_prod_type, sum_listRel]
  simp only [rank_enc, value_enc]
  rw [Fintype.sum_eq_single ⟨j, lt_of_lt_of_le hjl hlen⟩]
  · simp only [ite_true]
    rw [sum_vals_ite x _ (hmem _) (fun w => w)]
    simp [List.getElem?_eq_getElem hjl]
  · intro p hp
    have : p.1 ≠ j := fun h => hp (Fin.ext h)
    simp [this]

theorem entry_eq_listRel (t : Tups x) :
    (fun p v => relBool x pqEntry ![Sum.inr (Sum.inr t), p, v]) = listRel x t.2.1 := by
  funext p v
  rcases p with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp [relBool, listRel]

theorem cand_eq_listRel : (fun p v => relBool x pqCand ![p, v]) = listRel x x.tuple := by
  funext p v
  rcases p with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp [relBool, listRel]

theorem mem_vals_of_tups (t : Tups x) : ∀ w ∈ t.2.1, w ∈ vals x := fun _ hw =>
  Finset.mem_union_left _ (mem_dbVals.mpr ⟨_, List.get_mem x.db t.1, t.2.1, t.2.2, hw⟩)

theorem readRel_enc (r : ℕ) (hr : r < x.db.length) : readRel (relBool x) r = x.db[r] := by
  ext b
  simp only [readRel, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, c, ⟨h1, h2⟩, h3⟩
    rcases a with _ | _ | t <;> rcases c with _ | p | _ <;> simp [relBool] at h1
    rw [rank_enc] at h2
    rw [entry_eq_listRel, readList_enc x _ (mem_vals_of_tups x t)
      (length_le_of_mem_db (List.get_mem x.db t.1) t.2.2)] at h3
    subst h3
    obtain ⟨⟨r', hr'⟩, tl, htl⟩ := t
    simp only at h1 ⊢
    subst h1 h2
    simpa using htl
  · intro hb
    have hb' : b ∈ x.db.get ⟨r, hr⟩ := by simpa using hb
    refine ⟨Sum.inr (Sum.inr ⟨⟨r, hr⟩, ⟨b, hb'⟩⟩),
      Sum.inr (Sum.inl ⟨r, lt_of_lt_of_le hr (db_length_le x)⟩), ⟨by simp [relBool], ?_⟩, ?_⟩
    · rw [rank_enc]
    · rw [entry_eq_listRel, readList_enc x _ (mem_vals_of_tups x _)
        (length_le_of_mem_db (List.get_mem x.db _) hb')]

theorem decode_enc : decodeWith (relBool x) = x := by
  have hlen : (Finset.univ.filter fun p : Univ x => relBool x pqRel ![p] = true).card =
      x.db.length := by
    rw [Finset.card_filter, sum_univ_enc]
    simp only [relBool, Matrix.cons_val_zero, Bool.false_eq_true, ite_false,
      Finset.sum_const_zero, zero_add, add_zero, decide_eq_true_eq]
    exact sum_fin_lt _ _ (db_length_le x)
  have hdb : (List.range (Finset.univ.filter fun p : Univ x => relBool x pqRel ![p] = true).card).map
      (readRel (relBool x)) = x.db := by
    apply List.ext_getElem
    · simp [hlen]
    intro r hr _
    have hr' : r < x.db.length := by simpa [hlen] using hr
    simp only [List.getElem_map, List.getElem_range]
    exact readRel_enc x r hr'
  have htup : readList (relBool x) (fun p v => relBool x pqCand ![p, v]) = x.tuple := by
    rw [cand_eq_listRel]
    exact readList_enc x _ (fun w hw => Finset.mem_union_right _ (List.mem_toFinset.mpr hw))
      (tuple_length_le x)
  unfold decodeWith
  rw [hdb, htup]

end Roundtrip

/-! ### Well-formedness -/

/-- Every element has exactly one sort: value, position or tuple. -/
noncomputable def wfSorts : Language.pgqDb.Sentence :=
  fo% ∀ x, (pqVal(x) ∨ pqPos(x) ∨ pqTup(x)) ∧ ¬ (pqVal(x) ∧ pqPos(x)) ∧
    ¬ (pqVal(x) ∧ pqTup(x)) ∧ ¬ (pqPos(x) ∧ pqTup(x))

/-- `lt` is a strict linear order on the positions. -/
noncomputable def wfOrder : Language.pgqDb.Sentence :=
  fo% (∀ x y, pqLt(x, y) → pqPos(x) ∧ pqPos(y)) ∧ (∀ x, ¬ pqLt(x, x)) ∧
    (∀ x y z, pqLt(x, y) ∧ pqLt(y, z) → pqLt(x, z)) ∧
    (∀ x y, pqPos(x) ∧ pqPos(y) → x ≐ y ∨ pqLt(x, y) ∨ pqLt(y, x))

/-- `bit` relates values to positions, and distinct values have distinct bits. -/
noncomputable def wfBits : Language.pgqDb.Sentence :=
  fo% (∀ v p, pqBit(v, p) → pqVal(v) ∧ pqPos(p)) ∧
    (∀ v w, pqVal(v) ∧ pqVal(w) ∧ (∀ p, pqBit(v, p) ↔ pqBit(w, p)) → v ≐ w)

/-- `rel` marks an initial segment of the positions. -/
noncomputable def wfRels : Language.pgqDb.Sentence :=
  fo% (∀ p, pqRel(p) → pqPos(p)) ∧ (∀ p q, pqRel(p) ∧ pqLt(q, p) → pqRel(q))

/-- Every tuple belongs to exactly one relation, and distinct tuples differ in their
relation or in their entries. -/
noncomputable def wfTuples : Language.pgqDb.Sentence :=
  fo% (∀ t p, pqInRel(t, p) → pqTup(t) ∧ pqRel(p)) ∧ (∀ t, pqTup(t) → ∃ p, pqInRel(t, p)) ∧
    (∀ t p q, pqInRel(t, p) ∧ pqInRel(t, q) → p ≐ q) ∧
    (∀ t u, pqTup(t) ∧ pqTup(u) ∧ (∀ p, pqInRel(t, p) ↔ pqInRel(u, p)) ∧
      (∀ p v, pqEntry(t, p, v) ↔ pqEntry(u, p, v)) → t ≐ u)

/-- The entries of a tuple: at most one value per position, on an initial segment of the
positions. -/
noncomputable def wfEntries : Language.pgqDb.Sentence :=
  fo% (∀ t p v, pqEntry(t, p, v) → pqTup(t) ∧ pqPos(p) ∧ pqVal(v)) ∧
    (∀ t p v w, pqEntry(t, p, v) ∧ pqEntry(t, p, w) → v ≐ w) ∧
    (∀ t p v q, pqEntry(t, p, v) ∧ pqLt(q, p) → ∃ w, pqEntry(t, q, w))

/-- The entries of the candidate tuple: at most one value per position, on an initial
segment of the positions. -/
noncomputable def wfCand : Language.pgqDb.Sentence :=
  fo% (∀ p v, pqCand(p, v) → pqPos(p) ∧ pqVal(v)) ∧
    (∀ p v w, pqCand(p, v) ∧ pqCand(p, w) → v ≐ w) ∧
    (∀ p v q, pqCand(p, v) ∧ pqLt(q, p) → ∃ w, pqCand(q, w))

/-! ### The encoding -/

/-- The encoding of instances (the same for every query). -/
def enc : Encoding Language.pgqDb Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R a := relBool x R a
  card_le := Encoding.linear_bound (c := 3) fun x => by
    have h1 := card_vals_le x
    have h2 := card_tups_le x
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun x => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega

section WF

variable (x : Problem.Instance)


/-- The structure of the encoding of `x`, on `Univ x`. -/
instance univStr : Language.pgqDb.Structure (Univ x) where
  funMap f := isEmptyElim f
  RelMap R a := relBool x R a = true

@[simp] theorem relMap_univ {n : ℕ} (R : Language.pgqDb.Relations n) (a : Fin n → Univ x) :
    RelMap R a ↔ relBool x R a = true := Iff.rfl

/-- Unfold the realization of a well-formedness sentence. -/
local macro "wf_unfold" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, relMap_univ])

theorem enc_wfSorts : Univ x ⊨ wfSorts := by
  simp only [wfSorts]; wf_unfold
  intro i
  rcases i 0 with _ | _ | _ <;> simp [relBool]

theorem enc_wfOrder : Univ x ⊨ wfOrder := by
  simp only [wfOrder]; wf_unfold
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> simp [relBool]
  · rcases i 0 with _ | _ | _ <;> simp [relBool]
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;>
      rcases i 2 with _ | _ | _ <;> simp [relBool]
    exact lt_trans
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> simp [relBool]
    omega

theorem enc_wfBits : Univ x ⊨ wfBits := by
  simp only [wfBits]; wf_unfold
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> simp [relBool]
  · rcases i 0 with v | _ | _ <;> rcases i 1 with w | _ | _ <;> simp [relBool]
    intro hb
    apply Subtype.ext
    apply Nat.eq_of_testBit_eq
    intro j
    rcases lt_or_ge j (Problem.size x) with hj | hj
    · have := hb (fun _ => Sum.inr (Sum.inl ⟨j, hj⟩))
      simpa [relBool] using this
    · have hv := lt_of_lt_of_le (lt_two_pow_size v.2) (Nat.pow_le_pow_right (by norm_num) hj)
      have hw := lt_of_lt_of_le (lt_two_pow_size w.2) (Nat.pow_le_pow_right (by norm_num) hj)
      rw [Nat.testBit_lt_two_pow hv, Nat.testBit_lt_two_pow hw]

theorem enc_wfRels : Univ x ⊨ wfRels := by
  simp only [wfRels]; wf_unfold
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i 0 with _ | _ | _ <;> simp [relBool]
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> simp [relBool]
    omega

theorem enc_wfTuples : Univ x ⊨ wfTuples := by
  simp only [wfTuples]; wf_unfold
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i 0 with _ | _ | t <;> rcases i 1 with _ | _ | _ <;> simp [relBool]
    have := t.1.2
    omega
  · rcases i 0 with _ | _ | t <;> simp [relBool]
    exact ⟨fun _ => Sum.inr (Sum.inl ⟨t.1.1, lt_of_lt_of_le t.1.2 (db_length_le x)⟩),
      by simp⟩
  · rcases i 0 with _ | _ | t <;> rcases i 1 with _ | _ | _ <;> rcases i 2 with _ | _ | _ <;>
      simp [relBool]
    intro h1 h2
    exact Fin.ext (h1.symm.trans h2)
  · rcases i 0 with _ | _ | ⟨⟨r, hr⟩, l, hl⟩ <;> rcases i 1 with _ | _ | ⟨⟨r', hr'⟩, l', hl'⟩ <;>
      simp [relBool]
    intro hrel hent
    have hrr : r' = r := by
      have := hrel (fun _ => Sum.inr (Sum.inl ⟨r, lt_of_lt_of_le hr (db_length_le x)⟩))
      simpa [relBool] using this
    subst hrr
    have hl1 : l.length ≤ Problem.size x := length_le_of_mem_db (List.get_mem x.db _) hl
    have hl2 : l'.length ≤ Problem.size x := length_le_of_mem_db (List.get_mem x.db _) hl'
    have key : ∀ (n : Fin (Problem.size x)) (w : {v // v ∈ vals x}),
        l[n.1]? = some w.1 ↔ l'[n.1]? = some w.1 := fun n w => by
      have := hent (fun k => if k = 0 then Sum.inr (Sum.inl n) else Sum.inl w)
      simpa [relBool] using this
    have hv : ∀ (k : Fin x.db.length) (l₀ : List ℕ), l₀ ∈ x.db.get k →
        ∀ n w, l₀[n]? = some w → w ∈ vals x :=
      fun k l₀ h₀ n w hw => mem_vals_of_tups x ⟨k, l₀, h₀⟩ w (List.mem_of_getElem? hw)
    have heq : l = l' := by
      apply List.ext_getElem?
      intro n
      rcases lt_or_ge n (Problem.size x) with hn | hn
      · rcases h : l[n]? with _ | w
        · rcases h' : l'[n]? with _ | w'
          · rfl
          · have := (key ⟨n, hn⟩ ⟨w', hv _ l' hl' n w' h'⟩).mpr h'
            simp_all
        · exact ((key ⟨n, hn⟩ ⟨w, hv _ l hl n w h⟩).mp h).symm
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst heq
    exact ⟨rfl, HEq.rfl⟩

theorem enc_wfEntries : Univ x ⊨ wfEntries := by
  simp only [wfEntries]; wf_unfold
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> rcases i 2 with _ | _ | _ <;>
      simp [relBool]
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> rcases i 2 with _ | _ | _ <;>
      rcases i 3 with _ | _ | _ <;> simp [relBool]
    intro h1 h2
    exact Subtype.ext (Option.some_inj.mp (h1.symm.trans h2))
  · rcases i 0 with _ | _ | t <;> rcases i 1 with _ | p | _ <;> rcases i 2 with v | _ | _ <;>
      rcases i 3 with _ | q | _ <;> simp [relBool]
    intro h1 h2
    have hp : p.1 < t.2.1.length := (List.getElem?_eq_some_iff.mp h1).1
    have hq : q.1 < t.2.1.length := lt_trans h2 hp
    exact ⟨fun _ => Sum.inl ⟨t.2.1[q.1], mem_vals_of_tups x t _ (List.getElem_mem hq)⟩,
      by simp [hq]⟩

theorem enc_wfCand : Univ x ⊨ wfCand := by
  simp only [wfCand]; wf_unfold
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> simp [relBool]
  · rcases i 0 with _ | _ | _ <;> rcases i 1 with _ | _ | _ <;> rcases i 2 with _ | _ | _ <;>
      simp [relBool]
    intro h1 h2
    exact Subtype.ext (Option.some_inj.mp (h1.symm.trans h2))
  · rcases i 0 with _ | p | _ <;> rcases i 1 with v | _ | _ <;> rcases i 2 with _ | q | _ <;>
      simp [relBool]
    intro h1 h2
    have hp : p.1 < x.tuple.length := (List.getElem?_eq_some_iff.mp h1).1
    have hq : q.1 < x.tuple.length := lt_trans h2 hp
    exact ⟨fun _ => Sum.inl ⟨x.tuple[q.1],
      Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hq))⟩,
      by simp [hq]⟩

end WF

/-! ### The required declarations -/

/-- The well-formedness sentence: the conjunction of the clauses above. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfSorts ⊓ wfOrder ⊓ wfBits ⊓ wfRels ⊓ wfTuples ⊓ wfEntries ⊓ wfCand

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The instance a finite structure stands for: `decodeWith`, with the relations decided
classically. -/
noncomputable def decodeStr (A : Type) [Language.pgqDb.Structure A] [Fintype A] :
    Problem.Instance :=
  decodeWith (α := A) fun R a => @decide (RelMap R a) (Classical.propDecidable _)

theorem decodeStr_eq {A : Type} [Language.pgqDb.Structure A] (instA inst : Fintype A)
    (rb : ∀ {n : ℕ}, Language.pgqDb.Relations n → (Fin n → A) → Bool)
    (h : ∀ {n : ℕ} (R : Language.pgqDb.Relations n) (a : Fin n → A), RelMap R a ↔ rb R a = true) :
    @decodeStr A _ instA = @decodeWith A inst rb :=
  @decodeWith_equiv A A inst instA rb _ (Equiv.refl A) fun R a => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact h R a

theorem decodeStr_iso {A B : Type} [Language.pgqDb.Structure A] [Language.pgqDb.Structure B]
    (iA : Fintype A) (iB : Fintype B) (e : A ≃[Language.pgqDb] B) :
    @decodeStr B _ iB = @decodeStr A _ iA :=
  @decodeWith_equiv A B iA iB _ _ e.toEquiv fun R a => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact e.map_rel R a

/-- The problem: the structure is finite and the instance it stands for is a yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ _ : Fintype A, Problem.IsYes q (decodeStr A)
  iso_invariant {A B} _ _ e := by
    constructor
    · rintro ⟨iA, h⟩
      exact ⟨Fintype.ofEquiv A e.toEquiv, by rw [decodeStr_iso iA _ e]; exact h⟩
    · rintro ⟨iB, h⟩
      exact ⟨Fintype.ofEquiv B e.toEquiv.symm, by rw [← decodeStr_iso _ iB e]; exact h⟩

/-- The encoding of instances. -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance := enc

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  have hwf : Univ x ⊨ wfSentence q := by
    simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
    exact ⟨⟨⟨⟨⟨⟨enc_wfSorts x, enc_wfOrder x⟩, enc_wfBits x⟩, enc_wfRels x⟩, enc_wfTuples x⟩,
      enc_wfEntries x⟩, enc_wfCand x⟩
  have hdec : ∀ i : Fintype ((encoding q).Univ x), @decodeStr _ _ i = x :=
    fun i => (decodeStr_eq (A := (encoding q).Univ x) i (inferInstanceAs (Fintype (Univ x)))
      (relBool x) fun _ _ => Iff.rfl).trans (decode_enc x)
  rw [DecisionProblem.min_holds]
  constructor
  · intro h
    exact ⟨hwf, inferInstance, by rw [hdec]; exact h⟩
  · rintro ⟨-, _, h⟩
    rwa [hdec] at h

/-- The decoder: the instance read off a presented structure. -/
def decoding (q : Problem.Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec S := some (decodeWith S.relBool)
  sound S i hi := by
    rw [Option.mem_some_iff] at hi
    subst hi
    have hdec : ∀ i : Fintype (Fin S.card),
        @decodeStr _ _ i = @decodeWith _ (Fin.fintype S.card) S.relBool :=
      fun i => decodeStr_eq i _ S.relBool fun _ _ => Iff.rfl
    constructor
    · intro h
      exact ⟨inferInstance, by rw [hdec]; exact h⟩
    · rintro ⟨_, h⟩
      rwa [hdec] at h
  total _ _ _ := rfl

end Spec

open DescriptiveComplexity

/-- Corollary 6.4: the evaluation problem for PGQext is NL-complete in data complexity. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL) ∧
  (∃ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q))
