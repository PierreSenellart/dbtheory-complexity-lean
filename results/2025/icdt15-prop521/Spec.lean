import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Testing `sdi-dist(q, q') ≤ 1/k` on finite structures

Specification of Proposition 5.21 of "Query Repairs" (ten Cate, Kolaitis, Lutz, ICDT 2025)
in the setting of the `DescriptiveComplexity` library: the concrete problem of
`Problem.lean` is encoded into finite relational structures, the decision problem on
structures is defined, and the statement of the proposition (membership in `Π₂ᵖ` and
NP-hardness, on well-formed structures) is `MainStatement`.

## The vocabulary

An instance `(q, q', k)` is written as a structure with six sorts of elements, each
marked by a unary relation:

* `atomL`, `atomR`: the atoms of `q` and of `q'`, one element per entry of the body list;
* `var`: the variables, one element per number used as a variable in `q` or `q'`;
* `rel`: the relation symbols, one element per number used as a relation symbol;
* `pos`: positions `0, …, M - 1`, linearly ordered by `lt`; they index the entries of the
  lists (answer variables and atom arguments) and the binary digits of the numbers;
* `unit`: `k` marked elements, writing `k` in unary.

The binary relations `headL j v` and `headR j v` say that the answer variable at position
`j` of `q` (resp. `q'`) is `v`; `atomRel a r` gives the relation symbol of the atom `a`;
the ternary `arg a j v` says that the argument at position `j` of the atom `a` is `v`; and
`bit x j` says that the binary digit of weight `2 ^ j` of the number written by the
variable or relation symbol `x` is `1`.

## Reading a structure

Every finite structure is read as a concrete instance (`Spec.Reads`): positions are ranked
by `lt`, the number written by an element is `∑ 2 ^ rank j` over its `bit`s, a list is
read entry by entry along the ranks, and the bodies are the sets of atoms read off the
atom elements. The decision problem `Spec.problem` holds of a finite structure when the
instance it reads is a yes-instance of `Problem.IsYes`. The well-formedness sentence
`Spec.wfSentence` cuts out the structures that are proper encodings: disjoint sorts, a
strict linear order on positions, functional and prefix-closed lists, one relation symbol
per atom, and distinct numbers for distinct variables (resp. relation symbols).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The vocabulary -/

/-- The relational vocabulary of the encoded instances `(q, q', k)`. -/
fo_language L with sd where
  /-- `atomL a`: `a` is an atom of the body of `q`. -/
  atomL : 1
  /-- `atomR a`: `a` is an atom of the body of `q'`. -/
  atomR : 1
  /-- `var x`: `x` is a variable. -/
  var : 1
  /-- `rel r`: `r` is a relation symbol. -/
  rel : 1
  /-- `pos j`: `j` is a position (of a list entry, or of a binary digit). -/
  pos : 1
  /-- `unit u`: `u` is one of the `k` elements writing `k` in unary. -/
  unit : 1
  /-- `lt j j'`: position `j` comes before position `j'`. -/
  lt : 2
  /-- `bit x j`: the number written by `x` has digit `1` at the position `j`. -/
  bit : 2
  /-- `headL j v`: the answer variable of `q` at position `j` is `v`. -/
  headL : 2
  /-- `headR j v`: the answer variable of `q'` at position `j` is `v`. -/
  headR : 2
  /-- `atomRel a r`: the relation symbol of the atom `a` is `r`. -/
  atomRel : 2
  /-- `arg a j v`: the argument of the atom `a` at position `j` is `v`. -/
  arg : 3

/-! ### The encoding -/

open Problem

/-- The variables of an instance: the numbers used as variables in `q` or `q'`. -/
def varList (i : Instance) : List ℕ :=
  i.q.head ++ i.q.body.flatMap Atom.args ++ i.q'.head ++ i.q'.body.flatMap Atom.args

/-- The relation symbols of an instance: the numbers used as relation symbols. -/
def relList (i : Instance) : List ℕ :=
  (i.q.body ++ i.q'.body).map Atom.rel

/-- The lengths of all the lists of an instance (the two sequences of answer variables
and the argument lists of all atoms). -/
def lenList (i : Instance) : List ℕ :=
  i.q.head.length :: i.q'.head.length :: (i.q.body ++ i.q'.body).map (fun α => α.args.length)

/-- The number of positions: the length of the longest list, or the number of binary digits
of the largest variable or relation symbol, whichever is larger. -/
def numPositions (i : Instance) : ℕ :=
  (lenList i ++ (varList i ++ relList i).map Nat.size).foldr max 0

/-- The variable elements of the encoding. -/
abbrev VarSet (i : Instance) : Type := {x : ℕ // x ∈ (varList i).toFinset}

/-- The relation-symbol elements of the encoding. -/
abbrev RelSet (i : Instance) : Type := {x : ℕ // x ∈ (relList i).toFinset}

/-- The universe of the encoding of an instance: the atoms of `q`, the atoms of `q'`, the
variables, the relation symbols, the positions, and `k` unit elements. -/
abbrev Univ (i : Instance) : Type :=
  ((Fin i.q.body.length ⊕ Fin i.q'.body.length) ⊕ (VarSet i ⊕ RelSet i)) ⊕
    (Fin (numPositions i) ⊕ Fin i.k)

/-- The element of an atom of `q`, by its index in the body. -/
abbrev eAtomL {i : Instance} (n : Fin i.q.body.length) : Univ i := .inl (.inl (.inl n))
/-- The element of an atom of `q'`, by its index in the body. -/
abbrev eAtomR {i : Instance} (n : Fin i.q'.body.length) : Univ i := .inl (.inl (.inr n))
/-- The element of a variable. -/
abbrev eVar {i : Instance} (x : VarSet i) : Univ i := .inl (.inr (.inl x))
/-- The element of a relation symbol. -/
abbrev eRel {i : Instance} (x : RelSet i) : Univ i := .inl (.inr (.inr x))
/-- The element of a position. -/
abbrev ePos {i : Instance} (p : Fin (numPositions i)) : Univ i := .inr (.inl p)
/-- A unit element. -/
abbrev eUnit {i : Instance} (u : Fin i.k) : Univ i := .inr (.inr u)

/-- The atom written by an atom element of the encoding. -/
def atomOf? {i : Instance} : Univ i → Option Atom
  | .inl (.inl (.inl n)) => some (i.q.body.get n)
  | .inl (.inl (.inr n)) => some (i.q'.body.get n)
  | _ => none

/-- Whether an element of the encoding is an atom of `q`. -/
def isAtomL {i : Instance} : Univ i → Bool
  | .inl (.inl (.inl _)) => true
  | _ => false

/-- Whether an element of the encoding is an atom of `q'`. -/
def isAtomR {i : Instance} : Univ i → Bool
  | .inl (.inl (.inr _)) => true
  | _ => false

/-- The variable written by a variable element of the encoding. -/
def varOf? {i : Instance} : Univ i → Option ℕ
  | .inl (.inr (.inl v)) => some v.1
  | _ => none

/-- The relation symbol written by a relation-symbol element of the encoding. -/
def relOf? {i : Instance} : Univ i → Option ℕ
  | .inl (.inr (.inr r)) => some r.1
  | _ => none

/-- The number written in binary by a variable or relation-symbol element. -/
def numOf? {i : Instance} : Univ i → Option ℕ
  | .inl (.inr (.inl v)) => some v.1
  | .inl (.inr (.inr r)) => some r.1
  | _ => none

/-- The index of a position element of the encoding. -/
def posOf? {i : Instance} : Univ i → Option ℕ
  | .inr (.inl p) => some p.1
  | _ => none

/-- Whether an element of the encoding is a unit element. -/
def isUnit {i : Instance} : Univ i → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The encoder: the relations of the encoded structure, as computations. -/
def relBool (i : Instance) {n : ℕ} (R : Spec.L.Relations n) : (Fin n → Univ i) → Bool :=
  match n, R with
  | _, .atomL => fun x => isAtomL (x 0)
  | _, .atomR => fun x => isAtomR (x 0)
  | _, .var => fun x => (varOf? (x 0)).isSome
  | _, .rel => fun x => (relOf? (x 0)).isSome
  | _, .pos => fun x => (posOf? (x 0)).isSome
  | _, .unit => fun x => isUnit (x 0)
  | _, .lt => fun x => match posOf? (x 0), posOf? (x 1) with
    | some p, some p' => decide (p < p')
    | _, _ => false
  | _, .bit => fun x => match numOf? (x 0), posOf? (x 1) with
    | some m, some p => m.testBit p
    | _, _ => false
  | _, .headL => fun x => match posOf? (x 0), varOf? (x 1) with
    | some p, some v => decide (i.q.head[p]? = some v)
    | _, _ => false
  | _, .headR => fun x => match posOf? (x 0), varOf? (x 1) with
    | some p, some v => decide (i.q'.head[p]? = some v)
    | _, _ => false
  | _, .atomRel => fun x => match atomOf? (x 0), relOf? (x 1) with
    | some α, some r => decide (α.rel = r)
    | _, _ => false
  | _, .arg => fun x => match atomOf? (x 0), posOf? (x 1), varOf? (x 2) with
    | some α, some p, some v => decide (α.args[p]? = some v)
    | _, _, _ => false

/-! ### Size bounds of the encoding -/

private theorem length_le_sum_map {α : Type*} (l : List α) (f : α → ℕ) (h : ∀ a ∈ l, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    omega

private theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem length_le_listSize (l : List ℕ) : l.length ≤ listSize l := by
  have := length_le_sum_map l (fun n => binLen n + 1) (fun _ _ => by omega)
  unfold listSize
  omega

private theorem binLen_le_listSize {l : List ℕ} {n : ℕ} (h : n ∈ l) : binLen n ≤ listSize l := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun n => binLen n + 1) h)
  unfold listSize
  omega

private theorem size_le_binLen (n : ℕ) : Nat.size n ≤ binLen n := le_max_right _ _

private theorem atom_args_le (α : Atom) : α.args.length ≤ α.size := by
  have := length_le_listSize α.args
  unfold Atom.size
  omega

private theorem atom_rel_le (α : Atom) : binLen α.rel ≤ α.size := by
  unfold Atom.size
  omega

private theorem atom_arg_le (α : Atom) {n : ℕ} (h : n ∈ α.args) : binLen n ≤ α.size := by
  have := binLen_le_listSize h
  unfold Atom.size
  omega

private theorem atom_le_cq {q : CQ} {α : Atom} (h : α ∈ q.body) : α.size ≤ q.size := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Atom.size) h)
  unfold CQ.size
  omega

private theorem body_le_cq (q : CQ) : q.body.length ≤ q.size := by
  have := length_le_sum_map q.body Atom.size (fun α _ => by unfold Atom.size; omega)
  unfold CQ.size
  omega

private theorem head_le_cq (q : CQ) : q.head.length ≤ q.size := by
  have := length_le_listSize q.head
  unfold CQ.size
  omega

private theorem head_mem_le_cq {q : CQ} {n : ℕ} (h : n ∈ q.head) : binLen n ≤ q.size := by
  have := binLen_le_listSize h
  unfold CQ.size
  omega

private theorem vars_le_cq (q : CQ) :
    q.head.length + (q.body.flatMap Atom.args).length ≤ q.size := by
  have h1 := length_le_listSize q.head
  have h2 := sum_map_le_sum_map q.body (fun α => α.args.length) Atom.size
    (fun α _ => atom_args_le α)
  rw [List.length_flatMap]
  unfold CQ.size
  omega

private theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    exact max_le (h b (by simp)) (ih fun a ha => h a (by simp [ha]))

private theorem mem_varList_le {i : Instance} {n : ℕ} (h : n ∈ varList i) :
    binLen n ≤ size i := by
  unfold size
  simp only [varList, List.mem_append, List.mem_flatMap] at h
  rcases h with ((h | ⟨α, hα, h⟩) | h) | ⟨α, hα, h⟩
  · have := head_mem_le_cq h; omega
  · have := (atom_arg_le α h).trans (atom_le_cq hα); omega
  · have := head_mem_le_cq h; omega
  · have := (atom_arg_le α h).trans (atom_le_cq hα); omega

private theorem mem_relList_le {i : Instance} {n : ℕ} (h : n ∈ relList i) :
    binLen n ≤ size i := by
  unfold size
  simp only [relList, List.map_append, List.mem_append, List.mem_map] at h
  rcases h with ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · have := (atom_rel_le α).trans (atom_le_cq hα); omega
  · have := (atom_rel_le α).trans (atom_le_cq hα); omega

private theorem numPositions_le (i : Instance) : numPositions i ≤ size i := by
  unfold numPositions
  refine foldr_max_le fun a ha => ?_
  simp only [lenList, List.map_append, List.mem_append, List.mem_cons, List.mem_map] at ha
  unfold size
  rcases ha with ((rfl | rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)) | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · have := head_le_cq i.q; omega
  · have := head_le_cq i.q'; omega
  · have := (atom_args_le α).trans (atom_le_cq hα); omega
  · have := (atom_args_le α).trans (atom_le_cq hα); omega
  · have := (size_le_binLen n).trans (mem_varList_le hn); unfold size at this; omega
  · have := (size_le_binLen n).trans (mem_relList_le hn); unfold size at this; omega

private theorem card_univ (i : Instance) :
    Fintype.card (Univ i) = i.q.body.length + i.q'.body.length + (varList i).toFinset.card +
      (relList i).toFinset.card + numPositions i + i.k := by
  simp only [Univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  omega

private theorem card_univ_le (i : Instance) : Fintype.card (Univ i) ≤ 4 * (size i + 1) := by
  rw [card_univ]
  have h1 := (varList i).toFinset_card_le
  have h2 := (relList i).toFinset_card_le
  have h3 := numPositions_le i
  have h4 := vars_le_cq i.q
  have h5 := vars_le_cq i.q'
  have h6 := body_le_cq i.q
  have h7 := body_le_cq i.q'
  have h1' : (varList i).length = i.q.head.length + (i.q.body.flatMap Atom.args).length +
      i.q'.head.length + (i.q'.body.flatMap Atom.args).length := by
    simp only [varList, List.length_append]
  have h2' : (relList i).length = i.q.body.length + i.q'.body.length := by
    simp only [relList, List.length_map, List.length_append]
  unfold size at h3 ⊢
  omega

private theorem mem_lenList_le {i : Instance} {a : ℕ} (h : a ∈ lenList i) :
    a ≤ numPositions i :=
  le_foldr_max (List.mem_append_left _ h)

private theorem size_le_numPositions_of_var {i : Instance} {n : ℕ} (h : n ∈ varList i) :
    Nat.size n ≤ numPositions i :=
  le_foldr_max (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ h)))

private theorem size_le_numPositions_of_rel {i : Instance} {n : ℕ} (h : n ∈ relList i) :
    Nat.size n ≤ numPositions i :=
  le_foldr_max (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ h)))

private theorem listSize_le {l : List ℕ} {B N : ℕ} (hl : l.length ≤ N) (hB : ∀ n ∈ l, binLen n ≤ B) :
    listSize l ≤ N * (B + 1) + 1 := by
  have := List.sum_le_length_nsmul (l.map fun n => binLen n + 1) (B + 1)
    (fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      exact Nat.add_le_add_right (hB n hn) 1)
  rw [List.length_map, smul_eq_mul] at this
  unfold listSize
  have := Nat.mul_le_mul_right (B + 1) hl
  omega

private theorem size_le_card (i : Instance) :
    size i ≤ 20 * (Fintype.card (Univ i) + 1) ^ 3 := by
  set N := Fintype.card (Univ i) + 1 with hN
  have hc := card_univ i
  have hM : numPositions i + 1 ≤ N := by omega
  have hbin : ∀ n, Nat.size n ≤ numPositions i → binLen n ≤ N := fun n h => by
    unfold binLen; omega
  have hvar : ∀ n ∈ varList i, binLen n ≤ N := fun n h => hbin n (size_le_numPositions_of_var h)
  have hrel : ∀ n ∈ relList i, binLen n ≤ N := fun n h => hbin n (size_le_numPositions_of_rel h)
  have hlen : ∀ a ∈ lenList i, a ≤ N := fun a h => by have := mem_lenList_le h; omega
  have hcq : ∀ (q : CQ), (∀ n ∈ q.head, n ∈ varList i) → (∀ α ∈ q.body, α.rel ∈ relList i) →
      (∀ α ∈ q.body, ∀ n ∈ α.args, n ∈ varList i) → (∀ α ∈ q.body, α.args.length ∈ lenList i) →
      q.head.length ∈ lenList i →
      q.size ≤ N * (N + 1) + 1 + q.body.length * (N + (N * (N + 1) + 1) + 1) + 1 := by
    intro q hh hr ha hl hhl
    have h1 : listSize q.head ≤ N * (N + 1) + 1 :=
      listSize_le (hlen _ hhl) fun n hn => hvar n (hh n hn)
    have h2 : (q.body.map Atom.size).sum ≤ q.body.length * (N + (N * (N + 1) + 1) + 1) := by
      have := List.sum_le_length_nsmul (q.body.map Atom.size) (N + (N * (N + 1) + 1) + 1)
        (fun x hx => by
          obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hx
          have := hrel _ (hr α hα)
          have := listSize_le (hlen _ (hl α hα)) fun n hn => hvar n (ha α hα n hn)
          unfold Atom.size
          omega)
      rwa [List.length_map, smul_eq_mul] at this
    unfold CQ.size
    omega
  have hq := hcq i.q (fun n hn => by simp [varList, hn])
    (fun α hα => by simp only [relList, List.map_append, List.mem_append, List.mem_map]; exact Or.inl ⟨α, hα, rfl⟩)
    (fun α hα n hn => by simp only [varList, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨α, hα, hn⟩)))
    (fun α hα => by simp only [lenList, List.map_append, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inr (Or.inl ⟨α, hα, rfl⟩)))
    (by simp [lenList])
  have hq' := hcq i.q' (fun n hn => by simp [varList, hn])
    (fun α hα => by simp only [relList, List.map_append, List.mem_append, List.mem_map]; exact Or.inr ⟨α, hα, rfl⟩)
    (fun α hα n hn => by simp only [varList, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨α, hα, hn⟩)
    (fun α hα => by simp only [lenList, List.map_append, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inr (Or.inr ⟨α, hα, rfl⟩)))
    (by simp [lenList])
  have ha : i.q.body.length ≤ N := by omega
  have hb : i.q'.body.length ≤ N := by omega
  have hk : i.k ≤ N := by omega
  have h1 : 1 ≤ N := by omega
  have h2 : N ≤ N * N := Nat.le_mul_self N
  have h3 : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ h1
  have h4 := Nat.mul_le_mul_right (N + (N * (N + 1) + 1) + 1) ha
  have h5 := Nat.mul_le_mul_right (N + (N * (N + 1) + 1) + 1) hb
  unfold size
  nlinarith

/-! ### Reading a structure as an instance -/

section Reading

variable {A : Type} [Spec.L.Structure A]

/-- `atomL a`. -/
abbrev AtomL (a : A) : Prop := RelMap sdAtomL ![a]
/-- `atomR a`. -/
abbrev AtomR (a : A) : Prop := RelMap sdAtomR ![a]
/-- `var x`. -/
abbrev IsVar (x : A) : Prop := RelMap sdVar ![x]
/-- `rel x`. -/
abbrev IsRel (x : A) : Prop := RelMap sdRel ![x]
/-- `pos j`. -/
abbrev IsPos (j : A) : Prop := RelMap sdPos ![j]
/-- `unit u`. -/
abbrev IsUnit (u : A) : Prop := RelMap sdUnit ![u]
/-- `lt j j'`. -/
abbrev Lt (j j' : A) : Prop := RelMap sdLt ![j, j']
/-- `bit x j`. -/
abbrev Bit (x j : A) : Prop := RelMap sdBit ![x, j]
/-- `headL j v`. -/
abbrev HeadL (j v : A) : Prop := RelMap sdHeadL ![j, v]
/-- `headR j v`. -/
abbrev HeadR (j v : A) : Prop := RelMap sdHeadR ![j, v]
/-- `atomRel a r`. -/
abbrev AtomRel (a r : A) : Prop := RelMap sdAtomRel ![a, r]
/-- `arg a j v`. -/
abbrev Arg (a j v : A) : Prop := RelMap sdArg ![a, j, v]

/-- The least element of a finite set of numbers, `0` for the empty set. -/
def minOr (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

variable [Fintype A] [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]

variable (A) in
/-- The number of positions. -/
def numPos : ℕ := (Finset.univ.filter fun j : A => IsPos j).card

/-- The rank of a position: the number of positions before it. -/
def rank (j : A) : ℕ := (Finset.univ.filter fun j' : A => IsPos j' ∧ Lt j' j).card

/-- The number written in binary by an element: digit `1` at the ranks of the positions
`j` with `bit x j`, below the number of positions. -/
def nameOf (x : A) : ℕ :=
  ∑ r ∈ Finset.range (numPos A), if ∃ j : A, IsPos j ∧ Bit x j ∧ rank j = r then 2 ^ r else 0

/-- The length of the list written by a relation `H j v` ("the entry at position `j` is
`v`"): the number of positions with an entry. -/
def listLen (H : A → A → Prop) [DecidableRel H] : ℕ :=
  (Finset.univ.filter fun j : A => IsPos j ∧ ∃ v, H j v).card

/-- The entry of rank `r` of the list written by `H`: the number written by an entry at
the position of rank `r` (the least one if there are several, `0` if there is none). -/
def entry (H : A → A → Prop) [DecidableRel H] (r : ℕ) : ℕ :=
  minOr ((Finset.univ.filter fun v : A => ∃ j, IsPos j ∧ H j v ∧ rank j = r).image nameOf)

/-- The list written by a relation `H j v`: its entries of ranks `0, …, listLen H - 1`. -/
def readList (H : A → A → Prop) [DecidableRel H] : List ℕ :=
  (List.range (listLen H)).map (entry H)

/-- The relation symbol of an atom element: the number written by its `atomRel`
(the least one if there are several, `0` if there is none). -/
def relName (a : A) : ℕ :=
  minOr ((Finset.univ.filter fun r : A => AtomRel a r).image nameOf)

/-- The atom read off an atom element. -/
def readAtom (a : A) : Atom := ⟨relName a, readList (fun j v => Arg a j v)⟩

variable (A) in
/-- The number written in unary by the `unit` elements. -/
def numUnits : ℕ := (Finset.univ.filter fun u : A => IsUnit u).card

variable (A) in
/-- A finite structure reads as the instance `i`: the answer variables of `q` and `q'` are
the lists written by `headL` and `headR`, the atoms of the bodies of `q` and `q'` are the
atoms read off the `atomL` and `atomR` elements (as sets: order and repetitions of the
body lists are immaterial), and `k` is the number of `unit` elements. -/
def Reads (i : Instance) : Prop :=
  i.q.head = readList (fun j v : A => HeadL j v) ∧
  i.q'.head = readList (fun j v : A => HeadR j v) ∧
  (∀ α, α ∈ i.q.body ↔ ∃ a : A, AtomL a ∧ readAtom a = α) ∧
  (∀ α, α ∈ i.q'.body ↔ ∃ a : A, AtomR a ∧ readAtom a = α) ∧
  i.k = numUnits A

end Reading

/-! ### Invariance of the reading -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (e : A ≃[Spec.L] B)

private theorem relMap₁_equiv (R : Spec.L.Relations 1) (a : A) :
    RelMap R ![e a] ↔ RelMap R ![a] := by
  have h : (e ∘ ![a]) = ![e a] := by ext k; fin_cases k; rfl
  rw [← h, e.map_rel]

private theorem relMap₂_equiv (R : Spec.L.Relations 2) (a b : A) :
    RelMap R ![e a, e b] ↔ RelMap R ![a, b] := by
  have h : (e ∘ ![a, b]) = ![e a, e b] := by ext k; fin_cases k <;> rfl
  rw [← h, e.map_rel]

private theorem relMap₃_equiv (R : Spec.L.Relations 3) (a b c : A) :
    RelMap R ![e a, e b, e c] ↔ RelMap R ![a, b, c] := by
  have h : (e ∘ ![a, b, c]) = ![e a, e b, e c] := by ext k; fin_cases k <;> rfl
  rw [← h, e.map_rel]

private theorem exists_equiv {P : B → Prop} {Q : A → Prop} (h : ∀ a, P (e a) ↔ Q a) :
    (∃ b, P b) ↔ ∃ a, Q a :=
  ⟨fun ⟨b, hb⟩ => ⟨e.symm b, (h _).1 (by rwa [e.apply_symm_apply])⟩,
    fun ⟨a, ha⟩ => ⟨e a, (h a).2 ha⟩⟩

variable [Fintype A] [Fintype B]

private theorem image_filter_equiv {P : B → Prop} [DecidablePred P] {Q : A → Prop}
    [DecidablePred Q] (h : ∀ a, P (e a) ↔ Q a) {f : B → ℕ} {g : A → ℕ}
    (hfg : ∀ a, f (e a) = g a) :
    (Finset.univ.filter P).image f = (Finset.univ.filter Q).image g := by
  ext n
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_equiv e fun a => by rw [h, hfg]

include e in
private theorem card_filter_equiv {P : B → Prop} [DecidablePred P] {Q : A → Prop}
    [DecidablePred Q] (h : ∀ a, P (e a) ↔ Q a) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  symm
  refine Finset.card_equiv e.toEquiv fun a => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (h a).symm

variable [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]
  [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → B), Decidable (RelMap R x)]

include e in
private theorem numPos_equiv : numPos B = numPos A :=
  card_filter_equiv e fun a => relMap₁_equiv e _ a

private theorem rank_equiv (j : A) : rank (e j) = rank j :=
  card_filter_equiv e fun a => and_congr (relMap₁_equiv e _ a) (relMap₂_equiv e _ a j)

private theorem nameOf_equiv (x : A) : nameOf (e x) = nameOf x := by
  unfold nameOf
  rw [numPos_equiv e]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : (∃ j : B, IsPos j ∧ Bit (e x) j ∧ rank j = r) ↔
      ∃ j : A, IsPos j ∧ Bit x j ∧ rank j = r :=
    exists_equiv e fun j => by
      rw [IsPos, IsPos, Bit, Bit, relMap₁_equiv, relMap₂_equiv, rank_equiv]
  exact if_congr h rfl rfl

private theorem readList_equiv {H : B → B → Prop} [DecidableRel H] {H' : A → A → Prop}
    [DecidableRel H'] (hH : ∀ j v, H (e j) (e v) ↔ H' j v) :
    readList H = readList H' := by
  have hlen : listLen H = listLen H' :=
    card_filter_equiv e fun j => and_congr (relMap₁_equiv e _ j)
      (exists_equiv e fun v => hH j v)
  have hent : ∀ r, entry H r = entry H' r := fun r => by
    unfold entry
    rw [image_filter_equiv e (Q := fun v : A => ∃ j, IsPos j ∧ H' j v ∧ rank j = r)
      (fun v => exists_equiv e fun j => by rw [IsPos, IsPos, relMap₁_equiv, hH, rank_equiv])
      (nameOf_equiv e)]
  unfold readList
  rw [hlen]
  exact List.map_congr_left fun r _ => hent r

private theorem readAtom_equiv (a : A) : readAtom (e a) = readAtom a := by
  unfold readAtom relName
  rw [image_filter_equiv e (Q := fun r : A => AtomRel a r)
      (fun r => relMap₂_equiv e _ a r) (nameOf_equiv e),
    readList_equiv e (H' := fun j v : A => Arg a j v) (fun j v => relMap₃_equiv e _ a j v)]

include e in
theorem reads_equiv (i : Instance) : Reads B i ↔ Reads A i := by
  unfold Reads
  rw [readList_equiv e (H' := fun j v : A => HeadL j v) (fun j v => relMap₂_equiv e _ j v),
    readList_equiv e (H' := fun j v : A => HeadR j v) (fun j v => relMap₂_equiv e _ j v),
    show numUnits B = numUnits A from card_filter_equiv e fun a => relMap₁_equiv e _ a]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · exact forall_congr' fun α => iff_congr Iff.rfl (exists_equiv e fun a => by
      rw [AtomL, AtomL, relMap₁_equiv, readAtom_equiv])
  · exact forall_congr' fun α => iff_congr Iff.rfl (exists_equiv e fun a => by
      rw [AtomR, AtomR, relMap₁_equiv, readAtom_equiv])

end Iso

/-- The reading does not depend on the `Fintype` and decidability instances used to
compute it. -/
theorem reads_congr_inst {A : Type} [Spec.L.Structure A] (f₁ f₂ : Fintype A)
    (d₁ d₂ : ∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x))
    (i : Instance) : @Reads A _ f₁ @d₁ i ↔ @Reads A _ f₂ @d₂ i := by
  obtain rfl := Subsingleton.elim f₁ f₂
  have : @d₁ = @d₂ := by
    funext n R x
    exact Subsingleton.elim _ _
  rw [this]

/-- `Problem.IsYes` depends on the bodies of the queries only through their sets of
atoms. -/
theorem isYes_congr {i j : Instance} (hh : i.q.head = j.q.head) (hh' : i.q'.head = j.q'.head)
    (hb : ∀ α, α ∈ i.q.body ↔ α ∈ j.q.body) (hb' : ∀ α, α ∈ i.q'.body ↔ α ∈ j.q'.body)
    (hk : i.k = j.k) : IsYes i ↔ IsYes j := by
  obtain ⟨⟨h, b⟩, ⟨h', b'⟩, k⟩ := i
  obtain ⟨⟨h₂, b₂⟩, ⟨h₂', b₂'⟩, k₂⟩ := j
  dsimp only at hh hh' hb hb' hk
  subst hh hh' hk
  have hD : Distinguishes ⟨h, b⟩ ⟨h', b'⟩ = Distinguishes ⟨h, b₂⟩ ⟨h', b₂'⟩ := by
    funext I
    simp only [Distinguishes, DBOverSchema, FactOverSchema, CQ.eval, atomsOf, List.mem_append,
      hb, hb']
  unfold IsYes sdiDist
  rw [hD]
  simp only [WellFormed, ConsistentArities, CQ.Safe, CQ.arity, atomsOf, List.mem_append, hb, hb']

open Classical in
/-- **The problem on finite structures**: the structure is finite and the instance it reads
(`Spec.Reads`) is a yes-instance of `Problem.IsYes`. -/
def problem : DecisionProblem Spec.L where
  Holds A _ := ∃ (_ : Fintype A) (i : Instance), Reads A i ∧ IsYes i
  iso_invariant := by
    intro A B _ _ e
    constructor
    · rintro ⟨fA, i, hi, hy⟩
      let := Fintype.ofEquiv A e.toEquiv
      exact ⟨inferInstance, i, (reads_equiv e i).2 hi, hy⟩
    · rintro ⟨fB, i, hi, hy⟩
      let := Fintype.ofEquiv B e.toEquiv.symm
      exact ⟨inferInstance, i, (reads_equiv e.symm i).2 hi, hy⟩

/-- On a finite structure with computable relations, `problem` holds exactly when an
instance it reads is a yes-instance. -/
theorem problem_iff {A : Type} [Spec.L.Structure A] [fA : Fintype A]
    [dA : ∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]
    {i : Instance} (hi : Reads A i) : problem A ↔ IsYes i := by
  constructor
  · rintro ⟨f, j, hj, hy⟩
    have hj' : @Reads A _ fA @dA j := (reads_congr_inst _ _ _ _ j).1 hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    obtain ⟨g1, g2, g3, g4, g5⟩ := hj'
    exact (isYes_congr (h1.trans g1.symm) (h2.trans g2.symm) (fun α => (h3 α).trans (g3 α).symm)
      (fun α => (h4 α).trans (g4 α).symm) (h5.trans g5.symm)).2 hy
  · intro hy
    exact ⟨inferInstance, i, (reads_congr_inst _ _ _ _ i).1 hi, hy⟩

/-! ### Well-formedness -/

section WellFormedness

variable (A : Type) [Spec.L.Structure A]

/-- Every element has exactly one of the six sorts. -/
def WFSorts : Prop :=
  ∀ x : A, (AtomL x ∨ AtomR x ∨ IsVar x ∨ IsRel x ∨ IsPos x ∨ IsUnit x) ∧
    (AtomL x → ¬AtomR x ∧ ¬IsVar x ∧ ¬IsRel x ∧ ¬IsPos x ∧ ¬IsUnit x) ∧
    (AtomR x → ¬IsVar x ∧ ¬IsRel x ∧ ¬IsPos x ∧ ¬IsUnit x) ∧
    (IsVar x → ¬IsRel x ∧ ¬IsPos x ∧ ¬IsUnit x) ∧
    (IsRel x → ¬IsPos x ∧ ¬IsUnit x) ∧
    (IsPos x → ¬IsUnit x)

/-- `lt` is a strict linear order on the positions. -/
def WFOrder : Prop :=
  (∀ x y : A, Lt x y → IsPos x ∧ IsPos y) ∧ (∀ x : A, ¬Lt x x) ∧
    (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
    (∀ x y : A, IsPos x → IsPos y → x = y ∨ Lt x y ∨ Lt y x)

/-- Binary digits relate variables or relation symbols to positions. -/
def WFBits : Prop :=
  ∀ x j : A, Bit x j → (IsVar x ∨ IsRel x) ∧ IsPos j

/-- A relation `R j v` writes a list of variables: it relates positions to variables, is
functional, and its positions form an initial segment. -/
def WFList (R : Spec.L.Relations 2) : Prop :=
  (∀ j v : A, RelMap R ![j, v] → IsPos j ∧ IsVar v) ∧
    (∀ j v w : A, RelMap R ![j, v] → RelMap R ![j, w] → v = w) ∧
    (∀ j j' v : A, RelMap R ![j, v] → Lt j' j → ∃ w, RelMap R ![j', w])

/-- Every atom has exactly one relation symbol. -/
def WFAtomRel : Prop :=
  (∀ a r : A, AtomRel a r → (AtomL a ∨ AtomR a) ∧ IsRel r) ∧
    (∀ a : A, AtomL a ∨ AtomR a → ∃ r, AtomRel a r) ∧
    (∀ a r r' : A, AtomRel a r → AtomRel a r' → r = r')

/-- For every atom, `arg` writes a list of variables. -/
def WFArgs : Prop :=
  (∀ a j v : A, Arg a j v → (AtomL a ∨ AtomR a) ∧ IsPos j ∧ IsVar v) ∧
    (∀ a j v w : A, Arg a j v → Arg a j w → v = w) ∧
    (∀ a j j' v : A, Arg a j v → Lt j' j → ∃ w, Arg a j' w)

/-- Distinct variables (resp. relation symbols) write distinct numbers. -/
def WFNames : Prop :=
  (∀ x y : A, IsVar x → IsVar y → (∀ j, Bit x j ↔ Bit y j) → x = y) ∧
    (∀ x y : A, IsRel x → IsRel y → (∀ j, Bit x j ↔ Bit y j) → x = y)

/-- **Well-formedness** of a structure, as a proposition: it is a proper encoding of an
instance. -/
def WF : Prop :=
  WFSorts A ∧ WFOrder A ∧ WFBits A ∧ WFList A sdHeadL ∧ WFList A sdHeadR ∧ WFAtomRel A ∧
    WFArgs A ∧ WFNames A

end WellFormedness

/-- The atom `arg(a, j, v)`, as a formula builder. -/
def argF {α : Type} (a j v : α) : Spec.L.Formula α :=
  Relations.formula sdArg ![Term.var a, Term.var j, Term.var v]

theorem realize_argF {A : Type} [Spec.L.Structure A] {α : Type} (a j v : α) (w : α → A) :
    (argF a j v).Realize w ↔ Arg (w a) (w j) (w v) := by
  unfold argF Arg
  rw [Formula.realize_rel]
  have : (fun k => Term.realize w ((![Term.var a, Term.var j, Term.var v] : Fin 3 → Spec.L.Term α) k)) =
      ![w a, w j, w v] := by
    funext k
    fin_cases k <;> rfl
  rw [this]

/-- Sorts are disjoint and cover the universe. -/
noncomputable def wfSorts : Spec.L.Sentence :=
  fo% ∀ x, (sdAtomL(x) ∨ sdAtomR(x) ∨ sdVar(x) ∨ sdRel(x) ∨ sdPos(x) ∨ sdUnit(x)) ∧
    (sdAtomL(x) → ¬ sdAtomR(x) ∧ ¬ sdVar(x) ∧ ¬ sdRel(x) ∧ ¬ sdPos(x) ∧ ¬ sdUnit(x)) ∧
    (sdAtomR(x) → ¬ sdVar(x) ∧ ¬ sdRel(x) ∧ ¬ sdPos(x) ∧ ¬ sdUnit(x)) ∧
    (sdVar(x) → ¬ sdRel(x) ∧ ¬ sdPos(x) ∧ ¬ sdUnit(x)) ∧
    (sdRel(x) → ¬ sdPos(x) ∧ ¬ sdUnit(x)) ∧
    (sdPos(x) → ¬ sdUnit(x))

/-- `lt` is a strict linear order on the positions. -/
noncomputable def wfOrder : Spec.L.Sentence :=
  (fo% ∀ x y, sdLt(x, y) → sdPos(x) ∧ sdPos(y)) ⊓ (fo% ∀ x, ¬ sdLt(x, x)) ⊓
    (fo% ∀ x y z, sdLt(x, y) → sdLt(y, z) → sdLt(x, z)) ⊓
    (fo% ∀ x y, sdPos(x) → sdPos(y) → x ≐ y ∨ sdLt(x, y) ∨ sdLt(y, x))

/-- Binary digits relate variables or relation symbols to positions. -/
noncomputable def wfBits : Spec.L.Sentence :=
  fo% ∀ x j, sdBit(x, j) → (sdVar(x) ∨ sdRel(x)) ∧ sdPos(j)

/-- The relation `R` writes a list of variables. -/
noncomputable def wfList (R : Spec.L.Relations 2) : Spec.L.Sentence :=
  (fo% ∀ j v, (R)(j, v) → sdPos(j) ∧ sdVar(v)) ⊓
    (fo% ∀ j v w, (R)(j, v) → (R)(j, w) → v ≐ w) ⊓
    (fo% ∀ j j' v, (R)(j, v) → sdLt(j', j) → ∃ w, (R)(j', w))

/-- Every atom has exactly one relation symbol. -/
noncomputable def wfAtomRel : Spec.L.Sentence :=
  (fo% ∀ a r, sdAtomRel(a, r) → (sdAtomL(a) ∨ sdAtomR(a)) ∧ sdRel(r)) ⊓
    (fo% ∀ a, sdAtomL(a) ∨ sdAtomR(a) → ∃ r, sdAtomRel(a, r)) ⊓
    (fo% ∀ a r r', sdAtomRel(a, r) → sdAtomRel(a, r') → r ≐ r')

/-- For every atom, `arg` writes a list of variables. -/
noncomputable def wfArgs : Spec.L.Sentence :=
  (fo% ∀ a j v, argF⟨a, j, v⟩ → (sdAtomL(a) ∨ sdAtomR(a)) ∧ sdPos(j) ∧ sdVar(v)) ⊓
    (fo% ∀ a j v w, argF⟨a, j, v⟩ → argF⟨a, j, w⟩ → v ≐ w) ⊓
    (fo% ∀ a j j' v, argF⟨a, j, v⟩ → sdLt(j', j) → ∃ w, argF⟨a, j', w⟩)

/-- Distinct variables (resp. relation symbols) write distinct numbers. -/
noncomputable def wfNames : Spec.L.Sentence :=
  (fo% ∀ x y, sdVar(x) → sdVar(y) → (∀ j, sdBit(x, j) ↔ sdBit(y, j)) → x ≐ y) ⊓
    (fo% ∀ x y, sdRel(x) → sdRel(y) → (∀ j, sdBit(x, j) ↔ sdBit(y, j)) → x ≐ y)

/-- **The well-formedness sentence**: the conjunction of the clauses above. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  wfSorts ⊓ wfOrder ⊓ wfBits ⊓ wfList sdHeadL ⊓ wfList sdHeadR ⊓ wfAtomRel ⊓ wfArgs ⊓ wfNames

section RealizeWF

variable {A : Type} [Spec.L.Structure A]

theorem realize_wfSorts : A ⊨ wfSorts ↔ WFSorts A := by
  simp only [wfSorts, WFSorts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x => h ![x], fun h xs => h (xs 0)⟩

theorem realize_wfOrder : A ⊨ wfOrder ↔ WFOrder A := by
  simp only [wfOrder, WFOrder, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨fun x y => h1 ![x, y], fun x => h2 ![x],
      fun x y z => h3 ![x, y, z], fun x y => h4 ![x, y]⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨fun xs => h1 (xs 0) (xs 1), fun xs => h2 (xs 0)⟩,
      fun xs => h3 (xs 0) (xs 1) (xs 2)⟩, fun xs => h4 (xs 0) (xs 1)⟩⟩

theorem realize_wfBits : A ⊨ wfBits ↔ WFBits A := by
  simp only [wfBits, WFBits, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x j => h ![x, j], fun h xs => h (xs 0) (xs 1)⟩

theorem realize_wfList (R : Spec.L.Relations 2) : A ⊨ wfList R ↔ WFList A R := by
  simp only [wfList, WFList, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun j v => h1 ![j, v], fun j v w => h2 ![j, v, w],
      fun j j' v hv hl => let ⟨ys, hy⟩ := h3 ![j, j', v] hv hl; ⟨ys 0, hy⟩⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨fun xs => h1 (xs 0) (xs 1), fun xs => h2 (xs 0) (xs 1) (xs 2)⟩,
      fun xs hv hl => let ⟨w, hw⟩ := h3 (xs 0) (xs 1) (xs 2) hv hl; ⟨fun _ => w, hw⟩⟩⟩

theorem realize_wfAtomRel : A ⊨ wfAtomRel ↔ WFAtomRel A := by
  simp only [wfAtomRel, WFAtomRel, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun a r => h1 ![a, r],
      fun a ha => let ⟨ys, hy⟩ := h2 ![a] ha; ⟨ys 0, hy⟩, fun a r r' => h3 ![a, r, r']⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨fun xs => h1 (xs 0) (xs 1),
      fun xs ha => let ⟨r, hr⟩ := h2 (xs 0) ha; ⟨fun _ => r, hr⟩⟩,
      fun xs => h3 (xs 0) (xs 1) (xs 2)⟩⟩

theorem realize_wfArgs : A ⊨ wfArgs ↔ WFArgs A := by
  simp only [wfArgs, WFArgs, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, realize_argF, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun a j v => h1 ![a, j, v], fun a j v w => h2 ![a, j, v, w],
      fun a j j' v hv hl => let ⟨ys, hy⟩ := h3 ![a, j, j', v] hv hl; ⟨ys 0, hy⟩⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨fun xs => h1 (xs 0) (xs 1) (xs 2),
      fun xs => h2 (xs 0) (xs 1) (xs 2) (xs 3)⟩,
      fun xs hv hl => let ⟨w, hw⟩ := h3 (xs 0) (xs 1) (xs 2) (xs 3) hv hl; ⟨fun _ => w, hw⟩⟩⟩

theorem realize_wfNames : A ⊨ wfNames ↔ WFNames A := by
  simp only [wfNames, WFNames, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun x y hx hy hb => h1 ![x, y] hx hy fun ys => hb (ys 0),
      fun x y hx hy hb => h2 ![x, y] hx hy fun ys => hb (ys 0)⟩,
    fun ⟨h1, h2⟩ => ⟨fun xs hx hy hb => h1 (xs 0) (xs 1) hx hy fun j => hb fun _ => j,
      fun xs hx hy hb => h2 (xs 0) (xs 1) hx hy fun j => hb fun _ => j⟩⟩

/-- The well-formedness sentence expresses `WF`. -/
theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  unfold wfSentence WF
  simp only [Sentence.Realize, Formula.realize_inf]
  rw [← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize,
    ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize,
    realize_wfSorts, realize_wfOrder, realize_wfBits, realize_wfList, realize_wfList,
    realize_wfAtomRel, realize_wfArgs, realize_wfNames]
  tauto

end RealizeWF

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-! ### The bundled encoding -/

/-- **The encoding** of instances by finite structures (see the module docstring): the
universe `Univ i`, the relations computed by `relBool`, linear size bounds in one direction
and cubic ones in the other. -/
def encoding : Encoding Spec.L Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => relBool i R
  card_le := Encoding.linear_bound (c := 4) fun i => by
    rw [Nat.card_eq_fintype_card]
    exact card_univ_le i
  le_card := ⟨20, 3, fun i => by
    rw [Nat.card_eq_fintype_card]
    exact size_le_card i⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-- The encoded structure, on the universe `Univ i` itself. -/
instance encStr (i : Instance) : Spec.L.Structure (Univ i) := encoding.str i

instance encDec (i : Instance) {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ i) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (relBool i R x = true))

section EncodedRelations

variable {i : Instance}


theorem enc_relMap {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ i) :
    RelMap R x ↔ Spec.relBool i R x = true := Iff.rfl

theorem enc_atomL (x : Univ i) : AtomL x ↔ ∃ n, x = eAtomL n := by
  show isAtomL x = true ↔ _
  rcases x with ((a | a) | (v | r)) | (p | u) <;> simp [isAtomL, eAtomL]

theorem enc_atomR (x : Univ i) : AtomR x ↔ ∃ n, x = eAtomR n := by
  show isAtomR x = true ↔ _
  rcases x with ((a | a) | (v | r)) | (p | u) <;> simp [isAtomR, eAtomR]

theorem enc_isVar (x : Univ i) : IsVar x ↔ ∃ v, varOf? x = some v :=
  Option.isSome_iff_exists

theorem enc_isRel (x : Univ i) : IsRel x ↔ ∃ r, relOf? x = some r :=
  Option.isSome_iff_exists

theorem enc_isPos (x : Univ i) : IsPos x ↔ ∃ p, posOf? x = some p :=
  Option.isSome_iff_exists

theorem enc_isUnit (x : Univ i) : IsUnit x ↔ ∃ u, x = eUnit u := by
  show isUnit x = true ↔ _
  rcases x with ((a | a) | (v | r)) | (p | u) <;> simp [isUnit, eUnit]

theorem enc_lt (x y : Univ i) :
    Lt x y ↔ ∃ p p', posOf? x = some p ∧ posOf? y = some p' ∧ p < p' := by
  show (match posOf? x, posOf? y with
    | some p, some p' => decide (p < p')
    | _, _ => false) = true ↔ _
  rcases posOf? x with _ | p <;> rcases posOf? y with _ | p' <;> simp

theorem enc_bit (x y : Univ i) :
    Bit x y ↔
      ∃ m p, numOf? x = some m ∧ posOf? y = some p ∧ m.testBit p := by
  show (match numOf? x, posOf? y with
    | some m, some p => m.testBit p
    | _, _ => false) = true ↔ _
  rcases numOf? x with _ | m <;> rcases posOf? y with _ | p <;> simp

theorem enc_headL (x y : Univ i) :
    HeadL x y ↔
      ∃ p v, posOf? x = some p ∧ varOf? y = some v ∧ i.q.head[p]? = some v := by
  show (match posOf? x, varOf? y with
    | some p, some v => decide (i.q.head[p]? = some v)
    | _, _ => false) = true ↔ _
  rcases posOf? x with _ | p <;> rcases varOf? y with _ | v <;> simp

theorem enc_headR (x y : Univ i) :
    HeadR x y ↔
      ∃ p v, posOf? x = some p ∧ varOf? y = some v ∧ i.q'.head[p]? = some v := by
  show (match posOf? x, varOf? y with
    | some p, some v => decide (i.q'.head[p]? = some v)
    | _, _ => false) = true ↔ _
  rcases posOf? x with _ | p <;> rcases varOf? y with _ | v <;> simp

theorem enc_atomRel (x y : Univ i) :
    AtomRel x y ↔
      ∃ α r, atomOf? x = some α ∧ relOf? y = some r ∧ α.rel = r := by
  show (match atomOf? x, relOf? y with
    | some α, some r => decide (α.rel = r)
    | _, _ => false) = true ↔ _
  rcases atomOf? x with _ | α <;> rcases relOf? y with _ | r <;> simp [eq_comm]

theorem enc_arg (x y z : Univ i) :
    Arg x y z ↔ ∃ α p v, atomOf? x = some α ∧ posOf? y = some p ∧
      varOf? z = some v ∧ α.args[p]? = some v := by
  show (match atomOf? x, posOf? y, varOf? z with
    | some α, some p, some v => decide (α.args[p]? = some v)
    | _, _, _ => false) = true ↔ _
  rcases atomOf? x with _ | α <;> rcases posOf? y with _ | p <;> rcases varOf? z with _ | v <;>
    simp

theorem posOf?_eq_some {x : Univ i} {p : ℕ} :
    posOf? x = some p ↔ ∃ h : p < numPositions i, x = ePos ⟨p, h⟩ := by
  rcases x with ((a | a) | (v | r)) | (p' | u) <;> simp [posOf?, ePos]
  constructor
  · rintro rfl; exact ⟨p'.2, rfl⟩
  · rintro ⟨h, rfl⟩; rfl

theorem varOf?_eq_some {x : Univ i} {v : ℕ} :
    varOf? x = some v ↔ ∃ h : v ∈ (varList i).toFinset, x = eVar ⟨v, h⟩ := by
  rcases x with ((a | a) | (w | r)) | (p | u) <;> simp [varOf?, eVar]
  constructor
  · rintro rfl; exact ⟨List.mem_toFinset.1 w.2, rfl⟩
  · rintro ⟨h, rfl⟩; rfl

theorem relOf?_eq_some {x : Univ i} {r : ℕ} :
    relOf? x = some r ↔ ∃ h : r ∈ (relList i).toFinset, x = eRel ⟨r, h⟩ := by
  rcases x with ((a | a) | (w | r')) | (p | u) <;> simp [relOf?, eRel]
  constructor
  · rintro rfl; exact ⟨List.mem_toFinset.1 r'.2, rfl⟩
  · rintro ⟨h, rfl⟩; rfl

theorem numOf?_eq_some {x : Univ i} {m : ℕ} (h : numOf? x = some m) :
    m ∈ varList i ∨ m ∈ relList i := by
  rcases x with ((a | a) | (w | r)) | (p | u) <;> simp [numOf?] at h
  · subst h; exact Or.inl (List.mem_toFinset.1 w.2)
  · subst h; exact Or.inr (List.mem_toFinset.1 r.2)

theorem atomOf?_eq_some {x : Univ i} {α : Atom} :
    atomOf? x = some α ↔ (∃ n, x = eAtomL n ∧ i.q.body.get n = α) ∨
      (∃ n, x = eAtomR n ∧ i.q'.body.get n = α) := by
  rcases x with ((a | a) | (w | r)) | (p | u) <;> simp [atomOf?, eAtomL, eAtomR]

end EncodedRelations

/-! ### The encoded structure reads as the encoded instance -/

section EncodedReading

variable {i : Instance}

private theorem sum_testBit : ∀ (M m : ℕ), m < 2 ^ M →
    ∑ r ∈ Finset.range M, (if m.testBit r then 2 ^ r else 0) = m
  | 0, m, h => by simp at h; simp [h]
  | M + 1, m, h => by
    rw [Finset.sum_range_succ']
    have h2 : m / 2 < 2 ^ M := by rw [pow_succ] at h; omega
    have ih := sum_testBit M (m / 2) h2
    have hs : ∑ r ∈ Finset.range M, (if m.testBit (r + 1) then 2 ^ (r + 1) else 0) =
        2 * ∑ r ∈ Finset.range M, (if (m / 2).testBit r then 2 ^ r else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Nat.testBit_div_two]
      split_ifs <;> ring
    rw [hs, ih, Nat.testBit_zero]
    split_ifs with h0 <;> simp at h0 <;> omega

private theorem card_filter_pos {P : Univ i → Prop} [DecidablePred P] {Q : ℕ → Prop}
    [DecidablePred Q] (hP : ∀ x, P x ↔ ∃ p, posOf? x = some p ∧ Q p) :
    (Finset.univ.filter P).card = ((Finset.range (numPositions i)).filter Q).card := by
  refine Finset.card_bij (fun x _ => (posOf? x).getD 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨p, hp, hq⟩ := (hP x).1 hx
    obtain ⟨hlt, rfl⟩ := posOf?_eq_some.1 hp
    simp [posOf?, hlt, hq]
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨p, hp, -⟩ := (hP x).1 hx
    obtain ⟨p', hp', -⟩ := (hP y).1 hy
    obtain ⟨hlt, rfl⟩ := posOf?_eq_some.1 hp
    obtain ⟨hlt', rfl⟩ := posOf?_eq_some.1 hp'
    simp only [posOf?, Option.getD_some] at hxy
    subst hxy
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨ePos ⟨p, hp.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hP _).2 ⟨p, rfl, hp.2⟩

private theorem card_range_filter_lt {M t : ℕ} (h : t ≤ M) :
    ((Finset.range M).filter (· < t)).card = t := by
  have : (Finset.range M).filter (· < t) = Finset.range t := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem enc_numPos : numPos (Univ i) = numPositions i := by
  unfold numPos
  rw [card_filter_pos (Q := fun _ => True) fun x => by
    rw [enc_isPos]; simp]
  simp

theorem enc_rank (p : Fin (numPositions i)) : rank (ePos p : Univ i) = p.1 := by
  unfold rank
  rw [card_filter_pos (Q := (· < p.1)) fun x => by
    rw [enc_isPos, enc_lt]
    constructor
    · rintro ⟨⟨a, ha⟩, b, c, ha', hc, hbc⟩
      simp only [posOf?, Option.some.injEq] at hc
      subst hc
      exact ⟨b, ha', hbc⟩
    · rintro ⟨a, ha, hlt⟩
      exact ⟨⟨a, ha⟩, a, p.1, ha, rfl, hlt⟩]
  exact card_range_filter_lt p.2.le

theorem enc_numUnits : numUnits (Univ i) = i.k := by
  unfold numUnits
  have : (Finset.univ.filter fun u : Univ i => IsUnit u) =
      (Finset.univ : Finset (Fin i.k)).map ⟨eUnit, fun a b h => by simpa [eUnit] using h⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [enc_isUnit]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem enc_nameOf {z : Univ i} {m : ℕ} (hz : numOf? z = some m) :
    nameOf z = m := by
  have hsize : Nat.size m ≤ numPositions i := by
    rcases numOf?_eq_some hz with h | h
    · exact size_le_numPositions_of_var h
    · exact size_le_numPositions_of_rel h
  unfold nameOf
  rw [enc_numPos]
  conv_rhs => rw [← sum_testBit (numPositions i) m (Nat.size_le.1 hsize)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨j, hj, hb, hr'⟩
    obtain ⟨p, hp⟩ := (enc_isPos j).1 hj
    obtain ⟨hlt, rfl⟩ := posOf?_eq_some.1 hp
    rw [enc_rank] at hr'
    obtain ⟨m', p', hm', hp', hbit⟩ := (enc_bit _ _).1 hb
    rw [hz, Option.some.injEq] at hm'
    simp only [posOf?, Option.some.injEq] at hp'
    subst hm' hp' hr'
    exact hbit
  · intro hbit
    refine ⟨ePos ⟨r, hr⟩, (enc_isPos _).2 ⟨r, rfl⟩, (enc_bit _ _).2 ⟨m, r, hz, rfl, hbit⟩,
      enc_rank _⟩

theorem enc_readList {l : List ℕ} (hl : l.length ≤ numPositions i)
    (hmem : ∀ v ∈ l, v ∈ varList i) {H : Univ i → Univ i → Prop}
    [DecidableRel H]
    (hH : ∀ j v, H j v ↔ ∃ p v', posOf? j = some p ∧ varOf? v = some v' ∧ l[p]? = some v') :
    readList H = l := by
  have hlen : listLen H = l.length := by
    unfold listLen
    rw [card_filter_pos (Q := (· < l.length)) fun x => by
      rw [enc_isPos]
      constructor
      · rintro ⟨⟨p, hp⟩, v, hv⟩
        obtain ⟨p', v', hp', -, hl'⟩ := (hH x v).1 hv
        rw [hp, Option.some.injEq] at hp'
        subst hp'
        exact ⟨p, hp, (List.getElem?_eq_some_iff.1 hl').1⟩
      · rintro ⟨p, hp, hlt⟩
        refine ⟨⟨p, hp⟩, eVar ⟨l[p], List.mem_toFinset.2 (hmem _ (List.getElem_mem hlt))⟩,
          (hH _ _).2 ⟨p, l[p], hp, rfl, List.getElem?_eq_getElem hlt⟩⟩]
    exact card_range_filter_lt hl
  have hent : ∀ r (hr : r < l.length), entry H r = l[r] := fun r hr => by
    unfold entry
    have : ((Finset.univ.filter fun v : Univ i =>
        ∃ j, IsPos j ∧ H j v ∧ rank j = r).image nameOf) = {l[r]} := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨v, ⟨j, -, hjv, hrk⟩, rfl⟩
        obtain ⟨p, v', hp, hv, hl'⟩ := (hH j v).1 hjv
        obtain ⟨hlt, rfl⟩ := posOf?_eq_some.1 hp
        rw [enc_rank] at hrk
        subst hrk
        obtain ⟨hv', rfl⟩ := varOf?_eq_some.1 hv
        rw [enc_nameOf (m := v') rfl]
        rw [List.getElem?_eq_getElem hr, Option.some.injEq] at hl'
        exact hl'.symm
      · rintro rfl
        have hv : l[r] ∈ (varList i).toFinset := List.mem_toFinset.2 (hmem _ (List.getElem_mem hr))
        refine ⟨eVar ⟨l[r], hv⟩, ⟨ePos ⟨r, hr.trans_le hl⟩, (enc_isPos _).2 ⟨r, rfl⟩,
          (hH _ _).2 ⟨r, l[r], rfl, rfl, List.getElem?_eq_getElem hr⟩, enc_rank _⟩, ?_⟩
        exact enc_nameOf rfl
    rw [this]
    simp [minOr]
  unfold readList
  apply List.ext_getElem
  · simp [hlen]
  · intro r h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact hent r h2

private theorem mem_body_facts {α : Atom} (hα : α ∈ i.q.body ∨ α ∈ i.q'.body) :
    α.rel ∈ relList i ∧ α.args.length ∈ lenList i ∧ ∀ n ∈ α.args, n ∈ varList i := by
  rcases hα with hα | hα
  · refine ⟨?_, ?_, fun n hn => ?_⟩
    · simp only [relList, List.map_append, List.mem_append, List.mem_map]
      exact Or.inl ⟨α, hα, rfl⟩
    · simp only [lenList, List.map_append, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inl ⟨α, hα, rfl⟩))
    · simp only [varList, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨α, hα, hn⟩))
  · refine ⟨?_, ?_, fun n hn => ?_⟩
    · simp only [relList, List.map_append, List.mem_append, List.mem_map]
      exact Or.inr ⟨α, hα, rfl⟩
    · simp only [lenList, List.map_append, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨α, hα, rfl⟩))
    · simp only [varList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨α, hα, hn⟩

theorem enc_readAtom {x : Univ i} {α : Atom} (hx : atomOf? x = some α)
    (hα : α ∈ i.q.body ∨ α ∈ i.q'.body) : readAtom x = α := by
  obtain ⟨hrel, hlen, hargs⟩ := mem_body_facts hα
  have h1 : relName x = α.rel := by
    unfold relName
    have : ((Finset.univ.filter fun r : Univ i => AtomRel x r).image nameOf) = {α.rel} := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨α', r', hα', hr', he⟩ := (enc_atomRel _ _).1 hr
        rw [hx, Option.some.injEq] at hα'
        subst hα' he
        obtain ⟨-, rfl⟩ := relOf?_eq_some.1 hr'
        exact enc_nameOf rfl
      · rintro rfl
        refine ⟨eRel ⟨α.rel, List.mem_toFinset.2 hrel⟩,
          (enc_atomRel _ _).2 ⟨α, α.rel, hx, rfl, rfl⟩, enc_nameOf rfl⟩
    rw [this]
    simp [minOr]
  have h2 : readList (fun j v : Univ i => Arg x j v) = α.args :=
    enc_readList (mem_lenList_le hlen) hargs fun j v => by
      rw [enc_arg]
      constructor
      · rintro ⟨α', p, v', hα', hp, hv, ha⟩
        rw [hx, Option.some.injEq] at hα'
        subst hα'
        exact ⟨p, v', hp, hv, ha⟩
      · rintro ⟨p, v', hp, hv, ha⟩
        exact ⟨α, p, v', hx, hp, hv, ha⟩
  unfold readAtom
  rw [h1, h2]

theorem enc_reads : Reads (Univ i) i := by
  have hhead : ∀ n ∈ i.q.head, n ∈ varList i := fun n hn => by simp [varList, hn]
  have hhead' : ∀ n ∈ i.q'.head, n ∈ varList i := fun n hn => by simp [varList, hn]
  have hlen : i.q.head.length ≤ numPositions i := mem_lenList_le (by simp [lenList])
  have hlen' : i.q'.head.length ≤ numPositions i := mem_lenList_le (by simp [lenList])
  refine ⟨(enc_readList hlen hhead fun j v => enc_headL j v).symm,
    (enc_readList hlen' hhead' fun j v => enc_headR j v).symm, fun β => ?_, fun β => ?_,
    enc_numUnits.symm⟩
  · constructor
    · intro hβ
      obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hβ
      exact ⟨eAtomL n, (enc_atomL _).2 ⟨n, rfl⟩, enc_readAtom rfl (Or.inl hβ)⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨n, rfl⟩ := (enc_atomL _).1 ha
      rw [enc_readAtom rfl (Or.inl (List.get_mem _ _))]
      exact List.get_mem _ _
  · constructor
    · intro hβ
      obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hβ
      exact ⟨eAtomR n, (enc_atomR _).2 ⟨n, rfl⟩, enc_readAtom rfl (Or.inr hβ)⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨n, rfl⟩ := (enc_atomR _).1 ha
      rw [enc_readAtom rfl (Or.inr (List.get_mem _ _))]
      exact List.get_mem _ _

end EncodedReading

/-! ### The encoded structures are well-formed -/

section EncodedWF

variable {i : Instance}

private theorem posOf?_inj {x y : Univ i} {p : ℕ} (hx : posOf? x = some p)
    (hy : posOf? y = some p) : x = y := by
  obtain ⟨_, rfl⟩ := posOf?_eq_some.1 hx
  obtain ⟨_, rfl⟩ := posOf?_eq_some.1 hy
  rfl

private theorem varOf?_inj {x y : Univ i} {v : ℕ} (hx : varOf? x = some v)
    (hy : varOf? y = some v) : x = y := by
  obtain ⟨_, rfl⟩ := varOf?_eq_some.1 hx
  obtain ⟨_, rfl⟩ := varOf?_eq_some.1 hy
  rfl

private theorem relOf?_inj {x y : Univ i} {r : ℕ} (hx : relOf? x = some r)
    (hy : relOf? y = some r) : x = y := by
  obtain ⟨_, rfl⟩ := relOf?_eq_some.1 hx
  obtain ⟨_, rfl⟩ := relOf?_eq_some.1 hy
  rfl

private theorem numOf?_cases {x : Univ i} {m : ℕ} (h : numOf? x = some m) :
    varOf? x = some m ∨ relOf? x = some m := by
  rcases x with ((a | a) | (w | r)) | (p | u) <;> simp [numOf?, varOf?, relOf?] at h ⊢ <;>
    exact h

private theorem enc_isAtom {x : Univ i} {α : Atom} (h : atomOf? x = some α) :
    AtomL x ∨ AtomR x := by
  rcases atomOf?_eq_some.1 h with ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩
  · exact Or.inl ((enc_atomL _).2 ⟨n, rfl⟩)
  · exact Or.inr ((enc_atomR _).2 ⟨n, rfl⟩)

private theorem atomOf?_mem {x : Univ i} {α : Atom} (h : atomOf? x = some α) :
    α ∈ i.q.body ∨ α ∈ i.q'.body := by
  rcases atomOf?_eq_some.1 h with ⟨n, -, rfl⟩ | ⟨n, -, rfl⟩
  · exact Or.inl (List.get_mem _ _)
  · exact Or.inr (List.get_mem _ _)

private theorem enc_wfList_of {l : List ℕ} (hmem : ∀ v ∈ l, v ∈ varList i)
    {R : Spec.L.Relations 2}
    (hR : ∀ j v : Univ i, RelMap R ![j, v] ↔
      ∃ p a, posOf? j = some p ∧ varOf? v = some a ∧ l[p]? = some a) :
    WFList (Univ i) R := by
  refine ⟨fun j v h => ?_, fun j v w h1 h2 => ?_, fun j j' v h hl => ?_⟩
  · obtain ⟨p, a, hp, ha, -⟩ := (hR j v).1 h
    exact ⟨(enc_isPos j).2 ⟨p, hp⟩, (enc_isVar v).2 ⟨a, ha⟩⟩
  · obtain ⟨p, a, hp, ha, hl⟩ := (hR j v).1 h1
    obtain ⟨p', b, hp', hb, hl'⟩ := (hR j w).1 h2
    rw [hp, Option.some.injEq] at hp'
    subst hp'
    rw [hl, Option.some.injEq] at hl'
    subst hl'
    exact varOf?_inj ha hb
  · obtain ⟨p, a, hp, ha, hla⟩ := (hR j v).1 h
    obtain ⟨p₁, p₂, hp₁, hp₂, hlt⟩ := (enc_lt j' j).1 hl
    rw [hp, Option.some.injEq] at hp₂
    subst hp₂
    have hlen : p₁ < l.length := hlt.trans (List.getElem?_eq_some_iff.1 hla).1
    exact ⟨eVar ⟨l[p₁], List.mem_toFinset.2 (hmem _ (List.getElem_mem hlen))⟩,
      (hR _ _).2 ⟨p₁, l[p₁], hp₁, rfl, List.getElem?_eq_getElem hlen⟩⟩

private theorem enc_testBit {z : Univ i} {m : ℕ} (hz : numOf? z = some m) (r : ℕ)
    (hr : r < numPositions i) : m.testBit r = true ↔ Bit z (ePos ⟨r, hr⟩ : Univ i) := by
  rw [enc_bit]
  constructor
  · intro h
    exact ⟨m, r, hz, rfl, h⟩
  · rintro ⟨m', r', hm, hr', h⟩
    rw [hz, Option.some.injEq] at hm
    simp only [posOf?, Option.some.injEq] at hr'
    subst hm hr'
    exact h

private theorem enc_name_eq {x y : Univ i} {a b : ℕ} (hx : numOf? x = some a)
    (hy : numOf? y = some b) (h : ∀ j, Bit x j ↔ Bit y j) : a = b := by
  have hsize : ∀ {z : Univ i} {m : ℕ}, numOf? z = some m → m < 2 ^ numPositions i :=
    fun hz => by
      rcases numOf?_eq_some hz with h | h
      · exact Nat.size_le.1 (size_le_numPositions_of_var h)
      · exact Nat.size_le.1 (size_le_numPositions_of_rel h)
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < numPositions i
  · have := (enc_testBit hx r hr).trans ((h _).trans (enc_testBit hy r hr).symm)
    exact Bool.eq_iff_iff.2 this
  · have h2 : 2 ^ numPositions i ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((hsize hx).trans_le h2),
      Nat.testBit_eq_false_of_lt ((hsize hy).trans_le h2)]

theorem enc_wf : WF (Univ i) := by
  refine ⟨fun x => ?_, ⟨fun x y h => ?_, fun x h => ?_, fun x y z h1 h2 => ?_,
    fun x y hx hy => ?_⟩, fun x j h => ?_,
    enc_wfList_of (fun n hn => by simp [varList, hn]) fun j v => enc_headL j v,
    enc_wfList_of (fun n hn => by simp [varList, hn]) fun j v => enc_headR j v,
    ⟨fun a r h => ?_, fun a ha => ?_, fun a r r' h1 h2 => ?_⟩,
    ⟨fun a j v h => ?_, fun a j v w h1 h2 => ?_, fun a j j' v h hl => ?_⟩,
    ⟨fun x y hx hy hb => ?_, fun x y hx hy hb => ?_⟩⟩
  -- sorts
  · rcases x with ((a | a) | (v | r)) | (p | u) <;>
      simp [enc_atomL, enc_atomR, enc_isVar, enc_isRel, enc_isPos, enc_isUnit, varOf?, relOf?,
        posOf?, eAtomL, eAtomR, eUnit]
  -- order
  · obtain ⟨p, p', hp, hp', -⟩ := (enc_lt x y).1 h
    exact ⟨(enc_isPos x).2 ⟨p, hp⟩, (enc_isPos y).2 ⟨p', hp'⟩⟩
  · obtain ⟨p, p', hp, hp', hlt⟩ := (enc_lt x x).1 h
    rw [hp, Option.some.injEq] at hp'
    omega
  · obtain ⟨p, p', hp, hp', hlt⟩ := (enc_lt x y).1 h1
    obtain ⟨q, q', hq, hq', hlt'⟩ := (enc_lt y z).1 h2
    rw [hp', Option.some.injEq] at hq
    exact (enc_lt x z).2 ⟨p, q', hp, hq', by omega⟩
  · obtain ⟨p, hp⟩ := (enc_isPos x).1 hx
    obtain ⟨p', hp'⟩ := (enc_isPos y).1 hy
    rcases lt_trichotomy p p' with hlt | rfl | hlt
    · exact Or.inr (Or.inl ((enc_lt x y).2 ⟨p, p', hp, hp', hlt⟩))
    · exact Or.inl (posOf?_inj hp hp')
    · exact Or.inr (Or.inr ((enc_lt y x).2 ⟨p', p, hp', hp, hlt⟩))
  -- bits
  · obtain ⟨m, p, hm, hp, -⟩ := (enc_bit x j).1 h
    refine ⟨?_, (enc_isPos j).2 ⟨p, hp⟩⟩
    rcases numOf?_cases hm with h' | h'
    · exact Or.inl ((enc_isVar x).2 ⟨m, h'⟩)
    · exact Or.inr ((enc_isRel x).2 ⟨m, h'⟩)
  -- atom relations
  · obtain ⟨α, r', hα, hr, -⟩ := (enc_atomRel a r).1 h
    exact ⟨enc_isAtom hα, (enc_isRel r).2 ⟨r', hr⟩⟩
  · have hα : ∃ α, atomOf? a = some α := by
      rcases ha with ha | ha
      · obtain ⟨n, rfl⟩ := (enc_atomL a).1 ha; exact ⟨_, rfl⟩
      · obtain ⟨n, rfl⟩ := (enc_atomR a).1 ha; exact ⟨_, rfl⟩
    obtain ⟨α, hα⟩ := hα
    obtain ⟨hrel, -, -⟩ := mem_body_facts (atomOf?_mem hα)
    exact ⟨eRel ⟨α.rel, List.mem_toFinset.2 hrel⟩, (enc_atomRel _ _).2 ⟨α, α.rel, hα, rfl, rfl⟩⟩
  · obtain ⟨α, s, hα, hs, hrel⟩ := (enc_atomRel a r).1 h1
    obtain ⟨α', s', hα', hs', hrel'⟩ := (enc_atomRel a r').1 h2
    rw [hα, Option.some.injEq] at hα'
    subst hα' hrel hrel'
    exact relOf?_inj hs hs'
  -- arguments
  · obtain ⟨α, p, v', hα, hp, hv, -⟩ := (enc_arg a j v).1 h
    exact ⟨enc_isAtom hα, (enc_isPos j).2 ⟨p, hp⟩, (enc_isVar v).2 ⟨v', hv⟩⟩
  · obtain ⟨α, p, a₁, hα, hp, ha₁, hl₁⟩ := (enc_arg a j v).1 h1
    obtain ⟨α', p', a₂, hα', hp', ha₂, hl₂⟩ := (enc_arg a j w).1 h2
    rw [hα, Option.some.injEq] at hα'
    rw [hp, Option.some.injEq] at hp'
    subst hα' hp'
    rw [hl₁, Option.some.injEq] at hl₂
    subst hl₂
    exact varOf?_inj ha₁ ha₂
  · obtain ⟨α, p, a₁, hα, hp, ha₁, hl₁⟩ := (enc_arg a j v).1 h
    obtain ⟨p₁, p₂, hp₁, hp₂, hlt⟩ := (enc_lt j' j).1 hl
    rw [hp, Option.some.injEq] at hp₂
    subst hp₂
    obtain ⟨-, -, hargs⟩ := mem_body_facts (atomOf?_mem hα)
    have hlen : p₁ < α.args.length := hlt.trans (List.getElem?_eq_some_iff.1 hl₁).1
    exact ⟨eVar ⟨α.args[p₁], List.mem_toFinset.2 (hargs _ (List.getElem_mem hlen))⟩,
      (enc_arg _ _ _).2 ⟨α, p₁, α.args[p₁], hα, hp₁, rfl, List.getElem?_eq_getElem hlen⟩⟩
  -- names
  · obtain ⟨a, ha⟩ := (enc_isVar x).1 hx
    obtain ⟨b, hb'⟩ := (enc_isVar y).1 hy
    have hna : numOf? x = some a := by
      obtain ⟨_, rfl⟩ := varOf?_eq_some.1 ha; rfl
    have hnb : numOf? y = some b := by
      obtain ⟨_, rfl⟩ := varOf?_eq_some.1 hb'; rfl
    have := enc_name_eq hna hnb hb
    subst this
    exact varOf?_inj ha hb'
  · obtain ⟨a, ha⟩ := (enc_isRel x).1 hx
    obtain ⟨b, hb'⟩ := (enc_isRel y).1 hy
    have hna : numOf? x = some a := by
      obtain ⟨_, rfl⟩ := relOf?_eq_some.1 ha; rfl
    have hnb : numOf? y = some b := by
      obtain ⟨_, rfl⟩ := relOf?_eq_some.1 hb'; rfl
    have := enc_name_eq hna hnb hb
    subst this
    exact relOf?_inj ha hb'

end EncodedWF

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is a
well-formed structure on which `problem` holds. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun i => by
  have hp : problem (Univ i) ↔ IsYes i := problem_iff enc_reads
  change IsYes i ↔ (Univ i ⊨ wfSentence) ∧ problem (Univ i)
  exact ⟨fun h => ⟨realize_wfSentence.2 enc_wf, hp.2 h⟩, fun h => hp.1 h.2⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.L)

instance presDec {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

/-- The decoder: the instance read off a presented structure (`Spec.Reads`), the bodies
listing the atoms read off the `atomL` and `atomR` elements in the order of the
presentation. Every presented structure decodes. -/
def decode : Option Instance :=
  some ⟨⟨readList (fun j v : Fin S.card => HeadL j v),
      ((List.finRange S.card).filter fun a => decide (AtomL a)).map readAtom⟩,
    ⟨readList (fun j v : Fin S.card => HeadR j v),
      ((List.finRange S.card).filter fun a => decide (AtomR a)).map readAtom⟩,
    numUnits (Fin S.card)⟩

theorem decode_reads {i : Instance} (hi : i ∈ decode S) : Reads (Fin S.card) i := by
  rw [decode, Option.mem_def, Option.some.injEq] at hi
  subst hi
  refine ⟨rfl, rfl, fun α => ?_, fun α => ?_, rfl⟩ <;>
    simp [List.mem_map, List.mem_filter, List.mem_finRange]

end Decoder

/-- **The decoding** of presented structures into instances: the decoded instance is a
yes-instance exactly when `problem` holds of the presented structure. -/
def decoding : Decoding Spec.L wellFormed IsYes problem where
  dec := decode
  sound S _ hi := (problem_iff (decode_reads S hi)).symm
  total _ _ _ := rfl

/-! ### Examples -/

section Examples

/-- `q(x₅) :- R₇(x₅, x₆), R₇(x₆, x₆)`, `q'(x₅, x₆) :- R₂(x₅)`, `k = 3`. -/
private def exInstance : Instance :=
  ⟨⟨[5], [⟨7, [5, 6]⟩, ⟨7, [6, 6]⟩]⟩, ⟨[5, 6], [⟨2, [5]⟩]⟩, 3⟩

-- three atoms, two variables, two relation symbols, three positions, three units
#guard Fintype.card (Univ exInstance) = 13
-- the argument at position `1` of the first atom of `q` is `x₆`, not `x₅`
#guard relBool exInstance sdArg ![eAtomL ⟨0, by decide⟩, ePos ⟨1, by decide⟩, eVar ⟨6, by decide⟩]
#guard !relBool exInstance sdArg
  ![eAtomL ⟨0, by decide⟩, ePos ⟨1, by decide⟩, eVar ⟨5, by decide⟩]
-- `6 = 0b110`
#guard relBool exInstance sdBit ![eVar ⟨6, by decide⟩, ePos ⟨1, by decide⟩]
#guard !relBool exInstance sdBit ![eVar ⟨6, by decide⟩, ePos ⟨0, by decide⟩]

/-- A presented structure on eight elements: `q(x) :- R(x, y)`, `q'(x) :- R(x, x)`, `k = 1`,
with `x` (element `2`) writing `0`, `y` (element `3`) writing `1`, `R` (element `4`)
writing `0`, and positions `5 < 6`. -/
private def exPres : FinPresentation Spec.L where
  card := 8
  relBool := fun {n} R =>
    match n, R with
    | _, .atomL => fun x => x 0 == 0
    | _, .atomR => fun x => x 0 == 1
    | _, .var => fun x => x 0 == 2 || x 0 == 3
    | _, .rel => fun x => x 0 == 4
    | _, .pos => fun x => x 0 == 5 || x 0 == 6
    | _, .unit => fun x => x 0 == 7
    | _, .lt => fun x => x 0 == 5 && x 1 == 6
    | _, .bit => fun x => x 0 == 3 && x 1 == 5
    | _, .headL => fun x => x 0 == 5 && x 1 == 2
    | _, .headR => fun x => x 0 == 5 && x 1 == 2
    | _, .atomRel => fun x => (x 0 == 0 || x 0 == 1) && x 1 == 4
    | _, .arg => fun x =>
      (x 0 == 0 && x 1 == 5 && x 2 == 2) || (x 0 == 0 && x 1 == 6 && x 2 == 3) ||
        (x 0 == 1 && x 1 == 5 && x 2 == 2) || (x 0 == 1 && x 1 == 6 && x 2 == 2)

#guard (decode exPres).map (fun i => (i.q.head, i.q.body.map (fun α => (α.rel, α.args)),
    i.q'.head, i.q'.body.map (fun α => (α.rel, α.args)), i.k)) ==
  some ([0], [(0, [0, 1])], [0], [(0, [0, 0])], 1)

end Examples

end Spec

/-- **Proposition 5.21**: testing `sdi-dist(q, q') ≤ 1/k`, on well-formed encodings of
CQs `q`, `q'` and of a number `k` written in unary, is in `Π₂ᵖ` and is NP-hard. -/
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.PiP 2) ∧
  DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
