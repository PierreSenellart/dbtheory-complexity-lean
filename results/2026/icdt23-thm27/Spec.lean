import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Hierarchy

/-!
# Theorem 27 (Oriol, ICDT 2026): deciding `CQ¹¬_HT` membership is NP-hard

The instances of `Problem` (boolean queries with negated atoms) are encoded as finite
structures of the vocabulary `Spec.L`:

* one element per **entry** of the lists `pos` and `neg` (a repeated atom gives several
  entries), marked `posAtom` or `negAtom`;
* one element per **argument slot** (an entry and a position of its argument list), marked
  `var` or `cst` according to the term it holds;
* a **number line** of `width q` points (marked `num`), strictly ordered by `lt`; the point of
  rank `k` (the number of points before it) stands both for the argument position `k` and for
  the binary digit `k`;
* `arg a j s`: the slot `s` holds the argument of the entry `a` at the position `j`;
* `predBit a j` and `nameBit s j`: the binary digit `j` of the predicate name of `a`, resp. of
  the name of the term held by `s`, is `1`.

Predicate names, variable names and constant names are written in binary on the number line;
arities are the number of argument positions. `width q` is the largest arity, binary length of
a predicate name, or binary length of a term name occurring in `q`.

`Spec.problem` holds on a structure when it represents (`Spec.Represents`) a query that is a
yes-instance of `Problem.IsYes`. `Spec.wfSentence` is the first-order well-formedness condition,
and `Spec.decoding` reads a query back from any well-formed presented structure.
-/

namespace FirstOrder.Language

/-- The vocabulary of encoded queries: atom entries, argument slots, and an ordered number
line carrying argument positions and binary digits. -/
fo_language cqNeg with cqn where
  /-- `posAtom a`: `a` is an entry of the list of positive atoms. -/
  posAtom : 1
  /-- `negAtom a`: `a` is an entry of the list of negated atoms. -/
  negAtom : 1
  /-- `var s`: `s` is an argument slot holding a variable. -/
  var : 1
  /-- `cst s`: `s` is an argument slot holding a constant. -/
  cst : 1
  /-- `num j`: `j` is a point of the number line. -/
  num : 1
  /-- `lt i j`: the point `i` comes before the point `j` on the number line. -/
  lt : 2
  /-- `predBit a j`: the binary digit of rank `j` of the predicate name of `a` is `1`. -/
  predBit : 2
  /-- `arg a j s`: the argument of `a` at the position of rank `j` is held by the slot `s`. -/
  arg : 3
  /-- `nameBit s j`: the binary digit of rank `j` of the name held by `s` is `1`. -/
  nameBit : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of encoded queries. -/
abbrev L : Language := Language.cqNeg

section Predicates

variable {A : Type} [L.Structure A]

/-- `a` is a positive atom entry. -/
def PosAtom (a : A) : Prop := RelMap cqnPosAtom ![a]
/-- `a` is a negated atom entry. -/
def NegAtom (a : A) : Prop := RelMap cqnNegAtom ![a]
/-- `s` is a slot holding a variable. -/
def IsVar (s : A) : Prop := RelMap cqnVar ![s]
/-- `s` is a slot holding a constant. -/
def IsCst (s : A) : Prop := RelMap cqnCst ![s]
/-- `j` is a point of the number line. -/
def Num (j : A) : Prop := RelMap cqnNum ![j]
/-- `i` comes before `j` on the number line. -/
def Lt (i j : A) : Prop := RelMap cqnLt ![i, j]
/-- The digit of rank `j` of the predicate name of `a` is `1`. -/
def PredBit (a j : A) : Prop := RelMap cqnPredBit ![a, j]
/-- The argument of `a` at the position of rank `j` is held by `s`. -/
def Arg (a j s : A) : Prop := RelMap cqnArg ![a, j, s]
/-- The digit of rank `j` of the name held by `s` is `1`. -/
def NameBit (s j : A) : Prop := RelMap cqnNameBit ![s, j]

/-- The rank of `j`: the number of points of the number line before it. -/
noncomputable def rank (j : A) : ℕ := Nat.card {i : A // Num i ∧ Lt i j}

/-- `e` carries the number `n` through the digit relation `R`: the digit `k` of `n` is `1`
exactly when `R e j` holds for some point `j` of rank `k`. -/
def EncodesNum (R : A → A → Prop) (e : A) (n : ℕ) : Prop :=
  ∀ k, n.testBit k = true ↔ ∃ j, Num j ∧ rank j = k ∧ R e j

/-- The slot `s` holds the term `t`: a variable if `s` is marked as one, a constant otherwise,
named by the number its digits carry. -/
def EncodesTerm (s : A) : QTerm → Prop
  | .var v => IsVar s ∧ EncodesNum NameBit s v
  | .cst c => ¬IsVar s ∧ EncodesNum NameBit s c

/-- The entry `a` is the atom `α`: its digits carry the predicate name, its argument positions
are the points of rank below the arity, and the slot at the position of rank `k` holds the
`k`-th argument. -/
def EncodesAtom (a : A) (α : Atom QTerm) : Prop :=
  EncodesNum PredBit a α.pred ∧
  (∀ k, k < α.args.length ↔ ∃ j s, Num j ∧ rank j = k ∧ Arg a j s) ∧
  ∀ k (hk : k < α.args.length) (j s : A), Num j → rank j = k → Arg a j s →
    EncodesTerm s α.args[k]

end Predicates

/-- The structure `A` represents the query `q`: the positive (negated) atoms of `q` are the
atoms carried by the positive (negated) entries of `A`, and each list has as many entries as
`A` has entries of its kind. -/
def Represents (A : Type) [L.Structure A] (q : Query) : Prop :=
  (∀ α, α ∈ q.pos ↔ ∃ a : A, PosAtom a ∧ EncodesAtom a α) ∧
  (∀ α, α ∈ q.neg ↔ ∃ a : A, NegAtom a ∧ EncodesAtom a α) ∧
  q.pos.length = Nat.card {a : A // PosAtom a} ∧
  q.neg.length = Nat.card {a : A // NegAtom a}

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)

private theorem relMap_equiv₃' (r : L.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

private theorem posAtom_equiv (a : A) : PosAtom (e a) ↔ PosAtom a :=
  (relMap_equiv₁ e _ a).symm
private theorem negAtom_equiv (a : A) : NegAtom (e a) ↔ NegAtom a :=
  (relMap_equiv₁ e _ a).symm
private theorem isVar_equiv (a : A) : IsVar (e a) ↔ IsVar a :=
  (relMap_equiv₁ e _ a).symm
private theorem num_equiv (a : A) : Num (e a) ↔ Num a :=
  (relMap_equiv₁ e _ a).symm
private theorem lt_equiv (a b : A) : Lt (e a) (e b) ↔ Lt a b :=
  (relMap_equiv₂ e _ a b).symm
private theorem predBit_equiv (a b : A) : PredBit (e a) (e b) ↔ PredBit a b :=
  (relMap_equiv₂ e _ a b).symm
private theorem nameBit_equiv (a b : A) : NameBit (e a) (e b) ↔ NameBit a b :=
  (relMap_equiv₂ e _ a b).symm
private theorem arg_equiv (a b c : A) : Arg (e a) (e b) (e c) ↔ Arg a b c :=
  (relMap_equiv₃' e _ a b c).symm

private theorem rank_equiv (j : A) : rank (e j) = rank j := by
  unfold rank
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun i => by
    change _ ↔ Num (e i) ∧ Lt (e i) (e j)
    rw [num_equiv, lt_equiv])).symm

private theorem encodesNum_equiv {RA : A → A → Prop} {RB : B → B → Prop}
    (hR : ∀ x y, RB (e x) (e y) ↔ RA x y) (a : A) (n : ℕ) :
    EncodesNum RB (e a) n ↔ EncodesNum RA a n := by
  unfold EncodesNum
  refine forall_congr' fun k => ?_
  rw [(EquivLike.surjective e).exists]
  simp only [num_equiv, rank_equiv, hR]

private theorem encodesTerm_equiv (s : A) (t : QTerm) :
    EncodesTerm (e s) t ↔ EncodesTerm s t := by
  cases t <;> simp only [EncodesTerm, isVar_equiv, encodesNum_equiv e (nameBit_equiv e)]

private theorem encodesAtom_equiv (a : A) (α : Atom QTerm) :
    EncodesAtom (e a) α ↔ EncodesAtom a α := by
  unfold EncodesAtom
  rw [encodesNum_equiv e (predBit_equiv e)]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun k => ?_)
    (forall_congr' fun k => forall_congr' fun hk => ?_))
  · rw [(EquivLike.surjective e).exists₂]
    simp only [num_equiv, rank_equiv, arg_equiv]
  · rw [(EquivLike.surjective e).forall₂]
    simp only [num_equiv, rank_equiv, arg_equiv, encodesTerm_equiv]

private theorem represents_equiv (e : A ≃[L] B) (q : Query) : Represents B q ↔ Represents A q := by
  unfold Represents
  have hp : Nat.card {b : B // PosAtom b} = Nat.card {a : A // PosAtom a} :=
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun a => (posAtom_equiv e a).symm)).symm
  have hn : Nat.card {b : B // NegAtom b} = Nat.card {a : A // NegAtom a} :=
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun a => (negAtom_equiv e a).symm)).symm
  rw [hp, hn]
  simp only [(EquivLike.surjective e).exists, posAtom_equiv, negAtom_equiv, encodesAtom_equiv]

end Iso

/-- The problem on structures: the structure represents a query of `CQ¹¬_HT`, i.e. a
yes-instance of `Problem.IsYes`. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ q : Query, Represents A q ∧ IsYes q
  iso_invariant e := exists_congr fun q => and_congr_left' (represents_equiv e q).symm

/-- `IsYes` depends only on which atoms are positive, which are negated, and on the number of
negated entries. -/
theorem isYes_congr {q q' : Query} (hpos : ∀ α, α ∈ q.pos ↔ α ∈ q'.pos)
    (hneg : ∀ α, α ∈ q.neg ↔ α ∈ q'.neg) (hlen : q.neg.length = q'.neg.length) :
    IsYes q ↔ IsYes q' := by
  simp only [IsYes, InCQ1Neg, Safe, SatisfiesHomTheorem, Contained, Problem.Hom, Satisfies, hpos, hneg,
    hlen]

section Uniqueness

variable {A : Type} [L.Structure A]

theorem encodesNum_unique {R : A → A → Prop} {e : A} {n m : ℕ} (hn : EncodesNum R e n)
    (hm : EncodesNum R e m) : n = m :=
  Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr ((hn k).trans (hm k).symm)

theorem encodesTerm_unique {s : A} {t t' : QTerm} (ht : EncodesTerm s t)
    (ht' : EncodesTerm s t') : t = t' := by
  cases t <;> cases t' <;> simp only [EncodesTerm] at ht ht'
  · rw [encodesNum_unique ht.2 ht'.2]
  · exact absurd ht.1 ht'.1
  · exact absurd ht'.1 ht.1
  · rw [encodesNum_unique ht.2 ht'.2]

theorem encodesAtom_unique {a : A} {α β : Atom QTerm} (hα : EncodesAtom a α)
    (hβ : EncodesAtom a β) : α = β := by
  obtain ⟨p, l⟩ := α
  obtain ⟨p', l'⟩ := β
  obtain ⟨hp, hl, ht⟩ := hα
  obtain ⟨hp', hl', ht'⟩ := hβ
  have hlen : l.length = l'.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Nat.lt_irrefl _ ((hl _).mpr ((hl' _).mp h))
    · exact Nat.lt_irrefl _ ((hl' _).mpr ((hl _).mp h))
  dsimp only at hp hl ht hp' hl' ht' hlen
  obtain rfl := encodesNum_unique hp hp'
  obtain rfl := List.ext_getElem hlen fun k h1 h2 => by
    obtain ⟨j, s, hj, hr, hs⟩ := (hl k).mp h1
    exact encodesTerm_unique (ht k h1 j s hj hr hs) (ht' k h2 j s hj hr hs)
  rfl

/-- Two queries represented by the same structure are both yes-instances or both
no-instances. -/
theorem isYes_of_represents {q q' : Query} (h : Represents A q) (h' : Represents A q') :
    IsYes q ↔ IsYes q' :=
  isYes_congr (fun α => (h.1 α).trans (h'.1 α).symm) (fun α => (h.2.1 α).trans (h'.2.1 α).symm)
    (h.2.2.2.trans h'.2.2.2.symm)

end Uniqueness

/-! ### The encoding -/

/-- The name of a term. -/
def termName : QTerm → ℕ
  | .var v => v
  | .cst c => c

/-- Whether a term is a variable. -/
def termIsVar : QTerm → Bool
  | .var _ => true
  | .cst _ => false

/-- The largest element of a list of numbers (`0` for the empty list). -/
def listMax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_listMax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [listMax, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem listMax_le_sum (l : List ℕ) : listMax l ≤ l.sum := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih =>
    simp only [listMax, List.foldr_cons, List.sum_cons] at *
    exact max_le (Nat.le_add_right _ _) (ih.trans (Nat.le_add_left _ _))

theorem sum_map_le {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sum_map_le_mul {α : Type} {l : List α} {f : α → ℕ} {c : ℕ} (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih fun x hx => h x (by simp [hx])
    have := h a (by simp)
    omega

theorem length_le_sum_map {α : Type} {l : List α} {f : α → ℕ} (h : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  simpa using sum_map_le (f := fun _ => 1) h

theorem sum_map_one_add_mul {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => (1 + f x) * c).sum = (l.length + (l.map f).sum) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

theorem sum_fin_getElem {α : Type} (l : List α) (f : α → ℕ) :
    ∑ i : Fin l.length, f l[i] = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- The number of points of the number line an atom needs: its arity, and the binary length of
its predicate name and of the names of its arguments. -/
def atomWidth (α : Atom QTerm) : ℕ :=
  max α.args.length (max (Nat.size α.pred) (listMax (α.args.map fun t => Nat.size (termName t))))

/-- The length of the number line of the encoding of a query: the largest `atomWidth` of its
atoms. -/
def width (q : Query) : ℕ :=
  max (listMax (q.pos.map atomWidth)) (listMax (q.neg.map atomWidth))

/-- The atom entries of a query: the indices of its positive list, then those of its negated
list. -/
abbrev Entry (q : Query) : Type := Fin q.pos.length ⊕ Fin q.neg.length

/-- The atom at an entry. -/
def entryAtom (q : Query) : Entry q → Atom QTerm
  | .inl i => q.pos[i]
  | .inr i => q.neg[i]

/-- The argument slots of a query: an entry and an argument position of its atom. -/
abbrev Slot (q : Query) : Type := Σ a : Entry q, Fin (entryAtom q a).args.length

/-- The term held by a slot. -/
def slotTerm (q : Query) (s : Slot q) : QTerm := (entryAtom q s.1).args[s.2]

/-- The universe of the encoding of a query: its atom entries, its argument slots, and the
points `0, …, width q - 1` of the number line. -/
abbrev Univ (q : Query) : Type := Entry q ⊕ Slot q ⊕ Fin (width q)

/-- The encoder: the relations of the encoded structure, as computations. -/
def relBool (q : Query) {n : ℕ} (R : L.Relations n) : (Fin n → Univ q) → Bool :=
  match n, R with
  | _, .posAtom => fun x => match x 0 with
    | .inl (.inl _) => true
    | _ => false
  | _, .negAtom => fun x => match x 0 with
    | .inl (.inr _) => true
    | _ => false
  | _, .var => fun x => match x 0 with
    | .inr (.inl s) => termIsVar (slotTerm q s)
    | _ => false
  | _, .cst => fun x => match x 0 with
    | .inr (.inl s) => !termIsVar (slotTerm q s)
    | _ => false
  | _, .num => fun x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .lt => fun x => match x 0, x 1 with
    | .inr (.inr i), .inr (.inr j) => decide (i < j)
    | _, _ => false
  | _, .predBit => fun x => match x 0, x 1 with
    | .inl a, .inr (.inr j) => (entryAtom q a).pred.testBit j
    | _, _ => false
  | _, .arg => fun x => match x 0, x 1, x 2 with
    | .inl a, .inr (.inr j), .inr (.inl s) => decide (s.1 = a ∧ s.2.val = j.val)
    | _, _, _ => false
  | _, .nameBit => fun x => match x 0, x 1 with
    | .inr (.inl s), .inr (.inr j) => (termName (slotTerm q s)).testBit j
    | _, _ => false

section Bounds

theorem qterm_size (t : QTerm) : QTerm.size t = 1 + Nat.size (termName t) := by
  cases t <;> rfl

theorem args_length_le_atom_size (α : Atom QTerm) : α.args.length ≤ Atom.size α := by
  have := length_le_sum_map (l := α.args) (f := QTerm.size) fun t _ => by
    rw [qterm_size]; omega
  unfold Atom.size
  omega

theorem atomWidth_le_size (α : Atom QTerm) : atomWidth α ≤ Atom.size α := by
  have h1 := args_length_le_atom_size α
  have h2 : listMax (α.args.map fun t => Nat.size (termName t)) ≤ (α.args.map QTerm.size).sum :=
    (listMax_le_sum _).trans (sum_map_le fun t _ => by rw [qterm_size]; omega)
  unfold atomWidth
  unfold Atom.size at *
  exact max_le h1 (max_le (by omega) (by omega))

theorem one_le_atom_size (α : Atom QTerm) : 1 ≤ Atom.size α := by
  unfold Atom.size; omega

theorem atomWidth_le_width (q : Query) (a : Entry q) : atomWidth (entryAtom q a) ≤ width q := by
  unfold width
  rcases a with i | i
  · exact (le_listMax (List.mem_map_of_mem (List.getElem_mem i.2))).trans (le_max_left _ _)
  · exact (le_listMax (List.mem_map_of_mem (List.getElem_mem i.2))).trans (le_max_right _ _)

theorem atom_size_le (q : Query) (a : Entry q) :
    Atom.size (entryAtom q a) ≤ (1 + (entryAtom q a).args.length) * (1 + width q) := by
  have hw := atomWidth_le_width q a
  set α := entryAtom q a
  have hp : Nat.size α.pred ≤ width q :=
    (le_max_left _ _ |>.trans (le_max_right _ _)).trans hw
  have ht : (α.args.map QTerm.size).sum ≤ α.args.length * (1 + width q) :=
    sum_map_le_mul fun t ht => by
      rw [qterm_size]
      have : Nat.size (termName t) ≤ atomWidth α :=
        (le_listMax (List.mem_map_of_mem (f := fun t => Nat.size (termName t)) ht)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      omega
  unfold Atom.size
  nlinarith

theorem card_univ (q : Query) : Fintype.card (Univ q) =
    q.pos.length + q.neg.length + ((q.pos.map fun α => α.args.length).sum +
      (q.neg.map fun α => α.args.length).sum) + width q := by
  have h : ∀ n : ℕ, ∀ inst : Fintype (Fin n), @Fintype.card (Fin n) inst = n := by
    intro n inst
    rw [Subsingleton.elim inst (Fin.fintype n), Fintype.card_fin]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_sum_type, h]
  rw [← sum_fin_getElem, ← sum_fin_getElem]
  simp only [entryAtom]
  ring

theorem sum_le_of_mem (q : Query) (l : List (Atom QTerm))
    (hl : ∀ α ∈ l, ∃ a : Entry q, entryAtom q a = α) :
    (l.map Atom.size).sum ≤ (l.length + (l.map fun α => α.args.length).sum) * (1 + width q) := by
  rw [← sum_map_one_add_mul]
  exact sum_map_le fun α hα => by
    obtain ⟨a, rfl⟩ := hl α hα
    exact atom_size_le q a

theorem card_le_aux (q : Query) : Fintype.card (Univ q) ≤ 3 * (Problem.size q + 1) := by
    rw [card_univ]
    have h1 := length_le_sum_map (l := q.pos) (f := Atom.size) fun α _ => one_le_atom_size α
    have h2 := length_le_sum_map (l := q.neg) (f := Atom.size) fun α _ => one_le_atom_size α
    have h3 := sum_map_le (l := q.pos) fun α _ => args_length_le_atom_size α
    have h4 := sum_map_le (l := q.neg) fun α _ => args_length_le_atom_size α
    have h5 : width q ≤ (q.pos.map Atom.size).sum + (q.neg.map Atom.size).sum := by
      unfold width
      have := (listMax_le_sum _).trans (sum_map_le (l := q.pos) fun α _ => atomWidth_le_size α)
      have := (listMax_le_sum _).trans (sum_map_le (l := q.neg) fun α _ => atomWidth_le_size α)
      omega
    unfold Problem.size
    omega

theorem le_card_aux (q : Query) : Problem.size q ≤ 1 * (Fintype.card (Univ q) + 1) ^ 2 := by
    rw [card_univ]
    have h1 := sum_le_of_mem q q.pos fun α hα => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
      exact ⟨.inl ⟨i, hi⟩, rfl⟩
    have h2 := sum_le_of_mem q q.neg fun α hα => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
      exact ⟨.inr ⟨i, hi⟩, rfl⟩
    unfold Problem.size
    have key : ∀ a b c d w s1 s2 : ℕ, s1 ≤ (a + c) * (1 + w) → s2 ≤ (b + d) * (1 + w) →
        1 + s1 + s2 ≤ 1 * (a + b + (c + d) + w + 1) ^ 2 := by
      intros; nlinarith
    exact key _ _ _ _ _ _ _ h1 h2

end Bounds

/-- The structure that the encoder puts on the universe of a query. -/
instance univStr (q : Query) : L.Structure (Univ q) where
  funMap f := isEmptyElim f
  RelMap R x := relBool q R x = true

/-- The encoding of queries. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ q := Univ q
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool q {_} R := relBool q R
  card_le := Encoding.linear_bound (c := 3) fun q => by
    rw [Nat.card_eq_fintype_card]
    exact card_le_aux q
  le_card := ⟨1, 2, fun q => by
    rw [Nat.card_eq_fintype_card]
    exact le_card_aux q⟩

theorem encoding_size : encoding.size = Problem.size := rfl

section Encoded

variable {q : Query}

theorem relMap_univ {n : ℕ} (R : L.Relations n) (x : Fin n → Univ q) :
    RelMap R x ↔ relBool q R x = true := Iff.rfl

theorem posAtom_univ (x : Univ q) : PosAtom x ↔ ∃ i, x = .inl (.inl i) := by
  rcases x with (i | i) | s | j <;> simp [PosAtom, relMap_univ, relBool]

theorem negAtom_univ (x : Univ q) : NegAtom x ↔ ∃ i, x = .inl (.inr i) := by
  rcases x with (i | i) | s | j <;> simp [NegAtom, relMap_univ, relBool]

theorem num_univ (x : Univ q) : Num x ↔ ∃ j, x = .inr (.inr j) := by
  rcases x with (i | i) | s | j <;> simp [Num, relMap_univ, relBool]

theorem isVar_univ (x : Univ q) :
    IsVar x ↔ ∃ s, x = .inr (.inl s) ∧ termIsVar (slotTerm q s) = true := by
  rcases x with (i | i) | s | j <;> simp [IsVar, relMap_univ, relBool]

theorem isCst_univ (x : Univ q) :
    IsCst x ↔ ∃ s, x = .inr (.inl s) ∧ termIsVar (slotTerm q s) = false := by
  rcases x with (i | i) | s | j <;> simp [IsCst, relMap_univ, relBool]

theorem lt_univ (x y : Univ q) :
    Lt x y ↔ ∃ i j, x = .inr (.inr i) ∧ y = .inr (.inr j) ∧ i < j := by
  rcases x with (i | i) | s | i <;> rcases y with (j | j) | t | j <;>
    simp [Lt, relMap_univ, relBool]

theorem predBit_univ (x y : Univ q) :
    PredBit x y ↔ ∃ a j, x = .inl a ∧ y = .inr (.inr j) ∧
      (entryAtom q a).pred.testBit j = true := by
  rcases x with a | s | i <;> rcases y with b | t | j <;> simp [PredBit, relMap_univ, relBool]

theorem nameBit_univ (x y : Univ q) :
    NameBit x y ↔ ∃ s j, x = .inr (.inl s) ∧ y = .inr (.inr j) ∧
      (termName (slotTerm q s)).testBit j = true := by
  rcases x with a | s | i <;> rcases y with b | t | j <;> simp [NameBit, relMap_univ, relBool]

theorem arg_univ (x y z : Univ q) :
    Arg x y z ↔ ∃ (a : Entry q) (k : Fin (entryAtom q a).args.length) (j : Fin (width q)),
      x = .inl a ∧ y = .inr (.inr j) ∧ z = .inr (.inl ⟨a, k⟩) ∧ k.val = j.val := by
  rcases x with a | s | i <;> rcases y with b | t | j <;> rcases z with c | ⟨a', k⟩ | l <;>
    simp only [Arg, relMap_univ, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.false_eq_true,
      reduceCtorEq, false_and, and_false, exists_false, decide_eq_true_eq,
      Sum.inl.injEq, Sum.inr.injEq, exists_and_left, exists_eq_left']
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨k, rfl, h⟩
  · rintro ⟨k', h1, h⟩
    cases h1
    exact ⟨rfl, h⟩

theorem natCard_eq_of_bij {α β : Type} (P : α → Prop) (f : β → α) (hf : Function.Injective f)
    (hP : ∀ x, P x ↔ ∃ b, x = f b) : Nat.card {x // P x} = Nat.card β :=
  (Nat.card_congr (Equiv.ofBijective (fun b => (⟨f b, (hP _).mpr ⟨b, rfl⟩⟩ : {x // P x}))
    ⟨fun b b' h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨b, rfl⟩ := (hP x).mp hx
      exact ⟨b, rfl⟩⟩)).symm

theorem rank_univ (j : Fin (width q)) : rank (.inr (.inr j) : Univ q) = j.val := by
  unfold rank
  rw [natCard_eq_of_bij _ (fun i : {i : Fin (width q) // i < j} => (.inr (.inr i.1) : Univ q))
    (fun a b h => Subtype.ext (by simpa using h)) fun x => ?_]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fin.card_Iio]
    congr 1
    ext
    simp
  · simp only [num_univ, lt_univ]
    constructor
    · rintro ⟨⟨i, rfl⟩, i', j', h1, h2, h3⟩
      simp only [Sum.inr.injEq] at h1 h2
      subst h1 h2
      exact ⟨⟨i, h3⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, i, j, rfl, rfl, hi⟩

theorem encodesNum_univ {R : Univ q → Univ q → Prop} {e : Univ q} {n : ℕ}
    (hn : n.size ≤ width q) (hR : ∀ y, R e y ↔ ∃ j, y = .inr (.inr j) ∧ n.testBit j = true) :
    EncodesNum R e n := by
  intro k
  constructor
  · intro hk
    have : k < width q := lt_of_lt_of_le (Nat.lt_size.mpr (Nat.ge_two_pow_of_testBit hk)) hn
    exact ⟨.inr (.inr ⟨k, this⟩), (num_univ _).mpr ⟨_, rfl⟩, rank_univ _,
      (hR _).mpr ⟨_, rfl, hk⟩⟩
  · rintro ⟨y, -, hr, hy⟩
    obtain ⟨j, rfl, hj⟩ := (hR y).mp hy
    rw [rank_univ] at hr
    subst hr
    exact hj

theorem width_ge (a : Entry q) :
    (entryAtom q a).args.length ≤ width q ∧ (entryAtom q a).pred.size ≤ width q ∧
      ∀ t ∈ (entryAtom q a).args, (termName t).size ≤ width q := by
  have hw := atomWidth_le_width q a
  unfold atomWidth at hw
  refine ⟨(le_max_left _ _).trans hw, ((le_max_left _ _).trans (le_max_right _ _)).trans hw,
    fun t ht => ?_⟩
  exact ((le_listMax (List.mem_map_of_mem (f := fun t => Nat.size (termName t)) ht)).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hw

theorem encodesTerm_slot (s : Slot q) : EncodesTerm (.inr (.inl s) : Univ q) (slotTerm q s) := by
  have hsize : (termName (slotTerm q s)).size ≤ width q :=
    (width_ge s.1).2.2 _ (List.getElem_mem _)
  have hR : ∀ y : Univ q, NameBit (.inr (.inl s)) y ↔
      ∃ j, y = .inr (.inr j) ∧ (termName (slotTerm q s)).testBit j = true := by
    intro y
    rw [nameBit_univ]
    constructor
    · rintro ⟨s', j, h1, rfl, h⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h1
      subst h1
      exact ⟨j, rfl, h⟩
    · rintro ⟨j, rfl, h⟩
      exact ⟨s, j, rfl, rfl, h⟩
  generalize ht : slotTerm q s = t at hsize hR
  cases t with
  | var v =>
    exact ⟨(isVar_univ _).mpr ⟨s, rfl, by rw [ht]; rfl⟩, encodesNum_univ hsize hR⟩
  | cst c =>
    refine ⟨fun h => ?_, encodesNum_univ hsize hR⟩
    obtain ⟨s', h1, h2⟩ := (isVar_univ _).mp h
    simp only [Sum.inr.injEq, Sum.inl.injEq] at h1
    subst h1
    rw [ht] at h2
    exact Bool.noConfusion h2

theorem encodesAtom_entry (a : Entry q) :
    EncodesAtom (.inl a : Univ q) (entryAtom q a) := by
  obtain ⟨hlen, hpred, -⟩ := width_ge a
  refine ⟨encodesNum_univ hpred fun y => ?_, fun k => ⟨fun hk => ?_, ?_⟩, ?_⟩
  · rw [predBit_univ]
    constructor
    · rintro ⟨a', j, h1, rfl, h⟩
      simp only [Sum.inl.injEq] at h1
      subst h1
      exact ⟨j, rfl, h⟩
    · rintro ⟨j, rfl, h⟩
      exact ⟨a, j, rfl, rfl, h⟩
  · exact ⟨.inr (.inr ⟨k, lt_of_lt_of_le hk hlen⟩), .inr (.inl ⟨a, ⟨k, hk⟩⟩),
      (num_univ _).mpr ⟨_, rfl⟩, rank_univ _, (arg_univ _ _ _).mpr ⟨a, ⟨k, hk⟩, _, rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨j, s, -, hr, hs⟩
    obtain ⟨a', k', j', h1, rfl, rfl, hk⟩ := (arg_univ _ _ _).mp hs
    simp only [Sum.inl.injEq] at h1
    subst h1
    rw [rank_univ] at hr
    rw [← hr, ← hk]
    exact k'.2
  · intro k hk j s _ hr hs
    obtain ⟨a', k', j', h1, rfl, rfl, hk'⟩ := (arg_univ _ _ _).mp hs
    simp only [Sum.inl.injEq] at h1
    subst h1
    rw [rank_univ] at hr
    have : (entryAtom q a).args[k] = slotTerm q ⟨a, k'⟩ := by
      simp only [slotTerm, Fin.getElem_fin]
      congr 1
      omega
    rw [this]
    exact encodesTerm_slot _

theorem represents_univ (q : Query) : Represents (Univ q) q := by
  refine ⟨fun α => ⟨fun h => ?_, fun ⟨x, hx, he⟩ => ?_⟩, fun α => ⟨fun h => ?_, fun ⟨x, hx, he⟩ => ?_⟩,
    ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨.inl (.inl ⟨i, hi⟩), (posAtom_univ _).mpr ⟨_, rfl⟩, encodesAtom_entry (.inl ⟨i, hi⟩)⟩
  · obtain ⟨i, rfl⟩ := (posAtom_univ x).mp hx
    rw [encodesAtom_unique he (encodesAtom_entry _)]
    exact List.getElem_mem _
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨.inl (.inr ⟨i, hi⟩), (negAtom_univ _).mpr ⟨_, rfl⟩, encodesAtom_entry (.inr ⟨i, hi⟩)⟩
  · obtain ⟨i, rfl⟩ := (negAtom_univ x).mp hx
    rw [encodesAtom_unique he (encodesAtom_entry _)]
    exact List.getElem_mem _
  · rw [natCard_eq_of_bij _ (fun i => (.inl (.inl i) : Univ q)) (fun a b h => by simpa using h)
      posAtom_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [natCard_eq_of_bij _ (fun i => (.inl (.inr i) : Univ q)) (fun a b h => by simpa using h)
      negAtom_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Encoded

/-! ### Well-formedness -/

/-- Well-formedness, as a first-order sentence: every element has exactly one kind (positive
entry, negated entry, variable slot, constant slot, point of the number line); the relations
only link elements of the expected kinds; `lt` is a strict linear order of the number line; an
entry has at most one slot per argument position; and the argument positions of an entry are
downward closed along the number line. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, (cqnPosAtom(x) ∨ cqnNegAtom(x) ∨ cqnVar(x) ∨ cqnCst(x) ∨ cqnNum(x)) ∧
        ¬ (cqnPosAtom(x) ∧ cqnNegAtom(x)) ∧ ¬ (cqnPosAtom(x) ∧ cqnVar(x)) ∧
        ¬ (cqnPosAtom(x) ∧ cqnCst(x)) ∧ ¬ (cqnPosAtom(x) ∧ cqnNum(x)) ∧
        ¬ (cqnNegAtom(x) ∧ cqnVar(x)) ∧ ¬ (cqnNegAtom(x) ∧ cqnCst(x)) ∧
        ¬ (cqnNegAtom(x) ∧ cqnNum(x)) ∧ ¬ (cqnVar(x) ∧ cqnCst(x)) ∧
        ¬ (cqnVar(x) ∧ cqnNum(x)) ∧ ¬ (cqnCst(x) ∧ cqnNum(x))) ∧
    (∀ x y, cqnLt(x, y) → cqnNum(x) ∧ cqnNum(y)) ∧
    (∀ a j, cqnPredBit(a, j) → (cqnPosAtom(a) ∨ cqnNegAtom(a)) ∧ cqnNum(j)) ∧
    (∀ s j, cqnNameBit(s, j) → (cqnVar(s) ∨ cqnCst(s)) ∧ cqnNum(j)) ∧
    (∀ a j s, cqnArg(a, j, s) →
      (cqnPosAtom(a) ∨ cqnNegAtom(a)) ∧ cqnNum(j) ∧ (cqnVar(s) ∨ cqnCst(s))) ∧
    (∀ x, ¬ cqnLt(x, x)) ∧
    (∀ x y z, cqnLt(x, y) ∧ cqnLt(y, z) → cqnLt(x, z)) ∧
    (∀ x y, cqnNum(x) ∧ cqnNum(y) → cqnLt(x, y) ∨ x ≐ y ∨ cqnLt(y, x)) ∧
    (∀ a j s t, cqnArg(a, j, s) ∧ cqnArg(a, j, t) → s ≐ t) ∧
    (∀ a j s i, cqnArg(a, j, s) ∧ cqnLt(i, j) → ∃ t, cqnArg(a, i, t))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- The well-formedness condition, read on a structure. -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, (PosAtom x ∨ NegAtom x ∨ IsVar x ∨ IsCst x ∨ Num x) ∧
    ¬(PosAtom x ∧ NegAtom x) ∧ ¬(PosAtom x ∧ IsVar x) ∧ ¬(PosAtom x ∧ IsCst x) ∧
    ¬(PosAtom x ∧ Num x) ∧ ¬(NegAtom x ∧ IsVar x) ∧ ¬(NegAtom x ∧ IsCst x) ∧
    ¬(NegAtom x ∧ Num x) ∧ ¬(IsVar x ∧ IsCst x) ∧ ¬(IsVar x ∧ Num x) ∧ ¬(IsCst x ∧ Num x)) ∧
  (∀ x y : A, Lt x y → Num x ∧ Num y) ∧
  (∀ a j : A, PredBit a j → (PosAtom a ∨ NegAtom a) ∧ Num j) ∧
  (∀ s j : A, NameBit s j → (IsVar s ∨ IsCst s) ∧ Num j) ∧
  (∀ a j s : A, Arg a j s → (PosAtom a ∨ NegAtom a) ∧ Num j ∧ (IsVar s ∨ IsCst s)) ∧
  (∀ x : A, ¬Lt x x) ∧
  (∀ x y z : A, Lt x y ∧ Lt y z → Lt x z) ∧
  (∀ x y : A, Num x ∧ Num y → Lt x y ∨ x = y ∨ Lt y x) ∧
  (∀ a j s t : A, Arg a j s ∧ Arg a j t → s = t) ∧
  (∀ a j s i : A, Arg a j s ∧ Lt i j → ∃ t, Arg a i t)

theorem fun_vec3 {α β : Type*} (f : α → β) (a b c : α) :
    (fun i => f (![a, b, c] i)) = ![f a, f b, f c] := by
  funext i
  fin_cases i <;> rfl

theorem fin_cons_two {α : Type*} {n : ℕ} (a : α) (p : Fin (n + 2) → α) :
    (Fin.cons a p : Fin (n + 3) → α) 2 = p 1 := rfl

theorem fin_cons_three {α : Type*} {n : ℕ} (a : α) (p : Fin (n + 3) → α) :
    (Fin.cons a p : Fin (n + 4) → α) 3 = p 2 := rfl

theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, WF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, fun_vec3, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, fin_cons_two, fin_cons_three, PosAtom, NegAtom, IsVar, IsCst, Num, Lt,
    PredBit, NameBit, Arg]

/-- Encoded queries are well-formed. -/
theorem wf_univ (q : Query) : WF (Univ q) := by
  refine ⟨fun x => ?_, fun x y h => ?_, fun a j h => ?_, fun s j h => ?_, fun a j s h => ?_,
    fun x h => ?_, fun x y z h => ?_, fun x y h => ?_, fun a j s t h => ?_, fun a j s i h => ?_⟩
  · rcases x with (i | i) | s | j
    · simp [posAtom_univ, negAtom_univ, isVar_univ, isCst_univ, num_univ]
    · simp [posAtom_univ, negAtom_univ, isVar_univ, isCst_univ, num_univ]
    · cases h : termIsVar (slotTerm q s) <;>
        simp [posAtom_univ, negAtom_univ, isVar_univ, isCst_univ, num_univ, h]
    · simp [posAtom_univ, negAtom_univ, isVar_univ, isCst_univ, num_univ]
  · obtain ⟨i, j, rfl, rfl, -⟩ := (lt_univ x y).mp h
    exact ⟨(num_univ _).mpr ⟨_, rfl⟩, (num_univ _).mpr ⟨_, rfl⟩⟩
  · obtain ⟨a', j', rfl, rfl, -⟩ := (predBit_univ _ _).mp h
    refine ⟨?_, (num_univ _).mpr ⟨_, rfl⟩⟩
    rcases a' with i | i
    · exact Or.inl ((posAtom_univ _).mpr ⟨_, rfl⟩)
    · exact Or.inr ((negAtom_univ _).mpr ⟨_, rfl⟩)
  · obtain ⟨s', j', rfl, rfl, -⟩ := (nameBit_univ _ _).mp h
    refine ⟨?_, (num_univ _).mpr ⟨_, rfl⟩⟩
    cases hv : termIsVar (slotTerm q s')
    · exact Or.inr ((isCst_univ _).mpr ⟨_, rfl, hv⟩)
    · exact Or.inl ((isVar_univ _).mpr ⟨_, rfl, hv⟩)
  · obtain ⟨a', k, j', rfl, rfl, rfl, -⟩ := (arg_univ _ _ _).mp h
    refine ⟨?_, (num_univ _).mpr ⟨_, rfl⟩, ?_⟩
    · rcases a' with i | i
      · exact Or.inl ((posAtom_univ _).mpr ⟨_, rfl⟩)
      · exact Or.inr ((negAtom_univ _).mpr ⟨_, rfl⟩)
    · cases hv : termIsVar (slotTerm q ⟨a', k⟩)
      · exact Or.inr ((isCst_univ _).mpr ⟨_, rfl, hv⟩)
      · exact Or.inl ((isVar_univ _).mpr ⟨_, rfl, hv⟩)
  · obtain ⟨i, j, h1, h2, h3⟩ := (lt_univ x x).mp h
    rw [h1] at h2
    simp only [Sum.inr.injEq] at h2
    subst h2
    exact lt_irrefl _ h3
  · obtain ⟨i, j, rfl, rfl, hij⟩ := (lt_univ x y).mp h.1
    obtain ⟨j', k, hj, rfl, hjk⟩ := (lt_univ _ z).mp h.2
    simp only [Sum.inr.injEq] at hj
    subst hj
    exact (lt_univ _ _).mpr ⟨_, _, rfl, rfl, hij.trans hjk⟩
  · obtain ⟨i, rfl⟩ := (num_univ x).mp h.1
    obtain ⟨j, rfl⟩ := (num_univ y).mp h.2
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl ((lt_univ _ _).mpr ⟨_, _, rfl, rfl, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((lt_univ _ _).mpr ⟨_, _, rfl, rfl, hij⟩))
  · obtain ⟨a1, k1, j1, rfl, rfl, rfl, hk1⟩ := (arg_univ _ _ _).mp h.1
    obtain ⟨a2, k2, j2, h3, h4, rfl, hk2⟩ := (arg_univ _ _ _).mp h.2
    simp only [Sum.inl.injEq, Sum.inr.injEq] at h3 h4
    subst h3 h4
    obtain rfl : k1 = k2 := Fin.ext (hk1.trans hk2.symm)
    rfl
  · obtain ⟨a1, k1, j1, rfl, rfl, rfl, hk1⟩ := (arg_univ _ _ _).mp h.1
    obtain ⟨i', j', rfl, hj, hij⟩ := (lt_univ _ _).mp h.2
    simp only [Sum.inr.injEq] at hj
    subst hj
    have hlt : i'.val < (entryAtom q a1).args.length := by
      have := k1.2
      rw [Fin.lt_def] at hij
      omega
    exact ⟨.inr (.inl ⟨a1, ⟨i'.val, hlt⟩⟩), (arg_univ _ _ _).mpr ⟨a1, ⟨i'.val, hlt⟩, i', rfl, rfl, rfl, rfl⟩⟩

theorem faithful_aux (q : Query) : IsYes q ↔ (wellFormed ⊓ problem) (Univ q) :=
  ⟨fun h => ⟨(realize_wfSentence _).mpr (wf_univ q), q, represents_univ q, h⟩,
    fun ⟨_, _, hr, hy⟩ => (isYes_of_represents (represents_univ q) hr).mpr hy⟩

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) :=
  fun q => faithful_aux q

/-! ### Ranks on well-ordered number lines -/

/-- The part of well-formedness that reading a query off a structure relies on: `lt` is a
strict linear order of the number line, an entry has at most one slot per position, and the
positions of an entry are downward closed. -/
def DecodeFacts (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, Num x → ¬Lt x x) ∧
  (∀ x y z : A, Num x → Num y → Num z → Lt x y → Lt y z → Lt x z) ∧
  (∀ x y : A, Num x → Num y → Lt x y ∨ x = y ∨ Lt y x) ∧
  (∀ a j s t : A, Num j → Arg a j s → Arg a j t → s = t) ∧
  (∀ a j s i : A, Num j → Num i → Arg a j s → Lt i j → ∃ t, Arg a i t)

theorem decodeFacts_of_wf {A : Type} [L.Structure A] (h : WF A) : DecodeFacts A := by
  obtain ⟨-, -, -, -, -, hirr, htr, htot, hfun, hdown⟩ := h
  exact ⟨fun x _ => hirr x, fun x y z _ _ _ h1 h2 => htr x y z ⟨h1, h2⟩,
    fun x y hx hy => htot x y ⟨hx, hy⟩, fun a j s t _ h1 h2 => hfun a j s t ⟨h1, h2⟩,
    fun a j s i _ _ h1 h2 => hdown a j s i ⟨h1, h2⟩⟩

section Rank

variable {A : Type} [L.Structure A] [Fintype A]

open Classical in
theorem rank_eq_card (j : A) : rank j = (Finset.univ.filter fun i => Num i ∧ Lt i j).card := by
  rw [rank, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem rank_le_card (j : A) : rank j ≤ Fintype.card A := by
  classical
  rw [rank_eq_card]
  exact Finset.card_filter_le _ _

variable (hD : DecodeFacts A)
include hD

theorem rank_lt_of_lt {x y : A} (hx : Num x) (hy : Num y) (h : Lt x y) : rank x < rank y := by
  classical
  rw [rank_eq_card, rank_eq_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, ?_, ?_⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hD.2.1 i x y hi.1 hx hy hi.2 h⟩
  · simp [hx, h]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ => hD.1 x hx

theorem rank_inj {x y : A} (hx : Num x) (hy : Num y) (h : rank x = rank y) : x = y := by
  rcases hD.2.2.1 x y hx hy with hlt | heq | hlt
  · exact absurd h (rank_lt_of_lt hD hx hy hlt).ne
  · exact heq
  · exact absurd h (rank_lt_of_lt hD hy hx hlt).ne'

theorem lt_of_rank_lt {x y : A} (hx : Num x) (hy : Num y) (h : rank x < rank y) : Lt x y := by
  rcases hD.2.2.1 x y hx hy with hlt | rfl | hlt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd h (rank_lt_of_lt hD hy hx hlt).not_gt

theorem exists_rank {y : A} (hy : Num y) {k : ℕ} (hk : k < rank y) :
    ∃ x : A, Num x ∧ rank x = k := by
  classical
  set T := Finset.univ.filter fun i : A => Num i ∧ Lt i y
  have hsub : T.image (rank (A := A)) ⊆ Finset.range (rank y) := by
    intro r hr
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨x, ⟨hx, hxy⟩, rfl⟩ := hr
    exact Finset.mem_range.mpr (rank_lt_of_lt hD hx hy hxy)
  have hcard : (T.image (rank (A := A))).card = rank y := by
    rw [Finset.card_image_of_injOn, ← rank_eq_card]
    intro x hx x' hx' h
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    exact rank_inj hD hx.1 hx'.1 h
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have : k ∈ T.image (rank (A := A)) := heq ▸ Finset.mem_range.mpr hk
  simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := this
  exact ⟨x, hx, rfl⟩

end Rank

/-! ### The decoder -/

/-- The number whose binary digits are the list, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBits l)

theorem testBit_ofBits (l : List Bool) (k : ℕ) : (ofBits l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [ofBits]
  | cons b l ih =>
    cases k with
    | zero => simp [ofBits]
    | succ k => simp [ofBits, Nat.testBit_bit_succ, ih]

/-- The first element of `Fin n` satisfying `p`, if any. -/
def findFin {n : ℕ} (p : Fin n → Bool) : Option (Fin n) := (List.finRange n).find? p

theorem findFin_spec {n : ℕ} {p : Fin n → Bool} {x : Fin n} (h : findFin p = some x) :
    p x = true :=
  List.find?_some h

theorem findFin_exists {n : ℕ} {p : Fin n → Bool} (h : ∃ x, p x = true) :
    ∃ y, findFin p = some y := by
  obtain ⟨x, hx⟩ := h
  have : (findFin p).isSome := List.find?_isSome.mpr ⟨x, List.mem_finRange x, hx⟩
  exact Option.isSome_iff_exists.mp this

section Decoder

variable (S : FinPresentation L)

/-- The rank of a point of a presented structure, computed. -/
def rankC (j : Fin S.card) : ℕ :=
  (Finset.univ.filter fun i => S.relBool cqnNum ![i] = true ∧ S.relBool cqnLt ![i, j] = true).card

/-- The number carried by `e` through the digit relation `R`, computed. -/
def numC (R : Fin S.card → Fin S.card → Bool) (e : Fin S.card) : ℕ :=
  ofBits (List.ofFn fun k : Fin (S.card + 1) =>
    decide (∃ j, S.relBool cqnNum ![j] = true ∧ rankC S j = k.val ∧ R e j = true))

/-- The term held by a slot, computed. -/
def termC (s : Fin S.card) : QTerm :=
  if S.relBool cqnVar ![s] then .var (numC S (fun s j => S.relBool cqnNameBit ![s, j]) s)
  else .cst (numC S (fun s j => S.relBool cqnNameBit ![s, j]) s)

/-- The argument of the entry `a` at the position of rank `k`, computed. -/
def argC (a : Fin S.card) (k : ℕ) : QTerm :=
  match findFin fun j => S.relBool cqnNum ![j] && decide (rankC S j = k) &&
      (List.finRange S.card).any fun s => S.relBool cqnArg ![a, j, s] with
  | none => .var 0
  | some j =>
    match findFin fun s => S.relBool cqnArg ![a, j, s] with
    | none => .var 0
    | some s => termC S s

/-- The arity of the entry `a`, computed: the number of ranks carrying an argument. -/
def arityC (a : Fin S.card) : ℕ :=
  ((Finset.range (S.card + 1)).filter fun k => ∃ j s : Fin S.card,
    S.relBool cqnNum ![j] = true ∧ rankC S j = k ∧ S.relBool cqnArg ![a, j, s] = true).card

/-- The atom carried by the entry `a`, computed. -/
def atomC (a : Fin S.card) : Atom QTerm :=
  ⟨numC S (fun a j => S.relBool cqnPredBit ![a, j]) a, List.ofFn fun k : Fin (arityC S a) => argC S a k⟩

/-- The query read off a presented structure: the atoms of its positive entries and of its
negated entries, in the order of the presentation. -/
def queryC : Query :=
  ⟨((Finset.univ.filter fun a => S.relBool cqnPosAtom ![a] = true).sort).map (atomC S),
    ((Finset.univ.filter fun a => S.relBool cqnNegAtom ![a] = true).sort).map (atomC S)⟩

/-- `DecodeFacts` on a presented structure, stated on the computed relations. -/
def Good : Prop :=
  (∀ x : Fin S.card, S.relBool cqnNum ![x] = true → ¬S.relBool cqnLt ![x, x] = true) ∧
  (∀ x y z : Fin S.card, S.relBool cqnNum ![x] = true → S.relBool cqnNum ![y] = true →
    S.relBool cqnNum ![z] = true → S.relBool cqnLt ![x, y] = true →
    S.relBool cqnLt ![y, z] = true → S.relBool cqnLt ![x, z] = true) ∧
  (∀ x y : Fin S.card, S.relBool cqnNum ![x] = true → S.relBool cqnNum ![y] = true →
    S.relBool cqnLt ![x, y] = true ∨ x = y ∨ S.relBool cqnLt ![y, x] = true) ∧
  (∀ a j s t : Fin S.card, S.relBool cqnNum ![j] = true → S.relBool cqnArg ![a, j, s] = true →
    S.relBool cqnArg ![a, j, t] = true → s = t) ∧
  (∀ a j s i : Fin S.card, S.relBool cqnNum ![j] = true → S.relBool cqnNum ![i] = true →
    S.relBool cqnArg ![a, j, s] = true → S.relBool cqnLt ![i, j] = true →
    ∃ t, S.relBool cqnArg ![a, i, t] = true)

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Decidable (Good S) := by
  unfold Good
  infer_instance

theorem good_iff : Good S ↔ DecodeFacts (Fin S.card) := Iff.rfl

/-- The decoder: the query read off the presented structure, when the structure passes the
check `Good`. -/
def decode : Option Problem.Instance :=
  if Good S then some (queryC S) else none

end Decoder

theorem mem_iff_lt_card {T : Finset ℕ} (h : ∀ k ∈ T, ∀ k' < k, k' ∈ T) (k : ℕ) :
    k ∈ T ↔ k < T.card := by
  constructor
  · intro hk
    have : Finset.range (k + 1) ⊆ T := fun m hm =>
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).lt_or_eq.elim (h k hk m) (· ▸ hk)
    simpa using Finset.card_le_card this
  · intro hk
    by_contra hn
    have : T ⊆ Finset.range k := fun m hm => Finset.mem_range.mpr (by
      by_contra hm'
      rcases (Nat.le_of_not_lt hm').lt_or_eq with hlt | rfl
      · exact hn (h m hm k hlt)
      · exact hn hm)
    have := Finset.card_le_card this
    simp at this
    omega

section DecoderCorrect

variable (S : FinPresentation L)

theorem rank_eq_rankC (j : Fin S.card) : rank j = rankC S j := by
  classical
  rw [rank_eq_card, rankC]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem encodesNum_numC (R : Fin S.card → Fin S.card → Bool) (e : Fin S.card) :
    EncodesNum (fun x y => R x y = true) e (numC S R e) := by
  intro k
  rw [numC, testBit_ofBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hk : k < S.card + 1
  · simp only [hk, ↓reduceDIte, Option.getD_some, decide_eq_true_eq, rank_eq_rankC]
    rfl
  · simp only [hk, ↓reduceDIte, Option.getD_none, Bool.false_eq_true, false_iff]
    rintro ⟨j, -, rfl, -⟩
    have := rank_le_card j
    simp only [Fintype.card_fin] at this
    omega

theorem encodesTerm_termC (s : Fin S.card) : EncodesTerm s (termC S s) := by
  unfold termC
  split
  · next h => exact ⟨h, encodesNum_numC S _ s⟩
  · next h => exact ⟨h, encodesNum_numC S _ s⟩

variable {S}

theorem arityC_spec (hD : DecodeFacts (Fin S.card)) (a : Fin S.card) (k : ℕ) :
    k < arityC S a ↔ ∃ j s : Fin S.card, Num j ∧ rank j = k ∧ Arg a j s := by
  have hT : ∀ k, k ∈ (Finset.range (S.card + 1)).filter (fun k => ∃ j s : Fin S.card,
      S.relBool cqnNum ![j] = true ∧ rankC S j = k ∧ S.relBool cqnArg ![a, j, s] = true) ↔
      ∃ j s : Fin S.card, Num j ∧ rank j = k ∧ Arg a j s := by
    intro k
    simp only [Finset.mem_filter, Finset.mem_range, ← rank_eq_rankC]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨j, -, -, rfl, -⟩ := h
      have := rank_le_card j
      simp only [Fintype.card_fin] at this
      omega
  unfold arityC
  rw [← mem_iff_lt_card, hT]
  intro k hk k' hk'
  rw [hT] at hk ⊢
  obtain ⟨j, s, hj, rfl, hs⟩ := hk
  obtain ⟨x, hx, rfl⟩ := exists_rank hD hj hk'
  obtain ⟨t, ht⟩ := hD.2.2.2.2 a j s x hj hx hs (lt_of_rank_lt hD hx hj hk')
  exact ⟨x, t, hx, rfl, ht⟩

theorem argC_eq (hD : DecodeFacts (Fin S.card)) {a j s : Fin S.card} (hj : Num j)
    (hs : Arg a j s) : argC S a (rank j) = termC S s := by
  unfold argC
  obtain ⟨j', hj'⟩ := findFin_exists (p := fun j' => S.relBool cqnNum ![j'] &&
      decide (rankC S j' = rank j) &&
      (List.finRange S.card).any fun s => S.relBool cqnArg ![a, j', s])
    ⟨j, by simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
      true_and, ← rank_eq_rankC]; exact ⟨⟨hj, trivial⟩, s, hs⟩⟩
  have hspec := findFin_spec hj'
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← rank_eq_rankC] at hspec
  obtain rfl : j' = j := rank_inj hD hspec.1.1 hj hspec.1.2
  obtain ⟨s', hs'⟩ := findFin_exists (p := fun s' => S.relBool cqnArg ![a, j', s']) ⟨s, hs⟩
  obtain rfl : s' = s := hD.2.2.2.1 a j' s' s hj (findFin_spec hs') hs
  simp only [hj', hs']

theorem encodesAtom_atomC (hD : DecodeFacts (Fin S.card)) (a : Fin S.card) :
    EncodesAtom a (atomC S a) := by
  refine ⟨encodesNum_numC S _ a, fun k => ?_, fun k hk j s hj hr hs => ?_⟩
  · simp only [atomC, List.length_ofFn]
    exact arityC_spec hD a k
  · simp only [atomC, List.getElem_ofFn]
    subst hr
    rw [argC_eq hD hj hs]
    exact encodesTerm_termC S s

theorem represents_queryC (hD : DecodeFacts (Fin S.card)) : Represents (Fin S.card) (queryC S) := by
  classical
  have hmem : ∀ (P : Fin S.card → Prop) [DecidablePred P] (α : Atom QTerm),
      α ∈ ((Finset.univ.filter P).sort).map (atomC S) ↔ ∃ a, P a ∧ EncodesAtom a α := by
    intro P _ α
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, encodesAtom_atomC hD a⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, encodesAtom_unique (encodesAtom_atomC hD a) he⟩
  have hlen : ∀ (P : Fin S.card → Prop) [DecidablePred P],
      (((Finset.univ.filter P).sort).map (atomC S)).length = Nat.card {a // P a} := by
    intro P _
    rw [List.length_map, Finset.length_sort, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact ⟨hmem _, hmem _, hlen _, hlen _⟩

end DecoderCorrect

/-- The decoding of well-formed structures into queries. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split_ifs at hi with hG
    · cases hi
      have hr := represents_queryC ((good_iff S).mp hG)
      exact ⟨fun h => ⟨_, hr, h⟩, fun ⟨_, hr', hy⟩ => (isYes_of_represents hr hr').mpr hy⟩
    · exact absurd hi (by simp)
  total S _ hW := by
    have hG : Good S := (good_iff S).mpr (decodeFacts_of_wf ((realize_wfSentence _).mp hW))
    unfold decode
    simp only [hG, ↓reduceIte]
    rfl

end Spec

/-- Theorem 27 of the paper: deciding `CQ¹¬_HT` membership is NP-hard. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
