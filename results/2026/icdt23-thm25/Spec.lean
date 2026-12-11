import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Exponential.Classes

/-!
# Uniform one-boundedness of full-deds, on finite structures

The problem of `Problem.lean` (Oriol, ICDT 2026, Theorem 25: given a full-ded `t`, is `t`
uniformly one-bounded?) as a decision problem on finite structures of the relational
vocabulary `Language.fullDed`.

A dependency `t` is encoded (`Spec.encoding`) on a universe with

* one element per atom occurrence of `lhs ++ rhs`, marked `lhsAtom` or `rhsAtom`;
* one element per argument position of each atom, related to its atom by `arg`, ordered
  among the positions of the same atom by `lt`, and marked `isVar` when it holds a
  variable;
* one element per bit position `0, …, w - 1`, marked `bitPos` and ordered by significance
  by `lt`, where `w` is the largest binary length of a name occurring in `t`.

Names (predicate names, indices of variables and of constants) are written in binary:
`bit x b` holds when the name carried by `x` (the predicate name of the atom `x`, or the
index of the term at the argument position `x`) has a `1` at the bit position `b`.

`Spec.Represents A t` reads a dependency off a structure: the atoms of each side of `t`
are those denoted by the elements marked for that side. `Spec.problem` holds on a
structure representing a yes-instance; `Spec.wfSentence` cuts out the structures of the shape
of an encoding, and `Spec.decoding` reads a dependency back from a presented well-formed
structure.
-/

namespace FirstOrder

namespace Language

/-- The relational language of dependencies. The universe holds one element per atom
occurrence of the dependency, one element per argument position of each atom, and one
element per bit position of the binary names. -/
fo_language fullDed with fd where
  /-- `lhsAtom x`: `x` is an atom of the left-hand side. -/
  lhsAtom : 1
  /-- `rhsAtom x`: `x` is an atom of the right-hand side. -/
  rhsAtom : 1
  /-- `arg x p`: `p` is an argument position of the atom `x`. -/
  arg : 2
  /-- `isVar p`: the argument position `p` holds a variable (otherwise a constant). -/
  isVar : 1
  /-- `bitPos b`: `b` is a bit position. -/
  bitPos : 1
  /-- `bit x b`: the binary name carried by `x` (the predicate name of an atom, the
  index of the term of an argument position) has a `1` at the bit position `b`. -/
  bit : 2
  /-- `lt x y`: `x` comes before `y`, among the argument positions of one atom (their
  order in the argument list) and among the bit positions (by significance). -/
  lt : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem. -/
abbrev L : Language := Language.fullDed

/-! ### Auxiliary functions on concrete instances -/

/-- The index of a term (the name of the variable or of the constant). -/
def termIdx : Problem.Term → ℕ
  | .var v => v
  | .const c => c

/-- Whether a term is a variable. -/
def termIsVar : Problem.Term → Bool
  | .var _ => true
  | .const _ => false

/-- The atoms of both sides, the left-hand side first. -/
def atomList (t : Problem.Instance) : List Problem.Atom := t.lhs ++ t.rhs

/-- The largest binary length of a name in an atom (its predicate name and the indices
of its terms). -/
def atomWidth (a : Problem.Atom) : ℕ :=
  (a.args.map fun u => Nat.size (termIdx u)).foldr max (Nat.size a.pred)

/-- The number of bit positions: the largest binary length of a name in the dependency. -/
def width (t : Problem.Instance) : ℕ :=
  ((atomList t).map atomWidth).foldr max 0

/-- The number of arguments of the `k`-th atom. -/
abbrev arity (t : Problem.Instance) (k : Fin (atomList t).length) : ℕ :=
  (atomList t)[k].args.length

/-- The universe of the encoding of `t`: atom occurrences, argument positions, and bit
positions. -/
abbrev Univ (t : Problem.Instance) : Type :=
  Fin (atomList t).length ⊕ (Σ k : Fin (atomList t).length, Fin (arity t k)) ⊕
    Fin (width t)

/-- The element of an atom occurrence. -/
def atomEl {t : Problem.Instance} (k : Fin (atomList t).length) : Univ t := .inl k

/-- The element of an argument position. -/
def argEl {t : Problem.Instance} (q : Σ k : Fin (atomList t).length, Fin (arity t k)) :
    Univ t := .inr (.inl q)

/-- The element of a bit position. -/
def bitEl {t : Problem.Instance} (m : Fin (width t)) : Univ t := .inr (.inr m)

/-- The term at an argument position. -/
def argTerm (t : Problem.Instance) (p : Σ k : Fin (atomList t).length, Fin (arity t k)) :
    Problem.Term :=
  (atomList t)[p.1].args[p.2]

/-- The encoder: the relations of the structure encoding `t`. -/
def relBool (t : Problem.Instance) {n : ℕ} (R : L.Relations n) :
    (Fin n → Univ t) → Bool :=
  match n, R with
  | _, .lhsAtom => fun x =>
    match x 0 with
    | .inl k => decide (k.val < t.lhs.length)
    | _ => false
  | _, .rhsAtom => fun x =>
    match x 0 with
    | .inl k => decide (t.lhs.length ≤ k.val)
    | _ => false
  | _, .arg => fun x =>
    match x 0, x 1 with
    | .inl k, .inr (.inl p) => decide (k = p.1)
    | _, _ => false
  | _, .isVar => fun x =>
    match x 0 with
    | .inr (.inl p) => termIsVar (argTerm t p)
    | _ => false
  | _, .bitPos => fun x =>
    match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .bit => fun x =>
    match x 0, x 1 with
    | .inl k, .inr (.inr m) => (atomList t)[k].pred.testBit m
    | .inr (.inl p), .inr (.inr m) => (termIdx (argTerm t p)).testBit m
    | _, _ => false
  | _, .lt => fun x =>
    match x 0, x 1 with
    | .inr (.inl p), .inr (.inl q) => decide (p.1 = q.1 ∧ p.2.val < q.2.val)
    | .inr (.inr m), .inr (.inr m') => decide (m < m')
    | _, _ => false

/-! ### Size bounds -/

theorem foldr_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldr max a ≤ b := by
  induction l with
  | nil => simpa using ha
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact max_le (hl y (by simp)) (ih fun x hx => hl x (by simp [hx]))

theorem le_foldr_max {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max a := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with h | h
    · exact h ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem init_le_foldr_max (l : List ℕ) (a : ℕ) : a ≤ l.foldr max a := by
  induction l with
  | nil => simp
  | cons y l ih => exact ih.trans (le_max_right _ _)

theorem size_pred_le_atomWidth (a : Problem.Atom) : Nat.size a.pred ≤ atomWidth a :=
  init_le_foldr_max _ _

theorem size_idx_le_atomWidth (a : Problem.Atom) {u : Problem.Term} (hu : u ∈ a.args) :
    Nat.size (termIdx u) ≤ atomWidth a :=
  le_foldr_max (List.mem_map.mpr ⟨u, hu, rfl⟩)

theorem atomWidth_le_width (t : Problem.Instance) {a : Problem.Atom} (ha : a ∈ atomList t) :
    atomWidth a ≤ width t :=
  le_foldr_max (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem termIdx_size_le (u : Problem.Term) : Nat.size (termIdx u) ≤ u.size := by
  cases u <;> simp [termIdx, Problem.Term.size]

theorem atomWidth_le_size (a : Problem.Atom) : atomWidth a ≤ a.size := by
  unfold atomWidth Problem.Atom.size
  refine foldr_max_le (by omega) fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  have h1 := termIdx_size_le u
  have h2 : u.size ≤ (a.args.map Problem.Term.size).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
  omega

theorem size_eq (t : Problem.Instance) :
    Problem.size t = 1 + ((atomList t).map Problem.Atom.size).sum := by
  simp [Problem.size, atomList, List.sum_append, Nat.add_assoc]

theorem width_le_size (t : Problem.Instance) : width t ≤ Problem.size t := by
  rw [size_eq]
  refine foldr_max_le (Nat.zero_le _) fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have h1 := atomWidth_le_size a
  have h2 : a.size ≤ ((atomList t).map Problem.Atom.size).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  omega

theorem card_univ (t : Problem.Instance) :
    Nat.card (Univ t) = (atomList t).length +
      ((atomList t).map fun a => a.args.length).sum + width t := by
  change Nat.card (Fin (atomList t).length ⊕ (Σ k : Fin (atomList t).length, Fin (arity t k)) ⊕
    Fin (width t)) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have h : (∑ x : Fin (atomList t).length, arity t x) =
      ((atomList t).map fun a => a.args.length).sum :=
    Fin.sum_univ_fun_getElem (atomList t) (fun a => a.args.length)
  omega

theorem one_add_length_le_size (a : Problem.Atom) : 1 + a.args.length ≤ a.size := by
  unfold Problem.Atom.size
  have : a.args.length ≤ (a.args.map Problem.Term.size).sum := by
    have h := List.length_le_sum_of_one_le (a.args.map Problem.Term.size)
      (fun x hx => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
        cases u <;> simp [Problem.Term.size])
    simpa using h
  omega

theorem atom_size_le (a : Problem.Atom) (w : ℕ) (hw : atomWidth a ≤ w) :
    a.size ≤ (1 + w) * (1 + a.args.length) := by
  unfold Problem.Atom.size
  have hp := (size_pred_le_atomWidth a).trans hw
  have hs : (a.args.map Problem.Term.size).sum ≤ (a.args.map Problem.Term.size).length • (1 + w) :=
    List.sum_le_length_nsmul _ _ (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have := (size_idx_le_atomWidth a hu).trans hw
      cases u <;> simp_all [Problem.Term.size, termIdx])
  simp only [List.length_map, smul_eq_mul] at hs
  nlinarith


theorem sum_map_le {α : Type} (l : List α) {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_one_add_length (l : List Problem.Atom) :
    (l.map fun a => 1 + a.args.length).sum = l.length + (l.map fun a => a.args.length).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem card_le_size (t : Problem.Instance) : Nat.card (Univ t) ≤ 2 * (Problem.size t + 1) := by
  rw [card_univ, ← sum_one_add_length]
  have h1 : ((atomList t).map fun a => 1 + a.args.length).sum ≤
      ((atomList t).map Problem.Atom.size).sum :=
    sum_map_le _ fun a _ => one_add_length_le_size a
  have h2 := width_le_size t
  rw [size_eq] at h2 ⊢
  omega

theorem size_le_card (t : Problem.Instance) :
    Problem.size t ≤ 1 * (Nat.card (Univ t) + 1) ^ 2 := by
  rw [card_univ, size_eq, ← sum_one_add_length]
  have h1 : ((atomList t).map Problem.Atom.size).sum ≤
      ((atomList t).map fun a => (1 + width t) * (1 + a.args.length)).sum :=
    sum_map_le _ fun a ha => atom_size_le a _ (atomWidth_le_width t ha)
  rw [List.sum_map_mul_left] at h1
  generalize ((atomList t).map fun a => 1 + a.args.length).sum = X at *
  generalize ((atomList t).map Problem.Atom.size).sum = S at *
  generalize width t = W at *
  have : (1 + W) * X + 1 ≤ (X + W + 1) ^ 2 := by nlinarith
  omega

/-- The encoding of dependencies. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun t {_} R => relBool t R
  card_le := Encoding.linear_bound (c := 2) card_le_size
  le_card := ⟨1, 2, size_le_card⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-- The structure encoding `t`. -/
instance (t : Problem.Instance) : L.Structure (Univ t) := encoding.str t

theorem relMap_univ (t : Problem.Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → Univ t) :
    RelMap R x ↔ relBool t R x = true := Iff.rfl

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- `x` is an atom of the left-hand side. -/
def LhsAtom (x : A) : Prop := RelMap fdLhsAtom ![x]
/-- `x` is an atom of the right-hand side. -/
def RhsAtom (x : A) : Prop := RelMap fdRhsAtom ![x]
/-- `p` is an argument position of the atom `x`. -/
def Arg (x p : A) : Prop := RelMap fdArg ![x, p]
/-- The argument position `p` holds a variable. -/
def IsVar (p : A) : Prop := RelMap fdIsVar ![p]
/-- `b` is a bit position. -/
def BitPos (b : A) : Prop := RelMap fdBitPos ![b]
/-- The name carried by `x` has a `1` at the bit position `b`. -/
def Bit (x b : A) : Prop := RelMap fdBit ![x, b]
/-- `x` comes before `y`. -/
def Lt (x y : A) : Prop := RelMap fdLt ![x, y]

/-- The significance of a bit position: the number of bit positions before it. -/
noncomputable def BitRank (b : A) : ℕ := Nat.card {b' : A // BitPos b' ∧ Lt b' b}

/-- `x` carries the name `n`: the `1` bits of `n` are exactly the significances of the
bit positions `b` with `Bit x b`. -/
def NumVal (x : A) (n : ℕ) : Prop :=
  ∀ k, n.testBit k = true ↔ ∃ b, BitPos b ∧ Bit x b ∧ BitRank b = k

/-- The number of argument positions of `x`. -/
noncomputable def ArgCount (x : A) : ℕ := Nat.card {p : A // Arg x p}

/-- The index of the argument position `p` of `x`: the number of argument positions of
`x` before it. -/
noncomputable def ArgRank (x p : A) : ℕ := Nat.card {q : A // Arg x q ∧ Lt q p}

/-- The argument position `p` denotes the term `u`. -/
def TermDen (p : A) : Problem.Term → Prop
  | .var v => IsVar p ∧ NumVal p v
  | .const c => ¬IsVar p ∧ NumVal p c

/-- The argument positions of `x` denote the list of terms `l`: there are `l.length` of
them, every index below `l.length` is the index of one of them, and the argument
positions of index `k` denote `l[k]`. -/
def ArgsDen (x : A) (l : List Problem.Term) : Prop :=
  ArgCount x = l.length ∧ ∀ k (hk : k < l.length),
    (∃ p, Arg x p ∧ ArgRank x p = k) ∧ ∀ p, Arg x p → ArgRank x p = k → TermDen p l[k]

/-- The element `x` denotes the atom `a`: its name is the predicate name of `a`, and its
argument positions denote the arguments of `a`. -/
def Denotes (x : A) (a : Problem.Atom) : Prop :=
  NumVal x a.pred ∧ ArgsDen x a.args

variable (A) in
/-- The structure `A` represents the dependency `t`: the atoms of the left-hand side of
`t` are those denoted by the elements marked `lhsAtom`, and likewise for the right-hand
side. -/
def Represents (t : Problem.Instance) : Prop :=
  (∀ a, a ∈ t.lhs ↔ ∃ x : A, LhsAtom x ∧ Denotes x a) ∧
    (∀ a, a ∈ t.rhs ↔ ∃ x : A, RhsAtom x ∧ Denotes x a)

end Semantics

theorem toEquiv_apply' {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) (x : A) :
    e.toEquiv x = e x := rfl

section Invariance

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)
include e

theorem rel₁_iff (R : L.Relations 1) (x : A) : RelMap R ![e x] ↔ RelMap R ![x] := by
  have h : (e : A → B) ∘ ![x] = ![e x] := by
    funext i; fin_cases i; rfl
  rw [← h]; exact e.map_rel R _

theorem rel₂_iff (R : L.Relations 2) (x y : A) :
    RelMap R ![e x, e y] ↔ RelMap R ![x, y] := by
  have h : (e : A → B) ∘ ![x, y] = ![e x, e y] := by
    funext i; fin_cases i <;> rfl
  rw [← h]; exact e.map_rel R _

theorem bitRank_iso (b : A) : BitRank (e b) = BitRank b := by
  unfold BitRank
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun b' => ?_)).symm
  simp only [BitPos, Lt, toEquiv_apply' e]
  rw [rel₁_iff e, rel₂_iff e]

theorem argCount_iso (x : A) : ArgCount (e x) = ArgCount x := by
  unfold ArgCount
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun p => ?_)).symm
  simp only [Arg, toEquiv_apply' e]
  rw [rel₂_iff e]

theorem argRank_iso (x p : A) : ArgRank (e x) (e p) = ArgRank x p := by
  unfold ArgRank
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun q => ?_)).symm
  simp only [Arg, Lt, toEquiv_apply' e]
  rw [rel₂_iff e, rel₂_iff e]

theorem numVal_iso (x : A) (n : ℕ) : NumVal (e x) n ↔ NumVal x n := by
  unfold NumVal
  refine forall_congr' fun k => iff_congr Iff.rfl ?_
  refine (Equiv.exists_congr e.toEquiv fun {b} => ?_).symm
  simp only [BitPos, Bit, toEquiv_apply' e]
  rw [rel₁_iff e, rel₂_iff e, bitRank_iso e]

theorem termDen_iso (p : A) (u : Problem.Term) : TermDen (e p) u ↔ TermDen p u := by
  cases u <;> simp only [TermDen, IsVar, rel₁_iff e, numVal_iso e]

theorem argsDen_iso (x : A) (l : List Problem.Term) : ArgsDen (e x) l ↔ ArgsDen x l := by
  unfold ArgsDen
  rw [argCount_iso e]
  refine and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk => and_congr ?_ ?_)
  · refine (Equiv.exists_congr e.toEquiv fun {p} => ?_).symm
    simp only [Arg, toEquiv_apply' e]
    rw [rel₂_iff e, argRank_iso e]
  · refine (Equiv.forall_congr e.toEquiv fun {p} => ?_).symm
    simp only [Arg, toEquiv_apply' e]
    rw [rel₂_iff e, argRank_iso e, termDen_iso e]

theorem denotes_iso (x : A) (a : Problem.Atom) : Denotes (e x) a ↔ Denotes x a := by
  unfold Denotes
  rw [numVal_iso e, argsDen_iso e]

theorem represents_iso (t : Problem.Instance) : Represents A t ↔ Represents B t := by
  unfold Represents
  refine and_congr (forall_congr' fun a => iff_congr Iff.rfl ?_)
    (forall_congr' fun a => iff_congr Iff.rfl ?_)
  · refine Equiv.exists_congr e.toEquiv fun {x} => ?_
    simp only [LhsAtom, toEquiv_apply' e]
    rw [rel₁_iff e, denotes_iso e]
  · refine Equiv.exists_congr e.toEquiv fun {x} => ?_
    simp only [RhsAtom, toEquiv_apply' e]
    rw [rel₁_iff e, denotes_iso e]

end Invariance

/-- The problem on finite structures: the structure represents a full-ded that is
uniformly one-bounded. -/
def problem : DecisionProblem L where
  Holds := fun A _ => ∃ t, Represents A t ∧ Problem.IsYes t
  iso_invariant := fun e => exists_congr fun t => and_congr (represents_iso e t) Iff.rfl

/-! ### Well-formedness -/

/-- Well-formedness: every element is exactly one of an atom of the left-hand side, an
atom of the right-hand side, an argument position, and a bit position; argument positions
belong to exactly one atom; only argument positions are marked as variables; the bits of
names relate atoms and argument positions to bit positions; `lt` is a strict order relating
only bit positions to bit positions and argument positions of one atom to each other, and
it is total on the bit positions and on the argument positions of each atom; and the most
significant bit position holds a `1` of some name. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x, fdLhsAtom(x) ∨ fdRhsAtom(x) ∨ (∃ a, fdArg(a, x)) ∨ fdBitPos(x)) ⊓
  ((fo% ∀ x, ¬ (fdLhsAtom(x) ∧ fdRhsAtom(x))) ⊓
  ((fo% ∀ a x, fdArg(a, x) → ¬ fdLhsAtom(x) ∧ ¬ fdRhsAtom(x) ∧ ¬ fdBitPos(x)) ⊓
  ((fo% ∀ x, fdBitPos(x) → ¬ fdLhsAtom(x) ∧ ¬ fdRhsAtom(x)) ⊓
  ((fo% ∀ a p, fdArg(a, p) → fdLhsAtom(a) ∨ fdRhsAtom(a)) ⊓
  ((fo% ∀ a a' p, fdArg(a, p) ∧ fdArg(a', p) → a ≐ a') ⊓
  ((fo% ∀ p, fdIsVar(p) → ∃ a, fdArg(a, p)) ⊓
  ((fo% ∀ x b, fdBit(x, b) → fdBitPos(b) ∧ ¬ fdBitPos(x)) ⊓
  ((fo% ∀ x y, fdLt(x, y) → (fdBitPos(x) ∧ fdBitPos(y)) ∨ ∃ a, fdArg(a, x) ∧ fdArg(a, y)) ⊓
  ((fo% ∀ x, ¬ fdLt(x, x)) ⊓
  ((fo% ∀ x y z, fdLt(x, y) ∧ fdLt(y, z) → fdLt(x, z)) ⊓
  ((fo% ∀ x y, fdBitPos(x) ∧ fdBitPos(y) → x ≐ y ∨ fdLt(x, y) ∨ fdLt(y, x)) ⊓
  ((fo% ∀ a x y, fdArg(a, x) ∧ fdArg(a, y) → x ≐ y ∨ fdLt(x, y) ∨ fdLt(y, x)) ⊓
  (fo% ∀ b, fdBitPos(b) ∧ (∀ c, fdBitPos(c) → ¬ fdLt(b, c)) → ∃ x, fdBit(x, b))))))))))))))

/-- The structures representing instances. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- The meaning of `wfSentence`. -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, LhsAtom x ∨ RhsAtom x ∨ (∃ a, Arg a x) ∨ BitPos x) ∧
  (∀ x : A, ¬(LhsAtom x ∧ RhsAtom x)) ∧
  (∀ a x : A, Arg a x → ¬LhsAtom x ∧ ¬RhsAtom x ∧ ¬BitPos x) ∧
  (∀ x : A, BitPos x → ¬LhsAtom x ∧ ¬RhsAtom x) ∧
  (∀ a p : A, Arg a p → LhsAtom a ∨ RhsAtom a) ∧
  (∀ a a' p : A, Arg a p ∧ Arg a' p → a = a') ∧
  (∀ p : A, IsVar p → ∃ a, Arg a p) ∧
  (∀ x b : A, Bit x b → BitPos b ∧ ¬BitPos x) ∧
  (∀ x y : A, Lt x y → (BitPos x ∧ BitPos y) ∨ ∃ a, Arg a x ∧ Arg a y) ∧
  (∀ x : A, ¬Lt x x) ∧
  (∀ x y z : A, Lt x y ∧ Lt y z → Lt x z) ∧
  (∀ x y : A, BitPos x ∧ BitPos y → x = y ∨ Lt x y ∨ Lt y x) ∧
  (∀ a x y : A, Arg a x ∧ Arg a y → x = y ∨ Lt x y ∨ Lt y x) ∧
  (∀ b : A, BitPos b ∧ (∀ c, BitPos c → ¬Lt b c) → ∃ x, Bit x b)

theorem fin_cons_two {α : Type} (a b c : α) :
    (Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)) : Fin 3 → α) 2 = c := rfl

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two,
    WF, LhsAtom, RhsAtom, Arg, IsVar, BitPos, Bit, Lt]

/-! ### Represented instances -/

theorem isYes_congr {t t' : Problem.Instance} (hl : ∀ a, a ∈ t.lhs ↔ a ∈ t'.lhs)
    (hr : ∀ a, a ∈ t.rhs ↔ a ∈ t'.rhs) : Problem.IsYes t ↔ Problem.IsYes t' := by
  simp only [Problem.IsYes, Problem.IsFull, Problem.IsDed, Problem.UniformlyOneBounded,
    Problem.IsUniversalModelSet, Problem.IsModel, Problem.Satisfies, Problem.LhsHolds,
    Problem.ObtainedInOneStep, hl, hr]

section Unique

variable {A : Type} [L.Structure A]

theorem represents_isYes {t t' : Problem.Instance} (h : Represents A t) (h' : Represents A t') :
    Problem.IsYes t ↔ Problem.IsYes t' :=
  isYes_congr (fun a => (h.1 a).trans (h'.1 a).symm) (fun a => (h.2 a).trans (h'.2 a).symm)

theorem numVal_unique {x : A} {n n' : ℕ} (h : NumVal x n) (h' : NumVal x n') : n = n' :=
  Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr ((h k).trans (h' k).symm)

theorem termDen_unique {p : A} {u u' : Problem.Term} (h : TermDen p u) (h' : TermDen p u') :
    u = u' := by
  cases u <;> cases u' <;> simp only [TermDen] at h h'
  · rw [numVal_unique h.2 h'.2]
  · exact absurd h.1 h'.1
  · exact absurd h'.1 h.1
  · rw [numVal_unique h.2 h'.2]

theorem argsDen_unique {x : A} {l l' : List Problem.Term} (h : ArgsDen x l) (h' : ArgsDen x l') :
    l = l' := by
  have hlen : l.length = l'.length := h.1.symm.trans h'.1
  refine List.ext_getElem hlen fun k hk hk' => ?_
  obtain ⟨p, hp, hr⟩ := ((h.2 k hk).1)
  exact termDen_unique ((h.2 k hk).2 p hp hr) ((h'.2 k hk').2 p hp hr)

theorem denotes_unique {x : A} {a a' : Problem.Atom} (h : Denotes x a) (h' : Denotes x a') :
    a = a' := by
  obtain ⟨p, l⟩ := a
  obtain ⟨p', l'⟩ := a'
  exact congrArg₂ Problem.Atom.mk (numVal_unique h.1 h'.1) (argsDen_unique h.2 h'.2)

end Unique

section Enc

variable (t : Problem.Instance)

theorem bitRank_enc (m : Fin (width t)) : BitRank (bitEl m) = m.val := by
  unfold BitRank
  rw [← Nat.card_eq_of_bijective (α := Fin m.val)
    (fun i => ⟨bitEl ⟨i.val, by omega⟩, by
      simp [BitPos, Lt, relMap_univ, relBool, bitEl, Fin.lt_def]⟩) ⟨?_, ?_⟩, Nat.card_fin]
  · intro i j h
    have h' := Fin.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))
    exact Fin.ext h'
  · rintro ⟨b, hb⟩
    rcases b with k | q | m'
    · have := hb.1; simp [BitPos, relMap_univ, relBool] at this
    · have := hb.1; simp [BitPos, relMap_univ, relBool] at this
    · have h2 : decide (m' < m) = true := hb.2
      exact ⟨⟨m'.val, of_decide_eq_true h2⟩, rfl⟩

theorem numVal_enc (x : Univ t) (n : ℕ) (hn : Nat.size n ≤ width t)
    (hb : ∀ m, Bit x (bitEl m) ↔ n.testBit m = true) : NumVal x n := by
  intro k
  constructor
  · intro hk
    have hlt : k < width t := by
      by_contra hc
      have : n < 2 ^ k :=
        (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_eq_false_of_lt this] at hk
      exact Bool.false_ne_true hk
    refine ⟨bitEl ⟨k, hlt⟩, ?_, (hb _).mpr hk, bitRank_enc t _⟩
    simp [BitPos, relMap_univ, relBool, bitEl]
  · rintro ⟨b, hbp, hbit, hr⟩
    rcases b with k' | q | m
    · simp [BitPos, relMap_univ, relBool] at hbp
    · simp [BitPos, relMap_univ, relBool] at hbp
    · have := (hb m).mp hbit
      rw [show (Sum.inr (Sum.inr m) : Univ t) = bitEl m from rfl, bitRank_enc] at hr
      rwa [← hr]

theorem argCount_enc (k : Fin (atomList t).length) : ArgCount (atomEl k) = arity t k := by
  unfold ArgCount
  rw [← Nat.card_eq_of_bijective (α := Fin (arity t k))
    (fun j => ⟨argEl ⟨k, j⟩, by simp [Arg, relMap_univ, relBool, atomEl, argEl]⟩) ⟨?_, ?_⟩,
    Nat.card_fin]
  · intro i j h
    have h' := Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))
    exact eq_of_heq h'.2
  · rintro ⟨p, hp⟩
    rcases p with k' | ⟨k', j⟩ | m
    · simp [Arg, relMap_univ, relBool, atomEl] at hp
    · have h : k = k' := by simpa [Arg, relMap_univ, relBool, atomEl] using hp
      subst h
      exact ⟨j, rfl⟩
    · simp [Arg, relMap_univ, relBool, atomEl] at hp

theorem argRank_enc (k : Fin (atomList t).length) (j : Fin (arity t k)) :
    ArgRank (atomEl k) (argEl ⟨k, j⟩) = j.val := by
  unfold ArgRank
  rw [← Nat.card_eq_of_bijective (α := Fin j.val)
    (fun i => ⟨argEl ⟨k, ⟨i.val, by omega⟩⟩, by
      simp [Arg, Lt, relMap_univ, relBool, atomEl, argEl]⟩) ⟨?_, ?_⟩, Nat.card_fin]
  · intro i i' h
    have h' := Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))
    exact Fin.ext (Fin.mk.inj_iff.mp (eq_of_heq h'.2))
  · rintro ⟨p, hp⟩
    rcases p with k' | ⟨k', j'⟩ | m
    · simp [Arg, relMap_univ, relBool, atomEl] at hp
    · have h : k = k' := by simpa [Arg, relMap_univ, relBool, atomEl] using hp.1
      subst h
      have h : j'.val < j.val := by simpa [Lt, relMap_univ, relBool, argEl] using hp.2
      exact ⟨⟨j'.val, h⟩, rfl⟩
    · simp [Arg, relMap_univ, relBool, atomEl] at hp

theorem atom_mem (k : Fin (atomList t).length) : (atomList t)[k] ∈ atomList t :=
  List.getElem_mem _

theorem termDen_enc (q : Σ k : Fin (atomList t).length, Fin (arity t k)) :
    TermDen (argEl q) (argTerm t q) := by
  have hw : Nat.size (termIdx (argTerm t q)) ≤ width t :=
    (size_idx_le_atomWidth _ (List.getElem_mem _)).trans (atomWidth_le_width t (atom_mem t _))
  have hv : NumVal (argEl q) (termIdx (argTerm t q)) :=
    numVal_enc t _ _ hw fun m => by simp [Bit, relMap_univ, relBool, argEl, bitEl]
  have hi : IsVar (argEl q) ↔ termIsVar (argTerm t q) = true := by
    simp [IsVar, relMap_univ, relBool, argEl]
  cases h : argTerm t q with
  | var v =>
    rw [h] at hi hv
    exact ⟨hi.mpr rfl, hv⟩
  | const c =>
    rw [h] at hi hv
    exact ⟨fun h' => Bool.false_ne_true (hi.mp h'), hv⟩

theorem denotes_enc (k : Fin (atomList t).length) : Denotes (atomEl k) (atomList t)[k] := by
  refine ⟨numVal_enc t _ _ ((size_pred_le_atomWidth _).trans (atomWidth_le_width t
    (atom_mem t k))) fun m => by simp [Bit, relMap_univ, relBool, atomEl, bitEl], ?_, ?_⟩
  · exact argCount_enc t k
  · intro j hj
    refine ⟨⟨argEl ⟨k, ⟨j, hj⟩⟩, by simp [Arg, relMap_univ, relBool, atomEl, argEl],
      argRank_enc t k ⟨j, hj⟩⟩, ?_⟩
    intro p hp hr
    rcases p with k' | ⟨k', j'⟩ | m
    · simp [Arg, relMap_univ, relBool, atomEl] at hp
    · have h : k = k' := by simpa [Arg, relMap_univ, relBool, atomEl] using hp
      subst h
      rw [show (Sum.inr (Sum.inl ⟨k, j'⟩) : Univ t) = argEl ⟨k, j'⟩ from rfl,
        argRank_enc] at hr
      subst hr
      exact termDen_enc t ⟨k, j'⟩
    · simp [Arg, relMap_univ, relBool, atomEl] at hp

theorem denotes_enc_iff (k : Fin (atomList t).length) (a : Problem.Atom) :
    Denotes (atomEl k) a ↔ a = (atomList t)[k] :=
  ⟨fun h => denotes_unique h (denotes_enc t k), fun h => h ▸ denotes_enc t k⟩

theorem represents_enc : Represents (Univ t) t := by
  constructor
  · intro a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < (atomList t).length := by simp [atomList]; omega
      refine ⟨atomEl ⟨i, hi'⟩, by simp [LhsAtom, relMap_univ, relBool, atomEl, hi], ?_⟩
      rw [denotes_enc_iff]
      simp [atomList, List.getElem_append_left hi]
    · rintro ⟨x, hx, hd⟩
      rcases x with k | q | m
      · have hk : k.val < t.lhs.length := by simpa [LhsAtom, relMap_univ, relBool] using hx
        rw [show (Sum.inl k : Univ t) = atomEl k from rfl, denotes_enc_iff] at hd
        subst hd
        change (t.lhs ++ t.rhs)[k.val] ∈ t.lhs
        rw [List.getElem_append_left hk]
        exact List.getElem_mem _
      · simp [LhsAtom, relMap_univ, relBool] at hx
      · simp [LhsAtom, relMap_univ, relBool] at hx
  · intro a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : t.lhs.length + i < (atomList t).length := by simp [atomList]; omega
      refine ⟨atomEl ⟨t.lhs.length + i, hi'⟩,
        by simp [RhsAtom, relMap_univ, relBool, atomEl], ?_⟩
      rw [denotes_enc_iff]
      simp [atomList, List.getElem_append_right]
    · rintro ⟨x, hx, hd⟩
      rcases x with k | q | m
      · have hk : t.lhs.length ≤ k.val := by simpa [RhsAtom, relMap_univ, relBool] using hx
        rw [show (Sum.inl k : Univ t) = atomEl k from rfl, denotes_enc_iff] at hd
        subst hd
        change (t.lhs ++ t.rhs)[k.val] ∈ t.rhs
        rw [List.getElem_append_right hk]
        exact List.getElem_mem _
      · simp [RhsAtom, relMap_univ, relBool] at hx
      · simp [RhsAtom, relMap_univ, relBool] at hx

section Eval

variable {t}
variable (k k' : Fin (atomList t).length) (q q' : Σ k : Fin (atomList t).length, Fin (arity t k))
  (m m' : Fin (width t))

private theorem relFalse {P : Prop} : false = true → P := fun h => absurd h Bool.false_ne_true

@[simp] theorem lhs_inl : LhsAtom (A := Univ t) (.inl k) ↔ k.val < t.lhs.length :=
  decide_eq_true_iff
@[simp] theorem lhs_arg : LhsAtom (A := Univ t) (.inr (.inl q)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem lhs_bit : LhsAtom (A := Univ t) (.inr (.inr m)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem rhs_inl : RhsAtom (A := Univ t) (.inl k) ↔ t.lhs.length ≤ k.val :=
  decide_eq_true_iff
@[simp] theorem rhs_arg : RhsAtom (A := Univ t) (.inr (.inl q)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem rhs_bit : RhsAtom (A := Univ t) (.inr (.inr m)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem arg_inl_arg : Arg (A := Univ t) (.inl k) (.inr (.inl q)) ↔ k = q.1 :=
  decide_eq_true_iff
@[simp] theorem arg_inl_inl : Arg (A := Univ t) (.inl k) (.inl k') ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem arg_inl_bit : Arg (A := Univ t) (.inl k) (.inr (.inr m)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem arg_arg (y : Univ t) : Arg (A := Univ t) (.inr (.inl q)) y ↔ False := by
  rcases y with _ | _ | _ <;> exact ⟨relFalse, False.elim⟩
@[simp] theorem arg_bit (y : Univ t) : Arg (A := Univ t) (.inr (.inr m)) y ↔ False := by
  rcases y with _ | _ | _ <;> exact ⟨relFalse, False.elim⟩
@[simp] theorem isVar_inl : IsVar (A := Univ t) (.inl k) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem isVar_arg : IsVar (A := Univ t) (.inr (.inl q)) ↔ termIsVar (argTerm t q) = true :=
  Iff.rfl
@[simp] theorem isVar_bit : IsVar (A := Univ t) (.inr (.inr m)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem bitPos_inl : BitPos (A := Univ t) (.inl k) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem bitPos_arg : BitPos (A := Univ t) (.inr (.inl q)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem bitPos_bit : BitPos (A := Univ t) (.inr (.inr m)) ↔ True :=
  ⟨fun _ => trivial, fun _ => rfl⟩
@[simp] theorem bit_inl (x : Univ t) : Bit (A := Univ t) x (.inl k) ↔ False := by
  rcases x with _ | _ | _ <;> exact ⟨relFalse, False.elim⟩
@[simp] theorem bit_arg (x : Univ t) : Bit (A := Univ t) x (.inr (.inl q)) ↔ False := by
  rcases x with _ | _ | _ <;> exact ⟨relFalse, False.elim⟩
@[simp] theorem bit_bit : Bit (A := Univ t) (.inr (.inr m')) (.inr (.inr m)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem lt_arg_arg :
    Lt (A := Univ t) (.inr (.inl q)) (.inr (.inl q')) ↔ q.1 = q'.1 ∧ q.2.val < q'.2.val :=
  decide_eq_true_iff
@[simp] theorem lt_bit_bit : Lt (A := Univ t) (.inr (.inr m)) (.inr (.inr m')) ↔ m < m' :=
  decide_eq_true_iff
@[simp] theorem lt_inl (y : Univ t) : Lt (A := Univ t) (.inl k) y ↔ False := by
  rcases y with _ | _ | _ <;> exact ⟨relFalse, False.elim⟩
@[simp] theorem lt_inl' (x : Univ t) : Lt (A := Univ t) x (.inl k) ↔ False := by
  rcases x with _ | _ | _ <;> exact ⟨relFalse, False.elim⟩
@[simp] theorem lt_arg_bit : Lt (A := Univ t) (.inr (.inl q)) (.inr (.inr m)) ↔ False :=
  ⟨relFalse, False.elim⟩
@[simp] theorem lt_bit_arg : Lt (A := Univ t) (.inr (.inr m)) (.inr (.inl q)) ↔ False :=
  ⟨relFalse, False.elim⟩

end Eval

theorem testBit_size_sub_one (n : ℕ) (h : 0 < n) : n.testBit (Nat.size n - 1) = true := by
  have hs : 0 < Nat.size n := Nat.size_pos.mpr h
  have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.mp (by omega)
  have h2 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h3 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd : n / 2 ^ (Nat.size n - 1) = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h1) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, hd]; rfl

theorem foldr_max_eq (l : List ℕ) (a : ℕ) : l.foldr max a = a ∨ l.foldr max a ∈ l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases max_choice y (l.foldr max a) with h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

theorem width_attained (h : 0 < width t) : ∃ x : Univ t, ∃ n, Nat.size n = width t ∧
    ∀ m : Fin (width t), Bit x (bitEl m) ↔ n.testBit m = true := by
  rcases foldr_max_eq ((atomList t).map atomWidth) 0 with h0 | hmem
  · exact absurd h0 (by unfold width at h; omega)
  obtain ⟨a, ha, hwa⟩ := List.mem_map.mp hmem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  rcases foldr_max_eq (((atomList t)[k]).args.map fun u => Nat.size (termIdx u))
      (Nat.size ((atomList t)[k]).pred) with h1 | h1
  · refine ⟨atomEl ⟨k, hk⟩, ((atomList t)[k]).pred, ?_, fun m => ?_⟩
    · rw [← h1]; exact hwa
    · simp [Bit, relMap_univ, relBool, atomEl, bitEl]
  · obtain ⟨u, hu, hsu⟩ := List.mem_map.mp h1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    refine ⟨argEl ⟨⟨k, hk⟩, ⟨j, hj⟩⟩, termIdx (((atomList t)[k]).args[j]), ?_, fun m => ?_⟩
    · rw [hsu]; exact hwa
    · simp [Bit, relMap_univ, relBool, argEl, bitEl, argTerm]

theorem wf_enc : WF (Univ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | q | m)
    · simp only [lhs_inl, rhs_inl]; omega
    · exact Or.inr (Or.inr (Or.inl ⟨.inl q.1, (arg_inl_arg _ _).mpr rfl⟩))
    · simp
  · rintro (k | q | m) <;> simp
  · rintro (k | q | m) (k' | q' | m') <;> simp
  · rintro (k | q | m) <;> simp
  · rintro (k | q | m) (k' | q' | m') <;> simp; omega
  · rintro (k | q | m) (k' | q' | m') (k'' | q'' | m'') <;> simp
    rintro rfl rfl; rfl
  · rintro (k | q | m)
    · simp
    · exact fun _ => ⟨.inl q.1, (arg_inl_arg _ _).mpr rfl⟩
    · simp
  · rintro (k | q | m) (k' | q' | m') <;> simp
  · rintro (k | q | m) (k' | q' | m') <;> simp
    exact fun h _ => h
  · rintro (k | q | m) <;> simp
  · rintro (k | q | m) (k' | q' | m') (k'' | q'' | m'') <;> simp
    · rintro h1 h2 h3 h4; exact ⟨h1.trans h3, h2.trans h4⟩
    · exact lt_trans
  · rintro (k | q | m) (k' | q' | m') <;> simp
    exact em _
  · rintro (k | q | m) (k' | q' | m') (k'' | q'' | m'') <;> simp
    obtain ⟨k1, j1⟩ := q'
    obtain ⟨k2, j2⟩ := q''
    rintro rfl rfl
    rcases lt_trichotomy j1.val j2.val with h | h | h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inl (by rw [Fin.ext h])
    · exact Or.inr (Or.inr ⟨rfl, h⟩)

  · rintro (k | q | m)
    · simp
    · simp
    · rintro ⟨-, hmax⟩
      have hw : 0 < width t := Nat.lt_of_le_of_lt (Nat.zero_le _) m.2
      have hm : m.val + 1 = width t := by
        by_contra hc
        exact hmax (.inr (.inr ⟨m.val + 1, by omega⟩)) (by simp)
          ((lt_bit_bit _ _).mpr (by simp [Fin.lt_def]))
      obtain ⟨x, n, hn, hbit⟩ := width_attained t hw
      refine ⟨x, (hbit m).mpr ?_⟩
      have hpos : 0 < n := Nat.size_pos.mp (hn ▸ hw)
      have := testBit_size_sub_one n hpos
      rwa [hn, ← hm, Nat.add_sub_cancel] at this

end Enc

/-! ### Faithfulness -/

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun t => by
  constructor
  · intro h
    exact ⟨realize_wfSentence.mpr (wf_enc t), t, represents_enc t, h⟩
  · rintro ⟨_, t', hr, hy⟩
    exact (represents_isYes (represents_enc t) hr).mpr hy

/-! ### Ranks along a strict total order -/

section Rank

variable {α : Type} [DecidableEq α] (s : Finset α) (r : α → α → Prop) [DecidableRel r]

theorem rank_lt (hirr : ∀ x ∈ s, ¬r x x) {p : α} (hp : p ∈ s) :
    (s.filter fun q => r q p).card < s.card := by
  have hsub : s.filter (fun q => r q p) ⊆ s.erase p := by
    intro q hq
    rw [Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨fun h => hirr p hp (h ▸ hq.2), hq.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hp] at this
  have : 0 < s.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

omit [DecidableEq α] in
theorem rank_lt_of_rel (hirr : ∀ x ∈ s, ¬r x x)
    (htr : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, r x y → r y z → r x z) {p q : α} (hp : p ∈ s)
    (hq : q ∈ s) (hpq : r p q) :
    (s.filter fun u => r u p).card < (s.filter fun u => r u q).card := by
  refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, htr u hu.1 p hp q hq hu.2 hpq⟩
  · have : p ∈ s.filter fun u => r u p := hsub (Finset.mem_filter.mpr ⟨hp, hpq⟩)
    exact hirr p hp (Finset.mem_filter.mp this).2

theorem rank_injOn (hirr : ∀ x ∈ s, ¬r x x)
    (htr : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, r x y → r y z → r x z)
    (htot : ∀ x ∈ s, ∀ y ∈ s, x = y ∨ r x y ∨ r y x) {p q : α} (hp : p ∈ s) (hq : q ∈ s)
    (h : (s.filter fun u => r u p).card = (s.filter fun u => r u q).card) : p = q := by
  rcases htot p hp q hq with h' | h' | h'
  · exact h'
  · have := rank_lt_of_rel s r hirr htr hp hq h'; omega
  · have := rank_lt_of_rel s r hirr htr hq hp h'; omega

theorem rank_surj (hirr : ∀ x ∈ s, ¬r x x)
    (htr : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, r x y → r y z → r x z)
    (htot : ∀ x ∈ s, ∀ y ∈ s, x = y ∨ r x y ∨ r y x) {k : ℕ} (hk : k < s.card) :
    ∃ p ∈ s, (s.filter fun u => r u p).card = k := by
  have hinj : Set.InjOn (fun p => (s.filter fun u => r u p).card) s :=
    fun p hp q hq h => rank_injOn s r hirr htr htot hp hq h
  have himg : s.image (fun p => (s.filter fun u => r u p).card) = Finset.range s.card := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (rank_lt s r hirr hp)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have : k ∈ s.image (fun p => (s.filter fun u => r u p).card) := by
    rw [himg]; exact Finset.mem_range.mpr hk
  exact Finset.mem_image.mp this

end Rank

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- A unary relation of a presented structure. -/
def rb₁ (R : L.Relations 1) (x : Fin S.card) : Bool := S.relBool R ![x]

/-- A binary relation of a presented structure. -/
def rb₂ (R : L.Relations 2) (x y : Fin S.card) : Bool := S.relBool R ![x, y]

/-- The significance of a bit position, computed. -/
def decBitRank (b : Fin S.card) : ℕ :=
  (Finset.univ.filter fun b' => rb₁ S fdBitPos b' = true ∧ rb₂ S fdLt b' b = true).card

/-- The name carried by an element, computed: the sum of `2 ^ k` over the significances `k`
(at most the number of elements) of the bit positions `b` such that `bit x b`. -/
def decNum (x : Fin S.card) : ℕ :=
  ∑ k ∈ (Finset.range (S.card + 1)).filter (fun k =>
    ∃ b : Fin S.card, rb₁ S fdBitPos b = true ∧ rb₂ S fdBit x b = true ∧ decBitRank S b = k),
    2 ^ k

/-- The argument positions of an element. -/
def decArgSet (x : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun p => rb₂ S fdArg x p = true

/-- The index of an argument position, computed. -/
def decArgRank (x p : Fin S.card) : ℕ :=
  ((decArgSet S x).filter fun q => rb₂ S fdLt q p = true).card

/-- The term at an argument position, computed. -/
def decTerm (p : Fin S.card) : Problem.Term :=
  if rb₁ S fdIsVar p then .var (decNum S p) else .const (decNum S p)

/-- The argument position of index `k` of `x`, if any. -/
def decArgAt (x : Fin S.card) (k : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun p => rb₂ S fdArg x p && decArgRank S x p == k

/-- The arguments of an atom, computed. -/
def decArgs (x : Fin S.card) : List Problem.Term :=
  List.ofFn fun k : Fin (decArgSet S x).card =>
    match decArgAt S x k.val with
    | some p => decTerm S p
    | none => .var 0

/-- The atom denoted by an element, computed. -/
def decAtom (x : Fin S.card) : Problem.Atom := ⟨decNum S x, decArgs S x⟩

/-- The dependency read off a presented structure. -/
def decInstance : Problem.Instance :=
  ⟨((List.finRange S.card).filter (rb₁ S fdLhsAtom)).map (decAtom S),
    ((List.finRange S.card).filter (rb₁ S fdRhsAtom)).map (decAtom S)⟩

/-- The conditions the decoder needs: `lt` is a strict order, total on the argument
positions of each atom. -/
def decOk : Bool :=
  decide (∀ x : Fin S.card, ¬rb₂ S fdLt x x = true) &&
  decide (∀ x y z : Fin S.card, rb₂ S fdLt x y = true ∧ rb₂ S fdLt y z = true →
    rb₂ S fdLt x z = true) &&
  decide (∀ a x y : Fin S.card, rb₂ S fdArg a x = true ∧ rb₂ S fdArg a y = true →
    x = y ∨ rb₂ S fdLt x y = true ∨ rb₂ S fdLt y x = true)

/-- The decoder. -/
def decode : Option Problem.Instance :=
  if decOk S then some (decInstance S) else none

end Decoder

/-! ### Correctness of the decoder -/

section DecoderCorrect

variable (S : FinPresentation L)

theorem natCard_eq_filter {n : ℕ} (p q : Fin n → Prop) [DecidablePred q] (h : ∀ x, p x ↔ q x) :
    Nat.card {x // p x} = (Finset.univ.filter q).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem bitRank_dec (b : Fin S.card) : BitRank b = decBitRank S b :=
  natCard_eq_filter _ _ fun _ => Iff.rfl

theorem argCount_dec (x : Fin S.card) : ArgCount x = (decArgSet S x).card :=
  natCard_eq_filter _ _ fun _ => Iff.rfl

theorem argRank_dec (x p : Fin S.card) : ArgRank x p = decArgRank S x p := by
  rw [decArgRank, decArgSet, Finset.filter_filter]
  exact natCard_eq_filter _ _ fun _ => Iff.rfl

theorem decBits_eq (x : Fin S.card) :
    (Finset.range (S.card + 1)).filter (fun k => ∃ b : Fin S.card, rb₁ S fdBitPos b = true ∧
      rb₂ S fdBit x b = true ∧ decBitRank S b = k) =
    (Finset.univ.filter fun b => rb₁ S fdBitPos b = true ∧ rb₂ S fdBit x b = true).image
      (decBitRank S) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and, and_assoc]
  constructor
  · rintro ⟨-, b, h1, h2, h3⟩; exact ⟨b, h1, h2, h3⟩
  · rintro ⟨b, h1, h2, rfl⟩
    refine ⟨?_, b, h1, h2, rfl⟩
    have : decBitRank S b ≤ S.card := by
      unfold decBitRank
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega

theorem numVal_dec (x : Fin S.card) : NumVal x (decNum S x) := by
  intro k
  have hk : (decNum S x).testBit k = true ↔
      k ∈ (Finset.univ.filter fun b => rb₁ S fdBitPos b = true ∧ rb₂ S fdBit x b = true).image
        (decBitRank S) := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, decNum, decBits_eq,
      Finset.toFinset_bitIndices_sum_two_pow]
  rw [hk, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Finset.mem_filter] at hb
    exact ⟨b, hb.2.1, hb.2.2, bitRank_dec S b⟩
  · rintro ⟨b, hb1, hb2, rfl⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1, hb2⟩, (bitRank_dec S b).symm⟩

theorem termDen_dec (p : Fin S.card) : TermDen p (decTerm S p) := by
  unfold decTerm
  split
  · next h => exact ⟨h, numVal_dec S p⟩
  · next h => exact ⟨h, numVal_dec S p⟩

theorem argsDen_dec (hok : decOk S = true) (x : Fin S.card) : ArgsDen x (decArgs S x) := by
  simp only [decOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hirr, htr⟩, htot⟩ := hok
  set s := decArgSet S x with hs
  have hmem : ∀ p, p ∈ s ↔ Arg x p := fun p => by
    simp only [hs, decArgSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  have hirr' : ∀ y ∈ s, ¬(fun q p => rb₂ S fdLt q p = true) y y := fun y _ => hirr y
  have htr' : ∀ y ∈ s, ∀ z ∈ s, ∀ w ∈ s, (fun q p => rb₂ S fdLt q p = true) y z →
      (fun q p => rb₂ S fdLt q p = true) z w → (fun q p => rb₂ S fdLt q p = true) y w :=
    fun y _ z _ w _ h1 h2 => htr y z w ⟨h1, h2⟩
  have htot' : ∀ y ∈ s, ∀ z ∈ s, y = z ∨ (fun q p => rb₂ S fdLt q p = true) y z ∨
      (fun q p => rb₂ S fdLt q p = true) z y :=
    fun y hy z hz => htot x y z ⟨(hmem y).mp hy, (hmem z).mp hz⟩
  refine ⟨by rw [argCount_dec, decArgs, List.length_ofFn], fun k hk => ⟨?_, ?_⟩⟩
  · rw [decArgs, List.length_ofFn] at hk
    obtain ⟨p, hp, hr⟩ := rank_surj s _ hirr' htr' htot' hk
    exact ⟨p, (hmem p).mp hp, by rw [argRank_dec]; exact hr⟩
  · intro p hp hr
    rw [argRank_dec] at hr
    have hsome : decArgAt S x k = some p := by
      have hex : (decArgAt S x k).isSome := by
        rw [decArgAt, List.find?_isSome]
        exact ⟨p, List.mem_finRange p, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hp, hr⟩⟩
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hex
      have h' := List.find?_some hp'
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [hp']
      congr 1
      refine rank_injOn s _ hirr' htr' htot' ((hmem p').mpr h'.1) ((hmem p).mpr hp) ?_
      exact h'.2.trans hr.symm
    simp only [decArgs, List.getElem_ofFn]
    rw [hsome]
    exact termDen_dec S p

theorem denotes_dec (hok : decOk S = true) (x : Fin S.card) : Denotes x (decAtom S x) :=
  ⟨numVal_dec S x, argsDen_dec S hok x⟩

theorem represents_dec (hok : decOk S = true) : Represents (Fin S.card) (decInstance S) := by
  constructor <;> intro a <;>
    simp only [decInstance, List.mem_map, List.mem_filter, List.mem_finRange, true_and] <;>
    constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, denotes_dec S hok x⟩
  · rintro ⟨x, hx, hd⟩; exact ⟨x, hx, denotes_unique (denotes_dec S hok x) hd⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, denotes_dec S hok x⟩
  · rintro ⟨x, hx, hd⟩; exact ⟨x, hx, denotes_unique (denotes_dec S hok x) hd⟩

end DecoderCorrect

/-- The decoding of well-formed structures into dependencies. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun S i hi => by
    unfold decode at hi
    split at hi
    · next hok =>
      rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact ⟨fun h => ⟨_, represents_dec S hok, h⟩,
        fun ⟨t', hr, hy⟩ => (represents_isYes (represents_dec S hok) hr).mpr hy⟩
    · exact absurd hi (by simp)
  total := fun S _ hW => by
    obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, -, h13, -⟩ := realize_wfSentence.mp hW
    have hok : decOk S = true := by
      simp only [decOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h10, h11⟩, h13⟩
    simp [decode, hok]

/-! ### Running the encoder and the decoder -/

/-- The elements of the encoding of `t`, listed: atoms, then argument positions, then bit
positions. -/
def listing (t : Problem.Instance) : List (Univ t) :=
  (List.finRange (atomList t).length).map Sum.inl ++
  ((List.finRange (atomList t).length).flatMap fun k =>
      (List.finRange (arity t k)).map fun j => (Sum.inr (Sum.inl ⟨k, j⟩) : Univ t)) ++
  (List.finRange (width t)).map fun m => (Sum.inr (Sum.inr m) : Univ t)

/-- The encoding of `t`, presented on `Fin n` along `listing`. -/
def present (t : Problem.Instance) : FinPresentation L :=
  ⟨(listing t).length, fun R x => relBool t R fun i => (listing t).get (x i)⟩

/-- An example: `P₅(x₀, c₇, x₁) ∧ P₁₀₀₀(x₁, x₁) → P₂(x₀) ∨ P₀() ∨ P₁₂₃₄₅₆₇₈₉(c₀, x₁)`. -/
def example₁ : Problem.Instance :=
  ⟨[⟨5, [.var 0, .const 7, .var 1]⟩, ⟨1000, [.var 1, .var 1]⟩],
   [⟨2, [.var 0]⟩, ⟨0, []⟩, ⟨123456789, [.const 0, .var 1]⟩]⟩

#guard (present example₁).card == 5 + 8 + 27
#guard decode (present example₁) == some example₁
#guard decode (present ⟨[], [⟨0, []⟩, ⟨1, []⟩]⟩) == some ⟨[], [⟨0, []⟩, ⟨1, []⟩]⟩

end Spec

/-- Theorem 25: deciding whether a full-ded is uniformly one-bounded is EXPTIME-hard. -/
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem)
