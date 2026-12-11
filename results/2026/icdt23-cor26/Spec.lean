import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Exponential.Classes

/-!
# `CQ¬_HT` membership on finite structures

A query `q() :- p₁ ∧ … ∧ pₘ ∧ ¬n₁ ∧ … ∧ ¬nₖ` of `Problem` is represented by a finite structure
whose elements are of three sorts:

* one **atom element** per entry of `pos ++ neg`, marked `pos` or `neg`;
* one **slot element** per argument of an atom, marked `slot`, attached to its atom by `arg`
  and marked `var` when the argument is a variable (otherwise it is a constant);
* **bit positions**, marked `posn`.

Every name (predicate name of an atom, name of the variable or constant of a slot) is written
in binary on the bit positions: `bit x p` says that the bit of place value `2 ^ rank p` of the
name carried by `x` is `1`, the rank of a position being the number of positions below it in
the order `le`. The order `le` also lists the arguments of an atom: the argument of index `j`
is the slot of the atom with exactly `j` slots of the same atom below it.

See `Spec.NOTES.md` for the choices made.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

namespace Spec

/-! ### The vocabulary -/

/-- The relation symbols. -/
inductive Rel : ℕ → Type where
  /-- `pos a`: `a` is a positive atom of the query. -/
  | pos : Rel 1
  /-- `neg a`: `a` is a negated atom of the query. -/
  | neg : Rel 1
  /-- `slot s`: `s` is an argument slot of an atom. -/
  | slot : Rel 1
  /-- `arg s a`: `s` is an argument slot of the atom `a`. -/
  | arg : Rel 2
  /-- `var s`: the argument in slot `s` is a variable (otherwise it is a constant). -/
  | var : Rel 1
  /-- `posn p`: `p` is a bit position. -/
  | posn : Rel 1
  /-- `bit x p`: the binary digit at position `p` of the name carried by `x` is `1`. -/
  | bit : Rel 2
  /-- `le x y`: `x` is below or equal to `y` in the order of the structure. -/
  | le : Rel 2
  deriving DecidableEq

/-- The relational vocabulary of queries with negated atoms. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `pos`. -/
abbrev rPos : L.Relations 1 := Rel.pos
/-- The symbol `neg`. -/
abbrev rNeg : L.Relations 1 := Rel.neg
/-- The symbol `slot`. -/
abbrev rSlot : L.Relations 1 := Rel.slot
/-- The symbol `arg`. -/
abbrev rArg : L.Relations 2 := Rel.arg
/-- The symbol `var`. -/
abbrev rVar : L.Relations 1 := Rel.var
/-- The symbol `posn`. -/
abbrev rPosn : L.Relations 1 := Rel.posn
/-- The symbol `bit`. -/
abbrev rBit : L.Relations 2 := Rel.bit
/-- The symbol `le`. -/
abbrev rLe : L.Relations 2 := Rel.le

/-! ### Reading a structure as a query -/

section Read

variable {A : Type} [L.Structure A]

/-- `a` is a positive atom. -/
def IsPos (a : A) : Prop := RelMap rPos ![a]
/-- `a` is a negated atom. -/
def IsNeg (a : A) : Prop := RelMap rNeg ![a]
/-- `s` is a slot. -/
def IsSlot (s : A) : Prop := RelMap rSlot ![s]
/-- `s` is a slot of the atom `a`. -/
def Arg (s a : A) : Prop := RelMap rArg ![s, a]
/-- The slot `s` holds a variable. -/
def IsVar (s : A) : Prop := RelMap rVar ![s]
/-- `p` is a bit position. -/
def IsPosn (p : A) : Prop := RelMap rPosn ![p]
/-- The digit at position `p` of the name carried by `x` is `1`. -/
def Bit (x p : A) : Prop := RelMap rBit ![x, p]
/-- The order of the structure. -/
def Le (x y : A) : Prop := RelMap rLe ![x, y]

/-- The name carried by `x`: the number `∑ 2 ^ rank p` over the positions `p` with
`bit x p`, the rank of a position being the number of positions strictly below it for `le`. -/
noncomputable def nameVal (x : A) : ℕ := binNum Le IsPosn (Bit x)

/-- The term in a slot: a variable or a constant, named by the name the slot carries. -/
noncomputable def termOf (s : A) : Problem.Term := by
  classical
  exact if IsVar s then .var (nameVal s) else .const (nameVal s)

/-- The arity of an atom: its number of slots. -/
noncomputable def arity (a : A) : ℕ := {s | Arg s a}.ncard

/-- The index of the slot `s` among the slots of the atom `a`: the number of slots of `a`
strictly below `s` for `le`. -/
noncomputable def slotIndex (a s : A) : ℕ := {s' | Arg s' a ∧ Le s' s ∧ s' ≠ s}.ncard

/-- The argument of index `j` of the atom `a`: the term in its unique slot of index `j`
(the constant named `0` if there is no such unique slot, which does not happen in a
well-formed structure). -/
noncomputable def argAt (a : A) (j : ℕ) : Problem.Term := by
  classical
  exact if h : ∃! s, Arg s a ∧ slotIndex a s = j then termOf h.exists.choose else .const 0

/-- The atom carried by an atom element: its predicate name is the name it carries, its
arguments are the terms of its slots, by index. -/
noncomputable def readAtom (a : A) : Problem.Atom :=
  ⟨nameVal a, List.ofFn fun j : Fin (arity a) => argAt a j⟩

/-- The structure `A` represents the query `q` (up to the order and repetitions of the atoms
in its lists): the positive atoms of `q` are those carried by the `pos` elements, its negated
atoms those carried by the `neg` elements. -/
def Represents (A : Type) [L.Structure A] (q : Problem.Query) : Prop :=
  (∀ x, x ∈ q.pos ↔ ∃ a : A, IsPos a ∧ readAtom a = x) ∧
    (∀ x, x ∈ q.neg ↔ ∃ a : A, IsNeg a ∧ readAtom a = x)

end Read

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)

include e

private theorem le_iso (x y : A) : Le x y ↔ Le (e x) (e y) := relMap_equiv₂ e rLe x y
private theorem posn_iso (x : A) : IsPosn x ↔ IsPosn (e x) := relMap_equiv₁ e rPosn x
private theorem bit_iso (x y : A) : Bit x y ↔ Bit (e x) (e y) := relMap_equiv₂ e rBit x y
private theorem arg_iso (x y : A) : Arg x y ↔ Arg (e x) (e y) := relMap_equiv₂ e rArg x y
private theorem var_iso (x : A) : IsVar x ↔ IsVar (e x) := relMap_equiv₁ e rVar x
private theorem pos_iso (x : A) : IsPos x ↔ IsPos (e x) := relMap_equiv₁ e rPos x
private theorem neg_iso (x : A) : IsNeg x ↔ IsNeg (e x) := relMap_equiv₁ e rNeg x

private theorem nameVal_iso (x : A) : nameVal x = nameVal (e x) :=
  binNum_equiv e.toEquiv (le_iso e) (posn_iso e) (bit_iso e x)

private theorem termOf_iso (x : A) : termOf x = termOf (e x) := by
  unfold termOf
  rw [nameVal_iso e x]
  by_cases h : IsVar x
  · rw [ite_eq_left h, ite_eq_left ((var_iso e x).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((var_iso e x).mpr h'))]

private theorem arity_iso (a : A) : arity a = arity (e a) :=
  ncard_setOf_equiv e.toEquiv fun s => arg_iso e s a

private theorem slotIndex_iso (a s : A) : slotIndex a s = slotIndex (e a) (e s) := by
  refine ncard_setOf_equiv e.toEquiv fun s' => ?_
  simp only [ne_eq]
  change Arg s' a ∧ Le s' s ∧ ¬s' = s ↔ Arg (e s') (e a) ∧ Le (e s') (e s) ∧ ¬e s' = e s
  rw [arg_iso e, le_iso e, e.injective.eq_iff]

private theorem argAt_iso (a : A) (j : ℕ) : argAt a j = argAt (e a) j := by
  have hP : ∀ s, (Arg s a ∧ slotIndex a s = j) ↔ (Arg (e s) (e a) ∧ slotIndex (e a) (e s) = j) :=
    fun s => by rw [arg_iso e, slotIndex_iso e]
  unfold argAt
  by_cases h : ∃! s, Arg s a ∧ slotIndex a s = j
  · have h' : ∃! s, Arg s (e a) ∧ slotIndex (e a) s = j := by
      obtain ⟨s, hs, hu⟩ := h
      refine ⟨e s, (hP s).mp hs, fun t ht => ?_⟩
      have := hu (e.symm t) ((hP _).mpr (by simpa using ht))
      rw [← this]
      simp
    rw [dite_eq_left h, dite_eq_left h', termOf_iso e]
    congr 1
    exact h'.unique ((hP _).mp h.exists.choose_spec) h'.exists.choose_spec
  · have h' : ¬∃! s, Arg s (e a) ∧ slotIndex (e a) s = j := by
      rintro ⟨t, ht, hu⟩
      refine h ⟨e.symm t, (hP _).mpr (by simpa using ht), fun s hs => ?_⟩
      have := hu (e s) ((hP s).mp hs)
      rw [← this]
      simp
    rw [dite_eq_right h, dite_eq_right h']

private theorem readAtom_iso (a : A) : readAtom a = readAtom (e a) := by
  unfold readAtom
  rw [nameVal_iso e a]
  congr 1
  apply List.ext_getElem
  · simp [arity_iso e a]
  · intro j h1 h2
    simp [argAt_iso e a]

private theorem represents_iso (q : Problem.Query) : Represents A q ↔ Represents B q := by
  unfold Represents
  refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_)
    (forall_congr' fun x => iff_congr Iff.rfl ?_)
  · constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e a, (pos_iso e a).mp ha, (readAtom_iso e a).symm⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨e.symm b, (pos_iso e _).mpr (by simpa using hb), ?_⟩
      rw [readAtom_iso e]
      simp
  · constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e a, (neg_iso e a).mp ha, (readAtom_iso e a).symm⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨e.symm b, (neg_iso e _).mpr (by simpa using hb), ?_⟩
      rw [readAtom_iso e]
      simp

end Iso

/-- **`CQ¬_HT` membership, on finite structures**: the structure represents a query (in the
sense of `Represents`) that belongs to `CQ¬_HT`. -/
def problem : DecisionProblem L where
  Holds := fun A _ => ∃ q : Problem.Query, Represents A q ∧ Problem.IsYes q
  iso_invariant := fun e => exists_congr fun q => and_congr (represents_iso e q) Iff.rfl

/-! ### Yes-instances depend only on the sets of atoms -/

private theorem isYes_congr {q q' : Problem.Query} (hp : ∀ x, x ∈ q.pos ↔ x ∈ q'.pos)
    (hn : ∀ x, x ∈ q.neg ↔ x ∈ q'.neg) : Problem.IsYes q ↔ Problem.IsYes q' := by
  simp only [Problem.IsYes, Problem.InCQHT, Problem.Query.Safe, Problem.Contained,
    Problem.Query.Holds, Problem.Hom, hp, hn]

/-- On a structure representing `q`, the problem answers as `q` does. -/
theorem problem_iff_of_represents {A : Type} [L.Structure A] {q : Problem.Query}
    (h : Represents A q) : problem A ↔ Problem.IsYes q := by
  constructor
  · rintro ⟨q', h', hy⟩
    exact (isYes_congr (fun x => (h.1 x).trans (h'.1 x).symm)
      (fun x => (h.2 x).trans (h'.2 x).symm)).mpr hy
  · exact fun hy => ⟨q, h, hy⟩

/-! ### The encoding -/

/-- The atoms of a query, its positive atoms first, then its negated atoms. -/
def atoms (q : Problem.Instance) : List Problem.Atom := Problem.Query.pos q ++ Problem.Query.neg q

/-- The argument slots of a query: pairs of an atom index and an argument index. -/
abbrev Slot (q : Problem.Instance) : Type :=
  Σ i : Fin (atoms q).length, Fin ((atoms q)[i]).args.length

/-- The universe encoding a query: its atoms, its argument slots, and `size q` bit positions. -/
abbrev Univ (q : Problem.Instance) : Type :=
  Fin (atoms q).length ⊕ Slot q ⊕ Fin (Problem.size q)

/-- The name of a term. -/
def termName : Problem.Term → ℕ
  | .var v => v
  | .const c => c

/-- Whether a term is a variable. -/
def termIsVar : Problem.Term → Bool
  | .var _ => true
  | .const _ => false

/-- The term in a slot. -/
def slotTerm (q : Problem.Instance) (s : Slot q) : Problem.Term := ((atoms q)[s.1]).args[s.2]

/-- The key ordering the universe: atoms by index, then slots by atom index and argument
index, then positions by index. -/
def key (q : Problem.Instance) : Univ q → ℕ ×ₗ ℕ ×ₗ ℕ
  | .inl i => toLex (0, toLex (i.val, 0))
  | .inr (.inl s) => toLex (1, toLex (s.1.val, s.2.val))
  | .inr (.inr p) => toLex (2, toLex (p.val, 0))

/-- The encoder: the relations of the structure encoding a query, as computations. -/
def relBool (q : Problem.Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → Univ q) : Bool :=
  match n, R with
  | _, .pos => match x 0 with
    | .inl i => decide (i.val < (Problem.Query.pos q).length)
    | _ => false
  | _, .neg => match x 0 with
    | .inl i => decide ((Problem.Query.pos q).length ≤ i.val)
    | _ => false
  | _, .slot => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .arg => match x 0, x 1 with
    | .inr (.inl s), .inl i => decide (s.1 = i)
    | _, _ => false
  | _, .var => match x 0 with
    | .inr (.inl s) => termIsVar (slotTerm q s)
    | _ => false
  | _, .posn => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .bit => match x 0, x 1 with
    | .inl i, .inr (.inr p) => ((atoms q)[i]).pred.testBit p.val
    | .inr (.inl s), .inr (.inr p) => (termName (slotTerm q s)).testBit p.val
    | _, _ => false
  | _, .le => decide (key q (x 0) ≤ key q (x 1))

private theorem size_eq (q : Problem.Instance) :
    Problem.size q = 1 + ((atoms q).map Problem.Atom.size).sum := by
  simp [Problem.size, atoms, List.sum_append, Nat.add_assoc]

private theorem length_le_termSizes (l : List Problem.Term) :
    l.length ≤ (l.map Problem.Term.size).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have : 1 ≤ t.size := by cases t <;> simp [Problem.Term.size]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem card_univ_le (q : Problem.Instance) :
    (atoms q).length + ∑ i : Fin (atoms q).length, ((atoms q)[i]).args.length + 1 ≤
      Problem.size q := by
  have hs : (∑ i : Fin (atoms q).length, ((atoms q)[i]).args.length) =
      ((atoms q).map fun a => a.args.length).sum :=
    Fin.sum_univ_fun_getElem (atoms q) fun a => a.args.length
  rw [size_eq, hs]
  have h : ∀ l : List Problem.Atom, l.length + (l.map fun a => a.args.length).sum ≤
      (l.map Problem.Atom.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have := length_le_termSizes a.args
      simp only [List.length_cons, List.map_cons, List.sum_cons, Problem.Atom.size]
      omega
  have := h (atoms q)
  omega

/-- **The encoding** of queries: universe `Univ q` (atoms, argument slots, and `size q` bit
positions), relations computed by `relBool`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun q {_} R => relBool q R
  card_le := Encoding.linear_bound (c := 2) fun q => by
    have := card_univ_le q
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    omega
  le_card := Encoding.linear_bound (c := 1) fun q => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The reading of an encoded query -/

section Encoded

variable {q : Problem.Instance}

/-- The structure on the universe of an encoded query. -/
local instance encStr (q : Problem.Instance) : L.Structure (Univ q) := encoding.str q

/-- The atom element of index `i`. -/
abbrev atomPt (q : Problem.Instance) (i : Fin (atoms q).length) : Univ q := .inl i
/-- The slot element `s`. -/
abbrev slotPt (q : Problem.Instance) (s : Slot q) : Univ q := .inr (.inl s)
/-- The bit position of index `p`. -/
abbrev posnPt (q : Problem.Instance) (p : Fin (Problem.size q)) : Univ q := .inr (.inr p)

private theorem le_iff (x y : Univ q) : Le x y ↔ key q x ≤ key q y := by
  change relBool q rLe ![x, y] = true ↔ _
  simp [relBool]

private theorem posn_iff (x : Univ q) : IsPosn x ↔ ∃ p, x = posnPt q p := by
  change relBool q rPosn ![x] = true ↔ _
  rcases x with i | s | p <;> simp [relBool]

private theorem arg_iff (x : Univ q) (i : Fin (atoms q).length) :
    Arg x (atomPt q i) ↔ ∃ j, x = slotPt q ⟨i, j⟩ := by
  change relBool q rArg ![x, atomPt q i] = true ↔ _
  rcases x with i' | ⟨i', j⟩ | p
  · simp [relBool]
  · simp only [relBool, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨j, rfl⟩
    · rintro ⟨j', h⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at h
      exact h.1
  · simp [relBool]

private theorem var_slot (s : Slot q) : IsVar (slotPt q s) ↔ termIsVar (slotTerm q s) = true :=
  Iff.rfl

private theorem bit_atom (i : Fin (atoms q).length) (p : Fin (Problem.size q)) :
    Bit (atomPt q i) (posnPt q p) ↔ ((atoms q)[i]).pred.testBit p.val := Iff.rfl

private theorem bit_slot (s : Slot q) (p : Fin (Problem.size q)) :
    Bit (slotPt q s) (posnPt q p) ↔ (termName (slotTerm q s)).testBit p.val := Iff.rfl

private theorem pos_iff (x : Univ q) :
    IsPos x ↔ ∃ i : Fin (atoms q).length, x = atomPt q i ∧ i.val < (Problem.Query.pos q).length := by
  change relBool q rPos ![x] = true ↔ _
  rcases x with i | s | p <;> simp [relBool]

private theorem neg_iff (x : Univ q) :
    IsNeg x ↔ ∃ i : Fin (atoms q).length, x = atomPt q i ∧
      (Problem.Query.pos q).length ≤ i.val := by
  change relBool q rNeg ![x] = true ↔ _
  rcases x with i | s | p <;> simp [relBool]

private theorem sum_bits_factor (m : ℕ) (c : ℕ → Bool) :
    (∑ i ∈ Finset.range (m + 1), if c i then 2 ^ i else 0) =
      2 * (∑ i ∈ Finset.range m, if c (i + 1) then 2 ^ i else 0) + (if c 0 then 1 else 0) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [pow_succ, Nat.mul_comm]

private theorem sum_bits_value (m k : ℕ) (h : k < 2 ^ m) :
    (∑ i ∈ Finset.range m, if Nat.testBit k i then 2 ^ i else 0) = k := by
  induction m generalizing k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    omega
  | succ m ih =>
    rw [sum_bits_factor]
    simp only [Nat.testBit_add_one, Nat.testBit_zero]
    have h2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
    have hk2 : k / 2 < 2 ^ m := by omega
    rw [ih (k / 2) hk2]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm] <;> omega

private theorem posnPt_injective : Function.Injective (posnPt q) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective h)

private theorem bitRank_posnPt (p : Fin (Problem.size q)) :
    bitRank Le IsPosn (posnPt q p) = p.val := by
  have hset : {y : Univ q | IsPosn y ∧ Le y (posnPt q p) ∧ y ≠ posnPt q p} =
      posnPt q '' Set.Iio p := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, posn_iff, le_iff]
    constructor
    · rintro ⟨⟨p', rfl⟩, hle, hne⟩
      refine ⟨p', ?_, rfl⟩
      have hne' : p' ≠ p := fun h => hne (h ▸ rfl)
      simp only [key, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or,
        le_refl, and_true] at hle
      exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne'
    · rintro ⟨p', hp', rfl⟩
      refine ⟨⟨p', rfl⟩, ?_, fun h => absurd (posnPt_injective h) (ne_of_lt hp')⟩
      simp only [key, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or,
        le_refl, and_true]
      exact Or.inl (Fin.lt_def.mp hp')
  rw [bitRank, hset, Set.ncard_image_of_injective _ posnPt_injective, ← Finset.coe_Iio,
    Set.ncard_coe_finset, Fin.card_Iio]

private theorem binNum_enc (v : ℕ) (hv : v < 2 ^ Problem.size q) (b : Univ q → Prop)
    (hb : ∀ p : Fin (Problem.size q), b (posnPt q p) ↔ v.testBit p.val) :
    binNum Le IsPosn b = v := by
  have hset : {y : Univ q | IsPosn y ∧ b y} =
      posnPt q '' ↑(Finset.univ.filter fun p : Fin (Problem.size q) => v.testBit p.val) := by
    ext y
    simp only [Set.mem_ofPred_eq, posn_iff, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image]
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hb p).mp hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (hb p).mpr hp⟩
  rw [binNum, hset, finsum_mem_image posnPt_injective.injOn, finsum_mem_coe_finset]
  simp only [bitRank_posnPt]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if v.testBit i then 2 ^ i else 0)]
  exact sum_bits_value _ _ hv

private theorem lt_two_pow_of_bitLength_le {n m : ℕ} (h : Problem.bitLength n ≤ m) :
    n < 2 ^ m :=
  lt_of_lt_of_le (Nat.lt_size_self n)
    (Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans h))

private theorem atom_size_lt (i : Fin (atoms q).length) :
    ((atoms q)[i]).size < Problem.size q := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.Atom.size)
    (List.getElem_mem i.isLt))
  rw [size_eq]
  simp only [Fin.getElem_fin] at this ⊢
  omega

private theorem nameVal_atom (i : Fin (atoms q).length) :
    nameVal (atomPt q i) = ((atoms q)[i]).pred := by
  refine binNum_enc _ (lt_two_pow_of_bitLength_le ?_) _ fun p => bit_atom i p
  have := atom_size_lt i
  simp only [Problem.Atom.size] at this
  omega

private theorem nameVal_slot (s : Slot q) : nameVal (slotPt q s) = termName (slotTerm q s) := by
  refine binNum_enc _ (lt_two_pow_of_bitLength_le ?_) _ fun p => bit_slot s p
  have h1 := atom_size_lt s.1
  have h2 : (slotTerm q s).size ≤ (((atoms q)[s.1]).args.map Problem.Term.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.Term.size) (List.getElem_mem s.2.isLt))
  have h3 : Problem.bitLength (termName (slotTerm q s)) ≤ (slotTerm q s).size := by
    cases slotTerm q s <;> simp [termName, Problem.Term.size]
  simp only [Problem.Atom.size] at h1
  omega

private theorem termOf_slot (s : Slot q) : termOf (slotPt q s) = slotTerm q s := by
  have hv := var_slot s
  have hn := nameVal_slot s
  unfold termOf
  rcases h : slotTerm q s with v | c
  · rw [h] at hv hn
    simp [hv, hn, termIsVar, termName]
  · rw [h] at hv hn
    simp [hv, hn, termIsVar, termName]

private theorem slotPt_injective (i : Fin (atoms q).length) :
    Function.Injective fun j : Fin ((atoms q)[i]).args.length => slotPt q ⟨i, j⟩ := by
  intro j j' h
  simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

private theorem arity_atom (i : Fin (atoms q).length) :
    arity (atomPt q i) = ((atoms q)[i]).args.length := by
  have hset : {s : Univ q | Arg s (atomPt q i)} =
      (fun j : Fin ((atoms q)[i]).args.length => slotPt q ⟨i, j⟩) '' Set.univ := by
    ext s
    simp [arg_iff, eq_comm]
  rw [arity, hset, Set.ncard_image_of_injective _ (slotPt_injective i), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem slotIndex_slot (i : Fin (atoms q).length) (j : Fin ((atoms q)[i]).args.length) :
    slotIndex (atomPt q i) (slotPt q ⟨i, j⟩) = j.val := by
  have hset : {s' : Univ q | Arg s' (atomPt q i) ∧ Le s' (slotPt q ⟨i, j⟩) ∧
      s' ≠ slotPt q ⟨i, j⟩} =
      (fun j' : Fin ((atoms q)[i]).args.length => slotPt q ⟨i, j'⟩) '' Set.Iio j := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, arg_iff, le_iff]
    constructor
    · rintro ⟨⟨j', rfl⟩, hle, hne⟩
      refine ⟨j', ?_, rfl⟩
      have hne' : j' ≠ j := fun h => hne (h ▸ rfl)
      simp only [key, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] at hle
      exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne'
    · rintro ⟨j', hj', rfl⟩
      refine ⟨⟨j', rfl⟩, ?_, fun h => absurd (slotPt_injective i h) (ne_of_lt hj')⟩
      simp only [key, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or]
      exact Fin.le_def.mp hj'.le
  rw [slotIndex, hset, Set.ncard_image_of_injective _ (slotPt_injective i), ← Finset.coe_Iio,
    Set.ncard_coe_finset, Fin.card_Iio]

private theorem argAt_atom (i : Fin (atoms q).length) (j : ℕ)
    (hj : j < ((atoms q)[i]).args.length) :
    argAt (atomPt q i) j = ((atoms q)[i]).args[j] := by
  have hu : ∃! s, Arg s (atomPt q i) ∧ slotIndex (atomPt q i) s = j := by
    refine ⟨slotPt q ⟨i, ⟨j, hj⟩⟩, ⟨(arg_iff _ i).mpr ⟨_, rfl⟩, slotIndex_slot i _⟩, ?_⟩
    rintro s ⟨hs, hidx⟩
    obtain ⟨j', rfl⟩ := (arg_iff s i).mp hs
    rw [slotIndex_slot] at hidx
    subst hidx
    rfl
  unfold argAt
  rw [dite_eq_left hu]
  have hc : hu.exists.choose = slotPt q ⟨i, ⟨j, hj⟩⟩ :=
    hu.unique hu.exists.choose_spec ⟨(arg_iff _ i).mpr ⟨_, rfl⟩, slotIndex_slot i _⟩
  rw [hc, termOf_slot]
  rfl

private theorem readAtom_atom (i : Fin (atoms q).length) :
    readAtom (atomPt q i) = (atoms q)[i] := by
  show (⟨_, _⟩ : Problem.Atom) = ⟨((atoms q)[i]).pred, ((atoms q)[i]).args⟩
  rw [nameVal_atom]
  congr 1
  apply List.ext_getElem
  · simp [arity_atom]
  · intro j h1 h2
    simp only [List.getElem_ofFn]
    exact argAt_atom i j h2

/-- An encoded query is represented by its encoding. -/
theorem represents_enc (q : Problem.Instance) : Represents (Univ q) q := by
  constructor
  · intro x
    simp only [pos_iff]
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < (atoms q).length := by simp [atoms]; omega
      refine ⟨atomPt q ⟨k, hk'⟩, ⟨⟨k, hk'⟩, rfl, hk⟩, ?_⟩
      rw [readAtom_atom]
      simp [atoms, List.getElem_append_left hk]
    · rintro ⟨a, ⟨i, rfl, hi⟩, rfl⟩
      refine ⟨i.val, hi, ?_⟩
      rw [readAtom_atom, Fin.getElem_fin]
      exact (List.getElem_append_left hi).symm
  · intro x
    simp only [neg_iff]
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : (Problem.Query.pos q).length + k < (atoms q).length := by simp [atoms]; omega
      refine ⟨atomPt q ⟨_, hk'⟩, ⟨⟨_, hk'⟩, rfl, by simp⟩, ?_⟩
      rw [readAtom_atom]
      simp [atoms, List.getElem_append_right]
    · rintro ⟨a, ⟨i, rfl, hi⟩, rfl⟩
      have hk : i.val - (Problem.Query.pos q).length < (Problem.Query.neg q).length := by
        have := i.isLt
        simp [atoms] at this
        omega
      refine ⟨i.val - (Problem.Query.pos q).length, hk, ?_⟩
      rw [readAtom_atom, Fin.getElem_fin]
      exact (List.getElem_append_right hi).symm

/-! ### Well-formedness -/

/-- `le` is a linear order. -/
noncomputable def wfOrder : L.Sentence :=
  fo% ∀ x y z, rLe(x, x) ∧ (rLe(x, y) ∧ rLe(y, z) → rLe(x, z)) ∧
    (rLe(x, y) ∧ rLe(y, x) → x ≐ y) ∧ (rLe(x, y) ∨ rLe(y, x))

/-- Every element has exactly one sort among positive atom, negated atom, slot, position. -/
noncomputable def wfSorts : L.Sentence :=
  fo% ∀ x, (rPos(x) ∨ rNeg(x) ∨ rSlot(x) ∨ rPosn(x)) ∧ ¬(rPos(x) ∧ rNeg(x)) ∧
    ¬(rPos(x) ∧ rSlot(x)) ∧ ¬(rPos(x) ∧ rPosn(x)) ∧ ¬(rNeg(x) ∧ rSlot(x)) ∧
    ¬(rNeg(x) ∧ rPosn(x)) ∧ ¬(rSlot(x) ∧ rPosn(x))

/-- `arg` relates slots to atoms, `var` marks slots, `bit` relates atoms and slots to
positions, and a slot belongs to at most one atom. -/
noncomputable def wfRelations : L.Sentence :=
  fo% ∀ x y z, (rArg(x, y) → rSlot(x) ∧ (rPos(y) ∨ rNeg(y))) ∧
    (rArg(x, y) ∧ rArg(x, z) → y ≐ z) ∧ (rVar(x) → rSlot(x)) ∧
    (rBit(x, y) → (rPos(x) ∨ rNeg(x) ∨ rSlot(x)) ∧ rPosn(y))

/-- Every slot belongs to an atom. -/
noncomputable def wfSlots : L.Sentence :=
  fo% ∀ x, rSlot(x) → ∃ y, rArg(x, y)

/-- **Well-formedness**: `le` is a linear order, the elements are sorted into positive atoms,
negated atoms, slots and positions, every slot belongs to exactly one atom, `var` marks slots
only, and `bit` relates atoms and slots to positions only. -/
noncomputable def wfSentence : L.Sentence := wfOrder ⊓ wfSorts ⊓ wfRelations ⊓ wfSlots

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

private theorem key_injective (q : Problem.Instance) : Function.Injective (key q) := by
  rintro (i | ⟨i, j⟩ | p) (i' | ⟨i', j'⟩ | p') h <;>
    simp only [key, toLex_inj, Prod.mk.injEq, Fin.val_inj, OfNat.ofNat_ne_zero,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, false_and, true_and,
      and_true] at h
  · rw [h]
  · obtain ⟨rfl, hj⟩ := h
    rw [Fin.val_inj] at hj
    rw [hj]
  · rw [h]

private theorem isLinOrd_enc (q : Problem.Instance) : IsLinOrd (Le (A := Univ q)) :=
  isLinOrd_of_key (LeK := (· ≤ ·)) ⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm,
    le_total⟩ (key q) (key_injective q) le_iff

/-- Every encoded query is well-formed. -/
theorem wellFormed_enc (q : Problem.Instance) : wellFormed (encoding.Univ q) := by
  change Univ q ⊨ wfSentence
  have hlin := isLinOrd_enc q
  simp only [wfSentence, wfOrder, wfSorts, wfRelations, wfSlots, Sentence.Realize,
    Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  refine ⟨⟨⟨fun v => ?_, fun v => ?_⟩, fun v => ?_⟩, fun v => ?_⟩
  · exact ⟨hlin.1 _, fun h => hlin.2.1 _ _ _ h.1 h.2, fun h => hlin.2.2.1 _ _ h.1 h.2,
      hlin.2.2.2 _ _⟩
  · generalize v 0 = x
    change (relBool q rPos ![x] ∨ relBool q rNeg ![x] ∨ relBool q rSlot ![x] ∨
      relBool q rPosn ![x]) ∧ ¬(relBool q rPos ![x] ∧ relBool q rNeg ![x]) ∧
      ¬(relBool q rPos ![x] ∧ relBool q rSlot ![x]) ∧ ¬(relBool q rPos ![x] ∧ relBool q rPosn ![x]) ∧
      ¬(relBool q rNeg ![x] ∧ relBool q rSlot ![x]) ∧ ¬(relBool q rNeg ![x] ∧ relBool q rPosn ![x]) ∧
      ¬(relBool q rSlot ![x] ∧ relBool q rPosn ![x])
    rcases x with i | s | p <;> simp [relBool]
    omega
  · generalize v 0 = x, v 1 = y, v 2 = z
    change (relBool q rArg ![x, y] → relBool q rSlot ![x] ∧ (relBool q rPos ![y] ∨
      relBool q rNeg ![y])) ∧ (relBool q rArg ![x, y] ∧ relBool q rArg ![x, z] → y = z) ∧
      (relBool q rVar ![x] → relBool q rSlot ![x]) ∧ (relBool q rBit ![x, y] →
      (relBool q rPos ![x] ∨ relBool q rNeg ![x] ∨ relBool q rSlot ![x]) ∧ relBool q rPosn ![y])
    rcases x with i | s | p <;> rcases y with i' | s' | p' <;> rcases z with i'' | s'' | p'' <;>
      simp [relBool] <;> omega
  · generalize hx : v 0 = x
    change relBool q rSlot ![x] → ∃ y : Fin 1 → Univ q, relBool q rArg ![x, y 0]
    rcases x with i | ⟨i, j⟩ | p <;> simp [relBool]
    exact ⟨fun _ => .inl i, by simp⟩

end Encoded

/-- **The encoding is faithful**: a query is in `CQ¬_HT` exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun q => by
  let _ : L.Structure (Univ q) := encoding.str q
  have h := problem_iff_of_represents (A := Univ q) (represents_enc q)
  exact ⟨fun hy => ⟨wellFormed_enc q, h.mpr hy⟩, fun hw => h.mp hw.2⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation L)

/-- `pos`, computed on a presented structure. -/
def cPos (a : Fin S.card) : Bool := S.relBool rPos ![a]
/-- `neg`, computed on a presented structure. -/
def cNeg (a : Fin S.card) : Bool := S.relBool rNeg ![a]
/-- `arg`, computed on a presented structure. -/
def cArg (s a : Fin S.card) : Bool := S.relBool rArg ![s, a]
/-- `var`, computed on a presented structure. -/
def cVar (s : Fin S.card) : Bool := S.relBool rVar ![s]
/-- `posn`, computed on a presented structure. -/
def cPosn (p : Fin S.card) : Bool := S.relBool rPosn ![p]
/-- `bit`, computed on a presented structure. -/
def cBit (x p : Fin S.card) : Bool := S.relBool rBit ![x, p]
/-- `le`, computed on a presented structure. -/
def cLe (x y : Fin S.card) : Bool := S.relBool rLe ![x, y]

/-- The rank of a position: the number of positions strictly below it. -/
def cRank (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p' => cPosn S p' = true ∧ cLe S p' p = true ∧ p' ≠ p).card

/-- The name carried by an element, read in binary on the positions. -/
def cName (x : Fin S.card) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => cPosn S p = true ∧ cBit S x p = true), 2 ^ cRank S p

/-- The term in a slot. -/
def cTerm (s : Fin S.card) : Problem.Term :=
  if cVar S s then .var (cName S s) else .const (cName S s)

/-- The number of slots of an atom. -/
def cArity (a : Fin S.card) : ℕ := (Finset.univ.filter fun s => cArg S s a = true).card

/-- The index of a slot among the slots of an atom. -/
def cSlotIndex (a s : Fin S.card) : ℕ :=
  (Finset.univ.filter fun s' => cArg S s' a = true ∧ cLe S s' s = true ∧ s' ≠ s).card

/-- The argument of index `j` of an atom: the term in its unique slot of index `j`, or the
constant named `0` if there is no such unique slot. -/
def cArgAt (a : Fin S.card) (j : ℕ) : Problem.Term :=
  let c := Finset.univ.filter fun s => cArg S s a = true ∧ cSlotIndex S a s = j
  if h : c.card = 1 then cTerm S (c.min' (Finset.card_pos.mp (by omega))) else .const 0

/-- The atom carried by an atom element. -/
def cAtom (a : Fin S.card) : Problem.Atom :=
  ⟨cName S a, List.ofFn fun j : Fin (cArity S a) => cArgAt S a j⟩

/-- The query read off a presented structure: its positive (resp. negated) atoms are those
carried by the `pos` (resp. `neg`) elements, in the order of the presentation. -/
def decodeQuery : Problem.Instance :=
  (⟨((List.finRange S.card).filter (cPos S)).map (cAtom S),
    ((List.finRange S.card).filter (cNeg S)).map (cAtom S)⟩ : Problem.Query)

/-- **The decoder**: every presented structure is read as the query `decodeQuery`. -/
def decode : Option Problem.Instance := some (decodeQuery S)

private theorem cRank_eq (p : Fin S.card) : cRank S p = bitRank Le IsPosn p := by
  rw [bitRank, cRank, ← Set.ncard_coe_finset]
  congr 1
  ext p'
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rfl

private theorem cName_eq (x : Fin S.card) : cName S x = nameVal x := by
  rw [nameVal, binNum, cName]
  have hset : {p : Fin S.card | IsPosn p ∧ Bit x p} =
      ↑(Finset.univ.filter fun p => cPosn S p = true ∧ cBit S x p = true) := by
    ext p
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rfl
  rw [hset, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [cRank_eq]

private theorem cTerm_eq (s : Fin S.card) : cTerm S s = termOf s := by
  unfold cTerm termOf
  rw [cName_eq]
  by_cases h : cVar S s = true
  · have h' : IsVar s := h
    simp [h, h']
  · have h' : ¬IsVar s := h
    simp [h, h']

private theorem cArity_eq (a : Fin S.card) : cArity S a = arity a := by
  rw [arity, cArity, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rfl

private theorem cSlotIndex_eq (a s : Fin S.card) : cSlotIndex S a s = slotIndex a s := by
  rw [slotIndex, cSlotIndex, ← Set.ncard_coe_finset]
  congr 1
  ext s'
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rfl

private theorem cArgAt_eq (a : Fin S.card) (j : ℕ) : cArgAt S a j = argAt a j := by
  have hmem : ∀ s, s ∈ Finset.univ.filter (fun s => cArg S s a = true ∧ cSlotIndex S a s = j) ↔
      (Arg s a ∧ slotIndex a s = j) := by
    intro s
    rw [Finset.mem_filter, cSlotIndex_eq]
    simp only [Finset.mem_univ, true_and]
    rfl
  unfold cArgAt argAt
  by_cases hu : ∃! s, Arg s a ∧ slotIndex a s = j
  · obtain ⟨s₀, hs₀, hu₀⟩ := hu
    have hc : Finset.univ.filter (fun s => cArg S s a = true ∧ cSlotIndex S a s = j) = {s₀} := by
      ext s
      rw [hmem, Finset.mem_singleton]
      exact ⟨hu₀ s, fun h => h ▸ hs₀⟩
    have hu : ∃! s, Arg s a ∧ slotIndex a s = j := ⟨s₀, hs₀, hu₀⟩
    simp only [hc, Finset.card_singleton, Finset.min'_singleton, dite_true]
    rw [dite_eq_left hu, cTerm_eq]
    congr 1
    exact (hu₀ _ hu.exists.choose_spec).symm
  · have hc : (Finset.univ.filter fun s => cArg S s a = true ∧ cSlotIndex S a s = j).card ≠ 1 := by
      intro h1
      obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp h1
      refine hu ⟨s₀, (hmem s₀).mp (by rw [hs₀]; exact Finset.mem_singleton_self _),
        fun s hs => ?_⟩
      have := (hmem s).mpr hs
      rw [hs₀, Finset.mem_singleton] at this
      exact this
    simp only [hc, dite_false]
    rw [dite_eq_right hu]

private theorem cAtom_eq (a : Fin S.card) : cAtom S a = readAtom a := by
  unfold cAtom readAtom
  rw [cName_eq]
  congr 1
  apply List.ext_getElem
  · simp [cArity_eq]
  · intro j h1 h2
    simp [cArgAt_eq]

private theorem represents_decode : Represents (Fin S.card) (decodeQuery S) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change x ∈ ((List.finRange S.card).filter (cPos S)).map (cAtom S) ↔ _
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, cAtom_eq]
    rfl
  · change x ∈ ((List.finRange S.card).filter (cNeg S)).map (cAtom S) ↔ _
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, cAtom_eq]
    rfl

end Decoder

/-- **The decoding**: every presented structure decodes to the query it represents, which
`problem` answers as `CQ¬_HT` membership does. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun S q hq => by
    obtain rfl := Option.some.inj hq
    exact (problem_iff_of_represents (represents_decode S)).symm
  total := fun _ _ _ => rfl

/-! ### A worked example

The query `q() :- P₃(x₀, c₅) ∧ P₃(x₁, x₀) ∧ ¬R₇(x₀)` (predicate names `3` and `7`), encoded,
presented with its elements listed in order and in reverse order, decodes back to itself (up to
the order of the atoms, which the presentation fixes). -/

/-- The worked query. -/
private def exQ : Problem.Instance :=
  (⟨[⟨3, [.var 0, .const 5]⟩, ⟨3, [.var 1, .var 0]⟩], [⟨7, [.var 0]⟩]⟩ : Problem.Query)

/-- The elements of an encoded universe, listed: atoms, slots, positions. -/
private def univList (q : Problem.Instance) : List (Univ q) :=
  (List.finRange (atoms q).length).map Sum.inl ++
  ((List.finRange (atoms q).length).flatMap fun i =>
      (List.finRange ((atoms q)[i]).args.length).map fun j => Sum.inr (Sum.inl ⟨i, j⟩)) ++
  (List.finRange (Problem.size q)).map fun p => Sum.inr (Sum.inr p)

/-- The encoding of `q`, presented along a listing of its universe. -/
private def presentAlong (q : Problem.Instance) (l : List (Univ q)) : FinPresentation L where
  card := l.length
  relBool := fun R x => relBool q R fun k => l[x k]

#guard ((decode (presentAlong exQ (univList exQ))).map fun (i : Problem.Query) =>
  i.pos == Problem.Query.pos exQ && i.neg == Problem.Query.neg exQ) == some true
#guard ((decode (presentAlong exQ (univList exQ).reverse)).map fun (i : Problem.Query) =>
  i.pos.reverse == Problem.Query.pos exQ && i.neg == Problem.Query.neg exQ) == some true

end Spec

/-- **Corollary 26** (Oriol, ICDT 2026): deciding `CQ¬_HT` membership is EXPTIME-hard, here on
well-formed structures encoding queries. -/
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem)
