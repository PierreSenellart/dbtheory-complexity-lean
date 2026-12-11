import Problem
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Theorem 30 over finite structures

A query with negation (`Problem.Query`) is encoded as a finite structure of the vocabulary
`Language.negQuery`. The universe has three kinds of elements:

* one element for each positive atom (marked `isPos`);
* one element for each negated atom (marked `isNeg`);
* `width i` *positions* (the remaining elements), linearly ordered by `lt`.

The position of rank `j` (the `j`-th position in the order, from `0`) stands for the number
`j`. It indexes the bits of names (predicate, variable and constant names are written in
binary) and the arguments of atoms:

* `predBit(a, p)`: bit `rank p` of the predicate name of atom `a` is `1`;
* `argAt(a, p)`: atom `a` has an argument at index `rank p` (so the arity of `a` is the
  number of positions marked by `argAt(a, ·)`);
* `argVar(a, p)`: the argument of `a` at index `rank p` is a variable (otherwise it is a
  constant);
* `argBit(a, p, b)`: bit `rank b` of the name of the argument of `a` at index `rank p` is
  `1`.

`Spec.problem k` reads the query off a finite structure (`Spec.readQuery`) and asks whether
it is a yes-instance of `Problem.IsYes k`. `Spec.wfSentence` is the first-order sentence
stating that a structure has the shape above (`Spec.WellFormedStr` spells it out); every
encoding satisfies it (`Spec.wellFormedStr_enc`).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FirstOrder.Language

/-- The relational vocabulary of queries with negation: atom elements of either polarity,
positions linearly ordered by `lt`, and the bits, arities and term kinds of atoms indexed by
positions. -/
fo_language negQuery with nq where
  /-- `isPos(a)`: `a` is a positive atom of the query. -/
  isPos : 1
  /-- `isNeg(a)`: `a` is a negated atom of the query. -/
  isNeg : 1
  /-- `lt(p, p')`: position `p` comes before position `p'`. -/
  lt : 2
  /-- `predBit(a, p)`: bit `rank p` of the predicate name of atom `a` is `1`. -/
  predBit : 2
  /-- `argAt(a, p)`: atom `a` has an argument at index `rank p`. -/
  argAt : 2
  /-- `argVar(a, p)`: the argument of atom `a` at index `rank p` is a variable. -/
  argVar : 2
  /-- `argBit(a, p, b)`: bit `rank b` of the name of the argument of atom `a` at index
  `rank p` is `1`. -/
  argBit : 3

end FirstOrder.Language

namespace Spec

open Problem

/-! ## The vocabulary -/

/-- The vocabulary, the same for every bound `k`. -/
abbrev L (_ : Param) : Language := Language.negQuery

instance (k : Param) : (L k).IsRelational :=
  inferInstanceAs Language.negQuery.IsRelational

/-! ## The encoding -/

/-- The name of a term (of a variable or of a constant). -/
def termName : Problem.Term → ℕ
  | .var v => v
  | .const c => c

/-- Whether a term is a variable. -/
def termIsVar : Problem.Term → Bool
  | .var _ => true
  | .const _ => false

/-- The number of positions an atom needs: the binary length of its predicate name, its
arity, and the binary lengths of the names of its arguments. -/
def atomWidth (a : Atom) : ℕ :=
  max (numSize a.pred)
    (max a.args.length ((a.args.map fun t => numSize (termName t)).foldr max 0))

/-- The number of positions of the encoding of a query: the largest `atomWidth` of its atoms,
and at least `1`. -/
def width (i : Instance) : ℕ :=
  max 1 (max (i.pos.sup atomWidth) (i.neg.sup atomWidth))

/-- The universe of the encoding of a query: its positive atoms, its negated atoms, and
`width i` positions. -/
abbrev Univ (i : Instance) : Type :=
  {a // a ∈ i.pos} ⊕ {a // a ∈ i.neg} ⊕ Fin (width i)

/-- The atom an element of the encoding stands for, if any. -/
def atomOf {i : Instance} : Univ i → Option Atom
  | .inl a => some a.1
  | .inr (.inl a) => some a.1
  | .inr (.inr _) => none

/-- The index a position of the encoding stands for, if the element is a position. -/
def posOf {i : Instance} : Univ i → Option ℕ
  | .inr (.inr j) => some j.1
  | _ => none

/-- The encoder: the relations of the encoding of a query `i`, as computations. -/
def encRel (i : Instance) {n : ℕ} (R : Language.negQuery.Relations n) (x : Fin n → Univ i) :
    Bool :=
  match n, R with
  | _, .isPos => (x 0).isLeft
  | _, .isNeg =>
    match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .lt =>
    match posOf (x 0), posOf (x 1) with
    | some j, some j' => decide (j < j')
    | _, _ => false
  | _, .predBit =>
    match atomOf (x 0), posOf (x 1) with
    | some a, some j => a.pred.testBit j
    | _, _ => false
  | _, .argAt =>
    match atomOf (x 0), posOf (x 1) with
    | some a, some j => decide (j < a.args.length)
    | _, _ => false
  | _, .argVar =>
    match atomOf (x 0), posOf (x 1) with
    | some a, some j => (a.args[j]?.map termIsVar).getD false
    | _, _ => false
  | _, .argBit =>
    match atomOf (x 0), posOf (x 1), posOf (x 2) with
    | some a, some j, some b => (a.args[j]?.map fun t => (termName t).testBit b).getD false
    | _, _, _ => false

/-! ## Reading a query off a structure -/

/-- A table of the relations of the vocabulary on a type `A`, as computations. -/
abbrev RelTable (A : Type) : Type :=
  ∀ {n : ℕ}, Language.negQuery.Relations n → (Fin n → A) → Bool

section Reading

variable {A : Type} [Fintype A] (r : RelTable A)

/-- The positions: the elements that are neither positive nor negated atoms. -/
def positions : Finset A :=
  Finset.univ.filter fun x => r nqIsPos ![x] = false ∧ r nqIsNeg ![x] = false

/-- The rank of an element: the number of positions before it. -/
def rank (p : A) : ℕ :=
  ((positions r).filter fun p' => r nqLt ![p', p] = true).card

/-- The number whose binary digits are given by `bit` on positions: bit `rank p` is `1`
exactly when `bit p` holds. -/
def readNum (bit : A → Bool) : ℕ :=
  ∑ p ∈ (positions r).filter (fun p => bit p = true), 2 ^ rank r p

/-- The arity of atom `a`: the number of positions marked by `argAt(a, ·)`. -/
def readArity (a : A) : ℕ :=
  ((positions r).filter fun p => r nqArgAt ![a, p] = true).card

/-- The argument of atom `a` at index `j`: a variable if `argVar(a, p)` for a position `p` of
rank `j`, a constant otherwise; its name has the bits `b` such that `argBit(a, p, b)` for a
position `p` of rank `j`. -/
def readTerm (a : A) (j : ℕ) : Problem.Term :=
  let name := readNum r fun b =>
    decide (∃ p ∈ positions r, rank r p = j ∧ r nqArgBit ![a, p, b] = true)
  if ∃ p ∈ positions r, rank r p = j ∧ r nqArgVar ![a, p] = true then .var name
  else .const name

/-- The atom an element stands for. -/
def readAtom (a : A) : Atom :=
  ⟨readNum r (fun p => r nqPredBit ![a, p]), (List.range (readArity r a)).map (readTerm r a)⟩

/-- The query a finite structure stands for: the atoms of the elements marked `isPos` are
its positive atoms, those of the elements marked `isNeg` its negated atoms. -/
def readQuery : Query :=
  ⟨(Finset.univ.filter fun x => r nqIsPos ![x] = true).image (readAtom r),
    (Finset.univ.filter fun x => r nqIsNeg ![x] = true).image (readAtom r)⟩

end Reading

/-! ## Transport of the reading along bijections -/

section Transport

variable {A B : Type} (e : A ≃ B)

private theorem comp_vec1 (x : A) : (e ∘ ![x]) = ![e x] := by
  funext i; fin_cases i; rfl

private theorem comp_vec2 (x y : A) : (e ∘ ![x, y]) = ![e x, e y] := by
  funext i; fin_cases i <;> rfl

private theorem comp_vec3 (x y z : A) : (e ∘ ![x, y, z]) = ![e x, e y, e z] := by
  funext i; fin_cases i <;> rfl

variable [Fintype A] [Fintype B] (rA : RelTable A) (rB : RelTable B)
variable
  (h : ∀ {n} (R : Language.negQuery.Relations n) (x : Fin n → A), rB R (e ∘ x) = rA R x)
include h

omit [Fintype A] [Fintype B] in
private theorem h1 {R : Language.negQuery.Relations 1} (x : A) : rB R ![e x] = rA R ![x] := by
  rw [← comp_vec1, h]

omit [Fintype A] [Fintype B] in
private theorem h2 {R : Language.negQuery.Relations 2} (x y : A) :
    rB R ![e x, e y] = rA R ![x, y] := by
  rw [← comp_vec2, h]

omit [Fintype A] [Fintype B] in
private theorem h3 {R : Language.negQuery.Relations 3} (x y z : A) :
    rB R ![e x, e y, e z] = rA R ![x, y, z] := by
  rw [← comp_vec3, h]

private theorem positions_map : positions rB = (positions rA).map e.toEmbedding := by
  ext y
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [← h1 e rA rB h, ← h1 e rA rB h, e.apply_symm_apply]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    rw [h1 e rA rB h, h1 e rA rB h]
    exact hx

private theorem rank_map (p : A) : rank rB (e p) = rank rA p := by
  unfold rank
  rw [positions_map e rA rB h, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp, Equiv.toEmbedding_apply]
  rw [h2 e rA rB h]

private theorem readNum_map (bit : B → Bool) : readNum rB bit = readNum rA (bit ∘ e) := by
  unfold readNum
  rw [positions_map e rA rB h, Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.toEmbedding_apply]
  rw [rank_map e rA rB h]

private theorem readArity_map (a : A) : readArity rB (e a) = readArity rA a := by
  unfold readArity
  rw [positions_map e rA rB h, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp, Equiv.toEmbedding_apply]
  rw [h2 e rA rB h]

private theorem exists_positions_map (P : B → Prop) :
    (∃ p ∈ positions rB, P p) ↔ ∃ p ∈ positions rA, P (e p) := by
  rw [positions_map e rA rB h]
  constructor
  · rintro ⟨p, hp, hP⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨x, hx, hP⟩
  · rintro ⟨x, hx, hP⟩
    exact ⟨e x, Finset.mem_map_of_mem _ hx, hP⟩

private theorem readTerm_map (a : A) (j : ℕ) : readTerm rB (e a) j = readTerm rA a j := by
  unfold readTerm
  simp only []
  have hname : (readNum rB fun b =>
      decide (∃ p ∈ positions rB, rank rB p = j ∧ rB nqArgBit ![e a, p, b] = true)) =
      readNum rA fun b =>
        decide (∃ p ∈ positions rA, rank rA p = j ∧ rA nqArgBit ![a, p, b] = true) := by
    rw [readNum_map e rA rB h]
    congr 1
    funext b
    simp only [Function.comp]
    congr 1
    rw [exists_positions_map e rA rB h]
    simp only [rank_map e rA rB h, h3 e rA rB h]
  have hvar : (∃ p ∈ positions rB, rank rB p = j ∧ rB nqArgVar ![e a, p] = true) ↔
      ∃ p ∈ positions rA, rank rA p = j ∧ rA nqArgVar ![a, p] = true := by
    rw [exists_positions_map e rA rB h]
    simp only [rank_map e rA rB h, h2 e rA rB h]
  rw [hname]
  simp only [hvar]

private theorem readAtom_map (a : A) : readAtom rB (e a) = readAtom rA a := by
  unfold readAtom
  rw [readArity_map e rA rB h, readNum_map e rA rB h]
  congr 1
  · congr 1
    funext p
    simp only [Function.comp]
    rw [h2 e rA rB h]
  · congr 1
    funext j
    exact readTerm_map e rA rB h a j

theorem readQuery_map : readQuery rB = readQuery rA := by
  unfold readQuery
  have key : ∀ (R : Language.negQuery.Relations 1),
      (Finset.univ.filter fun x => rB R ![x] = true).image (readAtom rB) =
        (Finset.univ.filter fun x => rA R ![x] = true).image (readAtom rA) := by
    intro R
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.symm y, ?_, ?_⟩
      · rw [← h1 e rA rB h, e.apply_symm_apply]
        exact hy
      · rw [← readAtom_map e rA rB h, e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, by rw [h1 e rA rB h]; exact hx, readAtom_map e rA rB h x⟩
  rw [key, key]

end Transport

/-! ## Reading an encoding gives back the query -/

section RoundTrip

private theorem sum_range_testBit (N n : ℕ) (hn : n < 2 ^ N) :
    ∑ j ∈ Finset.range N, (if n.testBit j then 2 ^ j else 0) = n := by
  induction N generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have h2 : n / 2 < 2 ^ N := by
      rw [pow_succ] at hn
      omega
    have hs : (∑ j ∈ Finset.range N, (if n.testBit (j + 1) then 2 ^ (j + 1) else 0)) =
        2 * ∑ j ∈ Finset.range N, (if (n / 2).testBit j then 2 ^ j else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hs, ih _ h2, Nat.testBit_zero]
    split_ifs with h <;> simp at h <;> omega

private theorem sum_fin_testBit (N n : ℕ) (hn : n < 2 ^ N) :
    ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N => n.testBit j = true),
      2 ^ (j : ℕ) = n := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if n.testBit j = true then 2 ^ j
    else 0)]
  simpa using sum_range_testBit N n hn

private theorem card_fin_filter_lt (N m : ℕ) (hm : m ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter fun j : Fin N => (j : ℕ) < m).card = m := by
  have : ((Finset.univ : Finset (Fin N)).filter fun j : Fin N => (j : ℕ) < m) =
      (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · intro hj
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.2
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem lt_two_pow_of_numSize_le {n N : ℕ} (h : numSize n ≤ N) : n < 2 ^ N :=
  Nat.size_le.mp (le_trans (le_max_right _ _) h)

variable (i : Instance)

/-- The position of index `j` in the encoding. -/
def posE (j : Fin (width i)) : Univ i := .inr (.inr j)

private theorem posE_injective : Function.Injective (posE i) := by
  intro j j' h
  simpa [posE] using h

/-- The positions of the encoding, as an embedding. -/
def posEmb : Fin (width i) ↪ Univ i := ⟨posE i, posE_injective i⟩

private theorem positions_enc :
    positions (fun {n} => encRel i (n := n)) = Finset.univ.map (posEmb i) := by
  ext x
  rcases x with a | a | j <;> simp [positions, encRel, posEmb, posE]

private theorem rank_enc (j : Fin (width i)) :
    rank (fun {n} => encRel i (n := n)) (posE i j) = j := by
  unfold rank
  rw [positions_enc, Finset.filter_map, Finset.card_map]
  have : ((Finset.univ : Finset (Fin (width i))).filter
      ((fun p' => encRel i nqLt ![p', posE i j] = true) ∘ posEmb i)) = Finset.Iio j := by
    ext j'
    simp [encRel, posEmb, posE, posOf]
  rw [this, Fin.card_Iio]

private theorem readNum_enc (bit : Univ i → Bool) :
    readNum (fun {n} => encRel i (n := n)) bit =
      ∑ j ∈ (Finset.univ : Finset (Fin (width i))).filter (fun j => bit (posE i j) = true),
        2 ^ (j : ℕ) := by
  unfold readNum
  rw [positions_enc, Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  rw [show posEmb i j = posE i j from rfl, rank_enc]

private theorem readNum_enc_eq (bit : Univ i → Bool) (n : ℕ) (hn : n < 2 ^ width i)
    (hbit : ∀ j, bit (posE i j) = n.testBit j) :
    readNum (fun {n} => encRel i (n := n)) bit = n := by
  rw [readNum_enc]
  simp only [hbit]
  exact sum_fin_testBit _ n hn

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem atomWidth_le {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) :
    atomWidth a ≤ width i := by
  unfold width
  rcases ha with ha | ha
  · exact le_trans (Finset.le_sup (f := atomWidth) ha)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (Finset.le_sup (f := atomWidth) ha)
      (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem pred_lt {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) : a.pred < 2 ^ width i :=
  lt_two_pow_of_numSize_le (le_trans (le_max_left _ _) (atomWidth_le i ha))

private theorem length_le {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) :
    a.args.length ≤ width i :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (atomWidth_le i ha)

private theorem name_lt {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) {t : Problem.Term}
    (ht : t ∈ a.args) : termName t < 2 ^ width i := by
  refine lt_two_pow_of_numSize_le (le_trans ?_ (atomWidth_le i ha))
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  exact le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)

private theorem atomOf_mem {x : Univ i} {a : Atom} (hx : atomOf x = some a) :
    a ∈ i.pos ∨ a ∈ i.neg := by
  rcases x with ⟨b, hb⟩ | ⟨b, hb⟩ | j
  · simp only [atomOf, Option.some.injEq] at hx
    exact Or.inl (hx ▸ hb)
  · simp only [atomOf, Option.some.injEq] at hx
    exact Or.inr (hx ▸ hb)
  · simp [atomOf] at hx

private theorem readArity_enc {x : Univ i} {a : Atom} (hx : atomOf x = some a) :
    readArity (fun {n} => encRel i (n := n)) x = a.args.length := by
  unfold readArity
  rw [positions_enc, Finset.filter_map, Finset.card_map]
  have : ((Finset.univ : Finset (Fin (width i))).filter
      ((fun p => encRel i nqArgAt ![x, p] = true) ∘ posEmb i)) =
      (Finset.univ : Finset (Fin (width i))).filter fun j : Fin (width i) =>
        (j : ℕ) < a.args.length := by
    ext j
    simp [encRel, posEmb, posE, posOf, hx]
  rw [this, card_fin_filter_lt _ _ (length_le i (atomOf_mem i hx))]

private theorem exists_rank_enc (j : Fin (width i)) (P : Univ i → Prop) :
    (∃ p ∈ positions (fun {n} => encRel i (n := n)),
      rank (fun {n} => encRel i (n := n)) p = j ∧ P p) ↔ P (posE i j) := by
  rw [positions_enc]
  constructor
  · rintro ⟨p, hp, hr, hP⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hp
    have hk : k = j := Fin.ext (by
      have := rank_enc i k
      rw [show posEmb i k = posE i k from rfl] at hr
      omega)
    subst hk
    exact hP
  · intro hP
    exact ⟨posE i j, Finset.mem_map_of_mem _ (Finset.mem_univ j), rank_enc i j, hP⟩

private theorem readTerm_enc {x : Univ i} {a : Atom} (hx : atomOf x = some a) (j : ℕ)
    (hj : j < a.args.length) :
    readTerm (fun {n} => encRel i (n := n)) x j = a.args[j] := by
  have ha := atomOf_mem i hx
  have hjN : j < width i := lt_of_lt_of_le hj (length_le i ha)
  have key := exists_rank_enc i ⟨j, hjN⟩
  have hget : a.args[j]? = some a.args[j] := List.getElem?_eq_getElem hj
  have hvar : (∃ p ∈ positions (fun {n} => encRel i (n := n)),
      rank (fun {n} => encRel i (n := n)) p = j ∧ encRel i nqArgVar ![x, p] = true) ↔
      termIsVar a.args[j] = true := by
    rw [key]
    simp [encRel, posE, posOf, hx, hget]
  have hname : (readNum (fun {n} => encRel i (n := n)) fun b =>
      decide (∃ p ∈ positions (fun {n} => encRel i (n := n)),
        rank (fun {n} => encRel i (n := n)) p = j ∧ encRel i nqArgBit ![x, p, b] = true)) =
      termName a.args[j] := by
    apply readNum_enc_eq i _ _ (name_lt i ha (List.getElem_mem hj))
    intro k
    rw [Bool.eq_iff_iff, decide_eq_true_iff, key]
    simp [encRel, posE, posOf, hx, hget]
  unfold readTerm
  dsimp only
  rw [hname]
  simp only [hvar]
  cases a.args[j] <;> rfl

private theorem readAtom_enc {x : Univ i} {a : Atom} (hx : atomOf x = some a) :
    readAtom (fun {n} => encRel i (n := n)) x = a := by
  have ha := atomOf_mem i hx
  unfold readAtom
  rw [readArity_enc i hx]
  have hpred : readNum (fun {n} => encRel i (n := n))
      (fun p => encRel i nqPredBit ![x, p]) = a.pred := by
    apply readNum_enc_eq i _ _ (pred_lt i ha)
    intro k
    simp [encRel, posE, posOf, hx]
  rw [hpred]
  obtain ⟨pr, args⟩ := a
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact readTerm_enc i hx j h2

theorem readQuery_enc : readQuery (fun {n} => encRel i (n := n)) = i := by
  obtain ⟨P, N⟩ := i
  unfold readQuery
  congr 1
  · ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with ⟨c, hc⟩ | ⟨c, hc⟩ | j
      · rw [readAtom_enc _ (x := .inl ⟨c, hc⟩) rfl]
        exact hc
      · simp [encRel] at hx
      · simp [encRel] at hx
    · intro hb
      exact ⟨.inl ⟨b, hb⟩, rfl, readAtom_enc _ rfl⟩
  · ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with ⟨c, hc⟩ | ⟨c, hc⟩ | j
      · simp [encRel] at hx
      · rw [readAtom_enc _ (x := .inr (.inl ⟨c, hc⟩)) rfl]
        exact hc
      · simp [encRel] at hx
    · intro hb
      exact ⟨.inr (.inl ⟨b, hb⟩), rfl, readAtom_enc _ rfl⟩

end RoundTrip

/-! ## Size bounds and the bundled encoding -/

section Size

private theorem term_size (t : Problem.Term) : t.size = 1 + numSize (termName t) := by
  cases t <;> rfl

private theorem foldr_max_le {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x ≤ m) :
    l.foldr max 0 ≤ m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem atomWidth_le_size (a : Atom) : atomWidth a ≤ a.size := by
  unfold atomWidth Atom.size
  have hlen : a.args.length ≤ (a.args.map Problem.Term.size).sum := by
    have := List.length_nsmul_le_sum (a.args.map Problem.Term.size) 1 (fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      rw [term_size]; omega)
    simpa using this
  have hnames : (a.args.map fun t => numSize (termName t)).foldr max 0 ≤
      (a.args.map Problem.Term.size).sum := by
    apply foldr_max_le
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.Term.size) ht)
    rw [term_size] at this
    omega
  omega

private theorem atom_size_le (i : Instance) {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) :
    a.size ≤ (width i + 1) ^ 2 := by
  unfold Atom.size
  have hw := atomWidth_le i ha
  have hp : numSize a.pred ≤ width i := le_trans (le_max_left _ _) hw
  have hl : a.args.length ≤ width i := length_le i ha
  have hs : (a.args.map Problem.Term.size).sum ≤ a.args.length * (1 + width i) := by
    have := List.sum_le_length_nsmul (a.args.map Problem.Term.size) (1 + width i)
      (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [term_size]
        have := name_lt i ha ht
        have h2 : numSize (termName t) ≤ width i := by
          refine le_trans ?_ hw
          refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
          exact le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)
        omega)
    simpa using this
  have : a.args.length * (1 + width i) ≤ width i * (1 + width i) :=
    Nat.mul_le_mul_right _ hl
  nlinarith

private theorem card_univ (i : Instance) :
    Nat.card (Univ i) = i.pos.card + i.neg.card + width i := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
    add_assoc]

private theorem card_le_size (s : Finset Atom) : s.card ≤ s.sum Atom.size := by
  have := Finset.card_nsmul_le_sum s Atom.size 1 (fun a _ => by unfold Atom.size; omega)
  simpa using this

private theorem width_le_size (i : Instance) : width i ≤ Problem.size i := by
  unfold width Problem.size
  refine max_le (by omega) (max_le ?_ ?_)
  · refine Finset.sup_le fun a ha => ?_
    have : a.size ≤ i.pos.sum Atom.size :=
      Finset.single_le_sum (f := Atom.size) (fun _ _ => Nat.zero_le _) ha
    have := atomWidth_le_size a
    omega
  · refine Finset.sup_le fun a ha => ?_
    have : a.size ≤ i.neg.sum Atom.size :=
      Finset.single_le_sum (f := Atom.size) (fun _ _ => Nat.zero_le _) ha
    have := atomWidth_le_size a
    omega

private theorem card_le_bound (i : Instance) : Nat.card (Univ i) ≤ 3 * (Problem.size i + 1) := by
  rw [card_univ]
  have h1 := card_le_size i.pos
  have h2 := card_le_size i.neg
  have h3 := width_le_size i
  unfold Problem.size at h3 ⊢
  omega

private theorem size_le_bound (i : Instance) :
    Problem.size i ≤ 1 * (Nat.card (Univ i) + 1) ^ 3 := by
  rw [card_univ, one_mul]
  have hP : i.pos.sum Atom.size ≤ i.pos.card * (width i + 1) ^ 2 := by
    have := Finset.sum_le_card_nsmul i.pos Atom.size ((width i + 1) ^ 2)
      (fun a ha => atom_size_le i (Or.inl ha))
    simpa using this
  have hN : i.neg.sum Atom.size ≤ i.neg.card * (width i + 1) ^ 2 := by
    have := Finset.sum_le_card_nsmul i.neg Atom.size ((width i + 1) ^ 2)
      (fun a ha => atom_size_le i (Or.inr ha))
    simpa using this
  unfold Problem.size
  set P := i.pos.card
  set N := i.neg.card
  set W := width i
  have h1 : (P + N + 1) * (W + 1) ^ 2 ≤ (P + N + W + 1) ^ 3 := by
    have ha : P + N + 1 ≤ P + N + W + 1 := by omega
    have hb : (W + 1) ^ 2 ≤ (P + N + W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (P + N + 1) * (W + 1) ^ 2 ≤ (P + N + W + 1) * (P + N + W + 1) ^ 2 :=
          Nat.mul_le_mul ha hb
      _ = (P + N + W + 1) ^ 3 := by ring
  have h2 : 1 ≤ (W + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

end Size

/-- The encoding of queries: the universe `Univ i` (positive atoms, negated atoms, and
`width i` positions), with the relations computed by `encRel`. -/
def encoding (k : Param) : Encoding (L k) Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R x => encRel i R x
  card_le := Encoding.linear_bound (c := 3) card_le_bound
  le_card := ⟨1, 3, size_le_bound⟩

theorem encoding_size (k : Param) : (encoding k).size = Problem.size := rfl

/-! ## The problem on finite structures -/

/-- The relation table of a structure, decided classically. -/
noncomputable def structTable (A : Type) [Language.negQuery.Structure A] : RelTable A :=
  fun R x => by classical exact decide (RelMap R x)

/-- The problem for the bound `k` on finite structures: the structure is finite, and the
query read off it (`readQuery`) is a yes-instance of `Problem.IsYes k`. -/
def problem (k : Param) : DecisionProblem (L k) where
  Holds A _ := ∃ _ : Fintype A, IsYes k (readQuery (structTable A))
  iso_invariant {A B} _ _ e := by
    have key : ∀ {A B : Type} [Language.negQuery.Structure A] [Language.negQuery.Structure B]
        (e : A ≃[Language.negQuery] B),
        (∃ _ : Fintype A, IsYes k (readQuery (structTable A))) →
          (∃ _ : Fintype B, IsYes k (readQuery (structTable B))) := by
      intro A B _ _ e ⟨hA, hy⟩
      let _ : Fintype B := Fintype.ofEquiv A e.toEquiv
      refine ⟨Fintype.ofEquiv A e.toEquiv, ?_⟩
      rw [readQuery_map e.toEquiv (structTable A) (structTable B) ?_]
      · exact hy
      · intro n R x
        unfold structTable
        simp only [decide_eq_decide]
        exact e.map_rel R x
    exact ⟨key e, key e.symm⟩

/-! ## Well-formedness -/

section Predicates

variable {A : Type} [Language.negQuery.Structure A]

/-- `x` is a positive atom. -/
def IsPos (x : A) : Prop := RelMap nqIsPos ![x]

/-- `x` is a negated atom. -/
def IsNeg (x : A) : Prop := RelMap nqIsNeg ![x]

/-- `x` is a position: neither a positive nor a negated atom. -/
def IsPosition (x : A) : Prop := ¬IsPos x ∧ ¬IsNeg x

/-- Position `p` comes before position `p'`. -/
def Before (p p' : A) : Prop := RelMap nqLt ![p, p']

/-- Bit `rank p` of the predicate name of atom `a` is `1`. -/
def PredBit (a p : A) : Prop := RelMap nqPredBit ![a, p]

/-- Atom `a` has an argument at index `rank p`. -/
def ArgAt (a p : A) : Prop := RelMap nqArgAt ![a, p]

/-- The argument of atom `a` at index `rank p` is a variable. -/
def ArgVar (a p : A) : Prop := RelMap nqArgVar ![a, p]

/-- Bit `rank b` of the name of the argument of atom `a` at index `rank p` is `1`. -/
def ArgBit (a p b : A) : Prop := RelMap nqArgBit ![a, p, b]

/-- Atoms `a` and `a'` carry the same predicate bits, arguments, argument kinds and argument
bits. -/
def SameAtom (a a' : A) : Prop :=
  ∀ p, (PredBit a p ↔ PredBit a' p) ∧ (ArgAt a p ↔ ArgAt a' p) ∧ (ArgVar a p ↔ ArgVar a' p) ∧
    ∀ b, (ArgBit a p b ↔ ArgBit a' p b)

variable (A) in
/-- Well-formedness, in plain words (it is what `wfSentence` says, `realize_wfSentence`):
1. no element is both a positive and a negated atom;
2. `lt` relates positions only;
3–5. `lt` is a strict linear order on the positions;
6–9. `predBit`, `argAt` relate an atom to a position, `argVar` implies `argAt`, and
  `argBit(a, p, b)` implies `argAt(a, p)` with `b` a position;
10. the argument indices of each atom form an initial segment of the positions;
11. two distinct atoms of the same polarity differ (in a bit, an argument, or the kind of
  an argument);
12. there is a position;
13. the last position is the only one, or it is used: it carries a bit of a name or an
  argument of an atom. -/
def WellFormedStr : Prop :=
  (∀ x : A, ¬(IsPos x ∧ IsNeg x)) ∧
  (∀ p p' : A, Before p p' → IsPosition p ∧ IsPosition p') ∧
  (∀ p : A, ¬Before p p) ∧
  (∀ p p' p'' : A, Before p p' ∧ Before p' p'' → Before p p'') ∧
  (∀ p p' : A, IsPosition p ∧ IsPosition p' → Before p p' ∨ p = p' ∨ Before p' p) ∧
  (∀ a p : A, PredBit a p → (IsPos a ∨ IsNeg a) ∧ IsPosition p) ∧
  (∀ a p : A, ArgAt a p → (IsPos a ∨ IsNeg a) ∧ IsPosition p) ∧
  (∀ a p : A, ArgVar a p → ArgAt a p) ∧
  (∀ a p b : A, ArgBit a p b → ArgAt a p ∧ IsPosition b) ∧
  (∀ a p p' : A, ArgAt a p ∧ Before p' p → ArgAt a p') ∧
  (∀ a a' : A, ((IsPos a ∧ IsPos a') ∨ (IsNeg a ∧ IsNeg a')) ∧ SameAtom a a' → a = a') ∧
  (∃ p : A, IsPosition p) ∧
  (∀ t : A, IsPosition t ∧ (∀ p, IsPosition p → p = t ∨ Before p t) →
    (∀ p, IsPosition p → p = t) ∨ ∃ a, PredBit a t ∨ ArgAt a t ∨ ∃ p, ArgBit a p t)

end Predicates

/-- The formula “`x` is a position”. -/
def posnF {α : Type} (x : α) : Language.negQuery.Formula α :=
  fo%[x] ¬ nqIsPos(x) ∧ ¬ nqIsNeg(x)

/-- The formula “`x` is an atom”. -/
def atomF {α : Type} (x : α) : Language.negQuery.Formula α :=
  fo%[x] nqIsPos(x) ∨ nqIsNeg(x)

/-- The well-formedness sentence (see `WellFormedStr` for its reading). -/
noncomputable def wfSent : Language.negQuery.Sentence :=
  (fo% ∀ x, ¬ (nqIsPos(x) ∧ nqIsNeg(x))) ⊓
  ((fo% ∀ p p', nqLt(p, p') → posnF⟨p⟩ ∧ posnF⟨p'⟩) ⊓
  ((fo% ∀ p, ¬ nqLt(p, p)) ⊓
  ((fo% ∀ p p' p'', nqLt(p, p') ∧ nqLt(p', p'') → nqLt(p, p'')) ⊓
  ((fo% ∀ p p', posnF⟨p⟩ ∧ posnF⟨p'⟩ → nqLt(p, p') ∨ p ≐ p' ∨ nqLt(p', p)) ⊓
  ((fo% ∀ a p, nqPredBit(a, p) → atomF⟨a⟩ ∧ posnF⟨p⟩) ⊓
  ((fo% ∀ a p, nqArgAt(a, p) → atomF⟨a⟩ ∧ posnF⟨p⟩) ⊓
  ((fo% ∀ a p, nqArgVar(a, p) → nqArgAt(a, p)) ⊓
  ((fo% ∀ a p b, nqArgBit(a, p, b) → nqArgAt(a, p) ∧ posnF⟨b⟩) ⊓
  ((fo% ∀ a p p', nqArgAt(a, p) ∧ nqLt(p', p) → nqArgAt(a, p')) ⊓
  ((fo% ∀ a a', ((nqIsPos(a) ∧ nqIsPos(a')) ∨ (nqIsNeg(a) ∧ nqIsNeg(a'))) ∧
    (∀ p, (nqPredBit(a, p) ↔ nqPredBit(a', p)) ∧ (nqArgAt(a, p) ↔ nqArgAt(a', p)) ∧
      (nqArgVar(a, p) ↔ nqArgVar(a', p)) ∧ ∀ b, (nqArgBit(a, p, b) ↔ nqArgBit(a', p, b))) →
    a ≐ a') ⊓
  ((fo% ∃ p, posnF⟨p⟩) ⊓
  ((fo% ∀ t, posnF⟨t⟩ ∧ (∀ p, posnF⟨p⟩ → p ≐ t ∨ nqLt(p, t)) →
    ((∀ p, posnF⟨p⟩ → p ≐ t) ∨
      ∃ a, nqPredBit(a, t) ∨ nqArgAt(a, t) ∨ ∃ p, nqArgBit(a, p, t)))))))))))))))

/-- The well-formedness sentence for the bound `k` (the same for every `k`). -/
noncomputable def wfSentence (k : Param) : (L k).Sentence := wfSent

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed (k : Param) : DecisionProblem (L k) :=
  DecisionProblem.ofSentence (wfSentence k)

private theorem cons_two {A : Type} (a b c : A) (f : Fin 0 → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f : Fin 1 → A) : Fin 2 → A) : Fin 3 → A) 2 = c := rfl

private theorem realize_rel₃ {A : Type} [Language.negQuery.Structure A] {α : Type}
    {R : Language.negQuery.Relations 3} (t₀ t₁ t₂ : Language.negQuery.Term α) (v : α → A) :
    (R.formula ![t₀, t₁, t₂]).Realize v ↔
      RelMap R ![t₀.realize v, t₁.realize v, t₂.realize v] := by
  rw [Formula.realize_rel]
  exact iff_of_eq (congrArg (RelMap R) (by funext j; fin_cases j <;> rfl))

theorem realize_wfSentence {A : Type} [Language.negQuery.Structure A] :
    A ⊨ wfSent ↔ WellFormedStr A := by
  simp only [wfSent, posnF, atomF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_iff,
    Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, cons_two, WellFormedStr, IsPos, IsNeg, IsPosition, Before, PredBit, ArgAt,
    ArgVar, ArgBit, SameAtom]

/-! ## Encodings are well-formed -/

section WFEnc

private theorem testBit_top {n N : ℕ} (h : Nat.size n = N + 1) : n.testBit N = true := by
  have h1 : 2 ^ N ≤ n := Nat.lt_size.mp (by omega)
  have h2 : n < 2 ^ (N + 1) := h ▸ Nat.lt_size_self n
  have h3 : n / 2 ^ N = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at h2; omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, h3]
  rfl

private theorem foldr_max_mem {l : List ℕ} (h : 0 < l.foldr max 0) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldr_cons] at h ⊢
    rcases le_total y (l.foldr max 0) with hle | hle
    · rw [max_eq_right hle]
      exact List.mem_cons_of_mem _ (ih (by omega))
    · rw [max_eq_left hle]
      exact List.mem_cons_self

private theorem width_attained (i : Instance) (h : 1 < width i) :
    ∃ a, (a ∈ i.pos ∨ a ∈ i.neg) ∧ atomWidth a = width i := by
  unfold width at h ⊢
  rcases le_total (i.pos.sup atomWidth) (i.neg.sup atomWidth) with hle | hle
  · rw [max_eq_right hle] at h ⊢
    have hne : i.neg.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at h
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hne atomWidth
    exact ⟨a, Or.inr ha, by omega⟩
  · rw [max_eq_left hle] at h ⊢
    have hne : i.pos.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at h
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hne atomWidth
    exact ⟨a, Or.inl ha, by omega⟩

private theorem readAtom_congr {A : Type} [Fintype A] (r : RelTable A) {a a' : A}
    (hP : ∀ p, r nqPredBit ![a, p] = r nqPredBit ![a', p])
    (hA : ∀ p, r nqArgAt ![a, p] = r nqArgAt ![a', p])
    (hV : ∀ p, r nqArgVar ![a, p] = r nqArgVar ![a', p])
    (hB : ∀ p b, r nqArgBit ![a, p, b] = r nqArgBit ![a', p, b]) :
    readAtom r a = readAtom r a' := by
  have hT : readTerm r a = readTerm r a' := by
    funext j
    simp only [readTerm, hV, hB]
  simp only [readAtom, readArity, hP, hA, hT]

variable (k : Param) (i : Instance)

private theorem relMap_enc {n : ℕ} (R : Language.negQuery.Relations n) (x : Fin n → Univ i) :
    @RelMap _ _ ((encoding k).str i) _ R x ↔ encRel i R x = true := Iff.rfl

/-- The element standing for an atom of the query. -/
private def atomElem {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) : Univ i :=
  if h : a ∈ i.pos then .inl ⟨a, h⟩ else .inr (.inl ⟨a, ha.resolve_left h⟩)

private theorem atomOf_atomElem {a : Atom} (ha : a ∈ i.pos ∨ a ∈ i.neg) :
    atomOf (atomElem i ha) = some a := by
  unfold atomElem
  split <;> rfl

theorem wellFormedStr_enc : @WellFormedStr (Univ i) ((encoding k).str i) := by
  let _ : Language.negQuery.Structure (Univ i) := (encoding k).str i
  have hrel : ∀ {n} (R : Language.negQuery.Relations n) (x : Fin n → Univ i),
      RelMap R x ↔ encRel i R x = true := fun R x => relMap_enc k i R x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases x with a | a | j <;> simp [IsPos, IsNeg, hrel, encRel]
  · intro p p'
    rcases p with a | a | j <;> rcases p' with b | b | j' <;>
      simp [IsPosition, IsPos, IsNeg, Before, hrel, encRel, posOf]
  · intro p
    rcases p with a | a | j <;> simp [Before, hrel, encRel, posOf]
  · intro p p' p''
    rcases p with a | a | j <;> rcases p' with b | b | j' <;> rcases p'' with c | c | j'' <;>
      simp [Before, hrel, encRel, posOf]
    omega
  · intro p p'
    rcases p with a | a | j <;> rcases p' with b | b | j' <;>
      simp [IsPosition, IsPos, IsNeg, Before, hrel, encRel, posOf, Fin.ext_iff]
    omega
  · intro a p
    rcases a with a | a | j <;> rcases p with b | b | j' <;>
      simp [IsPosition, IsPos, IsNeg, PredBit, hrel, encRel, posOf, atomOf]
  · intro a p
    rcases a with a | a | j <;> rcases p with b | b | j' <;>
      simp [IsPosition, IsPos, IsNeg, ArgAt, hrel, encRel, posOf, atomOf]
  · intro a p h
    simp only [ArgVar, ArgAt, hrel, encRel, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
    generalize atomOf a = oa at h ⊢
    generalize posOf p = op at h ⊢
    rcases oa with _ | b <;> rcases op with _ | j <;> simp at h ⊢
    by_contra hj
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  · intro a p b h
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ | j <;> rcases p with c | c | j' <;>
      rcases b with d | d | j'' <;>
      simp [ArgBit, ArgAt, IsPosition, IsPos, IsNeg, hrel, encRel, atomOf, posOf] at h ⊢ <;>
      (by_contra hj; rw [List.getElem?_eq_none (by omega)] at h; simp at h)
  · intro a p p' ⟨h1, h2⟩
    simp only [ArgAt, Before, hrel, encRel, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h1 h2 ⊢
    generalize atomOf a = oa at h1 h2 ⊢
    generalize posOf p = op at h1 h2 ⊢
    generalize posOf p' = op' at h1 h2 ⊢
    rcases oa with _ | b <;> rcases op with _ | j <;> rcases op' with _ | j' <;> simp at h1 h2 ⊢
    omega
  · intro x x' ⟨hpol, hsame⟩
    have hb : ∀ {n} (R : Language.negQuery.Relations n) (y y' : Fin n → Univ i),
        (RelMap R y ↔ RelMap R y') → encRel i R y = encRel i R y' := by
      intro n R y y' h
      exact Bool.eq_iff_iff.mpr h
    have hread : readAtom (fun {n} => encRel i (n := n)) x =
        readAtom (fun {n} => encRel i (n := n)) x' :=
      readAtom_congr _ (fun p => hb _ _ _ (hsame p).1) (fun p => hb _ _ _ (hsame p).2.1)
        (fun p => hb _ _ _ (hsame p).2.2.1) (fun p b => hb _ _ _ ((hsame p).2.2.2 b))
    rcases hpol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases x with ⟨a, ha⟩ | a | j <;> simp [IsPos, hrel, encRel] at h1
      rcases x' with ⟨a', ha'⟩ | a' | j' <;> simp [IsPos, hrel, encRel] at h2
      rw [readAtom_enc i (x := .inl ⟨a, ha⟩) rfl, readAtom_enc i (x := .inl ⟨a', ha'⟩) rfl]
        at hread
      subst hread
      rfl
    · rcases x with a | ⟨a, ha⟩ | j <;> simp [IsNeg, hrel, encRel] at h1
      rcases x' with a' | ⟨a', ha'⟩ | j' <;> simp [IsNeg, hrel, encRel] at h2
      rw [readAtom_enc i (x := .inr (.inl ⟨a, ha⟩)) rfl,
        readAtom_enc i (x := .inr (.inl ⟨a', ha'⟩)) rfl] at hread
      subst hread
      rfl
  · refine ⟨posE i ⟨0, by unfold width; omega⟩, ?_⟩
    simp [IsPosition, IsPos, IsNeg, hrel, encRel, posE]
  · intro t ⟨ht, htop⟩
    have hN : 1 ≤ width i := by unfold width; omega
    rcases t with a | a | j
    · simp [IsPosition, IsPos, hrel, encRel] at ht
    · simp [IsPosition, IsNeg, hrel, encRel] at ht
    have hj : (j : ℕ) = width i - 1 := by
      have := htop (posE i ⟨width i - 1, by omega⟩)
        (by simp [IsPosition, IsPos, IsNeg, hrel, encRel, posE])
      simp [Before, hrel, encRel, posE, posOf, Fin.ext_iff] at this
      omega
    by_cases h1 : width i = 1
    · left
      intro p hp
      rcases p with b | b | j'
      · simp [IsPosition, IsPos, hrel, encRel] at hp
      · simp [IsPosition, IsNeg, hrel, encRel] at hp
      · simp only [Sum.inr.injEq, Fin.ext_iff]
        omega
    right
    obtain ⟨a, ha, haw⟩ := width_attained i (by omega)
    refine ⟨atomElem i ha, ?_⟩
    have hx := atomOf_atomElem i ha
    unfold atomWidth at haw
    by_cases hp : numSize a.pred = width i
    · left
      have hs : Nat.size a.pred = (width i - 1) + 1 := by unfold numSize at hp; omega
      simp only [PredBit, hrel, encRel, Matrix.cons_val_zero, Matrix.cons_val_one, hx, posOf, hj]
      exact testBit_top hs
    by_cases hl : a.args.length = width i
    · right; left
      simp only [ArgAt, hrel, encRel, Matrix.cons_val_zero, Matrix.cons_val_one, hx, posOf, hj,
        decide_eq_true_eq]
      omega
    right; right
    have hf : (a.args.map fun t => numSize (termName t)).foldr max 0 = width i := by omega
    have hmem := foldr_max_mem (l := a.args.map fun t => numSize (termName t)) (by omega)
    rw [hf] at hmem
    obtain ⟨t, ht, hts⟩ := List.mem_map.mp hmem
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
    have hmN : m < width i := lt_of_lt_of_le hm (length_le i ha)
    refine ⟨posE i ⟨m, hmN⟩, ?_⟩
    have hs : Nat.size (termName a.args[m]) = (width i - 1) + 1 := by unfold numSize at hts; omega
    simp only [ArgBit, hrel, encRel, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hx, posOf, posE, hj,
      List.getElem?_eq_getElem hm,
      Option.map_some, Option.getD_some]
    exact testBit_top hs

end WFEnc

/-! ## Faithfulness and decoding -/

/-- The query read off a structure does not depend on the `Fintype` instance, and any table
agreeing with the relations of the structure reads the same query. -/
private theorem readQuery_structTable {A : Type} [Language.negQuery.Structure A]
    (h h' : Fintype A) (r : RelTable A)
    (hr : ∀ {n} (R : Language.negQuery.Relations n) (x : Fin n → A),
      (RelMap R x ↔ r R x = true)) :
    @readQuery A h (structTable A) = @readQuery A h' r := by
  refine @readQuery_map A A (Equiv.refl A) h' h r (structTable A) ?_
  intro n R x
  unfold structTable
  apply Bool.eq_iff_iff.mpr
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (hr R x)

theorem faithful (k : Param) :
    (encoding k).Faithful (IsYes k) (wellFormed k ⊓ problem k) := by
  intro i
  let _ : Language.negQuery.Structure (Univ i) := (encoding k).str i
  have hW : wellFormed k ((encoding k).Univ i) :=
    realize_wfSentence.mpr (wellFormedStr_enc k i)
  have hread : ∀ h : Fintype (Univ i), @readQuery (Univ i) h (structTable (Univ i)) = i := by
    intro h
    exact (readQuery_structTable h _ (fun {n} => encRel i (n := n)) (fun R x => Iff.rfl)).trans
      (readQuery_enc i)
  rw [DecisionProblem.min_holds]
  change IsYes k i ↔ _ ∧ ∃ h : Fintype (Univ i), IsYes k (@readQuery (Univ i) h
    (structTable (Univ i)))
  constructor
  · intro hy
    exact ⟨hW, inferInstance, by rw [hread]; exact hy⟩
  · rintro ⟨-, h, hy⟩
    rwa [hread h] at hy

/-- The decoder: the query read off a presented structure. -/
def decode (S : FinPresentation Language.negQuery) : Option Instance :=
  some (readQuery (fun {n} R x => S.relBool (n := n) R x))

/-- The decoding of finite structures into queries: every presented structure decodes to the
query read off it. -/
def decoding (k : Param) : Decoding (L k) (wellFormed k) (IsYes k) (problem k) where
  dec := decode
  sound S i hi := by
    rw [Option.mem_def, decode, Option.some.injEq] at hi
    subst hi
    let _ : Language.negQuery.Structure (Fin S.card) := FinPresentation.str S
    have hread : ∀ h : Fintype (Fin S.card), @readQuery (Fin S.card) h
        (structTable (Fin S.card)) =
          @readQuery (Fin S.card) (Fin.fintype S.card) (fun {n} R x => S.relBool (n := n) R x) :=
      fun h => readQuery_structTable h _ _ (fun R x => Iff.rfl)
    change _ ↔ ∃ h : Fintype (Fin S.card), IsYes k (@readQuery (Fin S.card) h
      (structTable (Fin S.card)))
    constructor
    · intro hy
      exact ⟨inferInstance, by rw [hread]; exact hy⟩
    · rintro ⟨h, hy⟩
      rwa [hread h] at hy
  total _ _ _ := rfl

/-! ## Examples of the encoder and the decoder -/

/-- A query with two positive atoms (one of them with a constant of name `300`, the other
nullary) and one negated atom. -/
def exampleQuery : Query :=
  ⟨{⟨5, [.var 0, .const 300, .var 7]⟩, ⟨2, []⟩}, {⟨5, [.var 7, .var 7, .const 1]⟩}⟩

/-- A query whose only atom is both positive and negated. -/
def exampleContradiction : Query :=
  ⟨{⟨1, [.var 0]⟩}, {⟨1, [.var 0]⟩}⟩

/-- A presented structure on three elements: element `0` is a positive atom, elements `1` and
`2` are positions (`1` before `2`). The atom has predicate name `2` (bit `1`) and a single
argument, the constant of name `3` (bits `0` and `1`). -/
def examplePresentation : FinPresentation Language.negQuery where
  card := 3
  relBool := fun {n} R =>
    match n, R with
    | _, .isPos => fun x => x 0 == 0
    | _, .isNeg => fun _ => false
    | _, .lt => fun x => x 0 == 1 && x 1 == 2
    | _, .predBit => fun x => x 0 == 0 && x 1 == 2
    | _, .argAt => fun x => x 0 == 0 && x 1 == 1
    | _, .argVar => fun _ => false
    | _, .argBit => fun x => x 0 == 0 && x 1 == 1 && (x 2 == 1 || x 2 == 2)

#guard width exampleQuery = 9
#guard Fintype.card (Univ exampleQuery) = 12
#guard readQuery (fun {n} => encRel exampleQuery (n := n)) = exampleQuery
#guard readQuery (fun {n} => encRel exampleContradiction (n := n)) = exampleContradiction
#guard decode examplePresentation = some ⟨{⟨2, [.const 3]⟩}, ∅⟩

end Spec

/-- Theorem 30: for every bound `k`, deciding `CQ¹¬_HT` membership of queries with at most `k`
positive atoms unifiable with the negated atoms is in NP; and for some `k` it is NP-hard. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NP) ∧
  (∃ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
