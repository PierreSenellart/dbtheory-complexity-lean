import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class

/-!
# Corollary 7.2 as a counting problem on finite structures

The problem of `Problem.lean` (the encoding `encodeRat` of the Shapley value
`Shapley(f, A)[D]` of a fact `f` for a fixed aggregate query `A = α ∘ τ^i_id ∘ Q`) is
restated over finite relational structures of a fixed vocabulary, `Language.aggDb`.

## The vocabulary and the encoding

A structure is a forest of depth at most two.

* Each listed fact (an entry of `Dⁿ`, an entry of `Dˣ`, or the fact `f`) is a *root*
  element, marked by exactly one of `endo`, `exo`, `target`.
* The relation name of a fact is written in binary: its bits are children of the root,
  marked `relBit`.
* Each argument of a fact is a child of the root marked `cell`. A cell carries a rational
  number `± p / d`: the sign is the mark `neg`, the bits of `p` are children of the cell
  marked `numBit`, and the bits of `d` are children marked `denBit`.
* `one b` says that the bit `b` is `1`.
* `lt` orders the siblings of a same sort: it gives the significance of the bits of a
  number and the positions of the arguments of a fact.

The universe of the encoding of an instance has exactly `Problem.size` elements: one per
fact entry, one per bit of a relation name, one per argument, and one per bit of the
numerator and of the denominator of each argument.

## The counting problem

`Spec.problem` reads a database off any finite structure (`Spec.factOf`, `Spec.endoFacts`,
`Spec.exoFacts`) with sums and cardinalities of subsets of the universe only, so that the reading is invariant under
isomorphism; its count is `Problem.count` of the instance read, and `0` unless exactly one
element is marked `target`. The well-formedness sentence `Spec.wfSentence` describes the
shape above.
-/

namespace FirstOrder

namespace Language

/-- The relational language of encoded databases with a distinguished fact. -/
fo_language aggDb with adb where
  /-- `endo x`: `x` is a root standing for an entry of the list of endogenous facts. -/
  endo : 1
  /-- `exo x`: `x` is a root standing for an entry of the list of exogenous facts. -/
  exo : 1
  /-- `target x`: `x` is the root standing for the fact `f`. -/
  target : 1
  /-- `relBit x`: `x` is a bit of the relation name of its parent root. -/
  relBit : 1
  /-- `cell x`: `x` is an argument of its parent root. -/
  cell : 1
  /-- `numBit x`: `x` is a bit of the absolute value of the numerator of its parent cell. -/
  numBit : 1
  /-- `denBit x`: `x` is a bit of the denominator of its parent cell. -/
  denBit : 1
  /-- `one x`: the bit `x` is `1`. -/
  one : 1
  /-- `neg x`: the number carried by the cell `x` is negative. -/
  neg : 1
  /-- `child x y`: `y` is a child of `x`. -/
  child : 2
  /-- `lt x y`: `x` comes before its sibling `y` (less significant bit, or earlier
  argument). -/
  lt : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary, the same for every value of the fixed part. -/
abbrev L (_q : Problem.Param) : Language := Language.aggDb

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (Language.aggDb.IsRelational)

/-- The seven sorts of elements, in this order: `endo`, `exo`, `target`, `relBit`, `cell`,
`numBit`, `denBit`. -/
def sortSym : Fin 7 → Language.aggDb.Relations 1
  | 0 => adbEndo
  | 1 => adbExo
  | 2 => adbTarget
  | 3 => adbRelBit
  | 4 => adbCell
  | 5 => adbNumBit
  | 6 => adbDenBit

/-! ## Reading a database off a structure -/

/-- The relations of a structure of `Language.aggDb`, as Boolean functions. -/
structure View (A : Type) where
  /-- The mark `endo`. -/
  endo : A → Bool
  /-- The mark `exo`. -/
  exo : A → Bool
  /-- The mark `target`. -/
  target : A → Bool
  /-- The mark `relBit`. -/
  relBit : A → Bool
  /-- The mark `cell`. -/
  cell : A → Bool
  /-- The mark `numBit`. -/
  numBit : A → Bool
  /-- The mark `denBit`. -/
  denBit : A → Bool
  /-- The mark `one`. -/
  one : A → Bool
  /-- The mark `neg`. -/
  neg : A → Bool
  /-- The relation `child`. -/
  child : A → A → Bool
  /-- The relation `lt`. -/
  lt : A → A → Bool

/-- Pulling a view back along a map. -/
def View.comap {A B : Type} (g : A → B) (V : View B) : View A where
  endo := V.endo ∘ g
  exo := V.exo ∘ g
  target := V.target ∘ g
  relBit := V.relBit ∘ g
  cell := V.cell ∘ g
  numBit := V.numBit ∘ g
  denBit := V.denBit ∘ g
  one := V.one ∘ g
  neg := V.neg ∘ g
  child := fun a b => V.child (g a) (g b)
  lt := fun a b => V.lt (g a) (g b)

section Reading

variable {A : Type} [Fintype A] (V : View A)

/-- The rank of `c` among the elements satisfying `P`: the number of those before it. -/
def rank (P : A → Bool) (c : A) : ℕ :=
  (Finset.univ.filter fun c' => P c' && V.lt c' c).card

theorem rank_eq_sum (P : A → Bool) (c : A) :
    rank V P c = ∑ c', if P c' && V.lt c' c then 1 else 0 :=
  Finset.card_filter _ _

/-- The number written in binary by the elements satisfying `P`: the bit of rank `r`
has weight `2 ^ r`. -/
def binVal (P : A → Bool) : ℕ :=
  ∑ b, if P b && V.one b then 2 ^ rank V P b else 0

/-- The bits of the relation name of the root `x`. -/
def relBits (x : A) : A → Bool := fun b => V.child x b && V.relBit b

/-- The arguments of the root `x`. -/
def argCells (x : A) : A → Bool := fun a => V.child x a && V.cell a

/-- The bits of the numerator of the cell `a`. -/
def numBits (a : A) : A → Bool := fun b => V.child a b && V.numBit b

/-- The bits of the denominator of the cell `a`. -/
def denBits (a : A) : A → Bool := fun b => V.child a b && V.denBit b

/-- The rational number carried by the cell `a`: `± p / d`. -/
def cellVal (a : A) : ℚ :=
  (if V.neg a then -1 else 1) * (binVal V (numBits V a) : ℚ) / (binVal V (denBits V a) : ℚ)

/-- The number of arguments of the root `x`. -/
def arity (x : A) : ℕ :=
  (Finset.univ.filter fun a => argCells V x a).card

theorem arity_eq_sum (x : A) : arity V x = ∑ a, if argCells V x a then 1 else 0 :=
  Finset.card_filter _ _

/-- The `j`-th argument (0-based) of the root `x`: the value of the cell of rank `j`
(a sum, so that no element has to be chosen). -/
def argVal (x : A) (j : ℕ) : ℚ :=
  ∑ a, if argCells V x a && rank V (argCells V x) a == j then cellVal V a else 0

/-- The fact written below the root `x`. -/
def factOf (x : A) : Problem.Fact :=
  ⟨binVal V (relBits V x), (List.range (arity V x)).map (argVal V x)⟩

/-- The endogenous facts: the facts of the roots marked `endo`. -/
def endoFacts : Finset Problem.Fact :=
  (Finset.univ.filter fun x => V.endo x).image (factOf V)

/-- The exogenous facts: the facts of the roots marked `exo`. -/
def exoFacts : Finset Problem.Fact :=
  (Finset.univ.filter fun x => V.exo x).image (factOf V)

/-- The number of elements marked `target`. -/
def nTargets : ℕ :=
  ∑ x, if V.target x then 1 else 0

/-- The count attached to a structure: `Problem.count` of the instance read off it when
exactly one element is marked `target`, and `0` otherwise. -/
noncomputable def value (q : Problem.Param) : ℕ :=
  if nTargets V = 1 then
    ∑ x, if V.target x then
      Problem.count q ⟨(endoFacts V).toList, (exoFacts V).toList, factOf V x⟩ else 0
  else 0

end Reading

/-! ### Invariance of the reading -/

section Transport

variable {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (V : View B)

theorem rank_comap (P : B → Bool) (c : A) :
    rank (V.comap e) (P ∘ e) c = rank V P (e c) := by
  rw [rank_eq_sum, rank_eq_sum]
  exact Equiv.sum_comp e (fun c' => if P c' && V.lt c' (e c) then 1 else 0)

theorem binVal_comap (P : B → Bool) :
    binVal (V.comap e) (P ∘ e) = binVal V P := by
  unfold binVal
  simp only [rank_comap]
  exact Equiv.sum_comp e (fun b => if P b && V.one b then 2 ^ rank V P b else 0)

theorem factOf_comap (x : A) : factOf (V.comap e) x = factOf V (e x) := by
  have hrel : relBits (V.comap e) x = relBits V (e x) ∘ e := rfl
  have harg : argCells (V.comap e) x = argCells V (e x) ∘ e := rfl
  have hnum : ∀ a, numBits (V.comap e) a = numBits V (e a) ∘ e := fun _ => rfl
  have hden : ∀ a, denBits (V.comap e) a = denBits V (e a) ∘ e := fun _ => rfl
  have hcell : ∀ a, cellVal (V.comap e) a = cellVal V (e a) := by
    intro a
    simp only [cellVal, hnum, hden, binVal_comap]
    rfl
  have har : arity (V.comap e) x = arity V (e x) := by
    rw [arity_eq_sum, arity_eq_sum, harg]
    exact Equiv.sum_comp e (fun a => if argCells V (e x) a then 1 else 0)
  have hval : argVal (V.comap e) x = argVal V (e x) := by
    funext j
    unfold argVal
    simp only [harg, rank_comap, hcell]
    exact Equiv.sum_comp e
      (fun a => if argCells V (e x) a && rank V (argCells V (e x)) a == j
        then cellVal V a else 0)
  simp only [factOf, hrel, binVal_comap, har, hval]

theorem endoFacts_comap : endoFacts (V.comap e) = endoFacts V := by
  ext F
  simp only [endoFacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    factOf_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, by simpa [View.comap] using hy, by simp⟩

theorem exoFacts_comap : exoFacts (V.comap e) = exoFacts V := by
  ext F
  simp only [exoFacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    factOf_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, by simpa [View.comap] using hy, by simp⟩

theorem value_comap (q : Problem.Param) : value (V.comap e) q = value V q := by
  have ht : nTargets (V.comap e) = nTargets V :=
    Equiv.sum_comp e (fun x => if V.target x then 1 else 0)
  unfold value
  rw [ht, endoFacts_comap, exoFacts_comap]
  simp only [factOf_comap]
  congr 1
  exact Equiv.sum_comp e (fun x => if V.target x then
      Problem.count q ⟨(endoFacts V).toList, (exoFacts V).toList, factOf V x⟩ else 0)

end Transport

theorem value_congr_fintype {A : Type} (i₁ i₂ : Fintype A) (V : View A) (q : Problem.Param) :
    @value A i₁ V q = @value A i₂ V q := by
  cases Subsingleton.elim i₁ i₂
  rfl


/-! ### Reading enumerated elements -/

theorem sum_testBit (m w : ℕ) (hw : w < 2 ^ m) :
    ∑ k : Fin m, (if w.testBit k then 2 ^ (k : ℕ) else 0) = w := by
  induction m generalizing w with
  | zero => simp at hw; simp [hw]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h2 : w / 2 < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hw; exact hw
    have := ih (w / 2) h2
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ]
    have hs : ∑ k : Fin m, (if w.testBit (k + 1) then 2 ^ (k : ℕ) * 2 else 0) =
        2 * ∑ k : Fin m, (if (w / 2).testBit k then 2 ^ (k : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Nat.testBit_div_two]
      split_ifs <;> ring
    rw [hs, this, Nat.testBit_zero]
    have := Nat.mod_add_div w 2
    have : w % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : w % 2 = 1 <;> simp [h] <;> omega

theorem sum_fin_lt (m : ℕ) (k : Fin m) : ∑ x : Fin m, (if x < k then 1 else 0) = (k : ℕ) := by
  rw [Finset.sum_boole]
  simp only [Fin.lt_def, Fin.card_filter_val_lt]
  simp [k.isLt.le]

theorem rat_of_parts (v : ℚ) :
    (if v < 0 then -1 else 1) * ((v.num.natAbs : ℕ) : ℚ) / ((v.den : ℕ) : ℚ) = v := by
  rw [Nat.cast_natAbs]
  split_ifs with h
  · rw [abs_of_neg (Rat.num_neg.mpr h)]
    push_cast
    rw [neg_one_mul, neg_neg]; exact Rat.num_div_den v
  · rw [abs_of_nonneg (Rat.num_nonneg.mpr (not_lt.mp h))]
    rw [one_mul]; exact_mod_cast Rat.num_div_den v

section Enum

variable {A : Type} [Fintype A] (V : View A) {m : ℕ} (g : Fin m → A)
  (hg : Function.Injective g) (P : A → Bool) (hP : ∀ u, P u = true → ∃ k, g k = u)
  (hPg : ∀ k, P (g k) = true)

include hg hP in
theorem sum_enum {M : Type} [AddCommMonoid M] (f : A → M) (hf : ∀ u, P u = false → f u = 0) :
    ∑ u, f u = ∑ k, f (g k) := by
  refine (Fintype.sum_of_injective g hg (f ∘ g) f (fun u hu => hf u ?_) fun _ => rfl).symm
  cases h : P u
  · rfl
  · obtain ⟨k, rfl⟩ := hP u h
    exact absurd ⟨k, rfl⟩ hu

include hg hP hPg in
theorem rank_enum (hlt : ∀ a b, V.lt (g a) (g b) = decide (a < b)) (k : Fin m) :
    rank V P (g k) = k := by
  rw [rank_eq_sum]
  rw [sum_enum g hg P hP (fun c' => if P c' && V.lt c' (g k) then 1 else 0)
    (fun u hu => by simp [hu])]
  simp only [hPg, hlt, Bool.true_and, decide_eq_true_eq]
  exact sum_fin_lt m k

include hg hP hPg in
theorem binVal_enum (w : ℕ) (hw : w < 2 ^ m)
    (hlt : ∀ a b, V.lt (g a) (g b) = decide (a < b)) (hone : ∀ k, V.one (g k) = w.testBit k) :
    binVal V P = w := by
  unfold binVal
  rw [sum_enum g hg P hP (fun b => if P b && V.one b then 2 ^ rank V P b else 0)
    (fun u hu => by simp [hu])]
  simp only [hPg, hone, rank_enum V g hg P hP hPg hlt, Bool.true_and]
  exact sum_testBit m w hw

variable (x : A)

include hg hP hPg in
theorem arity_enum (hPx : argCells V x = P) : arity V x = m := by
  rw [arity_eq_sum]
  rw [hPx, sum_enum g hg P hP (fun a => if P a then 1 else 0) (fun u hu => by simp [hu])]
  simp [hPg]

include hg hP hPg in
theorem argVal_enum (hPx : argCells V x = P) (hlt : ∀ a b, V.lt (g a) (g b) = decide (a < b))
    (j : ℕ) (hj : j < m) : argVal V x j = cellVal V (g ⟨j, hj⟩) := by
  unfold argVal
  rw [hPx, sum_enum g hg P hP
    (fun a => if P a && rank V P a == j then cellVal V a else 0) (fun u hu => by simp [hu])]
  simp only [hPg, rank_enum V g hg P hP hPg hlt, Bool.true_and, beq_iff_eq]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro k _ hk
    exact ite_eq_right fun h => hk (Fin.ext h)
  · simp

end Enum

/-! ## The counting problem -/

open Classical in
/-- The view of a structure, its relations decided classically. -/
noncomputable def View.ofStr (A : Type) [Language.aggDb.Structure A] : View A where
  endo x := decide (RelMap adbEndo ![x])
  exo x := decide (RelMap adbExo ![x])
  target x := decide (RelMap adbTarget ![x])
  relBit x := decide (RelMap adbRelBit ![x])
  cell x := decide (RelMap adbCell ![x])
  numBit x := decide (RelMap adbNumBit ![x])
  denBit x := decide (RelMap adbDenBit ![x])
  one x := decide (RelMap adbOne ![x])
  neg x := decide (RelMap adbNeg ![x])
  child x y := decide (RelMap adbChild ![x, y])
  lt x y := decide (RelMap adbLt ![x, y])

theorem View.ofStr_comap {A B : Type} [Language.aggDb.Structure A]
    [Language.aggDb.Structure B] (e : A ≃[Language.aggDb] B) :
    (View.ofStr B).comap e = View.ofStr A := by
  have h1 : ∀ (R : Language.aggDb.Relations 1) (x : A),
      RelMap R ![e x] ↔ RelMap R ![x] := fun R x => by
    have : ![e x] = e ∘ ![x] := by funext i; fin_cases i; rfl
    rw [this]; exact e.map_rel R _
  have h2 : ∀ (R : Language.aggDb.Relations 2) (x y : A),
      RelMap R ![e x, e y] ↔ RelMap R ![x, y] := fun R x y => by
    have : ![e x, e y] = e ∘ ![x, y] := by funext i; fin_cases i <;> rfl
    rw [this]; exact e.map_rel R _
  simp only [View.comap, View.ofStr, Function.comp_def]
  congr <;> funext x <;> (try funext y) <;>
    exact decide_eq_decide.mpr (by first | exact h1 _ _ | exact h2 _ _ _)

open Classical in
/-- **The counting problem.** On a finite structure, the count of `Spec.value`: the
encoding `encodeRat` of the Shapley value of the fact of the `target` root, for the
database of the facts of the `endo` roots (endogenous) and of the `exo` roots
(exogenous), `0` when the instance read is not valid (`Problem.Instance.Valid`) or when
the number of `target` roots is not one. On an infinite structure, `0`. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count A _ := if h : Finite A then @value A (@Fintype.ofFinite A h) (View.ofStr A) q else 0
  iso_invariant := fun {A B} _ _ e => by
    by_cases hA : Finite A
    · have hB : Finite B := (Equiv.finite_iff e.toEquiv).mp hA
      rw [dite_eq_left hA, dite_eq_left hB]
      let := @Fintype.ofFinite A hA
      let := @Fintype.ofFinite B hB
      rw [← View.ofStr_comap e]
      exact value_comap e.toEquiv (View.ofStr B) q
    · have hB : ¬ Finite B := fun hB => hA ((Equiv.finite_iff e.toEquiv).mpr hB)
      rw [dite_eq_right hA, dite_eq_right hB]


/-- The view of Boolean-valued relations. -/
def View.ofRel {A : Type} (rel : ∀ {n}, Language.aggDb.Relations n → (Fin n → A) → Bool) :
    View A where
  endo x := rel adbEndo ![x]
  exo x := rel adbExo ![x]
  target x := rel adbTarget ![x]
  relBit x := rel adbRelBit ![x]
  cell x := rel adbCell ![x]
  numBit x := rel adbNumBit ![x]
  denBit x := rel adbDenBit ![x]
  one x := rel adbOne ![x]
  neg x := rel adbNeg ![x]
  child x y := rel adbChild ![x, y]
  lt x y := rel adbLt ![x, y]

theorem View.ofStr_eq_ofRel {A : Type} [Language.aggDb.Structure A]
    (rel : ∀ {n}, Language.aggDb.Relations n → (Fin n → A) → Bool)
    (h : ∀ {n} (R : Language.aggDb.Relations n) x, RelMap R x ↔ rel R x = true) :
    View.ofStr A = View.ofRel rel := by
  simp only [View.ofStr, View.ofRel]
  congr <;> funext x <;> (try funext y) <;> exact Bool.eq_iff_iff.mpr (by simp [h])

/-- `Problem.count` depends on the lists of an instance only through their sets of
elements. -/
theorem count_congr (q : Problem.Param) {I J : Problem.Instance}
    (h1 : I.endo.toFinset = J.endo.toFinset) (h2 : I.exo.toFinset = J.exo.toFinset)
    (h3 : I.fact = J.fact) : Problem.count q I = Problem.count q J := by
  have m1 : ∀ F, F ∈ I.endo ↔ F ∈ J.endo := fun F => by
    rw [← List.mem_toFinset, h1, List.mem_toFinset]
  have m2 : ∀ F, F ∈ I.exo ↔ F ∈ J.exo := fun F => by
    rw [← List.mem_toFinset, h2, List.mem_toFinset]
  have hv : I.Valid q ↔ J.Valid q := by
    simp only [Problem.Instance.Valid, List.mem_append, List.mem_singleton, m1, m2, h3]
  unfold Problem.count
  by_cases h : I.Valid q
  · rw [ite_eq_left h, ite_eq_left (hv.mp h), h1, h2, h3]
  · rw [ite_eq_right h, ite_eq_right (mt hv.mpr h)]

/-! ## The encoding -/

namespace Enc

/-- The listed facts of an instance, in order: the entries of `Dⁿ`, the entries of `Dˣ`,
and the fact `f`. -/
def facts (I : Problem.Instance) : List Problem.Fact := I.endo ++ I.exo ++ [I.fact]

/-- The elements standing for an argument `v = p / d` (lowest terms): the cell itself, the
`Nat.size |p|` bits of `|p|`, and the `Nat.size d` bits of `d`. -/
abbrev CellU (v : ℚ) : Type := Unit ⊕ Fin (Nat.size v.num.natAbs) ⊕ Fin (Nat.size v.den)

/-- The elements standing for a fact `R(a₁, …, a_k)`: the root, the `Nat.size R` bits of
`R`, and the elements of each argument. -/
abbrev FactU (F : Problem.Fact) : Type :=
  Unit ⊕ Fin (Nat.size F.rel) ⊕ (Σ j : Fin F.args.length, CellU F.args[j])

/-- The universe of the encoding of an instance: the elements of each listed fact. -/
abbrev Univ (I : Problem.Instance) : Type := Σ i : Fin (facts I).length, FactU (facts I)[i]

/-- The address of an element: its kind with its indices (fact `i`, argument `j`, bit
`k`). -/
inductive Addr where
  | root (i : ℕ)
  | rbit (i k : ℕ)
  | cell (i j : ℕ)
  | nbit (i j k : ℕ)
  | dbit (i j k : ℕ)
  deriving DecidableEq

variable {I : Problem.Instance}

/-- The address of an element of the universe. -/
def addr : Univ I → Addr
  | ⟨i, .inl _⟩ => .root i
  | ⟨i, .inr (.inl k)⟩ => .rbit i k
  | ⟨i, .inr (.inr ⟨j, .inl _⟩)⟩ => .cell i j
  | ⟨i, .inr (.inr ⟨j, .inr (.inl k)⟩)⟩ => .nbit i j k
  | ⟨i, .inr (.inr ⟨j, .inr (.inr k)⟩)⟩ => .dbit i j k

variable (I) in
/-- The sort of an address (see `Spec.sortSym`): a root is `endo`, `exo` or `target`
according to the list its fact comes from. -/
def Addr.sort : Addr → Fin 7
  | .root i => if i < I.endo.length then 0 else
      if i < I.endo.length + I.exo.length then 1 else 2
  | .rbit _ _ => 3
  | .cell _ _ => 4
  | .nbit _ _ _ => 5
  | .dbit _ _ _ => 6

/-- `child`: a bit of a relation name or a cell below its root, a bit of a numerator or of
a denominator below its cell. -/
def Addr.isChild : Addr → Addr → Bool
  | .root i, .rbit i' _ => i == i'
  | .root i, .cell i' _ => i == i'
  | .cell i j, .nbit i' j' _ => i == i' && j == j'
  | .cell i j, .dbit i' j' _ => i == i' && j == j'
  | _, _ => false

/-- `lt`: siblings of a same sort, by increasing index. -/
def Addr.isLt : Addr → Addr → Bool
  | .rbit i k, .rbit i' k' => i == i' && decide (k < k')
  | .cell i j, .cell i' j' => i == i' && decide (j < j')
  | .nbit i j k, .nbit i' j' k' => i == i' && j == j' && decide (k < k')
  | .dbit i j k, .dbit i' j' k' => i == i' && j == j' && decide (k < k')
  | _, _ => false

/-- `one`: the binary digits of the relation names, numerators and denominators. -/
def oneB : Univ I → Bool
  | ⟨i, .inr (.inl k)⟩ => (facts I)[i].rel.testBit k
  | ⟨i, .inr (.inr ⟨j, .inr (.inl k)⟩)⟩ => (facts I)[i].args[j].num.natAbs.testBit k
  | ⟨i, .inr (.inr ⟨j, .inr (.inr k)⟩)⟩ => (facts I)[i].args[j].den.testBit k
  | _ => false

/-- `neg`: the cells of the negative arguments. -/
def negB : Univ I → Bool
  | ⟨i, .inr (.inr ⟨j, .inl _⟩)⟩ => decide ((facts I)[i].args[j] < 0)
  | _ => false

variable (I) in
/-- The encoder: the relations of the encoded structure, as computations. -/
def relBool : ∀ {n}, Language.aggDb.Relations n → (Fin n → Univ I) → Bool
  | _, .endo, x => decide ((addr (x 0)).sort I = 0)
  | _, .exo, x => decide ((addr (x 0)).sort I = 1)
  | _, .target, x => decide ((addr (x 0)).sort I = 2)
  | _, .relBit, x => decide ((addr (x 0)).sort I = 3)
  | _, .cell, x => decide ((addr (x 0)).sort I = 4)
  | _, .numBit, x => decide ((addr (x 0)).sort I = 5)
  | _, .denBit, x => decide ((addr (x 0)).sort I = 6)
  | _, .one, x => oneB (x 0)
  | _, .neg, x => negB (x 0)
  | _, .child, x => (addr (x 0)).isChild (addr (x 1))
  | _, .lt, x => (addr (x 0)).isLt (addr (x 1))

theorem card_cellU (v : ℚ) : Fintype.card (CellU v) = Problem.ratSize v := by
  simp [CellU, Problem.ratSize, Fintype.card_sum]
  omega

theorem card_factU (F : Problem.Fact) : Fintype.card (FactU F) = Problem.factSize F := by
  have h : ∑ j : Fin F.args.length, Fintype.card (CellU F.args[j]) =
      (F.args.map Problem.ratSize).sum := by
    simp only [card_cellU]
    exact Fin.sum_univ_fun_getElem F.args Problem.ratSize
  unfold FactU
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, h]
  simp only [Fintype.card_unit, Fintype.card_fin, Problem.factSize]
  omega

variable (I) in
theorem card_univ : Nat.card (Univ I) = Problem.size I := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [card_factU]
  rw [show (∑ x : Fin (facts I).length, Problem.factSize (facts I)[x]) =
    ((facts I).map Problem.factSize).sum from Fin.sum_univ_fun_getElem _ _]
  simp [facts, Problem.size, List.map_append, List.sum_append]
  omega


/-! ### Reading back an encoded instance -/

variable (I) in
/-- The view of the encoded structure. -/
abbrev view : View (Univ I) := View.ofRel (relBool I)

/-- The root of the `i`-th listed fact. -/
def rootE (i : Fin (facts I).length) : Univ I := ⟨i, .inl ()⟩

/-- The bits of the relation name of the `i`-th listed fact. -/
def rbE (i : Fin (facts I).length) : Fin (Nat.size (facts I)[i].rel) → Univ I :=
  fun k => ⟨i, .inr (.inl k)⟩

/-- The cells of the `i`-th listed fact. -/
def cellE (i : Fin (facts I).length) : Fin (facts I)[i].args.length → Univ I :=
  fun j => ⟨i, .inr (.inr ⟨j, .inl ()⟩)⟩

/-- The bits of the numerator of the `j`-th argument of the `i`-th listed fact. -/
def nbE (i : Fin (facts I).length) (j : Fin (facts I)[i].args.length) :
    Fin (Nat.size (facts I)[i].args[j].num.natAbs) → Univ I :=
  fun k => ⟨i, .inr (.inr ⟨j, .inr (.inl k)⟩)⟩

/-- The bits of the denominator of the `j`-th argument of the `i`-th listed fact. -/
def dbE (i : Fin (facts I).length) (j : Fin (facts I)[i].args.length) :
    Fin (Nat.size (facts I)[i].args[j].den) → Univ I :=
  fun k => ⟨i, .inr (.inr ⟨j, .inr (.inr k)⟩)⟩

theorem cellVal_cellE (i : Fin (facts I).length) (j : Fin (facts I)[i].args.length) :
    cellVal (view I) (cellE i j) = (facts I)[i].args[j] := by
  have hnum : binVal (view I) (numBits (view I) (cellE i j)) =
      (facts I)[i].args[j].num.natAbs := by
    refine binVal_enum (view I) (nbE i j) ?_ _ ?_ ?_ _ (Nat.lt_size_self _) ?_ ?_
    · intro a b h
      simpa [nbE] using h
    · rintro ⟨i', (⟨⟩ | k | ⟨j', ⟨⟩ | k | k⟩)⟩ h <;>
        simp [numBits, View.ofRel, relBool, addr, cellE, Addr.isChild, Addr.sort] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := Fin.ext h1
      obtain rfl := Fin.ext h2
      exact ⟨k, rfl⟩
    · intro k
      simp [numBits, View.ofRel, relBool, addr, cellE, nbE, Addr.isChild, Addr.sort]
    · intro a b
      simp [View.ofRel, relBool, addr, nbE, Addr.isLt]
    · intro k
      simp [View.ofRel, relBool, nbE, oneB]
  have hden : binVal (view I) (denBits (view I) (cellE i j)) = (facts I)[i].args[j].den := by
    refine binVal_enum (view I) (dbE i j) ?_ _ ?_ ?_ _ (Nat.lt_size_self _) ?_ ?_
    · intro a b h
      simpa [dbE] using h
    · rintro ⟨i', (⟨⟩ | k | ⟨j', ⟨⟩ | k | k⟩)⟩ h <;>
        simp [denBits, View.ofRel, relBool, addr, cellE, Addr.isChild, Addr.sort] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := Fin.ext h1
      obtain rfl := Fin.ext h2
      exact ⟨k, rfl⟩
    · intro k
      simp [denBits, View.ofRel, relBool, addr, cellE, dbE, Addr.isChild, Addr.sort]
    · intro a b
      simp [View.ofRel, relBool, addr, dbE, Addr.isLt]
    · intro k
      simp [View.ofRel, relBool, dbE, oneB]
  have hneg : (view I).neg (cellE i j) = decide ((facts I)[i].args[j] < 0) := by
    simp [View.ofRel, relBool, cellE, negB]
  unfold cellVal
  rw [hnum, hden, hneg]
  have := rat_of_parts (facts I)[i].args[j]
  by_cases h : (facts I)[i].args[j] < 0 <;> simp_all

theorem factOf_rootE (i : Fin (facts I).length) :
    factOf (view I) (rootE i) = (facts I)[i] := by
  have hrel : binVal (view I) (relBits (view I) (rootE i)) = (facts I)[i].rel := by
    refine binVal_enum (view I) (rbE i) ?_ _ ?_ ?_ _ (Nat.lt_size_self _) ?_ ?_
    · intro a b h
      simpa [rbE] using h
    · rintro ⟨i', (⟨⟩ | k | ⟨j', ⟨⟩ | k | k⟩)⟩ h <;>
        simp [relBits, View.ofRel, relBool, addr, rootE, Addr.isChild, Addr.sort] at h
      obtain rfl := Fin.ext h
      exact ⟨k, rfl⟩
    · intro k
      simp [relBits, View.ofRel, relBool, addr, rootE, rbE, Addr.isChild, Addr.sort]
    · intro a b
      simp [View.ofRel, relBool, addr, rbE, Addr.isLt]
    · intro k
      simp [View.ofRel, relBool, rbE, oneB]
  have hinj : Function.Injective (cellE i) := by
    intro a b h
    simp only [cellE, Sigma.mk.injEq, heq_eq_eq, Sum.inr.injEq, true_and] at h
    exact h.1
  have hP : ∀ u, argCells (view I) (rootE i) u = true → ∃ j, cellE i j = u := by
    rintro ⟨i', (⟨⟩ | k | ⟨j', ⟨⟩ | k | k⟩)⟩ h <;>
      simp [argCells, View.ofRel, relBool, addr, rootE, Addr.isChild, Addr.sort] at h
    obtain rfl := Fin.ext h
    exact ⟨j', rfl⟩
  have hPg : ∀ j, argCells (view I) (rootE i) (cellE i j) = true := by
    intro j
    simp [argCells, View.ofRel, relBool, addr, rootE, cellE, Addr.isChild, Addr.sort]
  have hlt : ∀ a b, (view I).lt (cellE i a) (cellE i b) = decide (a < b) := by
    intro a b
    simp [View.ofRel, relBool, addr, cellE, Addr.isLt]
  have har : arity (view I) (rootE i) = (facts I)[i].args.length :=
    arity_enum (view I) (cellE i) hinj _ hP hPg (rootE i) rfl
  unfold factOf
  rw [hrel, har]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [argVal_enum (view I) (cellE i) hinj _ hP hPg (rootE i) rfl hlt n h2, cellVal_cellE]
    rfl

theorem facts_endo (i : Fin (facts I).length) (h : (i : ℕ) < I.endo.length) :
    (facts I)[i] = I.endo[(i : ℕ)] := by
  rw [Fin.getElem_fin]
  simp only [facts]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h]

theorem facts_exo (i : Fin (facts I).length) (h1 : I.endo.length ≤ i)
    (h2 : (i : ℕ) < I.endo.length + I.exo.length) :
    (facts I)[i] = I.exo[(i : ℕ) - I.endo.length]'(by omega) := by
  rw [Fin.getElem_fin]
  simp only [facts]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right h1]

theorem facts_last (i : Fin (facts I).length) (h : I.endo.length + I.exo.length ≤ i) :
    (facts I)[i] = I.fact := by
  have hi := i.isLt
  simp only [facts, List.length_append, List.length_singleton] at hi
  rw [Fin.getElem_fin]
  simp only [facts]
  rw [List.getElem_append_right (by simp; omega)]
  simp

theorem view_endo (u : Univ I) :
    (view I).endo u = true ↔
      ∃ i : Fin (facts I).length, (i : ℕ) < I.endo.length ∧ u = rootE i := by
  rcases u with ⟨i, (⟨⟩ | k | ⟨j, ⟨⟩ | k | k⟩)⟩ <;>
    simp [View.ofRel, relBool, addr, rootE, Addr.sort]
  split_ifs <;> simp_all

theorem view_exo (u : Univ I) :
    (view I).exo u = true ↔ ∃ i : Fin (facts I).length, I.endo.length ≤ (i : ℕ) ∧
      (i : ℕ) < I.endo.length + I.exo.length ∧ u = rootE i := by
  rcases u with ⟨i, (⟨⟩ | k | ⟨j, ⟨⟩ | k | k⟩)⟩ <;>
    simp [View.ofRel, relBool, addr, rootE, Addr.sort]
  split_ifs <;> simp_all

variable (I) in
/-- The root of the fact `f`. -/
def tgtE : Univ I := rootE ⟨I.endo.length + I.exo.length, by simp [facts]⟩

theorem addr_injective : Function.Injective (addr (I := I)) := by
  rintro ⟨i, (⟨⟩ | k | ⟨j, ⟨⟩ | k | k⟩)⟩ ⟨i', (⟨⟩ | k' | ⟨j', ⟨⟩ | k' | k'⟩)⟩ h <;>
    simp [addr] at h
  · obtain rfl := Fin.ext h; rfl
  · obtain ⟨h1, h2⟩ := h; obtain rfl := Fin.ext h1; obtain rfl := Fin.ext h2; rfl
  · obtain ⟨h1, h2⟩ := h; obtain rfl := Fin.ext h1; obtain rfl := Fin.ext h2; rfl
  · obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := Fin.ext h1; obtain rfl := Fin.ext h2; obtain rfl := Fin.ext h3; rfl
  · obtain ⟨h1, h2, h3⟩ := h
    obtain rfl := Fin.ext h1; obtain rfl := Fin.ext h2; obtain rfl := Fin.ext h3; rfl

theorem view_target (u : Univ I) : (view I).target u = true ↔ u = tgtE I := by
  rw [← addr_injective.eq_iff]
  rcases u with ⟨i, (⟨⟩ | k | ⟨j, ⟨⟩ | k | k⟩)⟩ <;>
    simp [View.ofRel, relBool, addr, rootE, tgtE, Addr.sort]
  have hi := i.isLt
  simp only [facts, List.length_append, List.length_singleton] at hi
  split_ifs <;> omega

theorem endoFacts_view : endoFacts (view I) = I.endo.toFinset := by
  ext F
  simp only [endoFacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (view_endo u).mp hu
    rw [factOf_rootE, facts_endo i hi]
    exact List.getElem_mem _
  · intro hF
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hF
    refine ⟨rootE ⟨n, by simp [facts]; omega⟩, (view_endo _).mpr ⟨_, hn, rfl⟩, ?_⟩
    rw [factOf_rootE, facts_endo _ hn]

theorem exoFacts_view : exoFacts (view I) = I.exo.toFinset := by
  ext F
  simp only [exoFacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, h1, h2, rfl⟩ := (view_exo u).mp hu
    rw [factOf_rootE, facts_exo i h1 h2]
    exact List.getElem_mem _
  · intro hF
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hF
    refine ⟨rootE ⟨I.endo.length + n, by simp [facts]; omega⟩,
      (view_exo _).mpr ⟨_, by simp, by simp; omega, rfl⟩, ?_⟩
    rw [factOf_rootE, facts_exo _ (by simp) (by simp; omega)]
    simp

theorem value_view (q : Problem.Param) : value (view I) q = Problem.count q I := by
  have ht : ∀ u, (view I).target u = decide (u = tgtE I) := fun u => by
    rw [Bool.eq_iff_iff, view_target]; simp
  unfold value nTargets
  simp only [ht, decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply count_congr
  · simp [endoFacts_view]
  · simp [exoFacts_view]
  · rw [tgtE, factOf_rootE, facts_last _ (by simp)]

end Enc

/-- **The encoding** of an instance: the universe `Spec.Enc.Univ` (one element per listed
fact, per bit of a relation name, per argument, and per bit of a numerator or of a
denominator), with the relations computed by `Spec.Enc.relBool`. Its universe has exactly
`Problem.size` elements. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Enc.Univ
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I := Enc.relBool I
  card_le := Encoding.linear_bound (c := 1) fun I => by rw [Enc.card_univ]; omega
  le_card := Encoding.linear_bound (c := 1) fun I => by rw [Enc.card_univ]; omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Well-formedness -/

/-- Every element has exactly one of the seven sorts. -/
noncomputable def wfSorts : Language.aggDb.Sentence :=
  fo% ∀ x, ⋁ i : Fin 7, ((sortSym i)(x) ∧ ⋀ j : Fin 7, (if j = i then ⊤ᶠ else ¬ (sortSym j)(x)))

/-- Exactly one element is marked `target`. -/
noncomputable def wfTarget : Language.aggDb.Sentence :=
  fo% ∃ x, adbTarget(x) ∧ ∀ y, adbTarget(y) → y ≐ x

/-- The children of a root are bits of its relation name and cells; the children of a cell
are bits of its numerator and of its denominator; nothing else has children. -/
noncomputable def wfChild : Language.aggDb.Sentence :=
  fo% ∀ x y, adbChild(x, y) →
    ((adbEndo(x) ∨ adbExo(x) ∨ adbTarget(x)) ∧ (adbRelBit(y) ∨ adbCell(y))) ∨
      (adbCell(x) ∧ (adbNumBit(y) ∨ adbDenBit(y)))

/-- Every element that is not a root has exactly one parent. -/
noncomputable def wfParent : Language.aggDb.Sentence :=
  fo% ∀ y, ¬ (adbEndo(y) ∨ adbExo(y) ∨ adbTarget(y)) →
    ∃ x, adbChild(x, y) ∧ ∀ z, adbChild(z, y) → z ≐ x

/-- `lt` only relates siblings of a same sort. -/
noncomputable def wfLtSiblings : Language.aggDb.Sentence :=
  fo% ∀ x y, adbLt(x, y) →
    ∃ z, adbChild(z, x) ∧ adbChild(z, y) ∧ ⋁ i : Fin 7, ((sortSym i)(x) ∧ (sortSym i)(y))

/-- `lt` is a strict order. -/
noncomputable def wfLtOrder : Language.aggDb.Sentence :=
  fo% (∀ x, ¬ adbLt(x, x)) ∧ ∀ x y z, adbLt(x, y) ∧ adbLt(y, z) → adbLt(x, z)

/-- `lt` is total on the siblings of a same sort. -/
noncomputable def wfLtTotal : Language.aggDb.Sentence :=
  fo% ∀ x y z, adbChild(z, x) ∧ adbChild(z, y) ∧ (⋁ i : Fin 7, ((sortSym i)(x) ∧ (sortSym i)(y))) →
    x ≐ y ∨ adbLt(x, y) ∨ adbLt(y, x)

/-- Only bits are marked `one`, and only cells are marked `neg`. -/
noncomputable def wfMarks : Language.aggDb.Sentence :=
  fo% ∀ x, (adbOne(x) → adbRelBit(x) ∨ adbNumBit(x) ∨ adbDenBit(x)) ∧ (adbNeg(x) → adbCell(x))

/-- **Well-formedness**: the structure is a forest of roots (each marked by exactly one of
`endo`, `exo`, `target`, exactly one of them `target`), relation-name bits and cells below
roots, numerator and denominator bits below cells, with `lt` a strict order that is total
on each set of siblings of a same sort and relates nothing else, and the marks `one` and
`neg` on bits and cells only. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfSorts ⊓ wfTarget ⊓ wfChild ⊓ wfParent ⊓ wfLtSiblings ⊓ wfLtOrder ⊓ wfLtTotal ⊓ wfMarks

/-- The structures satisfying `Spec.wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ### Encoded instances are well formed -/

theorem realize_ite {α : Type} {A : Type} [Language.aggDb.Structure A] {p : Prop} [Decidable p]
    (φ ψ : Language.aggDb.Formula α) (v : α → A) :
    (if p then φ else ψ).Realize v ↔ if p then φ.Realize v else ψ.Realize v := by
  split <;> rfl

@[simp]
theorem cons3_two {A : Type} (a b c : A) (f : Fin 0 → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → A) 2 = c := rfl

namespace Enc

variable {I : Problem.Instance}

theorem relBool_sortSym (s : Fin 7) (u : Univ I) :
    relBool I (sortSym s) ![u] = decide ((addr u).sort I = s) := by
  fin_cases s <;> rfl

/-- The parent of an address (a root is its own parent). -/
def Addr.parent : Addr → Addr
  | .root i => .root i
  | .rbit i _ => .root i
  | .cell i _ => .root i
  | .nbit i j _ => .cell i j
  | .dbit i j _ => .cell i j

theorem Addr.sort_root (i : ℕ) : (Addr.root i).sort I = 0 ∨ (Addr.root i).sort I = 1 ∨
    (Addr.root i).sort I = 2 := by
  simp only [Addr.sort]
  split_ifs <;> simp

theorem Addr.child_sort (p c : Addr) (h : p.isChild c = true) :
    ((p.sort I = 0 ∨ p.sort I = 1 ∨ p.sort I = 2) ∧ (c.sort I = 3 ∨ c.sort I = 4)) ∨
      (p.sort I = 4 ∧ (c.sort I = 5 ∨ c.sort I = 6)) := by
  cases p <;> cases c <;> simp [Addr.isChild] at h
  · exact Or.inl ⟨Addr.sort_root _, by simp [Addr.sort]⟩
  · exact Or.inl ⟨Addr.sort_root _, by simp [Addr.sort]⟩
  · exact Or.inr (by simp [Addr.sort])
  · exact Or.inr (by simp [Addr.sort])

theorem Addr.child_parent (p c : Addr) (h : p.isChild c = true) : p = c.parent := by
  cases p <;> cases c <;> simp_all [Addr.isChild, Addr.parent]

theorem Addr.lt_siblings (a b : Addr) (h : a.isLt b = true) :
    a.parent.isChild a = true ∧ a.parent.isChild b = true ∧ a.sort I = b.sort I := by
  cases a <;> cases b <;> simp_all [Addr.isLt, Addr.parent, Addr.isChild, Addr.sort]

theorem Addr.lt_irrefl (a : Addr) : a.isLt a = false := by
  cases a <;> simp [Addr.isLt]

theorem Addr.lt_trans (a b c : Addr) (h1 : a.isLt b = true) (h2 : b.isLt c = true) :
    a.isLt c = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [Addr.isLt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.false_eq_true] at h1 h2 ⊢ <;> omega

theorem Addr.lt_total (p a b : Addr) (ha : p.isChild a = true) (hb : p.isChild b = true)
    (hs : a.sort I = b.sort I) : a = b ∨ a.isLt b = true ∨ b.isLt a = true := by
  cases p <;> cases a <;> cases b <;> simp_all [Addr.isChild, Addr.isLt, Addr.sort] <;> omega

theorem Addr.not_root_of_sort (a : Addr) (h : a.sort I ≠ 0 ∧ a.sort I ≠ 1 ∧ a.sort I ≠ 2) :
    ∀ i, a ≠ .root i := by
  rintro i rfl
  have := Addr.sort_root (I := I) i
  omega

theorem Addr.not_root_of_lt (a b : Addr) (h : a.isLt b = true) : ∀ i, a ≠ .root i := by
  rintro i rfl
  simp [Addr.isLt] at h

theorem Addr.parent_child (a : Addr) (h : ∀ i, a ≠ .root i) : a.parent.isChild a = true := by
  cases a <;> simp_all [Addr.parent, Addr.isChild]

/-- Every element that is not a root has a parent in the universe. -/
theorem exists_parent (u : Univ I) (h : ∀ i, addr u ≠ .root i) :
    ∃ z : Univ I, addr z = (addr u).parent := by
  rcases u with ⟨i, (⟨⟩ | k | ⟨j, ⟨⟩ | k | k⟩)⟩
  · exact absurd rfl (h i)
  · exact ⟨⟨i, .inl ()⟩, rfl⟩
  · exact ⟨⟨i, .inl ()⟩, rfl⟩
  · exact ⟨⟨i, .inr (.inr ⟨j, .inl ()⟩)⟩, rfl⟩
  · exact ⟨⟨i, .inr (.inr ⟨j, .inl ()⟩)⟩, rfl⟩

end Enc

section EncWF

variable (q : Problem.Param) (I : Problem.Instance)

theorem relMap_enc {n} (R : Language.aggDb.Relations n) (x : Fin n → (encoding q).Univ I) :
    RelMap R x ↔ Enc.relBool I R x = true := Iff.rfl

theorem relBool_sortSym_enc (s : Fin 7) (u : (encoding q).Univ I) :
    Enc.relBool I (sortSym s) (![u] : Fin 1 → (encoding q).Univ I) =
      decide ((Enc.addr u).sort I = s) :=
  Enc.relBool_sortSym s u

theorem enc_wfSorts : (encoding q).Univ I ⊨ wfSorts := by
  simp only [wfSorts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iSup,
    Formula.realize_iInf, Formula.realize_inf, Formula.realize_not, realize_ite,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr, relMap_enc, relBool_sortSym_enc,
    decide_eq_true_eq]
  intro x
  refine ⟨(Enc.addr (x 0)).sort I, rfl, fun j => ?_⟩
  split_ifs with h
  · simp [Formula.Realize]
  · exact fun h' => h h'.symm

theorem rel_child (a b : (encoding q).Univ I) :
    RelMap adbChild ![a, b] ↔ (Enc.addr a).isChild (Enc.addr b) = true := Iff.rfl

theorem rel_lt (a b : (encoding q).Univ I) :
    RelMap adbLt ![a, b] ↔ (Enc.addr a).isLt (Enc.addr b) = true := Iff.rfl

theorem rel_one (a : (encoding q).Univ I) : RelMap adbOne ![a] ↔ Enc.oneB a = true := Iff.rfl

theorem rel_neg (a : (encoding q).Univ I) : RelMap adbNeg ![a] ↔ Enc.negB a = true := Iff.rfl

theorem rel_endo (a : (encoding q).Univ I) : RelMap adbEndo ![a] ↔ (Enc.addr a).sort I = 0 :=
  decide_eq_true_iff

theorem rel_exo (a : (encoding q).Univ I) : RelMap adbExo ![a] ↔ (Enc.addr a).sort I = 1 :=
  decide_eq_true_iff

theorem rel_target (a : (encoding q).Univ I) :
    RelMap adbTarget ![a] ↔ (Enc.addr a).sort I = 2 :=
  decide_eq_true_iff

theorem rel_relBit (a : (encoding q).Univ I) :
    RelMap adbRelBit ![a] ↔ (Enc.addr a).sort I = 3 :=
  decide_eq_true_iff

theorem rel_cell (a : (encoding q).Univ I) : RelMap adbCell ![a] ↔ (Enc.addr a).sort I = 4 :=
  decide_eq_true_iff

theorem rel_numBit (a : (encoding q).Univ I) :
    RelMap adbNumBit ![a] ↔ (Enc.addr a).sort I = 5 :=
  decide_eq_true_iff

theorem rel_denBit (a : (encoding q).Univ I) :
    RelMap adbDenBit ![a] ↔ (Enc.addr a).sort I = 6 :=
  decide_eq_true_iff

theorem rel_sortSym (s : Fin 7) (a : (encoding q).Univ I) :
    RelMap (sortSym s) ![a] ↔ (Enc.addr a).sort I = s := by
  rw [relMap_enc, relBool_sortSym_enc, decide_eq_true_iff]

theorem enc_wfTarget : (encoding q).Univ I ⊨ wfTarget := by
  simp only [wfTarget, Sentence.Realize, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.exists_fin_succ_pi, Fin.forall_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, rel_target]
  have key : ∀ u : (encoding q).Univ I, (Enc.addr u).sort I = 2 ↔ u = Enc.tgtE I := fun u =>
    decide_eq_true_iff.symm.trans (Enc.view_target u)
  exact ⟨Enc.tgtE I, (key _).mpr rfl, fun y hy => (key y).mp hy⟩

theorem enc_wfChild : (encoding q).Univ I ⊨ wfChild := by
  simp only [wfChild, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, rel_child, rel_endo, rel_exo, rel_target, rel_relBit, rel_cell,
    rel_numBit, rel_denBit]
  exact fun a b h => Enc.Addr.child_sort _ _ h

theorem enc_wfParent : (encoding q).Univ I ⊨ wfParent := by
  simp only [wfParent, Sentence.Realize, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.exists_fin_succ_pi, Fin.forall_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, rel_child, rel_endo,
    rel_exo, rel_target]
  intro a ha
  have hr := Enc.Addr.not_root_of_sort (I := I) _
    ⟨fun h => ha (Or.inl h), fun h => ha (Or.inr (Or.inl h)), fun h => ha (Or.inr (Or.inr h))⟩
  obtain ⟨z, hz⟩ := Enc.exists_parent a hr
  refine ⟨z, ?_, fun z' hz' => Enc.addr_injective ?_⟩
  · rw [hz]; exact Enc.Addr.parent_child _ hr
  · rw [hz]; exact Enc.Addr.child_parent _ _ hz'

theorem enc_wfLtSiblings : (encoding q).Univ I ⊨ wfLtSiblings := by
  simp only [wfLtSiblings, Sentence.Realize, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_inf, Formula.realize_iSup, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.exists_fin_succ_pi,
    Fin.forall_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, rel_child, rel_lt, rel_sortSym]
  intro a b h
  obtain ⟨h1, h2, h3⟩ := Enc.Addr.lt_siblings (I := I) _ _ h
  obtain ⟨z, hz⟩ := Enc.exists_parent a (Enc.Addr.not_root_of_lt _ _ h)
  exact ⟨z, by rw [hz]; exact h1, by rw [hz]; exact h2, _, rfl, h3.symm⟩

theorem enc_wfLtOrder : (encoding q).Univ I ⊨ wfLtOrder := by
  simp only [wfLtOrder, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    cons3_two, rel_lt]
  refine ⟨fun a => by simp [Enc.Addr.lt_irrefl], fun a b c h => Enc.Addr.lt_trans _ _ _ h.1 h.2⟩

theorem enc_wfLtTotal : (encoding q).Univ I ⊨ wfLtTotal := by
  simp only [wfLtTotal, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_iSup, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two,
    rel_child, rel_lt, rel_sortSym]
  rintro a b c ⟨ha, hb, s, hsa, hsb⟩
  rcases Enc.Addr.lt_total (I := I) _ _ _ ha hb (hsa.trans hsb.symm) with h | h | h
  · exact Or.inl (Enc.addr_injective h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem enc_wfMarks : (encoding q).Univ I ⊨ wfMarks := by
  simp only [wfMarks, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, rel_one,
    rel_neg, rel_relBit, rel_numBit, rel_denBit, rel_cell]
  rintro ⟨i, (⟨⟩ | k | ⟨j, ⟨⟩ | k | k⟩)⟩ <;> simp [Enc.oneB, Enc.negB, Enc.addr, Enc.Addr.sort]

/-- Every encoded instance is well formed. -/
theorem enc_wf : (encoding q).Univ I ⊨ wfSentence q := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨enc_wfSorts q I, enc_wfTarget q I⟩, enc_wfChild q I⟩, enc_wfParent q I⟩,
    enc_wfLtSiblings q I⟩, enc_wfLtOrder q I⟩, enc_wfLtTotal q I⟩, enc_wfMarks q I⟩

end EncWF

/-! ## Faithfulness -/

theorem problem_eq_value (q : Problem.Param) (A : Type) [Language.aggDb.Structure A]
    [Fintype A] (rel : ∀ {n}, Language.aggDb.Relations n → (Fin n → A) → Bool)
    (h : ∀ {n} (R : Language.aggDb.Relations n) x, RelMap R x ↔ rel R x = true) :
    problem q A = value (View.ofRel rel) q := by
  classical
  change (if h : Finite A then @value A (@Fintype.ofFinite A h) (View.ofStr A) q else 0) = _
  rw [dite_eq_left (Finite.of_fintype A), value_congr_fintype _ inferInstance,
    View.ofStr_eq_ofRel rel h]

/-- **Faithfulness**: on the encoding of every instance, the restricted problem returns
`Problem.count`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) :=
  fun I => by
    rw [CountingProblem.restrict_of_realize _ _ _ (enc_wf q I),
      problem_eq_value q ((encoding q).Univ I) (Enc.relBool I) (fun _ _ => Iff.rfl)]
    exact (Enc.value_view q).symm

/-! ## Decoding -/

/-- **The decoder**: the instance read off a presented structure. The lists `Dⁿ` and `Dˣ`
are the facts of the roots marked `endo` and `exo`, in the order of the presentation; the
fact `f` is the fact of the unique root marked `target`. When the number of roots marked
`target` is not one, the decoder returns an instance whose fact `f` is not in `Dⁿ = []`,
whose count is `0`. -/
def decodeInst (S : FinPresentation Language.aggDb) : Problem.Instance :=
  match (List.finRange S.card).filter (fun x => (View.ofRel S.relBool).target x) with
  | [x] =>
    ⟨((List.finRange S.card).filter (fun y => (View.ofRel S.relBool).endo y)).map
        (factOf (View.ofRel S.relBool)),
      ((List.finRange S.card).filter (fun y => (View.ofRel S.relBool).exo y)).map
        (factOf (View.ofRel S.relBool)),
      factOf (View.ofRel S.relBool) x⟩
  | _ => ⟨[], [], ⟨0, []⟩⟩

theorem toFinset_filter_finRange (n : ℕ) (p : Fin n → Bool) :
    ((List.finRange n).filter p).toFinset = Finset.univ.filter fun x => p x = true := by
  ext x
  simp

theorem sum_boole_eq_length (n : ℕ) (p : Fin n → Bool) :
    (∑ x, if p x then 1 else 0) = ((List.finRange n).filter p).length := by
  rw [Finset.sum_boole, Nat.cast_id, ← toFinset_filter_finRange,
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

theorem decodeInst_count (q : Problem.Param) (S : FinPresentation Language.aggDb) :
    Problem.count q (decodeInst S) = value (View.ofRel S.relBool) q := by
  set V := View.ofRel S.relBool with hV
  unfold decodeInst
  rw [← hV]
  split
  · next x hx =>
    have hn : nTargets V = 1 := by
      unfold nTargets
      simp only [sum_boole_eq_length, hx, List.length_singleton]
    have ht : ∀ u, V.target u = true ↔ u = x := fun u => by
      have : u ∈ (List.finRange S.card).filter (fun x => V.target x) ↔ u ∈ [x] := by rw [hx]
      simpa using this
    unfold value
    rw [ite_eq_left hn]
    have hsum : (∑ u, if V.target u then
        Problem.count q ⟨(endoFacts V).toList, (exoFacts V).toList, factOf V u⟩ else 0) =
        Problem.count q ⟨(endoFacts V).toList, (exoFacts V).toList, factOf V x⟩ := by
      rw [Finset.sum_eq_single x]
      · simp [(ht x).mpr rfl]
      · intro u _ hu
        have : V.target u = false := by
          cases h : V.target u
          · rfl
          · exact absurd ((ht u).mp h) hu
        simp [this]
      · simp
    rw [hsum]
    apply count_congr
    · ext F; simp [endoFacts]
    · ext F; simp [exoFacts]
    · rfl
  · next l hl =>
    have hn : nTargets V ≠ 1 := by
      unfold nTargets
      rw [sum_boole_eq_length]
      intro h1
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
      exact hl x hx
    unfold value
    rw [ite_eq_right hn]
    simp [Problem.count, Problem.Instance.Valid]

/-- **The decoding** of presented structures into instances: `Spec.decodeInst`, defined on
every presented structure, with the count of the structure. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec S := some (decodeInst S)
  sound S I hI := by
    obtain rfl := Option.mem_some_iff.mp hI
    rw [decodeInst_count, problem_eq_value q (Fin S.card) S.relBool (fun _ _ => Iff.rfl)]
  total _ _ _ := rfl

end Spec

/-- **Corollary 7.2**, for every aggregate query of the fixed part: computing the
Shapley value, on well-formed structures, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
