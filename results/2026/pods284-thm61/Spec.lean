import Problem
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Syntax

/-!
# The Shapley value of `Dup ∘ τ ∘ Q` as a counting problem on finite structures

For a value `q : Problem.Param` of the fixed part (a schema `S`, a CQ `Q`, a value function
`τ`), an instance `(Dⁿ, Dˣ, f)` is encoded as a finite structure whose universe has four
sorts:

* one *constant element* for each constant of the active domain of `Dⁿ ∪ Dˣ`;
* one *position element* for each bit position `0, …, w - 1`, where `w` is the largest
  binary length of the absolute value of a constant;
* one *fact element* for each fact of `Dⁿ ∪ Dˣ`;
* on an input that is not well formed in the sense of `Problem.Valid`, `Problem.size I`
  padding elements, which carry no relation.

The relations are: the four sort predicates (`const`, `pos`, `endo`, `exo`; a fact element
is marked `endo` or `exo` according to the set it belongs to), `target` marking the fact
element of `f`, `neg` marking the negative constants, one unary predicate `name i` for each
relation name `i` of the schema, the strict order `less` of the positions, `bit c p` when
the bit at position `p` of `|c|` is `1`, and one binary relation `arg j` for each argument
position `j` below the largest arity of the schema, relating a fact element to the constant
element at its position `j`.

The counting problem reads an instance back from any finite structure (`decode`) and returns
`Problem.count` of it. The well-formedness sentence `wfSentence` says that the structure has
the shape of an encoded well-formed instance.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ## The vocabulary -/

/-- The largest arity of a relation of the schema (`0` for an empty schema). -/
def maxArity (q : Param) : ℕ := q.schema.foldr max 0

/-- The relation symbols of the vocabulary of the fixed part `q`. -/
inductive Rel (q : Param) : ℕ → Type
  /-- `const(x)`: `x` is a constant element. -/
  | const : Rel q 1
  /-- `pos(x)`: `x` is a bit position. -/
  | pos : Rel q 1
  /-- `endo(x)`: `x` is a fact element of an endogenous fact. -/
  | endo : Rel q 1
  /-- `exo(x)`: `x` is a fact element of an exogenous fact. -/
  | exo : Rel q 1
  /-- `target(x)`: `x` is the fact element of the fact `f`. -/
  | target : Rel q 1
  /-- `neg(x)`: `x` is a negative constant. -/
  | neg : Rel q 1
  /-- `name i (x)`: the fact element `x` is a fact of the relation `i` of the schema. -/
  | name (i : Fin q.schema.length) : Rel q 1
  /-- `less(p, p')`: the position `p` is below the position `p'`. -/
  | less : Rel q 2
  /-- `bit(c, p)`: the bit at position `p` of the absolute value of `c` is `1`. -/
  | bit : Rel q 2
  /-- `arg j (x, c)`: the constant at position `j` of the fact element `x` is `c`. -/
  | arg (j : Fin (maxArity q)) : Rel q 2

/-- The relational vocabulary of the fixed part `q`. -/
def L (q : Param) : Language := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `const`. -/
abbrev sConst (q : Param) : (L q).Relations 1 := Rel.const
/-- The symbol `pos`. -/
abbrev sPos (q : Param) : (L q).Relations 1 := Rel.pos
/-- The symbol `endo`. -/
abbrev sEndo (q : Param) : (L q).Relations 1 := Rel.endo
/-- The symbol `exo`. -/
abbrev sExo (q : Param) : (L q).Relations 1 := Rel.exo
/-- The symbol `target`. -/
abbrev sTarget (q : Param) : (L q).Relations 1 := Rel.target
/-- The symbol `neg`. -/
abbrev sNeg (q : Param) : (L q).Relations 1 := Rel.neg
/-- The symbol `name i`. -/
abbrev sName (q : Param) (i : Fin q.schema.length) : (L q).Relations 1 := Rel.name i
/-- The symbol `less`. -/
abbrev sLess (q : Param) : (L q).Relations 2 := Rel.less
/-- The symbol `bit`. -/
abbrev sBit (q : Param) : (L q).Relations 2 := Rel.bit
/-- The symbol `arg j`. -/
abbrev sArg (q : Param) (j : Fin (maxArity q)) : (L q).Relations 2 := Rel.arg j

/-! ## The encoder -/

/-- The facts of the instance: `Dⁿ ∪ Dˣ`. -/
def facts (I : Instance) : Finset Fact := I.endo ∪ I.exo

/-- The constants of the instance: the active domain of `Dⁿ ∪ Dˣ`. -/
def consts (I : Instance) : Finset ℤ := adom (facts I)

/-- The number of bit positions: the largest binary length of the absolute value of a
constant. -/
def width (I : Instance) : ℕ := (consts I).sup fun z => z.natAbs.size

/-- The number of padding elements: `0` on a well-formed input, `Problem.size I` otherwise. -/
def pad (q : Param) (I : Instance) : ℕ := if Valid q I then 0 else size I

/-- The universe of the encoding: constants, bit positions, facts, padding. -/
abbrev Univ (q : Param) (I : Instance) : Type :=
  {z // z ∈ consts I} ⊕ Fin (width I) ⊕ {g // g ∈ facts I} ⊕ Fin (pad q I)

variable {q : Param} {I : Instance}

/-- The constant of a constant element. -/
def constOf : Univ q I → Option ℤ
  | .inl z => some z.1
  | _ => none

/-- The position of a position element. -/
def posOf : Univ q I → Option ℕ
  | .inr (.inl p) => some p.1
  | _ => none

/-- The fact of a fact element. -/
def factOf : Univ q I → Option Fact
  | .inr (.inr (.inl g)) => some g.1
  | _ => none

/-- The order of two positions. -/
def lessB : Option ℕ → Option ℕ → Bool
  | some a, some b => decide (a < b)
  | _, _ => false

/-- The bit of a constant at a position. -/
def bitB : Option ℤ → Option ℕ → Bool
  | some z, some p => z.natAbs.testBit p
  | _, _ => false

/-- Whether the constant at the argument position `j` of a fact is a given constant. -/
def argB (j : ℕ) : Option Fact → Option ℤ → Bool
  | some g, some z => decide (g.args[j]? = some z)
  | _, _ => false

variable (q I) in
/-- The relations of the encoding, as computations. -/
def relB : ∀ n, Rel q n → (Fin n → Univ q I) → Bool
  | _, .const, x => (constOf (x 0)).isSome
  | _, .pos, x => (posOf (x 0)).isSome
  | _, .endo, x => (factOf (x 0)).any fun g => decide (g ∈ I.endo)
  | _, .exo, x => (factOf (x 0)).any fun g => decide (g ∈ I.exo)
  | _, .target, x => (factOf (x 0)).any fun g => decide (g = I.fact)
  | _, .neg, x => (constOf (x 0)).any fun z => decide (z < 0)
  | _, .name i, x => (factOf (x 0)).any fun g => decide (g.rel = i.1)
  | _, .less, x => lessB (posOf (x 0)) (posOf (x 1))
  | _, .bit, x => bitB (constOf (x 0)) (posOf (x 1))
  | _, .arg j, x => argB j.1 (factOf (x 0)) (constOf (x 1))

/-! ## The decoder

An instance is read from any finite universe with a Boolean relation table `r`. -/

section Decode

variable {A : Type} [Fintype A] (r : ∀ n, Rel q n → (Fin n → A) → Bool)

/-- The rank of a position: the number of positions below it. -/
def rankD (p : A) : ℕ := ∑ p', if r 2 .less ![p', p] then 1 else 0

/-- The value of a constant element: its sign, times the sum of `2 ^ rank p` over the
positions `p` of its bits. -/
def valD (c : A) : ℤ :=
  (if r 1 .neg ![c] then -1 else 1) * ((∑ p, if r 2 .bit ![c, p] then 2 ^ rankD r p else 0 : ℕ) : ℤ)

/-- The value at the argument position `j` of a fact element: the sum of the values of the
constants related to it by `arg j`. -/
def argD (j : ℕ) (g : A) : ℤ :=
  if h : j < maxArity q then ∑ c, if r 2 (.arg ⟨j, h⟩) ![g, c] then valD r c else 0 else 0

/-- The relation name of a fact element: the sum of the names `i` it is marked with. -/
def relD (g : A) : ℕ := ∑ i : Fin q.schema.length, if r 1 (.name i) ![g] then (i : ℕ) else 0

/-- The fact of a fact element: its relation name, and as many arguments as the arity of that
name in the schema. -/
def factD (g : A) : Fact :=
  ⟨relD r g, List.ofFn fun j : Fin (q.schema.getD (relD r g) 0) => argD r j g⟩

/-- The fact `f`: read as `factD` is, the sums ranging over the elements marked `target`. -/
def targetD : Fact :=
  ⟨∑ g, if r 1 .target ![g] then relD r g else 0,
    List.ofFn fun j : Fin (q.schema.getD (∑ g, if r 1 .target ![g] then relD r g else 0) 0) =>
      ∑ g, if r 1 .target ![g] then argD r j g else 0⟩

/-- The instance read from a relation table. -/
def decode : Instance where
  endo := (Finset.univ.filter fun g => r 1 .endo ![g] = true).image (factD r)
  exo := (Finset.univ.filter fun g => r 1 .exo ![g] = true).image (factD r)
  fact := targetD r

/-- The decoded instance is invariant under a bijection that preserves the relation tables. -/
theorem decode_equiv {B : Type} [Fintype B] (r' : ∀ n, Rel q n → (Fin n → B) → Bool)
    (e : A ≃ B) (h : ∀ n (R : Rel q n) (x : Fin n → A), r' n R (e ∘ x) = r n R x) :
    decode r = decode r' := by
  have h1 : ∀ (R : Rel q 1) (a : A), r' 1 R ![e a] = r 1 R ![a] := fun R a => by
    have hv : (![e a] : Fin 1 → B) = e ∘ ![a] := by
      funext k; fin_cases k; rfl
    rw [hv, h]
  have h2 : ∀ (R : Rel q 2) (a b : A), r' 2 R ![e a, e b] = r 2 R ![a, b] := fun R a b => by
    have hv : (![e a, e b] : Fin 2 → B) = e ∘ ![a, b] := by
      funext k; fin_cases k <;> rfl
    rw [hv, h]
  have hrank : ∀ p, rankD r' (e p) = rankD r p := fun p => by
    unfold rankD
    exact (Fintype.sum_equiv e _ _ fun x => by rw [h2]).symm
  have hval : ∀ c, valD r' (e c) = valD r c := fun c => by
    unfold valD
    rw [h1]
    congr 2
    exact (Fintype.sum_equiv e _ _ fun x => by rw [h2, hrank]).symm
  have harg : ∀ j g, argD r' j (e g) = argD r j g := fun j g => by
    unfold argD
    split_ifs with hj
    · exact (Fintype.sum_equiv e _ _ fun x => by rw [h2, hval]).symm
    · rfl
  have hrel : ∀ g, relD r' (e g) = relD r g := fun g => by
    unfold relD
    simp only [h1]
  have hfact : ∀ g, factD r' (e g) = factD r g := fun g => by
    simp only [factD, hrel, harg, Fin.val_cast]
  have himg : ∀ R : Rel q 1,
      (Finset.univ.filter fun g => r' 1 R ![g] = true).image (factD r') =
        (Finset.univ.filter fun g => r 1 R ![g] = true).image (factD r) := fun R => by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a, by rwa [h1] at hb, (hfact a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e a, by rwa [h1], hfact a⟩
  have hsum : ∀ (f : A → ℕ) (f' : B → ℕ), (∀ a, f' (e a) = f a) →
      (∑ g, if r' 1 .target ![g] then f' g else 0) = ∑ g, if r 1 .target ![g] then f g else 0 :=
    fun f f' hf => (Fintype.sum_equiv e _ _ fun x => by rw [h1, hf]).symm
  have hsumZ : ∀ (f : A → ℤ) (f' : B → ℤ), (∀ a, f' (e a) = f a) →
      (∑ g, if r' 1 .target ![g] then f' g else 0) = ∑ g, if r 1 .target ![g] then f g else 0 :=
    fun f f' hf => (Fintype.sum_equiv e _ _ fun x => by rw [h1, hf]).symm
  have htgt : targetD r' = targetD r := by
    unfold targetD
    rw [hsum _ _ hrel]
    congr 1
    congr 1
    funext j
    exact hsumZ _ _ (harg j)
  unfold decode
  rw [himg, himg, htgt]

end Decode

/-! ## The counting problem -/

open Classical in
/-- The relation table of a structure. -/
noncomputable def tableOf (A : Type) [(L q).Structure A] : ∀ n, Rel q n → (Fin n → A) → Bool :=
  fun _ R x => decide (RelMap (L := L q) R x)

open Classical in
/-- **The counting problem**: on a finite structure, `Problem.count` of the instance read
from it; `0` on an infinite structure. -/
noncomputable def problem (q : Param) : CountingProblem (L q) where
  Count A _ :=
    if h : Finite A then
      letI := Fintype.ofFinite A
      Problem.count q (decode (tableOf (q := q) A))
    else 0
  iso_invariant := fun {A B} _ _ e => by
    by_cases hA : Finite A
    · have hB : Finite B := Finite.of_equiv A e.toEquiv
      simp only [hA, hB, dite_true]
      let := Fintype.ofFinite A
      let := Fintype.ofFinite B
      congr 1
      refine decode_equiv _ _ e.toEquiv fun n R x => ?_
      simp only [tableOf]
      exact decide_eq_decide.2 (e.map_rel R x)
    · have hB : ¬ Finite B := fun hB => hA (Finite.of_equiv B e.toEquiv.symm)
      simp only [hA, hB, dite_false]

/-- On a finite structure, the problem is the count of the instance read from it, whatever
the `Fintype` instance and the relation table used, as long as the table is that of the
structure. -/
theorem problem_eq (A : Type) [(L q).Structure A] [Fintype A]
    (r : ∀ n, Rel q n → (Fin n → A) → Bool)
    (hr : ∀ n (R : Rel q n) (x : Fin n → A), r n R x = true ↔ RelMap (L := L q) R x) :
    problem q A = Problem.count q (decode r) := by
  have hfin : Finite A := Finite.of_fintype A
  change (problem q).Count A = _
  simp only [problem, hfin, dite_true]
  congr 1
  refine @decode_equiv q A (Fintype.ofFinite A) (tableOf A) A _ r (Equiv.refl A) fun n R x => ?_
  have := hr n R x
  simp only [tableOf, Equiv.coe_refl, Function.id_comp]
  rw [Bool.eq_iff_iff]
  simpa only [decide_eq_true_iff] using this

/-! ## Size bounds -/

theorem mem_consts {z : ℤ} : z ∈ consts I ↔ ∃ g ∈ facts I, z ∈ g.args := by
  simp [consts, adom]

theorem mem_facts {g : Fact} : g ∈ facts I ↔ g ∈ I.endo ∨ g ∈ I.exo := by
  simp [facts]

theorem length_le_sum (l : List ℤ) : l.length ≤ (l.map intSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, intSize]; omega

theorem sum_facts_le (f : Fact → ℕ) :
    ∑ g ∈ facts I, f g ≤ ∑ g ∈ I.endo, f g + ∑ g ∈ I.exo, f g := by
  have := Finset.sum_union_inter (s₁ := I.endo) (s₂ := I.exo) (f := f)
  unfold facts
  omega

theorem factSize_le_size {g : Fact} (hg : g ∈ facts I) : factSize g ≤ size I := by
  unfold size
  rcases mem_facts.1 hg with h | h
  · have := Finset.single_le_sum (f := factSize) (fun _ _ => Nat.zero_le _) h
    omega
  · have := Finset.single_le_sum (f := factSize) (fun _ _ => Nat.zero_le _) h
    omega

theorem sum_facts_le_size : ∑ g ∈ facts I, factSize g ≤ size I := by
  have := sum_facts_le (I := I) factSize
  unfold size
  omega

theorem card_consts_le : (consts I).card ≤ size I := by
  refine le_trans ?_ sum_facts_le_size
  unfold consts adom
  refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun g _ => ?_)
  refine le_trans (List.toFinset_card_le _) (le_trans (length_le_sum g.args) ?_)
  unfold factSize
  omega

theorem width_le : width I ≤ size I := by
  unfold width
  refine Finset.sup_le fun z hz => ?_
  obtain ⟨g, hg, hz⟩ := mem_consts.1 hz
  have h1 : intSize z ≤ (g.args.map intSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hz)
  have h2 := factSize_le_size hg
  have h3 : intSize z = z.natAbs.size + 1 := rfl
  unfold factSize at h2
  omega

theorem card_facts_le : (facts I).card ≤ size I := by
  refine le_trans ?_ sum_facts_le_size
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun g _ => by unfold factSize; omega

theorem card_univ : Nat.card (Univ q I) = (consts I).card + width I + (facts I).card + pad q I := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- A fact over the schema has a relation name of the schema and at most `maxArity q`
arguments. -/
theorem overSchema_bounds {g : Fact} (h : g.OverSchema q.schema) :
    ∃ hr : g.rel < q.schema.length, q.schema[g.rel] = g.args.length ∧
      g.args.length ≤ maxArity q := by
  unfold Fact.OverSchema at h
  obtain ⟨hr, he⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨hr, he, he ▸ le_foldr_max (List.getElem_mem hr)⟩

theorem overSchema_of_valid (hI : Valid q I) {g : Fact} (hg : g ∈ facts I) :
    g.OverSchema q.schema := by
  rcases mem_facts.1 hg with h | h
  · exact hI.1 g h
  · exact hI.2.1 g h

theorem factSize_le_of_valid (hI : Valid q I) {g : Fact} (hg : g ∈ facts I) :
    factSize g ≤ (q.schema.length + 1 + maxArity q) * (width I + 1) := by
  obtain ⟨hr, -, hlen⟩ := overSchema_bounds (overSchema_of_valid hI hg)
  have h1 : Nat.size g.rel ≤ g.rel := Nat.size_le.2 Nat.lt_two_pow_self
  have h2 : (g.args.map intSize).sum ≤ g.args.length * (width I + 1) := by
    have := List.sum_le_length_nsmul (g.args.map intSize) (width I + 1) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      have : z.natAbs.size ≤ width I :=
        Finset.le_sup (f := fun z : ℤ => z.natAbs.size) (mem_consts.2 ⟨g, hg, hz⟩)
      unfold intSize
      omega)
    simpa using this
  have h3 : g.args.length * (width I + 1) ≤ maxArity q * (width I + 1) :=
    Nat.mul_le_mul_right _ hlen
  unfold factSize
  have : (q.schema.length + 1 + maxArity q) * (width I + 1) =
      q.schema.length * (width I + 1) + (width I + 1) + maxArity q * (width I + 1) := by ring
  rw [this]
  have : g.rel + 1 ≤ q.schema.length * (width I + 1) + (width I + 1) := by
    have : q.schema.length ≤ q.schema.length * (width I + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

theorem size_le_of_valid (hI : Valid q I) :
    size I ≤ 2 * (q.schema.length + 1 + maxArity q) * (Nat.card (Univ q I) + 1) ^ 2 := by
  set K := q.schema.length + 1 + maxArity q
  set c := Nat.card (Univ q I)
  have hc := card_univ (q := q) (I := I)
  have hB : ∀ g ∈ facts I, factSize g ≤ K * (c + 1) := fun g hg =>
    le_trans (factSize_le_of_valid hI hg) (Nat.mul_le_mul_left _ (by omega))
  have hen : ∑ g ∈ I.endo, factSize g ≤ I.endo.card * (K * (c + 1)) := by
    have := Finset.sum_le_card_nsmul I.endo factSize (K * (c + 1))
      (fun g hg => hB g (mem_facts.2 (Or.inl hg)))
    simpa using this
  have hex : ∑ g ∈ I.exo, factSize g ≤ I.exo.card * (K * (c + 1)) := by
    have := Finset.sum_le_card_nsmul I.exo factSize (K * (c + 1))
      (fun g hg => hB g (mem_facts.2 (Or.inr hg)))
    simpa using this
  have hf : factSize I.fact ≤ K * (c + 1) := hB _ (mem_facts.2 (Or.inl hI.2.2.2))
  have he : I.endo.card ≤ c := by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := I.endo) (s₂ := I.exo))
    unfold facts at hc
    omega
  have hx : I.exo.card ≤ c := by
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := I.endo) (s₂ := I.exo))
    unfold facts at hc
    omega
  have e1 := Nat.mul_le_mul_right (K * (c + 1)) he
  have e2 := Nat.mul_le_mul_right (K * (c + 1)) hx
  unfold size
  calc _ ≤ c * (K * (c + 1)) + c * (K * (c + 1)) + K * (c + 1) := by omega
    _ ≤ 2 * K * (c + 1) ^ 2 := by nlinarith

/-- **The encoding** of an instance (see the module docstring). -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {n} R x => relB q I n R x
  card_le := Encoding.linear_bound (c := 4) fun I => by
    rw [card_univ]
    have := card_consts_le (I := I)
    have := width_le (I := I)
    have := card_facts_le (I := I)
    have : pad q I ≤ size I := by unfold pad; split_ifs <;> omega
    omega
  le_card := ⟨2 * (q.schema.length + 1 + maxArity q), 2, fun I => by
    by_cases hI : Valid q I
    · exact size_le_of_valid hI
    · have : size I ≤ Nat.card (Univ q I) := by
        rw [card_univ]; unfold pad; simp only [hI, ↓reduceIte]; omega
      have : Nat.card (Univ q I) ≤ (Nat.card (Univ q I) + 1) ^ 2 := by nlinarith
      have : 1 ≤ 2 * (q.schema.length + 1 + maxArity q) := by omega
      nlinarith⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ## Decoding an encoded instance -/

theorem sum_testBit (w n : ℕ) (h : n < 2 ^ w) :
    ∑ p : Fin w, (if n.testBit p then 2 ^ (p : ℕ) else 0) = n := by
  induction w generalizing n with
  | zero => simp at h; simp [h]
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, Nat.testBit_succ, pow_succ]
    have h2 : n / 2 < 2 ^ w := by rw [pow_succ] at h; omega
    have e := ih (n / 2) h2
    have : ∑ x : Fin w, (if (n / 2).testBit x then 2 ^ (x : ℕ) * 2 else 0) =
        2 * ∑ x : Fin w, (if (n / 2).testBit x then 2 ^ (x : ℕ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [this, e, Nat.testBit_zero]
    have := Nat.mod_two_eq_zero_or_one n
    rcases this with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem sum_univ {M : Type} [AddCommMonoid M] (f : Univ q I → M) :
    ∑ u, f u = ∑ z, f (.inl z) + (∑ p, f (.inr (.inl p)) +
      (∑ g, f (.inr (.inr (.inl g))) + ∑ k, f (.inr (.inr (.inr k))))) := by
  simp only [Fintype.sum_sum_type]

/-- The position element `p`. -/
abbrev posE (p : Fin (width I)) : Univ q I := .inr (.inl p)
/-- The fact element of `g`. -/
abbrev factE (g : {g // g ∈ facts I}) : Univ q I := .inr (.inr (.inl g))

theorem rankD_pos (p : Fin (width I)) : rankD (relB q I) (posE p) = p := by
  unfold rankD
  rw [sum_univ]
  simp only [relB, Matrix.cons_val_zero, Matrix.cons_val_one,
    posOf, lessB, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
    decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < (p : ℕ) then 1 else 0), Finset.sum_boole]
  have : (Finset.range (width I)).filter (· < (p : ℕ)) = Finset.range p := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [this]

theorem natAbs_lt_width {z : ℤ} (hz : z ∈ consts I) : z.natAbs < 2 ^ width I :=
  Nat.size_le.1 (Finset.le_sup (f := fun z : ℤ => z.natAbs.size) hz)

theorem valD_const (z : {z // z ∈ consts I}) : valD (relB q I) (.inl z) = z.1 := by
  unfold valD
  rw [sum_univ]
  simp only [relB, Matrix.cons_val_zero, Matrix.cons_val_one,
    constOf, posOf, bitB, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add,
    add_zero, Option.any_some, decide_eq_true_eq]
  simp only [rankD_pos]
  rw [sum_testBit _ _ (natAbs_lt_width z.2)]
  rcases lt_or_ge z.1 0 with h | h
  · simp only [h, ↓reduceIte, neg_mul, one_mul, Int.natCast_natAbs]
    rw [abs_of_neg h, neg_neg]
  · simp only [not_lt.2 h, ↓reduceIte, one_mul, Int.natCast_natAbs]
    exact abs_of_nonneg h

theorem argD_fact (hI : Valid q I) (g : {g // g ∈ facts I}) (j : ℕ) (hj : j < g.1.args.length) :
    argD (relB q I) j (factE g) = g.1.args[j] := by
  obtain ⟨-, -, hlen⟩ := overSchema_bounds (overSchema_of_valid hI g.2)
  have hjm : j < maxArity q := lt_of_lt_of_le hj hlen
  unfold argD
  simp only [hjm, ↓reduceDIte]
  rw [sum_univ]
  simp only [relB, Matrix.cons_val_zero, Matrix.cons_val_one,
    constOf, factOf, argB, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
    add_zero, decide_eq_true_eq, valD_const, List.getElem?_eq_getElem hj, Option.some.injEq]
  have hmem : g.1.args[j] ∈ consts I := mem_consts.2 ⟨g.1, g.2, List.getElem_mem hj⟩
  rw [Finset.sum_eq_single ⟨g.1.args[j], hmem⟩]
  · simp
  · intro b _ hb
    exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h.symm) hb
  · simp

theorem relD_fact (hI : Valid q I) (g : {g // g ∈ facts I}) :
    relD (relB q I) (factE g) = g.1.rel := by
  obtain ⟨hr, -, -⟩ := overSchema_bounds (overSchema_of_valid hI g.2)
  unfold relD
  simp only [relB, Matrix.cons_val_zero, factOf, Option.any_some, decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if g.1.rel = i then i else 0), Finset.sum_ite_eq]
  simp [hr]

theorem factD_fact (hI : Valid q I) (g : {g // g ∈ facts I}) :
    factD (relB q I) (factE g) = g.1 := by
  obtain ⟨hr, he, -⟩ := overSchema_bounds (overSchema_of_valid hI g.2)
  have hrel := relD_fact hI g
  have hgetD : q.schema.getD (relD (relB q I) (factE g)) 0 = g.1.args.length := by
    rw [hrel, List.getD_eq_getElem _ _ hr, he]
  obtain ⟨⟨rel, args⟩, hg⟩ := g
  unfold factD
  simp only [Fact.mk.injEq] at hrel ⊢
  refine ⟨hrel, ?_⟩
  apply List.ext_getElem
  · simp only [List.length_ofFn, hgetD]
  · intro n h1 h2
    simp only [List.getElem_ofFn]
    exact argD_fact hI ⟨⟨rel, args⟩, hg⟩ n h2

theorem image_fact (hI : Valid q I) (R : Rel q 1) (s : Finset Fact) (hs : s ⊆ facts I)
    (hR : ∀ u : Univ q I, relB q I 1 R ![u] = (factOf u).any fun g => decide (g ∈ s)) :
    (Finset.univ.filter fun u => relB q I 1 R ![u] = true).image (factD (relB q I)) = s := by
  ext h
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hR]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases u with z | p | g | k <;> simp [factOf] at hu
    rw [factD_fact hI]
    exact hu
  · intro hh
    exact ⟨factE ⟨h, hs hh⟩, by simp [factOf, hh], factD_fact hI _⟩

theorem sum_target (hI : Valid q I) {M : Type} [AddCommMonoid M] (F : Univ q I → M) :
    ∑ u, (if relB q I 1 .target ![u] = true then F u else 0) =
      F (factE ⟨I.fact, mem_facts.2 (Or.inl hI.2.2.2)⟩) := by
  rw [sum_univ]
  simp only [relB, Matrix.cons_val_zero, factOf, Option.any_none, Option.any_some,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
    decide_eq_true_eq]
  rw [Finset.sum_eq_single ⟨I.fact, mem_facts.2 (Or.inl hI.2.2.2)⟩]
  · simp
  · intro b _ hb
    exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hb
  · simp

theorem targetD_eq (hI : Valid q I) : targetD (relB q I) = I.fact := by
  have h1 := sum_target hI (relD (relB q I))
  refine Eq.trans ?_ (factD_fact hI ⟨I.fact, mem_facts.2 (Or.inl hI.2.2.2)⟩)
  unfold targetD factD
  rw [h1]
  congr 2
  funext j
  exact sum_target hI (argD (relB q I) j)

/-- **Decoding an encoded well-formed instance gives it back.** -/
theorem decode_relB (hI : Valid q I) : decode (relB q I) = I := by
  have hen := image_fact hI .endo I.endo Finset.subset_union_left (fun _ => rfl)
  have hex := image_fact hI .exo I.exo Finset.subset_union_right (fun _ => rfl)
  unfold decode
  rw [hen, hex, targetD_eq hI]

/-! ## The well-formedness sentence -/

section WF

variable (q)

/-- Every element has exactly one of the four sorts: constant, position, endogenous fact,
exogenous fact. -/
noncomputable def wfSorts : (L q).Sentence :=
  fo% ∀ x, ((sConst q)(x) ∨ (sPos q)(x) ∨ (sEndo q)(x) ∨ (sExo q)(x)) ∧
    ((sConst q)(x) → ¬ (sPos q)(x) ∧ ¬ (sEndo q)(x) ∧ ¬ (sExo q)(x)) ∧
    ((sPos q)(x) → ¬ (sEndo q)(x) ∧ ¬ (sExo q)(x)) ∧
    ((sEndo q)(x) → ¬ (sExo q)(x))

/-- `less` is a strict linear order of the positions. -/
noncomputable def wfOrder : (L q).Sentence :=
  fo% ∀ x y z, ((sLess q)(x, y) → (sPos q)(x) ∧ (sPos q)(y)) ∧ ¬ (sLess q)(x, x) ∧
    ((sLess q)(x, y) ∧ (sLess q)(y, z) → (sLess q)(x, z)) ∧
    ((sPos q)(x) ∧ (sPos q)(y) → x ≐ y ∨ (sLess q)(x, y) ∨ (sLess q)(y, x))

/-- `bit` relates constants to positions; a negative constant has a bit `1`. -/
noncomputable def wfBits : (L q).Sentence :=
  fo% ∀ x y, ((sBit q)(x, y) → (sConst q)(x) ∧ (sPos q)(y)) ∧
    ((sNeg q)(x) → (sConst q)(x) ∧ ∃ z, (sBit q)(x, z))

/-- Two constants with the same sign and the same bits are equal. -/
noncomputable def wfValues : (L q).Sentence :=
  fo% ∀ x y, (sConst q)(x) ∧ (sConst q)(y) ∧ ((sNeg q)(x) ↔ (sNeg q)(y)) ∧
    (∀ z, (sBit q)(x, z) ↔ (sBit q)(y, z)) → x ≐ y

/-- Every position is at most the position of some bit `1`. -/
noncomputable def wfWidth : (L q).Sentence :=
  fo% ∀ y, (sPos q)(y) → ∃ x z, (sBit q)(x, z) ∧ ¬ (sLess q)(z, y)

/-- The fact elements are exactly the elements with a relation name, and they have exactly
one. -/
noncomputable def wfNames : (L q).Sentence :=
  fo% ∀ x, (((sEndo q)(x) ∨ (sExo q)(x)) ↔ ⋁ i : Fin q.schema.length, (sName q i)(x)) ∧
    ⋀ p : {p : Fin q.schema.length × Fin q.schema.length // p.1 ≠ p.2},
      ¬ ((sName q p.1.1)(x) ∧ (sName q p.1.2)(x))

/-- `arg j` relates a fact element whose relation has an arity above `j` to a constant. -/
noncomputable def wfArgDom : (L q).Sentence :=
  fo% ∀ x y, ⋀ j : Fin (maxArity q), ((sArg q j)(x, y) → (sConst q)(y) ∧
    ⋁ i : {i : Fin q.schema.length // (j : ℕ) < q.schema[i]}, (sName q i.1)(x))

/-- A fact element of the relation `i` has exactly one constant at each argument position
below the arity of `i`. -/
noncomputable def wfArgFun : (L q).Sentence :=
  fo% ∀ x, ⋀ p : {p : Fin q.schema.length × Fin (maxArity q) // (p.2 : ℕ) < q.schema[p.1]},
    ((sName q p.1.1)(x) → ∃ y, (sArg q p.1.2)(x, y) ∧ ∀ z, (sArg q p.1.2)(x, z) → z ≐ y)

/-- Two fact elements with the same relation name and the same arguments are equal. -/
noncomputable def wfFacts : (L q).Sentence :=
  fo% ∀ x y, ((sEndo q)(x) ∨ (sExo q)(x)) ∧ ((sEndo q)(y) ∨ (sExo q)(y)) ∧
    (⋀ i : Fin q.schema.length, ((sName q i)(x) ↔ (sName q i)(y))) ∧
    (⋀ j : Fin (maxArity q), ∀ z, ((sArg q j)(x, z) ↔ (sArg q j)(y, z))) → x ≐ y

/-- Every constant is an argument of some fact element. -/
noncomputable def wfConsts : (L q).Sentence :=
  fo% ∀ y, (sConst q)(y) → ∃ x, ⋁ j : Fin (maxArity q), (sArg q j)(x, y)

/-- Exactly one element is marked `target`, and it is an endogenous fact element. -/
noncomputable def wfTarget : (L q).Sentence :=
  fo% (∃ x, (sTarget q)(x)) ∧ ∀ x y, ((sTarget q)(x) → (sEndo q)(x)) ∧
    ((sTarget q)(x) ∧ (sTarget q)(y) → x ≐ y)

/-- **The well-formedness sentence**: the structure has the shape of an encoded
well-formed instance. -/
noncomputable def wfSentence : (L q).Sentence :=
  wfSorts q ⊓ wfOrder q ⊓ wfBits q ⊓ wfValues q ⊓ wfWidth q ⊓ wfNames q ⊓ wfArgDom q ⊓
    wfArgFun q ⊓ wfFacts q ⊓ wfConsts q ⊓ wfTarget q

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem (L q) := DecisionProblem.ofSentence (wfSentence q)

end WF

/-- The structure of the encoding of `I`, on `Univ q I`. -/
abbrev encStr (q : Param) (I : Instance) : (L q).Structure (Univ q I) := (encoding q).str I

theorem relMap_enc {n} (R : (L q).Relations n) (x : Fin n → Univ q I) :
    @RelMap (L q) (Univ q I) (encStr q I) n R x ↔ relB q I n R x = true := Iff.rfl

/-- The simp set turning the realization of a sentence in an encoded structure into
statements about `relB`. -/
macro "wf_simp" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iAlls,
  Formula.realize_inf, Formula.realize_sup, Formula.realize_imp, Formula.realize_not,
  Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
  Formula.realize_iExs, Formula.realize_iSup, Formula.realize_iInf, Term.realize_var,
  Sum.elim_inr, Sum.elim_inl, relMap_enc, relB,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
  Matrix.tail_cons])

theorem pad_valid (hI : Valid q I) : pad q I = 0 := by simp [pad, hI]

theorem univ_cases (hI : Valid q I) (u : Univ q I) :
    (∃ z, u = .inl z) ∨ (∃ p, u = posE p) ∨ (∃ g, u = factE g) := by
  rcases u with z | p | g | k
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr (Or.inl ⟨p, rfl⟩)
  · exact Or.inr (Or.inr ⟨g, rfl⟩)
  · exact (Fin.cast (pad_valid hI) k).elim0

theorem realize_wfSorts (hI : Valid q I) : @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfSorts q) := by
  simp only [wfSorts]; wf_simp
  intro i
  generalize i 0 = x
  rcases x with z | p | ⟨g, hg⟩ | k
  · simp [constOf, posOf, factOf]
  · simp [constOf, posOf, factOf]
  · simp only [constOf, posOf, factOf, Option.isSome_none, Option.any_some, decide_eq_true_eq,
      Bool.false_eq_true, false_or, false_imp_iff, true_and, not_false_eq_true]
    exact ⟨mem_facts.1 hg, fun h => Finset.disjoint_left.1 hI.2.2.1 h⟩
  · exact (Fin.cast (pad_valid hI) k).elim0

theorem realize_wfOrder (hI : Valid q I) : @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfOrder q) := by
  simp only [wfOrder]; wf_simp
  intro i
  generalize i 0 = x
  generalize i 1 = y
  generalize i 2 = z
  rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases univ_cases hI z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp [posOf, lessB, posE, factE, Fin.ext_iff] <;>
    omega

@[simp] theorem constOf_inl (z : {z // z ∈ consts I}) : constOf (q := q) (.inl z) = some z.1 := rfl
@[simp] theorem constOf_posE (p : Fin (width I)) : constOf (posE (q := q) p) = none := rfl
@[simp] theorem constOf_factE (g : {g // g ∈ facts I}) : constOf (factE (q := q) g) = none := rfl
@[simp] theorem posOf_inl (z : {z // z ∈ consts I}) : posOf (q := q) (.inl z) = none := rfl
@[simp] theorem posOf_posE (p : Fin (width I)) : posOf (posE (q := q) p) = some p.1 := rfl
@[simp] theorem posOf_factE (g : {g // g ∈ facts I}) : posOf (factE (q := q) g) = none := rfl
@[simp] theorem factOf_inl (z : {z // z ∈ consts I}) : factOf (q := q) (.inl z) = none := rfl
@[simp] theorem factOf_posE (p : Fin (width I)) : factOf (posE (q := q) p) = none := rfl
@[simp] theorem factOf_factE (g : {g // g ∈ facts I}) : factOf (factE (q := q) g) = some g.1 := rfl
@[simp] theorem lessB_some (a b : ℕ) : lessB (some a) (some b) = decide (a < b) := rfl
@[simp] theorem lessB_none (b : Option ℕ) : lessB none b = false := by cases b <;> rfl
@[simp] theorem lessB_none' (a : Option ℕ) : lessB a none = false := by cases a <;> rfl
@[simp] theorem bitB_some (z : ℤ) (p : ℕ) : bitB (some z) (some p) = z.natAbs.testBit p := rfl
@[simp] theorem bitB_none (p : Option ℕ) : bitB none p = false := by cases p <;> rfl
@[simp] theorem bitB_none' (z : Option ℤ) : bitB z none = false := by cases z <;> rfl
@[simp] theorem argB_some (j : ℕ) (g : Fact) (z : ℤ) :
    argB j (some g) (some z) = decide (g.args[j]? = some z) := rfl
@[simp] theorem argB_none (j : ℕ) (z : Option ℤ) : argB j none z = false := by cases z <;> rfl
@[simp] theorem argB_none' (j : ℕ) (g : Option Fact) : argB j g none = false := by cases g <;> rfl

theorem exists_bit {z : ℤ} (hz : z ∈ consts I) (h : z ≠ 0) :
    ∃ p : Fin (width I), z.natAbs.testBit p = true :=
  ⟨⟨z.natAbs.log2, (Nat.log2_lt (Int.natAbs_ne_zero.2 h)).2 (natAbs_lt_width hz)⟩,
    Nat.testBit_log2 (Int.natAbs_ne_zero.2 h)⟩

theorem size_eq_log2 {n : ℕ} (h : n ≠ 0) : n.size = n.log2 + 1 :=
  le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h))

theorem exists_top (b : Fin (width I)) :
    ∃ z ∈ consts I, z.natAbs.testBit (width I - 1) = true := by
  have hne : (consts I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := b.2
    simp [width, h] at this
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup _ hne fun z : ℤ => z.natAbs.size
  have hw : width I = z.natAbs.size := he
  have hpos : 0 < z.natAbs.size := by have := b.2; omega
  have h0 : z.natAbs ≠ 0 := fun h => by simp [h] at hpos
  refine ⟨z, hz, ?_⟩
  rw [hw, size_eq_log2 h0, Nat.add_sub_cancel]
  exact Nat.testBit_log2 h0

theorem const_eq {z₁ z₂ : ℤ} (h₁ : z₁ ∈ consts I) (h₂ : z₂ ∈ consts I) (hs : z₁ < 0 ↔ z₂ < 0)
    (hb : ∀ p : Fin (width I), z₁.natAbs.testBit p = z₂.natAbs.testBit p) : z₁ = z₂ := by
  have habs : z₁.natAbs = z₂.natAbs := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < width I
    · exact hb ⟨k, hk⟩
    · have e₁ := natAbs_lt_width h₁
      have e₂ := natAbs_lt_width h₂
      have hp : 2 ^ width I ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  rcases Int.natAbs_eq_natAbs_iff.1 habs with h | h
  · exact h
  · omega

theorem realize_wfBits (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfBits q) := by
  simp only [wfBits]; wf_simp
  intro i
  generalize i 0 = x
  generalize i 1 = y
  constructor
  · rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  · rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
    intro h
    obtain ⟨p, hp⟩ := exists_bit a.2 (by omega)
    exact ⟨fun _ => posE p, by simpa using hp⟩

theorem realize_wfValues (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfValues q) := by
  simp only [wfValues]; wf_simp
  intro i
  generalize i 0 = x
  generalize i 1 = y
  rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  intro hs hb
  apply Subtype.ext
  refine const_eq a.2 b.2 hs fun p => ?_
  simpa using hb fun _ => posE p

theorem realize_wfWidth (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfWidth q) := by
  simp only [wfWidth]; wf_simp
  intro i
  generalize i 0 = y
  rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  obtain ⟨z, hz, hb⟩ := exists_top b
  refine ⟨![.inl ⟨z, hz⟩, posE ⟨width I - 1, by have := b.2; omega⟩], ?_⟩
  simp [hb]
  have := b.2
  omega

theorem realize_wfNames (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfNames q) := by
  simp only [wfNames]; wf_simp
  intro i
  generalize i 0 = y
  rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  obtain ⟨hr, -, -⟩ := overSchema_bounds (overSchema_of_valid hI b.2)
  refine ⟨⟨fun _ => ⟨⟨b.1.rel, hr⟩, rfl⟩, fun _ => mem_facts.1 b.2⟩, ?_⟩
  intro c d hcd h1 h2
  exact hcd (Fin.ext (h1.symm.trans h2))

theorem realize_wfArgDom (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfArgDom q) := by
  simp only [wfArgDom]; wf_simp
  intro i
  generalize i 0 = x
  generalize i 1 = y
  rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  intro j hj
  obtain ⟨hr, he, -⟩ := overSchema_bounds (overSchema_of_valid hI a.2)
  obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.1 hj
  exact ⟨⟨a.1.rel, hr⟩, by simpa [he] using hjl, rfl⟩

theorem realize_wfArgFun (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfArgFun q) := by
  simp only [wfArgFun]; wf_simp
  intro i
  generalize i 0 = x
  rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
  intro c j hj hc
  obtain ⟨hr, he, -⟩ := overSchema_bounds (overSchema_of_valid hI a.2)
  have hjl : (j : ℕ) < a.1.args.length := by
    have : q.schema[(c : ℕ)] = a.1.args.length := by simp only [← hc]; exact he
    omega
  have hmem : a.1.args[(j : ℕ)] ∈ consts I := mem_consts.2 ⟨a.1, a.2, List.getElem_mem hjl⟩
  refine ⟨fun _ => .inl ⟨a.1.args[(j : ℕ)], hmem⟩, by simp, fun k hk => ?_⟩
  generalize k 0 = u at hk ⊢
  rcases univ_cases hI u with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp at hk
  rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hk
  show Sum.inl b = Sum.inl ⟨_, hmem⟩
  exact congrArg Sum.inl (Subtype.ext hk.symm)

theorem realize_wfFacts (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfFacts q) := by
  simp only [wfFacts]; wf_simp
  intro i
  generalize i 0 = x
  generalize i 1 = y
  rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  intro _ _ hn ha
  obtain ⟨hra, hea, hla⟩ := overSchema_bounds (overSchema_of_valid hI a.2)
  obtain ⟨hrb, heb, -⟩ := overSchema_bounds (overSchema_of_valid hI b.2)
  have hrel : a.1.rel = b.1.rel := ((hn ⟨a.1.rel, hra⟩).1 rfl).symm
  have hlen : a.1.args.length = b.1.args.length := by
    rw [← hea, ← heb]; simp only [hrel]
  apply Subtype.ext
  obtain ⟨⟨ra, la⟩, hfa⟩ := a
  obtain ⟨⟨rb, lb⟩, hfb⟩ := b
  simp only [Fact.mk.injEq] at hrel hlen hla ⊢
  refine ⟨hrel, List.ext_getElem? fun k => ?_⟩
  by_cases hk : k < la.length
  · have hmem : la[k] ∈ consts I := mem_consts.2 ⟨⟨ra, la⟩, hfa, List.getElem_mem hk⟩
    have := ha ⟨k, by omega⟩ fun _ => .inl ⟨la[k], hmem⟩
    simp only [constOf_inl, argB_some, List.getElem?_eq_getElem hk, decide_true] at this
    rw [List.getElem?_eq_getElem hk]
    exact (of_decide_eq_true this.symm).symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem realize_wfConsts (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfConsts q) := by
  simp only [wfConsts]; wf_simp
  intro i
  generalize i 0 = y
  rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  obtain ⟨g, hg, hb⟩ := mem_consts.1 b.2
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨-, -, hl⟩ := overSchema_bounds (overSchema_of_valid hI hg)
  refine ⟨fun _ => factE ⟨g, hg⟩, ⟨n, by omega⟩, ?_⟩
  simp [List.getElem?_eq_getElem hn, he]

theorem realize_wfTarget (hI : Valid q I) :
    @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfTarget q) := by
  simp only [wfTarget]; wf_simp
  refine ⟨⟨fun _ => factE ⟨I.fact, mem_facts.2 (Or.inl hI.2.2.2)⟩, by simp⟩, fun i => ?_⟩
  generalize i 0 = x
  generalize i 1 = y
  rcases univ_cases hI x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases univ_cases hI y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp
  all_goals first
    | exact fun h => h ▸ hI.2.2.2
    | exact ⟨fun h => h ▸ hI.2.2.2, fun h1 h2 => Subtype.ext (h1.trans h2.symm)⟩

/-- The encoding of a well-formed input satisfies the well-formedness sentence. -/
theorem realize_wfSentence (hI : Valid q I) : (encoding q).Univ I ⊨ wfSentence q := by
  change @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfSentence q)
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨realize_wfSorts hI, realize_wfOrder hI⟩, realize_wfBits hI⟩,
    realize_wfValues hI⟩, realize_wfWidth hI⟩, realize_wfNames hI⟩, realize_wfArgDom hI⟩,
    realize_wfArgFun hI⟩, realize_wfFacts hI⟩, realize_wfConsts hI⟩, realize_wfTarget hI⟩

theorem size_pos : 0 < size I := by
  unfold size factSize
  omega

/-- The encoding of an input that is not well formed does not satisfy the well-formedness
sentence: its padding elements have no sort. -/
theorem not_realize_wfSentence (hI : ¬ Valid q I) : ¬ (encoding q).Univ I ⊨ wfSentence q := by
  change ¬ @Sentence.Realize (L q) (Univ q I) (encStr q I) (wfSentence q)
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  intro h
  have hs := h.1.1.1.1.1.1.1.1.1.1
  simp only [wfSorts, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inr, relMap_enc, relB, Matrix.cons_val_zero] at hs
  have hp : 0 < pad q I := by simp only [pad, hI, ↓reduceIte]; exact size_pos
  have := (hs fun _ => .inr (.inr (.inr ⟨0, hp⟩))).1
  simp [constOf, posOf, factOf] at this

/-- **Faithfulness**: on the encoding of every instance, the problem restricted to the
well-formed structures returns `Problem.count`. -/
theorem faithful (q : Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  by_cases hI : Valid q I
  · rw [CountingProblem.restrict_of_realize _ _ _ (realize_wfSentence hI)]
    have h1 := problem_eq (q := q) ((encoding q).Univ I) (relB q I) (fun _ _ _ => Iff.rfl)
    have h2 : Problem.count q (decode (relB q I)) = Problem.count q I := by rw [decode_relB hI]
    exact (h1.trans h2).symm
  · rw [CountingProblem.restrict_of_not_realize _ _ _ (not_realize_wfSentence hI)]
    simp [Problem.count, hI]

/-- **The decoder**: every presented structure is read back as an instance (`decode`),
whose count is the count of the structure. -/
def decoding (q : Param) : CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec S := some (decode (q := q) fun _ R x => S.relBool R x)
  sound S i hi := by
    simp only [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact (problem_eq (Fin S.card) _ fun _ _ _ => Iff.rfl).symm
  total _ _ _ := rfl

end Spec

/-- **Theorem 6.1, item 2**, as claimed: for every CQ without self-joins that is not
sq-hierarchical, there is a value of the fixed part with that query (a schema and a localized
value function computable in polynomial time) for which the problem, on well-formed
structures, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
