import Problem
import DescriptiveComplexity

/-!
# Lemma 5.4 of Standke & Kimelfeld, stated over finite structures

The concrete problem of `Problem.lean` (the Shapley value of a fact for the aggregate queries
`Avg ∘ τ_ReLU ∘ Q_xyy` and `Qnt_q ∘ τ_{>0} ∘ Q_xyy`) is stated here as a counting problem on
finite structures of a relational vocabulary, with a faithful encoding of the concrete
instances, a first-order well-formedness sentence, and a computable decoding.

## The structures

Every element `c` of the universe is at the same time a *constant*, denoting a rational number,
and a *bit position*. The positions are ordered by `le`, a linear order on well-formed
structures; the rank of a position (the number of positions strictly below it) is its place
value's exponent. The rational number denoted by `c` is `± n / d`, where

* the sign is negative exactly when `neg(c)` holds;
* `n` is the natural number written in binary by the positions `p` with `num(c, p)`;
* `d` is the natural number written in binary by the positions `p` with `den(c, p)`.

The facts of the database are read off six relations: `rEndo(a, b)` (resp. `rExo(a, b)`) puts
the fact `R(val a, val b)` in `Dⁿ` (resp. `Dˣ`), `sEndo(b)` (resp. `sExo(b)`) puts `S(val b)`
there, and `rFact(a, b)` or `sFact(b)` marks the distinguished fact `f`.

## Well-formedness

A structure is well formed when `le` is a linear order, every constant has a nonzero
denominator, and exactly one tuple is marked by `rFact` or `sFact`.

## The encoding

An instance `I` is encoded on the universe `Fin (Problem.size I)`, in its own order. Its distinct
constants, sorted increasingly, are the first elements; the remaining elements denote `0`
(numerator `0`, denominator `1`). Numerators and denominators are written in binary with the
`Nat.testBit` digits of their values.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of the encoded Shapley-value instances: a linear order of the bit positions,
the sign and the binary numerator and denominator of every constant, and the facts of the
database and the distinguished fact. -/
fo_language shap with sh where
  /-- `le(p, p')`: the position `p` is at most the position `p'`. -/
  le : 2
  /-- `neg(c)`: the constant `c` is negative. -/
  neg : 1
  /-- `num(c, p)`: the bit at position `p` of the numerator (in absolute value) of `c` is `1`. -/
  num : 2
  /-- `den(c, p)`: the bit at position `p` of the denominator of `c` is `1`. -/
  den : 2
  /-- `rEndo(a, b)`: the fact `R(a, b)` is endogenous. -/
  rEndo : 2
  /-- `rExo(a, b)`: the fact `R(a, b)` is exogenous. -/
  rExo : 2
  /-- `rFact(a, b)`: the distinguished fact is `R(a, b)`. -/
  rFact : 2
  /-- `sEndo(b)`: the fact `S(b)` is endogenous. -/
  sEndo : 1
  /-- `sExo(b)`: the fact `S(b)` is exogenous. -/
  sExo : 1
  /-- `sFact(b)`: the distinguished fact is `S(b)`. -/
  sFact : 1

fo_predicates Spec.shap sh

/-- The vocabulary of the problem for the aggregate query `q`: the same for every `q`. -/
abbrev L (_ : Problem.Param) : Language := Spec.shap

instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs Spec.shap.IsRelational

/-! ## The semantics -/

section Semantics

variable {A : Type} [Spec.shap.Structure A]

/-- The natural number written in binary by the positions satisfying `b`, the place value of a
position being `2 ^ (number of positions strictly below it in le)`. -/
noncomputable def bin (b : A → Prop) : ℕ := binNum SHLe (fun _ => True) b

open Classical in
/-- The rational number denoted by an element: `± n / d`, with the sign given by `neg` and the
numerator and denominator written in binary by `num` and `den`. -/
noncomputable def val (c : A) : ℚ :=
  (if SHNeg c then -1 else 1) * ((bin (SHNum c ·) : ℚ) / (bin (SHDen c ·) : ℚ))

variable (A) in
/-- The set of facts that a pair of relation symbols puts in a database: `R(val a, val b)` for
every pair `(a, b)` in the binary relation, `S(val b)` for every `b` in the unary one. -/
def factsOf (r : Spec.shap.Relations 2) (s : Spec.shap.Relations 1) : Set Problem.Fact :=
  {f | (∃ a b : A, RelMap r ![a, b] ∧ f = .R (val a) (val b)) ∨
    ∃ b : A, RelMap s ![b] ∧ f = .S (val b)}

open Classical in
/-- A set of facts as a `Finset` (empty when the set is infinite). -/
noncomputable def finsetOf (s : Set Problem.Fact) : Finset Problem.Fact :=
  if h : s.Finite then h.toFinset else ∅

open Classical in
/-- The instance given by its endogenous facts, its exogenous facts, and its set of
distinguished facts, when the last one is a singleton. -/
noncomputable def instOf (E X F : Set Problem.Fact) : Option Problem.Instance :=
  if h : ∃ f, F = {f} then some ⟨finsetOf E, finsetOf X, h.choose⟩ else none

variable (A) in
/-- The instance read off a structure: endogenous facts from `rEndo` and `sEndo`, exogenous
facts from `rExo` and `sExo`, and the distinguished fact from `rFact` and `sFact`, when there
is exactly one. -/
noncomputable def instOfStr : Option Problem.Instance :=
  instOf (factsOf A shREndo shSEndo) (factsOf A shRExo shSExo) (factsOf A shRFact shSFact)

end Semantics

section Invariance

variable {A B : Type} [Spec.shap.Structure A] [Spec.shap.Structure B]

private theorem rel1_equiv (e : A ≃[Spec.shap] B) (r : Spec.shap.Relations 1) (a : A) :
    RelMap r ![e a] ↔ RelMap r ![a] := by
  have h : ![e a] = e ∘ ![a] := by
    funext i
    fin_cases i
    rfl
  rw [h]
  exact e.map_rel r _

private theorem rel2_equiv (e : A ≃[Spec.shap] B) (r : Spec.shap.Relations 2) (a b : A) :
    RelMap r ![e a, e b] ↔ RelMap r ![a, b] := by
  have h : ![e a, e b] = e ∘ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact e.map_rel r _

private theorem bin_equiv (e : A ≃[Spec.shap] B) (b : A → Prop) (b' : B → Prop)
    (h : ∀ p, b p ↔ b' (e p)) : bin b = bin b' :=
  binNum_equiv e.toEquiv (fun x y => (rel2_equiv e shLe x y).symm) (fun _ => Iff.rfl) h

private theorem val_equiv (e : A ≃[Spec.shap] B) (c : A) : val (e c) = val c := by
  unfold val
  have hn : SHNeg (e c) ↔ SHNeg c := rel1_equiv e shNeg c
  rw [bin_equiv e (SHNum c ·) (SHNum (e c) ·) fun p => (rel2_equiv e shNum c p).symm,
    bin_equiv e (SHDen c ·) (SHDen (e c) ·) fun p => (rel2_equiv e shDen c p).symm]
  by_cases h : SHNeg c
  · rw [ite_eq_left h, ite_eq_left (hn.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hn.mp h)]

private theorem factsOf_subset (e : A ≃[Spec.shap] B) (r : Spec.shap.Relations 2)
    (s : Spec.shap.Relations 1) : factsOf A r s ⊆ factsOf B r s := by
  rintro f (⟨a, b, h, rfl⟩ | ⟨b, h, rfl⟩)
  · exact Or.inl ⟨e a, e b, (rel2_equiv e r a b).mpr h, by rw [val_equiv, val_equiv]⟩
  · exact Or.inr ⟨e b, (rel1_equiv e s b).mpr h, by rw [val_equiv]⟩

private theorem factsOf_equiv (e : A ≃[Spec.shap] B) (r : Spec.shap.Relations 2)
    (s : Spec.shap.Relations 1) : factsOf A r s = factsOf B r s :=
  (factsOf_subset e r s).antisymm (factsOf_subset e.symm r s)

private theorem instOfStr_equiv (e : A ≃[Spec.shap] B) : instOfStr A = instOfStr B := by
  unfold instOfStr
  rw [factsOf_equiv e, factsOf_equiv e, factsOf_equiv e]

end Invariance

/-- **The counting problem**: the natural number `Problem.count q` of the instance read off the
structure (the encoding of the Shapley value of its distinguished fact), and `0` when the set of
distinguished facts read off the structure is not a singleton. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count A _ := ((instOfStr A).map (Problem.count q)).getD 0
  iso_invariant e := by
    rw [instOfStr_equiv e]

/-! ## Well-formedness -/

/-- The well-formedness condition, as a proposition on a structure. -/
def WF (A : Type) [Spec.shap.Structure A] : Prop :=
  IsLinOrd (SHLe (A := A)) ∧ (∀ c : A, ∃ p, SHDen c p) ∧
    ((∃ a b : A, SHRFact a b) ∨ ∃ c : A, SHSFact c) ∧
    (∀ a b c d : A, SHRFact a b → SHRFact c d → a = c ∧ b = d) ∧
    (∀ a b c : A, SHRFact a b → ¬SHSFact c) ∧
    ∀ c d : A, SHSFact c → SHSFact d → c = d

/-- The well-formedness sentence: `le` is a linear order, every constant has a nonzero
denominator, and exactly one tuple is marked as the distinguished fact. -/
noncomputable def wfSentence (_ : Problem.Param) : Spec.shap.Sentence :=
  linOrdSentence shLe ⊓
    fo% (∀ c, ∃ p, shDen(c, p)) ∧
      ((∃ a b, shRFact(a, b)) ∨ (∃ c, shSFact(c))) ∧
      (∀ a b c d, shRFact(a, b) → shRFact(c, d) → (a ≐ c ∧ b ≐ d)) ∧
      (∀ a b c, shRFact(a, b) → ¬ shSFact(c)) ∧
      (∀ c d, shSFact(c) → shSFact(d) → c ≐ d)

/-- The structures satisfying the well-formedness sentence. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness sentence holds exactly when the well-formedness condition does. -/
theorem realize_wfSentence (q : Problem.Param) (A : Type) [Spec.shap.Structure A] :
    A ⊨ wfSentence q ↔ WF A := by
  rw [wfSentence, Sentence.Realize, Formula.realize_inf, ← Sentence.Realize,
    realize_linOrdSentence, WF]
  refine and_congr Iff.rfl ?_
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  refine and_congr ⟨fun h c => ?_, fun h i => ?_⟩ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · obtain ⟨j, hj⟩ := h ![c]
    exact ⟨j 0, hj⟩
  · obtain ⟨p, hp⟩ := h (i 0)
    exact ⟨![p], hp⟩
  · refine or_congr ⟨fun ⟨i, hi⟩ => ⟨i 0, i 1, hi⟩, fun ⟨a, b, h⟩ => ⟨![a, b], h⟩⟩
      ⟨fun ⟨i, hi⟩ => ⟨i 0, hi⟩, fun ⟨c, h⟩ => ⟨![c], h⟩⟩
  · exact ⟨fun h a b c d => h ![a, b, c, d], fun h i => h (i 0) (i 1) (i 2) (i 3)⟩
  · exact ⟨fun h a b c => h ![a, b, c], fun h i => h (i 0) (i 1) (i 2)⟩
  · exact ⟨fun h c d => h ![c, d], fun h i => h (i 0) (i 1)⟩

/-! ## The value of a structure with known facts -/

/-- A finite set of facts given as a `Finset` is read back as that `Finset`. -/
theorem finsetOf_coe (s : Finset Problem.Fact) : finsetOf (s : Set Problem.Fact) = s := by
  unfold finsetOf
  split_ifs with h
  · exact Finset.finite_toSet_toFinset s
  · exact absurd (Set.toFinite _) h

/-- The instance with the given facts and a single distinguished fact. -/
theorem instOf_eq (E X : Finset Problem.Fact) (f : Problem.Fact) :
    instOf (E : Set Problem.Fact) (X : Set Problem.Fact) {f} = some ⟨E, X, f⟩ := by
  have h : ∃ g, ({f} : Set Problem.Fact) = {g} := ⟨f, rfl⟩
  unfold instOf
  split_ifs
  rw [finsetOf_coe, finsetOf_coe, ← Set.singleton_injective h.choose_spec]

/-- The count of a structure whose sets of endogenous, exogenous and distinguished facts are
known. -/
theorem problem_eq (q : Problem.Param) (A : Type) [Spec.shap.Structure A]
    (E X : Finset Problem.Fact) (f : Problem.Fact)
    (hE : factsOf A shREndo shSEndo = E) (hX : factsOf A shRExo shSExo = X)
    (hF : factsOf A shRFact shSFact = {f}) :
    problem q A = Problem.count q ⟨E, X, f⟩ := by
  change ((instOfStr A).map (Problem.count q)).getD 0 = _
  rw [instOfStr, hE, hX, hF, instOf_eq]
  rfl

/-! ## The encoding -/

/-- The constants of a fact. -/
def factConsts : Problem.Fact → Finset ℚ
  | .R a b => {a, b}
  | .S b => {b}

/-- The constants of an instance: those of its endogenous facts, of its exogenous facts, and of
its distinguished fact. -/
def consts (I : Problem.Instance) : Finset ℚ :=
  I.endo.biUnion factConsts ∪ I.exo.biUnion factConsts ∪ factConsts I.fact

/-- The constants of an instance, sorted increasingly. -/
def constList (I : Problem.Instance) : List ℚ := (consts I).sort (· ≤ ·)

/-- The constant at index `i` of the encoding, if `i` is below the number of constants. -/
def cst (I : Problem.Instance) (i : ℕ) : Option ℚ := (constList I)[i]?

/-- The pair of elements `(a, b)` denotes a fact `R(u, v)` satisfying `P`. -/
def rIn (I : Problem.Instance) (P : Problem.Fact → Bool) (a b : ℕ) : Bool :=
  match cst I a, cst I b with
  | some u, some v => P (.R u v)
  | _, _ => false

/-- The element `b` denotes a fact `S(v)` satisfying `P`. -/
def sIn (I : Problem.Instance) (P : Problem.Fact → Bool) (b : ℕ) : Bool :=
  match cst I b with
  | some v => P (.S v)
  | none => false

/-- The sign bit of the element `c`. -/
def negB (I : Problem.Instance) (c : ℕ) : Bool :=
  match cst I c with
  | some v => decide (v < 0)
  | none => false

/-- The bit at position `p` of the numerator (in absolute value) of the element `c`. -/
def numB (I : Problem.Instance) (c p : ℕ) : Bool :=
  match cst I c with
  | some v => v.num.natAbs.testBit p
  | none => false

/-- The bit at position `p` of the denominator of the element `c` (`1` for the elements past
the constants). -/
def denB (I : Problem.Instance) (c p : ℕ) : Bool :=
  match cst I c with
  | some v => v.den.testBit p
  | none => decide (p = 0)

/-- The relations of the encoded instance, as computations. -/
def relB (I : Problem.Instance) :
    ∀ {n}, Spec.shap.Relations n → (Fin n → Fin (Problem.size I)) → Bool
  | _, .le, x => decide (x 0 ≤ x 1)
  | _, .neg, x => negB I (x 0)
  | _, .num, x => numB I (x 0) (x 1)
  | _, .den, x => denB I (x 0) (x 1)
  | _, .rEndo, x => rIn I (fun f => decide (f ∈ I.endo)) (x 0) (x 1)
  | _, .rExo, x => rIn I (fun f => decide (f ∈ I.exo)) (x 0) (x 1)
  | _, .rFact, x => rIn I (fun f => decide (f = I.fact)) (x 0) (x 1)
  | _, .sEndo, x => sIn I (fun f => decide (f ∈ I.endo)) (x 0)
  | _, .sExo, x => sIn I (fun f => decide (f ∈ I.exo)) (x 0)
  | _, .sFact, x => sIn I (fun f => decide (f = I.fact)) (x 0)

/-- **The encoding of an instance**: the universe `Fin (Problem.size I)`, ordered as usual;
the first elements are the distinct constants of the instance, sorted increasingly, each with
its sign and the binary digits of its numerator and denominator; the facts are marked on the
tuples of constants. -/
def encoding (_ : Problem.Param) : Encoding Spec.shap Problem.Instance where
  size := Problem.size
  Univ I := Fin (Problem.size I)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I := relB I
  card_le := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Faithfulness of the encoding -/

section Faithful

variable (I : Problem.Instance)

/-- The structure the encoder puts on `Fin (Problem.size I)`. -/
@[instance_reducible]
def encStr : Spec.shap.Structure (Fin (Problem.size I)) where
  funMap f := isEmptyElim f
  RelMap R x := relB I R x = true

attribute [local instance] encStr

private theorem le_iff (a b : Fin (Problem.size I)) : SHLe a b ↔ a ≤ b :=
  decide_eq_true_iff

private theorem mem_consts_of {f : Problem.Fact} (hf : f ∈ I.endo ∨ f ∈ I.exo ∨ f = I.fact)
    {x : ℚ} (hx : x ∈ factConsts f) : x ∈ consts I := by
  unfold consts
  rcases hf with hf | hf | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f, hf, hx⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, hf, hx⟩))
  · exact Finset.mem_union_right _ hx

private theorem ratSize_le_factSize {f : Problem.Fact} {x : ℚ} (hx : x ∈ factConsts f) :
    Problem.ratSize x ≤ Problem.factSize f := by
  cases f with
  | R a b =>
    simp only [factConsts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp only [Problem.factSize] <;> omega
  | S b =>
    simp only [factConsts, Finset.mem_singleton] at hx
    subst hx
    simp only [Problem.factSize]
    omega

private theorem factSize_le_size {f : Problem.Fact} (hf : f ∈ I.endo ∨ f ∈ I.exo ∨ f = I.fact) :
    Problem.factSize f ≤ Problem.size I := by
  unfold Problem.size
  rcases hf with hf | hf | rfl
  · have : Problem.factSize f ≤ I.endo.sum Problem.factSize :=
      Finset.single_le_sum (fun g _ => Nat.zero_le (Problem.factSize g)) hf
    omega
  · have : Problem.factSize f ≤ I.exo.sum Problem.factSize :=
      Finset.single_le_sum (fun g _ => Nat.zero_le (Problem.factSize g)) hf
    omega
  · omega

private theorem ratSize_le_size {x : ℚ} (hx : x ∈ consts I) :
    Problem.ratSize x ≤ Problem.size I := by
  unfold consts at hx
  simp only [Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with (⟨f, hf, hx⟩ | ⟨f, hf, hx⟩) | hx
  · exact (ratSize_le_factSize hx).trans (factSize_le_size I (Or.inl hf))
  · exact (ratSize_le_factSize hx).trans (factSize_le_size I (Or.inr (Or.inl hf)))
  · exact (ratSize_le_factSize hx).trans (factSize_le_size I (Or.inr (Or.inr rfl)))

private theorem card_factConsts_le (f : Problem.Fact) :
    (factConsts f).card ≤ Problem.factSize f := by
  cases f with
  | R a b =>
    have := Finset.card_le_two (a := a) (b := b)
    simp only [factConsts, Problem.factSize, Problem.ratSize] at this ⊢
    omega
  | S b => simp only [factConsts, Finset.card_singleton, Problem.factSize]; omega

private theorem card_consts_le : (consts I).card ≤ Problem.size I := by
  unfold consts Problem.size
  have h1 := Finset.card_union_le (I.endo.biUnion factConsts ∪ I.exo.biUnion factConsts)
    (factConsts I.fact)
  have h2 := Finset.card_union_le (I.endo.biUnion factConsts) (I.exo.biUnion factConsts)
  have h3 : (I.endo.biUnion factConsts).card ≤ I.endo.sum Problem.factSize :=
    (Finset.card_biUnion_le (s := I.endo) (t := factConsts)).trans
      (Finset.sum_le_sum fun f _ => card_factConsts_le f)
  have h4 : (I.exo.biUnion factConsts).card ≤ I.exo.sum Problem.factSize :=
    (Finset.card_biUnion_le (s := I.exo) (t := factConsts)).trans
      (Finset.sum_le_sum fun f _ => card_factConsts_le f)
  have h5 := card_factConsts_le I.fact
  omega

private theorem num_lt {x : ℚ} (hx : x ∈ consts I) :
    x.num.natAbs < 2 ^ Problem.size I := by
  have h := ratSize_le_size I hx
  unfold Problem.ratSize at h
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem den_lt {x : ℚ} (hx : x ∈ consts I) : x.den < 2 ^ Problem.size I := by
  have h := ratSize_le_size I hx
  unfold Problem.ratSize at h
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem cst_mem {i : ℕ} {v : ℚ} (h : cst I i = some v) : v ∈ consts I :=
  (Finset.mem_sort _).mp (List.mem_of_getElem? h)

private theorem cst_lt {i : ℕ} {v : ℚ} (h : cst I i = some v) : i < Problem.size I := by
  have hi : i < (constList I).length := (List.getElem?_eq_some_iff.mp h).1
  rw [constList, Finset.length_sort] at hi
  exact hi.trans_le (card_consts_le I)

private theorem cst_inj {i j : ℕ} {v : ℚ} (hi : cst I i = some v) (hj : cst I j = some v) :
    i = j := by
  obtain ⟨hi', hiv⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hjv⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp (hiv.trans hjv.symm)

private theorem exists_cst {x : ℚ} (hx : x ∈ consts I) :
    ∃ i : Fin (Problem.size I), cst I i = some x := by
  have hl : x ∈ constList I := (Finset.mem_sort _).mpr hx
  have h : cst I ((constList I).idxOf x) = some x := List.getElem?_idxOf hl
  exact ⟨⟨_, cst_lt I h⟩, h⟩

private theorem val_eq (c : Fin (Problem.size I)) {v : ℚ} (h : cst I c = some v) :
    val c = v := by
  have hv := cst_mem I h
  have hn : bin (SHNum c ·) = v.num.natAbs :=
    binNum_fin_of_testBit (le_iff I) _ (num_lt I hv) _ fun p => by
      change numB I c p = true ↔ _
      rw [numB, h]
  have hd : bin (SHDen c ·) = v.den :=
    binNum_fin_of_testBit (le_iff I) _ (den_lt I hv) _ fun p => by
      change denB I c p = true ↔ _
      rw [denB, h]
  have hs : SHNeg c ↔ v < 0 := by
    change negB I c = true ↔ _
    rw [negB, h, decide_eq_true_iff]
  unfold val
  rw [hn, hd, Nat.cast_natAbs, Int.cast_abs]
  by_cases hneg : v < 0
  · rw [ite_eq_left (hs.mpr hneg), abs_of_neg (Int.cast_lt_zero.mpr (Rat.num_neg.mpr hneg)),
      neg_div, Rat.num_div_den]
    ring
  · rw [ite_eq_right (mt hs.mp hneg),
      abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.mpr (not_lt.mp hneg)), Rat.num_div_den]
    ring

private theorem rIn_iff (P : Problem.Fact → Bool) (a b : ℕ) :
    rIn I P a b = true ↔ ∃ u v, cst I a = some u ∧ cst I b = some v ∧ P (.R u v) = true := by
  unfold rIn
  rcases cst I a with _ | u <;> rcases cst I b with _ | v <;> simp

private theorem sIn_iff (P : Problem.Fact → Bool) (b : ℕ) :
    sIn I P b = true ↔ ∃ v, cst I b = some v ∧ P (.S v) = true := by
  unfold sIn
  rcases cst I b with _ | v <;> simp

private theorem factsOf_eq (r : Spec.shap.Relations 2) (s : Spec.shap.Relations 1)
    (P : Problem.Fact → Bool) (T : Set Problem.Fact) (hT : ∀ f, P f = true ↔ f ∈ T)
    (hTc : ∀ f ∈ T, f ∈ I.endo ∨ f ∈ I.exo ∨ f = I.fact)
    (hr : ∀ a b : Fin (Problem.size I), RelMap r ![a, b] ↔ rIn I P a b = true)
    (hs : ∀ b : Fin (Problem.size I), RelMap s ![b] ↔ sIn I P b = true) :
    factsOf (Fin (Problem.size I)) r s = T := by
  ext f
  constructor
  · rintro (⟨a, b, h, rfl⟩ | ⟨b, h, rfl⟩)
    · obtain ⟨u, v, ha, hb, hP⟩ := (rIn_iff I P a b).mp ((hr a b).mp h)
      rw [val_eq I a ha, val_eq I b hb]
      exact (hT _).mp hP
    · obtain ⟨v, hb, hP⟩ := (sIn_iff I P b).mp ((hs b).mp h)
      rw [val_eq I b hb]
      exact (hT _).mp hP
  · intro hf
    have hc := hTc f hf
    cases f with
    | R u v =>
      obtain ⟨a, ha⟩ := exists_cst I (mem_consts_of I hc (x := u) (by simp [factConsts]))
      obtain ⟨b, hb⟩ := exists_cst I (mem_consts_of I hc (x := v) (by simp [factConsts]))
      exact Or.inl ⟨a, b, (hr a b).mpr ((rIn_iff I P a b).mpr ⟨u, v, ha, hb, (hT _).mpr hf⟩),
        by rw [val_eq I a ha, val_eq I b hb]⟩
    | S v =>
      obtain ⟨b, hb⟩ := exists_cst I (mem_consts_of I hc (x := v) (by simp [factConsts]))
      exact Or.inr ⟨b, (hs b).mpr ((sIn_iff I P b).mpr ⟨v, hb, (hT _).mpr hf⟩),
        by rw [val_eq I b hb]⟩

private theorem factsOf_endo :
    factsOf (Fin (Problem.size I)) shREndo shSEndo = (I.endo : Set Problem.Fact) :=
  factsOf_eq I _ _ (fun f => decide (f ∈ I.endo)) _ (fun _ => by simp)
    (fun _ hf => Or.inl hf) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)

private theorem factsOf_exo :
    factsOf (Fin (Problem.size I)) shRExo shSExo = (I.exo : Set Problem.Fact) :=
  factsOf_eq I _ _ (fun f => decide (f ∈ I.exo)) _ (fun _ => by simp)
    (fun _ hf => Or.inr (Or.inl hf)) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)

private theorem factsOf_fact :
    factsOf (Fin (Problem.size I)) shRFact shSFact = {I.fact} :=
  factsOf_eq I _ _ (fun f => decide (f = I.fact)) _ (fun _ => by simp)
    (fun _ hf => Or.inr (Or.inr hf)) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)

private theorem rFact_iff (a b : Fin (Problem.size I)) :
    SHRFact a b ↔ ∃ u v, cst I a = some u ∧ cst I b = some v ∧ Problem.Fact.R u v = I.fact :=
  (rIn_iff I (fun f => decide (f = I.fact)) a b).trans (by simp)

private theorem sFact_iff (c : Fin (Problem.size I)) :
    SHSFact c ↔ ∃ v, cst I c = some v ∧ Problem.Fact.S v = I.fact :=
  (sIn_iff I (fun f => decide (f = I.fact)) c).trans (by simp)

private theorem wf_enc : WF (Fin (Problem.size I)) := by
  refine ⟨?_, fun c => ?_, ?_, fun a b c d h1 h2 => ?_, fun a b c h1 h2 => ?_,
    fun c d h1 h2 => ?_⟩
  · simp only [IsLinOrd, le_iff]
    exact ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩
  · rcases hc : cst I c with _ | v
    · refine ⟨⟨0, Nat.zero_lt_of_lt c.2⟩, ?_⟩
      change denB I c 0 = true
      rw [denB, hc]
      rfl
    · by_contra hno
      push Not at hno
      have hd : bin (SHDen c ·) = v.den :=
        binNum_fin_of_testBit (le_iff I) _ (den_lt I (cst_mem I hc)) _ fun p => by
          change denB I c p = true ↔ _
          rw [denB, hc]
      have h0 : bin (SHDen c ·) = 0 := by
        rw [bin, binNum_congr (b' := fun _ => False) fun p => iff_false_intro (hno p)]
        exact binNum_bot _ _
      exact v.den_nz (hd.symm.trans h0)
  · cases hf : I.fact with
    | R u v =>
      have hc : I.fact = I.fact := rfl
      obtain ⟨a, ha⟩ := exists_cst I (mem_consts_of I (Or.inr (Or.inr hc)) (x := u)
        (by simp [hf, factConsts]))
      obtain ⟨b, hb⟩ := exists_cst I (mem_consts_of I (Or.inr (Or.inr hc)) (x := v)
        (by simp [hf, factConsts]))
      exact Or.inl ⟨a, b, (rFact_iff I a b).mpr ⟨u, v, ha, hb, hf.symm⟩⟩
    | S v =>
      have hc : I.fact = I.fact := rfl
      obtain ⟨b, hb⟩ := exists_cst I (mem_consts_of I (Or.inr (Or.inr hc)) (x := v)
        (by simp [hf, factConsts]))
      exact Or.inr ⟨b, (sFact_iff I b).mpr ⟨v, hb, hf.symm⟩⟩
  · obtain ⟨u1, v1, ha, hb, h1⟩ := (rFact_iff I a b).mp h1
    obtain ⟨u2, v2, hc, hd, h2⟩ := (rFact_iff I c d).mp h2
    obtain ⟨rfl, rfl⟩ := Problem.Fact.R.inj (h1.trans h2.symm)
    exact ⟨Fin.ext (cst_inj I ha hc), Fin.ext (cst_inj I hb hd)⟩
  · obtain ⟨u1, v1, -, -, h1⟩ := (rFact_iff I a b).mp h1
    obtain ⟨w, -, h2⟩ := (sFact_iff I c).mp h2
    exact Problem.Fact.noConfusion (h1.trans h2.symm)
  · obtain ⟨w1, hc, h1⟩ := (sFact_iff I c).mp h1
    obtain ⟨w2, hd, h2⟩ := (sFact_iff I d).mp h2
    obtain rfl := Problem.Fact.S.inj (h1.trans h2.symm)
    exact Fin.ext (cst_inj I hc hd)

end Faithful

/-- **The encoding is faithful**: on the encoded structure of every instance, the counting
problem restricted to the well-formed structures returns `Problem.count q` of the instance. -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  let _inst : Spec.shap.Structure (Fin (Problem.size I)) := encStr I
  have hwf : Fin (Problem.size I) ⊨ wfSentence q := (realize_wfSentence q _).mpr (wf_enc I)
  change Problem.count q I = (problem q).restrict (wfSentence q) (Fin (Problem.size I))
  rw [CountingProblem.restrict_of_realize _ _ _ hwf,
    problem_eq q _ I.endo I.exo I.fact (factsOf_endo I) (factsOf_exo I) (factsOf_fact I)]

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation Spec.shap)

/-- The presented order of the positions, as a computation. -/
def leD (a b : Fin S.card) : Bool := S.relBool shLe ![a, b]

/-- The natural number written in binary by the positions `p` with `b p`, as a computation:
the sum of `2 ^ (number of positions strictly below p)`. -/
def binD (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => b p = true),
    2 ^ (Finset.univ.filter fun p' => leD S p' p = true ∧ p' ≠ p).card

/-- The rational number denoted by an element, as a computation. -/
def valD (c : Fin S.card) : ℚ :=
  (if S.relBool shNeg ![c] then -1 else 1) *
    ((binD S (fun p => S.relBool shNum ![c, p]) : ℚ) /
      (binD S (fun p => S.relBool shDen ![c, p]) : ℚ))

/-- The facts a pair of relation symbols puts in the database, as a computation. -/
def factsD (r : Spec.shap.Relations 2) (s : Spec.shap.Relations 1) : Finset Problem.Fact :=
  ((Finset.univ : Finset (Fin S.card × Fin S.card)).filter
      (fun x => S.relBool r ![x.1, x.2] = true)).image (fun x => .R (valD S x.1) (valD S x.2)) ∪
    (Finset.univ.filter fun b => S.relBool s ![b] = true).image (fun b => .S (valD S b))

/-- The well-formedness condition, as a computation. -/
def wfD : Bool :=
  decide (((∀ a, leD S a a = true) ∧
      (∀ a b c, leD S a b = true → leD S b c = true → leD S a c = true) ∧
      (∀ a b, leD S a b = true → leD S b a = true → a = b) ∧
      ∀ a b, leD S a b = true ∨ leD S b a = true) ∧
    (∀ c, ∃ p, S.relBool shDen ![c, p] = true) ∧
    ((∃ a b, S.relBool shRFact ![a, b] = true) ∨ ∃ c, S.relBool shSFact ![c] = true) ∧
    (∀ a b c d, S.relBool shRFact ![a, b] = true → S.relBool shRFact ![c, d] = true →
      a = c ∧ b = d) ∧
    (∀ a b c, S.relBool shRFact ![a, b] = true → ¬S.relBool shSFact ![c] = true) ∧
    ∀ c d, S.relBool shSFact ![c] = true → S.relBool shSFact ![d] = true → c = d)

/-- The distinguished fact: the first tuple marked by `rFact`, or else the first element marked
by `sFact`. -/
def factD : Option Problem.Fact :=
  match (List.finRange S.card ×ˢ List.finRange S.card).find?
      (fun x => S.relBool shRFact ![x.1, x.2]) with
  | some x => some (.R (valD S x.1) (valD S x.2))
  | none => ((List.finRange S.card).find? (fun c => S.relBool shSFact ![c])).map
      (fun c => .S (valD S c))

/-- **The decoder**: on a well-formed presentation, the instance whose endogenous, exogenous and
distinguished facts are those marked by the presentation; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if wfD S then (factD S).map fun f => ⟨factsD S shREndo shSEndo, factsD S shRExo shSExo, f⟩
  else none

private theorem wfD_iff : wfD S = true ↔ WF (Fin S.card) :=
  decide_eq_true_iff

private theorem bin_eq (b : Fin S.card → Bool) : bin (fun p => b p = true) = binD S b := by
  rw [bin, binNum, binD,
    show {p : Fin S.card | True ∧ b p = true} = ↑(Finset.univ.filter fun p => b p = true) by
      ext p; simp,
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bitRank, show {p' : Fin S.card | True ∧ SHLe p' p ∧ p' ≠ p}
      = ↑(Finset.univ.filter fun p' => leD S p' p = true ∧ p' ≠ p) by ext p'; rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]; simp [SHLe, leD],
    Set.ncard_coe_finset]

private theorem val_eqD (c : Fin S.card) : val c = valD S c := by
  unfold val valD
  rw [← bin_eq, ← bin_eq]
  by_cases h : S.relBool shNeg ![c] = true
  · rw [ite_eq_left (show SHNeg c from h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (show ¬SHNeg c from h), ite_eq_right h]
    rfl

private theorem factsOf_D (r : Spec.shap.Relations 2) (s : Spec.shap.Relations 1) :
    factsOf (Fin S.card) r s = ↑(factsD S r s) := by
  ext f
  simp only [factsOf, factsD, val_eqD, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_image,
    Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_union, Set.mem_image,
    Set.mem_ofPred_eq, Prod.exists]
  refine or_congr ⟨fun ⟨a, b, h, hf⟩ => ⟨a, b, h, hf.symm⟩, fun ⟨a, b, h, hf⟩ => ⟨a, b, h, hf.symm⟩⟩
    ⟨fun ⟨b, h, hf⟩ => ⟨b, h, hf.symm⟩, fun ⟨b, h, hf⟩ => ⟨b, h, hf.symm⟩⟩

private theorem factsOf_factD (hwf : WF (Fin S.card)) {f : Problem.Fact}
    (hf : factD S = some f) : factsOf (Fin S.card) shRFact shSFact = {f} := by
  obtain ⟨-, -, -, huR, hRS, huS⟩ := hwf
  unfold factD at hf
  split at hf
  · rename_i x hx
    have hxR : SHRFact x.1 x.2 :=
      List.find?_some (p := fun x : Fin S.card × Fin S.card => S.relBool shRFact ![x.1, x.2]) hx
    cases hf
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro (⟨a, b, h, rfl⟩ | ⟨c, h, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := huR a b x.1 x.2 h hxR
        rw [val_eqD, val_eqD]
      · exact absurd h (hRS _ _ c hxR)
    · rintro rfl
      exact Or.inl ⟨x.1, x.2, hxR, by rw [val_eqD, val_eqD]⟩
  · rename_i hx
    have hnoR : ∀ a b : Fin S.card, ¬SHRFact a b := fun a b h =>
      List.find?_eq_none.mp hx (a, b) (List.pair_mem_product.mpr
        ⟨List.mem_finRange a, List.mem_finRange b⟩) h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hcS : SHSFact c := List.find?_some (p := fun c : Fin S.card => S.relBool shSFact ![c]) hc
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro (⟨a, b, h, rfl⟩ | ⟨d, h, rfl⟩)
      · exact absurd h (hnoR a b)
      · rw [huS d c h hcS, val_eqD]
    · rintro rfl
      exact Or.inr ⟨c, hcS, by rw [val_eqD]⟩

private theorem factD_isSome (hwf : WF (Fin S.card)) : (factD S).isSome := by
  obtain ⟨-, -, hex, -, -, -⟩ := hwf
  unfold factD
  split
  · rfl
  · rename_i hx
    have hnoR : ∀ a b : Fin S.card, ¬SHRFact a b := fun a b h =>
      List.find?_eq_none.mp hx (a, b) (List.pair_mem_product.mpr
        ⟨List.mem_finRange a, List.mem_finRange b⟩) h
    obtain ⟨a, b, h⟩ | ⟨c, hc⟩ := hex
    · exact absurd h (hnoR a b)
    · rw [Option.isSome_map]
      rcases hS : (List.finRange S.card).find? (fun c => S.relBool shSFact ![c]) with _ | d
      · exact absurd hc (List.find?_eq_none.mp hS c (List.mem_finRange c))
      · rfl

end Decoder

/-- **The decoding**: every well-formed presented structure decodes to an instance whose
`Problem.count q` is the count of the structure. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split at hi
    · rename_i hw
      have hwf := (wfD_iff S).mp hw
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact (problem_eq q _ _ _ f (factsOf_D S _ _) (factsOf_D S _ _)
        (factsOf_factD S hwf hf)).symm
    · cases hi
  total S _ hW := by
    have hwf : WF (Fin S.card) := (realize_wfSentence q _).mp hW
    unfold decode
    rw [ite_eq_left ((wfD_iff S).mpr hwf), Option.isSome_map]
    exact factD_isSome S hwf

end Spec

/-- **Lemma 5.4**, hardness: for every aggregate query `q` of the statement, the problem of
computing (the natural number encoding) the Shapley value of a fact, restricted to the
well-formed structures, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
