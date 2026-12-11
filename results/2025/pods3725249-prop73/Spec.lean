import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class

/-!
# `SVC_q^R` as a counting problem on finite structures

An instance `(Dn, Dx, α)` of `SVC_q^R` (see `Problem.lean`) is encoded as a finite structure
with three sorts of elements:

* one *fact element* for each distinct fact of `Dn ∪ Dx ∪ {α}`, carrying the flags `endo`,
  `exo` and `alpha` (`f ∈ Dn`, `f ∈ Dx`, `f = α`);
* one *number element* for each distinct natural number used as a relation name or as a
  constant in these facts;
* `P` *position elements*, linearly ordered by `less`, where `P` is the maximum of the arities
  of the facts and of the binary lengths of the numbers.

The rank of a position is the number of positions before it. Numbers are written in binary over
the positions (`bit x p`: the binary digit of weight `2 ^ rank p` of the number `x` is `1`);
`rel f x` says that the relation name of the fact `f` is the number `x`, and `arg f p x` that the
argument of `f` of index `rank p` is the number `x`.

The counting problem reads an instance off any finite structure of the vocabulary (by sums over
the universe, so that the reading is isomorphism-invariant) and returns `Problem.count q` of it.
The well-formedness sentence lists the conditions that make a structure, up to isomorphism, the
encoding of an instance; the encodings satisfy it (`Spec.wf_enc`).
-/

namespace FirstOrder.Language

/-- The relational vocabulary of encoded `SVC_q^R` instances: three sorts (facts, numbers,
positions), three flags on facts, a linear order on positions, the binary digits of numbers, the
relation name of each fact and the arguments of each fact. -/
fo_language shapleyDb with sdb where
  /-- `fact x`: `x` is a fact element. -/
  fact : 1
  /-- `num x`: `x` is a number element. -/
  num : 1
  /-- `pos x`: `x` is a position element. -/
  pos : 1
  /-- `endo f`: the fact `f` belongs to `Dn`. -/
  endo : 1
  /-- `exo f`: the fact `f` belongs to `Dx`. -/
  exo : 1
  /-- `alpha f`: the fact `f` is `α`. -/
  alpha : 1
  /-- `less p p'`: the position `p` comes before the position `p'`. -/
  less : 2
  /-- `bit x p`: the binary digit of weight `2 ^ (rank of p)` of the number `x` is `1`. -/
  bit : 2
  /-- `rel f x`: the relation name of the fact `f` is the number `x`. -/
  rel : 2
  /-- `arg f p x`: the argument of the fact `f` at index `rank of p` is the number `x`. -/
  arg : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the encoded instances. It does not depend on the query. -/
abbrev L (_q : Problem.Param) : Language := Language.shapleyDb

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.shapleyDb.IsRelational

/-! ## The encoding -/

/-- The facts of an instance: `Dn ∪ Dx ∪ {α}`. -/
def allFacts (I : Problem.Instance) : Finset Problem.Fact :=
  insert I.alpha (I.endo ∪ I.exo)

/-- The numbers of an instance: relation names and constants of its facts. -/
def allNums (I : Problem.Instance) : Finset ℕ :=
  (allFacts I).biUnion fun f => insert f.rel f.args.toFinset

/-- The number of positions of an encoded instance: the largest arity of a fact and the largest
binary length of a number. -/
def numPos (I : Problem.Instance) : ℕ :=
  max ((allFacts I).sup fun f => f.args.length) ((allNums I).sup fun n => (Nat.digits 2 n).length)

/-- The universe of an encoded instance: fact elements, number elements, positions. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {f // f ∈ allFacts I} ⊕ {n // n ∈ allNums I} ⊕ Fin (numPos I)

/-- The encoder: the relations of the encoded instance, as computations. -/
def relBool (I : Problem.Instance) :
    ∀ {n}, Language.shapleyDb.Relations n → (Fin n → Univ I) → Bool
  | _, .fact => fun x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .num => fun x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .pos => fun x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .endo => fun x => match x 0 with
    | .inl f => decide (f.1 ∈ I.endo)
    | _ => false
  | _, .exo => fun x => match x 0 with
    | .inl f => decide (f.1 ∈ I.exo)
    | _ => false
  | _, .alpha => fun x => match x 0 with
    | .inl f => decide (f.1 = I.alpha)
    | _ => false
  | _, .less => fun x => match x 0, x 1 with
    | .inr (.inr i), .inr (.inr j) => decide (i < j)
    | _, _ => false
  | _, .bit => fun x => match x 0, x 1 with
    | .inr (.inl m), .inr (.inr i) => m.1.testBit i.1
    | _, _ => false
  | _, .rel => fun x => match x 0, x 1 with
    | .inl f, .inr (.inl m) => decide (f.1.rel = m.1)
    | _, _ => false
  | _, .arg => fun x => match x 0, x 1, x 2 with
    | .inl f, .inr (.inr i), .inr (.inl m) => decide (f.1.args[i.1]? = some m.1)
    | _, _, _ => false

/-! ### Size bounds -/

theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n := le_max_left _ _

theorem digits_le_bitLength (n : ℕ) : (Nat.digits 2 n).length ≤ Problem.bitLength n :=
  le_max_right _ _

/-- The numbers of a fact: its relation name and its constants. -/
def factNums (f : Problem.Fact) : Finset ℕ := insert f.rel f.args.toFinset

theorem length_le_sum_bitLength (l : List ℕ) : l.length ≤ (l.map Problem.bitLength).sum := by
  have := List.length_le_sum_of_one_le (l.map Problem.bitLength)
    (by simp only [List.mem_map]; rintro _ ⟨n, -, rfl⟩; exact one_le_bitLength n)
  simpa using this

theorem two_add_length_le_size (f : Problem.Fact) : 2 + f.args.length ≤ f.size := by
  have h1 := one_le_bitLength f.rel
  have h2 := length_le_sum_bitLength f.args
  unfold Problem.Fact.size; omega

theorem digits_le_size (f : Problem.Fact) {n : ℕ} (hn : n ∈ factNums f) :
    (Nat.digits 2 n).length ≤ f.size := by
  unfold Problem.Fact.size
  rcases Finset.mem_insert.mp hn with rfl | hn
  · have := digits_le_bitLength f.rel; omega
  · have h1 : Problem.bitLength n ≤ (f.args.map Problem.bitLength).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨n, List.mem_toFinset.mp hn, rfl⟩)
    have := digits_le_bitLength n; omega

theorem sum_insert_le' {s : Finset Problem.Fact} (a : Problem.Fact) (g : Problem.Fact → ℕ) :
    ∑ x ∈ insert a s, g x ≤ g a + ∑ x ∈ s, g x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]

theorem sum_allFacts_le (I : Problem.Instance) (g : Problem.Fact → ℕ) :
    ∑ f ∈ allFacts I, g f ≤ ∑ f ∈ I.endo, g f + ∑ f ∈ I.exo, g f + g I.alpha := by
  have h1 := sum_insert_le' (s := I.endo ∪ I.exo) I.alpha g
  have h2 := Finset.sum_union_inter (s₁ := I.endo) (s₂ := I.exo) (f := g)
  unfold allFacts; omega

theorem sum_size_allFacts_le (I : Problem.Instance) :
    ∑ f ∈ allFacts I, f.size ≤ Problem.size I := by
  have := sum_allFacts_le I Problem.Fact.size
  unfold Problem.size; omega

theorem mem_allNums {I : Problem.Instance} {n : ℕ} :
    n ∈ allNums I ↔ ∃ f ∈ allFacts I, n ∈ factNums f := by
  simp [allNums, factNums]

theorem card_univ (I : Problem.Instance) :
    Fintype.card (Univ I) = (allFacts I).card + (allNums I).card + numPos I := by
  simp [Univ, Fintype.card_sum]; omega

theorem size_le_of_mem {I : Problem.Instance} {f : Problem.Fact} (hf : f ∈ allFacts I) :
    f.size ≤ Problem.size I :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (sum_size_allFacts_le I)

theorem card_univ_le (I : Problem.Instance) :
    Fintype.card (Univ I) ≤ 3 * (Problem.size I + 1) := by
  rw [card_univ]
  have hF : (allFacts I).card ≤ Problem.size I := by
    have h := Finset.card_nsmul_le_sum (allFacts I) Problem.Fact.size 1
      (fun f _ => by have := two_add_length_le_size f; omega)
    simp only [smul_eq_mul, mul_one] at h
    exact h.trans (sum_size_allFacts_le I)
  have hN : (allNums I).card ≤ Problem.size I := by
    have h1 : (allNums I).card ≤ ∑ f ∈ allFacts I, (factNums f).card :=
      Finset.card_biUnion_le
    have h2 : ∑ f ∈ allFacts I, (factNums f).card ≤ ∑ f ∈ allFacts I, f.size :=
      Finset.sum_le_sum fun f _ => by
        have := Finset.card_insert_le f.rel f.args.toFinset
        have := List.toFinset_card_le f.args
        have := two_add_length_le_size f
        unfold factNums; omega
    have := sum_size_allFacts_le I
    omega
  have hP : numPos I ≤ Problem.size I := by
    unfold numPos
    refine max_le (Finset.sup_le fun f hf => ?_) (Finset.sup_le fun n hn => ?_)
    · have := two_add_length_le_size f; have := size_le_of_mem hf; omega
    · obtain ⟨f, hf, hn⟩ := mem_allNums.mp hn
      exact (digits_le_size f hn).trans (size_le_of_mem hf)
  omega

theorem length_le_numPos {I : Problem.Instance} {f : Problem.Fact} (hf : f ∈ allFacts I) :
    f.args.length ≤ numPos I :=
  le_max_of_le_left (Finset.le_sup (f := fun f : Problem.Fact => f.args.length) hf)

theorem digits_le_numPos {I : Problem.Instance} {n : ℕ} (hn : n ∈ allNums I) :
    (Nat.digits 2 n).length ≤ numPos I :=
  le_max_of_le_right (Finset.le_sup (f := fun n => (Nat.digits 2 n).length) hn)

theorem fact_size_le {I : Problem.Instance} {f : Problem.Fact} (hf : f ∈ allFacts I) :
    f.size ≤ 2 * (Fintype.card (Univ I) + 1) ^ 2 := by
  have hc : numPos I ≤ Fintype.card (Univ I) := by rw [card_univ]; omega
  generalize Fintype.card (Univ I) = c at hc ⊢
  have hb : ∀ n ∈ factNums f, Problem.bitLength n ≤ c + 1 := fun n hn => by
    have := digits_le_numPos (mem_allNums.mpr ⟨f, hf, hn⟩)
    unfold Problem.bitLength; omega
  have hlen := length_le_numPos hf
  have hsum : (f.args.map Problem.bitLength).sum ≤ f.args.length * (c + 1) := by
    have := List.sum_le_length_nsmul (f.args.map Problem.bitLength) (c + 1) (by
      simp only [List.mem_map]
      rintro _ ⟨n, hn, rfl⟩
      exact hb n (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hn)))
    simpa using this
  have hrel := hb f.rel (Finset.mem_insert_self _ _)
  have h3 : f.args.length * (c + 1) ≤ c * (c + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold Problem.Fact.size
  nlinarith

theorem size_le_card (I : Problem.Instance) :
    Problem.size I ≤ 4 * (Fintype.card (Univ I) + 1) ^ 3 := by
  have hF : (allFacts I).card ≤ Fintype.card (Univ I) := by rw [card_univ]; omega
  have hfs : ∀ f ∈ allFacts I, f.size ≤ 2 * (Fintype.card (Univ I) + 1) ^ 2 :=
    fun f hf => fact_size_le hf
  generalize Fintype.card (Univ I) = c at hF hfs ⊢
  have hsub1 : I.endo ⊆ allFacts I := fun f hf =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hf)
  have hsub2 : I.exo ⊆ allFacts I := fun f hf =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hf)
  have h1 := Finset.sum_le_card_nsmul I.endo Problem.Fact.size (2 * (c + 1) ^ 2)
    (fun f hf => hfs f (hsub1 hf))
  have h2 := Finset.sum_le_card_nsmul I.exo Problem.Fact.size (2 * (c + 1) ^ 2)
    (fun f hf => hfs f (hsub2 hf))
  have h3 := hfs I.alpha (Finset.mem_insert_self I.alpha _)
  have hc1 := (Finset.card_le_card hsub1).trans hF
  have hc2 := (Finset.card_le_card hsub2).trans hF
  simp only [smul_eq_mul] at h1 h2
  unfold Problem.size
  have : (I.endo.card + I.exo.card + 1) * (2 * (c + 1) ^ 2) ≤ (2 * c + 1) * (2 * (c + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- The encoding of `SVC_q^R` instances; the declared size is `Problem.size`. -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [Nat.card_eq_fintype_card]; exact card_univ_le I
  le_card := ⟨4, 3, fun I => by rw [Nat.card_eq_fintype_card]; exact size_le_card I⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Reading an instance off a finite structure -/

/-- A relation table on a type: the relations of a structure of the vocabulary, as booleans. -/
abbrev RelTab (A : Type) : Type :=
  ∀ {n}, Language.shapleyDb.Relations n → (Fin n → A) → Bool

section Read

variable {A : Type} [Fintype A] (rb : RelTab A)

/-- The rank of a position: the number of positions before it. -/
def rank (p : A) : ℕ :=
  (Finset.univ.filter fun p' => rb sdbPos ![p'] && rb sdbLess ![p', p]).card

/-- The number written in binary by an element: the sum of `2 ^ rank p` over the positions `p`
whose bit is set. -/
def numVal (x : A) : ℕ :=
  ∑ p, if rb sdbPos ![p] && rb sdbBit ![x, p] then 2 ^ rank rb p else 0

/-- The relation name of a fact element: the value of its `rel` number. -/
def relVal (f : A) : ℕ :=
  ∑ x, if rb sdbRel ![f, x] then numVal rb x else 0

/-- Whether the fact element `f` has an argument at the position `p`. -/
def hasArg (f p : A) : Bool :=
  decide (∃ x, rb sdbArg ![f, p, x] = true)

/-- The arity of a fact element: the number of positions at which it has an argument. -/
def arity (f : A) : ℕ :=
  (Finset.univ.filter fun p => rb sdbPos ![p] && hasArg rb f p).card

/-- The argument of index `i` of a fact element: the value of the number it has as argument at
the position of rank `i`. -/
def argVal (f : A) (i : ℕ) : ℕ :=
  ∑ p, ∑ x, if rb sdbPos ![p] && decide (rank rb p = i) && rb sdbArg ![f, p, x] then
    numVal rb x else 0

/-- The fact represented by a fact element. -/
def factOf (f : A) : Problem.Fact :=
  ⟨relVal rb f, (List.range (arity rb f)).map (argVal rb f)⟩

/-- The facts represented by the fact elements carrying a flag. -/
def flagged (R : Language.shapleyDb.Relations 1) : Finset Problem.Fact :=
  (Finset.univ.filter fun f => rb sdbFact ![f] && rb R ![f]).image (factOf rb)

end Read

/-- The count of `Dn`, `Dx` and the set of candidates for `α`: `Problem.count q (Dn, Dx, α)` when
there is exactly one candidate `α`, and `0` otherwise (a structure flagging no fact, or several
distinct facts, as `α` represents no instance). -/
def countOf (q : Problem.Param) (endo exo alphas : Finset Problem.Fact) : ℕ :=
  if alphas.card = 1 then ∑ a ∈ alphas, Problem.count q ⟨endo, exo, a⟩ else 0

/-- The count read off a finite structure given by a relation table. -/
def readCount (q : Problem.Param) (A : Type) [Fintype A] (rb : RelTab A) : ℕ :=
  countOf q (flagged rb sdbEndo) (flagged rb sdbExo) (flagged rb sdbAlpha)

/-! ### Invariance of the reading under bijections -/

section Invariance

variable {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (ra : RelTab A) (rbB : RelTab B)
  (h : ∀ {n} (R : Language.shapleyDb.Relations n) (x : Fin n → A), rbB R (e ∘ x) = ra R x)

include h

omit [Fintype A] [Fintype B] in
theorem tab1 (R : Language.shapleyDb.Relations 1) (a : A) : rbB R ![e a] = ra R ![a] := by
  rw [← h]; congr 1; funext i; fin_cases i; rfl

omit [Fintype A] [Fintype B] in
theorem tab2 (R : Language.shapleyDb.Relations 2) (a b : A) :
    rbB R ![e a, e b] = ra R ![a, b] := by
  rw [← h]; congr 1; funext i; fin_cases i <;> rfl

omit [Fintype A] [Fintype B] in
theorem tab3 (R : Language.shapleyDb.Relations 3) (a b c : A) :
    rbB R ![e a, e b, e c] = ra R ![a, b, c] := by
  rw [← h]; congr 1; funext i; fin_cases i <;> rfl

theorem rank_equiv (p : A) : rank rbB (e p) = rank ra p := by
  unfold rank
  simp only [Finset.card_filter]
  rw [← e.sum_comp]
  simp only [tab1 e ra rbB h, tab2 e ra rbB h]

theorem numVal_equiv (x : A) : numVal rbB (e x) = numVal ra x := by
  unfold numVal
  rw [← e.sum_comp]
  simp only [tab1 e ra rbB h, tab2 e ra rbB h, rank_equiv e ra rbB h]

theorem relVal_equiv (f : A) : relVal rbB (e f) = relVal ra f := by
  unfold relVal
  rw [← e.sum_comp]
  simp only [tab2 e ra rbB h, numVal_equiv e ra rbB h]

theorem hasArg_equiv (f p : A) : hasArg rbB (e f) (e p) = hasArg ra f p := by
  unfold hasArg
  congr 1
  rw [← e.exists_congr_right]
  simp only [tab3 e ra rbB h]

theorem arity_equiv (f : A) : arity rbB (e f) = arity ra f := by
  unfold arity
  simp only [Finset.card_filter]
  rw [← e.sum_comp]
  simp only [tab1 e ra rbB h, hasArg_equiv e ra rbB h]

theorem argVal_equiv (f : A) (i : ℕ) : argVal rbB (e f) i = argVal ra f i := by
  unfold argVal
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e.sum_comp]
  simp only [tab1 e ra rbB h, tab3 e ra rbB h, rank_equiv e ra rbB h, numVal_equiv e ra rbB h]

theorem factOf_equiv (f : A) : factOf rbB (e f) = factOf ra f := by
  unfold factOf
  rw [relVal_equiv e ra rbB h, arity_equiv e ra rbB h]
  congr 1
  exact List.map_congr_left fun i _ => argVal_equiv e ra rbB h f i

theorem flagged_equiv (R : Language.shapleyDb.Relations 1) : flagged rbB R = flagged ra R := by
  ext a
  simp only [flagged, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · rw [← tab1 e ra rbB h, ← tab1 e ra rbB h]; simpa using hy
    · rw [← factOf_equiv e ra rbB h]; simp
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, by rw [tab1 e ra rbB h, tab1 e ra rbB h]; exact hx, factOf_equiv e ra rbB h x⟩

theorem readCount_equiv (q : Problem.Param) : readCount q B rbB = readCount q A ra := by
  simp only [readCount, flagged_equiv e ra rbB h]

end Invariance

theorem readCount_fintype_irrel (q : Problem.Param) (A : Type) (i₁ i₂ : Fintype A)
    (rb : RelTab A) : @readCount q A i₁ rb = @readCount q A i₂ rb := by
  cases Subsingleton.elim i₁ i₂; rfl

/-- The relation table of a structure (decided classically). -/
noncomputable def classicalTab (A : Type) [Language.shapleyDb.Structure A] : RelTab A :=
  fun R x => @decide (RelMap R x) (Classical.propDecidable _)

open Classical in
/-- The counting problem `SVC_q^R` on finite structures: `Problem.count q` of the instance read
off the structure (`readCount`), and `0` on infinite structures. On a well-formed structure, the
instance read off is the one it encodes. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count := fun A _ =>
    if h : Finite A then @readCount q A (Fintype.ofFinite A) (classicalTab A) else 0
  iso_invariant := fun {A B} _ _ e => by
    by_cases hA : Finite A
    · have hB : Finite B := Finite.of_equiv A e.toEquiv
      simp only [hA, hB, ↓reduceDIte]
      let := Fintype.ofFinite A
      let := Fintype.ofFinite B
      refine (readCount_equiv e.toEquiv (classicalTab A) (classicalTab B) (fun R x => ?_) q).symm
      simp only [classicalTab, decide_eq_decide]
      exact e.map_rel R x
    · have hB : ¬ Finite B := fun hB => hA (Finite.of_equiv B e.toEquiv.symm)
      simp only [hA, hB, ↓reduceDIte]

open Classical in
theorem problem_fin (q : Problem.Param) (A : Type) [Language.shapleyDb.Structure A] [Fintype A]
    (rb : RelTab A) (hrb : ∀ {n} (R : Language.shapleyDb.Relations n) (x : Fin n → A),
      RelMap R x ↔ rb R x = true) :
    problem q A = readCount q A rb := by
  change (if h : Finite A then _ else 0) = _
  simp only [Finite.of_fintype A, ↓reduceDIte]
  rw [readCount_fintype_irrel q A _ ‹Fintype A›]
  congr 1
  funext n R x
  simp only [classicalTab, hrb]
  cases rb R x <;> simp

/-! ## Well-formedness -/

theorem realize_vec3 {M : Type} [Language.shapleyDb.Structure M] {β : Type} (v : β → M)
    (a b c : β) :
    (fun i => Term.realize v (![Term.var a, Term.var b, Term.var c] i :
      Language.shapleyDb.Term β)) = ![v a, v b, v c] := by
  funext i; fin_cases i <;> rfl

/-- The well-formedness sentence: the structure is (up to isomorphism) the encoding of an
instance. The sorts partition the universe; the flags are exactly on the facts; exactly one
element is flagged `alpha`; `less` is a strict linear order on the positions; `bit`, `rel` and
`arg` are well sorted; every fact has exactly one relation name; every fact has at most one
argument at each position, and its argument positions are downward closed; every number is used
by a fact; distinct numbers have distinct bits; distinct facts differ in their relation name or in
an argument; every position is at or below a position used by a bit or an argument. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  fo% (∀ x, (sdbFact(x) ∨ sdbNum(x) ∨ sdbPos(x)) ∧ ¬ (sdbFact(x) ∧ sdbNum(x)) ∧
      ¬ (sdbFact(x) ∧ sdbPos(x)) ∧ ¬ (sdbNum(x) ∧ sdbPos(x))) ∧
    (∀ x, (sdbEndo(x) ∨ sdbExo(x) ∨ sdbAlpha(x)) ↔ sdbFact(x)) ∧
    (∃ x, sdbAlpha(x)) ∧
    (∀ x y, sdbAlpha(x) ∧ sdbAlpha(y) → x ≐ y) ∧
    (∀ x y, sdbLess(x, y) → sdbPos(x) ∧ sdbPos(y)) ∧
    (∀ x, ¬ sdbLess(x, x)) ∧
    (∀ x y z, sdbLess(x, y) ∧ sdbLess(y, z) → sdbLess(x, z)) ∧
    (∀ x y, sdbPos(x) ∧ sdbPos(y) → sdbLess(x, y) ∨ x ≐ y ∨ sdbLess(y, x)) ∧
    (∀ x p, sdbBit(x, p) → sdbNum(x) ∧ sdbPos(p)) ∧
    (∀ f x, sdbRel(f, x) → sdbFact(f) ∧ sdbNum(x)) ∧
    (∀ f, sdbFact(f) → ∃ x, sdbRel(f, x)) ∧
    (∀ f x y, sdbRel(f, x) ∧ sdbRel(f, y) → x ≐ y) ∧
    (∀ f p x, sdbArg(f, p, x) → sdbFact(f) ∧ sdbPos(p) ∧ sdbNum(x)) ∧
    (∀ f p x y, sdbArg(f, p, x) ∧ sdbArg(f, p, y) → x ≐ y) ∧
    (∀ f p x p', sdbArg(f, p, x) ∧ sdbLess(p', p) → ∃ y, sdbArg(f, p', y)) ∧
    (∀ x, sdbNum(x) → ∃ f, sdbRel(f, x) ∨ ∃ p, sdbArg(f, p, x)) ∧
    (∀ x y, sdbNum(x) ∧ sdbNum(y) ∧ (∀ p, sdbBit(x, p) ↔ sdbBit(y, p)) → x ≐ y) ∧
    (∀ f g, sdbFact(f) ∧ sdbFact(g) ∧ (∀ x, sdbRel(f, x) ↔ sdbRel(g, x)) ∧
      (∀ p x, sdbArg(f, p, x) ↔ sdbArg(g, p, x)) → f ≐ g) ∧
    (∀ p, sdbPos(p) → ∃ p', (p' ≐ p ∨ sdbLess(p, p')) ∧
      ((∃ x, sdbBit(x, p')) ∨ ∃ f x, sdbArg(f, p', x)))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section WF

variable {A : Type} [Language.shapleyDb.Structure A]

/-- The well-formedness conditions of `wfSentence`, as a proposition. -/
def WF (A : Type) [Language.shapleyDb.Structure A] : Prop :=
  (∀ x : A, (RelMap sdbFact ![x] ∨ RelMap sdbNum ![x] ∨ RelMap sdbPos ![x]) ∧
      ¬ (RelMap sdbFact ![x] ∧ RelMap sdbNum ![x]) ∧ ¬ (RelMap sdbFact ![x] ∧ RelMap sdbPos ![x]) ∧
      ¬ (RelMap sdbNum ![x] ∧ RelMap sdbPos ![x])) ∧
    (∀ x : A, (RelMap sdbEndo ![x] ∨ RelMap sdbExo ![x] ∨ RelMap sdbAlpha ![x]) ↔
      RelMap sdbFact ![x]) ∧
    (∃ x : A, RelMap sdbAlpha ![x]) ∧
    (∀ x y : A, RelMap sdbAlpha ![x] ∧ RelMap sdbAlpha ![y] → x = y) ∧
    (∀ x y : A, RelMap sdbLess ![x, y] → RelMap sdbPos ![x] ∧ RelMap sdbPos ![y]) ∧
    (∀ x : A, ¬ RelMap sdbLess ![x, x]) ∧
    (∀ x y z : A, RelMap sdbLess ![x, y] ∧ RelMap sdbLess ![y, z] → RelMap sdbLess ![x, z]) ∧
    (∀ x y : A, RelMap sdbPos ![x] ∧ RelMap sdbPos ![y] →
      RelMap sdbLess ![x, y] ∨ x = y ∨ RelMap sdbLess ![y, x]) ∧
    (∀ x p : A, RelMap sdbBit ![x, p] → RelMap sdbNum ![x] ∧ RelMap sdbPos ![p]) ∧
    (∀ f x : A, RelMap sdbRel ![f, x] → RelMap sdbFact ![f] ∧ RelMap sdbNum ![x]) ∧
    (∀ f : A, RelMap sdbFact ![f] → ∃ x, RelMap sdbRel ![f, x]) ∧
    (∀ f x y : A, RelMap sdbRel ![f, x] ∧ RelMap sdbRel ![f, y] → x = y) ∧
    (∀ f p x : A, RelMap sdbArg ![f, p, x] →
      RelMap sdbFact ![f] ∧ RelMap sdbPos ![p] ∧ RelMap sdbNum ![x]) ∧
    (∀ f p x y : A, RelMap sdbArg ![f, p, x] ∧ RelMap sdbArg ![f, p, y] → x = y) ∧
    (∀ f p x p' : A, RelMap sdbArg ![f, p, x] ∧ RelMap sdbLess ![p', p] →
      ∃ y, RelMap sdbArg ![f, p', y]) ∧
    (∀ x : A, RelMap sdbNum ![x] → ∃ f, RelMap sdbRel ![f, x] ∨ ∃ p, RelMap sdbArg ![f, p, x]) ∧
    (∀ x y : A, RelMap sdbNum ![x] ∧ RelMap sdbNum ![y] ∧
      (∀ p, RelMap sdbBit ![x, p] ↔ RelMap sdbBit ![y, p]) → x = y) ∧
    (∀ f g : A, RelMap sdbFact ![f] ∧ RelMap sdbFact ![g] ∧
      (∀ x, RelMap sdbRel ![f, x] ↔ RelMap sdbRel ![g, x]) ∧
      (∀ p x, RelMap sdbArg ![f, p, x] ↔ RelMap sdbArg ![g, p, x]) → f = g) ∧
    (∀ p : A, RelMap sdbPos ![p] → ∃ p', (p' = p ∨ RelMap sdbLess ![p, p']) ∧
      ((∃ x, RelMap sdbBit ![x, p']) ∨ ∃ f x, RelMap sdbArg ![f, p', x]))

theorem cons_two {α : Type} {n : ℕ} (a b c : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c v)) : Fin (n + 3) → α) 2 = c := rfl

theorem cons_three {α : Type} {n : ℕ} (a b c d : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v))) : Fin (n + 4) → α) 3 = d := rfl

theorem realize_wfSentence (q : Problem.Param) : A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, WF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_rel, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, realize_vec3, cons_two, cons_three]

end WF

/-! ## The decoder -/

/-- The decoder: reads the instance off a presented structure, with `α` the fact of the first
element flagged `alpha`; `none` unless the facts flagged `alpha` are a single fact. -/
def dec (q : Problem.Param) (S : FinPresentation (L q)) : Option Problem.Instance :=
  let rb : RelTab (Fin S.card) := fun R x => S.relBool R x
  if (flagged rb sdbAlpha).card = 1 then
    ((List.finRange S.card).find? fun f => rb sdbFact ![f] && rb sdbAlpha ![f]).map fun a =>
      ⟨flagged rb sdbEndo, flagged rb sdbExo, factOf rb a⟩
  else none

theorem dec_sound (q : Problem.Param) (S : FinPresentation (L q)) (I : Problem.Instance)
    (hI : I ∈ dec q S) : Problem.count q I = problem q (Fin S.card) := by
  rw [problem_fin q (Fin S.card) (fun R x => S.relBool R x) (fun R x => Iff.rfl)]
  simp only [dec] at hI
  split_ifs at hI with hc
  swap
  · exact absurd hI (by simp)
  obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hI
  have hpa := List.find?_some ha
  have hmem : factOf (fun R x => S.relBool R x) a ∈
      flagged (fun R x => S.relBool R x) sdbAlpha :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
  rw [hb, Finset.mem_singleton] at hmem
  simp only [readCount, countOf, hb, Finset.card_singleton, ↓reduceIte, Finset.sum_singleton, hmem]

theorem dec_total (q : Problem.Param) (S : FinPresentation (L q)) (hW : wellFormed q (Fin S.card)) :
    (dec q S).isSome := by
  have hwf : WF (Fin S.card) := (realize_wfSentence q).mp hW
  obtain ⟨-, hflag, ⟨a, ha⟩, huniq, -⟩ := hwf
  have hfa : RelMap sdbFact ![a] := (hflag a).mp (Or.inr (Or.inr ha))
  have hset : (Finset.univ.filter fun f : Fin S.card =>
      S.relBool sdbFact ![f] && S.relBool sdbAlpha ![f]) = {a} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Bool.and_eq_true]
    exact ⟨fun hf => huniq f a ⟨hf.2, ha⟩, fun hf => hf ▸ ⟨hfa, ha⟩⟩
  have hc : (flagged (fun R x => S.relBool R x) sdbAlpha).card = 1 := by
    simp only [flagged, hset, Finset.image_singleton, Finset.card_singleton]
  simp only [dec, hc, ↓reduceIte, Option.isSome_map]
  exact List.find?_isSome.mpr ⟨a, List.mem_finRange a, by simp only [Bool.and_eq_true]; exact ⟨hfa, ha⟩⟩

/-- The decoding of presented structures into instances. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := dec q
  sound := dec_sound q
  total := fun S _ hW => dec_total q S hW

/-! ## Reading an encoded instance -/

theorem sum_testBit : ∀ (P n : ℕ), n < 2 ^ P →
    ∑ j : Fin P, (if n.testBit j then 2 ^ (j : ℕ) else 0) = n
  | 0, n, h => by simp at h; simp [h]
  | P + 1, n, h => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ, pow_succ, pow_zero]
    have ih := sum_testBit P (n / 2) (by rw [pow_succ'] at h; exact Nat.div_lt_of_lt_mul h)
    have : ∑ j : Fin P, (if (n / 2).testBit j then 2 ^ (j : ℕ) * 2 else 0) =
        2 * ∑ j : Fin P, (if (n / 2).testBit j then 2 ^ (j : ℕ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this, ih, Nat.testBit_zero]
    clear h ih this
    split_ifs with h0 <;> simp only [decide_eq_true_eq] at h0 <;> omega

section Enc

variable (I : Problem.Instance)

/-- The relation table of the encoding of `I`. -/
abbrev encTab : RelTab (Univ I) := fun R x => relBool I R x

theorem lt_two_pow {m : ℕ} (hm : m ∈ allNums I) : m < 2 ^ numPos I :=
  (Nat.lt_base_pow_length_digits (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (digits_le_numPos hm))

theorem rank_enc (i : Fin (numPos I)) : rank (encTab I) (.inr (.inr i)) = i := by
  rw [rank, Finset.card_filter]
  simp only [encTab, Fintype.sum_sum_type, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add,
    decide_eq_true_eq]
  rw [Finset.sum_boole, ← Fin.card_Iio i]
  congr 2
  ext j; simp

theorem numVal_enc (m : {n // n ∈ allNums I}) : numVal (encTab I) (.inr (.inl m)) = m.1 := by
  simp only [numVal, encTab, Fintype.sum_sum_type, relBool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero, zero_add]
  simp only [rank_enc]
  exact sum_testBit _ _ (lt_two_pow I m.2)

theorem rel_mem {f : Problem.Fact} (hf : f ∈ allFacts I) : f.rel ∈ allNums I :=
  mem_allNums.mpr ⟨f, hf, Finset.mem_insert_self _ _⟩

theorem arg_mem {f : Problem.Fact} (hf : f ∈ allFacts I) {m : ℕ} (hm : m ∈ f.args) :
    m ∈ allNums I :=
  mem_allNums.mpr ⟨f, hf, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm)⟩

theorem relVal_enc (f : {f // f ∈ allFacts I}) : relVal (encTab I) (.inl f) = f.1.rel := by
  simp only [relVal, encTab, Fintype.sum_sum_type, relBool, Matrix.cons_val_zero,
    Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
    decide_eq_true_eq, numVal_enc]
  rw [Finset.sum_eq_single ⟨f.1.rel, rel_mem I f.2⟩]
  · simp
  · rintro ⟨m, hm⟩ _ hne
    split_ifs with h
    · exact absurd (Subtype.ext h.symm) hne
    · rfl
  · simp

theorem hasArg_enc (f : {f // f ∈ allFacts I}) (j : Fin (numPos I)) :
    hasArg (encTab I) (.inl f) (.inr (.inr j)) = decide ((j : ℕ) < f.1.args.length) := by
  simp only [hasArg, encTab, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  congr 1
  apply propext
  constructor
  · rintro ⟨x, hx⟩
    rcases x with x | x | x <;> simp at hx
    exact (List.getElem?_eq_some_iff.mp hx).1
  · intro hj
    exact ⟨.inr (.inl ⟨f.1.args[(j : ℕ)], arg_mem I f.2 (List.getElem_mem hj)⟩),
      by simp [List.getElem?_eq_getElem hj]⟩

theorem arity_enc (f : {f // f ∈ allFacts I}) : arity (encTab I) (.inl f) = f.1.args.length := by
  rw [arity, Finset.card_filter]
  simp only [Fintype.sum_sum_type, hasArg_enc]
  simp only [encTab, relBool, Matrix.cons_val_zero, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, decide_eq_true_eq]
  rw [Finset.sum_boole]
  have hl := length_le_numPos f.2
  have : (Finset.univ.filter fun j : Fin (numPos I) => (j : ℕ) < f.1.args.length) =
      (Finset.range f.1.args.length).attachFin (fun j hj => by
        simp only [Finset.mem_range] at hj; omega) := by
    ext j; simp
  rw [this, Finset.card_attachFin, Finset.card_range, Nat.cast_id]

theorem argVal_enc (f : {f // f ∈ allFacts I}) (i : ℕ) (hi : i < f.1.args.length) :
    argVal (encTab I) (.inl f) i = f.1.args[i] := by
  have hP : i < numPos I := hi.trans_le (length_le_numPos f.2)
  simp only [argVal, Fintype.sum_sum_type]
  simp only [encTab, relBool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Bool.false_and, Bool.true_and, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero, rank_enc,
    Bool.and_eq_true, decide_eq_true_eq, numVal_enc]
  rw [Finset.sum_eq_single ⟨i, hP⟩]
  · rw [Finset.sum_eq_single ⟨f.1.args[i], arg_mem I f.2 (List.getElem_mem hi)⟩]
    · simp [List.getElem?_eq_getElem hi]
    · rintro ⟨m, hm⟩ _ hne
      split_ifs with h
      · exfalso; apply hne; apply Subtype.ext
        simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at h
        exact h.2.symm
      · rfl
    · simp
  · rintro j _ hne
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h
    · exact absurd (Fin.ext h.1) hne
    · rfl
  · simp

theorem factOf_enc (f : {f // f ∈ allFacts I}) : factOf (encTab I) (.inl f) = f.1 := by
  obtain ⟨⟨r, args⟩, hf⟩ := f
  simp only [factOf, relVal_enc, arity_enc]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact argVal_enc I _ i h2

theorem flagged_enc (R : Language.shapleyDb.Relations 1) (P : Problem.Fact → Prop) [DecidablePred P]
    (hR : ∀ f : {f // f ∈ allFacts I}, relBool I R ![.inl f] = decide (P f.1)) :
    flagged (encTab I) R = (allFacts I).filter P := by
  ext a
  simp only [flagged, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases x with f | m | j
    · simp only [encTab, hR, Bool.and_eq_true, decide_eq_true_eq] at hx
      rw [factOf_enc]; exact ⟨f.2, hx.2⟩
    · simp [encTab, relBool] at hx
    · simp [encTab, relBool] at hx
  · rintro ⟨ha, hPa⟩
    refine ⟨.inl ⟨a, ha⟩, ?_, factOf_enc I _⟩
    simp only [encTab, hR, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, hPa⟩

theorem readCount_enc (q : Problem.Param) :
    readCount q (Univ I) (encTab I) = Problem.count q I := by
  have h1 : flagged (encTab I) sdbEndo = I.endo := by
    rw [flagged_enc I sdbEndo (· ∈ I.endo) (fun f => rfl)]
    ext f; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hf => Finset.mem_insert_of_mem (Finset.mem_union_left _ hf)
  have h2 : flagged (encTab I) sdbExo = I.exo := by
    rw [flagged_enc I sdbExo (· ∈ I.exo) (fun f => rfl)]
    ext f; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hf => Finset.mem_insert_of_mem (Finset.mem_union_right _ hf)
  have h3 : flagged (encTab I) sdbAlpha = {I.alpha} := by
    rw [flagged_enc I sdbAlpha (· = I.alpha) (fun f => rfl)]
    ext f; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_right_iff_imp]
    exact fun hf => hf ▸ Finset.mem_insert_self _ _
  simp only [readCount, countOf, h1, h2, h3, Finset.card_singleton, ↓reduceIte,
    Finset.sum_singleton]

theorem testBit_top {m k : ℕ} (hk : (Nat.digits 2 m).length = k + 1) : m.testBit k = true := by
  have hm : m ≠ 0 := by rintro rfl; simp at hk
  have h1 := Nat.base_pow_length_digits_le 2 m (by norm_num) hm
  have h2 : m < 2 ^ (k + 1) := hk ▸ Nat.lt_base_pow_length_digits (by norm_num)
  rw [hk, pow_succ] at h1
  rw [pow_succ] at h2
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
  rfl

theorem testBit_high {m : ℕ} (hm : m ∈ allNums I) {j : ℕ} (hj : numPos I ≤ j) :
    m.testBit j = false :=
  Nat.testBit_eq_false_of_lt ((lt_two_pow I hm).trans_le
    (Nat.pow_le_pow_right (by norm_num) hj))

theorem mem_allFacts_iff {f : Problem.Fact} :
    f ∈ allFacts I ↔ f ∈ I.endo ∨ f ∈ I.exo ∨ f = I.alpha := by
  simp only [allFacts, Finset.mem_insert, Finset.mem_union]; tauto

theorem top_used (j : Fin (numPos I)) : ∃ t : Fin (numPos I), j ≤ t ∧
    ((∃ m ∈ allNums I, m.testBit t = true) ∨ ∃ f ∈ allFacts I, (t : ℕ) < f.args.length) := by
  obtain ⟨k, hk⟩ : ∃ k, numPos I = k + 1 := ⟨numPos I - 1, by have := j.2; omega⟩
  refine ⟨⟨k, by omega⟩, by have := j.2; rw [Fin.le_def]; simp only; omega, ?_⟩
  have hne : (allFacts I).Nonempty := ⟨I.alpha, Finset.mem_insert_self _ _⟩
  unfold numPos at hk
  rcases le_total ((allFacts I).sup fun f => f.args.length)
      ((allNums I).sup fun n => (Nat.digits 2 n).length) with h | h
  · rw [max_eq_right h] at hk
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup (allNums I)
      ⟨I.alpha.rel, rel_mem I (Finset.mem_insert_self _ _)⟩ fun n => (Nat.digits 2 n).length
    exact Or.inl ⟨m, hm, testBit_top (hmeq ▸ hk)⟩
  · rw [max_eq_left h] at hk
    obtain ⟨f, hf, hfeq⟩ := Finset.exists_mem_eq_sup (allFacts I) hne fun f => f.args.length
    exact Or.inr ⟨f, hf, by simp only at hfeq ⊢; omega⟩

/-- The structure of the encoding of `I`, on `Univ I`. -/
@[instance_reducible]
def encStr : Language.shapleyDb.Structure (Univ I) where
  funMap f := isEmptyElim f
  RelMap R x := relBool I R x = true

set_option maxHeartbeats 1000000 in
/-- Encoded instances are well-formed. -/
theorem wf_enc : @WF (Univ I) (encStr I) := by
  let := encStr I
  have rm : ∀ {n} (R : Language.shapleyDb.Relations n) (x : Fin n → Univ I),
      RelMap R x ↔ relBool I R x = true := fun _ _ => Iff.rfl
  unfold WF
  simp only [rm]
  refine ⟨fun x => ?_, fun x => ?_, ⟨.inl ⟨I.alpha, Finset.mem_insert_self _ _⟩, by simp [relBool]⟩,
    fun x y => ?_, fun x y => ?_, fun x => ?_, fun x y z => ?_, fun x y => ?_, fun x p => ?_,
    fun f x => ?_, fun f => ?_, fun f x y => ?_, fun f p x => ?_, fun f p x y => ?_,
    fun f p x p' => ?_, fun x => ?_, fun x y => ?_, fun f g => ?_, fun p => ?_⟩
  · -- sorts
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> simp [relBool]
  · -- flags
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> simp [relBool]
    exact (mem_allFacts_iff I).mp hx
  · -- alpha unique
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> simp [relBool]
    rintro rfl rfl; rfl
  · -- less is on positions
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> simp [relBool]
  · -- less is irreflexive
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> simp [relBool]
  · -- less is transitive
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> rcases z with ⟨z, hz⟩ | ⟨z, hz⟩ | z <;> simp [relBool]
    exact fun h1 h2 => h1.trans h2
  · -- less is total
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> simp [relBool]
    exact lt_trichotomy x y
  · -- bit is well sorted
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | p <;> simp [relBool]
  · -- rel is well sorted
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> simp [relBool]
  · -- every fact has a relation name
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> simp [relBool]
    exact rel_mem I hf
  · -- the relation name is unique
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> simp [relBool]
    rintro rfl rfl; rfl
  · -- arg is well sorted
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | p <;> rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> simp [relBool]
  · -- arguments are unique
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | p <;> rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> simp [relBool]
    intro h1 h2; rw [h1] at h2; exact Option.some_injective _ h2
  · -- argument positions are downward closed
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | p <;> rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases p' with ⟨p', hp'⟩ | ⟨p', hp'⟩ | p' <;> simp [relBool]
    intro h hlt
    have hpl : (p : ℕ) < f.args.length := (List.getElem?_eq_some_iff.mp h).1
    have hp'l : (p' : ℕ) < f.args.length := lt_trans hlt hpl
    exact ⟨f.args[(p' : ℕ)], arg_mem I hf (List.getElem_mem _), List.getElem?_eq_getElem hp'l⟩
  · -- every number is used
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> simp [relBool]
    obtain ⟨f, hf, hn⟩ := mem_allNums.mp hx
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact ⟨f, hf, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hn)
      exact ⟨f, hf, Or.inr ⟨⟨i, hi.trans_le (length_le_numPos hf)⟩, List.getElem?_eq_getElem hi⟩⟩
  · -- numbers are determined by their bits
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ | x <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ | y <;> simp [relBool]
    intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < numPos I
    · exact h ⟨j, hj⟩
    · rw [testBit_high I hx (not_lt.mp hj), testBit_high I hy (not_lt.mp hj)]
  · -- facts are determined by their relation name and arguments
    rcases f with ⟨f, hf⟩ | ⟨f, hf⟩ | f <;> rcases g with ⟨g, hg⟩ | ⟨g, hg⟩ | g <;> simp [relBool]
    intro hr ha
    have hrel : f.rel = g.rel := ((hr f.rel (rel_mem I hf)).mp rfl).symm
    have hargs : f.args = g.args := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < numPos I
      · cases hfi : f.args[i]? with
        | some m =>
          exact ((ha ⟨i, hi⟩ m (arg_mem I hf (List.mem_of_getElem? hfi))).mp hfi).symm
        | none =>
          cases hgi : g.args[i]? with
          | none => rfl
          | some m =>
            have := (ha ⟨i, hi⟩ m (arg_mem I hg (List.mem_of_getElem? hgi))).mpr hgi
            rw [hfi] at this; exact absurd this (by simp)
      · rw [List.getElem?_eq_none ((length_le_numPos hf).trans (not_lt.mp hi)),
          List.getElem?_eq_none ((length_le_numPos hg).trans (not_lt.mp hi))]
    cases f; cases g
    simp only at hrel hargs
    rw [hrel, hargs]
  · -- every position is below a used position
    rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ | j
    · intro h; simp [relBool] at h
    · intro h; simp [relBool] at h
    intro _
    obtain ⟨t, hjt, ht⟩ := top_used I j
    refine ⟨.inr (.inr t), ?_, ?_⟩
    · rcases hjt.lt_or_eq with h | h
      · exact Or.inr (by simp [relBool, h])
      · exact Or.inl (by rw [h])
    · rcases ht with ⟨m, hm, hmt⟩ | ⟨f, hf, hft⟩
      · exact Or.inl ⟨.inr (.inl ⟨m, hm⟩), by simp [relBool, hmt]⟩
      · exact Or.inr ⟨.inl ⟨f, hf⟩, .inr (.inl ⟨f.args[(t : ℕ)], arg_mem I hf (List.getElem_mem _)⟩),
          by simp [relBool, List.getElem?_eq_getElem hft]⟩

end Enc

/-- The encoding is faithful: the restricted problem computes `Problem.count q` on every encoded
instance. -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  have hw : (encoding q).Univ I ⊨ wfSentence q := (realize_wfSentence q).mpr (wf_enc I)
  rw [CountingProblem.restrict_of_realize _ _ _ hw,
    problem_fin q ((encoding q).Univ I) (encTab I) (fun R x => Iff.rfl)]
  exact (readCount_enc I q).symm

end Spec

/-- Proposition 7.3 of the paper, claim on `q`: there is a conjunctive query `q` such that
`SVC_q^R` is `#P`-hard (here: under one-call first-order reductions, on well-formed
structures). -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
