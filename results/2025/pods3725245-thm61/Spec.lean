import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# `RES_set(L)` as a problem on finite structures

For a fixed parameter `q` (an alphabet `Σ` and a reduced finite language `L ⊆ Σ*` with a word
that has a repeated letter), a graph database and a threshold are encoded as a finite structure
over the vocabulary `Spec.L q`:

* one binary relation `edge a` for each letter `a ∈ Σ`: `edge a x y` is the fact `x -a-> y`;
* one binary relation `other`: `other x y` when the database has a fact from `x` to `y` whose
  label is not in `Σ`;
* one unary relation `budget`, a marked set whose cardinality is the threshold.

The universe of an encoded instance consists of the nodes of the database, followed by
`Problem.size I` further elements, one per bit of the binary input; the threshold `k`, capped at
the number of facts `|D|`, is the number of marked elements among the latter.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relation symbols of the vocabulary, by arity. -/
inductive Rel (q : Problem.Param) : ℕ → Type
  /-- `edge a x y`: the fact `x -a-> y`, for a letter `a ∈ Σ`. -/
  | edge : {a : ℕ // a ∈ q.alphabet} → Rel q 2
  /-- `other x y`: some fact from `x` to `y` has a label outside `Σ`. -/
  | other : Rel q 2
  /-- `budget x`: `x` belongs to the marked set whose cardinality is the threshold. -/
  | budget : Rel q 1

/-- The relational vocabulary of encoded instances of `RES_set(L)`. -/
def L (q : Problem.Param) : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, Rel q⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `edge a`, as a relation symbol of `L q`. -/
abbrev edgeRel {q : Problem.Param} (a : {a : ℕ // a ∈ q.alphabet}) : (L q).Relations 2 :=
  Rel.edge a

/-- The symbol `other`, as a relation symbol of `L q`. -/
abbrev otherRel {q : Problem.Param} : (L q).Relations 2 := Rel.other

/-- The symbol `budget`, as a relation symbol of `L q`. -/
abbrev budgetRel {q : Problem.Param} : (L q).Relations 1 := Rel.budget

/-! ### The problem on structures -/

section Semantics

variable (q : Problem.Param) (A : Type) [(L q).Structure A]

/-- The facts of a structure: the triples `(a, x, y)` with `a ∈ Σ` and `edge a x y`. -/
def SFacts : Set (ℕ × A × A) :=
  {p | ∃ h : p.1 ∈ q.alphabet, RelMap (edgeRel (q := q) ⟨p.1, h⟩) ![p.2.1, p.2.2]}

/-- The marked set of a structure, whose cardinality is the threshold. -/
def Budget : Set A :=
  {x | RelMap (budgetRel (q := q)) ![x]}

/-- `HasOther`: the structure has an `other` pair, i.e., a fact with a label outside `Σ`. -/
def HasOther : Prop :=
  ∃ x y : A, RelMap (otherRel (q := q)) ![x, y]

variable {A}

/-- `SWalkFrom F x α`: there is an `α`-walk starting at `x` along the facts in `F`. -/
def SWalkFrom (F : Set (ℕ × A × A)) : A → List ℕ → Prop
  | _, [] => True
  | x, a :: α => ∃ y : A, (a, x, y) ∈ F ∧ SWalkFrom F y α

/-- The set of facts `F` contains an `L`-walk. -/
def SSatisfies (F : Set (ℕ × A × A)) (Lg : Finset (List ℕ)) : Prop :=
  ∃ α ∈ Lg, ∃ x : A, SWalkFrom F x α

variable (A)

/-- Yes-instances on structures: the structure is finite, has no fact with a label outside
`Σ`, and some set `R` of its facts, of at most as many elements as the marked set, is a
contingency set: removing `R` leaves no `L`-walk. -/
def ResHolds : Prop :=
  Finite A ∧ ¬ HasOther q A ∧
    ∃ R : Set (ℕ × A × A), R ⊆ SFacts q A ∧ ¬ SSatisfies (SFacts q A \ R) q.lang ∧
      R.ncard ≤ (Budget q A).ncard

end Semantics

section Invariance

variable {q : Problem.Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

private theorem mem_sfacts_equiv (e : A ≃[L q] B) (a : ℕ) (x y : A) :
    (a, x, y) ∈ SFacts q A ↔ (a, e x, e y) ∈ SFacts q B := by
  simp only [SFacts, Set.mem_ofPred_eq]
  exact exists_congr fun h => relMap_equiv₂ e _ x y

private theorem swalkFrom_equiv (e : A ≃ B) (F : Set (ℕ × A × A)) (G : Set (ℕ × B × B))
    (hFG : ∀ a x y, (a, x, y) ∈ F ↔ (a, e x, e y) ∈ G) :
    ∀ (α : List ℕ) (x : A), SWalkFrom F x α ↔ SWalkFrom G (e x) α
  | [], _ => Iff.rfl
  | a :: α, x => by
    simp only [SWalkFrom]
    constructor
    · rintro ⟨y, hy, hw⟩
      exact ⟨e y, (hFG a x y).mp hy, (swalkFrom_equiv e F G hFG α y).mp hw⟩
    · rintro ⟨y', hy, hw⟩
      refine ⟨e.symm y', (hFG a x _).mpr (by simpa using hy), ?_⟩
      exact (swalkFrom_equiv e F G hFG α _).mpr (by simpa using hw)

private theorem holds_of_equiv (e : A ≃[L q] B) (h : ResHolds q A) : ResHolds q B := by
  obtain ⟨hfin, hoth, R, hRF, hsat, hcard⟩ := h
  let φ : ℕ × A × A → ℕ × B × B := fun p => (p.1, e p.2.1, e p.2.2)
  have hφ : Function.Injective φ := by
    rintro ⟨a, x, y⟩ ⟨a', x', y'⟩ h
    simp only [φ, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  have hmemR : ∀ a x y, (a, x, y) ∈ R ↔ (a, e x, e y) ∈ φ '' R := fun a x y =>
    (hφ.mem_set_image (a := (a, x, y))).symm
  refine ⟨Finite.of_equiv A e.toEquiv, ?_, φ '' R, ?_, ?_, ?_⟩
  · rintro ⟨x', y', hxy⟩
    apply hoth
    refine ⟨e.symm x', e.symm y', ?_⟩
    rw [relMap_equiv₂ e]
    simpa using hxy
  · rintro _ ⟨⟨a, x, y⟩, hp, rfl⟩
    exact (mem_sfacts_equiv e a x y).mp (hRF hp)
  · rintro ⟨α, hα, x', hw⟩
    apply hsat
    refine ⟨α, hα, e.symm x', ?_⟩
    have hFG : ∀ a x y, (a, x, y) ∈ SFacts q A \ R ↔
        (a, e.toEquiv x, e.toEquiv y) ∈ SFacts q B \ φ '' R := fun a x y => by
      simp only [Set.mem_sdiff, mem_sfacts_equiv e a x y, hmemR a x y]
      rfl
    have := (swalkFrom_equiv e.toEquiv _ _ hFG α (e.symm x')).mpr
    rw [show e.toEquiv (e.symm x') = x' from e.apply_symm_apply x'] at this
    exact this hw
  · rw [Set.ncard_image_of_injective _ hφ]
    have hB : Budget q B = e '' Budget q A := by
      ext x'
      simp only [Budget, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨e.symm x', ?_, by simp⟩
        rw [relMap_equiv₁ e]
        simpa using hx
      · rintro ⟨x, hx, rfl⟩
        exact (relMap_equiv₁ e _ x).mp hx
    rw [hB, Set.ncard_image_of_injective _ e.injective]
    exact hcard

end Invariance

/-- `RES_set(L)` on finite structures of the vocabulary `L q`: the structure has no fact with
a label outside `Σ`, and it has a contingency set for `Q_L` of at most as many facts as the
marked set has elements. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => ResHolds q A
  iso_invariant := fun e => ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-! ### Well-formedness -/

/-- The well-formedness sentence: every finite structure of the vocabulary represents an
instance (see `decoding`), so the condition is the true sentence. -/
def wfSentence (q : Problem.Param) : (L q).Sentence := ⊤

/-- The well-formed structures: all of them. -/
def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (L := L q) (wfSentence q)

/-! ### Contingency sets of a database and of a structure -/

section Transfer

variable {q : Problem.Param} {A : Type} [(L q).Structure A]

/-- The empty word is not in the language. -/
theorem nil_not_mem_lang (q : Problem.Param) : [] ∉ q.lang := by
  intro h
  obtain ⟨α, hα, a, β, γ, δ, rfl⟩ := q.repeated
  exact q.reduced _ hα _ h ⟨[], β ++ a :: γ ++ a :: δ, by simp, by simp⟩

private theorem walkFrom_of_swalkFrom (G : Finset Problem.Fact) (ν : A → ℕ)
    (F : Set (ℕ × A × A)) (hF : ∀ a x y, (a, x, y) ∈ F → (ν x, a, ν y) ∈ G) :
    ∀ (α : List ℕ) (x : A), SWalkFrom F x α → Problem.WalkFrom G (ν x) α
  | [], _, _ => trivial
  | a :: α, x, ⟨y, hy, hw⟩ => ⟨ν y, hF a x y hy, walkFrom_of_swalkFrom G ν F hF α y hw⟩

private theorem swalkFrom_of_walkFrom (G : Finset Problem.Fact) (ν : A → ℕ)
    (hν : Function.Injective ν) (F : Set (ℕ × A × A))
    (hG : ∀ f ∈ G, ∃ x y, ν x = f.1 ∧ ν y = f.2.2 ∧ (f.2.1, x, y) ∈ F) :
    ∀ (α : List ℕ) (x : A), Problem.WalkFrom G (ν x) α → SWalkFrom F x α
  | [], _, _ => trivial
  | a :: α, x, ⟨w, hw, hrest⟩ => by
    obtain ⟨x', y, hx', hy, hF⟩ := hG _ hw
    obtain rfl : x' = x := hν hx'
    exact ⟨y, hF, swalkFrom_of_walkFrom G ν hν F hG α y (by rw [hy]; exact hrest)⟩

/-- Contingency sets of a database `D` and of a structure correspond, when the facts of the
structure are those of `D` along an injective naming `ν` of its elements. -/
theorem exists_contingency_iff (D : Finset Problem.Fact) (ν : A → ℕ)
    (hν : Function.Injective ν)
    (hfacts : ∀ a x y, (a, x, y) ∈ SFacts q A ↔ (ν x, a, ν y) ∈ D)
    (hlift : ∀ f ∈ D, ∃ x y, ν x = f.1 ∧ ν y = f.2.2) (k : ℕ) :
    (∃ D', Problem.IsContingencySet q.lang D D' ∧ D'.card ≤ k) ↔
      ∃ R : Set (ℕ × A × A), R ⊆ SFacts q A ∧ ¬ SSatisfies (SFacts q A \ R) q.lang ∧
        R.ncard ≤ k := by
  classical
  let ψ : ℕ × A × A → Problem.Fact := fun p => (ν p.2.1, p.1, ν p.2.2)
  have hψ : Function.Injective ψ := by
    rintro ⟨a, x, y⟩ ⟨a', x', y'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h1, rfl, h3⟩ := h
    rw [hν h1, hν h3]
  have hψD : ψ '' SFacts q A ⊆ ↑D := by
    rintro _ ⟨⟨a, x, y⟩, hp, rfl⟩
    exact (hfacts a x y).mp hp
  constructor
  · rintro ⟨D', ⟨-, hnsat⟩, hk⟩
    refine ⟨{p | p ∈ SFacts q A ∧ ψ p ∈ D'}, fun p hp => hp.1, ?_, ?_⟩
    · rintro ⟨α, hα, x, hw⟩
      refine hnsat ⟨α, hα, ν x, walkFrom_of_swalkFrom _ ν _ ?_ α x hw⟩
      rintro a x y ⟨hp, hR⟩
      exact Finset.mem_sdiff.mpr ⟨(hfacts a x y).mp hp, fun h => hR ⟨hp, h⟩⟩
    · rw [← Set.ncard_image_of_injective _ hψ, ← Set.ncard_coe_finset D'] at *
      refine le_trans (Set.ncard_le_ncard ?_ D'.finite_toSet) hk
      rintro _ ⟨p, hp, rfl⟩
      exact hp.2
  · rintro ⟨R, hRF, hnsat, hk⟩
    refine ⟨D.filter fun f => f ∈ ψ '' R, ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · rintro ⟨α, hα, v, hw⟩
      cases α with
      | nil => exact nil_not_mem_lang q hα
      | cons a β =>
        have hw0 := hw
        obtain ⟨w, hvw, -⟩ := hw0
        obtain ⟨x, -, hx, -⟩ := hlift _ (Finset.mem_sdiff.mp hvw).1
        have hw' : Problem.WalkFrom (D \ D.filter fun f => f ∈ ψ '' R) (ν x) (a :: β) := by
          rw [hx]
          exact hw
        refine hnsat ⟨a :: β, hα, x, swalkFrom_of_walkFrom _ ν hν _ ?_ _ x hw'⟩
        intro f hf
        obtain ⟨hfD, hfD'⟩ := Finset.mem_sdiff.mp hf
        obtain ⟨x, y, hx, hy⟩ := hlift f hfD
        have hf' : f = ψ (f.2.1, x, y) := by
          obtain ⟨f1, f2, f3⟩ := f
          simp only at hx hy
          simp [ψ, hx, hy]
        refine ⟨x, y, hx, hy, (hfacts _ x y).mpr (hf' ▸ hfD), fun hR => hfD' ?_⟩
        exact Finset.mem_filter.mpr ⟨hfD, hf' ▸ Set.mem_image_of_mem ψ hR⟩
    · rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective R hψ] at *
      refine le_trans (Set.ncard_le_ncard ?_ ((D.finite_toSet).subset
        ((Set.image_mono hRF).trans hψD))) hk
      intro f hf
      exact (Finset.mem_filter.mp hf).2

end Transfer

/-! ### The encoding -/

/-- The nodes of a database: the tails and the heads of its facts. -/
def nodes (D : Finset Problem.Fact) : Finset ℕ :=
  D.image Prod.fst ∪ D.image fun f => f.2.2

/-- The universe of the encoding of an instance `I`: its nodes, followed by `Problem.size I`
further elements, one for each bit of the binary input. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {v : ℕ // v ∈ nodes I.db} ⊕ Fin (Problem.size I)

/-- The capped threshold `min k |D|`: a database always has a contingency set of at most `|D|`
facts if it has one at all, so the cap does not change the answer. -/
def cap (I : Problem.Instance) : ℕ :=
  min I.k I.db.card

/-- The encoder: `edge a` holds between two nodes `u, v` when `u -a-> v` is a fact, `other`
holds between `u` and `v` when some fact from `u` to `v` has a label outside `Σ`, and `budget`
marks the first `cap I` elements of the second part of the universe. -/
def encRel (q : Problem.Param) (I : Problem.Instance) : ∀ {n : ℕ}, Rel q n → (Fin n → Univ I) → Bool
  | _, .edge a, x =>
    match x 0, x 1 with
    | .inl u, .inl v => decide ((u.1, a.1, v.1) ∈ I.db)
    | _, _ => false
  | _, .other, x =>
    match x 0, x 1 with
    | .inl u, .inl v => decide (∃ f ∈ I.db, f.1 = u.1 ∧ f.2.2 = v.1 ∧ f.2.1 ∉ q.alphabet)
    | _, _ => false
  | _, .budget, x =>
    match x 0 with
    | .inr p => decide (p.1 < cap I)
    | .inl _ => false

private theorem one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := Nat.le_add_left 1 _

private theorem card_le_size (I : Problem.Instance) : I.db.card ≤ Problem.size I := by
  unfold Problem.size
  have : I.db.card ≤ ∑ f ∈ I.db, (Problem.bits f.1 + Problem.bits f.2.1 + Problem.bits f.2.2) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun f _ => le_trans (one_le_bits f.1) (by omega)
  omega

private theorem card_nodes_le (D : Finset Problem.Fact) : (nodes D).card ≤ 2 * D.card := by
  unfold nodes
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 := Finset.card_image_le (s := D) (f := Prod.fst)
  have h2 := Finset.card_image_le (s := D) (f := fun f : Problem.Fact => f.2.2)
  omega

private theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (nodes I.db).card + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]

/-- The encoding of instances of `RES_set(L)`: nodes as elements, facts with a label in `Σ` as
tuples of the `edge` relations, facts with a label outside `Σ` as pairs of `other`, and the
threshold, capped at `|D|`, as the number of `budget` elements, among `Problem.size I` elements
that stand for the bits of the input. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel q I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have := card_nodes_le I.db
    have := card_le_size I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

/-- The declared size of the encoding is the size of `Problem`. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### Faithfulness -/

section Encoded

variable {q : Problem.Param} {I : Problem.Instance}

/-- A bound above every node of the database. -/
private def bound (I : Problem.Instance) : ℕ :=
  (nodes I.db).sup id + 1

/-- An injective naming of the elements of the encoded universe by natural numbers: each node
is named by itself. -/
private def name (I : Problem.Instance) : Univ I → ℕ :=
  Sum.elim (fun u => u.1) fun p => bound I + p.1

private theorem lt_bound {v : ℕ} (hv : v ∈ nodes I.db) : v < bound I :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)

private theorem tail_mem {f : Problem.Fact} (hf : f ∈ I.db) : f.1 ∈ nodes I.db :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)

private theorem head_mem {f : Problem.Fact} (hf : f ∈ I.db) : f.2.2 ∈ nodes I.db :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun f : Problem.Fact => f.2.2) hf)

private theorem name_injective : Function.Injective (name I) := by
  rintro (u | p) (v | p') h <;> simp only [name, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have := lt_bound u.2
    omega
  · have := lt_bound v.2
    omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private theorem not_mem_of_name_inr {a : ℕ} (x y : Univ I)
    (h : (∃ p, x = Sum.inr p) ∨ ∃ p, y = Sum.inr p) : (name I x, a, name I y) ∉ I.db := by
  intro hf
  rcases h with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have := lt_bound (tail_mem hf)
    simp only [name, Sum.elim_inr] at this
    omega
  · have := lt_bound (head_mem hf)
    simp only [name, Sum.elim_inr] at this
    omega

private theorem enc_sfacts (hlab : ∀ f ∈ I.db, f.2.1 ∈ q.alphabet) (a : ℕ)
    (x y : (encoding q).Univ I) :
    (a, x, y) ∈ SFacts q ((encoding q).Univ I) ↔ (name I x, a, name I y) ∈ I.db := by
  change (∃ h : a ∈ q.alphabet, encRel q I (Rel.edge ⟨a, h⟩) ![x, y] = true) ↔ _
  change Univ I at x y
  rcases x with u | p <;> rcases y with v | p'
  · simp only [encRel, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq, name,
      Sum.elim_inl]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlab _ h, h⟩⟩
  all_goals
    refine ⟨fun ⟨_, h⟩ => by simp [encRel] at h, fun h => absurd h ?_⟩
    exact not_mem_of_name_inr _ _ (by simp)

private theorem enc_lift (f : Problem.Fact) (hf : f ∈ I.db) :
    ∃ x y : (encoding q).Univ I, name I x = f.1 ∧ name I y = f.2.2 :=
  ⟨(Sum.inl ⟨f.1, tail_mem hf⟩ : Univ I), (Sum.inl ⟨f.2.2, head_mem hf⟩ : Univ I), rfl, rfl⟩

private theorem enc_hasOther :
    HasOther q ((encoding q).Univ I) ↔ ∃ f ∈ I.db, f.2.1 ∉ q.alphabet := by
  change (∃ x y : Univ I, encRel q I Rel.other ![x, y] = true) ↔ _
  constructor
  · rintro ⟨u | p, v | p', h⟩ <;> simp only [encRel, Matrix.cons_val_zero,
      Matrix.cons_val_one, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨f, hf, -, -, hfa⟩ := h
    exact ⟨f, hf, hfa⟩
  · rintro ⟨f, hf, hfa⟩
    refine ⟨Sum.inl ⟨f.1, tail_mem hf⟩, Sum.inl ⟨f.2.2, head_mem hf⟩, ?_⟩
    simp only [encRel, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq]
    exact ⟨f, hf, rfl, rfl, hfa⟩

/-- The marked elements of an encoded instance, enumerated. -/
private def budgetPt (hcap : cap I ≤ Problem.size I) (j : Fin (cap I)) :
    (encoding q).Univ I :=
  (Sum.inr (Fin.castLE hcap j) : Univ I)

private theorem enc_budget : (Budget q ((encoding q).Univ I)).ncard = cap I := by
  have hcap : cap I ≤ Problem.size I := le_trans (min_le_right _ _) (card_le_size I)
  have h : Budget q ((encoding q).Univ I) = Set.range (budgetPt (q := q) hcap) := by
    ext x
    change encRel q I Rel.budget ![x] = true ↔ ∃ j, budgetPt hcap j = x
    change Univ I at x
    rcases x with u | p
    · simp [encRel, budgetPt]
    · simp only [encRel, Matrix.cons_val_zero, decide_eq_true_eq, budgetPt]
      constructor
      · intro hp
        exact ⟨⟨p.1, hp⟩, rfl⟩
      · rintro ⟨j, hj⟩
        cases hj
        exact j.2
  rw [h, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro j j' hj
  simp only [budgetPt] at hj
  have := congrArg (fun z : Univ I => Sum.elim (fun _ => 0) (fun p => p.1) z) hj
  exact Fin.ext (by simpa using this)

end Encoded

/-- The encoding is faithful: an instance is a yes-instance of `RES_set(L)` exactly when its
encoding is a well-formed yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  change Problem.IsYes q I ↔ (⊤ : (L q).Sentence).Realize ((encoding q).Univ I) ∧
    ResHolds q ((encoding q).Univ I)
  simp only [Sentence.realize_top, true_and]
  unfold Problem.IsYes ResHolds
  rw [enc_budget]
  by_cases hlab : ∀ f ∈ I.db, f.2.1 ∈ q.alphabet
  · have hno : ¬ HasOther q ((encoding q).Univ I) := by
      rw [enc_hasOther]
      rintro ⟨f, hf, hfa⟩
      exact hfa (hlab f hf)
    have key := exists_contingency_iff (A := (encoding q).Univ I) I.db (name I) name_injective (enc_sfacts (q := q) hlab)
      enc_lift (cap I)
    constructor
    · rintro ⟨-, D', hD', hk⟩
      exact ⟨Finite.of_fintype _, hno,
        key.mp ⟨D', hD', le_min hk (Finset.card_le_card hD'.1)⟩⟩
    · rintro ⟨-, -, hR⟩
      obtain ⟨D', hD', hk⟩ := key.mpr hR
      exact ⟨hlab, D', hD', le_trans hk (min_le_left _ _)⟩
  · constructor
    · rintro ⟨h, -⟩
      exact absurd h hlab
    · rintro ⟨-, h, -⟩
      push Not at hlab
      exact absurd (enc_hasOther.mpr hlab) h

/-! ### The decoding -/

/-- A letter outside `Σ`, the label of the facts read off `other` pairs. -/
def fresh (q : Problem.Param) : ℕ :=
  q.alphabet.sup id + 1

theorem fresh_not_mem (q : Problem.Param) : fresh q ∉ q.alphabet := fun h => by
  have := Finset.le_sup (f := id) h
  simp only [fresh, id] at this
  omega

section Decoder

variable (q : Problem.Param) (S : FinPresentation (L q))

/-- The database read off a presented structure, whose nodes are the elements `0, …, n - 1`:
a fact `x -a-> y` for each tuple `edge a x y`, and a fact `x -c-> y`, with `c = fresh q` a
letter outside `Σ`, for each pair `other x y`. -/
def decodeDb : Finset Problem.Fact :=
  (((q.alphabet.attach ×ˢ (Finset.univ : Finset (Fin S.card × Fin S.card))).filter
      fun p => S.relBool (edgeRel p.1) ![p.2.1, p.2.2] = true).image
    fun p => ((p.2.1 : ℕ), (p.1 : ℕ), (p.2.2 : ℕ))) ∪
  (((Finset.univ : Finset (Fin S.card × Fin S.card)).filter
      fun p => S.relBool otherRel ![p.1, p.2] = true).image
    fun p => ((p.1 : ℕ), fresh q, (p.2 : ℕ)))

/-- The threshold read off a presented structure: the number of `budget` elements. -/
def decodeK : ℕ :=
  (Finset.univ.filter fun x : Fin S.card => S.relBool budgetRel ![x] = true).card

/-- The decoder: every presented structure decodes to the instance `(decodeDb, decodeK)`. -/
def decode : Option Problem.Instance :=
  some ⟨decodeDb q S, decodeK q S⟩

variable {q S}

private theorem dec_hasOther :
    (∀ f ∈ decodeDb q S, f.2.1 ∈ q.alphabet) ↔ ¬ HasOther q (Fin S.card) := by
  constructor
  · rintro hlab ⟨x, y, hxy⟩
    refine fresh_not_mem q (hlab ((x : ℕ), fresh q, (y : ℕ)) ?_)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  · intro hno f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hf
      exact p.1.2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
      exact absurd ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩ hno

private theorem dec_sfacts (hlab : ∀ f ∈ decodeDb q S, f.2.1 ∈ q.alphabet) (a : ℕ)
    (x y : Fin S.card) :
    (a, x, y) ∈ SFacts q (Fin S.card) ↔ ((x : ℕ), a, (y : ℕ)) ∈ decodeDb q S := by
  change (∃ h : a ∈ q.alphabet, S.relBool (edgeRel ⟨a, h⟩) ![x, y] = true) ↔ _
  constructor
  · rintro ⟨h, hxy⟩
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(⟨a, h⟩, x, y), ?_, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
      Finset.mem_univ _⟩, hxy⟩
  · intro hf
    have ha := hlab _ hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨⟨⟨a', ha'⟩, x', y'⟩, hp, heq⟩ := Finset.mem_image.mp hf
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hx, rfl, hy⟩ := heq
      obtain rfl : x' = x := Fin.ext hx
      obtain rfl : y' = y := Fin.ext hy
      exact ⟨ha', (Finset.mem_filter.mp hp).2⟩
    · obtain ⟨p, -, heq⟩ := Finset.mem_image.mp hf
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl, -⟩ := heq
      exact absurd ha (fresh_not_mem q)

private theorem dec_lift (f : Problem.Fact) (hf : f ∈ decodeDb q S) :
    ∃ x y : Fin S.card, (x : ℕ) = f.1 ∧ (y : ℕ) = f.2.2 := by
  rcases Finset.mem_union.mp hf with hf | hf
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨p.2.1, p.2.2, rfl, rfl⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨p.1, p.2, rfl, rfl⟩

private theorem dec_budget : (Budget q (Fin S.card)).ncard = decodeK q S := by
  unfold decodeK
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

private theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode q S) :
    Problem.IsYes q I ↔ problem q (Fin S.card) := by
  obtain rfl : I = ⟨decodeDb q S, decodeK q S⟩ := (Option.some.inj hI).symm
  change _ ↔ ResHolds q (Fin S.card)
  unfold Problem.IsYes ResHolds
  dsimp only
  rw [dec_budget]
  by_cases hlab : ∀ f ∈ decodeDb q S, f.2.1 ∈ q.alphabet
  · have key := exists_contingency_iff (A := Fin S.card) (decodeDb q S) Fin.val
      Fin.val_injective (dec_sfacts hlab) dec_lift (decodeK q S)
    constructor
    · rintro ⟨-, h⟩
      exact ⟨Finite.of_fintype _, dec_hasOther.mp hlab, key.mp h⟩
    · rintro ⟨-, -, h⟩
      exact ⟨hlab, key.mpr h⟩
  · constructor
    · rintro ⟨h, -⟩
      exact absurd h hlab
    · rintro ⟨-, h, -⟩
      exact absurd (dec_hasOther.mpr h) hlab

end Decoder

/-- The decoding of structures into instances: a presented structure on `n` elements decodes
to the database on the nodes `0, …, n - 1` read off its relations (`decodeDb`), with the number
of `budget` elements as threshold (`decodeK`). Every structure decodes. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := fun _ I hI => decode_sound I hI
  total := fun _ _ _ => rfl

end Spec

open DescriptiveComplexity in
/-- Theorem 6.1: for every reduced finite language `L` that contains a word with a repeated
letter, `RES_set(L)` is NP-complete. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)
