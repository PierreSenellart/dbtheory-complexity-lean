import Problem
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# `RES_set(ab|bc|ca)` as a decision problem on finite structures

This file states Proposition 7.6 of the paper ("The resilience problem for the language
`ab|bc|ca` is NP-hard") with the `DescriptiveComplexity` library.

* `Spec.L` is the vocabulary: three binary relations, one per letter of `Σ = {a, b, c}`, holding
  the labeled edges of the graph database, and one unary relation marking a set of *budget
  tokens*, whose cardinality is the bound `k`.
* `Spec.problem` is the resilience problem on `Spec.L`-structures: some set of at most
  `|budget|` facts meets every `ab|bc|ca`-walk.
* `Spec.wfSentence` (well-formedness) says that budget tokens are not endpoints of edges.
* `Spec.encoding` encodes a concrete instance `(D, k)` on the universe made of the nodes of
  `D`, `min k |D|` budget tokens, and `Problem.size (D, k)` padding elements.
* `Spec.decoding` reads back a well-formed presented structure as the instance whose facts are
  its edges (nodes numbered by their index) and whose bound is the number of budget tokens.
-/

namespace Spec

open FirstOrder FirstOrder.Language Structure DescriptiveComplexity

open Problem (Letter)

/-! ### The vocabulary -/

/-- The relation symbols: one binary symbol per letter, for the facts labeled by it, and a unary
symbol for the budget tokens. -/
inductive Rel : ℕ → Type
  /-- `edgeA x y`: the fact `x →ᵃ y`. -/
  | edgeA : Rel 2
  /-- `edgeB x y`: the fact `x →ᵇ y`. -/
  | edgeB : Rel 2
  /-- `edgeC x y`: the fact `x →ᶜ y`. -/
  | edgeC : Rel 2
  /-- `budget x`: `x` is a budget token; the number of tokens is the bound `k`. -/
  | budget : Rel 1
  deriving DecidableEq

/-- The relational vocabulary of resilience instances for `ab|bc|ca`. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The binary relation symbol of the facts labeled by a letter. -/
def edgeRel : Letter → L.Relations 2
  | .a => Rel.edgeA
  | .b => Rel.edgeB
  | .c => Rel.edgeC

/-- The unary relation symbol of budget tokens. -/
def budgetRel : L.Relations 1 := Rel.budget

/-- The letters form a finite type. -/
instance : Fintype Letter :=
  ⟨{.a, .b, .c}, fun x => by cases x <;> decide⟩

/-! ### Resilience of a set of facts over an arbitrary node type -/

section Generic

variable {N : Type*}

/-- `F` contains an `ab|bc|ca`-walk: a sequence of facts of `F`, each starting where the previous
one ends, whose word of labels is in `Problem.L` (as `Problem.Satisfies`, for any node type). -/
def HasLWalk (F : Set (N × Letter × N)) : Prop :=
  ∃ w : List (N × Letter × N),
    ((∀ e ∈ w, e ∈ F) ∧ w.IsChain (fun e e' => e.2.2 = e'.1)) ∧
      w.map (fun e => e.2.1) ∈ Problem.L

/-- The resilience of the set of facts `F` is at most `b`: some contingency set `C ⊆ F` of at
most `b` facts leaves no `ab|bc|ca`-walk in `F \ C`. -/
def ResAtMost (F : Set (N × Letter × N)) (b : ℕ∞) : Prop :=
  ∃ C ⊆ F, C.encard ≤ b ∧ ¬ HasLWalk (F \ C)

/-- The map on facts induced by a map on nodes. -/
def mapFact {M : Type*} (φ : N → M) (f : N × Letter × N) : M × Letter × M :=
  (φ f.1, f.2.1, φ f.2.2)

/-- The nodes that are endpoints of some fact of `F`. -/
def ends (F : Set (N × Letter × N)) : Set N :=
  {x | ∃ f ∈ F, x = f.1 ∨ x = f.2.2}

/-- Every word of `ab|bc|ca` has two letters, so an `ab|bc|ca`-walk is a pair of consecutive
facts. -/
theorem hasLWalk_iff (F : Set (N × Letter × N)) :
    HasLWalk F ↔ ∃ f ∈ F, ∃ g ∈ F, f.2.2 = g.1 ∧ [f.2.1, g.2.1] ∈ Problem.L := by
  constructor
  · rintro ⟨w, ⟨hmem, hchain⟩, hL⟩
    match w, hmem, hchain, hL with
    | [f, g], hmem, hchain, hL =>
      exact ⟨f, hmem f (by simp), g, hmem g (by simp), by simpa using hchain,
        by simpa using hL⟩
    | [], _, _, hL => simp [Problem.L] at hL
    | [_], _, _, hL => simp [Problem.L] at hL
    | _ :: _ :: _ :: _, _, _, hL => simp [Problem.L] at hL
  · rintro ⟨f, hf, g, hg, hfg, hL⟩
    refine ⟨[f, g], ⟨?_, by simp [hfg]⟩, by simpa using hL⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hf
    · exact hg

/-- Resilience transports along a map on nodes that is injective on the endpoints of the
facts. -/
theorem resAtMost_image {M : Type*} (φ : N → M) (F : Set (N × Letter × N))
    (hφ : Set.InjOn φ (ends F)) (b : ℕ∞) :
    ResAtMost (mapFact φ '' F) b ↔ ResAtMost F b := by
  have hΦ : Set.InjOn (mapFact φ) F := by
    intro f hf g hg h
    simp only [mapFact, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 : f.1 = g.1 := hφ ⟨f, hf, Or.inl rfl⟩ ⟨g, hg, Or.inl rfl⟩ h1
    have e3 : f.2.2 = g.2.2 := hφ ⟨f, hf, Or.inr rfl⟩ ⟨g, hg, Or.inr rfl⟩ h3
    exact Prod.ext e1 (Prod.ext h2 e3)
  constructor
  · rintro ⟨C', -, hcard, hno⟩
    refine ⟨F ∩ mapFact φ ⁻¹' C', Set.inter_subset_left, ?_, ?_⟩
    · rw [← (hΦ.mono Set.inter_subset_left).encard_image]
      exact (Set.encard_le_encard (Set.image_subset_iff.mpr Set.inter_subset_right)).trans hcard
    · intro hw
      rw [hasLWalk_iff] at hw
      obtain ⟨f, ⟨hfF, hfC⟩, g, ⟨hgF, hgC⟩, hfg, hL⟩ := hw
      apply hno
      rw [hasLWalk_iff]
      refine ⟨mapFact φ f, ⟨Set.mem_image_of_mem _ hfF, fun h => hfC ⟨hfF, h⟩⟩,
        mapFact φ g, ⟨Set.mem_image_of_mem _ hgF, fun h => hgC ⟨hgF, h⟩⟩, ?_, hL⟩
      simp [mapFact, hfg]
  · rintro ⟨C, hCF, hcard, hno⟩
    refine ⟨mapFact φ '' C, Set.image_mono hCF, (Set.encard_image_le _ _).trans hcard, ?_⟩
    intro hw
    rw [hasLWalk_iff] at hw
    obtain ⟨f', ⟨⟨f, hfF, rfl⟩, hfC⟩, g', ⟨⟨g, hgF, rfl⟩, hgC⟩, hfg, hL⟩ := hw
    apply hno
    rw [hasLWalk_iff]
    exact ⟨f, ⟨hfF, fun h => hfC (Set.mem_image_of_mem _ h)⟩, g,
      ⟨hgF, fun h => hgC (Set.mem_image_of_mem _ h)⟩,
      hφ ⟨f, hfF, Or.inr rfl⟩ ⟨g, hgF, Or.inl rfl⟩ hfg, hL⟩

/-- A bound larger than the number of facts can be lowered to it: a contingency set is a subset
of the facts. -/
theorem resAtMost_min_encard (F : Set (N × Letter × N)) (b : ℕ∞) :
    ResAtMost F (min b F.encard) ↔ ResAtMost F b :=
  ⟨fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, h2.trans (min_le_left _ _), h3⟩,
    fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, le_min h2 (Set.encard_le_encard h1), h3⟩⟩

/-- On the facts of a concrete database, `HasLWalk` is `Problem.Satisfies`. -/
theorem hasLWalk_coe (X : Problem.Database) :
    HasLWalk (↑X : Set Problem.Fact) ↔ Problem.Satisfies Problem.L X :=
  Iff.rfl

/-- The concrete yes-instances, in terms of `ResAtMost`. -/
theorem isYes_iff (i : Problem.Instance) :
    Problem.IsYes i ↔ ResAtMost (↑i.db : Set Problem.Fact) i.k := by
  constructor
  · intro h
    have hlt : Problem.resSet Problem.L i.db < ((i.k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
    obtain ⟨D', hD'⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hcont, hcard⟩ := iInf_lt_iff.mp hD'
    refine ⟨↑D', Finset.coe_subset.mpr hcont.1, ?_, ?_⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hcard))
    · rw [← Finset.coe_sdiff, hasLWalk_coe]
      exact hcont.2
  · rintro ⟨C, hCD, hcard, hno⟩
    have hfin : C.Finite := (Finset.finite_toSet _).subset hCD
    have hcont : Problem.IsContingencySet Problem.L i.db hfin.toFinset := by
      refine ⟨fun x hx => hCD ((Set.Finite.mem_toFinset hfin).mp hx), ?_⟩
      rw [← hasLWalk_coe, Finset.coe_sdiff, Set.Finite.coe_toFinset]
      exact hno
    refine (iInf₂_le hfin.toFinset hcont).trans ?_
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact hcard

end Generic

/-! ### The problem on finite structures -/

section Structures

variable (A : Type) [L.Structure A]

/-- The facts of a structure: the triples `(x, ℓ, y)` such that the edge relation of the letter
`ℓ` holds of `(x, y)`. -/
def facts : Set (A × Letter × A) :=
  {f | RelMap (edgeRel f.2.1) ![f.1, f.2.2]}

/-- The budget tokens of a structure. -/
def budgetSet : Set A :=
  {x | RelMap budgetRel ![x]}

/-- The semantics of the problem: the set-semantics resilience of the facts of `A` for the query
of `ab|bc|ca` is at most the number of budget tokens. -/
def ResHolds : Prop :=
  ResAtMost (facts A) (budgetSet A).encard

/-- The facts of `B` are the image of those of `A` along an isomorphism. -/
theorem facts_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    facts B = mapFact e '' facts A := by
  ext f
  constructor
  · intro hf
    refine ⟨mapFact e.symm f, ?_, ?_⟩
    · change RelMap (edgeRel f.2.1) ![e.symm f.1, e.symm f.2.2]
      rw [relMap_equiv₂ e]
      simp only [FirstOrder.Language.Equiv.apply_symm_apply]
      exact hf
    · simp [mapFact]
  · rintro ⟨f', hf', rfl⟩
    exact (relMap_equiv₂ e _ _ _).mp hf'

/-- The budget tokens of `B` are the image of those of `A` along an isomorphism. -/
theorem budgetSet_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    budgetSet B = e '' budgetSet A := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    change RelMap budgetRel ![e.symm x]
    rw [relMap_equiv₁ e]
    simp only [FirstOrder.Language.Equiv.apply_symm_apply]
    exact hx
  · rintro ⟨x', hx', rfl⟩
    exact (relMap_equiv₁ e _ _).mp hx'

/-- The semantics is isomorphism-invariant. -/
theorem resHolds_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    ResHolds A ↔ ResHolds B := by
  unfold ResHolds
  rw [facts_equiv e, budgetSet_equiv e, e.injective.injOn.encard_image,
    resAtMost_image _ _ e.injective.injOn]

/-- **The resilience problem `RES_set(ab|bc|ca)`** on finite `L`-structures: is the
set-semantics resilience of the facts, for the query of `ab|bc|ca`, at most the number of
budget tokens? -/
def problem : DecisionProblem L where
  Holds := fun A _ => ResHolds A
  iso_invariant := fun e => resHolds_iso e

/-! ### Well-formedness -/

/-- Well-formedness: no budget token is an endpoint of a fact. -/
noncomputable def wfSentence : L.Sentence :=
  fo% ∀ x y, (budgetRel)(x) →
    ¬ (edgeRel .a)(x, y) ∧ ¬ (edgeRel .a)(y, x) ∧ ¬ (edgeRel .b)(x, y) ∧
      ¬ (edgeRel .b)(y, x) ∧ ¬ (edgeRel .c)(x, y) ∧ ¬ (edgeRel .c)(y, x)

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem L :=
  DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] :
    A ⊨ wfSentence ↔ ∀ x ∈ budgetSet A, x ∉ ends (facts A) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro h x hx ⟨⟨u, ℓ, v⟩, hf, hxf⟩
    change RelMap (edgeRel ℓ) ![u, v] at hf
    rcases hxf with rfl | rfl
    · have h' := h ![x, v] hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h'
      cases ℓ
      · exact h'.1 hf
      · exact h'.2.2.1 hf
      · exact h'.2.2.2.2.1 hf
    · have h' := h ![x, u] hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h'
      cases ℓ
      · exact h'.2.1 hf
      · exact h'.2.2.2.1 hf
      · exact h'.2.2.2.2.2 hf
  · intro h i hb
    have hn : ∀ ℓ, ¬RelMap (edgeRel ℓ) ![i 0, i 1] ∧ ¬RelMap (edgeRel ℓ) ![i 1, i 0] :=
      fun ℓ => ⟨fun hr => h (i 0) hb ⟨(i 0, ℓ, i 1), hr, Or.inl rfl⟩,
        fun hr => h (i 0) hb ⟨(i 1, ℓ, i 0), hr, Or.inr rfl⟩⟩
    exact ⟨(hn .a).1, (hn .a).2, (hn .b).1, (hn .b).2, (hn .c).1, (hn .c).2⟩

end Structures

/-! ### The encoding -/

/-- The nodes of a database: the tails and heads of its facts. -/
def nodes (D : Problem.Database) : Finset ℕ :=
  D.image Problem.Fact.tail ∪ D.image Problem.Fact.head

/-- The number of budget tokens of the encoding of an instance: the bound `k`, capped at the
number of facts. -/
def cap (i : Problem.Instance) : ℕ :=
  min i.k i.db.card

/-- The universe of the encoding of an instance: its nodes, then `cap i` budget tokens, then
`Problem.size i` padding elements. -/
abbrev Univ (i : Problem.Instance) : Type :=
  {v // v ∈ nodes i.db} ⊕ Fin (cap i) ⊕ Fin (Problem.size i)

/-- The encoded edge relation of a letter: it holds between two nodes exactly when the
corresponding fact is in the database. -/
def edgeBool (i : Problem.Instance) (ℓ : Letter) : Univ i → Univ i → Bool
  | .inl u, .inl v => decide ((u.1, ℓ, v.1) ∈ i.db)
  | _, _ => false

/-- The encoded budget predicate: it holds exactly of the budget tokens. -/
def tokenBool (i : Problem.Instance) : Univ i → Bool
  | .inr (.inl _) => true
  | _ => false

/-- The encoder. -/
def relBool (i : Problem.Instance) {n : ℕ} (R : L.Relations n) : (Fin n → Univ i) → Bool :=
  match n, R with
  | _, Rel.edgeA => fun x => edgeBool i .a (x 0) (x 1)
  | _, Rel.edgeB => fun x => edgeBool i .b (x 0) (x 1)
  | _, Rel.edgeC => fun x => edgeBool i .c (x 0) (x 1)
  | _, Rel.budget => fun x => tokenBool i (x 0)

theorem card_db_le_size (i : Problem.Instance) : i.db.card ≤ Problem.size i := by
  unfold Problem.size
  rw [Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum fun e _ => by omega).trans (Nat.le_add_left _ _)

theorem card_nodes_le (D : Problem.Database) : (nodes D).card ≤ 2 * D.card :=
  (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := D) (f := Problem.Fact.tail)
    have := Finset.card_image_le (s := D) (f := Problem.Fact.head)
    omega)

theorem card_univ (i : Problem.Instance) :
    Nat.card (Univ i) = (nodes i.db).card + (cap i + Problem.size i) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]

/-- The encoding of an instance `(D, k)`: the nodes of `D` carry its facts, `min k |D|` budget
tokens write the capped bound in unary, and `Problem.size (D, k)` unmarked padding elements make
the universe as large as the instance. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => relBool i R
  card_le := Encoding.linear_bound (c := 4) fun i => by
    rw [card_univ]
    have h1 := card_db_le_size i
    have h2 := card_nodes_le i.db
    have h3 : cap i ≤ i.db.card := min_le_right _ _
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    rw [card_univ]
    omega

theorem encoding_size : encoding.size = Problem.size :=
  rfl

section Encoded

variable (i : Problem.Instance)

theorem relMap_edge_enc (ℓ : Letter) (x y : encoding.Univ i) :
    RelMap (edgeRel ℓ) ![x, y] ↔ edgeBool i ℓ x y = true := by
  cases ℓ <;> rfl

theorem relMap_budget_enc (x : encoding.Univ i) :
    RelMap budgetRel ![x] ↔ tokenBool i x = true :=
  Iff.rfl

/-- The node map of the encoding: a node element to its name, any other element to `0`. -/
def nodeName : encoding.Univ i → ℕ :=
  Sum.elim Subtype.val fun _ => 0

theorem exists_inl_of_mem_ends {x : encoding.Univ i} (hx : x ∈ ends (facts (encoding.Univ i))) :
    ∃ u, x = Sum.inl u := by
  obtain ⟨⟨y, ℓ, z⟩, hf, hxf⟩ := hx
  have hf' := (relMap_edge_enc i ℓ y z).mp hf
  rcases y with u | _ <;> rcases z with v | _ <;> simp only [edgeBool, Bool.false_eq_true] at hf'
  rcases hxf with rfl | rfl
  · exact ⟨u, rfl⟩
  · exact ⟨v, rfl⟩

theorem nodeName_injOn : Set.InjOn (nodeName i) (ends (facts (encoding.Univ i))) := by
  intro x hx y hy hxy
  obtain ⟨u, rfl⟩ := exists_inl_of_mem_ends i hx
  obtain ⟨v, rfl⟩ := exists_inl_of_mem_ends i hy
  exact congrArg Sum.inl (Subtype.ext hxy)

theorem db_eq_image :
    (↑i.db : Set Problem.Fact) = mapFact (nodeName i) '' facts (encoding.Univ i) := by
  ext ⟨n, ℓ, n'⟩
  constructor
  · intro h
    have hn : n ∈ nodes i.db :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem Problem.Fact.tail h)
    have hn' : n' ∈ nodes i.db :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem Problem.Fact.head h)
    refine ⟨(Sum.inl ⟨n, hn⟩, ℓ, Sum.inl ⟨n', hn'⟩), ?_, rfl⟩
    exact (relMap_edge_enc i ℓ _ _).mpr (by simpa [edgeBool] using h)
  · rintro ⟨⟨x, ℓ', y⟩, hf, he⟩
    have hf' := (relMap_edge_enc i ℓ' x y).mp hf
    rcases x with u | _ <;> rcases y with v | _ <;> simp_all [edgeBool, mapFact, nodeName]

/-- The `j`-th budget token of the encoding of `i`. -/
def token (j : Fin (cap i)) : encoding.Univ i :=
  Sum.inr (Sum.inl j)

theorem token_injective : Function.Injective (token i) := by
  intro j j' h
  exact Sum.inl.inj (Sum.inr.inj h)

theorem budgetSet_enc : budgetSet (encoding.Univ i) = Set.range (token i) := by
  ext x
  change tokenBool i x = true ↔ _
  rcases x with u | j | p
  · simp only [tokenBool, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj⟩
    cases hj
  · simp only [tokenBool, true_iff]
    exact ⟨j, rfl⟩
  · simp only [tokenBool, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj⟩
    cases hj

theorem budgetSet_enc_encard : (budgetSet (encoding.Univ i)).encard = cap i := by
  rw [budgetSet_enc, ← Set.image_univ, (token_injective i).injOn.encard_image,
    Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

theorem wf_enc : wellFormed (encoding.Univ i) := by
  refine realize_wfSentence.mpr fun x hx hxe => ?_
  obtain ⟨u, rfl⟩ := exists_inl_of_mem_ends i hxe
  exact absurd ((relMap_budget_enc i _).mp hx) (by simp [tokenBool])

end Encoded

/-- The encoding is faithful: an encoded instance is well-formed, and it is a yes-instance of
`problem` exactly when the concrete instance is a yes-instance. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro i
  have key : ResAtMost (facts (encoding.Univ i)) (budgetSet (encoding.Univ i)).encard ↔
      ResAtMost (↑i.db : Set Problem.Fact) i.k := by
    rw [budgetSet_enc_encard, ← resAtMost_image (nodeName i) _ (nodeName_injOn i),
      ← db_eq_image, ← resAtMost_min_encard (↑i.db : Set Problem.Fact) i.k,
      Set.encard_coe_eq_coe_finsetCard, cap, Nat.mono_cast.map_min]
  exact (isYes_iff i).trans (key.symm.trans ⟨fun h => ⟨wf_enc i, h⟩, And.right⟩)

/-! ### The decoding -/

section Decoding

variable (S : FinPresentation L)

/-- The facts of a presented structure, each node named by its index. -/
def decFacts : Problem.Database :=
  (Finset.univ.filter fun f : Fin S.card × Letter × Fin S.card =>
      S.relBool (edgeRel f.2.1) ![f.1, f.2.2]).image (mapFact Fin.val)

/-- The bound read off a presented structure: its number of budget tokens. -/
def decBound : ℕ :=
  (Finset.univ.filter fun x : Fin S.card => S.relBool budgetRel ![x]).card

/-- The well-formedness test on a presented structure: no budget token is an endpoint of an
edge. -/
def wfBool : Bool :=
  decide (∀ x : Fin S.card, S.relBool budgetRel ![x] = true →
    ∀ y : Fin S.card, ∀ ℓ : Letter,
      S.relBool (edgeRel ℓ) ![x, y] = false ∧ S.relBool (edgeRel ℓ) ![y, x] = false)

/-- The decoder: a well-formed presented structure decodes to the instance whose facts are its
edges and whose bound is its number of budget tokens; any other presented structure is junk. -/
def decode : Option Problem.Instance :=
  if wfBool S then some ⟨decFacts S, decBound S⟩ else none

theorem decFacts_eq :
    (↑(decFacts S) : Set Problem.Fact) = mapFact Fin.val '' facts (Fin S.card) := by
  rw [decFacts, Finset.coe_image, Finset.coe_filter]
  congr 1
  ext f
  simp [facts]

theorem decBound_eq : (budgetSet (Fin S.card)).encard = decBound S := by
  rw [decBound, ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_filter]
  congr 1
  ext x
  simp [budgetSet]

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split at hi
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    refine (isYes_iff _).trans ?_
    change _ ↔ ResAtMost _ _
    rw [decBound_eq, ← resAtMost_image Fin.val _ Fin.val_injective.injOn, ← decFacts_eq]
  · exact absurd hi (by simp)

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have h := realize_wfSentence.mp hW
  have hwf : wfBool S = true := by
    refine decide_eq_true fun x hx y ℓ => ⟨?_, ?_⟩
    · exact Bool.eq_false_iff.mpr fun hr => h x hx ⟨(x, ℓ, y), hr, Or.inl rfl⟩
    · exact Bool.eq_false_iff.mpr fun hr => h x hx ⟨(y, ℓ, x), hr, Or.inr rfl⟩
  simp [decode, hwf]

end Decoding

/-- The computable decoding of well-formed structures into concrete instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- **Proposition 7.6**: the resilience problem `RES_set(ab|bc|ca)` is NP-hard, on well-formed
structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
