import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# `Res_set(axb|cxd)` on finite structures

The decision problem `Problem.IsYes` (resilience in set semantics of the RPQ
`Q_L` for `L = axb | cxd`, with a threshold `k`) as a decision problem on
finite relational structures, with a size-honest computable encoding of the
concrete instances `Problem.Instance`, its faithfulness, and a computable
decoding of structures back into concrete instances.

* **Vocabulary** `Spec.L` (`FirstOrder.Language.resGraph`): one binary relation
  per letter of `Σ = {a, x, b, c, d}` (the labeled edges of a graph database)
  and one unary relation `marked`, whose cardinality is the threshold `k`.
* **Semantics** `Spec.problem`: the facts of a structure are the triples
  `(u, ℓ, v)` with `u --ℓ--> v` an edge; the structure is a yes-instance when
  some set `C` of its facts, of cardinality at most the number of marked
  elements, leaves no `L`-walk once removed.
* **Well-formedness** `Spec.wfSentence` is `⊤`: every structure is read as a
  database (its elements are the nodes, its edges the facts) together with a
  threshold (the number of marked elements).
* **Encoding** `Spec.encoding`: the universe is the active domain of the
  database plus `Problem.size I` padding cells; the first `min k |D|` cells
  are marked.
* **Decoding** `Spec.decoding`: a presented structure on `Fin n` is read as
  the database of its edges, the nodes being the numbers `0, …, n - 1`, and
  the threshold the number of marked elements.
-/

namespace FirstOrder

namespace Language

/-- The relational language of graph databases over `Σ = {a, x, b, c, d}`
with a threshold: one binary edge relation per letter, and a marked set whose
cardinality is the threshold. -/
fo_language resGraph with rg where
  /-- `edgeA u v`: the fact `u --a--> v`. -/
  edgeA : 2
  /-- `edgeX u v`: the fact `u --x--> v`. -/
  edgeX : 2
  /-- `edgeB u v`: the fact `u --b--> v`. -/
  edgeB : 2
  /-- `edgeC u v`: the fact `u --c--> v`. -/
  edgeC : 2
  /-- `edgeD u v`: the fact `u --d--> v`. -/
  edgeD : 2
  /-- `marked u`: `u` belongs to the marked set, whose cardinality is the
  threshold `k`. -/
  marked : 1

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem: labeled edges and a marked set. -/
abbrev L : FirstOrder.Language.{0, 0} := FirstOrder.Language.resGraph

/-- The five letters, as a (computably) finite type. -/
instance : Fintype Problem.Letter :=
  ⟨{.a, .x, .b, .c, .d}, fun l => by cases l <;> simp⟩

/-- The edge relation symbol of a letter. -/
def edgeRel : Problem.Letter → L.Relations 2
  | .a => rgEdgeA
  | .x => rgEdgeX
  | .b => rgEdgeB
  | .c => rgEdgeC
  | .d => rgEdgeD

/-! ### Labeled edges, walks, and resilience over an arbitrary node type -/

section Generic

variable {V W : Type}

/-- A labeled edge `(u, ℓ, v)`, i.e. `u --ℓ--> v`, over the node type `V`.
`Problem.Fact` is `Edge ℕ`. -/
abbrev Edge (V : Type) : Type := V × Problem.Letter × V

/-- A walk in a set `S` of labeled edges: every edge is in `S`, and the head
of each edge is the tail of the next one. -/
def IsWalkIn (S : Set (Edge V)) (w : List (Edge V)) : Prop :=
  (∀ f ∈ w, f ∈ S) ∧ w.IsChain (fun e f => e.2.2 = f.1)

/-- `S` contains an `L`-walk: a walk whose label is in `L = axb | cxd`. -/
def HasLWalk (S : Set (Edge V)) : Prop :=
  ∃ w : List (Edge V), IsWalkIn S w ∧ w.map (fun f => f.2.1) ∈ Problem.L

/-- The resilience of `Q_L` on the edge set `S` is at most `m`: some set
`C ⊆ S` of at most `m` edges leaves no `L`-walk once removed. -/
def ResLe (S : Set (Edge V)) (m : ℕ∞) : Prop :=
  ∃ C ⊆ S, ¬ HasLWalk (S \ C) ∧ C.encard ≤ m

/-- Rename the endpoints of a labeled edge. -/
def Edge.map (r : V → W) (f : Edge V) : Edge W := (r f.1, f.2.1, r f.2.2)

/-- The nodes occurring in a set of labeled edges. -/
def nodes (S : Set (Edge V)) : Set V := {v | ∃ f ∈ S, f.1 = v ∨ f.2.2 = v}

private theorem edgeMap_injOn {r : V → W} {S : Set (Edge V)} (hinj : Set.InjOn r (nodes S)) :
    Set.InjOn (Edge.map r) S := by
  rintro ⟨u, l, v⟩ hf ⟨u', l', v'⟩ hg h
  simp only [Edge.map, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : u = u' := hinj ⟨_, hf, Or.inl rfl⟩ ⟨_, hg, Or.inl rfl⟩ h1
  have e3 : v = v' := hinj ⟨_, hf, Or.inr rfl⟩ ⟨_, hg, Or.inr rfl⟩ h3
  subst e1 e3 h2
  rfl

/-- Resilience transfers along a renaming of the nodes that is injective on
the nodes in use and maps the edges of `S` onto those of `T`. -/
theorem resLe_transfer (r : V → W) (S : Set (Edge V)) (T : Set (Edge W))
    (hinj : Set.InjOn r (nodes S)) (himg : Edge.map r '' S = T) (m : ℕ∞) :
    ResLe S m ↔ ResLe T m := by
  classical
  have hF := edgeMap_injOn hinj
  constructor
  · rintro ⟨C, hCS, hno, hcard⟩
    refine ⟨Edge.map r '' C, himg ▸ Set.image_mono hCS, ?_, ?_⟩
    · rintro ⟨w, ⟨hmem, hchain⟩, hlab⟩
      apply hno
      have : Nonempty (Edge V) := by
        cases w with
        | nil => simp [Problem.L] at hlab
        | cons f _ =>
          have hf : f ∈ Edge.map r '' S := himg ▸ (hmem f List.mem_cons_self).1
          obtain ⟨f', _, _⟩ := hf
          exact ⟨f'⟩
      let g := Function.invFunOn (Edge.map r) S
      have hgT : ∀ f ∈ T, g f ∈ S ∧ Edge.map r (g f) = f := by
        intro f hf
        rw [← himg] at hf
        exact ⟨Function.invFunOn_mem hf, Function.invFunOn_eq hf⟩
      refine ⟨w.map g, ⟨?_, ?_⟩, ?_⟩
      · intro f hf
        obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
        obtain ⟨hT, hnC⟩ := hmem f' hf'
        refine ⟨(hgT f' hT).1, fun hC => hnC ?_⟩
        exact (hgT f' hT).2 ▸ Set.mem_image_of_mem _ hC
      · refine (List.isChain_map g).2 (hchain.imp_of_mem_imp ?_)
        intro e f he hf hef
        obtain ⟨heS, he'⟩ := hgT e (hmem e he).1
        obtain ⟨hfS, hf'⟩ := hgT f (hmem f hf).1
        apply hinj ⟨_, heS, Or.inr rfl⟩ ⟨_, hfS, Or.inl rfl⟩
        have h1 : r (g e).2.2 = e.2.2 := congrArg (fun p => p.2.2) he'
        have h2 : r (g f).1 = f.1 := congrArg (fun p => p.1) hf'
        rw [h1, h2, hef]
      · rw [List.map_map]
        convert hlab using 1
        refine List.map_congr_left fun f hf => ?_
        exact congrArg (fun p => p.2.1) (hgT f (hmem f hf).1).2
    · rw [(hF.mono hCS).encard_image]
      exact hcard
  · rintro ⟨C, hCT, hno, hcard⟩
    refine ⟨S ∩ Edge.map r ⁻¹' C, Set.inter_subset_left, ?_, ?_⟩
    · rintro ⟨w, ⟨hmem, hchain⟩, hlab⟩
      apply hno
      refine ⟨w.map (Edge.map r), ⟨?_, ?_⟩, ?_⟩
      · intro f hf
        obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
        obtain ⟨hS, hnC⟩ := hmem f' hf'
        exact ⟨himg ▸ Set.mem_image_of_mem _ hS, fun hC => hnC ⟨hS, hC⟩⟩
      · exact List.isChain_map_of_isChain _ (fun e f h => by simp [Edge.map, h]) hchain
      · rw [List.map_map]
        exact hlab
    · have himC : Edge.map r '' (S ∩ Edge.map r ⁻¹' C) = C := by
        apply Set.Subset.antisymm
        · rintro _ ⟨f, ⟨_, hf⟩, rfl⟩
          exact hf
        · intro f hf
          have : f ∈ Edge.map r '' S := himg ▸ hCT hf
          obtain ⟨f', hf', rfl⟩ := this
          exact ⟨f', ⟨hf', hf⟩, rfl⟩
      rw [← (hF.mono Set.inter_subset_left).encard_image, himC]
      exact hcard

/-- A threshold larger than the number of edges can be lowered to it. -/
theorem resLe_min (S : Set (Edge V)) (m : ℕ∞) : ResLe S m ↔ ResLe S (min m S.encard) := by
  constructor
  · rintro ⟨C, hCS, hno, hcard⟩
    exact ⟨C, hCS, hno, le_min hcard (Set.encard_le_encard hCS)⟩
  · rintro ⟨C, hCS, hno, hcard⟩
    exact ⟨C, hCS, hno, hcard.trans (min_le_left _ _)⟩

end Generic

/-! ### The problem on structures -/

section Structures

variable (A : Type) [L.Structure A]

/-- The facts of a structure: the labeled edges `(u, ℓ, v)` such that
`u --ℓ--> v` holds in the edge relation of `ℓ`. -/
def facts : Set (Edge A) := {f | RelMap (edgeRel f.2.1) ![f.1, f.2.2]}

/-- The marked elements of a structure; their number is the threshold. -/
def marks : Set A := {a | RelMap rgMarked ![a]}

/-- The semantics on structures: some set of at most as many facts as there
are marked elements is a contingency set, i.e. leaves no `axb`- or
`cxd`-walk once removed. -/
def Holds : Prop := ResLe (facts A) (marks A).encard

end Structures

/-- The semantics on structures is transported along isomorphisms. -/
theorem holds_of_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Holds A → Holds B := by
  intro h
  have hfacts : Edge.map e '' facts A = facts B := by
    ext ⟨u, l, v⟩
    constructor
    · rintro ⟨⟨u', l', v'⟩, hf, hmap⟩
      simp only [Edge.map, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl, rfl⟩ := hmap
      change RelMap (edgeRel l') ![e u', e v']
      have := e.map_rel (edgeRel l') ![u', v']
      rw [show (e ∘ ![u', v']) = ![e u', e v'] by ext i; fin_cases i <;> rfl] at this
      exact this.mpr hf
    · intro hf
      refine ⟨⟨e.symm u, l, e.symm v⟩, ?_, by simp [Edge.map]⟩
      change RelMap (edgeRel l) ![e.symm u, e.symm v]
      have := e.map_rel (edgeRel l) ![e.symm u, e.symm v]
      rw [show (e ∘ ![e.symm u, e.symm v]) = ![u, v] by ext i; fin_cases i <;> simp] at this
      exact this.mp hf
  have hmarks : e '' marks A = marks B := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      change RelMap rgMarked ![e a]
      have := e.map_rel rgMarked ![a]
      rw [show (e ∘ ![a]) = ![e a] by ext i; fin_cases i; rfl] at this
      exact this.mpr ha
    · intro hb
      refine ⟨e.symm b, ?_, by simp⟩
      change RelMap rgMarked ![e.symm b]
      have := e.map_rel rgMarked ![e.symm b]
      rw [show (e ∘ ![e.symm b]) = ![b] by ext i; fin_cases i; simp] at this
      exact this.mp hb
  unfold Holds at h ⊢
  rw [← hmarks, e.injective.encard_image]
  exact (resLe_transfer e _ _ (e.injective.injOn) hfacts _).mp h

/-- `Res_set(axb|cxd)` on finite structures of `Spec.L`. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-- The well-formedness sentence: every structure of `Spec.L` is read as a
database (its edges) and a threshold (its number of marked elements), so the
condition is `⊤`. -/
def wfSentence : L.Sentence := ⊤

/-- The well-formed structures: all of them. -/
def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- Every structure is well-formed. -/
theorem wellFormed_holds (A : Type) [L.Structure A] : wellFormed A := by
  simp [wellFormed, wfSentence, Sentence.Realize, Formula.Realize]

/-! ### The concrete problem in the generic form -/

private theorem satisfies_iff (D : Problem.Database) :
    Problem.Satisfies Problem.L D ↔ HasLWalk (↑D : Set (Edge ℕ)) :=
  Iff.rfl

/-- `Problem.IsYes` is the generic resilience bound on the facts of the
database. -/
theorem isYes_iff (I : Problem.Instance) :
    Problem.IsYes I ↔ ResLe (↑I.db : Set (Edge ℕ)) I.k := by
  classical
  constructor
  · rintro ⟨D', ⟨hsub, hno⟩, hcard⟩
    refine ⟨↑D', Finset.coe_subset.mpr hsub, ?_, ?_⟩
    · rw [← Finset.coe_sdiff]
      exact hno
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hcard
  · rintro ⟨C, hC, hno, hcard⟩
    have hCe : (↑(I.db.filter (· ∈ C)) : Set (Edge ℕ)) = C := by
      ext f
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hC h, h⟩⟩
    refine ⟨I.db.filter (· ∈ C), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · rw [satisfies_iff, Finset.coe_sdiff, hCe]
      exact hno
    · rw [← hCe, Set.encard_coe_eq_coe_finsetCard] at hcard
      exact_mod_cast hcard

/-! ### The encoding -/

/-- The active domain of a database: the nodes occurring in its facts. -/
def adom (I : Problem.Instance) : Finset ℕ :=
  I.db.image Problem.Fact.tail ∪ I.db.image Problem.Fact.head

/-- The threshold, capped at the number of facts (a contingency set never has
more facts than the database). -/
def cappedK (I : Problem.Instance) : ℕ := min I.k I.db.card

/-- The universe of an encoded instance: the nodes of its active domain, and
`Problem.size I` padding cells (one per unit of the textbook size). -/
abbrev Univ (I : Problem.Instance) : Type := {v : ℕ // v ∈ adom I} ⊕ Fin (Problem.size I)

/-- The edge relation of letter `l` on the encoded universe: two nodes `u`,
`v` with `(u, l, v)` a fact of the database. -/
def edgeBool (I : Problem.Instance) (l : Problem.Letter) (p q : Univ I) : Bool :=
  match p, q with
  | .inl u, .inl v => decide ((u.1, l, v.1) ∈ I.db)
  | _, _ => false

/-- The marked set on the encoded universe: the first `min k |D|` padding
cells. -/
def markBool (I : Problem.Instance) (p : Univ I) : Bool :=
  match p with
  | .inl _ => false
  | .inr j => decide (j.1 < cappedK I)

/-- The encoder: a plain computable definition. -/
def relBool (I : Problem.Instance) {n : ℕ} (R : L.Relations n) : (Fin n → Univ I) → Bool :=
  match n, R with
  | _, .edgeA => fun x => edgeBool I .a (x 0) (x 1)
  | _, .edgeX => fun x => edgeBool I .x (x 0) (x 1)
  | _, .edgeB => fun x => edgeBool I .b (x 0) (x 1)
  | _, .edgeC => fun x => edgeBool I .c (x 0) (x 1)
  | _, .edgeD => fun x => edgeBool I .d (x 0) (x 1)
  | _, .marked => fun x => markBool I (x 0)

private theorem card_le_size (I : Problem.Instance) : I.db.card ≤ Problem.size I := by
  unfold Problem.size
  have : I.db.card ≤ ∑ f ∈ I.db,
      (Problem.bitLength f.tail + 1 + Problem.bitLength f.head) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => by omega
  omega

private theorem adom_card_le (I : Problem.Instance) : (adom I).card ≤ 2 * I.db.card := by
  unfold adom
  have h1 := Finset.card_union_le (I.db.image Problem.Fact.tail) (I.db.image Problem.Fact.head)
  have h2 := Finset.card_image_le (s := I.db) (f := Problem.Fact.tail)
  have h3 := Finset.card_image_le (s := I.db) (f := Problem.Fact.head)
  omega

private theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (adom I).card + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe]

/-- The encoding of instances of `Res_set(axb|cxd)`: the active domain plus
`Problem.size I` padding cells, the first `min k |D|` of them marked. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have := adom_card_le I
    have := card_le_size I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

/-- The size of the encoding is the textbook size `Problem.size`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Faithfulness -/

section Faithful

variable (I : Problem.Instance)

private theorem enc_relMap_edge (l : Problem.Letter) (p q : encoding.Univ I) :
    RelMap (edgeRel l) ![p, q] ↔ edgeBool I l p q = true := by
  cases l <;> rfl

private theorem enc_relMap_mark (p : encoding.Univ I) :
    RelMap rgMarked ![p] ↔ markBool I p = true :=
  Iff.rfl

/-- The node renaming of the encoded universe: a node is its number, a
padding cell is sent anywhere. -/
private def encNode : encoding.Univ I → ℕ
  | .inl u => u.1
  | .inr _ => 0

private theorem enc_facts_inl {f : Edge (encoding.Univ I)} (hf : f ∈ facts (encoding.Univ I)) :
    (∃ u, f.1 = .inl u) ∧ ∃ v, f.2.2 = .inl v := by
  obtain ⟨p, l, q⟩ := f
  change RelMap (edgeRel l) ![p, q] at hf
  rw [enc_relMap_edge] at hf
  rcases p with p | p <;> rcases q with q | q
  · exact ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
  all_goals simp [edgeBool] at hf

private theorem enc_nodes_inj : Set.InjOn (encNode I) (nodes (facts (encoding.Univ I))) := by
  have key : ∀ p ∈ nodes (facts (encoding.Univ I)), ∃ u, p = .inl u := by
    rintro p ⟨f, hf, h | h⟩
    · obtain ⟨⟨u, hu⟩, _⟩ := enc_facts_inl I hf
      exact ⟨u, h ▸ hu⟩
    · obtain ⟨_, ⟨v, hv⟩⟩ := enc_facts_inl I hf
      exact ⟨v, h ▸ hv⟩
  intro p hp q hq h
  obtain ⟨u, rfl⟩ := key p hp
  obtain ⟨v, rfl⟩ := key q hq
  exact congrArg Sum.inl (Subtype.ext h)

private theorem enc_facts_image :
    Edge.map (encNode I) '' facts (encoding.Univ I) = (↑I.db : Set (Edge ℕ)) := by
  ext ⟨u, l, v⟩
  constructor
  · rintro ⟨⟨p, l', q⟩, hf, hmap⟩
    change RelMap (edgeRel l') ![p, q] at hf
    rw [enc_relMap_edge] at hf
    cases p with
    | inr _ => simp [edgeBool] at hf
    | inl p =>
      cases q with
      | inr _ => simp [edgeBool] at hf
      | inl q =>
        simp only [Edge.map, encNode, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl, rfl⟩ := hmap
        simpa [edgeBool] using hf
  · intro hf
    have hu : u ∈ adom I := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)
    have hv : v ∈ adom I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)
    refine ⟨⟨.inl ⟨u, hu⟩, l, .inl ⟨v, hv⟩⟩, ?_, rfl⟩
    exact (enc_relMap_edge I l _ _).mpr (by simpa [edgeBool] using hf)

private theorem markSet_encard :
    {p : Univ I | markBool I p = true}.encard = cappedK I := by
  have hm : {p : Univ I | markBool I p = true} =
      Sum.inr '' (↑(Finset.univ.filter fun j : Fin (Problem.size I) => j.1 < cappedK I)) := by
    ext p
    rcases p with u | j
    · simp [markBool]
    · simp [markBool]
  rw [hm, Sum.inr_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Fin.card_filter_val_lt]
  have : cappedK I ≤ Problem.size I := (min_le_right _ _).trans (card_le_size I)
  rw [min_eq_right this]

private theorem enc_marks_encard :
    (marks (encoding.Univ I)).encard = cappedK I :=
  markSet_encard I

/-- The encoding is faithful, already for the problem alone. -/
theorem faithful_problem : encoding.Faithful Problem.IsYes problem := by
  intro I
  change Problem.IsYes I ↔ Holds (encoding.Univ I)
  unfold Holds
  rw [isYes_iff, enc_marks_encard,
    resLe_transfer (encNode I) _ _ (enc_nodes_inj I) (enc_facts_image I),
    resLe_min, Set.encard_coe_eq_coe_finsetCard, cappedK]
  rfl

end Faithful

/-- The encoding is faithful for the problem on well-formed structures. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) :=
  faithful_problem.inf wellFormed fun _ => wellFormed_holds _

/-! ### The decoding -/

section Decoding

variable (S : FinPresentation L)

/-- The facts of a presented structure, as a database on the node numbers
`0, …, card - 1`. -/
def decDb : Problem.Database :=
  ((Finset.univ : Finset (Fin S.card × Problem.Letter × Fin S.card)).filter
      fun f => S.relBool (edgeRel f.2.1) ![f.1, f.2.2]).image (Edge.map Fin.val)

/-- The threshold of a presented structure: its number of marked elements. -/
def decK : ℕ :=
  ((Finset.univ : Finset (Fin S.card)).filter fun j => S.relBool rgMarked ![j]).card

/-- The decoder: a plain computable definition, total on all presentations. -/
def dec : Problem.Instance := ⟨decDb S, decK S⟩

private theorem dec_facts_image :
    Edge.map Fin.val '' facts (Fin S.card) = (↑(decDb S) : Set (Edge ℕ)) := by
  rw [decDb, Finset.coe_image]
  congr 1
  ext f
  simp [facts]

private theorem dec_marks_encard : (marks (Fin S.card)).encard = decK S := by
  rw [decK, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext j
  simp [marks]

/-- A presented structure and its decoded instance have the same answer. -/
theorem dec_sound : Problem.IsYes (dec S) ↔ problem (Fin S.card) := by
  change _ ↔ Holds (Fin S.card)
  unfold Holds
  rw [isYes_iff, dec_marks_encard,
    resLe_transfer Fin.val _ _ (Fin.val_injective.injOn) (dec_facts_image S)]
  rfl

end Decoding

/-- The decoding of structures into concrete instances: every presented
structure decodes, to the database of its edges on the node numbers and the
number of its marked elements. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := fun S => some (dec S)
  sound := fun S i hi => by
    cases Option.mem_def.mp hi
    exact dec_sound S
  total := fun _ _ _ => rfl

end Spec

/-- **Proposition 4.12** (Amarilli, Gatterbauer, Makhija, Monet, PODS 2025):
`Res_set(axb|cxd)` is NP-hard, here under first-order reductions, on the
well-formed structures of `Spec.L`. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
