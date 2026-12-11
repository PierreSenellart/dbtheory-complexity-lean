import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Hierarchy

/-!
# `RES_set(abcd|be|ef)` on finite structures

The problem of `Problem.lean` stated over finite relational structures with the
DescriptiveComplexity library:

* `Spec.L`: one binary relation symbol per letter of `Σ = {a, b, c, d, e, f}`
  (the graph database read as a relational database over an arity-two
  signature) and one unary symbol `marked`, whose cardinality is the budget `k`
  (unary representation of numbers);
* `Spec.problem`: some set of at most `|marked|` facts meets every `L`-walk;
* `Spec.wfSentence`: the well-formedness sentence, `⊤`, since every finite
  structure is read as an instance;
* `Spec.encoding`: the universe of an instance `I` is `Fin (Problem.size I)`;
  the nodes of the active domain occupy the first elements (in increasing
  order) and the budget, capped at `|D|`, is the initial segment of length
  `min k |D|`;
* `Spec.faithful` and `Spec.decoding`: the two directions between concrete
  instances and structures.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ### The alphabet as a finite type -/

/-- The six letters of `Σ`, listed. -/
def allLetters : Finset Letter := {.a, .b, .c, .d, .e, .f}

instance : Fintype Letter := ⟨allLetters, fun x => by cases x <;> decide⟩

/-! ### The vocabulary -/

/-- The relation symbols: `edge x` (binary) for each letter `x`, and the unary
`marked`, whose cardinality carries the budget. -/
inductive Rel : ℕ → Type
  /-- `edge x u v`: the fact `u --x--> v`. -/
  | edge : Letter → Rel 2
  /-- `marked a`: the element `a` belongs to the marked set carrying the
  budget `k`. -/
  | marked : Rel 1

/-- The relational vocabulary of graph databases over `Σ` with a budget. -/
def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The relation symbol of the facts labeled `x`. -/
abbrev edgeSym (x : Letter) : L.Relations 2 := Rel.edge x

/-- The relation symbol of the marked set. -/
abbrev markedSym : L.Relations 1 := Rel.marked

/-! ### Walks in a set of facts over an arbitrary node type -/

/-- `WalkFrom F u w`: the set of facts `F` contains a walk starting at `u`
labeled by `w` (the analogue of `Problem.HasWalkFrom` over any node type). -/
def WalkFrom {V : Type} (F : Set (V × Letter × V)) : V → List Letter → Prop
  | _, [] => True
  | u, x :: w => ∃ v : V, (u, x, v) ∈ F ∧ WalkFrom F v w

/-- The Boolean query `Q_L` on a set of facts: some `L`-walk exists, for
`L = abcd | be | ef` (`Problem.lang`). -/
def Sat {V : Type} (F : Set (V × Letter × V)) : Prop :=
  ∃ α ∈ lang, ∃ u : V, WalkFrom F u α

/-! ### The problem on structures -/

section Problem

variable (A : Type) [L.Structure A]

/-- The facts of a structure: the triples `(u, x, v)` with `edge x u v`. -/
def Facts : Set (A × Letter × A) :=
  {t | RelMap (edgeSym t.2.1) ![t.1, t.2.2]}

/-- The marked set of a structure; its cardinality is the budget. -/
def Marked : Set A :=
  {a | RelMap markedSym ![a]}

/-- The yes-instances: the structure is finite and some set `C` of its facts,
of cardinality at most the number of marked elements, is a contingency set:
removing it leaves no `L`-walk. -/
def ResYes : Prop :=
  Finite A ∧ ∃ C ⊆ Facts A, C.ncard ≤ (Marked A).ncard ∧ ¬ Sat (Facts A \ C)

end Problem

/-! ### Transport of walks along node maps -/

section Transport

variable {V W : Type}

/-- Rename the two nodes of a fact. -/
def mapFact (f : V → W) (t : V × Letter × V) : W × Letter × W :=
  (f t.1, t.2.1, f t.2.2)

/-- The nodes incident to some fact of `E`. -/
def Nodes (E : Set (V × Letter × V)) : Set V :=
  {v | ∃ t ∈ E, t.1 = v ∨ t.2.2 = v}

theorem walkFrom_image (f : V → W) (E : Set (V × Letter × V)) :
    ∀ (w : List Letter) (u : V), WalkFrom E u w → WalkFrom (mapFact f '' E) (f u) w
  | [], _, _ => trivial
  | x :: w, u, ⟨v, hv, hw⟩ => ⟨f v, ⟨(u, x, v), hv, rfl⟩, walkFrom_image f E w v hw⟩

theorem walkFrom_of_image (f : V → W) (E : Set (V × Letter × V))
    (hf : Set.InjOn f (Nodes E)) :
    ∀ (w : List Letter) (u : V), u ∈ Nodes E →
      WalkFrom (mapFact f '' E) (f u) w → WalkFrom E u w
  | [], _, _, _ => trivial
  | x :: w, u, hu, ⟨v', ⟨t, ht, hteq⟩, hw⟩ => by
    obtain ⟨t1, tx, t2⟩ := t
    simp only [mapFact, Prod.mk.injEq] at hteq
    obtain ⟨h1, rfl, rfl⟩ := hteq
    have ht1 : t1 ∈ Nodes E := ⟨_, ht, Or.inl rfl⟩
    have ht2 : t2 ∈ Nodes E := ⟨_, ht, Or.inr rfl⟩
    obtain rfl := hf ht1 hu h1
    exact ⟨t2, ht, walkFrom_of_image f E hf w t2 ht2 hw⟩

theorem lang_ne_nil : ∀ α ∈ lang, α ≠ [] := by
  intro α hα
  simp only [lang, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl <;> simp

theorem sat_image_iff (f : V → W) (E : Set (V × Letter × V))
    (hf : Set.InjOn f (Nodes E)) : Sat (mapFact f '' E) ↔ Sat E := by
  constructor
  · rintro ⟨α, hα, u', hw⟩
    obtain ⟨x, w, rfl⟩ := List.exists_cons_of_ne_nil (lang_ne_nil α hα)
    obtain ⟨v', ⟨t, ht, hteq⟩, _⟩ := id hw
    have hu : f t.1 = u' := congrArg Prod.fst hteq
    subst hu
    exact ⟨x :: w, hα, t.1, walkFrom_of_image f E hf _ _ ⟨t, ht, Or.inl rfl⟩ hw⟩
  · rintro ⟨α, hα, u, hw⟩
    exact ⟨α, hα, f u, walkFrom_image f E α u hw⟩

theorem nodes_mono {E E' : Set (V × Letter × V)} (h : E' ⊆ E) : Nodes E' ⊆ Nodes E :=
  fun _ ⟨t, ht, hv⟩ => ⟨t, h ht, hv⟩

theorem injOn_mapFact (f : V → W) (E : Set (V × Letter × V))
    (hf : Set.InjOn f (Nodes E)) : Set.InjOn (mapFact f) E := by
  rintro ⟨u, x, v⟩ hs ⟨u', x', v'⟩ hs' heq
  simp only [mapFact, Prod.mk.injEq] at heq
  obtain ⟨h1, rfl, h2⟩ := heq
  have e1 : u = u' := hf (⟨_, hs, Or.inl rfl⟩ : u ∈ Nodes E) ⟨_, hs', Or.inl rfl⟩ h1
  have e2 : v = v' := hf (⟨_, hs, Or.inr rfl⟩ : v ∈ Nodes E) ⟨_, hs', Or.inr rfl⟩ h2
  rw [e1, e2]

/-- Contingency sets transport along a renaming of nodes that is injective on
the nodes of the facts. -/
theorem res_image_iff (f : V → W) (E : Set (V × Letter × V))
    (hf : Set.InjOn f (Nodes E)) (m : ℕ) :
    (∃ C ⊆ mapFact f '' E, C.ncard ≤ m ∧ ¬ Sat (mapFact f '' E \ C)) ↔
      (∃ C ⊆ E, C.ncard ≤ m ∧ ¬ Sat (E \ C)) := by
  have hg := injOn_mapFact f E hf
  have key : ∀ C ⊆ E, (mapFact f '' C).ncard ≤ m ∧ ¬ Sat (mapFact f '' E \ mapFact f '' C) ↔
      C.ncard ≤ m ∧ ¬ Sat (E \ C) := by
    intro C hC
    rw [(hg.mono hC).ncard_image, ← hg.image_sdiff_subset hC,
      sat_image_iff f (E \ C) (hf.mono (nodes_mono Set.sdiff_subset))]
  constructor
  · rintro ⟨C', hC', h⟩
    have hC : E ∩ mapFact f ⁻¹' C' ⊆ E := Set.inter_subset_left
    have himg : mapFact f '' (E ∩ mapFact f ⁻¹' C') = C' := by
      rw [Set.image_inter_preimage]
      exact Set.inter_eq_right.mpr hC'
    refine ⟨_, hC, (key _ hC).mp ?_⟩
    rw [himg]
    exact h
  · rintro ⟨C, hC, h⟩
    exact ⟨mapFact f '' C, Set.image_mono hC, (key C hC).mpr h⟩

end Transport

/-! ### Isomorphism-invariance and the bundled problem -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B]

theorem facts_equiv (e : A ≃[L] B) : Facts B = mapFact e '' Facts A := by
  ext ⟨u, x, v⟩
  constructor
  · intro h
    refine ⟨(e.symm u, x, e.symm v), ?_, ?_⟩
    · have h' : RelMap (edgeSym x) ![u, v] := h
      change RelMap (edgeSym x) ![e.symm u, e.symm v]
      rw [relMap_equiv₂ e]
      simpa using h'
    · simp [mapFact]
  · rintro ⟨⟨u', x', v'⟩, h, heq⟩
    simp only [mapFact, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact (relMap_equiv₂ e (edgeSym x') u' v').mp h

theorem resYes_iso (e : A ≃[L] B) : ResYes A ↔ ResYes B := by
  have hm : (Marked A).ncard = (Marked B).ncard :=
    ncard_setOf_equiv e.toEquiv fun a => relMap_equiv₁ e markedSym a
  unfold ResYes
  rw [facts_equiv e, res_image_iff e (Facts A) (e.injective.injOn), hm]
  exact and_congr e.toEquiv.finite_iff Iff.rfl

end Iso

/-- `RES_set(abcd|be|ef)` on finite structures: some contingency set of at
most `|marked|` facts exists. -/
def problem : DecisionProblem L where
  Holds := fun A _ => ResYes A
  iso_invariant := fun e => resYes_iso e

/-! ### Well-formedness -/

/-- The well-formedness sentence: every finite structure of the vocabulary is
read as an instance, so the condition is `⊤`. -/
def wfSentence : L.Sentence := ⊤

/-- Well-formed structures: those satisfying `wfSentence`. -/
def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem wellFormed_holds (A : Type) [L.Structure A] : wellFormed A := by
  change Sentence.Realize A ⊤
  simp [Sentence.Realize]

/-! ### The encoding -/

/-- The active domain of a database: the nodes incident to some fact. -/
def adom (D : Database) : Finset ℕ :=
  D.image (fun t => t.1) ∪ D.image (fun t => t.2.2)

/-- The position of a node among the active domain, in increasing order: the
number of nodes of the active domain below it. -/
def rank (D : Database) (u : ℕ) : ℕ :=
  ((adom D).filter (· < u)).card

/-- The budget written in the encoding: `k` capped at the number of facts. -/
def cappedK (I : Instance) : ℕ := min I.k I.db.card

/-- The encoder. On the universe `Fin (Problem.size I)`, `edge x i j` holds iff
some fact `u --x--> v` of `I.db` has `rank u = i` and `rank v = j`, and
`marked i` holds iff `i < min k |D|`. -/
def encRelBool (I : Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → Fin (size I)) → Bool
  | _, .edge x => fun t =>
      decide (∃ s ∈ I.db, s.2.1 = x ∧ rank I.db s.1 = (t 0).val ∧ rank I.db s.2.2 = (t 1).val)
  | _, .marked => fun t => decide ((t 0).val < cappedK I)

/-- The encoding of instances: universe `Fin (Problem.size I)`, relations
computed by `encRelBool`. -/
def encoding : Encoding L Instance where
  size := size
  Univ := fun I => Fin (size I)
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRelBool I R
  card_le := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Faithfulness -/

theorem hasWalkFrom_iff (D : Database) :
    ∀ (w : List Letter) (u : ℕ), HasWalkFrom D u w ↔ WalkFrom (↑D : Set Fact) u w
  | [], _ => Iff.rfl
  | _ :: w, _ => exists_congr fun v => and_congr Iff.rfl (hasWalkFrom_iff D w v)

theorem satisfies_iff (D : Database) : Satisfies D ↔ Sat (↑D : Set Fact) :=
  exists_congr fun α => and_congr Iff.rfl (exists_congr fun u => hasWalkFrom_iff D α u)

/-- The concrete yes-instances, over the set of facts. -/
theorem isYes_iff_set (I : Instance) :
    IsYes I ↔ ∃ C ⊆ (↑I.db : Set Fact), C.ncard ≤ I.k ∧ ¬ Sat ((↑I.db : Set Fact) \ C) := by
  classical
  constructor
  · rintro ⟨D', hD', hk, hs⟩
    refine ⟨↑D', Finset.coe_subset.mpr hD', by rwa [Set.ncard_coe_finset], ?_⟩
    rwa [← Finset.coe_sdiff, ← satisfies_iff]
  · rintro ⟨C, hC, hk, hs⟩
    have hCe : (↑(I.db.filter (· ∈ C)) : Set Fact) = C := by
      ext t
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hC h, h⟩⟩
    refine ⟨I.db.filter (· ∈ C), Finset.filter_subset _ _, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, hCe]
      exact hk
    · rw [satisfies_iff, Finset.coe_sdiff, hCe]
      exact hs

theorem isYes_iff_capped (I : Instance) :
    IsYes I ↔ ∃ C ⊆ (↑I.db : Set Fact), C.ncard ≤ cappedK I ∧
      ¬ Sat ((↑I.db : Set Fact) \ C) := by
  rw [isYes_iff_set]
  refine exists_congr fun C => ?_
  refine ⟨fun ⟨hC, hk, hs⟩ => ⟨hC, ?_, hs⟩, fun ⟨hC, hk, hs⟩ => ⟨hC, le_trans hk (min_le_left _ _), hs⟩⟩
  have hle : C.ncard ≤ I.db.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hC (Finset.finite_toSet _)
  exact le_min hk hle

theorem mem_adom_of_mem {D : Database} {t : Fact} (ht : t ∈ D) :
    t.1 ∈ adom D ∧ t.2.2 ∈ adom D := by
  simp only [adom, Finset.mem_union, Finset.mem_image]
  exact ⟨Or.inl ⟨t, ht, rfl⟩, Or.inr ⟨t, ht, rfl⟩⟩

theorem rank_lt_card {D : Database} {u : ℕ} (hu : u ∈ adom D) : rank D u < (adom D).card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := Finset.mem_filter.mp (h hu)
  exact lt_irrefl u this.2

theorem rank_strictMono {D : Database} {u v : ℕ} (hu : u ∈ adom D) (huv : u < v) :
    rank D u < rank D v := by
  refine Finset.card_lt_card ⟨?_, fun h => ?_⟩
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, lt_trans hw.2 huv⟩
  · have := Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hu, huv⟩))
    exact lt_irrefl u this.2

theorem rank_injOn (D : Database) {u v : ℕ} (hu : u ∈ adom D) (hv : v ∈ adom D)
    (h : rank D u = rank D v) : u = v := by
  rcases lt_trichotomy u v with huv | huv | huv
  · exact absurd h (rank_strictMono hu huv).ne
  · exact huv
  · exact absurd h (rank_strictMono hv huv).ne'

theorem adom_card_le (D : Database) : (adom D).card ≤ 2 * D.card := by
  calc (adom D).card ≤ (D.image fun t => t.1).card + (D.image fun t => t.2.2).card :=
        Finset.card_union_le _ _
    _ ≤ D.card + D.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * D.card := by ring

theorem card_lt_size (I : Instance) : 2 * I.db.card < size I := by
  have h1 : ∀ x ∈ I.db, 3 ≤ bitLength x.1 + 1 + bitLength x.2.2 := by
    intro x _
    have := le_max_left 1 (Nat.size x.1)
    have := le_max_left 1 (Nat.size x.2.2)
    simp only [bitLength]
    omega
  have h2 : 3 * I.db.card ≤ ∑ x ∈ I.db, (bitLength x.1 + 1 + bitLength x.2.2) := by
    have := Finset.card_nsmul_le_sum I.db _ 3 h1
    simpa [mul_comm] using this
  have h3 : 1 ≤ bitLength I.k := le_max_left _ _
  simp only [size]
  omega

/-- The placement of nodes in the encoded universe: a node of the active
domain goes to its rank. -/
def place (I : Instance) (u : ℕ) : encoding.Univ I :=
  (⟨min (rank I.db u) (size I - 1), by have := card_lt_size I; omega⟩ : Fin (size I))

theorem place_val (I : Instance) {u : ℕ} (hu : u ∈ adom I.db) :
    (place I u : Fin (size I)).val = rank I.db u := by
  have h1 := rank_lt_card hu
  have h2 := adom_card_le I.db
  have h3 := card_lt_size I
  simp only [place]
  omega

theorem nodes_coe (D : Database) : Nodes (↑D : Set Fact) ⊆ ↑(adom D) := by
  rintro v ⟨t, ht, hv⟩
  have := mem_adom_of_mem (Finset.mem_coe.mp ht)
  rcases hv with rfl | rfl
  · exact this.1
  · exact this.2

theorem place_injOn (I : Instance) : Set.InjOn (place I) (Nodes (↑I.db : Set Fact)) := by
  intro u hu v hv h
  have hu' := nodes_coe I.db hu
  have hv' := nodes_coe I.db hv
  have : (place I u : Fin (size I)).val = (place I v : Fin (size I)).val :=
    congrArg (fun z : Fin (size I) => z.val) h
  rw [place_val I hu', place_val I hv'] at this
  exact rank_injOn I.db hu' hv' this

theorem facts_encoding (I : Instance) :
    Facts (encoding.Univ I) = mapFact (place I) '' (↑I.db : Set Fact) := by
  ext ⟨(i : Fin (size I)), x, (j : Fin (size I))⟩
  change decide (∃ s ∈ I.db, s.2.1 = x ∧ rank I.db s.1 = i.val ∧ rank I.db s.2.2 = j.val) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hx, h1, h2⟩
    have hm := mem_adom_of_mem hs
    refine ⟨s, hs, ?_⟩
    change (place I s.1, s.2.1, place I s.2.2) = ((i : encoding.Univ I), x, (j : encoding.Univ I))
    have e1 : (place I s.1 : Fin (size I)) = i := Fin.ext (by rw [place_val I hm.1, h1])
    have e2 : (place I s.2.2 : Fin (size I)) = j := Fin.ext (by rw [place_val I hm.2, h2])
    rw [e1, e2, hx]
    rfl
  · rintro ⟨s, hs, hst⟩
    have hm := mem_adom_of_mem hs
    change (place I s.1, s.2.1, place I s.2.2) = ((i : encoding.Univ I), x, (j : encoding.Univ I))
      at hst
    have e1 := congrArg Prod.fst hst
    have e2 := congrArg (fun z => z.2.1) hst
    have e3 := congrArg (fun z => z.2.2) hst
    dsimp only at e1 e2 e3
    refine ⟨s, hs, e2, ?_, ?_⟩
    · rw [← place_val I hm.1]
      exact congrArg (fun z : Fin (size I) => z.val) e1
    · rw [← place_val I hm.2]
      exact congrArg (fun z : Fin (size I) => z.val) e3

theorem marked_encoding (I : Instance) : (Marked (encoding.Univ I)).ncard = cappedK I := by
  have h : Marked (encoding.Univ I) = initSeg (size I) (cappedK I) := by
    ext (i : Fin (size I))
    change encRelBool I markedSym ![i] = true ↔ (i : ℕ) < cappedK I
    simp [encRelBool]
  rw [h]
  have := card_lt_size I
  have : cappedK I ≤ I.db.card := min_le_right _ _
  exact ncard_initSeg _ _ (by omega)

/-- The encoding is faithful: an instance is a yes-instance iff its encoded
structure is a well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  change IsYes I ↔ wellFormed (encoding.Univ I) ∧ ResYes (encoding.Univ I)
  rw [isYes_iff_capped, ResYes, facts_encoding, marked_encoding,
    ← res_image_iff (place I) _ (place_injOn I)]
  exact ⟨fun h => ⟨wellFormed_holds _, Finite.of_fintype _, h⟩, fun h => h.2.2⟩

/-! ### The decoding -/

/-- The facts of a presented structure, as a database whose nodes are the
indices of the elements. -/
def decDb (S : FinPresentation L) : Database :=
  ((Finset.univ : Finset (Fin S.card × Letter × Fin S.card)).filter
      fun t => S.relBool (edgeSym t.2.1) ![t.1, t.2.2]).image
    fun t => (t.1.val, t.2.1, t.2.2.val)

/-- The budget of a presented structure: the number of marked elements. -/
def decK (S : FinPresentation L) : ℕ :=
  ((Finset.univ : Finset (Fin S.card)).filter fun a => S.relBool markedSym ![a]).card

/-- The decoder: every presentation is read as the instance with its facts
(nodes renamed to their indices) and the number of its marked elements as
budget. -/
def decode (S : FinPresentation L) : Option Instance :=
  some ⟨decDb S, decK S⟩

theorem decDb_coe (S : FinPresentation L) :
    (↑(decDb S) : Set Fact) = mapFact Fin.val '' Facts (Fin S.card) := by
  ext t
  simp only [decDb, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

theorem decK_eq (S : FinPresentation L) : decK S = (Marked (Fin S.card)).ncard := by
  rw [decK, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

theorem decode_sound (S : FinPresentation L) (I : Instance) (hI : I ∈ decode S) :
    (IsYes I ↔ (wellFormed ⊓ problem) (Fin S.card)) := by
  simp only [decode, Option.mem_def, Option.some.injEq] at hI
  subst hI
  change _ ↔ wellFormed (Fin S.card) ∧ ResYes (Fin S.card)
  rw [isYes_iff_set, ResYes]
  dsimp only
  rw [decDb_coe, decK_eq, res_image_iff Fin.val _ (Fin.val_injective.injOn)]
  exact ⟨fun h => ⟨wellFormed_holds _, Finite.of_fintype _, h⟩, fun h => h.2.2⟩

/-- The decoding of (well-formed) structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun S I hI => by
    rw [decode_sound S I hI]
    exact ⟨fun h => h.2, fun h => ⟨wellFormed_holds _, h⟩⟩
  total := fun _ _ _ => rfl

/-! ### Runs of the encoder and the decoder on a small instance -/

/-- A small instance: facts `0 --a--> 5`, `5 --b--> 7`, `7 --e--> 2`, budget
`1`. Its size is `5 + 7 + 6 + 1 = 19`, its active domain `{0, 2, 5, 7}` is
placed at `0, 1, 2, 3`. -/
def exampleInstance : Instance := ⟨{(0, .a, 5), (5, .b, 7), (7, .e, 2)}, 1⟩

/-- A presentation on three elements with facts `0 --b--> 1`, `1 --e--> 2`,
and the element `0` marked. -/
def examplePres : FinPresentation L where
  card := 3
  relBool := fun {_} R =>
    match R with
    | .edge .b => fun t => t 0 == 0 && t 1 == 1
    | .edge .e => fun t => t 0 == 1 && t 1 == 2
    | .edge _ => fun _ => false
    | .marked => fun t => t 0 == 0

section
set_option linter.hashCommand false

#guard size exampleInstance == 19
#guard encoding.relBool exampleInstance (edgeSym .b) (![2, 3] : Fin 2 → Fin 19)
#guard encoding.relBool exampleInstance (edgeSym .a) (![0, 2] : Fin 2 → Fin 19)
#guard encoding.relBool exampleInstance (edgeSym .e) (![3, 1] : Fin 2 → Fin 19)
#guard !encoding.relBool exampleInstance (edgeSym .e) (![2, 3] : Fin 2 → Fin 19)
#guard encoding.relBool exampleInstance markedSym (![0] : Fin 1 → Fin 19)
#guard !encoding.relBool exampleInstance markedSym (![1] : Fin 1 → Fin 19)
#guard (decode examplePres).map (·.db) == some {(0, .b, 1), (1, .e, 2)}
#guard (decode examplePres).map (·.k) == some 1

end

end Spec

/-- Proposition 7.8 (first language): `RES_set(abcd|be|ef)` is NP-hard, on
well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
