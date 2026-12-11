import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# WhyMultiplicity_UN[Q] on finite structures

The encoding of the instances of `Problem` as finite structures, for a fixed
`q : Problem.Param` (a class `C ∈ {Dat, LDat}` and a Datalog query `Q = (Σ, R)` from `C`).

* The vocabulary `Spec.L q` depends on the fixed query: one relation symbol of arity `ar(P)`
  for each extensional predicate `P ∈ edb(Σ)` (the database facts), one symbol of arity
  `ar(P) + 1` for each `P ∈ edb(Σ)` (the binary digits of the multiplicities of the bag),
  one unary symbol per position of the answer tuple `t̄`, a unary symbol marking the bit
  positions, a binary order on them, and a nullary symbol flagging invalid inputs.
* The universe of an encoded instance is the active domain `dom(D)` (one element per
  constant) followed by `size + 1` bit positions; constants are anonymous elements.
* `Spec.problem q` reads a finite structure back as a concrete instance (`Spec.readP`,
  along any enumeration of its elements) and asks whether that instance is a yes-instance.
* `Spec.wellFormed q` excludes the structures carrying the invalid-input flag.
-/

namespace Spec

open Problem FirstOrder Language Structure DescriptiveComplexity

/-! ## Computable versions of the syntactic notions -/

/-- The predicates occurring in a program, as a finite set. -/
def schF (prog : Program) : Finset ℕ := (prog.atoms.map Atom.pred).toFinset

/-- The intensional predicates of a program, as a finite set. -/
def idbF (prog : Program) : Finset ℕ := (prog.rules.map fun r => r.head.pred).toFinset

/-- The extensional predicates `edb(Σ)` of a program, as a finite set. -/
def edbF (prog : Program) : Finset ℕ := schF prog \ idbF prog

theorem mem_edbF {prog : Program} {P : ℕ} : P ∈ edbF prog ↔ P ∈ prog.edb := by
  simp only [edbF, schF, idbF, Finset.mem_sdiff, List.mem_toFinset, List.mem_map]
  rfl

/-- The active domain `dom(D)` of a database, as a finite set. -/
def domF (D : Finset Fact) : Finset ℕ := D.biUnion fun f => f.args.toFinset

theorem mem_domF {D : Finset Fact} {c : ℕ} : c ∈ domF D ↔ c ∈ dom D := by
  simp only [domF, Finset.mem_biUnion, List.mem_toFinset]
  rfl

/-- The input restrictions `ValidInput`, with the extensional predicates and the active
domain given as finite sets. -/
def ValidF (Q : Query) (x : Instance) : Prop :=
  (∀ f ∈ x.db, f.pred ∈ edbF Q.program ∧ f.args.length = Q.program.arity f.pred) ∧
  x.tuple.length = Q.program.arity Q.answerPred ∧
  (∀ c ∈ x.tuple, c ∈ domF x.db) ∧
  (∀ p ∈ x.bag, p.1 ∈ x.db ∧ 0 < p.2) ∧
  (∀ p ∈ x.bag, ∀ p' ∈ x.bag, p.1 = p'.1 → p.2 = p'.2)

instance (Q : Query) (x : Instance) : Decidable (ValidF Q x) := by
  unfold ValidF; infer_instance

theorem validF_iff {Q : Query} {x : Instance} : ValidF Q x ↔ ValidInput Q x := by
  simp only [ValidF, ValidInput, Program.FactOverEdb, mem_edbF, mem_domF]

/-- The validity test run by the encoder. -/
def validB (Q : Query) (x : Instance) : Bool := decide (ValidF Q x)

theorem validB_iff {Q : Query} {x : Instance} : validB Q x = true ↔ ValidInput Q x := by
  simp [validB, validF_iff]

/-! ## The vocabulary -/

/-- The relation symbols, indexed by their arity. -/
inductive Rel (q : Param) : ℕ → Type
  /-- `invalid`: the input violates the input restrictions of the problem. -/
  | invalid : Rel q 0
  /-- `pos x`: the element `x` is a bit position. -/
  | pos : Rel q 1
  /-- `le p p'`: the bit position `p` is below or equal to the bit position `p'`. -/
  | le : Rel q 2
  /-- `fact P c₁ … cₙ`: the fact `P(c₁, …, cₙ)` belongs to the database `D`
  (`P ∈ edb(Σ)`, `n = ar(P)`). -/
  | fact (P : ℕ) (hP : P ∈ edbF q.query.program) : Rel q (q.query.program.arity P)
  /-- `mult P c₁ … cₙ p`: the fact `P(c₁, …, cₙ)` belongs to `D'`, and the binary digit of
  `μ(P(c₁, …, cₙ))` at the bit position `p` is `1`. -/
  | mult (P : ℕ) (hP : P ∈ edbF q.query.program) : Rel q (q.query.program.arity P + 1)
  /-- `tup j c`: the `j`-th entry of the tuple `t̄` is the constant `c`. -/
  | tup (j : Fin (q.query.program.arity q.query.answerPred)) : Rel q 1

/-- The relational vocabulary of the instances of `WhyMultiplicity_UN[Q]`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => ⟨fun f => Empty.elim f⟩

/-- The symbol `invalid`. -/
abbrev relInvalid (q : Param) : (L q).Relations 0 := Rel.invalid

/-- The symbol `pos`. -/
abbrev relPos (q : Param) : (L q).Relations 1 := Rel.pos

/-- The symbol `le`. -/
abbrev relLe (q : Param) : (L q).Relations 2 := Rel.le

/-- The symbol `fact P`. -/
abbrev relFact (q : Param) (P : ℕ) (hP : P ∈ edbF q.query.program) :
    (L q).Relations (q.query.program.arity P) := Rel.fact P hP

/-- The symbol `mult P`. -/
abbrev relMult (q : Param) (P : ℕ) (hP : P ∈ edbF q.query.program) :
    (L q).Relations (q.query.program.arity P + 1) := Rel.mult P hP

/-- The symbol `tup j`. -/
abbrev relTup (q : Param) (j : Fin (q.query.program.arity q.query.answerPred)) :
    (L q).Relations 1 := Rel.tup j

/-! ## The encoding -/

/-- The universe of an encoded instance: the constants of `dom(D)`, then `size + 1` bit
positions. -/
abbrev Univ (i : Instance) : Type := {c // c ∈ domF i.db} ⊕ Fin (size i + 1)

/-- The constant carried by an element of the encoded universe (`0` on bit positions). -/
def constOf {i : Instance} : Univ i → ℕ := Sum.elim Subtype.val fun _ => 0

/-- `FactIs i P x f`: the fact `f` is `P(c̄)`, where the elements `x` are the constants `c̄`.
The arguments of `f` are compared one by one with the elements `x`, along the positions of
the argument list of `f`. -/
def FactIs (i : Instance) (P : ℕ) {a : ℕ} (x : Fin a → Univ i) (f : Fact) : Prop :=
  f.pred = P ∧ ∃ h : f.args.length = a, ∀ k : Fin f.args.length,
    (x (Fin.cast h k)).isLeft = true ∧ constOf (x (Fin.cast h k)) = f.args[k]

instance (i : Instance) (P : ℕ) {a : ℕ} (x : Fin a → Univ i) (f : Fact) :
    Decidable (FactIs i P x f) := by
  unfold FactIs; infer_instance

/-- The binary digit of the multiplicity of `P(c̄)` at the element `p`: `true` when `p` is a
bit position and the bag has a pair `(P(c̄), k)`, the elements `args` being the constants
`c̄`, whose binary digit of `k` at `p` is `1`. -/
def multBit (i : Instance) (P : ℕ) {a : ℕ} (args : Fin a → Univ i) (p : Univ i) : Bool :=
  match p with
  | Sum.inr p => decide (∃ pr ∈ i.bag, FactIs i P args pr.1 ∧ pr.2.testBit p = true)
  | Sum.inl _ => false

/-- The encoder: the relations of the encoded instance, as computations. On an input that
violates the input restrictions, only the flag `invalid` differs. -/
def encRel (q : Param) (i : Instance) : ∀ {n}, (L q).Relations n → (Fin n → Univ i) → Bool
  | _, .invalid => fun _ => !validB q.query i
  | _, .pos => fun x => (x 0).isRight
  | _, .le => fun x =>
    match x 0, x 1 with
    | Sum.inr p, Sum.inr p' => decide (p ≤ p')
    | _, _ => false
  | _, .fact P _ => fun x => decide (∃ f ∈ i.db, FactIs i P x f)
  | _, .mult P _ => fun x => multBit i P (fun j => x j.castSucc) (x (Fin.last _))
  | _, .tup j => fun x =>
    match x 0 with
    | Sum.inl c => decide (i.tuple[(j : ℕ)]? = some c.1)
    | Sum.inr _ => false

theorem card_domF_le (i : Instance) : (domF i.db).card ≤ size i := by
  have h1 : (domF i.db).card ≤ ∑ f ∈ i.db, f.args.length :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f _ => List.toFinset_card_le _)
  have h2 : ∀ f : Fact, f.args.length ≤ f.size := by
    intro f
    have : f.args.length ≤ (f.args.map fun c => 1 + binLen c).sum := by
      have := List.length_le_sum_of_one_le (f.args.map fun c => 1 + binLen c)
        (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨c, -, rfl⟩ := hx; omega)
      simpa only [List.length_map] using this
    unfold Fact.size
    omega
  have h3 : ∑ f ∈ i.db, f.args.length ≤ ∑ f ∈ i.db, f.size := Finset.sum_le_sum fun f _ => h2 f
  unfold size
  omega

theorem card_univ (i : Instance) : Nat.card (Univ i) = (domF i.db).card + (size i + 1) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe]

/-- The encoding of the instances of `WhyMultiplicity_UN[Q]`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R x => encRel q i R x
  card_le := Encoding.linear_bound (c := 2) fun i => by
    rw [card_univ]
    have := card_domF_le i
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    rw [card_univ]
    omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ## Renaming constants -/

/-- The image `R(f(c̄))` of a fact under a map `f` on constants. -/
def renameFact (f : ℕ → ℕ) (a : Fact) : Fact := ⟨a.pred, a.args.map f⟩

/-- The image of a labelled tree under a map `f` on constants, applied to every label. -/
def renameTree (f : ℕ → ℕ) : PTree → PTree
  | .node a cs => .node (renameFact f a) (cs.map (renameTree f))

/-- The image of an instance under a map `f` on constants. -/
def renameInst (f : ℕ → ℕ) (x : Instance) : Instance :=
  ⟨x.db.image (renameFact f), x.tuple.map f, x.bag.image fun p => (renameFact f p.1, p.2)⟩

/-- The constants occurring in an instance. -/
def CSet (x : Instance) : Set ℕ :=
  {c | c ∈ dom x.db ∨ c ∈ x.tuple ∨ ∃ p ∈ x.bag, c ∈ p.1.args}

section Rename

variable {f : ℕ → ℕ}

theorem renameTree_node (a : Fact) (cs : List PTree) :
    renameTree f (.node a cs) = .node (renameFact f a) (cs.map (renameTree f)) := by
  rw [renameTree]

theorem label_renameTree (T : PTree) : (renameTree f T).label = renameFact f T.label := by
  cases T; rw [renameTree_node]; rfl

theorem children_renameTree (T : PTree) :
    (renameTree f T).children = T.children.map (renameTree f) := by
  cases T; rw [renameTree_node]; rfl

theorem flatMap_attach_val {α β : Type} (l : List α) (g : α → List β) :
    List.flatMap (fun x : {x // x ∈ l} => g x.1) l.attach = l.flatMap g := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.attach_cons, List.flatMap_cons, List.flatMap_map]

theorem leaves_node_nil (a : Fact) : (PTree.node a []).leaves = [a] := by
  simp [PTree.leaves]

theorem leaves_node_cons (a : Fact) (c : PTree) (cs : List PTree) :
    (PTree.node a (c :: cs)).leaves = (c :: cs).flatMap PTree.leaves := by
  simp only [PTree.leaves]
  exact flatMap_attach_val (c :: cs) PTree.leaves

theorem leaves_renameTree (f : ℕ → ℕ) :
    ∀ T : PTree, (renameTree f T).leaves = T.leaves.map (renameFact f)
  | .node a [] => by
    rw [renameTree_node, List.map_nil, leaves_node_nil, leaves_node_nil]; rfl
  | .node a (c :: cs) => by
    have ih : ∀ d ∈ c :: cs, (renameTree f d).leaves = d.leaves.map (renameFact f) :=
      fun d _ => leaves_renameTree f d
    rw [renameTree_node, List.map_cons, leaves_node_cons, leaves_node_cons, ← List.map_cons,
      List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr ih
termination_by T => T
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ c :: cs›
  have h2 : sizeOf (c :: cs) = 1 + sizeOf c + sizeOf cs := rfl
  simp_wf
  omega

theorem exists_leaf_of_mem_leaves :
    ∀ (T : PTree) (α : Fact), α ∈ T.leaves →
      ∃ S, PTree.IsSubtree T S ∧ S.children = [] ∧ S.label = α
  | .node a [], α, h => by
    rw [leaves_node_nil, List.mem_singleton] at h
    subst h
    exact ⟨_, .refl _, rfl, rfl⟩
  | .node a (c :: cs), α, h => by
    rw [leaves_node_cons, List.mem_flatMap] at h
    obtain ⟨d, hd, hα⟩ := h
    obtain ⟨S, hS, h1, h2⟩ := exists_leaf_of_mem_leaves d α hα
    exact ⟨S, .child a (c :: cs) d S hd hS, h1, h2⟩
termination_by T => T
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ c :: cs›
  have h2 : sizeOf (c :: cs) = 1 + sizeOf c + sizeOf cs := rfl
  simp_wf
  omega

theorem isSubtree_renameTree {T S' : PTree} (h : PTree.IsSubtree (renameTree f T) S') :
    ∃ S, PTree.IsSubtree T S ∧ S' = renameTree f S := by
  generalize hT : renameTree f T = T' at h
  induction h generalizing T with
  | refl t => exact ⟨T, .refl T, hT.symm⟩
  | child a cs c t hc _ ih =>
    obtain ⟨b, ds⟩ := T
    rw [renameTree_node] at hT
    injection hT with ha hcs
    subst hcs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨S, hS, rfl⟩ := ih (T := d) rfl
    exact ⟨S, .child b ds d S hd hS, rfl⟩

theorem forall₂_map_of {R R' : PTree → PTree → Prop} {g : PTree → PTree} :
    ∀ {l1 l2 : List PTree}, List.Forall₂ R l1 l2 →
      (∀ a ∈ l1, ∀ b, R a b → R' (g a) (g b)) → List.Forall₂ R' (l1.map g) (l2.map g)
  | [], [], .nil, _ => .nil
  | a :: _, b :: _, .cons hab h, H =>
    .cons (H a List.mem_cons_self b hab)
      (forall₂_map_of h fun x hx y hxy => H x (List.mem_cons_of_mem _ hx) y hxy)

theorem iso_renameTree (f : ℕ → ℕ) :
    ∀ S1 S2 : PTree, PTree.Iso S1 S2 → PTree.Iso (renameTree f S1) (renameTree f S2)
  | .node a cs, _, .node _ _ ds ds' hp hf => by
    rw [renameTree_node, renameTree_node]
    exact .node _ _ _ (ds'.map (renameTree f)) (hp.map _)
      (forall₂_map_of hf fun c _ d hcd => iso_renameTree f c d hcd)
termination_by S1 => S1
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ cs›
  simp_wf
  omega

theorem dom_image (D : Finset Fact) : dom (D.image (renameFact f)) = f '' dom D := by
  ext c
  simp only [dom, Set.mem_ofPred_eq, Finset.mem_image, Set.mem_image, renameFact]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hc⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨c', ⟨a, ha, hc'⟩, rfl⟩
  · rintro ⟨c', ⟨a, ha, hc'⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, List.mem_map_of_mem hc'⟩

theorem localOK_renameTree {prog : Program} {D : Finset Fact} {t : PTree}
    (h : PTree.LocalOK prog D t) :
    PTree.LocalOK prog (D.image (renameFact f)) (renameTree f t) := by
  obtain ⟨⟨hsch, hdom⟩, hleaf, hrule⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [label_renameTree]
    simpa [Program.FactOverSch, renameFact] using hsch
  · intro c hc
    rw [label_renameTree] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    rw [dom_image]
    exact ⟨c', hdom c' hc', rfl⟩
  · intro hch
    rw [children_renameTree, List.map_eq_nil_iff] at hch
    rw [label_renameTree]
    exact Finset.mem_image_of_mem _ (hleaf hch)
  · intro hch
    rw [children_renameTree, Ne, List.map_eq_nil_iff] at hch
    obtain ⟨r, hr, g, hl, hp⟩ := hrule hch
    refine ⟨r, hr, f ∘ g, ?_, ?_⟩
    · rw [label_renameTree, hl]
      simp [renameFact, Atom.ground]
    · rw [children_renameTree, List.map_map]
      have h1 : (PTree.label ∘ renameTree f) = renameFact f ∘ PTree.label :=
        funext label_renameTree
      have h2 : r.body.map (Atom.ground (f ∘ g)) =
          (r.body.map (Atom.ground g)).map (renameFact f) := by
        simp [Atom.ground, renameFact]
      rw [h1, ← List.map_map, h2]
      exact hp.map _

theorem list_map_injOn {s : Set ℕ} (hf : Set.InjOn f s) :
    ∀ {l1 l2 : List ℕ}, (∀ c ∈ l1, c ∈ s) → (∀ c ∈ l2, c ∈ s) → l1.map f = l2.map f → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l1, b :: l2, h1, h2, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [hf (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) h.1,
      list_map_injOn hf (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) h.2]

theorem renameFact_injOn {s : Set ℕ} (hf : Set.InjOn f s) {a b : Fact}
    (ha : ∀ c ∈ a.args, c ∈ s) (hb : ∀ c ∈ b.args, c ∈ s)
    (h : renameFact f a = renameFact f b) : a = b := by
  obtain ⟨P, l1⟩ := a
  obtain ⟨P', l2⟩ := b
  simp only [renameFact, Fact.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [list_map_injOn hf (l1 := l1) (l2 := l2) ha hb h2]

theorem count_map_of_injOn {g : Fact → Fact} {x : Fact} :
    ∀ {l : List Fact}, (∀ y ∈ l, g y = g x → y = x) → (l.map g).count (g x) = l.count x
  | [], _ => rfl
  | y :: l, h => by
    rw [List.map_cons, List.count_cons, List.count_cons,
      count_map_of_injOn (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    congr 1
    by_cases hy : y = x
    · subst hy
      simp
    · have : g y ≠ g x := fun e => hy (h y List.mem_cons_self e)
      simp [hy, this]

/-- An unambiguous proof tree with the right bag support stays one under a renaming of the
constants that is injective on the active domain. -/
theorem isYes_renameInst {q : Param} {x : Instance} (hf : Set.InjOn f (dom x.db))
    (h : IsYes q x) : IsYes q (renameInst f x) := by
  obtain ⟨⟨hD, htl, htd, hbag, hfun⟩, T, ⟨⟨hlab, hloc⟩, hun⟩, hb1, hb2⟩ := h
  have hfacts : ∀ a ∈ x.db, ∀ c ∈ a.args, c ∈ dom x.db := fun a ha c hc => ⟨a, ha, hc⟩
  have hleaf : ∀ y ∈ T.leaves, ∀ c ∈ y.args, c ∈ dom x.db := by
    intro y hy
    obtain ⟨S, hS, -, rfl⟩ := exists_leaf_of_mem_leaves T y hy
    exact (hloc S hS).1.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, renameTree f T, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨h1, h2⟩ := hD a ha
    exact ⟨h1, by simpa [renameFact] using h2⟩
  · simpa [renameInst] using htl
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    change f c' ∈ dom (x.db.image (renameFact f))
    rw [dom_image]
    exact ⟨c', htd c' hc', rfl⟩
  · intro p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨Finset.mem_image_of_mem _ (hbag p0 hp0).1, (hbag p0 hp0).2⟩
  · intro p hp p' hp' he
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hp'
    exact hfun p0 hp0 p1 hp1
      (renameFact_injOn hf (hfacts _ (hbag p0 hp0).1) (hfacts _ (hbag p1 hp1).1) he)
  · rw [label_renameTree, hlab]
    rfl
  · intro S' hS'
    obtain ⟨S, hS, rfl⟩ := isSubtree_renameTree hS'
    exact localOK_renameTree (hloc S hS)
  · intro S1' S2' h1 h2 hl
    obtain ⟨S1, hS1, rfl⟩ := isSubtree_renameTree h1
    obtain ⟨S2, hS2, rfl⟩ := isSubtree_renameTree h2
    rw [label_renameTree, label_renameTree] at hl
    exact iso_renameTree f S1 S2
      (hun S1 S2 hS1 hS2 (renameFact_injOn hf (hloc S1 hS1).1.2 (hloc S2 hS2).1.2 hl))
  · intro p hp
    obtain ⟨⟨α, k⟩, hp0, rfl⟩ := Finset.mem_image.mp hp
    simp only [PTree.leafCount, leaves_renameTree]
    rw [count_map_of_injOn]
    · exact hb1 _ hp0
    · intro y hy he
      exact renameFact_injOn hf (hleaf y hy) (hfacts α (hbag _ hp0).1) he
  · intro β hβ
    simp only [PTree.leafCount, leaves_renameTree] at hβ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero hβ))
    obtain ⟨k, hk⟩ := hb2 α (List.count_pos_iff.mpr hα).ne'
    exact ⟨k, Finset.mem_image.mpr ⟨(α, k), hk, rfl⟩⟩

theorem renameInst_renameInst (g : ℕ → ℕ) (x : Instance) :
    renameInst g (renameInst f x) = renameInst (g ∘ f) x := by
  simp only [renameInst, Finset.image_image, List.map_map, Instance.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · congr 1
    funext a
    simp [renameFact]
  · congr 1
    funext p
    simp [renameFact]

theorem renameFact_eq_self {a : Fact} (h : ∀ c ∈ a.args, f c = c) : renameFact f a = a := by
  obtain ⟨P, l⟩ := a
  simp only [renameFact, Fact.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

theorem renameInst_eq_self {x : Instance} (h : ∀ c ∈ CSet x, f c = c) : renameInst f x = x := by
  obtain ⟨D, t, B⟩ := x
  simp only [renameInst, Instance.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [← Finset.image_id (s := D)]
    refine Finset.image_congr fun a ha => renameFact_eq_self fun c hc => h c (Or.inl ⟨a, ha, hc⟩)
  · conv_rhs => rw [← List.map_id t]
    exact List.map_congr_left fun c hc => h c (Or.inr (Or.inl hc))
  · conv_rhs => rw [← Finset.image_id (s := B)]
    refine Finset.image_congr fun p hp => ?_
    simp only [id]
    rw [renameFact_eq_self fun c hc => h c (Or.inr (Or.inr ⟨p, hp, hc⟩))]

/-- Being a yes-instance is invariant under a renaming of the constants that has a left
inverse on the constants of the instance. -/
theorem isYes_renameInst_iff {q : Param} {x : Instance} {g : ℕ → ℕ}
    (h : ∀ c ∈ CSet x, g (f c) = c) : IsYes q (renameInst f x) ↔ IsYes q x := by
  have hinj : Set.InjOn f (dom x.db) := fun a ha b hb e => by
    rw [← h a (Or.inl ha), ← h b (Or.inl hb), e]
  refine ⟨fun hy => ?_, isYes_renameInst hinj⟩
  have hinj' : Set.InjOn g (dom (renameInst f x).db) := by
    change Set.InjOn g (dom (x.db.image (renameFact f)))
    rw [dom_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [h a (Or.inl ha), h b (Or.inl hb)] at e
    rw [e]
  have := isYes_renameInst hinj' hy
  rwa [renameInst_renameInst, renameInst_eq_self (f := g ∘ f) (fun c hc => h c hc)] at this

end Rename

/-! ## Reading a structure back as an instance -/

section Read

variable {q : Param} {U : Type} [Fintype U] [DecidableEq U]
  (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool) (ν : U → ℕ)

/-- Whether an element is a bit position. -/
def isPosR (y : U) : Bool := rb (relPos q) ![y]

/-- The rank of a bit position: the number of bit positions strictly below it. -/
def rankR (p : U) : ℕ :=
  (Finset.univ.filter fun y => isPosR rb y = true ∧ rb (relLe q) ![y, p] = true ∧ y ≠ p).card

/-- A tuple of elements that are not bit positions (constants). -/
def ConstTuple {a : ℕ} (x : Fin a → U) : Prop := ∀ j, isPosR rb (x j) = false

instance {a : ℕ} (x : Fin a → U) : Decidable (ConstTuple rb x) := by
  unfold ConstTuple; infer_instance

/-- The multiplicity attached to the fact `P(x̄)`: the number whose binary digits are given
by `mult P x̄ ·`, place values being read from the ranks of the bit positions. -/
def multR (P : ℕ) (hP : P ∈ edbF q.query.program) (x : Fin (q.query.program.arity P) → U) :
    ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => isPosR rb p = true ∧
      rb (relMult q P hP) (Fin.snoc (α := fun _ => U) x p) = true), 2 ^ rankR rb p

/-- The fact `P(ν(x̄))`, the constants being named by `ν`. -/
def factR (P : ℕ) {a : ℕ} (x : Fin a → U) : Fact := ⟨P, List.ofFn fun j => ν (x j)⟩

/-- The database read from a structure. -/
def dbR : Finset Fact :=
  (edbF q.query.program).attach.biUnion fun P =>
    (Finset.univ.filter fun x : Fin (q.query.program.arity P.1) → U =>
      ConstTuple rb x ∧ rb (relFact q P.1 P.2) x = true).image (factR ν P.1)

/-- The bag read from a structure: the facts `P(x̄)` with a nonzero multiplicity. -/
def bagR : Finset (Fact × ℕ) :=
  (edbF q.query.program).attach.biUnion fun P =>
    (Finset.univ.filter fun x : Fin (q.query.program.arity P.1) → U =>
      ConstTuple rb x ∧ multR rb P.1 P.2 x ≠ 0).image fun x =>
        (factR ν P.1 x, multR rb P.1 P.2 x)

/-- The `j`-th entry of the tuple read from a structure: the name of the unique constant
marked by `tup j`, if there is exactly one. -/
def tupR (j : Fin (q.query.program.arity q.query.answerPred)) : Option ℕ :=
  let s := Finset.univ.filter fun y => isPosR rb y = false ∧ rb (relTup q j) ![y] = true
  if s.card = 1 then some (∑ y ∈ s, ν y) else none

/-- The instance read from a structure, its constants being named by `ν`. A missing entry
of the tuple shortens it, making the instance invalid. -/
def readG : Instance :=
  ⟨dbR rb ν, (List.ofFn (tupR rb ν)).filterMap id, bagR rb ν⟩

end Read

/-- The instance read from a presented structure, each constant being named by its index. -/
def readP {q : Param} (S : FinPresentation (L q)) : Instance :=
  readG (fun {_} R x => S.relBool R x) Fin.val

/-! ### Reading commutes with renaming -/

section ReadRename

variable {q : Param} {U : Type} [Fintype U] [DecidableEq U]
  (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool) (ν : U → ℕ) (f : ℕ → ℕ)

omit [DecidableEq U] in
theorem tupR_comp (j) : tupR rb (f ∘ ν) j = (tupR rb ν j).map f := by
  unfold tupR
  dsimp only
  split_ifs with h
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
    rw [hy, Finset.sum_singleton, Finset.sum_singleton]
    rfl
  · rfl

theorem readG_comp : readG rb (f ∘ ν) = renameInst f (readG rb ν) := by
  simp only [readG, renameInst, Instance.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [dbR, Finset.biUnion_image, Finset.image_image]
    congr 1
    funext P
    congr 1
    funext x
    simp [factR, renameFact, List.map_ofFn]
    rfl
  · rw [List.map_filterMap]
    have : List.ofFn (tupR rb (f ∘ ν)) = (List.ofFn (tupR rb ν)).map (Option.map f) := by
      rw [List.map_ofFn]
      congr 1
      funext j
      exact tupR_comp rb ν f j
    rw [this, List.filterMap_map]
    rfl
  · simp only [bagR, Finset.biUnion_image, Finset.image_image]
    congr 1
    funext P
    congr 1
    funext x
    simp [factR, renameFact, List.map_ofFn]
    rfl

end ReadRename

/-! ### Reading along an isomorphism of presentations -/

section ReadEquiv

theorem image_filter_equiv {U U' β : Type} [Fintype U] [Fintype U'] [DecidableEq β]
    (τ : U ≃ U') {p : U → Prop} {p' : U' → Prop} [DecidablePred p] [DecidablePred p']
    (h : ∀ x, p' (τ x) ↔ p x) (g : U → β) (g' : U' → β) (hg : ∀ x, g' (τ x) = g x) :
    (Finset.univ.filter p').image g' = (Finset.univ.filter p).image g := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨τ.symm y, (h _).mp (by simpa using hy), ?_⟩
    simpa using (hg (τ.symm y)).symm
  · rintro ⟨x, hx, rfl⟩
    exact ⟨τ x, (h x).mpr hx, hg x⟩

theorem card_filter_equiv {U U' : Type} [Fintype U] [Fintype U'] (τ : U ≃ U') {p : U → Prop}
    {p' : U' → Prop} [DecidablePred p] [DecidablePred p'] (h : ∀ x, p' (τ x) ↔ p x) :
    (Finset.univ.filter p').card = (Finset.univ.filter p).card :=
  (Finset.card_equiv τ fun x => by simp [h x]).symm

theorem sum_filter_equiv {U U' : Type} [Fintype U] [Fintype U'] (τ : U ≃ U') {p : U → Prop}
    {p' : U' → Prop} [DecidablePred p] [DecidablePred p'] (h : ∀ x, p' (τ x) ↔ p x)
    (g : U → ℕ) (g' : U' → ℕ) (hg : ∀ x, g' (τ x) = g x) :
    ∑ y ∈ Finset.univ.filter p', g' y = ∑ x ∈ Finset.univ.filter p, g x :=
  (Finset.sum_equiv τ (fun x => by simp [h x]) fun x _ => (hg x).symm).symm

/-- Composition with an equivalence, on tuples. -/
def compEquiv {U U' : Type} (τ : U ≃ U') (a : ℕ) : (Fin a → U) ≃ (Fin a → U') where
  toFun x := τ ∘ x
  invFun y := τ.symm ∘ y
  left_inv x := by funext j; simp
  right_inv y := by funext j; simp

theorem comp_vec1 {U U' : Type} (τ : U → U') (y : U) : τ ∘ ![y] = ![τ y] := by
  funext j; fin_cases j; rfl

theorem comp_vec2 {U U' : Type} (τ : U → U') (y z : U) : τ ∘ ![y, z] = ![τ y, τ z] := by
  funext j; fin_cases j <;> rfl

variable {q : Param} {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
  (τ : U ≃ U') (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool)
  (rb' : ∀ {n}, (L q).Relations n → (Fin n → U') → Bool)
  (h : ∀ {n} (R : (L q).Relations n) (x : Fin n → U), rb' R (τ ∘ x) = rb R x)
  (ν' : U' → ℕ)
include h

omit [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] in
theorem isPosR_equiv (y : U) : isPosR rb' (τ y) = isPosR rb y := by
  unfold isPosR
  beta_reduce
  rw [← comp_vec1, h]

theorem rankR_equiv (p : U) : rankR rb' (τ p) = rankR rb p := by
  unfold rankR
  refine card_filter_equiv τ fun y => ?_
  beta_reduce
  rw [isPosR_equiv τ rb rb' h, ← comp_vec2, h, Ne, τ.apply_eq_iff_eq]

omit [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] in
theorem constTuple_equiv {a : ℕ} (x : Fin a → U) : ConstTuple rb' (τ ∘ x) ↔ ConstTuple rb x := by
  unfold ConstTuple
  simp only [Function.comp, isPosR_equiv τ rb rb' h]

theorem multR_equiv (P : ℕ) (hP) (x : Fin (q.query.program.arity P) → U) :
    multR rb' P hP (τ ∘ x) = multR rb P hP x := by
  unfold multR
  refine sum_filter_equiv τ (fun p => ?_) _ _ fun p => by rw [rankR_equiv τ rb rb' h]
  beta_reduce
  rw [isPosR_equiv τ rb rb' h, ← Fin.comp_snoc, h]

omit [DecidableEq U] [DecidableEq U'] in
theorem tupR_equiv (j) : tupR rb' ν' j = tupR rb (ν' ∘ τ) j := by
  unfold tupR
  dsimp only
  have hp : ∀ y, (isPosR rb' (τ y) = false ∧ rb' (relTup q j) ![τ y] = true) ↔
      (isPosR rb y = false ∧ rb (relTup q j) ![y] = true) := fun y => by
    rw [isPosR_equiv τ rb rb' h, ← comp_vec1, h]
  rw [card_filter_equiv τ hp, sum_filter_equiv τ hp (ν' ∘ τ) ν' fun _ => rfl]

/-- Reading is natural: a presentation related to another by an equivalence preserving the
relations reads as the same instance, the constants being named along the equivalence. -/
theorem readG_equiv : readG rb' ν' = readG rb (ν' ∘ τ) := by
  simp only [readG, Instance.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · unfold dbR
    congr 1
    funext P
    exact image_filter_equiv (compEquiv τ _) (fun x => by
      simp only [compEquiv, Equiv.coe_fn_mk, constTuple_equiv τ rb rb' h, h]) _ _
      fun x => rfl
  · congr 2
    funext j
    exact tupR_equiv τ rb rb' h ν' j
  · unfold bagR
    congr 1
    funext P
    exact image_filter_equiv (compEquiv τ _) (fun x => by
      simp only [compEquiv, Equiv.coe_fn_mk, constTuple_equiv τ rb rb' h,
        multR_equiv τ rb rb' h]) _ _
      fun x => by simp only [compEquiv, Equiv.coe_fn_mk, multR_equiv τ rb rb' h]; rfl

end ReadEquiv

/-! ### Reading an encoded instance -/

section ReadEnc

theorem sum_testBit (k : ℕ) :
    ∀ N : ℕ, ∑ j : Fin N, (if k.testBit j then 2 ^ (j : ℕ) else 0) = k % 2 ^ N
  | 0 => by simp [Nat.mod_one]
  | N + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_testBit k N, Nat.mod_pow_succ]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ N) with h | h <;> simp [h]

theorem ofFn_getElem_map {l : List ℕ} {a : ℕ} (h : l.length = a) (g : ℕ → ℕ) :
    List.ofFn (fun j : Fin a => g (l[(j : ℕ)]'(h ▸ j.2))) = l.map g := by
  subst h
  apply List.ext_getElem <;> simp

variable {q : Param} {i : Instance}

theorem isPosR_enc (y : Univ i) : isPosR (encRel q i) y = y.isRight := rfl

theorem rankR_enc (j : Fin (size i + 1)) :
    rankR (encRel q i) (Sum.inr j : Univ i) = j := by
  unfold rankR
  have : (Finset.univ.filter fun y : Univ i => isPosR (encRel q i) y = true ∧
      encRel q i (relLe q) ![y, Sum.inr j] = true ∧ y ≠ Sum.inr j) =
      (Finset.Iio j).map Function.Embedding.inr := by
    ext y
    rcases y with c | j'
    · rw [Finset.mem_filter]
      simp [isPosR_enc]
    · simp [isPosR_enc, encRel, lt_iff_le_and_ne]
  rw [this, Finset.card_map, Fin.card_Iio]

theorem factIs_iff (P : ℕ) {a : ℕ} (x : Fin a → Univ i) (f : Fact) :
    FactIs i P x f ↔
      (∀ j, (x j).isLeft = true) ∧ f = ⟨P, List.ofFn fun j => constOf (x j)⟩ := by
  constructor
  · rintro ⟨hp, hl, hk⟩
    refine ⟨fun j => ?_, ?_⟩
    · have := (hk (Fin.cast hl.symm j)).1
      simpa using this
    · obtain ⟨P', l⟩ := f
      simp only at hp hl hk
      subst hp
      simp only [Fact.mk.injEq, true_and]
      apply List.ext_getElem (by simp [hl])
      intro n h1 h2
      have := (hk ⟨n, h1⟩).2
      simp only [Fin.getElem_fin] at this
      simp only [List.getElem_ofFn]
      rw [← this]
      rfl
  · rintro ⟨hx, rfl⟩
    refine ⟨rfl, List.length_ofFn, fun k => ⟨hx _, ?_⟩⟩
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    rfl

theorem encRel_fact (P : ℕ) (hP : P ∈ edbF q.query.program)
    (x : Fin (q.query.program.arity P) → Univ i) :
    encRel q i (relFact q P hP) x = true ↔
      (∀ j, (x j).isLeft = true) ∧ ⟨P, List.ofFn fun j => constOf (x j)⟩ ∈ i.db := by
  change decide (∃ f ∈ i.db, FactIs i P x f) = true ↔ _
  rw [decide_eq_true_iff]
  simp only [factIs_iff]
  constructor
  · rintro ⟨f, hf, hx, rfl⟩
    exact ⟨hx, hf⟩
  · rintro ⟨hx, hf⟩
    exact ⟨_, hf, hx, rfl⟩

theorem multBit_eq (P : ℕ) {a : ℕ} (args : Fin a → Univ i) (p : Fin (size i + 1)) :
    multBit i P args (Sum.inr p) = (decide (∀ j, (args j).isLeft = true) &&
      decide (∃ pr ∈ i.bag,
        pr.1 = ⟨P, List.ofFn fun j => constOf (args j)⟩ ∧ pr.2.testBit p = true)) := by
  simp only [multBit, factIs_iff]
  by_cases hx : ∀ j, (args j).isLeft = true
  · simp [hx]
  · simp [hx]

theorem encRel_mult_snoc (P : ℕ) (hP : P ∈ edbF q.query.program)
    (x : Fin (q.query.program.arity P) → Univ i) (p : Univ i) :
    encRel q i (relMult q P hP) (Fin.snoc (α := fun _ => Univ i) x p) = multBit i P x p := by
  change multBit i P (fun j => Fin.snoc (α := fun _ => Univ i) x p j.castSucc)
    (Fin.snoc (α := fun _ => Univ i) x p (Fin.last _)) = _
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem constTuple_enc {a : ℕ} (x : Fin a → Univ i) :
    ConstTuple (encRel q i) x ↔ ∀ j, (x j).isLeft = true := by
  unfold ConstTuple
  simp only [isPosR_enc]
  exact forall_congr' fun j => by cases x j <;> simp

/-- The multiplicity read at a tuple of constants of an encoded instance. -/
theorem multR_enc (P : ℕ) (hP : P ∈ edbF q.query.program)
    (x : Fin (q.query.program.arity P) → Univ i) (hx : ∀ j, (x j).isLeft = true) :
    multR (encRel q i) P hP x = ∑ j : Fin (size i + 1),
      (if (∃ pr ∈ i.bag, pr.1 = ⟨P, List.ofFn fun j => constOf (x j)⟩ ∧ pr.2.testBit j = true)
        then 2 ^ (j : ℕ) else 0) := by
  unfold multR
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [isPosR_enc, Sum.isRight_inl, Bool.false_eq_true, false_and, ite_false,
    Finset.sum_const_zero, zero_add, Sum.isRight_inr, true_and, rankR_enc, encRel_mult_snoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [multBit_eq, hx]

theorem bag_lt {α : Fact} {k : ℕ} (h : (α, k) ∈ i.bag) : k < 2 ^ (size i + 1) := by
  have h1 := Finset.single_le_sum (s := i.bag)
    (f := fun p : Fact × ℕ => 1 + p.1.size + binLen p.2) (fun _ _ => Nat.zero_le _) h
  have h2 : Nat.size k ≤ size i := by
    have : Nat.size k ≤ binLen k := le_max_right _ _
    have h3 : size i = (∑ f ∈ i.db, f.size) + (i.tuple.map fun c => 1 + binLen c).sum +
        ∑ p ∈ i.bag, (1 + p.1.size + binLen p.2) := rfl
    dsimp only at h1
    omega
  exact (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem mult_value (hv : ValidInput q.query i) {α : Fact} {k : ℕ} (h : (α, k) ∈ i.bag) :
    ∑ j : Fin (size i + 1),
      (if (∃ pr ∈ i.bag, pr.1 = α ∧ pr.2.testBit j = true) then 2 ^ (j : ℕ) else 0) = k := by
  have : ∀ j : Fin (size i + 1),
      (∃ pr ∈ i.bag, pr.1 = α ∧ pr.2.testBit j = true) ↔ k.testBit j = true := by
    intro j
    constructor
    · rintro ⟨pr, hpr, he, hb⟩
      rwa [hv.2.2.2.2 pr hpr (α, k) h he] at hb
    · intro hb
      exact ⟨(α, k), h, rfl, hb⟩
  simp only [this]
  rw [sum_testBit, Nat.mod_eq_of_lt (bag_lt h)]

theorem mult_zero {α : Fact} (h : ∀ pr ∈ i.bag, pr.1 ≠ α) :
    ∑ j : Fin (size i + 1),
      (if (∃ pr ∈ i.bag, pr.1 = α ∧ pr.2.testBit j = true) then 2 ^ (j : ℕ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ¬ ∃ pr ∈ i.bag, pr.1 = α ∧ pr.2.testBit j = true := by
    rintro ⟨pr, hpr, he, -⟩
    exact h pr hpr he
  simp only [this, ite_false]

/-- The tuple of constants carrying the arguments of a fact of the database. -/
def argTuple (a : Fact) (ha : a ∈ i.db) {n : ℕ} (hlen : a.args.length = n) : Fin n → Univ i :=
  fun j => Sum.inl ⟨a.args[(j : ℕ)]'(hlen ▸ j.2),
    mem_domF.mpr ⟨a, ha, List.getElem_mem _⟩⟩

theorem argTuple_isLeft (a : Fact) (ha : a ∈ i.db) {n : ℕ} (hlen : a.args.length = n) (j) :
    (argTuple a ha hlen j).isLeft = true := rfl

theorem ofFn_constOf_argTuple (a : Fact) (ha : a ∈ i.db) {n : ℕ} (hlen : a.args.length = n) :
    List.ofFn (fun j => constOf (argTuple a ha hlen j)) = a.args := by
  have := ofFn_getElem_map hlen id
  simpa [argTuple, constOf] using this

variable (ν : Univ i → ℕ) (f : ℕ → ℕ) (hν : ∀ c (h : c ∈ domF i.db), ν (Sum.inl ⟨c, h⟩) = f c)
include hν

theorem ν_const (y : Univ i) (hy : y.isLeft = true) : ν y = f (constOf y) := by
  rcases y with ⟨c, h⟩ | p
  · exact hν c h
  · simp at hy

theorem factR_const (P : ℕ) {a : ℕ} (x : Fin a → Univ i) (hx : ∀ j, (x j).isLeft = true) :
    factR ν P x = renameFact f ⟨P, List.ofFn fun j => constOf (x j)⟩ := by
  simp only [factR, renameFact, List.map_ofFn, Fact.mk.injEq, true_and]
  congr 1
  funext j
  exact ν_const ν f hν (x j) (hx j)

theorem dbR_enc (hv : ValidInput q.query i) :
    dbR (encRel q i) ν = i.db.image (renameFact f) := by
  ext φ
  simp only [dbR, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro ⟨P, hP, x, ⟨hc, hr⟩, rfl⟩
    rw [constTuple_enc] at hc
    exact ⟨⟨P, List.ofFn fun j => constOf (x j)⟩, ((encRel_fact P hP x).mp hr).2,
      (factR_const ν f hν P x hc).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hP, hlen⟩ := hv.1 a ha
    refine ⟨a.pred, mem_edbF.mpr hP, argTuple a ha hlen,
      ⟨(constTuple_enc _).mpr (argTuple_isLeft a ha hlen), ?_⟩, ?_⟩
    · refine (encRel_fact _ _ _).mpr ⟨argTuple_isLeft a ha hlen, ?_⟩
      rw [ofFn_constOf_argTuple]
      exact ha
    · rw [factR_const ν f hν _ _ (argTuple_isLeft a ha hlen), ofFn_constOf_argTuple]

theorem tupR_enc (hv : ValidInput q.query i) (j : Fin (q.query.program.arity q.query.answerPred)) :
    tupR (encRel q i) ν j = some (f (i.tuple[(j : ℕ)]'(lt_of_lt_of_eq j.2 hv.2.1.symm))) := by
  have hj : (j : ℕ) < i.tuple.length := lt_of_lt_of_eq j.2 hv.2.1.symm
  have hd : i.tuple[(j : ℕ)] ∈ domF i.db := mem_domF.mpr (hv.2.2.1 _ (List.getElem_mem hj))
  have hs : (Finset.univ.filter fun y : Univ i => isPosR (encRel q i) y = false ∧
      encRel q i (relTup q j) ![y] = true) = {Sum.inl ⟨i.tuple[(j : ℕ)], hd⟩} := by
    ext y
    rcases y with ⟨c, hc⟩ | p
    · rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, isPosR_enc, Sum.isRight_inl, Sum.inl.injEq,
        Subtype.mk.injEq]
      change decide (i.tuple[(j : ℕ)]? = some c) = true ↔ _
      rw [decide_eq_true_eq, List.getElem?_eq_getElem hj, Option.some.injEq, eq_comm]
    · rw [Finset.mem_filter, Finset.mem_singleton]
      simp [isPosR_enc]
  unfold tupR
  dsimp only
  rw [hs, Finset.card_singleton, Finset.sum_singleton, hν]
  rfl

theorem bagR_enc (hv : ValidInput q.query i) :
    bagR (encRel q i) ν = i.bag.image fun p => (renameFact f p.1, p.2) := by
  ext ⟨φ, k⟩
  simp only [bagR, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro ⟨P, hP, x, ⟨hc, hm⟩, he⟩
    rw [constTuple_enc] at hc
    rw [multR_enc P hP x hc] at hm he
    by_cases hex : ∃ pr ∈ i.bag, pr.1 = ⟨P, List.ofFn fun j => constOf (x j)⟩
    · obtain ⟨pr, hpr, hpe⟩ := hex
      have hpr' : (⟨P, List.ofFn fun j => constOf (x j)⟩, pr.2) ∈ i.bag := hpe ▸ hpr
      rw [mult_value hv hpr'] at he
      refine ⟨pr, hpr, ?_⟩
      rw [← he, hpe, factR_const ν f hν P x hc]
    · push Not at hex
      exact absurd (mult_zero hex) hm
  · rintro ⟨⟨α, k'⟩, hp, he⟩
    obtain ⟨hαD, hk⟩ := hv.2.2.2.1 _ hp
    obtain ⟨hP, hlen⟩ := hv.1 α hαD
    have hm : multR (encRel q i) α.pred (mem_edbF.mpr hP) (argTuple α hαD hlen) = k' := by
      rw [multR_enc _ _ _ (argTuple_isLeft α hαD hlen), ofFn_constOf_argTuple]
      exact mult_value hv hp
    refine ⟨α.pred, mem_edbF.mpr hP, argTuple α hαD hlen,
      ⟨(constTuple_enc _).mpr (argTuple_isLeft α hαD hlen), by rw [hm]; exact hk.ne'⟩, ?_⟩
    rw [hm, factR_const ν f hν _ _ (argTuple_isLeft α hαD hlen), ofFn_constOf_argTuple]
    exact he

/-- An encoded valid instance reads back as itself, its constants renamed by `f`. -/
theorem readG_enc (hv : ValidInput q.query i) : readG (encRel q i) ν = renameInst f i := by
  simp only [readG, renameInst, Instance.mk.injEq]
  refine ⟨dbR_enc ν f hν hv, ?_, bagR_enc ν f hν hv⟩
  have : List.ofFn (tupR (encRel q i) ν) =
      (List.ofFn fun j : Fin (q.query.program.arity q.query.answerPred) =>
        f (i.tuple[(j : ℕ)]'(lt_of_lt_of_eq j.2 hv.2.1.symm))).map some := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact tupR_enc ν f hν hv j
  rw [this, List.filterMap_map]
  simp only [Function.comp_def, id, List.filterMap_some]
  exact ofFn_getElem_map hv.2.1 f

end ReadEnc

/-! ### Constants of a read instance -/

theorem cset_readG {q : Param} {U : Type} [Fintype U] [DecidableEq U]
    (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool) (ν : U → ℕ) :
    ∀ c ∈ CSet (readG rb ν), ∃ y, ν y = c := by
  have hfact : ∀ (P : ℕ) {a : ℕ} (x : Fin a → U), ∀ c ∈ (factR ν P x).args, ∃ y, ν y = c := by
    intro P a x c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨x j, rfl⟩
  rintro c (⟨φ, hφ, hc⟩ | hc | ⟨p, hp, hc⟩)
  · simp only [readG, dbR, Finset.mem_biUnion, Finset.mem_image] at hφ
    obtain ⟨P, -, x, -, rfl⟩ := hφ
    exact hfact _ x c hc
  · obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
    simp only [id] at he
    unfold tupR at he
    dsimp only at he
    split_ifs at he with h
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
    rw [hy, Finset.sum_singleton] at he
    exact ⟨y, Option.some.inj he⟩
  · simp only [readG, bagR, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨P, -, x, -, rfl⟩ := hp
    exact hfact _ x c hc

/-! ## The problem on finite structures -/

open Classical in
/-- A structure presented along an enumeration `e` of its elements (classically: the
relations are read by deciding the propositions). -/
noncomputable def presOf (q : Param) (A : Type) [(L q).Structure A] {n : ℕ} (e : A ≃ Fin n) :
    FinPresentation (L q) where
  card := n
  relBool := fun {_} R x => decide (RelMap R (e.symm ∘ x))

theorem presOf_relBool {q : Param} (A : Type) [(L q).Structure A] {n : ℕ} (e : A ≃ Fin n)
    {k : ℕ} (R : (L q).Relations k) (x : Fin k → Fin n) :
    (presOf q A e).relBool R x = true ↔ RelMap R (e.symm ∘ x) := by
  simp [presOf]

/-- `WhyMultiplicity_UN[Q]` on finite structures: the instance read from the structure (along
some enumeration of its elements, the constants being named by their indices) is a
yes-instance. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := ∃ (n : ℕ) (e : A ≃ Fin n), IsYes q (readP (presOf q A e))
  iso_invariant := by
    intro A B _ _ g
    have key : ∀ {n : ℕ} (eA : A ≃ Fin n) (eB : B ≃ Fin n), (∀ a, eB (g a) = eA a) →
        readP (presOf q B eB) = readP (presOf q A eA) := by
      intro n eA eB hab
      have := readG_equiv (Equiv.refl (Fin n)) (fun {_} R x => (presOf q A eA).relBool R x)
        (fun {_} R x => (presOf q B eB).relBool R x) (fun R x => ?_) Fin.val
      · exact this
      · have hx : eB.symm ∘ x = g ∘ (eA.symm ∘ x) := by
          funext j
          simp only [Function.comp, Equiv.symm_apply_eq, hab, Equiv.apply_symm_apply]
        apply Bool.eq_iff_iff.mpr
        rw [presOf_relBool, presOf_relBool, Equiv.coe_refl, Function.id_comp, hx]
        exact g.map_rel R _
    constructor
    · rintro ⟨n, e, h⟩
      have hk := key e (g.toEquiv.symm.trans e) fun a => by
        change e (g.toEquiv.symm (g.toEquiv a)) = e a
        rw [Equiv.symm_apply_apply]
      exact ⟨n, g.toEquiv.symm.trans e, hk ▸ h⟩
    · rintro ⟨n, e, h⟩
      exact ⟨n, g.toEquiv.trans e, key (g.toEquiv.trans e) e (fun a => rfl) ▸ h⟩

theorem problem_iff {q : Param} (A : Type) [(L q).Structure A] :
    problem q A ↔ ∃ (n : ℕ) (e : A ≃ Fin n), IsYes q (readP (presOf q A e)) := Iff.rfl

/-- Well-formedness: the invalid-input flag is not set. -/
def wfSentence (q : Param) : (L q).Sentence :=
  ∼((relInvalid q).formula ![])

/-- The well-formed structures. -/
def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem wellFormed_iff {q : Param} (A : Type) [(L q).Structure A] :
    wellFormed q A ↔ ¬ RelMap (relInvalid q) (![] : Fin 0 → A) := by
  change A ⊨ wfSentence q ↔ _
  simp only [wfSentence, Sentence.Realize, Formula.realize_not, Formula.realize_rel]
  exact not_congr (iff_of_eq (congrArg _ (Subsingleton.elim _ _)))

/-! ## Faithfulness -/

/-- An encoded valid instance, presented along any enumeration, reads back as itself up to a
renaming of its constants that has a left inverse on them. -/
theorem readP_presOf_enc {q : Param} {i : Instance} (hv : ValidInput q.query i) {n : ℕ}
    (e : (encoding q).Univ i ≃ Fin n) :
    ∃ f g : ℕ → ℕ, (∀ c ∈ CSet i, g (f c) = c) ∧
      readP (presOf q ((encoding q).Univ i) e) = renameInst f i := by
  let f : ℕ → ℕ := fun c => if h : c ∈ domF i.db then (e (Sum.inl ⟨c, h⟩) : ℕ) else c
  let g : ℕ → ℕ := fun k => if h : k < n then constOf (e.symm ⟨k, h⟩) else k
  have hdom : ∀ c ∈ CSet i, c ∈ domF i.db := by
    rintro c (hc | hc | ⟨p, hp, hc⟩)
    · exact mem_domF.mpr hc
    · exact mem_domF.mpr (hv.2.2.1 c hc)
    · exact mem_domF.mpr ⟨p.1, (hv.2.2.2.1 p hp).1, hc⟩
  refine ⟨f, g, fun c hc => ?_, ?_⟩
  · have hd := hdom c hc
    simp only [f, g, hd, Fin.is_lt, dite_true, Fin.eta]
    exact congrArg constOf (e.symm_apply_apply (Sum.inl ⟨c, hd⟩))
  · unfold readP
    refine (readG_equiv e (encRel q i)
      (fun {_} R x => (presOf q ((encoding q).Univ i) e).relBool R x) (fun R x => ?_)
      Fin.val).trans ?_
    · apply Bool.eq_iff_iff.mpr
      rw [presOf_relBool, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
      rfl
    · exact readG_enc (Fin.val ∘ e) f (fun c h => by simp only [f, h, dite_true]; rfl) hv

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  rw [DecisionProblem.min_holds, wellFormed_iff]
  have hinv : RelMap (relInvalid q) (![] : Fin 0 → (encoding q).Univ i) ↔
      ¬ ValidInput q.query i := by
    change (!validB q.query i) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, validB_iff]
  rw [hinv, not_not, problem_iff]
  by_cases hv : ValidInput q.query i
  · refine ⟨fun h => ⟨hv, ?_⟩, fun h => h.2.elim fun n ⟨e, he⟩ => ?_⟩
    · refine ⟨_, Fintype.equivFin _, ?_⟩
      obtain ⟨f, g, hgf, he⟩ := readP_presOf_enc hv (Fintype.equivFin _)
      rwa [he, isYes_renameInst_iff hgf]
    · obtain ⟨f, g, hgf, he'⟩ := readP_presOf_enc hv e
      rwa [he', isYes_renameInst_iff hgf] at he
  · exact iff_of_false (fun h => hv h.1) fun h => hv h.1

/-! ## Decoding -/

/-- The decoder: `none` on structures carrying the invalid-input flag, and otherwise the
instance read from the presented structure. -/
def decode (q : Param) (S : FinPresentation (L q)) : Option Instance :=
  if S.relBool (relInvalid q) ![] then none else some (readP S)

/-- Any enumeration of a presented structure reads as the instance read from the
presentation itself, up to a renaming of the constants that has a left inverse on them. -/
theorem readP_presOf_fin {q : Param} (S : FinPresentation (L q)) {m : ℕ}
    (e : Fin S.card ≃ Fin m) :
    ∃ f g : ℕ → ℕ, (∀ c ∈ CSet (readP S), g (f c) = c) ∧
      readP (presOf q (Fin S.card) e) = renameInst f (readP S) := by
  let f : ℕ → ℕ := fun c => if h : c < S.card then (e ⟨c, h⟩ : ℕ) else c
  let g : ℕ → ℕ := fun k => if h : k < m then (e.symm ⟨k, h⟩ : ℕ) else k
  refine ⟨f, g, fun c hc => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := cset_readG _ _ c hc
    simp [f, g]
  · unfold readP
    refine (readG_equiv e (fun {_} R x => S.relBool R x)
      (fun {_} R x => (presOf q (Fin S.card) e).relBool R x) (fun R x => ?_) Fin.val).trans ?_
    · apply Bool.eq_iff_iff.mpr
      rw [presOf_relBool, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
      rfl
    · rw [← readG_comp]
      congr 1
      funext y
      simp [f]

/-- A decoded instance is decided as the presented structure. -/
theorem decode_sound (q : Param) (S : FinPresentation (L q)) (i : Instance)
    (hi : i ∈ decode q S) : IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi
  · exact absurd hi (by simp)
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    rw [problem_iff]
    constructor
    · intro h
      refine ⟨S.card, Equiv.refl _, ?_⟩
      obtain ⟨f, g, hgf, he⟩ := readP_presOf_fin S (Equiv.refl _)
      rwa [he, isYes_renameInst_iff hgf]
    · rintro ⟨m, e, h⟩
      obtain ⟨f, g, hgf, he⟩ := readP_presOf_fin S e
      rwa [he, isYes_renameInst_iff hgf] at h

/-- Every well-formed presented structure decodes. -/
theorem decode_total (q : Param) (S : FinPresentation (L q)) (_ : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode q S).isSome := by
  rw [wellFormed_iff] at hW
  have hW' : ¬ S.relBool (relInvalid q) ![] = true := hW
  unfold decode
  simp [hW']

/-- The computable decoding of well-formed structures. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := decode_total q

end Spec

open DescriptiveComplexity

/-- Theorem 3.6, item 4: for each `C ∈ {Dat, LDat}`, `WhyMultiplicity_UN[C]` is NP-complete in
data complexity. Membership holds for every query of the class, and hardness for some query
of each class. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NP) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
