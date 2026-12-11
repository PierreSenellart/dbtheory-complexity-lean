import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# `WhyMultiplicity_NR[Q]` on finite structures, for a fixed linear Datalog query `Q`

Statement of Theorem 3.6, item 3 of Calautti, Livshits, Pieris, Schneider,
"Below and Above Why-Provenance for Datalog Queries" (PODS 2024):
`WhyMultiplicity_NR[LDat]` is NP-complete in data complexity.

For a fixed query `q : Problem.Param`, an instance `(D, t̄, (D', μ))` is represented by a
finite structure over the vocabulary `Spec.L q`:

* for every extensional predicate `p` of the program, a relation `fact_p` of arity `ar p`
  holding the facts of `D` with predicate `p`;
* for every extensional predicate `p`, a relation `mult_p` of arity `ar p + 1`:
  `mult_p(u, c̄)` says that the element `u` is one of the counters of the fact `p(c̄)`,
  so that the multiplicity `μ(p(c̄))` is written in unary, as the number of such `u`;
* a relation `tuple` of arity `ar R` holding the answer tuple `t̄`.

The decision problem `Spec.problem q` asks for a non-recursive proof tree, whose labels are
facts over the elements of the structure, with root `R(t̄)` and whose number of leaves
labeled by each fact `α` is the number of counters of `α`.  See `Spec.NOTES.md` for the
encoding and its choices.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## Facts and proof trees over an arbitrary set of constants -/

/-- A fact `R(c̄)` whose constants are taken from the type `C`. -/
structure GFact (C : Type) where
  /-- The predicate name. -/
  pred : ℕ
  /-- The tuple of constants. -/
  args : List C

/-- Renaming the constants of a fact. -/
def GFact.map {C C' : Type} (φ : C → C') (a : GFact C) : GFact C' := ⟨a.pred, a.args.map φ⟩

/-- A finite rooted tree whose nodes are labeled by facts over `C`, children in order. -/
inductive GTree (C : Type) where
  | node : GFact C → List (GTree C) → GTree C

variable {C C' C'' : Type}

/-- The label of the root. -/
def GTree.label : GTree C → GFact C
  | .node a _ => a

mutual
/-- The labels of the leaves, one entry per leaf. -/
def GTree.leaves : GTree C → List (GFact C)
  | .node a [] => [a]
  | .node _ (c :: cs) => GTree.leavesList (c :: cs)

/-- The concatenation of the leaf labels of a list of trees. -/
def GTree.leavesList : List (GTree C) → List (GFact C)
  | [] => []
  | t :: ts => t.leaves ++ GTree.leavesList ts
end

mutual
/-- Renaming the constants of every label of a tree. -/
def GTree.map (φ : C → C') : GTree C → GTree C'
  | .node a cs => .node (a.map φ) (GTree.mapList φ cs)

/-- Renaming the constants of every label of a list of trees. -/
def GTree.mapList (φ : C → C') : List (GTree C) → List (GTree C')
  | [] => []
  | t :: ts => t.map φ :: GTree.mapList φ ts
end

/-- `GLabelOccurs b T`: some node of `T` (possibly its root) is labeled `b`. -/
inductive GLabelOccurs (b : GFact C) : GTree C → Prop
  | root (cs : List (GTree C)) : GLabelOccurs b (.node b cs)
  | child (a : GFact C) (cs : List (GTree C)) (c : GTree C) :
      c ∈ cs → GLabelOccurs b c → GLabelOccurs b (.node a cs)

/-- No node has a proper descendant with the same label. -/
inductive GNonRec : GTree C → Prop
  | mk (a : GFact C) (cs : List (GTree C)) :
      (∀ c ∈ cs, ¬ GLabelOccurs a c) → (∀ c ∈ cs, GNonRec c) → GNonRec (.node a cs)

/-- Applying an assignment of constants of `C` to the variables of an atom. -/
def ginst (h : ℕ → C) (a : Atom) : GFact C := ⟨a.pred, a.args.map h⟩

/-- `α ∈ base(D, Σ)`, for a database given as a predicate on facts over `C`: the predicate
of `α` is in `sch(Σ)`, its arity is right, and its constants occur in facts of the
database. -/
def GInBase (q : Param) (DB : GFact C → Prop) (α : GFact C) : Prop :=
  OccursIn q.program α.pred ∧ α.args.length = q.ar α.pred ∧
    ∀ c ∈ α.args, ∃ f, DB f ∧ c ∈ f.args

/-- Definition 2.1 (without the root condition), over constants of `C`: every label is in
`base(D, Σ)`, every leaf is labeled by a fact of the database, and every node with
children is justified by a rule of the program and an assignment. -/
inductive IsGPT (q : Param) (DB : GFact C → Prop) : GTree C → Prop
  | leaf (a : GFact C) : GInBase q DB a → DB a → IsGPT q DB (.node a [])
  | step (a : GFact C) (cs : List (GTree C)) (σ : Rule) (h : ℕ → C) :
      GInBase q DB a → cs ≠ [] → σ ∈ q.program →
      a = ginst h σ.head →
      cs.map GTree.label = σ.body.map (ginst h) →
      (∀ c ∈ cs, IsGPT q DB c) →
      IsGPT q DB (.node a cs)

/-! ### Basic lemmas on generic trees -/

theorem GFact.map_map (φ : C → C') (ψ : C' → C'') (a : GFact C) :
    (a.map φ).map ψ = a.map (ψ ∘ φ) := by
  simp [GFact.map, List.map_map]

theorem GFact.map_injective {φ : C → C'} (hφ : Function.Injective φ) :
    Function.Injective (GFact.map φ) := by
  rintro ⟨p, l⟩ ⟨p', l'⟩ h
  simp only [GFact.map, GFact.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [List.map_inj_right hφ] at h
  rw [h]

theorem GTree.mapList_eq (φ : C → C') (cs : List (GTree C)) :
    GTree.mapList φ cs = cs.map (GTree.map φ) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [GTree.mapList, ih]

theorem GTree.map_node (φ : C → C') (a : GFact C) (cs : List (GTree C)) :
    (GTree.node a cs).map φ = .node (a.map φ) (cs.map (GTree.map φ)) := by
  rw [GTree.map, GTree.mapList_eq]

theorem GTree.label_map (φ : C → C') (T : GTree C) : (T.map φ).label = T.label.map φ := by
  cases T; simp [GTree.map_node, GTree.label]

theorem GTree.leavesList_eq (cs : List (GTree C)) :
    GTree.leavesList cs = cs.flatMap GTree.leaves := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [GTree.leavesList, ih]

theorem GTree.leaves_node (a : GFact C) (cs : List (GTree C)) (h : cs ≠ []) :
    (GTree.node a cs).leaves = cs.flatMap GTree.leaves := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => rw [GTree.leaves, GTree.leavesList_eq]

theorem GTree.leaves_map (φ : C → C') : ∀ T : GTree C,
    (T.map φ).leaves = T.leaves.map (GFact.map φ)
  | .node a [] => by simp [GTree.map_node, GTree.leaves]
  | .node a (c :: cs) => by
    rw [GTree.map_node, GTree.leaves_node _ _ (by simp), GTree.leaves_node _ _ (by simp)]
    simp only [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun t ht => ?_
    have : sizeOf t < 1 + sizeOf a + (1 + sizeOf c + sizeOf cs) := by
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · have := List.sizeOf_lt_of_mem ht; omega
    exact GTree.leaves_map φ t
termination_by T => sizeOf T

theorem GTree.map_map (φ : C → C') (ψ : C' → C'') : ∀ T : GTree C,
    (T.map φ).map ψ = T.map (ψ ∘ φ)
  | .node a cs => by
    simp only [GTree.map_node, List.map_map, GFact.map_map, GTree.node.injEq, true_and]
    refine List.map_congr_left fun t ht => ?_
    have : sizeOf t < 1 + sizeOf a + sizeOf cs := by
      have := List.sizeOf_lt_of_mem ht; omega
    exact GTree.map_map φ ψ t
termination_by T => sizeOf T

/-- A tree is unchanged by a renaming that fixes the constants of all its labels. -/
theorem GTree.map_eq_self (ψ : C → C) : ∀ T : GTree C,
    (∀ b, GLabelOccurs b T → ∀ c ∈ b.args, ψ c = c) → T.map ψ = T
  | .node a cs, h => by
    rw [GTree.map_node]
    congr 1
    · have ha := h a (.root cs)
      cases a with
      | mk p l =>
        simp only [GFact.map, GFact.mk.injEq, true_and]
        exact List.map_congr_left ha |>.trans (List.map_id _)
    · conv_rhs => rw [← List.map_id cs]
      refine List.map_congr_left fun t ht => ?_
      have : sizeOf t < 1 + sizeOf a + sizeOf cs := by
        have := List.sizeOf_lt_of_mem ht; omega
      exact GTree.map_eq_self ψ t fun b hb => h b (.child a cs t ht hb)
termination_by T => sizeOf T

theorem GLabelOccurs.map (φ : C → C') {b : GFact C} {T : GTree C} (h : GLabelOccurs b T) :
    GLabelOccurs (b.map φ) (T.map φ) := by
  induction h with
  | root cs => rw [GTree.map_node]; exact .root _
  | child a cs c hc _ ih =>
    rw [GTree.map_node]; exact .child _ _ _ (List.mem_map_of_mem hc) ih

theorem GLabelOccurs.of_map {φ : C → C'} (hφ : Function.Injective φ) {b : GFact C}
    {T : GTree C} (h : GLabelOccurs (b.map φ) (T.map φ)) : GLabelOccurs b T := by
  generalize hb' : b.map φ = b' at h
  generalize hT' : T.map φ = T' at h
  induction h generalizing T with
  | root cs =>
    obtain ⟨a, cs0⟩ := T
    rw [GTree.map_node, GTree.node.injEq] at hT'
    have : a = b := GFact.map_injective hφ (hT'.1.trans hb'.symm)
    subst this; exact .root _
  | child a cs c hc _ ih =>
    obtain ⟨a0, cs0⟩ := T
    rw [GTree.map_node, GTree.node.injEq] at hT'
    rw [← hT'.2] at hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact .child _ _ _ hc0 (ih rfl)

theorem GNonRec.map {φ : C → C'} (hφ : Function.Injective φ) {T : GTree C} (h : GNonRec T) :
    GNonRec (T.map φ) := by
  induction h with
  | mk a cs hno _ ih =>
    rw [GTree.map_node]
    refine .mk _ _ (fun c hc hocc => ?_) (fun c hc => ?_)
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact hno c0 hc0 (GLabelOccurs.of_map hφ hocc)
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ih c0 hc0

theorem GNonRec.of_map {φ : C → C'} {T : GTree C} (h : GNonRec (T.map φ)) : GNonRec T := by
  generalize hT' : T.map φ = T' at h
  induction h generalizing T with
  | mk a cs hno _ ih =>
    obtain ⟨a0, cs0⟩ := T
    rw [GTree.map_node, GTree.node.injEq] at hT'
    obtain ⟨rfl, rfl⟩ := hT'
    refine .mk _ _ (fun c hc hocc => ?_) (fun c hc => ?_)
    · exact hno _ (List.mem_map_of_mem hc) (hocc.map φ)
    · exact ih _ (List.mem_map_of_mem hc) rfl

theorem ginst_map (h : ℕ → C) (φ : C → C') (a : Atom) :
    (ginst h a).map φ = ginst (φ ∘ h) a := by
  simp [ginst, GFact.map, List.map_map]

/-- Proof trees are preserved by a renaming of constants that maps database facts to
database facts. -/
theorem IsGPT.map {q : Param} {DB : GFact C → Prop} {DB' : GFact C' → Prop} (φ : C → C')
    (hDB : ∀ α, DB α → DB' (α.map φ)) {T : GTree C} (hT : IsGPT q DB T) :
    IsGPT q DB' (T.map φ) := by
  have hbase : ∀ α, GInBase q DB α → GInBase q DB' (α.map φ) := by
    rintro ⟨p, l⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [GFact.map] using h2, fun c hc => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨f, hf, hcf⟩ := h3 c0 hc0
    exact ⟨f.map φ, hDB f hf, List.mem_map_of_mem hcf⟩
  induction hT with
  | leaf a hb hd =>
    rw [GTree.map_node]; exact .leaf _ (hbase a hb) (hDB a hd)
  | step a cs σ h hb hne hσ ha hcs _ ih =>
    rw [GTree.map_node]
    refine .step _ _ σ (φ ∘ h) (hbase a hb) (by simpa using hne) hσ
      (by rw [ha, ginst_map]) ?_ (fun c hc => ?_)
    · rw [List.map_map]
      have : GTree.label ∘ GTree.map φ = GFact.map φ ∘ GTree.label := by
        funext t; exact GTree.label_map φ t
      rw [this, ← List.map_map, hcs, List.map_map]
      exact List.map_congr_left fun x _ => ginst_map h φ x
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ih c0 hc0

theorem IsGPT.label_inBase {q : Param} {DB : GFact C → Prop} {T : GTree C}
    (hT : IsGPT q DB T) : GInBase q DB T.label := by
  cases hT with
  | leaf a hb _ => exact hb
  | step a cs σ h hb => exact hb

theorem IsGPT.labelOccurs_inBase {q : Param} {DB : GFact C → Prop} {T : GTree C}
    (hT : IsGPT q DB T) {b : GFact C} (hb : GLabelOccurs b T) : GInBase q DB b := by
  induction hb with
  | root cs => exact hT.label_inBase
  | child a cs c hc _ ih =>
    cases hT with
    | leaf => simp at hc
    | step _ _ σ h _ _ _ _ _ hch => exact ih (hch c hc)

theorem IsGPT.leaf_db {q : Param} {DB : GFact C → Prop} {T : GTree C}
    (hT : IsGPT q DB T) {α : GFact C} (hα : α ∈ T.leaves) : DB α := by
  induction hT with
  | leaf a _ hd =>
    simp only [GTree.leaves, List.mem_singleton] at hα; exact hα ▸ hd
  | step a cs σ h _ hne _ _ _ _ ih =>
    rw [GTree.leaves_node _ _ hne, List.mem_flatMap] at hα
    obtain ⟨c, hc, hαc⟩ := hα
    exact ih c hc hαc

theorem List.exists_of_forall_mem_map {α β : Type} {P : α → Prop} {f : α → β} :
    ∀ {l : List β}, (∀ b ∈ l, ∃ a, P a ∧ f a = b) → ∃ l' : List α, (∀ a ∈ l', P a) ∧
      l'.map f = l
  | [], _ => ⟨[], by simp, rfl⟩
  | b :: l, h => by
    obtain ⟨a, ha, rfl⟩ := h b (List.mem_cons_self ..)
    obtain ⟨l', hl', rfl⟩ := List.exists_of_forall_mem_map (l := l)
      (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨a :: l', by simp [ha]; exact hl', rfl⟩

/-- Every proof tree over `C'` whose database facts are renamings of database facts over
`C`, along an injective renaming, is itself the renaming of a proof tree over `C`. -/
theorem IsGPT.exists_preimage {q : Param} {DB : GFact C → Prop} {DB' : GFact C' → Prop}
    [Nonempty C] (g : C → C') (hg : Function.Injective g)
    (hDB : ∀ α', DB' α' → ∃ α : GFact C, DB α ∧ α.map g = α') {T' : GTree C'} (hT : IsGPT q DB' T') :
    ∃ T, IsGPT q DB T ∧ T.map g = T' := by
  -- constants in `base` are renamings
  have hrange : ∀ α', GInBase q DB' α' → ∀ c ∈ α'.args, ∃ c0, g c0 = c := by
    intro α' hb c hc
    obtain ⟨f, hf, hcf⟩ := hb.2.2 c hc
    obtain ⟨f0, -, rfl⟩ := hDB f hf
    obtain ⟨c0, -, rfl⟩ := List.mem_map.mp hcf
    exact ⟨c0, rfl⟩
  have hbase : ∀ α : GFact C, GInBase q DB' (α.map g) → GInBase q DB α := by
    rintro ⟨p, l⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [GFact.map] using h2, fun c hc => ?_⟩
    obtain ⟨f, hf, hcf⟩ := h3 (g c) (List.mem_map_of_mem hc)
    obtain ⟨f0, hf0, rfl⟩ := hDB f hf
    obtain ⟨c1, hc1, hc1e⟩ := List.mem_map.mp hcf
    exact ⟨f0, hf0, hg hc1e ▸ hc1⟩
  have hpre : ∀ α', GInBase q DB' α' → ∃ α : GFact C, α.map g = α' := by
    rintro ⟨p, l⟩ hb
    obtain ⟨l0, -, hl0⟩ := List.exists_of_forall_mem_map (P := fun _ => True) (f := g)
      (l := l) (fun c hc => by
        obtain ⟨c0, hc0⟩ := hrange _ hb c hc; exact ⟨c0, trivial, hc0⟩)
    exact ⟨⟨p, l0⟩, by simp [GFact.map, hl0]⟩
  induction hT with
  | leaf a hb hd =>
    obtain ⟨a0, ha0, rfl⟩ := hDB a hd
    exact ⟨.node a0 [], .leaf _ (hbase a0 hb) ha0, by simp [GTree.map_node]⟩
  | step a cs σ h hb hne hσ ha hcs hch ih =>
    obtain ⟨cs0, hcs0, rfl⟩ := List.exists_of_forall_mem_map (l := cs) ih
    obtain ⟨a0, rfl⟩ := hpre a hb
    let ginv := Function.invFun g
    have hfix : ∀ c, (∃ c0, g c0 = c) → g (ginv c) = c := fun c hc => Function.invFun_eq hc
    -- an atom whose instance has its constants in the range of `g`
    have hatom : ∀ x : Atom, (∀ c ∈ (ginst h x).args, ∃ c0, g c0 = c) →
        (ginst (ginv ∘ h) x).map g = ginst h x := by
      intro x hx
      rw [ginst_map]
      simp only [ginst, GFact.mk.injEq, true_and]
      refine List.map_congr_left fun v hv => ?_
      exact hfix _ (hx _ (List.mem_map_of_mem hv))
    have hhead : ginst (ginv ∘ h) σ.head = a0 := by
      apply GFact.map_injective hg
      rw [hatom σ.head (ha ▸ hrange _ hb), ha]
    have hbody : cs0.map GTree.label = σ.body.map (ginst (ginv ∘ h)) := by
      apply List.map_injective_iff.mpr (GFact.map_injective hg)
      rw [List.map_map, List.map_map]
      have h1 : GFact.map g ∘ GTree.label = GTree.label ∘ GTree.map g := by
        funext t; exact (GTree.label_map g t).symm
      rw [h1, ← List.map_map, hcs]
      refine List.map_congr_left fun x hx => (hatom x ?_).symm
      have : ginst h x ∈ (cs0.map (GTree.map g)).map GTree.label := by
        rw [hcs]; exact List.mem_map_of_mem hx
      obtain ⟨t, ht, hte⟩ := List.mem_map.mp this
      rw [← hte]
      exact hrange _ (hch t ht).label_inBase
    refine ⟨.node a0 cs0, .step _ _ σ (ginv ∘ h) (hbase a0 hb) ?_ hσ hhead.symm hbody
      hcs0, ?_⟩
    · rintro rfl; exact hne rfl
    · rw [GTree.map_node]

/-! ### Concrete facts and proof trees as generic ones over `ℕ` -/

/-- A concrete fact as a fact over `ℕ`. -/
def toGF (a : Fact) : GFact ℕ := ⟨a.pred, a.args⟩

/-- A fact over `ℕ` as a concrete fact. -/
def ofGF (a : GFact ℕ) : Fact := ⟨a.pred, a.args⟩

@[simp] theorem ofGF_toGF (a : Fact) : ofGF (toGF a) = a := rfl
@[simp] theorem toGF_ofGF (a : GFact ℕ) : toGF (ofGF a) = a := rfl

theorem toGF_injective : Function.Injective toGF := fun a b h => by
  rw [← ofGF_toGF a, h, ofGF_toGF]

theorem ofGF_injective : Function.Injective ofGF := fun a b h => by
  rw [← toGF_ofGF a, h, toGF_ofGF]

mutual
/-- A concrete tree as a tree over `ℕ`. -/
def ofP : PTree → GTree ℕ
  | .node a cs => .node (toGF a) (ofPList cs)
/-- A list of concrete trees as trees over `ℕ`. -/
def ofPList : List PTree → List (GTree ℕ)
  | [] => []
  | t :: ts => ofP t :: ofPList ts
end

mutual
/-- A tree over `ℕ` as a concrete tree. -/
def toP : GTree ℕ → PTree
  | .node a cs => .node (ofGF a) (toPList cs)
/-- A list of trees over `ℕ` as concrete trees. -/
def toPList : List (GTree ℕ) → List PTree
  | [] => []
  | t :: ts => toP t :: toPList ts
end

theorem ofPList_eq (cs : List PTree) : ofPList cs = cs.map ofP := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ofPList, ih]

theorem toPList_eq (cs : List (GTree ℕ)) : toPList cs = cs.map toP := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [toPList, ih]

theorem ofP_node (a : Fact) (cs : List PTree) :
    ofP (.node a cs) = .node (toGF a) (cs.map ofP) := by
  rw [ofP, ofPList_eq]

theorem toP_node (a : GFact ℕ) (cs : List (GTree ℕ)) :
    toP (.node a cs) = .node (ofGF a) (cs.map toP) := by
  rw [toP, toPList_eq]

theorem ofP_toP : ∀ T : GTree ℕ, ofP (toP T) = T
  | .node a cs => by
    rw [toP_node, ofP_node, List.map_map, toGF_ofGF]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    refine List.map_congr_left fun t ht => ?_
    have : sizeOf t < 1 + sizeOf a + sizeOf cs := by
      have := List.sizeOf_lt_of_mem ht; omega
    exact ofP_toP t
termination_by T => sizeOf T

theorem toP_ofP : ∀ T : PTree, toP (ofP T) = T
  | .node a cs => by
    rw [ofP_node, toP_node, List.map_map, ofGF_toGF]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    refine List.map_congr_left fun t ht => ?_
    have : sizeOf t < 1 + sizeOf a + sizeOf cs := by
      have := List.sizeOf_lt_of_mem ht; omega
    exact toP_ofP t
termination_by T => sizeOf T

theorem label_ofP (T : PTree) : (ofP T).label = toGF T.label := by
  cases T; rw [ofP_node]; rfl

theorem PTree.leavesList_eq (cs : List PTree) :
    PTree.leavesList cs = cs.flatMap PTree.leaves := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [PTree.leavesList, ih]

theorem PTree.leaves_node (a : Fact) (cs : List PTree) (h : cs ≠ []) :
    (PTree.node a cs).leaves = cs.flatMap PTree.leaves := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => rw [PTree.leaves, PTree.leavesList_eq]

theorem leaves_ofP : ∀ T : PTree, (ofP T).leaves = T.leaves.map toGF
  | .node a [] => by simp [ofP_node, GTree.leaves, PTree.leaves]
  | .node a (c :: cs) => by
    rw [ofP_node, GTree.leaves_node _ _ (by simp), PTree.leaves_node _ _ (by simp)]
    simp only [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun t ht => ?_
    have : sizeOf t < 1 + sizeOf a + (1 + sizeOf c + sizeOf cs) := by
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · have := List.sizeOf_lt_of_mem ht; omega
    exact leaves_ofP t
termination_by T => sizeOf T

theorem labelOccurs_ofP {b : Fact} {T : PTree} (h : LabelOccurs b T) :
    GLabelOccurs (toGF b) (ofP T) := by
  induction h with
  | root cs => rw [ofP_node]; exact .root _
  | child a cs c hc _ ih => rw [ofP_node]; exact .child _ _ _ (List.mem_map_of_mem hc) ih

theorem labelOccurs_toP {b : GFact ℕ} {T : GTree ℕ} (h : GLabelOccurs b T) :
    LabelOccurs (ofGF b) (toP T) := by
  induction h with
  | root cs => rw [toP_node]; exact .root _
  | child a cs c hc _ ih => rw [toP_node]; exact .child _ _ _ (List.mem_map_of_mem hc) ih

theorem nonRec_ofP {T : PTree} (h : NonRecursive T) : GNonRec (ofP T) := by
  induction h with
  | mk a cs hno _ ih =>
    rw [ofP_node]
    refine .mk _ _ (fun c hc hocc => ?_) (fun c hc => ?_)
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      have := labelOccurs_toP hocc
      rw [ofGF_toGF, toP_ofP] at this
      exact hno c0 hc0 this
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ih c0 hc0

theorem nonRec_toP {T : GTree ℕ} (h : GNonRec T) : NonRecursive (toP T) := by
  induction h with
  | mk a cs hno _ ih =>
    rw [toP_node]
    refine .mk _ _ (fun c hc hocc => ?_) (fun c hc => ?_)
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      have := labelOccurs_ofP hocc
      rw [toGF_ofGF, ofP_toP] at this
      exact hno c0 hc0 this
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ih c0 hc0

theorem nonRec_iff_ofP (T : PTree) : NonRecursive T ↔ GNonRec (ofP T) :=
  ⟨nonRec_ofP, fun h => toP_ofP T ▸ nonRec_toP h⟩

/-- The database `D` as a predicate on facts over `ℕ`. -/
def dbN (D : Finset Fact) (α : GFact ℕ) : Prop := ofGF α ∈ D

theorem inBase_iff (q : Param) (D : Finset Fact) (a : Fact) :
    InBase q D a ↔ GInBase q (dbN D) (toGF a) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun c _ => ?_))
  exact ⟨fun ⟨f, hf, hc⟩ => ⟨toGF f, hf, hc⟩, fun ⟨f, hf, hc⟩ => ⟨ofGF f, hf, hc⟩⟩

theorem toGF_inst (h : ℕ → ℕ) (a : Atom) : toGF (a.inst h) = ginst h a := rfl

theorem isProofTree_ofP {q : Param} {D : Finset Fact} {T : PTree} (hT : IsProofTree q D T) :
    IsGPT q (dbN D) (ofP T) := by
  induction hT with
  | leaf a hb hd => rw [ofP_node]; exact .leaf _ ((inBase_iff q D a).mp hb) hd
  | step a cs σ h hb hne hσ ha hcs _ ih =>
    rw [ofP_node]
    refine .step _ _ σ h ((inBase_iff q D a).mp hb) (by simpa using hne) hσ
      (by rw [ha]; rfl) ?_ (fun c hc => ?_)
    · rw [List.map_map]
      have : GTree.label ∘ ofP = toGF ∘ PTree.label := by funext t; exact label_ofP t
      rw [this, ← List.map_map, hcs, List.map_map]
      rfl
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ih c0 hc0

theorem isProofTree_toP {q : Param} {D : Finset Fact} {T : GTree ℕ}
    (hT : IsGPT q (dbN D) T) : IsProofTree q D (toP T) := by
  induction hT with
  | leaf a hb hd =>
    rw [toP_node]; exact .leaf _ ((inBase_iff q D _).mpr hb) hd
  | step a cs σ h hb hne hσ ha hcs _ ih =>
    rw [toP_node]
    refine .step _ _ σ h ((inBase_iff q D _).mpr hb) (by simpa using hne) hσ
      (by rw [ha]; rfl) ?_ (fun c hc => ?_)
    · apply List.map_injective_iff.mpr toGF_injective
      rw [List.map_map, List.map_map]
      have : (toGF ∘ PTree.label) ∘ toP = GTree.label := by
        funext t; cases t; rw [Function.comp_apply, Function.comp_apply, toP_node]; rfl
      rw [this, hcs, List.map_map]
      rfl
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ih c0 hc0

theorem isProofTree_iff_ofP (q : Param) (D : Finset Fact) (T : PTree) :
    IsProofTree q D T ↔ IsGPT q (dbN D) (ofP T) :=
  ⟨isProofTree_ofP, fun h => toP_ofP T ▸ isProofTree_toP h⟩

/-! ### A bound on the number of leaves of a non-recursive proof tree

`leafBound q i` bounds the number of leaves of every non-recursive proof tree w.r.t. the
database `D` of the instance `i`
(`count_le_leafBound`); it is used to cap the multiplicities of the bag before they are
written in unary. -/

/-- The predicates occurring in the program, `sch(Σ)`. -/
def progPredsF (q : Param) : Finset ℕ :=
  (q.program.flatMap fun σ => (σ.head :: σ.body).map Atom.pred).toFinset

theorem mem_progPredsF (q : Param) (p : ℕ) : p ∈ progPredsF q ↔ OccursIn q.program p := by
  simp only [progPredsF, OccursIn, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_cons]

/-- `dom(D)`, the constants occurring in the facts of `D`. -/
def domF (D : Finset Fact) : Finset ℕ := D.biUnion fun f => f.args.toFinset

theorem mem_domF (D : Finset Fact) (c : ℕ) : c ∈ domF D ↔ InDom D c := by
  simp [domF, InDom]

/-- The lists of length `n` over `S`. -/
def tuplesF (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (S ×ˢ tuplesF S n).image fun x => x.1 :: x.2

theorem mem_tuplesF (S : Finset ℕ) : ∀ (n : ℕ) (l : List ℕ),
    l ∈ tuplesF S n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ S
  | 0, l => by cases l <;> simp [tuplesF]
  | n + 1, [] => by simp [tuplesF]
  | n + 1, x :: l => by
    simp only [tuplesF, Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq,
      List.length_cons, List.mem_cons, forall_eq_or_imp, add_left_inj]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨((mem_tuplesF S n b).mp hb).1, ha, ((mem_tuplesF S n b).mp hb).2⟩
    · rintro ⟨hl, hx, hl'⟩
      exact ⟨x, l, ⟨hx, (mem_tuplesF S n l).mpr ⟨hl, hl'⟩⟩, rfl, rfl⟩

theorem card_tuplesF (S : Finset ℕ) : ∀ n, (tuplesF S n).card ≤ S.card ^ n
  | 0 => by simp [tuplesF]
  | n + 1 => by
    simp only [tuplesF]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (card_tuplesF S n)

/-- A finite superset of `base(D, Σ)`: facts over `sch(Σ)` with the right arity and
constants in `dom(D)`. -/
def baseF (q : Param) (D : Finset Fact) : Finset Fact :=
  (progPredsF q).biUnion fun p => (tuplesF (domF D) (q.ar p)).image fun l => (⟨p, l⟩ : Fact)

theorem mem_baseF_of_inBase {q : Param} {D : Finset Fact} {α : Fact} (h : InBase q D α) :
    α ∈ baseF q D := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [baseF, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨α.pred, (mem_progPredsF q _).mpr h1, α.args,
    (mem_tuplesF _ _ _).mpr ⟨h2, fun c hc => (mem_domF D c).mpr (h3 c hc)⟩, rfl⟩

/-- The maximal length of a rule body. -/
def maxBody (q : Param) : ℕ := (q.program.map fun σ => σ.body.length).foldr max 0

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem le_maxBody {q : Param} {σ : Rule} (h : σ ∈ q.program) : σ.body.length ≤ maxBody q :=
  le_foldr_max (List.mem_map_of_mem h)

/-- The maximal arity of a predicate of the program. -/
def maxAr (q : Param) : ℕ := (progPredsF q).sup q.ar

theorem card_baseF_le (q : Param) (D : Finset Fact) (s : ℕ) (hs : (domF D).card ≤ s) :
    (baseF q D).card ≤ (progPredsF q).card * (s + 1) ^ maxAr q := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun p hp => Finset.card_image_le.trans
    ((card_tuplesF _ _).trans ?_)).trans (by rw [Finset.sum_const, smul_eq_mul])
  exact (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := q.ar) hp))

/-- An upper bound on the number of leaves of a non-recursive proof tree w.r.t. `D`:
`maxBody q · |sch(Σ)| · (|dom(D)| + 1) ^ maxAr q + 1`, for the database `D` of the
instance `i`. -/
def leafBound (q : Param) (i : Instance) : ℕ :=
  maxBody q * ((progPredsF q).card * ((domF i.db).card + 1) ^ maxAr q) + 1

theorem sum_le_ite {α : Type} (l : List α) (f : α → ℕ) (p : α → Bool) (X : ℕ)
    (h : ∀ a ∈ l, f a ≤ if p a then X else 1) :
    (l.map f).sum ≤ l.countP p * X + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
    split_ifs at ha ⊢ with hp <;> simp_all <;> nlinarith

theorem isIntensionalB_of_mem {prog : List Rule} {σ : Rule} (h : σ ∈ prog) :
    isIntensionalB prog σ.head.pred = true := by
  simp only [isIntensionalB, List.any_eq_true, beq_iff_eq]
  exact ⟨σ, h, rfl⟩

theorem leaves_length_le (q : Param) (D : Finset Fact) (U : Finset Fact) (T : PTree)
    (hT : IsProofTree q D T) (hnr : NonRecursive T) (hU : ∀ b, LabelOccurs b T → b ∈ U) :
    T.leaves.length ≤ maxBody q * U.card + 1 := by
  induction hT generalizing U with
  | leaf a _ _ => simp [PTree.leaves]
  | step a cs σ h hb hne hσ ha hcs hch ih =>
    cases hnr with
    | mk _ _ hno hnrc =>
    have haU : a ∈ U := hU a (.root cs)
    obtain ⟨k, hk⟩ : ∃ k, U.card = k + 1 :=
      ⟨U.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨a, haU⟩)).symm⟩
    have hchild : ∀ c ∈ cs, c.leaves.length ≤
        if isIntensionalB q.program c.label.pred then maxBody q * k + 1 else 1 := by
      intro c hc
      split_ifs with hi
      · have := ih c hc (U.erase a) (hnrc c hc) fun b hb =>
          Finset.mem_erase.mpr ⟨fun hba => hno c hc (hba ▸ hb), hU b (.child a cs c hc hb)⟩
        rwa [Finset.card_erase_of_mem haU, hk, Nat.add_sub_cancel] at this
      · cases hch c hc with
        | leaf b _ _ => simp [PTree.leaves]
        | step b cs' σ' h' _ _ hσ' hb' _ _ =>
          exfalso; apply hi
          rw [PTree.label, hb']
          exact isIntensionalB_of_mem hσ'
    have hcount : cs.countP (fun c => isIntensionalB q.program c.label.pred) ≤ 1 := by
      have e1 : cs.countP (fun c => isIntensionalB q.program c.label.pred) =
          (cs.map PTree.label).countP (fun b => isIntensionalB q.program b.pred) := by
        rw [List.countP_map]; rfl
      rw [e1, hcs, List.countP_map]
      have := q.linear σ hσ
      rw [← List.countP_eq_length_filter] at this
      exact le_of_eq_of_le (by rfl) this
    have hlen : cs.length ≤ maxBody q := by
      have := congrArg List.length hcs
      simp only [List.length_map] at this
      rw [this]; exact le_maxBody hσ
    rw [PTree.leaves_node _ _ hne, List.length_flatMap, hk]
    calc (cs.map fun c => c.leaves.length).sum
        ≤ cs.countP (fun c => isIntensionalB q.program c.label.pred) * (maxBody q * k + 1)
          + cs.length := sum_le_ite cs _ _ _ hchild
      _ ≤ 1 * (maxBody q * k + 1) + maxBody q :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hcount) hlen
      _ = maxBody q * (k + 1) + 1 := by ring

theorem ptree_labelOccurs_inBase {q : Param} {D : Finset Fact} {T : PTree}
    (hT : IsProofTree q D T) {b : Fact} (hb : LabelOccurs b T) : InBase q D b :=
  (inBase_iff q D b).mpr ((isProofTree_ofP hT).labelOccurs_inBase (labelOccurs_ofP hb))

theorem count_le_leafBound {q : Param} {i : Instance} {T : PTree}
    (hT : IsProofTree q i.db T) (hnr : NonRecursive T) (α : Fact) :
    T.leaves.count α ≤ leafBound q i :=
  List.count_le_length.trans ((leaves_length_le q i.db _ T hT hnr fun _ hb =>
    mem_baseF_of_inBase (ptree_labelOccurs_inBase hT hb)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_baseF_le q i.db _ le_rfl)) _))

/-! ## The vocabulary -/

/-- The extensional predicates of the program, `edb(Σ)`. -/
def edbF (q : Param) : Finset ℕ :=
  (progPredsF q).filter fun p => isIntensionalB q.program p = false

theorem isIntensionalB_iff (prog : List Rule) (p : ℕ) :
    isIntensionalB prog p = true ↔ IsIntensional prog p := by
  simp [isIntensionalB, IsIntensional, List.any_eq_true]

theorem mem_edbF (q : Param) (p : ℕ) : p ∈ edbF q ↔ IsExtensional q.program p := by
  simp only [edbF, Finset.mem_filter, mem_progPredsF, IsExtensional, ← isIntensionalB_iff,
    Bool.not_eq_true]

/-- The relation symbols, indexed by their arity:
* `fact p` (arity `ar p`), for `p ∈ edb(Σ)`: the facts of `D` with predicate `p`;
* `mult p` (arity `ar p + 1`), for `p ∈ edb(Σ)`: `mult p (u, c̄)` says that `u` is one of
  the counters of the fact `p(c̄)` of the bag, whose multiplicity is the number of its
  counters;
* `tuple` (arity `ar R`): the answer tuple `t̄`. -/
inductive Rel (q : Param) : ℕ → Type
  | fact (p : ℕ) (hp : p ∈ edbF q) : Rel q (q.ar p)
  | mult (p : ℕ) (hp : p ∈ edbF q) : Rel q (q.ar p + 1)
  | tuple : Rel q (q.ar q.answer)

/-- The relational vocabulary of the instances of `WhyMultiplicity_NR[q]`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The relation symbol `fact p`. -/
def factR (q : Param) (p : ℕ) (hp : p ∈ edbF q) : (L q).Relations (q.ar p) := Rel.fact p hp

/-- The relation symbol `mult p`. -/
def multR (q : Param) (p : ℕ) (hp : p ∈ edbF q) : (L q).Relations (q.ar p + 1) :=
  Rel.mult p hp

/-- The relation symbol `tuple`. -/
def tupleR (q : Param) : (L q).Relations (q.ar q.answer) := Rel.tuple

/-! ## The problem on structures -/

section Semantics

variable (q : Param) (A : Type) [(L q).Structure A]

/-- The database of a structure: the facts `p(c̄)` with `p ∈ edb(Σ)` and `fact p (c̄)`. -/
def DBOf (α : GFact A) : Prop :=
  ∃ p, ∃ hp : p ∈ edbF q, ∃ x : Fin (q.ar p) → A,
    RelMap (factR q p hp) x ∧ α = ⟨p, List.ofFn x⟩

/-- `MultOf α u`: `u` is a counter of the fact `α`, i.e., `α = p(c̄)` with `mult p (u, c̄)`. -/
def MultOf (α : GFact A) (u : A) : Prop :=
  ∃ p, ∃ hp : p ∈ edbF q, ∃ x : Fin (q.ar p) → A,
    RelMap (multR q p hp) (Fin.cons u x) ∧ α = ⟨p, List.ofFn x⟩

open Classical in
/-- The yes-instances: for some answer tuple `t̄` (a tuple of the relation `tuple`), there is
a non-recursive proof tree of `R(t̄)` w.r.t. the database of the structure, whose labels are
facts over the elements of the structure, such that every fact `α` labels exactly as many
leaves as `α` has counters. -/
def Holds : Prop :=
  ∃ x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x ∧
    ∃ T : GTree A, T.label = ⟨q.answer, List.ofFn x⟩ ∧ IsGPT q (DBOf q A) T ∧ GNonRec T ∧
      ∀ α : GFact A, T.leaves.count α = Nat.card {u : A // MultOf q A α u}

end Semantics

section Invariance

variable {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

theorem GFact.map_id' (a : GFact C) : a.map id = a := by
  simp [GFact.map]

theorem dbOf_map (e : A ≃[L q] B) {α : GFact A} (h : DBOf q A α) : DBOf q B (α.map e) := by
  obtain ⟨p, hp, x, hx, rfl⟩ := h
  exact ⟨p, hp, e ∘ x, (e.map_rel _ x).mpr hx, by simp [GFact.map, List.map_ofFn]⟩

theorem multOf_map (e : A ≃[L q] B) {α : GFact A} {u : A} (h : MultOf q A α u) :
    MultOf q B (α.map e) (e u) := by
  obtain ⟨p, hp, x, hx, rfl⟩ := h
  refine ⟨p, hp, e ∘ x, ?_, by simp [GFact.map, List.map_ofFn]⟩
  rw [← Fin.comp_cons]
  exact (e.map_rel _ _).mpr hx

theorem multOf_map_iff (e : A ≃[L q] B) (α : GFact A) (u : A) :
    MultOf q A α u ↔ MultOf q B (α.map e) (e u) := by
  refine ⟨multOf_map e, fun h => ?_⟩
  have := multOf_map e.symm h
  rwa [GFact.map_map, show (e.symm : B → A) ∘ e = id from funext e.symm_apply_apply,
    GFact.map_id', e.symm_apply_apply] at this

theorem holds_of_equiv (e : A ≃[L q] B) (h : Holds q A) : Holds q B := by
  classical
  obtain ⟨x, hx, T, hroot, hT, hnr, hcount⟩ := h
  refine ⟨e ∘ x, (e.map_rel _ x).mpr hx, T.map e, ?_,
    hT.map e (fun α h => dbOf_map e h), hnr.map e.injective, fun β => ?_⟩
  · rw [GTree.label_map, hroot]; simp [GFact.map, List.map_ofFn]
  · have hβ : β = (β.map e.symm).map e := by
      rw [GFact.map_map, show (e : A → B) ∘ e.symm = id from funext e.apply_symm_apply,
        GFact.map_id']
    rw [GTree.leaves_map, hβ, List.count_map_of_injective _ _ (GFact.map_injective e.injective),
      hcount]
    exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun u => multOf_map_iff e _ u)

end Invariance

/-- `WhyMultiplicity_NR[q]` on finite structures of the vocabulary `L q`. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := Holds q A
  iso_invariant e := ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-! ## Well-formedness -/

/-- The well-formedness sentence: the relation `tuple` has exactly one tuple. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  Formula.iExsUnique (Fin (q.ar q.answer))
    ((tupleR q).formula fun j => Term.var (Sum.inr j))

/-- The well-formed structures: those satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence {q : Param} {A : Type} [(L q).Structure A] :
    A ⊨ wfSentence q ↔ ∃! x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x := by
  rw [Sentence.Realize, wfSentence, Formula.realize_iExsUnique]
  simp [Formula.realize_rel]

theorem wellFormed_iff {q : Param} {A : Type} [(L q).Structure A] :
    wellFormed q A ↔ ∃! x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x :=
  realize_wfSentence

/-! ## The encoding -/

/-- The input restrictions of `Problem.WellFormedInput`, in a decidable form. -/
def WFIb (q : Param) (i : Instance) : Prop :=
  (∀ f ∈ i.db, f.pred ∈ edbF q ∧ f.args.length = q.ar f.pred) ∧
  i.tuple.length = q.ar q.answer ∧ (∀ c ∈ i.tuple, c ∈ domF i.db) ∧
  (∀ p ∈ i.bag, p.1 ∈ i.db ∧ 1 ≤ p.2) ∧
  (∀ p ∈ i.bag, ∀ p' ∈ i.bag, p.1 = p'.1 → p.2 = p'.2)

instance (q : Param) : DecidablePred (WFIb q) := fun i => by
  unfold WFIb; infer_instance

theorem wfib_iff (q : Param) (i : Instance) : WFIb q i ↔ WellFormedInput q i := by
  unfold WFIb WellFormedInput
  simp only [mem_edbF, mem_domF]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor
  · intro h α k k' hk hk'; exact h _ hk _ hk' rfl
  · rintro h ⟨α, k⟩ hk ⟨α', k'⟩ hk' (rfl : α = α'); exact h α k k' hk hk'

/-- Whether the input satisfies the input restrictions. -/
def wfB (q : Param) (i : Instance) : Bool := decide (WFIb q i)

/-- The cap on multiplicities: one more than the maximal number of leaves of a
non-recursive proof tree w.r.t. `D`. -/
def capOf (q : Param) (i : Instance) (k : ℕ) : ℕ := min k (leafBound q i + 1)

/-- The capped multiplicity of a fact in the bag (`0` if it is not in the bag). -/
def capK (q : Param) (i : Instance) (α : Fact) : ℕ :=
  i.bag.sup fun e => if e.1 = α then capOf q i e.2 else 0

/-- The largest capped multiplicity of the bag. -/
def capMax (q : Param) (i : Instance) : ℕ := i.bag.sup fun e => capOf q i e.2

/-- The number of auxiliary elements: the declared size of the instance plus the largest
capped multiplicity. The counters of every fact are taken among them. -/
def poolSize (q : Param) (i : Instance) : ℕ := Problem.size i + capMax q i

/-- The universe of the encoding of an instance: the constants of `dom(D)`, and
`poolSize q i` auxiliary elements. -/
abbrev Univ (q : Param) (i : Instance) : Type := {c // c ∈ domF i.db} ⊕ Fin (poolSize q i)

/-- A number larger than every constant of `dom(D)`. -/
def bigM (i : Instance) : ℕ := (domF i.db).sup id + 1

/-- The names of the elements of the universe: a constant is named by itself, the `j`-th
auxiliary element by `bigM i + j`. -/
def name (q : Param) (i : Instance) : Univ q i → ℕ :=
  Sum.elim (fun c => c.1) (fun j => bigM i + j.1)

theorem name_injective (q : Param) (i : Instance) : Function.Injective (name q i) := by
  have hlt : ∀ c ∈ domF i.db, c < bigM i := fun c hc =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hc)
  rintro (⟨c, hc⟩ | j) (⟨c', hc'⟩ | j') h <;> simp only [name, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have := hlt c hc; omega
  · have := hlt c' hc'; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- `argsMatch l g`: the list of numbers `l` is the tuple `g`, i.e., it has length `n` and
its `j`-th entry is `g j` for every `j`. The entries are compared position by position,
along the list `l`. -/
def argsMatch {n : ℕ} (l : List ℕ) (g : Fin n → ℕ) : Bool :=
  l.length == n && (List.range l.length).all fun j =>
    if h : j < n then l[j]? == some (g ⟨j, h⟩) else false

theorem argsMatch_iff {n : ℕ} (l : List ℕ) (g : Fin n → ℕ) :
    argsMatch l g = true ↔ l = List.ofFn g := by
  unfold argsMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < l.length
    · have := h j hj
      rw [dite_eq_left_of_eq_true (eq_true (hl ▸ hj)), beq_iff_eq] at this
      rw [this, List.getElem?_ofFn]
      simp [show j < n from hl ▸ hj]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rintro rfl
    refine ⟨List.length_ofFn, fun j hj => ?_⟩
    rw [List.length_ofFn] at hj
    rw [dite_eq_left_of_eq_true (eq_true hj), beq_iff_eq, List.getElem?_ofFn]
    simp [hj]

/-- The facts of `D` with predicate `p` and tuple of constants `g`. -/
def factMatches (i : Instance) (p : ℕ) {n : ℕ} (g : Fin n → ℕ) : Finset Fact :=
  i.db.filter fun f => f.pred = p ∧ argsMatch f.args g = true

theorem factMatches_nonempty_iff (i : Instance) (p : ℕ) {n : ℕ} (g : Fin n → ℕ) :
    (factMatches i p g).Nonempty ↔ (⟨p, List.ofFn g⟩ : Fact) ∈ i.db := by
  unfold factMatches
  constructor
  · rintro ⟨f, hf⟩
    rw [Finset.mem_filter, argsMatch_iff] at hf
    obtain ⟨hf, h1, h2⟩ := hf
    have : f = ⟨p, List.ofFn g⟩ := by cases f; simp_all
    exact this ▸ hf
  · intro h
    exact ⟨_, Finset.mem_filter.mpr ⟨h, rfl, (argsMatch_iff _ _).mpr rfl⟩⟩

/-- The capped multiplicity of the fact with predicate `p` and tuple of constants `g`
(`capK` of that fact, computed by comparing tuples with `argsMatch`). -/
def capKx (q : Param) (i : Instance) (p : ℕ) {n : ℕ} (g : Fin n → ℕ) : ℕ :=
  i.bag.sup fun e => if e.1.pred = p ∧ argsMatch e.1.args g = true then capOf q i e.2 else 0

theorem capKx_eq (q : Param) (i : Instance) (p : ℕ) {n : ℕ} (g : Fin n → ℕ) :
    capKx q i p g = capK q i ⟨p, List.ofFn g⟩ := by
  unfold capKx capK
  congr 1
  funext e
  have : (e.1.pred = p ∧ argsMatch e.1.args g = true) ↔ e.1 = ⟨p, List.ofFn g⟩ := by
    rw [argsMatch_iff]
    obtain ⟨⟨a, b⟩, k⟩ := e
    simp
  simp only [this]

/-- The encoder: the relations of the encoded structure.
* `fact p (x̄)` iff `p(x̄)` is a fact of `D`;
* `mult p (u, x̄)` iff `u` is the `j`-th auxiliary element with `j` less than the capped
  multiplicity of `p(x̄)` in the bag;
* `tuple (x̄)` iff the input satisfies the input restrictions and `x̄` is `t̄`.
For `fact` and `mult`, a tuple `x̄` is compared with the facts of `D` and of the bag
through `argsMatch`. -/
def relBool (q : Param) (i : Instance) : ∀ {n}, Rel q n → (Fin n → Univ q i) → Bool
  | _, .fact p _, x => decide (factMatches i p fun j => name q i (x j)).Nonempty
  | _, .mult p _, x =>
    match x 0 with
    | .inl _ => false
    | .inr j => decide (j.1 < capKx q i p fun k => name q i (x k.succ))
  | _, .tuple, x => wfB q i && decide ((List.ofFn fun j => name q i (x j)) = i.tuple)

theorem one_le_size (i : Instance) : 1 ≤ Problem.size i := by
  unfold Problem.size; omega

theorem length_le_numSize_sum (l : List ℕ) : l.length ≤ (l.map numSize).sum := by
  have := List.length_le_sum_of_one_le (l.map numSize)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact le_max_left _ _)
  simpa using this

theorem card_domF_le (i : Instance) : (domF i.db).card ≤ Problem.size i := by
  have h1 : (domF i.db).card ≤ ∑ f ∈ i.db, factSize f :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f _ =>
      (List.toFinset_card_le _).trans ((length_le_numSize_sum _).trans
        (by unfold factSize; omega)))
  have h2 : ∑ f ∈ i.db, factSize f ≤ Problem.size i := by
    rw [Finset.sum_eq_multiset_sum]; unfold Problem.size; omega
  exact h1.trans h2

theorem capOf_le (q : Param) (i : Instance) (k : ℕ) : capOf q i k ≤ leafBound q i + 1 :=
  min_le_right _ _

theorem capMax_le (q : Param) (i : Instance) : capMax q i ≤ leafBound q i + 1 :=
  Finset.sup_le fun e _ => capOf_le q i e.2

theorem capK_le_capMax (q : Param) (i : Instance) (α : Fact) : capK q i α ≤ capMax q i :=
  Finset.sup_mono_fun fun e _ => by split_ifs <;> simp

theorem card_univ (q : Param) (i : Instance) :
    Nat.card (Univ q i) = (domF i.db).card + poolSize q i := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe]

/-- The encoding of instances as finite `L q`-structures. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => relBool q i R
  card_le := by
    refine ⟨maxBody q * (progPredsF q).card + 4, maxAr q + 1, fun i => ?_⟩
    rw [card_univ]
    have hd := card_domF_le i
    have hc := capMax_le q i
    unfold leafBound at hc
    unfold poolSize
    set s := Problem.size i
    set K := maxBody q * (progPredsF q).card
    have hX : s + 1 ≤ (s + 1) ^ (maxAr q + 1) := Nat.le_self_pow (by omega) _
    have hY : (s + 1) ^ maxAr q ≤ (s + 1) ^ (maxAr q + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hKY : maxBody q * ((progPredsF q).card * ((domF i.db).card + 1) ^ maxAr q) ≤
        K * (s + 1) ^ (maxAr q + 1) := by
      calc maxBody q * ((progPredsF q).card * ((domF i.db).card + 1) ^ maxAr q)
          ≤ maxBody q * ((progPredsF q).card * (s + 1) ^ maxAr q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = K * (s + 1) ^ maxAr q := by ring
        _ ≤ K * (s + 1) ^ (maxAr q + 1) := Nat.mul_le_mul_left _ hY
    generalize (s + 1) ^ (maxAr q + 1) = X at hX hKY ⊢
    rw [Nat.add_mul]
    generalize K * X = KX at hKY ⊢
    omega
  le_card := ⟨1, 1, fun i => by
    rw [card_univ]; unfold poolSize; simp only [one_mul, pow_one]; omega⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ## Transfer between structures and concrete instances -/

theorem label_toP (T : GTree ℕ) : (toP T).label = ofGF T.label := by
  cases T; rw [toP_node]; rfl

theorem leaves_toP (T : GTree ℕ) : (toP T).leaves = T.leaves.map ofGF := by
  have := leaves_ofP (toP T)
  rw [ofP_toP] at this
  rw [this, List.map_map]
  simp [Function.comp_def]

theorem multOf_iff_of_eq {q : Param} {A : Type} [(L q).Structure A] {p : ℕ} (hp : p ∈ edbF q)
    (x : Fin (q.ar p) → A) (u : A) :
    MultOf q A ⟨p, List.ofFn x⟩ u ↔ RelMap (multR q p hp) (Fin.cons u x) := by
  constructor
  · rintro ⟨p', hp', x', h, he⟩
    simp only [GFact.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rw [List.ofFn_inj] at he
    subst he; exact h
  · intro h; exact ⟨p, hp, x, h, rfl⟩

theorem dbOf_iff_of_eq {q : Param} {A : Type} [(L q).Structure A] {p : ℕ} (hp : p ∈ edbF q)
    (x : Fin (q.ar p) → A) :
    DBOf q A ⟨p, List.ofFn x⟩ ↔ RelMap (factR q p hp) x := by
  constructor
  · rintro ⟨p', hp', x', h, he⟩
    simp only [GFact.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rw [List.ofFn_inj] at he
    subst he; exact h
  · intro h; exact ⟨p, hp, x, h, rfl⟩

open Classical in
/-- The structure-level question at an answer tuple `x̄` agrees with the concrete question
on an instance whose database, tuple and bag are the renamings of those of the structure
along an injective naming `g` of the elements by numbers, the multiplicities of the
structure being those of the instance up to a cap `cap` that does not matter. -/
theorem transfer {q : Param} {A : Type} [Nonempty A] [(L q).Structure A] (g : A → ℕ)
    (hg : Function.Injective g) (i : Instance)
    (hdb : ∀ α : GFact ℕ, dbN i.db α ↔ ∃ α' : GFact A, DBOf q A α' ∧ α'.map g = α)
    (cap : ℕ → ℕ)
    (hcap : ∀ T : PTree, IsProofTree q i.db T → NonRecursive T →
      ∀ k α, cap k = T.leaves.count α ↔ k = T.leaves.count α)
    (hbag : ∀ (α' : GFact A) k, (ofGF (α'.map g), k) ∈ i.bag →
      Nat.card {u // MultOf q A α' u} = cap k)
    (hbag0 : ∀ α' : GFact A, (∀ k, (ofGF (α'.map g), k) ∉ i.bag) →
      Nat.card {u // MultOf q A α' u} = 0)
    (hbagdom : ∀ α k, (α, k) ∈ i.bag → ∃ α' : GFact A, ofGF (α'.map g) = α)
    (x : Fin (q.ar q.answer) → A) :
    (∃ T : GTree A, T.label = ⟨q.answer, List.ofFn x⟩ ∧ IsGPT q (DBOf q A) T ∧ GNonRec T ∧
      ∀ α : GFact A, T.leaves.count α = Nat.card {u : A // MultOf q A α u}) ↔
    (∃ T : PTree, T.label = ⟨q.answer, (List.ofFn x).map g⟩ ∧ IsProofTree q i.db T ∧
      NonRecursive T ∧ BagSupportEq T i.bag) := by
  let f : GFact A → Fact := fun α => ofGF (α.map g)
  have hf : Function.Injective f := ofGF_injective.comp (GFact.map_injective hg)
  have hleaves : ∀ T' : GTree A, (toP (T'.map g)).leaves = T'.leaves.map f := by
    intro T'; rw [leaves_toP, GTree.leaves_map, List.map_map]; rfl
  have hcount : ∀ (T' : GTree A) (α' : GFact A),
      (toP (T'.map g)).leaves.count (f α') = T'.leaves.count α' := by
    intro T' α'; rw [hleaves]; exact List.count_map_of_injective _ _ hf _
  constructor
  · rintro ⟨T', hroot, hT', hnr, hcnt⟩
    have hTc : IsProofTree q i.db (toP (T'.map g)) :=
      isProofTree_toP (hT'.map g fun α' h => (hdb _).mpr ⟨α', h, rfl⟩)
    have hnrc : NonRecursive (toP (T'.map g)) := nonRec_toP (hnr.map hg)
    refine ⟨toP (T'.map g), ?_, hTc, hnrc, ?_, ?_⟩
    · rw [label_toP, GTree.label_map, hroot]; rfl
    · intro α k hαk
      obtain ⟨α', rfl⟩ := hbagdom α k hαk
      have h1 := hcount T' α'
      rw [hcnt α', hbag α' k hαk] at h1
      exact ((hcap _ hTc hnrc k _).mp h1.symm).symm
    · intro α hα
      by_cases hr : ∃ α', f α' = α
      · obtain ⟨α', rfl⟩ := hr
        rw [hcount, hcnt, hbag0 α' hα]
      · rw [hleaves]
        exact List.count_eq_zero_of_not_mem fun hm => by
          obtain ⟨b, -, hb⟩ := List.mem_map.mp hm
          exact hr ⟨b, hb⟩
  · rintro ⟨T, hroot, hT, hnr, hbagT⟩
    obtain ⟨T', hT', hmap⟩ := (isProofTree_ofP hT).exists_preimage g hg
      (fun α hα => (hdb α).mp hα)
    have hTe : T = toP (T'.map g) := by rw [hmap, toP_ofP]
    refine ⟨T', ?_, hT', ?_, fun α' => ?_⟩
    · have h1 : T.label = ofGF (T'.label.map g) := by rw [hTe, label_toP, GTree.label_map]
      rw [hroot] at h1
      apply GFact.map_injective hg
      apply ofGF_injective
      rw [← h1]; rfl
    · exact GNonRec.of_map (φ := g) (by rw [hmap]; exact nonRec_ofP hnr)
    · have h1 := hcount T' α'
      rw [← hTe] at h1
      by_cases hk : ∃ k, (f α', k) ∈ i.bag
      · obtain ⟨k, hk⟩ := hk
        rw [← h1, hbagT.1 _ _ hk, hbag α' k hk]
        exact ((hcap T hT hnr k (f α')).mpr (hbagT.1 _ _ hk).symm).trans (hbagT.1 _ _ hk)
          |>.symm
      · push Not at hk
        rw [← h1, hbagT.2 _ hk, hbag0 α' hk]

/-! ## Faithfulness of the encoding -/

section Faithful

variable (q : Param) (i : Instance)

/-- The names of the elements of an encoded structure (`name`, on the universe of the
encoding). -/
def nameE : (encoding q).Univ i → ℕ := name q i

theorem nameE_injective : Function.Injective (nameE q i) := name_injective q i

theorem relMap_fact {p : ℕ} (hp : p ∈ edbF q) (x : Fin (q.ar p) → (encoding q).Univ i) :
    RelMap (factR q p hp) x ↔ (⟨p, List.ofFn fun j => nameE q i (x j)⟩ : Fact) ∈ i.db := by
  rw [Encoding.relMap_iff, ← factMatches_nonempty_iff]
  exact decide_eq_true_iff

theorem relBool_mult {p : ℕ} (hp : p ∈ edbF q) (u : Univ q i) (x : Fin (q.ar p) → Univ q i) :
    relBool q i (Rel.mult p hp) (Fin.cons u x) = true ↔
      ∃ j, u = Sum.inr j ∧ j.1 < capK q i ⟨p, List.ofFn fun k => name q i (x k)⟩ := by
  rcases u with c | j <;> simp [relBool, capKx_eq]

theorem relMap_mult {p : ℕ} (hp : p ∈ edbF q) (u : (encoding q).Univ i)
    (x : Fin (q.ar p) → (encoding q).Univ i) :
    RelMap (multR q p hp) (Fin.cons u x) ↔
      ∃ j, u = Sum.inr j ∧ j.1 < capK q i ⟨p, List.ofFn fun k => nameE q i (x k)⟩ := by
  rw [Encoding.relMap_iff]
  exact relBool_mult q i hp u x

theorem relBool_tuple (x : Fin (q.ar q.answer) → Univ q i) :
    relBool q i Rel.tuple x = true ↔ WFIb q i ∧ (List.ofFn fun j => name q i (x j)) = i.tuple := by
  simp [relBool, wfB]

theorem relMap_tuple (x : Fin (q.ar q.answer) → (encoding q).Univ i) :
    RelMap (tupleR q) x ↔ WFIb q i ∧ (List.ofFn fun j => nameE q i (x j)) = i.tuple := by
  rw [Encoding.relMap_iff]
  exact relBool_tuple q i x

theorem exists_ofFn_eq {A : Type} (g : A → ℕ) {n : ℕ} (l : List ℕ) (hl : l.length = n)
    (h : ∀ c ∈ l, ∃ a, g a = c) : ∃ y : Fin n → A, (List.ofFn fun j => g (y j)) = l := by
  subst hl
  refine ⟨fun j => Classical.choose (h (l.get j) (List.get_mem l j)), ?_⟩
  conv_rhs => rw [← List.ofFn_get l]
  congr 1; funext j
  exact Classical.choose_spec (h (l.get j) (List.get_mem l j))

theorem nameE_surj_domF {c : ℕ} (hc : c ∈ domF i.db) : ∃ a, nameE q i a = c :=
  ⟨(Sum.inl ⟨c, hc⟩ : Univ q i), rfl⟩

theorem capK_eq (hw : WFIb q i) {α : Fact} {k : ℕ} (h : (α, k) ∈ i.bag) :
    capK q i α = capOf q i k := by
  apply le_antisymm
  · refine Finset.sup_le fun e he => ?_
    split_ifs with he1
    · rw [hw.2.2.2.2 e he (α, k) h he1]
    · exact Nat.zero_le _
  · unfold capK
    convert Finset.le_sup (f := fun e : Fact × ℕ => if e.1 = α then capOf q i e.2 else 0) h
    simp

theorem capK_eq_zero {α : Fact} (h : ∀ k, (α, k) ∉ i.bag) : capK q i α = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
  split_ifs with he1
  · exact absurd (he1 ▸ he) (h e.2)
  · exact le_rfl

theorem card_inr_lt {X : Type} {n c : ℕ} (hc : c ≤ n) :
    Nat.card {u : X ⊕ Fin n // ∃ j, u = Sum.inr j ∧ j.1 < c} = c := by
  have e : {u : X ⊕ Fin n // ∃ j, u = Sum.inr j ∧ j.1 < c} ≃ {j : Fin n // j.1 < c} :=
    { toFun := fun u => match u with
        | ⟨.inl _, h⟩ => absurd h (by rintro ⟨j, hj, -⟩; cases hj)
        | ⟨.inr j, h⟩ => ⟨j, by obtain ⟨j', hj', hlt⟩ := h; cases hj'; exact hlt⟩
      invFun := fun j => ⟨.inr j.1, j.1, rfl, j.2⟩
      left_inv := by
        rintro ⟨u | u, h⟩
        · exfalso; obtain ⟨j, hj, -⟩ := h; cases hj
        · rfl
      right_inv := fun j => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Fin.card_filter_val_lt (n := n) (m := c)
  rw [this]; exact min_eq_right hc

theorem faithful_of_wf (hw : WellFormedInput q i) :
    IsYes q i ↔ (wellFormed q ⊓ problem q) ((encoding q).Univ i) := by
  have hw' := (wfib_iff q i).mpr hw
  rw [DecisionProblem.min_holds, wellFormed_iff]
  -- the answer tuple of the structure
  have htup : ∀ x : Fin (q.ar q.answer) → (encoding q).Univ i, RelMap (tupleR q) x ↔ (List.ofFn x).map (nameE q i) = i.tuple := by
    intro x; rw [relMap_tuple, List.map_ofFn]; exact and_iff_right hw'
  obtain ⟨x0, hx0⟩ := exists_ofFn_eq (A := (encoding q).Univ i) (nameE q i) i.tuple hw'.2.1
    fun c hc => nameE_surj_domF q i (hw'.2.2.1 c hc)
  have hx0' : RelMap (tupleR q) x0 := by rw [htup, List.map_ofFn]; exact hx0
  have huniq : ∀ y, RelMap (tupleR q) y → y = x0 := by
    intro y hy
    rw [htup, ← hx0, List.map_ofFn] at hy
    funext j
    exact nameE_injective q i (congrFun (List.ofFn_inj.mp hy) j)
  have : Nonempty ((encoding q).Univ i) := ⟨Sum.inr ⟨0, by
    have := one_le_size i; unfold poolSize; omega⟩⟩
  -- the database
  have hdb : ∀ α : GFact ℕ, dbN i.db α ↔
      ∃ α' : GFact ((encoding q).Univ i), DBOf q _ α' ∧ α'.map (nameE q i) = α := by
    intro α
    constructor
    · intro hα
      obtain ⟨hp, hlen⟩ := hw'.1 _ hα
      obtain ⟨y, hy⟩ := exists_ofFn_eq (A := (encoding q).Univ i) (nameE q i) α.args hlen
        fun c hc => nameE_surj_domF q i ((mem_domF _ c).mpr ⟨_, hα, hc⟩)
      refine ⟨⟨α.pred, List.ofFn y⟩, (dbOf_iff_of_eq hp y).mpr ?_, ?_⟩
      · rw [relMap_fact, hy]; exact hα
      · simp only [GFact.map, List.map_ofFn]
        rw [Function.comp_def, hy]
    · rintro ⟨α', ⟨p, hp, y, hy, rfl⟩, rfl⟩
      rw [relMap_fact] at hy
      simpa [dbN, ofGF, GFact.map, List.map_ofFn, Function.comp_def] using hy
  have hshape : ∀ (α' : GFact ((encoding q).Univ i)) (k : ℕ),
      (ofGF (α'.map (nameE q i)), k) ∈ i.bag →
      ∃ p, ∃ hp : p ∈ edbF q, ∃ y : Fin (q.ar p) → (encoding q).Univ i,
        α' = ⟨p, List.ofFn y⟩ := by
    intro α' k hk
    obtain ⟨α'', ⟨p, hp, y, -, rfl⟩, he⟩ := (hdb (α'.map (nameE q i))).mp (hw'.2.2.2.1 _ hk).1
    exact ⟨p, hp, y, (GFact.map_injective (nameE_injective q i) he).symm⟩
  have hcard : ∀ {p : ℕ} (hp : p ∈ edbF q) (y : Fin (q.ar p) → (encoding q).Univ i),
      Nat.card {u // MultOf q _ ⟨p, List.ofFn y⟩ u} =
        capK q i (ofGF ((⟨p, List.ofFn y⟩ : GFact _).map (nameE q i))) := by
    intro p hp y
    rw [← card_inr_lt (X := {c // c ∈ domF i.db}) ((capK_le_capMax q i _).trans
      (Nat.le_add_left _ _))]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
    rw [multOf_iff_of_eq hp, relMap_mult]
    simp only [GFact.map, ofGF, List.map_ofFn, Function.comp_def]
    exact Iff.rfl
  have key := transfer (nameE q i) (nameE_injective q i) i hdb (capOf q i)
    (fun T hT hnr k α => by
      have := count_le_leafBound hT hnr α
      unfold capOf; omega)
    (fun α' k hk => by
      obtain ⟨p, hp, y, rfl⟩ := hshape α' k hk
      rw [hcard hp, capK_eq q i hw' hk])
    (fun α' hk => by
      by_cases hs : ∃ p, ∃ hp : p ∈ edbF q, ∃ y : Fin (q.ar p) → (encoding q).Univ i,
          α' = ⟨p, List.ofFn y⟩
      · obtain ⟨p, hp, y, rfl⟩ := hs
        rw [hcard hp, capK_eq_zero q i hk]
      · rw [Nat.card_eq_zero]
        exact Or.inl ⟨fun ⟨_, p, hp, y, _, he⟩ => hs ⟨p, hp, y, he⟩⟩)
    (fun α k hk => by
      obtain ⟨α', -, he⟩ := (hdb (toGF α)).mp (hw'.2.2.2.1 _ hk).1
      exact ⟨α', by rw [he]; rfl⟩)
    x0
  rw [List.map_ofFn, Function.comp_def, hx0] at key
  unfold IsYes
  rw [and_iff_right hw, ← key]
  constructor
  · intro h; exact ⟨⟨x0, hx0', huniq⟩, x0, hx0', h⟩
  · rintro ⟨-, x, hx, h⟩
    rwa [huniq x hx] at h

/-- The encoding is faithful: an instance is a yes-instance iff its encoding is a
well-formed yes-instance of `problem q`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  by_cases hw : WellFormedInput q i
  · exact faithful_of_wf q i hw
  · refine ⟨fun h => absurd h.1 hw, fun h => ?_⟩
    rw [DecisionProblem.min_holds, wellFormed_iff] at h
    obtain ⟨⟨x, hx, -⟩, -⟩ := h
    rw [relMap_tuple, wfib_iff] at hx
    exact absurd hx.1 hw

end Faithful

/-! ## The decoding -/

theorem ptree_leaf_db {q : Param} {D : Finset Fact} {T : PTree} (hT : IsProofTree q D T)
    {α : Fact} (hα : α ∈ T.leaves) : α ∈ D :=
  (isProofTree_ofP hT).leaf_db (α := toGF α) (by rw [leaves_ofP]; exact List.mem_map_of_mem hα)

theorem labelOccurs_label (T : PTree) : LabelOccurs T.label T := by
  cases T; exact .root _

section Decoder

variable (q : Param) (S : FinPresentation (L q))

/-- The database of a presented structure: the facts `p(x̄)`, `x̄` read as numbers, for
`p ∈ edb(Σ)` and `fact p (x̄)`. -/
def decDB : Finset Fact :=
  (edbF q).attach.biUnion fun p =>
    (Finset.univ.filter fun x : Fin (q.ar p.1) → Fin S.card =>
      S.relBool (factR q p.1 p.2) x = true).image
        fun x => (⟨p.1, List.ofFn fun j => (x j).1⟩ : Fact)

/-- The number of counters of the fact `p(x̄)` of a presented structure. -/
def decCount (p : ℕ) (hp : p ∈ edbF q) (x : Fin (q.ar p) → Fin S.card) : ℕ :=
  (Finset.univ.filter fun u : Fin S.card => S.relBool (multR q p hp) (Fin.cons u x) = true).card

/-- The bag of a presented structure: the facts `p(x̄)` with at least one counter, with
their number of counters as multiplicity. -/
def decBag : Finset (Fact × ℕ) :=
  (edbF q).attach.biUnion fun p =>
    (Finset.univ.filter fun x : Fin (q.ar p.1) → Fin S.card => 0 < decCount q S p.1 p.2 x).image
      fun x => ((⟨p.1, List.ofFn fun j => (x j).1⟩ : Fact), decCount q S p.1 p.2 x)

/-- The instance read from a presented structure, with the answer tuple `x̄`. -/
def decInst (x : Fin (q.ar q.answer) → Fin S.card) : Instance :=
  ⟨decDB q S, List.ofFn fun j => (x j).1, decBag q S⟩

/-- The decoder: on a nonempty presented structure whose relation `tuple` has exactly one
tuple `x̄`, the instance read with the answer tuple `x̄`; `none` otherwise. -/
def decode : Option Instance :=
  if S.card = 0 then none
  else if h : ∃ x, S.relBool (tupleR q) x = true ∧
      ∀ y, S.relBool (tupleR q) y = true → y = x then
    some (decInst q S (Fintype.choose (fun x => S.relBool (tupleR q) x = true) h))
  else none

theorem mem_decDB (α : Fact) :
    α ∈ decDB q S ↔ ∃ p, ∃ hp : p ∈ edbF q, ∃ x : Fin (q.ar p) → Fin S.card,
      S.relBool (factR q p hp) x = true ∧ α = ⟨p, List.ofFn fun j => (x j).1⟩ := by
  simp only [decDB, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro ⟨p, hp, x, hx, rfl⟩; exact ⟨p, hp, x, hx, rfl⟩
  · rintro ⟨p, hp, x, hx, rfl⟩; exact ⟨p, hp, x, hx, rfl⟩

theorem mem_decBag (e : Fact × ℕ) :
    e ∈ decBag q S ↔ ∃ p, ∃ hp : p ∈ edbF q, ∃ x : Fin (q.ar p) → Fin S.card,
      0 < decCount q S p hp x ∧ e = (⟨p, List.ofFn fun j => (x j).1⟩, decCount q S p hp x) := by
  simp only [decBag, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro ⟨p, hp, x, hx, rfl⟩; exact ⟨p, hp, x, hx, rfl⟩
  · rintro ⟨p, hp, x, hx, rfl⟩; exact ⟨p, hp, x, hx, rfl⟩

theorem card_multOf_dec {p : ℕ} (hp : p ∈ edbF q) (x : Fin (q.ar p) → Fin S.card) :
    Nat.card {u // MultOf q (Fin S.card) ⟨p, List.ofFn x⟩ u} = decCount q S p hp x := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun u => multOf_iff_of_eq hp x u),
    Nat.card_eq_fintype_card, Fintype.card_subtype, decCount]
  congr 1
  ext u
  simp [FinPresentation.relMap_iff]

theorem decode_sound (i : Instance) (hi : i ∈ decode q S) :
    IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi with hc h
  · exact absurd hi (by simp)
  swap
  · exact absurd hi (by simp)
  obtain rfl := Option.some.inj hi
  set x0 := Fintype.choose (fun x => S.relBool (tupleR q) x = true) h
  have hx0 : S.relBool (tupleR q) x0 = true := Fintype.choose_spec _ h
  have huniq : ∀ y, S.relBool (tupleR q) y = true → y = x0 := fun y hy =>
    ExistsUnique.unique (p := fun x => S.relBool (tupleR q) x = true) h hy hx0
  have : Nonempty (Fin S.card) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
  have hdb : ∀ α : GFact ℕ, dbN (decInst q S x0).db α ↔
      ∃ α' : GFact (Fin S.card), DBOf q _ α' ∧ α'.map Fin.val = α := by
    intro α
    change ofGF α ∈ decDB q S ↔ _
    rw [mem_decDB]
    constructor
    · rintro ⟨p, hp, x, hx, he⟩
      refine ⟨⟨p, List.ofFn x⟩, (dbOf_iff_of_eq hp x).mpr hx, ?_⟩
      rw [← toGF_ofGF α, he]
      simp [GFact.map, toGF, List.map_ofFn, Function.comp_def]
    · rintro ⟨α', ⟨p, hp, x, hx, rfl⟩, rfl⟩
      exact ⟨p, hp, x, hx, by simp [GFact.map, ofGF, List.map_ofFn, Function.comp_def]⟩
  have key := transfer Fin.val Fin.val_injective (decInst q S x0) hdb id
    (fun _ _ _ _ _ => Iff.rfl)
    (fun α' k hk => by
      obtain ⟨p, hp, x, -, he⟩ := (mem_decBag q S _).mp hk
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have : α' = ⟨p, List.ofFn x⟩ := by
        apply GFact.map_injective Fin.val_injective
        apply ofGF_injective
        rw [he1]; simp [GFact.map, ofGF, List.map_ofFn, Function.comp_def]
      subst this
      exact card_multOf_dec q S hp x)
    (fun α' hk => by
      by_contra hne
      obtain ⟨⟨u, p, hp, x, -, rfl⟩⟩ := (Nat.card_ne_zero.mp hne).1
      rw [card_multOf_dec q S hp x] at hne
      refine hk (decCount q S p hp x) ((mem_decBag q S _).mpr
        ⟨p, hp, x, Nat.pos_of_ne_zero hne, ?_⟩)
      simp [GFact.map, ofGF, List.map_ofFn, Function.comp_def])
    (fun α k hk => by
      obtain ⟨p, hp, x, -, he⟩ := (mem_decBag q S _).mp hk
      simp only [Prod.mk.injEq] at he
      exact ⟨⟨p, List.ofFn x⟩, by
        rw [he.1]; simp [GFact.map, ofGF, List.map_ofFn, Function.comp_def]⟩)
    x0
  have htuple : (List.ofFn x0).map Fin.val = (decInst q S x0).tuple := by
    simp [decInst, List.map_ofFn, Function.comp_def]
  rw [htuple] at key
  change _ ↔ Holds q (Fin S.card)
  unfold IsYes Holds
  constructor
  · rintro ⟨-, hc'⟩
    exact ⟨x0, hx0, key.mpr hc'⟩
  · rintro ⟨x, hx, habs⟩
    have hx' : x = x0 := huniq x hx
    subst hx'
    obtain ⟨T, hroot, hT, hnr, hbagT⟩ := key.mp habs
    refine ⟨⟨fun f hf => ?_, by simp [decInst], fun c hc => ?_, fun e he => ?_,
      fun α k k' hk hk' => (hbagT.1 α k hk).symm.trans (hbagT.1 α k' hk')⟩,
      T, hroot, hT, hnr, hbagT⟩
    · obtain ⟨p, hp, y, -, rfl⟩ := (mem_decDB q S f).mp hf
      exact ⟨(mem_edbF q p).mp hp, by simp⟩
    · have hb := ptree_labelOccurs_inBase hT (labelOccurs_label T)
      rw [hroot] at hb
      exact hb.2.2 c hc
    · obtain ⟨p, hp, y, hpos, rfl⟩ := (mem_decBag q S e).mp he
      refine ⟨ptree_leaf_db hT (List.count_pos_iff.mp ?_), hpos⟩
      rw [hbagT.1 _ _ he]; exact hpos

theorem decode_total (hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode q S).isSome := by
  rw [wellFormed_iff] at hW
  unfold decode
  split_ifs with h1 h2
  · omega
  · rfl
  · exact absurd hW h2

end Decoder

/-- The computable decoding of well-formed structures into concrete instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := decode_total q

end Spec

open DescriptiveComplexity in
/-- Theorem 3.6, item 3: `WhyMultiplicity_NR[LDat]` is NP-complete in data complexity, i.e.,
it is in NP for every linear Datalog query, and NP-hard for some linear Datalog query (on
well-formed structures). -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NP) ∧
  (∃ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
