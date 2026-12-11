import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# `WhyMinimal_PT[Q]` on finite structures (Theorem 3.4, item 1)

For each value `q` of the fixed part (a class `PT` of proof trees and a Datalog query
`Q = (Σ, R)`), this file defines:

* `Spec.L q`: a relational vocabulary with, for each extensional predicate `P ∈ edb(Σ)` of
  arity `n`, two `n`-ary symbols (the `P`-facts of `D` and of `D'`), an `ar(R)`-ary symbol
  for the tuple `t̄`, and a nullary symbol flagging an input with a fact outside `edb(Σ)`;
* `Spec.problem q`: the decision problem on `L q`-structures: the instance read off the
  structure, its elements denoting pairwise distinct constants, is a yes-instance of
  `WhyMinimal_PT[Q]` (`Problem.IsYes`);
* `Spec.wfSentence q` / `Spec.wellFormed q`: the flag is off and exactly one tuple is marked
  as `t̄`;
* `Spec.encoding q`: the encoding of concrete instances, on a universe of exactly
  `Problem.size x` elements: the constants of `x` followed by padding elements;
* `Spec.faithful q` and `Spec.decoding q`;
* `MainStatement`: membership in PTIME for every value of the fixed part and, for each class
  `PT`, PTIME-hardness for some value, both for the problem restricted to well-formed
  structures.

See `Spec.NOTES.md` for the choices made.
-/

namespace Spec
open Problem

/-! ## Renaming constants

Constants are only compared for equality by `Problem.IsYes`. The definitions below rename the
constants of facts, trees and instances along a map `ℕ → ℕ`; `isYes_rename_iff` states that an
injective renaming does not change the answer. -/

/-- The fact `R(f(c₁), …, f(cₙ))` obtained from `R(c₁, …, cₙ)` by renaming constants along
`f`. -/
def renameFact (f : ℕ → ℕ) (a : Fact) : Fact := ⟨a.pred, a.args.map f⟩

/-- The tree obtained by renaming the constants of every label along `f`. -/
def renameTree (f : ℕ → ℕ) : PTree → PTree
  | .node l cs => .node (renameFact f l) (cs.map (renameTree f))

theorem renameTree_node (f : ℕ → ℕ) (l : Fact) (cs : List PTree) :
    renameTree f (.node l cs) = .node (renameFact f l) (cs.map (renameTree f)) := by
  rw [renameTree]

theorem label_renameTree (f : ℕ → ℕ) (T : PTree) :
    (renameTree f T).label = renameFact f T.label := by
  cases T; rw [renameTree_node]; rfl

theorem children_renameTree (f : ℕ → ℕ) (T : PTree) :
    (renameTree f T).children = T.children.map (renameTree f) := by
  cases T; rw [renameTree_node]; rfl

theorem isSubtree_rename {f : ℕ → ℕ} {s T : PTree} (h : IsSubtree s T) :
    IsSubtree (renameTree f s) (renameTree f T) := by
  induction h with
  | refl => exact .refl _
  | child hc _ ih => exact .child (by rw [children_renameTree]; exact List.mem_map_of_mem hc) ih

theorem isSubtree_rename_iff {f : ℕ → ℕ} {s T : PTree} :
    IsSubtree s (renameTree f T) ↔ ∃ s₀, IsSubtree s₀ T ∧ s = renameTree f s₀ := by
  constructor
  · intro h
    generalize hT : renameTree f T = T' at h
    induction h generalizing T with
    | refl => exact ⟨T, .refl _, hT.symm⟩
    | child hc _ ih =>
      subst hT
      rw [children_renameTree] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨s₀, hs₀, rfl⟩ := ih rfl
      exact ⟨s₀, .child hc₀ hs₀, rfl⟩
  · rintro ⟨s₀, hs₀, rfl⟩; exact isSubtree_rename hs₀

theorem iso_rename {f : ℕ → ℕ} {T T' : PTree} (h : Iso T T') :
    Iso (renameTree f T) (renameTree f T') := by
  induction h with
  | mk a cs ds σ h ih =>
    rw [renameTree_node, renameTree_node]
    refine Iso.mk _ _ _ ((finCongr (List.length_map _)).trans (σ.trans (finCongr (List.length_map _).symm))) ?_
    intro i
    simpa using ih (Fin.cast (List.length_map _) i)


theorem isSubtree_trans {a b c : PTree} (h₁ : IsSubtree a b) (h₂ : IsSubtree b c) :
    IsSubtree a c := by
  induction h₂ with
  | refl => exact h₁
  | child hc _ ih => exact .child hc ih

theorem isSubtree_of_proper {a b : PTree} (h : IsProperSubtree a b) : IsSubtree a b := by
  obtain ⟨c, hc, hs⟩ := h
  exact .child hc hs

theorem isProperSubtree_rename_iff {f : ℕ → ℕ} {s T : PTree} :
    IsProperSubtree s (renameTree f T) ↔ ∃ s₀, IsProperSubtree s₀ T ∧ s = renameTree f s₀ := by
  constructor
  · rintro ⟨c, hc, hs⟩
    rw [children_renameTree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨s₀, hs₀, rfl⟩ := isSubtree_rename_iff.mp hs
    exact ⟨s₀, ⟨c₀, hc₀, hs₀⟩, rfl⟩
  · rintro ⟨s₀, ⟨c₀, hc₀, hs₀⟩, rfl⟩
    exact ⟨renameTree f c₀, by rw [children_renameTree]; exact List.mem_map_of_mem hc₀,
      isSubtree_rename hs₀⟩

/-- Facts whose constants all lie in `K`. -/
def FactsOver (K : Set ℕ) : Set Fact := {a | ∀ c ∈ a.args, c ∈ K}

theorem list_map_injOn {f : ℕ → ℕ} {K : Set ℕ} (hf : Set.InjOn f K) :
    ∀ {l₁ l₂ : List ℕ}, (∀ c ∈ l₁, c ∈ K) → (∀ c ∈ l₂, c ∈ K) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf (h₁ a (by simp)) (h₂ b (by simp)) h.1,
      list_map_injOn hf (fun c hc => h₁ c (by simp [hc])) (fun c hc => h₂ c (by simp [hc])) h.2]

theorem renameFact_injOn {f : ℕ → ℕ} {K : Set ℕ} (hf : Set.InjOn f K) :
    Set.InjOn (renameFact f) (FactsOver K) := by
  rintro ⟨p, l₁⟩ h₁ ⟨p', l₂⟩ h₂ h
  simp only [renameFact, Fact.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have := list_map_injOn hf (l₁ := l₁) (l₂ := l₂) h₁ h₂ h2
  rw [this]

theorem renameFact_mem_factsOver {f : ℕ → ℕ} {K : Set ℕ} {a : Fact} (h : a ∈ FactsOver K) :
    renameFact f a ∈ FactsOver (f '' K) := by
  intro c hc
  simp only [renameFact, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨c₀, h c₀ hc₀, rfl⟩

theorem renameFact_comp (f g : ℕ → ℕ) (a : Fact) :
    renameFact g (renameFact f a) = renameFact (g ∘ f) a := by
  simp [renameFact, List.map_map]

theorem renameFact_eq_self {f : ℕ → ℕ} {K : Set ℕ} (hf : ∀ c ∈ K, f c = c) {a : Fact}
    (ha : a ∈ FactsOver K) : renameFact f a = a := by
  obtain ⟨p, l⟩ := a
  simp only [renameFact, Fact.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun c hc => hf c (ha c hc)

theorem mem_dom_image {f : ℕ → ℕ} {D : Finset Fact} {c : ℕ} :
    c ∈ dom (D.image (renameFact f)) ↔ c ∈ f '' dom D := by
  simp only [dom, Set.mem_ofPred_eq, Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hc⟩
    simp only [renameFact, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨c₀, ⟨a, ha, hc₀⟩, rfl⟩
  · rintro ⟨c₀, ⟨a, ha, hc₀⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, List.mem_map_of_mem hc₀⟩

theorem dom_image (f : ℕ → ℕ) (D : Finset Fact) : dom (D.image (renameFact f)) = f '' dom D :=
  Set.ext fun _ => mem_dom_image

theorem mem_factsOver_dom {D : Finset Fact} {a : Fact} (ha : a ∈ D) : a ∈ FactsOver (dom D) :=
  fun _ hc => ⟨a, ha, hc⟩

theorem atom_inst_rename (f h : ℕ → ℕ) (a : Atom) :
    renameFact f (a.inst h) = a.inst (f ∘ h) := by
  simp [renameFact, Atom.inst, List.map_map]

theorem isProofTree_rename {Sig : Program} {D : Finset Fact} {α : Fact} {T : PTree}
    (f : ℕ → ℕ) (h : IsProofTree Sig D α T) :
    IsProofTree Sig (D.image (renameFact f)) (renameFact f α) (renameTree f T) := by
  obtain ⟨hroot, hall⟩ := h
  refine ⟨by rw [label_renameTree, hroot], ?_⟩
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := isSubtree_rename_iff.mp hs
  obtain ⟨hbase, hleaf, hrule⟩ := hall s₀ hs₀
  rw [label_renameTree, children_renameTree]
  refine ⟨⟨hbase.1, ?_, ?_⟩, ?_, ?_⟩
  · simpa [Fact.WellFormed, renameFact] using hbase.2.1
  · intro c hc
    rw [mem_dom_image]
    simp only [renameFact, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨c₀, hbase.2.2 c₀ hc₀, rfl⟩
  · intro hnil
    rw [List.map_eq_nil_iff] at hnil
    exact Finset.mem_image_of_mem _ (hleaf hnil)
  · intro hne
    have hne' : s₀.children ≠ [] := fun h0 => hne (by rw [h0, List.map_nil])
    obtain ⟨r, hr, g, hl, hp⟩ := hrule hne'
    refine ⟨r, hr, f ∘ g, ?_, ?_⟩
    · rw [hl, atom_inst_rename]
    · have e1 : (s₀.children.map (renameTree f)).map PTree.label =
          (s₀.children.map PTree.label).map (renameFact f) := by
        simp [List.map_map, Function.comp_def, label_renameTree]
      have e2 : r.body.map (Atom.inst (f ∘ g)) = (r.body.map (Atom.inst g)).map (renameFact f) := by
        simp [List.map_map, Function.comp_def, atom_inst_rename]
      rw [e1, e2]
      exact hp.map _

theorem label_mem_factsOver {Sig : Program} {D : Finset Fact} {α : Fact} {T : PTree}
    (h : IsProofTree Sig D α T) {s : PTree} (hs : IsSubtree s T) : s.label ∈ FactsOver (dom D) :=
  (h.2 s hs).1.2.2

theorem support_subset {Sig : Program} {D : Finset Fact} {α : Fact} {T : PTree}
    (h : IsProofTree Sig D α T) : support T ⊆ ↑D := by
  rintro a ⟨s, hs, hnil, rfl⟩
  exact (h.2 s hs).2.1 hnil

theorem support_rename (f : ℕ → ℕ) (T : PTree) :
    support (renameTree f T) = renameFact f '' support T := by
  ext a
  simp only [support, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hnil, rfl⟩
    obtain ⟨s₀, hs₀, rfl⟩ := isSubtree_rename_iff.mp hs
    rw [children_renameTree, List.map_eq_nil_iff] at hnil
    exact ⟨s₀.label, ⟨s₀, hs₀, hnil, rfl⟩, (label_renameTree f s₀).symm⟩
  · rintro ⟨_, ⟨s₀, hs₀, hnil, rfl⟩, rfl⟩
    exact ⟨renameTree f s₀, isSubtree_rename hs₀, by rw [children_renameTree, hnil, List.map_nil],
      label_renameTree f s₀⟩

/-- Renaming preserves membership in a class of trees, when it is injective on the constants
of the labels. -/
theorem inClass_rename {pt : Case} {T : PTree} {f : ℕ → ℕ} {K : Set ℕ} (hf : Set.InjOn f K)
    (hK : ∀ s, IsSubtree s T → s.label ∈ FactsOver K) (h : InClass pt T) :
    InClass pt (renameTree f T) := by
  cases pt with
  | ALL => trivial
  | NR =>
    intro s hs s' hs'
    obtain ⟨s₀, hs₀, rfl⟩ := isSubtree_rename_iff.mp hs
    obtain ⟨s₀', hs₀', rfl⟩ := isProperSubtree_rename_iff.mp hs'
    rw [label_renameTree, label_renameTree]
    intro heq
    exact h s₀ hs₀ s₀' hs₀' (renameFact_injOn hf (hK _ hs₀)
      (hK _ (isSubtree_trans (isSubtree_of_proper hs₀') hs₀)) heq)
  | UN =>
    intro s hs s' hs' heq
    obtain ⟨s₀, hs₀, rfl⟩ := isSubtree_rename_iff.mp hs
    obtain ⟨s₀', hs₀', rfl⟩ := isSubtree_rename_iff.mp hs'
    rw [label_renameTree, label_renameTree] at heq
    exact iso_rename (h s₀ hs₀ s₀' hs₀' (renameFact_injOn hf (hK _ hs₀) (hK _ hs₀') heq))


/-- The instance obtained by renaming the constants of `D`, `t̄` and `D'` along `f`. -/
def renameInst (f : ℕ → ℕ) (x : Instance) : Instance :=
  ⟨x.db.image (renameFact f), x.tuple.map f, x.sub.image (renameFact f)⟩

/-- The set of all constants occurring in `D`, `t̄` or `D'`. -/
def constSet (x : Instance) : Set ℕ := dom x.db ∪ {c | c ∈ x.tuple} ∪ dom x.sub

theorem image_image_eq {D : Finset Fact} {f g : ℕ → ℕ} {K : Set ℕ} (hK : dom D ⊆ K)
    (hgf : ∀ c ∈ K, g (f c) = c) : (D.image (renameFact f)).image (renameFact g) = D := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := D)]
  refine Finset.image_congr fun a ha => ?_
  simp only [Function.comp_apply, renameFact_comp, id]
  exact renameFact_eq_self (K := K) hgf (fun c hc => hK ⟨a, ha, hc⟩)

theorem isYes_rename {q : Param} {x : Instance} {f : ℕ → ℕ} (hx : IsYes q x)
    (hf : Set.InjOn f (dom x.db)) : IsYes q (renameInst f x) := by
  obtain ⟨hdb, hlen, htup, hsub, T, hcl, ⟨hT, hmin⟩, hsupp⟩ := hx
  have hT' := isProofTree_rename f hT
  refine ⟨?_, ?_, ?_, ?_, renameTree f T, ?_, ⟨hT', ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(hdb a₀ ha₀).1, by simpa [Fact.WellFormed, renameFact] using (hdb a₀ ha₀).2⟩
  · simpa [renameInst] using hlen
  · intro c hc
    simp only [renameInst, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact mem_dom_image.mpr ⟨c₀, htup c₀ hc₀, rfl⟩
  · exact Finset.image_subset_image hsub
  · exact inClass_rename hf (fun s hs => label_mem_factsOver hT hs) hcl
  · rintro ⟨T', hcl', hT'', hss⟩
    have : Nonempty ℕ := ⟨0⟩
    set g := Function.invFunOn f (dom x.db) with hg
    have hgf : ∀ c ∈ dom x.db, g (f c) = c := fun c hc => hf.leftInvOn_invFunOn hc
    have hginj : Set.InjOn g (f '' dom x.db) := Function.invFunOn_injOn_image f _
    have hT''' := isProofTree_rename g hT''
    change IsProofTree _ ((x.db.image (renameFact f)).image (renameFact g))
      (renameFact g (renameFact f ⟨q.answer, x.tuple⟩)) _ at hT'''
    rw [image_image_eq (le_refl _) hgf] at hT'''
    have hα : renameFact g (renameFact f ⟨q.answer, x.tuple⟩) = ⟨q.answer, x.tuple⟩ :=
      by rw [renameFact_comp]; exact renameFact_eq_self (fun c hc => hgf c hc) htup
    rw [hα] at hT'''
    refine hmin ⟨renameTree g T', ?_, hT''', ?_⟩
    · refine inClass_rename hginj (fun s hs => ?_) hcl'
      have := label_mem_factsOver hT'' hs
      rwa [renameInst, dom_image] at this
    · have hsT : support T ⊆ FactsOver (dom x.db) := fun a ha =>
        mem_factsOver_dom (support_subset hT ha)
      have hsT' : support T' ⊆ FactsOver (f '' dom x.db) := fun a ha => by
        have := mem_factsOver_dom (support_subset hT'' ha)
        rwa [renameInst, dom_image] at this
      have hFT : renameFact f '' support T ⊆ FactsOver (f '' dom x.db) := by
        rintro _ ⟨a, ha, rfl⟩
        exact renameFact_mem_factsOver (hsT ha)
      rw [support_rename] at hss ⊢
      have hback : renameFact g '' (renameFact f '' support T) = support T := by
        rw [Set.image_image]
        conv_rhs => rw [← Set.image_id (support T)]
        refine Set.image_congr fun a ha => ?_
        rw [renameFact_comp]
        exact renameFact_eq_self (fun c hc => hgf c hc) (hsT ha)
      rw [← hback]
      exact ((renameFact_injOn hginj).image_ssubset_image_iff hsT' hFT).mpr hss
  · rw [support_rename, hsupp]
    simp [renameInst]

theorem constSet_rename (f : ℕ → ℕ) (x : Instance) :
    constSet (renameInst f x) = f '' constSet x := by
  simp only [constSet, renameInst, dom_image, Set.image_union]
  congr 2
  ext c
  simp

theorem renameInst_comp (f g : ℕ → ℕ) (x : Instance) :
    renameInst g (renameInst f x) = renameInst (g ∘ f) x := by
  simp only [renameInst, Finset.image_image, List.map_map, Instance.mk.injEq]
  refine ⟨?_, trivial, ?_⟩ <;> · congr 1; funext a; exact renameFact_comp f g a

theorem renameInst_eq_self {f : ℕ → ℕ} {x : Instance} (hf : ∀ c ∈ constSet x, f c = c) :
    renameInst f x = x := by
  obtain ⟨D, t, S⟩ := x
  simp only [renameInst, Instance.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [← Finset.image_id (s := D)]
    exact Finset.image_congr fun a ha =>
      renameFact_eq_self (K := constSet ⟨D, t, S⟩) hf (fun c hc => Or.inl (Or.inl ⟨a, ha, hc⟩))
  · conv_rhs => rw [← List.map_id t]
    exact List.map_congr_left fun c hc => hf c (Or.inl (Or.inr hc))
  · conv_rhs => rw [← Finset.image_id (s := S)]
    exact Finset.image_congr fun a ha =>
      renameFact_eq_self (K := constSet ⟨D, t, S⟩) hf (fun c hc => Or.inr ⟨a, ha, hc⟩)

/-- Renaming the constants of an instance injectively does not change its answer. -/
theorem isYes_rename_iff {q : Param} {x : Instance} {f : ℕ → ℕ}
    (hf : Set.InjOn f (constSet x)) : IsYes q (renameInst f x) ↔ IsYes q x := by
  constructor
  · intro h
    have : Nonempty ℕ := ⟨0⟩
    set g := Function.invFunOn f (constSet x)
    have hgf : ∀ c ∈ constSet x, g (f c) = c := fun c hc => hf.leftInvOn_invFunOn hc
    have hginj : Set.InjOn g (f '' constSet x) := Function.invFunOn_injOn_image f _
    have := isYes_rename (f := g) h (hginj.mono (by
      rw [renameInst, dom_image]
      exact Set.image_mono (fun c hc => Or.inl (Or.inl hc))))
    rwa [renameInst_comp, renameInst_eq_self (f := g ∘ f) (fun c hc => hgf c hc)] at this
  · intro h
    exact isYes_rename h (hf.mono fun c hc => Or.inl (Or.inl hc))


/-! ## Vocabulary -/

/-- The extensional predicates `edb(Σ)` of a program, as a computable finite set. -/
def edbF (Sig : Program) : Finset Pred :=
  (Sig.biUnion fun r => insert r.head.pred (r.body.map Atom.pred).toFinset).filter
    fun p => p ∉ Sig.image fun r => r.head.pred

theorem mem_edbF {Sig : Program} {p : Pred} : p ∈ edbF Sig ↔ p ∈ edb Sig := by
  simp only [edbF, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert, List.mem_toFinset,
    List.mem_map, Finset.mem_image, edb, preds, idb, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨r, hr, h⟩, hn⟩
    refine ⟨⟨r, hr, ?_⟩, hn⟩
    rcases h with h | ⟨a, ha, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨a, ha, h⟩
  · rintro ⟨⟨r, hr, h⟩, hn⟩
    refine ⟨⟨r, hr, ?_⟩, hn⟩
    rcases h with h | ⟨a, ha, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨a, ha, h⟩

/-- The two databases of an instance: the database `D` and the candidate subset `D'`. -/
inductive Part where
  | db
  | sub
  deriving DecidableEq

/-- The database `D` or `D'` of an instance. -/
def partOf (x : Instance) : Part → Finset Fact
  | .db => x.db
  | .sub => x.sub

/-- The relation symbols of `L q`. -/
inductive Rel (q : Param) : ℕ → Type where
  /-- `fact .db P` (resp. `fact .sub P`), of arity `ar(P)`, for `P ∈ edb(Σ)`: the tuples `c̄`
  such that `P(c̄)` is a fact of `D` (resp. of `D'`). -/
  | fact (k : Part) (p : Pred) (hp : p ∈ edbF q.program) : Rel q p.arity
  /-- `tup`, of arity `ar(R)`: the tuple `t̄`. -/
  | tup : Rel q q.answer.arity
  /-- `bad`, nullary: some fact of `D` or `D'` is not over `edb(Σ)` (its predicate is not
  extensional, or its tuple does not have the arity of its predicate). -/
  | bad : Rel q 0

/-- The relational vocabulary of instances of `WhyMinimal_PT[Q]` for the fixed part `q`:
no function symbols, and the relation symbols `Rel q`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol for the `P`-facts of `D` (`k = .db`) or of `D'` (`k = .sub`). -/
def factRel (q : Param) (k : Part) (p : Pred) (hp : p ∈ edbF q.program) :
    (L q).Relations p.arity := Rel.fact k p hp

/-- The symbol for the tuple `t̄`. -/
def tupRel (q : Param) : (L q).Relations q.answer.arity := Rel.tup

/-- The flag for a fact not over `edb(Σ)`. -/
def badRel (q : Param) : (L q).Relations 0 := Rel.bad

open FirstOrder Language Structure

section Reading

variable (q : Param) {A : Type} [(L q).Structure A]

/-- The facts of `D` (`k = .db`) or of `D'` (`k = .sub`) read off a structure, each element
`a` denoting the constant `ι a`: all `P(ι(a₁), …, ι(aₙ))` with `P ∈ edb(Σ)` and `(a₁, …, aₙ)`
in the relation `fact k P`. -/
def factsOf (k : Part) (ι : A → ℕ) : Set Fact :=
  {a | ∃ p hp, ∃ args : Fin p.arity → A, RelMap (factRel q k p hp) args ∧
    a = ⟨p, List.ofFn (ι ∘ args)⟩}

/-- `x` is an instance read off the structure through `ι`: its `D` and `D'` are the facts read
off the structure, and its `t̄` is `ι` applied to a tuple of the relation `tup`. -/
def Reads (ι : A → ℕ) (x : Instance) : Prop :=
  (∀ k, (↑(partOf x k) : Set Fact) = factsOf q k ι) ∧
    ∃ t : Fin q.answer.arity → A, RelMap (tupRel q) t ∧ x.tuple = List.ofFn (ι ∘ t)

end Reading

theorem reads_equiv {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) {ι : A → ℕ} {x : Instance} (h : Reads q ι x) : Reads q (ι ∘ e.symm) x := by
  obtain ⟨hf, t, ht, htup⟩ := h
  refine ⟨fun k => ?_, e ∘ t, (StrongHomClass.map_rel e _ t).mpr ht, ?_⟩
  · rw [hf k]
    ext a
    constructor
    · rintro ⟨p, hp, args, hr, rfl⟩
      refine ⟨p, hp, e ∘ args, (StrongHomClass.map_rel e _ args).mpr hr, ?_⟩
      congr 2; funext j; simp
    · rintro ⟨p, hp, args, hr, rfl⟩
      refine ⟨p, hp, e.symm ∘ args, ?_, rfl⟩
      rw [← StrongHomClass.map_rel e]
      convert hr
      funext j; simp
  · rw [htup]; congr 1; funext j; simp

/-- `WhyMinimal_PT[Q]` on `L q`-structures: for some injective assignment `ι` of constants to
the elements, some instance read off the structure through `ι` is a yes-instance of
`Problem.IsYes q`. -/
def problem (q : Param) : DescriptiveComplexity.DecisionProblem (L q) where
  Holds A _ := ∃ ι : A → ℕ, Function.Injective ι ∧ ∃ x, Reads q ι x ∧ IsYes q x
  iso_invariant := fun {A B} _ _ e => by
    constructor
    · rintro ⟨ι, hι, x, hx, hy⟩
      exact ⟨ι ∘ e.symm, hι.comp e.symm.injective, x, reads_equiv e hx, hy⟩
    · rintro ⟨ι, hι, x, hx, hy⟩
      exact ⟨ι ∘ e.symm.symm, hι.comp e.symm.symm.injective, x, reads_equiv e.symm hx, hy⟩


theorem constSet_subset_range {q : Param} {A : Type} [(L q).Structure A] {ι : A → ℕ}
    {x : Instance} (h : Reads q ι x) : constSet x ⊆ Set.range ι := by
  obtain ⟨hf, t, _, htup⟩ := h
  have hpart : ∀ k, ∀ a ∈ partOf x k, ∀ c ∈ a.args, c ∈ Set.range ι := by
    intro k a ha c hc
    have : a ∈ factsOf q k ι := by rw [← hf k]; exact ha
    obtain ⟨p, hp, args, _, rfl⟩ := this
    simp only [List.mem_ofFn, Function.comp_apply] at hc
    obtain ⟨j, rfl⟩ := hc
    exact ⟨_, rfl⟩
  rintro c ((⟨a, ha, hc⟩ | hc) | ⟨a, ha, hc⟩)
  · exact hpart .db a ha c hc
  · rw [Set.mem_ofPred_eq, htup] at hc
    simp only [List.mem_ofFn, Function.comp_apply] at hc
    obtain ⟨j, rfl⟩ := hc
    exact ⟨_, rfl⟩
  · exact hpart .sub a ha c hc

theorem factsOf_comp {q : Param} {A : Type} [(L q).Structure A] {ι ι' : A → ℕ} {f : ℕ → ℕ}
    (hf : ∀ a, f (ι a) = ι' a) (k : Part) :
    factsOf q k ι' = renameFact f '' factsOf q k ι := by
  ext a
  constructor
  · rintro ⟨p, hp, args, hr, rfl⟩
    refine ⟨⟨p, List.ofFn (ι ∘ args)⟩, ⟨p, hp, args, hr, rfl⟩, ?_⟩
    simp only [renameFact, List.map_ofFn, Fact.mk.injEq, true_and]
    congr 1; funext j; exact hf _
  · rintro ⟨_, ⟨p, hp, args, hr, rfl⟩, rfl⟩
    refine ⟨p, hp, args, hr, ?_⟩
    simp only [renameFact, List.map_ofFn, Fact.mk.injEq, true_and]
    congr 1; funext j; exact hf _

/-- On a structure whose relation `tup` has at most one tuple, the problem holds exactly when
the instance read off the structure through any injective `ι` is a yes-instance. -/
theorem problem_iff_of_reads {q : Param} {A : Type} [(L q).Structure A] {ι : A → ℕ}
    (hι : Function.Injective ι) {x : Instance} (hx : Reads q ι x)
    (huniq : ∀ t t' : Fin q.answer.arity → A, RelMap (tupRel q) t → RelMap (tupRel q) t' → t = t') :
    problem q A ↔ IsYes q x := by
  constructor
  · rintro ⟨ι', hι', x', hx', hy⟩
    classical
    let f : ℕ → ℕ := fun c => if h : ∃ a, ι a = c then ι' h.choose else c
    have hf : ∀ a, f (ι a) = ι' a := by
      intro a
      have h : ∃ a', ι a' = ι a := ⟨a, rfl⟩
      simp only [f, dite_eq_left h]
      rw [hι h.choose_spec]
    have hpart : ∀ k, partOf x' k = (partOf x k).image (renameFact f) := by
      intro k
      apply Finset.coe_injective
      rw [Finset.coe_image, hx'.1 k, hx.1 k, factsOf_comp hf k]
    have heq : x' = renameInst f x := by
      obtain ⟨t', ht', htup'⟩ := hx'.2
      obtain ⟨t, ht, htup⟩ := hx.2
      obtain rfl := huniq t t' ht ht'
      obtain ⟨D', u', S'⟩ := x'
      simp only [renameInst, Instance.mk.injEq]
      refine ⟨hpart .db, ?_, hpart .sub⟩
      rw [show u' = _ from htup', htup, List.map_ofFn]
      congr 1; funext j; exact (hf _).symm
    have hinj : Set.InjOn f (constSet x) := by
      intro c₁ h₁ c₂ h₂ he
      obtain ⟨a₁, rfl⟩ := constSet_subset_range hx h₁
      obtain ⟨a₂, rfl⟩ := constSet_subset_range hx h₂
      rw [hf, hf] at he
      rw [hι' he]
    rwa [heq, isYes_rename_iff hinj] at hy
  · intro h
    exact ⟨ι, hι, x, hx, h⟩

/-! ## Well-formedness -/

/-- Well-formedness: the flag `bad` is off, and the relation `tup` holds of exactly one
tuple. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  ∼((badRel q).formula ![]) ⊓
    Formula.iExsUnique (Fin q.answer.arity) ((tupRel q).formula fun j => Term.var (Sum.inr j))

/-- The structures satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Param) : DescriptiveComplexity.DecisionProblem (L q) :=
  DescriptiveComplexity.DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence {q : Param} {A : Type} [(L q).Structure A] :
    A ⊨ wfSentence q ↔ ¬RelMap (badRel q) (![] : Fin 0 → A) ∧ ∃! t : Fin q.answer.arity → A, RelMap (tupRel q) t := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel, Formula.realize_iExsUnique, Term.realize_var, Sum.elim_inr]
  have : (fun i : Fin 0 => (![] : Fin 0 → (L q).Term Empty) i |>.realize (default : Empty → A)) =
      ![] := Subsingleton.elim _ _
  rw [this]

theorem wellFormed_iff {q : Param} {A : Type} [(L q).Structure A] :
    wellFormed q A ↔ ¬RelMap (badRel q) (![] : Fin 0 → A) ∧ ∃! t : Fin q.answer.arity → A, RelMap (tupRel q) t :=
  realize_wfSentence


/-! ## Encoding -/

/-- The constants occurring in `D`, `D'` or `t̄`, as a computable finite set. -/
def consts (x : Instance) : Finset ℕ :=
  (x.db.biUnion fun a => a.args.toFinset) ∪ (x.sub.biUnion fun a => a.args.toFinset) ∪
    x.tuple.toFinset

/-- The universe of the encoding of `x`: one element per constant of `x`, followed by
`size x - #consts x` padding elements, so `size x` elements in all. -/
abbrev EncUniv (x : Instance) : Type := {c // c ∈ consts x} ⊕ Fin (size x - (consts x).card)

/-- The constant denoted by an element of the encoding: a constant element denotes itself;
the `j`-th padding element denotes `max(consts x) + 1 + j`, which occurs nowhere in `x`. -/
def denote (x : Instance) : EncUniv x → ℕ
  | .inl c => c.val
  | .inr j => (consts x).sup id + 1 + j.val

/-- A fact over `edb(Σ)`: its predicate is extensional and its tuple has the arity of its
predicate. -/
def Valid (q : Param) (a : Fact) : Prop :=
  a.pred ∈ edbF q.program ∧ a.args.length = a.pred.arity

instance (q : Param) : DecidablePred (Valid q) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The encoder. `fact k P` holds of `(a₁, …, aₙ)` iff `P(c₁, …, cₙ)` is a fact of `D`
(`k = .db`) or of `D'` (`k = .sub`), `cᵢ` the constant denoted by `aᵢ`: some fact of that
database has predicate `P`, a tuple of length `ar(P)`, and at each position `i` of its tuple
the constant `cᵢ` (the positions are those of the stored tuple); `tup` holds of
`(a₁, …, aₙ)` iff `(c₁, …, cₙ) = t̄`; `bad` holds iff some fact of `D` or `D'` is not over
`edb(Σ)`. Padding elements occur in no relation. -/
def encRel (q : Param) (x : Instance) {n : ℕ} (R : (L q).Relations n) :
    (Fin n → EncUniv x) → Bool :=
  match n, R with
  | _, .fact k p _ => fun args => decide (∃ a ∈ partOf x k, a.pred = p ∧
      a.args.length = p.arity ∧
      ∀ i : Fin a.args.length, ∃ h : i.val < p.arity, a.args[i] = denote x (args ⟨i.val, h⟩))
  | _, .tup => fun args => decide (List.ofFn (denote x ∘ args) = x.tuple)
  | _, .bad => fun _ => decide (∃ a ∈ x.db ∪ x.sub, ¬Valid q a)

theorem length_le_sum_map {g : ℕ → ℕ} (hg : ∀ c, 1 ≤ g c) :
    ∀ l : List ℕ, l.length ≤ (l.map g).sum
  | [] => le_refl _
  | c :: l => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := length_le_sum_map hg l
    have := hg c
    omega

theorem card_biUnion_args_le (D : Finset Fact) :
    (D.biUnion fun a => a.args.toFinset).card ≤ D.sum factSize := by
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (List.toFinset_card_le _).trans ?_
  have := length_le_sum_map (g := bitLength) (fun c => Nat.succ_pos _) a.args
  unfold factSize
  omega

theorem card_consts_le (x : Instance) : (consts x).card ≤ size x := by
  unfold consts size
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have h1 := card_biUnion_args_le x.db
  have h2 := card_biUnion_args_le x.sub
  have h3 := (List.toFinset_card_le x.tuple).trans
    (length_le_sum_map (g := fun c => 1 + bitLength c) (fun c => by omega) x.tuple)
  omega

theorem card_encUniv (x : Instance) : Nat.card (EncUniv x) = size x := by
  have := card_consts_le x
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

/-- The encoding of instances of `WhyMinimal_PT[Q]` as `L q`-structures (see `EncUniv`,
`denote` and `encRel`). -/
def encoding (q : Param) : DescriptiveComplexity.Encoding (L q) Instance where
  size := size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R => encRel q x R
  card_le := DescriptiveComplexity.Encoding.linear_bound (c := 1) fun x => by
    rw [card_encUniv]; omega
  le_card := DescriptiveComplexity.Encoding.linear_bound (c := 1) fun x => by
    rw [card_encUniv]; omega

theorem encoding_size (q : Param) : (encoding q).size = size := rfl

theorem denote_injective (x : Instance) : Function.Injective (denote x) := by
  have hlt : ∀ c : {c // c ∈ consts x}, c.val < (consts x).sup id + 1 :=
    fun c => Nat.lt_succ_of_le (Finset.le_sup (f := id) c.2)
  rintro (c | j) (c' | j') h <;> simp only [denote] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have := hlt c; omega
  · have := hlt c'; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem mem_consts {x : Instance} {k : Part} {a : Fact} (ha : a ∈ partOf x k) {c : ℕ}
    (hc : c ∈ a.args) : c ∈ consts x := by
  cases k
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨a, ha, List.mem_toFinset.mpr hc⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, ha, List.mem_toFinset.mpr hc⟩))

section EncodedStructure

variable {q : Param} {x : Instance}

theorem enc_relMap_fact {k : Part} {p : Pred} {hp : p ∈ edbF q.program}
    {args : Fin p.arity → (encoding q).Univ x} :
    RelMap (factRel q k p hp) args ↔ (⟨p, List.ofFn (denote x ∘ args)⟩ : Fact) ∈ partOf x k := by
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨⟨p', l⟩, ha, hp', hlen, hl⟩
    simp only at hp' hlen hl
    subst hp'
    have : List.ofFn (denote x ∘ args) = l := by
      apply List.ext_getElem (by rw [List.length_ofFn, hlen])
      intro i h₁ h₂
      obtain ⟨_, he⟩ := hl ⟨i, h₂⟩
      rw [List.getElem_ofFn]
      exact he.symm
    rw [this]
    exact ha
  · intro ha
    refine ⟨_, ha, rfl, List.length_ofFn, fun i => ?_⟩
    have hi : i.val < p.arity := by have := i.2; simp only [List.length_ofFn] at this; exact this
    exact ⟨hi, by simp; rfl⟩

theorem enc_relMap_tup {t : Fin q.answer.arity → (encoding q).Univ x} :
    RelMap (tupRel q) t ↔ List.ofFn (denote x ∘ t) = x.tuple := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem enc_relMap_bad :
    RelMap (badRel q) (![] : Fin 0 → (encoding q).Univ x) ↔ ∃ a ∈ x.db ∪ x.sub, ¬Valid q a := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem ofFn_getElem_eq {l : List ℕ} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]'(h ▸ j.2)) = l := by
  subst h
  exact List.ofFn_getElem

theorem enc_factsOf (k : Part) (a : Fact) :
    a ∈ factsOf (A := (encoding q).Univ x) q k (denote x) ↔ a ∈ partOf x k ∧ Valid q a := by
  constructor
  · rintro ⟨p, hp, args, hr, rfl⟩
    exact ⟨enc_relMap_fact.mp hr, hp, List.length_ofFn⟩
  · rintro ⟨ha, hp, hlen⟩
    obtain ⟨p, l⟩ := a
    let args : Fin p.arity → (encoding q).Univ x := fun j =>
      .inl ⟨l[j.val]'(by have := j.2; simp only at hlen; omega), mem_consts ha (List.getElem_mem _)⟩
    have hl : List.ofFn (denote x ∘ args) = l := ofFn_getElem_eq hlen
    refine ⟨p, hp, args, ?_, congrArg _ hl.symm⟩
    rw [enc_relMap_fact, hl]
    exact ha

theorem enc_tup_uniq (t t' : Fin q.answer.arity → (encoding q).Univ x)
    (ht : RelMap (tupRel q) t) (ht' : RelMap (tupRel q) t') : t = t' := by
  rw [enc_relMap_tup] at ht ht'
  rw [← ht'] at ht
  exact (denote_injective x).comp_left (List.ofFn_injective ht)

theorem enc_reads (hv : ∀ a ∈ x.db ∪ x.sub, Valid q a)
    (ht : ∃ t : Fin q.answer.arity → (encoding q).Univ x, RelMap (tupRel q) t) :
    Reads q (A := (encoding q).Univ x) (denote x) x := by
  obtain ⟨t, ht⟩ := ht
  refine ⟨fun k => ?_, t, ht, (enc_relMap_tup.mp ht).symm⟩
  ext a
  rw [Finset.mem_coe, enc_factsOf]
  constructor
  · intro ha
    refine ⟨ha, hv a ?_⟩
    cases k
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ ha
  · exact And.left

end EncodedStructure

/-- The encoding is faithful for the problem restricted to well-formed structures. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  rw [DescriptiveComplexity.DecisionProblem.min_holds, wellFormed_iff, enc_relMap_bad]
  constructor
  · intro hy
    have hv : ∀ a ∈ x.db ∪ x.sub, Valid q a := by
      intro a ha
      have ha' : a ∈ x.db := by
        rcases Finset.mem_union.mp ha with h | h
        · exact h
        · exact hy.2.2.2.1 h
      exact ⟨mem_edbF.mpr (hy.1 a ha').1, (hy.1 a ha').2⟩
    have hlen := hy.2.1
    let t : Fin q.answer.arity → (encoding q).Univ x := fun j =>
      .inl ⟨x.tuple[j.val]'(by have := j.2; omega),
        Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))⟩
    have ht : RelMap (tupRel q) t := enc_relMap_tup.mpr (ofFn_getElem_eq hlen)
    refine ⟨⟨fun ⟨a, ha, hna⟩ => hna (hv a ha), t, ht, fun t' ht' => enc_tup_uniq _ _ ht' ht⟩, ?_⟩
    exact (problem_iff_of_reads (A := (encoding q).Univ x) (denote_injective x) (enc_reads hv ⟨t, ht⟩) enc_tup_uniq).mpr hy
  · rintro ⟨⟨hnb, t, ht, _⟩, hp⟩
    have hv : ∀ a ∈ x.db ∪ x.sub, Valid q a := by
      intro a ha
      by_contra hna
      exact hnb ⟨a, ha, hna⟩
    exact (problem_iff_of_reads (A := (encoding q).Univ x) (denote_injective x) (enc_reads hv ⟨t, ht⟩) enc_tup_uniq).mp hp


/-! ## Decoding -/

open DescriptiveComplexity in
/-- The facts of `D` (`k = .db`) or `D'` (`k = .sub`) read off a presented structure, element
`i` denoting the constant `i`. -/
def decFacts (q : Param) (S : FinPresentation (L q)) (k : Part) : Finset Fact :=
  (edbF q.program).attach.biUnion fun p =>
    (Finset.univ.filter fun args : Fin p.1.arity → Fin S.card =>
        S.relBool (factRel q k p.1 p.2) args = true).image
      fun args => ⟨p.1, List.ofFn fun j => (args j).val⟩

open DescriptiveComplexity in
/-- The decoder: on a presented structure whose flag `bad` is off and whose relation `tup`
holds of exactly one tuple, the instance read off it, element `i` denoting the constant `i`;
`none` otherwise. -/
def decode (q : Param) (S : FinPresentation (L q)) : Option Instance :=
  if h : S.relBool (badRel q) ![] = false ∧
      ∃ t, S.relBool (tupRel q) t = true ∧ ∀ t', S.relBool (tupRel q) t' = true → t' = t then
    some ⟨decFacts q S .db, List.ofFn fun j => (Fintype.choose _ h.2 j).val, decFacts q S .sub⟩
  else none

open DescriptiveComplexity in
theorem decFacts_coe (q : Param) (S : FinPresentation (L q)) (k : Part) :
    (↑(decFacts q S k) : Set Fact) = factsOf (A := Fin S.card) q k Fin.val := by
  ext a
  simp only [decFacts, Finset.coe_biUnion, Finset.coe_image, Finset.coe_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq,
    Finset.mem_coe, Finset.mem_attach, exists_true_left, factsOf, FinPresentation.relMap_iff]
  constructor
  · rintro ⟨⟨p, hp⟩, args, hr, rfl⟩
    exact ⟨p, hp, args, hr, rfl⟩
  · rintro ⟨p, hp, args, hr, rfl⟩
    exact ⟨⟨p, hp⟩, args, hr, rfl⟩

open DescriptiveComplexity in
theorem decode_sound_aux (q : Param) (S : FinPresentation (L q))
    (h : S.relBool (badRel q) ![] = false ∧
      ∃ t, S.relBool (tupRel q) t = true ∧ ∀ t', S.relBool (tupRel q) t' = true → t' = t) :
    IsYes q ⟨decFacts q S .db, List.ofFn fun j => (Fintype.choose _ h.2 j).val,
      decFacts q S .sub⟩ ↔ problem q (Fin S.card) := by
  have hspec := Fintype.choose_spec (fun t => S.relBool (tupRel q) t = true) h.2
  refine (problem_iff_of_reads (A := Fin S.card) Fin.val_injective ⟨fun k => ?_, _, hspec, rfl⟩
    ?_).symm
  · cases k <;> exact decFacts_coe q S _
  · intro t t' ht ht'
    obtain ⟨u, _, hu⟩ := h.2
    rw [hu t ht, hu t' ht']

open DescriptiveComplexity in
theorem decode_sound (q : Param) (S : FinPresentation (L q)) (i : Instance)
    (hi : i ∈ decode q S) : IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi with h
  · obtain rfl := Option.some.inj hi
    exact decode_sound_aux q S h
  · exact absurd hi (by simp)

open DescriptiveComplexity in
theorem decode_total (q : Param) (S : FinPresentation (L q)) (_ : 0 < S.card)
    (hw : wellFormed q (Fin S.card)) : (decode q S).isSome := by
  rw [wellFormed_iff] at hw
  obtain ⟨hnb, t, ht, hu⟩ := hw
  unfold decode
  rw [dite_eq_left ⟨Bool.eq_false_iff.mpr hnb, t, ht, hu⟩]
  rfl

open DescriptiveComplexity in
/-- The decoding of well-formed structures into instances of `WhyMinimal_PT[Q]`. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := decode_total q

end Spec

open DescriptiveComplexity in
/-- Theorem 3.4, item 1: for every class `PT ∈ {ALL, NR, UN}`, `WhyMinimal_PT[Dat]` is
PTIME-complete in data complexity: the problem is in PTIME for every fixed `PT` and Datalog
query, and for each class `PT` it is PTIME-hard for some Datalog query. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.PTIME) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.PTIME.Hard (Spec.wellFormed q ⊓ Spec.problem q))
