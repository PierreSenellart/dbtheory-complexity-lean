import Problem

/-!
# Derivability and proof trees

Datalog derivability from a set of base facts, its relation with proof trees (soundness and the
construction of a canonical proof tree that is both non-recursive and unambiguous), and the
characterization of whyminimal-provenance by derivability (Lemma 4.3 of the paper, uniformly for
the three classes of proof trees, which also yields Proposition 4.1).
-/

namespace Problem

open Classical

/-- Facts derivable from the base facts `S` with the rules of `Sig`. -/
inductive Derivable (Sig : Program) (S : Set Fact) : Fact → Prop
  | base {f : Fact} : f ∈ S → Derivable Sig S f
  | rule {r : Rule} (h : ℕ → ℕ) : r ∈ Sig → (∀ a ∈ r.body, Derivable Sig S (a.inst h)) →
      Derivable Sig S (r.head.inst h)

variable {Sig : Program}

theorem Derivable.mono {S S' : Set Fact} (hS : S ⊆ S') {f : Fact} (h : Derivable Sig S f) :
    Derivable Sig S' f := by
  induction h with
  | base hf => exact .base (hS hf)
  | rule h hr _ ih => exact .rule h hr ih

theorem IsSubtree.trans {a b c : PTree} (h1 : IsSubtree a b) (h2 : IsSubtree b c) :
    IsSubtree a c := by
  induction h2 with
  | refl => exact h1
  | child hc _ ih => exact IsSubtree.child hc ih

theorem IsSubtree.of_mem {c T : PTree} (hc : c ∈ T.children) : IsSubtree c T :=
  IsSubtree.child hc (IsSubtree.refl c)

theorem sizeOf_lt_of_mem_children {c T : PTree} (hc : c ∈ T.children) :
    sizeOf c < sizeOf T := by
  obtain ⟨l, cs⟩ := T
  simp only [PTree.children] at hc
  have := List.sizeOf_lt_of_mem hc
  simp only [PTree.node.sizeOf_spec]
  omega

theorem IsSubtree.sizeOf_le {a b : PTree} (h : IsSubtree a b) : sizeOf a ≤ sizeOf b := by
  induction h with
  | refl => exact le_rfl
  | child hc _ ih => exact le_trans ih (le_of_lt (sizeOf_lt_of_mem_children hc))

theorem Iso.refl : ∀ T : PTree, Iso T T
  | .node a cs => Iso.mk a cs cs (Equiv.refl _) fun i => Iso.refl (cs.get i)
termination_by T => sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem (List.get_mem cs i)
  simp only [PTree.node.sizeOf_spec]
  omega

/-! ### Soundness of proof trees -/

theorem derivable_of_subtree {D : Finset Fact} {α : Fact} {T : PTree}
    (hT : IsProofTree Sig D α T) :
    ∀ s, IsSubtree s T → Derivable Sig (support T) s.label
  | .node l cs, hs => by
    obtain ⟨-, hleaf, hrule⟩ := hT.2 _ hs
    by_cases hcs : cs = []
    · subst hcs
      exact .base ⟨_, hs, rfl, rfl⟩
    · obtain ⟨r, hr, h, hl, hperm⟩ := hrule hcs
      simp only [PTree.label] at hl ⊢
      rw [hl]
      refine .rule h hr fun a ha => ?_
      have hm : a.inst h ∈ cs.map PTree.label :=
        hperm.symm.subset (List.mem_map_of_mem ha)
      obtain ⟨c, hc, hcl⟩ := List.mem_map.mp hm
      rw [← hcl]
      exact derivable_of_subtree hT c
        (IsSubtree.trans (IsSubtree.of_mem (T := .node l cs) hc) hs)
termination_by s => sizeOf s
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [PTree.node.sizeOf_spec]
  omega

/-- A proof tree of `α` witnesses the derivability of `α` from its support. -/
theorem derivable_support {D : Finset Fact} {α : Fact} {T : PTree}
    (hT : IsProofTree Sig D α T) : Derivable Sig (support T) α := by
  have := derivable_of_subtree hT T (IsSubtree.refl T)
  rwa [hT.1] at this

/-! ### Stages of derivation -/

/-- The facts derived within `n` rounds. -/
def stage (Sig : Program) (S : Set Fact) : ℕ → Set Fact
  | 0 => S
  | n + 1 => stage Sig S n ∪
      {f | ∃ r ∈ Sig, ∃ h : ℕ → ℕ, f = r.head.inst h ∧ ∀ a ∈ r.body, a.inst h ∈ stage Sig S n}

variable {S : Set Fact}

theorem stage_mono_succ (n : ℕ) : stage Sig S n ⊆ stage Sig S (n + 1) :=
  Set.subset_union_left

theorem stage_mono {n m : ℕ} (h : n ≤ m) : stage Sig S n ⊆ stage Sig S m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stage_mono_succ _)

theorem exists_stage_of_list {l : List Atom} {h : ℕ → ℕ}
    (hl : ∀ a ∈ l, ∃ n, a.inst h ∈ stage Sig S n) :
    ∃ N, ∀ a ∈ l, a.inst h ∈ stage Sig S N := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := hl a (by simp)
    obtain ⟨N, hN⟩ := ih fun b hb => hl b (by simp [hb])
    refine ⟨max n N, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact stage_mono (le_max_left _ _) hn
    · exact stage_mono (le_max_right _ _) (hN b hb)

theorem exists_stage_of_derivable {f : Fact} (hf : Derivable Sig S f) :
    ∃ n, f ∈ stage Sig S n := by
  induction hf with
  | base hf => exact ⟨0, hf⟩
  | rule h hr _ ih =>
    obtain ⟨N, hN⟩ := exists_stage_of_list ih
    exact ⟨N + 1, Or.inr ⟨_, hr, h, rfl, hN⟩⟩

theorem derivable_of_stage : ∀ {n : ℕ} {f : Fact}, f ∈ stage Sig S n → Derivable Sig S f
  | 0, _, hf => .base hf
  | n + 1, _, hf => by
    rcases hf with hf | ⟨r, hr, h, rfl, hb⟩
    · exact derivable_of_stage hf
    · exact .rule h hr fun a ha => derivable_of_stage (hb a ha)

theorem derivable_iff_stage {f : Fact} : Derivable Sig S f ↔ ∃ n, f ∈ stage Sig S n :=
  ⟨exists_stage_of_derivable, fun ⟨_, h⟩ => derivable_of_stage h⟩

/-- The first round in which a fact is derived (`0` if it is not derivable). -/
noncomputable def rank (Sig : Program) (S : Set Fact) (f : Fact) : ℕ :=
  if h : ∃ n, f ∈ stage Sig S n then Nat.find h else 0

theorem mem_stage_rank {f : Fact} (hf : Derivable Sig S f) : f ∈ stage Sig S (rank Sig S f) := by
  have h := derivable_iff_stage.mp hf
  rw [rank, dif_pos h]
  exact Nat.find_spec h

theorem rank_le {f : Fact} {n : ℕ} (hf : f ∈ stage Sig S n) : rank Sig S f ≤ n := by
  have h : ∃ n, f ∈ stage Sig S n := ⟨n, hf⟩
  rw [rank, dif_pos h]
  exact Nat.find_min' h hf

/-- A rule application deriving `f` from facts of smaller rank. -/
def RuleStep (Sig : Program) (S : Set Fact) (f : Fact) (p : Rule × (ℕ → ℕ)) : Prop :=
  p.1 ∈ Sig ∧ f = p.1.head.inst p.2 ∧
    ∀ a ∈ p.1.body, Derivable Sig S (a.inst p.2) ∧ rank Sig S (a.inst p.2) < rank Sig S f

theorem exists_ruleStep {f : Fact} (hf : Derivable Sig S f) (hS : f ∉ S) :
    ∃ p, RuleStep Sig S f p := by
  have hm := mem_stage_rank hf
  generalize hn : rank Sig S f = n at hm
  cases n with
  | zero => exact absurd hm hS
  | succ n =>
    rcases hm with hm | ⟨r, hr, h, rfl, hb⟩
    · have := rank_le hm
      omega
    · refine ⟨(r, h), hr, rfl, fun a ha => ⟨derivable_of_stage (hb a ha), ?_⟩⟩
      have := rank_le (hb a ha)
      simp only at hn ⊢
      omega

/-! ### The canonical proof tree -/

/-- The canonical tree of a fact: a leaf for a base fact, and otherwise the node of a chosen rule
application whose premises have smaller rank, with their canonical trees as children. -/
noncomputable def mkTree (Sig : Program) (S : Set Fact) (f : Fact) : PTree :=
  if f ∈ S then .node f []
  else if h : ∃ p, RuleStep Sig S f p then
    .node f ((Classical.choose h).1.body.attach.map fun a =>
      mkTree Sig S (a.1.inst (Classical.choose h).2))
  else .node f []
termination_by rank Sig S f
decreasing_by exact ((Classical.choose_spec h).2.2 a.1 a.2).2

theorem mkTree_label (f : Fact) : (mkTree Sig S f).label = f := by
  rw [mkTree]
  split_ifs <;> rfl

theorem mkTree_of_mem {f : Fact} (hf : f ∈ S) : mkTree Sig S f = .node f [] := by
  rw [mkTree, if_pos hf]

theorem mkTree_of_step {f : Fact} (hS : f ∉ S) (h : ∃ p, RuleStep Sig S f p) :
    mkTree Sig S f = .node f ((Classical.choose h).1.body.map fun a =>
      mkTree Sig S (a.inst (Classical.choose h).2)) := by
  rw [mkTree, if_neg hS, dif_pos h]
  congr 1
  simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Every subtree of the canonical tree of a derivable fact is the canonical tree of a derivable
fact of at most the same rank, of strictly smaller rank when it is a proper subtree. -/
theorem subtree_mkTree :
    ∀ (f : Fact), Derivable Sig S f → ∀ s, IsSubtree s (mkTree Sig S f) →
      s = mkTree Sig S s.label ∧ Derivable Sig S s.label ∧
        (s = mkTree Sig S f ∨ rank Sig S s.label < rank Sig S f)
  | f, hf, s, hs => by
    by_cases hS : f ∈ S
    · rw [mkTree_of_mem hS] at hs
      cases hs with
      | refl => exact ⟨by rw [PTree.label, mkTree_of_mem hS], hf, Or.inl (mkTree_of_mem hS).symm⟩
      | child hc _ => simp [PTree.children] at hc
    · have hstep := exists_ruleStep hf hS
      have heq := mkTree_of_step hS hstep
      set p := Classical.choose hstep
      have hp : RuleStep Sig S f p := Classical.choose_spec hstep
      rw [heq] at hs
      cases hs with
      | refl => exact ⟨by rw [PTree.label, ← heq], hf, Or.inl heq.symm⟩
      | child hc hs' =>
        simp only [PTree.children, List.mem_map] at hc
        obtain ⟨a, ha, rfl⟩ := hc
        obtain ⟨hda, hra⟩ := hp.2.2 a ha
        obtain ⟨h1, h2, h3⟩ := subtree_mkTree (a.inst p.2) hda s hs'
        refine ⟨h1, h2, Or.inr ?_⟩
        rcases h3 with h3 | h3
        · rw [h3, mkTree_label]; exact hra
        · omega
termination_by f => rank Sig S f
decreasing_by exact (hp.2.2 a ha).2

theorem label_mem_of_derivable_leaf {f : Fact} (hf : Derivable Sig S f)
    (hwf : ∀ r ∈ Sig, r.WellFormed) (hl : (mkTree Sig S f).children = []) : f ∈ S := by
  by_contra hS
  have hstep := exists_ruleStep hf hS
  rw [mkTree_of_step hS hstep] at hl
  have hp : RuleStep Sig S f (Classical.choose hstep) := Classical.choose_spec hstep
  simp only [PTree.children, List.map_eq_nil_iff] at hl
  exact (hwf _ hp.1).1 hl

theorem rule_of_derivable_node {f : Fact} (hf : Derivable Sig S f)
    (hl : (mkTree Sig S f).children ≠ []) :
    ∃ r ∈ Sig, ∃ h : ℕ → ℕ, f = r.head.inst h ∧
      ((mkTree Sig S f).children.map PTree.label) = r.body.map (Atom.inst h) := by
  by_cases hS : f ∈ S
  · rw [mkTree_of_mem hS] at hl; exact absurd rfl hl
  · have hstep := exists_ruleStep hf hS
    have hp : RuleStep Sig S f (Classical.choose hstep) := Classical.choose_spec hstep
    refine ⟨_, hp.1, _, hp.2.1, ?_⟩
    rw [mkTree_of_step hS hstep]
    simp only [PTree.children, List.map_map]
    exact List.map_congr_left fun a _ => mkTree_label _

/-! ### Constants of derivable facts -/

theorem args_mem_dom {D : Finset Fact} (hwf : ∀ r ∈ Sig, r.WellFormed) (hS : S ⊆ ↑D) {f : Fact}
    (hf : Derivable Sig S f) : ∀ c ∈ f.args, c ∈ dom D := by
  induction hf with
  | base hf => exact fun c hc => ⟨_, hS hf, hc⟩
  | @rule r h hr _ ih =>
    intro c hc
    simp only [Atom.inst, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨a, ha, hxa⟩ := (hwf r hr).2.2.2 x hx
    exact ih a ha _ (by simp only [Atom.inst]; exact List.mem_map_of_mem hxa)

theorem mem_base_of_derivable {D : Finset Fact} (hwf : ∀ r ∈ Sig, r.WellFormed)
    (hD : DatabaseOver Sig D) (hS : S ⊆ ↑D) {f : Fact} (hf : Derivable Sig S f) :
    f ∈ base D Sig := by
  refine ⟨?_, ?_, args_mem_dom hwf hS hf⟩
  · cases hf with
    | base hf => exact Or.inl (hD f (hS hf)).1
    | @rule r h hr _ => exact Or.inr ⟨r, hr, rfl⟩
  · cases hf with
    | base hf => exact (hD f (hS hf)).2
    | @rule r h hr _ =>
      simp only [Fact.WellFormed, Atom.inst, List.length_map]
      exact (hwf r hr).2.1

/-- **The canonical proof tree.** A fact derivable from `S ⊆ D` has a proof tree w.r.t. `D` that
is non-recursive and unambiguous, with support contained in `S`. -/
theorem exists_good_tree {D : Finset Fact} (hwf : ∀ r ∈ Sig, r.WellFormed)
    (hD : DatabaseOver Sig D) (hS : S ⊆ ↑D) {α : Fact} (hα : Derivable Sig S α) :
    ∃ T, IsProofTree Sig D α T ∧ IsNonRecursive T ∧ IsUnambiguous T ∧ support T ⊆ S := by
  refine ⟨mkTree Sig S α, ⟨mkTree_label α, fun s hs => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨hs1, hs2, -⟩ := subtree_mkTree α hα s hs
    refine ⟨mem_base_of_derivable hwf hD hS hs2, fun hl => ?_, fun hl => ?_⟩
    · rw [hs1] at hl
      exact hS (label_mem_of_derivable_leaf hs2 hwf hl)
    · rw [hs1] at hl ⊢
      obtain ⟨r, hr, h, h1, h2⟩ := rule_of_derivable_node hs2 hl
      refine ⟨r, hr, h, ?_, ?_⟩
      · rw [mkTree_label]; exact h1
      · rw [h2]
  · intro s hs s' ⟨c, hc, hs'⟩ hlab
    obtain ⟨hs1, hs2, -⟩ := subtree_mkTree α hα s hs
    rw [hs1] at hc
    have hsub : IsSubtree s' (mkTree Sig S s.label) := IsSubtree.trans hs' (IsSubtree.of_mem hc)
    obtain ⟨-, -, h3⟩ := subtree_mkTree s.label hs2 s' hsub
    rcases h3 with h3 | h3
    · -- `s'` is a proper subtree of itself: impossible by size
      exfalso
      have hsz : sizeOf s' < sizeOf (mkTree Sig S s.label) :=
        lt_of_le_of_lt hs'.sizeOf_le (sizeOf_lt_of_mem_children hc)
      rw [h3] at hsz
      exact lt_irrefl _ hsz
    · rw [hlab] at h3
      exact lt_irrefl _ h3
  · intro s hs s' hs' hlab
    obtain ⟨hs1, -, -⟩ := subtree_mkTree α hα s hs
    obtain ⟨hs1', -, -⟩ := subtree_mkTree α hα s' hs'
    rw [hs1, hs1', hlab]
    exact Iso.refl _
  · rintro f ⟨s, hs, hl, rfl⟩
    obtain ⟨hs1, hs2, -⟩ := subtree_mkTree α hα s hs
    rw [hs1] at hl
    exact label_mem_of_derivable_leaf hs2 hwf hl

theorem inClass_of_good {pt : Case} {T : PTree} (h1 : IsNonRecursive T) (h2 : IsUnambiguous T) :
    InClass pt T := by
  cases pt
  · trivial
  · exact h1
  · exact h2

/-! ### Lemma 4.3 -/

/-- **Lemma 4.3 (for every class of proof trees).** For a database `D` over `edb(Σ)` and
`D' ⊆ D`, `D'` is in the whyminimal-provenance of `α` exactly when `α` is derivable from `D'`
but from no `D' \ {β}`, `β ∈ D'`. -/
theorem inWhyMin_iff {pt : Case} {R : Pred} {D D' : Finset Fact} {t : List ℕ}
    (hwf : ∀ r ∈ Sig, r.WellFormed) (hD : DatabaseOver Sig D) (hsub : D' ⊆ D) :
    InWhyMin pt Sig R D t D' ↔
      Derivable Sig ↑D' ⟨R, t⟩ ∧ ∀ β ∈ D', ¬ Derivable Sig (↑D' \ {β}) ⟨R, t⟩ := by
  constructor
  · rintro ⟨T, -, ⟨hT, hmin⟩, hsupp⟩
    have hder : Derivable Sig ↑D' ⟨R, t⟩ := hsupp ▸ derivable_support hT
    refine ⟨hder, fun β hβ hβd => hmin ?_⟩
    have hsub' : (↑D' \ {β} : Set Fact) ⊆ ↑D :=
      Set.diff_subset.trans (Finset.coe_subset.mpr hsub)
    obtain ⟨T', hT', h1, h2, h3⟩ := exists_good_tree hwf hD hsub' hβd
    refine ⟨T', inClass_of_good h1 h2, hT', ?_⟩
    rw [hsupp]
    refine Set.ssubset_iff_subset_ne.mpr ⟨h3.trans Set.diff_subset, fun he => ?_⟩
    have := h3 (he ▸ (Finset.mem_coe.mpr hβ))
    simp at this
  · rintro ⟨hder, hnot⟩
    have hsub' : (↑D' : Set Fact) ⊆ ↑D := Finset.coe_subset.mpr hsub
    obtain ⟨T, hT, h1, h2, h3⟩ := exists_good_tree hwf hD hsub' hder
    have hsupp : support T = ↑D' := by
      refine Set.Subset.antisymm h3 fun β hβ => ?_
      by_contra hn
      exact hnot β hβ ((derivable_support hT).mono (S' := (↑D' \ {β} : Set Fact)) fun x hx =>
        ⟨h3 hx, fun hxβ => hn (Set.mem_singleton_iff.mp hxβ ▸ hx)⟩)
    refine ⟨T, inClass_of_good h1 h2, ⟨hT, ?_⟩, hsupp⟩
    rintro ⟨T', -, hT', hss⟩
    rw [hsupp] at hss
    obtain ⟨β, hβ, hβn⟩ := Set.exists_of_ssubset hss
    exact hnot β hβ ((derivable_support hT').mono (S' := (↑D' \ {β} : Set Fact)) fun x hx =>
      ⟨hss.1 hx, fun hxβ => hβn (Set.mem_singleton_iff.mp hxβ ▸ hx)⟩)

end Problem
