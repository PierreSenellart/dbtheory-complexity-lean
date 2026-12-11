import Spec

/-!
# Derivability, proof trees, and a characterization of `IsYes`

This file follows Section 4 of the paper (Proposition 4.1, Lemma 4.2, Lemma 4.3):

* `WhyMin.Der Σ S` is the set of facts derivable from the set of facts `S` with the rules
  of `Σ` (the least fixed point, `Σ(S)`).
* A proof tree with support inside `S` proves a fact of `Der Σ S` (`der_of_tree`).
* Conversely, a fact of `Der Σ S` has a proof tree that is unambiguous and non-recursive with
  support inside `S` (`exists_good_tree`, Lemma 4.2). The tree is canonical: it is a function
  of its root label, built along the stages of the fixed point.
* Hence (`isYes_iff`) for every class `PT`, `D' ∈ whymin_PT(t̄, D, Q)` iff `R(t̄)` is derivable
  from `D'` and from no `D' \ {α}` with `α ∈ D'` (Lemma 4.3 and Proposition 4.1).
-/

namespace WhyMin
open Problem Spec

/-! ### Trees -/

theorem PTree.ind {P : PTree → Prop} (h : ∀ l cs, (∀ c ∈ cs, P c) → P (.node l cs)) :
    ∀ T, P T := by
  intro T
  induction T using PTree.rec (motive_2 := fun cs => ∀ c ∈ cs, P c) with
  | node l cs ih => exact h l cs ih
  | nil => rename_i c hc; cases hc
  | cons hd tl ih1 ih2 =>
    rename_i c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ih1
    · exact ih2 c hc

theorem iso_refl : ∀ T : PTree, Iso T T :=
  PTree.ind fun l cs ih => Iso.mk l cs cs (Equiv.refl _) fun i => ih _ (List.get_mem cs i)

/-! ### Derivability -/

/-- The facts derivable from `S` with the rules of `Σ`. -/
inductive Der (Sig : Program) (S : Set Fact) : Fact → Prop
  | base {f : Fact} : f ∈ S → Der Sig S f
  | rule {r : Rule} (h : ℕ → ℕ) : r ∈ Sig → (∀ b ∈ r.body, Der Sig S (b.inst h)) →
      Der Sig S (r.head.inst h)

theorem Der.mono {Sig : Program} {S S' : Set Fact} (hS : S ⊆ S') {f : Fact}
    (h : Der Sig S f) : Der Sig S' f := by
  induction h with
  | base hf => exact .base (hS hf)
  | rule h hr _ ih => exact .rule h hr ih

/-- Derivability with a height bound. -/
inductive DerH (Sig : Program) (S : Set Fact) : ℕ → Fact → Prop
  | base {n : ℕ} {f : Fact} : f ∈ S → DerH Sig S n f
  | rule {n : ℕ} {r : Rule} (h : ℕ → ℕ) : r ∈ Sig → (∀ b ∈ r.body, DerH Sig S n (b.inst h)) →
      DerH Sig S (n + 1) (r.head.inst h)

variable {Sig : Program} {S : Set Fact}

theorem DerH.mono {n : ℕ} {f : Fact} (h : DerH Sig S n f) : ∀ {m}, n ≤ m → DerH Sig S m f := by
  induction h with
  | base hf => exact fun _ => .base hf
  | @rule n r h hr _ ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .rule h hr fun b hb => ih b hb (by omega)

theorem DerH.der {n : ℕ} {f : Fact} (h : DerH Sig S n f) : Der Sig S f := by
  induction h with
  | base hf => exact .base hf
  | rule h hr _ ih => exact .rule h hr ih

theorem common_bound {α : Type} {P : ℕ → α → Prop} (hP : ∀ {n m a}, P n a → n ≤ m → P m a) :
    ∀ l : List α, (∀ a ∈ l, ∃ n, P n a) → ∃ N, ∀ a ∈ l, P N a
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨N, hN⟩ := common_bound (P := P) hP l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max n N, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hP hn (le_max_left _ _)
    · exact hP (hN b hb) (le_max_right _ _)

theorem Der.derH {f : Fact} (h : Der Sig S f) : ∃ n, DerH Sig S n f := by
  induction h with
  | base hf => exact ⟨0, .base hf⟩
  | @rule r h hr _ ih =>
    obtain ⟨N, hN⟩ := common_bound (P := fun n (b : Atom) => DerH Sig S n (b.inst h))
      (fun h1 h2 => h1.mono h2) r.body ih
    exact ⟨N + 1, .rule h hr hN⟩

/-- The stage at which a fact is first derived. -/
noncomputable def rank (Sig : Program) (S : Set Fact) (f : Fact) : ℕ :=
  sInf {n | DerH Sig S n f}

theorem derH_rank {f : Fact} (h : Der Sig S f) : DerH Sig S (rank Sig S f) f :=
  Nat.sInf_mem (s := {n | DerH Sig S n f}) h.derH

theorem rank_le {f : Fact} {n : ℕ} (h : DerH Sig S n f) : rank Sig S f ≤ n :=
  Nat.sInf_le h

theorem lower {f : Fact} (hf : Der Sig S f) (hS : f ∉ S) :
    ∃ p : Rule × (ℕ → ℕ), p.1 ∈ Sig ∧ f = p.1.head.inst p.2 ∧
      ∀ b ∈ p.1.body, Der Sig S (b.inst p.2) ∧ rank Sig S (b.inst p.2) < rank Sig S f := by
  have h := derH_rank hf
  generalize hk : rank Sig S f = k at h
  cases h with
  | base h => exact absurd h hS
  | @rule n r g hr hb =>
    exact ⟨(r, g), hr, rfl, fun b hbm => ⟨(hb b hbm).der,
      lt_of_le_of_lt (rank_le (hb b hbm)) (by omega)⟩⟩

open Classical in
/-- The canonical proof tree of a derivable fact. -/
noncomputable def ctree (Sig : Program) (S : Set Fact) (f : Fact) : PTree :=
  if hf : Der Sig S f ∧ f ∉ S then
    .node f ((Classical.choose (lower hf.1 hf.2)).1.body.attach.map fun b =>
      ctree Sig S (b.1.inst (Classical.choose (lower hf.1 hf.2)).2))
  else .node f []
termination_by rank Sig S f
decreasing_by exact ((Classical.choose_spec (lower hf.1 hf.2)).2.2 b.1 b.2).2

set_option linter.deprecated false in
theorem ctree_of_not {f : Fact} (h : ¬(Der Sig S f ∧ f ∉ S)) : ctree Sig S f = .node f [] := by
  rw [ctree, dif_neg h]

set_option linter.deprecated false in
theorem ctree_of_der {f : Fact} (hf : Der Sig S f) (hS : f ∉ S) :
    ∃ p : Rule × (ℕ → ℕ), p.1 ∈ Sig ∧ f = p.1.head.inst p.2 ∧
      (∀ b ∈ p.1.body, Der Sig S (b.inst p.2) ∧ rank Sig S (b.inst p.2) < rank Sig S f) ∧
      ctree Sig S f = .node f (p.1.body.map fun b => ctree Sig S (b.inst p.2)) := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (lower hf hS)
  refine ⟨Classical.choose (lower hf hS), h1, h2, h3, ?_⟩
  rw [ctree, dif_pos ⟨hf, hS⟩]
  congr 1
  exact List.attach_map_val (f := fun b : Atom => ctree Sig S (b.inst _)) ..

theorem label_ctree (f : Fact) : (ctree Sig S f).label = f := by
  by_cases h : Der Sig S f ∧ f ∉ S
  · obtain ⟨p, -, -, -, he⟩ := ctree_of_der h.1 h.2
    rw [he]; rfl
  · rw [ctree_of_not h]; rfl

end WhyMin

namespace WhyMin
open Problem Spec

variable {Sig : Program} {S : Set Fact}

theorem mem_children_ctree {f : Fact} (hf : Der Sig S f) {c : PTree}
    (hc : c ∈ (ctree Sig S f).children) :
    ∃ g, Der Sig S g ∧ c = ctree Sig S g ∧ rank Sig S g < rank Sig S f := by
  by_cases hS : f ∈ S
  · rw [ctree_of_not (fun h => h.2 hS)] at hc; cases hc
  · obtain ⟨p, -, -, hb, he⟩ := ctree_of_der hf hS
    rw [he] at hc
    obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, (hb b hbm).1, rfl, (hb b hbm).2⟩

theorem isSubtree_ctree {s T : PTree} (hs : IsSubtree s T) :
    ∀ f, T = ctree Sig S f → Der Sig S f →
      ∃ g, Der Sig S g ∧ s = ctree Sig S g ∧ rank Sig S g ≤ rank Sig S f := by
  induction hs with
  | refl => exact fun f hT hf => ⟨f, hf, hT, le_refl _⟩
  | child hc _ ih =>
    intro f hT hf
    subst hT
    obtain ⟨g, hg, rfl, hr⟩ := mem_children_ctree hf hc
    obtain ⟨g', hg', hs, hr'⟩ := ih g rfl hg
    exact ⟨g', hg', hs, by omega⟩

theorem isProperSubtree_ctree {s : PTree} {f : Fact} (hf : Der Sig S f)
    (hs : IsProperSubtree s (ctree Sig S f)) :
    ∃ g, Der Sig S g ∧ s = ctree Sig S g ∧ rank Sig S g < rank Sig S f := by
  obtain ⟨c, hc, hs⟩ := hs
  obtain ⟨g, hg, rfl, hr⟩ := mem_children_ctree hf hc
  obtain ⟨g', hg', hs, hr'⟩ := isSubtree_ctree hs g rfl hg
  exact ⟨g', hg', hs, by omega⟩

/-- Every derivable fact is in `base(D, Σ)`. -/
theorem der_mem_base {D : Finset Fact} (hwf : ∀ r ∈ Sig, r.WellFormed)
    (hD : DatabaseOver Sig D) (hSD : S ⊆ ↑D) {f : Fact} (hf : Der Sig S f) :
    f ∈ base D Sig := by
  induction hf with
  | base hf =>
    have hfD : _ ∈ D := hSD hf
    exact ⟨Or.inl (hD _ hfD).1, (hD _ hfD).2, fun c hc => ⟨_, hfD, hc⟩⟩
  | @rule r h hr _ ih =>
    obtain ⟨_, hhead, _, hvars⟩ := hwf r hr
    refine ⟨Or.inr ⟨r, hr, rfl⟩, ?_, ?_⟩
    · simp only [Fact.WellFormed, Atom.inst, List.length_map]
      exact hhead
    · intro c hc
      simp only [Atom.inst, List.mem_map] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨a, ha, hxa⟩ := hvars x hx
      exact (ih a ha).2.2 _ (List.mem_map_of_mem hxa)

theorem children_ctree_ne_nil (hwf : ∀ r ∈ Sig, r.WellFormed) {f : Fact} (hf : Der Sig S f)
    (hS : f ∉ S) : (ctree Sig S f).children ≠ [] := by
  obtain ⟨p, hp, -, -, he⟩ := ctree_of_der hf hS
  rw [he]
  simp only [PTree.children, ne_eq, List.map_eq_nil_iff]
  exact (hwf _ hp).1

/-- Lemma 4.2, in a strong form: a derivable fact has an unambiguous and non-recursive proof
tree with support inside `S`. -/
theorem exists_good_tree {D : Finset Fact} (hwf : ∀ r ∈ Sig, r.WellFormed)
    (hD : DatabaseOver Sig D) (hSD : S ⊆ ↑D) {f : Fact} (hf : Der Sig S f) :
    ∃ T, IsProofTree Sig D f T ∧ IsUnambiguous T ∧ IsNonRecursive T ∧ support T ⊆ S := by
  refine ⟨ctree Sig S f, ⟨label_ctree f, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨g, hg, rfl, -⟩ := isSubtree_ctree hs f rfl hf
    rw [label_ctree]
    refine ⟨der_mem_base hwf hD hSD hg, fun hnil => ?_, fun hne => ?_⟩
    · by_contra hgD
      exact children_ctree_ne_nil hwf hg (fun h => hgD (hSD h)) hnil
    · by_cases hgS : g ∈ S
      · rw [ctree_of_not (fun h => h.2 hgS)] at hne; exact absurd rfl hne
      · obtain ⟨p, hp, hl, -, he⟩ := ctree_of_der hg hgS
        refine ⟨p.1, hp, p.2, hl, ?_⟩
        rw [he]
        simp only [PTree.children, List.map_map]
        rw [show (PTree.label ∘ fun b => ctree Sig S (Atom.inst p.2 b)) = Atom.inst p.2 from
          funext fun b => label_ctree _]
  · intro s hs s' hs' hl
    obtain ⟨g, -, rfl, -⟩ := isSubtree_ctree hs f rfl hf
    obtain ⟨g', -, rfl, -⟩ := isSubtree_ctree hs' f rfl hf
    rw [label_ctree, label_ctree] at hl
    subst hl
    exact iso_refl _
  · intro s hs s' hs'
    obtain ⟨g, hg, rfl, -⟩ := isSubtree_ctree hs f rfl hf
    obtain ⟨g', -, rfl, hr⟩ := isProperSubtree_ctree hg hs'
    rw [label_ctree, label_ctree]
    rintro rfl
    exact lt_irrefl _ hr
  · rintro a ⟨s, hs, hnil, rfl⟩
    obtain ⟨g, hg, rfl, -⟩ := isSubtree_ctree hs f rfl hf
    rw [label_ctree]
    by_contra hgS
    exact children_ctree_ne_nil hwf hg hgS hnil

theorem inClass_of_good {T : PTree} (hu : IsUnambiguous T) (hn : IsNonRecursive T) (pt : Case) :
    InClass pt T := by
  cases pt
  · trivial
  · exact hn
  · exact hu

/-- A proof tree with support inside `S` proves a derivable fact. -/
theorem der_of_tree : ∀ T : PTree,
    (∀ s, IsSubtree s T → s.children ≠ [] → ∃ r ∈ Sig, ∃ h : ℕ → ℕ,
      s.label = r.head.inst h ∧ (s.children.map PTree.label).Perm (r.body.map (Atom.inst h))) →
    support T ⊆ S → Der Sig S T.label := by
  refine PTree.ind fun l cs ih hrule hsupp => ?_
  by_cases hcs : cs = []
  · subst hcs
    exact .base (hsupp ⟨_, .refl _, rfl, rfl⟩)
  · obtain ⟨r, hr, h, hl, hp⟩ := hrule _ (.refl _) hcs
    rw [hl]
    refine .rule h hr fun b hb => ?_
    have hm : b.inst h ∈ cs.map PTree.label := hp.mem_iff.mpr (List.mem_map_of_mem hb)
    obtain ⟨c, hc, hcl⟩ := List.mem_map.mp hm
    rw [← hcl]
    exact ih c hc (fun s hs => hrule s (.child hc hs))
      (fun a ⟨s, hs, hnil, hla⟩ => hsupp ⟨s, .child hc hs, hnil, hla⟩)

theorem der_of_proofTree {D : Finset Fact} {α : Fact} {T : PTree} (hT : IsProofTree Sig D α T)
    (hsupp : support T ⊆ S) : Der Sig S α := by
  rw [← hT.1]
  exact der_of_tree T (fun s hs => (hT.2 s hs).2.2) hsupp

/-- **Characterization of the yes-instances** (Lemma 4.3 together with Proposition 4.1):
whatever the class `PT`, `D' ∈ whymin_PT(t̄, D, Q)` iff `R(t̄)` is derivable from `D'` and from
no `D' \ {α}`, `α ∈ D'`. -/
theorem isYes_iff (q : Param) (x : Instance) :
    IsYes q x ↔ DatabaseOver q.program x.db ∧ x.tuple.length = q.answer.arity ∧
      (∀ c ∈ x.tuple, c ∈ dom x.db) ∧ x.sub ⊆ x.db ∧
      Der q.program ↑x.sub ⟨q.answer, x.tuple⟩ ∧
      ∀ α ∈ x.sub, ¬ Der q.program (↑x.sub \ {α}) ⟨q.answer, x.tuple⟩ := by
  constructor
  · rintro ⟨hdb, hlen, htup, hsub, T, hcl, ⟨hT, hmin⟩, hsupp⟩
    refine ⟨hdb, hlen, htup, hsub, der_of_proofTree hT hsupp.le, fun α hα hd => ?_⟩
    obtain ⟨T', hT', hu, hn, hs'⟩ := exists_good_tree q.program_wf hdb
      (fun a (ha : a ∈ (↑x.sub : Set Fact) \ {α}) => Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp ha.1))) hd
    refine hmin ⟨T', inClass_of_good hu hn _, hT', ?_⟩
    rw [hsupp]
    refine lt_of_le_of_ne (hs'.trans Set.sdiff_subset) fun he => ?_
    have : α ∈ support T' := by rw [he]; exact hα
    exact (hs' this).2 rfl
  · rintro ⟨hdb, hlen, htup, hsub, hd, hnot⟩
    have hsubD : (↑x.sub : Set Fact) ⊆ ↑x.db := fun a ha => hsub ha
    obtain ⟨T, hT, hu, hn, hs⟩ := exists_good_tree q.program_wf hdb hsubD hd
    have hsuppEq : support T = ↑x.sub := by
      refine le_antisymm hs fun α hα => ?_
      by_contra hαT
      exact hnot α hα (der_of_proofTree hT fun a ha => ⟨hs ha, fun he => hαT (he ▸ ha)⟩)
    refine ⟨hdb, hlen, htup, hsub, T, inClass_of_good hu hn _, ⟨hT, ?_⟩, hsuppEq⟩
    rintro ⟨T', -, hT', hss⟩
    rw [hsuppEq] at hss
    obtain ⟨α, hα, hαT'⟩ := Set.exists_of_ssubset hss
    exact hnot α hα (der_of_proofTree hT' fun a ha => ⟨hss.1 ha, fun he => hαT' (he ▸ ha)⟩)

end WhyMin

namespace WhyMin
open Problem

variable {Sig : Program} {S : Set Fact}

/-- Constants of derived facts come from `S`. -/
theorem der_consts (hwf : ∀ r ∈ Sig, r.WellFormed) {R : Set ℕ}
    (hS : ∀ f ∈ S, ∀ c ∈ f.args, c ∈ R) {f : Fact} (h : Der Sig S f) : ∀ c ∈ f.args, c ∈ R := by
  induction h with
  | base hf => exact hS _ hf
  | @rule r g hr _ ih =>
    intro c hc
    simp only [Atom.inst, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨a, ha, hxa⟩ := (hwf r hr).2.2.2 x hx
    exact ih a ha _ (List.mem_map_of_mem hxa)

/-- A derived fact whose predicate is not intensional is in `S`. -/
theorem der_of_not_idb {f : Fact} (h : Der Sig S f) (hf : f.pred ∉ idb Sig) : f ∈ S := by
  cases h with
  | base h => exact h
  | rule g hr _ => exact absurd ⟨_, hr, rfl⟩ hf

end WhyMin
