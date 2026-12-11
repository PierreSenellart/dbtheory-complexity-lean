import Proof.Defs

/-!
# The interpreted structure is well formed
-/

set_option linter.unusedSectionVars false

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

section Order

variable (hG : Global A)
include hG

theorem ord_refl' (a : A) : Ord a a := hG.1.ord_refl a
theorem ord_antisymm' {a b : A} (h : Ord a b) (h' : Ord b a) : a = b := hG.1.ord_antisymm a b h h'
theorem ord_trans' {a b c : A} (h : Ord a b) (h' : Ord b c) : Ord a c := hG.1.ord_trans a b c h h'
theorem ord_total' (a b : A) : Ord a b ∨ Ord b a := hG.1.ord_total a b

theorem le_iff (x y : B A) :
    TRWLe x y ↔ (tg x).rank < (tg y).rank ∨ (tg x = tg y ∧ Lex (co x) (co y)) := by
  rw [rel_le, LeS]
  exact ⟨fun h => h.2, fun h => ⟨hG, h⟩⟩

theorem lex_refl (w : Fin 3 → A) : Lex w w := Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

theorem lex_antisymm {w w' : Fin 3 → A} (h : Lex w w') (h' : Lex w' w) : w = w' := by
  unfold Lex at h h'
  have h0 : w 0 = w' 0 := by
    rcases h with h | ⟨h, _⟩ <;> rcases h' with h' | ⟨h', _⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact absurd h (h' ▸ lt_irrefl _)
    · exact h
    · exact h
  have h1 : w 1 = w' 1 := by
    rcases h with h | ⟨_, ⟨h, hn⟩ | ⟨h, _⟩⟩
    · exact absurd h (h0 ▸ lt_irrefl _)
    · rcases h' with h' | ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩
      · exact absurd h' (h0 ▸ lt_irrefl _)
      · exact ord_antisymm' hG h h'
      · exact h'.symm
    · exact h
  have h2 : w 2 = w' 2 := by
    rcases h with h | ⟨_, ⟨_, hn⟩ | ⟨_, h⟩⟩
    · exact absurd h (h0 ▸ lt_irrefl _)
    · exact absurd h1 hn
    · rcases h' with h' | ⟨_, ⟨_, hn'⟩ | ⟨_, h'⟩⟩
      · exact absurd h' (h0 ▸ lt_irrefl _)
      · exact absurd h1.symm hn'
      · exact le_antisymm h h'
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem lex_trans {w w' w'' : Fin 3 → A} (h : Lex w w') (h' : Lex w' w'') : Lex w w'' := by
  unfold Lex at *
  rcases h with h | ⟨e0, h⟩ <;> rcases h' with h' | ⟨e0', h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (e0' ▸ h)
  · exact Or.inl (e0 ▸ h')
  · refine Or.inr ⟨e0.trans e0', ?_⟩
    rcases h with ⟨h, hn⟩ | ⟨e1, h⟩ <;> rcases h' with ⟨h', hn'⟩ | ⟨e1', h'⟩
    · refine Or.inl ⟨ord_trans' hG h h', fun e => ?_⟩
      rw [e] at h
      exact hn' (ord_antisymm' hG h' h)
    · exact Or.inl ⟨e1' ▸ h, e1' ▸ hn⟩
    · exact Or.inl ⟨e1 ▸ h', e1 ▸ hn'⟩
    · exact Or.inr ⟨e1.trans e1', h.trans h'⟩

theorem lex_total (w w' : Fin 3 → A) : Lex w w' ∨ Lex w' w := by
  unfold Lex
  rcases lt_trichotomy (w 0) (w' 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · by_cases e1 : w 1 = w' 1
    · rcases le_total (w 2) (w' 2) with h2 | h2
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨e1, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨e1.symm, h2⟩⟩)
    · rcases ord_total' hG (w 1) (w' 1) with h1 | h1
      · exact Or.inl (Or.inr ⟨h, Or.inl ⟨h1, e1⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inl ⟨h1, Ne.symm e1⟩⟩)
  · exact Or.inr (Or.inl h)

theorem wf_le_refl (x : B A) : TRWLe x x := (le_iff hG x x).mpr (Or.inr ⟨rfl, lex_refl hG _⟩)

theorem wf_le_antisymm (x y : B A) (h : TRWLe x y) (h' : TRWLe y x) : x = y := by
  rw [le_iff hG] at h h'
  rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
  · omega
  · rw [e'] at h; omega
  · rw [e] at h'; omega
  · exact ext' e (lex_antisymm hG h h')

theorem wf_le_trans (x y z : B A) (h : TRWLe x y) (h' : TRWLe y z) : TRWLe x z := by
  rw [le_iff hG] at *
  rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (e' ▸ h)
  · exact Or.inl (e ▸ h')
  · exact Or.inr ⟨e.trans e', lex_trans hG h h'⟩

theorem wf_le_total (x y : B A) : TRWLe x y ∨ TRWLe y x := by
  rw [le_iff hG, le_iff hG]
  rcases lt_trichotomy (tg x).rank (tg y).rank with h | h | h
  · exact Or.inl (Or.inl h)
  · have e := Tag.rank_inj h
    rcases lex_total hG (co x) (co y) with h' | h'
    · exact Or.inl (Or.inr ⟨e, h'⟩)
    · exact Or.inr (Or.inr ⟨e.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- A strict comparison of tags gives a strict comparison of elements. -/
theorem lt_of_rank {x y : B A} (h : (tg x).rank < (tg y).rank) : TRWLe x y ∧ x ≠ y :=
  ⟨(le_iff hG x y).mpr (Or.inl h), fun e => by rw [e] at h; omega⟩

end Order

/-! ### Static lemmas on tags -/

theorem bitOfB_sym {t : Tag} {s : SK} (h : bitOfB t (.sym s) = true) : ∃ j, t = .abit s j := by
  cases t <;> simp_all [bitOfB]

theorem bitOfB_node {t : Tag} {k : RK} {s : Bool} {i : NId} (h : bitOfB t (.node k s i) = true) :
    t = .vbit k s i := by
  cases t <;> simp_all [bitOfB]

theorem bitOfB_cases {t t' : Tag} (h : bitOfB t t' = true) :
    (∃ s j, t = .abit s j ∧ t' = .sym s) ∨ (∃ k s i, t = .vbit k s i ∧ t' = .node k s i) := by
  cases t <;> cases t' <;> simp_all [bitOfB]

theorem markOfB_cases {t t' : Tag} (h : markOfB t t' = true) :
    ∃ k s i u, t = .mark k s i u ∧ t' = .node k s i := by
  cases t <;> cases t' <;> simp_all [markOfB]

theorem rootB_cases {side : Bool} {t t' : Tag} (h : rootB side t t' = true) :
    ∃ k, t = .rule k ∧ t' = .node k side .root := by
  cases t <;> cases t' <;> simp_all [rootB]

theorem root_label (k : RK) (s : Bool) : ∃ s', labelOf k s .root = some (.sym s') := by
  cases k <;> cases s <;> simp [labelOf, tmpl, Tmpl.label?]

/-- The domain of a node on its two coordinates, by template. -/
def TLabDom (T : Tmpl) (i : NId) (d p : A) : Prop :=
  match T.label? i with
  | none => False
  | some lab => LabDom lab d p

theorem isMin_eq {a b : A} (ha : IsMin a) (hb : IsMin b) : a = b := le_antisymm (ha b) (hb a)

theorem childT_static {T : Tmpl} {i i' : NId} {d p p' : A} (h : ChildT T i i' d p p') :
    (∀ y, T.label? i ≠ some (.var y)) ∧ (T.label? i).isSome ∧
      ((i.idx : ℕ) < i'.idx ∨ (i = .wc ∧ i' = .wc ∧ ∃ b, Next b d p p')) := by
  cases T <;> cases i <;> cases i' <;> simp_all [ChildT, Tmpl.label?, NId.idx] <;>
    (cases ‹Bool› <;> simp_all)

theorem childT_not_root {T : Tmpl} {i : NId} {d p p' : A} : ¬ ChildT T i .root d p p' := by
  cases T <;> cases i <;> simp [ChildT]

theorem nodeDom_lab {k : RK} {s : Bool} {i : NId} {d p : A} (h : NodeDom k s i d p) :
    ∃ lab, labelOf k s i = some lab ∧ RkDom k d ∧ LabDom lab d p := by
  unfold NodeDom at h
  rw [← labelOf] at h
  revert h
  cases labelOf k s i with
  | none => simp
  | some lab => exact fun h => ⟨lab, rfl, h⟩

theorem nodeDom_of_lab {k : RK} {s : Bool} {i : NId} {d p : A} {lab : Label}
    (hl : labelOf k s i = some lab) (hr : RkDom k d) (hd : LabDom lab d p) : NodeDom k s i d p := by
  unfold NodeDom
  rw [← labelOf, hl]
  exact ⟨hr, hd⟩

section Struct

variable [Finite A] (hG : Global A)
include hG

theorem exists_isMin (a : A) : ∃ m : A, IsMin m := by
  have : Nonempty A := ⟨a⟩
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

theorem exists_max_ord (P : A → Prop) (h : ∃ q, P q) : ∃ q, P q ∧ ∀ r, P r → Ord r q := by
  classical
  have := Fintype.ofFinite A
  have key : ∀ s : Finset A, s.Nonempty → ∃ q ∈ s, ∀ r ∈ s, Ord r q := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; simp at h
    | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨q, hq, hmax⟩ := ih hs
        rcases ord_total' hG a q with h | h
        · refine ⟨q, Finset.mem_insert_of_mem hq, ?_⟩
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact h
          · exact hmax r hr
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ord_refl' hG _
          · exact ord_trans' hG (hmax r hr) h
      · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst this
        exact ⟨a, by simp, fun r hr => by simp at hr; rw [hr]; exact ord_refl' hG _⟩
  obtain ⟨q0, hq0⟩ := h
  obtain ⟨q, hq, hmax⟩ := key (Finset.univ.filter P) ⟨q0, by simp [hq0]⟩
  exact ⟨q, (Finset.mem_filter.mp hq).2, fun r hr => hmax r (by simp [hr])⟩

theorem first_next_false {b : Bool} {d p₂ p' : A} (h1 : First b d p') (h2 : Next b d p₂ p')
    (hu : Used b d p₂) : False :=
  h2.1.2 (ord_antisymm' hG h2.1.1 (h1 p₂ hu))

theorem next_unique {b : Bool} {d p p₂ p' : A} (h1 : Next b d p p') (h2 : Next b d p₂ p')
    (hu : Used b d p) (hu₂ : Used b d p₂) : p = p₂ := by
  have a1 : Ord p₂ p := by
    rcases h1.2 p₂ hu₂ with h | h
    · exact h
    · exact absurd (ord_antisymm' hG h2.1.1 h) h2.1.2
  have a2 : Ord p p₂ := by
    rcases h2.2 p hu with h | h
    · exact h
    · exact absurd (ord_antisymm' hG h1.1.1 h) h1.1.2
  exact ord_antisymm' hG a2 a1

theorem last_unique {b : Bool} {d p p₂ : A} (h1 : Last b d p) (h2 : Last b d p₂)
    (hu : Used b d p) (hu₂ : Used b d p₂) : p = p₂ :=
  ord_antisymm' hG (h2 p hu) (h1 p₂ hu₂)

theorem childT_parent_unique {T : Tmpl} {i i' j : NId} {d p p₂ p' : A}
    (h1 : ChildT T i j d p p') (h2 : ChildT T i' j d p₂ p') (hl1 : TLabDom T i d p)
    (hl2 : TLabDom T i' d p₂) : i = i' ∧ p = p₂ := by
  cases T <;> cases j <;> cases i <;> cases i' <;>
    simp only [ChildT, TLabDom, Tmpl.label?, LabDom] at h1 h2 hl1 hl2 <;>
    first
    | exact absurd h1 id
    | exact absurd h2 id
    | exact ⟨rfl, isMin_eq hl1 hl2⟩
    | (cases ‹Leaf› <;> cases ‹Leaf› <;> exact ⟨rfl, isMin_eq hl1 hl2⟩)
    | exact (first_next_false hG h1 h2 hl2).elim
    | exact (first_next_false hG h2 h1 hl1).elim
    | exact ⟨rfl, next_unique hG h1 h2 hl1 hl2⟩
    | exact (h1 _ hl2).elim
    | exact (h2 _ hl1).elim
    | exact ⟨rfl, last_unique hG h1 h2 hl1 hl2⟩

theorem wf_kind (x : B A) :
    TRWSym x ∨ TRWRule x ∨ TRWNode x ∨ (∃ o, TRWBitOf x o) ∨ ∃ n, TRWMarkOf x n := by
  have hd := dom_of x
  obtain ⟨m, hm⟩ := exists_isMin hG (co x 0)
  rw [rel_sym, rel_rule, rel_node]
  cases ht : tg x with
  | sym s => exact Or.inl rfl
  | abit s j =>
    rw [ht] at hd
    simp only [Dom] at hd
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨mk (.sym s) (co x) hd.2,
      (rel_bitOf _ _).mpr ⟨?_, rfl⟩⟩)))
    show bitOfB (tg x) (.sym s) = true
    rw [ht]; simp [bitOfB]
  | rule k => exact Or.inr (Or.inl rfl)
  | node k s i => exact Or.inr (Or.inr (Or.inl rfl))
  | mark k s i u =>
    rw [ht] at hd
    simp only [Dom] at hd
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨mk (.node k s i) ![co x 0, co x 1, m] ⟨hd.1, hm⟩,
      ?_⟩)))
    refine (rel_markOf _ _).mpr ⟨?_, rfl, rfl⟩
    show markOfB (tg x) (.node k s i) = true
    rw [ht]; simp [markOfB]
  | vbit k s i =>
    rw [ht] at hd
    simp only [Dom] at hd
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨mk (.node k s i) (co x) ⟨hd.1, hd.2.1⟩, ?_⟩)))
    refine (rel_bitOf _ _).mpr ⟨?_, rfl⟩
    show bitOfB (tg x) (.node k s i) = true
    rw [ht]; simp [bitOfB]

theorem wf_one_bit (x : B A) (h : TRWOne x) : ∃ o, TRWBitOf x o := by
  rw [rel_one] at h
  rcases wf_kind hG x with h' | h' | h' | h' | ⟨n, h'⟩
  · rw [rel_sym] at h'; cases hx : tg x <;> simp_all [Tag.symB, Tag.oneB]
  · rw [rel_rule] at h'; cases hx : tg x <;> simp_all [Tag.ruleB, Tag.oneB]
  · rw [rel_node] at h'; cases hx : tg x <;> simp_all [Tag.nodeB, Tag.oneB]
  · exact h'
  · rw [rel_markOf] at h'
    obtain ⟨k, s, i, u, hx, _⟩ := markOfB_cases h'.1
    rw [hx] at h; simp [Tag.oneB] at h

theorem wf_bitOf_owner (b o : B A) (h : TRWBitOf b o) : TRWSym o ∨ TRWIsVar o := by
  rw [rel_bitOf] at h
  rcases bitOfB_cases h.1 with ⟨s, j, _, ho⟩ | ⟨k, s, i, hb, ho⟩
  · exact Or.inl ((rel_sym _).mpr (by rw [ho]; rfl))
  · right
    rw [rel_isVar, ho]
    have hd := dom_of b
    rw [hb] at hd
    exact hd.2.2

theorem wf_markOf_owner (m n : B A) (h : TRWMarkOf m n) : TRWNode n ∧ ¬ TRWIsVar n := by
  rw [rel_markOf] at h
  obtain ⟨k, s, i, u, hm, hn⟩ := markOfB_cases h.1
  refine ⟨(rel_node _).mpr (by rw [hn]; rfl), ?_⟩
  rw [rel_isVar, hn]
  have hd := dom_of m
  rw [hm] at hd
  obtain ⟨_, _, hd⟩ := hd
  simp only [Tag.isVarB]
  rw [← labelOf]
  revert hd
  cases labelOf k s i with
  | none => simp
  | some lab => cases lab <;> simp [MarkLt]

theorem wf_child_typed (p c : B A) (h : TRWChild p c) :
    (TRWNode p ∧ ¬ TRWIsVar p) ∧ TRWNode c ∧ TRWLe p c ∧ p ≠ c := by
  rw [rel_child] at h
  rw [rel_node, rel_node, rel_isVar]
  cases ht : tg p <;> cases ht' : tg c <;> rw [ht, ht'] at h <;> simp only [ChildS] at h
  rename_i k s i k' s' i'
  obtain ⟨⟨rfl, rfl⟩, h0, hT⟩ := h
  obtain ⟨hnv, _, hord⟩ := childT_static hT
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · simp only [Tag.isVarB]
    revert hnv
    cases (tmpl k s).label? i with
    | none => simp
    | some lab => cases lab <;> simp
  · rcases hord with hlt | ⟨rfl, rfl, b, hn⟩
    · exact lt_of_rank hG (by rw [ht, ht']; simp only [Tag.rank]; omega)
    · refine ⟨(le_iff hG _ _).mpr (Or.inr ⟨ht.trans ht'.symm, Or.inr ⟨h0, Or.inl hn.1⟩⟩), ?_⟩
      intro e
      have := congrArg (fun x : B A => co x 1) e
      exact hn.1.2 this

theorem wf_bitOf_fun (b o o' : B A) (h : TRWBitOf b o) (h' : TRWBitOf b o') : o = o' := by
  rw [rel_bitOf] at h h'
  refine ext' ?_ (h.2.symm.trans h'.2)
  rcases bitOfB_cases h.1 with ⟨s, j, hb, ho⟩ | ⟨k, s, i, hb, ho⟩ <;>
    rcases bitOfB_cases h'.1 with ⟨s', j', hb', ho'⟩ | ⟨k', s', i', hb', ho'⟩ <;>
    rw [hb] at hb' <;> simp at hb'
  · rw [ho, ho', hb'.1]
  · rw [ho, ho', hb'.1, hb'.2.1, hb'.2.2]

theorem wf_markOf_fun (m n n' : B A) (h : TRWMarkOf m n) (h' : TRWMarkOf m n') : n = n' := by
  rw [rel_markOf] at h h'
  obtain ⟨k, s, i, u, hm, hn⟩ := markOfB_cases h.1
  obtain ⟨k', s', i', u', hm', hn'⟩ := markOfB_cases h'.1
  rw [hm] at hm'
  simp only [Tag.mark.injEq] at hm'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm'
  have d1 := dom_of n
  have d2 := dom_of n'
  rw [hn] at d1
  rw [hn'] at d2
  refine ext' (hn.trans hn'.symm) ?_
  funext j
  fin_cases j
  · exact h.2.1.symm.trans h'.2.1
  · exact h.2.2.symm.trans h'.2.2
  · exact isMin_eq d1.2 d2.2

theorem wf_root_unique (side : Bool) (r : B A) (hr : TRWRule r) :
    ∃ n, (rootB side (tg r) (tg n) = true ∧ co r 0 = co n 0) ∧
      ∀ m, (rootB side (tg r) (tg m) = true ∧ co r 0 = co m 0) → m = n := by
  have hd := dom_of r
  rw [rel_rule] at hr
  obtain ⟨k, ht⟩ : ∃ k, tg r = .rule k := by
    cases h : tg r <;> rw [h] at hr <;> simp_all [Tag.ruleB]
  rw [ht] at hd
  obtain ⟨s', hs'⟩ := root_label k side
  have hn : Dom (.node k side .root) (co r) := ⟨nodeDom_of_lab hs' hd.1 hd.2.1, hd.2.2⟩
  refine ⟨mk _ (co r) hn, ⟨?_, rfl⟩, ?_⟩
  · show rootB side (tg r) (.node k side .root) = true
    rw [ht]; simp [rootB]
  rintro m ⟨hm, hm0⟩
  obtain ⟨k', hk, htm⟩ := rootB_cases hm
  rw [ht] at hk
  simp only [Tag.rule.injEq] at hk
  subst hk
  have dm := dom_of m
  rw [htm] at dm
  obtain ⟨lab, hl, _, hld⟩ := nodeDom_lab dm.1
  rw [hs'] at hl
  cases hl
  refine ext' htm ?_
  funext j
  fin_cases j
  · exact hm0.symm
  · exact isMin_eq hld hd.2.1
  · exact isMin_eq dm.2 hd.2.2

theorem leaf_labDom (l : Leaf) (d p : A) : LabDom l.label d p ↔ IsMin p := by
  cases l <;> rfl

theorem wf_node_attached (n : B A) (hn : TRWNode n) :
    ∃ x, TRWLhs x n ∨ TRWRhs x n ∨ TRWChild x n := by
  rw [rel_node] at hn
  obtain ⟨k, s, i, ht⟩ : ∃ k s i, tg n = .node k s i := by
    cases h : tg n <;> rw [h] at hn <;> simp_all [Tag.nodeB]
  have hd := dom_of n
  rw [ht] at hd
  obtain ⟨lab, hl, hrk, hld⟩ := nodeDom_lab hd.1
  set w := co n with hw
  obtain ⟨m, hm⟩ := exists_isMin hG (w 0)
  by_cases hi : i = .root
  · subst hi
    obtain ⟨s', hs'⟩ := root_label k s
    rw [hs'] at hl
    cases hl
    refine ⟨mk (.rule k) w ⟨hrk, hld, hd.2⟩, ?_⟩
    cases s
    · refine Or.inl ((rel_lhs _ _).mpr ⟨?_, rfl⟩)
      show rootB false (.rule k) (tg n) = true
      rw [ht]; simp [rootB]
    · refine Or.inr (Or.inl ((rel_rhs _ _).mpr ⟨?_, rfl⟩))
      show rootB true (.rule k) (tg n) = true
      rw [ht]; simp [rootB]
  · have par : ∀ ip pp lab', (tmpl k s).label? ip = some lab' → LabDom lab' (w 0) pp →
        ChildT (tmpl k s) ip i (w 0) pp (w 1) → ∃ x, TRWLhs x n ∨ TRWRhs x n ∨ TRWChild x n := by
      intro ip pp lab' hl' hld' hc
      refine ⟨mk (.node k s ip) ![w 0, pp, w 2] ⟨nodeDom_of_lab hl' hrk hld', hd.2⟩,
        Or.inr (Or.inr ((rel_child _ _).mpr ?_))⟩
      rw [ht]
      exact ⟨⟨rfl, rfl⟩, rfl, hc⟩
    have hl' : (tmpl k s).label? i = some lab := hl
    generalize tmpl k s = T at par hl'
    cases T <;> cases i <;> simp only [Tmpl.label?, reduceCtorEq, Option.some.injEq] at hl' hi
    all_goals subst hl'
    · exact absurd trivial hi
    · exact par .root (w 1) _ rfl ((leaf_labDom hG _ _ _).mp hld) (by simp [ChildT])
    · exact par .root (w 1) _ rfl ((leaf_labDom hG _ _ _).mp hld) (by simp [ChildT])
    · exact absurd trivial hi
    · exact absurd trivial hi
    · exact par .root (w 1) _ rfl hld (by simp [ChildT])
    · exact absurd trivial hi
    · exact par .root (w 1) _ rfl hld (by simp [ChildT])
    · exact par .c1 (w 1) _ rfl hld (by simp [ChildT])
    · rename_i h b
      by_cases hf : First b (w 0) (w 1)
      · exact par .root m _ rfl hm hf
      · obtain ⟨q, hq, hmax⟩ := exists_max_ord hG
          (fun q => Used b (w 0) q ∧ Ord q (w 1) ∧ q ≠ w 1) (by
            simp only [First, not_forall] at hf
            obtain ⟨q, hu, hno⟩ := hf
            refine ⟨q, hu, (ord_total' hG _ _).resolve_left hno, ?_⟩
            rintro rfl
            exact hno (ord_refl' hG _))
        refine par .wc q _ rfl hq.1 ⟨⟨hq.2.1, hq.2.2⟩, ?_⟩
        intro r hr
        rcases ord_total' hG r (w 1) with h1 | h1
        · by_cases e : r = w 1
          · rw [e]; exact Or.inr (ord_refl' hG _)
          · exact Or.inl (hmax r ⟨hr, h1, e⟩)
        · exact Or.inr h1
    · rename_i h b
      by_cases hno : NoPos b (w 0)
      · exact par .root (w 1) _ rfl hld hno
      · simp only [NoPos, not_forall, not_not] at hno
        obtain ⟨q, hq, hmax⟩ := exists_max_ord hG (fun q => Used b (w 0) q) hno
        exact par .wc q _ rfl hq hmax

/-- What an attachment of a node says. -/
theorem att_cases {x n : B A} (h : TRWLhs x n ∨ TRWRhs x n ∨ TRWChild x n) :
    (∃ k s, tg x = .rule k ∧ tg n = .node k s .root ∧ co x = co n) ∨
    (∃ k s i j, tg x = .node k s i ∧ tg n = .node k s j ∧ co x 0 = co n 0 ∧ IsMin (co x 2) ∧
      ChildT (tmpl k s) i j (co n 0) (co x 1) (co n 1) ∧ TLabDom (tmpl k s) i (co x 0) (co x 1)) := by
  have root_case : ∀ side, rootB side (tg x) (tg n) = true → co x 0 = co n 0 →
      ∃ k s, tg x = .rule k ∧ tg n = .node k s .root ∧ co x = co n := by
    intro side hr h0
    obtain ⟨k, hx, hn⟩ := rootB_cases hr
    refine ⟨k, side, hx, hn, ?_⟩
    have dx := dom_of x
    have dn := dom_of n
    rw [hx] at dx
    rw [hn] at dn
    obtain ⟨s', hs'⟩ := root_label k side
    obtain ⟨lab, hl, _, hld⟩ := nodeDom_lab dn.1
    rw [hs'] at hl
    cases hl
    funext j
    fin_cases j
    · exact h0
    · exact isMin_eq dx.2.1 hld
    · exact isMin_eq dx.2.2 dn.2
  rcases h with h | h | h
  · rw [rel_lhs] at h; exact Or.inl (root_case false h.1 h.2)
  · rw [rel_rhs] at h; exact Or.inl (root_case true h.1 h.2)
  · rw [rel_child] at h
    right
    cases hx : tg x <;> cases hn : tg n <;> rw [hx, hn] at h <;> simp only [ChildS] at h
    rename_i k s i k' s' i'
    obtain ⟨⟨rfl, rfl⟩, h0, hT⟩ := h
    have dx := dom_of x
    rw [hx] at dx
    obtain ⟨lab, hl, _, hld⟩ := nodeDom_lab dx.1
    refine ⟨k, s, i, i', rfl, rfl, h0, dx.2, h0 ▸ hT, ?_⟩
    unfold TLabDom
    rw [← labelOf, hl]
    exact hld

theorem wf_attach_unique (n x y : B A) (hx : TRWLhs x n ∨ TRWRhs x n ∨ TRWChild x n)
    (hy : TRWLhs y n ∨ TRWRhs y n ∨ TRWChild y n) : x = y := by
  rcases att_cases hG hx with ⟨k, s, hx1, hn, hx2⟩ | ⟨k, s, i, j, hx1, hn, hx0, hx2, hxT, hxl⟩ <;>
    rcases att_cases hG hy with ⟨k', s', hy1, hn', hy2⟩ |
      ⟨k', s', i', j', hy1, hn', hy0, hy2, hyT, hyl⟩ <;>
    rw [hn] at hn' <;> simp only [Tag.node.injEq] at hn'
  · obtain ⟨rfl, rfl, -⟩ := hn'
    exact ext' (hx1.trans hy1.symm) (hx2.trans hy2.symm)
  · obtain ⟨rfl, rfl, rfl⟩ := hn'
    exact absurd hyT childT_not_root
  · obtain ⟨rfl, rfl, rfl⟩ := hn'
    exact absurd hxT childT_not_root
  · obtain ⟨rfl, rfl, rfl⟩ := hn'
    rw [hx0] at hxl
    rw [hy0] at hyl
    obtain ⟨rfl, h1⟩ := childT_parent_unique hG hxT hyT hxl hyl
    refine ext' (hx1.trans hy1.symm) ?_
    funext c
    fin_cases c
    · exact hx0.trans hy0.symm
    · exact h1
    · exact isMin_eq hx2 hy2

theorem wf_has_bit (o : B A) (h : TRWSym o ∨ TRWIsVar o) : ∃ b, TRWBitOf b o := by
  rw [rel_sym, rel_isVar] at h
  have hd := dom_of o
  rcases h with h | h
  · obtain ⟨s, ht⟩ : ∃ s, tg o = .sym s := by
      cases e : tg o <;> rw [e] at h <;> simp_all [Tag.symB]
    rw [ht] at hd
    refine ⟨mk (.abit s false) (co o) ⟨Or.inl rfl, hd⟩, (rel_bitOf _ _).mpr ⟨?_, rfl⟩⟩
    show bitOfB (.abit s false) (tg o) = true
    rw [ht]; simp [bitOfB]
  · obtain ⟨k, s, i, ht⟩ : ∃ k s i, tg o = .node k s i := by
      cases e : tg o <;> rw [e] at h <;> simp_all [Tag.isVarB]
    rw [ht] at hd h
    refine ⟨mk (.vbit k s i) (co o) ⟨hd.1, hd.2, h⟩, (rel_bitOf _ _).mpr ⟨?_, rfl⟩⟩
    show bitOfB (.vbit k s i) (tg o) = true
    rw [ht]; simp [bitOfB]

theorem wf_leading_one (b o : B A) (h : TRWBitOf b o) (hmax : ∀ c, TRWBitOf c o → TRWLe c b)
    (hc : ∃ c, TRWBitOf c o ∧ c ≠ b) : TRWOne b := by
  obtain ⟨c, hc, hne⟩ := hc
  have hmax' := hmax c hc
  rw [rel_bitOf] at h hc
  rw [rel_one]
  rcases bitOfB_cases h.1 with ⟨s, j, hb, ho⟩ | ⟨k, s, i, hb, ho⟩
  · rw [ho] at hc
    obtain ⟨j', hc'⟩ := bitOfB_sym hc.1
    have hco : co c = co b := hc.2.trans h.2.symm
    cases j <;> cases j'
    · exact absurd (ext' (hc'.trans hb.symm) hco) hne
    · rw [le_iff hG, hb, hc'] at hmax'
      simp [Tag.rank, bidx] at hmax'
    · have hd := dom_of b
      rw [hb] at hd
      rw [hb]
      rcases hd.1 with h1 | rfl | rfl
      · exact absurd h1 (by decide)
      · rfl
      · rfl
    · have hd := dom_of b
      rw [hb] at hd
      rw [hb]
      rcases hd.1 with h1 | rfl | rfl
      · exact absurd h1 (by decide)
      · rfl
      · rfl
  · rw [ho] at hc
    have hc' := bitOfB_node hc.1
    exact absurd (ext' (hc'.trans hb.symm) (hc.2.trans h.2.symm)) hne

theorem isWF : Spec.IsWF (B A) where
  le_refl := wf_le_refl hG
  le_antisymm := wf_le_antisymm hG
  le_trans := wf_le_trans hG
  le_total := wf_le_total hG
  kind := wf_kind hG
  sym_excl x h := by
    rw [rel_sym] at h; rw [rel_rule, rel_node]
    cases e : tg x <;> rw [e] at h <;> simp_all [Tag.symB, Tag.ruleB, Tag.nodeB]
  rule_excl x h := by
    rw [rel_rule] at h; rw [rel_node]
    cases e : tg x <;> rw [e] at h <;> simp_all [Tag.ruleB, Tag.nodeB]
  bit_excl b o h := by
    rw [rel_bitOf] at h; rw [rel_sym, rel_rule, rel_node]
    rcases bitOfB_cases h.1 with ⟨s, j, hb, _⟩ | ⟨k, s, i, hb, _⟩ <;> rw [hb] <;> simp [Tag.symB, Tag.ruleB, Tag.nodeB]
  mark_excl m n h := by
    rw [rel_markOf] at h; rw [rel_sym, rel_rule, rel_node]
    obtain ⟨k, s, i, u, hm, _⟩ := markOfB_cases h.1
    rw [hm]; simp [Tag.symB, Tag.ruleB, Tag.nodeB]
  bit_mark_excl b o m n h h' := by
    rw [rel_bitOf] at h; rw [rel_markOf] at h'
    obtain ⟨k, s, i, u, hm, _⟩ := markOfB_cases h'.1
    intro e
    subst e
    rcases bitOfB_cases h.1 with ⟨s, j, hb, _⟩ | ⟨k, s, i, hb, _⟩ <;> rw [hb] at hm <;> simp at hm
  isVar_node x h := by
    rw [rel_isVar] at h; rw [rel_node]
    cases e : tg x <;> rw [e] at h <;> simp_all [Tag.isVarB, Tag.nodeB]
  one_bit := wf_one_bit hG
  bitOf_owner := wf_bitOf_owner hG
  markOf_owner := wf_markOf_owner hG
  lhs_typed r n h := by
    rw [rel_lhs] at h; rw [rel_rule, rel_node]
    obtain ⟨k, hr, hn⟩ := rootB_cases h.1
    rw [hr, hn]; simp [Tag.ruleB, Tag.nodeB]
  rhs_typed r n h := by
    rw [rel_rhs] at h; rw [rel_rule, rel_node]
    obtain ⟨k, hr, hn⟩ := rootB_cases h.1
    rw [hr, hn]; simp [Tag.ruleB, Tag.nodeB]
  child_typed := wf_child_typed hG
  bitOf_fun := wf_bitOf_fun hG
  markOf_fun := wf_markOf_fun hG
  lhs_unique r hr := by
    obtain ⟨n, hn, hu⟩ := wf_root_unique hG false r hr
    exact ⟨n, (rel_lhs _ _).mpr hn, fun m hm => hu m ((rel_lhs _ _).mp hm)⟩
  rhs_unique r hr := by
    obtain ⟨n, hn, hu⟩ := wf_root_unique hG true r hr
    exact ⟨n, (rel_rhs _ _).mpr hn, fun m hm => hu m ((rel_rhs _ _).mp hm)⟩
  node_attached := wf_node_attached hG
  attach_unique := wf_attach_unique hG
  lhs_rhs_excl x n h := by
    rw [rel_lhs, rel_rhs] at h
    obtain ⟨k, _, hn⟩ := rootB_cases h.1.1
    obtain ⟨k', _, hn'⟩ := rootB_cases h.2.1
    rw [hn] at hn'
    simp at hn'
  has_bit := wf_has_bit hG
  leading_one := wf_leading_one hG

end Struct

end Red
