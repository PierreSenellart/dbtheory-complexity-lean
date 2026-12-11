import Spec

/-!
# Structures that read as a tree

If a structure carries a tree `t` (good, with a root) at an element `r`, every element is a
descendant of `r`, parents are unique, and `lt` only relates siblings, then the structure is
well-formed and is a yes-instance exactly when `ofTree t` is.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

section General

variable {M : Type} [Lang.Structure M]

theorem ReadTree.hasLabel {a : M} {t : T} (h : ReadTree a t) : HasLabel a t.kind t.val := by
  cases h with | mk g hl _ _ _ => exact hl

theorem ReadTree.spec {a : M} {k : Kind} {b : Bool} {cs : List T}
    (h : ReadTree a (.node k b cs)) :
    ∃ g : Fin cs.length → M, (∀ c, ChildR c a ↔ ∃ i, g i = c) ∧
      (∀ i j, i < j ↔ LtR (g i) (g j)) ∧ (∀ i, ReadTree (g i) cs[i]) := by
  cases h with | mk g hl hc ho hr => exact ⟨g, hc, ho, hr⟩

theorem HasLabel.kind_iff {a : M} {k : Kind} {b : Bool} (h : HasLabel a k b) (k' : Kind) :
    KindR k' a ↔ k' = k := h.1 k'

theorem allowed_root (k : Kind) : Allowed k .root = false := by cases k <;> rfl

/-- The hypotheses of the reading lemma. -/
structure TreeHyp (r : M) (t : T) : Prop where
  read : ReadTree r t
  good : Good t
  root : t.kind = .root
  reach : ∀ m, Relation.ReflTransGen (fun a b => ChildR b a) r m
  puniq : ∀ a p p' : M, ChildR a p → ChildR a p' → p = p'
  ltsib : ∀ a b : M, LtR a b → ∃ p, ChildR a p ∧ ChildR b p

variable {r : M} {t : T}

/-- Elements covered by a good subtree. -/
def Cov (r : M) (m : M) : Prop := ∃ s, ReadTree m s ∧ Good s ∧ (s.kind = .root → m = r)

theorem TreeHyp.cov (H : TreeHyp r t) (m : M) : Cov r m := by
  induction H.reach m with
  | refl => exact ⟨t, H.read, H.good, fun _ => rfl⟩
  | tail _ hbc ih =>
    obtain ⟨s, hs, gs, _⟩ := ih
    obtain ⟨k, bb, cs⟩ := s
    obtain ⟨g, hc, _, hr⟩ := hs.spec
    obtain ⟨i, rfl⟩ := (hc _).mp hbc
    refine ⟨cs[i], hr i, gs.child _ (List.getElem_mem _), fun hk => ?_⟩
    have := gs.local.2.1 _ (List.getElem_mem i.2)
    simp only [Fin.getElem_fin] at hk
    rw [hk, allowed_root] at this
    exact absurd this (by simp)

theorem TreeHyp.kind_of (H : TreeHyp r t) {m : M} {k : Kind} (hk : KindR k m) :
    ∃ s, ReadTree m s ∧ Good s ∧ s.kind = k ∧ (k = .root → m = r) := by
  obtain ⟨s, hs, gs, hr⟩ := H.cov m
  have : k = s.kind := (hs.hasLabel.kind_iff k).mp hk
  subst this
  exact ⟨s, hs, gs, rfl, hr⟩

theorem TreeHyp.r_root (H : TreeHyp r t) : KindR .root r := by
  have := (H.read.hasLabel.kind_iff .root).mpr H.root.symm
  exact this

/-- Children of an element and their listing. -/
theorem TreeHyp.child_listing (H : TreeHyp r t) (p : M) :
    ∃ (s : T) (g : Fin s.children.length → M), ReadTree p s ∧ Good s ∧
      (∀ c, ChildR c p ↔ ∃ i, g i = c) ∧ (∀ i j, i < j ↔ LtR (g i) (g j)) ∧
      (∀ i, ReadTree (g i) s.children[i]) ∧ (s.kind = .root → p = r) := by
  obtain ⟨s, hs, gs, hr⟩ := H.cov p
  obtain ⟨k, bb, cs⟩ := s
  obtain ⟨g, hc, ho, hrr⟩ := hs.spec
  exact ⟨.node k bb cs, g, hs, gs, hc, ho, hrr, hr⟩

theorem fin_inj_of_lt {n : ℕ} (g : Fin n → M) (ho : ∀ i j, i < j ↔ LtR (g i) (g j))
    {i j : Fin n} (h : g i = g j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := (ho i j).mp hij
    rw [h] at this
    exact absurd ((ho j j).mpr this) (lt_irrefl _)
  · exact hij
  · have := (ho j i).mp hij
    rw [h] at this
    exact absurd ((ho j j).mpr this) (lt_irrefl _)

theorem TreeHyp.unique_child (H : TreeHyp r t) (k : Kind)
    (hk : ∀ k', Allowed k' k = true → k' = .root)
    (hcount : t.children.countP (fun c => c.kind == k) = 1) :
    ∃ a : M, KindR k a ∧ ∀ b, KindR k b → b = a := by
  have hkr : k ≠ .root := by
    rintro rfl
    have : 0 < t.children.countP (fun c => c.kind == .root) := by omega
    obtain ⟨x, hx, hx'⟩ := List.countP_pos_iff.mp this
    have := H.good.loc.2.1 x hx
    rw [show x.kind = .root by simpa using hx', allowed_root] at this
    exact absurd this (by simp)
  obtain ⟨g, hc, ho, hrr⟩ := (show ReadTree r (.node t.kind t.val t.children) by
    obtain ⟨k, b, cs⟩ := t; exact H.read).spec
  -- every element of kind `k` is a child of the root
  have hchild : ∀ b, KindR k b → ∃ i, g i = b ∧ t.children[i].kind = k := by
    intro b hb
    obtain ⟨s, hs, _, hsk, _⟩ := H.kind_of hb
    rcases (H.reach b).cases_tail with h | ⟨p, _, hp⟩
    · subst h
      obtain ⟨s', hs', _, hs'k, _⟩ := H.kind_of H.r_root
      have := (hs'.hasLabel.kind_iff k).mp hb
      exact absurd (this.trans hs'k) hkr
    · obtain ⟨sp, gp, _, gsp, hcp, _, hrp, hroot⟩ := H.child_listing p
      obtain ⟨i, rfl⟩ := (hcp _).mp hp
      have hik : sp.children[i].kind = k := ((hrp i).hasLabel.kind_iff k).mp hb |>.symm
      have := gsp.loc.2.1 _ (List.getElem_mem i.2)
      simp only [Fin.getElem_fin] at hik
      rw [hik] at this
      have hpr := hroot (hk _ this)
      rw [hpr] at hp
      obtain ⟨i', hi'⟩ := (hc _).mp hp
      refine ⟨i', hi', ?_⟩
      rw [← hi'] at hb
      exact ((hrr i').hasLabel.kind_iff k).mp hb |>.symm
  have : 0 < t.children.countP (fun c => c.kind == k) := by omega
  obtain ⟨x, hx, hx'⟩ := List.countP_pos_iff.mp this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hik : t.children[i].kind = k := by simpa using hx'
  refine ⟨g ⟨i, hi⟩, ((hrr ⟨i, hi⟩).hasLabel.kind_iff _).mpr hik.symm, fun b hb => ?_⟩
  obtain ⟨j, rfl, hj⟩ := hchild b hb
  have := idx_unique (fun c => c.kind == k) t.children hcount.le j i j.2 hi
    (by simpa using hj) (by simpa using hik)
  congr 1
  exact Fin.ext this

theorem TreeHyp.wf (H : TreeHyp r t) : WF M where
  kind_ex a := by
    obtain ⟨s, hs, _, _⟩ := H.cov a
    exact ⟨s.kind, (hs.hasLabel.kind_iff _).mpr rfl⟩
  kind_uniq a k k' hk hk' := by
    obtain ⟨s, hs, _, _⟩ := H.cov a
    rw [(hs.hasLabel.kind_iff _).mp hk, (hs.hasLabel.kind_iff _).mp hk']
  one_bit a ho := by
    obtain ⟨s, hs, gs, _⟩ := H.cov a
    have hv : s.val = true := hs.hasLabel.2.mp ho
    have := gs.loc.1 hv
    exact (hs.hasLabel.kind_iff _).mpr this.symm
  child_ok a p k k' hap hk hk' := by
    obtain ⟨s, g, hs, gs, hc, _, hr, _⟩ := H.child_listing p
    obtain ⟨i, rfl⟩ := (hc a).mp hap
    have e1 : k = s.kind := (hs.hasLabel.kind_iff k).mp hk
    have e2 : k' = s.children[i].kind := ((hr i).hasLabel.kind_iff k').mp hk'
    subst e1 e2
    exact gs.loc.2.1 _ (List.getElem_mem _)
  has_parent a ha := by
    rcases (H.reach a).cases_tail with h | ⟨p, _, hp⟩
    · subst h
      exact absurd H.r_root ha
    · exact ⟨p, hp⟩
  parent_uniq := H.puniq
  unique k hk := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine ⟨r, H.r_root, fun b hb => ?_⟩
      obtain ⟨s, _, _, _, h⟩ := H.kind_of hb
      exact h rfl
    · exact H.unique_child .qry (by intro k' h; cases k' <;> simp_all [Allowed])
        (H.good.loc.2.2.2.2.2 H.root).1
    · exact H.unique_child .cand (by intro k' h; cases k' <;> simp_all [Allowed])
        (H.good.loc.2.2.2.2.2 H.root).2
  lt_sib := H.ltsib
  lt_irrefl a h := by
    obtain ⟨p, hap, _⟩ := H.ltsib a a h
    obtain ⟨s, g, _, _, hc, ho, _, _⟩ := H.child_listing p
    obtain ⟨i, rfl⟩ := (hc _).mp hap
    exact lt_irrefl i ((ho i i).mpr h)
  lt_trans a b c hab hbc := by
    obtain ⟨p, hap, hbp⟩ := H.ltsib a b hab
    obtain ⟨p', hbp', hcp'⟩ := H.ltsib b c hbc
    have := H.puniq _ _ _ hbp hbp'
    subst this
    obtain ⟨s, g, _, _, hc, ho, _, _⟩ := H.child_listing p
    obtain ⟨i, rfl⟩ := (hc _).mp hap
    obtain ⟨j, rfl⟩ := (hc _).mp hbp
    obtain ⟨k, rfl⟩ := (hc _).mp hcp'
    exact (ho _ _).mp (((ho _ _).mpr hab).trans ((ho _ _).mpr hbc))
  lt_total a b p hap hbp := by
    obtain ⟨s, g, _, _, hc, ho, _, _⟩ := H.child_listing p
    obtain ⟨i, rfl⟩ := (hc _).mp hap
    obtain ⟨j, rfl⟩ := (hc _).mp hbp
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl ((ho _ _).mp h))
    · exact Or.inl (congrArg g h)
    · exact Or.inr (Or.inr ((ho _ _).mp h))
  prec a b p k k' hap hbp hk hk' hr := by
    obtain ⟨s, g, _, gs, hc, ho, hrr, _⟩ := H.child_listing p
    obtain ⟨i, rfl⟩ := (hc _).mp hap
    obtain ⟨j, rfl⟩ := (hc _).mp hbp
    have e1 : k = s.children[i].kind := ((hrr i).hasLabel.kind_iff k).mp hk
    have e2 : k' = s.children[j].kind := ((hrr j).hasLabel.kind_iff k').mp hk'
    rw [e1, e2] at hr
    simp only [Fin.getElem_fin] at hr
    refine (ho _ _).mp ?_
    by_contra hij
    rcases (not_lt.mp hij).lt_or_eq with h | h
    · have := List.pairwise_iff_getElem.mp gs.loc.2.2.1 j i j.2 i.2 h
      omega
    · subst h; omega
  has_child k hk a ha := by
    obtain ⟨s, g, hs, gs, hc, _, _, _⟩ := H.child_listing a
    have e : k = s.kind := (hs.hasLabel.kind_iff k).mp ha
    have hne : s.children ≠ [] := gs.loc.2.2.2.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [← e]; exact hk)
    have hpos : 0 < s.children.length := List.length_pos_iff.mpr hne
    exact ⟨g ⟨0, hpos⟩, (hc _).mpr ⟨_, rfl⟩⟩
  msb n b b' hn hb hb' hne hmax := by
    obtain ⟨s, g, hs, gs, hc, ho, hrr, _⟩ := H.child_listing n
    have e : Kind.num = s.kind := (hs.hasLabel.kind_iff _).mp hn
    obtain ⟨i, rfl⟩ := (hc _).mp hb
    obtain ⟨j, rfl⟩ := (hc _).mp hb'
    have hij : i ≠ j := fun h => hne (congrArg g h)
    have h2 : 2 ≤ s.children.length := by
      rcases Nat.lt_or_ge s.children.length 2 with h | h
      · exfalso; apply hij; ext; omega
      · exact h
    have hlast : i.1 = s.children.length - 1 := by
      by_contra hne'
      have hlt : i < ⟨s.children.length - 1, by omega⟩ := by
        rw [Fin.lt_def]; simp only; omega
      exact hmax _ ((hc _).mpr ⟨_, rfl⟩) ((ho _ _).mp hlt)
    have hm := gs.loc.2.2.2.2.1 e.symm h2
    rw [List.getLast?_eq_getElem?, ← hlast] at hm
    simp only [List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq] at hm
    exact ((hrr i).hasLabel.2).mpr hm

theorem TreeHyp.holds_iff (H : TreeHyp r t) (N : Problem.Param) :
    (wellFormed N ⊓ problem N) M ↔ Problem.IsYes N (ofTree t) := by
  have hw : WF M := H.wf
  constructor
  · rintro ⟨_, a, t', h, hk, hy⟩
    have ha : KindR .root a := hk ▸ h.kindR
    obtain ⟨r₀, _, hu⟩ := hw.unique .root (by simp)
    have : a = r := (hu a ha).trans (hu r H.r_root).symm
    subst this
    rwa [H.read.unique t' h]
  · intro hy
    exact ⟨realize_wfSentence'.mpr hw, r, t, H.read, H.root, hy⟩

end General

end Spec
