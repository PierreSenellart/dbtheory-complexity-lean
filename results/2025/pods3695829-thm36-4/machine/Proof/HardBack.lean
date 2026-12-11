import Proof.HardBasic

/-! # From an unambiguous proof tree to a Hamiltonian cycle -/

namespace Proof.Hard
open Problem Problem.PTree Cslib.Complexity

theorem three_of_map {cs : List Problem.PTree} {l1 l2 l3 : Fact}
    (h : (cs.map label).Perm [l1, l2, l3]) :
    ∃ c1 c2 c3 : Problem.PTree, cs.Perm [c1, c2, c3] ∧ c1.label = l1 ∧ c2.label = l2 ∧ c3.label = l3 := by
  obtain ⟨cs', hp, hm⟩ := exists_perm_map label _ cs h
  have hlen : cs'.length = 3 := by simpa using congrArg List.length hm
  obtain ⟨c1, c2, c3, rfl⟩ := List.length_eq_three.1 hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hm
  exact ⟨c1, c2, c3, hp, hm.1, hm.2.1, hm.2.2.1⟩

/-- The two ways a `Path` fact is derived. -/
theorem path_node {G : Graph} {S : Problem.PTree} (h : LocalOK prog (reduce G).db S) {y : ℕ}
    (hl : S.label = ⟨0, [y]⟩) :
    ∃ x a b c z : ℕ, ∃ cE cP cN : Problem.PTree, S.children.Perm [cE, cP, cN] ∧
      cE.label = ⟨1, [x, y, a, b, c]⟩ ∧ cN.label = ⟨2, [x]⟩ ∧
      (cP.label = ⟨0, [x]⟩ ∨ cP.label = ⟨3, [z]⟩) := by
  have hne := children_ne_nil_of_pred h (by rw [hl]; simp)
  obtain ⟨r, hr, f, hlab, hperm⟩ := h.2.2 hne
  rw [hl] at hlab
  simp only [rules_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp only [σ1, Atom.ground, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq,
      and_true, true_and] at hlab hperm
    obtain ⟨c1, c2, c3, hp, h1, h2, h3⟩ := three_of_map hperm
    refine ⟨f 0, f 2, f 3, f 4, 0, c1, c2, c3, hp, by rw [h1, hlab], h3, Or.inl h2⟩
  · simp only [σ2, Atom.ground, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq,
      and_true, true_and] at hlab hperm
    obtain ⟨c1, c2, c3, hp, h1, h2, h3⟩ := three_of_map hperm
    refine ⟨f 0, f 2, f 3, f 5, f 5, c1, c2, c3, hp, by rw [h1, hlab], h3, Or.inr h2⟩
  all_goals simp [σ3, σ4, σ5, Atom.ground] at hlab

/-- The `MarkedE` part of a proof tree has no `N` leaves. -/
theorem marked_noN {G : Graph} : ∀ (n : ℕ) (S : Problem.PTree), Proof.PTree.size S ≤ n →
    (∀ S', IsSubtree S S' → LocalOK prog (reduce G).db S') → S.label.pred = 3 →
    ∀ v, S.leafCount ⟨2, [v]⟩ = 0
  | 0, S, hs, _, _, _ => absurd hs (by have := Proof.PTree.size_pos S; omega)
  | n + 1, S, hs, hpt, hp, v => by
    have hloc := hpt S (IsSubtree.refl S)
    have hne := children_ne_nil_of_pred hloc (Or.inr hp)
    obtain ⟨r, hr, f, hlab, hperm⟩ := hloc.2.2 hne
    rw [node_eq S, Proof.PTree.leafCount_node_of_ne hne]
    apply List.sum_eq_zero
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
    have hcsub : IsSubtree S c := by
      rw [node_eq S]; exact IsSubtree.child _ _ c c hc (IsSubtree.refl c)
    have hcs : Proof.PTree.size c ≤ n := by
      have := Proof.PTree.size_lt_of_mem (a := S.label) hc
      rw [← node_eq S] at this; omega
    have hcpt : ∀ S', IsSubtree c S' → LocalOK prog (reduce G).db S' :=
      fun S' h' => hpt S' (Proof.PTree.isSubtree_trans hcsub h')
    have hcl : c.label ∈ r.body.map (Atom.ground f) := hperm.subset (List.mem_map_of_mem hc)
    have hpred : c.label.pred = 1 ∨ c.label.pred = 3 ∨ c.label.pred = 4 := by
      rw [hlab] at hp
      obtain ⟨a, ha, hca⟩ := List.mem_map.1 hcl
      rw [← hca]
      simp only [rules_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [σ1, σ2, σ3, σ4, σ5, Atom.ground] at hp ha ⊢ <;> rcases ha with rfl | rfl | rfl <;>
        simp
    rcases hpred with h1 | h3 | h4
    · have := children_nil_of_pred (hcpt c (IsSubtree.refl c)) (by omega)
      rw [node_eq c, this, Proof.PTree.leafCount_node_nil]
      have : (⟨2, [v]⟩ : Fact) ≠ c.label := fun h' => by rw [← h'] at h1; simp at h1
      simp [this]
    · exact marked_noN n c hcs hcpt h3 v
    · have := children_nil_of_pred (hcpt c (IsSubtree.refl c)) (by omega)
      rw [node_eq c, this, Proof.PTree.leafCount_node_nil]
      have : (⟨2, [v]⟩ : Fact) ≠ c.label := fun h' => by rw [← h'] at h4; simp at h4
      simp [this]

theorem leaf_leafCount {G : Graph} {c : Problem.PTree} (h : LocalOK prog (reduce G).db c)
    (hp : c.label.pred ≠ 0 ∧ c.label.pred ≠ 3) (α : Fact) :
    c.leafCount α = if α = c.label then 1 else 0 := by
  rw [node_eq c, children_nil_of_pred h hp, Proof.PTree.leafCount_node_nil]
  rfl

section Spine
variable {G : Graph} {T : Problem.PTree}
  (hpt : ∀ S, IsSubtree T S → LocalOK prog (reduce G).db S)
  (hun : ∀ S₁ S₂, IsSubtree T S₁ → IsSubtree T S₂ → S₁.label = S₂.label → Iso S₁ S₂)
include hpt hun

theorem spine : ∀ (n : ℕ) (S : Problem.PTree), IsSubtree T S → Proof.PTree.size S ≤ n →
    ∀ y, S.label = ⟨0, [y]⟩ → ∃ xs : List ℕ, xs ≠ [] ∧
      List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) ∧
      (∀ v, S.leafCount ⟨2, [v]⟩ = xs.count v) ∧ (y :: xs.dropLast).Nodup ∧
      ∀ z ∈ xs.dropLast, ∃ S', IsSubtree S S' ∧ Proof.PTree.size S' < Proof.PTree.size S ∧
        S'.label = ⟨0, [z]⟩
  | 0, S, _, hs, _, _ => absurd hs (by have := Proof.PTree.size_pos S; omega)
  | n + 1, S, hS, hs, y, hl => by
    have hloc := hpt S hS
    obtain ⟨x, a, b, c, z, cE, cP, cN, hperm, hE, hN, hP⟩ := path_node hloc hl
    have hmem : ∀ d ∈ [cE, cP, cN], d ∈ S.children := fun d hd => hperm.symm.subset hd
    have hsub : ∀ d ∈ [cE, cP, cN], IsSubtree S d := fun d hd => by
      rw [node_eq S]; exact IsSubtree.child _ _ d d (hmem d hd) (IsSubtree.refl d)
    have hsize : ∀ d ∈ [cE, cP, cN], Proof.PTree.size d < Proof.PTree.size S := fun d hd => by
      have := Proof.PTree.size_lt_of_mem (a := S.label) (hmem d hd)
      rwa [← node_eq S] at this
    have hTsub : ∀ d ∈ [cE, cP, cN], IsSubtree T d := fun d hd =>
      Proof.PTree.isSubtree_trans hS (hsub d hd)
    have hne : S.children ≠ [] := fun h' => by simpa [h'] using hmem cE (by simp)
    have hsum : ∀ α, S.leafCount α = cE.leafCount α + cP.leafCount α + cN.leafCount α := by
      intro α
      rw [node_eq S, Proof.PTree.leafCount_node_of_ne hne, (hperm.map _).sum_eq]
      simp [Nat.add_assoc]
    -- the edge
    have hlocE := hpt cE (hTsub cE (by simp))
    have hEdb : cE.label ∈ (reduce G).db :=
      hlocE.2.1 (children_nil_of_pred hlocE (by rw [hE]; simp))
    rw [hE] at hEdb
    have hedge : (x, y) ∈ G.edges := E_mem_db hEdb
    have hcE : ∀ v, cE.leafCount ⟨2, [v]⟩ = 0 := fun v => by
      rw [leaf_leafCount hlocE (by rw [hE]; simp)]; simp [hE]
    have hlocN := hpt cN (hTsub cN (by simp))
    have hcN : ∀ v, cN.leafCount ⟨2, [v]⟩ = if v = x then 1 else 0 := fun v => by
      rw [leaf_leafCount hlocN (by rw [hN]; simp), hN]; simp
    rcases hP with hP | hP
    · -- recursive rule σ₁
      obtain ⟨xs, hxs, hch, hcnt, hnd, hdl⟩ := spine n cP (hTsub cP (by simp))
        (by have := hsize cP (by simp); omega) x hP
      have hprop : ∀ z ∈ x :: xs.dropLast, ∃ S', IsSubtree S S' ∧
          Proof.PTree.size S' < Proof.PTree.size S ∧ S'.label = ⟨0, [z]⟩ := by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨cP, hsub cP (by simp), hsize cP (by simp), hP⟩
        · obtain ⟨S', h1, h2, h3⟩ := hdl w hw
          exact ⟨S', Proof.PTree.isSubtree_trans (hsub cP (by simp)) h1,
            h2.trans (hsize cP (by simp)), h3⟩
      have hdrop : (x :: xs).dropLast = x :: xs.dropLast := List.dropLast_cons_of_ne_nil hxs
      refine ⟨x :: xs, by simp, List.isChain_cons_cons.2 ⟨hedge, hch⟩, fun v => ?_, ?_, ?_⟩
      · rw [hsum, hcE, hcnt, hcN, List.count_cons]
        by_cases hv : v = x
        · subst hv; simp
        · simp [hv, Ne.symm hv]
      · rw [hdrop, List.nodup_cons]
        refine ⟨fun hy => ?_, hnd⟩
        obtain ⟨S', h1, h2, h3⟩ := hprop y hy
        have hiso := hun S S' hS (Proof.PTree.isSubtree_trans hS h1) (by rw [hl, h3])
        have := Proof.PTree.Iso.size_eq hiso
        omega
      · rw [hdrop]; exact hprop
    · -- exit rule σ₂
      have hlocP := hpt cP (hTsub cP (by simp))
      have hcP : ∀ v, cP.leafCount ⟨2, [v]⟩ = 0 := fun v =>
        marked_noN _ cP le_rfl (fun S' h' => hpt S' (Proof.PTree.isSubtree_trans
          (hTsub cP (by simp)) h')) (by rw [hP]) v
      refine ⟨[x], by simp, List.isChain_cons_cons.2 ⟨hedge, List.isChain_singleton x⟩,
        fun v => ?_, by simp, by simp⟩
      rw [hsum, hcE, hcP, hcN]
      by_cases hv : v = x
      · subst hv; simp
      · simp [hv, Ne.symm hv]

end Spine

theorem N_count {G : Graph} {T : Problem.PTree} (hbag : BagSupportEq T (reduce G).bag) (v : ℕ) :
    T.leafCount ⟨2, [v]⟩ = if v ∈ G.vertices then 1 else 0 := by
  by_cases hv : v ∈ G.vertices
  · simp only [hv, ite_true]
    have : ((⟨2, [v]⟩ : Fact), 1) ∈ (reduce G).bag := by
      rw [mem_bag, mem_bagRaw]; exact Or.inr (Or.inl ⟨v, hv, rfl, rfl⟩)
    exact hbag.1 _ this
  · simp only [hv, ite_false]
    by_contra hne
    obtain ⟨k, hk⟩ := hbag.2 _ hne
    rw [mem_bag, mem_bagRaw] at hk
    rcases hk with ⟨h, -⟩ | ⟨w, hw, h, -⟩ | ⟨j, hj, h, -⟩
    · simp [raw] at h
    · simp only [raw, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact hv (h ▸ hw)
    · simp [raw, eFact] at h

theorem ham_of_yes (G : Graph) (c : Case) (h : IsYes (param c) (reduce G)) : G ∈ DirHamCycle := by
  obtain ⟨-, T, ⟨⟨hroot, hpt⟩, hun⟩, hbag⟩ := h
  obtain ⟨xs, hxs, hch, hcnt, hnd, -⟩ := spine hpt hun _ T (IsSubtree.refl T) le_rfl (vstar G) hroot
  have hc : ∀ v, xs.count v = if v ∈ G.vertices then 1 else 0 := fun v => by
    rw [← hcnt, N_count hbag]
  have hxnd : xs.Nodup := List.nodup_iff_count_le_one.2 fun v => by rw [hc]; split <;> omega
  have hxmem : ∀ v, v ∈ xs ↔ v ∈ G.vertices := fun v => by
    rw [← List.count_pos_iff, hc]; split <;> simp_all
  -- the start vertex is a vertex
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil xs hxs
  have hV : G.vertices ≠ [] := List.ne_nil_of_mem ((hxmem v0).1 hv0)
  have hw : vstar G ∈ G.vertices := by
    unfold vstar
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hV
    rw [hal]; simp
  set w := vstar G
  have hsplit := List.dropLast_append_getLast hxs
  have hwx : w ∈ xs := (hxmem w).2 hw
  have hwl : xs.getLast hxs = w := by
    have hnot : w ∉ xs.dropLast := (List.nodup_cons.1 hnd).1
    rw [← hsplit] at hwx
    rcases List.mem_append.1 hwx with h' | h'
    · exact absurd h' hnot
    · simpa [eq_comm] using h'
  rw [hwl] at hsplit
  refine ⟨w :: xs.dropLast.reverse, ?_, fun v => ?_, by simp, ?_⟩
  · exact List.nodup_cons.2 ⟨by simpa using (List.nodup_cons.1 hnd).1,
      List.nodup_reverse.2 (List.nodup_cons.1 hnd).2⟩
  · rw [← hxmem, ← hsplit]; simp [or_comm]
  · rw [Cycle.chain_coe_cons]
    have hrev : (w :: xs).reverse = w :: (xs.dropLast.reverse ++ [w]) := by
      conv_lhs => rw [← hsplit]
      simp
    rw [← hrev]
    exact List.isChain_reverse.2 hch

end Proof.Hard
