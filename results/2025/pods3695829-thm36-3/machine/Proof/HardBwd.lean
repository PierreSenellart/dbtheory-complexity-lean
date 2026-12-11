import Proof.HardMain

open Cslib.Complexity Problem

namespace ProofAux

variable {G : Graph}

def children : PTree → List PTree
  | .node _ cs => cs

theorem labelOccurs_self (T : PTree) : LabelOccurs T.label T := by
  cases T; exact .root _

theorem labelOccurs_of_child {T c : PTree} {b : Fact} (hc : c ∈ children T)
    (h : LabelOccurs b c) : LabelOccurs b T := by
  cases T with
  | node a cs => exact .child a cs c hc h

theorem mem_hamProg {σ : Rule} (h : σ ∈ hamQ.program) :
    σ = σ1 ∨ σ = σ2 ∨ σ = σ3 ∨ σ = σ4 ∨ σ = σ5 := by
  simpa [hamQ, hamProg] using h

theorem pred_db {α : Fact} (h : α ∈ DB G) : 2 ≤ α.pred := by
  simp only [DB, List.mem_toFinset] at h
  rcases mem_dbList.1 h with rfl | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩ <;> simp [firstF, nodeF, EF, edgeF]

theorem leaf_of_pred {c : PTree} (hc : IsProofTree hamQ (DB G) c) (hp : 2 ≤ c.label.pred) :
    c = .node c.label [] := by
  cases hc with
  | leaf a _ _ => rfl
  | step a cs σ h _ _ hσ ha _ _ =>
    exfalso
    subst ha
    rcases mem_hamProg hσ with rfl | rfl | rfl | rfl | rfl <;>
      simp [σ1, σ2, σ3, σ4, σ5, Atom.inst] at hp

theorem three_children {cs : List PTree} {l : List Fact} (h : cs.map PTree.label = l)
    (hl : l.length = 3) : ∃ c1 c2 c3, cs = [c1, c2, c3] := by
  have : cs.length = 3 := by rw [← List.length_map (f := PTree.label), h, hl]
  exact List.length_eq_three.1 this

theorem marked_noN {T : PTree} (hT : IsProofTree hamQ (DB G) T) :
    T.label.pred = 1 → ∀ v, T.leaves.count (nodeF v) = 0 := by
  induction hT with
  | leaf a _ _ =>
    intro hp v
    simp only [leaves_nil, List.count_singleton]
    have : a ≠ nodeF v := by intro h; subst h; simp [nodeF] at hp
    simp [this]
  | step a cs σ h _ hcs hσ ha hl hc ih =>
    intro hp v
    have hchild : ∀ c ∈ cs, c.label.pred = 1 ∨ (c.label.pred ≠ 0 ∧ c.label.pred ≠ 1 ∧
        c.label.pred ≠ 3) := by
      intro c hcm
      have hm : c.label ∈ σ.body.map (Atom.inst h) := hl ▸ List.mem_map_of_mem hcm
      have hm' : c.label.pred ∈ σ.body.map Atom.pred := by
        obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hm
        rw [← hbe]; exact List.mem_map_of_mem hb
      subst ha
      rcases mem_hamProg hσ with rfl | rfl | rfl | rfl | rfl <;>
        simp [σ1, σ2, σ3, σ4, σ5, Atom.inst] at hp hm' <;> omega
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hcs
    rw [leaves_cons, ← List.flatMap_cons, List.count_flatMap, List.sum_eq_zero_iff]
    intro n hn
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hn
    obtain ⟨c', hc', rfl⟩ := hn
    rcases hchild c' hc' with h1 | ⟨h0, h1, h3⟩
    · exact ih c' hc' h1 v
    · rw [leaf_of_pred (hc c' hc') (by omega), leaves_nil, List.count_singleton]
      have : c'.label ≠ nodeF v := by intro h; rw [h] at h3; simp [nodeF] at h3
      simp [this]

theorem edge_of_db {x y a b c : ℕ} (h : (⟨2, [x, y, a, b, c]⟩ : Fact) ∈ DB G) :
    (x, y) ∈ G.edges := by
  simp only [DB, List.mem_toFinset] at h
  rcases mem_dbList.1 h with h | ⟨v, _, h⟩ | ⟨i, hi, h⟩
  · simp [firstF] at h
  · simp [nodeF] at h
  · simp only [EF, edgeF, Fact.mk.injEq, List.cons.injEq] at h
    have : (x, y) = G.edges[i] := by
      rw [List.getD_eq_getElem _ _ hi] at h
      exact Prod.ext h.2.1 h.2.2.1
    rw [this]; exact List.getElem_mem hi

theorem beq_nodeF (a v : ℕ) : (nodeF a == nodeF v) = (a == v) := by
  simp [nodeF]

theorem beq_E_nodeF (l : List ℕ) (v : ℕ) : ((⟨2, l⟩ : Fact) == nodeF v) = false := by
  simp [nodeF]

theorem path_spine {T : PTree} (hT : IsProofTree hamQ (DB G) T) : ∀ y, T.label = pathF y →
    ∃ xs : List ℕ, xs ≠ [] ∧ List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) ∧
      (∀ v, T.leaves.count (nodeF v) = xs.count v) ∧
      ∀ x ∈ xs.dropLast, ∃ c ∈ children T, LabelOccurs (pathF x) c := by
  induction hT with
  | leaf a _ ha =>
    intro y hy
    have := pred_db ha
    simp only [label_node] at hy
    subst hy
    simp [pathF] at this
  | step a cs σ h _ hcs hσ ha hl hc ih =>
    intro y hy
    simp only [label_node] at hy
    subst hy
    rcases mem_hamProg hσ with rfl | rfl | rfl | rfl | rfl
    · -- σ1
      have hy1 : h 1 = y := by simp [σ1, Atom.inst, pathF] at ha; omega
      subst hy1
      simp only [σ1, Atom.inst, List.map] at hl
      obtain ⟨c1, c2, c3, rfl⟩ := three_children hl rfl
      simp only [List.map, List.cons.injEq, and_true] at hl
      obtain ⟨hl1, hl2, hl3⟩ := hl
      have hc1 := hc c1 (by simp)
      have hc3 := hc c3 (by simp)
      have e1 := leaf_of_pred hc1 (by simp [hl1])
      have e3 := leaf_of_pred hc3 (by simp [hl3])
      rw [hl1] at e1
      rw [hl3] at e3
      subst e1 e3
      have hE : (h 0, h 1) ∈ G.edges := by
        cases hc1 with
        | leaf _ _ hm => exact edge_of_db hm
        | step _ _ _ _ _ hne => exact absurd rfl hne
      obtain ⟨xs, hne, hch, hcnt, hdesc⟩ := ih c2 (by simp) (h 0) hl2
      refine ⟨h 0 :: xs, by simp, List.isChain_cons_cons.2 ⟨hE, hch⟩, ?_, ?_⟩
      · intro v
        simp only [leaves_cons, List.flatMap_cons, leaves_nil, List.flatMap_nil, List.append_nil,
          List.count_append, hcnt, List.count_cons, List.count_nil, beq_E_nodeF, beq_nodeF]
        simp [nodeF]
      · intro x hx
        rw [List.dropLast_cons_of_ne_nil hne, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨c2, by simp [children], by have e : pathF (h 0) = c2.label := hl2.symm; rw [e]; exact labelOccurs_self c2⟩
        · obtain ⟨c', hc', hocc⟩ := hdesc x hx
          exact ⟨c2, by simp [children], labelOccurs_of_child hc' hocc⟩
    · -- σ2
      have hy1 : h 1 = y := by simp [σ2, Atom.inst, pathF] at ha; omega
      subst hy1
      simp only [σ2, Atom.inst, List.map] at hl
      obtain ⟨c1, c2, c3, rfl⟩ := three_children hl rfl
      simp only [List.map, List.cons.injEq, and_true] at hl
      obtain ⟨hl1, hl2, hl3⟩ := hl
      have hc1 := hc c1 (by simp)
      have hc2 := hc c2 (by simp)
      have hc3 := hc c3 (by simp)
      have e1 := leaf_of_pred hc1 (by simp [hl1])
      have e3 := leaf_of_pred hc3 (by simp [hl3])
      rw [hl1] at e1
      rw [hl3] at e3
      subst e1 e3
      have hE : (h 0, h 1) ∈ G.edges := by
        cases hc1 with
        | leaf _ _ hm => exact edge_of_db hm
        | step _ _ _ _ _ hne => exact absurd rfl hne
      have hN := marked_noN hc2 (by rw [hl2])
      refine ⟨[h 0], by simp, List.isChain_cons_cons.2 ⟨hE, List.isChain_singleton _⟩, ?_, ?_⟩
      · intro v
        simp only [leaves_cons, List.flatMap_cons, leaves_nil, List.flatMap_nil, List.append_nil,
          List.count_append, hN, List.count_cons, List.count_nil, beq_E_nodeF, beq_nodeF]
        simp [nodeF]
      · simp
    all_goals
      exfalso
      simp [σ3, σ4, σ5, Atom.inst, pathF] at ha


theorem mem_of_red_yes (hY : IsYes hamQ (red G)) : G ∈ DirHamCycle := by
  obtain ⟨_, T, hlab, hT, hNR, hbag1, hbag2⟩ := hY
  set vs := G.vertices.headD 0 with hvs_def
  obtain ⟨xs, hne, hch, hcnt, hdesc⟩ := path_spine hT vs hlab
  have hcount : ∀ v, xs.count v = if v ∈ G.vertices then 1 else 0 := by
    intro v
    rw [← hcnt v]
    split_ifs with hv
    · apply hbag1
      simp only [red, List.mem_toFinset]
      exact mem_bagList.2 (Or.inr (Or.inl ⟨v, hv, rfl⟩))
    · apply hbag2
      intro k hk
      simp only [red, List.mem_toFinset] at hk
      rcases mem_bagList.1 hk with h | ⟨v', hv', h⟩ | ⟨i, _, h⟩ <;>
        simp only [Prod.mk.injEq] at h
      · exact nodeF_ne_firstF v h.1
      · exact hv (nodeF_inj h.1 ▸ hv')
      · exact EF_ne_nodeF i v h.1.symm
  have hnd : xs.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro v; rw [hcount]; split_ifs <;> omega
  have hmem : ∀ v, v ∈ xs ↔ v ∈ G.vertices := by
    intro v
    rw [← List.count_pos_iff, hcount]
    split_ifs with h <;> simp [h]
  have hvne : G.vertices ≠ [] := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs hne
    intro h; have := (hmem a).1 ha; rw [h] at this; simp at this
  have hvs : vs ∈ G.vertices := by
    cases h : G.vertices with
    | nil => exact absurd h hvne
    | cons a l => simp [hvs_def, h]
  have hnotdrop : vs ∉ xs.dropLast := by
    intro h
    obtain ⟨c, hc, hocc⟩ := hdesc vs h
    cases T with
    | node a cs =>
      simp only [label_node] at hlab
      cases hNR with
      | mk _ _ hnr _ => exact hnr c hc (by rw [hlab]; exact hocc)
  have hlast : xs = xs.dropLast ++ [vs] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : vs ∈ xs := (hmem vs).2 hvs
    rw [← h1, List.mem_append] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 hnotdrop
    · simp only [List.mem_singleton] at h2
      rw [h2]; exact h1.symm
  refine ⟨xs.reverse, List.nodup_reverse.2 hnd, fun v => by rw [List.mem_reverse]; exact hmem v,
    by simpa using hne, ?_⟩
  set d := xs.dropLast
  rw [hlast, List.reverse_append, List.reverse_singleton, List.singleton_append,
    Cycle.chain_coe_cons]
  have : vs :: (d.reverse ++ [vs]) = (vs :: (d ++ [vs])).reverse := by simp
  rw [this, List.isChain_reverse]
  rw [hlast] at hch
  exact hch

theorem red_correct (G : Graph) : G ∈ DirHamCycle ↔ IsYes hamQ (red G) :=
  ⟨red_yes_of_mem, mem_of_red_yes⟩

theorem hard : Cslib.Complexity.NPHard Spec.enc {i | IsYes hamQ i} :=
  DirHamCycle_npHard.trans ⟨red, red_polyTime, red_correct⟩

end ProofAux
