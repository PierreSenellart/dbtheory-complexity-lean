import Proof.HardBack

/-! # From a Hamiltonian cycle to an unambiguous proof tree -/

set_option linter.unusedSimpArgs false

namespace Proof.Hard
open Problem Problem.PTree Cslib.Complexity

theorem arity_eq (P : ℕ) (hP : P ≤ 4) : prog.arity P = if P = 1 then 5 else 1 := by
  interval_cases P <;> decide

theorem mem_sch (P : ℕ) (hP : P ≤ 4) : P ∈ prog.sch := by
  simp only [Program.sch, Set.mem_ofPred_eq, Program.atoms, prog, σ1, σ2, σ3, σ4, σ5]
  simp; omega

theorem not_mem_idb (P : ℕ) (hP : P ≠ 0 ∧ P ≠ 3) : P ∉ prog.idb := by
  simp only [Program.idb, Set.mem_ofPred_eq, prog, σ1, σ2, σ3, σ4, σ5]
  simp; omega

theorem factOverSch_of {P : ℕ} {l : List ℕ} (hP : P ≤ 4) (hl : l.length = if P = 1 then 5 else 1) :
    prog.FactOverSch ⟨P, l⟩ := ⟨mem_sch P hP, by rw [arity_eq P hP]; exact hl⟩

theorem factOverEdb_of {P : ℕ} {l : List ℕ} (hP : P = 1 ∨ P = 2 ∨ P = 4)
    (hl : l.length = if P = 1 then 5 else 1) : prog.FactOverEdb ⟨P, l⟩ :=
  ⟨⟨mem_sch P (by omega), not_mem_idb P (by omega)⟩, by rw [arity_eq P (by omega)]; exact hl⟩

section Build
variable (G : Graph)

def edgeIdx (x y : ℕ) : ℕ := G.edges.idxOf (x, y)

/-- The fact `E(x, y; i, i + 1; m + 1)` of the first edge `(x, y)`. -/
def efact (x y : ℕ) : Fact :=
  ⟨1, [x, y, edgeIdx G x y + 1, edgeIdx G x y + 2, G.edges.length + 1]⟩

/-- The fact `E(u, v; j + 1, j + 2; m + 1)` of the edge number `j`. -/
def ej (j : ℕ) : Fact :=
  ⟨1, [(G.edges.getD j (0, 0)).1, (G.edges.getD j (0, 0)).2, j + 1, j + 2, G.edges.length + 1]⟩

def leaf (f : Fact) : Problem.PTree := .node f []

variable (U : List ℕ)

/-- The marking chain `MarkedE(j + 1) ← … ← MarkedE(1) ← First(1)`; edges with index in `U`
are consumed once (σ₃), the others twice (σ₄). -/
def markT : ℕ → Problem.PTree
  | 0 => .node ⟨3, [1]⟩ [leaf ⟨4, [1]⟩]
  | j + 1 => .node ⟨3, [j + 2]⟩
      (if j ∈ U then [leaf (ej G j), markT j] else [leaf (ej G j), leaf (ej G j), markT j])

/-- The path part: `Path(y)` derived backwards along `x₁, x₂, …`. -/
def chainT : ℕ → List ℕ → Problem.PTree
  | y, [] => .node ⟨0, [y]⟩ []
  | y, [x] => .node ⟨0, [y]⟩ [leaf (efact G x y), markT G U G.edges.length, leaf ⟨2, [x]⟩]
  | y, x :: x' :: l => .node ⟨0, [y]⟩ [leaf (efact G x y), chainT x (x' :: l), leaf ⟨2, [x]⟩]

theorem markT_label (j : ℕ) : (markT G U j).label = ⟨3, [j + 1]⟩ := by
  cases j <;> rfl

theorem chainT_label (y : ℕ) (xs : List ℕ) : (chainT G U y xs).label = ⟨0, [y]⟩ := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

end Build

/-! ### Local conditions -/

section Local
variable {G : Graph} {U : List ℕ}

/-- `t` is a proof tree at every node. -/
def PT (G : Graph) (t : Problem.PTree) : Prop := ∀ S, IsSubtree t S → LocalOK prog (reduce G).db S

theorem PT_node {a : Fact} {cs : List Problem.PTree} (h : LocalOK prog (reduce G).db (.node a cs))
    (hcs : ∀ c ∈ cs, PT G c) : PT G (.node a cs) := by
  intro S hS
  cases hS with
  | refl => exact h
  | child _ _ c _ hc hsub => exact hcs c hc S hsub

theorem inBase_of_mem_db {f : Fact} (hf : f ∈ (reduce G).db) : InBase prog (reduce G).db f := by
  refine ⟨?_, fun c hc => ⟨f, hf, hc⟩⟩
  have h := hf
  rw [mem_db, mem_dbRaw] at h
  obtain ⟨P, l⟩ := f
  simp only [raw, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨v, -, rfl, rfl⟩ | ⟨j, hj, h⟩
  · exact factOverSch_of (by norm_num) rfl
  · exact factOverSch_of (by norm_num) rfl
  · simp only [eFact, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact factOverSch_of (by norm_num) rfl

theorem leaf_PT {f : Fact} (hf : f ∈ (reduce G).db) : PT G (leaf f) :=
  PT_node ⟨inBase_of_mem_db hf, fun _ => hf, fun h => absurd rfl h⟩ (by simp)

theorem ej_mem {j : ℕ} (hj : j < G.edges.length) : ej G j ∈ (reduce G).db := by
  rw [mem_db, mem_dbRaw]
  right; right
  refine ⟨j, hj, ?_⟩
  simp [raw, ej, eFact, List.getElem?_eq_getElem hj]

theorem edgeIdx_spec {x y : ℕ} (h : (x, y) ∈ G.edges) :
    edgeIdx G x y < G.edges.length ∧ G.edges[edgeIdx G x y]'(List.idxOf_lt_length_of_mem h) = (x, y) :=
  ⟨List.idxOf_lt_length_of_mem h, List.getElem_idxOf _⟩

theorem efact_eq_ej {x y : ℕ} (h : (x, y) ∈ G.edges) : efact G x y = ej G (edgeIdx G x y) := by
  obtain ⟨h1, h2⟩ := edgeIdx_spec h
  have h3 : G.edges[edgeIdx G x y]'h1 = (x, y) := h2
  simp only [efact, ej, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, h3]

theorem efact_mem {x y : ℕ} (h : (x, y) ∈ G.edges) : efact G x y ∈ (reduce G).db := by
  rw [efact_eq_ej h]; exact ej_mem (edgeIdx_spec h).1

theorem N_mem {x : ℕ} (h : x ∈ G.vertices) : (⟨2, [x]⟩ : Fact) ∈ (reduce G).db := N_mem_db.2 h

theorem first_mem : (⟨4, [1]⟩ : Fact) ∈ (reduce G).db := by
  rw [mem_db, mem_dbRaw]; left; rfl

theorem markT_PT : ∀ j ≤ G.edges.length, PT G (markT G U j)
  | 0, _ => by
    refine PT_node ⟨⟨factOverSch_of (by norm_num) rfl, fun c hc => ?_⟩, fun h => absurd h (List.cons_ne_nil _ _),
      fun _ => ⟨σ5, by simp [rules_eq], fun _ => 1, rfl, by
        apply List.Perm.of_eq; simp [σ5, Atom.ground, leaf, Proof.PTree.label_node, Proof.PTree.children_node]⟩⟩ ?_
    · simp only [Proof.PTree.label_node, List.mem_singleton] at hc; subst hc
      exact ⟨_, first_mem, by simp⟩
    · simp only [List.mem_singleton]; rintro c rfl; exact leaf_PT first_mem
  | j + 1, hj => by
    have hjm : j < G.edges.length := by omega
    have hih := markT_PT j (by omega)
    have hbase : InBase prog (reduce G).db ⟨3, [j + 2]⟩ :=
      ⟨factOverSch_of (by norm_num) rfl, fun c hc => by
        simp only [Proof.PTree.label_node, List.mem_singleton] at hc; subst hc
        exact ⟨_, ej_mem hjm, by simp [ej]⟩⟩
    have hrule : ∀ r ∈ [σ3, σ4], r ∈ prog.rules := by simp [rules_eq]
    set u := G.edges.getD j (0, 0)
    let hf : ℕ → ℕ := fun v => [j + 1, j + 2, u.1, u.2, G.edges.length + 1].getD v 0
    unfold markT
    split
    · refine PT_node ⟨hbase, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ⟨σ3, hrule σ3 (by simp), hf, rfl, ?_⟩⟩ ?_
      · apply List.Perm.of_eq
        simp [σ3, Atom.ground, leaf, markT_label, hf, ej, u, Proof.PTree.label_node, Proof.PTree.children_node]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact leaf_PT (ej_mem hjm)
        · exact hih
    · refine PT_node ⟨hbase, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ⟨σ4, hrule σ4 (by simp), hf, rfl, ?_⟩⟩ ?_
      · apply List.Perm.of_eq
        simp [σ4, Atom.ground, leaf, markT_label, hf, ej, u, Proof.PTree.label_node, Proof.PTree.children_node]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl)
        · exact leaf_PT (ej_mem hjm)
        · exact leaf_PT (ej_mem hjm)
        · exact hih

theorem chainT_PT : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] → y ∈ G.vertices → (∀ x ∈ xs, x ∈ G.vertices) →
    List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) → PT G (chainT G U y xs)
  | [], _, h, _, _, _ => absurd rfl h
  | [x], y, _, hy, hxs, hch => by
    have hx := hxs x (by simp)
    have he : (x, y) ∈ G.edges := (List.isChain_cons_cons.1 hch).1
    let hf : ℕ → ℕ := fun v =>
      [x, y, edgeIdx G x y + 1, edgeIdx G x y + 2, G.edges.length + 1, G.edges.length + 1].getD v 0
    refine PT_node ⟨⟨factOverSch_of (by norm_num) rfl, fun c hc => ?_⟩, fun h => absurd h (List.cons_ne_nil _ _),
      fun _ => ⟨σ2, by simp [rules_eq], hf, rfl, ?_⟩⟩ ?_
    · simp only [Proof.PTree.label_node, List.mem_singleton] at hc; subst hc; exact ⟨_, N_mem hy, by simp⟩
    · apply List.Perm.of_eq
      simp [σ2, Atom.ground, leaf, markT_label, hf, efact, Proof.PTree.label_node, Proof.PTree.children_node]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl | rfl)
      · exact leaf_PT (efact_mem he)
      · exact markT_PT _ le_rfl
      · exact leaf_PT (N_mem hx)
  | x :: x' :: l, y, _, hy, hxs, hch => by
    have hx := hxs x (by simp)
    have he : (x, y) ∈ G.edges := (List.isChain_cons_cons.1 hch).1
    have hih := chainT_PT (x' :: l) x (by simp) hx (fun z hz => hxs z (by simp [hz]))
      (List.isChain_cons_cons.1 hch).2
    let hf : ℕ → ℕ := fun v =>
      [x, y, edgeIdx G x y + 1, edgeIdx G x y + 2, G.edges.length + 1].getD v 0
    refine PT_node ⟨⟨factOverSch_of (by norm_num) rfl, fun c hc => ?_⟩, fun h => absurd h (List.cons_ne_nil _ _),
      fun _ => ⟨σ1, by simp [rules_eq], hf, rfl, ?_⟩⟩ ?_
    · simp only [Proof.PTree.label_node, List.mem_singleton] at hc; subst hc; exact ⟨_, N_mem hy, by simp⟩
    · apply List.Perm.of_eq
      simp [σ1, Atom.ground, leaf, chainT_label, hf, efact, Proof.PTree.label_node, Proof.PTree.children_node]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl | rfl)
      · exact leaf_PT (efact_mem he)
      · exact hih
      · exact leaf_PT (N_mem hx)

end Local

/-! ### Unambiguity through internal labels -/

/-- The labels of the internal nodes, with multiplicities. -/
def intLabels : Problem.PTree → List Fact
  | .node a cs => if cs.isEmpty then [] else a :: (cs.attach.flatMap fun c => intLabels c.1)
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega

theorem intLabels_nil (a : Fact) : intLabels (.node a []) = [] := by
  rw [intLabels]; rfl

theorem intLabels_ne {a : Fact} {cs : List Problem.PTree} (h : cs ≠ []) :
    intLabels (.node a cs) = a :: cs.flatMap intLabels := by
  rw [intLabels]
  have : cs.isEmpty = false := by cases cs <;> simp_all
  rw [this]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  exact Proof.flatMap_attach_val cs intLabels

theorem label_mem_intLabels : ∀ (t S : Problem.PTree), IsSubtree t S → S.children ≠ [] →
    S.label ∈ intLabels t := by
  intro t S h
  induction h with
  | refl t =>
    intro hne
    rw [node_eq t, intLabels_ne hne]; simp [Proof.PTree.label_node]
  | child a cs c t hc _ ih =>
    intro hne
    rw [intLabels_ne (List.ne_nil_of_mem hc)]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, ih hne⟩)

theorem eq_of_mem_flatMap_nodup {α β : Type*} {l : List α} {f : α → List β}
    (h : (l.flatMap f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) {b : β} (hbx : b ∈ f x)
    (hby : b ∈ f y) : x = y := by
  by_contra hne
  have hp := (List.nodup_flatMap.1 h).2
  have : Std.Symm (Function.onFun List.Disjoint f) := ⟨fun a b h => List.Disjoint.symm h⟩
  have := hp.forall hx hy hne
  exact this hbx hby

theorem eq_of_intLabels : ∀ (n : ℕ) (t : Problem.PTree), Proof.PTree.size t ≤ n →
    (intLabels t).Nodup → ∀ S₁ S₂, IsSubtree t S₁ → IsSubtree t S₂ → S₁.children ≠ [] →
    S₂.children ≠ [] → S₁.label = S₂.label → S₁ = S₂
  | 0, t, hs, _, _, _, _, _, _, _, _ => absurd hs (by have := Proof.PTree.size_pos t; omega)
  | n + 1, .node a cs, hs, hnd, S₁, S₂, h₁, h₂, hne₁, hne₂, hl => by
    cases h₁ with
    | refl =>
      cases h₂ with
      | refl => rfl
      | child _ _ c₂ _ hc₂ hs₂ =>
        exfalso
        have hne₁' : cs ≠ [] := hne₁
        rw [intLabels_ne hne₁'] at hnd
        have := label_mem_intLabels c₂ S₂ hs₂ hne₂
        rw [← hl, Proof.PTree.label_node] at this
        exact (List.nodup_cons.1 hnd).1 (List.mem_flatMap.2 ⟨c₂, hc₂, this⟩)
    | child _ _ c₁ _ hc₁ hs₁ =>
      have hcs : cs ≠ [] := List.ne_nil_of_mem hc₁
      rw [intLabels_ne hcs] at hnd
      have hnd' := (List.nodup_cons.1 hnd).2
      have hm₁ := label_mem_intLabels c₁ S₁ hs₁ hne₁
      cases h₂ with
      | refl =>
        exfalso
        rw [hl, Proof.PTree.label_node] at hm₁
        exact (List.nodup_cons.1 hnd).1 (List.mem_flatMap.2 ⟨c₁, hc₁, hm₁⟩)
      | child _ _ c₂ _ hc₂ hs₂ =>
        have hm₂ := label_mem_intLabels c₂ S₂ hs₂ hne₂
        rw [hl] at hm₁
        have hc : c₁ = c₂ := eq_of_mem_flatMap_nodup hnd' hc₁ hc₂ hm₁ hm₂
        subst hc
        have hsz : Proof.PTree.size c₁ ≤ n := by
          have := Proof.PTree.size_lt_of_mem (a := a) hc₁; omega
        have hndc : (intLabels c₁).Nodup :=
          (List.nodup_flatMap.1 hnd').1 c₁ hc₁
        exact eq_of_intLabels n c₁ hsz hndc S₁ S₂ hs₁ hs₂ hne₁ hne₂ hl

theorem unambiguous_of_intLabels {G : Graph} {t : Problem.PTree} (hpt : PT G t)
    (hnd : (intLabels t).Nodup) :
    ∀ S₁ S₂, IsSubtree t S₁ → IsSubtree t S₂ → S₁.label = S₂.label → Iso S₁ S₂ := by
  intro S₁ S₂ h₁ h₂ hl
  have hint : ∀ S, IsSubtree t S → S.children ≠ [] → S.label.pred = 0 ∨ S.label.pred = 3 := by
    intro S hS hne
    obtain ⟨r, hr, f, hlab, -⟩ := (hpt S hS).2.2 hne
    rw [hlab]; exact head_pred hr
  have hleaf : ∀ S, IsSubtree t S → S.children = [] → S.label.pred = 1 ∨ S.label.pred = 2 ∨
      S.label.pred = 4 := fun S hS hnil => pred_of_mem_db ((hpt S hS).2.1 hnil)
  by_cases c₁ : S₁.children = [] <;> by_cases c₂ : S₂.children = []
  · rw [node_eq S₁, node_eq S₂, c₁, c₂, hl]; exact Proof.PTree.Iso.refl _
  · have := hleaf S₁ h₁ c₁; have := hint S₂ h₂ c₂; rw [hl] at *; omega
  · have := hint S₁ h₁ c₁; have := hleaf S₂ h₂ c₂; rw [hl] at *; omega
  · rw [eq_of_intLabels _ t le_rfl hnd S₁ S₂ h₁ h₂ c₁ c₂ hl]; exact Proof.PTree.Iso.refl _

end Proof.Hard
