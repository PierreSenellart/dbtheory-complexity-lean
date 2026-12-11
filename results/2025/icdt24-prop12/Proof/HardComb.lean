import Proof.HardDefs

/-!
# The reduction from 3-colorability: the combinatorial core

The instance produced from a graph, written with abstract numbers, is a yes-instance iff
the graph is 3-colorable.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF.Hard

section Trees

theorem subtrees_node {α : Type} (a : α) (cs : List (OTree α)) :
    (OTree.node a cs).subtrees = .node a cs :: cs.flatMap OTree.subtrees := by
  rw [OTree.subtrees]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val cs, List.flatMap_map]

theorem labels_node {α : Type} (a : α) (cs : List (OTree α)) :
    (OTree.node a cs).labels = a :: cs.flatMap OTree.labels := by
  rw [OTree.labels]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val cs, List.flatMap_map]

theorem leavesOnly_node {α : Type} (P : α → Prop) (a : α) (cs : List (OTree α)) :
    OTree.LeavesOnly P (.node a cs) ↔ (P a → cs = []) ∧ ∀ c ∈ cs, OTree.LeavesOnly P c := by
  unfold OTree.LeavesOnly
  rw [subtrees_node]
  simp only [List.mem_cons, List.mem_flatMap, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc s hs => h2 s ⟨c, hc, hs⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s ⟨c, hc, hs⟩ => h2 c hc s hs⟩

end Trees

/-- Position of each ordered pair of distinct colours in the colour sequence. -/
def pairIdx : Fin 3 → Fin 3 → Fin 6
  | 0, 1 => 0 | 1, 2 => 1 | 2, 0 => 2 | 0, 2 => 3 | 2, 1 => 4 | 1, 0 => 5 | _, _ => 0

theorem pairIdx_spec : ∀ i k : Fin 3, i ≠ k →
    col ⟨(pairIdx i k).val, by omega⟩ = i ∧ col ⟨(pairIdx i k).val + 1, by omega⟩ = k := by
  decide

theorem col_adj : ∀ j : Fin 6, col ⟨j.val, by omega⟩ ≠ col ⟨j.val + 1, by omega⟩ := by
  decide

variable {A : Type}

/-- The body gadget of an edge. -/
def gadB (vn : A → ℕ) (zn₁ zn₂ : A × A → ℕ) (z₀ : ℕ) (p : A × A) : Pattern :=
  .node (.sym z₀) [.node (.intVar (zn₁ p)) [], .node (.nodeVar (vn p.1)) [],
    .node (.nodeVar (vn p.2)) [], .node (.intVar (zn₂ p)) [] ]

/-- The leaves of a source gadget. -/
def leavesS (cn : Fin 3 → ℕ) : List (OTree ℕ) := (List.finRange 7).map fun k => .node (cn (col k)) []

/-- The source gadget of an edge. -/
def gadS (cn : Fin 3 → ℕ) (z₀ : ℕ) : OTree ℕ := .node z₀ (leavesS cn)

/-- The instance produced from a list of edges. -/
def inst (E : List (A × A)) (vn : A → ℕ) (zn₁ zn₂ : A × A → ℕ) (cn : Fin 3 → ℕ) (z₀ : ℕ) :
    Instance where
  body := .node (.sym z₀) (E.map (gadB vn zn₁ zn₂ z₀))
  head := .node (.sym z₀) []
  source := .node z₀ (E.map fun _ => gadS cn z₀)
  target := .node z₀ []

section Comb

variable (E : List (A × A)) (vn : A → ℕ) (zn₁ zn₂ : A × A → ℕ) (cn : Fin 3 → ℕ) (z₀ : ℕ)

theorem seq_of_gadgets (θ : Valuation) :
    ∀ (E' : List (A × A)) (ds : List (OTree ℕ)),
      MatchesSeq θ (E'.map (gadB vn zn₁ zn₂ z₀)) ds →
      List.Forall₂ (fun p d => Matches θ (gadB vn zn₁ zn₂ z₀ p) d) E' ds
  | [], ds, h => by
    cases h
    exact List.Forall₂.nil
  | p :: E', ds, h => by
    simp only [List.map_cons] at h
    cases h with
    | single _ _ d ds₁ hm hs =>
      exact List.Forall₂.cons hm (seq_of_gadgets θ E' ds₁ hs)

theorem gadget_inv (θ : Valuation) (p : A × A) (d : OTree ℕ)
    (h : Matches θ (gadB vn zn₁ zn₂ z₀ p) d) :
    d = .node z₀ (θ.intVal (zn₁ p) ++ .node (θ.nodeVal (vn p.1)) [] ::
      .node (θ.nodeVal (vn p.2)) [] :: θ.intVal (zn₂ p)) := by
  unfold gadB at h
  cases h with
  | sym _ _ _ hs =>
    cases hs with
    | single _ _ _ _ hm _ => cases hm
    | interval _ _ ds hs =>
      cases hs with
      | single _ _ d₁ ds₁ hm₁ hs₁ =>
        cases hm₁ with
        | nodeVar _ _ _ h₀ =>
          cases h₀
          cases hs₁ with
          | single _ _ d₂ ds₂ hm₂ hs₂ =>
            cases hm₂ with
            | nodeVar _ _ _ h₀' =>
              cases h₀'
              cases hs₂ with
              | single _ _ _ _ hm _ => cases hm
              | interval _ _ ds₃ hs₃ =>
                cases hs₃
                simp

theorem gadget_match (θ : Valuation) (p : A × A)
    (h : Matches θ (gadB vn zn₁ zn₂ z₀ p) (gadS cn z₀)) :
    ∃ j : Fin 6, θ.nodeVal (vn p.1) = cn (col ⟨j.val, by omega⟩) ∧
      θ.nodeVal (vn p.2) = cn (col ⟨j.val + 1, by omega⟩) := by
  have heq := gadget_inv vn zn₁ zn₂ z₀ θ p _ h
  unfold gadS at heq
  simp only [OTree.node.injEq, true_and] at heq
  set I₁ := θ.intVal (zn₁ p)
  have hlen : I₁.length + 1 < 7 := by
    have := congrArg List.length heq
    simp [leavesS] at this
    omega
  refine ⟨⟨I₁.length, by omega⟩, ?_, ?_⟩
  · have := congrArg (fun l => l[I₁.length]?) heq
    simp [leavesS] at this
    obtain ⟨a, ha, hca⟩ := this
    rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq, List.getElem_finRange] at ha
    rw [← hca, ← ha]; rfl
  · have := congrArg (fun l => l[I₁.length + 1]?) heq
    simp [leavesS] at this
    obtain ⟨a, ha, hca⟩ := this
    rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq, List.getElem_finRange] at ha
    rw [← hca, ← ha]; rfl

theorem forall₂_self_map {α β : Type} {R : α → β → Prop} (f : α → β) :
    ∀ (l : List α), List.Forall₂ R l (l.map f) → ∀ p ∈ l, R p (f p)
  | [], _ => by simp
  | a :: l, h => by
    cases h with
    | cons h₁ h₂ =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h₁
      · exact forall₂_self_map f l h₂ p hp

theorem leaves_split (j : Fin 6) :
    leavesS cn = (leavesS cn).take j.val ++ .node (cn (col ⟨j.val, by omega⟩)) [] ::
      .node (cn (col ⟨j.val + 1, by omega⟩)) [] :: (leavesS cn).drop (j.val + 2) := by
  fin_cases j <;> rfl

theorem tgt_addr {s' : OTree ℕ} {v : List ℕ} (h : (OTree.node z₀ []).subtreeAt v = some s') :
    v = [] := by
  cases v with
  | nil => rfl
  | cons i p => simp [OTree.subtreeAt] at h

variable {E vn zn₁ zn₂ cn z₀}

theorem comb (hvn : Function.Injective vn) (hcn : Function.Injective cn)
    (hz₁ : ∀ p ∈ E, ∀ q ∈ E, zn₁ p = zn₁ q → p = q)
    (hz₂ : ∀ p ∈ E, ∀ q ∈ E, zn₂ p = zn₂ q → p = q)
    (hz : ∀ p ∈ E, ∀ q ∈ E, zn₁ p ≠ zn₂ q) :
    IsYes (inst E vn zn₁ zn₂ cn z₀) ↔ ∃ c : A → Fin 3, ∀ p ∈ E, c p.1 ≠ c p.2 := by
  constructor
  · rintro ⟨-, -, -, θ, v, hB, -, s', hs', -⟩
    have hv := tgt_addr z₀ hs'
    subst hv
    obtain ⟨s, hs, hm⟩ := hB
    simp only [inst, OTree.subtreeAt, Option.some.injEq] at hs
    subst hs
    simp only [inst] at hm
    cases hm with
    | sym _ _ _ hseq =>
      have hf := seq_of_gadgets vn zn₁ zn₂ z₀ θ E _ hseq
      have hall := forall₂_self_map (fun _ => gadS cn z₀) E hf
      classical
      refine ⟨fun a => if h : ∃ j : Fin 3, θ.nodeVal (vn a) = cn j then h.choose else 0, ?_⟩
      intro p hp
      obtain ⟨j, h1, h2⟩ := gadget_match vn zn₁ zn₂ cn z₀ θ p (hall p hp)
      have e1 : (if h : ∃ j : Fin 3, θ.nodeVal (vn p.1) = cn j then h.choose else 0) =
          col ⟨j.val, by omega⟩ := by
        have hex : ∃ j : Fin 3, θ.nodeVal (vn p.1) = cn j := ⟨_, h1⟩
        rw [dif_pos hex]
        exact hcn (hex.choose_spec.symm.trans h1)
      have e2 : (if h : ∃ j : Fin 3, θ.nodeVal (vn p.2) = cn j then h.choose else 0) =
          col ⟨j.val + 1, by omega⟩ := by
        have hex : ∃ j : Fin 3, θ.nodeVal (vn p.2) = cn j := ⟨_, h2⟩
        rw [dif_pos hex]
        exact hcn (hex.choose_spec.symm.trans h2)
      simp only
      rw [e1, e2]
      exact col_adj j
  · rintro ⟨c, hc⟩
    classical
    let jj : A × A → Fin 6 := fun p => pairIdx (c p.1) (c p.2)
    let θ : Valuation :=
      { nodeVal := fun n => if h : ∃ a, vn a = n then cn (c h.choose) else 0
        treeVal := fun _ => .node 0 []
        intVal := fun n =>
          if h : ∃ p ∈ E, zn₁ p = n then (leavesS cn).take (jj h.choose).val
          else if h : ∃ p ∈ E, zn₂ p = n then (leavesS cn).drop ((jj h.choose).val + 2)
          else [] }
    have hN : ∀ a, θ.nodeVal (vn a) = cn (c a) := by
      intro a
      have hex : ∃ a', vn a' = vn a := ⟨a, rfl⟩
      simp only [θ, dif_pos hex]
      rw [hvn hex.choose_spec]
    have hI₁ : ∀ p ∈ E, θ.intVal (zn₁ p) = (leavesS cn).take (jj p).val := by
      intro p hp
      have hex : ∃ q ∈ E, zn₁ q = zn₁ p := ⟨p, hp, rfl⟩
      simp only [θ, dif_pos hex]
      rw [hz₁ _ hex.choose_spec.1 _ hp hex.choose_spec.2]
    have hI₂ : ∀ p ∈ E, θ.intVal (zn₂ p) = (leavesS cn).drop ((jj p).val + 2) := by
      intro p hp
      have hne : ¬ ∃ q ∈ E, zn₁ q = zn₂ p := fun ⟨q, hq, h⟩ => hz q hq p hp h
      have hex : ∃ q ∈ E, zn₂ q = zn₂ p := ⟨p, hp, rfl⟩
      simp only [θ, dif_neg hne, dif_pos hex]
      rw [hz₂ _ hex.choose_spec.1 _ hp hex.choose_spec.2]
    have hgad : ∀ p ∈ E, Matches θ (gadB vn zn₁ zn₂ z₀ p) (gadS cn z₀) := by
      intro p hp
      obtain ⟨e1, e2⟩ := pairIdx_spec (c p.1) (c p.2) (hc p hp)
      unfold gadB gadS
      rw [leaves_split cn (jj p), e1, e2, ← hN, ← hN, ← hI₁ p hp, ← hI₂ p hp,
        ← List.append_nil (θ.intVal (zn₂ p))]
      exact Matches.sym _ _ _ (MatchesSeq.interval _ _ _ (MatchesSeq.single _ _ _ _
        (Matches.nodeVar _ _ _ MatchesSeq.nil) (MatchesSeq.single _ _ _ _
          (Matches.nodeVar _ _ _ MatchesSeq.nil) (MatchesSeq.interval _ _ _ MatchesSeq.nil))))
    have hseq : ∀ E' : List (A × A), (∀ p ∈ E', p ∈ E) →
        MatchesSeq θ (E'.map (gadB vn zn₁ zn₂ z₀)) (E'.map fun _ => gadS cn z₀) := by
      intro E' hE'
      induction E' with
      | nil => exact MatchesSeq.nil
      | cons p E' ih =>
        exact MatchesSeq.single _ _ _ _ (hgad p (hE' p (by simp)))
          (ih fun q hq => hE' q (by simp [hq]))
    refine ⟨?_, ?_, ?_, θ, [], ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, _, rfl, rfl⟩
    · unfold Pattern.WellFormed
      simp only [inst]
      rw [leavesOnly_node]
      refine ⟨fun h => absurd h (by simp [PLabel.IsTreeOrIntVar]), ?_⟩
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      unfold gadB
      rw [leavesOnly_node]
      refine ⟨fun h => absurd h (by simp [PLabel.IsTreeOrIntVar]), ?_⟩
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        exact (leavesOnly_node _ _ _).mpr ⟨fun _ => rfl, by simp⟩
    · unfold Pattern.WellFormed
      simp only [inst]
      exact (leavesOnly_node _ _ _).mpr ⟨fun _ => rfl, by simp⟩
    · intro l hl hv
      simp only [inst, labels_node, List.flatMap_nil, List.mem_singleton] at hl
      subst hl
      exact absurd hv (by simp [PLabel.IsVar])
    · exact Matches.sym _ _ _ (hseq E fun _ h => h)
    · exact Matches.sym _ _ _ MatchesSeq.nil

end Comb

end PF.Hard
