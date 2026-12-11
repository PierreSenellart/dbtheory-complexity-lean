import Proof.Forest

/-!
# Normal trees and their size

A tree in which no node has a proper descendant with the same head and the same number of leaf
edges ("good" tree) has at most `N * (K + 1)` edges, where `N` is its number of leaf edges and `K`
bounds the number of pairs (head, number of leaf edges) of its subtrees. Every well-formed tree can
be made good without changing its root, its leaf edges, or adding edges.
-/

namespace Proof.Forest

open GTree

variable {α ε : Type}

namespace GTree

def children : GTree ε → List (GTree ε)
  | .node _ cs => cs

@[simp] theorem children_node (e : ε) (cs : List (GTree ε)) : (GTree.node e cs).children = cs :=
  rfl

/-- `IsSub v u`: `v` is a subtree of `u` (possibly `u` itself). -/
inductive IsSub : GTree ε → GTree ε → Prop
  | refl (u : GTree ε) : IsSub u u
  | child {v c u : GTree ε} : c ∈ u.children → IsSub v c → IsSub v u

theorem IsSub.trans {u v w : GTree ε} (h1 : IsSub u v) (h2 : IsSub v w) : IsSub u w := by
  induction h2 with
  | refl => exact h1
  | child hc _ ih => exact .child hc ih

theorem IsSub.cases_node {u : GTree ε} {x : ε} {cs : List (GTree ε)}
    (h : IsSub u (.node x cs)) : u = .node x cs ∨ ∃ c ∈ cs, IsSub u c := by
  cases h with
  | refl => exact Or.inl rfl
  | child hc h => exact Or.inr ⟨_, hc, h⟩

theorem edgesList_le {c : GTree ε} {cs : List (GTree ε)} (hc : c ∈ cs) :
    c.edges ≤ edgesList cs := by
  induction cs with
  | nil => simp at hc
  | cons d l ih =>
    rw [edgesList_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Multiset.le_add_right _ _
    · exact (ih hc).trans (Multiset.le_add_left _ _)

theorem child_edges_le {u c : GTree ε} (hc : c ∈ u.children) : c.edges ≤ u.edges := by
  cases u with
  | node x cs =>
    rw [edges_node]
    exact (edgesList_le hc).trans (Multiset.le_cons_self _ _)

theorem IsSub.edges_le {u v : GTree ε} (h : IsSub v u) : v.edges ≤ u.edges := by
  induction h with
  | refl => exact le_rfl
  | child hc _ ih => exact ih.trans (child_edges_le hc)

end GTree

variable {head : ε → α} {kids : ε → List α}

theorem GTree.WF.child {u c : GTree ε} (hu : WF head kids u) (hc : c ∈ u.children) :
    WF head kids c := by
  cases hu with
  | node x cs _ hwf => exact hwf c hc

theorem GTree.WF.of_sub {u v : GTree ε} (hu : WF head kids u) (h : IsSub v u) :
    WF head kids v := by
  induction h with
  | refl => exact hu
  | child hc _ ih => exact ih (hu.child hc)

variable (head) (p : ε → Prop) [DecidablePred p]

/-- The number of leaf edges of a tree. -/
def nl (T : GTree ε) : ℕ := (T.edges.filter p).card

/-- No node has a proper descendant with the same head and as many leaf edges. -/
def Good (T : GTree ε) : Prop :=
  ∀ u, IsSub u T → ∀ c ∈ u.children, ∀ v, IsSub v c → head v.edge = head u.edge →
    nl p v < nl p u

variable {head p}

theorem Good.of_sub {T u : GTree ε} (hT : Good head p T) (h : IsSub u T) : Good head p u :=
  fun u' hu' => hT u' (hu'.trans h)

theorem nl_le_of_sub {u v : GTree ε} (h : IsSub v u) : nl p v ≤ nl p u :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h.edges_le)

theorem exists_forall₂ {β γ : Type} {R : β → γ → Prop} :
    ∀ l : List β, (∀ b ∈ l, ∃ c, R b c) → ∃ l' : List γ, List.Forall₂ R l l'
  | [], _ => ⟨[], .nil⟩
  | b :: l, h => by
    obtain ⟨c, hc⟩ := h b (List.mem_cons_self ..)
    obtain ⟨l', hl'⟩ := exists_forall₂ l fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨c :: l', .cons hc hl'⟩

/-- **Normalization.** -/
theorem exists_good : ∀ T : GTree ε, WF head kids T →
    ∃ T', WF head kids T' ∧ head T'.edge = head T.edge ∧ T'.edges ≤ T.edges ∧
      T'.edges.filter p = T.edges.filter p ∧ Good head p T' := by
  intro T hT
  induction hT with
  | node x cs hcs hwfc ih =>
    obtain ⟨cs', hcs'⟩ := exists_forall₂ (R := fun c c' => WF head kids c' ∧
      head c'.edge = head c.edge ∧ c'.edges ≤ c.edges ∧ c'.edges.filter p = c.edges.filter p ∧
      Good head p c') cs ih
    have hmap : cs'.map (fun c => head c.edge) = kids x := by
      rw [← hcs]
      clear hcs ih hwfc
      induction hcs' with
      | nil => rfl
      | cons h _ ih => simp [ih, h.2.1]
    have hwf' : ∀ c ∈ cs', WF head kids c ∧ Good head p c := by
      clear hcs ih hwfc hmap
      induction hcs' with
      | nil => simp
      | cons h _ ih =>
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨h.1, h.2.2.2.2⟩
        · exact ih c hc
    have hle : edgesList cs' ≤ edgesList cs := by
      clear hcs ih hwfc hmap hwf'
      induction hcs' with
      | nil => simp
      | cons h _ ih => simp only [edgesList_cons]; exact add_le_add h.2.2.1 ih
    have hfil : (edgesList cs').filter p = (edgesList cs).filter p := by
      clear hcs ih hwfc hmap hwf' hle
      induction hcs' with
      | nil => simp
      | cons h _ ih => simp only [edgesList_cons, Multiset.filter_add, ih, h.2.2.2.1]
    set T1 := GTree.node x cs' with hT1
    have hT1wf : WF head kids T1 := .node x cs' hmap fun c hc => (hwf' c hc).1
    have hT1le : T1.edges ≤ (GTree.node x cs).edges := by
      simp only [hT1, edges_node]; exact Multiset.cons_le_cons _ hle
    have hT1fil : T1.edges.filter p = (GTree.node x cs).edges.filter p := by
      simp only [hT1, edges_node, Multiset.filter_cons, hfil]
    by_cases hex : ∃ c ∈ cs', ∃ v, IsSub v c ∧ head v.edge = head x ∧ nl p v = nl p T1
    · obtain ⟨c, hc, v, hv, hvx, hvn⟩ := hex
      have hvT1 : IsSub v T1 := .child (by simpa [hT1] using hc) hv
      have hvle := hvT1.edges_le
      refine ⟨v, (hT1wf.of_sub hvT1), by simpa using hvx, hvle.trans hT1le, ?_,
        (hwf' c hc).2.of_sub hv⟩
      rw [← hT1fil]
      exact Multiset.eq_of_le_of_card_le (Multiset.filter_le_filter _ hvle) (le_of_eq hvn.symm)
    · push Not at hex
      refine ⟨T1, hT1wf, rfl, hT1le, hT1fil, ?_⟩
      intro u hu
      rcases IsSub.cases_node hu with rfl | ⟨c, hc, huc⟩
      · intro c hc v hv hvx
        simp only [children_node] at hc
        exact lt_of_le_of_ne (nl_le_of_sub (.child (by simpa using hc) hv))
          (hex c hc v hv (by simpa using hvx))
      · exact (hwf' c hc).2 u huc

theorem nl_pos (hleaf : ∀ x, kids x = [] → p x) : ∀ T : GTree ε, WF head kids T → 1 ≤ nl p T := by
  intro T hT
  induction hT with
  | node x cs hcs _ ih =>
    rcases cs with _ | ⟨c, cs⟩
    · have : p x := hleaf x (by simpa using hcs.symm)
      simp [nl, Multiset.filter_cons, this, Multiset.filter_singleton]
    · exact (ih c (List.mem_cons_self ..)).trans
        (nl_le_of_sub (.child (by simp) (.refl c)))

theorem nl_node (x : ε) (cs : List (GTree ε)) :
    (cs.map (nl p)).sum ≤ nl p (.node x cs) := by
  simp only [nl, edges_node, Multiset.filter_cons]
  have : (cs.map fun c => (c.edges.filter p).card).sum = ((edgesList cs).filter p).card := by
    induction cs with
    | nil => simp
    | cons c cs ih => simp [ih, Multiset.filter_add]
  have hnl : nl p = fun c : GTree ε => (c.edges.filter p).card := rfl
  rw [hnl, this, Multiset.card_add]
  omega

/-- **Size of good trees.** -/
theorem card_edges_le [DecidableEq α] (hleaf : ∀ x, kids x = [] → p x) :
    ∀ T : GTree ε, WF head kids T → Good head p T → ∀ S : Finset (α × ℕ),
      (∀ u, IsSub u T → (head u.edge, nl p u) ∈ S) → T.edges.card ≤ nl p T * (S.card + 1) := by
  intro T hT
  induction hT with
  | node x cs hcs hwfc ih =>
    intro hgood S hS
    set T := GTree.node x cs with hT
    have hroot : (head x, nl p T) ∈ S := hS T (.refl T)
    have hpos := nl_pos hleaf T (.node x cs hcs hwfc)
    have hc : ∀ c ∈ cs, c.edges.card ≤ nl p c * S.card := by
      intro c hc
      have h := ih c hc (hgood.of_sub (.child (by simpa [hT] using hc) (.refl c)))
        (S.erase (head x, nl p T)) (fun u hu => by
          refine Finset.mem_erase.2 ⟨?_, hS u (.child (by simpa [hT] using hc) hu)⟩
          intro heq
          simp only [Prod.mk.injEq] at heq
          have := hgood T (.refl T) c (by simpa [hT] using hc) u hu (by simpa [hT] using heq.1)
          omega)
      rwa [Finset.card_erase_of_mem hroot, Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, hroot⟩)] at h
    have hsum : (edgesList cs).card ≤ (cs.map (nl p)).sum * S.card := by
      have : (edgesList cs).card = (cs.map fun c => c.edges.card).sum := by
        clear ih hc hS hgood hroot hpos hT hwfc hcs
        induction cs with
        | nil => simp
        | cons c cs ih => simp [ih]
      rw [this, ← List.sum_map_mul_right]
      exact List.sum_le_sum fun c hc' => hc c hc'
    have hnn := nl_node (p := p) x cs
    rw [← hT] at hnn
    simp only [hT, edges_node, Multiset.card_cons]
    rw [← hT]
    calc (edgesList cs).card + 1 ≤ nl p T * S.card + 1 := by
          have := Nat.mul_le_mul_right S.card hnn
          omega
      _ ≤ nl p T * (S.card + 1) := by rw [Nat.mul_succ]; omega

end Proof.Forest
