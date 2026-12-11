import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy

open Turing.MultiTapeTM ComputableInPolyTime

namespace ProofAux

/-! ## Sorting by rank selection -/

/-- Select, for each rank `r`, the element of `L` with exactly `r` smaller keys. -/
def rankSel {α : Type} (key : α → List Bool) (d : α) (L : List α) : List α :=
  (List.range L.length).map fun r =>
    (L.find? fun a => decide ((L.countP fun b => !decide (key a ≤ key b)) = r)).getD d

theorem rankSel_polyTime {α : Type} (e : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (rankSel e d) (encList e) (encList e) := by
  unfold rankSel
  have he : ComputableInPolyTime (fun a : α => e a) e encBits := of_eq (fun _ => rfl)
  apply mapWithInput (encA := encUnary) (range.comp (length_list e))
  apply optionGetDWithInput _ (const d)
  apply findWithInput (fst _ _)
  apply decide_eq' _ ((fst _ _).snd')
  apply countPWithInput ((fst _ _).fst')
  apply bool_not.comp
  exact bits_lex_le.comp ((he.comp (fst _ _).snd').prod (he.comp (snd _ _)))

theorem countP_getElem {α : Type} (e : α ↪ List Bool) :
    ∀ (S : List α), S.Pairwise (fun a b => e a < e b) → ∀ i (hi : i < S.length),
      S.countP (fun b => !decide (e S[i] ≤ e b)) = i
  | [], _, i, hi => by simp at hi
  | x :: T, hS, i, hi => by
    rw [List.pairwise_cons] at hS
    rw [List.countP_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, le_refl, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      rw [List.countP_eq_zero]
      intro y hy
      simp [le_of_lt (hS.1 y hy)]
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj : j < T.length := by simp at hi; omega
      rw [countP_getElem e T hS.2 j hj]
      have := hS.1 _ (List.getElem_mem hj)
      simp [not_le.mpr this]

theorem rankSel_eq_sort {α : Type} [DecidableEq α] (e : α ↪ List Bool) (d : α) {L : List α}
    (hL : L.Nodup) : rankSel e d L = L.toFinset.sort (Spec.keyLE e) := by
  set S := L.toFinset.sort (Spec.keyLE e) with hSdef
  have hperm : L.Perm S := by
    apply List.perm_of_nodup_nodup_toFinset_eq hL (Finset.sort_nodup _ _)
    rw [Finset.sort_toFinset]
  have hS : S.Pairwise (fun a b => e a < e b) := by
    have h1 := Finset.pairwise_sort L.toFinset (Spec.keyLE e)
    have h2 := Finset.sort_nodup L.toFinset (Spec.keyLE e)
    rw [List.Nodup] at h2
    refine (h1.and h2).imp fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab ?_
    intro h; exact hne (e.injective h)
  have hlen : L.length = S.length := hperm.length_eq
  unfold rankSel
  apply List.ext_getElem
  · simp [hlen]
  intro r h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hcnt : ∀ a, L.countP (fun b => !decide (e a ≤ e b)) =
      S.countP (fun b => !decide (e a ≤ e b)) := fun a => hperm.countP_eq _
  have hx : S[r] ∈ L := hperm.symm.subset (List.getElem_mem h2)
  cases hf : L.find? (fun a => decide ((L.countP fun b => !decide (e a ≤ e b)) = r)) with
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf _ hx
    rw [hcnt, countP_getElem e S hS r h2] at this
    simp at this
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hpy := List.find?_some hf
    simp only [decide_eq_true_eq] at hpy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm.subset hy)
    rw [hcnt, countP_getElem e S hS j hj] at hpy
    subst hpy
    rfl

/-- The sorted list of the distinct elements of a list. -/
def sortDistinct {α : Type} [DecidableEq α] (e : α ↪ List Bool) (d : α) (L : List α) :
    List α :=
  rankSel e d (L.eraseDupsBy fun a b => decide (a = b))

theorem sortDistinct_eq {α : Type} [DecidableEq α] (e : α ↪ List Bool) (d : α) (L : List α) :
    sortDistinct e d L = L.toFinset.sort (Spec.keyLE e) := by
  unfold sortDistinct
  rw [rankSel_eq_sort e d (List.nodup_eraseDupsBy_eq L)]
  congr 1
  ext a
  simp [List.mem_eraseDupsBy_eq]

theorem sortDistinct_polyTime {α γ : Type} [DecidableEq α] (e : α ↪ List Bool) (d : α)
    {encIn : γ ↪ List Bool} {L : γ → List α}
    (hL : ComputableInPolyTime L encIn (encList e)) :
    ComputableInPolyTime (fun x => sortDistinct e d (L x)) encIn (encList e) := by
  unfold sortDistinct
  apply (rankSel_polyTime e d).comp
  apply eraseDupsByWithInput hL
  exact decide_eq' (fst _ _).snd' (snd _ _)

theorem encFinset_eq {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    Spec.encFinset e s = encList e (s.sort (Spec.keyLE e)) := rfl

end ProofAux

namespace ProofAux
open Problem

theorem leavesList_eq : ∀ l : List PTree, PTree.leavesList l = l.flatMap PTree.leaves
  | [] => by simp [PTree.leavesList]
  | t :: ts => by simp [PTree.leavesList, leavesList_eq ts]

@[simp] theorem leaves_nil (a : Fact) : (PTree.node a []).leaves = [a] := by
  simp [PTree.leaves]

@[simp] theorem leaves_cons (a : Fact) (c : PTree) (cs : List PTree) :
    (PTree.node a (c :: cs)).leaves = c.leaves ++ cs.flatMap PTree.leaves := by
  simp [PTree.leaves, leavesList_eq]

@[simp] theorem label_node (a : Fact) (cs : List PTree) : (PTree.node a cs).label = a := rfl

theorem labelOccurs_leaf {a b : Fact} (h : LabelOccurs b (.node a [])) : b = a := by
  cases h with
  | root => rfl
  | child _ _ c hc _ => simp at hc

theorem labelOccurs_node {a b : Fact} {cs : List PTree} :
    LabelOccurs b (.node a cs) ↔ b = a ∨ ∃ c ∈ cs, LabelOccurs b c := by
  constructor
  · intro h
    cases h with
    | root => exact Or.inl rfl
    | child _ _ c hc h => exact Or.inr ⟨c, hc, h⟩
  · rintro (rfl | ⟨c, hc, h⟩)
    · exact .root _
    · exact .child _ _ c hc h

theorem nonRecursive_leaf (a : Fact) : NonRecursive (.node a []) :=
  .mk a [] (by simp) (by simp)

theorem mem_leaves_of_isProofTree {Q : Param} {D : Finset Fact} {T : PTree}
    (hT : IsProofTree Q D T) : ∀ α ∈ T.leaves, α ∈ D := by
  induction hT with
  | leaf a _ ha => simp [ha]
  | step a cs σ h _ hcs _ _ _ _ ih =>
    intro α hα
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hcs
    rw [leaves_cons, ← List.flatMap_cons, List.mem_flatMap] at hα
    obtain ⟨c', hc', hα⟩ := hα
    exact ih c' hc' α hα

theorem inBase_of_labelOccurs {Q : Param} {D : Finset Fact} {T : PTree}
    (hT : IsProofTree Q D T) : ∀ b, LabelOccurs b T → InBase Q D b := by
  induction hT with
  | leaf a ha _ =>
    intro b hb
    rw [labelOccurs_leaf hb]; exact ha
  | step a cs σ h ha _ _ _ _ _ ih =>
    intro b hb
    rcases labelOccurs_node.1 hb with rfl | ⟨c, hcm, hb⟩
    · exact ha
    · exact ih c hcm b hb

end ProofAux
