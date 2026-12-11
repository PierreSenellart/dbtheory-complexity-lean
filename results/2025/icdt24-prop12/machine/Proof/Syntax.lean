import Proof.Inst
import Proof.CheckFn

/-!
# Token-level syntax checks
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

/-- Decoding of label bits. -/
def decPL : List Bool → PLabel
  | false :: false :: r => .sym (ofBits r)
  | false :: true :: r => .nodeVar (ofBits r)
  | true :: false :: r => .treeVar (ofBits r)
  | true :: true :: r => .intVar (ofBits r)
  | _ => .sym 0

theorem plabelBits_decPL (l : List Bool) (h : canonB l = true) : plabelBits (decPL l) = l := by
  simp only [canonB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hc⟩ := h
  match l, hl, hc with
  | false :: false :: r, _, hc => simp only [List.drop_succ_cons, List.drop_zero] at hc; simp [decPL, plabelBits, hc]
  | false :: true :: r, _, hc => simp only [List.drop_succ_cons, List.drop_zero] at hc; simp [decPL, plabelBits, hc]
  | true :: false :: r, _, hc => simp only [List.drop_succ_cons, List.drop_zero] at hc; simp [decPL, plabelBits, hc]
  | true :: true :: r, _, hc => simp only [List.drop_succ_cons, List.drop_zero] at hc; simp [decPL, plabelBits, hc]

theorem canonB_plabelBits (l : PLabel) : canonB (plabelBits l) = true := by
  cases l <;> simp [canonB, plabelBits]

theorem plabelBits_injective : Function.Injective plabelBits := encPLabel.injective

mutual
/-- Relabelling of a tree. -/
def omap {α β : Type} (f : α → β) : OTree α → OTree β
  | .node a cs => .node (f a) (omapL f cs)

def omapL {α β : Type} (f : α → β) : List (OTree α) → List (OTree β)
  | [] => []
  | c :: cs => omap f c :: omapL f cs
end

mutual
theorem ser_omap {α β : Type} (f : α → β) : ∀ t : OTree α,
    ser (omap f t) = (ser t).map fun p => (f p.1, p.2)
  | .node a cs => by
    rw [omap, ser, ser, serF_omapL f cs, List.map_cons, length_omapL]

theorem serF_omapL {α β : Type} (f : α → β) : ∀ cs : List (OTree α),
    serF (omapL f cs) = (serF cs).map fun p => (f p.1, p.2)
  | [] => rfl
  | c :: cs => by rw [omapL, serF, serF, ser_omap f c, serF_omapL f cs, List.map_append]

theorem length_omapL {α β : Type} (f : α → β) : ∀ cs : List (OTree α),
    (omapL f cs).length = cs.length
  | [] => rfl
  | _ :: cs => by rw [omapL, List.length_cons, List.length_cons, length_omapL f cs]
end

theorem exists_pattern (S : List PTok) (hv : validA (S.map Prod.snd) = true)
    (hc : canonAll S = true) : ∃ σ : Pattern, pser σ = S := by
  obtain ⟨σ₀, h⟩ := (validA_iff S).1 hv
  refine ⟨omap decPL σ₀, ?_⟩
  rw [pser, ser_omap, List.map_map, h]
  conv_rhs => rw [← List.map_id S]
  refine List.map_congr_left fun t ht => ?_
  simp only [canonAll, List.all_eq_true] at hc
  simp [plabelBits_decPL t.1 (hc t ht)]

theorem validA_pser (σ : Pattern) : validA ((pser σ).map Prod.snd) = true := by
  rw [pser, List.map_map]
  exact (validA_iff (ser σ)).2 ⟨σ, rfl⟩

theorem validA_ser (t : OTree ℕ) : validA ((ser t).map Prod.snd) = true :=
  (validA_iff (ser t)).2 ⟨t, rfl⟩

theorem canonAll_pser (σ : Pattern) : canonAll (pser σ) = true := by
  simp only [canonAll, pser, List.all_map, List.all_eq_true, Function.comp_apply]
  intro t _
  exact canonB_plabelBits t.1

theorem pser_eq_subtrees (σ : Pattern) :
    pser σ = σ.subtrees.map fun s => (plabelBits s.label, s.children.length) := by
  rw [pser, ser_eq_subtrees, List.map_map]
  rfl

theorem isTI_iff (l : PLabel) : (plabelBits l).headD false = true ↔ l.IsTreeOrIntVar := by
  cases l <;> simp [plabelBits, PLabel.IsTreeOrIntVar]

theorem isVarB_iff (l : PLabel) : isVarB (plabelBits l) = true ↔ l.IsVar := by
  cases l <;> simp [plabelBits, PLabel.IsVar, isVarB]

theorem isIntB_iff (l : PLabel) : isIntB (plabelBits l) = true ↔ ∃ Z, l = .intVar Z := by
  cases l <;> simp [plabelBits, isIntB]

theorem wfB_iff (σ : Pattern) : wfB (pser σ) = true ↔ σ.WellFormed := by
  rw [wfB, pser_eq_subtrees, Pattern.WellFormed, OTree.LeavesOnly]
  simp only [List.all_map, List.all_eq_true, Function.comp_apply, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine forall₂_congr fun s _ => ?_
  rw [← isTI_iff, List.length_eq_zero_iff]
  cases (plabelBits s.label).headD false <;> simp

theorem headVarsB_iff (σ σ' : Pattern) :
    headVarsB (pser σ) (pser σ') = true ↔ ∀ l ∈ σ'.labels, l.IsVar → l ∈ σ.labels := by
  rw [headVarsB, labels_eq_ser, labels_eq_ser]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_true_eq, List.mem_map]
  constructor
  · rintro h l ⟨⟨l', k⟩, hk, rfl⟩ hvar
    have := h (plabelBits l', k) (List.mem_map.2 ⟨_, hk, rfl⟩)
    rcases this with h1 | ⟨u, hu, hu'⟩
    · exact absurd ((isVarB_iff l').2 hvar) (by simp [h1])
    · obtain ⟨⟨l'', k''⟩, hk'', rfl⟩ := List.mem_map.1 hu
      have : l'' = l' := plabelBits_injective hu'
      subst this
      exact ⟨_, hk'', rfl⟩
  · rintro h t ht
    obtain ⟨⟨l, k⟩, hk, rfl⟩ := List.mem_map.1 ht
    by_cases hv : isVarB (plabelBits l) = true
    · right
      obtain ⟨⟨l', k'⟩, hk', rfl⟩ := h l ⟨_, hk, rfl⟩ ((isVarB_iff l).1 hv)
      exact ⟨_, List.mem_map.2 ⟨_, hk', rfl⟩, rfl⟩
    · left; simpa using hv

theorem rootIntB_iff (σ : Pattern) : rootIntB (pser σ) = true ↔ IsIntRoot σ := by
  obtain ⟨l, cs⟩ := σ
  rw [rootIntB, pser_node, List.headD_cons, isIntB_iff]
  cases l <;> simp [IsIntRoot]

end Proof
