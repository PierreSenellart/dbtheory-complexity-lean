import Proof.MAbs3

open Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {α : Type} [Inhabited α]

theorem good_of_reach (X : Inst α) {s sf : State q α} (h : Relation.ReflTransGen (AStep q X) s sf)
    (hg : Good q X sf) : Good q X s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hg
  | head hst _ ih => exact good_of_step X hst ih

theorem good_accept (X : Inst α) {s : State q α} (h : Accept s) : Good q X s := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun F hF => by rw [h1] at hF; simp at hF, [], ?_, fun γ => by simp [h2]⟩
  rw [h1]; exact .nil

/-- **Correctness of the abstract machine.** -/
theorem yes_iff_run (X : Inst α) (hX : ∀ β, X.db β → ¬ IsIdb q β.pred)
    (hpos : ∀ β, X.inBag β → 0 < X.mult β) :
    X.Yes q ↔ ∃ s0 sf, Init q X s0 ∧ Accept sf ∧ Relation.ReflTransGen (AStep q X) s0 sf := by
  constructor
  · rintro ⟨t, ht, T, hT, hl, hnr, hbag⟩
    rcases pt_inv hT with ⟨b, rfl, -, hdb⟩ | ⟨b, cs, σ0, h0, rfl, hbase, hne, hσ, hb, hcs, hch⟩
    · exfalso
      simp only [GTree.label_node] at hl
      subst hl
      exact hX _ hdb q.answer_idb
    simp only [GTree.label_node] at hl
    subst hl
    let F0 : Frame q α := ⟨⟨σ0, hσ⟩, yOfN ⟨σ0, hσ⟩ h0, 0⟩
    have hF0f : F0.fact = ⟨q.answer, t⟩ := by
      show ginst (hOfN ⟨σ0, hσ⟩ (yOfN ⟨σ0, hσ⟩ h0)) σ0.head = _
      rw [ginst_hOfN_yOfN ⟨σ0, hσ⟩ h0 List.mem_cons_self]
      exact hb.symm
    have hF0i : F0.items = cs.map GTree.label := by
      simp only [Frame.items, Frame.h, F0, List.drop_zero, hcs]
      exact List.map_congr_left fun b hb => ginst_hOfN_yOfN ⟨σ0, hσ⟩ h0 (List.mem_cons_of_mem _ hb)
    let s0 : State q α := ([F0], fun γ => if X.inBag γ then X.mult γ else 0)
    have hinit : Init q X s0 := ⟨F0, t, rfl, rfl, ht, hF0f, hF0f ▸ hbase, rfl⟩
    have hgood : GoodW q X s0 cs := by
      refine ⟨fun F hF => by
        simp only [s0, List.mem_singleton] at hF; subst hF; simp [F0], ?_, fun γ => ?_⟩
      · simp only [s0, pendAux, List.nil_append, List.append_nil]
        rw [fa_map_left, hF0i]
        refine fa_of_map rfl fun c hc => ⟨hch c hc, rfl, hnr.child hc, fun b hbm ho => ?_,
          fun l hl => (hbag.1 l).mp ?_⟩
        · simp only [List.mem_singleton] at hbm
          rw [hbm, hF0f] at ho
          exact hnr.not_occ hc ho
        · rw [GTree.leaves_flat _ _ hne, List.mem_flatMap]; exact ⟨c, hc, hl⟩
      · rw [← count_node_sum _ _ hne]
        simp only [s0]
        split_ifs with hγ
        · exact hbag.2 γ hγ
        · exact List.count_eq_zero.mpr fun hm => hγ ((hbag.1 γ).mp hm)
    obtain ⟨sf, hsf, hr⟩ := reach_of_good X hX _ s0 cs le_rfl hgood
    exact ⟨s0, sf, hinit, hsf, hr⟩
  · rintro ⟨s0, sf, ⟨F0, t, h1, hj, ht, hf, hbase, h2⟩, hacc, hr⟩
    obtain ⟨-, ts, hfa, hcnt⟩ := good_of_reach X hr (good_accept X hacc)
    rw [h1] at hfa
    simp only [pendAux, List.nil_append, List.append_nil] at hfa
    rw [fa_map_left] at hfa
    have hok := okp_node X hj hbase (anc := []) (by simp) (by simpa using hfa)
    obtain ⟨hpt, -, hnr, -, hleaves⟩ := hok
    have hne : ts ≠ [] := by
      intro he; subst he
      have hlab : ([] : List (GTree α)).map GTree.label = F0.items :=
        fa_map_eq (List.Forall₂.imp (fun b t (h : OKp q X _ t) => h.2.1) hfa)
      simp [Frame.items, hj] at hlab
      exact q.body_nonempty F0.σ.1 F0.σ.2 hlab
    have hc : ∀ γ, (GTree.node F0.fact ts).leaves.count γ = s0.2 γ := by
      intro γ; rw [count_node_sum _ _ hne, hcnt]
    refine ⟨t, ht, .node F0.fact ts, hpt, by simp [hf], hnr, ?_, ?_⟩
    · intro a
      refine ⟨hleaves a, fun ha => ?_⟩
      apply List.count_pos_iff.mp
      rw [hc, h2]; simp only [ha, ↓reduceIte]; exact hpos a ha
    · intro a ha
      rw [hc, h2]; simp [ha]

end Mem
