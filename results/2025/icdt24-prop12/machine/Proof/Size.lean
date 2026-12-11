import Proof.Complete

/-!
# Size of the witness
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

mutual
theorem instF_infix (θ : Valuation) : ∀ σ : Pattern, σ.WellFormed →
    ∀ c ∈ σ.subtrees, serF (instF θ c) <:+: serF (instF θ σ)
  | .node l cs, hwf, c, hc => by
    rw [OTreeLemmas.subtrees_node, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact List.infix_refl _
    · have hcs := ((wf_node _ _).1 hwf).2
      have ih := instL_infix θ cs hcs c hc
      cases l with
      | sym a =>
        simp only [instF, serF_singleton, ser]
        exact ih.trans (List.infix_cons (List.infix_refl _))
      | nodeVar x =>
        simp only [instF, serF_singleton, ser]
        exact ih.trans (List.infix_cons (List.infix_refl _))
      | treeVar X =>
        have h0 := ((wf_node _ _).1 hwf).1 trivial
        subst h0; simp at hc
      | intVar Z =>
        have h0 := ((wf_node _ _).1 hwf).1 trivial
        subst h0; simp at hc

theorem instL_infix (θ : Valuation) : ∀ cs : List Pattern, (∀ c ∈ cs, c.WellFormed) →
    ∀ c ∈ cs.flatMap OTree.subtrees, serF (instF θ c) <:+: serF (instL θ cs)
  | [], _, c, hc => by simp at hc
  | c₀ :: cs, hwf, c, hc => by
    rw [List.flatMap_cons, List.mem_append] at hc
    rw [instL, serF_append]
    rcases hc with hc | hc
    · exact (instF_infix θ c₀ (hwf c₀ List.mem_cons_self) c hc).trans (List.infix_append_left ..)
    · exact (instL_infix θ cs (fun c h => hwf c (List.mem_cons_of_mem _ h)) c hc).trans
        (List.suffix_append _ _).isInfix
end

theorem length_encList_le_of_forall {α : Type} (e : α ↪ List Bool) (B : ℕ) :
    ∀ L : List α, (∀ a ∈ L, (e a).length ≤ B) → (encList e L).length ≤ L.length * (2 * B + 1)
  | [], _ => by simp
  | a :: L, h => by
    rw [length_encList_cons]
    have h1 := h a List.mem_cons_self
    have h2 := length_encList_le_of_forall e B L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem valOf_le (θ : Valuation) (σ : Pattern) (hwf : σ.WellFormed) (M : ℕ)
    (hM : (encList encTTok (serF (instF θ σ))).length ≤ M) (l : PLabel) (hl : l ∈ σ.labels) :
    (encList (encList encTTok) (valOf θ l)).length ≤ 3 * M + 8 := by
  rw [labels_eq_subtrees, List.mem_map] at hl
  obtain ⟨⟨l', cs⟩, hc, rfl⟩ := hl
  have hinf := instF_infix θ σ hwf _ hc
  have hM' := (length_encList_infix encTTok hinf).trans hM
  simp only [OTree.label]
  cases l' with
  | sym a => simp [valOf]
  | nodeVar x =>
    simp only [instF, serF_singleton, ser, length_encList_cons, encTTok, encPair_apply,
      List.length_append, length_frame] at hM'
    simp only [valOf, length_encList_cons, encList_nil, List.length_nil, encTTok,
      encPair_apply, List.length_append, length_frame]
    simp only [length_encNat', Nat.size_zero] at hM' ⊢
    omega
  | treeVar X =>
    simp only [instF, serF_singleton] at hM'
    simp only [valOf, length_encList_cons, encList_nil, List.length_nil]
    omega
  | intVar Z =>
    simp only [instF] at hM'
    simp only [valOf]
    have h1 := length_encList' (encList encTTok) ((θ.intVal Z).map ser)
    have h2 : serF (θ.intVal Z) = ((θ.intVal Z).map ser).flatten := by
      rw [serF_eq_flatMap, List.flatMap_def]
    have h3 := length_encList_flatten encTTok ((θ.intVal Z).map ser)
    rw [← h2] at h3
    have h4 : (θ.intVal Z).length ≤ (serF (θ.intVal Z)).length := length_le_serF _
    have h5 := length_encList' encTTok (serF (θ.intVal Z))
    simp only [List.length_map] at h1
    omega

theorem witness_size (i : Instance) (h : IsYes i) :
    ∃ w, checkF (toX i, w) = true ∧
      (encW w).length ≤ 64 * ((encX (toX i)).length + 1) ^ 2 := by
  have hwf := h.1
  obtain ⟨s, θ, v, P, -, hsb, hser, hcheck⟩ := checkF_complete i h
  refine ⟨_, hcheck, ?_⟩
  set N := (encX (toX i)).length
  have hNT : (encList encTTok (ser i.source)).length ≤ N :=
    le_trans (length_le_encPair_left (encList encTTok) (encList encTTok) (ser i.source, ser i.target))
      (le_trans (length_le_encPair_right (encList encPTok) _ (pser i.head, (ser i.source, ser i.target)))
        (length_le_encPair_right (encList encPTok) _ (toX i)))
  have hNS : (encList encPTok (pser i.body)).length ≤ N :=
    length_le_encPair_left _ _ (toX i)
  have hP : P.length ≤ N := by
    have h1 : P.length ≤ (ser i.source).length := by
      have := congrArg List.length hser
      simp only [List.length_append] at this; omega
    have h2 := length_encList' encTTok (ser i.source)
    omega
  have hM : (encList encTTok (serF (instF θ i.body))).length ≤ N := by
    rw [hsb, serF_singleton]
    refine le_trans (length_encList_infix encTTok ?_) hNT
    rw [hser]
    exact ⟨P, _, rfl⟩
  have hentry : ∀ e ∈ mkE θ i.body, (encE e).length ≤ 5 * N + 9 := by
    intro e he
    simp only [mkE, List.mem_map, List.mem_filter] at he
    obtain ⟨l, ⟨hl, -⟩, rfl⟩ := he
    have h1 := valOf_le θ i.body hwf N hM l hl
    have h2 : (plabelBits l).length ≤ N := by
      rw [labels_eq_ser, List.mem_map] at hl
      obtain ⟨⟨l', k⟩, hk, rfl⟩ := hl
      have hmem : (plabelBits l', k) ∈ pser i.body := List.mem_map.2 ⟨_, hk, rfl⟩
      have := length_le_encList_of_mem encPTok hmem
      have h3 : (encPTok (plabelBits l', k)).length =
          2 * (plabelBits l').length + 1 + (encNat k).length := by
        simp [encPTok]
      show (plabelBits l').length ≤ N
      omega
    simp only [encE, encPair_apply, List.length_append, length_frame, encBits_apply]
    omega
  have hlen : (mkE θ i.body).length ≤ N := by
    have h1 : (mkE θ i.body).length ≤ i.body.labels.length := by
      simp only [mkE, List.length_map]; exact List.length_filter_le _ _
    have h2 : i.body.labels.length = (pser i.body).length := by
      rw [labels_eq_ser, pser]; simp
    have h3 := length_encList' encPTok (pser i.body)
    omega
  have hE := length_encList_le_of_forall encE (5 * N + 9) _ hentry
  simp only [encW, encPair_apply, List.length_append, length_frame, encUnary_apply,
    List.length_replicate]
  have : (mkE θ i.body).length * (2 * (5 * N + 9) + 1) ≤ N * (2 * (5 * N + 9) + 1) :=
    Nat.mul_le_mul_right _ hlen
  nlinarith

end Proof
