import Proof.MAbs2

open Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {α : Type} [Inhabited α]

mutual
def gsize : GTree α → ℕ
  | .node _ cs => 1 + gsizeL cs
def gsizeL : List (GTree α) → ℕ
  | [] => 0
  | c :: cs => gsize c + gsizeL cs
end

theorem gsizeL_append (l1 l2 : List (GTree α)) : gsizeL (l1 ++ l2) = gsizeL l1 + gsizeL l2 := by
  induction l1 with
  | nil => simp [gsizeL]
  | cons c l ih => simp [gsizeL, ih]; omega

theorem fa_of_map {P : GFact α → GTree α → Prop} : ∀ {cs : List (GTree α)} {l : List (GFact α)},
    cs.map GTree.label = l → (∀ c ∈ cs, P c.label c) → List.Forall₂ P l cs
  | [], [], _, _ => .nil
  | c :: cs, b :: l, h, hP => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact .cons (hP c (by simp)) (fa_of_map h fun d hd => hP d (by simp [hd]))

variable (q) in
def GoodW (X : Inst α) (s : State q α) (ts : List (GTree α)) : Prop :=
  (∀ F ∈ s.1, F.j ≤ F.σ.1.body.length) ∧ List.Forall₂ (OKp q X) (pendAux [] s.1) ts ∧
    ∀ γ, (ts.map fun T => T.leaves.count γ).sum = s.2 γ

theorem pt_inv {X : Inst α} {T : GTree α} (h : X.IsPT q T) :
    (∃ a, T = .node a [] ∧ X.InBase q a ∧ X.db a) ∨
    (∃ a cs σ hh, T = .node a cs ∧ X.InBase q a ∧ cs ≠ [] ∧ σ ∈ q.program ∧
      a = ginst hh σ.head ∧ cs.map GTree.label = σ.body.map (ginst hh) ∧
      ∀ c ∈ cs, X.IsPT q c) := by
  cases h with
  | leaf a hb hd => exact Or.inl ⟨a, rfl, hb, hd⟩
  | step a cs σ hh hb hne hσ ha hcs hch => exact Or.inr ⟨a, cs, σ, hh, rfl, hb, hne, hσ, ha, hcs, hch⟩

/-- **Completeness**: from a good state, the machine can reach an accepting state. -/
theorem reach_of_good (X : Inst α) (hX : ∀ β, X.db β → ¬ IsIdb q β.pred) :
    ∀ n (s : State q α) ts, 2 * gsizeL ts + s.1.length ≤ n → GoodW q X s ts →
      ∃ sf, Accept sf ∧ Relation.ReflTransGen (AStep q X) s sf := by
  intro n
  induction n with
  | zero =>
    intro s ts hn hg
    have h1 : s.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨-, hfa, hcnt⟩ := hg
    rw [h1] at hfa
    simp only [pendAux] at hfa
    have : ts = [] := List.forall₂_nil_left_iff.mp hfa
    subst this
    exact ⟨s, ⟨h1, fun γ => by rw [← hcnt γ]; rfl⟩, .refl⟩
  | succ n ih =>
    intro s ts hn hg
    obtain ⟨hbd, hfa, hcnt⟩ := hg
    rcases List.eq_nil_or_concat s.1 with h1 | ⟨pre, F, h1⟩
    · rw [h1] at hfa
      simp only [pendAux] at hfa
      have : ts = [] := List.forall₂_nil_left_iff.mp hfa
      subst this
      exact ⟨s, ⟨h1, fun γ => by rw [← hcnt γ]; rfl⟩, .refl⟩
    rw [List.concat_eq_append] at h1
    have hFj := hbd F (by rw [h1]; simp)
    rcases eq_or_lt_of_le hFj with hj | hj
    · -- pop
      let s' : State q α := (pre, s.2)
      have hstep : AStep q X s s' := ⟨pre, F, h1, Or.inl ⟨hj, rfl, rfl⟩⟩
      have hg' : GoodW q X s' ts := by
        refine ⟨fun G hG => hbd G (by rw [h1]; exact List.mem_append_left _ hG), ?_, hcnt⟩
        rw [h1, pend_top, items_of_end hj, List.map_nil, List.append_nil] at hfa
        exact hfa
      obtain ⟨sf, hsf, hr⟩ := ih s' ts (by
        rw [h1] at hn; simp only [List.length_append, List.length_cons, List.length_nil] at hn
        show 2 * gsizeL ts + pre.length ≤ n; omega) hg'
      exact ⟨sf, hsf, .head hstep hr⟩
    · -- the next child of the top frame
      obtain ⟨a, ha⟩ : ∃ a, F.σ.1.body[F.j]? = some a := ⟨_, List.getElem?_eq_getElem hj⟩
      rw [h1, pend_top, items_of_get ha] at hfa
      simp only [List.map_cons] at hfa
      obtain ⟨ts1, tsr, rfl, h1t, hr⟩ := fa_split hfa
      cases hr with
      | cons hT h2 =>
      rename_i T ts2
      obtain ⟨hTpt, hTl, hTnr, hTanc, hTbag⟩ := hT
      by_cases hidb : IsIdb q a.pred
      · -- push
        rcases pt_inv hTpt with ⟨b, rfl, -, hdb⟩ | ⟨b, cs, σ'', hh, rfl, hbase, hne, hσ, hb, hcs, hch⟩
        · have hb' : b = ginst F.h a := hTl
          subst hb'
          exact absurd hidb (hX _ hdb)
        simp only [GTree.label_node] at hTl
        subst hTl
        let F' : Frame q α := ⟨⟨σ'', hσ⟩, yOfN ⟨σ'', hσ⟩ hh, 0⟩
        have hF'f : F'.fact = ginst F.h a := by
          show ginst (hOfN ⟨σ'', hσ⟩ (yOfN ⟨σ'', hσ⟩ hh)) σ''.head = _
          rw [ginst_hOfN_yOfN ⟨σ'', hσ⟩ hh List.mem_cons_self]
          exact hb.symm
        have hF'i : F'.items = cs.map GTree.label := by
          simp only [Frame.items, Frame.h, F', List.drop_zero, hcs]
          exact List.map_congr_left fun b hb =>
            ginst_hOfN_yOfN ⟨σ'', hσ⟩ hh (List.mem_cons_of_mem _ hb)
        have hnot : ginst F.h a ∉ s.1.map Frame.fact := by
          intro hm
          rw [h1] at hm
          exact hTanc _ (by simpa using hm) (.root _ _)
        let s' : State q α := (pre ++ [F.next, F'], s.2)
        have hstep : AStep q X s s' :=
          ⟨pre, F, h1, Or.inr ⟨a, ha, Or.inl ⟨hidb, hbase, hnot, F', rfl, hF'f, rfl, rfl⟩⟩⟩
        have hcsfa : List.Forall₂ (OKp q X)
            (F'.items.map fun β => (β, pre.map Frame.fact ++ [F.fact] ++ [F'.fact])) cs := by
          rw [fa_map_left, hF'i]
          refine fa_of_map rfl fun c hc => ?_
          refine ⟨hch c hc, rfl, hTnr.child hc, fun b hbm ho => ?_, fun l hl => ?_⟩
          · rcases List.mem_append.mp hbm with hbm | hbm
            · exact hTanc b hbm (.child _ _ _ c hc ho)
            · rw [List.mem_singleton] at hbm
              rw [hbm, hF'f] at ho
              exact hTnr.not_occ hc ho
          · exact hTbag l (by
              rw [GTree.leaves_flat _ _ hne, List.mem_flatMap]; exact ⟨c, hc, hl⟩)
        have hg' : GoodW q X s' (ts1 ++ ts2 ++ cs) := by
          refine ⟨fun G hG => ?_, ?_, fun γ => ?_⟩
          · simp only [s', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
            rcases hG with hG | rfl | rfl
            · exact hbd G (by rw [h1]; exact List.mem_append_left _ hG)
            · simp only [Frame.next]; omega
            · simp [F']
          · show List.Forall₂ _ (pendAux [] (pre ++ [F.next, F'])) (ts1 ++ ts2 ++ cs)
            rw [pend_top2, List.append_assoc ts1]
            simp only [Frame.next_fact] at h2 ⊢
            exact fa_append h1t (fa_append h2 hcsfa)
          · rw [← hcnt γ]
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
              count_node_sum _ _ hne]
            omega
        obtain ⟨sf, hsf, hr⟩ := ih s' (ts1 ++ ts2 ++ cs) (by
          rw [h1] at hn
          simp only [s', gsizeL_append, gsizeL, gsize, List.length_append, List.length_cons,
            List.length_nil] at hn ⊢
          omega) hg'
        exact ⟨sf, hsf, .head hstep hr⟩
      · -- leaf
        rcases pt_inv hTpt with ⟨b, rfl, hbase, hdb⟩ | ⟨b, cs, σ'', hh, rfl, -, -, hσ, hb, -, -⟩
        · simp only [GTree.label_node] at hTl
          subst hTl
          have hbag : X.inBag (ginst F.h a) := hTbag _ (by simp [GTree.leaves])
          have hpos : 0 < s.2 (ginst F.h a) := by
            rw [← hcnt]
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
              GTree.leaves, List.count_singleton, beq_self_eq_true, ↓reduceIte]
            omega
          let s' : State q α := (pre ++ [F.next],
            Function.update s.2 (ginst F.h a) (s.2 (ginst F.h a) - 1))
          have hstep : AStep q X s s' :=
            ⟨pre, F, h1, Or.inr ⟨a, ha, Or.inr ⟨hidb, hbase, hdb, hbag, hpos, rfl, rfl⟩⟩⟩
          have hg' : GoodW q X s' (ts1 ++ ts2) := by
            refine ⟨fun G hG => ?_, ?_, fun γ => ?_⟩
            · simp only [s', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
              rcases hG with hG | rfl
              · exact hbd G (by rw [h1]; exact List.mem_append_left _ hG)
              · simp only [Frame.next]; omega
            · simp only [s']
              rw [pend_top]
              simp only [Frame.next_fact] at h2 ⊢
              exact fa_append h1t h2
            · have hc := hcnt γ
              simp only [s', List.map_append, List.map_cons, List.sum_append, List.sum_cons,
                GTree.leaves, List.count_singleton] at hc ⊢
              by_cases hγ : γ = ginst F.h a
              · subst hγ
                simp only [beq_self_eq_true, ↓reduceIte] at hc
                rw [Function.update_self]; omega
              · rw [Function.update_of_ne hγ]
                have : ¬ ((ginst F.h a) == γ) = true := by simpa using Ne.symm hγ
                simp only [this, Bool.false_eq_true, ↓reduceIte] at hc
                omega
          obtain ⟨sf, hsf, hr⟩ := ih s' (ts1 ++ ts2) (by
            rw [h1] at hn
            simp only [s', gsizeL_append, gsizeL, gsize, List.length_append, List.length_cons,
              List.length_nil] at hn ⊢
            omega) hg'
          exact ⟨sf, hsf, .head hstep hr⟩
        · exfalso
          simp only [GTree.label_node] at hTl
          apply hidb
          have : a.pred = σ''.head.pred := by
            have := congrArg GFact.pred hTl; rw [hb] at this; simpa [ginst] using this.symm
          rw [this]; exact ⟨σ'', hσ, rfl⟩

end Mem
