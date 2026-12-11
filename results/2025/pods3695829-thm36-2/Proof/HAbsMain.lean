import Proof.HFwd8

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem cntD_empty (g : GFact (Cst A)) (hp : g.pred ≠ 10 ∧ g.pred ≠ 11) :
    cntD (fun _ => False) g = hMult g := by
  have hU : ∀ x : A, Ud (fun _ => False) x = cntU x := by
    intro x; unfold Ud cntU; congr 1; ext y; simp
  have hK : Kd (fun _ : A => False) = cntK A := by
    unfold Kd cntK; congr 1; ext y; simp
  have h0 : ¬(g.pred = 10 ∨ g.pred = 11) := by omega
  by_cases h1 : g.pred = 12 ∨ g.pred = 13
  · simp only [cntD, hMult, h0, h1, ↓reduceIte]
    cases headVar g.args <;> simp [hU]
  · by_cases h2 : g.pred = 14 ∨ g.pred = 15
    · simp only [cntD, hMult, h0, h1, h2, ↓reduceIte]
      cases headVar g.args <;> simp [hU]
    · simp only [cntD, hMult, h0, h1, h2, ↓reduceIte, hK]

theorem root_unique (hwf : QsatWf A) {g g' : GFact (Cst A)} (hg : HDb g) (hg' : HDb g')
    (hp : g.pred = 10 ∨ g.pred = 11) (hp' : g'.pred = 10 ∨ g'.pred = 11) : g = g' := by
  cases hg <;> cases hg' <;> simp at hp hp' ⊢
  · exact qfirst_unique hwf (by assumption) (by assumption)
  · rename_i x hx u hn _; exact hn x hx.1
  · rename_i u hn _ x hx; exact hn x hx.1
  · exact clStart_unique (by assumption) (by assumption)

theorem hMult_pos {g : GFact (Cst A)} (hg : HDb g) : 0 < hMult g := by
  cases hg <;> simp [hMult, headVar]

theorem fwd [Finite A] (hwf : QsatWf A) (h : QsatWins (fun _ : A => False) (fun _ : A => False)) :
    (absInst A).Yes qH := by
  have hP : Prefix (fun _ : A => False) := ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩
  obtain ⟨T0, hpt, hnr, hlab, hcnt, hlP, hlC⟩ := fwd_main hwf h hP
  -- the root fact and the root rule
  have hroot : ∃ (g : GFact (Cst A)) (σ : Rule) (hh : ℕ → Cst A), HDb g ∧ g.pred ≤ 11 ∧
      σ ∈ prog ∧ ginst hh σ.head = ⟨0, [.s]⟩ ∧
      σ.body.map (ginst hh) = [g, T0.label] := by
    by_cases hv : ∃ x : A, IsQVar x
    · obtain ⟨x1, hx1⟩ := qfirst_exists hwf hv
      have hl := hlP x1 ⟨hx1.1, id, fun y hy _ => hx1.2 y hy⟩
      refine ⟨⟨10, [.s, .var x1]⟩, r1, fun v => if v = 0 then .s else .var x1, .st x1 hx1,
        by simp, r1_mem, by simp [ginst, r1], ?_⟩
      simp [ginst, r1, hl]
    · obtain ⟨u0, hu0⟩ := clStart_exists (A := A)
      have hnv : NoVar A := fun x hx => hv ⟨x, hx⟩
      have hl := hlC (fun x hx => absurd hx (hnv x)) u0 hu0
      refine ⟨⟨11, [.s, u0]⟩, r2, fun v => if v = 0 then .s else u0, .st0 u0 hnv hu0,
        by simp, r2_mem, by simp [ginst, r2], ?_⟩
      simp [ginst, r2, hl]
  obtain ⟨g0, σ, hh, hg0, hg0p, hσ, hhead, hbody⟩ := hroot
  have hsdom : (absInst A).InDom (.s : Cst A) := by
    refine inDom_of hg0 ?_
    rcases hdb_pred hg0 |>.lt_or_eq with h | h
    · have : g0.pred = 11 := by omega
      obtain ⟨p, l⟩ := g0
      simp only at this; subst this
      obtain ⟨u, rfl, -⟩ := hdb11.mp hg0; simp
    · obtain ⟨p, l⟩ := g0
      simp only at h; subst h
      obtain ⟨x, rfl, -⟩ := hdb10.mp hg0; simp
  let T : GTree (Cst A) := .node ⟨0, [.s]⟩ [.node g0 [], T0]
  have hT : (absInst A).IsPT qH T := by
    refine .step _ _ σ hh ⟨har0, by simpa using hsdom⟩ (by simp) hσ hhead.symm ?_ ?_
    · simp [hbody]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact pt_leaf hg0
      · exact hpt
  have hcntT : ∀ g, HDb g → T.leaves.count g = hMult g := by
    intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg]
    by_cases hp : g.pred = 10 ∨ g.pred = 11
    · have h0 : cntD (fun _ : A => False) g = 0 := by unfold cntD; rw [if_pos hp]
      rw [h0, add_zero]
      have hm : hMult g = 1 := by unfold hMult; rw [if_pos hp]
      have hp0 : g0.pred = 10 ∨ g0.pred = 11 := by have := hdb_pred hg0; omega
      rw [hm, if_pos (root_unique hwf hg0 hg hp0 hp)]
    · have hne : g0 ≠ g := by
        rintro rfl
        have := hdb_pred hg0
        omega
      rw [if_neg hne, zero_add, cntD_empty g (by omega)]
  refine ⟨[.s], rfl, T, hT, rfl, ?_, ?_, ?_⟩
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf]; intro he; have := hdb_pred hg0; rw [← he] at this; simp at this
      · intro ho
        rcases hlab _ ho with ⟨y, -, hq1 | ⟨b', hq1⟩⟩ | hq1 | hq1 | ⟨w, b', hq1, -⟩ <;>
          simp at hq1
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact nonrec_leaf _
      · exact hnr
  · intro a
    constructor
    · intro ha
      exact (hT.leaves a ha).1
    · intro ha
      have := hcntT a ha
      apply List.count_pos_iff.mp
      rw [this]
      exact hMult_pos ha
  · intro a ha
    exact hcntT a ha

/-- **Correctness of the abstract instance.** -/
theorem abs_correct [Finite A] (hwf : QsatWf A) :
    QsatWins (fun _ : A => False) (fun _ : A => False) ↔ (absInst A).Yes qH :=
  ⟨fwd hwf, back hwf⟩

end Hard
