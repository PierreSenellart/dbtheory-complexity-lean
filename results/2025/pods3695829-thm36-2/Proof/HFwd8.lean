import Proof.HFwd7

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem pnode_lab {D τ : A → Prop} {x : A} (hx : QLeast D x) {b : Bool}
    {g : GFact (Cst A)}
    (h : g = ⟨2, [.var x, encB b]⟩ ∨ 10 ≤ g.pred ∨ NLab (qAdd D x) (qUpd τ x b) g) :
    NLab D τ g ∧ g ≠ ⟨1, [.var x]⟩ := by
  rcases h with rfl | h | h
  · exact ⟨Or.inl ⟨x, hx.2.1, Or.inr ⟨_, rfl⟩⟩, by simp⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h)), fun he => by rw [he] at h; simp at h⟩
  · refine ⟨nlab_mono hx.2.1 b h, fun he => ?_⟩
    subst he
    rcases h with ⟨y, hy, hg⟩ | h | h | ⟨w, b', he, -⟩
    · rcases hg with hg | ⟨b', hg⟩
      · simp only [GFact.mk.injEq, List.cons.injEq, Cst.var.injEq, and_true, true_and] at hg
        exact hy (Or.inl hg.symm)
      · simp at hg
    · simp at h
    · simp at h
    · simp at he

theorem fwd_ex [Finite A] (hwf : QsatWf A) {D τ : A → Prop} (hP : Prefix D) {x : A}
    (hx : QLeast D x) (hq : ¬ IsQAll x) (b : Bool) {T' : GTree (Cst A)}
    (hT' : NextOK (qAdd D x) (qUpd τ x b) T') : ∃ T, NextOK D τ T := by
  obtain ⟨apt, anr, alab, acnt⟩ := anode hwf hP hx b hT'
  have hQdb : HDb (⟨12, [.var x, .z, .o]⟩ : GFact (Cst A)) := .qe x hx.1 hq
  let h : ℕ → Cst A := fun v => if v = 1 then .var x else if v = 3 then .z else .o
  refine ⟨.node ⟨1, [.var x]⟩ [.node ⟨12, [.var x, .z, .o]⟩ [],
    .node ⟨2, [.var x, encB b]⟩ [.node (Ff x) [], T'] ], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbase : (absInst A).InBase qH ⟨1, [.var x]⟩ := ⟨har1, by simpa using inDom_var hx.1⟩
    cases b
    · refine .step _ _ r3 h hbase (by simp) r3_mem (by simp [ginst, r3, h]) ?_ ?_
      · simp [ginst, r3, h, encB]
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact pt_leaf hQdb
        · exact apt
    · refine .step _ _ r4 h hbase (by simp) r4_mem (by simp [ginst, r4, h]) ?_ ?_
      · simp [ginst, r4, h, encB]
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact pt_leaf hQdb
        · exact apt
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf]; simp
      · intro ho; exact (pnode_lab hx (alab _ ho)).2 rfl
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact nonrec_leaf _
      · exact anr
  · intro g hg
    rw [occ_node] at hg
    rcases hg with rfl | ⟨t, ht, hg⟩
    · exact Or.inl ⟨x, hx.2.1, Or.inl rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf] at hg; subst hg; exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact (pnode_lab hx (alab g hg)).1
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      acnt g hg]
    rw [cnt_gen hwf hP hx 1 (by simp [Univ, hq]) hg, Qf_ex hq]
    ring
  · intro x' hx'
    rw [hx'.unique hwf hx]; rfl
  · intro hfull; exact absurd (hfull x hx.1) hx.2.1

theorem fwd_all [Finite A] (hwf : QsatWf A) {D τ : A → Prop} (hP : Prefix D) {x : A}
    (hx : QLeast D x) (hq : IsQAll x) {T0 T1 : GTree (Cst A)}
    (hT0 : NextOK (qAdd D x) (qUpd τ x false) T0)
    (hT1 : NextOK (qAdd D x) (qUpd τ x true) T1) : ∃ T, NextOK D τ T := by
  obtain ⟨apt0, anr0, alab0, acnt0⟩ := anode hwf hP hx false hT0
  obtain ⟨apt1, anr1, alab1, acnt1⟩ := anode hwf hP hx true hT1
  have hQdb : HDb (⟨13, [.var x, .z, .o]⟩ : GFact (Cst A)) := .qa x hx.1 hq
  let h : ℕ → Cst A := fun v => if v = 1 then .var x else if v = 3 then .z else .o
  refine ⟨.node ⟨1, [.var x]⟩ [.node ⟨13, [.var x, .z, .o]⟩ [],
    .node ⟨2, [.var x, encB false]⟩ [.node (Ff x) [], T0] ,
    .node ⟨2, [.var x, encB true]⟩ [.node (Ff x) [], T1] ], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbase : (absInst A).InBase qH ⟨1, [.var x]⟩ := ⟨har1, by simpa using inDom_var hx.1⟩
    refine .step _ _ r5 h hbase (by simp) r5_mem (by simp [ginst, r5, h]) ?_ ?_
    · simp [ginst, r5, h, encB]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact pt_leaf hQdb
      · exact apt0
      · exact apt1
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf]; simp
      · intro ho; exact (pnode_lab hx (alab0 _ ho)).2 rfl
      · intro ho; exact (pnode_lab hx (alab1 _ ho)).2 rfl
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nonrec_leaf _
      · exact anr0
      · exact anr1
  · intro g hg
    rw [occ_node] at hg
    rcases hg with rfl | ⟨t, ht, hg⟩
    · exact Or.inl ⟨x, hx.2.1, Or.inl rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf] at hg; subst hg; exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact (pnode_lab hx (alab0 g hg)).1
      · exact (pnode_lab hx (alab1 g hg)).1
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      acnt0 g hg, acnt1 g hg]
    rw [cnt_gen hwf hP hx 2 (by simp [Univ, hq, hx.1]) hg, Qf_all hq]
    ring
  · intro x' hx'
    rw [hx'.unique hwf hx]; rfl
  · intro hfull; exact absurd (hfull x hx.1) hx.2.1

theorem fwd_main [Finite A] (hwf : QsatWf A) {D τ : A → Prop} (h : QsatWins D τ) :
    Prefix D → ∃ T, NextOK D τ T := by
  induction h with
  | leaf hD hm => exact fun _ => fwd_leaf hwf hD hm
  | ex hx hq b _ ih =>
    intro hP
    obtain ⟨T', hT'⟩ := ih (prefix_step hwf hP hx)
    exact fwd_ex hwf hP hx hq b hT'
  | all hx hq _ ih =>
    intro hP
    obtain ⟨T0, hT0⟩ := ih false (prefix_step hwf hP hx)
    obtain ⟨T1, hT1⟩ := ih true (prefix_step hwf hP hx)
    exact fwd_all hwf hP hx hq hT0 hT1

end Hard
