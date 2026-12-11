import Proof.HFwd6

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem nlab_mono {D τ : A → Prop} {x : A} (hxD : ¬ D x) (b : Bool) {g : GFact (Cst A)}
    (h : NLab (qAdd D x) (qUpd τ x b) g) : NLab D τ g := by
  rcases h with ⟨y, hy, hg⟩ | h | h | ⟨w, b', rfl, hw, hne⟩
  · exact Or.inl ⟨y, fun h => hy (Or.inr h), hg⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · by_cases hwx : w = x
    · subst hwx; exact Or.inl ⟨w, hxD, Or.inr ⟨b', rfl⟩⟩
    · rcases hw with hw | hw
      · exact absurd hw hwx
      · exact Or.inr (Or.inr (Or.inr ⟨w, b', rfl, hw, by rwa [enc_qUpd_ne τ b hwx] at hne⟩))

theorem inDom_encB {x : A} (hx : IsQVar x) (b : Bool) : (absInst A).InDom (encB b) := by
  cases b
  · exact inDom_z hx
  · exact inDom_o hx

theorem anode [Finite A] (hwf : QsatWf A) {D τ : A → Prop} (hP : Prefix D) {x : A}
    (hx : QLeast D x) (b : Bool) {T' : GTree (Cst A)}
    (hT' : NextOK (qAdd D x) (qUpd τ x b) T') :
    (absInst A).IsPT qH (.node ⟨2, [.var x, encB b]⟩ [.node (Ff x) [], T']) ∧
    GNonRec (.node ⟨2, [.var x, encB b]⟩ [.node (Ff x) [], T']) ∧
    (∀ g, GOccurs g (.node ⟨2, [.var x, encB b]⟩ [.node (Ff x) [], T']) →
      g = ⟨2, [.var x, encB b]⟩ ∨ 10 ≤ g.pred ∨ NLab (qAdd D x) (qUpd τ x b) g) ∧
    (∀ g, HDb g → (GTree.node ⟨2, [.var x, encB b]⟩ [.node (Ff x) [], T']).leaves.count g =
      (if Ff x = g then 1 else 0) + cntD (qAdd D x) g) := by
  obtain ⟨hpt, hnr, hlab, hcnt, hlP, hlC⟩ := hT'
  have hbase : (absInst A).InBase qH ⟨2, [.var x, encB b]⟩ := by
    refine ⟨har2, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact inDom_var hx.1
    · exact inDom_encB hx.1 b
  have hFdb := hdb_Ff hwf hx.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases var_succ_or_last hwf hx.1 with ⟨y, hs⟩ | hl
    · have hy : QLeast (qAdd D x) y := by
        refine ⟨hs.2.1, ?_, fun w hw hwD hwy => ?_⟩
        · rintro (h | h)
          · exact hwf.irrefl x (h ▸ hs.2.2.1)
          · exact hx.2.1 (hP.2 y x h hx.1 hs.2.2.1)
        · have hne : w ≠ x := fun h => hwD (Or.inl h)
          exact hs.2.2.2 w hw (not_prec_of_least hwf hP hx hw (fun h => hwD (Or.inr h)) hne) hwy
      have hl' := hlP y hy
      rw [Ff_succ hwf hs] at hFdb ⊢
      let h : ℕ → Cst A := fun v => if v = 1 then .var x else if v = 3 then .z
        else if v = 4 then .o else .var y
      cases b
      · refine .step _ _ r6 h hbase (by simp) r6_mem (by simp [ginst, r6, h, encB]) ?_ ?_
        · simp [ginst, r6, h, hl']
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact pt_leaf hFdb
          · exact hpt
      · refine .step _ _ r7 h hbase (by simp) r7_mem (by simp [ginst, r7, h, encB]) ?_ ?_
        · simp [ginst, r7, h, hl']
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact pt_leaf hFdb
          · exact hpt
    · obtain ⟨u0, hu0⟩ := clStart_exists (A := A)
      have hfull : ∀ w, IsQVar w → qAdd D x w := by
        intro w hw
        rcases qlast_prec hwf hl hw with rfl | h
        · exact Or.inl rfl
        · by_contra hn
          exact hx.2.2 w hw (fun h' => hn (Or.inr h')) h
      have hl' := hlC hfull u0 hu0
      rw [Ff_last hl hu0] at hFdb ⊢
      let h : ℕ → Cst A := fun v => if v = 1 then .var x else if v = 3 then .z
        else if v = 4 then .o else u0
      cases b
      · refine .step _ _ r8 h hbase (by simp) r8_mem (by simp [ginst, r8, h, encB]) ?_ ?_
        · simp [ginst, r8, h, hl']
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact pt_leaf hFdb
          · exact hpt
      · refine .step _ _ r9 h hbase (by simp) r9_mem (by simp [ginst, r9, h, encB]) ?_ ?_
        · simp [ginst, r9, h, hl']
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact pt_leaf hFdb
          · exact hpt
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf]; intro h
        have := congrArg GFact.pred h
        rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this
      · intro ho
        rcases hlab _ ho with ⟨y, hy, hg⟩ | h | h | ⟨w, b', he, hw, hne⟩
        · rcases hg with hg | ⟨b', hg⟩
          · simp at hg
          · simp only [GFact.mk.injEq, List.cons.injEq, Cst.var.injEq, and_true, true_and] at hg
            exact hy (Or.inl hg.1.symm)
        · simp at h
        · simp at h
        · simp only [GFact.mk.injEq, List.cons.injEq, Cst.var.injEq, and_true, true_and] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hne (enc_qUpd_self τ x b).symm
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact nonrec_leaf _
      · exact hnr
  · intro g hg
    rw [occ_node] at hg
    rcases hg with rfl | ⟨t, ht, hg⟩
    · exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf] at hg; subst hg
        right; left; rcases Ff_pred x with e | e <;> rw [e] <;> omega
      · exact Or.inr (Or.inr (hlab g hg))
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg]

end Hard
