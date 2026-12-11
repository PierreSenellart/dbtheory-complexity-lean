import Proof.InterpTok

/-!
# Well-formedness of the output
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem tag_kind (t : Tag) :
    (t.isPos = true ∨ t.isNum = true ∨ t.isItem = true ∨ t.isClose = true ∨ t.isStop = true) ∧
    (t.isPos = true → ¬ (t.isNum = true ∨ t.isItem = true ∨ t.isClose = true ∨ t.isStop = true)) ∧
    (t.isNum = true → ¬ (t.isItem = true ∨ t.isClose = true ∨ t.isStop = true)) ∧
    (t.isItem = true → ¬ (t.isClose = true ∨ t.isStop = true)) ∧
    (t.isClose = true → ¬ t.isStop = true) := by
  rcases t with _ | ⟨κ, pt⟩ | _ | _ | s | l | v
  · simp [Tag.isPos, Tag.isNum, Tag.isItem, Tag.isClose, Tag.isStop, identOf]
  · rcases pt with _ | _ | s | _ | s | _ | ⟨n, sub⟩ | _ | _
    all_goals try simp [Tag.isPos, Tag.isNum, Tag.isItem, Tag.isClose, Tag.isStop, identOf]
    fin_cases sub <;> simp [Tag.isPos, Tag.isNum, Tag.isItem, Tag.isClose, Tag.isStop, identOf]
  all_goals simp [Tag.isPos, Tag.isNum, Tag.isItem, Tag.isClose, Tag.isStop, identOf]

theorem identOf_isPos {t₁ t : Tag} {c : Fin 4} (h : identOf t₁ = some (t, c)) : t.isPos = true := by
  rcases t₁ with _ | ⟨κ, pt⟩ | _ | _ | s | l | v <;> simp only [identOf, reduceCtorEq] at h
  rcases pt with _ | _ | s | _ | s | _ | ⟨n, sub⟩ | _ | _ <;>
    simp only [identOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  · rw [← h.1]; rfl
  · rw [← h.1]; rfl
  · rw [← h.1]; rfl
  · split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      (rw [← h.1]; rfl)
  · rw [← h.1]; rfl

theorem head_of_isPos {t : Tag} (h : t.isPos = true) : t.head = 4 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ <;> simp_all [Tag.isPos, Tag.head]

theorem head_of_not_isPos {t : Tag} (h : t.isPos = false) : t.head < 4 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ <;> simp_all [Tag.isPos, Tag.head]

/-- **The output is well formed** when the instance's order is linear. -/
theorem wf_out (hlin : IsLinOrd (WTLe (A := A))) : Spec.WF (Out A) := by
  refine ⟨utLt_irrefl, fun x y z ⟨h1, h2⟩ => utLt_trans x y z h1 h2, fun x y => ?_,
    fun x => ?_, fun x p h => ?_, fun x p ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_lstB x)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_lstB y)
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl (List.pairwise_iff_getElem.1 lstB_pairwise i j hi hj h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (List.pairwise_iff_getElem.1 lstB_pairwise j i hj hi h))
  · simp only [utPos_iff, utNum_iff, utItem_iff, utClose_iff, utStop_iff, hlin, true_and]
    exact tag_kind x.1.1
  · rw [utBit_iff] at h
    obtain ⟨-, hb⟩ := h
    simp only [utNum_iff, utPos_iff, hlin, true_and]
    unfold BitSem at hb
    rcases hid : identOf x.1.1 with _ | ⟨t, c⟩ <;> rw [hid] at hb
    · exact hb.elim
    · refine ⟨by simp [Tag.isNum, hid], ?_⟩
      rw [← hb.1]; exact identOf_isPos hid
  · simp only [utPos_iff, hlin, true_and, Bool.not_eq_true] at h1 h2
    rw [utLt_iff]
    have := er_head (x := x.1.2) (x' := p.1.2) (by
      rw [head_of_isPos h2]; exact head_of_not_isPos h1 : x.1.1.head < p.1.1.head)
    exact this

/-- **The output is not well formed** when the instance's order is not linear. -/
theorem not_wf_out (hlin : ¬ IsLinOrd (WTLe (A := A))) : ¬ Spec.WF (Out A) := by
  rintro ⟨-, -, -, hk, -, -⟩
  have b : Out A := (lstB A).head (by simp [lstB, lst0])
  rcases (hk b).1 with h | h | h | h | h <;>
    first
      | exact hlin ((utPos_iff b).1 h).1
      | exact hlin ((utNum_iff b).1 h).1
      | exact hlin ((utItem_iff b).1 h).1
      | exact hlin ((utClose_iff b).1 h).1
      | exact hlin ((utStop_iff b).1 h).1

end Proof
