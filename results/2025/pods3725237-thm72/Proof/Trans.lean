import Proof.Struct

/-!
# The interpreted transitions are those of the abstract automata
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

theorem eval_trans (t : Fin 4 → Tag) (v : Fin 4 → A) :
    (relCond (n := 4) crpqVMRel.trans t).eval v ↔
      ∃ a s l s', t 0 = .at a ∧ t 1 = .st s ∧ t 2 = .lt l ∧ t 3 = .st s' ∧
        (transCond a s l s').eval v := by
  simp only [relCond]
  split
  · rename_i a s l s' h0 h1 h2 h3
    exact ⟨fun h => ⟨a, s, l, s', h0, h1, h2, h3, h⟩, fun ⟨a', s₁, l₁, s₁', e0, e1, e2, e3, h⟩ => by
      rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
      cases e0; cases e1; cases e2; cases e3; exact h⟩
  · rename_i hne
    simp only [Cond.eval, false_iff, not_exists, not_and]
    intro a s l s' h0 h1 h2 h3 _
    exact hne a s l s' h0 h1 h2 h3

theorem eval_transCond_K (s : STg) (l : LTg) (s' : STg) (v : Fin 4 → A) :
    (transCond .K s l s').eval v ↔ (∀ a, v 0 ≤ a) ∧ (kArms s l s').eval v := by
  simp [transCond, Cond.eval_anyOf, Cond.eval, atomK, atomL, oArms]

theorem eval_transCond_A (s : STg) (l : LTg) (s' : STg) (v : Fin 4 → A) :
    (transCond .A s l s').eval v ↔ (oArms .A s l s').eval v := by
  simp [transCond, Cond.eval_anyOf, Cond.eval, atomK, atomL]

theorem eval_transCond_B (s : STg) (l : LTg) (s' : STg) (v : Fin 4 → A) :
    (transCond .B s l s').eval v ↔ (oArms .B s l s').eval v := by
  simp [transCond, Cond.eval_anyOf, Cond.eval, atomK, atomL]

theorem eval_transCond_L {a : ATg} (ha : a = .L0 ∨ a = .Ld) (s : STg) (l : LTg) (s' : STg)
    (v : Fin 4 → A) :
    (transCond a s l s').eval v ↔ (atomL a).eval v ∧ ((vArms a s l s').eval v ∨
      (incArms s l s').eval v ∨ (horArms s l s').eval v ∨ (fstArms s l s').eval v ∨
      (lstArms s l s').eval v ∨ (stArms s l s').eval v ∨ (accArms s l s').eval v ∨
      (botArms s l s').eval v ∨ (mcArms s l s').eval v) := by
  rcases ha with rfl | rfl <;>
    simp [transCond, Cond.eval_anyOf, Cond.eval, atomK, atomL, oArms] <;> tauto

/-! ## Steps of the union automata -/

section Steps

variable (S : TSys A) (j : Option A)

/-- The embedding of the states of a component. -/
abbrev liftV (x : VS A) : LS A := .inl x

theorem lstep_V (x : VS A) (l : Letter A) :
    (lNFA S j).step (liftV x) l = liftV '' ((vNFA S j).step x l) := by
  simp only [liftV, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftInc (x : IncS A) : LS A := .inr (.inl (.inl x))

theorem lstep_Inc (x : IncS A) (l : Letter A) :
    (lNFA S j).step (liftInc x) l = liftInc '' ((incNFA).step x l) := by
  simp only [liftInc, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftHor (x : HorS A) : LS A := .inr (.inl (.inr (.inl x)))

theorem lstep_Hor (x : HorS A) (l : Letter A) :
    (lNFA S j).step (liftHor x) l = liftHor '' ((horNFA S).step x l) := by
  simp only [liftHor, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftFst (x : FstS) : LS A := .inr (.inl (.inr (.inr (.inl x))))

theorem lstep_Fst (x : FstS) (l : Letter A) :
    (lNFA S j).step (liftFst x) l = liftFst '' ((fstNFA (A := A) S).step x l) := by
  simp only [liftFst, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftLst (x : LstS) : LS A := .inr (.inl (.inr (.inr (.inr (.inl x)))))

theorem lstep_Lst (x : LstS) (l : Letter A) :
    (lNFA S j).step (liftLst x) l = liftLst '' ((lstNFA (A := A) S).step x l) := by
  simp only [liftLst, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftSt (x : StS) : LS A := .inr (.inl (.inr (.inr (.inr (.inr (.inl x))))))

theorem lstep_St (x : StS) (l : Letter A) :
    (lNFA S j).step (liftSt x) l = liftSt '' ((stNFA (A := A) S).step x l) := by
  simp only [liftSt, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftAcc (x : AccS) : LS A := .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl x)))))))

theorem lstep_Acc (x : AccS) (l : Letter A) :
    (lNFA S j).step (liftAcc x) l = liftAcc '' ((accNFA (A := A) S).step x l) := by
  simp only [liftAcc, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftBot (x : BotS A) : LS A := .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr x)))))))

theorem lstep_Bot (x : BotS A) (l : Letter A) :
    (lNFA S j).step (liftBot x) l = liftBot '' ((botNFA S).step x l) := by
  simp only [liftBot, lNFA, errNFA, nfaUnion, Set.image_image]

/-- The embedding of the states of a component. -/
abbrev liftMc (x : McS) : LS A := .inr (.inr x)

theorem lstep_Mc (x : McS) (l : Letter A) :
    (lNFA S j).step (liftMc x) l = liftMc '' ((mcNFA (A := A)).step x l) := by
  simp only [liftMc, lNFA, errNFA, nfaUnion, Set.image_image]

theorem lstart_V (x : VS A) : liftV x ∈ (lNFA S j).start ↔ x ∈ (vNFA S j).start := by
  simp only [liftV, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_V (x : VS A) : liftV x ∈ (lNFA S j).accept ↔ x ∈ (vNFA S j).accept := by
  simp only [liftV, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Inc (x : IncS A) : liftInc x ∈ (lNFA S j).start ↔ x ∈ (incNFA).start := by
  simp only [liftInc, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Inc (x : IncS A) : liftInc x ∈ (lNFA S j).accept ↔ x ∈ (incNFA).accept := by
  simp only [liftInc, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Hor (x : HorS A) : liftHor x ∈ (lNFA S j).start ↔ x ∈ (horNFA S).start := by
  simp only [liftHor, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Hor (x : HorS A) : liftHor x ∈ (lNFA S j).accept ↔ x ∈ (horNFA S).accept := by
  simp only [liftHor, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Fst (x : FstS) : liftFst x ∈ (lNFA S j).start ↔ x ∈ (fstNFA (A := A) S).start := by
  simp only [liftFst, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Fst (x : FstS) : liftFst x ∈ (lNFA S j).accept ↔ x ∈ (fstNFA (A := A) S).accept := by
  simp only [liftFst, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Lst (x : LstS) : liftLst x ∈ (lNFA S j).start ↔ x ∈ (lstNFA (A := A) S).start := by
  simp only [liftLst, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Lst (x : LstS) : liftLst x ∈ (lNFA S j).accept ↔ x ∈ (lstNFA (A := A) S).accept := by
  simp only [liftLst, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_St (x : StS) : liftSt x ∈ (lNFA S j).start ↔ x ∈ (stNFA (A := A) S).start := by
  simp only [liftSt, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_St (x : StS) : liftSt x ∈ (lNFA S j).accept ↔ x ∈ (stNFA (A := A) S).accept := by
  simp only [liftSt, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Acc (x : AccS) : liftAcc x ∈ (lNFA S j).start ↔ x ∈ (accNFA (A := A) S).start := by
  simp only [liftAcc, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Acc (x : AccS) : liftAcc x ∈ (lNFA S j).accept ↔ x ∈ (accNFA (A := A) S).accept := by
  simp only [liftAcc, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Bot (x : BotS A) : liftBot x ∈ (lNFA S j).start ↔ x ∈ (botNFA S).start := by
  simp only [liftBot, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Bot (x : BotS A) : liftBot x ∈ (lNFA S j).accept ↔ x ∈ (botNFA S).accept := by
  simp only [liftBot, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem lstart_Mc (x : McS) : liftMc x ∈ (lNFA S j).start ↔ x ∈ (mcNFA (A := A)).start := by
  simp only [liftMc, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

theorem laccept_Mc (x : McS) : liftMc x ∈ (lNFA S j).accept ↔ x ∈ (mcNFA (A := A)).accept := by
  simp only [liftMc, lNFA, errNFA, nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]

end Steps

end VM
