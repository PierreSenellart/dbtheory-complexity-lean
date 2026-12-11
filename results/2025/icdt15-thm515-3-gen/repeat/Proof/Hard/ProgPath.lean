import Proof.Hard.ProgCls

/-!
# Paths as string programs
-/

set_option linter.unusedSimpArgs false

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity StrProg StrProg.Prog

variable {A : Type} [L0.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- One `false` digit per class before `r`. -/
noncomputable def dBefore {m : ℕ} (r : CRef m) : DP m := fun k c =>
  forCls (befK r) (befE false r) (befE true r) (befX r) (.emit (Spec.Tok.bit k c false))
    (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false))

/-- The index of a class. -/
noncomputable def cidx (κ : Cls A) : ℕ := ((qdata A).cls.filter fun κ' => ckey κ' < ckey κ).length

theorem clsBody_emit {n : ℕ} (t : Spec.Tok) (v : Fin n → A) (κ : Cls A) :
    clsBody (A := A) ⊤ ⊤ ⊤ ⊤ (.emit t) (.emit t) (.emit t) (.emit t) v κ = [t] := by
  cases κ with
  | K c => simp [clsBody, eval_emit]
  | E b c x => cases b <;> simp [clsBody, eval_emit]
  | X x => simp [clsBody, eval_emit]

theorem flatMap_const {α β : Type} (l : List α) (t : β) :
    (l.flatMap fun _ => [t]) = List.replicate l.length t := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, List.replicate_succ]

theorem dBefore_sem {m : ℕ} (r : CRef m) :
    DSem (A := A) (dBefore r) fun v => List.replicate (cidx (r.val v)) false := by
  intro k c v
  classical
  change eval (sorted A) (forCls (befK r) (befE false r) (befE true r) (befX r) _ _ _ _) v = _
  rw [eval_forCls]
  have : ∀ κ, clsBody (befK r) (befE false r) (befE true r) (befX r)
      (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false))
      (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false)) v κ =
      if ckey κ < ckey (r.val v) then [Spec.Tok.bit k c false] else [] := by
    intro κ; rw [clsBody_bef, clsBody_emit]
  rw [show (clsBody (befK r) (befE false r) (befE true r) (befX r)
      (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false))
      (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false)) v) = fun κ =>
      if ckey κ < ckey (r.val v) then [Spec.Tok.bit k c false] else [] from funext this]
  rw [flatMap_ite_const]
  simp [cidx, List.map_replicate]

/-- One `false` digit per class. -/
noncomputable def dAll {m : ℕ} : DP m := fun k c =>
  forClsT (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false))
    (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false))

theorem dAll_sem {m : ℕ} : DSem (A := A) (dAll (m := m)) fun _ => List.replicate (qdata A).d false := by
  intro k c v
  change eval (sorted A) (forClsT _ _ _ _) v = _
  rw [forClsT, eval_forCls]
  rw [show (clsBody (A := A) ⊤ ⊤ ⊤ ⊤ (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false))
      (.emit (Spec.Tok.bit k c false)) (.emit (Spec.Tok.bit k c false)) v) =
      fun _ => [Spec.Tok.bit k c false] from funext (clsBody_emit _ v)]
  rw [flatMap_const]
  simp [QData.d, List.map_replicate]

/-- An edge of a path, for the class `r`. -/
noncomputable def edgeP {m : ℕ} (k : Spec.Kind) (r : CRef m) : P m :=
  atom2 k (dConst (un 0)) (dBefore r) (dCat (dBefore r) (dConst [false]))

theorem eval_edgeP {m : ℕ} (k : Spec.Kind) (r : CRef m) (v : Fin m → A) :
    eval (sorted A) (edgeP k r) v =
      Spec.atomToks k (sR, [pi (cidx (r.val v)), pi (cidx (r.val v) + 1)]) := by
  rw [edgeP, eval_atom2 (dConst_sem _) (dBefore_sem r) (dCat_sem (dBefore_sem r) (dConst_sem _))]
  simp [sR, pi, List.replicate_succ']

/-- The edges of a path with one edge per class. -/
noncomputable def pathCls {m : ℕ} (k : Spec.Kind) : P m :=
  forClsT (edgeP k (.K (Fin.last m))) (edgeP k (.E false (Fin.last m).castSucc (Fin.last (m + 1))))
    (edgeP k (.E true (Fin.last m).castSucc (Fin.last (m + 1)))) (edgeP k (.X (Fin.last m)))

theorem eval_pathCls {m : ℕ} (k : Spec.Kind) (v : Fin m → A) :
    eval (sorted A) (pathCls k) v = (pathF (qdata A).d).flatMap (Spec.atomToks k) := by
  simp only [pathCls, forClsT, eval_forCls]
  have : ∀ κ, clsBody ⊤ ⊤ ⊤ ⊤ (edgeP k (.K (Fin.last m)))
      (edgeP k (.E false (Fin.last m).castSucc (Fin.last (m + 1))))
      (edgeP k (.E true (Fin.last m).castSucc (Fin.last (m + 1)))) (edgeP k (.X (Fin.last m))) v κ =
      (fun i => Spec.atomToks k (sR, [pi i, pi (i + 1)])) (cidx κ) := by
    intro κ
    cases κ with
    | K c => simp [clsBody, eval_edgeP, CRef.val]
    | E b c x => cases b <;> simp [clsBody, eval_edgeP, CRef.val]
    | X x => simp [clsBody, eval_edgeP, CRef.val]
  rw [show (clsBody ⊤ ⊤ ⊤ ⊤ (edgeP k (.K (Fin.last m)))
      (edgeP k (.E false (Fin.last m).castSucc (Fin.last (m + 1))))
      (edgeP k (.E true (Fin.last m).castSucc (Fin.last (m + 1)))) (edgeP k (.X (Fin.last m))) v) =
      fun κ => (fun i => Spec.atomToks k (sR, [pi i, pi (i + 1)])) (cidx κ) from funext this]
  rw [show (fun κ => (fun i => Spec.atomToks k (sR, [pi i, pi (i + 1)])) (cidx κ)) =
      (fun κ => (fun i => Spec.atomToks k (sR, [pi i, pi (i + 1)]))
        (((qdata A).cls.filter fun κ' => ckey κ' < ckey κ).length)) from rfl]
  rw [flatMap_idx ckey cls_pairwise (fun i => Spec.atomToks k (sR, [pi i, pi (i + 1)]))]
  simp [pathF, List.flatMap_map, QData.d]

/-- The edges of a path with one edge per class, plus one. -/
noncomputable def pathCls1 {m : ℕ} (k : Spec.Kind) : P m :=
  .seq (pathCls k) (atom2 k (dConst (un 0)) dAll (dCat dAll (dConst [false])))

theorem eval_pathCls1 {m : ℕ} (k : Spec.Kind) (v : Fin m → A) :
    eval (sorted A) (pathCls1 k) v = (pathF ((qdata A).d + 1)).flatMap (Spec.atomToks k) := by
  rw [pathCls1, eval_seq, eval_pathCls,
    eval_atom2 (dConst_sem _) dAll_sem (dCat_sem dAll_sem (dConst_sem _))]
  simp [pathF, List.range_succ, List.flatMap_map, sR, pi, List.replicate_succ']

end Hard
