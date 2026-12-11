import Proof.Reduction

/-! # The reduction is primitive recursive -/

namespace Proof

open Problem Cslib.Logic.FO RawFormula Primrec

theorem primrec_domPow : Primrec domPow :=
  (Primrec.nat_iterate (f := fun n : ℕ => n) (g := fun _ => Expr.const [])
    (h := fun _ e => Expr.prod (.db 0) e) Primrec.id (const _)
    (Spec.primrec₂_prod.comp (const _) snd).to₂).of_eq fun _ => rfl

theorem primrec₂_selAll : Primrec₂ selAll :=
  (list_foldr (f := fun p : List (ℕ × ℕ) × Expr => p.1) (g := fun p => p.2)
    (h := fun _ q => Expr.select q.1.1 q.1.2 q.2) fst snd
    (Spec.primrec_select.comp snd).to₂).of_eq fun _ => rfl

theorem primrec₂_relPairs : Primrec₂ relPairs :=
  list_map (list_range.comp (list_length.comp snd))
    (Primrec.pair (succ.comp ((list_getD 0).comp (snd.comp fst) snd))
      (succ.comp (nat_add.comp (fst.comp fst) snd))).to₂

theorem primrec_firstPos : Primrec firstPos :=
  list_map list_range (succ.comp snd).to₂

theorem primrec₂_setPos : Primrec₂ setPos :=
  list_map (list_range.comp fst)
    (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (succ.comp (fst.comp fst))
      (succ.comp snd)).to₂

theorem primrec_relIdx : Primrec fun p : List (ℕ × ℕ) × ℕ × ℕ => relIdx p.1 p.2.1 p.2.2 :=
  succ.comp (list_idxOf.comp (Primrec.pair (fst.comp snd) (snd.comp snd)) fst)

theorem primrec_trans : Primrec fun p : (List (ℕ × ℕ) × ℕ) × RawFormula => trans p.1.1 p.1.2 p.2 := by
  have hD : Primrec fun a : List (ℕ × ℕ) × ℕ => domPow a.2 := primrec_domPow.comp snd
  have h := primrec₂_of_rec (α := List (ℕ × ℕ) × ℕ) (σ := Expr) (fun a ψ => trans a.1 a.2 ψ)
    (z := fun a => .diff (domPow a.2) (domPow a.2)) (Spec.primrec₂_diff.comp hD hD)
    (e := fun a p => .select (p.1 + 1) (p.2 + 1) (domPow a.2))
    (Spec.primrec_select.comp (Primrec.pair (Primrec.pair (succ.comp (fst.comp snd))
      (succ.comp (snd.comp snd))) (hD.comp fst))).to₂
    (r := fun a p => .proj (firstPos a.2) (selAll (relPairs a.2 p.2)
      (.prod (domPow a.2) (.db (relIdx a.1 p.1 p.2.length)))))
    (Spec.primrec₂_proj.comp (primrec_firstPos.comp (snd.comp fst))
      (primrec₂_selAll.comp (primrec₂_relPairs.comp (snd.comp fst) (snd.comp snd))
        (Spec.primrec₂_prod.comp (hD.comp fst)
          (Spec.primrec_db.comp (primrec_relIdx.comp (Primrec.pair (fst.comp fst)
            (Primrec.pair (fst.comp snd) (list_length.comp (snd.comp snd))))))))).to₂
    (i := fun a p => .diff (domPow a.2) (.diff p.2.1 p.2.2))
    (Spec.primrec₂_diff.comp (hD.comp fst)
      (Spec.primrec₂_diff.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))).to₂
    (l := fun a p => .diff (domPow a.2)
      (.proj (setPos a.2 p.1.1) (.prod (.diff (domPow a.2) p.2) (.db 0))))
    (Spec.primrec₂_diff.comp (hD.comp fst)
      (Spec.primrec₂_proj.comp (primrec₂_setPos.comp (snd.comp fst) (fst.comp (fst.comp snd)))
        (Spec.primrec₂_prod.comp (Spec.primrec₂_diff.comp (hD.comp fst) (snd.comp snd))
          (const _)))).to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact h

theorem primrec_inst : Primrec inst := by
  have hV := primrec_varBound
  have hA := primrec_atoms
  have hT : Primrec fun φ : RawFormula => trans φ.atoms φ.varBound φ :=
    primrec_trans.comp (Primrec.pair (Primrec.pair hA hV) Primrec.id)
  have hD : Primrec fun φ : RawFormula => domPow φ.varBound := primrec_domPow.comp hV
  have hF : Primrec formExpr :=
    (Spec.primrec₂_prod.comp (Spec.primrec₂_diff.comp hD (Spec.primrec₂_diff.comp hD hT))
      (const _)).of_eq fun _ => rfl
  have hE : Primrec safetyExpr := (Spec.primrec₂_prod.comp (const _) hF).of_eq fun _ => rfl
  have hS : Primrec schema :=
    (list_cons.comp (const 1) (list_map hA (snd.comp snd).to₂)).of_eq fun _ => rfl
  exact (Spec.primrec_equivProd_symm.comp
    (Primrec.pair hS (Primrec.pair (const accSchema) hE))).of_eq fun _ => rfl

end Proof
