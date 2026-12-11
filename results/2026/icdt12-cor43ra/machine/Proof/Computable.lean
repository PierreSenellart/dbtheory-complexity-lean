import Proof.Translate
import CslibFrontier.Logics.FirstOrder.Raw.Primrec

/-!
# The reduction `φ ↦ instOf φ` is primitive recursive
-/

namespace Proof

open Problem
open Cslib.Logic.FO
open Primrec
open Spec.RAExpr (primrec_rel primrec_const primrec_selEq primrec_proj primrec_prod
  primrec_union primrec_diff)

theorem primrec_dom : Primrec dom :=
  (nat_iterate (f := fun V : ℕ => V) (g := fun _ => RAExpr.proj [] (RAExpr.const 0))
    (h := fun _ q => RAExpr.prod (RAExpr.rel 0) q) Primrec.id (const _)
    (primrec_prod.comp (const _) snd).to₂).of_eq fun _ => rfl

theorem primrec_sels : Primrec₂ sels :=
  (list_foldr (f := fun x : List (ℕ × ℕ) × RAExpr => x.1) (g := fun x => x.2)
    (h := fun _ y => RAExpr.selEq y.1.1 y.1.2 y.2) fst snd
    (primrec_selEq.comp (Primrec.pair (fst.comp (fst.comp snd))
      (Primrec.pair (snd.comp (fst.comp snd)) (snd.comp snd)))).to₂).of_eq fun _ => rfl

theorem primrec_relPairs : Primrec₂ relPairs :=
  (list_map (f := fun x : ℕ × List ℕ => List.range x.2.length)
    (g := fun x i => (x.2[i]?.getD 0, x.1 + i)) (list_range.comp (list_length.comp snd))
    (Primrec.pair (option_getD.comp (list_getElem?.comp (snd.comp fst) snd) (const 0))
      (nat_add.comp (fst.comp fst) snd)).to₂).of_eq fun _ => rfl

theorem primrec_symOf : Primrec fun x : List (ℕ × ℕ) × ℕ × ℕ => symOf x.1 x.2.1 x.2.2 :=
  succ.comp (list_idxOf.comp (Primrec.pair (fst.comp snd) (snd.comp snd)) fst)

theorem primrec_relQ :
    Primrec fun x : (List (ℕ × ℕ) × ℕ) × ℕ × List ℕ => relQ x.1.1 x.1.2 x.2.1 x.2.2 :=
  primrec_proj.comp (list_range.comp (snd.comp fst))
    (primrec_sels.comp (primrec_relPairs.comp (snd.comp fst) (snd.comp snd))
      (primrec_prod.comp (primrec_dom.comp (snd.comp fst))
        (primrec_rel.comp (primrec_symOf.comp (Primrec.pair (fst.comp fst)
          (Primrec.pair (fst.comp snd) (list_length.comp (snd.comp snd))))))))

theorem primrec_exPairs : Primrec₂ exPairs :=
  (list_map (f := fun x : ℕ × ℕ => List.range x.1)
    (g := fun x j => if j = x.2 then (j, j) else (j, x.1 + j)) (list_range.comp fst)
    (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (Primrec.pair snd snd)
      (Primrec.pair snd (nat_add.comp (fst.comp fst) snd))).to₂).of_eq fun _ => rfl

theorem primrec_exQ : Primrec fun x : (ℕ × ℕ) × RAExpr => exQ x.1.1 x.1.2 x.2 :=
  primrec_proj.comp (list_range.comp (fst.comp fst))
    (primrec_sels.comp (primrec_exPairs.comp (fst.comp fst) (snd.comp fst))
      (primrec_prod.comp (primrec_dom.comp (fst.comp fst)) snd))

theorem primrec_T : Primrec₂ fun (p : List (ℕ × ℕ) × ℕ) (ψ : RawFormula) => T p.1 p.2 ψ := by
  refine RawFormula.primrec₂_of_rec (α := List (ℕ × ℕ) × ℕ) (σ := RAExpr)
    (fun p ψ => T p.1 p.2 ψ)
    (z := fun p => RAExpr.diff (dom p.2) (dom p.2))
    (primrec_diff.comp (primrec_dom.comp snd) (primrec_dom.comp snd))
    (e := fun p xy => RAExpr.selEq xy.1 xy.2 (dom p.2))
    (primrec_selEq.comp (Primrec.pair (fst.comp snd)
      (Primrec.pair (snd.comp snd) (primrec_dom.comp (snd.comp fst))))).to₂
    (r := fun p ra => relQ p.1 p.2 ra.1 ra.2) primrec_relQ.to₂
    (i := fun p y => RAExpr.union (RAExpr.diff (dom p.2) y.2.1) y.2.2)
    (primrec_union.comp (primrec_diff.comp (primrec_dom.comp (snd.comp fst))
      (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd))).to₂
    (l := fun p y => RAExpr.diff (dom p.2) (exQ p.2 y.1.1 (RAExpr.diff (dom p.2) y.2)))
    (primrec_diff.comp (primrec_dom.comp (snd.comp fst))
      (primrec_exQ.comp (Primrec.pair (Primrec.pair (snd.comp fst) (fst.comp (fst.comp snd)))
        (primrec_diff.comp (primrec_dom.comp (snd.comp fst)) (snd.comp snd))))).to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem primrec_queryOf : Primrec queryOf :=
  primrec_proj.comp (const [])
    (primrec_prod.comp (primrec_T.comp (Primrec.pair RawFormula.primrec_atoms
      RawFormula.primrec_varBound) Primrec.id) (const (RAExpr.rel 0)))

theorem primrec_schemaOf : Primrec fun φ : RawFormula => schemaOf φ.atoms :=
  list_cons.comp (const 1) (list_map RawFormula.primrec_atoms (snd.comp snd).to₂)

theorem primrec_instOf : @Primrec _ _ _ Spec.primcodable instOf := by
  let _ := Spec.primcodable
  exact (Spec.primrec_instanceEquiv_symm.comp (Primrec.pair primrec_schemaOf
    (Primrec.pair primrec_queryOf (Primrec.pair (const (∅ : Database)) (const []))))).of_eq
    fun _ => rfl

end Proof
