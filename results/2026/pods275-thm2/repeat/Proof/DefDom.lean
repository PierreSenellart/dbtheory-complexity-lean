import Proof.OutFO

/-!
# Definability of the domain of the output
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

namespace Defin

variable {α : Type}

macro "defin_tac3" : tactic => `(tactic| (
  repeat (first
    | exact Defin.const _
    | exact Defin.eq _ _
    | exact Defin.le _ _
    | exact Defin.lt _ _
    | exact Defin.isMin _
    | exact Defin.rel₁ _ _
    | exact Defin.rel₂ _ _ _
    | exact Defin.rel₃ _ _ _ _
    | exact Defin.isWF
    | exact Defin.clex _ _ _ _
    | exact Defin.padded _ _
    | exact Defin.hasArgAt _ _
    | exact Defin.mex _ _
    | exact Defin.aex _ _ _ _
    | apply Defin.ite
    | apply Defin.and
    | apply Defin.or
    | apply Defin.imp
    | apply Defin.not
    | apply Defin.iff
    | (apply Defin.iInf; intro)
    | (apply Defin.iSup; intro))))

theorem aargR (t : MT) (ak : AK) (ii : Fin 5 → α) (b q : α) (r : RK) (a : α) :
    Defin fun A _ _ _ _ v => Proof.aargR (amin A) t ak (fun j => v (ii j)) (v b) (v q) r (v a) := by
  cases ak <;> simp only [Proof.aargR, ArgG] <;> defin_tac3

theorem aextR (ak : AK) (r : RK) (a : α) :
    Defin fun A _ _ _ _ v => Proof.aextR (amin A) ak r (v a) := by
  simp only [Proof.aextR]; defin_tac3

theorem occVR (t : MT) (ii : Fin 5 → α) (r : RK) (a : α) :
    Defin fun A _ _ _ _ v => OccVR (amin A) t (fun j => v (ii j)) r (v a) := by
  have h := Defin.iSup fun ak : AK => (Defin.and (Defin.aex t ak (fun j => some (ii j)) none)
    (Defin.or (Defin.aargR t ak (fun j => some (some (ii j))) (some none) none r
      (some (some a))).ex (Defin.aextR ak r (some a)))).ex
  exact h.congr fun A _ _ _ _ v => Iff.rfl

theorem gdR (sk : SK) (w : Fin 10 → α) :
    Defin fun A _ _ _ _ v => Proof.gdR (amin A) sk (fun j => v (w j)) := by
  cases sk <;> simp only [Proof.gdR] <;> defin_tac3

theorem mexIx (t : MT) : Defin fun A _ _ _ _ (v : Fin 10 → A) => Proof.mex (amin A) t (ix v) :=
  Defin.mex t (fun j : Fin 5 => (⟨j.1, by omega⟩ : Fin 10))

theorem mexIx2 (t : MT) : Defin fun A _ _ _ _ (v : Fin 10 → A) => Proof.mex (amin A) t (ix2 v) :=
  Defin.mex t (fun j : Fin 5 => (⟨j.1 + 5, by omega⟩ : Fin 10))

theorem aexIx (t : MT) (ak : AK) :
    Defin fun A _ _ _ _ (v : Fin 10 → A) => Proof.aex (amin A) t ak (ix v) (v 5) :=
  Defin.aex t ak (fun j : Fin 5 => (⟨j.1, by omega⟩ : Fin 10)) 5

theorem occVRIx (t : MT) (r : RK) :
    Defin fun A _ _ _ _ (v : Fin 10 → A) => OccVR (amin A) t (ix v) r (v 5) :=
  Defin.occVR t (fun j : Fin 5 => (⟨j.1, by omega⟩ : Fin 10)) r 5

theorem gdRId (sk : SK) : Defin fun A _ _ _ _ (v : Fin 10 → A) => Proof.gdR (amin A) sk v :=
  Defin.gdR sk id

theorem outDomR (t : OT) :
    Defin fun A _ _ _ _ (v : Fin 10 → A) => OutDomR (amin A) (t, v) := by
  cases t <;> simp only [OutDomR] <;>
  repeat (first
    | exact Defin.const _
    | exact Defin.eq _ _
    | exact Defin.isMin _
    | exact Defin.mexIx _
    | exact Defin.mexIx2 _
    | exact Defin.aexIx _ _
    | exact Defin.occVRIx _ _
    | exact Defin.gdRId _
    | apply Defin.and
    | apply Defin.or
    | apply Defin.imp
    | apply Defin.not
    | (apply Defin.iInf; intro)
    | (apply Defin.iSup; intro))

end Defin

end Proof
