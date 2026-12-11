import Proof.OutHolds
import Proof.Defin

/-!
# First-order definability of the basic predicates
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

namespace Defin

variable {α : Type}

theorem isMin (x : α) : Defin fun A _ _ _ _ v => v x = amin A := by
  have h := (Defin.le (α := Option α) (some x) none).all
  refine h.congr fun A _ _ _ _ v => ?_
  constructor
  · intro h'
    exact le_antisymm (h' (amin A)) (amin_le A _)
  · intro h' a
    change v x ≤ a
    rw [h']; exact amin_le A a

macro "defin_tac" : tactic => `(tactic| (
  repeat (first
    | exact Defin.const _
    | exact Defin.eq _ _
    | exact Defin.le _ _
    | exact Defin.lt _ _
    | exact Defin.isMin _
    | exact Defin.rel₁ _ _
    | exact Defin.rel₂ _ _ _
    | exact Defin.rel₃ _ _ _ _
    | apply Defin.and
    | apply Defin.or
    | apply Defin.imp
    | apply Defin.not
    | apply Defin.iff
    | apply Defin.ex
    | apply Defin.all)))

theorem hasArgAt (g p : α) : Defin fun A _ _ _ _ v => HasArgAt (v g) (v p) :=
  (Defin.rel₃ (α := Option α) Language.finsatArgSym (some g) (some p) none).ex

theorem padded (n : ℕ) (ii : Fin 5 → α) :
    Defin fun A _ _ _ _ v => Padded (amin A) n (fun j => v (ii j)) :=
  Defin.iInf fun j => (Defin.const (n ≤ j.val)).imp (Defin.isMin (ii j))

theorem clex (k : Kind) (g a b : α) :
    Defin fun A _ _ _ _ v => Proof.clex k (v g) (v a) (v b) := by
  cases k <;> simp only [Proof.clex] <;> defin_tac

theorem isWF : Defin (α := α) fun A _ _ _ _ _ => IsWF A := by
  -- the conditions on four universally quantified variables
  let C : UPred (α ⊕ Fin 4) := fun A _ _ _ _ u =>
    Ord (u (.inr 0)) (u (.inr 0)) ∧
    (Ord (u (.inr 0)) (u (.inr 1)) → Ord (u (.inr 1)) (u (.inr 2)) →
      Ord (u (.inr 0)) (u (.inr 2))) ∧
    (Ord (u (.inr 0)) (u (.inr 1)) → Ord (u (.inr 1)) (u (.inr 0)) → u (.inr 0) = u (.inr 1)) ∧
    (Ord (u (.inr 0)) (u (.inr 1)) ∨ Ord (u (.inr 1)) (u (.inr 0))) ∧
    (ChildG (u (.inr 0)) (u (.inr 1)) → Ord (u (.inr 1)) (u (.inr 0)) ∧
      ¬ u (.inr 1) = u (.inr 0)) ∧
    (ArgG (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) → ArgG (u (.inr 0)) (u (.inr 1)) (u (.inr 3)) →
      u (.inr 2) = u (.inr 3)) ∧
    ((PosG (u (.inr 0)) (u (.inr 1)) ∨ NegG (u (.inr 0)) (u (.inr 1))) →
      (PosG (u (.inr 0)) (u (.inr 2)) ∨ NegG (u (.inr 0)) (u (.inr 2))) →
      u (.inr 1) = u (.inr 2)) ∧
    ((PosG (u (.inr 0)) (u (.inr 1)) ∨ NegG (u (.inr 0)) (u (.inr 1))) →
      ArgG (u (.inr 0)) (u (.inr 2)) (u (.inr 3)) → SigG (u (.inr 1)) (u (.inr 2))) ∧
    ((PosG (u (.inr 0)) (u (.inr 1)) ∨ NegG (u (.inr 0)) (u (.inr 1))) →
      SigG (u (.inr 1)) (u (.inr 2)) → HasArgAt (u (.inr 0)) (u (.inr 2)))
  have hC : Defin C := by
    simp only [C, FinSat.Ord, ChildG, ArgG, PosG, NegG, SigG]
    refine Defin.and (Defin.rel₂ _ _ _) (Defin.and ?_ (Defin.and ?_ (Defin.and ?_
      (Defin.and ?_ (Defin.and ?_ (Defin.and ?_ (Defin.and ?_ ?_)))))))
    all_goals first
      | (refine Defin.imp ?_ (Defin.imp ?_ (Defin.hasArgAt _ _)) <;> defin_tac)
      | defin_tac
  refine hC.alls.congr fun A _ _ _ _ v => ?_
  constructor
  · intro h
    exact ⟨fun x => (h ![x, x, x, x]).1, fun x y z h1 h2 => (h ![x, y, z, z]).2.1 h1 h2,
      fun x y h1 h2 => (h ![x, y, y, y]).2.2.1 h1 h2, fun x y => (h ![x, y, y, y]).2.2.2.1,
      fun g c hc => (h ![g, c, c, c]).2.2.2.2.1 hc,
      fun g p x x' h1 h2 => (h ![g, p, x, x']).2.2.2.2.2.1 h1 h2,
      fun g s s' h1 h2 => (h ![g, s, s', s']).2.2.2.2.2.2.1 h1 h2,
      fun g s p x h1 h2 => (h ![g, s, p, x]).2.2.2.2.2.2.2.1 h1 h2,
      fun g s p h1 h2 => (h ![g, s, p, p]).2.2.2.2.2.2.2.2 h1 h2⟩
  · intro h w
    exact ⟨h.ord_refl _, h.ord_trans _ _ _, h.ord_antisymm _ _, h.ord_total _ _,
      fun hc => h.child_lt _ _ hc, h.arg_fun _ _ _ _, h.atom_sym _ _ _, h.arg_sig _ _ _ _,
      h.arg_tot _ _ _⟩

macro "defin_tac2" : tactic => `(tactic| (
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
    | apply Defin.and
    | apply Defin.or
    | apply Defin.imp
    | apply Defin.not
    | apply Defin.iff)))

theorem mex (t : MT) (ii : Fin 5 → α) :
    Defin fun A _ _ _ _ v => Proof.mex (amin A) t (fun j => v (ii j)) := by
  cases t <;> simp only [Proof.mex, RootG, ChildG, BindG] <;> defin_tac2

theorem aex (t : MT) (ak : AK) (ii : Fin 5 → α) (b : α) :
    Defin fun A _ _ _ _ v => Proof.aex (amin A) t ak (fun j => v (ii j)) (v b) := by
  cases ak <;> simp only [Proof.aex] <;> defin_tac2

end Defin

end Proof
