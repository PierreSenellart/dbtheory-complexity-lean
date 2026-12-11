import Proof.MemComp1

/-!
# From a yes-instance to a certificate: the proof tree

The reached facts are the labels of the subtrees of an unambiguous proof tree; the chosen
rule instance of a fact is the one justifying one subtree with that label; the strict order
compares the sizes of those subtrees, and the counts are their leaf counts.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

open Classical

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A]

section Defs

variable (T : PTree) (ν : A → ℕ)

/-- A subtree with a given label, if there is one. -/
noncomputable def subOf (f : Fact) : PTree :=
  if h : ∃ S, PTree.IsSubtree T S ∧ S.label = f then h.choose else T

/-- The reached facts: the labels of subtrees. -/
def ReachD (P : II q) (x : Fin (ar q P.1) → A) : Prop :=
  ∃ S, PTree.IsSubtree T S ∧ S.label = factR ν P.1 x

/-- The leaf counts, written. -/
noncomputable def CntD (P : II q) (E : EI q) (x : Fin (ar q P.1) → A) (y : Fin (ar q E.1) → A) :
    A × A → Prop :=
  repr A ((subOf T (factR ν P.1 x)).leafCount (factR ν E.1 y))

/-- The strict order: by the sizes of the subtrees. -/
def BeforeD (P Q : II q) (x : Fin (ar q P.1) → A) (y : Fin (ar q Q.1) → A) : Prop :=
  ReachD T ν P x ∧ ReachD T ν Q y ∧
    ProofDC.PTree.psize (subOf T (factR ν P.1 x)) < ProofDC.PTree.psize (subOf T (factR ν Q.1 y))

variable (q) in
/-- A rule instance justifies a node. -/
def RuleEx (S : PTree) : Prop :=
  ∃ (ri : RI q) (h : ℕ → ℕ), S.label = (rl q ri).head.ground h ∧
    (S.children.map PTree.label).Perm ((rl q ri).body.map (Atom.ground h))

/-- Values of the variables, read back from constants. -/
noncomputable def zOf [Nonempty A] (h : ℕ → ℕ) (ri : RI q) : Fin (nv q ri) → A :=
  fun i => if hh : ∃ a, ν a = h i then hh.choose else Classical.arbitrary A

variable (q) in
/-- The rule instance chosen at a reached fact. -/
noncomputable def chosenOf [Nonempty A] (S : PTree) (h : RuleEx q S) :
    Σ ri : RI q, (Fin (nv q ri) → A) :=
  ⟨h.choose, zOf ν h.choose_spec.choose h.choose⟩

/-- The chosen rule instances. -/
def ChoiceD [Nonempty A] (ri : RI q) (z : Fin (nv q ri) → A) : Prop :=
  ∃ v : Node q A, ReachD T ν v.1 v.2 ∧ ∃ h : RuleEx q (subOf T (factR ν v.1.1 v.2)),
    chosenOf q ν _ h = ⟨ri, z⟩

/-- The leaves contributed by a body atom. -/
def TermD (ri : RI q) (z : Fin (nv q ri) → A) (E : EI q) (y : Fin (ar q E.1) → A)
    (j : Fin (bl q ri)) (w : A × A) : Prop :=
  (∃ P : II q, (atomAt q ri j).pred = P.1 ∧ CntD T ν P E (gr q ri z (atomAt q ri j) (ar q P.1)) y w) ∨
    ((atomAt q ri j).pred = E.1 ∧ gr q ri z (atomAt q ri j) (ar q E.1) = y ∧ minW (OrdD A) w)

/-- The partial sums over the body. -/
noncomputable def PSN (ri : RI q) (k : ℕ) (E : EI q) (z : Fin (nv q ri) → A)
    (y : Fin (ar q E.1) → A) : A × A → Prop :=
  repr A (∑ i ∈ Finset.range (k + 1),
    if h : i < bl q ri then num (OrdD A) (TermD T ν ri z E y ⟨i, h⟩) else 0)

/-- The carries of the partial sums. -/
noncomputable def PCN (ri : RI q) (k : ℕ) (E : EI q) (z : Fin (nv q ri) → A)
    (y : Fin (ar q E.1) → A) : A × A → Prop :=
  carryOf (PSN T ν ri (k - 1) E z y)
    (if h : k < bl q ri then TermD T ν ri z E y ⟨k, h⟩ else fun _ => False) (PSN T ν ri k E z y)

/-- The assignment of the certificate. -/
noncomputable def rhoC [Nonempty A] : (blk q).Assignment A := fun i =>
  match i with
  | .ord => fun (v : Fin 2 → A) => OrdD A (v 0) (v 1)
  | .rk => fun (v : Fin 2 → A) => RkD q (v 0) (v 1)
  | .bij => fun (v : Fin 3 → A) => BijD q (v 0) (v 1) (v 2)
  | .acc E => fun v => AccD E (fun i => v (Fin.castAdd 3 i)) (v (Fin.natAdd _ 0))
      (v (Fin.natAdd _ 1), v (Fin.natAdd _ 2))
  | .accC E => fun v => AccCD E (fun i => v (Fin.castAdd 3 i)) (v (Fin.natAdd _ 0))
      (v (Fin.natAdd _ 1), v (Fin.natAdd _ 2))
  | .reach P => fun v => ReachD T ν P v
  | .before P Q => fun v => BeforeD T ν P Q (fun i => v (Fin.castAdd _ i))
      (fun i => v (Fin.natAdd _ i))
  | .choice r => fun v => ChoiceD T ν r v
  | .cnt P E => fun v => CntD T ν P E (fun i => v (Fin.castAdd 2 (Fin.castAdd _ i)))
      (fun i => v (Fin.castAdd 2 (Fin.natAdd _ i))) (v (Fin.natAdd _ 0), v (Fin.natAdd _ 1))
  | .ps r j E => fun v => PSN T ν r j.1 E (fun i => v (Fin.castAdd 2 (Fin.castAdd _ i)))
      (fun i => v (Fin.castAdd 2 (Fin.natAdd _ i))) (v (Fin.natAdd _ 0), v (Fin.natAdd _ 1))
  | .pc r j E => fun v => PCN T ν r j.1 E (fun i => v (Fin.castAdd 2 (Fin.castAdd _ i)))
      (fun i => v (Fin.castAdd 2 (Fin.natAdd _ i))) (v (Fin.natAdd _ 0), v (Fin.natAdd _ 1))

variable [Nonempty A]

@[simp] theorem gOrd_rhoC (a b : A) : GOrd (rhoC (q := q) T ν) a b ↔ OrdD A a b := Iff.rfl

@[simp] theorem gOrd_rhoC_fun : GOrd (rhoC (q := q) T ν) = OrdD A := rfl
@[simp] theorem gRk_rhoC (a b : A) : GRk (rhoC (q := q) T ν) a b ↔ RkD q a b := Iff.rfl
@[simp] theorem gBij_rhoC (a b c : A) : GBij (rhoC (q := q) T ν) a b c ↔ BijD q a b c := Iff.rfl

@[simp] theorem gAcc_rhoC (E : EI q) x p w : GAcc (rhoC T ν) E x p w ↔ AccD E x p w := by
  simp [GAcc, rhoC]

@[simp] theorem gAccC_rhoC (E : EI q) x p w : GAccC (rhoC T ν) E x p w ↔ AccCD E x p w := by
  simp [GAccC, rhoC]

@[simp] theorem gReach_rhoC (P : II q) x : GReach (rhoC T ν) P x ↔ ReachD T ν P x := Iff.rfl

@[simp] theorem gBefore_rhoC (P Q : II q) x y :
    GBefore (rhoC T ν) P Q x y ↔ BeforeD T ν P Q x y := by
  simp [GBefore, rhoC]

@[simp] theorem gChoice_rhoC (r : RI q) z : GChoice (rhoC T ν) r z ↔ ChoiceD T ν r z := Iff.rfl

@[simp] theorem gCnt_rhoC (P : II q) (E : EI q) x y w :
    GCnt (rhoC T ν) P E x y w ↔ CntD T ν P E x y w := by
  simp [GCnt, rhoC]

@[simp] theorem gPS_rhoC (r : RI q) j (E : EI q) z y w :
    GPS (rhoC T ν) r j E z y w ↔ PSN T ν r j.1 E z y w := by
  simp [GPS, rhoC]

@[simp] theorem gPC_rhoC (r : RI q) j (E : EI q) z y w :
    GPC (rhoC T ν) r j E z y w ↔ PCN T ν r j.1 E z y w := by
  simp [GPC, rhoC]

theorem termB_rhoC (r : RI q) z (E : EI q) y j w :
    TermB (rhoC T ν) r z E y j w ↔ TermD T ν r z E y j w := by
  unfold TermB TermD
  simp only [gCnt_rhoC, gOrd_rhoC_fun]

theorem addB_rhoC (E : EI q) x p w : AddB (rhoC T ν) E x p w ↔ AddD E x p w := by
  unfold AddB AddD
  simp only [gRk_rhoC, gOrd_rhoC_fun]

end Defs

end ProofDC.Mem
