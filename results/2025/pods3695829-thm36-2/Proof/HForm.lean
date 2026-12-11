import Proof.HAbs
import DescriptiveComplexity.Ordered

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace Hard

abbrev L0 : Language := Language.qsat.sum Language.order
abbrev sVar : L0.Relations 1 := Sum.inl qsIsVar
abbrev sAll : L0.Relations 1 := Sum.inl qsAllVar
abbrev sCl : L0.Relations 1 := Sum.inl qsIsClause
abbrev sPrec : L0.Relations 2 := Sum.inl qsPrefixLt
abbrev sPos : L0.Relations 2 := Sum.inl qsPosIn
abbrev sNeg : L0.Relations 2 := Sum.inl qsNegIn

section Builders

variable {α : Type}

def r1F (R : L0.Relations 1) (x : α) : L0.Formula α := Relations.formula₁ R (Term.var x)
def r2F (R : L0.Relations 2) (x y : α) : L0.Formula α :=
  Relations.formula₂ R (Term.var x) (Term.var y)
def leF0 (x y : α) : L0.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)
def eqF0 (x y : α) : L0.Formula α := Term.equal (Term.var x) (Term.var y)
def ltF0 (x y : α) : L0.Formula α := leF0 x y ⊓ ∼(eqF0 x y)
noncomputable def all1 (φ : L0.Formula (α ⊕ Fin 1)) : L0.Formula α := Formula.iAlls (Fin 1) φ
noncomputable def ex1 (φ : L0.Formula (α ⊕ Fin 1)) : L0.Formula α := Formula.iExs (Fin 1) φ
abbrev bv : α ⊕ Fin 1 := Sum.inr 0
abbrev lf (x : α) : α ⊕ Fin 1 := Sum.inl x

def varF (x : α) : L0.Formula α := r1F sVar x
def allF (x : α) : L0.Formula α := r1F sAll x
def clF (x : α) : L0.Formula α := r1F sCl x
def precF (x y : α) : L0.Formula α := r2F sPrec x y
def litF (c x : α) (n : Bool) : L0.Formula α := if n then r2F sNeg c x else r2F sPos c x
def univF (x : α) : L0.Formula α := varF x ⊓ allF x
def occF (c x : α) (n : Bool) : L0.Formula α := clF c ⊓ (varF x ⊓ litF c x n)
noncomputable def qfirstF (x : α) : L0.Formula α :=
  varF x ⊓ all1 ((varF bv).imp ∼(precF bv (lf x)))
noncomputable def qlastF (x : α) : L0.Formula α :=
  varF x ⊓ all1 ((varF bv).imp ∼(precF (lf x) bv))
noncomputable def qsuccF (x y : α) : L0.Formula α :=
  varF x ⊓ (varF y ⊓ (precF x y ⊓
    all1 ((varF bv).imp ((precF (lf x) bv).imp ∼(precF bv (lf y))))))
noncomputable def novarF : L0.Formula α := all1 (∼(varF bv))
noncomputable def clminF (c : α) : L0.Formula α := clF c ⊓ all1 ((clF bv).imp (leF0 (lf c) bv))
noncomputable def clmaxF (c : α) : L0.Formula α := clF c ⊓ all1 ((clF bv).imp (leF0 bv (lf c)))
noncomputable def clsuccF (c d : α) : L0.Formula α :=
  clF c ⊓ (clF d ⊓ (ltF0 c d ⊓ all1 ((clF bv).imp ((ltF0 (lf c) bv).imp (leF0 (lf d) bv)))))
noncomputable def noclF : L0.Formula α := all1 (∼(clF bv))
def oltF (x : α) (n : Bool) (y : α) (m : Bool) : L0.Formula α :=
  if n = false ∧ m = true then ltF0 x y ⊔ eqF0 x y else ltF0 x y
noncomputable def ocfirstF (c x : α) (n : Bool) : L0.Formula α :=
  occF c x n ⊓ Formula.iInf fun n' : Bool => all1 ((occF (lf c) bv n').imp ∼(oltF bv n' (lf x) n))
noncomputable def ocmaxF (c x : α) (n : Bool) : L0.Formula α :=
  occF c x n ⊓ Formula.iInf fun n' : Bool => all1 ((occF (lf c) bv n').imp ∼(oltF (lf x) n bv n'))
noncomputable def ocsuccF (c x : α) (n : Bool) (x' : α) (n' : Bool) : L0.Formula α :=
  occF c x n ⊓ (occF c x' n' ⊓ (oltF x n x' n' ⊓ Formula.iInf fun m : Bool =>
    all1 ((occF (lf c) bv m).imp ((oltF (lf x) n bv m).imp ∼(oltF bv m (lf x') n')))))
noncomputable def minF (x : α) : L0.Formula α := all1 (leF0 (lf x) bv)
noncomputable def lastUnivBeforeF (u x : α) : L0.Formula α :=
  univF u ⊓ (precF u x ⊓ all1 ((univF bv).imp ((precF bv (lf x)).imp ∼(precF (lf u) bv))))
noncomputable def noUnivBeforeF (x : α) : L0.Formula α :=
  all1 ((univF bv).imp ∼(precF bv (lf x)))
noncomputable def lastUnivLeF (u x : α) : L0.Formula α :=
  univF u ⊓ ((precF u x ⊔ eqF0 u x) ⊓
    all1 ((univF bv).imp ((precF bv (lf x) ⊔ eqF0 bv (lf x)).imp ∼(precF (lf u) bv))))
noncomputable def noUnivLeF (x : α) : L0.Formula α :=
  all1 ((univF bv).imp ∼(precF bv (lf x) ⊔ eqF0 bv (lf x)))
noncomputable def lastUnivF (u : α) : L0.Formula α :=
  univF u ⊓ all1 ((univF bv).imp ∼(precF (lf u) bv))
noncomputable def noUnivF : L0.Formula α := all1 (∼(univF bv))

/-- The well-formedness of a QSAT instance. -/
noncomputable def wfF : L0.Formula α :=
  Formula.iAlls (Fin 3) (
    ((precF (Sum.inr 0) (Sum.inr 1)).imp (varF (Sum.inr 0) ⊓ varF (Sum.inr 1))) ⊓
    (∼(precF (Sum.inr 0) (Sum.inr 0)) ⊓
    (((precF (Sum.inr 0) (Sum.inr 1)) ⊓ (precF (Sum.inr 1) (Sum.inr 2))).imp
        (precF (Sum.inr 0) (Sum.inr 2)) ⊓
    ((varF (Sum.inr 0) ⊓ (varF (Sum.inr 1) ⊓ ∼(eqF0 (Sum.inr 0) (Sum.inr 1)))).imp
      (precF (Sum.inr 0) (Sum.inr 1) ⊔ precF (Sum.inr 1) (Sum.inr 0))))))

end Builders

section Realize

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] {α : Type} {v : α → A}

theorem realize_all1 {φ : L0.Formula (α ⊕ Fin 1)} :
    (all1 φ).Realize v ↔ ∀ y : A, φ.Realize (Sum.elim v fun _ => y) := by
  unfold all1
  rw [Formula.realize_iAlls]
  constructor
  · intro h y; exact h _
  · intro h i
    have := h (i 0)
    have e : (fun _ : Fin 1 => i 0) = i := funext fun j => by rw [Subsingleton.elim j 0]
    rwa [e] at this

theorem realize_ex1 {φ : L0.Formula (α ⊕ Fin 1)} :
    (ex1 φ).Realize v ↔ ∃ y : A, φ.Realize (Sum.elim v fun _ => y) := by
  unfold ex1
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i 0, ?_⟩
    have e : (fun _ : Fin 1 => i 0) = i := funext fun j => by rw [Subsingleton.elim j 0]
    rwa [e]
  · rintro ⟨y, h⟩; exact ⟨_, h⟩

theorem realize_r1F (R : L0.Relations 1) (x : α) :
    (r1F R x).Realize v ↔ RelMap R ![v x] := by
  rw [r1F, Formula.realize_rel₁]; rfl
theorem realize_r2F (R : L0.Relations 2) (x y : α) :
    (r2F R x y).Realize v ↔ RelMap R ![v x, v y] := by
  rw [r2F, Formula.realize_rel₂]; rfl
@[simp] theorem realize_leF0 (x y : α) : (leF0 x y).Realize v ↔ v x ≤ v y := by
  simp [leF0]
@[simp] theorem realize_eqF0 (x y : α) : (eqF0 x y).Realize v ↔ v x = v y := by
  simp [eqF0]
@[simp] theorem realize_ltF0 (x y : α) : (ltF0 x y).Realize v ↔ v x < v y := by
  simp [ltF0, lt_iff_le_and_ne]
@[simp] theorem realize_varF (x : α) : (varF x).Realize v ↔ IsQVar (v x) := by
  rw [varF, realize_r1F]; rfl
@[simp] theorem realize_allF (x : α) : (allF x).Realize v ↔ IsQAll (v x) := by
  rw [allF, realize_r1F]; rfl
@[simp] theorem realize_clF (x : α) : (clF x).Realize v ↔ IsCl (v x) := by
  rw [clF, realize_r1F]; rfl
@[simp] theorem realize_precF (x y : α) : (precF x y).Realize v ↔ QPrec (v x) (v y) := by
  rw [precF, realize_r2F]; rfl
@[simp] theorem realize_litF (c x : α) (n : Bool) : (litF c x n).Realize v ↔ Lit (v c) (v x) n := by
  cases n
  · simp only [litF, Lit]; rw [if_neg (by simp), if_neg (by simp), realize_r2F]; rfl
  · simp only [litF, Lit, if_true]; rw [realize_r2F]; rfl
@[simp] theorem realize_univF (x : α) : (univF x).Realize v ↔ Univ (v x) := by
  simp [univF, Univ]
@[simp] theorem realize_occF (c x : α) (n : Bool) :
    (occF c x n).Realize v ↔ IsOcc (v c) (v x) n := by
  simp [occF, IsOcc]

@[simp] theorem realize_qfirstF (x : α) : (qfirstF x).Realize v ↔ QFirst (v x) := by
  simp [qfirstF, realize_all1, QFirst]
@[simp] theorem realize_qlastF (x : α) : (qlastF x).Realize v ↔ QLast (v x) := by
  simp [qlastF, realize_all1, QLast]
@[simp] theorem realize_qsuccF (x y : α) : (qsuccF x y).Realize v ↔ QSucc (v x) (v y) := by
  simp [qsuccF, realize_all1, QSucc]
@[simp] theorem realize_novarF : (novarF : L0.Formula α).Realize v ↔ NoVar A := by
  simp [novarF, realize_all1, NoVar]
@[simp] theorem realize_clminF (c : α) : (clminF c).Realize v ↔ ClMin (v c) := by
  simp [clminF, realize_all1, ClMin]
@[simp] theorem realize_clmaxF (c : α) : (clmaxF c).Realize v ↔ ClMax (v c) := by
  simp [clmaxF, realize_all1, ClMax]
@[simp] theorem realize_clsuccF (c d : α) : (clsuccF c d).Realize v ↔ ClSucc (v c) (v d) := by
  simp [clsuccF, realize_all1, ClSucc]
@[simp] theorem realize_noclF : (noclF : L0.Formula α).Realize v ↔ ∀ c : A, ¬ IsCl c := by
  simp [noclF, realize_all1]
@[simp] theorem realize_oltF (x : α) (n : Bool) (y : α) (m : Bool) :
    (oltF x n y m).Realize v ↔ OLt (v x) n (v y) m := by
  unfold oltF OLt
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [realize_ltF0]
    constructor
    · exact Or.inl
    · rintro (h' | ⟨-, h1, h2⟩)
      · exact h'
      · exact absurd ⟨h1, h2⟩ h
@[simp] theorem realize_ocfirstF (c x : α) (n : Bool) :
    (ocfirstF c x n).Realize v ↔ OcFirst (v c) (v x) n := by
  simp only [ocfirstF, Formula.realize_inf, Formula.realize_iInf, realize_all1,
    Formula.realize_imp, Formula.realize_not, realize_occF, realize_oltF, Sum.elim_inl,
    Sum.elim_inr, OcFirst]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x' n' h3 h4 => h2 n' x' h3 h4⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun n' x' h3 h4 => h2 x' n' h3 h4⟩
@[simp] theorem realize_ocmaxF (c x : α) (n : Bool) :
    (ocmaxF c x n).Realize v ↔ OcMax (v c) (v x) n := by
  simp only [ocmaxF, Formula.realize_inf, Formula.realize_iInf, realize_all1,
    Formula.realize_imp, Formula.realize_not, realize_occF, realize_oltF, Sum.elim_inl,
    Sum.elim_inr, OcMax]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x' n' h3 h4 => h2 n' x' h3 h4⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun n' x' h3 h4 => h2 x' n' h3 h4⟩
@[simp] theorem realize_ocsuccF (c x : α) (n : Bool) (x' : α) (n' : Bool) :
    (ocsuccF c x n x' n').Realize v ↔ OcSucc (v c) (v x) n (v x') n' := by
  simp only [ocsuccF, Formula.realize_inf, Formula.realize_iInf, realize_all1,
    Formula.realize_imp, Formula.realize_not, realize_occF, realize_oltF, Sum.elim_inl,
    Sum.elim_inr, OcSucc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, fun w m h5 h6 h7 => h4 m w h5 h6 h7⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, fun m w h5 h6 h7 => h4 w m h5 h6 h7⟩
@[simp] theorem realize_minF (x : α) : (minF x).Realize v ↔ ∀ y, v x ≤ y := by
  simp [minF, realize_all1]
@[simp] theorem realize_lastUnivBeforeF (u x : α) : (lastUnivBeforeF u x).Realize v ↔
    Univ (v u) ∧ QPrec (v u) (v x) ∧ ∀ u', Univ u' → QPrec u' (v x) → ¬ QPrec (v u) u' := by
  simp [lastUnivBeforeF, realize_all1]
@[simp] theorem realize_noUnivBeforeF (x : α) : (noUnivBeforeF x).Realize v ↔
    ∀ u', Univ u' → ¬ QPrec u' (v x) := by
  simp [noUnivBeforeF, realize_all1]
@[simp] theorem realize_lastUnivLeF (u x : α) : (lastUnivLeF u x).Realize v ↔
    Univ (v u) ∧ (QPrec (v u) (v x) ∨ v u = v x) ∧
      ∀ u', Univ u' → (QPrec u' (v x) ∨ u' = v x) → ¬ QPrec (v u) u' := by
  simp [lastUnivLeF, realize_all1]
@[simp] theorem realize_noUnivLeF (x : α) : (noUnivLeF x).Realize v ↔
    ∀ u', Univ u' → ¬ (QPrec u' (v x) ∨ u' = v x) := by
  simp [noUnivLeF, realize_all1]
@[simp] theorem realize_lastUnivF (u : α) : (lastUnivF u).Realize v ↔
    Univ (v u) ∧ ∀ u', Univ u' → ¬ QPrec (v u) u' := by
  simp [lastUnivF, realize_all1]
@[simp] theorem realize_noUnivF : (noUnivF : L0.Formula α).Realize v ↔ ∀ u : A, ¬ Univ u := by
  simp [noUnivF, realize_all1]

theorem realize_wfF : (wfF : L0.Formula α).Realize v ↔ QsatWf A := by
  simp only [wfF, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, realize_precF, realize_varF, realize_eqF0,
    Sum.elim_inr]
  constructor
  · intro h
    refine ⟨fun x y hxy => (h ![x, y, x]).1 hxy, fun x hx => (h ![x, x, x]).2.1 hx,
      fun x y z h1 h2 => (h ![x, y, z]).2.2.1 ⟨h1, h2⟩,
      fun x y hx hy hne => (h ![x, y, x]).2.2.2 ⟨hx, hy, hne⟩⟩
  · intro hwf i
    exact ⟨hwf.isVar_of_prec _ _, hwf.irrefl _, fun h => hwf.trans _ _ _ h.1 h.2,
      fun h => hwf.total _ _ h.1 h.2.1 h.2.2⟩

end Realize

end Hard
