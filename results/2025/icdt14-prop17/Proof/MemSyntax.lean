import Proof.MemMath
import Proof.Attr
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.SecondOrder

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option autoImplicit false

namespace RepairProof

/-- The single existential block of the `Σ₁` definition. -/
fo_block memBlock over Spec.L rp into memLang with mb where
  /-- The order of the triples. -/
  ow : 6
  /-- The rows of `N' r · D' r'`. -/
  r2 : 8
  /-- Their carries. -/
  c2 : 8
  /-- The rows of `M2 a b · D' c`. -/
  r3 : 9
  /-- Their carries. -/
  c3 : 9
  /-- The sums of two `M3`. -/
  s3 : 6
  /-- Their carries. -/
  cs : 6
  /-- The repair. -/
  f : 2
  /-- The bijections of the counts. -/
  bij : 4
  /-- The direction of the count inequality. -/
  dir : 1
  /-- The injection of the count inequality. -/
  inj : 3

section Real

variable {A : Type} [Spec.L.Structure A] (ρ : memBlock.Assignment A)

/-- The structure expanded by an assignment of the block. -/
abbrev MS : memLang.Structure A :=
  @Language.sumStructure Spec.L memBlock.lang A _ (memBlock.structure ρ)

/-- Realization in the expanded structure. -/
abbrev RZ {α : Type} (φ : memLang.Formula α) (v : α → A) : Prop :=
  @Formula.Realize memLang A (MS ρ) α φ v

/-- The guess read off an assignment. -/
def guessOf : Guess A where
  ow w w' := ρ .ow ![w.1, w.2.1, w.2.2, w'.1, w'.2.1, w'.2.2]
  r2 r r' q w := ρ .r2 ![r, r', q.1, q.2.1, q.2.2, w.1, w.2.1, w.2.2]
  c2 r r' q w := ρ .c2 ![r, r', q.1, q.2.1, q.2.2, w.1, w.2.1, w.2.2]
  r3 a b c q w := ρ .r3 ![a, b, c, q.1, q.2.1, q.2.2, w.1, w.2.1, w.2.2]
  c3 a b c q w := ρ .c3 ![a, b, c, q.1, q.2.1, q.2.2, w.1, w.2.1, w.2.2]
  s3 a b c w := ρ .s3 ![a, b, c, w.1, w.2.1, w.2.2]
  cs a b c w := ρ .cs ![a, b, c, w.1, w.2.1, w.2.2]
  f c v := ρ .f ![c, v]
  bij v a c u := ρ .bij ![v, a, c, u]
  dir P := ρ .dir ![P]
  inj P x y := ρ .inj ![P, x, y]

@[simp] theorem termRealize_vecCons {L : Language} {M α : Type} [L.Structure M] (v : α → M) {n : ℕ}
    (t : L.Term α) (ts : Fin n → L.Term α) :
    (fun i => Term.realize v (Matrix.vecCons t ts i)) =
      Matrix.vecCons (t.realize v) (fun i => Term.realize v (ts i)) := by
  funext i
  refine Fin.cases rfl (fun i => rfl) i

@[simp] theorem termRealize_vecEmpty {L : Language} {M α : Type} [L.Structure M] (v : α → M) :
    (fun i => Term.realize v ((![] : Fin 0 → L.Term α) i)) = ![] := by
  funext i; exact i.elim0

variable {α : Type}

theorem cons_finZeroElim {B : Type} (a : B) :
    (Fin.cons a finZeroElim : Fin 1 → B) = ![a] := by
  funext i; fin_cases i; rfl

/-- The common simp set of the realization proofs. -/
syntax "rz_tac" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rz_tac) => `(tactic| rz_tac [])
  | `(tactic| rz_tac [$xs,*]) => `(tactic| simp only [rzsimp, RZ, Formula.realize_iAlls,
      Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
      Formula.realize_iff, Formula.realize_not, Formula.realize_equal, Formula.realize_top,
      Formula.realize_bot, Formula.realize_rel, Formula.realize_rel₁, Formula.realize_rel₂,
      termRealize_vecCons, termRealize_vecEmpty, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
      Fin.exists_fin_zero_pi, Matrix.finZeroElim_eq_zero, Matrix.zero_empty,
      Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Matrix.cons_val, Sentence.Realize, cons_finZeroElim, $xs,*])

/-! ### Atoms -/

section Atoms

variable (v : α → A)

/-- Atom. -/ def pointF (x : α) : memLang.Formula α := fo%[x] mbPointSym(x)
/-- Atom. -/ def cellF (x : α) : memLang.Formula α := fo%[x] mbCellSym(x)
/-- Atom. -/ def attrF (x : α) : memLang.Formula α := fo%[x] mbAttrSym(x)
/-- Atom. -/ def thrF (x : α) : memLang.Formula α := fo%[x] mbThrSym(x)
/-- Atom. -/ def negF (x : α) : memLang.Formula α := fo%[x] mbNegSym(x)
/-- Atom. -/ def posnF (x : α) : memLang.Formula α := fo%[x] mbPosnSym(x)
/-- Atom. -/ def labelF (x y : α) : memLang.Formula α := fo%[x, y] mbLabelSym(x, y)
/-- Atom. -/ def valF (x y : α) : memLang.Formula α := fo%[x, y] mbValSym(x, y)
/-- Atom. -/ def profF (x y : α) : memLang.Formula α := fo%[x, y] mbProfSym(x, y)
/-- Atom. -/ def numF (x y : α) : memLang.Formula α := fo%[x, y] mbNumSym(x, y)
/-- Atom. -/ def denF (x y : α) : memLang.Formula α := fo%[x, y] mbDenSym(x, y)
/-- Atom. -/ def leF (x y : α) : memLang.Formula α := fo%[x, y] mbLeSym(x, y)
/-- Atom. -/ def unitF (x y z : α) : memLang.Formula α := fo%[x, y, z] mbUnitSym(x, y, z)
/-- Atom. -/ def distF (x y z : α) : memLang.Formula α := fo%[x, y, z] mbDistSym(x, y, z)
/-- Atom. -/ def eqF (x y : α) : memLang.Formula α := fo%[x, y] x ≐ y

@[rzsimp] theorem rz_pointF (x : α) : RZ ρ (pointF x) v ↔ RPPoint (v x) := by
  simp only [RZ, pointF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_cellF (x : α) : RZ ρ (cellF x) v ↔ RPCell (v x) := by
  simp only [RZ, cellF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_attrF (x : α) : RZ ρ (attrF x) v ↔ RPAttr (v x) := by
  simp only [RZ, attrF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_thrF (x : α) : RZ ρ (thrF x) v ↔ RPThr (v x) := by
  simp only [RZ, thrF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_negF (x : α) : RZ ρ (negF x) v ↔ RPNeg (v x) := by
  simp only [RZ, negF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_posnF (x : α) : RZ ρ (posnF x) v ↔ RPPosn (v x) := by
  simp only [RZ, posnF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_labelF (x y : α) : RZ ρ (labelF x y) v ↔ RPLabel (v x) (v y) := by
  simp only [RZ, labelF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_valF (x y : α) : RZ ρ (valF x y) v ↔ RPVal (v x) (v y) := by
  simp only [RZ, valF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_profF (x y : α) : RZ ρ (profF x y) v ↔ RPProf (v x) (v y) := by
  simp only [RZ, profF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_numF (x y : α) : RZ ρ (numF x y) v ↔ RPNum (v x) (v y) := by
  simp only [RZ, numF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_denF (x y : α) : RZ ρ (denF x y) v ↔ RPDen (v x) (v y) := by
  simp only [RZ, denF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_leF (x y : α) : RZ ρ (leF x y) v ↔ RPLe (v x) (v y) := by
  simp only [RZ, leF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_unitF (x y z : α) : RZ ρ (unitF x y z) v ↔ RPUnit (v x) (v y) (v z) := by
  simp only [RZ, unitF, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_distF (x y z : α) : RZ ρ (distF x y z) v ↔ RPDist (v x) (v y) (v z) := by
  simp only [RZ, distF, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_eqF (x y : α) : RZ ρ (eqF x y) v ↔ v x = v y := by
  simp only [RZ, eqF, Formula.realize_equal, Term.realize_var]

/-- Atom. -/ def owF (a0 a1 a2 b0 b1 b2 : α) : memLang.Formula α :=
  fo%[a0, a1, a2, b0, b1, b2] mbOwSym(a0, a1, a2, b0, b1, b2)
/-- Atom. -/ def r2F (r r' q0 q1 q2 w0 w1 w2 : α) : memLang.Formula α :=
  fo%[r, r', q0, q1, q2, w0, w1, w2] mbR2Sym(r, r', q0, q1, q2, w0, w1, w2)
/-- Atom. -/ def c2F (r r' q0 q1 q2 w0 w1 w2 : α) : memLang.Formula α :=
  fo%[r, r', q0, q1, q2, w0, w1, w2] mbC2Sym(r, r', q0, q1, q2, w0, w1, w2)
/-- Atom. -/ def r3F (a b c q0 q1 q2 w0 w1 w2 : α) : memLang.Formula α :=
  fo%[a, b, c, q0, q1, q2, w0, w1, w2] mbR3Sym(a, b, c, q0, q1, q2, w0, w1, w2)
/-- Atom. -/ def c3F (a b c q0 q1 q2 w0 w1 w2 : α) : memLang.Formula α :=
  fo%[a, b, c, q0, q1, q2, w0, w1, w2] mbC3Sym(a, b, c, q0, q1, q2, w0, w1, w2)
/-- Atom. -/ def s3F (a b c w0 w1 w2 : α) : memLang.Formula α :=
  fo%[a, b, c, w0, w1, w2] mbS3Sym(a, b, c, w0, w1, w2)
/-- Atom. -/ def csF (a b c w0 w1 w2 : α) : memLang.Formula α :=
  fo%[a, b, c, w0, w1, w2] mbCsSym(a, b, c, w0, w1, w2)
/-- Atom. -/ def fF (x y : α) : memLang.Formula α := fo%[x, y] mbFSym(x, y)
/-- Atom. -/ def bijF (x y z u : α) : memLang.Formula α := fo%[x, y, z, u] mbBijSym(x, y, z, u)
/-- Atom. -/ def dirF (x : α) : memLang.Formula α := fo%[x] mbDirSym(x)
/-- Atom. -/ def injF (x y z : α) : memLang.Formula α := fo%[x, y, z] mbInjSym(x, y, z)

@[rzsimp] theorem rz_owF (a0 a1 a2 b0 b1 b2 : α) :
    RZ ρ (owF a0 a1 a2 b0 b1 b2) v ↔ (guessOf ρ).ow (v a0, v a1, v a2) (v b0, v b1, v b2) := by
  simp only [RZ, owF, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_r2F (r r' q0 q1 q2 w0 w1 w2 : α) :
    RZ ρ (r2F r r' q0 q1 q2 w0 w1 w2) v ↔
      (guessOf ρ).r2 (v r) (v r') (v q0, v q1, v q2) (v w0, v w1, v w2) := by
  simp only [RZ, r2F, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_c2F (r r' q0 q1 q2 w0 w1 w2 : α) :
    RZ ρ (c2F r r' q0 q1 q2 w0 w1 w2) v ↔
      (guessOf ρ).c2 (v r) (v r') (v q0, v q1, v q2) (v w0, v w1, v w2) := by
  simp only [RZ, c2F, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_r3F (a b c q0 q1 q2 w0 w1 w2 : α) :
    RZ ρ (r3F a b c q0 q1 q2 w0 w1 w2) v ↔
      (guessOf ρ).r3 (v a) (v b) (v c) (v q0, v q1, v q2) (v w0, v w1, v w2) := by
  simp only [RZ, r3F, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_c3F (a b c q0 q1 q2 w0 w1 w2 : α) :
    RZ ρ (c3F a b c q0 q1 q2 w0 w1 w2) v ↔
      (guessOf ρ).c3 (v a) (v b) (v c) (v q0, v q1, v q2) (v w0, v w1, v w2) := by
  simp only [RZ, c3F, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_s3F (a b c w0 w1 w2 : α) :
    RZ ρ (s3F a b c w0 w1 w2) v ↔ (guessOf ρ).s3 (v a) (v b) (v c) (v w0, v w1, v w2) := by
  simp only [RZ, s3F, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_csF (a b c w0 w1 w2 : α) :
    RZ ρ (csF a b c w0 w1 w2) v ↔ (guessOf ρ).cs (v a) (v b) (v c) (v w0, v w1, v w2) := by
  simp only [RZ, csF, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_fF (x y : α) : RZ ρ (fF x y) v ↔ (guessOf ρ).f (v x) (v y) := by
  simp only [RZ, fF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_bijF (x y z u : α) :
    RZ ρ (bijF x y z u) v ↔ (guessOf ρ).bij (v x) (v y) (v z) (v u) := by
  simp only [RZ, bijF, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_dirF (x : α) : RZ ρ (dirF x) v ↔ (guessOf ρ).dir (v x) := by
  simp only [RZ, dirF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl
@[rzsimp] theorem rz_injF (x y z : α) :
    RZ ρ (injF x y z) v ↔ (guessOf ρ).inj (v x) (v y) (v z) := by
  simp only [RZ, injF, Formula.realize_rel, termRealize_vecCons, termRealize_vecEmpty,
    Term.realize_var]; exact Iff.rfl

end Atoms

/-! ### Connectives -/

section Conn

variable {L : Language} {M : Type} [L.Structure M] (v : α → M)

/-- Exclusive or. -/
def xorF (φ ψ : L.Formula α) : L.Formula α := (φ ⊓ ∼ψ) ⊔ (ψ ⊓ ∼φ)
/-- Majority. -/
def majF (φ ψ χ : L.Formula α) : L.Formula α := (φ ⊓ ψ) ⊔ ((φ ⊓ χ) ⊔ (ψ ⊓ χ))

@[rzsimp] theorem realize_xorF (φ ψ : L.Formula α) :
    (xorF φ ψ).Realize v ↔ Xor (φ.Realize v) (ψ.Realize v) := by
  simp [xorF, Xor]
@[rzsimp] theorem realize_majF (φ ψ χ : L.Formula α) :
    (majF φ ψ χ).Realize v ↔ maj (φ.Realize v) (ψ.Realize v) (χ.Realize v) := by
  simp [majF, maj]

end Conn

/-! ### Derived builders -/

/-- Unfolding the semantic side. -/
syntax "sem_tac" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sem_tac) => `(tactic| sem_tac [])
  | `(tactic| sem_tac [$xs,*]) => `(tactic| simp only [MinPos, MaxPos, SuccPos, AllP, Prod.forall,
      Prod.exists, Prod.mk.injEq, ne_eq, true_and, and_true, forall_const, true_implies, diag,
      $xs,*])

section Derived

variable (v : α → A)

/-- The lowest triple. -/
noncomputable def minWF (a0 a1 a2 : α) : memLang.Formula α :=
  fo%[a0, a1, a2] ∀ b0 b1 b2, owF⟨a0, a1, a2, b0, b1, b2⟩

@[rzsimp] theorem rz_minWF (a0 a1 a2 : α) :
    RZ ρ (minWF a0 a1 a2) v ↔ MinPos (guessOf ρ).ow (AllP _) (v a0, v a1, v a2) := by
  rz_tac [minWF]; sem_tac

/-- The highest triple. -/
noncomputable def maxWF (a0 a1 a2 : α) : memLang.Formula α :=
  fo%[a0, a1, a2] ∀ b0 b1 b2, owF⟨b0, b1, b2, a0, a1, a2⟩

@[rzsimp] theorem rz_maxWF (a0 a1 a2 : α) :
    RZ ρ (maxWF a0 a1 a2) v ↔ MaxPos (guessOf ρ).ow (AllP _) (v a0, v a1, v a2) := by
  rz_tac [maxWF]; sem_tac

/-- The next triple. -/
noncomputable def succWF (a0 a1 a2 b0 b1 b2 : α) : memLang.Formula α :=
  fo%[a0, a1, a2, b0, b1, b2] owF⟨a0, a1, a2, b0, b1, b2⟩ ∧
    ¬ (a0 ≐ b0 ∧ a1 ≐ b1 ∧ a2 ≐ b2) ∧
    ∀ c0 c1 c2, owF⟨a0, a1, a2, c0, c1, c2⟩ → owF⟨c0, c1, c2, b0, b1, b2⟩ →
      (c0 ≐ a0 ∧ c1 ≐ a1 ∧ c2 ≐ a2) ∨ (c0 ≐ b0 ∧ c1 ≐ b1 ∧ c2 ≐ b2)

@[rzsimp] theorem rz_succWF (a0 a1 a2 b0 b1 b2 : α) :
    RZ ρ (succWF a0 a1 a2 b0 b1 b2) v ↔
      SuccPos (guessOf ρ).ow (AllP _) (v a0, v a1, v a2) (v b0, v b1, v b2) := by
  rz_tac [succWF]; sem_tac

/-- The numerator of `r` is nonzero. -/
noncomputable def hasNumF (r : α) : memLang.Formula α := fo%[r] ∃ p, posnF⟨p⟩ ∧ numF⟨r, p⟩
/-- The denominator of `r` is nonzero. -/
noncomputable def hasDenF (r : α) : memLang.Formula α := fo%[r] ∃ p, posnF⟨p⟩ ∧ denF⟨r, p⟩

@[rzsimp] theorem rz_hasNumF (r : α) : RZ ρ (hasNumF r) v ↔ HasNum (v r) := by
  rz_tac [hasNumF]; rfl
@[rzsimp] theorem rz_hasDenF (r : α) : RZ ρ (hasDenF r) v ↔ HasDen (v r) := by
  rz_tac [hasDenF]; rfl

/-- The bits of `N' r`. -/
noncomputable def xnF (r w0 w1 w2 : α) : memLang.Formula α :=
  fo%[r, w0, w1, w2] ∃ p, posnF⟨p⟩ ∧ (w0 ≐ p ∧ w1 ≐ p ∧ w2 ≐ p) ∧ numF⟨r, p⟩ ∧ hasDenF⟨r⟩

@[rzsimp] theorem rz_xnF (r w0 w1 w2 : α) :
    RZ ρ (xnF r w0 w1 w2) v ↔ XN (v r) (v w0, v w1, v w2) := by
  rz_tac [xnF]; sem_tac [XN]

/-- The bits of `D' r`. -/
noncomputable def ydF (r w0 w1 w2 : α) : memLang.Formula α :=
  fo%[r, w0, w1, w2] (∃ p, posnF⟨p⟩ ∧ (w0 ≐ p ∧ w1 ≐ p ∧ w2 ≐ p) ∧ denF⟨r, p⟩) ∨
    (minWF⟨w0, w1, w2⟩ ∧ ¬ hasDenF⟨r⟩)

@[rzsimp] theorem rz_ydF (r w0 w1 w2 : α) :
    RZ ρ (ydF r w0 w1 w2) v ↔ YD (guessOf ρ).ow (v r) (v w0, v w1, v w2) := by
  rz_tac [ydF]; simp only [YD, diag, Prod.mk.injEq]

/-- The bottom row of `N' r · D' r'`. -/
noncomputable def fin2F (r r' w0 w1 w2 : α) : memLang.Formula α :=
  fo%[r, r', w0, w1, w2] ∃ q0 q1 q2, minWF⟨q0, q1, q2⟩ ∧ r2F⟨r, r', q0, q1, q2, w0, w1, w2⟩

@[rzsimp] theorem rz_fin2F (r r' w0 w1 w2 : α) :
    RZ ρ (fin2F r r' w0 w1 w2) v ↔
      Fin2 (guessOf ρ).ow (guessOf ρ).r2 (v r) (v r') (v w0, v w1, v w2) := by
  rz_tac [fin2F]; simp only [Fin2, Prod.exists]

/-- The bottom row of `M2 a b · D' c`. -/
noncomputable def fin3F (a b c w0 w1 w2 : α) : memLang.Formula α :=
  fo%[a, b, c, w0, w1, w2] ∃ q0 q1 q2, minWF⟨q0, q1, q2⟩ ∧ r3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩

@[rzsimp] theorem rz_fin3F (a b c w0 w1 w2 : α) :
    RZ ρ (fin3F a b c w0 w1 w2) v ↔
      Fin3 (guessOf ρ).ow (guessOf ρ).r3 (v a) (v b) (v c) (v w0, v w1, v w2) := by
  rz_tac [fin3F]; simp only [Fin3, Prod.exists]

/-- The shifted previous row of `N' r · D' r'`. -/
noncomputable def sh2F (r r' q0 q1 q2 w0 w1 w2 : α) : memLang.Formula α :=
  fo%[r, r', q0, q1, q2, w0, w1, w2] ∃ p0 p1 p2 u0 u1 u2, succWF⟨q0, q1, q2, p0, p1, p2⟩ ∧
    succWF⟨u0, u1, u2, w0, w1, w2⟩ ∧ r2F⟨r, r', p0, p1, p2, u0, u1, u2⟩

@[rzsimp] theorem rz_sh2F (r r' q0 q1 q2 w0 w1 w2 : α) :
    RZ ρ (sh2F r r' q0 q1 q2 w0 w1 w2) v ↔
      Shift (guessOf ρ).ow ((guessOf ρ).r2 (v r) (v r')) (v q0, v q1, v q2) (v w0, v w1, v w2) := by
  rz_tac [sh2F]; simp only [Shift, Prod.exists]

/-- The shifted previous row of `M2 a b · D' c`. -/
noncomputable def sh3F (a b c q0 q1 q2 w0 w1 w2 : α) : memLang.Formula α :=
  fo%[a, b, c, q0, q1, q2, w0, w1, w2] ∃ p0 p1 p2 u0 u1 u2, succWF⟨q0, q1, q2, p0, p1, p2⟩ ∧
    succWF⟨u0, u1, u2, w0, w1, w2⟩ ∧ r3F⟨a, b, c, p0, p1, p2, u0, u1, u2⟩

@[rzsimp] theorem rz_sh3F (a b c q0 q1 q2 w0 w1 w2 : α) :
    RZ ρ (sh3F a b c q0 q1 q2 w0 w1 w2) v ↔
      Shift (guessOf ρ).ow ((guessOf ρ).r3 (v a) (v b) (v c)) (v q0, v q1, v q2)
        (v w0, v w1, v w2) := by
  rz_tac [sh3F]; simp only [Shift, Prod.exists]

end Derived

section Compare

variable (v : α → A)

/-- `ratVal r ≤ ratVal r'`, by products. -/
noncomputable def le2F (r r' : α) : memLang.Formula α :=
  fo%[r, r'] ¬ ∃ w0 w1 w2, ¬ fin2F⟨r', r, w0, w1, w2⟩ ∧ fin2F⟨r, r', w0, w1, w2⟩ ∧
    ∀ u0 u1 u2, owF⟨w0, w1, w2, u0, u1, u2⟩ → ¬ (u0 ≐ w0 ∧ u1 ≐ w1 ∧ u2 ≐ w2) →
      (fin2F⟨r', r, u0, u1, u2⟩ ↔ fin2F⟨r, r', u0, u1, u2⟩)

@[rzsimp] theorem rz_le2F (r r' : α) : RZ ρ (le2F r r') v ↔ LE2 (guessOf ρ) (v r) (v r') := by
  rz_tac [le2F]; sem_tac [LE2, LtW]

/-- The triangle inequality, by products. -/
noncomputable def triF (a b c : α) : memLang.Formula α :=
  fo%[a, b, c] ¬ ∃ w0 w1 w2, ¬ s3F⟨a, b, c, w0, w1, w2⟩ ∧ fin3F⟨a, b, c, w0, w1, w2⟩ ∧
    ∀ u0 u1 u2, owF⟨w0, w1, w2, u0, u1, u2⟩ → ¬ (u0 ≐ w0 ∧ u1 ≐ w1 ∧ u2 ≐ w2) →
      (s3F⟨a, b, c, u0, u1, u2⟩ ↔ fin3F⟨a, b, c, u0, u1, u2⟩)

@[rzsimp] theorem rz_triF (a b c : α) : RZ ρ (triF a b c) v ↔ Tri (guessOf ρ) (v a) (v b) (v c) := by
  rz_tac [triF]; sem_tac [Tri, LtW]

/-- Moving `c` to `x` stays within the threshold. -/
noncomputable def withinF (c x : α) : memLang.Formula α :=
  fo%[c, x] ∀ y r t, valF⟨c, y⟩ → distF⟨y, x, r⟩ → thrF⟨t⟩ → le2F⟨r, t⟩

@[rzsimp] theorem rz_withinF (c x : α) :
    RZ ρ (withinF c x) v ↔ Within (guessOf ρ) (v c) (v x) := by
  rz_tac [withinF]; rfl

/-- The injection at `P` from the cells into the units. -/
noncomputable def injCUF (P a w : α) : memLang.Formula α :=
  fo%[P, a, w] (∀ x y, injF⟨P, x, y⟩ → (cellF⟨x⟩ ∧ labelF⟨x, a⟩ ∧ valF⟨x, w⟩) ∧ unitF⟨P, a, y⟩) ∧
    (∀ x, (cellF⟨x⟩ ∧ labelF⟨x, a⟩ ∧ valF⟨x, w⟩) → ∃ y, injF⟨P, x, y⟩) ∧
    (∀ x y y', injF⟨P, x, y⟩ → injF⟨P, x, y'⟩ → y ≐ y') ∧
    (∀ x x' y, injF⟨P, x, y⟩ → injF⟨P, x', y⟩ → x ≐ x') ∧
    (∃ y, unitF⟨P, a, y⟩ ∧ ∀ x, ¬ injF⟨P, x, y⟩)

@[rzsimp] theorem rz_injCUF (P a w : α) :
    RZ ρ (injCUF P a w) v ↔
      IsInjNS ((guessOf ρ).inj (v P)) (CV (v a) (v w)) (UN (v P) (v a)) := by
  rz_tac [injCUF]; rfl

/-- The injection at `P` from the units into the cells. -/
noncomputable def injUCF (P a w : α) : memLang.Formula α :=
  fo%[P, a, w] (∀ x y, injF⟨P, x, y⟩ → unitF⟨P, a, x⟩ ∧ (cellF⟨y⟩ ∧ labelF⟨y, a⟩ ∧ valF⟨y, w⟩)) ∧
    (∀ x, unitF⟨P, a, x⟩ → ∃ y, injF⟨P, x, y⟩) ∧
    (∀ x y y', injF⟨P, x, y⟩ → injF⟨P, x, y'⟩ → y ≐ y') ∧
    (∀ x x' y, injF⟨P, x, y⟩ → injF⟨P, x', y⟩ → x ≐ x') ∧
    (∃ y, (cellF⟨y⟩ ∧ labelF⟨y, a⟩ ∧ valF⟨y, w⟩) ∧ ∀ x, ¬ injF⟨P, x, y⟩)

@[rzsimp] theorem rz_injUCF (P a w : α) :
    RZ ρ (injUCF P a w) v ↔
      IsInjNS ((guessOf ρ).inj (v P)) (UN (v P) (v a)) (CV (v a) (v w)) := by
  rz_tac [injUCF]; rfl

/-- The bijection at `(w, a)` from the cells sent to `w` into the units of `P`. -/
noncomputable def bijCFF (w a P : α) : memLang.Formula α :=
  fo%[w, a, P] (∀ x y, bijF⟨w, a, x, y⟩ → (cellF⟨x⟩ ∧ labelF⟨x, a⟩ ∧ fF⟨x, w⟩) ∧ unitF⟨P, a, y⟩) ∧
    (∀ x, (cellF⟨x⟩ ∧ labelF⟨x, a⟩ ∧ fF⟨x, w⟩) → ∃ y, bijF⟨w, a, x, y⟩) ∧
    (∀ y, unitF⟨P, a, y⟩ → ∃ x, bijF⟨w, a, x, y⟩) ∧
    (∀ x y y', bijF⟨w, a, x, y⟩ → bijF⟨w, a, x, y'⟩ → y ≐ y') ∧
    (∀ x x' y, bijF⟨w, a, x, y⟩ → bijF⟨w, a, x', y⟩ → x ≐ x')

@[rzsimp] theorem rz_bijCFF (w a P : α) :
    RZ ρ (bijCFF w a P) v ↔
      IsBijRel ((guessOf ρ).bij (v w) (v a)) (CF (guessOf ρ) (v a) (v w)) (UN (v P) (v a)) := by
  rz_tac [bijCFF]; rfl

end Compare

/-! ### The clauses of the kernel -/

section Clauses

theorem mulCert_iff {W : Type} {Le : W → W → Prop} {X Y : W → Prop} {R C : W → W → Prop} :
    MulCert Le X Y R C ↔
      (∀ q w, R q w ↔ Xor (Shift Le R q w) (Xor (Y q ∧ X w) (C q w))) ∧
      (∀ q w w', SuccPos Le (AllP W) w w' →
        (C q w' ↔ maj (Shift Le R q w) (Y q ∧ X w) (C q w))) ∧
      (∀ q w, MinPos Le (AllP W) w → ¬ C q w) ∧
      (∀ q w, MaxPos Le (AllP W) w → ¬ maj (Shift Le R q w) (Y q ∧ X w) (C q w)) ∧
      (∀ q q' w, SuccPos Le (AllP W) q q' → MaxPos Le (AllP W) w → ¬ R q' w) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- The order of the triples is linear. -/
noncomputable def linC : memLang.Sentence :=
  fo% (∀ a0 a1 a2, owF⟨a0, a1, a2, a0, a1, a2⟩) ∧
    (∀ a0 a1 a2 b0 b1 b2 c0 c1 c2, owF⟨a0, a1, a2, b0, b1, b2⟩ → owF⟨b0, b1, b2, c0, c1, c2⟩ →
      owF⟨a0, a1, a2, c0, c1, c2⟩) ∧
    (∀ a0 a1 a2 b0 b1 b2, owF⟨a0, a1, a2, b0, b1, b2⟩ → owF⟨b0, b1, b2, a0, a1, a2⟩ →
      (a0 ≐ b0 ∧ a1 ≐ b1 ∧ a2 ≐ b2)) ∧
    (∀ a0 a1 a2 b0 b1 b2, owF⟨a0, a1, a2, b0, b1, b2⟩ ∨ owF⟨b0, b1, b2, a0, a1, a2⟩)

theorem rz_linC : RZ ρ linC default ↔ IsLinOrd (guessOf ρ).ow := by
  rz_tac [linC]; sem_tac [IsLinOrd]

/-- The diagonal positions are ordered as the positions. -/
noncomputable def emb1C : memLang.Sentence :=
  fo% ∀ p q, posnF⟨p⟩ → posnF⟨q⟩ → (owF⟨p, p, p, q, q, q⟩ ↔ leF⟨p, q⟩)

theorem rz_emb1C : RZ ρ emb1C default ↔
    ∀ p q : A, RPPosn p → RPPosn q → ((guessOf ρ).ow (diag p) (diag q) ↔ RPLe p q) := by
  rz_tac [emb1C]; sem_tac

/-- The diagonal positions are at the bottom. -/
noncomputable def emb2C : memLang.Sentence :=
  fo% ∀ w0 w1 w2 p, (∀ q, posnF⟨q⟩ → ¬ (w0 ≐ q ∧ w1 ≐ q ∧ w2 ≐ q)) → posnF⟨p⟩ →
    owF⟨p, p, p, w0, w1, w2⟩

theorem rz_emb2C : RZ ρ emb2C default ↔
    ∀ (w : W3 A) (p : A), (∀ q, RPPosn q → w ≠ diag q) → RPPosn p → (guessOf ρ).ow (diag p) w := by
  rz_tac [emb2C]; sem_tac

/-- There is a position. -/
noncomputable def posnC : memLang.Sentence := fo% ∃ p, posnF⟨p⟩

theorem rz_posnC : RZ ρ posnC default ↔ ∃ p, RPPosn (A := A) p := by
  rz_tac [posnC]

/-- The multiplication certificates `N' r · D' r'`. -/
noncomputable def mul2C : memLang.Sentence :=
  fo% ∀ r r', (∀ q0 q1 q2 w0 w1 w2, r2F⟨r, r', q0, q1, q2, w0, w1, w2⟩ ↔
      xorF⦃sh2F⟨r, r', q0, q1, q2, w0, w1, w2⟩,
        xorF⦃ydF⟨r', q0, q1, q2⟩ ∧ xnF⟨r, w0, w1, w2⟩, c2F⟨r, r', q0, q1, q2, w0, w1, w2⟩⦄⦄) ∧
    (∀ q0 q1 q2 w0 w1 w2 u0 u1 u2, succWF⟨w0, w1, w2, u0, u1, u2⟩ →
      (c2F⟨r, r', q0, q1, q2, u0, u1, u2⟩ ↔ majF⦃sh2F⟨r, r', q0, q1, q2, w0, w1, w2⟩,
        ydF⟨r', q0, q1, q2⟩ ∧ xnF⟨r, w0, w1, w2⟩, c2F⟨r, r', q0, q1, q2, w0, w1, w2⟩⦄)) ∧
    (∀ q0 q1 q2 w0 w1 w2, minWF⟨w0, w1, w2⟩ → ¬ c2F⟨r, r', q0, q1, q2, w0, w1, w2⟩) ∧
    (∀ q0 q1 q2 w0 w1 w2, maxWF⟨w0, w1, w2⟩ → ¬ majF⦃sh2F⟨r, r', q0, q1, q2, w0, w1, w2⟩,
        ydF⟨r', q0, q1, q2⟩ ∧ xnF⟨r, w0, w1, w2⟩, c2F⟨r, r', q0, q1, q2, w0, w1, w2⟩⦄) ∧
    (∀ q0 q1 q2 p0 p1 p2 w0 w1 w2, succWF⟨q0, q1, q2, p0, p1, p2⟩ → maxWF⟨w0, w1, w2⟩ →
      ¬ r2F⟨r, r', p0, p1, p2, w0, w1, w2⟩)

theorem rz_mul2C : RZ ρ mul2C default ↔ ∀ r r' : A,
    MulCert (guessOf ρ).ow (XN r) (YD (guessOf ρ).ow r') ((guessOf ρ).r2 r r') ((guessOf ρ).c2 r r') := by
  rz_tac [mul2C]; simp only [mulCert_iff, Prod.forall]

/-- The multiplication certificates `M2 a b · D' c`. -/
noncomputable def mul3C : memLang.Sentence :=
  fo% ∀ a b c, (∀ q0 q1 q2 w0 w1 w2, r3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩ ↔
      xorF⦃sh3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩,
        xorF⦃ydF⟨c, q0, q1, q2⟩ ∧ fin2F⟨a, b, w0, w1, w2⟩, c3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩⦄⦄) ∧
    (∀ q0 q1 q2 w0 w1 w2 u0 u1 u2, succWF⟨w0, w1, w2, u0, u1, u2⟩ →
      (c3F⟨a, b, c, q0, q1, q2, u0, u1, u2⟩ ↔ majF⦃sh3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩,
        ydF⟨c, q0, q1, q2⟩ ∧ fin2F⟨a, b, w0, w1, w2⟩, c3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩⦄)) ∧
    (∀ q0 q1 q2 w0 w1 w2, minWF⟨w0, w1, w2⟩ → ¬ c3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩) ∧
    (∀ q0 q1 q2 w0 w1 w2, maxWF⟨w0, w1, w2⟩ → ¬ majF⦃sh3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩,
        ydF⟨c, q0, q1, q2⟩ ∧ fin2F⟨a, b, w0, w1, w2⟩, c3F⟨a, b, c, q0, q1, q2, w0, w1, w2⟩⦄) ∧
    (∀ q0 q1 q2 p0 p1 p2 w0 w1 w2, succWF⟨q0, q1, q2, p0, p1, p2⟩ → maxWF⟨w0, w1, w2⟩ →
      ¬ r3F⟨a, b, c, p0, p1, p2, w0, w1, w2⟩)

theorem rz_mul3C : RZ ρ mul3C default ↔ ∀ a b c : A,
    MulCert (guessOf ρ).ow (Fin2 (guessOf ρ).ow (guessOf ρ).r2 a b) (YD (guessOf ρ).ow c)
      ((guessOf ρ).r3 a b c) ((guessOf ρ).c3 a b c) := by
  rz_tac [mul3C]; simp only [mulCert_iff, Prod.forall]

/-- The sums of two `M3`. -/
noncomputable def sumC : memLang.Sentence :=
  fo% ∀ a b c, (∀ w0 w1 w2, s3F⟨a, b, c, w0, w1, w2⟩ ↔
      xorF⦃fin3F⟨b, a, c, w0, w1, w2⟩, xorF⦃fin3F⟨c, a, b, w0, w1, w2⟩, csF⟨a, b, c, w0, w1, w2⟩⦄⦄) ∧
    (∀ w0 w1 w2 u0 u1 u2, succWF⟨w0, w1, w2, u0, u1, u2⟩ →
      (csF⟨a, b, c, u0, u1, u2⟩ ↔ majF⦃fin3F⟨b, a, c, w0, w1, w2⟩, fin3F⟨c, a, b, w0, w1, w2⟩,
        csF⟨a, b, c, w0, w1, w2⟩⦄)) ∧
    (∀ w0 w1 w2, minWF⟨w0, w1, w2⟩ → ¬ csF⟨a, b, c, w0, w1, w2⟩) ∧
    (∀ w0 w1 w2, maxWF⟨w0, w1, w2⟩ → ¬ majF⦃fin3F⟨b, a, c, w0, w1, w2⟩,
      fin3F⟨c, a, b, w0, w1, w2⟩, csF⟨a, b, c, w0, w1, w2⟩⦄)

theorem rz_sumC : RZ ρ sumC default ↔ ∀ r1 r2 r3 : A,
    RippleSum (guessOf ρ).ow (Fin3 (guessOf ρ).ow (guessOf ρ).r3 r2 r1 r3)
      (Fin3 (guessOf ρ).ow (guessOf ρ).r3 r3 r1 r2) ((guessOf ρ).s3 r1 r2 r3)
      ((guessOf ρ).cs r1 r2 r3) := by
  rz_tac [sumC]; simp only [RippleSum, Prod.forall]

/-- Distances are nonnegative, and zero exactly between equal points. -/
noncomputable def nnC : memLang.Sentence :=
  fo% ∀ x y r, pointF⟨x⟩ → pointF⟨y⟩ → distF⟨x, y, r⟩ →
    (negF⟨r⟩ → ¬ hasNumF⟨r⟩ ∨ ¬ hasDenF⟨r⟩) ∧ ((¬ hasNumF⟨r⟩ ∨ ¬ hasDenF⟨r⟩) ↔ x ≐ y)

theorem rz_nnC : RZ ρ nnC default ↔ ∀ x y r : A, RPPoint x → RPPoint y → RPDist x y r →
    (RPNeg r → ¬ HasNum r ∨ ¬ HasDen r) ∧ ((¬ HasNum r ∨ ¬ HasDen r) ↔ x = y) := by
  rz_tac [nnC]

/-- The threshold is positive. -/
noncomputable def thrC : memLang.Sentence :=
  fo% ∀ t, thrF⟨t⟩ → ¬ negF⟨t⟩ ∧ hasNumF⟨t⟩ ∧ hasDenF⟨t⟩

theorem rz_thrC : RZ ρ thrC default ↔ ∀ t : A, RPThr t → ¬ RPNeg t ∧ HasNum t ∧ HasDen t := by
  rz_tac [thrC]

/-- Distances are symmetric. -/
noncomputable def symC : memLang.Sentence :=
  fo% ∀ x y rxy ryx, pointF⟨x⟩ → pointF⟨y⟩ → distF⟨x, y, rxy⟩ → distF⟨y, x, ryx⟩ →
    le2F⟨rxy, ryx⟩ ∧ le2F⟨ryx, rxy⟩

theorem rz_symC : RZ ρ symC default ↔ ∀ x y rxy ryx : A, RPPoint x → RPPoint y →
    RPDist x y rxy → RPDist y x ryx → LE2 (guessOf ρ) rxy ryx ∧ LE2 (guessOf ρ) ryx rxy := by
  rz_tac [symC]

/-- The triangle inequality. -/
noncomputable def triC : memLang.Sentence :=
  fo% ∀ x y z rxy rxz ryz, pointF⟨x⟩ → pointF⟨y⟩ → pointF⟨z⟩ → distF⟨x, y, rxy⟩ →
    distF⟨x, z, rxz⟩ → distF⟨y, z, ryz⟩ → triF⟨rxz, rxy, ryz⟩

theorem rz_triC : RZ ρ triC default ↔ ∀ x y z rxy rxz ryz : A, RPPoint x → RPPoint y →
    RPPoint z → RPDist x y rxy → RPDist x z rxz → RPDist y z ryz → Tri (guessOf ρ) rxz rxy ryz := by
  rz_tac [triC]

/-- The database violates the constraint. -/
noncomputable def nsC : memLang.Sentence :=
  fo% ∃ w, pointF⟨w⟩ ∧ ∀ P, profF⟨w, P⟩ → ∃ a, attrF⟨a⟩ ∧
    ((dirF⟨P⟩ ∧ injCUF⟨P, a, w⟩) ∨ (¬ dirF⟨P⟩ ∧ injUCF⟨P, a, w⟩))

theorem rz_nsC : RZ ρ nsC default ↔ ∃ v : A, RPPoint v ∧ ∀ P : A, RPProf v P → ∃ a : A, RPAttr a ∧
    (((guessOf ρ).dir P ∧ IsInjNS ((guessOf ρ).inj P) (CV a v) (UN P a)) ∨
      (¬ (guessOf ρ).dir P ∧ IsInjNS ((guessOf ρ).inj P) (UN P a) (CV a v))) := by
  rz_tac [nsC]

/-- Each cell is moved to a point within the threshold. -/
noncomputable def rep1C : memLang.Sentence :=
  fo% ∀ c, cellF⟨c⟩ → ∃ w, fF⟨c, w⟩ ∧ pointF⟨w⟩ ∧ withinF⟨c, w⟩

theorem rz_rep1C : RZ ρ rep1C default ↔ ∀ c : A, RPCell c → ∃ v : A, (guessOf ρ).f c v ∧
    RPPoint v ∧ Within (guessOf ρ) c v := by
  rz_tac [rep1C]

/-- Each cell is moved to one point. -/
noncomputable def rep2C : memLang.Sentence :=
  fo% ∀ c w w', cellF⟨c⟩ → fF⟨c, w⟩ → fF⟨c, w'⟩ → w ≐ w'

theorem rz_rep2C : RZ ρ rep2C default ↔ ∀ c v v' : A, RPCell c → (guessOf ρ).f c v →
    (guessOf ρ).f c v' → v = v' := by
  rz_tac [rep2C]

/-- The repaired database satisfies the constraint. -/
noncomputable def satC : memLang.Sentence :=
  fo% ∀ w, pointF⟨w⟩ → ∃ P, profF⟨w, P⟩ ∧ ∀ a, attrF⟨a⟩ → bijCFF⟨w, a, P⟩

theorem rz_satC : RZ ρ satC default ↔ ∀ v : A, RPPoint v → ∃ P : A, RPProf v P ∧ ∀ a : A,
    RPAttr a → IsBijRel ((guessOf ρ).bij v a) (CF (guessOf ρ) a v) (UN P a) := by
  rz_tac [satC]

end Clauses

end Real

end RepairProof
