import Proof.Kernel1

/-!
# Atomic formulas of the kernel and their meaning on well-formed structures
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Kr

variable {k : ℕ} {Pm : Type} [DecidableEq Pm]

/-- A variable. -/
abbrev V (Pm : Type) := Pm ⊕ ℕ

/-- The term of a variable. -/
abbrev tv (x : V Pm) : (L' k).Term (V Pm) := Language.Term.var x

def isPosF (x : V Pm) : (L' k).Formula (V Pm) := Relations.formula₁ sIsPos (tv x)
def isNegF (x : V Pm) : (L' k).Formula (V Pm) := Relations.formula₁ sIsNeg (tv x)
def validF (x p : V Pm) : (L' k).Formula (V Pm) := Relations.formula₂ sArgAt (tv x) (tv p)
def isVarF (x p : V Pm) : (L' k).Formula (V Pm) := Relations.formula₂ sArgVar (tv x) (tv p)
def predBitF (x p : V Pm) : (L' k).Formula (V Pm) := Relations.formula₂ sPredBit (tv x) (tv p)
def argBitF (x p b : V Pm) : (L' k).Formula (V Pm) :=
  Relations.formula sArgBit ![tv x, tv p, tv b]
def eqF (x y : V Pm) : (L' k).Formula (V Pm) := (tv x).equal (tv y)
def boolF (b : Bool) : (L' k).Formula (V Pm) := if b then ⊤ else ⊥

/-- Two slots hold the same term (the name of the bit variable is `30`). -/
noncomputable def sameF (x p x' p' : V Pm) : (L' k).Formula (V Pm) :=
  (isVarF x p).iff (isVarF x' p') ⊓
    allN 30 ((argBitF x p (.inr 30)).iff (argBitF x' p' (.inr 30)))

/-- Same predicate and arity (the name of the position variable is `31`). -/
noncomputable def spaF (x x' : V Pm) : (L' k).Formula (V Pm) :=
  allN 31 (((predBitF x (.inr 31)).iff (predBitF x' (.inr 31))) ⊓
    ((validF x (.inr 31)).iff (validF x' (.inr 31))))

/-- The closure atom `E c c'(s, x, p, x', p')`. -/
def eAt (c c' : Option (Fin k)) (sv : Fin k → Pm) (x p x' p' : V Pm) : (L' k).Formula (V Pm) :=
  Relations.formula (sE c c') (Fin.append (fun i => tv (.inl (sv i))) ![tv x, tv p, tv x', tv p'])

/-- The order atom `O c c'(s, x, p, x', p')`. -/
def oAt (c c' : Option (Fin k)) (sv : Fin k → Pm) (x p x' p' : V Pm) : (L' k).Formula (V Pm) :=
  Relations.formula (sO c c') (Fin.append (fun i => tv (.inl (sv i))) ![tv x, tv p, tv x', tv p'])

/-- The homomorphism atom `H c(s, x, x')`. -/
def hAt (c : Option (Fin k)) (sv : Fin k → Pm) (x x' : V Pm) : (L' k).Formula (V Pm) :=
  Relations.formula (sH c) (Fin.append (fun i => tv (.inl (sv i))) ![tv x, tv x'])

/-- The closure atom of a single unfolding. -/
def e1At (c c' : Option (Fin 1)) (sv : Fin 1 → Pm) (x p x' p' : V Pm) : (L' k).Formula (V Pm) :=
  Relations.formula (sE1 c c') (Fin.append (fun i => tv (.inl (sv i))) ![tv x, tv p, tv x', tv p'])

/-- The order atom of a single unfolding. -/
def o1At (c c' : Option (Fin 1)) (sv : Fin 1 → Pm) (x p x' p' : V Pm) : (L' k).Formula (V Pm) :=
  Relations.formula (sO1 c c') (Fin.append (fun i => tv (.inl (sv i))) ![tv x, tv p, tv x', tv p'])

/-! ### Realization -/

variable {A : Type} [Language.negQuery.Structure A] (ρ : (blk k).Assignment A)

/-- Realization in the kernel vocabulary. -/
abbrev Rz (φ : (L' k).Formula (V Pm)) (v : V Pm → A) : Prop :=
  @Formula.Realize _ A (kStr ρ) _ φ v

/-- The closure of the `k`-unfoldings, read off the assignment. -/
def Erel (s : Fin k → A) (u v : Pres.Slot k A A) : Prop :=
  ρ (.E u.1 v.1) (Fin.append s ![u.2.1, u.2.2, v.2.1, v.2.2])

/-- The order of the `k`-unfoldings, read off the assignment. -/
def Orel (s : Fin k → A) (u v : Pres.Slot k A A) : Prop :=
  ρ (.O u.1 v.1) (Fin.append s ![u.2.1, u.2.2, v.2.1, v.2.2])

/-- The homomorphisms of the `k`-unfoldings, read off the assignment. -/
def Hrel (s : Fin k → A) (x : A) (c : Option (Fin k)) (x' : A) : Prop :=
  ρ (.H c) (Fin.append s ![x, x'])

/-- The closure of the single unfoldings, read off the assignment. -/
def E1rel (s : Fin 1 → A) (u v : Pres.Slot 1 A A) : Prop :=
  ρ (.E1 u.1 v.1) (Fin.append s ![u.2.1, u.2.2, v.2.1, v.2.2])

/-- The order of the single unfoldings, read off the assignment. -/
def O1rel (s : Fin 1 → A) (u v : Pres.Slot 1 A A) : Prop :=
  ρ (.O1 u.1 v.1) (Fin.append s ![u.2.1, u.2.2, v.2.1, v.2.2])

theorem append_realize {m n : ℕ} (f : Fin m → V Pm) (g : Fin n → V Pm) (v : V Pm → A) :
    (fun i => @Language.Term.realize (L' k) A (kStr ρ) _ v
      (Fin.append (fun i => (tv (k := k) (f i))) (fun j => tv (g j)) i)) =
      Fin.append (fun i => v (f i)) (fun j => v (g j)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem vec4 (a b c d : V Pm) :
    (![tv (k := k) a, tv b, tv c, tv d]) = fun j => tv (![a, b, c, d] j) := by
  funext j; fin_cases j <;> rfl

theorem vec2 (a b : V Pm) : (![tv (k := k) a, tv b]) = fun j => tv (![a, b] j) := by
  funext j; fin_cases j <;> rfl

theorem comp4 (v : V Pm → A) (a b c d : V Pm) :
    (fun j => v (![a, b, c, d] j)) = ![v a, v b, v c, v d] := by
  funext j; fin_cases j <;> rfl

theorem comp2' (v : V Pm → A) (a b : V Pm) : (fun j => v (![a, b] j)) = ![v a, v b] := by
  funext j; fin_cases j <;> rfl

variable {ρ}

theorem rz_inf {φ ψ : (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (φ ⊓ ψ) v ↔ Rz ρ φ v ∧ Rz ρ ψ v := by
  letI := kStr ρ; exact Formula.realize_inf

theorem rz_sup {φ ψ : (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (φ ⊔ ψ) v ↔ Rz ρ φ v ∨ Rz ρ ψ v := by
  letI := kStr ρ; exact Formula.realize_sup

theorem rz_not {φ : (L' k).Formula (V Pm)} {v : V Pm → A} : Rz ρ (∼φ) v ↔ ¬Rz ρ φ v := by
  letI := kStr ρ; exact Formula.realize_not

theorem rz_imp {φ ψ : (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (φ.imp ψ) v ↔ (Rz ρ φ v → Rz ρ ψ v) := by
  letI := kStr ρ; exact Formula.realize_imp

theorem rz_iff {φ ψ : (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (φ.iff ψ) v ↔ (Rz ρ φ v ↔ Rz ρ ψ v) := by
  letI := kStr ρ; exact Formula.realize_iff

theorem rz_iInf {ι : Type} [Finite ι] {f : ι → (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (Formula.iInf f) v ↔ ∀ i, Rz ρ (f i) v := by
  letI := kStr ρ; exact Formula.realize_iInf

theorem rz_iSup {ι : Type} [Finite ι] {f : ι → (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (Formula.iSup f) v ↔ ∃ i, Rz ρ (f i) v := by
  letI := kStr ρ; exact Formula.realize_iSup

theorem rz_allN {n : ℕ} {φ : (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (allN n φ) v ↔ ∀ a, Rz ρ φ (Function.update v (Sum.inr n) a) :=
  realize_allN ρ

theorem rz_exN {n : ℕ} {φ : (L' k).Formula (V Pm)} {v : V Pm → A} :
    Rz ρ (exN n φ) v ↔ ∃ a, Rz ρ φ (Function.update v (Sum.inr n) a) :=
  realize_exN ρ

theorem rz_bool {b : Bool} {v : V Pm → A} : Rz ρ (boolF b) v ↔ b = true := by
  letI := kStr ρ; cases b <;> simp [boolF, Rz]

theorem rz_eq {x y : V Pm} {v : V Pm → A} : Rz ρ (eqF x y) v ↔ v x = v y := by
  letI := kStr ρ; simp [eqF, Rz]

theorem rz_isPos {x : V Pm} {v : V Pm → A} : Rz ρ (isPosF x) v ↔ Spec.IsPos (v x) := by
  letI := kStr ρ
  simp only [Rz, isPosF, Formula.realize_rel₁, Language.Term.realize_var, Language.relMap_sumInl]
  rfl

theorem rz_isNeg {x : V Pm} {v : V Pm → A} : Rz ρ (isNegF x) v ↔ Spec.IsNeg (v x) := by
  letI := kStr ρ
  simp only [Rz, isNegF, Formula.realize_rel₁, Language.Term.realize_var, Language.relMap_sumInl]
  rfl

theorem rz_argAt {x p : V Pm} {v : V Pm → A} : Rz ρ (validF x p) v ↔ Spec.ArgAt (v x) (v p) := by
  letI := kStr ρ
  simp only [Rz, validF, Formula.realize_rel₂, Language.Term.realize_var, Language.relMap_sumInl]
  rfl

theorem rz_argVar {x p : V Pm} {v : V Pm → A} :
    Rz ρ (isVarF x p) v ↔ Spec.ArgVar (v x) (v p) := by
  letI := kStr ρ
  simp only [Rz, isVarF, Formula.realize_rel₂, Language.Term.realize_var, Language.relMap_sumInl]
  rfl

theorem rz_predBit {x p : V Pm} {v : V Pm → A} :
    Rz ρ (predBitF x p) v ↔ Spec.PredBit (v x) (v p) := by
  letI := kStr ρ
  simp only [Rz, predBitF, Formula.realize_rel₂, Language.Term.realize_var, Language.relMap_sumInl]
  rfl

theorem rz_argBit {x p b : V Pm} {v : V Pm → A} :
    Rz ρ (argBitF x p b) v ↔ Spec.ArgBit (v x) (v p) (v b) := by
  letI := kStr ρ
  simp only [Rz, argBitF, Formula.realize_rel, Language.relMap_sumInl, Spec.ArgBit]
  apply iff_of_eq
  congr 1
  funext j; fin_cases j <;> rfl

theorem rz_eAt {c c' : Option (Fin k)} {sv : Fin k → Pm} {x p x' p' : V Pm} {v : V Pm → A} :
    Rz ρ (eAt c c' sv x p x' p') v ↔
      Erel ρ (fun i => v (.inl (sv i))) (c, v x, v p) (c', v x', v p') := by
  letI := kStr ρ
  simp only [Rz, eAt, Formula.realize_rel, Language.relMap_sumInr]
  rw [vec4, append_realize, comp4]
  rfl

theorem rz_oAt {c c' : Option (Fin k)} {sv : Fin k → Pm} {x p x' p' : V Pm} {v : V Pm → A} :
    Rz ρ (oAt c c' sv x p x' p') v ↔
      Orel ρ (fun i => v (.inl (sv i))) (c, v x, v p) (c', v x', v p') := by
  letI := kStr ρ
  simp only [Rz, oAt, Formula.realize_rel, Language.relMap_sumInr]
  rw [vec4, append_realize, comp4]
  rfl

theorem rz_hAt {c : Option (Fin k)} {sv : Fin k → Pm} {x x' : V Pm} {v : V Pm → A} :
    Rz ρ (hAt c sv x x') v ↔ Hrel ρ (fun i => v (.inl (sv i))) (v x) c (v x') := by
  letI := kStr ρ
  simp only [Rz, hAt, Formula.realize_rel, Language.relMap_sumInr]
  rw [vec2, append_realize, comp2']
  rfl

theorem rz_e1At {c c' : Option (Fin 1)} {sv : Fin 1 → Pm} {x p x' p' : V Pm} {v : V Pm → A} :
    Rz ρ (e1At (k := k) c c' sv x p x' p') v ↔
      E1rel ρ (fun i => v (.inl (sv i))) (c, v x, v p) (c', v x', v p') := by
  letI := kStr ρ
  simp only [Rz, e1At, Formula.realize_rel, Language.relMap_sumInr]
  rw [vec4, append_realize, comp4]
  rfl

theorem rz_o1At {c c' : Option (Fin 1)} {sv : Fin 1 → Pm} {x p x' p' : V Pm} {v : V Pm → A} :
    Rz ρ (o1At (k := k) c c' sv x p x' p') v ↔
      O1rel ρ (fun i => v (.inl (sv i))) (c, v x, v p) (c', v x', v p') := by
  letI := kStr ρ
  simp only [Rz, o1At, Formula.realize_rel, Language.relMap_sumInr]
  rw [vec4, append_realize, comp4]
  rfl

/-! ### On well-formed structures -/

variable [Fintype A] (hwf : Spec.WellFormedStr A)

theorem rz_valid {x p : V Pm} {v : V Pm → A} :
    Rz ρ (validF x p) v ↔ (Spec.pres hwf).valid (v x) (v p) := by
  rw [rz_argAt, Spec.pres_valid]

theorem rz_isVar {x p : V Pm} {v : V Pm → A} :
    Rz ρ (isVarF x p) v ↔ ((Spec.pres hwf).tm (v x) (v p)).IsVar := by
  rw [rz_argVar, Spec.pres_isVar]

theorem rz_same {x p x' p' : V Pm} (h1 : x ≠ .inr 30) (h2 : p ≠ .inr 30) (h3 : x' ≠ .inr 30)
    (h4 : p' ≠ .inr 30) {v : V Pm → A} :
    Rz ρ (sameF x p x' p') v ↔
      (Spec.pres hwf).tm (v x) (v p) = (Spec.pres hwf).tm (v x') (v p') := by
  rw [Spec.pres_tm_eq]
  simp only [sameF, rz_inf, rz_iff, rz_argVar, rz_allN, rz_argBit, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4,
    Function.update_self]

theorem rz_spa {x x' : V Pm} (h1 : x ≠ .inr 31) (h2 : x' ≠ .inr 31) {v : V Pm → A} :
    Rz ρ (spaF x x') v ↔ (Spec.pres hwf).SPA (v x) (v x') := by
  rw [Spec.pres_SPA]
  simp only [spaF, rz_inf, rz_iff, rz_predBit, rz_argAt, rz_allN, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_self]
  exact forall_and

end Kr

end Problem
