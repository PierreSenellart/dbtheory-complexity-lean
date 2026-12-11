import Proof.MemExp

/-!
# Membership, part 3: reading the expanded relations at points
-/

namespace Member

open FirstOrder Language Structure DescriptiveComplexity Spec SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

/-- The expanded structure. -/
@[instance_reducible]
noncomputable def mStr (A : Type) [Spec.L.Structure A] [LinearOrder A] :
    mLang.Structure (X.Map A) :=
  X.mapStructure A

abbrev sIsElt : mLang.Relations 1 := mRel.isElt
abbrev sGood : mLang.Relations 1 := mRel.good
abbrev sEx : mLang.Relations 1 := mRel.ex
abbrev sCatom : mLang.Relations 1 := mRel.catom
abbrev sHasQHead : mLang.Relations 1 := mRel.hasQHead
abbrev sContOK : mLang.Relations 1 := mRel.contOK
abbrev sIsPF : mLang.Relations 1 := mRel.isPF
abbrev sChead : mLang.Relations 2 := mRel.chead
abbrev sSameRA : mLang.Relations 2 := mRel.sameRA
abbrev sFitOK : mLang.Relations 2 := mRel.fitOK
abbrev sFaa : mLang.Relations 2 := mRel.faa
abbrev sHasQArg : mLang.Relations 2 := mRel.hasQArg
abbrev sHeadV : mLang.Relations 2 := mRel.headV
abbrev sArg : mLang.Relations 3 := mRel.arg
abbrev sArgV : mLang.Relations 3 := mRel.argV

/-- The relation a point carries. -/
abbrev Rp (p : X.Map A) : A → A → Prop := fun x y => p.1.2 () ![x, y]

theorem relMap_X1 (r : mLang.Relations 1) (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 r ![p] ↔
      @Sentence.Realize (Ln 1) A (strN ![p.1.2]) (X.relSentence r ![p.1.1]) := by
  have h1 : (fun i => (![p] i).1.2) = ![p.1.2] := by funext i; fin_cases i; rfl
  have h2 : (fun i => (![p] i).1.1) = ![p.1.1] := by funext i; fin_cases i; rfl
  show @Sentence.Realize (Ln 1) A (strN fun i => (![p] i).1.2)
    (X.relSentence r fun i => (![p] i).1.1) ↔ _
  rw [h1, h2]
  exact Iff.rfl

theorem relMap_X2 (r : mLang.Relations 2) (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 r ![p, q] ↔
      @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2]) (X.relSentence r ![p.1.1, q.1.1]) := by
  have h1 : (fun i => (![p, q] i).1.2) = ![p.1.2, q.1.2] := by funext i; fin_cases i <;> rfl
  have h2 : (fun i => (![p, q] i).1.1) = ![p.1.1, q.1.1] := by funext i; fin_cases i <;> rfl
  show @Sentence.Realize (Ln 2) A (strN fun i => (![p, q] i).1.2)
    (X.relSentence r fun i => (![p, q] i).1.1) ↔ _
  rw [h1, h2]
  exact Iff.rfl

theorem relMap_X3 (r : mLang.Relations 3) (p q s : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 3 r ![p, q, s] ↔
      @Sentence.Realize (Ln 3) A (strN ![p.1.2, q.1.2, s.1.2])
        (X.relSentence r ![p.1.1, q.1.1, s.1.1]) := by
  have h1 : (fun i => (![p, q, s] i).1.2) = ![p.1.2, q.1.2, s.1.2] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i => (![p, q, s] i).1.1) = ![p.1.1, q.1.1, s.1.1] := by
    funext i; fin_cases i <;> rfl
  show @Sentence.Realize (Ln 3) A (strN fun i => (![p, q, s] i).1.2)
    (X.relSentence r fun i => (![p, q, s] i).1.1) ↔ _
  rw [h1, h2]
  exact Iff.rfl

/-- The simp set unfolding the defining sentences. -/
macro "msimp" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iExs,
  Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp, Formula.realize_iff,
  Formula.realize_sup, Formula.realize_not, realize_cpF, realize_b1, realize_b2, realize_b3,
  realize_eq', Formula.realize_equal, Term.realize_var, Fin.exists_fin_succ_pi,
  Fin.exists_fin_zero_pi, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
  Fin.cons_one, cons_two', cons_three', Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])

theorem rm_isElt (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sIsElt ![p] ↔ p.1.1 = MTag.elt := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) (gd (p.1.1 = MTag.elt) ⊤) ↔ _
  rw [realize_gd]
  simp [Sentence.Realize]

theorem rm_good (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sGood ![p] ↔ A ⊨ goodS := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) (liftS goodS) ↔ _
  rw [realize_liftS]

theorem rm_ex (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sEx ![p] ↔ p.1.1 = MTag.elt ∧ ∃ x, Rp p x x ∧ Ex x := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) (gd (p.1.1 = MTag.elt) exS) ↔ _
  rw [realize_gd]
  simp only [exS]; msimp
  exact Iff.rfl

theorem rm_catom (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sCatom ![p] ↔
      p.1.1 = MTag.elt ∧ ∃ x, Rp p x x ∧ CAtom x := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) (gd (p.1.1 = MTag.elt) catomS) ↔ _
  rw [realize_gd]
  simp only [catomS]; msimp
  exact Iff.rfl

theorem rm_hasQHead (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sHasQHead ![p] ↔
      p.1.1 = MTag.elt ∧ ∃ x, Rp p x x ∧ ∃ n, QHead x n := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) (gd (p.1.1 = MTag.elt) hasQHeadS) ↔ _
  rw [realize_gd]
  simp only [hasQHeadS]; msimp
  exact Iff.rfl

/-- What `contOK` says of a relation. -/
def ContOK (G : A → A → Prop) : Prop :=
  (∀ n, Num n → ∃ m, G n m) ∧ (∀ n m m', G n m → G n m' → m = m') ∧
    (∀ c, CAtom c → ∃ a, QAtom a ∧ (∀ r, Rel c r ↔ Rel a r) ∧
      (∀ i, (∃ n, Arg c i n) ↔ (∃ n, Arg a i n)) ∧ ∀ i n m, Arg c i n → G n m → Arg a i m) ∧
    ∀ i n m, CHead i n → G n m → QHead i m

theorem rm_contOK (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sContOK ![p] ↔ ContOK (Rp p) := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) contOKS ↔ _
  simp only [contOKS]; msimp
  exact Iff.rfl

/-- What `isPF` says of a relation. -/
def IsPF' (F : A → A → Prop) : Prop :=
  (∀ k f, F k f → (Ex k ∧ FactOf f k) ∨ (QAtom k ∧ k = f)) ∧
  (∀ e, Ex e → ∃ f, F e f) ∧ (∀ k f f', F k f → F k f' → f = f') ∧
  (∃ a, QAtom a ∧ F a a) ∧ (∀ a a', QAtom a → QAtom a' → F a a → F a' a' → a = a') ∧
  (∀ k f k' f', F k f → F k' f' → ∀ r, Rel f r ↔ Rel f' r)

theorem rm_isPF (p : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 1 sIsPF ![p] ↔ IsPF' (Rp p) := by
  rw [relMap_X1]
  change @Sentence.Realize (Ln 1) A (strN ![p.1.2]) isPFS ↔ _
  simp only [isPFS]; msimp
  exact Iff.rfl

theorem rm_chead (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 sChead ![p, q] ↔
      (p.1.1 = MTag.elt ∧ q.1.1 = MTag.elt) ∧ ∃ x y, Rp p x x ∧ Rp q y y ∧ CHead x y := by
  rw [relMap_X2]
  change @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2])
    (gd (p.1.1 = MTag.elt ∧ q.1.1 = MTag.elt) cheadS) ↔ _
  rw [realize_gd]
  simp only [cheadS]; msimp
  exact Iff.rfl

theorem rm_sameRA (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 sSameRA ![p, q] ↔
      (p.1.1 = MTag.elt ∧ q.1.1 = MTag.elt) ∧ ∃ x y, Rp p x x ∧ Rp q y y ∧
        (∀ r, Rel x r ↔ Rel y r) ∧ ∀ i, (∃ n, Arg x i n) ↔ (∃ n, Arg y i n) := by
  rw [relMap_X2]
  change @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2])
    (gd (p.1.1 = MTag.elt ∧ q.1.1 = MTag.elt) sameRAS) ↔ _
  rw [realize_gd]
  simp only [sameRAS]; msimp
  exact Iff.rfl

/-- What `fitOK` says of an element and a relation. -/
def FitOK (e : A) (G : A → A → Prop) : Prop :=
  (∀ n, Num n → ∃ m, G n m) ∧ (∀ n m m', G n m → G n m' → m = m') ∧
    (∀ c, CAtom c → ∃ f, FactOf f e ∧ (∀ r, Rel c r ↔ Rel f r) ∧
      (∀ i, (∃ n, Arg c i n) ↔ (∃ n, Arg f i n)) ∧ ∀ i n m, Arg c i n → G n m → Arg f i m) ∧
    ∀ i n m, CHead i n → G n m → Tup e i m

theorem rm_fitOK (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 sFitOK ![p, q] ↔
      p.1.1 = MTag.elt ∧ ∃ e, Rp p e e ∧ Ex e ∧ FitOK e (Rp q) := by
  rw [relMap_X2]
  change @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2]) (gd (p.1.1 = MTag.elt) fitOKS) ↔ _
  rw [realize_gd]
  simp only [fitOKS]; msimp
  exact Iff.rfl

theorem rm_faa (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 sFaa ![p, q] ↔
      q.1.1 = MTag.elt ∧ ∃ a, Rp q a a ∧ QAtom a ∧ Rp p a a := by
  rw [relMap_X2]
  change @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2]) (gd (q.1.1 = MTag.elt) faaS) ↔ _
  rw [realize_gd]
  simp only [faaS]; msimp
  exact Iff.rfl

theorem rm_hasQArg (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 sHasQArg ![p, q] ↔
      q.1.1 = MTag.elt ∧ ∃ i, Rp q i i ∧ ∃ a n, QAtom a ∧ Rp p a a ∧ Arg a i n := by
  rw [relMap_X2]
  change @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2]) (gd (q.1.1 = MTag.elt) hasQArgS) ↔ _
  rw [realize_gd]
  simp only [hasQArgS]; msimp
  exact Iff.rfl

theorem rm_headV (p q : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 2 sHeadV ![p, q] ↔
      p.1.1 = MTag.elt ∧ ∃ i, Rp p i i ∧ ∀ k n, Rp q k n ↔
        ((Ex k ∧ Tup k i n) ∨ (Num k ∧ k = n ∧ QHead i n)) := by
  rw [relMap_X2]
  change @Sentence.Realize (Ln 2) A (strN ![p.1.2, q.1.2]) (gd (p.1.1 = MTag.elt) headVS) ↔ _
  rw [realize_gd]
  simp only [headVS]; msimp
  exact Iff.rfl

theorem rm_arg (p q s : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 3 sArg ![p, q, s] ↔
      (p.1.1 = MTag.elt ∧ q.1.1 = MTag.elt ∧ s.1.1 = MTag.elt) ∧
        ∃ x y z, Rp p x x ∧ Rp q y y ∧ Rp s z z ∧ Arg x y z := by
  rw [relMap_X3]
  change @Sentence.Realize (Ln 3) A (strN ![p.1.2, q.1.2, s.1.2])
    (gd (p.1.1 = MTag.elt ∧ q.1.1 = MTag.elt ∧ s.1.1 = MTag.elt) argS) ↔ _
  rw [realize_gd]
  simp only [argS]; msimp
  exact Iff.rfl

theorem rm_argV (p q s : X.Map A) :
    @RelMap mLang (X.Map A) (mStr A) 3 sArgV ![p, q, s] ↔
      q.1.1 = MTag.elt ∧ ∃ i, Rp q i i ∧ ∀ k n, Rp s k n ↔
        ((Ex k ∧ ∃ f, Rp p k f ∧ Arg f i n) ∨
          (Num k ∧ k = n ∧ ∃ a, QAtom a ∧ Rp p a a ∧ Arg a i n)) := by
  rw [relMap_X3]
  change @Sentence.Realize (Ln 3) A (strN ![p.1.2, q.1.2, s.1.2])
    (gd (q.1.1 = MTag.elt) argVS) ↔ _
  rw [realize_gd]
  simp only [argVS]; msimp
  exact Iff.rfl

/-! ### The points -/

/-- The assignment of the diagonal singleton of an element. -/
def diagA (x : A) : bb.Assignment A := fun _ v => v 0 = x ∧ v 1 = x

/-- The assignment of a relation. -/
def relA (R : A → A → Prop) : bb.Assignment A := fun _ v => R (v 0) (v 1)

theorem domHolds_elt (x : A) : ExpExpansion.DomHolds (X := X) (MTag.elt, diagA x) :=
  (realize_diagS (diagA x)).mpr ⟨x, fun _ _ => Iff.rfl⟩

theorem domHolds_asg (R : A → A → Prop) : ExpExpansion.DomHolds (X := X) (MTag.asg, relA R) := by
  show @Sentence.Realize L1 A (bb.structure₁ (L := LO) (relA R)) ⊤
  let := bb.structure₁ (L := LO) (relA R)
  exact Formula.realize_top.mpr trivial

/-- The point of an element. -/
noncomputable def eltPt (x : A) : X.Map A := ⟨(MTag.elt, diagA x), domHolds_elt x⟩

/-- The point of a relation. -/
noncomputable def asgPt (R : A → A → Prop) : X.Map A := ⟨(MTag.asg, relA R), domHolds_asg R⟩

@[simp] theorem eltPt_tag (x : A) : (eltPt x).1.1 = MTag.elt := rfl
@[simp] theorem asgPt_tag (R : A → A → Prop) : (asgPt R).1.1 = MTag.asg := rfl
@[simp] theorem rp_eltPt (x y z : A) : Rp (eltPt x) y z ↔ (y = x ∧ z = x) := Iff.rfl
@[simp] theorem rp_asgPt (R : A → A → Prop) : Rp (asgPt R) = R := rfl

theorem eq_eltPt {p : X.Map A} (h : p.1.1 = MTag.elt) : ∃ x, p = eltPt x := by
  obtain ⟨⟨t, ρ⟩, hd⟩ := p
  simp only at h
  subst h
  have hd' : ∃ x, ∀ y z, (ρ : bb.Assignment A) () ![y, z] ↔ (y = x ∧ z = x) :=
    (realize_diagS (A := A) ρ).mp hd
  obtain ⟨x, hx⟩ := hd'
  have he : (ρ : bb.Assignment A) = diagA x := by
    funext i v
    cases i
    obtain ⟨w, rfl⟩ : ∃ w : Fin 2 → A, w = v := ⟨v, rfl⟩
    have hv : w = ![w 0, w 1] := by funext j; fin_cases j <;> rfl
    rw [hv]
    exact propext (hx (w 0) (w 1))
  exact ⟨x, Subtype.ext (Prod.ext rfl he)⟩

theorem eltPt_diag {x y : A} : Rp (eltPt x) y y ↔ y = x := by simp

theorem eltPt_injective : Function.Injective (eltPt (A := A)) := by
  intro x y h
  have : Rp (eltPt x) x x := by simp
  rw [h] at this
  simpa using this

end Member
