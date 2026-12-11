import Proof.Mem.Dir2b
import DescriptiveComplexity.Syntax

/-!
# The `Σ₂` sentence
-/

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace EDF.Mem
open Problem Spec FirstOrder Language DescriptiveComplexity

/-- The relation variables of the existential block. -/
inductive B1Ix | c1 | h | m | new | nsym | nar | i1 | p
  deriving DecidableEq

instance : Finite B1Ix :=
  Finite.of_injective (fun i : B1Ix => match i with
    | .c1 => (0 : Fin 8) | .h => 1 | .m => 2 | .new => 3 | .nsym => 4 | .nar => 5 | .i1 => 6
    | .p => 7) (by intro a b h; cases a <;> cases b <;> simp_all)

/-- The existential block. -/
def B1 : SOBlock where
  ι := B1Ix
  arity := fun i => match i with
    | .c1 => 1 | .h => 2 | .m => 1 | .new => 1 | .nsym => 2 | .nar => 5 | .i1 => 2 | .p => 5

/-- The relation variables of the universal block. -/
inductive B2Ix | g | k | kq
  deriving DecidableEq

instance : Finite B2Ix :=
  Finite.of_injective (fun i : B2Ix => match i with | .g => (0 : Fin 3) | .k => 1 | .kq => 2)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- The universal block. -/
def B2 : SOBlock where
  ι := B2Ix
  arity := fun i => match i with | .g => 5 | .k => 2 | .kq => 6

/-- The vocabulary of the kernel. -/
abbrev KL : Language := (L.sum B1.lang).sum B2.lang

abbrev kBnd : KL.Relations 1 := Sum.inl (Sum.inl efBnd)
abbrev kEx : KL.Relations 1 := Sum.inl (Sum.inl efEx)
abbrev kQuery : KL.Relations 1 := Sum.inl (Sum.inl efQuery)
abbrev kPos : KL.Relations 1 := Sum.inl (Sum.inl efPos)
abbrev kFactOf : KL.Relations 2 := Sum.inl (Sum.inl efFactOf)
abbrev kSym : KL.Relations 2 := Sum.inl (Sum.inl efSym)
abbrev kArg : KL.Relations 3 := Sum.inl (Sum.inl efArg)
abbrev kTup : KL.Relations 3 := Sum.inl (Sum.inl efTup)
abbrev kC1 : KL.Relations 1 := Sum.inl (Sum.inr ⟨.c1, rfl⟩)
abbrev kH : KL.Relations 2 := Sum.inl (Sum.inr ⟨.h, rfl⟩)
abbrev kM : KL.Relations 1 := Sum.inl (Sum.inr ⟨.m, rfl⟩)
abbrev kNew : KL.Relations 1 := Sum.inl (Sum.inr ⟨.new, rfl⟩)
abbrev kNSym : KL.Relations 2 := Sum.inl (Sum.inr ⟨.nsym, rfl⟩)
abbrev kNAr : KL.Relations 5 := Sum.inl (Sum.inr ⟨.nar, rfl⟩)
abbrev kI1 : KL.Relations 2 := Sum.inl (Sum.inr ⟨.i1, rfl⟩)
abbrev kP : KL.Relations 5 := Sum.inl (Sum.inr ⟨.p, rfl⟩)
abbrev kG : KL.Relations 5 := Sum.inr ⟨.g, rfl⟩
abbrev kK : KL.Relations 2 := Sum.inr ⟨.k, rfl⟩
abbrev kKQ : KL.Relations 6 := Sum.inr ⟨.kq, rfl⟩

/-! ### Relations of assignments -/

section Extract
variable {A : Type}

def C1of (ρ : B1.Assignment A) : A → Prop := fun a => ρ .c1 ![a]
def Hof (ρ : B1.Assignment A) : A → A → Prop := fun w w' => ρ .h ![w, w']
def Dof (ρ : B1.Assignment A) : QData A where
  M := fun a => ρ .m ![a]
  New := fun b => ρ .new ![b]
  NSym := fun b s => ρ .nsym ![b, s]
  NAr := fun b m t => ρ .nar ![b, m, t.1, t.2.1, t.2.2]
def I1of (ρ : B1.Assignment A) : A → A → Prop := fun a b => ρ .i1 ![a, b]
def Pof (ρ : B1.Assignment A) : A → T3 A → A → Prop :=
  fun e t w => ρ .p ![e, t.1, t.2.1, t.2.2, w]
def Gof (ρ : B2.Assignment A) : A → T3 A → A → Prop :=
  fun e t w => ρ .g ![e, t.1, t.2.1, t.2.2, w]
def Kof (ρ : B2.Assignment A) : A → A → Prop := fun w w' => ρ .k ![w, w']
def KQof (ρ : B2.Assignment A) : T3 A → T3 A → Prop :=
  fun t t' => ρ .kq ![t.1, t.2.1, t.2.2, t'.1, t'.2.1, t'.2.2]

end Extract

/-! ### Formula builders -/

section Builders
variable {α : Type}

noncomputable def qfB (a : α) : KL.Formula α :=
  fo%[a] ∃ e, kEx(e) ∧ kQuery(e) ∧ kFactOf(a, e)
noncomputable def qtB (m w : α) : KL.Formula α :=
  fo%[m, w] ∃ e, kEx(e) ∧ kQuery(e) ∧ kTup(e, m, w)
noncomputable def qvB (w : α) : KL.Formula α :=
  fo%[w] (∃ a, ∃ m, qfB⟨a⟩ ∧ kArg(a, m, w)) ∨ ∃ m, qtB⟨m, w⟩
noncomputable def sameSymB (a a' : α) : KL.Formula α :=
  fo%[a, a'] ∃ s, kSym(a, s) ∧ kSym(a', s)
noncomputable def varQB (t1 t2 t3 : α) : KL.Formula α :=
  fo%[t1, t2, t3] (∃ a, ∃ m, ∃ w, kM(a) ∧ kArg(a, m, w) ∧ t1 ≐ w ∧ t2 ≐ w ∧ t3 ≐ w) ∨
    ∃ b, ∃ m, kNew(b) ∧ kNAr(b, m, t1, t2, t3)
noncomputable def homEB (R : KL.Relations 5) (e : α) : KL.Formula α :=
  fo%[e] (∀ t1, ∀ t2, ∀ t3, ∀ w, ∀ w', (R)(e, t1, t2, t3, w) → (R)(e, t1, t2, t3, w') → w ≐ w') ∧
    (∀ t1, ∀ t2, ∀ t3, varQB⟨t1, t2, t3⟩ → ∃ w, (R)(e, t1, t2, t3, w)) ∧
    (∀ a, kM(a) → ∃ a', kFactOf(a', e) ∧ sameSymB⟨a, a'⟩ ∧
      ∀ m, ∀ w, ∀ w', kArg(a, m, w) → (R)(e, w, w, w, w') → kArg(a', m, w')) ∧
    (∀ b, kNew(b) → ∃ a', kFactOf(a', e) ∧ (∃ s, kNSym(b, s) ∧ kSym(a', s)) ∧
      ∀ m, ∀ t1, ∀ t2, ∀ t3, ∀ w', kNAr(b, m, t1, t2, t3) → (R)(e, t1, t2, t3, w') →
        kArg(a', m, w')) ∧
    (∀ m, ∀ w, ∀ w', qtB⟨m, w⟩ → (R)(e, w, w, w, w') → kTup(e, m, w'))

end Builders

/-! ### The structural conjunct -/

noncomputable def σStruct : KL.Sentence :=
  fo% (∀ a, kC1(a) → qfB⟨a⟩) ∧ (∀ a, kM(a) → kC1(a)) ∧ (∀ b, kNew(b) → kBnd(b)) ∧
    (∀ b, kNew(b) → ∃ s, kNSym(b, s) ∧ ∃ e, ∃ a, kEx(e) ∧ kFactOf(a, e) ∧ kSym(a, s) ∧
      ∀ m, (∃ t1, ∃ t2, ∃ t3, kNAr(b, m, t1, t2, t3)) ↔ (∃ w, kArg(a, m, w))) ∧
    (∀ b, ∀ s, ∀ s', kNSym(b, s) → kNSym(b, s') → s ≐ s') ∧
    (∀ b, ∀ m, ∀ t1, ∀ t2, ∀ t3, ∀ u1, ∀ u2, ∀ u3, kNAr(b, m, t1, t2, t3) →
      kNAr(b, m, u1, u2, u3) → t1 ≐ u1 ∧ t2 ≐ u2 ∧ t3 ≐ u3)

noncomputable def σHOK : KL.Sentence :=
  fo% (∀ w, ∀ w1, ∀ w2, kH(w, w1) → kH(w, w2) → w1 ≐ w2) ∧ (∀ w, qvB⟨w⟩ → ∃ w', kH(w, w')) ∧
    (∀ a, qfB⟨a⟩ → ∃ a', kC1(a') ∧ sameSymB⟨a, a'⟩ ∧
      ∀ m, ∀ w, ∀ w', kArg(a, m, w) → kH(w, w') → kArg(a', m, w')) ∧
    (∀ m, ∀ w, qtB⟨m, w⟩ → kH(w, w))

noncomputable def σSafe : KL.Sentence :=
  fo% ∀ m, ∀ w, qtB⟨m, w⟩ → varQB⟨w, w, w⟩

noncomputable def σCount : KL.Sentence :=
  fo% (∀ a, kC1(a) → ¬ kM(a) → ∃ b, kI1(a, b)) ∧ (∀ a, ∀ b, kI1(a, b) → kBnd(b) ∧ ¬ kNew(b)) ∧
    (∀ a, ∀ a', ∀ b, kI1(a, b) → kI1(a', b) → a ≐ a')

noncomputable def σPos : KL.Sentence :=
  fo% ∀ e, kEx(e) ∧ ¬ kQuery(e) ∧ kPos(e) → (homEB kP)⟨e⟩

noncomputable def σNeg : KL.Sentence :=
  fo% ∀ e, kEx(e) ∧ ¬ kQuery(e) ∧ ¬ kPos(e) → ¬ (homEB kG)⟨e⟩

noncomputable def σC1Core : KL.Sentence :=
  fo% ((∀ w, ∀ w1, ∀ w2, kK(w, w1) → kK(w, w2) → w1 ≐ w2) ∧
    (∀ w, ((∃ a, ∃ m, kC1(a) ∧ kArg(a, m, w)) ∨ ∃ m, qtB⟨m, w⟩) → ∃ w', kK(w, w')) ∧
    (∀ a, kC1(a) → ∃ a', kC1(a') ∧ sameSymB⟨a, a'⟩ ∧
      ∀ m, ∀ w, ∀ w', kArg(a, m, w) → kK(w, w') → kArg(a', m, w')) ∧
    (∀ m, ∀ w, qtB⟨m, w⟩ → kK(w, w))) →
  ∀ w, (∃ a, ∃ m, kC1(a) ∧ kArg(a, m, w)) → ∃ u, (∃ a, ∃ m, kC1(a) ∧ kArg(a, m, u)) ∧ kK(u, w)

noncomputable def σQCore : KL.Sentence :=
  fo% ((∀ t1, ∀ t2, ∀ t3, ∀ u1, ∀ u2, ∀ u3, ∀ v1, ∀ v2, ∀ v3, kKQ(t1, t2, t3, u1, u2, u3) →
      kKQ(t1, t2, t3, v1, v2, v3) → u1 ≐ v1 ∧ u2 ≐ v2 ∧ u3 ≐ v3) ∧
    (∀ t1, ∀ t2, ∀ t3, varQB⟨t1, t2, t3⟩ → ∃ u1, ∃ u2, ∃ u3, kKQ(t1, t2, t3, u1, u2, u3)) ∧
    (∀ a, kM(a) →
      (∃ a', kM(a') ∧ sameSymB⟨a, a'⟩ ∧ ∀ m, ∀ w, ∀ u1, ∀ u2, ∀ u3, kArg(a, m, w) →
        kKQ(w, w, w, u1, u2, u3) → ∃ w', kArg(a', m, w') ∧ u1 ≐ w' ∧ u2 ≐ w' ∧ u3 ≐ w') ∨
      (∃ b', kNew(b') ∧ (∃ s, kSym(a, s) ∧ kNSym(b', s)) ∧ ∀ m, ∀ w, ∀ u1, ∀ u2, ∀ u3,
        kArg(a, m, w) → kKQ(w, w, w, u1, u2, u3) → kNAr(b', m, u1, u2, u3))) ∧
    (∀ b, kNew(b) →
      (∃ a', kM(a') ∧ (∃ s, kNSym(b, s) ∧ kSym(a', s)) ∧ ∀ m, ∀ t1, ∀ t2, ∀ t3, ∀ u1, ∀ u2,
        ∀ u3, kNAr(b, m, t1, t2, t3) → kKQ(t1, t2, t3, u1, u2, u3) →
        ∃ w', kArg(a', m, w') ∧ u1 ≐ w' ∧ u2 ≐ w' ∧ u3 ≐ w') ∨
      (∃ b', kNew(b') ∧ (∃ s, kNSym(b, s) ∧ kNSym(b', s)) ∧ ∀ m, ∀ t1, ∀ t2, ∀ t3, ∀ u1, ∀ u2,
        ∀ u3, kNAr(b, m, t1, t2, t3) → kKQ(t1, t2, t3, u1, u2, u3) → kNAr(b', m, u1, u2, u3))) ∧
    (∀ m, ∀ w, qtB⟨m, w⟩ → kKQ(w, w, w, w, w, w))) →
  ∀ t1, ∀ t2, ∀ t3, varQB⟨t1, t2, t3⟩ → ∃ u1, ∃ u2, ∃ u3, varQB⟨u1, u2, u3⟩ ∧
    kKQ(u1, u2, u3, t1, t2, t3)

variable {A : Type} [L.Structure A]

/-- The structure of the kernel under two assignments. -/
abbrev kstr (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A) : KL.Structure A :=
  @sumStructure (L.sum B1.lang) B2.lang A (@sumStructure L B1.lang A _ (B1.structure ρ1))
    (B2.structure ρ2)

section RM
variable (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A)

theorem rm_base {n} (R : L.Relations n) (x : Fin n → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) n (Sum.inl (Sum.inl R)) x ↔ Structure.RelMap R x :=
  Iff.rfl

theorem rm_c1 (x : Fin 1 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 1 kC1 x ↔ ρ1 .c1 x := Iff.rfl
theorem rm_h (x : Fin 2 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 2 kH x ↔ ρ1 .h x := Iff.rfl
theorem rm_m (x : Fin 1 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 1 kM x ↔ ρ1 .m x := Iff.rfl
theorem rm_new (x : Fin 1 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 1 kNew x ↔ ρ1 .new x := Iff.rfl
theorem rm_nsym (x : Fin 2 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 2 kNSym x ↔ ρ1 .nsym x := Iff.rfl
theorem rm_nar (x : Fin 5 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 5 kNAr x ↔ ρ1 .nar x := Iff.rfl
theorem rm_i1 (x : Fin 2 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 2 kI1 x ↔ ρ1 .i1 x := Iff.rfl
theorem rm_p (x : Fin 5 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 5 kP x ↔ ρ1 .p x := Iff.rfl
theorem rm_g (x : Fin 5 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 5 kG x ↔ ρ2 .g x := Iff.rfl
theorem rm_k (x : Fin 2 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 2 kK x ↔ ρ2 .k x := Iff.rfl
theorem rm_kq (x : Fin 6 → A) :
    @Structure.RelMap KL A (kstr ρ1 ρ2) 6 kKQ x ↔ ρ2 .kq x := Iff.rfl

theorem realize_rel₅ {L : Language} {α M : Type} [L.Structure M] {R : L.Relations 5}
    {t₁ t₂ t₃ t₄ t₅ : L.Term α} {v : α → M} :
    (R.formula ![t₁, t₂, t₃, t₄, t₅]).Realize v ↔
      Structure.RelMap R ![t₁.realize v, t₂.realize v, t₃.realize v, t₄.realize v, t₅.realize v] := by
  rw [Formula.realize_rel, iff_eq_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem realize_rel₆ {L : Language} {α M : Type} [L.Structure M] {R : L.Relations 6}
    {t₁ t₂ t₃ t₄ t₅ t₆ : L.Term α} {v : α → M} :
    (R.formula ![t₁, t₂, t₃, t₄, t₅, t₆]).Realize v ↔
      Structure.RelMap R ![t₁.realize v, t₂.realize v, t₃.realize v, t₄.realize v,
        t₅.realize v, t₆.realize v] := by
  rw [Formula.realize_rel, iff_eq_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

end RM

theorem realize_σStruct (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A) :
    @Sentence.Realize KL A (kstr ρ1 ρ2) σStruct ↔ (Dof ρ1).Struct (C1of ρ1) := by
  letI := kstr ρ1 ρ2
  simp only [σStruct, qfB, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, Formula.realize_equal,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, realize_rel₅,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_c1, rm_m,
    rm_new, rm_nsym, rm_nar]
  simp only [QData.Struct, Dof, C1of, QF, Prod.exists, Prod.forall, Prod.mk.injEq]
  rfl

section Realize
variable (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A)

theorem realize_σHOK :
    @Sentence.Realize KL A (kstr ρ1 ρ2) σHOK ↔ HOK (C1of ρ1) (Hof ρ1) := by
  letI := kstr ρ1 ρ2
  simp only [σHOK, qfB, qtB, qvB, sameSymB, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, realize_rel₅, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_c1, rm_h]
  simp only [HOK, C1of, Hof, QF, QT, QV, SameSym, Prod.exists, Prod.forall, Prod.mk.injEq]
  rfl

theorem realize_σSafe : @Sentence.Realize KL A (kstr ρ1 ρ2) σSafe ↔ (Dof ρ1).SafeOK := by
  letI := kstr ρ1 ρ2
  simp only [σSafe, qtB, varQB, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, realize_rel₅, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_m, rm_new, rm_nar]
  simp only [QData.SafeOK, QData.VarQ, Dof, QT, diag, Prod.exists, Prod.forall, Prod.mk.injEq]
  rfl

theorem realize_σCount :
    @Sentence.Realize KL A (kstr ρ1 ρ2) σCount ↔ (Dof ρ1).CountOK (C1of ρ1) (I1of ρ1) := by
  letI := kstr ρ1 ρ2
  simp only [σCount, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_c1, rm_m, rm_new, rm_i1]
  simp only [QData.CountOK, Dof, C1of, I1of]
  rfl

theorem realize_homEB_P (e : A) {α : Type} (v : α → A) (x : α) (hx : v x = e) :
    @Formula.Realize KL A (kstr ρ1 ρ2) α (homEB kP x) v ↔ (Dof ρ1).HomE (Pof ρ1 e) e := by
  letI := kstr ρ1 ρ2
  subst hx
  simp only [homEB, qtB, varQB, sameSymB, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, realize_rel₅, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_m, rm_new, rm_nar, rm_nsym, rm_p]
  simp only [QData.HomE, QData.VarQ, Dof, Pof, QT, SameSym, diag, Prod.exists, Prod.forall,
    Prod.mk.injEq]
  rfl

theorem realize_homEB_G (e : A) {α : Type} (v : α → A) (x : α) (hx : v x = e) :
    @Formula.Realize KL A (kstr ρ1 ρ2) α (homEB kG x) v ↔ (Dof ρ1).HomE (Gof ρ2 e) e := by
  letI := kstr ρ1 ρ2
  subst hx
  simp only [homEB, qtB, varQB, sameSymB, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, realize_rel₅, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_m, rm_new, rm_nar, rm_nsym, rm_g]
  simp only [QData.HomE, QData.VarQ, Dof, Gof, QT, SameSym, diag, Prod.exists, Prod.forall,
    Prod.mk.injEq]
  rfl

theorem realize_σPos : @Sentence.Realize KL A (kstr ρ1 ρ2) σPos ↔ (Dof ρ1).PosOK (Pof ρ1) := by
  letI := kstr ρ1 ρ2
  simp only [σPos, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
    rm_base]
  simp only [QData.PosOK, IsPosB]
  refine forall_congr' fun e => imp_congr Iff.rfl ?_
  exact realize_homEB_P ρ1 ρ2 e _ _ (by simp)

theorem realize_σNeg : @Sentence.Realize KL A (kstr ρ1 ρ2) σNeg ↔ (Dof ρ1).NegOK (Gof ρ2) := by
  letI := kstr ρ1 ρ2
  simp only [σNeg, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
    rm_base]
  simp only [QData.NegOK, IsNegB]
  refine forall_congr' fun e => imp_congr Iff.rfl (not_congr ?_)
  exact realize_homEB_G ρ1 ρ2 e _ _ (by simp)

theorem realize_σC1Core :
    @Sentence.Realize KL A (kstr ρ1 ρ2) σC1Core ↔ C1CoreOK (C1of ρ1) (Kof ρ2) := by
  letI := kstr ρ1 ρ2
  simp only [σC1Core, qtB, sameSymB, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, realize_rel₅, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_c1, rm_k]
  simp only [C1CoreOK, C1of, Kof, QT, SameSym]
  rfl

theorem realize_σQCore :
    @Sentence.Realize KL A (kstr ρ1 ρ2) σQCore ↔ (Dof ρ1).QCoreOK (KQof ρ2) := by
  letI := kstr ρ1 ρ2
  simp only [σQCore, qtB, varQB, sameSymB, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, realize_rel₅, realize_rel₆, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, rm_base, rm_m, rm_new, rm_nar, rm_nsym, rm_kq]
  simp only [QData.QCoreOK, QData.VarQ, Dof, KQof, QT, SameSym, diag, Prod.exists, Prod.forall,
    Prod.mk.injEq]
  rfl

end Realize

/-- **The kernel** of the `Σ₂` sentence. -/
noncomputable def kernel : KL.Sentence :=
  σStruct ⊓ (σHOK ⊓ (σSafe ⊓ (σCount ⊓ (σPos ⊓ (σNeg ⊓ (σC1Core ⊓ σQCore))))))

theorem realize_kernel (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A) :
    @Sentence.Realize KL A (kstr ρ1 ρ2) kernel ↔
      ((Dof ρ1).Struct (C1of ρ1) ∧ HOK (C1of ρ1) (Hof ρ1) ∧ (Dof ρ1).SafeOK ∧
        (Dof ρ1).CountOK (C1of ρ1) (I1of ρ1) ∧ (Dof ρ1).PosOK (Pof ρ1)) ∧
      ((Dof ρ1).NegOK (Gof ρ2) ∧ C1CoreOK (C1of ρ1) (Kof ρ2) ∧ (Dof ρ1).QCoreOK (KQof ρ2)) := by
  letI := kstr ρ1 ρ2
  simp only [kernel, Sentence.Realize, Formula.realize_inf]
  rw [← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize,
    ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize,
    realize_σStruct, realize_σHOK, realize_σSafe, realize_σCount, realize_σPos, realize_σNeg,
    realize_σC1Core, realize_σQCore]
  tauto

end EDF.Mem
