import Proof.MemEdit

/-!
# The `Σ₂` kernel

Two second-order blocks: the existential one guesses the certificate (`S1`, `S2`, `R`, `G1`,
`G2`, `W1`, `W2`), the universal one the candidate endomorphisms of the cores (`H1`, `H2`).
The first-order kernel states well-formedness and the conditions of `StructYes`.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace EDMem

/-- The relation variables of the existential block. -/
inductive Ix1 | s1 | s2 | r | g1 | g2 | w1 | w2
  deriving DecidableEq

instance : Fintype Ix1 :=
  ⟨{.s1, .s2, .r, .g1, .g2, .w1, .w2}, fun x => by cases x <;> simp⟩

/-- The relation variables of the universal block. -/
inductive Ix2 | h1 | h2
  deriving DecidableEq

instance : Fintype Ix2 := ⟨{.h1, .h2}, fun x => by cases x <;> simp⟩

/-- Arities of the existential block. -/
def ar1 : Ix1 → ℕ
  | .s1 => 1
  | .s2 => 1
  | _ => 2

/-- The existential block. -/
def B1 : SOBlock where
  ι := Ix1
  arity := ar1

/-- The universal block. -/
def B2 : SOBlock where
  ι := Ix2
  arity _ := 2

/-- The vocabulary of the kernel. -/
abbrev KL : Language := (Language.editDist.sum B1.lang).sum B2.lang

abbrev kPos : KL.Relations 1 := Sum.inl (Sum.inl edPos)
abbrev kAns1 : KL.Relations 2 := Sum.inl (Sum.inl edAns1)
abbrev kAns2 : KL.Relations 2 := Sum.inl (Sum.inl edAns2)
abbrev kAtom1 : KL.Relations 1 := Sum.inl (Sum.inl edAtom1)
abbrev kAtom2 : KL.Relations 1 := Sum.inl (Sum.inl edAtom2)
abbrev kSym : KL.Relations 2 := Sum.inl (Sum.inl edSym)
abbrev kArg : KL.Relations 3 := Sum.inl (Sum.inl edArg)
abbrev kBnd : KL.Relations 1 := Sum.inl (Sum.inl edBnd)
abbrev kS1 : KL.Relations 1 := Sum.inl (Sum.inr ⟨Ix1.s1, rfl⟩)
abbrev kS2 : KL.Relations 1 := Sum.inl (Sum.inr ⟨Ix1.s2, rfl⟩)
abbrev kR : KL.Relations 2 := Sum.inl (Sum.inr ⟨Ix1.r, rfl⟩)
abbrev kG1 : KL.Relations 2 := Sum.inl (Sum.inr ⟨Ix1.g1, rfl⟩)
abbrev kG2 : KL.Relations 2 := Sum.inl (Sum.inr ⟨Ix1.g2, rfl⟩)
abbrev kW1 : KL.Relations 2 := Sum.inl (Sum.inr ⟨Ix1.w1, rfl⟩)
abbrev kW2 : KL.Relations 2 := Sum.inl (Sum.inr ⟨Ix1.w2, rfl⟩)
abbrev kH1 : KL.Relations 2 := Sum.inr ⟨Ix2.h1, rfl⟩
abbrev kH2 : KL.Relations 2 := Sum.inr ⟨Ix2.h2, rfl⟩

section Builders

variable {α : Type}

/-- `G(y, z)`, or `y = z` for `none`. -/
def relF (G : Option (KL.Relations 2)) (y z : α) : KL.Formula α :=
  match G with
  | some r => Relations.formula₂ r (Term.var y) (Term.var z)
  | none => Term.equal (Term.var y) (Term.var z)

/-- Same symbol. -/
def symEqF (a b : α) : KL.Formula α := fo%[a, b] ∀ s, (kSym(a, s) ↔ kSym(b, s))

/-- Same positions. -/
def posEqF (a b : α) : KL.Formula α :=
  fo%[a, b] ∀ p, kPos(p) → ((∃ y, kArg(a, p, y)) ↔ (∃ z, kArg(b, p, z)))

/-- Related arguments. -/
def argRelF (G : Option (KL.Relations 2)) (a b : α) : KL.Formula α :=
  fo%[a, b] ∀ p y z, kPos(p) → kArg(a, p, y) → kArg(b, p, z) → (relF G)⟨y, z⟩

/-- `Match`. -/
def matchF (G : Option (KL.Relations 2)) (a b : α) : KL.Formula α :=
  fo%[a, b] symEqF⟨a, b⟩ ∧ posEqF⟨a, b⟩ ∧ (argRelF G)⟨a, b⟩

/-- `Adom`. -/
def adomF (S : KL.Relations 1) (w : α) : KL.Formula α :=
  fo%[w] ∃ a p, (S)(a) ∧ kPos(p) ∧ kArg(a, p, w)

/-- `Unm1`. -/
def unm1F (a : α) : KL.Formula α :=
  fo%[a] kS1(a) ∧ ¬ (∃ b, kS2(b) ∧ (matchF (some kR))⟨b, a⟩)

/-- `Unm2`. -/
def unm2F (b : α) : KL.Formula α :=
  fo%[b] kS2(b) ∧ ¬ (∃ a, kS1(a) ∧ (matchF (some kR))⟨b, a⟩)

end Builders

/-- `HomC`. -/
def homS (Atom : KL.Relations 1) (Ans : KL.Relations 2) (S : KL.Relations 1)
    (G : KL.Relations 2) : KL.Sentence :=
  fo% (∀ v w w', (G)(v, w) → (G)(v, w') → w ≐ w') ∧
    (∀ a, (Atom)(a) → ∃ b, (S)(b) ∧ (matchF (some G))⟨a, b⟩) ∧
    (∀ p v, kPos(p) → (Ans)(p, v) → (G)(v, v))

/-- `CoreC`. -/
def coreS (Ans : KL.Relations 2) (S : KL.Relations 1) (H : KL.Relations 2) : KL.Sentence :=
  (homS S Ans S H).imp (fo% ∀ w, (adomF S)⟨w⟩ → ∃ u, (adomF S)⟨u⟩ ∧ (H)(u, w))

/-- `CountC`. -/
def countS : KL.Sentence :=
  fo% (∀ a, unm1F⟨a⟩ → ∃ e, kBnd(e) ∧ kW1(a, e)) ∧
    (∀ b, unm2F⟨b⟩ → ∃ e, kBnd(e) ∧ kW2(b, e)) ∧
    (∀ a a' e, unm1F⟨a⟩ → unm1F⟨a'⟩ → kW1(a, e) → kW1(a', e) → (matchF none)⟨a, a'⟩) ∧
    (∀ b b' e, unm2F⟨b⟩ → unm2F⟨b'⟩ → kW2(b, e) → kW2(b', e) → (matchF none)⟨b, b'⟩) ∧
    (∀ a b e, unm1F⟨a⟩ → unm2F⟨b⟩ → kW1(a, e) → kW2(b, e) → ⊥ᶠ)

/-- `WFc`. -/
def wfcS : KL.Sentence :=
  fo% (∀ p v, kPos(p) → kAns1(p, v) → ∃ a q, kAtom1(a) ∧ kPos(q) ∧ kArg(a, q, v)) ∧
    (∀ p q v, kPos(p) → kPos(q) → kAns1(p, v) → kAns1(q, v) → p ≐ q) ∧
    (∀ p v, kPos(p) → kAns2(p, v) → ∃ a q, kAtom2(a) ∧ kPos(q) ∧ kArg(a, q, v)) ∧
    (∀ p q v, kPos(p) → kPos(q) → kAns2(p, v) → kAns2(q, v) → p ≐ q) ∧
    (∀ a b s, (kAtom1(a) ∨ kAtom2(a)) → (kAtom1(b) ∨ kAtom2(b)) → kSym(a, s) → kSym(b, s) →
      posEqF⟨a, b⟩) ∧
    (∀ p, kPos(p) → ((∃ v, kAns1(p, v)) ↔ (∃ v, kAns2(p, v))))

/-- `Cert`. -/
def certS : KL.Sentence :=
  fo% (∀ a, kS1(a) → kAtom1(a)) ∧ (∀ b, kS2(b) → kAtom2(b)) ∧
    !(homS kAtom1 kAns1 kS1 kG1) ∧ !(homS kAtom2 kAns2 kS2 kG2) ∧
    (∀ v w w', kR(v, w) → kR(v, w') → w ≐ w') ∧
    (∀ v v' w, kR(v, w) → kR(v', w) → v ≐ v') ∧
    (∀ p v w, kPos(p) → kAns2(p, v) → kAns1(p, w) → kR(v, w)) ∧
    !countS

/-- Well-formedness, lifted to the kernel vocabulary. -/
noncomputable def wfK : KL.Sentence :=
  (LHom.sumInl : Language.editDist.sum B1.lang →ᴸ KL).onSentence
    ((LHom.sumInl : Language.editDist →ᴸ Language.editDist.sum B1.lang).onSentence wfSentence)

/-- The kernel. -/
noncomputable def kernel : KL.Sentence :=
  wfK ⊓ (wfcS ⊓ (certS ⊓ (coreS kAns1 kS1 kH1 ⊓ coreS kAns2 kS2 kH2)))

/-! ### Realization -/

section Realize

variable {A : Type} [Language.editDist.Structure A]

/-- The kernel structure under assignments of both blocks. -/
@[reducible] def kStr (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A) : KL.Structure A :=
  @sumStructure (Language.editDist.sum B1.lang) B2.lang A
    (@sumStructure _ _ A _ (B1.structure ρ1)) (B2.structure ρ2)

variable (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A)

/-- The relation of `G`, or equality. -/
def relOf (G : Option (KL.Relations 2)) (y z : A) : Prop :=
  match G with
  | some r => @RelMap KL A (kStr ρ1 ρ2) 2 r ![y, z]
  | none => y = z

theorem realize_relF {β : Type} (G : Option (KL.Relations 2)) (y z : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (relF G y z) v ↔ relOf ρ1 ρ2 G (v y) (v z) := by
  let := kStr ρ1 ρ2
  cases G <;> simp [relF, relOf]

@[simp] theorem rm_base {n : ℕ} (r : Language.editDist.Relations n) (x : Fin n → A) :
    @RelMap KL A (kStr ρ1 ρ2) n (Sum.inl (Sum.inl r)) x ↔ RelMap r x := Iff.rfl

@[simp] theorem rm_b1 (i : Ix1) {n : ℕ} (h : ar1 i = n) (x : Fin n → A) :
    @RelMap KL A (kStr ρ1 ρ2) n (Sum.inl (Sum.inr ⟨i, h⟩)) x ↔ ρ1 i (fun j => x (Fin.cast h j)) :=
  Iff.rfl

@[simp] theorem rm_b2 (i : Ix2) {n : ℕ} (h : 2 = n) (x : Fin n → A) :
    @RelMap KL A (kStr ρ1 ρ2) n (Sum.inr ⟨i, h⟩) x ↔ ρ2 i (fun j => x (Fin.cast h j)) :=
  Iff.rfl

theorem realize_symEqF {β : Type} (a b : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (symEqF a b) v ↔ SymEq (v a) (v b) := by
  simp only [symEqF, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp [SymEq, EDSym, Fin.forall_fin_succ_pi]

/-- A unary kernel relation. -/
def kr1 (r : KL.Relations 1) (a : A) : Prop := @RelMap KL A (kStr ρ1 ρ2) 1 r ![a]

/-- A binary kernel relation. -/
def kr2 (r : KL.Relations 2) (a b : A) : Prop := @RelMap KL A (kStr ρ1 ρ2) 2 r ![a, b]

@[simp] theorem relOf_some (G : KL.Relations 2) : relOf ρ1 ρ2 (some G) = kr2 ρ1 ρ2 G := rfl
@[simp] theorem relOf_none : relOf ρ1 ρ2 none = (Eq : A → A → Prop) := rfl

@[simp] theorem fin_cons_two {γ : Type} (a b c : γ) (f : Fin 0 → γ) :
    (Fin.cons a (Fin.cons b (Fin.cons c f : Fin 1 → γ) : Fin 2 → γ) : Fin 3 → γ) 2 = c := rfl

theorem realize_posEqF {β : Type} (a b : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (posEqF a b) v ↔ PosEq (v a) (v b) := by
  simp only [posEqF, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, DescriptiveComplexity.realize_rel₃, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]
  simp [PosEq, EDPos, EDArg, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

theorem realize_argRelF {β : Type} (G : Option (KL.Relations 2)) (a b : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (argRelF G a b) v ↔
      ArgRel (relOf ρ1 ρ2 G) (v a) (v b) := by
  simp only [argRelF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁,
    DescriptiveComplexity.realize_rel₃, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_relF]
  simp [ArgRel, EDPos, EDArg, Fin.forall_fin_succ_pi]

theorem realize_matchF {β : Type} (G : Option (KL.Relations 2)) (a b : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (matchF G a b) v ↔
      Match (relOf ρ1 ρ2 G) (v a) (v b) := by
  simp only [matchF, Formula.realize_inf, realize_symEqF, realize_posEqF, realize_argRelF,
    Match]

theorem realize_adomF {β : Type} (S : KL.Relations 1) (w : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (adomF S w) v ↔ Adom (kr1 ρ1 ρ2 S) (v w) := by
  simp only [adomF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₁,
    DescriptiveComplexity.realize_rel₃, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp [Adom, kr1, EDPos, EDArg, Fin.exists_fin_succ_pi]

theorem realize_homS (Atom : KL.Relations 1) (Ans : KL.Relations 2) (S : KL.Relations 1)
    (G : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (homS Atom Ans S G) ↔
      HomC (kr1 ρ1 ρ2 Atom) (kr2 ρ1 ρ2 Ans) (kr1 ρ1 ρ2 S) (kr2 ρ1 ρ2 G) := by
  simp only [homS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_matchF]
  simp [HomC, Func, kr1, kr2, relOf, EDPos, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

@[simp] theorem kr1_base (r : Language.editDist.Relations 1) :
    kr1 ρ1 ρ2 (Sum.inl (Sum.inl r)) = fun a => RelMap r ![a] := rfl
@[simp] theorem kr2_base (r : Language.editDist.Relations 2) :
    kr2 ρ1 ρ2 (Sum.inl (Sum.inl r)) = fun a b => RelMap r ![a, b] := rfl

theorem realize_unm1F {β : Type} (a : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (unm1F a) v ↔
      Unm1 (kr1 ρ1 ρ2 kS1) (kr1 ρ1 ρ2 kS2) (kr2 ρ1 ρ2 kR) (v a) := by
  simp only [unm1F, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_matchF]
  simp [Unm1, kr1, Fin.exists_fin_succ_pi]

theorem realize_unm2F {β : Type} (a : β) (v : β → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) β (unm2F a) v ↔
      Unm2 (kr1 ρ1 ρ2 kS1) (kr1 ρ1 ρ2 kS2) (kr2 ρ1 ρ2 kR) (v a) := by
  simp only [unm2F, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_matchF]
  simp [Unm2, kr1, Fin.exists_fin_succ_pi]

theorem realize_countS :
    @Sentence.Realize KL A (kStr ρ1 ρ2) countS ↔
      CountC (kr1 ρ1 ρ2 kS1) (kr1 ρ1 ρ2 kS2) (kr2 ρ1 ρ2 kR) (kr2 ρ1 ρ2 kW1) (kr2 ρ1 ρ2 kW2) := by
  simp only [countS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_bot, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_matchF,
    realize_unm1F, realize_unm2F]
  simp [CountC, kr2, EDBnd, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

theorem realize_coreS (Ans : KL.Relations 2) (S : KL.Relations 1) (H : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (coreS Ans S H) ↔
      CoreC (kr2 ρ1 ρ2 Ans) (kr1 ρ1 ρ2 S) (kr2 ρ1 ρ2 H) := by
  have h : @Formula.Realize KL A (kStr ρ1 ρ2) Empty (homS S Ans S H) default ↔ _ :=
    realize_homS ρ1 ρ2 S Ans S H
  simp only [coreS, Sentence.Realize, Formula.realize_imp, h, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    realize_adomF]
  simp [CoreC, kr2, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

theorem realize_wfcS : @Sentence.Realize KL A (kStr ρ1 ρ2) wfcS ↔ WFc A := by
  simp only [wfcS, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_rel₁, Formula.realize_rel₂, DescriptiveComplexity.realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_posEqF]
  simp [WFc, EDPos, EDAns1, EDAns2, EDAtom1, EDAtom2, EDSym, EDArg, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi]

theorem realize_certS :
    @Sentence.Realize KL A (kStr ρ1 ρ2) certS ↔
      Cert (kr1 ρ1 ρ2 kS1) (kr1 ρ1 ρ2 kS2) (kr2 ρ1 ρ2 kR) (kr2 ρ1 ρ2 kG1) (kr2 ρ1 ρ2 kG2)
        (kr2 ρ1 ρ2 kW1) (kr2 ρ1 ρ2 kW2) := by
  simp only [certS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rw [← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, realize_homS, realize_homS,
    realize_countS]
  simp only [Cert, kr1_base, kr2_base]
  simp [kr1, kr2, Func, InjR, EDAtom1, EDAtom2, EDPos, EDAns1, EDAns2, Fin.forall_fin_succ_pi]
  exact fun _ _ => Iff.rfl

theorem realize_wfK : @Sentence.Realize KL A (kStr ρ1 ρ2) wfK ↔ WFProp A := by
  letI : (Language.editDist.sum B1.lang).Structure A := @sumStructure _ _ A _ (B1.structure ρ1)
  letI : B2.lang.Structure A := B2.structure ρ2
  rw [wfK, LHom.realize_onSentence, LHom.realize_onSentence]
  exact realize_wfSentence A

theorem sreal_inf (φ ψ : KL.Sentence) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (φ ⊓ ψ) ↔
      @Sentence.Realize KL A (kStr ρ1 ρ2) φ ∧ @Sentence.Realize KL A (kStr ρ1 ρ2) ψ := by
  letI := kStr ρ1 ρ2
  exact Formula.realize_inf

theorem realize_kernel :
    @Sentence.Realize KL A (kStr ρ1 ρ2) kernel ↔
      WFProp A ∧ WFc A ∧
      Cert (kr1 ρ1 ρ2 kS1) (kr1 ρ1 ρ2 kS2) (kr2 ρ1 ρ2 kR) (kr2 ρ1 ρ2 kG1) (kr2 ρ1 ρ2 kG2)
        (kr2 ρ1 ρ2 kW1) (kr2 ρ1 ρ2 kW2) ∧
      CoreC EDAns1 (kr1 ρ1 ρ2 kS1) (kr2 ρ1 ρ2 kH1) ∧ CoreC EDAns2 (kr1 ρ1 ρ2 kS2) (kr2 ρ1 ρ2 kH2) := by
  rw [kernel, sreal_inf, sreal_inf, sreal_inf, sreal_inf, realize_wfK, realize_wfcS,
    realize_certS, realize_coreS, realize_coreS]
  rfl

end Realize

end EDMem

end
