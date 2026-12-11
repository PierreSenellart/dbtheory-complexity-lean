import Proof.Common
import DescriptiveComplexity.Block

/-!
# Membership in NP: the existential second-order sentence

The block guesses

* `f` (binary): a partial injection on variables, standing for the renaming `ρ`
  (variables outside its domain are sent to fresh names);
* `r1`, `r2` (unary): one representative per atom of `I_{q₁} \ ρ(I_{q₂})`, resp. per
  atom of `I_{q₂}` whose image is not in `I_{q₁}`;
* `g1`, `g2` (binary): injections of the representatives into the `bound` set, with
  disjoint images.

The first-order kernel also checks the well-formedness conditions of
`Problem.WellFormed`. This file defines the sentences and proves that they realize the
semantic conditions `Proof.Mem.WFS` and `Proof.Mem.KSem`.
-/

namespace Proof.Mem

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The existential block. -/
fo_block memBlock over Language.cqPair cqp into memLang with k where
  /-- The renaming, as a partial injection on variables. -/
  f : 2
  /-- Representatives of `I_{q₁} \ ρ(I_{q₂})`. -/
  r1 : 1
  /-- Representatives of the atoms of `I_{q₂}` whose image is not in `I_{q₁}`. -/
  r2 : 1
  /-- Injection of the first representatives into `bound`. -/
  g1 : 2
  /-- Injection of the second representatives into `bound`. -/
  g2 : 2

@[simp] theorem cons_two {α : Type} {n : ℕ} (a b c : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f : Fin (n + 1) → α) : Fin (n + 2) → α) :
      Fin (n + 3) → α) 2 = c := rfl

@[simp] theorem cons_three {α : Type} {n : ℕ} (a b c d : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f : Fin (n + 1) → α) :
      Fin (n + 2) → α) : Fin (n + 3) → α) : Fin (n + 4) → α) 3 = d := rfl

section Semantics

variable {A : Type} [L.Structure A]

/-- `b` (an atom of `q₂`) is mapped by the renaming `F` onto `a`. -/
def MatchS (F : A → A → Prop) (b a : A) : Prop :=
  (∃ r, RelOf b r ∧ RelOf a r) ∧ (∀ p y, Arg b p y → ∃ x, Arg a p x ∧ F y x) ∧
    ∀ p x, Arg a p x → ∃ y, Arg b p y

/-- `a` and `a'` are the same atom. -/
def SameS (a a' : A) : Prop :=
  (∃ r, RelOf a r ∧ RelOf a' r) ∧ ∀ p x, Arg a p x ↔ Arg a' p x

/-- `a` is an atom of `q₁` not in the image of `q₂`. -/
def D1 (F : A → A → Prop) (a : A) : Prop := InQ1 a ∧ ¬∃ b, InQ2 b ∧ MatchS F b a

/-- `b` is an atom of `q₂` whose image is not in `q₁`. -/
def D2 (F : A → A → Prop) (b : A) : Prop := InQ2 b ∧ ¬∃ a, InQ1 a ∧ MatchS F b a

variable (A) in
/-- The well-formedness conditions, on the structure. -/
structure WFS : Prop where
  w1 : ∀ p : A, (∃ x, Head1 p x) ↔ (∃ y, Head2 p y)
  w2 : ∀ p p' x : A, Head1 p x → Head1 p' x → p = p'
  w3 : ∀ p p' x : A, Head2 p x → Head2 p' x → p = p'
  w4 : ∀ p x : A, Head1 p x → ∃ a q, InQ1 a ∧ Arg a q x
  w5 : ∀ p x : A, Head2 p x → ∃ a q, InQ2 a ∧ Arg a q x
  w6 : ∀ a b r : A, (InQ1 a ∨ InQ2 a) → (InQ1 b ∨ InQ2 b) → RelOf a r → RelOf b r →
    ∀ p, (∃ x, Arg a p x) ↔ (∃ y, Arg b p y)

/-- The conditions on the guessed relations. -/
structure KSem (F : A → A → Prop) (R1 R2 : A → Prop) (G1 G2 : A → A → Prop) : Prop where
  c1 : ∀ x y, F x y → IsVar x ∧ IsVar y
  c2 : ∀ x y y', F x y → F x y' → y = y'
  c3 : ∀ x x' y, F x y → F x' y → x = x'
  c4 : ∀ p x y, Head2 p y → Head1 p x → F y x
  e1 : ∀ a, R1 a → D1 F a
  e2 : ∀ a, D1 F a → ∃ a', R1 a' ∧ SameS a a'
  e3 : ∀ a a', R1 a → R1 a' → SameS a a' → a = a'
  f1 : ∀ b, R2 b → D2 F b
  f2 : ∀ b, D2 F b → ∃ b', R2 b' ∧ SameS b b'
  f3 : ∀ b b', R2 b → R2 b' → SameS b b' → b = b'
  g1 : ∀ a, R1 a → ∃ c, G1 a c ∧ Bound c
  g2 : ∀ a a' c, G1 a c → G1 a' c → a = a'
  g3 : ∀ b, R2 b → ∃ c, G2 b c ∧ Bound c
  g4 : ∀ b b' c, G2 b c → G2 b' c → b = b'
  g5 : ∀ a b c, G1 a c → G2 b c → False

end Semantics

/-! ### Formulas -/

section Formulas

variable {α : Type}

/-- `MatchS`, as a formula. -/
noncomputable def matchF (b a : α) : memLang.Formula α :=
  fo%[b, a] (∃ r, kRelOfSym(b, r) ∧ kRelOfSym(a, r)) ∧
    (∀ p y, kArgSym(b, p, y) → ∃ x, kArgSym(a, p, x) ∧ kFSym(y, x)) ∧
    ∀ p x, kArgSym(a, p, x) → ∃ y, kArgSym(b, p, y)

/-- `SameS`, as a formula. -/
noncomputable def sameF (a a' : α) : memLang.Formula α :=
  fo%[a, a'] (∃ r, kRelOfSym(a, r) ∧ kRelOfSym(a', r)) ∧
    ∀ p x, kArgSym(a, p, x) ↔ kArgSym(a', p, x)

/-- `D1`, as a formula. -/
noncomputable def d1F (a : α) : memLang.Formula α :=
  fo%[a] kInQ1Sym(a) ∧ ¬ ∃ b, kInQ2Sym(b) ∧ matchF⟨b, a⟩

/-- `D2`, as a formula. -/
noncomputable def d2F (b : α) : memLang.Formula α :=
  fo%[b] kInQ2Sym(b) ∧ ¬ ∃ a, kInQ1Sym(a) ∧ matchF⟨b, a⟩

end Formulas

/-- The well-formedness part of the kernel. -/
noncomputable def wfK : memLang.Sentence :=
  (fo% ∀ p, (∃ x, kHead1Sym(p, x)) ↔ (∃ y, kHead2Sym(p, y))) ⊓
  (fo% ∀ p p' x, kHead1Sym(p, x) ∧ kHead1Sym(p', x) → p ≐ p') ⊓
  (fo% ∀ p p' x, kHead2Sym(p, x) ∧ kHead2Sym(p', x) → p ≐ p') ⊓
  (fo% ∀ p x, kHead1Sym(p, x) → ∃ a q, kInQ1Sym(a) ∧ kArgSym(a, q, x)) ⊓
  (fo% ∀ p x, kHead2Sym(p, x) → ∃ a q, kInQ2Sym(a) ∧ kArgSym(a, q, x)) ⊓
  (fo% ∀ a b r, ((kInQ1Sym(a) ∨ kInQ2Sym(a)) ∧ (kInQ1Sym(b) ∨ kInQ2Sym(b))) ∧
      (kRelOfSym(a, r) ∧ kRelOfSym(b, r)) →
    ∀ p, (∃ x, kArgSym(a, p, x)) ↔ (∃ y, kArgSym(b, p, y)))

/-- The part of the kernel on the guessed relations. -/
noncomputable def kK : memLang.Sentence :=
  (fo% ∀ x y, kFSym(x, y) → kIsVarSym(x) ∧ kIsVarSym(y)) ⊓
  (fo% ∀ x y y', kFSym(x, y) ∧ kFSym(x, y') → y ≐ y') ⊓
  (fo% ∀ x x' y, kFSym(x, y) ∧ kFSym(x', y) → x ≐ x') ⊓
  (fo% ∀ p x y, kHead2Sym(p, y) ∧ kHead1Sym(p, x) → kFSym(y, x)) ⊓
  (fo% ∀ a, kR1Sym(a) → d1F⟨a⟩) ⊓
  (fo% ∀ a, d1F⟨a⟩ → ∃ a', kR1Sym(a') ∧ sameF⟨a, a'⟩) ⊓
  (fo% ∀ a a', (kR1Sym(a) ∧ kR1Sym(a')) ∧ sameF⟨a, a'⟩ → a ≐ a') ⊓
  (fo% ∀ a, kR2Sym(a) → d2F⟨a⟩) ⊓
  (fo% ∀ a, d2F⟨a⟩ → ∃ a', kR2Sym(a') ∧ sameF⟨a, a'⟩) ⊓
  (fo% ∀ a a', (kR2Sym(a) ∧ kR2Sym(a')) ∧ sameF⟨a, a'⟩ → a ≐ a') ⊓
  (fo% ∀ a, kR1Sym(a) → ∃ c, kG1Sym(a, c) ∧ kBoundSym(c)) ⊓
  (fo% ∀ a a' c, kG1Sym(a, c) ∧ kG1Sym(a', c) → a ≐ a') ⊓
  (fo% ∀ a, kR2Sym(a) → ∃ c, kG2Sym(a, c) ∧ kBoundSym(c)) ⊓
  (fo% ∀ a a' c, kG2Sym(a, c) ∧ kG2Sym(a', c) → a ≐ a') ⊓
  (fo% ∀ a b c, kG1Sym(a, c) ∧ kG2Sym(b, c) → ⊥ᶠ)

/-- The kernel. -/
noncomputable def kernel : memLang.Sentence := wfK ⊓ kK

/-! ### Realization -/

section Realize

variable {A : Type} [L.Structure A] [memBlock.lang.Structure A]

/-- The guessed relations, read off the block structure. -/
def Fr (x y : A) : Prop := RelMap kFRel ![x, y]
/-- First representatives. -/
def R1r (a : A) : Prop := RelMap kR1Rel ![a]
/-- Second representatives. -/
def R2r (a : A) : Prop := RelMap kR2Rel ![a]
/-- First injection. -/
def G1r (x y : A) : Prop := RelMap kG1Rel ![x, y]
/-- Second injection. -/
def G2r (x y : A) : Prop := RelMap kG2Rel ![x, y]

theorem realize_matchF {β : Type} (b a : β) (v : β → A) :
    (matchF b a).Realize v ↔ MatchS Fr (v b) (v a) := by
  simp only [matchF, MatchS, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, realize_rel₃, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi]
  simp [RelOf, Arg, Fr, kRelOfSym, kArgSym, kFSym]

theorem realize_sameF {β : Type} (a a' : β) (v : β → A) :
    (sameF a a').Realize v ↔ SameS (v a) (v a') := by
  simp only [sameF, SameS, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_rel₂, realize_rel₃, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi]
  simp [RelOf, Arg, kRelOfSym, kArgSym]

theorem realize_d1F {β : Type} (a : β) (v : β → A) :
    (d1F a).Realize v ↔ D1 Fr (v a) := by
  simp only [d1F, D1, Formula.realize_iExs, Formula.realize_not,
    Formula.realize_inf, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, realize_matchF]
  simp [InQ1, InQ2, kInQ1Sym, kInQ2Sym]

theorem realize_d2F {β : Type} (b : β) (v : β → A) :
    (d2F b).Realize v ↔ D2 Fr (v b) := by
  simp only [d2F, D2, Formula.realize_iExs, Formula.realize_not,
    Formula.realize_inf, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, realize_matchF]
  simp [InQ1, InQ2, kInQ1Sym, kInQ2Sym]

theorem realize_wfK : A ⊨ wfK ↔ WFS A := by
  simp only [wfK, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi]
  simp only [kHead1Sym, kHead2Sym, kInQ1Sym, kInQ2Sym, kArgSym, kRelOfSym, Fin.cons_zero, Fin.cons_one, cons_two]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, fun p p' x a b => h2 p p' x ⟨a, b⟩, fun p p' x a b => h3 p p' x ⟨a, b⟩, h4, h5,
      fun a b r ha hb hra hrb p => h6 a b r ⟨⟨ha, hb⟩, hra, hrb⟩ p⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, fun p p' x h => h2 p p' x h.1 h.2⟩, fun p p' x h => h3 p p' x h.1 h.2⟩, h4⟩,
      h5⟩, fun a b r h p => h6 a b r h.1.1 h.1.2 h.2.1 h.2.2 p⟩

theorem realize_kK : A ⊨ kK ↔ KSem (Fr (A := A)) R1r R2r G1r G2r := by
  simp only [kK, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_bot, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi, realize_d1F,
    realize_d2F, realize_sameF]
  simp only [kHead1Sym, kHead2Sym, kIsVarSym, kBoundSym, kFSym, kR1Sym, kR2Sym, kG1Sym,
    kG2Sym, Fin.cons_zero, Fin.cons_one, cons_two]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, e1⟩, e2⟩, e3⟩, f1⟩, f2⟩, f3⟩, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩
    exact ⟨c1, fun x y y' a b => c2 x y y' ⟨a, b⟩, fun x x' y a b => c3 x x' y ⟨a, b⟩,
      fun p x y a b => c4 p x y ⟨a, b⟩, e1, e2, fun a a' x y z => e3 a a' ⟨⟨x, y⟩, z⟩,
      f1, f2, fun a a' x y z => f3 a a' ⟨⟨x, y⟩, z⟩,
      g1, fun a a' c x y => g2 a a' c ⟨x, y⟩, g3, fun a a' c x y => g4 a a' c ⟨x, y⟩,
      fun a b c x y => g5 a b c ⟨x, y⟩⟩
  · rintro ⟨c1, c2, c3, c4, e1, e2, e3, f1, f2, f3, g1, g2, g3, g4, g5⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, fun x y y' h => c2 x y y' h.1 h.2⟩,
      fun x x' y h => c3 x x' y h.1 h.2⟩, fun p x y h => c4 p x y h.1 h.2⟩,
      e1⟩, e2⟩, fun a a' h => e3 a a' h.1.1 h.1.2 h.2⟩,
      f1⟩, f2⟩, fun a a' h => f3 a a' h.1.1 h.1.2 h.2⟩,
      g1⟩, fun a a' c h => g2 a a' c h.1 h.2⟩,
      g3⟩, fun a a' c h => g4 a a' c h.1 h.2⟩,
      fun a b c h => g5 a b c h.1 h.2⟩

end Realize

end Proof.Mem
