import Proof.Bridge
import DescriptiveComplexity.SecondOrderNewExpConv

/-!
# The membership sentence: syntax and realization

The `∃SO[new, exp]` sentence deciding the complement of the problem, over the
vocabulary of encoded instances extended by the marker of original elements and
by the guessed block. Each formula builder comes with its realization lemma.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The relation variables of the guess. -/
inductive MIx | ne | me | val | ch | hh
  deriving DecidableEq

instance : Fintype MIx := ⟨{.ne, .me, .val, .ch, .hh}, by intro x; cases x <;> simp⟩

/-- The guessed block: product points, choice points, their coordinates, and the
homomorphism. -/
def memBlock : SOBlock where
  ι := MIx
  arity := fun i => match i with
    | .ne => 1 | .me => 1 | .val => 3 | .ch => 3 | .hh => 2

/-- The vocabulary of the kernel. -/
abbrev LL : Language := (newLang Language.cqGen).sum memBlock.lang

abbrev bS {k : ℕ} (R : Language.cqGen.Relations k) : LL.Relations k := Sum.inl (Sum.inl R)
abbrev oldS : LL.Relations 1 := Sum.inl (Sum.inr Language.oldSym)
abbrev neS : LL.Relations 1 := Sum.inr ⟨.ne, rfl⟩
abbrev meS : LL.Relations 1 := Sum.inr ⟨.me, rfl⟩
abbrev valS : LL.Relations 3 := Sum.inr ⟨.val, rfl⟩
abbrev chS : LL.Relations 3 := Sum.inr ⟨.ch, rfl⟩
abbrev hhS : LL.Relations 2 := Sum.inr ⟨.hh, rfl⟩
abbrev qS : LL.Relations 1 := bS cgQuery
abbrev pxS : LL.Relations 1 := bS cgPosEx
abbrev nxS : LL.Relations 1 := bS cgNegEx
abbrev bitS : LL.Relations 2 := bS cgBit
abbrev symS : LL.Relations 2 := bS cgSym
abbrev foS : LL.Relations 2 := bS cgFactOf
abbrev argS : LL.Relations 3 := bS cgArg
abbrev tupS : LL.Relations 3 := bS cgTup

/-! ### Formula builders -/

section Builders

variable {α : Type}

def ixF (i : α) : LL.Formula α := fo%[i] qS(i) ∨ pxS(i)
def exF (e : α) : LL.Formula α := fo%[e] qS(e) ∨ pxS(e) ∨ nxS(e)
noncomputable def snF (x y : α) : LL.Formula α := fo%[x, y] ∀ b, bitS(x, b) ↔ bitS(y, b)
noncomputable def ssF (f g : α) : LL.Formula α :=
  fo%[f, g] ∀ s, ∀ t, symS(f, s) ∧ symS(g, t) → snF⟨s, t⟩
noncomputable def saF (f g : α) : LL.Formula α :=
  fo%[f, g] ∀ p, (∃ x, argS(f, p, x)) ↔ (∃ x, argS(g, p, x))
noncomputable def stF (e d : α) : LL.Formula α :=
  fo%[e, d] ∀ p, (∃ x, tupS(e, p, x)) ↔ (∃ x, tupS(d, p, x))

/-- Safety of the query. -/
noncomputable def safeF (q : α) : LL.Formula α :=
  fo%[q] ∀ p, ∀ x, tupS(q, p, x) → ∃ f, foS(f, q) ∧ ∃ p', ∃ y, argS(f, p', y) ∧ snF⟨y, x⟩
/-- Distinct answer variables. -/
noncomputable def nodupF (q : α) : LL.Formula α :=
  fo%[q] ∀ p, ∀ p', ∀ x, ∀ x', tupS(q, p, x) ∧ tupS(q, p', x') ∧ snF⟨x, x'⟩ → p ≐ p'
/-- One arity per relation symbol. -/
noncomputable def arityF (q : α) : LL.Formula α :=
  fo%[q] ∀ f, ∀ e, ∀ g, ∀ e', exF⟨e⟩ ∧ foS(f, e) ∧ exF⟨e'⟩ ∧ foS(g, e') ∧ ssF⟨f, g⟩ → saF⟨f, g⟩
/-- Examples of the arity of the query. -/
noncomputable def exarF (q : α) : LL.Formula α :=
  fo%[q] ∀ e, pxS(e) ∨ nxS(e) → stF⟨e, q⟩
/-- Condition (a). -/
noncomputable def condAF (q : α) : LL.Formula α :=
  fo%[q] ∀ p, ∀ x, tupS(q, p, x) → ∃ s, ∃ p', oldS(s) ∧ oldS(p') ∧ ∀ i, ixF⟨i⟩ →
    ∃ f, foS(f, i) ∧ (∃ s', symS(f, s') ∧ snF⟨s', s⟩) ∧
      ∃ y, ∃ z, argS(f, p', y) ∧ tupS(i, p, z) ∧ snF⟨y, z⟩

/-! The kernel. -/

noncomputable def k0F (q : α) : LL.Formula α :=
  fo%[q] ∀ n, ∀ i, ∀ x, ∀ y, valS(n, i, x) ∧ valS(n, i, y) → oldS(x) ∧ snF⟨x, y⟩
noncomputable def k0'F (q : α) : LL.Formula α :=
  fo%[q] ∀ n, ∀ i, ∀ f, ∀ g, chS(n, i, f) ∧ chS(n, i, g) → f ≐ g
noncomputable def k1aF (q : α) : LL.Formula α :=
  fo%[q] ∃ n, neS(n) ∧ ∀ i, ixF⟨i⟩ → ∃ x, valS(n, i, x)
noncomputable def k1bF (q : α) : LL.Formula α :=
  fo%[q] ∀ n, ∀ i, ∀ x, neS(n) ∧ ixF⟨i⟩ ∧ oldS(x) → ∃ n', neS(n') ∧ valS(n', i, x) ∧
    ∀ j, ixF⟨j⟩ ∧ ¬ j ≐ i → ∀ y, valS(n', j, y) ↔ valS(n, j, y)
noncomputable def k2F (q : α) : LL.Formula α :=
  fo%[q] ∀ n, neS(n) → ∃ y, oldS(y) ∧ hhS(n, y)
noncomputable def k3aF (q : α) : LL.Formula α :=
  fo%[q] ∃ n, meS(n) ∧ ∀ i, ixF⟨i⟩ → ∃ f, chS(n, i, f)
noncomputable def k3bF (q : α) : LL.Formula α :=
  fo%[q] ∀ n, ∀ i, ∀ f, meS(n) ∧ ixF⟨i⟩ ∧ foS(f, i) → ∃ n', meS(n') ∧ chS(n', i, f) ∧
    ∀ j, ixF⟨j⟩ ∧ ¬ j ≐ i → ∀ g, chS(n', j, g) ↔ chS(n, j, g)
/-- A choice point is valid. -/
noncomputable def validMF (n : α) : LL.Formula α :=
  fo%[n] (∀ i, ixF⟨i⟩ → ∃ f, chS(n, i, f) ∧ foS(f, i)) ∧
    ∀ i, ∀ j, ∀ f, ∀ f', ixF⟨i⟩ ∧ ixF⟨j⟩ ∧ chS(n, i, f) ∧ chS(n, j, f') → ssF⟨f, f'⟩ ∧ saF⟨f, f'⟩
/-- The product point `n` is the column `p` of the choice point `c`. -/
noncomputable def colMF (n c p : α) : LL.Formula α :=
  fo%[n, c, p] ∀ j, ∀ f, ∀ x, ∀ y, ixF⟨j⟩ ∧ chS(c, j, f) ∧ argS(f, p, x) ∧ valS(n, j, y) → snF⟨y, x⟩
/-- The product point `n` is the column `p` of the tuples. -/
noncomputable def colTF (n p : α) : LL.Formula α :=
  fo%[n, p] ∀ j, ∀ x, ∀ y, ixF⟨j⟩ ∧ tupS(j, p, x) ∧ valS(n, j, y) → snF⟨y, x⟩
noncomputable def k4F (e : α) : LL.Formula α :=
  fo%[e] ∀ c, meS(c) ∧ validMF⟨c⟩ → ∃ g, foS(g, e) ∧ ∀ i, ∀ f, ixF⟨i⟩ ∧ chS(c, i, f) →
    ssF⟨g, f⟩ ∧ saF⟨g, f⟩ ∧ ∀ p, ∀ x, argS(f, p, x) → ∀ n, neS(n) ∧ colMF⟨n, c, p⟩ →
      ∀ z, hhS(n, z) → ∀ w, argS(g, p, w) → snF⟨z, w⟩
noncomputable def k5F (q e : α) : LL.Formula α :=
  fo%[q, e] stF⟨e, q⟩ ∧ ∀ p, ∀ x, tupS(q, p, x) → ∀ n, neS(n) ∧ colTF⟨n, p⟩ →
    ∀ z, hhS(n, z) → ∀ w, tupS(e, p, w) → snF⟨z, w⟩

noncomputable def kernelF (q e : α) : LL.Formula α :=
  fo%[q, e] k0F⟨q⟩ ∧ k0'F⟨q⟩ ∧ k1aF⟨q⟩ ∧ k1bF⟨q⟩ ∧ k2F⟨q⟩ ∧ k3aF⟨q⟩ ∧ k3bF⟨q⟩ ∧ k4F⟨e⟩ ∧ k5F⟨q, e⟩

end Builders

/-- The main part of the sentence. -/
noncomputable def psiF : LL.Sentence :=
  fo% ∃ q, qS(q) ∧ (¬ (safeF⟨q⟩ ∧ nodupF⟨q⟩ ∧ arityF⟨q⟩ ∧ exarF⟨q⟩) ∨ ¬ condAF⟨q⟩ ∨
    ∃ e, nxS(e) ∧ kernelF⟨q, e⟩)

/-- Well-formedness, lifted to the kernel vocabulary. -/
noncomputable def wfLift : LL.Sentence :=
  (LHom.sumInl : newLang Language.cqGen →ᴸ LL).onSentence
    ((LHom.sumInl : Language.cqGen →ᴸ newLang Language.cqGen).onSentence wfSentence)

/-- **The sentence**: nothing invented and the structure is not well formed, or
the main part holds. -/
noncomputable def phiF : LL.Sentence :=
  ((fo% ∀ x, oldS(x)) ⊓ ∼wfLift) ⊔ psiF

/-! ### Realization -/

section Realize

variable {A : Type} [Spec.L.Structure A] {m : ℕ}

def XB1 (R : Language.cqGen.Relations 1) (x : A ⊕ Fin m) : Prop :=
  ∃ a, x = Sum.inl a ∧ RelMap R ![a]
def XB2 (R : Language.cqGen.Relations 2) (x y : A ⊕ Fin m) : Prop :=
  ∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ RelMap R ![a, b]
def XB3 (R : Language.cqGen.Relations 3) (x y z : A ⊕ Fin m) : Prop :=
  ∃ a b c, x = Sum.inl a ∧ y = Sum.inl b ∧ z = Sum.inl c ∧ RelMap R ![a, b, c]
def XOld (x : A ⊕ Fin m) : Prop := ∃ a, x = Sum.inl a

variable (ρ : memBlock.Assignment (A ⊕ Fin m))

theorem rm_b1 (R : Language.cqGen.Relations 1) (x : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) (bS R) ![x] ↔ XB1 R x := by
  letI := memBlock.structure ρ
  change (∃ y : Fin 1 → A, (∀ i, ![x] i = Sum.inl (y i)) ∧ RelMap R y) ↔ _
  constructor
  · rintro ⟨y, hy, hR⟩
    refine ⟨y 0, by simpa using hy 0, ?_⟩
    convert hR using 2
    funext i; fin_cases i; rfl
  · rintro ⟨a, rfl, hR⟩
    exact ⟨![a], fun i => by fin_cases i; rfl, hR⟩

theorem rm_b2 (R : Language.cqGen.Relations 2) (x y : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) (bS R) ![x, y] ↔ XB2 R x y := by
  letI := memBlock.structure ρ
  change (∃ w : Fin 2 → A, (∀ i, ![x, y] i = Sum.inl (w i)) ∧ RelMap R w) ↔ _
  constructor
  · rintro ⟨w, hw, hR⟩
    refine ⟨w 0, w 1, by simpa using hw 0, by simpa using hw 1, ?_⟩
    convert hR using 2
    funext i; fin_cases i <;> rfl
  · rintro ⟨a, b, rfl, rfl, hR⟩
    exact ⟨![a, b], fun i => by fin_cases i <;> rfl, hR⟩

theorem rm_b3 (R : Language.cqGen.Relations 3) (x y z : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) (bS R) ![x, y, z] ↔ XB3 R x y z := by
  letI := memBlock.structure ρ
  change (∃ w : Fin 3 → A, (∀ i, ![x, y, z] i = Sum.inl (w i)) ∧ RelMap R w) ↔ _
  constructor
  · rintro ⟨w, hw, hR⟩
    refine ⟨w 0, w 1, w 2, by simpa using hw 0, by simpa using hw 1, by simpa using hw 2, ?_⟩
    convert hR using 2
    funext i; fin_cases i <;> rfl
  · rintro ⟨a, b, c, rfl, rfl, rfl, hR⟩
    exact ⟨![a, b, c], fun i => by fin_cases i <;> rfl, hR⟩

theorem rm_old (x : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) oldS ![x] ↔ XOld x := by
  letI := memBlock.structure ρ
  change IsOld x ↔ _
  exact isOld_iff

theorem rm_ne (x : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) neS ![x] ↔ ρ .ne ![x] := Iff.rfl
theorem rm_me (x : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) meS ![x] ↔ ρ .me ![x] := Iff.rfl
theorem rm_val (x y z : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) valS ![x, y, z] ↔ ρ .val ![x, y, z] := Iff.rfl
theorem rm_ch (x y z : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) chS ![x, y, z] ↔ ρ .ch ![x, y, z] := Iff.rfl
theorem rm_hh (x y : A ⊕ Fin m) :
    letI := memBlock.structure ρ
    RelMap (L := LL) hhS ![x, y] ↔ ρ .hh ![x, y] := Iff.rfl

/-! Semantic counterparts. -/

def XIx (x : A ⊕ Fin m) : Prop := XB1 cgQuery x ∨ XB1 cgPosEx x
def XEx (x : A ⊕ Fin m) : Prop := XB1 cgQuery x ∨ XB1 cgPosEx x ∨ XB1 cgNegEx x
def XSN (x y : A ⊕ Fin m) : Prop := ∀ b, XB2 cgBit x b ↔ XB2 cgBit y b
def XSS (f g : A ⊕ Fin m) : Prop := ∀ s t, XB2 cgSym f s ∧ XB2 cgSym g t → XSN s t
def XSA (f g : A ⊕ Fin m) : Prop := ∀ p, (∃ x, XB3 cgArg f p x) ↔ (∃ x, XB3 cgArg g p x)
def XST (e d : A ⊕ Fin m) : Prop := ∀ p, (∃ x, XB3 cgTup e p x) ↔ (∃ x, XB3 cgTup d p x)

/-- The simp set of the realization lemmas. -/
macro "rsimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
    `(tactic| simp only [Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_iff,
      Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
      Formula.realize_rel₁, Formula.realize_rel₂, DescriptiveComplexity.realize_rel₃,
      Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Spec.forall_fin1,
      Spec.exists_fin1, Matrix.cons_val_zero, rm_b1, rm_b2, rm_b3, rm_old, rm_ne, rm_me, rm_val,
      rm_ch, rm_hh, Sentence.Realize, $ls,*])

variable {α : Type}

theorem realize_ixF (i : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (ixF i).Realize v ↔ XIx (v i) := by
  letI := memBlock.structure ρ
  rsimp [ixF, XIx]

theorem realize_exF (i : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (exF i).Realize v ↔ XEx (v i) := by
  letI := memBlock.structure ρ
  rsimp [exF, XEx]

theorem realize_snF (x y : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (snF x y).Realize v ↔ XSN (v x) (v y) := by
  letI := memBlock.structure ρ
  rsimp [snF, XSN]

theorem realize_ssF (x y : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (ssF x y).Realize v ↔ XSS (v x) (v y) := by
  letI := memBlock.structure ρ
  rsimp [ssF, XSS, realize_snF]

theorem realize_saF (x y : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (saF x y).Realize v ↔ XSA (v x) (v y) := by
  letI := memBlock.structure ρ
  rsimp [saF, XSA]

theorem realize_stF (x y : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (stF x y).Realize v ↔ XST (v x) (v y) := by
  letI := memBlock.structure ρ
  rsimp [stF, XST]

def XSafe (q : A ⊕ Fin m) : Prop :=
  ∀ p x, XB3 cgTup q p x → ∃ f, XB2 cgFactOf f q ∧ ∃ p' y, XB3 cgArg f p' y ∧ XSN y x
def XNodup (q : A ⊕ Fin m) : Prop :=
  ∀ p p' x x', XB3 cgTup q p x ∧ XB3 cgTup q p' x' ∧ XSN x x' → p = p'
def XArity : Prop :=
  ∀ f e g e' : A ⊕ Fin m, XEx e ∧ XB2 cgFactOf f e ∧ XEx e' ∧ XB2 cgFactOf g e' ∧ XSS f g → XSA f g
def XExar (q : A ⊕ Fin m) : Prop := ∀ e, XB1 cgPosEx e ∨ XB1 cgNegEx e → XST e q
def XCondA (q : A ⊕ Fin m) : Prop :=
  ∀ p x, XB3 cgTup q p x → ∃ s p', XOld s ∧ XOld p' ∧ ∀ i, XIx i → ∃ f, XB2 cgFactOf f i ∧
    (∃ s', XB2 cgSym f s' ∧ XSN s' s) ∧ ∃ y z, XB3 cgArg f p' y ∧ XB3 cgTup i p z ∧ XSN y z

theorem realize_safeF (q : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (safeF q).Realize v ↔ XSafe (v q) := by
  letI := memBlock.structure ρ
  rsimp [safeF, XSafe, realize_snF]

theorem realize_nodupF (q : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (nodupF q).Realize v ↔ XNodup (v q) := by
  letI := memBlock.structure ρ
  rsimp [nodupF, XNodup, realize_snF]

theorem realize_arityF (q : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (arityF q).Realize v ↔ XArity (A := A) (m := m) := by
  letI := memBlock.structure ρ
  rsimp [arityF, XArity, realize_exF, realize_ssF, realize_saF]

theorem realize_exarF (q : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (exarF q).Realize v ↔ XExar (v q) := by
  letI := memBlock.structure ρ
  rsimp [exarF, XExar, realize_stF]

theorem realize_condAF (q : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (condAF q).Realize v ↔ XCondA (v q) := by
  letI := memBlock.structure ρ
  rsimp [condAF, XCondA, realize_snF, realize_ixF]

def XK0 : Prop := ∀ n i x y : A ⊕ Fin m, ρ .val ![n, i, x] ∧ ρ .val ![n, i, y] → XOld x ∧ XSN x y
def XK0' : Prop := ∀ n i f g : A ⊕ Fin m, ρ .ch ![n, i, f] ∧ ρ .ch ![n, i, g] → f = g
def XK1a : Prop := ∃ n : A ⊕ Fin m, ρ .ne ![n] ∧ ∀ i, XIx i → ∃ x, ρ .val ![n, i, x]
def XK1b : Prop := ∀ n i x : A ⊕ Fin m, ρ .ne ![n] ∧ XIx i ∧ XOld x →
  ∃ n', ρ .ne ![n'] ∧ ρ .val ![n', i, x] ∧
    ∀ j, XIx j ∧ ¬ j = i → ∀ y, (ρ .val ![n', j, y] ↔ ρ .val ![n, j, y])
def XK2 : Prop := ∀ n : A ⊕ Fin m, ρ .ne ![n] → ∃ y, XOld y ∧ ρ .hh ![n, y]
def XK3a : Prop := ∃ n : A ⊕ Fin m, ρ .me ![n] ∧ ∀ i, XIx i → ∃ f, ρ .ch ![n, i, f]
def XK3b : Prop := ∀ n i f : A ⊕ Fin m, ρ .me ![n] ∧ XIx i ∧ XB2 cgFactOf f i →
  ∃ n', ρ .me ![n'] ∧ ρ .ch ![n', i, f] ∧
    ∀ j, XIx j ∧ ¬ j = i → ∀ g, (ρ .ch ![n', j, g] ↔ ρ .ch ![n, j, g])
def XValidM (c : A ⊕ Fin m) : Prop :=
  (∀ i, XIx i → ∃ f, ρ .ch ![c, i, f] ∧ XB2 cgFactOf f i) ∧
    ∀ i j f f', XIx i ∧ XIx j ∧ ρ .ch ![c, i, f] ∧ ρ .ch ![c, j, f'] → XSS f f' ∧ XSA f f'
def XColM (n c p : A ⊕ Fin m) : Prop :=
  ∀ j f x y, XIx j ∧ ρ .ch ![c, j, f] ∧ XB3 cgArg f p x ∧ ρ .val ![n, j, y] → XSN y x
def XColT (n p : A ⊕ Fin m) : Prop :=
  ∀ j x y, XIx j ∧ XB3 cgTup j p x ∧ ρ .val ![n, j, y] → XSN y x
def XK4 (e : A ⊕ Fin m) : Prop :=
  ∀ c, ρ .me ![c] ∧ XValidM ρ c → ∃ g, XB2 cgFactOf g e ∧ ∀ i f, XIx i ∧ ρ .ch ![c, i, f] →
    XSS g f ∧ XSA g f ∧ ∀ p x, XB3 cgArg f p x → ∀ n, ρ .ne ![n] ∧ XColM ρ n c p →
      ∀ z, ρ .hh ![n, z] → ∀ w, XB3 cgArg g p w → XSN z w
def XK5 (q e : A ⊕ Fin m) : Prop :=
  XST e q ∧ ∀ p x, XB3 cgTup q p x → ∀ n, ρ .ne ![n] ∧ XColT ρ n p →
    ∀ z, ρ .hh ![n, z] → ∀ w, XB3 cgTup e p w → XSN z w
def XK (q e : A ⊕ Fin m) : Prop :=
  XK0 ρ ∧ XK0' ρ ∧ XK1a ρ ∧ XK1b ρ ∧ XK2 ρ ∧ XK3a ρ ∧ XK3b ρ ∧ XK4 ρ e ∧ XK5 ρ q e

theorem realize_validMF (c : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (validMF c).Realize v ↔ XValidM ρ (v c) := by
  letI := memBlock.structure ρ
  rsimp [validMF, XValidM, realize_ixF, realize_ssF, realize_saF]

theorem realize_colMF (n c p : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (colMF n c p).Realize v ↔ XColM ρ (v n) (v c) (v p) := by
  letI := memBlock.structure ρ
  rsimp [colMF, XColM, realize_ixF, realize_snF]

theorem realize_colTF (n p : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (colTF n p).Realize v ↔ XColT ρ (v n) (v p) := by
  letI := memBlock.structure ρ
  rsimp [colTF, XColT, realize_ixF, realize_snF]

theorem realize_kernelF (q e : α) (v : α → A ⊕ Fin m) :
    letI := memBlock.structure ρ
    (kernelF q e).Realize v ↔ XK ρ (v q) (v e) := by
  letI := memBlock.structure ρ
  rsimp [kernelF, XK, k0F, k0'F, k1aF, k1bF, k2F, k3aF, k3bF, k4F, k5F, XK0, XK0', XK1a,
    XK1b, XK2, XK3a, XK3b, XK4, XK5, realize_ixF, realize_snF, realize_ssF, realize_saF,
    realize_stF, realize_validMF, realize_colMF, realize_colTF]

theorem realize_psiF :
    letI := memBlock.structure ρ
    (A ⊕ Fin m) ⊨ psiF ↔ ∃ q, XB1 cgQuery q ∧
      (¬ (XSafe q ∧ XNodup q ∧ XArity (A := A) (m := m) ∧ XExar q) ∨ ¬ XCondA q ∨
        ∃ e, XB1 cgNegEx e ∧ XK ρ q e) := by
  letI := memBlock.structure ρ
  rsimp [psiF, realize_safeF, realize_nodupF, realize_arityF, realize_exarF, realize_condAF,
    realize_kernelF]

end Realize

end Gen
