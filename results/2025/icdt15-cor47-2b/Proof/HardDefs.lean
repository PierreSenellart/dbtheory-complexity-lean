import Spec
import DescriptiveComplexity.Problems.SatUnsat
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.OrderedComposition

/-!
# The reduction from SAT-UNSAT: definitions

From a pair of CNF formulas `(φ₁, φ₂)` (on a linearly ordered universe `A`) we build an
instance with Boolean queries and one negative example:

* `q' = D₁ ∧ Q₂ ∧ Jk(d)` and `q = Q₁ ∧ q'`;
* the negative example `N` consists of `D₂`, a copy of `D₁`, and junk facts `Jk(·)`.

`Q_σ` has a variable `Z_σ(c)` per clause and `X_σ(v)` per propositional variable, with atoms
`Cl_σ[c](Z_σ(c))` and `Occ_σ[c,v](Z_σ(c), X_σ(v))` for `v` occurring in `c`. `D_σ` has an
element `O_σ(c, w, s)` per literal occurrence (`w` with sign `s` in `c`) and two truth values,
with facts `Cl_σ[c](O_σ(c,w,s))` and `Occ_σ[c,v](O_σ(c,w,s), t)` when `w = v → t = s`.
Then `Q_σ → D_σ` iff `φ_σ` is satisfiable, so `q' ⊆ q` iff `φ₁` is satisfiable and `q'` fails
on `N` iff `φ₂` is unsatisfiable.

The positions of the encoding are tagged triples of elements of `A`. Every position is an
atom of both queries (non-real atoms are `Jk(d)`, with `d = 0`) and a fact of `N` (non-real
facts are junk facts `Jk(j)` with `j` the position itself). The two first positions are
`p0` and `p1` (their domain is a single triple), so that arities are read off tags.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

/-- The tags of positions. Booleans `σ` select the formula (`true`: φ₁), `s` a sign, `t` a
truth value. -/
inductive HT : Type
  | p0 | p1
  | qocc (σ : Bool) | qcl (σ : Bool) | docc (s t : Bool) | dcl (s : Bool)
  | vx (σ : Bool) | vz (σ : Bool) | vo (s : Bool) | vt | vf
  | focc (σ s t : Bool) | fcl (σ s : Bool) | wo (σ s : Bool) | wt (σ : Bool) | wf (σ : Bool)
  deriving DecidableEq, Fintype

/-- A numbering of the tags, with `p0` and `p1` first. -/
def HT.code : HT → ℕ
  | .p0 => 0 | .p1 => 1
  | .qocc σ => 2 + σ.toNat | .qcl σ => 4 + σ.toNat
  | .docc s t => 6 + 2 * s.toNat + t.toNat | .dcl s => 10 + s.toNat
  | .vx σ => 12 + σ.toNat | .vz σ => 14 + σ.toNat | .vo s => 16 + s.toNat
  | .vt => 18 | .vf => 19
  | .focc σ s t => 20 + 4 * σ.toNat + 2 * s.toNat + t.toNat
  | .fcl σ s => 28 + 2 * σ.toNat + s.toNat
  | .wo σ s => 32 + 2 * σ.toNat + s.toNat
  | .wt σ => 36 + σ.toNat | .wf σ => 38 + σ.toNat

theorem HT.code_injective : Function.Injective HT.code := by
  decide

instance : LinearOrder HT := LinearOrder.lift' HT.code HT.code_injective

theorem HT.lt_iff (a b : HT) : a < b ↔ a.code < b.code := Iff.rfl

/-! ## The input -/

/-- The input vocabulary with its order. -/
abbrev IL : Language := Language.satPair.sum Language.order

/-- The clause symbol of side `σ`. -/
def clSym (σ : Bool) : Language.satPair.Relations 1 := if σ then spIsCl₁ else spIsCl₂

/-- The literal symbol of side `σ` and sign `s`. -/
def litSym (σ s : Bool) : Language.satPair.Relations 2 :=
  if σ then (if s then spPos₁ else spNeg₁) else (if s then spPos₂ else spNeg₂)

section Input

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A]

/-- `c` is a clause of side `σ`. -/
def Cl (σ : Bool) (c : A) : Prop := RelMap (clSym σ) ![c]

/-- `w` occurs with sign `s` in the clause `c` of side `σ`. -/
def Lit (σ s : Bool) (c w : A) : Prop := RelMap (litSym σ s) ![c, w]

/-- `v` occurs in `c`. -/
def OccP (σ : Bool) (c v : A) : Prop := Lit σ true c v ∨ Lit σ false c v

/-- `x` is the least element. -/
def IsMin (x : A) : Prop := ∀ y, x ≤ y

/-- Is the atom at tag `t` and coordinates `x` of the query `s` real (not `Jk(d)`)? -/
def RealA (s : Bool) : HT → (Fin 3 → A) → Prop
  | .qocc σ, x => (s = true ∨ σ = false) ∧ Cl σ (x 0) ∧ OccP σ (x 0) (x 1)
  | .qcl σ, x => (s = true ∨ σ = false) ∧ Cl σ (x 0)
  | .docc s' t, x => Lit true s' (x 0) (x 2) ∧ (x 2 = x 1 → t = s')
  | .dcl s', x => Lit true s' (x 0) (x 1)
  | _, _ => False

/-- Binary atoms. -/
def BinA : HT → Prop
  | .qocc _ => True
  | .docc _ _ => True
  | _ => False

/-- Name bit `(tj, y)` of the atom at `(t, x)` (when it is real). -/
def NameA : HT → (Fin 3 → A) → HT → (Fin 3 → A) → Prop
  | .qocc σ, x, tj, y => tj = .qocc σ ∧ y 0 = x 0 ∧ y 1 = x 1
  | .qcl σ, x, tj, y => tj = .qcl σ ∧ y 0 = x 0
  | .docc _ _, x, tj, y => tj = .qocc true ∧ y 0 = x 0 ∧ y 1 = x 1
  | .dcl _, x, tj, y => tj = .qcl true ∧ y 0 = x 0
  | _, _, _, _ => False

/-- Bit `(tj, y)` of the first argument of the atom at `(t, x)` (when it is real). -/
def Arg0A : HT → (Fin 3 → A) → HT → (Fin 3 → A) → Prop
  | .qocc σ, x, tj, y => tj = .vz σ ∧ y 0 = x 0
  | .qcl σ, x, tj, y => tj = .vz σ ∧ y 0 = x 0
  | .docc s' _, x, tj, y => tj = .vo s' ∧ y 0 = x 0 ∧ y 1 = x 2
  | .dcl s', x, tj, y => tj = .vo s' ∧ y 0 = x 0 ∧ y 1 = x 1
  | _, _, _, _ => False

/-- Bit `(tj, y)` of the second argument of the atom at `(t, x)` (when it is real and
binary). -/
def Arg1A : HT → (Fin 3 → A) → HT → (Fin 3 → A) → Prop
  | .qocc σ, x, tj, y => tj = .vx σ ∧ y 0 = x 1
  | .docc _ t', _, tj, _ => tj = (if t' then .vt else .vf)
  | _, _, _, _ => False

/-- Is the fact at `(t, x)` real (not a junk fact)? -/
def RealF : HT → (Fin 3 → A) → Prop
  | .focc σ s t, x => Lit σ s (x 0) (x 2) ∧ (x 2 = x 1 → t = s)
  | .fcl σ s, x => Lit σ s (x 0) (x 1) ∧ IsMin (x 2)
  | _, _ => False

/-- Binary facts. -/
def BinF : HT → Prop
  | .focc _ _ _ => True
  | _ => False

/-- Name bit `(tj, y)` of the fact at `(t, x)` (when it is real). -/
def NameF : HT → (Fin 3 → A) → HT → (Fin 3 → A) → Prop
  | .focc σ _ _, x, tj, y => tj = .qocc σ ∧ y 0 = x 0 ∧ y 1 = x 1
  | .fcl σ _, x, tj, y => tj = .qcl σ ∧ y 0 = x 0
  | _, _, _, _ => False

/-- Bit `(tj, y)` of the first argument of the fact at `(t, x)` (when it is real). -/
def Arg0F : HT → (Fin 3 → A) → HT → (Fin 3 → A) → Prop
  | .focc σ s _, x, tj, y => tj = .wo σ s ∧ y 0 = x 0 ∧ y 1 = x 2
  | .fcl σ s, x, tj, y => tj = .wo σ s ∧ y 0 = x 0 ∧ y 1 = x 1
  | _, _, _, _ => False

/-- Bit `(tj, y)` of the second argument of the fact at `(t, x)` (when it is real and
binary). -/
def Arg1F : HT → (Fin 3 → A) → HT → (Fin 3 → A) → Prop
  | .focc σ _ t', _, tj, _ => tj = (if t' then .wt σ else .wf σ)
  | _, _, _, _ => False

/-- The domain of a tag: `p0` and `p1` only have the least triple. -/
def Dom : HT → (Fin 3 → A) → Prop
  | .p0, x => ∀ j, IsMin (x j)
  | .p1, x => ∀ j, IsMin (x j)
  | _, _ => True

end Input

/-! ## Formulas -/

section Formulas

variable {α : Type}

/-- A Lean proposition, as a formula. -/
noncomputable def propF (c : Prop) : IL.Formula α := by
  classical
  exact if c then ⊤ else ⊥

/-- Equality. -/
def eqF (x y : α) : IL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x ≤ y`. -/
def leF (x y : α) : IL.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x` is the least element. -/
noncomputable def minF (x : α) : IL.Formula α :=
  Formula.iAlls Unit (leF (Sum.inl x) (Sum.inr ()))

/-- The clause symbol, in the ordered vocabulary. -/
def clR (σ : Bool) : IL.Relations 1 := Sum.inl (clSym σ)

/-- The literal symbol, in the ordered vocabulary. -/
def litR (σ s : Bool) : IL.Relations 2 := Sum.inl (litSym σ s)

/-- `c` is a clause of side `σ`. -/
def clF (σ : Bool) (c : α) : IL.Formula α :=
  Relations.formula₁ (clR σ) (Term.var c)

/-- `w` occurs with sign `s` in `c`. -/
def litF (σ s : Bool) (c w : α) : IL.Formula α :=
  Relations.formula₂ (litR σ s) (Term.var c) (Term.var w)

noncomputable def realAF (s : Bool) : HT → (Fin 3 → α) → IL.Formula α
  | .qocc σ, x => propF (s = true ∨ σ = false) ⊓ clF σ (x 0) ⊓
      (litF σ true (x 0) (x 1) ⊔ litF σ false (x 0) (x 1))
  | .qcl σ, x => propF (s = true ∨ σ = false) ⊓ clF σ (x 0)
  | .docc s' t, x => litF true s' (x 0) (x 2) ⊓ (eqF (x 2) (x 1)).imp (propF (t = s'))
  | .dcl s', x => litF true s' (x 0) (x 1)
  | _, _ => ⊥

noncomputable def nameAF : HT → (Fin 3 → α) → HT → (Fin 3 → α) → IL.Formula α
  | .qocc σ, x, tj, y => propF (tj = .qocc σ) ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 1)
  | .qcl σ, x, tj, y => propF (tj = .qcl σ) ⊓ eqF (y 0) (x 0)
  | .docc _ _, x, tj, y => propF (tj = .qocc true) ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 1)
  | .dcl _, x, tj, y => propF (tj = .qcl true) ⊓ eqF (y 0) (x 0)
  | _, _, _, _ => ⊥

noncomputable def arg0AF : HT → (Fin 3 → α) → HT → (Fin 3 → α) → IL.Formula α
  | .qocc σ, x, tj, y => propF (tj = .vz σ) ⊓ eqF (y 0) (x 0)
  | .qcl σ, x, tj, y => propF (tj = .vz σ) ⊓ eqF (y 0) (x 0)
  | .docc s' _, x, tj, y => propF (tj = .vo s') ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 2)
  | .dcl s', x, tj, y => propF (tj = .vo s') ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 1)
  | _, _, _, _ => ⊥

noncomputable def arg1AF : HT → (Fin 3 → α) → HT → (Fin 3 → α) → IL.Formula α
  | .qocc σ, x, tj, y => propF (tj = .vx σ) ⊓ eqF (y 0) (x 1)
  | .docc _ t', _, tj, _ => propF (tj = (if t' then .vt else .vf))
  | _, _, _, _ => ⊥

noncomputable def realFF : HT → (Fin 3 → α) → IL.Formula α
  | .focc σ s t, x => litF σ s (x 0) (x 2) ⊓ (eqF (x 2) (x 1)).imp (propF (t = s))
  | .fcl σ s, x => litF σ s (x 0) (x 1) ⊓ minF (x 2)
  | _, _ => ⊥

noncomputable def nameFF : HT → (Fin 3 → α) → HT → (Fin 3 → α) → IL.Formula α
  | .focc σ _ _, x, tj, y => propF (tj = .qocc σ) ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 1)
  | .fcl σ _, x, tj, y => propF (tj = .qcl σ) ⊓ eqF (y 0) (x 0)
  | _, _, _, _ => ⊥

noncomputable def arg0FF : HT → (Fin 3 → α) → HT → (Fin 3 → α) → IL.Formula α
  | .focc σ s _, x, tj, y => propF (tj = .wo σ s) ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 2)
  | .fcl σ s, x, tj, y => propF (tj = .wo σ s) ⊓ eqF (y 0) (x 0) ⊓ eqF (y 1) (x 1)
  | _, _, _, _ => ⊥

noncomputable def arg1FF : HT → (Fin 3 → α) → HT → (Fin 3 → α) → IL.Formula α
  | .focc σ _ t', _, tj, _ => propF (tj = (if t' then .wt σ else .wf σ))
  | _, _, _, _ => ⊥

noncomputable def domF : HT → (Fin 3 → α) → IL.Formula α
  | .p0, x => minF (x 0) ⊓ minF (x 1) ⊓ minF (x 2)
  | .p1, x => minF (x 0) ⊓ minF (x 1) ⊓ minF (x 2)
  | _, _ => ⊤

/-- Equality of two triples. -/
def eq3F (x y : Fin 3 → α) : IL.Formula α := eqF (x 0) (y 0) ⊓ eqF (x 1) (y 1) ⊓ eqF (x 2) (y 2)

/-- Strict lexicographic order of tagged triples. -/
noncomputable def ltF (t₁ t₂ : HT) : IL.Formula (Fin 2 × Fin 3) :=
  lexLeF Language.satPair 3 t₁ t₂ ⊓ ∼(propF (t₁ = t₂) ⊓ eq3F (fun j => (0, j)) (fun j => (1, j)))

end Formulas

/-! ## Realization -/

section Realize

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp] theorem realize_propF (c : Prop) : (propF c : IL.Formula α).Realize v ↔ c := by
  classical
  unfold propF
  split_ifs with h <;> simp [h]

@[simp] theorem realize_eqF (x y : α) : (eqF x y : IL.Formula α).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_leF (x y : α) : (leF x y : IL.Formula α).Realize v ↔ v x ≤ v y := by
  simp [leF, Formula.realize_rel₂]

@[simp] theorem realize_minF (x : α) : (minF x : IL.Formula α).Realize v ↔ IsMin (v x) := by
  simp only [minF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr, IsMin]
  exact ⟨fun h y => h fun _ => y, fun h i => h _⟩

@[simp] theorem realize_clF (σ : Bool) (c : α) :
    (clF σ c : IL.Formula α).Realize v ↔ Cl σ (v c) := by
  unfold clF Cl
  rw [Formula.realize_rel₁]
  rfl

@[simp] theorem realize_litF (σ s : Bool) (c w : α) :
    (litF σ s c w : IL.Formula α).Realize v ↔ Lit σ s (v c) (v w) := by
  unfold litF Lit
  rw [Formula.realize_rel₂]
  rfl

theorem realize_realAF (s : Bool) (t : HT) (x : Fin 3 → α) :
    (realAF s t x).Realize v ↔ RealA s t (v ∘ x) := by
  cases t <;> simp [realAF, RealA, OccP, and_assoc]

theorem realize_nameAF (t : HT) (x : Fin 3 → α) (tj : HT) (y : Fin 3 → α) :
    (nameAF t x tj y).Realize v ↔ NameA t (v ∘ x) tj (v ∘ y) := by
  cases t <;> simp [nameAF, NameA, and_assoc]

theorem realize_arg0AF (t : HT) (x : Fin 3 → α) (tj : HT) (y : Fin 3 → α) :
    (arg0AF t x tj y).Realize v ↔ Arg0A t (v ∘ x) tj (v ∘ y) := by
  cases t <;> simp [arg0AF, Arg0A, and_assoc]

theorem realize_arg1AF (t : HT) (x : Fin 3 → α) (tj : HT) (y : Fin 3 → α) :
    (arg1AF t x tj y).Realize v ↔ Arg1A t (v ∘ x) tj (v ∘ y) := by
  cases t <;> simp [arg1AF, Arg1A]

theorem realize_realFF (t : HT) (x : Fin 3 → α) :
    (realFF t x).Realize v ↔ RealF t (v ∘ x) := by
  cases t <;> simp [realFF, RealF]

theorem realize_nameFF (t : HT) (x : Fin 3 → α) (tj : HT) (y : Fin 3 → α) :
    (nameFF t x tj y).Realize v ↔ NameF t (v ∘ x) tj (v ∘ y) := by
  cases t <;> simp [nameFF, NameF, and_assoc]

theorem realize_arg0FF (t : HT) (x : Fin 3 → α) (tj : HT) (y : Fin 3 → α) :
    (arg0FF t x tj y).Realize v ↔ Arg0F t (v ∘ x) tj (v ∘ y) := by
  cases t <;> simp [arg0FF, Arg0F, and_assoc]

theorem realize_arg1FF (t : HT) (x : Fin 3 → α) (tj : HT) (y : Fin 3 → α) :
    (arg1FF t x tj y).Realize v ↔ Arg1F t (v ∘ x) tj (v ∘ y) := by
  cases t <;> simp [arg1FF, Arg1F]

theorem realize_domF (t : HT) (x : Fin 3 → α) :
    (domF t x).Realize v ↔ Dom t (v ∘ x) := by
  cases t <;> simp [domF, Dom, Fin.forall_fin_succ, and_assoc]

theorem realize_eq3F (x y : Fin 3 → α) :
    (eq3F x y : IL.Formula α).Realize v ↔ v ∘ x = v ∘ y := by
  simp only [eq3F, Formula.realize_inf, realize_eqF, funext_iff, Fin.forall_fin_succ,
    Function.comp_apply, and_assoc]
  simp

end Realize

end Hard
