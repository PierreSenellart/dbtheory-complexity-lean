import Spec
import Proof.Attr

/-!
# First-order formulas over word structures with a block of relation variables

The base vocabulary is `Spec.L` with the auxiliary order, extended by `n` copies of a block of
five relation variables (`plus`, `ix`, `val`, `piece`, `anc`).
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The relation variables of the block. -/
inductive BV
  | plus | ix | val | piece | anc
  deriving DecidableEq

instance : Fintype BV := ⟨{.plus, .ix, .val, .piece, .anc}, by intro x; cases x <;> simp⟩

/-- Arities of the relation variables. -/
@[reducible] def BV.ar : BV → ℕ
  | .plus => 3
  | .ix => 2
  | .val => 3
  | .piece => 3
  | .anc => 1

/-- The block. -/
abbrev blk : SOBlock where
  ι := BV
  arity := BV.ar

/-- The ordered word vocabulary. -/
abbrev LO := Spec.L.sum Language.order

/-- The ordered word vocabulary with `n` copies of the block. -/
abbrev LX (n : ℕ) := LO.sum (blk.replicate n).lang

abbrev ltO : LO.Relations 2 := Sum.inl ltR
abbrev symO (c : Sym) : LO.Relations 1 := Sum.inl (symR c)
abbrev ltX (n : ℕ) : (LX n).Relations 2 := Sum.inl ltO
abbrev symX (n : ℕ) (c : Sym) : (LX n).Relations 1 := Sum.inl (symO c)
abbrev bv3 {n : ℕ} (k : Fin n) (b : BV) (h : b.ar = 3) : (LX n).Relations 3 :=
  Sum.inr (blk.replicateSym k (⟨b, h⟩ : blk.lang.Relations 3))
abbrev bv2 {n : ℕ} (k : Fin n) (b : BV) (h : b.ar = 2) : (LX n).Relations 2 :=
  Sum.inr (blk.replicateSym k (⟨b, h⟩ : blk.lang.Relations 2))
abbrev bv1 {n : ℕ} (k : Fin n) (b : BV) (h : b.ar = 1) : (LX n).Relations 1 :=
  Sum.inr (blk.replicateSym k (⟨b, h⟩ : blk.lang.Relations 1))

section Struct

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

/-- The structure on `A` interpreting the copies of the block by the assignments `ρs`. -/
abbrev strX {n : ℕ} (ρs : Fin n → blk.Assignment A) : (LX n).Structure A :=
  (blk.replicate n).structure₁ (L := LO) (blk.replicateAssign ρs)

end Struct

/-! ### Atoms -/

section Atoms

variable {n : ℕ} {α : Type}

noncomputable def fLt (x y : α) : (LX n).Formula α :=
  Relations.formula₂ (ltX n) (Term.var x) (Term.var y)

noncomputable def fSym (c : Sym) (x : α) : (LX n).Formula α :=
  Relations.formula₁ (symX n c) (Term.var x)

noncomputable def fEq (x y : α) : (LX n).Formula α :=
  Term.equal (Term.var x) (Term.var y)

noncomputable def fPlus (k : Fin n) (x y z : α) : (LX n).Formula α :=
  Relations.formula (bv3 k .plus rfl) ![Term.var x, Term.var y, Term.var z]

noncomputable def fIx (k : Fin n) (x y : α) : (LX n).Formula α :=
  Relations.formula₂ (bv2 k .ix rfl) (Term.var x) (Term.var y)

noncomputable def fVal (k : Fin n) (q x y : α) : (LX n).Formula α :=
  Relations.formula (bv3 k .val rfl) ![Term.var q, Term.var x, Term.var y]

noncomputable def fPiece (k : Fin n) (q x y : α) : (LX n).Formula α :=
  Relations.formula (bv3 k .piece rfl) ![Term.var q, Term.var x, Term.var y]

noncomputable def fAnc (k : Fin n) (x : α) : (LX n).Formula α :=
  Relations.formula₁ (bv1 k .anc rfl) (Term.var x)

/-- A finite disjunction. -/
noncomputable def bigOr : List ((LX n).Formula α) → (LX n).Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ bigOr l

/-- A finite conjunction. -/
noncomputable def bigAnd : List ((LX n).Formula α) → (LX n).Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ bigAnd l

/-- The position carries a letter satisfying `p`. -/
noncomputable def fSymIn (p : Sym → Bool) (x : α) : (LX n).Formula α :=
  bigOr ((allSyms.filter p).map fun c => fSym c x)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fLt (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fLt x y) v ↔ RelMap (L := Spec.L) ltR ![v x, v y] := by
  unfold fLt
  rw [@Formula.realize_rel₂]
  rfl

@[simp, fo_rw] theorem realize_fSym (c : Sym) (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fSym c x) v ↔ RelMap (L := Spec.L) (symR c) ![v x] := by
  unfold fSym
  rw [@Formula.realize_rel₁]
  rfl

@[simp, fo_rw] theorem realize_fEq (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fEq x y) v ↔ v x = v y := by
  unfold fEq
  rw [@Formula.realize_equal]
  rfl

@[simp, fo_rw] theorem realize_fPlus (k : Fin n) (x y z : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fPlus k x y z) v ↔ ρs k .plus ![v x, v y, v z] := by
  unfold fPlus
  rw [@Formula.realize_rel]
  apply iff_of_eq
  change ρs k BV.plus _ = _
  congr 1
  ext i; fin_cases i <;> rfl

@[simp, fo_rw] theorem realize_fIx (k : Fin n) (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fIx k x y) v ↔ ρs k .ix ![v x, v y] := by
  unfold fIx
  rw [@Formula.realize_rel₂]
  apply iff_of_eq
  change ρs k BV.ix _ = _
  congr 1

@[simp, fo_rw] theorem realize_fVal (k : Fin n) (q x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fVal k q x y) v ↔ ρs k .val ![v q, v x, v y] := by
  unfold fVal
  rw [@Formula.realize_rel]
  apply iff_of_eq
  change ρs k BV.val _ = _
  congr 1
  ext i; fin_cases i <;> rfl

@[simp, fo_rw] theorem realize_fPiece (k : Fin n) (q x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fPiece k q x y) v ↔ ρs k .piece ![v q, v x, v y] := by
  unfold fPiece
  rw [@Formula.realize_rel]
  apply iff_of_eq
  change ρs k BV.piece _ = _
  congr 1
  ext i; fin_cases i <;> rfl

@[simp, fo_rw] theorem realize_fAnc (k : Fin n) (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fAnc k x) v ↔ ρs k .anc ![v x] := by
  unfold fAnc
  rw [@Formula.realize_rel₁]
  apply iff_of_eq
  change ρs k BV.anc _ = _
  congr 1

@[simp, fo_rw] theorem realize_bigOr (l : List ((LX n).Formula α)) :
    @Formula.Realize (LX n) A (strX ρs) α (bigOr l) v ↔
      ∃ φ ∈ l, @Formula.Realize (LX n) A (strX ρs) α φ v := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih => simp [bigOr, ih]

@[simp, fo_rw] theorem realize_bigAnd (l : List ((LX n).Formula α)) :
    @Formula.Realize (LX n) A (strX ρs) α (bigAnd l) v ↔
      ∀ φ ∈ l, @Formula.Realize (LX n) A (strX ρs) α φ v := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih => simp [bigAnd, ih]

@[simp, fo_rw] theorem realize_fSymIn (p : Sym → Bool) (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fSymIn p x) v ↔
      ∃ c, p c = true ∧ RelMap (L := Spec.L) (symR c) ![v x] := by
  unfold fSymIn
  rw [realize_bigOr]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨φ, ⟨c, ⟨-, hc⟩, rfl⟩, h⟩
    exact ⟨c, hc, (realize_fSym ρs v c x).mp h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨_, ⟨c, ⟨mem_allSyms c, hc⟩, rfl⟩, (realize_fSym ρs v c x).mpr h⟩

end Atoms

theorem fin_cons_two {α : Type} {n : ℕ} (a b c : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (n + 3) → α) 2 = c := rfl

theorem fin_cons_three {α : Type} {n : ℕ} (a b c d : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f))) : Fin (n + 4) → α) 3 = d := rfl

theorem fin_cons_four {α : Type} {n : ℕ} (a b c d g : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons g f)))) : Fin (n + 5) → α) 4 = g :=
  rfl

theorem fin_cons_five {α : Type} {n : ℕ} (a b c d g h : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons g (Fin.cons h f))))) :
      Fin (n + 6) → α) 5 = h := rfl

/-- The simp set turning a realized `fo%` formula into a statement about the structure. -/
macro "fo_simp" : tactic => `(tactic| simp only [fo_rw, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
  Formula.realize_imp, Formula.realize_iff, Formula.realize_top, Formula.realize_bot,
  Formula.realize_equal, Term.realize_var, Fin.exists_fin_succ_pi, Fin.forall_fin_succ_pi,
  Sum.elim_inr, Sum.elim_inl, Fin.cons_zero, Fin.cons_one, fin_cons_two, fin_cons_three,
  fin_cons_four, fin_cons_five, Fin.exists_fin_zero_pi, Fin.forall_fin_zero_pi])

/-- `fo_simp` at a hypothesis. -/
macro "fo_simp" " at " h:ident : tactic => `(tactic| simp only [fo_rw, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
  Formula.realize_imp, Formula.realize_iff, Formula.realize_top, Formula.realize_bot,
  Formula.realize_equal, Term.realize_var, Fin.exists_fin_succ_pi, Fin.forall_fin_succ_pi,
  Sum.elim_inr, Sum.elim_inl, Fin.cons_zero, Fin.cons_one, fin_cons_two, fin_cons_three,
  fin_cons_four, fin_cons_five, Fin.exists_fin_zero_pi, Fin.forall_fin_zero_pi] at $h:ident)

end FCD
