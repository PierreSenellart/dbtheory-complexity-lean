import Proof.Canon
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax

/-!
# The universal second-order sentence

The kernel of the `Π₁` definition of `wellFormed ⊓ problem`: four universally quantified
relation variables (`cnt`, `tr`, `ord`, `gm`) and a first-order kernel whose meaning is
`CcqProof.KSem`.
-/

set_option linter.unusedSectionVars false

namespace CcqProof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The universal block: the counter, the chains, their order and the guessed map. -/
fo_block ccqBlock over Language.ccqSat cs into ccqSOLang with ck where
  /-- `cnt p q`: bit `q` of `rank p + 1`. -/
  cnt : 2
  /-- `tr x s y t`: the slots are identified. -/
  tr : 4
  /-- `ord`: a strict order on pairs of slots. -/
  ord : 8
  /-- `gm x y`: the atom `x` of a negated conjunction goes to the atom `y`. -/
  gm : 2

noncomputable section Builders

variable {α : Type}

/-- An atom of the kernel vocabulary on variables. -/
def atomF {n : ℕ} (R : ccqSOLang.Relations n) (xs : Fin n → α) : ccqSOLang.Formula α :=
  Relations.formula R fun i => Term.var (xs i)

def kPosn (x : α) : ccqSOLang.Formula α := atomF ckPosnSym ![x]
def kLe (x y : α) : ccqSOLang.Formula α := atomF ckLeSym ![x, y]
def kSch (x : α) : ccqSOLang.Formula α := atomF ckSchSym ![x]
def kAns (x : α) : ccqSOLang.Formula α := atomF ckAnsSym ![x]
def kPAtom (x : α) : ccqSOLang.Formula α := atomF ckPatomSym ![x]
def kInBlk (x b : α) : ccqSOLang.Formula α := atomF ckInBlkSym ![x, b]
def kBlk (x : α) : ccqSOLang.Formula α := atomF ckBlkSym ![x]
def kEqp (x : α) : ccqSOLang.Formula α := atomF ckEqpSym ![x]
def kNeqp (x : α) : ccqSOLang.Formula α := atomF ckNeqpSym ![x]
def kBit (x p : α) : ccqSOLang.Formula α := atomF ckBitSym ![x, p]
def kABit (x p : α) : ccqSOLang.Formula α := atomF ckAbitSym ![x, p]
def kHasArg (x s : α) : ccqSOLang.Formula α := atomF ckHasArgSym ![x, s]
def kArgVar (x s : α) : ccqSOLang.Formula α := atomF ckArgVarSym ![x, s]
def kArgBit (x s p : α) : ccqSOLang.Formula α := atomF ckArgBitSym ![x, s, p]
def kCnt (p q : α) : ccqSOLang.Formula α := atomF ckCntSym ![p, q]
def kTr (x s y t : α) : ccqSOLang.Formula α := atomF ckTrSym ![x, s, y, t]
def kOrd (a1 a2 a3 a4 b1 b2 b3 b4 : α) : ccqSOLang.Formula α :=
  atomF ckOrdSym ![a1, a2, a3, a4, b1, b2, b3, b4]
def kGm (x y : α) : ccqSOLang.Formula α := atomF ckGmSym ![x, y]

def kSameTerm (x s y t : α) : ccqSOLang.Formula α :=
  fo%[x, s, y, t] (kArgVar⟨x, s⟩ ↔ kArgVar⟨y, t⟩) ∧ ∀ p, (kArgBit⟨x, s, p⟩ ↔ kArgBit⟨y, t, p⟩)
def kSameName (x y : α) : ccqSOLang.Formula α :=
  fo%[x, y] ∀ p, (kBit⟨x, p⟩ ↔ kBit⟨y, p⟩)
def kSameArity (x y : α) : ccqSOLang.Formula α :=
  fo%[x, y] ∀ p, (kABit⟨x, p⟩ ↔ kABit⟨y, p⟩)
def kPosOcc (y t : α) : ccqSOLang.Formula α :=
  fo%[y, t] (kPAtom⟨y⟩ ∨ kEqp⟨y⟩) ∧ kHasArg⟨y, t⟩ ∧ kArgVar⟨y, t⟩
def kPVarT (x s : α) : ccqSOLang.Formula α :=
  fo%[x, s] ∃ y, ∃ t, kPosOcc⟨y, t⟩ ∧ kSameTerm⟨x, s, y, t⟩
def kBaseRel (x s y t : α) : ccqSOLang.Formula α :=
  fo%[x, s, y, t] kSameTerm⟨x, s, y, t⟩ ∨ (x ≐ y ∧ kEqp⟨x⟩ ∧ ¬ s ≐ t)
def kMinPos (p : α) : ccqSOLang.Formula α :=
  fo%[p] kPosn⟨p⟩ ∧ ∀ q, kPosn⟨q⟩ → kLe⟨p, q⟩
def kSuccPos (p q : α) : ccqSOLang.Formula α :=
  fo%[p, q] kPosn⟨p⟩ ∧ kPosn⟨q⟩ ∧ kLe⟨p, q⟩ ∧ ¬ p ≐ q ∧
    ∀ r, kPosn⟨r⟩ → kLe⟨p, r⟩ → kLe⟨r, q⟩ → (r ≐ p ∨ r ≐ q)
def kCntOK : ccqSOLang.Formula α :=
  fo% (∀ p, ∀ q, kMinPos⟨p⟩ → kPosn⟨q⟩ → (kCnt⟨p, q⟩ ↔ q ≐ p)) ∧
    (∀ p, ∀ p', ∀ q, kSuccPos⟨p, p'⟩ → kPosn⟨q⟩ →
      (kCnt⟨p', q⟩ ↔ (kCnt⟨p, q⟩ ↔ ¬ ∀ r, kPosn⟨r⟩ → kLe⟨r, q⟩ → ¬ r ≐ q → kCnt⟨p, r⟩)))
def kArityOK (y x : α) : ccqSOLang.Formula α :=
  fo%[y, x] ((∀ s, ¬ kHasArg⟨x, s⟩) ∧ ∀ q, ¬ kABit⟨y, q⟩) ∨
    ∃ s, kHasArg⟨x, s⟩ ∧ (∀ t, kHasArg⟨x, t⟩ → kLe⟨t, s⟩) ∧
      ∀ q, kPosn⟨q⟩ → (kABit⟨y, q⟩ ↔ kCnt⟨s, q⟩)
def kInstWF : ccqSOLang.Formula α :=
  fo% (∀ x, kSch⟨x⟩ → ∃ q, kABit⟨x, q⟩) ∧
    (∀ x, ∀ y, kSch⟨x⟩ → kSch⟨y⟩ → kSameName⟨x, y⟩ → kSameArity⟨x, y⟩) ∧
    (∀ x, kPAtom⟨x⟩ → ∃ y, kSch⟨y⟩ ∧ kSameName⟨x, y⟩ ∧ kArityOK⟨y, x⟩) ∧
    (∀ x, ∀ b, kInBlk⟨x, b⟩ → ∃ y, kSch⟨y⟩ ∧ kSameName⟨x, y⟩ ∧ kArityOK⟨y, x⟩) ∧
    (∃ x, kPAtom⟨x⟩) ∧
    (∀ x, kAns⟨x⟩ → ∃ y, ∃ t, kPosOcc⟨y, t⟩ ∧ ∀ p, (kBit⟨x, p⟩ ↔ kArgBit⟨y, t, p⟩)) ∧
    (∀ x, ∀ s, kNeqp⟨x⟩ → kArgVar⟨x, s⟩ → kPVarT⟨x, s⟩) ∧
    (∀ b, kBlk⟨b⟩ → ∃ x, kInBlk⟨x, b⟩)
def kJustified : ccqSOLang.Formula α :=
  fo% (∀ x, ∀ s, ∀ y, ∀ t, kTr⟨x, s, y, t⟩ → kHasArg⟨x, s⟩ ∧ kHasArg⟨y, t⟩ ∧
      (kBaseRel⟨x, s, y, t⟩ ∨ ∃ z, ∃ u, kTr⟨x, s, z, u⟩ ∧ kTr⟨z, u, y, t⟩ ∧
        kOrd⟨x, s, z, u, x, s, y, t⟩ ∧ kOrd⟨z, u, y, t, x, s, y, t⟩)) ∧
    (∀ a1, ∀ a2, ∀ a3, ∀ a4, ∀ b1, ∀ b2, ∀ b3, ∀ b4, ∀ c1, ∀ c2, ∀ c3, ∀ c4,
      kOrd⟨a1, a2, a3, a4, b1, b2, b3, b4⟩ → kOrd⟨b1, b2, b3, b4, c1, c2, c3, c4⟩ →
        kOrd⟨a1, a2, a3, a4, c1, c2, c3, c4⟩) ∧
    (∀ a1, ∀ a2, ∀ a3, ∀ a4, ¬ kOrd⟨a1, a2, a3, a4, a1, a2, a3, a4⟩)
def kC1 : ccqSOLang.Formula α :=
  fo% ∀ x, ∀ s, ∀ y, ∀ t, kTr⟨x, s, y, t⟩ → ¬ kArgVar⟨x, s⟩ → ¬ kArgVar⟨y, t⟩ →
    kSameTerm⟨x, s, y, t⟩
def kC2 : ccqSOLang.Formula α :=
  fo% ∀ x, ∀ s, ∀ t, kNeqp⟨x⟩ → kHasArg⟨x, s⟩ → kHasArg⟨x, t⟩ → ¬ s ≐ t → ¬ kTr⟨x, s, x, t⟩
def kValidB (b : α) : ccqSOLang.Formula α :=
  fo%[b] (∀ x, kInBlk⟨x, b⟩ → ∃ y, kGm⟨x, y⟩) ∧
    (∀ x, ∀ y, kInBlk⟨x, b⟩ → kGm⟨x, y⟩ → kPAtom⟨y⟩ ∧ kSameName⟨x, y⟩ ∧
      (∀ s, (kHasArg⟨x, s⟩ ↔ kHasArg⟨y, s⟩)) ∧
      ∀ s, kHasArg⟨x, s⟩ → (¬ kArgVar⟨x, s⟩ ∨ kPVarT⟨x, s⟩) → kTr⟨x, s, y, s⟩) ∧
    (∀ x, ∀ y, ∀ x', ∀ y', ∀ s, ∀ s', kInBlk⟨x, b⟩ → kInBlk⟨x', b⟩ → kGm⟨x, y⟩ →
      kGm⟨x', y'⟩ → kHasArg⟨x, s⟩ → kHasArg⟨x', s'⟩ → kArgVar⟨x, s⟩ → ¬ kPVarT⟨x, s⟩ →
        kSameTerm⟨x, s, x', s'⟩ → kTr⟨y, s, y', s'⟩)
def kKernel : ccqSOLang.Formula α :=
  fo% (!kCntOK → !kInstWF) ∧ (!kJustified → !kC1 ∧ !kC2 ∧ ∀ b, kBlk⟨b⟩ → ¬ kValidB⟨b⟩)

end Builders

section Realize

variable {A : Type} [L.Structure A] [ccqBlock.lang.Structure A] {α : Type} {v : α → A}

/-- The relation variables, read off the structure. -/
def RCnt (p q : A) : Prop := RelMap ckCntRel ![p, q]
def RT (x s y t : A) : Prop := RelMap ckTrRel ![x, s, y, t]
def ROrd (a1 a2 a3 a4 b1 b2 b3 b4 : A) : Prop :=
  RelMap ckOrdRel ![a1, a2, a3, a4, b1, b2, b3, b4]
def RG (x y : A) : Prop := RelMap ckGmRel ![x, y]

theorem realize_atomF {n : ℕ} (R : ccqSOLang.Relations n) (xs : Fin n → α) :
    (atomF R xs).Realize v ↔ RelMap R fun i => v (xs i) := by
  simp [atomF, Formula.realize_rel]

theorem vec1 (x : α) : (fun i => v (![x] i)) = ![v x] := by
  funext i; fin_cases i; rfl
theorem vec2 (x y : α) : (fun i => v (![x, y] i)) = ![v x, v y] := by
  funext i; fin_cases i <;> rfl
theorem vec3 (x y z : α) : (fun i => v (![x, y, z] i)) = ![v x, v y, v z] := by
  funext i; fin_cases i <;> rfl
theorem vec4 (x y z u : α) : (fun i => v (![x, y, z, u] i)) = ![v x, v y, v z, v u] := by
  funext i; fin_cases i <;> rfl
theorem vec8 (a1 a2 a3 a4 b1 b2 b3 b4 : α) :
    (fun i => v (![a1, a2, a3, a4, b1, b2, b3, b4] i)) =
      ![v a1, v a2, v a3, v a4, v b1, v b2, v b3, v b4] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem realize_kPosn (x : α) : (kPosn x).Realize v ↔ Posn (v x) := by
  rw [kPosn, realize_atomF, vec1]; rfl
@[simp] theorem realize_kLe (x y : α) : (kLe x y).Realize v ↔ Le (v x) (v y) := by
  rw [kLe, realize_atomF, vec2]; rfl
@[simp] theorem realize_kSch (x : α) : (kSch x).Realize v ↔ Sch (v x) := by
  rw [kSch, realize_atomF, vec1]; rfl
@[simp] theorem realize_kAns (x : α) : (kAns x).Realize v ↔ Ans (v x) := by
  rw [kAns, realize_atomF, vec1]; rfl
@[simp] theorem realize_kPAtom (x : α) : (kPAtom x).Realize v ↔ PAtom (v x) := by
  rw [kPAtom, realize_atomF, vec1]; rfl
@[simp] theorem realize_kInBlk (x b : α) : (kInBlk x b).Realize v ↔ InBlk (v x) (v b) := by
  rw [kInBlk, realize_atomF, vec2]; rfl
@[simp] theorem realize_kBlk (x : α) : (kBlk x).Realize v ↔ Blk (v x) := by
  rw [kBlk, realize_atomF, vec1]; rfl
@[simp] theorem realize_kEqp (x : α) : (kEqp x).Realize v ↔ Eqp (v x) := by
  rw [kEqp, realize_atomF, vec1]; rfl
@[simp] theorem realize_kNeqp (x : α) : (kNeqp x).Realize v ↔ Neqp (v x) := by
  rw [kNeqp, realize_atomF, vec1]; rfl
@[simp] theorem realize_kBit (x p : α) : (kBit x p).Realize v ↔ Bit (v x) (v p) := by
  rw [kBit, realize_atomF, vec2]; rfl
@[simp] theorem realize_kABit (x p : α) : (kABit x p).Realize v ↔ ABit (v x) (v p) := by
  rw [kABit, realize_atomF, vec2]; rfl
@[simp] theorem realize_kHasArg (x s : α) : (kHasArg x s).Realize v ↔ HasArg (v x) (v s) := by
  rw [kHasArg, realize_atomF, vec2]; rfl
@[simp] theorem realize_kArgVar (x s : α) : (kArgVar x s).Realize v ↔ ArgVar (v x) (v s) := by
  rw [kArgVar, realize_atomF, vec2]; rfl
@[simp] theorem realize_kArgBit (x s p : α) :
    (kArgBit x s p).Realize v ↔ ArgBit (v x) (v s) (v p) := by
  rw [kArgBit, realize_atomF, vec3]; rfl
@[simp] theorem realize_kCnt (p q : α) : (kCnt p q).Realize v ↔ RCnt (v p) (v q) := by
  rw [kCnt, realize_atomF, vec2]; rfl
@[simp] theorem realize_kTr (x s y t : α) :
    (kTr x s y t).Realize v ↔ RT (v x) (v s) (v y) (v t) := by
  rw [kTr, realize_atomF, vec4]; rfl
@[simp] theorem realize_kOrd (a1 a2 a3 a4 b1 b2 b3 b4 : α) :
    (kOrd a1 a2 a3 a4 b1 b2 b3 b4).Realize v ↔
      ROrd (v a1) (v a2) (v a3) (v a4) (v b1) (v b2) (v b3) (v b4) := by
  rw [kOrd, realize_atomF, vec8]; rfl
@[simp] theorem realize_kGm (x y : α) : (kGm x y).Realize v ↔ RG (v x) (v y) := by
  rw [kGm, realize_atomF, vec2]; rfl

omit [L.Structure A] [ccqBlock.lang.Structure A] in
@[simp] theorem realize_iAlls1 {M : Type} [ccqSOLang.Structure M] {w : α → M}
    (φ : ccqSOLang.Formula (α ⊕ Fin 1)) :
    (Formula.iAlls (Fin 1) φ).Realize w ↔ ∀ a : M, φ.Realize (Sum.elim w ![a]) := by
  rw [Formula.realize_iAlls]
  constructor
  · intro h a
    exact h ![a]
  · intro h i
    have : i = ![i 0] := by funext j; fin_cases j; rfl
    rw [this]
    exact h (i 0)

omit [L.Structure A] [ccqBlock.lang.Structure A] in
@[simp] theorem realize_iExs1 {M : Type} [ccqSOLang.Structure M] {w : α → M}
    (φ : ccqSOLang.Formula (α ⊕ Fin 1)) :
    (Formula.iExs (Fin 1) φ).Realize w ↔ ∃ a : M, φ.Realize (Sum.elim w ![a]) := by
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, h⟩
    have : i = ![i 0] := by funext j; fin_cases j; rfl
    rw [this] at h
    exact ⟨i 0, h⟩
  · rintro ⟨a, h⟩
    exact ⟨![a], h⟩

@[simp] theorem realize_kSameTerm (x s y t : α) :
    (kSameTerm x s y t).Realize v ↔ SameTerm (v x) (v s) (v y) (v t) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kSameTerm, SameTerm]

@[simp] theorem realize_kSameName (x y : α) :
    (kSameName x y).Realize v ↔ SameName (v x) (v y) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kSameName, SameName]

@[simp] theorem realize_kSameArity (x y : α) :
    (kSameArity x y).Realize v ↔ SameArity (v x) (v y) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kSameArity, SameArity]

@[simp] theorem realize_kPosOcc (y t : α) :
    (kPosOcc y t).Realize v ↔ PosOcc (v y) (v t) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kPosOcc, PosOcc]

@[simp] theorem realize_kPVarT (x s : α) :
    (kPVarT x s).Realize v ↔ PVarT (v x) (v s) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kPVarT, PVarT]

@[simp] theorem realize_kBaseRel (x s y t : α) :
    (kBaseRel x s y t).Realize v ↔ BaseRel (v x) (v s) (v y) (v t) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kBaseRel, BaseRel]

@[simp] theorem realize_kMinPos (p : α) :
    (kMinPos p).Realize v ↔ MinPos Le Posn (v p) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kMinPos, MinPos]

@[simp] theorem realize_kSuccPos (p q : α) :
    (kSuccPos p q).Realize v ↔ SuccPos Le Posn (v p) (v q) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kSuccPos, SuccPos]

@[simp] theorem realize_kCntOK : (kCntOK (α := α)).Realize v ↔ CntOK (RCnt (A := A)) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kCntOK, CntOK]

@[simp] theorem realize_kArityOK (y x : α) :
    (kArityOK y x).Realize v ↔ ArityOK RCnt (v y) (v x) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kArityOK, ArityOK]

@[simp] theorem realize_kInstWF : (kInstWF (α := α)).Realize v ↔ InstWFS (RCnt (A := A)) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kInstWF, InstWFS]

@[simp] theorem realize_kJustified :
    (kJustified (α := α)).Realize v ↔ Justified (RT (A := A)) ROrd := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kJustified, Justified]

@[simp] theorem realize_kC1 : (kC1 (α := α)).Realize v ↔ C1T (RT (A := A)) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kC1, C1T]

@[simp] theorem realize_kC2 : (kC2 (α := α)).Realize v ↔ C2T (RT (A := A)) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kC2, C2T]

@[simp] theorem realize_kValidB (b : α) :
    (kValidB b).Realize v ↔ ValidB (v b) RG (RT (A := A)) := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kValidB, ValidB]

theorem realize_kKernel :
    (kKernel (α := α)).Realize v ↔ KSem (RCnt (A := A)) RT ROrd RG := by
  simp [-Formula.realize_iAlls, -Formula.realize_iExs, kKernel, KSem]

end Realize

end CcqProof
