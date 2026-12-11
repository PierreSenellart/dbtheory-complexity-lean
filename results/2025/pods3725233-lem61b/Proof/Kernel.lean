import Proof.Sem

/-!
# The first-order kernel of the `Σ₁` definition

The existential block guesses the set `V`, the remainders `R`, carries `C` and digits `Q`
of the long divisions, and the running totals `T` with their carries `D`. The kernel is
the conjunction of seventeen first-order clauses; each is realized by `simp` through the
realizations of the gadget formulas.
-/

namespace DCProof

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The existential block: the set `V`, then the long divisions and the running totals. -/
fo_block dcGuessBlock over Spec.L dc into dcSOLang with k where
  /-- The chosen set `V` of variables. -/
  vv : 1
  /-- `rr a x y p`: bit `p` of the remainder of entry `a` after step `(x, y)`. -/
  rr : 4
  /-- `cc a x y p`: carry at `p` of the addition checking step `(x, y)` of entry `a`. -/
  cc : 4
  /-- `qq a x y`: the digit of entry `a` at step `(x, y)`. -/
  qq : 3
  /-- `tt a x y`: bit `(x, y)` of the running total at entry `a`. -/
  tt : 3
  /-- `dd a x y`: carry at `(x, y)` of the addition at entry `a`. -/
  dd : 3

/-! ### Reading the symbols in a structure of the kernel's vocabulary -/

section Preds

variable {M : Type} [dcSOLang.Structure M]

/-- `x` is a variable. -/
def KVar (x : M) : Prop := RelMap kVarSym ![x]
/-- `x` is an entry. -/
def KEnt (x : M) : Prop := RelMap kEntrySym ![x]
/-- `x` is a bit position. -/
def KPos (x : M) : Prop := RelMap kPosnSym ![x]
/-- The order. -/
def KLe (x y : M) : Prop := RelMap kLeSym ![x, y]
/-- `inX`. -/
def KInX (x y : M) : Prop := RelMap kInXSym ![x, y]
/-- `inY`. -/
def KInY (x y : M) : Prop := RelMap kInYSym ![x, y]
/-- `bitC`. -/
def KBitC (x y : M) : Prop := RelMap kBitCSym ![x, y]
/-- `bitN`. -/
def KBitN (x y : M) : Prop := RelMap kBitNSym ![x, y]
/-- `bitD`. -/
def KBitD (x y : M) : Prop := RelMap kBitDSym ![x, y]
/-- The guessed set `V`. -/
def KV (x : M) : Prop := RelMap kVvSym ![x]
/-- The guessed remainders. -/
def KR (a x y p : M) : Prop := RelMap kRrSym ![a, x, y, p]
/-- The guessed carries of the long divisions. -/
def KC (a x y p : M) : Prop := RelMap kCcSym ![a, x, y, p]
/-- The guessed digits. -/
def KQ (a x y : M) : Prop := RelMap kQqSym ![a, x, y]
/-- The guessed running totals. -/
def KT (a x y : M) : Prop := RelMap kTtSym ![a, x, y]
/-- The guessed carries of the running totals. -/
def KD (a x y : M) : Prop := RelMap kDdSym ![a, x, y]

/-- The order of the steps. -/
def KSL : M × M → M × M → Prop := lexRel KLe KLe

/-- The cut entries. -/
def KCut (a : M) : Prop :=
  KEnt a ∧ (∀ v, KVar v → KInX a v → KV v) ∧ ¬ ∀ v, KVar v → KInY a v → KV v

/-- The remainder entering a step. -/
def KRp (a : M) : M × M → M → Prop :=
  prevRem KSL (KBitN a) (fun s p => KR a s.1 s.2 p)

/-- The running total before an entry. -/
def KPrevT (a : M) : M × M → Prop :=
  prevTot KLe KEnt (fun a s => KT a s.1 s.2) a

end Preds

/-! ### Atoms -/

section Atoms

variable {α : Type} {M : Type} [dcSOLang.Structure M]

def varF (x : α) : dcSOLang.Formula α := Relations.formula₁ kVarSym (Term.var x)
def entF (x : α) : dcSOLang.Formula α := Relations.formula₁ kEntrySym (Term.var x)
def posF (x : α) : dcSOLang.Formula α := Relations.formula₁ kPosnSym (Term.var x)
def leF (x y : α) : dcSOLang.Formula α := Relations.formula₂ kLeSym (Term.var x) (Term.var y)
def inXF (x y : α) : dcSOLang.Formula α := Relations.formula₂ kInXSym (Term.var x) (Term.var y)
def inYF (x y : α) : dcSOLang.Formula α := Relations.formula₂ kInYSym (Term.var x) (Term.var y)
def bitCF (x y : α) : dcSOLang.Formula α :=
  Relations.formula₂ kBitCSym (Term.var x) (Term.var y)
def bitNF (x y : α) : dcSOLang.Formula α :=
  Relations.formula₂ kBitNSym (Term.var x) (Term.var y)
def bitDF (x y : α) : dcSOLang.Formula α :=
  Relations.formula₂ kBitDSym (Term.var x) (Term.var y)
def eqF (x y : α) : dcSOLang.Formula α := Term.equal (Term.var x) (Term.var y)
def vF (x : α) : dcSOLang.Formula α := Relations.formula₁ kVvSym (Term.var x)
def rF (a x y p : α) : dcSOLang.Formula α :=
  Relations.formula kRrSym ![Term.var a, Term.var x, Term.var y, Term.var p]
def cF (a x y p : α) : dcSOLang.Formula α :=
  Relations.formula kCcSym ![Term.var a, Term.var x, Term.var y, Term.var p]
def qF (a x y : α) : dcSOLang.Formula α :=
  Relations.formula kQqSym ![Term.var a, Term.var x, Term.var y]
def tF (a x y : α) : dcSOLang.Formula α :=
  Relations.formula kTtSym ![Term.var a, Term.var x, Term.var y]
def dF (a x y : α) : dcSOLang.Formula α :=
  Relations.formula kDdSym ![Term.var a, Term.var x, Term.var y]

/-- Exclusive or of three formulas. -/
def xor3F (φ ψ χ : dcSOLang.Formula α) : dcSOLang.Formula α := φ.iff (ψ.iff χ)
/-- Majority of three formulas. -/
def maj3F (φ ψ χ : dcSOLang.Formula α) : dcSOLang.Formula α := (φ ⊓ ψ) ⊔ ((φ ⊓ χ) ⊔ (ψ ⊓ χ))

@[simp] theorem realize_varF (x : α) (v : α → M) : (varF x).Realize v ↔ KVar (v x) := by
  simp [varF, KVar]
@[simp] theorem realize_entF (x : α) (v : α → M) : (entF x).Realize v ↔ KEnt (v x) := by
  simp [entF, KEnt]
@[simp] theorem realize_posF (x : α) (v : α → M) : (posF x).Realize v ↔ KPos (v x) := by
  simp [posF, KPos]
@[simp] theorem realize_leF (x y : α) (v : α → M) : (leF x y).Realize v ↔ KLe (v x) (v y) := by
  simp [leF, KLe]
@[simp] theorem realize_inXF (x y : α) (v : α → M) :
    (inXF x y).Realize v ↔ KInX (v x) (v y) := by
  simp [inXF, KInX]
@[simp] theorem realize_inYF (x y : α) (v : α → M) :
    (inYF x y).Realize v ↔ KInY (v x) (v y) := by
  simp [inYF, KInY]
@[simp] theorem realize_bitCF (x y : α) (v : α → M) :
    (bitCF x y).Realize v ↔ KBitC (v x) (v y) := by
  simp [bitCF, KBitC]
@[simp] theorem realize_bitNF (x y : α) (v : α → M) :
    (bitNF x y).Realize v ↔ KBitN (v x) (v y) := by
  simp [bitNF, KBitN]
@[simp] theorem realize_bitDF (x y : α) (v : α → M) :
    (bitDF x y).Realize v ↔ KBitD (v x) (v y) := by
  simp [bitDF, KBitD]
@[simp] theorem realize_eqF (x y : α) (v : α → M) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]
@[simp] theorem realize_vF (x : α) (v : α → M) : (vF x).Realize v ↔ KV (v x) := by
  simp [vF, KV]
@[simp] theorem realize_rF (a x y p : α) (v : α → M) :
    (rF a x y p).Realize v ↔ KR (v a) (v x) (v y) (v p) := by
  simp only [rF, KR, realize_rel₄, Term.realize_var]
@[simp] theorem realize_cF (a x y p : α) (v : α → M) :
    (cF a x y p).Realize v ↔ KC (v a) (v x) (v y) (v p) := by
  simp only [cF, KC, realize_rel₄, Term.realize_var]
@[simp] theorem realize_qF (a x y : α) (v : α → M) :
    (qF a x y).Realize v ↔ KQ (v a) (v x) (v y) := by
  simp only [qF, KQ, realize_rel₃, Term.realize_var]
@[simp] theorem realize_tF (a x y : α) (v : α → M) :
    (tF a x y).Realize v ↔ KT (v a) (v x) (v y) := by
  simp only [tF, KT, realize_rel₃, Term.realize_var]
@[simp] theorem realize_dF (a x y : α) (v : α → M) :
    (dF a x y).Realize v ↔ KD (v a) (v x) (v y) := by
  simp only [dF, KD, realize_rel₃, Term.realize_var]
@[simp] theorem realize_xor3F (φ ψ χ : dcSOLang.Formula α) (v : α → M) :
    (xor3F φ ψ χ).Realize v ↔ (φ.Realize v ↔ (ψ.Realize v ↔ χ.Realize v)) := by
  simp [xor3F]
@[simp] theorem realize_maj3F (φ ψ χ : dcSOLang.Formula α) (v : α → M) :
    (maj3F φ ψ χ).Realize v ↔ maj (φ.Realize v) (ψ.Realize v) (χ.Realize v) := by
  simp only [maj3F, maj, Formula.realize_sup, Formula.realize_inf]

end Atoms

/-! ### Gadgets -/

section Gadgets

variable {α : Type} {M : Type} [dcSOLang.Structure M]

noncomputable def slexF (x y x' y' : α) : dcSOLang.Formula α :=
  fo%[x, y, x', y'] (leF⟨x, x'⟩ ∧ ¬ eqF⟨x, x'⟩) ∨ (eqF⟨x, x'⟩ ∧ leF⟨y, y'⟩)

@[simp] theorem realize_slexF (x y x' y' : α) (v : α → M) :
    (slexF x y x' y').Realize v ↔ KSL (v x, v y) (v x', v y') := by
  simp [slexF, KSL, lexRel]

noncomputable def minStepF (x y : α) : dcSOLang.Formula α :=
  fo%[x, y] ∀ u w, slexF⟨x, y, u, w⟩

@[simp] theorem realize_minStepF (x y : α) (v : α → M) :
    (minStepF x y).Realize v ↔ MinPos KSL (fun _ => True) (v x, v y) := by
  simp [minStepF, MinPos, Fin.forall_fin_succ_pi, Prod.forall]

noncomputable def maxStepF (x y : α) : dcSOLang.Formula α :=
  fo%[x, y] ∀ u w, slexF⟨u, w, x, y⟩

@[simp] theorem realize_maxStepF (x y : α) (v : α → M) :
    (maxStepF x y).Realize v ↔ MaxPos KSL (fun _ => True) (v x, v y) := by
  simp [maxStepF, MaxPos, Fin.forall_fin_succ_pi, Prod.forall]

noncomputable def succStepF (x y x' y' : α) : dcSOLang.Formula α :=
  fo%[x, y, x', y'] slexF⟨x, y, x', y'⟩ ∧ ¬ (eqF⟨x, x'⟩ ∧ eqF⟨y, y'⟩) ∧
    ∀ u w, slexF⟨x, y, u, w⟩ → slexF⟨u, w, x', y'⟩ →
      (eqF⟨u, x⟩ ∧ eqF⟨w, y⟩) ∨ (eqF⟨u, x'⟩ ∧ eqF⟨w, y'⟩)

@[simp] theorem realize_succStepF (x y x' y' : α) (v : α → M) :
    (succStepF x y x' y').Realize v ↔
      SuccPos KSL (fun _ => True) (v x, v y) (v x', v y') := by
  simp [succStepF, SuccPos, Fin.forall_fin_succ_pi, Prod.forall]

noncomputable def minPosF (p : α) : dcSOLang.Formula α :=
  fo%[p] posF⟨p⟩ ∧ ∀ q, posF⟨q⟩ → leF⟨p, q⟩

@[simp] theorem realize_minPosF (p : α) (v : α → M) :
    (minPosF p).Realize v ↔ MinPos KLe KPos (v p) := by
  simp [minPosF, MinPos, Fin.forall_fin_succ_pi]

noncomputable def maxPosF (p : α) : dcSOLang.Formula α :=
  fo%[p] posF⟨p⟩ ∧ ∀ q, posF⟨q⟩ → leF⟨q, p⟩

@[simp] theorem realize_maxPosF (p : α) (v : α → M) :
    (maxPosF p).Realize v ↔ MaxPos KLe KPos (v p) := by
  simp [maxPosF, MaxPos, Fin.forall_fin_succ_pi]

noncomputable def succPosF (p q : α) : dcSOLang.Formula α :=
  fo%[p, q] posF⟨p⟩ ∧ posF⟨q⟩ ∧ leF⟨p, q⟩ ∧ ¬ eqF⟨p, q⟩ ∧
    ∀ r, posF⟨r⟩ → leF⟨p, r⟩ → leF⟨r, q⟩ → eqF⟨r, p⟩ ∨ eqF⟨r, q⟩

@[simp] theorem realize_succPosF (p q : α) (v : α → M) :
    (succPosF p q).Realize v ↔ SuccPos KLe KPos (v p) (v q) := by
  simp [succPosF, SuccPos, Fin.forall_fin_succ_pi]

noncomputable def succEntF (p q : α) : dcSOLang.Formula α :=
  fo%[p, q] entF⟨p⟩ ∧ entF⟨q⟩ ∧ leF⟨p, q⟩ ∧ ¬ eqF⟨p, q⟩ ∧
    ∀ r, entF⟨r⟩ → leF⟨p, r⟩ → leF⟨r, q⟩ → eqF⟨r, p⟩ ∨ eqF⟨r, q⟩

@[simp] theorem realize_succEntF (p q : α) (v : α → M) :
    (succEntF p q).Realize v ↔ SuccPos KLe KEnt (v p) (v q) := by
  simp [succEntF, SuccPos, Fin.forall_fin_succ_pi]

noncomputable def cutF (a : α) : dcSOLang.Formula α :=
  fo%[a] entF⟨a⟩ ∧ (∀ u, varF⟨u⟩ → inXF⟨a, u⟩ → vF⟨u⟩) ∧ ¬ (∀ u, varF⟨u⟩ → inYF⟨a, u⟩ → vF⟨u⟩)

@[simp] theorem realize_cutF (a : α) (v : α → M) : (cutF a).Realize v ↔ KCut (v a) := by
  simp only [cutF, KCut, Formula.realize_inf, Formula.realize_not, Formula.realize_iAlls,
    Formula.realize_imp, realize_entF, realize_varF, realize_inXF, realize_inYF, realize_vF,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  rfl

noncomputable def rpF (a x y p : α) : dcSOLang.Formula α :=
  fo%[a, x, y, p] (minStepF⟨x, y⟩ ∧ bitNF⟨a, p⟩) ∨ ∃ u w, succStepF⟨u, w, x, y⟩ ∧ rF⟨a, u, w, p⟩

@[simp] theorem realize_rpF (a x y p : α) (v : α → M) :
    (rpF a x y p).Realize v ↔ KRp (v a) (v x, v y) (v p) := by
  simp [rpF, KRp, prevRem, Fin.exists_fin_succ_pi, Prod.exists]

noncomputable def shF (a x y p : α) : dcSOLang.Formula α :=
  fo%[a, x, y, p] ∃ q, succPosF⟨q, p⟩ ∧ rpF⟨a, x, y, q⟩

@[simp] theorem realize_shF (a x y p : α) (v : α → M) :
    (shF a x y p).Realize v ↔ shiftUp KLe KPos (KRp (v a) (v x, v y)) (v p) := by
  simp [shF, shiftUp, Fin.exists_fin_succ_pi]

noncomputable def prevTF (a x y : α) : dcSOLang.Formula α :=
  fo%[a, x, y] ∃ b, succEntF⟨b, a⟩ ∧ tF⟨b, x, y⟩

@[simp] theorem realize_prevTF (a x y : α) (v : α → M) :
    (prevTF a x y).Realize v ↔ KPrevT (v a) (v x, v y) := by
  simp [prevTF, KPrevT, prevTot, Fin.exists_fin_succ_pi]

noncomputable def addF (a x y : α) : dcSOLang.Formula α :=
  fo%[a, x, y] cutF⟨a⟩ ∧ qF⟨a, x, y⟩

@[simp] theorem realize_addF (a x y : α) (v : α → M) :
    (addF a x y).Realize v ↔ KCut (v a) ∧ KQ (v a) (v x) (v y) := by
  simp [addF]

end Gadgets

/-! ### Reading tuples -/

section Cons

variable {M : Type}

@[simp] theorem fcons2 {n : ℕ} (a b c : M) (f : Fin n → M) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (n + 3) → M) 2 = c := by
  have : (2 : Fin (n + 3)) = Fin.succ (Fin.succ 0) := by
    apply Fin.ext; simp only [Fin.val_succ, Fin.val_zero]; norm_num [Fin.val_ofNat]
  rw [this]; rfl

@[simp] theorem fcons3 {n : ℕ} (a b c d : M) (f : Fin n → M) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f))) : Fin (n + 4) → M) 3 = d := by
  have : (3 : Fin (n + 4)) = Fin.succ (Fin.succ (Fin.succ 0)) := by
    apply Fin.ext; simp only [Fin.val_succ, Fin.val_zero]; norm_num [Fin.val_ofNat]
  rw [this]; rfl

@[simp] theorem fcons4 {n : ℕ} (a b c d e : M) (f : Fin n → M) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e f)))) : Fin (n + 5) → M) 4
      = e := by
  have : (4 : Fin (n + 5)) = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) := by
    apply Fin.ext; simp only [Fin.val_succ, Fin.val_zero]; norm_num [Fin.val_ofNat]
  rw [this]; rfl

end Cons

/-! ### The clauses -/

section Clauses

variable {M : Type} [dcSOLang.Structure M]

/-- Kernel clause K1. -/
noncomputable def K1c : dcSOLang.Sentence :=
  fo% ∀ a u, entF⟨a⟩ ∧ varF⟨u⟩ ∧ inXF⟨a, u⟩ → inYF⟨a, u⟩

/-- The meaning of clause K1. -/
def S1 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a u : M, KEnt a → KVar u → KInX a u → KInY a u

theorem realize_K1c : M ⊨ K1c ↔ S1 M := by
  simp [K1c, S1, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K2. -/
noncomputable def K2c : dcSOLang.Sentence :=
  fo% ∀ a, entF⟨a⟩ → ∃ p, posF⟨p⟩ ∧ bitCF⟨a, p⟩

/-- The meaning of clause K2. -/
def S2 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a : M, KEnt a → ∃ p, KPos p ∧ KBitC a p

theorem realize_K2c : M ⊨ K2c ↔ S2 M := by
  simp [K2c, S2, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K3. -/
noncomputable def K3c : dcSOLang.Sentence :=
  fo% ∀ a, entF⟨a⟩ → ∃ p, posF⟨p⟩ ∧ bitDF⟨a, p⟩

/-- The meaning of clause K3. -/
def S3 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a : M, KEnt a → ∃ p, KPos p ∧ KBitD a p

theorem realize_K3c : M ⊨ K3c ↔ S3 M := by
  simp [K3c, S3, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K4. -/
noncomputable def K4c : dcSOLang.Sentence :=
  fo% ∀ a b, entF⟨a⟩ ∧ entF⟨b⟩ ∧ (∀ u, varF⟨u⟩ → (inXF⟨a, u⟩ ↔ inXF⟨b, u⟩)) ∧
    (∀ u, varF⟨u⟩ → (inYF⟨a, u⟩ ↔ inYF⟨b, u⟩)) ∧
    (∀ p, posF⟨p⟩ → (bitCF⟨a, p⟩ ↔ bitCF⟨b, p⟩)) → eqF⟨a, b⟩

/-- The meaning of clause K4. -/
def S4 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a b : M, KEnt a → KEnt b → (∀ u, KVar u → (KInX a u ↔ KInX b u)) →
      (∀ u, KVar u → (KInY a u ↔ KInY b u)) → (∀ p, KPos p → (KBitC a p ↔ KBitC b p)) → a = b

theorem realize_K4c : M ⊨ K4c ↔ S4 M := by
  simp [K4c, S4, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K5. -/
noncomputable def K5c : dcSOLang.Sentence :=
  fo% ∀ u, vF⟨u⟩ → varF⟨u⟩

/-- The meaning of clause K5. -/
def S5 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ u : M, KV u → KVar u

theorem realize_K5c : M ⊨ K5c ↔ S5 M := by
  simp [K5c, S5, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K6. -/
noncomputable def K6c : dcSOLang.Sentence :=
  fo% ∃ u, varF⟨u⟩ ∧ ¬ vF⟨u⟩

/-- The meaning of clause K6. -/
def S6 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∃ u : M, KVar u ∧ ¬ KV u

theorem realize_K6c : M ⊨ K6c ↔ S6 M := by
  simp [K6c, S6, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K7. -/
noncomputable def K7c : dcSOLang.Sentence :=
  fo% ∀ a x y p, cutF⟨a⟩ ∧ qF⟨a, x, y⟩ ∧ posF⟨p⟩ →
    (shF⟨a, x, y, p⟩ ↔ xor3F⦃rF⟨a, x, y, p⟩, bitDF⟨a, p⟩, cF⟨a, x, y, p⟩⦄)

/-- The meaning of clause K7. -/
def S7 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y p : M, KCut a → KQ a x y → KPos p →
      (shiftUp KLe KPos (KRp a (x, y)) p ↔ (KR a x y p ↔ (KBitD a p ↔ KC a x y p)))

theorem realize_K7c : M ⊨ K7c ↔ S7 M := by
  simp [K7c, S7, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K8. -/
noncomputable def K8c : dcSOLang.Sentence :=
  fo% ∀ a x y p q, cutF⟨a⟩ ∧ qF⟨a, x, y⟩ ∧ succPosF⟨p, q⟩ →
    (cF⟨a, x, y, q⟩ ↔ maj3F⦃rF⟨a, x, y, p⟩, bitDF⟨a, p⟩, cF⟨a, x, y, p⟩⦄)

/-- The meaning of clause K8. -/
def S8 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y p q : M, KCut a → KQ a x y → SuccPos KLe KPos p q →
      (KC a x y q ↔ maj (KR a x y p) (KBitD a p) (KC a x y p))

theorem realize_K8c : M ⊨ K8c ↔ S8 M := by
  simp [K8c, S8, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K9. -/
noncomputable def K9c : dcSOLang.Sentence :=
  fo% ∀ a x y p, cutF⟨a⟩ ∧ qF⟨a, x, y⟩ ∧ minPosF⟨p⟩ → ¬ cF⟨a, x, y, p⟩

/-- The meaning of clause K9. -/
def S9 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y p : M, KCut a → KQ a x y → MinPos KLe KPos p → ¬ KC a x y p

theorem realize_K9c : M ⊨ K9c ↔ S9 M := by
  simp [K9c, S9, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K10. -/
noncomputable def K10c : dcSOLang.Sentence :=
  fo% ∀ a x y p, cutF⟨a⟩ ∧ qF⟨a, x, y⟩ ∧ maxPosF⟨p⟩ →
    (rpF⟨a, x, y, p⟩ ↔ maj3F⦃rF⟨a, x, y, p⟩, bitDF⟨a, p⟩, cF⟨a, x, y, p⟩⦄)

/-- The meaning of clause K10. -/
def S10 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y p : M, KCut a → KQ a x y → MaxPos KLe KPos p →
      (KRp a (x, y) p ↔ maj (KR a x y p) (KBitD a p) (KC a x y p))

theorem realize_K10c : M ⊨ K10c ↔ S10 M := by
  simp [K10c, S10, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K11. -/
noncomputable def K11c : dcSOLang.Sentence :=
  fo% ∀ a x y p, cutF⟨a⟩ ∧ ¬ qF⟨a, x, y⟩ ∧ posF⟨p⟩ → (rF⟨a, x, y, p⟩ ↔ shF⟨a, x, y, p⟩)

/-- The meaning of clause K11. -/
def S11 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y p : M, KCut a → ¬ KQ a x y → KPos p →
      (KR a x y p ↔ shiftUp KLe KPos (KRp a (x, y)) p)

theorem realize_K11c : M ⊨ K11c ↔ S11 M := by
  simp [K11c, S11, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K12. -/
noncomputable def K12c : dcSOLang.Sentence :=
  fo% ∀ a x y p, cutF⟨a⟩ ∧ ¬ qF⟨a, x, y⟩ ∧ maxPosF⟨p⟩ → ¬ rpF⟨a, x, y, p⟩

/-- The meaning of clause K12. -/
def S12 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y p : M, KCut a → ¬ KQ a x y → MaxPos KLe KPos p → ¬ KRp a (x, y) p

theorem realize_K12c : M ⊨ K12c ↔ S12 M := by
  simp [K12c, S12, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K13. -/
noncomputable def K13c : dcSOLang.Sentence :=
  fo% ∀ a x y, cutF⟨a⟩ → ∃ p, posF⟨p⟩ ∧ ¬ rF⟨a, x, y, p⟩ ∧ bitDF⟨a, p⟩ ∧
    ∀ q, posF⟨q⟩ → leF⟨p, q⟩ → ¬ eqF⟨q, p⟩ → (rF⟨a, x, y, q⟩ ↔ bitDF⟨a, q⟩)

/-- The meaning of clause K13. -/
def S13 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y : M, KCut a → ∃ p, KPos p ∧ ¬ KR a x y p ∧ KBitD a p ∧
      ∀ q, KPos q → KLe p q → q ≠ p → (KR a x y q ↔ KBitD a q)

theorem realize_K13c : M ⊨ K13c ↔ S13 M := by
  simp [K13c, S13, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K14. -/
noncomputable def K14c : dcSOLang.Sentence :=
  fo% ∀ a x y, entF⟨a⟩ →
    (tF⟨a, x, y⟩ ↔ xor3F⦃prevTF⟨a, x, y⟩, addF⟨a, x, y⟩, dF⟨a, x, y⟩⦄)

/-- The meaning of clause K14. -/
def S14 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y : M, KEnt a →
      (KT a x y ↔ (KPrevT a (x, y) ↔ ((KCut a ∧ KQ a x y) ↔ KD a x y)))

theorem realize_K14c : M ⊨ K14c ↔ S14 M := by
  simp [K14c, S14, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K15. -/
noncomputable def K15c : dcSOLang.Sentence :=
  fo% ∀ a x y x' y', entF⟨a⟩ ∧ succStepF⟨x', y', x, y⟩ →
    (dF⟨a, x', y'⟩ ↔ maj3F⦃prevTF⟨a, x, y⟩, addF⟨a, x, y⟩, dF⟨a, x, y⟩⦄)

/-- The meaning of clause K15. -/
def S15 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y x' y' : M, KEnt a → SuccPos KSL (fun _ => True) (x', y') (x, y) →
      (KD a x' y' ↔ maj (KPrevT a (x, y)) (KCut a ∧ KQ a x y) (KD a x y))

theorem realize_K15c : M ⊨ K15c ↔ S15 M := by
  simp [K15c, S15, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K16. -/
noncomputable def K16c : dcSOLang.Sentence :=
  fo% ∀ a x y, entF⟨a⟩ ∧ maxStepF⟨x, y⟩ → (dF⟨a, x, y⟩ ↔ cutF⟨a⟩)

/-- The meaning of clause K16. -/
def S16 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y : M, KEnt a → MaxPos KSL (fun _ => True) (x, y) → (KD a x y ↔ KCut a)

theorem realize_K16c : M ⊨ K16c ↔ S16 M := by
  simp [K16c, S16, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- Kernel clause K17. -/
noncomputable def K17c : dcSOLang.Sentence :=
  fo% ∀ a x y, entF⟨a⟩ ∧ minStepF⟨x, y⟩ →
    ¬ maj3F⦃prevTF⟨a, x, y⟩, addF⟨a, x, y⟩, dF⟨a, x, y⟩⦄

/-- The meaning of clause K17. -/
def S17 (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a x y : M, KEnt a → MinPos KSL (fun _ => True) (x, y) →
      ¬ maj (KPrevT a (x, y)) (KCut a ∧ KQ a x y) (KD a x y)

theorem realize_K17c : M ⊨ K17c ↔ S17 M := by
  simp [K17c, S17, Sentence.Realize, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-- The kernel: the conjunction of the seventeen clauses. -/
noncomputable def dcKernel : dcSOLang.Sentence :=
  K1c ⊓ (K2c ⊓ (K3c ⊓ (K4c ⊓ (K5c ⊓ (K6c ⊓ (K7c ⊓ (K8c ⊓ (K9c ⊓ (K10c ⊓ (K11c ⊓ (K12c ⊓
    (K13c ⊓ (K14c ⊓ (K15c ⊓ (K16c ⊓ K17c)))))))))))))))

theorem realize_dcKernel : M ⊨ dcKernel ↔ S1 M ∧ S2 M ∧ S3 M ∧ S4 M ∧ S5 M ∧ S6 M ∧ S7 M ∧
    S8 M ∧ S9 M ∧ S10 M ∧ S11 M ∧ S12 M ∧ S13 M ∧ S14 M ∧ S15 M ∧ S16 M ∧ S17 M := by
  simp only [dcKernel, Sentence.realize_inf, realize_K1c, realize_K2c, realize_K3c, realize_K4c,
    realize_K5c, realize_K6c, realize_K7c, realize_K8c, realize_K9c, realize_K10c,
    realize_K11c, realize_K12c, realize_K13c, realize_K14c, realize_K15c, realize_K16c,
    realize_K17c]

end Clauses

/-! ### From the clauses to the certificate -/

section Bridge

variable {M : Type} [dcSOLang.Structure M]

theorem xor3_iff (x y z : Prop) : Xor x (Xor y z) ↔ (x ↔ (y ↔ z)) := by
  unfold Xor; tauto

theorem topBit_iff {B : Type} {Le : B → B → Prop} {Posn r : B → Prop} (hlin : IsLinOrd Le)
    {p : B} (hp : MaxPos Le Posn p) : topBit Le Posn r ↔ r p := by
  constructor
  · rintro ⟨m, hm, hr⟩
    rwa [maxPos_unique hlin hm hp] at hr
  · intro hr
    exact ⟨p, hp, hr⟩

theorem succPos_rev_iff {B : Type} {R : B → B → Prop} {P : B → Prop} {s s' : B} :
    SuccPos (fun t u => R u t) P s s' ↔ SuccPos R P s' s := by
  unfold SuccPos
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3, Ne.symm h4, fun r hr ha hb => (h5 r hr hb ha).symm⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3, Ne.symm h4, fun r hr ha hb => (h5 r hr hb ha).symm⟩

/-- The steps of the long divisions, read off the structure. -/
def KStepAll (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a : M, KCut a → ∀ s : M × M, KStep KLe KPos KSL (KBitN a) (KBitD a)
    (fun s p => KR a s.1 s.2 p) (fun s p => KC a s.1 s.2 p) (fun s => KQ a s.1 s.2) s

/-- The running totals, read off the structure. -/
def KChainAll (M : Type) [dcSOLang.Structure M] : Prop :=
  ∀ a : M, KEnt a → KChain (fun t u => KSL u t) KLe KEnt KCut (fun a s => KQ a s.1 s.2)
    (fun a s => KT a s.1 s.2) (fun a s => KD a s.1 s.2) a

theorem steps_iff [Finite M] (hlin : IsLinOrd (KLe (M := M))) :
    (S7 M ∧ S8 M ∧ S9 M ∧ S10 M ∧ S11 M ∧ S12 M ∧ S13 M) ↔ KStepAll M := by
  constructor
  · rintro ⟨h7, h8, h9, h10, h11, h12, h13⟩ a ha ⟨x, y⟩
    refine ⟨fun hq => ⟨fun p hp => ?_, fun p q hpq => h8 a x y p q ha hq hpq,
      fun p hp => iff_false_intro (h9 a x y p ha hq hp), fun p hp => ?_⟩,
      fun hq => ⟨fun p hp => h11 a x y p ha hq hp, fun ht => ?_⟩, ?_⟩
    · exact (h7 a x y p ha hq hp).trans (xor3_iff _ _ _).symm
    · exact (topBit_iff hlin hp).trans (h10 a x y p ha hq hp)
    · obtain ⟨m, hm, hr⟩ := ht
      exact h12 a x y m ha hq hm hr
    · exact (binNum_lt_iff' hlin _ _).mpr (h13 a x y ha)
  · intro h
    refine ⟨fun a x y p ha hq hp => ?_, fun a x y p q ha hq hpq => ?_,
      fun a x y p ha hq hp => ?_, fun a x y p ha hq hp => ?_, fun a x y p ha hq hp => ?_,
      fun a x y p ha hq hp => ?_, fun a x y ha => ?_⟩
    · exact ((h a ha (x, y)).1 hq).1 p hp |>.trans (xor3_iff _ _ _)
    · exact ((h a ha (x, y)).1 hq).2.1 p q hpq
    · exact ((h a ha (x, y)).1 hq).2.2.1 p hp |>.mp
    · exact (topBit_iff hlin hp).symm.trans (((h a ha (x, y)).1 hq).2.2.2 p hp)
    · exact ((h a ha (x, y)).2.1 hq).1 p hp
    · exact fun hr => ((h a ha (x, y)).2.1 hq).2 ⟨p, hp, hr⟩
    · exact (binNum_lt_iff' hlin _ _).mp (h a ha (x, y)).2.2

theorem chain_iff :
    (S14 M ∧ S15 M ∧ S16 M ∧ S17 M) ↔ KChainAll M := by
  constructor
  · rintro ⟨h14, h15, h16, h17⟩ a ha
    refine ⟨fun ⟨x, y⟩ _ => (h14 a x y ha).trans (xor3_iff _ _ _).symm,
      fun ⟨x, y⟩ ⟨x', y'⟩ hss => h15 a x y x' y' ha (succPos_rev_iff.mp hss),
      fun ⟨x, y⟩ hs => h16 a x y ha hs,
      fun ⟨x, y⟩ hs => iff_false_intro (h17 a x y ha hs) |>.symm⟩
  · intro h
    refine ⟨fun a x y ha => ((h a ha).1 (x, y) trivial).trans (xor3_iff _ _ _),
      fun a x y x' y' ha hss => (h a ha).2.1 (x, y) (x', y') (succPos_rev_iff.mpr hss),
      fun a x y ha hs => (h a ha).2.2.1 (x, y) hs,
      fun a x y ha hs => ((h a ha).2.2.2 (x, y) hs).mpr⟩

end Bridge

end DCProof
