import Proof.MemSem
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax

/-!
# The existential second-order sentence

The first-order kernel over the vocabulary expanded by the seven guessed relations
of `KSem`, its realization, and the membership of Another MCS (with `|Z| ≤ n`) in
NP.
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The guessed relations. -/
fo_block mcsBlock over Language.anotherMcs am into mcsSOLang with k where
  /-- The alignment of the digits of two positions by rank. -/
  n : 2
  /-- The positions of the guessed MCS `X`, in a string `s0` of `S`. -/
  xp : 1
  /-- The leftmost embeddings. -/
  lf : 2
  /-- The rightmost embeddings. -/
  rt : 2
  /-- The alignment of `X` with the strings of `Z`. -/
  ax : 2
  /-- The alignment of the strings of `Z`. -/
  np : 2
  /-- The injection of the words of `Z` into the positions of a string of `S`. -/
  f : 2

/-! ### Builders -/

section Builders

variable {α : Type}

/-- `p` is a position. -/
noncomputable def isPosF (p : α) : mcsSOLang.Formula α :=
  fo%[p] ∃ s, kPosSym(s, p)

/-- The symbols of `p` and `q` are equal. -/
noncomputable def eqsF (p q : α) : mcsSOLang.Formula α :=
  fo%[p, q] (∀ b, kDigitSym(p, b) → ∃ c, kDigitSym(q, c) ∧ kNSym(b, c)) ∧
    (∀ c, kDigitSym(q, c) → ∃ b, kDigitSym(p, b) ∧ kNSym(b, c)) ∧
    (∀ b c, kDigitSym(p, b) → kDigitSym(q, c) → kNSym(b, c) → (kOneSym(b) ↔ kOneSym(c)))

/-- `N` aligns the digits of `p` and `q`. -/
noncomputable def raDigF (p q : α) : mcsSOLang.Formula α :=
  fo%[p, q]
    (∀ x y y', kDigitSym(p, x) → kDigitSym(q, y) → kDigitSym(q, y') → kNSym(x, y) →
      kNSym(x, y') → y ≐ y') ∧
    (∀ x x' y, kDigitSym(p, x) → kDigitSym(p, x') → kDigitSym(q, y) → kNSym(x, y) →
      kNSym(x', y) → x ≐ x') ∧
    (∀ x x' y y', kDigitSym(p, x) → kDigitSym(p, x') → kDigitSym(q, y) → kDigitSym(q, y') →
      kNSym(x, y) → kNSym(x', y') → kDigitLtSym(x, x') → kDigitLtSym(y, y')) ∧
    (∀ x x' y, kDigitSym(p, x) → kDigitSym(p, x') → kDigitSym(q, y) → kNSym(x, y) →
      kDigitLtSym(x', x) → ∃ y', kDigitSym(q, y') ∧ kNSym(x', y')) ∧
    (∀ x y y', kDigitSym(p, x) → kDigitSym(q, y) → kDigitSym(q, y') → kNSym(x, y) →
      kDigitLtSym(y', y) → ∃ x', kDigitSym(p, x') ∧ kNSym(x', y')) ∧
    ((∀ x, kDigitSym(p, x) → ∃ y, kDigitSym(q, y) ∧ kNSym(x, y)) ∨
      (∀ y, kDigitSym(q, y) → ∃ x, kDigitSym(p, x) ∧ kNSym(x, y)))

/-- `AX` aligns `X` with the string `z`. -/
noncomputable def raAXF (z : α) : mcsSOLang.Formula α :=
  fo%[z]
    (∀ x y y', kXpSym(x) → kPosSym(z, y) → kPosSym(z, y') → kAxSym(x, y) →
      kAxSym(x, y') → y ≐ y') ∧
    (∀ x x' y, kXpSym(x) → kXpSym(x') → kPosSym(z, y) → kAxSym(x, y) →
      kAxSym(x', y) → x ≐ x') ∧
    (∀ x x' y y', kXpSym(x) → kXpSym(x') → kPosSym(z, y) → kPosSym(z, y') →
      kAxSym(x, y) → kAxSym(x', y') → kPosLtSym(x, x') → kPosLtSym(y, y')) ∧
    (∀ x x' y, kXpSym(x) → kXpSym(x') → kPosSym(z, y) → kAxSym(x, y) →
      kPosLtSym(x', x) → ∃ y', kPosSym(z, y') ∧ kAxSym(x', y')) ∧
    (∀ x y y', kXpSym(x) → kPosSym(z, y) → kPosSym(z, y') → kAxSym(x, y) →
      kPosLtSym(y', y) → ∃ x', kXpSym(x') ∧ kAxSym(x', y')) ∧
    ((∀ x, kXpSym(x) → ∃ y, kPosSym(z, y) ∧ kAxSym(x, y)) ∨
      (∀ y, kPosSym(z, y) → ∃ x, kXpSym(x) ∧ kAxSym(x, y)))

/-- `X` and the string `z` spell the same word, by `AX`. -/
noncomputable def sameAXF (z : α) : mcsSOLang.Formula α :=
  fo%[z] (∀ x, kXpSym(x) → ∃ y, kPosSym(z, y) ∧ kAxSym(x, y)) ∧
    (∀ y, kPosSym(z, y) → ∃ x, kXpSym(x) ∧ kAxSym(x, y)) ∧
    (∀ x y, kXpSym(x) → kPosSym(z, y) → kAxSym(x, y) → eqsF⟨x, y⟩)

/-- `Np` aligns the strings `z` and `z'`. -/
noncomputable def raNpF (z z' : α) : mcsSOLang.Formula α :=
  fo%[z, z']
    (∀ x y y', kPosSym(z, x) → kPosSym(z', y) → kPosSym(z', y') → kNpSym(x, y) →
      kNpSym(x, y') → y ≐ y') ∧
    (∀ x x' y, kPosSym(z, x) → kPosSym(z, x') → kPosSym(z', y) → kNpSym(x, y) →
      kNpSym(x', y) → x ≐ x') ∧
    (∀ x x' y y', kPosSym(z, x) → kPosSym(z, x') → kPosSym(z', y) → kPosSym(z', y') →
      kNpSym(x, y) → kNpSym(x', y') → kPosLtSym(x, x') → kPosLtSym(y, y')) ∧
    (∀ x x' y, kPosSym(z, x) → kPosSym(z, x') → kPosSym(z', y) → kNpSym(x, y) →
      kPosLtSym(x', x) → ∃ y', kPosSym(z', y') ∧ kNpSym(x', y')) ∧
    (∀ x y y', kPosSym(z, x) → kPosSym(z', y) → kPosSym(z', y') → kNpSym(x, y) →
      kPosLtSym(y', y) → ∃ x', kPosSym(z, x') ∧ kNpSym(x', y')) ∧
    ((∀ x, kPosSym(z, x) → ∃ y, kPosSym(z', y) ∧ kNpSym(x, y)) ∨
      (∀ y, kPosSym(z', y) → ∃ x, kPosSym(z, x) ∧ kNpSym(x, y)))

/-- The strings `z` and `z'` spell the same word, by `Np`. -/
noncomputable def sameNpF (z z' : α) : mcsSOLang.Formula α :=
  fo%[z, z'] (∀ x, kPosSym(z, x) → ∃ y, kPosSym(z', y) ∧ kNpSym(x, y)) ∧
    (∀ y, kPosSym(z', y) → ∃ x, kPosSym(z, x) ∧ kNpSym(x, y)) ∧
    (∀ x y, kPosSym(z, x) → kPosSym(z', y) → kNpSym(x, y) → eqsF⟨x, y⟩)

/-- `p` is in the candidate `c`: `X` if `c` is `s0`, the string `c` if it is in `Z`. -/
noncomputable def candF (c s0 p : α) : mcsSOLang.Formula α :=
  fo%[c, s0, p] (c ≐ s0 ∧ kXpSym(p)) ∨ (kZStrSym(c) ∧ kPosSym(c, p))

/-- `Lf` is the leftmost embedding of the candidate `c` into `t`. -/
noncomputable def embLF (c s0 t : α) : mcsSOLang.Formula α :=
  fo%[c, s0, t]
    (∀ p, candF⟨c, s0, p⟩ → ∃ q, kPosSym(t, q) ∧ kLfSym(p, q)) ∧
    (∀ p q q', candF⟨c, s0, p⟩ → kPosSym(t, q) → kPosSym(t, q') → kLfSym(p, q) →
      kLfSym(p, q') → q ≐ q') ∧
    (∀ p q, candF⟨c, s0, p⟩ → kPosSym(t, q) → kLfSym(p, q) → eqsF⟨p, q⟩) ∧
    (∀ p p' q q', candF⟨c, s0, p⟩ → candF⟨c, s0, p'⟩ → kPosSym(t, q) → kPosSym(t, q') →
      kLfSym(p, q) → kLfSym(p', q') → kPosLtSym(p, p') → kPosLtSym(q, q')) ∧
    (∀ p q r, candF⟨c, s0, p⟩ → kPosSym(t, q) → kPosSym(t, r) → kLfSym(p, q) →
      kPosLtSym(r, q) → eqsF⟨r, p⟩ →
      ∃ p', candF⟨c, s0, p'⟩ ∧ kPosLtSym(p', p) ∧ ∃ q', kPosSym(t, q') ∧ kLfSym(p', q') ∧
        ¬ kPosLtSym(q', r))

/-- `Rt` is the rightmost embedding of the candidate `c` into `t`. -/
noncomputable def embRF (c s0 t : α) : mcsSOLang.Formula α :=
  fo%[c, s0, t]
    (∀ p, candF⟨c, s0, p⟩ → ∃ q, kPosSym(t, q) ∧ kRtSym(p, q)) ∧
    (∀ p q q', candF⟨c, s0, p⟩ → kPosSym(t, q) → kPosSym(t, q') → kRtSym(p, q) →
      kRtSym(p, q') → q ≐ q') ∧
    (∀ p q, candF⟨c, s0, p⟩ → kPosSym(t, q) → kRtSym(p, q) → eqsF⟨p, q⟩) ∧
    (∀ p p' q q', candF⟨c, s0, p⟩ → candF⟨c, s0, p'⟩ → kPosSym(t, q) → kPosSym(t, q') →
      kRtSym(p, q) → kRtSym(p', q') → kPosLtSym(p, p') → kPosLtSym(q, q')) ∧
    (∀ p q r, candF⟨c, s0, p⟩ → kPosSym(t, q) → kPosSym(t, r) → kRtSym(p, q) →
      kPosLtSym(q, r) → eqsF⟨r, p⟩ →
      ∃ p', candF⟨c, s0, p'⟩ ∧ kPosLtSym(p, p') ∧ ∃ q', kPosSym(t, q') ∧ kRtSym(p', q') ∧
        ¬ kPosLtSym(r, q'))

/-- The candidate `c` is maximal. -/
noncomputable def maxCF (c s0 : α) : mcsSOLang.Formula α :=
  fo%[c, s0]
    (∀ p r0, candF⟨c, s0, p⟩ → kPosSym(s0, r0) → ∃ t, kSStrSym(t) ∧ ∀ r, kPosSym(t, r) →
      (∀ p' q', candF⟨c, s0, p'⟩ → kPosLtSym(p', p) → kPosSym(t, q') → kLfSym(p', q') →
        kPosLtSym(q', r)) →
      (∀ q', kPosSym(t, q') → kRtSym(p, q') → kPosLtSym(r, q')) → ¬ eqsF⟨r, r0⟩) ∧
    (∀ r0, kPosSym(s0, r0) → ∃ t, kSStrSym(t) ∧ ∀ r, kPosSym(t, r) →
      (∀ p' q', candF⟨c, s0, p'⟩ → kPosSym(t, q') → kLfSym(p', q') → kPosLtSym(q', r)) →
      ¬ eqsF⟨r, r0⟩)

/-- The candidate `c` is an MCS. -/
noncomputable def mcscF (c s0 : α) : mcsSOLang.Formula α :=
  fo%[c, s0] (∀ t, kSStrSym(t) → embLF⟨c, s0, t⟩ ∧ embRF⟨c, s0, t⟩) ∧ maxCF⟨c, s0⟩

end Builders

/-- **The kernel.** -/
noncomputable def mcsKernel : mcsSOLang.Sentence :=
  fo% (∀ p q, isPosF⟨p⟩ → isPosF⟨q⟩ → raDigF⟨p, q⟩) ∧
    ∃ s0, kSStrSym(s0) ∧ (∀ p, kXpSym(p) → kPosSym(s0, p)) ∧
      (∀ c, (c ≐ s0 ∨ kZStrSym(c)) → mcscF⟨c, s0⟩) ∧
      (∀ z, kZStrSym(z) → raAXF⟨z⟩ ∧ ¬ sameAXF⟨z⟩) ∧
      (∀ z z', kZStrSym(z) → kZStrSym(z') → raNpF⟨z, z'⟩) ∧
      ∃ s1, kSStrSym(s1) ∧ (∀ z, kZStrSym(z) → ∃ q, kPosSym(s1, q) ∧ kFSym(z, q)) ∧
        (∀ z z' q, kZStrSym(z) → kZStrSym(z') → kPosSym(s1, q) → kFSym(z, q) → kFSym(z', q) →
          sameNpF⟨z, z'⟩)

/-! ### Realization -/

section Realize

variable {M : Type} [Spec.L.Structure M] (ρ : mcsBlock.Assignment M)

/-- Realization in the structure expanded by an assignment of the block. -/
abbrev KR {α : Type} (φ : mcsSOLang.Formula α) (v : α → M) : Prop :=
  @Formula.Realize mcsSOLang M (@sumStructure _ _ M _ (mcsBlock.structure ρ)) α φ v

/-- The guessed relations, read from an assignment. -/
def rN (x y : M) : Prop := ρ .n ![x, y]
/-- The guessed relations, read from an assignment. -/
def rXP (x : M) : Prop := ρ .xp ![x]
/-- The guessed relations, read from an assignment. -/
def rLf (x y : M) : Prop := ρ .lf ![x, y]
/-- The guessed relations, read from an assignment. -/
def rRt (x y : M) : Prop := ρ .rt ![x, y]
/-- The guessed relations, read from an assignment. -/
def rAX (x y : M) : Prop := ρ .ax ![x, y]
/-- The guessed relations, read from an assignment. -/
def rNp (x y : M) : Prop := ρ .np ![x, y]
/-- The guessed relations, read from an assignment. -/
def rF (x y : M) : Prop := ρ .f ![x, y]

/-- Reading the kernel. -/
local macro "k_simp" : tactic => `(tactic| (
  simp only [KR, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.cons_one, Language.relMap_sumInl]))

theorem realize_eqsF {α : Type} (v : α → M) (p q : α) :
    @Formula.Realize mcsSOLang M (@sumStructure _ _ M _ (mcsBlock.structure ρ)) α (eqsF p q) v ↔
      EqS (rN ρ) (v p) (v q) := by
  let _ := mcsBlock.structure ρ
  unfold eqsF
  k_simp
  exact Iff.rfl

/-- The candidates: `X` for `s0`, the string `c` for `c ∈ Z`. -/
def Cand (XP : M → Prop) (c s0 p : M) : Prop := (c = s0 ∧ XP p) ∨ (IsZStr c ∧ PosOf c p)

/-- Realization of a formula of the block vocabulary. -/
abbrev KRe {α : Type} (φ : mcsSOLang.Formula α) (v : α → M) : Prop :=
  @Formula.Realize mcsSOLang M (@sumStructure _ _ M _ (mcsBlock.structure ρ)) α φ v

theorem realize_isPosF {α : Type} (v : α → M) (p : α) :
    KRe ρ (isPosF p) v ↔ IsPos (v p) := by
  let _ := mcsBlock.structure ρ
  unfold isPosF
  k_simp
  exact Iff.rfl

theorem realize_raDigF {α : Type} (v : α → M) (p q : α) :
    KRe ρ (raDigF p q) v ↔ RA (rN ρ) (DigitOf (v p)) (DigitOf (v q)) DigitLt DigitLt := by
  let _ := mcsBlock.structure ρ
  unfold raDigF
  k_simp
  exact Iff.rfl

theorem realize_raAXF {α : Type} (v : α → M) (z : α) :
    KRe ρ (raAXF z) v ↔ RA (rAX ρ) (rXP ρ) (PosOf (v z)) PosLt PosLt := by
  let _ := mcsBlock.structure ρ
  unfold raAXF
  k_simp
  exact Iff.rfl

theorem realize_sameAXF {α : Type} (v : α → M) (z : α) :
    KRe ρ (sameAXF z) v ↔ SameW (rN ρ) (rAX ρ) (rXP ρ) (PosOf (v z)) := by
  let _ := mcsBlock.structure ρ
  unfold sameAXF
  k_simp
  simp only [realize_eqsF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one]
  exact Iff.rfl

theorem realize_raNpF {α : Type} (v : α → M) (z z' : α) :
    KRe ρ (raNpF z z') v ↔ RA (rNp ρ) (PosOf (v z)) (PosOf (v z')) PosLt PosLt := by
  let _ := mcsBlock.structure ρ
  unfold raNpF
  k_simp
  exact Iff.rfl

theorem realize_sameNpF {α : Type} (v : α → M) (z z' : α) :
    KRe ρ (sameNpF z z') v ↔ SameW (rN ρ) (rNp ρ) (PosOf (v z)) (PosOf (v z')) := by
  let _ := mcsBlock.structure ρ
  unfold sameNpF
  k_simp
  simp only [realize_eqsF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one]
  exact Iff.rfl

theorem realize_candF {α : Type} (v : α → M) (c s0 p : α) :
    KRe ρ (candF c s0 p) v ↔ Cand (rXP ρ) (v c) (v s0) (v p) := by
  let _ := mcsBlock.structure ρ
  unfold candF
  k_simp
  exact Iff.rfl

theorem realize_embLF {α : Type} (v : α → M) (c s0 t : α) :
    KRe ρ (embLF c s0 t) v ↔ EmbL (rN ρ) (rLf ρ) (Cand (rXP ρ) (v c) (v s0)) (v t) := by
  let _ := mcsBlock.structure ρ
  unfold embLF
  k_simp
  simp only [realize_eqsF, realize_candF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Fin.cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  exact Iff.rfl

theorem realize_embRF {α : Type} (v : α → M) (c s0 t : α) :
    KRe ρ (embRF c s0 t) v ↔ EmbR (rN ρ) (rRt ρ) (Cand (rXP ρ) (v c) (v s0)) (v t) := by
  let _ := mcsBlock.structure ρ
  unfold embRF
  k_simp
  simp only [realize_eqsF, realize_candF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Fin.cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  exact Iff.rfl

theorem realize_maxCF {α : Type} (v : α → M) (c s0 : α) :
    KRe ρ (maxCF c s0) v ↔ MaxC (rN ρ) (rLf ρ) (rRt ρ) (Cand (rXP ρ) (v c) (v s0)) (v s0) := by
  let _ := mcsBlock.structure ρ
  unfold maxCF
  k_simp
  simp only [realize_eqsF, realize_candF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Fin.cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  exact Iff.rfl

theorem realize_mcscF {α : Type} (v : α → M) (c s0 : α) :
    KRe ρ (mcscF c s0) v ↔ MCSC (rN ρ) (rLf ρ) (rRt ρ) (Cand (rXP ρ) (v c) (v s0)) (v s0) := by
  let _ := mcsBlock.structure ρ
  unfold mcscF
  k_simp
  simp only [realize_embLF, realize_embRF, realize_maxCF, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero]
  exact Iff.rfl

/-- The kernel, semantically, with the candidates of `MCSC` merged. -/
def KSem2 (N : M → M → Prop) (XP : M → Prop) (Lf Rt AX Np F : M → M → Prop) : Prop :=
  (∀ p q, IsPos p → IsPos q → RA N (DigitOf p) (DigitOf q) DigitLt DigitLt) ∧
  ∃ s0, IsSStr s0 ∧ (∀ p, XP p → PosOf s0 p) ∧
    (∀ c, (c = s0 ∨ IsZStr c) → MCSC N Lf Rt (Cand XP c s0) s0) ∧
    (∀ z, IsZStr z → RA AX XP (PosOf z) PosLt PosLt ∧ ¬ SameW N AX XP (PosOf z)) ∧
    (∀ z z', IsZStr z → IsZStr z' → RA Np (PosOf z) (PosOf z') PosLt PosLt) ∧
    ∃ s1, IsSStr s1 ∧ (∀ z, IsZStr z → ∃ q, PosOf s1 q ∧ F z q) ∧
      ∀ z z' q, IsZStr z → IsZStr z' → PosOf s1 q → F z q → F z' q →
        SameW N Np (PosOf z) (PosOf z')

theorem realize_kernel :
    @Sentence.Realize mcsSOLang M (@sumStructure _ _ M _ (mcsBlock.structure ρ)) mcsKernel ↔
      KSem2 (rN ρ) (rXP ρ) (rLf ρ) (rRt ρ) (rAX ρ) (rNp ρ) (rF ρ) := by
  let _ := mcsBlock.structure ρ
  unfold mcsKernel Sentence.Realize
  k_simp
  simp only [realize_isPosF, realize_raDigF, realize_mcscF, realize_raAXF, realize_sameAXF,
    realize_raNpF, realize_sameNpF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Fin.cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  exact Iff.rfl

end Realize

section Merge

variable {M : Type} [Spec.L.Structure M]

theorem kSem2_iff (hw : WFProps M) {N : M → M → Prop} {XP : M → Prop}
    {Lf Rt AX Np F : M → M → Prop} : KSem2 N XP Lf Rt AX Np F ↔ KSem N XP Lf Rt AX Np F := by
  have hcand : ∀ s0, IsSStr s0 →
      ((∀ c, (c = s0 ∨ IsZStr c) → MCSC N Lf Rt (Cand XP c s0) s0) ↔
        (MCSC N Lf Rt XP s0 ∧ ∀ z, IsZStr z → MCSC N Lf Rt (PosOf z) s0)) := by
    intro s0 hs0
    have h1 : Cand XP s0 s0 = XP := by
      funext p
      apply propext
      simp only [Cand, true_and]
      exact ⟨fun h => h.elim id fun h => absurd ⟨hs0, h.1⟩ (hw.kinds s0), Or.inl⟩
    have h2 : ∀ z, IsZStr z → Cand XP z s0 = PosOf z := by
      intro z hz
      funext p
      apply propext
      have hne : z ≠ s0 := fun h => hw.kinds z ⟨h ▸ hs0, hz⟩
      simp only [Cand, hne, false_and, false_or, hz, true_and]
    constructor
    · intro h
      refine ⟨?_, fun z hz => ?_⟩
      · have := h s0 (Or.inl rfl); rwa [h1] at this
      · have := h z (Or.inr hz); rwa [h2 z hz] at this
    · rintro ⟨hX, hZ⟩ c (rfl | hc)
      · rwa [h1]
      · rw [h2 c hc]; exact hZ c hc
  constructor
  · rintro ⟨hN, s0, hs0, hXP, hm, rest⟩
    exact ⟨hN, s0, hs0, hXP, ((hcand s0 hs0).mp hm).1, ((hcand s0 hs0).mp hm).2, rest⟩
  · rintro ⟨hN, s0, hs0, hXP, hmX, hmZ, rest⟩
    exact ⟨hN, s0, hs0, hXP, (hcand s0 hs0).mpr ⟨hmX, hmZ⟩, rest⟩

/-- An assignment of the block from seven relations. -/
def mkAssign (N : M → M → Prop) (XP : M → Prop) (Lf Rt AX Np F : M → M → Prop) :
    mcsBlock.Assignment M := fun i =>
  match i with
  | .n => fun (w : Fin 2 → M) => N (w 0) (w 1)
  | .xp => fun (w : Fin 1 → M) => XP (w 0)
  | .lf => fun (w : Fin 2 → M) => Lf (w 0) (w 1)
  | .rt => fun (w : Fin 2 → M) => Rt (w 0) (w 1)
  | .ax => fun (w : Fin 2 → M) => AX (w 0) (w 1)
  | .np => fun (w : Fin 2 → M) => Np (w 0) (w 1)
  | .f => fun (w : Fin 2 → M) => F (w 0) (w 1)

theorem exists_assign_iff :
    (∃ ρ : mcsBlock.Assignment M,
      @Sentence.Realize mcsSOLang M (@sumStructure _ _ M _ (mcsBlock.structure ρ)) mcsKernel) ↔
    ∃ (N : M → M → Prop) (XP : M → Prop) (Lf Rt AX Np F : M → M → Prop),
      KSem2 N XP Lf Rt AX Np F := by
  constructor
  · rintro ⟨ρ, h⟩
    exact ⟨_, _, _, _, _, _, _, (realize_kernel ρ).mp h⟩
  · rintro ⟨N, XP, Lf, Rt, AX, Np, F, h⟩
    refine ⟨mkAssign N XP Lf Rt AX Np F, (realize_kernel _).mpr ?_⟩
    have e1 : rN (mkAssign N XP Lf Rt AX Np F) = N := by funext x y; rfl
    have e2 : rXP (mkAssign N XP Lf Rt AX Np F) = XP := by funext x; rfl
    have e3 : rLf (mkAssign N XP Lf Rt AX Np F) = Lf := by funext x y; rfl
    have e4 : rRt (mkAssign N XP Lf Rt AX Np F) = Rt := by funext x y; rfl
    have e5 : rAX (mkAssign N XP Lf Rt AX Np F) = AX := by funext x y; rfl
    have e6 : rNp (mkAssign N XP Lf Rt AX Np F) = Np := by funext x y; rfl
    have e7 : rF (mkAssign N XP Lf Rt AX Np F) = F := by funext x y; rfl
    rw [e1, e2, e3, e4, e5, e6, e7]
    exact h

end Merge

/-- The problem defined by the existential second-order sentence. -/
noncomputable def kernelProblem : DecisionProblem Spec.L where
  Holds := fun A _ => SORealize Spec.L A [mcsBlock] mcsKernel true
  iso_invariant := fun e => sorealize_iso e _ _ _

theorem kernelProblem_sigma : SigmaSODefinable 1 kernelProblem :=
  ⟨[mcsBlock], rfl, mcsKernel, fun _ _ _ _ => Iff.rfl⟩

/-- **Another MCS with `|Z| ≤ n` is in NP** (on well-formed structures). -/
theorem anotherMcs_mem_NP : (Spec.wellFormed ⊓ Spec.problem) ∈ NP := by
  have h := kernelProblem_sigma.inf_ofSentence wfSentence
  refine (NP.mem_congr_finite fun A _ _ => ?_).mpr h
  change (A ⊨ wfSentence ∧ Spec.Holds A) ↔ (A ⊨ wfSentence ∧ SORealize Spec.L A [mcsBlock] mcsKernel true)
  refine and_congr_right fun hwf => ?_
  have hw := wfProps_of hwf
  rw [holds_iff_isYes hw, ← exists_kSem_iff hw]
  have key : (∃ ρ : mcsBlock.Assignment A,
      @Sentence.Realize mcsSOLang A (@sumStructure _ _ A _ (mcsBlock.structure ρ)) mcsKernel) ↔
      ∃ (N : A → A → Prop) (XP : A → Prop) (Lf Rt AX Np F : A → A → Prop),
        KSem N XP Lf Rt AX Np F := by
    rw [exists_assign_iff]
    simp only [kSem2_iff hw]
  exact key.symm

end AMProof
