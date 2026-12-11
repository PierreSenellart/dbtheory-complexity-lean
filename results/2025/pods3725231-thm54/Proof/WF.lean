import Spec

/-!
# The well-formedness sentence, read as a Lean proposition

`WFP A` collects the sixteen clauses of `Spec.wfSentence` as plain statements
about the relations of `A`, and `wfP_iff` proves `A ⊨ wfSentence ↔ WFP A`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable {A : Type} [L.Structure A]

/-- `lt a b`. -/
abbrev Lt (a b : A) : Prop := RelMap sLt ![a, b]
/-- `kind k a`. -/
abbrev Kd (k : Kind) (a : A) : Prop := RelMap (sKind k) ![a]
/-- A unary relation. -/
abbrev R1 (R : L.Relations 1) (a : A) : Prop := RelMap R ![a]
/-- A binary relation. -/
abbrev R2 (R : L.Relations 2) (a b : A) : Prop := RelMap R ![a, b]

/-- A predicate node. -/
abbrev IsPN (a : A) : Prop :=
  Kd .pTop a ∨ Kd .pType a ∨ Kd .pAttr a ∨ Kd .pInter a ∨ Kd .pCompl a
/-- A clock-condition node. -/
abbrev IsGN (a : A) : Prop := Kd .cTop a ∨ Kd .cAtom a ∨ Kd .cAnd a ∨ Kd .cOr a
/-- A leaf. -/
abbrev IsLeaf (a : A) : Prop :=
  Kd .pTop a ∨ Kd .pType a ∨ Kd .pAttr a ∨ Kd .cTop a ∨ Kd .cAtom a
/-- `z` is a child or a root of `x`. -/
abbrev Par (x z : A) : Prop :=
  R2 sLeft x z ∨ R2 sRight x z ∨ R2 sPRoot x z ∨ R2 sGRoot x z

/-- Exactly one `y` with `R x y`. -/
abbrev Uniq (R : L.Relations 2) (x : A) : Prop := ∃ y, R2 R x y ∧ ∀ z, R2 R x z → z = y

variable (A) in
/-- The clauses of the well-formedness sentence. -/
structure WFP : Prop where
  irrefl : ∀ a : A, ¬ Lt a a
  trans : ∀ a b c : A, Lt a b ∧ Lt b c → Lt a c
  total : ∀ a b : A, Lt a b ∨ a = b ∨ Lt b a
  sort : ∀ a : A, ∃ k, Kd k a
  sortU : ∀ (a : A) (k k' : Kind), Kd k a → Kd k' a → k = k'
  index : ∀ a : A, (R1 sState a → Kd .idx a) ∧ (R1 sVar a → Kd .idx a) ∧
    (R1 sClock a → Kd .idx a) ∧ (R1 sInit a → R1 sState a) ∧ (R1 sFinal a → R1 sState a)
  pre : ∀ a b : A, Lt a b → (Kd .idx b → Kd .idx a) ∧ (R1 sState b → R1 sState a) ∧
    (R1 sVar b → R1 sVar a) ∧ (R1 sClock b → R1 sClock a)
  init : ∃ a : A, R1 sInit a ∧ ∀ b, R1 sInit b → b = a
  fields : ∀ t : A, Kd .trans t →
    Uniq sSrc t ∧ Uniq sDst t ∧ Uniq sPRoot t ∧ Uniq sGRoot t
  binary : ∀ a b : A,
    (R2 sSrc a b → Kd .trans a ∧ R1 sState b) ∧
    (R2 sDst a b → Kd .trans a ∧ R1 sState b) ∧
    (R2 sLabel a b → Kd .trans a ∧ R1 sVar b) ∧
    (R2 sReset a b → Kd .trans a ∧ R1 sClock b) ∧
    (R2 sPRoot a b → Kd .trans a ∧ IsPN b) ∧
    (R2 sGRoot a b → Kd .trans a ∧ IsGN b) ∧
    (R2 sLeft a b → Lt a b ∧ ((IsPN a ∧ IsPN b) ∨ (IsGN a ∧ IsGN b))) ∧
    (R2 sRight a b → Lt a b ∧ ((IsPN a ∧ IsPN b) ∨ (IsGN a ∧ IsGN b))) ∧
    (R2 sAclock a b → Kd .cAtom a ∧ R1 sClock b) ∧
    (R2 sIdBit a b → (Kd .pType a ∨ Kd .pAttr a) ∧ Kd .idx b) ∧
    (R2 sNumBit a b → (Kd .pAttr a ∨ Kd .cAtom a) ∧ Kd .idx b) ∧
    (R2 sDenBit a b → (Kd .pAttr a ∨ Kd .cAtom a) ∧ Kd .idx b)
  unary : ∀ a : A, (R1 sNeg a → Kd .pAttr a) ∧
    ∀ c : Cmp, R1 (sOp c) a → Kd .pAttr a ∨ Kd .cAtom a
  children : ∀ a : A,
    ((Kd .pInter a ∨ Kd .cAnd a ∨ Kd .cOr a) → Uniq sLeft a ∧ Uniq sRight a) ∧
    (Kd .pCompl a → Uniq sLeft a ∧ ∀ b, ¬ R2 sRight a b) ∧
    (IsLeaf a → ∀ b, ¬ R2 sLeft a b ∧ ¬ R2 sRight a b)
  atoms : ∀ a : A, ((Kd .pAttr a ∨ Kd .cAtom a) →
      (∃ c, R1 (sOp c) a) ∧ (∀ c c' : Cmp, R1 (sOp c) a → R1 (sOp c') a → c = c') ∧
      ∃ b, R2 sDenBit a b) ∧
    (Kd .cAtom a → Uniq sAclock a)
  parent : ∀ x y z : A, Par x z → Par y z → x = y
  side : ∀ x z : A, ¬ (R2 sLeft x z ∧ R2 sRight x z)
  rooted : ∀ z : A, IsPN z ∨ IsGN z → ∃ x, Par x z

set_option linter.unusedSimpArgs false in
/-- Unfold a clause to a statement on elements. -/
macro "wfu" : tactic => `(tactic| (wf_unfold; simp only [Fin.forall_fin_succ_pi,
  Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
  Fin.cons_one, Fin.cons_succ]))

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem c1 : A ⊨ wfIrrefl ↔ ∀ a : A, ¬ Lt a a := by
  rw [wfIrrefl]; wfu; try exact Iff.rfl
private theorem c2 : A ⊨ wfTrans ↔ ∀ a b c : A, Lt a b ∧ Lt b c → Lt a c := by
  rw [wfTrans]; wfu; try exact Iff.rfl
private theorem c3 : A ⊨ wfTotal ↔ ∀ a b : A, Lt a b ∨ a = b ∨ Lt b a := by
  rw [wfTotal]; wfu; try exact Iff.rfl
private theorem c4 : A ⊨ wfSort ↔ ∀ a : A, ∃ k, Kd k a := by
  rw [wfSort]; wfu; try exact Iff.rfl
private theorem c5 : A ⊨ wfSortUnique ↔
    ∀ (a : A) (k k' : Kind), Kd k a → Kd k' a → k = k' := by
  rw [wfSortUnique]; wfu
  constructor
  · intro h a k k' hk hk'
    by_contra hne
    exact h a ⟨(k, k'), hne⟩ ⟨hk, hk'⟩
  · rintro h a ⟨⟨k, k'⟩, hne⟩ ⟨hk, hk'⟩
    exact hne (h a k k' hk hk')
private theorem c6 : A ⊨ wfIndex ↔ ∀ a : A, (R1 sState a → Kd .idx a) ∧ (R1 sVar a → Kd .idx a) ∧
    (R1 sClock a → Kd .idx a) ∧ (R1 sInit a → R1 sState a) ∧ (R1 sFinal a → R1 sState a) := by
  rw [wfIndex]; wfu; try exact Iff.rfl
private theorem c7 : A ⊨ wfPrefix ↔ ∀ a b : A, Lt a b → (Kd .idx b → Kd .idx a) ∧
    (R1 sState b → R1 sState a) ∧ (R1 sVar b → R1 sVar a) ∧ (R1 sClock b → R1 sClock a) := by
  rw [wfPrefix]; wfu; try exact Iff.rfl
private theorem c8 : A ⊨ wfInit ↔ ∃ a : A, R1 sInit a ∧ ∀ b, R1 sInit b → b = a := by
  rw [wfInit]; wfu; try exact Iff.rfl
private theorem c9 : A ⊨ wfTransFields ↔ ∀ t : A, Kd .trans t →
    Uniq sSrc t ∧ Uniq sDst t ∧ Uniq sPRoot t ∧ Uniq sGRoot t := by
  rw [wfTransFields]; wfu; try exact Iff.rfl
private theorem c10 : A ⊨ wfBinary ↔ ∀ a b : A,
    (R2 sSrc a b → Kd .trans a ∧ R1 sState b) ∧
    (R2 sDst a b → Kd .trans a ∧ R1 sState b) ∧
    (R2 sLabel a b → Kd .trans a ∧ R1 sVar b) ∧
    (R2 sReset a b → Kd .trans a ∧ R1 sClock b) ∧
    (R2 sPRoot a b → Kd .trans a ∧ IsPN b) ∧
    (R2 sGRoot a b → Kd .trans a ∧ IsGN b) ∧
    (R2 sLeft a b → Lt a b ∧ ((IsPN a ∧ IsPN b) ∨ (IsGN a ∧ IsGN b))) ∧
    (R2 sRight a b → Lt a b ∧ ((IsPN a ∧ IsPN b) ∨ (IsGN a ∧ IsGN b))) ∧
    (R2 sAclock a b → Kd .cAtom a ∧ R1 sClock b) ∧
    (R2 sIdBit a b → (Kd .pType a ∨ Kd .pAttr a) ∧ Kd .idx b) ∧
    (R2 sNumBit a b → (Kd .pAttr a ∨ Kd .cAtom a) ∧ Kd .idx b) ∧
    (R2 sDenBit a b → (Kd .pAttr a ∨ Kd .cAtom a) ∧ Kd .idx b) := by
  rw [wfBinary]; wfu; try exact Iff.rfl
private theorem c11 : A ⊨ wfUnary ↔ ∀ a : A, (R1 sNeg a → Kd .pAttr a) ∧
    ∀ c : Cmp, R1 (sOp c) a → Kd .pAttr a ∨ Kd .cAtom a := by
  rw [wfUnary]; wfu; try exact Iff.rfl
private theorem c12 : A ⊨ wfChildren ↔ ∀ a : A,
    ((Kd .pInter a ∨ Kd .cAnd a ∨ Kd .cOr a) → Uniq sLeft a ∧ Uniq sRight a) ∧
    (Kd .pCompl a → Uniq sLeft a ∧ ∀ b, ¬ R2 sRight a b) ∧
    (IsLeaf a → ∀ b, ¬ R2 sLeft a b ∧ ¬ R2 sRight a b) := by
  rw [wfChildren]; wfu; try exact Iff.rfl
private theorem c13 : A ⊨ wfAtoms ↔ ∀ a : A, ((Kd .pAttr a ∨ Kd .cAtom a) →
      (∃ c, R1 (sOp c) a) ∧ (∀ c c' : Cmp, R1 (sOp c) a → R1 (sOp c') a → c = c') ∧
      ∃ b, R2 sDenBit a b) ∧
    (Kd .cAtom a → Uniq sAclock a) := by
  rw [wfAtoms]; wfu
  constructor
  · intro h a
    refine ⟨fun ha => ⟨((h a).1 ha).1, fun c c' hc hc' => ?_, ((h a).1 ha).2.2⟩, (h a).2⟩
    by_contra hne
    exact ((h a).1 ha).2.1 ⟨(c, c'), hne⟩ ⟨hc, hc'⟩
  · intro h a
    refine ⟨fun ha => ⟨((h a).1 ha).1, ?_, ((h a).1 ha).2.2⟩, (h a).2⟩
    rintro ⟨⟨c, c'⟩, hne⟩ ⟨hc, hc'⟩
    exact hne (((h a).1 ha).2.1 c c' hc hc')
private theorem c14 : A ⊨ wfParent ↔ ∀ x y z : A, Par x z → Par y z → x = y := by
  rw [wfParent]; wfu
  constructor
  · intro h x y z h1 h2; exact h x y z ⟨h1, h2⟩
  · intro h x y z h12; exact h x y z h12.1 h12.2
private theorem c15 : A ⊨ wfSide ↔ ∀ x z : A, ¬ (R2 sLeft x z ∧ R2 sRight x z) := by
  rw [wfSide]; wfu; try exact Iff.rfl
private theorem c16 : A ⊨ wfRooted ↔ ∀ z : A, IsPN z ∨ IsGN z → ∃ x, Par x z := by
  rw [wfRooted]; wfu; try exact Iff.rfl

theorem wfP_iff : A ⊨ wfSentence ↔ WFP A := by
  rw [realize_wfSentence, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

end Proof
