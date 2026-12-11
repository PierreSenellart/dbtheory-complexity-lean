import Proof.WalkSem
import DescriptiveComplexity.Syntax

/-!
# The walk: first-order sentences

The sentences of the SO(TC) specification, with lemmas stating that they say
what `Proof.WalkSem` says.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The base vocabulary of the walk: `L` with an order. -/
abbrev LB : Language := L.sum Language.order
/-- One copy of the block. -/
abbrev W1 : Language := LB.sum wB.lang
/-- Two copies of the block. -/
abbrev W2 : Language := W1.sum wB.lang

/-- An input symbol in `W2`. -/
abbrev iS {n : ℕ} (R : L.Relations n) : W2.Relations n := Sum.inl (Sum.inl (Sum.inl R))
/-- A current relation variable in `W2`. -/
abbrev cS (i : WV) : W2.Relations (wAr i) := Sum.inl (Sum.inr ⟨i, rfl⟩)
/-- A next relation variable in `W2`. -/
abbrev nS (i : WV) : W2.Relations (wAr i) := Sum.inr ⟨i, rfl⟩
/-- An input symbol in `W1`. -/
abbrev iS1 {n : ℕ} (R : L.Relations n) : W1.Relations n := Sum.inl (Sum.inl R)
/-- A relation variable in `W1`. -/
abbrev vS1 (i : WV) : W1.Relations (wAr i) := Sum.inr ⟨i, rfl⟩

/-- Current relation variables of `W2`, by arity. -/
abbrev c1 (i : WV) (h : wAr i = 1 := by rfl) : W2.Relations 1 := Sum.inl (Sum.inr ⟨i, h⟩)
@[inherit_doc c1] abbrev c2 (i : WV) (h : wAr i = 2 := by rfl) : W2.Relations 2 :=
  Sum.inl (Sum.inr ⟨i, h⟩)
@[inherit_doc c1] abbrev c3 (i : WV) (h : wAr i = 3 := by rfl) : W2.Relations 3 :=
  Sum.inl (Sum.inr ⟨i, h⟩)
@[inherit_doc c1] abbrev c4 (i : WV) (h : wAr i = 4 := by rfl) : W2.Relations 4 :=
  Sum.inl (Sum.inr ⟨i, h⟩)
@[inherit_doc c1] abbrev c5 (i : WV) (h : wAr i = 5 := by rfl) : W2.Relations 5 :=
  Sum.inl (Sum.inr ⟨i, h⟩)
/-- Next relation variables of `W2`, by arity. -/
abbrev n1 (i : WV) (h : wAr i = 1 := by rfl) : W2.Relations 1 := Sum.inr ⟨i, h⟩
@[inherit_doc n1] abbrev n2 (i : WV) (h : wAr i = 2 := by rfl) : W2.Relations 2 := Sum.inr ⟨i, h⟩
@[inherit_doc n1] abbrev n3 (i : WV) (h : wAr i = 3 := by rfl) : W2.Relations 3 := Sum.inr ⟨i, h⟩
@[inherit_doc n1] abbrev n4 (i : WV) (h : wAr i = 4 := by rfl) : W2.Relations 4 := Sum.inr ⟨i, h⟩
@[inherit_doc n1] abbrev n5 (i : WV) (h : wAr i = 5 := by rfl) : W2.Relations 5 := Sum.inr ⟨i, h⟩
/-- Relation variables of `W1`, by arity. -/
abbrev u1 (i : WV) (h : wAr i = 1 := by rfl) : W1.Relations 1 := Sum.inr ⟨i, h⟩
@[inherit_doc u1] abbrev u3 (i : WV) (h : wAr i = 3 := by rfl) : W1.Relations 3 := Sum.inr ⟨i, h⟩
@[inherit_doc u1] abbrev u4 (i : WV) (h : wAr i = 4 := by rfl) : W1.Relations 4 := Sum.inr ⟨i, h⟩
@[inherit_doc u1] abbrev u5 (i : WV) (h : wAr i = 5 := by rfl) : W1.Relations 5 := Sum.inr ⟨i, h⟩

/-! ### Generic position builders -/

section Builders

variable {L' : Language} (lt : L'.Relations 2) {α : Type}

/-- First element. -/
noncomputable def fFirst (x : α) : L'.Formula α := fo%[x] ∀ y, ¬ lt(y, x)
/-- Last element. -/
noncomputable def fLast (x : α) : L'.Formula α := fo%[x] ∀ y, ¬ lt(x, y)
/-- Successor. -/
noncomputable def fSucc (x y : α) : L'.Formula α :=
  fo%[x, y] lt(x, y) ∧ ∀ w, ¬ (lt(x, w) ∧ lt(w, y))
/-- First triple. -/
noncomputable def fFirst3 (a b c : α) : L'.Formula α :=
  fo%[a, b, c] (fFirst lt)⟨a⟩ ∧ (fFirst lt)⟨b⟩ ∧ (fFirst lt)⟨c⟩
/-- Last triple. -/
noncomputable def fLast3 (a b c : α) : L'.Formula α :=
  fo%[a, b, c] (fLast lt)⟨a⟩ ∧ (fLast lt)⟨b⟩ ∧ (fLast lt)⟨c⟩
/-- Successor of triples. -/
noncomputable def fSucc3 (a b c a' b' c' : α) : L'.Formula α :=
  fo%[a, b, c, a', b', c']
    (a ≐ a' ∧ b ≐ b' ∧ (fSucc lt)⟨c, c'⟩) ∨
    (a ≐ a' ∧ (fSucc lt)⟨b, b'⟩ ∧ (fLast lt)⟨c⟩ ∧ (fFirst lt)⟨c'⟩) ∨
    ((fSucc lt)⟨a, a'⟩ ∧ (fLast lt)⟨b⟩ ∧ (fLast lt)⟨c⟩ ∧ (fFirst lt)⟨b'⟩ ∧ (fFirst lt)⟨c'⟩)
/-- Lexicographic order of triples. -/
noncomputable def fLt3 (a b c a' b' c' : α) : L'.Formula α :=
  fo%[a, b, c, a', b', c']
    lt(a, a') ∨ (a ≐ a' ∧ lt(b, b')) ∨ (a ≐ a' ∧ b ≐ b' ∧ lt(c, c'))
/-- Low triple. -/
noncomputable def fLow (a b c : α) : L'.Formula α :=
  fo%[a, b, c] (fFirst lt)⟨a⟩ ∧ (fFirst lt)⟨b⟩

variable {M : Type} [L'.Structure M] (v : α → M)

@[simp] theorem realize_fFirst (x : α) :
    (fFirst lt x).Realize v ↔ ∀ b, ¬ RelMap lt ![b, v x] := by
  simp only [fFirst, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero]

@[simp] theorem realize_fLast (x : α) :
    (fLast lt x).Realize v ↔ ∀ b, ¬ RelMap lt ![v x, b] := by
  simp only [fLast, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero]

@[simp] theorem realize_fSucc (x y : α) :
    (fSucc lt x y).Realize v ↔ RelMap lt ![v x, v y] ∧
      ∀ w, ¬ (RelMap lt ![v x, w] ∧ RelMap lt ![w, v y]) := by
  simp only [fSucc, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero]

@[simp] theorem realize_fFirst3 (a b c : α) :
    (fFirst3 lt a b c).Realize v ↔ (fFirst lt a).Realize v ∧ (fFirst lt b).Realize v ∧
      (fFirst lt c).Realize v := by
  simp only [fFirst3, Formula.realize_inf]

@[simp] theorem realize_fLast3 (a b c : α) :
    (fLast3 lt a b c).Realize v ↔ (fLast lt a).Realize v ∧ (fLast lt b).Realize v ∧
      (fLast lt c).Realize v := by
  simp only [fLast3, Formula.realize_inf]

@[simp] theorem realize_fSucc3 (a b c a' b' c' : α) :
    (fSucc3 lt a b c a' b' c').Realize v ↔
      (v a = v a' ∧ v b = v b' ∧ (fSucc lt c c').Realize v) ∨
      (v a = v a' ∧ (fSucc lt b b').Realize v ∧ (fLast lt c).Realize v ∧
        (fFirst lt c').Realize v) ∨
      ((fSucc lt a a').Realize v ∧ (fLast lt b).Realize v ∧ (fLast lt c).Realize v ∧
        (fFirst lt b').Realize v ∧ (fFirst lt c').Realize v) := by
  simp only [fSucc3, Formula.realize_inf, Formula.realize_sup, Formula.realize_equal,
    Term.realize_var]

@[simp] theorem realize_fLt3 (a b c a' b' c' : α) :
    (fLt3 lt a b c a' b' c').Realize v ↔
      RelMap lt ![v a, v a'] ∨ (v a = v a' ∧ RelMap lt ![v b, v b']) ∨
      (v a = v a' ∧ v b = v b' ∧ RelMap lt ![v c, v c']) := by
  simp only [fLt3, Formula.realize_inf, Formula.realize_sup, Formula.realize_equal,
    Term.realize_var, Formula.realize_rel₂]

@[simp] theorem realize_fLow (a b c : α) :
    (fLow lt a b c).Realize v ↔ (fFirst lt a).Realize v ∧ (fFirst lt b).Realize v := by
  simp only [fLow, Formula.realize_inf]

end Builders

/-! ### Propositional builders -/

section PropB

variable {L' : Language} {α : Type}

/-- Majority of three formulas. -/
noncomputable def fMaj (a b c : L'.Formula α) : L'.Formula α := (a ⊓ b) ⊔ ((a ⊓ c) ⊔ (b ⊓ c))
/-- Exclusive or of three formulas. -/
noncomputable def fXor3 (a b c : L'.Formula α) : L'.Formula α := a.iff (b.iff c)

variable {M : Type} [L'.Structure M] (v : α → M)

@[simp] theorem realize_fMaj (a b c : L'.Formula α) :
    (fMaj a b c).Realize v ↔ Maj (a.Realize v) (b.Realize v) (c.Realize v) := by
  simp only [fMaj, Maj, Formula.realize_sup, Formula.realize_inf]

@[simp] theorem realize_fXor3 (a b c : L'.Formula α) :
    (fXor3 a b c).Realize v ↔ Xor3 (a.Realize v) (b.Realize v) (c.Realize v) := by
  simp only [fXor3, Xor3, Formula.realize_iff]

end PropB

/-! ### Vectors -/

/-- Realization of an atom of arity 5. -/
theorem realize_rel₅ {L' : Language} {α M : Type} [L'.Structure M] {R : L'.Relations 5}
    {t₁ t₂ t₃ t₄ t₅ : L'.Term α} {v : α → M} :
    (R.formula ![t₁, t₂, t₃, t₄, t₅]).Realize v ↔
      RelMap R ![t₁.realize v, t₂.realize v, t₃.realize v, t₄.realize v, t₅.realize v] := by
  rw [Formula.realize_rel, iff_eq_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem vec3_eta {M : Type} (i : Fin 3 → M) : ![i 0, i 1, i 2] = i := by
  funext j; fin_cases j <;> rfl
theorem vec4_eta {M : Type} (i : Fin 4 → M) : ![i 0, i 1, i 2, i 3] = i := by
  funext j; fin_cases j <;> rfl
theorem vec5_eta {M : Type} (i : Fin 5 → M) : ![i 0, i 1, i 2, i 3, i 4] = i := by
  funext j; fin_cases j <;> rfl

theorem forall_vec1 {M : Type} {P : (Fin 1 → M) → Prop} : (∀ i, P i) ↔ ∀ a, P ![a] := by
  constructor
  · intro h a; exact h _
  · intro h i
    have : i = ![i 0] := by funext j; fin_cases j; rfl
    rw [this]; exact h _

theorem exists_vec1 {M : Type} {P : (Fin 1 → M) → Prop} : (∃ i, P i) ↔ ∃ a, P ![a] := by
  constructor
  · rintro ⟨i, hi⟩
    have : i = ![i 0] := by funext j; fin_cases j; rfl
    exact ⟨i 0, this ▸ hi⟩
  · rintro ⟨a, ha⟩; exact ⟨_, ha⟩

theorem forall_vec2 {M : Type} {P : (Fin 2 → M) → Prop} : (∀ i, P i) ↔ ∀ a b, P ![a, b] := by
  constructor
  · intro h a b; exact h _
  · intro h i
    have : i = ![i 0, i 1] := by funext j; fin_cases j <;> rfl
    rw [this]; exact h _ _

theorem exists_vec2 {M : Type} {P : (Fin 2 → M) → Prop} :
    (∃ i, P i) ↔ ∃ a b, P ![a, b] := by
  constructor
  · rintro ⟨i, hi⟩
    have : i = ![i 0, i 1] := by funext j; fin_cases j <;> rfl
    exact ⟨i 0, i 1, this ▸ hi⟩
  · rintro ⟨a, b, ha⟩; exact ⟨_, ha⟩

/-! ### The step sentences -/

section Step

variable {A : Type} [L.Structure A] [LinearOrder A] (ρ σ : wB.Assignment A)

/-- Realization in the step structure. -/
abbrev RW2 {α : Type} (φ : W2.Formula α) (v : α → A) : Prop :=
  @Formula.Realize W2 A (wB.structure₂ (L := LB) ρ σ) α φ v

/-- The unfolding simp set for step formulas. -/
macro "w2_unfold" : tactic => `(tactic| simp only [RW2, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
  Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
  realize_rel₃, realize_rel₄, realize_rel₅, Formula.realize_equal, Term.realize_var, Formula.realize_iInf,
  Formula.realize_iSup, Sum.elim_inr, Sum.elim_inl, forall_vec1, exists_vec1, forall_vec2,
  exists_vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
  realize_fFirst, realize_fLast, realize_fSucc, realize_fFirst3, realize_fLast3, realize_fSucc3,
  realize_fLt3, realize_fLow, realize_fMaj, realize_fXor3, Formula.realize_top,
  Formula.realize_bot])

/-- The sentence of `SumSem`. -/
noncomputable def φSum : W2.Sentence :=
  fo% ∀ z, (c1 .DF)(z) →
    (∀ a b c, (fFirst3 (iS sLt))⟨a, b, c⟩ → ¬ (n4 .SK)(z, a, b, c)) ∧
    (∀ a b c, ∀ a' b' c', (fSucc3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      ((n4 .SK)(z, a', b', c') ↔
        fMaj⦃(c4 .VL)(z, a, b, c), (n3 .DL)(a, b, c), (n4 .SK)(z, a, b, c)⦄)) ∧
    (∀ a b c, (n4 .SM)(z, a, b, c) ↔
      fXor3⦃(c4 .VL)(z, a, b, c), (n3 .DL)(a, b, c), (n4 .SK)(z, a, b, c)⦄) ∧
    (∀ a b c, (fLast3 (iS sLt))⟨a, b, c⟩ →
      ¬ fMaj⦃(c4 .VL)(z, a, b, c), (n3 .DL)(a, b, c), (n4 .SK)(z, a, b, c)⦄)

theorem realize_φSum : RW2 ρ σ φSum default ↔ SumSem ρ σ := by
  rw [φSum]
  w2_unfold
  simp only [SumSem, V1, N1, N0, IsFirst3, IsFirst, IsLast3, IsLast, IsSucc3, IsSucc, Lt]
  exact Iff.rfl

/-! #### Builders for numbers -/

section NB

variable {α : Type}

/-- Same identifier bits. -/
noncomputable def fSameId (x y : α) : W2.Formula α :=
  fo%[x, y] ∀ w, (iS sIdBit)(x, w) ↔ (iS sIdBit)(y, w)

/-- `C_x < C_y`. -/
noncomputable def fLtCC (x y : α) : W2.Formula α :=
  fo%[x, y] ∃ a b c, ¬ (c4 .CA)(x, a, b, c) ∧ (c4 .CA)(y, a, b, c) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      ((c4 .CA)(x, a', b', c') ↔ (c4 .CA)(y, a', b', c'))
/-- `C_x = C_y`. -/
noncomputable def fEqCC (x y : α) : W2.Formula α :=
  fo%[x, y] ∀ a b c, (c4 .CA)(x, a, b, c) ↔ (c4 .CA)(y, a, b, c)
/-- `C_x = 0`. -/
noncomputable def fZC (x : α) : W2.Formula α :=
  fo%[x] ∀ a b c, ¬ (c4 .CA)(x, a, b, c)
/-- Signed `<` of constants. -/
noncomputable def fSLtCC (x y : α) : W2.Formula α :=
  fo%[x, y] ((iS sNeg)(x) ∧ ¬ (iS sNeg)(y) ∧ ¬ (fZC⟨x⟩ ∧ fZC⟨y⟩)) ∨
    (¬ (iS sNeg)(x) ∧ ¬ (iS sNeg)(y) ∧ fLtCC⟨x, y⟩) ∨
    ((iS sNeg)(x) ∧ (iS sNeg)(y) ∧ fLtCC⟨y, x⟩)
/-- Signed `=` of constants. -/
noncomputable def fSEqCC (x y : α) : W2.Formula α :=
  fo%[x, y] (fEqCC⟨x, y⟩ ∧ ((iS sNeg)(x) ↔ (iS sNeg)(y))) ∨ (fZC⟨x⟩ ∧ fZC⟨y⟩)
/-- Signed comparison of constants. -/
noncomputable def fSCmpCC : Cmp → α → α → W2.Formula α
  | .eq, x, y => fSEqCC x y
  | .lt, x, y => fSLtCC x y
  | .le, x, y => fSLtCC x y ⊔ fSEqCC x y
  | .ge, x, y => fSLtCC y x ⊔ fSEqCC x y
  | .gt, x, y => fSLtCC y x

/-- `SM_z < C_n`. -/
noncomputable def fLtSC (z n : α) : W2.Formula α :=
  fo%[z, n] ∃ a b c, ¬ (n4 .SM)(z, a, b, c) ∧ (c4 .CA)(n, a, b, c) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      ((n4 .SM)(z, a', b', c') ↔ (c4 .CA)(n, a', b', c'))
/-- `C_n < SM_z`. -/
noncomputable def fLtCS (n z : α) : W2.Formula α :=
  fo%[n, z] ∃ a b c, ¬ (c4 .CA)(n, a, b, c) ∧ (n4 .SM)(z, a, b, c) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      ((c4 .CA)(n, a', b', c') ↔ (n4 .SM)(z, a', b', c'))
/-- `SM_z = C_n`. -/
noncomputable def fEqSC (z n : α) : W2.Formula α :=
  fo%[z, n] ∀ a b c, (n4 .SM)(z, a, b, c) ↔ (c4 .CA)(n, a, b, c)
/-- Unsigned comparison of `SM_z` with `C_n`. -/
noncomputable def fCmpSC : Cmp → α → α → W2.Formula α
  | .eq, z, n => fEqSC z n
  | .lt, z, n => fLtSC z n
  | .le, z, n => fLtSC z n ⊔ fEqSC z n
  | .ge, z, n => fLtCS n z ⊔ fEqSC z n
  | .gt, z, n => fLtCS n z

/-- `C_n < VL'_z`. -/
noncomputable def fLtCV (n z : α) : W2.Formula α :=
  fo%[n, z] ∃ a b c, ¬ (c4 .CA)(n, a, b, c) ∧ (n4 .VL)(z, a, b, c) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      ((c4 .CA)(n, a', b', c') ↔ (n4 .VL)(z, a', b', c'))
/-- `C_n < RV_{t,z}`. -/
noncomputable def fLtCR (n t z : α) : W2.Formula α :=
  fo%[n, t, z] ∃ a b c, ¬ (c4 .CA)(n, a, b, c) ∧ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a, b, c)) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      ((c4 .CA)(n, a', b', c') ↔ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a', b', c')))
/-- `VL'_z` is big. -/
noncomputable def fBigV (z : α) : W2.Formula α :=
  fo%[z] (∃ a b c, (n4 .VL)(z, a, b, c)) ∧ ∀ n, (iS (sKind .cAtom))(n) → fLtCV⟨n, z⟩
/-- `RV_{t,z}` is big. -/
noncomputable def fBigR (t z : α) : W2.Formula α :=
  fo%[t, z] (∃ a b c, ¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a, b, c)) ∧
    ∀ n, (iS (sKind .cAtom))(n) → fLtCR⟨n, t, z⟩
/-- `Lo RV_{t,z} < Lo RV_{t,z'}`. -/
noncomputable def fLoLtR (t z z' : α) : W2.Formula α :=
  fo%[t, z, z'] ∃ a b c,
    ¬ ((fLow (iS sLt))⟨a, b, c⟩ ∧ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a, b, c))) ∧
    ((fLow (iS sLt))⟨a, b, c⟩ ∧ (¬ (iS sReset)(t, z') ∧ (n4 .SM)(z', a, b, c))) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      (((fLow (iS sLt))⟨a', b', c'⟩ ∧ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a', b', c'))) ↔
        ((fLow (iS sLt))⟨a', b', c'⟩ ∧ (¬ (iS sReset)(t, z') ∧ (n4 .SM)(z', a', b', c'))))
/-- `Lo RV_{t,z} = Lo RV_{t,z'}`. -/
noncomputable def fLoEqR (t z z' : α) : W2.Formula α :=
  fo%[t, z, z'] ∀ a b c,
    ((fLow (iS sLt))⟨a, b, c⟩ ∧ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a, b, c))) ↔
      ((fLow (iS sLt))⟨a, b, c⟩ ∧ (¬ (iS sReset)(t, z') ∧ (n4 .SM)(z', a, b, c)))
/-- `Lo VL'_z < Lo VL'_z'`. -/
noncomputable def fLoLtV (z z' : α) : W2.Formula α :=
  fo%[z, z'] ∃ a b c,
    ¬ ((fLow (iS sLt))⟨a, b, c⟩ ∧ (n4 .VL)(z, a, b, c)) ∧
    ((fLow (iS sLt))⟨a, b, c⟩ ∧ (n4 .VL)(z', a, b, c)) ∧
    ∀ a' b' c', (fLt3 (iS sLt))⟨a, b, c, a', b', c'⟩ →
      (((fLow (iS sLt))⟨a', b', c'⟩ ∧ (n4 .VL)(z, a', b', c')) ↔
        ((fLow (iS sLt))⟨a', b', c'⟩ ∧ (n4 .VL)(z', a', b', c')))
/-- `Lo VL'_z = Lo VL'_z'`. -/
noncomputable def fLoEqV (z z' : α) : W2.Formula α :=
  fo%[z, z'] ∀ a b c,
    ((fLow (iS sLt))⟨a, b, c⟩ ∧ (n4 .VL)(z, a, b, c)) ↔
      ((fLow (iS sLt))⟨a, b, c⟩ ∧ (n4 .VL)(z', a, b, c))

end NB

section NBR

variable {α : Type} (v : α → A)

theorem RW2_sup (φ ψ : W2.Formula α) : RW2 ρ σ (φ ⊔ ψ) v ↔ RW2 ρ σ φ v ∨ RW2 ρ σ ψ v :=
  @Formula.realize_sup W2 A (wB.structure₂ (L := LB) ρ σ) α φ ψ v

theorem RW2_inf (φ ψ : W2.Formula α) : RW2 ρ σ (φ ⊓ ψ) v ↔ RW2 ρ σ φ v ∧ RW2 ρ σ ψ v :=
  @Formula.realize_inf W2 A (wB.structure₂ (L := LB) ρ σ) α φ ψ v

theorem realize_fSameId (x y : α) : RW2 ρ σ (fSameId x y) v ↔ SameId (v x) (v y) := by
  simp only [fSameId]; w2_unfold; simp only [SameId]; exact Iff.rfl

theorem realize_fLtCC (x y : α) :
    RW2 ρ σ (fLtCC x y) v ↔ NLt (N1 ρ .CA (v x)) (N1 ρ .CA (v y)) := by
  simp only [fLtCC]; w2_unfold; simp only [NLt, N1, Lt3, Lt]; exact Iff.rfl

theorem realize_fEqCC (x y : α) :
    RW2 ρ σ (fEqCC x y) v ↔ NEq (N1 ρ .CA (v x)) (N1 ρ .CA (v y)) := by
  simp only [fEqCC]; w2_unfold; simp only [NEq, N1]; exact Iff.rfl

theorem realize_fZC (x : α) : RW2 ρ σ (fZC x) v ↔ NZ (N1 ρ .CA (v x)) := by
  simp only [fZC]; w2_unfold; simp only [NZ, N1]; exact Iff.rfl

theorem realize_fSLtCC (x y : α) :
    RW2 ρ σ (fSLtCC x y) v ↔
      SLt (R1 sNeg (v x)) (N1 ρ .CA (v x)) (R1 sNeg (v y)) (N1 ρ .CA (v y)) := by
  have e1 := realize_fZC ρ σ v x
  have e2 := realize_fZC ρ σ v y
  have e3 := realize_fLtCC ρ σ v x y
  have e4 := realize_fLtCC ρ σ v y x
  simp only [RW2] at e1 e2 e3 e4
  simp only [fSLtCC]; w2_unfold
  rw [e1, e2, e3, e4]; simp only [SLt]; exact Iff.rfl

theorem realize_fSEqCC (x y : α) :
    RW2 ρ σ (fSEqCC x y) v ↔
      SEq (R1 sNeg (v x)) (N1 ρ .CA (v x)) (R1 sNeg (v y)) (N1 ρ .CA (v y)) := by
  have e1 := realize_fZC ρ σ v x
  have e2 := realize_fZC ρ σ v y
  have e3 := realize_fEqCC ρ σ v x y
  simp only [RW2] at e1 e2 e3
  simp only [fSEqCC]; w2_unfold
  rw [e1, e2, e3]; simp only [SEq]; exact Iff.rfl

theorem realize_fSCmpCC (c : Cmp) (x y : α) :
    RW2 ρ σ (fSCmpCC c x y) v ↔
      SCmp c (R1 sNeg (v x)) (N1 ρ .CA (v x)) (R1 sNeg (v y)) (N1 ρ .CA (v y)) := by
  cases c <;> simp only [fSCmpCC, SCmp, RW2_sup, realize_fSLtCC, realize_fSEqCC]

theorem realize_fLtSC (z n : α) :
    RW2 ρ σ (fLtSC z n) v ↔ NLt (N1 σ .SM (v z)) (N1 ρ .CA (v n)) := by
  simp only [fLtSC]; w2_unfold; simp only [NLt, N1, Lt3, Lt]; exact Iff.rfl

theorem realize_fLtCS (n z : α) :
    RW2 ρ σ (fLtCS n z) v ↔ NLt (N1 ρ .CA (v n)) (N1 σ .SM (v z)) := by
  simp only [fLtCS]; w2_unfold; simp only [NLt, N1, Lt3, Lt]; exact Iff.rfl

theorem realize_fEqSC (z n : α) :
    RW2 ρ σ (fEqSC z n) v ↔ NEq (N1 σ .SM (v z)) (N1 ρ .CA (v n)) := by
  simp only [fEqSC]; w2_unfold; simp only [NEq, N1]; exact Iff.rfl

theorem realize_fCmpSC (c : Cmp) (z n : α) :
    RW2 ρ σ (fCmpSC c z n) v ↔ NCmp c (N1 σ .SM (v z)) (N1 ρ .CA (v n)) := by
  cases c <;> simp only [fCmpSC, NCmp, RW2_sup, realize_fLtSC, realize_fLtCS, realize_fEqSC]

theorem realize_fBigV (z : α) : RW2 ρ σ (fBigV z) v ↔ Big ρ (N1 σ .VL (v z)) := by
  simp only [fBigV, fLtCV]; w2_unfold; simp only [Big, NLt, N1, Lt3, Lt, Kd]; exact Iff.rfl

theorem realize_fBigR (t z : α) : RW2 ρ σ (fBigR t z) v ↔ Big ρ (RV σ (v t) (v z)) := by
  simp only [fBigR, fLtCR]; w2_unfold; simp only [Big, NLt, N1, RV, Lt3, Lt, Kd]; exact Iff.rfl

theorem realize_fLoLtR (t z z' : α) :
    RW2 ρ σ (fLoLtR t z z') v ↔ NLt (Lo (RV σ (v t) (v z))) (Lo (RV σ (v t) (v z'))) := by
  simp only [fLoLtR]; w2_unfold
  simp only [NLt, Lo, RV, N1, Lt3, Lt, IsLow, IsFirst]; exact Iff.rfl

theorem realize_fLoEqR (t z z' : α) :
    RW2 ρ σ (fLoEqR t z z') v ↔ NEq (Lo (RV σ (v t) (v z))) (Lo (RV σ (v t) (v z'))) := by
  simp only [fLoEqR]; w2_unfold
  simp only [NEq, Lo, RV, N1, IsLow, IsFirst]; exact Iff.rfl

theorem realize_fLoLtV (z z' : α) :
    RW2 ρ σ (fLoLtV z z') v ↔ NLt (Lo (N1 σ .VL (v z))) (Lo (N1 σ .VL (v z'))) := by
  simp only [fLoLtV]; w2_unfold
  simp only [NLt, Lo, N1, Lt3, Lt, IsLow, IsFirst]; exact Iff.rfl

theorem realize_fLoEqV (z z' : α) :
    RW2 ρ σ (fLoEqV z z') v ↔ NEq (Lo (N1 σ .VL (v z))) (Lo (N1 σ .VL (v z'))) := by
  simp only [fLoEqV]; w2_unfold
  simp only [NEq, Lo, N1, IsLow, IsFirst]; exact Iff.rfl

theorem realize_ite_tb {β : Type} {L' : Language} {M : Type} [L'.Structure M] (P : Prop)
    [Decidable P] (w : β → M) :
    (if P then (⊤ : L'.Formula β) else ⊥).Realize w ↔ P := by
  split_ifs with hP <;> simp [hP]

end NBR

/-! #### The global step sentences -/

/-- The sentence of `EventSem`. -/
noncomputable def φEvent : W2.Sentence :=
  fo% (∀ a a', (iS (sKind .pAttr))(a) → (iS (sKind .pAttr))(a') → fSameId⟨a, a'⟩ →
      ((n1 .EU)(a) ↔ (n1 .EU)(a')) ∧ ((n1 .EB)(a) ↔ (n1 .EB)(a')) ∧
      (∀ b, (n2 .EP)(a, b) ↔ (n2 .EP)(a', b)) ∧ (∀ b, (n2 .EG)(a, b) ↔ (n2 .EG)(a', b))) ∧
    (∀ a, (iS (sKind .pAttr))(a) →
      ((n1 .EU)(a) ∧ ¬ (n1 .EB)(a) ∧ (∀ b, ¬ (n2 .EP)(a, b)) ∧ (∀ b, ¬ (n2 .EG)(a, b))) ∨
      (¬ (n1 .EU)(a) ∧ (n1 .EB)(a) ∧ (∀ b, ¬ (n2 .EP)(a, b)) ∧ (∀ b, ¬ (n2 .EG)(a, b))) ∨
      (¬ (n1 .EU)(a) ∧ ¬ (n1 .EB)(a) ∧ (∃ b, (iS (sKind .pAttr))(b) ∧ (n2 .EP)(a, b) ∧
        ∀ b', (n2 .EP)(a, b') → b' ≐ b) ∧ (∀ b, ¬ (n2 .EG)(a, b))) ∨
      (¬ (n1 .EU)(a) ∧ ¬ (n1 .EB)(a) ∧ (∀ b, ¬ (n2 .EP)(a, b)) ∧
        (∃ b, (iS (sKind .pAttr))(b) ∧ (n2 .EG)(a, b) ∧ ∀ b', (n2 .EG)(a, b') → b' ≐ b))) ∧
    (∀ m, (n1 .TY)(m) → (iS (sKind .pType))(m)) ∧
    (∀ m m', (n1 .TY)(m) → (n1 .TY)(m') → fSameId⟨m, m'⟩)

theorem realize_φEvent : RW2 ρ σ φEvent default ↔ EventSem σ := by
  rw [φEvent]
  w2_unfold
  simp only [realize_fSameId, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  simp only [EventSem, V1, V2, Kd]
  exact Iff.rfl

/-- The formula of `AttrSem`. -/
noncomputable def fAttr {α : Type} (n : α) : W2.Formula α :=
  fo%[n] ((n1 .EB)(n) ∧ ⋀ c : Cmp, (iS (sOp c))(n) → (if c = .lt ∨ c = .le then ⊤ᶠ else ⊥ᶠ)) ∨
    (∃ b, (n2 .EP)(n, b) ∧ ⋀ c : Cmp, (iS (sOp c))(n) → (fSCmpCC c)⟨b, n⟩) ∨
    (∃ b, (n2 .EG)(n, b) ∧ ⋀ c : Cmp, (iS (sOp c))(n) →
      (((if c = .gt ∨ c = .ge then ⊤ᶠ else ⊥ᶠ) ∧ (fSLtCC⟨n, b⟩ ∨ fSEqCC⟨n, b⟩)) ∨
        ((if c = .lt ∨ c = .le then ⊤ᶠ else ⊥ᶠ) ∧ fSLtCC⟨b, n⟩)))

theorem realize_fAttr {α : Type} (v : α → A) (n : α) :
    RW2 ρ σ (fAttr n) v ↔ AttrSem ρ σ (v n) := by
  simp only [fAttr]
  w2_unfold
  simp only [realize_ite_tb, realize_fSCmpCC, realize_fSLtCC, realize_fSEqCC, Sum.elim_inr,
    Sum.elim_inl, Matrix.cons_val_zero]
  simp only [AttrSem, OpIs, V1, V2, R1]
  exact Iff.rfl

/-- The sentence of `PredSem`. -/
noncomputable def φPred : W2.Sentence :=
  fo% ∀ n,
    ((iS (sKind .pTop))(n) → (n1 .PT)(n)) ∧
    ((iS (sKind .pType))(n) → ((n1 .PT)(n) ↔ ∃ m, (n1 .TY)(m) ∧ fSameId⟨m, n⟩)) ∧
    ((iS (sKind .pAttr))(n) → ((n1 .PT)(n) ↔ ¬ (n1 .EU)(n) ∧ fAttr⟨n⟩)) ∧
    ((iS (sKind .pInter))(n) → ((n1 .PT)(n) ↔
      ∀ l r, (iS sLeft)(n, l) → (iS sRight)(n, r) → (n1 .PT)(l) ∧ (n1 .PT)(r))) ∧
    ((iS (sKind .pCompl))(n) → ((n1 .PT)(n) ↔ ∀ c, (iS sLeft)(n, c) → ¬ (n1 .PT)(c)))

theorem realize_φPred : RW2 ρ σ φPred default ↔ PredSem ρ σ := by
  rw [φPred]
  w2_unfold
  simp only [realize_fSameId, realize_fAttr, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  simp only [PredSem, V1, Kd, R2]
  exact Iff.rfl

/-- The sentence of `GuardSem`. -/
noncomputable def φGuard : W2.Sentence :=
  fo% ∀ n,
    ((iS (sKind .cTop))(n) → (n1 .GT)(n) ∧ (n1 .GD)(n)) ∧
    ((iS (sKind .cAtom))(n) → ((n1 .GD)(n) ↔ ∀ z, (iS sAclock)(n, z) → (c1 .DF)(z)) ∧
      ((n1 .GT)(n) ↔ ∀ z, (iS sAclock)(n, z) → (c1 .DF)(z) ∧
        ⋀ c : Cmp, (iS (sOp c))(n) → (fCmpSC c)⟨z, n⟩)) ∧
    ((iS (sKind .cAnd))(n) → ((n1 .GT)(n) ↔ ∀ l r, (iS sLeft)(n, l) → (iS sRight)(n, r) →
        (n1 .GT)(l) ∧ (n1 .GT)(r)) ∧
      ((n1 .GD)(n) ↔ ∀ l r, (iS sLeft)(n, l) → (iS sRight)(n, r) → (n1 .GD)(l) ∧ (n1 .GD)(r))) ∧
    ((iS (sKind .cOr))(n) → ((n1 .GT)(n) ↔ ∀ l r, (iS sLeft)(n, l) → (iS sRight)(n, r) →
        (n1 .GT)(l) ∨ (n1 .GT)(r)) ∧
      ((n1 .GD)(n) ↔ ∀ l r, (iS sLeft)(n, l) → (iS sRight)(n, r) → (n1 .GD)(l) ∧ (n1 .GD)(r)))

theorem realize_φGuard : RW2 ρ σ φGuard default ↔ GuardSem ρ σ := by
  rw [φGuard]
  w2_unfold
  simp only [realize_fCmpSC, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  simp only [GuardSem, OpIs, V1, N1, Kd, R2, R1]
  exact Iff.rfl

/-- The sentence of `CopySem`. -/
noncomputable def φCopy : W2.Sentence :=
  fo% (∀ a b c, (n3 .QB)(a, b, c) ↔ (c3 .QB)(a, b, c)) ∧
    (∀ x a b c, (n4 .QA)(x, a, b, c) ↔ (c4 .QA)(x, a, b, c)) ∧
    (∀ x a b c, (n4 .CA)(x, a, b, c) ↔ (c4 .CA)(x, a, b, c)) ∧
    (∀ x e a b c, (n5 .T1)(x, e, a, b, c) ↔ (c5 .T1)(x, e, a, b, c)) ∧
    (∀ x e a b c, (n5 .K1)(x, e, a, b, c) ↔ (c5 .K1)(x, e, a, b, c)) ∧
    (∀ x e a b c, (n5 .T2)(x, e, a, b, c) ↔ (c5 .T2)(x, e, a, b, c)) ∧
    (∀ x e a b c, (n5 .K2)(x, e, a, b, c) ↔ (c5 .K2)(x, e, a, b, c))

/-- The sentence `∃ p, DL p`. -/
noncomputable def φDL : W2.Sentence := fo% ∃ a b c, (n3 .DL)(a, b, c)

theorem realize_φDL : RW2 ρ σ φDL default ↔ ∃ p, N0 σ .DL p := by
  rw [φDL]; w2_unfold; simp only [N0]; exact Iff.rfl

/-! #### The sentence of the transitions -/

/-- Different resets. -/
noncomputable def fResetsDiff {α : Type} (t t' : α) : W2.Formula α :=
  fo%[t, t'] ∃ z, ¬ ((iS sReset)(t, z) ↔ (iS sReset)(t', z))

/-- The region check. -/
noncomputable def fRegion {α : Type} (t : α) : W2.Formula α :=
  fo%[t] (∀ z, (n1 .DF)(z) →
      (fBigV⟨z⟩ ↔ fBigR⟨t, z⟩) ∧
      (¬ fBigR⟨t, z⟩ →
        (∀ a b c, ¬ (fLow (iS sLt))⟨a, b, c⟩ →
          ((n4 .VL)(z, a, b, c) ↔ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a, b, c)))) ∧
        ((∀ a b c, (fLow (iS sLt))⟨a, b, c⟩ → ¬ (n4 .VL)(z, a, b, c)) ↔
          (∀ a b c, (fLow (iS sLt))⟨a, b, c⟩ →
            ¬ (¬ (iS sReset)(t, z) ∧ (n4 .SM)(z, a, b, c)))))) ∧
    (∀ z z', (n1 .DF)(z) → (n1 .DF)(z') → ¬ fBigR⟨t, z⟩ → ¬ fBigR⟨t, z'⟩ →
      ((fLoLtR⟨t, z, z'⟩ ∨ fLoEqR⟨t, z, z'⟩) ↔ (fLoLtV⟨z, z'⟩ ∨ fLoEqV⟨z, z'⟩)))

/-- The normal update. -/
noncomputable def fUpd {α : Type} (t t' : α) : W2.Formula α :=
  fo%[t, t'] (∀ q, (n1 .ST)(q) ↔ (iS sDst)(t, q)) ∧ (∀ q, (n1 .ST2)(q) ↔ (iS sDst)(t', q)) ∧
    (∀ z, (n1 .DF)(z) ↔ (c1 .DF)(z) ∨ (iS sReset)(t, z)) ∧ fRegion⟨t⟩

/-- The step with two chosen transitions. -/
noncomputable def fStepT {α : Type} (t t' : α) : W2.Formula α :=
  fo%[t, t'] (iS (sKind .trans))(t) ∧ (iS (sKind .trans))(t') ∧
    (∀ q, (iS sSrc)(t, q) → (c1 .ST)(q)) ∧ (∀ q, (iS sSrc)(t', q) → (c1 .ST2)(q)) ∧
    (∀ x, (iS sLabel)(t, x) ↔ (iS sLabel)(t', x)) ∧
    (∀ r, (iS sPRoot)(t, r) → (n1 .PT)(r)) ∧ (∀ r, (iS sPRoot)(t', r) → (n1 .PT)(r)) ∧
    (∀ g, (iS sGRoot)(t, g) → (n1 .GT)(g) ∧ (n1 .GD)(g)) ∧
    (∀ g, (iS sGRoot)(t', g) → (n1 .GT)(g) ∧ (n1 .GD)(g)) ∧
    ((fResetsDiff⟨t, t'⟩ ∧ ∃ x, (n1 .BD)(x)) ∨
      (¬ fResetsDiff⟨t, t'⟩ ∧ (∀ x, ¬ (n1 .BD)(x)) ∧ fUpd⟨t, t'⟩))

theorem realize_fResetsDiff {α : Type} (v : α → A) (t t' : α) :
    RW2 ρ σ (fResetsDiff t t') v ↔ ResetsDiff (v t) (v t') := by
  simp only [fResetsDiff]; w2_unfold; simp only [ResetsDiff]; exact Iff.rfl

theorem realize_fRegion {α : Type} (v : α → A) (t : α) :
    RW2 ρ σ (fRegion t) v ↔ RegionSem ρ σ (v t) := by
  simp only [fRegion]
  w2_unfold
  simp only [realize_fBigV, realize_fBigR, realize_fLoLtR, realize_fLoEqR, realize_fLoLtV,
    realize_fLoEqV, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  simp only [RegionSem, RV, N1, V1, IsLow, IsFirst]
  exact Iff.rfl

theorem realize_fUpd {α : Type} (v : α → A) (t t' : α) :
    RW2 ρ σ (fUpd t t') v ↔ UpdSem ρ σ (v t) (v t') := by
  simp only [fUpd]
  w2_unfold
  simp only [realize_fRegion, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero]
  simp only [UpdSem, V1, R2]
  exact Iff.rfl

theorem realize_fStepT {α : Type} (v : α → A) (t t' : α) :
    RW2 ρ σ (fStepT t t') v ↔ StepT ρ σ (v t) (v t') := by
  simp only [fStepT]
  w2_unfold
  simp only [realize_fResetsDiff, realize_fUpd, Sum.elim_inr, Sum.elim_inl,
    Matrix.cons_val_zero]
  simp only [StepT, V1, R2, Kd]
  exact Iff.rfl

/-- **The step sentence.** -/
noncomputable def φStep : W2.Sentence :=
  φCopy ⊓ (φDL ⊓ (φSum ⊓ (φEvent ⊓ (φPred ⊓ (φGuard ⊓ fo% ∃ t t', fStepT⟨t, t'⟩)))))

theorem realize_φCopy : RW2 ρ σ φCopy default ↔ CopySem ρ σ := by
  rw [φCopy]
  w2_unfold
  simp only [realize_rel₅, Term.realize_var, Sum.elim_inr, vec3_eta, vec4_eta, vec5_eta]
  simp only [CopySem]
  exact Iff.rfl

theorem realize_φStep : RW2 ρ σ φStep default ↔ StepSem ρ σ := by
  simp only [φStep, RW2_inf, realize_φCopy, realize_φDL, realize_φSum, realize_φEvent,
    realize_φPred, realize_φGuard]
  simp only [StepSem]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  w2_unfold
  simp only [realize_fStepT, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

end Step

/-! ### The source and target sentences -/

section SrcTgt

variable {A : Type} [L.Structure A] [LinearOrder A] (ρ : wB.Assignment A)

/-- Realization in the source/target structure. -/
abbrev RW1 {α : Type} (φ : W1.Formula α) (v : α → A) : Prop :=
  @Formula.Realize W1 A (wB.structure₁ (L := LB) ρ) α φ v

/-- An input symbol in `W1`, with its structure. -/
macro "w1_unfold" : tactic => `(tactic| simp only [RW1, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
  Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
  realize_rel₃, realize_rel₄, realize_rel₅, Formula.realize_equal, Term.realize_var,
  Formula.realize_iInf, Formula.realize_iSup, Sum.elim_inr, Sum.elim_inl, forall_vec1,
  exists_vec1, forall_vec2, exists_vec2, Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.head_cons, realize_fFirst, realize_fLast, realize_fSucc, realize_fFirst3, realize_fLast3,
  realize_fSucc3, realize_fLt3, realize_fLow, realize_fMaj, realize_fXor3, Formula.realize_top,
  Formula.realize_bot])

/-- The language map from `L` to `W1`. -/
def toW1 : L →ᴸ W1 := (LHom.sumInl : LB →ᴸ W1).comp (LHom.sumInl : L →ᴸ LB)

theorem toW1_isExpansionOn :
    @LHom.IsExpansionOn _ _ toW1 A _ (wB.structure₁ (L := LB) ρ) := by
  letI := wB.structure₁ (L := LB) ρ
  refine ⟨fun {n} f x => isEmptyElim f, fun {n} r x => ?_⟩
  rfl

/-- The well-formedness sentence, in `W1`. -/
noncomputable def φWF : W1.Sentence := toW1.onSentence wfSentence

theorem realize_φWF : RW1 ρ φWF default ↔ A ⊨ wfSentence := by
  letI := wB.structure₁ (L := LB) ρ
  haveI := toW1_isExpansionOn ρ
  exact LHom.realize_onSentence (M := A) toW1 wfSentence

/-- The previous row of tableau `T1`. -/
noncomputable def fPrev1 {α : Type} (a e x y z : α) : W1.Formula α :=
  fo%[a, e, x, y, z] ∃ e', (fSucc (iS1 sLt))⟨e, e'⟩ ∧
    ∃ x' y' z', (fSucc3 (iS1 sLt))⟨x', y', z', x, y, z⟩ ∧ (u5 .T1)(a, e', x', y', z')
/-- The previous row of tableau `T2`. -/
noncomputable def fPrev2 {α : Type} (a e x y z : α) : W1.Formula α :=
  fo%[a, e, x, y, z] ∃ e', (fSucc (iS1 sLt))⟨e, e'⟩ ∧
    ∃ x' y' z', (fSucc3 (iS1 sLt))⟨x', y', z', x, y, z⟩ ∧ (u5 .T2)(a, e', x', y', z')

/-- The Horner tableau checking `den * q = Q`. -/
noncomputable def fH1 {α : Type} (a : α) : W1.Formula α :=
  fo%[a] ∀ e, ∀ x y z,
    ((fFirst3 (iS1 sLt))⟨x, y, z⟩ → ¬ (u5 .K1)(a, e, x, y, z)) ∧
    (∀ x2 y2 z2, (fSucc3 (iS1 sLt))⟨x, y, z, x2, y2, z2⟩ →
      ((u5 .K1)(a, e, x2, y2, z2) ↔ fMaj⦃fPrev1⟨a, e, x, y, z⟩,
        (iS1 sDenBit)(a, e) ∧ (u4 .QA)(a, x, y, z), (u5 .K1)(a, e, x, y, z)⦄)) ∧
    ((u5 .T1)(a, e, x, y, z) ↔ fXor3⦃fPrev1⟨a, e, x, y, z⟩,
        (iS1 sDenBit)(a, e) ∧ (u4 .QA)(a, x, y, z), (u5 .K1)(a, e, x, y, z)⦄) ∧
    ((fLast3 (iS1 sLt))⟨x, y, z⟩ → ¬ fMaj⦃fPrev1⟨a, e, x, y, z⟩,
        (iS1 sDenBit)(a, e) ∧ (u4 .QA)(a, x, y, z), (u5 .K1)(a, e, x, y, z)⦄) ∧
    ((fLast3 (iS1 sLt))⟨x, y, z⟩ → ∀ e', (fSucc (iS1 sLt))⟨e, e'⟩ → ¬ (u5 .T1)(a, e', x, y, z)) ∧
    ((fFirst (iS1 sLt))⟨e⟩ → ((u5 .T1)(a, e, x, y, z) ↔ (u3 .QB)(x, y, z)))

/-- The Horner tableau checking `num * q = C`. -/
noncomputable def fH2 {α : Type} (a : α) : W1.Formula α :=
  fo%[a] ∀ e, ∀ x y z,
    ((fFirst3 (iS1 sLt))⟨x, y, z⟩ → ¬ (u5 .K2)(a, e, x, y, z)) ∧
    (∀ x2 y2 z2, (fSucc3 (iS1 sLt))⟨x, y, z, x2, y2, z2⟩ →
      ((u5 .K2)(a, e, x2, y2, z2) ↔ fMaj⦃fPrev2⟨a, e, x, y, z⟩,
        (iS1 sNumBit)(a, e) ∧ (u4 .QA)(a, x, y, z), (u5 .K2)(a, e, x, y, z)⦄)) ∧
    ((u5 .T2)(a, e, x, y, z) ↔ fXor3⦃fPrev2⟨a, e, x, y, z⟩,
        (iS1 sNumBit)(a, e) ∧ (u4 .QA)(a, x, y, z), (u5 .K2)(a, e, x, y, z)⦄) ∧
    ((fLast3 (iS1 sLt))⟨x, y, z⟩ → ¬ fMaj⦃fPrev2⟨a, e, x, y, z⟩,
        (iS1 sNumBit)(a, e) ∧ (u4 .QA)(a, x, y, z), (u5 .K2)(a, e, x, y, z)⦄) ∧
    ((fLast3 (iS1 sLt))⟨x, y, z⟩ → ∀ e', (fSucc (iS1 sLt))⟨e, e'⟩ → ¬ (u5 .T2)(a, e', x, y, z)) ∧
    ((fFirst (iS1 sLt))⟨e⟩ → ((u5 .T2)(a, e, x, y, z) ↔ (u4 .CA)(a, x, y, z)))

theorem realize_fPrev1 {α : Type} (v : α → A) (a e x y z : α) :
    RW1 ρ (fPrev1 a e x y z) v ↔ ∃ e', IsSucc (v e) e' ∧ ∃ p', IsSucc3 p' ![v x, v y, v z] ∧
      N2 ρ .T1 (v a) e' p' := by
  simp only [fPrev1]; w1_unfold
  simp only [IsSucc, IsSucc3, IsLast, IsFirst, N2, Lt, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  exact Iff.rfl

theorem realize_fPrev2 {α : Type} (v : α → A) (a e x y z : α) :
    RW1 ρ (fPrev2 a e x y z) v ↔ ∃ e', IsSucc (v e) e' ∧ ∃ p', IsSucc3 p' ![v x, v y, v z] ∧
      N2 ρ .T2 (v a) e' p' := by
  simp only [fPrev2]; w1_unfold
  simp only [IsSucc, IsSucc3, IsLast, IsFirst, N2, Lt, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  exact Iff.rfl

theorem realize_fH1 {α : Type} (v : α → A) (a : α) :
    RW1 ρ (fH1 a) v ↔ HornerSem (fun e => R2 sDenBit (v a) e) (N1 ρ .QA (v a)) (N0 ρ .QB)
      (N2 ρ .T1 (v a)) (N2 ρ .K1 (v a)) := by
  simp only [fH1]; w1_unfold
  simp only [realize_fPrev1, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero]
  simp only [HornerSem, IsSucc, IsSucc3, IsLast3, IsFirst3, IsLast, IsFirst, N0, N1, N2, R2, Lt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact Iff.rfl

theorem realize_fH2 {α : Type} (v : α → A) (a : α) :
    RW1 ρ (fH2 a) v ↔ HornerSem (fun e => R2 sNumBit (v a) e) (N1 ρ .QA (v a)) (N1 ρ .CA (v a))
      (N2 ρ .T2 (v a)) (N2 ρ .K2 (v a)) := by
  simp only [fH2]; w1_unfold
  simp only [realize_fPrev2, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero]
  simp only [HornerSem, IsSucc, IsSucc3, IsLast3, IsFirst3, IsLast, IsFirst, N0, N1, N2, R2, Lt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact Iff.rfl

/-- The sentence of `ConstSem`. -/
noncomputable def φConst : W1.Sentence :=
  fo% (∃ x y z, (u3 .QB)(x, y, z)) ∧
    ∀ a, (iS1 (sKind .pAttr))(a) ∨ (iS1 (sKind .cAtom))(a) →
      fH1⟨a⟩ ∧ fH2⟨a⟩ ∧
      ((iS1 (sKind .cAtom))(a) → ∀ x y z, (fLow (iS1 sLt))⟨x, y, z⟩ → ¬ (u4 .CA)(a, x, y, z))

theorem realize_φConst : RW1 ρ φConst default ↔ ConstSem ρ := by
  rw [φConst]; w1_unfold
  simp only [realize_fH1, realize_fH2, Sum.elim_inr, Matrix.cons_val_zero]
  simp only [ConstSem, N0, N1, IsLow, IsFirst, Kd, Lt]
  exact Iff.rfl

/-- The sentence of `InitSem`. -/
noncomputable def φInit : W1.Sentence :=
  fo% (∀ q, (u1 .ST)(q) ↔ (iS1 sInit)(q)) ∧ (∀ q, (u1 .ST2)(q) ↔ (iS1 sInit)(q)) ∧
    (∀ z, ¬ (u1 .DF)(z)) ∧ (∀ x, ¬ (u1 .BD)(x))

theorem realize_φInit : RW1 ρ φInit default ↔ InitSem ρ := by
  rw [φInit]; w1_unfold
  simp only [InitSem, V1, R1]
  exact Iff.rfl

/-- The source sentence. -/
noncomputable def φSrc : W1.Sentence := (∼ φWF) ⊔ (φWF ⊓ (φInit ⊓ φConst))

/-- The target sentence. -/
noncomputable def φTgt : W1.Sentence := (∼ φWF) ⊔ fo% ∃ x, (u1 .BD)(x)

theorem realize_φSrc : RW1 ρ φSrc default ↔ SrcSem ρ := by
  have e1 := realize_φWF ρ
  have e2 := realize_φInit ρ
  have e3 := realize_φConst ρ
  simp only [RW1] at e1 e2 e3
  simp only [φSrc, RW1, Formula.realize_sup, Formula.realize_inf, Formula.realize_not, e1, e2, e3,
    SrcSem]

theorem realize_φTgt : RW1 ρ φTgt default ↔ TgtSem ρ := by
  have e1 := realize_φWF ρ
  simp only [RW1] at e1
  simp only [φTgt, RW1, Formula.realize_sup, Formula.realize_not, e1, TgtSem]
  w1_unfold
  simp only [V1]
  exact Iff.rfl

end SrcTgt

/-! ### The specification -/

/-- **The SO(TC) specification** of the structures that are junk or fail to
have synchronous resets. -/
noncomputable def wSpec : SOTCSpec L where
  B := wB
  step := φStep
  src := φSrc
  tgt := φTgt

section SpecSem

variable {A : Type} [L.Structure A] [LinearOrder A]

theorem wSpec_step (ρ σ : wB.Assignment A) : wSpec.Step ρ σ ↔ StepSem ρ σ :=
  realize_φStep ρ σ

theorem wSpec_src (ρ : wB.Assignment A) : wSpec.IsSrc ρ ↔ SrcSem ρ := realize_φSrc ρ

theorem wSpec_tgt (ρ : wB.Assignment A) : wSpec.IsTgt ρ ↔ TgtSem ρ := realize_φTgt ρ

end SpecSem

end Proof
