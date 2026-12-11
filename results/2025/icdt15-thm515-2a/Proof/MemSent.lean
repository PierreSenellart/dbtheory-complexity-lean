import Proof.MemBase

/-!
# Membership: the defining sentences of the expansion
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

/-- The base vocabulary with `n` copies of the block. -/
abbrev Lc (n : ℕ) : Language := (Spec.L.sum Language.order).sum (bB.replicate n).lang

/-- A symbol of the instance. -/
abbrev cS {n k : ℕ} (R : Spec.L.Relations k) : (Lc n).Relations k := Sum.inl (Sum.inl R)

/-- The relation of the `i`-th copy. -/
abbrev cV {n : ℕ} (i : Fin n) : (Lc n).Relations 2 := Sum.inr (bB.replicateSym i bR)

section Realize

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] {n : ℕ} (ρs : Fin n → bB.Assignment A)

/-- The structure the sentences are read in. -/
abbrev strc : (Lc n).Structure A :=
  (bB.replicate n).structure₁ (L := Spec.L.sum Language.order) (bB.replicateAssign ρs)

@[simp] theorem relMap_cS {k : ℕ} (R : Spec.L.Relations k) (w : Fin k → A) :
    @RelMap (Lc n) A (strc ρs) k (cS R) w ↔ RelMap R w := Iff.rfl

@[simp] theorem relMap_cV (i : Fin n) (x y : A) :
    @RelMap (Lc n) A (strc ρs) 2 (cV i) ![x, y] ↔ RA (ρs i) x y := Iff.rfl

end Realize

/-- `F` picks product facts with the shape of `a0` (copies: `a0`, `F`). -/
noncomputable def pfS : (Lc 2).Sentence :=
  fo% ∀ a, (cV 0)(a, a) →
    (((cS rpIsQAtom)(a) ∨ ∃ e, ((cS rpIsPos)(e) ∨ (cS rpIsNeg)(e)) ∧ (cS rpFact)(e, a)) ∧
      ∀ e y, (cV 1)(e, y) → ((cS rpFact)(e, y) ∧ (∀ r, (cS rpRel)(y, r) ↔ (cS rpRel)(a, r)) ∧
        ∀ k, (∃ x, (cS rpEntry)(y, k, x)) ↔ (∃ x, (cS rpEntry)(a, k, x))))


/-- An element that is a negative example. -/
noncomputable def negS : (Lc 1).Sentence := fo% ∀ a, (cV 0)(a, a) → (cS rpIsNeg)(a)

/-- An element that is a position of the head. -/
noncomputable def headPosS : (Lc 1).Sentence :=
  fo% ∀ a, (cV 0)(a, a) → ∃ h x, (cS rpIsHead)(h) ∧ (cS rpEntry)(h, a, x)

/-- `a` has an entry at `k`. -/
noncomputable def hasEntS : (Lc 2).Sentence :=
  fo% ∀ a k, (cV 0)(a, a) ∧ (cV 1)(k, k) → ∃ x, (cS rpEntry)(a, k, x)

/-- `p` is the argument at `k` of `F` (copies: `F`, `k`, `p`). -/
noncomputable def argOfS : (Lc 3).Sentence :=
  fo% ∀ k, (cV 1)(k, k) → ∀ e y z, (cV 0)(e, y) ∧ (cV 2)(e, z) → (cS rpEntry)(y, k, z)

/-- `s` maps `k` to `v` (copies: `s`, `k`, `v`). -/
noncomputable def appS : (Lc 3).Sentence :=
  fo% ∀ k v, (cV 1)(k, k) ∧ (cV 2)(v, v) → (cV 0)(k, v)

/-- The argument at `k'` of `F` is the tuple at `k` (copies: `F`, `k'`, `k`). -/
noncomputable def argTupS : (Lc 3).Sentence :=
  fo% ∀ k' k, (cV 1)(k', k') ∧ (cV 2)(k, k) → ∀ e y, (cV 0)(e, y) →
    ∃ z, (cS rpEntry)(y, k', z) ∧ (cS rpEntry)(e, k, z)

/-- The second case of the value condition (copies: `E`, `F`, `k`, `s`, `j`). -/
noncomputable def vc2S : (Lc 5).Sentence :=
  fo% ∀ E k j, (cV 0)(E, E) ∧ (cV 2)(k, k) ∧ (cV 4)(j, j) →
    (∃ h x, (cS rpIsHead)(h) ∧ (cS rpEntry)(h, j, x)) ∧
      (∀ e y, (cV 1)(e, y) → ∃ z, (cS rpEntry)(y, k, z) ∧ (cS rpEntry)(e, j, z)) ∧
      ∀ v, (cV 3)(k, v) → (cS rpEntry)(E, j, v)

/-- The image fact is in `E` (copies: `E`, `a0`, `s`). -/
noncomputable def concS : (Lc 3).Sentence :=
  fo% ∀ E a, (cV 0)(E, E) ∧ (cV 1)(a, a) → ∃ b, (cS rpFact)(E, b) ∧
    (∀ r, (cS rpRel)(b, r) ↔ (cS rpRel)(a, r)) ∧
    ∀ k x, (cS rpEntry)(b, k, x) ↔ ((∃ x', (cS rpEntry)(a, k, x')) ∧ (cV 2)(k, x))

/-- Well-formedness. -/
noncomputable def wfS : (Lc 1).Sentence :=
  fo% (∃ h, (cS rpIsHead)(h) ∧ ∀ h', (cS rpIsHead)(h') → h' ≐ h) ∧
    (∀ k, ¬ (cS rpLt)(k, k)) ∧
    (∀ k k' k'', (cS rpLt)(k, k') ∧ (cS rpLt)(k', k'') → (cS rpLt)(k, k'')) ∧
    (∀ k k', (cS rpIsIdx)(k) ∧ (cS rpIsIdx)(k') → k ≐ k' ∨ (cS rpLt)(k, k') ∨ (cS rpLt)(k', k)) ∧
    (∀ l k x, (cS rpEntry)(l, k, x) → (cS rpIsIdx)(k)) ∧
    (∀ l k x x', (cS rpEntry)(l, k, x) ∧ (cS rpEntry)(l, k, x') → x ≐ x') ∧
    (∀ l k x k', (cS rpEntry)(l, k, x) ∧ (cS rpIsIdx)(k') ∧ (cS rpLt)(k', k) →
      ∃ x', (cS rpEntry)(l, k', x')) ∧
    (∀ a r r', (cS rpRel)(a, r) ∧ (cS rpRel)(a, r') → r ≐ r') ∧
    (∀ a, (cS rpIsQAtom)(a) → ∃ r, (cS rpRel)(a, r)) ∧
    (∀ e a, (cS rpFact)(e, a) → ∃ r, (cS rpRel)(a, r))

/-- The input conventions. -/
noncomputable def swfS : (Lc 1).Sentence :=
  fo% (∀ a b, ((cS rpIsQAtom)(a) ∨ ∃ e, ((cS rpIsPos)(e) ∨ (cS rpIsNeg)(e)) ∧ (cS rpFact)(e, a)) →
      ((cS rpIsQAtom)(b) ∨ ∃ e, ((cS rpIsPos)(e) ∨ (cS rpIsNeg)(e)) ∧ (cS rpFact)(e, b)) →
      (∃ r, (cS rpRel)(a, r) ∧ (cS rpRel)(b, r)) →
      ∀ k, (∃ x, (cS rpEntry)(a, k, x)) ↔ (∃ x, (cS rpEntry)(b, k, x))) ∧
    (∀ h k k' x, (cS rpIsHead)(h) → (cS rpEntry)(h, k, x) → (cS rpEntry)(h, k', x) → k ≐ k') ∧
    (∀ h k x, (cS rpIsHead)(h) → (cS rpEntry)(h, k, x) →
      ∃ a k', (cS rpIsQAtom)(a) ∧ (cS rpEntry)(a, k', x)) ∧
    (∀ e, ((cS rpIsPos)(e) ∨ (cS rpIsNeg)(e)) → ∀ h, (cS rpIsHead)(h) →
      ∀ k, (∃ x, (cS rpEntry)(e, k, x)) ↔ (∃ x, (cS rpEntry)(h, k, x)))

section Realize2

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem realize_vec3' {α : Type} {L' : Language} [L'.Structure A] (v : α → A) (a b c : α) :
    (fun j => Term.realize v (![(Term.var a : L'.Term α), Term.var b, Term.var c] j)) =
      ![v a, v b, v c] := by
  funext j; fin_cases j <;> rfl

theorem realize_pfS (ρs : Fin 2 → bB.Assignment A) :
    @Sentence.Realize (Lc 2) A (strc ρs) pfS ↔
      ∀ a, RA (ρs 0) a a → (IsAtomEl a ∧ ∀ e y, RA (ρs 1) e y →
        Fact e y ∧ SameRel y a ∧ SameShape y a) := by
  letI := strc ρs
  simp only [pfS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl


theorem realize_negS (ρs : Fin 1 → bB.Assignment A) :
    @Sentence.Realize (Lc 1) A (strc ρs) negS ↔ ∀ a, RA (ρs 0) a a → IsNeg a := by
  letI := strc ρs
  simp only [negS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_headPosS (ρs : Fin 1 → bB.Assignment A) :
    @Sentence.Realize (Lc 1) A (strc ρs) headPosS ↔ ∀ a, RA (ρs 0) a a → HeadPos a := by
  letI := strc ρs
  simp only [headPosS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_hasEntS (ρs : Fin 2 → bB.Assignment A) :
    @Sentence.Realize (Lc 2) A (strc ρs) hasEntS ↔
      ∀ a k, RA (ρs 0) a a ∧ RA (ρs 1) k k → HasEntry a k := by
  letI := strc ρs
  simp only [hasEntS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_argOfS (ρs : Fin 3 → bB.Assignment A) :
    @Sentence.Realize (Lc 3) A (strc ρs) argOfS ↔
      ∀ k, RA (ρs 1) k k → ∀ e y z, RA (ρs 0) e y ∧ RA (ρs 2) e z → Entry y k z := by
  letI := strc ρs
  simp only [argOfS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_appS (ρs : Fin 3 → bB.Assignment A) :
    @Sentence.Realize (Lc 3) A (strc ρs) appS ↔
      ∀ k v, RA (ρs 1) k k ∧ RA (ρs 2) v v → RA (ρs 0) k v := by
  letI := strc ρs
  simp only [appS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_argTupS (ρs : Fin 3 → bB.Assignment A) :
    @Sentence.Realize (Lc 3) A (strc ρs) argTupS ↔
      ∀ k' k, RA (ρs 1) k' k' ∧ RA (ρs 2) k k → ∀ e y, RA (ρs 0) e y →
        ∃ z, Entry y k' z ∧ Entry e k z := by
  letI := strc ρs
  simp only [argTupS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_vc2S (ρs : Fin 5 → bB.Assignment A) :
    @Sentence.Realize (Lc 5) A (strc ρs) vc2S ↔
      ∀ E k j, RA (ρs 0) E E ∧ RA (ρs 2) k k ∧ RA (ρs 4) j j →
        HeadPos j ∧ (∀ e y, RA (ρs 1) e y → ∃ z, Entry y k z ∧ Entry e j z) ∧
          ∀ v, RA (ρs 3) k v → Entry E j v := by
  letI := strc ρs
  simp only [vc2S, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_concS (ρs : Fin 3 → bB.Assignment A) :
    @Sentence.Realize (Lc 3) A (strc ρs) concS ↔
      ∀ E a, RA (ρs 0) E E ∧ RA (ρs 1) a a → ∃ b, Fact E b ∧ SameRel b a ∧
        ∀ k x, Entry b k x ↔ (HasEntry a k ∧ RA (ρs 2) k x) := by
  letI := strc ρs
  simp only [concS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_wfS (ρs : Fin 1 → bB.Assignment A) :
    @Sentence.Realize (Lc 1) A (strc ρs) wfS ↔ WF A := by
  letI := strc ρs
  simp only [wfS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_swfS (ρs : Fin 1 → bB.Assignment A) :
    @Sentence.Realize (Lc 1) A (strc ρs) swfS ↔ StructWF A := by
  letI := strc ρs
  simp only [swfS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3',
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, relMap_cS, relMap_cV, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

theorem realize_badS (ρs : Fin 1 → bB.Assignment A) :
    @Sentence.Realize (Lc 1) A (strc ρs) (∼wfS ⊔ ∼swfS) ↔ ¬ WF A ∨ ¬ StructWF A := by
  letI := strc ρs
  have h1 := realize_wfS (A := A) ρs
  have h2 := realize_swfS (A := A) ρs
  simp only [Sentence.Realize] at h1 h2 ⊢
  rw [Formula.realize_sup, Formula.realize_not, Formula.realize_not, h1, h2]

theorem realize_botS {n : ℕ} (ρs : Fin n → bB.Assignment A) :
    @Sentence.Realize (Lc n) A (strc ρs) ⊥ ↔ False := Iff.rfl

theorem realize_topS {n : ℕ} (ρs : Fin n → bB.Assignment A) :
    @Sentence.Realize (Lc n) A (strc ρs) ⊤ ↔ True := ⟨fun _ => trivial, fun _ h => h⟩

end Realize2

end Proof
