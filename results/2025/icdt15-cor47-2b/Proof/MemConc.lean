import Proof.MemForm

/-!
# Membership: the concrete readers and first-order conditions
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

variable {b : Problem.Param}

/-! ## Semantic readers -/

section Sem

variable (b) {A : Type} [(L b).Structure A]

/-- The reader of the query `s`. -/
def rQ (s : Bool) : Rd A where
  T x := RelMap (L := L b) (Rel.bodyLen s) ![x]
  N x j := RelMap (L := L b) (Rel.atomName s) ![x, j]
  Ar x k := RelMap (L := L b) (Rel.atomArity s) ![x, k]
  G x k j := RelMap (L := L b) (Rel.atomArg s) ![x, k, j]
  TL m := RelMap (L := L b) (Rel.headLen s) ![m]
  TB m j := RelMap (L := L b) (Rel.headBit s) ![m, j]

/-- The reader of the example `e` of side `p`. -/
def rE (p : Bool) (e : A) : Rd A where
  T x := RelMap (L := L b) (Rel.fact p) ![e, x]
  N x j := RelMap (L := L b) (Rel.factName p) ![e, x, j]
  Ar x k := RelMap (L := L b) (Rel.factArity p) ![e, x, k]
  G x k j := RelMap (L := L b) (Rel.factArg p) ![e, x, k, j]
  TL k := RelMap (L := L b) (Rel.tupLen p) ![e, k]
  TB k j := RelMap (L := L b) (Rel.tupBit p) ![e, k, j]

variable [Finite A] [Nonempty A]

theorem eCQ_eq (s : Bool) : eCQ b A s = (rQ b s : Rd A).cq b := rfl

theorem eEx_eq (p : Bool) (e : A) : eEx b A p e = (rE b p e : Rd A).ex b := rfl

end Sem

/-! ## Formula readers -/

section Form

variable (b) {L'' : FirstOrder.Language.{0, 0}} (ι : ∀ {n : ℕ}, Rel n → L''.Relations n)

/-- The formula reader of the query `s`. -/
def rdQ (s : Bool) : RdF L'' where
  T _ x := rel1 (ι (Rel.bodyLen s)) x
  N _ x j := rel2 (ι (Rel.atomName s)) x j
  Ar _ x k := rel2 (ι (Rel.atomArity s)) x k
  G _ x k j := rel3 (ι (Rel.atomArg s)) x k j
  TL _ m := rel1 (ι (Rel.headLen s)) m
  TB _ m j := rel2 (ι (Rel.headBit s)) m j

/-- The formula reader of the examples of side `p` (the context is the example). -/
def rdE (p : Bool) : RdF L'' where
  T e x := rel2 (ι (Rel.fact p)) e x
  N e x j := rel3 (ι (Rel.factName p)) e x j
  Ar e x k := rel3 (ι (Rel.factArity p)) e x k
  G e x k j := rel4 (ι (Rel.factArg p)) e x k j
  TL e k := rel2 (ι (Rel.tupLen p)) e k
  TB e k j := rel3 (ι (Rel.tupBit p)) e k j

variable {M : Type} [(L b).Structure M] [L''.Structure M]
  (hι : ∀ {n : ℕ} (R : Rel n) (xs : Fin n → M), RelMap (ι R) xs ↔ RelMap (L := L b) R xs)
include hι

theorem rdQ_realizes (s : Bool) : (rdQ ι s).Realizes (fun _ : M => rQ b s) where
  T v c x := by simp [rdQ, rQ, hι]
  N v c x j := by simp [rdQ, rQ, hι]
  Ar v c x k := by simp [rdQ, rQ, hι]
  G v c x k j := by simp [rdQ, rQ, hι]
  TL v c m := by simp [rdQ, rQ, hι]
  TB v c m j := by simp [rdQ, rQ, hι]

theorem rdE_realizes (p : Bool) : (rdE ι p).Realizes (fun e : M => rE b p e) where
  T v c x := by simp [rdE, rE, hι]
  N v c x j := by simp [rdE, rE, hι]
  Ar v c x k := by simp [rdE, rE, hι]
  G v c x k j := by simp [rdE, rE, hι]
  TL v c m := by simp [rdE, rE, hι]
  TB v c m j := by simp [rdE, rE, hι]

end Form

/-! ## First-order conditions -/

section FO

variable {L' : FirstOrder.Language.{0, 0}}

/-- Safety. -/
noncomputable def safeF (r : RdF L') {β : Type} (c : β) : L'.Formula β :=
  fo%[c] ∀ m, (r.TL)⟨c, m⟩ → ∃ a k, (r.T)⟨c, a⟩ ∧ (r.Ar)⟨c, a, k⟩ ∧
    ∀ j, (r.TB)⟨c, m, j⟩ ↔ (r.G)⟨c, a, k, j⟩

/-- Equal tuple lengths. -/
noncomputable def tlEqF (s t : RdF L') {β : Type} (cs ct : β) : L'.Formula β :=
  fo%[cs, ct] ∀ m, (s.TL)⟨cs, m⟩ ↔ (t.TL)⟨ct, m⟩

/-- The entries of the tuple are in the active domain. -/
noncomputable def adomF (r : RdF L') {β : Type} (c : β) : L'.Formula β :=
  fo%[c] ∀ k, (r.TL)⟨c, k⟩ → ∃ f k', (r.T)⟨c, f⟩ ∧ (r.Ar)⟨c, f, k'⟩ ∧
    ∀ j, (r.TB)⟨c, k, j⟩ ↔ (r.G)⟨c, f, k', j⟩

/-- Every tuple entry occurs as an argument (semantic). -/
def AdomP {A : Type} (r : Rd A) : Prop :=
  ∀ k, r.TL k → ∃ f k', r.T f ∧ r.Ar f k' ∧ ∀ j, r.TB k j ↔ r.G f k' j

variable {M : Type} [L'.Structure M]

theorem realize_safeF {r : RdF L'} {rs : M → Rd M} (hr : r.Realizes rs) {β : Type}
    (v : β → M) (c : β) : (safeF r c).Realize v ↔ (rs (v c)).Safe := by
  simp only [safeF, Rd.Safe, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, hr.T, hr.Ar, hr.G, hr.TL, hr.TB, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]

theorem realize_tlEqF {s t : RdF L'} {rs rt : M → Rd M} (hs : s.Realizes rs)
    (ht : t.Realizes rt) {β : Type} (v : β → M) (cs ct : β) :
    (tlEqF s t cs ct).Realize v ↔ ∀ m, (rs (v cs)).TL m ↔ (rt (v ct)).TL m := by
  simp only [tlEqF, Formula.realize_iAlls, Formula.realize_iff, hs.TL, ht.TL, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

theorem realize_adomF {r : RdF L'} {rs : M → Rd M} (hr : r.Realizes rs) {β : Type}
    (v : β → M) (c : β) : (adomF r c).Realize v ↔ AdomP (rs (v c)) := by
  simp only [adomF, AdomP, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, hr.T, hr.Ar, hr.G, hr.TL, hr.TB, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]

/-- `ev` enumerates the elements satisfying `U` (possibly with repetitions). -/
noncomputable def coverF {n : ℕ} (U : ∀ {β : Type}, β → L'.Formula β) {β : Type}
    (ev : Fin n → β) : L'.Formula β :=
  (Formula.iInf fun i => U (ev i)) ⊓
    Formula.iAlls Unit ((U (Sum.inr ())).imp
      (Formula.iSup fun i => Term.equal (Term.var (Sum.inr ())) (Term.var (Sum.inl (ev i)))))

theorem realize_coverF {n : ℕ} (U : ∀ {β : Type}, β → L'.Formula β) (Us : M → Prop)
    (hU : ∀ {β : Type} (v : β → M) x, (U x).Realize v ↔ Us (v x)) {β : Type} (v : β → M)
    (ev : Fin n → β) :
    (coverF U ev).Realize v ↔ (∀ i, Us (v (ev i))) ∧ ∀ x, Us x → ∃ i, x = v (ev i) := by
  simp only [coverF, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iSup, Formula.realize_equal, Term.realize_var, hU,
    Sum.elim_inl, Sum.elim_inr, forall_unit_fun]

end FO

end Spec
