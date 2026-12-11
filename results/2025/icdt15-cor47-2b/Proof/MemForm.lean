import Proof.MemSem
import DescriptiveComplexity.Syntax

/-!
# Membership: formula builders and their realization
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

section Builders

variable {L' : FirstOrder.Language.{0, 0}}

/-- A relation atom of arity 1. -/
def rel1 {α : Type} (R : L'.Relations 1) (x : α) : L'.Formula α :=
  Relations.formula R ![Term.var x]
/-- A relation atom of arity 2. -/
def rel2 {α : Type} (R : L'.Relations 2) (x y : α) : L'.Formula α :=
  Relations.formula R ![Term.var x, Term.var y]
/-- A relation atom of arity 3. -/
def rel3 {α : Type} (R : L'.Relations 3) (x y z : α) : L'.Formula α :=
  Relations.formula R ![Term.var x, Term.var y, Term.var z]
/-- A relation atom of arity 4. -/
def rel4 {α : Type} (R : L'.Relations 4) (x y z w : α) : L'.Formula α :=
  Relations.formula R ![Term.var x, Term.var y, Term.var z, Term.var w]

variable {M : Type} [L'.Structure M] {α : Type} (v : α → M)

@[simp] theorem realize_rel1 (R : L'.Relations 1) (x : α) :
    (rel1 R x).Realize v ↔ RelMap R ![v x] := by
  simp only [rel1, Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

@[simp] theorem realize_rel2 (R : L'.Relations 2) (x y : α) :
    (rel2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  simp only [rel2, Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

@[simp] theorem realize_rel3 (R : L'.Relations 3) (x y z : α) :
    (rel3 R x y z).Realize v ↔ RelMap R ![v x, v y, v z] := by
  simp only [rel3, Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

@[simp] theorem realize_rel4 (R : L'.Relations 4) (x y z w : α) :
    (rel4 R x y z w).Realize v ↔ RelMap R ![v x, v y, v z, v w] := by
  simp only [rel4, Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

end Builders

section FinCons

variable {β : Type} {n : ℕ}

@[simp] theorem fcons2 (a : β) (u : Fin (n + 2) → β) :
    (Fin.cons a u : Fin (n + 3) → β) 2 = u 1 := rfl
@[simp] theorem fcons3 (a : β) (u : Fin (n + 3) → β) :
    (Fin.cons a u : Fin (n + 4) → β) 3 = u 2 := rfl
@[simp] theorem fcons4 (a : β) (u : Fin (n + 4) → β) :
    (Fin.cons a u : Fin (n + 5) → β) 4 = u 3 := rfl
@[simp] theorem fcons5 (a : β) (u : Fin (n + 5) → β) :
    (Fin.cons a u : Fin (n + 6) → β) 5 = u 4 := rfl
@[simp] theorem fcons6 (a : β) (u : Fin (n + 6) → β) :
    (Fin.cons a u : Fin (n + 7) → β) 6 = u 5 := rfl
@[simp] theorem fcons7 (a : β) (u : Fin (n + 7) → β) :
    (Fin.cons a u : Fin (n + 8) → β) 7 = u 6 := rfl

theorem forall_unit_fun {M : Type} (P : (Unit → M) → Prop) :
    (∀ i : Unit → M, P i) ↔ ∀ a : M, P fun _ => a :=
  ⟨fun h a => h _, fun h i => by simpa using h (i ())⟩

theorem exists_unit_fun {M : Type} (P : (Unit → M) → Prop) :
    (∃ i : Unit → M, P i) ↔ ∃ a : M, P fun _ => a :=
  ⟨fun ⟨i, h⟩ => ⟨i (), by simpa using h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩

theorem forall_sum_fun {M γ δ : Type} (P : (γ ⊕ δ → M) → Prop) :
    (∀ i : γ ⊕ δ → M, P i) ↔ ∀ (x : γ → M) (y : δ → M), P (Sum.elim x y) :=
  ⟨fun h x y => h _, fun h i => by simpa using h (i ∘ Sum.inl) (i ∘ Sum.inr)⟩

theorem exists_sum_fun {M γ δ : Type} (P : (γ ⊕ δ → M) → Prop) :
    (∃ i : γ ⊕ δ → M, P i) ↔ ∃ (x : γ → M) (y : δ → M), P (Sum.elim x y) :=
  ⟨fun ⟨i, h⟩ => ⟨i ∘ Sum.inl, i ∘ Sum.inr, by simpa using h⟩, fun ⟨x, y, h⟩ => ⟨_, h⟩⟩

end FinCons

/-! ## Readers as formula builders -/

/-- A reader, as formula builders. Every builder takes a context variable first (the example
position, for examples; ignored for queries). -/
structure RdF (L' : FirstOrder.Language.{0, 0}) where
  T : ∀ {β : Type}, β → β → L'.Formula β
  N : ∀ {β : Type}, β → β → β → L'.Formula β
  Ar : ∀ {β : Type}, β → β → β → L'.Formula β
  G : ∀ {β : Type}, β → β → β → β → L'.Formula β
  TL : ∀ {β : Type}, β → β → L'.Formula β
  TB : ∀ {β : Type}, β → β → β → L'.Formula β

/-- A formula reader realizes a family of semantic readers indexed by the context. -/
structure RdF.Realizes {L' : FirstOrder.Language.{0, 0}} (r : RdF L') {M : Type} [L'.Structure M]
    (rs : M → Rd M) : Prop where
  T : ∀ {β : Type} (v : β → M) c x, (r.T c x).Realize v ↔ (rs (v c)).T (v x)
  N : ∀ {β : Type} (v : β → M) c x j, (r.N c x j).Realize v ↔ (rs (v c)).N (v x) (v j)
  Ar : ∀ {β : Type} (v : β → M) c x k, (r.Ar c x k).Realize v ↔ (rs (v c)).Ar (v x) (v k)
  G : ∀ {β : Type} (v : β → M) c x k j,
    (r.G c x k j).Realize v ↔ (rs (v c)).G (v x) (v k) (v j)
  TL : ∀ {β : Type} (v : β → M) c m, (r.TL c m).Realize v ↔ (rs (v c)).TL (v m)
  TB : ∀ {β : Type} (v : β → M) c m j, (r.TB c m j).Realize v ↔ (rs (v c)).TB (v m) (v j)

section Kernels

variable {L' : FirstOrder.Language.{0, 0}}

/-- The kernel of a homomorphism from the reader `s` (context `cs`) to the reader `t`
(context `ct`), with the guessed relation `H` (context `ct`). -/
noncomputable def kernelF (s t : RdF L') (H : ∀ {β : Type}, β → β → β → L'.Formula β)
    {β : Type} (cs ct : β) : L'.Formula β :=
  fo%[cs, ct]
    (∀ a, (s.T)⟨cs, a⟩ → ∃ f, (t.T)⟨ct, f⟩ ∧ H⟨ct, a, f⟩) ∧
    (∀ a f, (s.T)⟨cs, a⟩ → H⟨ct, a, f⟩ → (t.T)⟨ct, f⟩ ∧
      (∀ j, (s.N)⟨cs, a, j⟩ ↔ (t.N)⟨ct, f, j⟩) ∧ (∀ k, (s.Ar)⟨cs, a, k⟩ ↔ (t.Ar)⟨ct, f, k⟩)) ∧
    (∀ a f a' f' k k', (s.T)⟨cs, a⟩ → (s.T)⟨cs, a'⟩ → H⟨ct, a, f⟩ → H⟨ct, a', f'⟩ →
      (s.Ar)⟨cs, a, k⟩ → (s.Ar)⟨cs, a', k'⟩ →
      (∀ j, (s.G)⟨cs, a, k, j⟩ ↔ (s.G)⟨cs, a', k', j⟩) →
      ∀ j, (t.G)⟨ct, f, k, j⟩ ↔ (t.G)⟨ct, f', k', j⟩) ∧
    (∀ m a f k, (s.TL)⟨cs, m⟩ → (s.T)⟨cs, a⟩ → H⟨ct, a, f⟩ → (s.Ar)⟨cs, a, k⟩ →
      (∀ j, (s.TB)⟨cs, m, j⟩ ↔ (s.G)⟨cs, a, k, j⟩) →
      ∀ j, (t.TB)⟨ct, m, j⟩ ↔ (t.G)⟨ct, f, k, j⟩) ∧
    (∀ m, (s.TL)⟨cs, m⟩ ↔ (t.TL)⟨ct, m⟩)

theorem realize_kernelF {M : Type} [L'.Structure M] (s t : RdF L') (rs rt : M → Rd M)
    (hs : s.Realizes rs) (ht : t.Realizes rt) (H : ∀ {β : Type}, β → β → β → L'.Formula β)
    (Hs : M → M → M → Prop) (hH : ∀ {β : Type} (v : β → M) c a f,
      (H c a f).Realize v ↔ Hs (v c) (v a) (v f))
    {β : Type} (v : β → M) (cs ct : β) :
    (kernelF s t H cs ct).Realize v ↔ Kernel (rs (v cs)) (rt (v ct)) (Hs (v ct)) := by
  simp only [kernelF, Kernel, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, hs.T, hs.N, hs.Ar, hs.G,
    hs.TL, hs.TB, ht.T, ht.N, ht.Ar, ht.G, ht.TL, ht.TB, hH, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fcons2, fcons3, fcons4, fcons5]


/-! ## The product kernel -/

/-- Same relation symbol. -/
noncomputable def sameSymF (s t : RdF L') {β : Type} (cs a ct f : β) : L'.Formula β :=
  fo%[cs, a, ct, f] (∀ j, (s.N)⟨cs, a, j⟩ ↔ (t.N)⟨ct, f, j⟩) ∧
    (∀ k, (s.Ar)⟨cs, a, k⟩ ↔ (t.Ar)⟨ct, f, k⟩)

/-- Equal argument bits. -/
noncomputable def gEqF (s t : RdF L') {β : Type} (cs x k ct y l : β) : L'.Formula β :=
  fo%[cs, x, k, ct, y, l] ∀ j, (s.G)⟨cs, x, k, j⟩ ↔ (t.G)⟨ct, y, l, j⟩

/-- Equal tuple and argument bits. -/
noncomputable def tbgEqF (s t : RdF L') {β : Type} (cs m ct y l : β) : L'.Formula β :=
  fo%[cs, m, ct, y, l] ∀ j, (s.TB)⟨cs, m, j⟩ ↔ (t.G)⟨ct, y, l, j⟩

/-- Equal tuple bits. -/
noncomputable def tbEqF (s t : RdF L') {β : Type} (cs m ct m' : β) : L'.Formula β :=
  fo%[cs, m, ct, m'] ∀ j, (s.TB)⟨cs, m, j⟩ ↔ (t.TB)⟨ct, m', j⟩

section Realize

variable {M : Type} [L'.Structure M] {s t : RdF L'} {rs rt : M → Rd M}
  (hs : s.Realizes rs) (ht : t.Realizes rt)
include hs ht

theorem realize_sameSymF {β : Type} (v : β → M) (cs a ct f : β) :
    (sameSymF s t cs a ct f).Realize v ↔ SameSym (rs (v cs)) (v a) (rt (v ct)) (v f) := by
  simp only [sameSymF, SameSym, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_iff,
    hs.N, hs.Ar, ht.N, ht.Ar, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero]

theorem realize_gEqF {β : Type} (v : β → M) (cs x k ct y l : β) :
    (gEqF s t cs x k ct y l).Realize v ↔
      ∀ j, (rs (v cs)).G (v x) (v k) j ↔ (rt (v ct)).G (v y) (v l) j := by
  simp only [gEqF, Formula.realize_iAlls, Formula.realize_iff, hs.G, ht.G, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

theorem realize_tbgEqF {β : Type} (v : β → M) (cs m ct y l : β) :
    (tbgEqF s t cs m ct y l).Realize v ↔
      ∀ j, (rs (v cs)).TB (v m) j ↔ (rt (v ct)).G (v y) (v l) j := by
  simp only [tbgEqF, Formula.realize_iAlls, Formula.realize_iff, hs.TB, ht.G, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

theorem realize_tbEqF {β : Type} (v : β → M) (cs m ct m' : β) :
    (tbEqF s t cs m ct m').Realize v ↔
      ∀ j, (rs (v cs)).TB (v m) j ↔ (rt (v ct)).TB (v m') j := by
  simp only [tbEqF, Formula.realize_iAlls, Formula.realize_iff, hs.TB, ht.TB, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

end Realize

variable {n : ℕ}

/-- A product fact. -/
noncomputable def pPreF (q e : RdF L') {β : Type} (ev : Fin n → β) (a : β) (fv : Fin n → β) :
    L'.Formula β :=
  q.T a a ⊓ Formula.iInf fun i => e.T (ev i) (fv i) ⊓ sameSymF q e a a (ev i) (fv i)

/-- The builder of the guessed relation `F`. -/
abbrev FB (L' : FirstOrder.Language.{0, 0}) (n : ℕ) : Type 1 :=
  ∀ {β : Type}, β → (Fin n → β) → β → L'.Formula β

/-- The five conditions of `PKernel`, as a formula with free variables `ev`. -/
noncomputable def pkernelF (q q' e : RdF L') (F : FB L' n) {β : Type} (ev : Fin n → β) :
    L'.Formula β :=
  -- PK1: ∀ a fv, pre → ∃ a', F
  (Formula.iAlls (Unit ⊕ Fin n) ((pPreF q e (fun i => Sum.inl (ev i)) (Sum.inr (Sum.inl ()))
      (fun i => Sum.inr (Sum.inr i))).imp
    (Formula.iExs Unit (F (Sum.inl (Sum.inr (Sum.inl ()))) (fun i => Sum.inl (Sum.inr (Sum.inr i)))
      (Sum.inr ()))))) ⊓
  -- PK2: ∀ a a' fv, pre → F → T' a' ∧ sameSym
  (Formula.iAlls (Fin 2 ⊕ Fin n) (
    let a : β ⊕ (Fin 2 ⊕ Fin n) := Sum.inr (Sum.inl 0)
    let a' : β ⊕ (Fin 2 ⊕ Fin n) := Sum.inr (Sum.inl 1)
    let fv : Fin n → β ⊕ (Fin 2 ⊕ Fin n) := fun i => Sum.inr (Sum.inr i)
    (pPreF q e (fun i => Sum.inl (ev i)) a fv).imp ((F a fv a').imp
      (q'.T a' a' ⊓ sameSymF q q' a a a' a')))) ⊓
  -- PK3
  (Formula.iAlls (Fin 6 ⊕ (Fin n ⊕ Fin n)) (
    let x : Fin 6 → β ⊕ (Fin 6 ⊕ (Fin n ⊕ Fin n)) := fun j => Sum.inr (Sum.inl j)
    let fv : Fin n → β ⊕ (Fin 6 ⊕ (Fin n ⊕ Fin n)) := fun i => Sum.inr (Sum.inr (Sum.inl i))
    let gv : Fin n → β ⊕ (Fin 6 ⊕ (Fin n ⊕ Fin n)) := fun i => Sum.inr (Sum.inr (Sum.inr i))
    let ev' : Fin n → β ⊕ (Fin 6 ⊕ (Fin n ⊕ Fin n)) := fun i => Sum.inl (ev i)
    (pPreF q e ev' (x 0) fv).imp ((pPreF q e ev' (x 2) gv).imp ((F (x 0) fv (x 1)).imp
      ((F (x 2) gv (x 3)).imp ((q.Ar (x 0) (x 0) (x 4)).imp ((q.Ar (x 2) (x 2) (x 5)).imp
        ((gEqF q q (x 0) (x 0) (x 4) (x 2) (x 2) (x 5)).imp
          ((Formula.iInf fun i => gEqF e e (ev' i) (fv i) (x 4) (ev' i) (gv i) (x 5)).imp
            (gEqF q' q' (x 1) (x 1) (x 4) (x 3) (x 3) (x 5))))))))))) ⊓
  -- PK4
  (Formula.iAlls (Fin 4 ⊕ Fin n) (
    let x : Fin 4 → β ⊕ (Fin 4 ⊕ Fin n) := fun j => Sum.inr (Sum.inl j)
    let fv : Fin n → β ⊕ (Fin 4 ⊕ Fin n) := fun i => Sum.inr (Sum.inr i)
    let ev' : Fin n → β ⊕ (Fin 4 ⊕ Fin n) := fun i => Sum.inl (ev i)
    (q.TL (x 0) (x 0)).imp ((pPreF q e ev' (x 1) fv).imp ((F (x 1) fv (x 2)).imp
      ((q.Ar (x 1) (x 1) (x 3)).imp ((tbgEqF q q (x 0) (x 0) (x 1) (x 1) (x 3)).imp
        ((Formula.iInf fun i => tbgEqF e e (ev' i) (x 0) (ev' i) (fv i) (x 3)).imp
          (tbgEqF q' q' (x 2) (x 0) (x 2) (x 2) (x 3))))))))) ⊓
  -- PK6
  (Formula.iAlls (Fin 2) (
    let x : Fin 2 → β ⊕ Fin 2 := fun j => Sum.inr j
    let ev' : Fin n → β ⊕ Fin 2 := fun i => Sum.inl (ev i)
    (q.TL (x 0) (x 0)).imp ((q.TL (x 1) (x 1)).imp ((tbEqF q q (x 0) (x 0) (x 0) (x 1)).imp
      ((Formula.iInf fun i => tbEqF e e (ev' i) (x 0) (ev' i) (x 1)).imp
        (tbEqF q' q' (x 0) (x 0) (x 0) (x 1)))))))

theorem realize_pkernelF {M : Type} [L'.Structure M] (q q' e : RdF L') (Q Q' : Rd M)
    (re : M → Rd M) (hq : q.Realizes fun _ => Q) (hq' : q'.Realizes fun _ => Q')
    (he : e.Realizes re) (F : FB L' n) (Fs : M → (Fin n → M) → M → Prop)
    (hF : ∀ {β : Type} (v : β → M) a fv a', (F a fv a').Realize v ↔ Fs (v a) (v ∘ fv) (v a'))
    {β : Type} (v : β → M) (ev : Fin n → β) :
    (pkernelF q q' e F ev).Realize v ↔ PKernel Q Q' (fun i => re (v (ev i))) Fs := by
  have hpre : ∀ {γ : Type} (w : γ → M) (ev : Fin n → γ) a fv,
      (pPreF q e ev a fv).Realize w ↔ PPre Q (fun i => re (w (ev i))) (w a) (w ∘ fv) := by
    intro γ w ev a fv
    simp only [pPreF, PPre, Formula.realize_inf, Formula.realize_iInf, hq.T, he.T,
      realize_sameSymF hq he, Function.comp_apply]
  simp only [pkernelF, PKernel, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_iInf, hpre, hF, hq.T, hq.Ar,
    hq.TL, hq'.T, realize_sameSymF hq hq', realize_gEqF hq hq, realize_gEqF he he,
    realize_gEqF hq' hq', realize_tbgEqF hq hq, realize_tbgEqF he he, realize_tbgEqF hq' hq',
    realize_tbEqF hq hq, realize_tbEqF he he, realize_tbEqF hq' hq', forall_sum_fun,
    forall_unit_fun, exists_unit_fun, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fcons2, fcons3, fcons4, fcons5,
    Function.comp_def, and_assoc]

end Kernels

end Spec
