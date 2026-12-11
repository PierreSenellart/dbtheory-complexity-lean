import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# `MA^PJ_bound` over a fixed schema, on finite structures

The problem of `Problem.lean` (Theorem 4.6, item 1 of Comer–Tannen), stated with the
DescriptiveComplexity library: a relational vocabulary `Spec.L q` for the fixed schema
`q = Σ`, the problem `Spec.problem q` on its finite structures, a first-order
well-formedness sentence `Spec.wfSentence q`, a faithful encoding of the concrete
instances, and a computable decoding of well-formed structures.

## The vocabulary

For each relation symbol `R` of `Σ`, of arity `k`:
* `atom R` (arity `k`): the query body contains the atom `R(x₁, …, xₖ)`; the arguments
  are read as variables;
* `fact R` (arity `k`): the database contains the fact `R(c₁, …, cₖ)`; the arguments are
  read as constants.

Moreover:
* `ans` (arity 2): `ans(x, c)` says that the head variable `x` must be sent to the
  constant `c` (the head variable and the tuple entry at the same position);
* `bound` (arity 1): the marked elements; their number is the size bound `k`;
* `err` (arity 1): marks the structures encoding a syntactically invalid input.

An element plays the role of a variable when it occurs in an `atom` or as the first
argument of `ans`, and the role of a constant when it occurs in a `fact` or as the
second argument of `ans`. The two roles are independent: the same element may be read
as a variable in one position and as a constant in another.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ### The vocabulary -/

/-- The arity of the relation symbol `R` of the schema `q`. -/
abbrev arity (q : Param) (R : Fin q.arities.length) : ℕ := q.arities[R.1]'R.2

/-- The relation symbols of the vocabulary `L q`, indexed by their arity. -/
inductive Rel (q : Param) : ℕ → Type
  /-- `atom R x₁ … xₖ`: the query body contains the atom `R(x₁, …, xₖ)`. -/
  | atom (R : Fin q.arities.length) : Rel q (arity q R)
  /-- `fact R c₁ … cₖ`: the database contains the fact `R(c₁, …, cₖ)`. -/
  | fact (R : Fin q.arities.length) : Rel q (arity q R)
  /-- `ans x c`: the head variable `x` must be sent to the constant `c`. -/
  | ans : Rel q 2
  /-- `bound a`: `a` is one of the marked elements counting the size bound. -/
  | bound : Rel q 1
  /-- `err a`: the structure encodes a syntactically invalid input. -/
  | err : Rel q 1

/-- The relational vocabulary of `MA^PJ_bound` instances over the schema `q`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `atom R`, as a relation symbol of `L q`. -/
abbrev atomSym {q : Param} (R : Fin q.arities.length) : (L q).Relations (arity q R) :=
  Rel.atom R

/-- The symbol `fact R`, as a relation symbol of `L q`. -/
abbrev factSym {q : Param} (R : Fin q.arities.length) : (L q).Relations (arity q R) :=
  Rel.fact R

/-- The symbol `ans`, as a relation symbol of `L q`. -/
abbrev ansSym {q : Param} : (L q).Relations 2 := Rel.ans

/-- The symbol `bound`, as a relation symbol of `L q`. -/
abbrev boundSym {q : Param} : (L q).Relations 1 := Rel.bound

/-- The symbol `err`, as a relation symbol of `L q`. -/
abbrev errSym {q : Param} : (L q).Relations 1 := Rel.err

/-! ### Repairs over an arbitrary domain

The semantics of `MA^PJ_bound`, for a query whose variables range over a type `V` and a
database whose constants range over a type `D`. -/

/-- A fact or atom `(R, [t₁, …, tₖ])` over any type of terms is well-typed for the schema
`q` if `R` is a relation symbol of `q` of arity `k` (as `Problem.WellTyped`). -/
def Typed (q : Param) {D : Type} (f : ℕ × List D) : Prop :=
  ∃ h : f.1 < q.arities.length, f.2.length = q.arities[f.1]

/-- A repair of size at most `k` exists, for the query with body atoms `B` (over the
variables `V`), the head constraints `H` (each pair `(x, c)` asks the head variable `x` to
be sent to the constant `c`), and the database `I` (over the constants `D`): there are an
assignment `g` of the variables, a set `Ins` of well-typed facts not in `I`, and a set
`Del ⊆ I`, such that `g` satisfies the head constraints and sends every body atom into
`(I ∪ Ins) \ Del`, and `|Ins| + |Del| ≤ k`. Since `Ins` and `Del` are disjoint, this sum is
the size `|Ins ∪ Del|` of the update. -/
def Repairable (q : Param) {V D : Type} (B : Set (ℕ × List V)) (H : Set (V × D))
    (I : Set (ℕ × List D)) (k : ℕ) : Prop :=
  ∃ (g : V → D) (Ins Del : Finset (ℕ × List D)),
    (∀ f ∈ Ins, Typed q f ∧ f ∉ I) ∧ (∀ f ∈ Del, f ∈ I) ∧
    (∀ p ∈ H, g p.1 = p.2) ∧
    (∀ α ∈ B, ((α.1, α.2.map g) ∈ I ∨ (α.1, α.2.map g) ∈ Ins) ∧ (α.1, α.2.map g) ∉ Del) ∧
    Ins.card + Del.card ≤ k

section Transport

variable {q : Param}

theorem Repairable.mono {V D : Type} {B : Set (ℕ × List V)} {H : Set (V × D)}
    {I : Set (ℕ × List D)} {k k' : ℕ} (h : Repairable q B H I k) (hk : k ≤ k') :
    Repairable q B H I k' := by
  obtain ⟨g, Ins, Del, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, Ins, Del, h1, h2, h3, h4, h5.trans hk⟩

/-- Pulling back along a map of variables that sends body atoms to body atoms and head
constraints to head constraints. -/
theorem Repairable.comap {V₁ V₂ D : Type} {B₁ : Set (ℕ × List V₁)} {B₂ : Set (ℕ × List V₂)}
    {H₁ : Set (V₁ × D)} {H₂ : Set (V₂ × D)} {I : Set (ℕ × List D)} {k : ℕ}
    (σ : V₁ → V₂) (hB : ∀ β ∈ B₁, (β.1, β.2.map σ) ∈ B₂)
    (hH : ∀ p ∈ H₁, (σ p.1, p.2) ∈ H₂) :
    Repairable q B₂ H₂ I k → Repairable q B₁ H₁ I k := by
  rintro ⟨g, Ins, Del, h1, h2, h3, h4, h5⟩
  refine ⟨g ∘ σ, Ins, Del, h1, h2, fun p hp => h3 _ (hH p hp), fun β hβ => ?_, h5⟩
  have := h4 _ (hB β hβ)
  simpa [List.map_map] using this

/-- Pushing forward along an injective map of variables onto the body atoms and the head
constraints. -/
theorem Repairable.map_inj {V₁ V₂ D : Type} [Nonempty D] {B₁ : Set (ℕ × List V₁)}
    {B₂ : Set (ℕ × List V₂)} {H₁ : Set (V₁ × D)} {H₂ : Set (V₂ × D)} {I : Set (ℕ × List D)}
    {k : ℕ} (σ : V₁ → V₂) (hσ : Function.Injective σ)
    (hB : ∀ α ∈ B₂, ∃ β ∈ B₁, α = (β.1, β.2.map σ))
    (hH : ∀ p ∈ H₂, ∃ x, p.1 = σ x ∧ (x, p.2) ∈ H₁) :
    Repairable q B₁ H₁ I k → Repairable q B₂ H₂ I k := by
  classical
  rintro ⟨g, Ins, Del, h1, h2, h3, h4, h5⟩
  let g' : V₂ → D := fun v =>
    if h : ∃ x, σ x = v then g h.choose else Classical.arbitrary D
  have hg' : ∀ x, g' (σ x) = g x := by
    intro x
    have h : ∃ y, σ y = σ x := ⟨x, rfl⟩
    simp only [g', h, ↓reduceDIte]
    rw [hσ h.choose_spec]
  have hcomp : g' ∘ σ = g := funext hg'
  refine ⟨g', Ins, Del, h1, h2, fun p hp => ?_, fun α hα => ?_, h5⟩
  · obtain ⟨x, hx, hxH⟩ := hH p hp
    rw [hx, hg']
    exact h3 _ hxH
  · obtain ⟨β, hβ, rfl⟩ := hB α hα
    have := h4 β hβ
    simpa [List.map_map, hcomp] using this

/-- Transport along an equivalence of constant domains, in one direction. -/
private theorem Repairable.map_equiv {V D₁ D₂ : Type} {B : Set (ℕ × List V)}
    {H₁ : Set (V × D₁)} {H₂ : Set (V × D₂)} {I₁ : Set (ℕ × List D₁)} {I₂ : Set (ℕ × List D₂)}
    {k : ℕ} (e : D₁ ≃ D₂) (hH : ∀ p ∈ H₂, (p.1, e.symm p.2) ∈ H₁)
    (hI : ∀ f : ℕ × List D₁, f ∈ I₁ ↔ (f.1, f.2.map e) ∈ I₂) :
    Repairable q B H₁ I₁ k → Repairable q B H₂ I₂ k := by
  classical
  rintro ⟨g, Ins, Del, h1, h2, h3, h4, h5⟩
  let m : ℕ × List D₁ → ℕ × List D₂ := fun f => (f.1, f.2.map e)
  have hm : Function.Injective m := by
    intro f f' hff
    simp only [m, Prod.mk.injEq] at hff
    exact Prod.ext hff.1 ((List.map_injective_iff.mpr e.injective) hff.2)
  refine ⟨e ∘ g, Ins.image m, Del.image m, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨hlt, hlen⟩, hnot⟩ := h1 f₀ hf₀
    refine ⟨⟨hlt, by simpa [m] using hlen⟩, fun hI₂ => hnot ((hI f₀).mpr hI₂)⟩
  · intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    exact (hI f₀).mp (h2 f₀ hf₀)
  · intro p hp
    have := h3 _ (hH p hp)
    simp [this]
  · intro α hα
    obtain ⟨h4a, h4b⟩ := h4 α hα
    have heq : (α.1, α.2.map (e ∘ g)) = m (α.1, α.2.map g) := by
      simp [m, List.map_map]
    rw [heq]
    refine ⟨?_, fun hD => h4b ?_⟩
    · rcases h4a with h | h
      · exact Or.inl ((hI _).mp h)
      · exact Or.inr (Finset.mem_image_of_mem m h)
    · obtain ⟨f₀, hf₀, hfeq⟩ := Finset.mem_image.mp hD
      rwa [← hm hfeq]
  · rw [Finset.card_image_of_injective _ hm, Finset.card_image_of_injective _ hm]
    exact h5

/-- Transport along an equivalence of constant domains that matches the head constraints
and the databases. -/
theorem Repairable.congr_equiv {V D₁ D₂ : Type} {B : Set (ℕ × List V)}
    {H₁ : Set (V × D₁)} {H₂ : Set (V × D₂)} {I₁ : Set (ℕ × List D₁)} {I₂ : Set (ℕ × List D₂)}
    {k : ℕ} (e : D₁ ≃ D₂) (hH : ∀ x c, (x, c) ∈ H₁ ↔ (x, e c) ∈ H₂)
    (hI : ∀ f : ℕ × List D₁, f ∈ I₁ ↔ (f.1, f.2.map e) ∈ I₂) :
    Repairable q B H₁ I₁ k ↔ Repairable q B H₂ I₂ k := by
  constructor
  · refine Repairable.map_equiv e (fun p hp => ?_) hI
    rw [hH]
    simpa using hp
  · refine Repairable.map_equiv e.symm (fun p hp => ?_) (fun f => ?_)
    · simpa using (hH p.1 p.2).mp hp
    · rw [hI]
      simp [List.map_map]

end Transport

/-! ### The concrete problem as a repair problem -/

/-- The well-formedness conditions of an input `⟨Q, I, a, k⟩` (part of `Problem.IsYes`):
`Q` is a PJ query over `q`, `I` is a database over `q`, and `len(a) = arity(Q)`. -/
def Valid (q : Param) (x : Instance) : Prop :=
  IsPJ q x.query ∧ IsDatabase q x.db ∧ x.tuple.length = x.query.head.length

instance (q : Param) (f : ℕ × List ℕ) : Decidable (WellTyped q f) := by
  unfold WellTyped; infer_instance

instance (q : Param) (Q : Query) : Decidable (IsPJ q Q) := by
  unfold IsPJ; infer_instance

instance (q : Param) (I : List Fact) : Decidable (IsDatabase q I) := by
  unfold IsDatabase; infer_instance

instance (q : Param) (x : Instance) : Decidable (Valid q x) := by
  unfold Valid; infer_instance

section Concrete

variable {q : Param}

private theorem map_eq_iff_zip {V D : Type} (g : V → D) :
    ∀ (l₁ : List V) (l₂ : List D), l₂.length = l₁.length →
      (l₁.map g = l₂ ↔ ∀ p ∈ l₁.zip l₂, g p.1 = p.2)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [map_eq_iff_zip g l₁ l₂ h]

/-- `Problem.IsYes` is validity together with the existence of a repair of size at most
`k`, in the form of `Repairable`. -/
theorem isYes_iff (x : Instance) :
    IsYes q x ↔ Valid q x ∧
      Repairable q {α | α ∈ x.query.body} {p | p ∈ x.query.head.zip x.tuple}
        {f | f ∈ x.db} x.bound := by
  unfold IsYes Valid
  constructor
  · rintro ⟨hpj, hdb, hlen, Ins, Del, ⟨⟨hwt, hdisj, hsub⟩, g, hhead, hatoms⟩, hcard⟩
    refine ⟨⟨hpj, hdb, hlen⟩, g, Ins, Del, fun f hf => ⟨hwt f hf, fun hI =>
      Finset.disjoint_left.mp hdisj hf (List.mem_toFinset.mpr hI)⟩,
      fun f hf => List.mem_toFinset.mp (hsub hf), (map_eq_iff_zip g _ _ hlen).mp hhead,
      fun α hα => ?_, ?_⟩
    · have := hatoms α hα
      simpa [applyUpdate, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset,
        or_comm] using this
    · have hd : Disjoint Ins Del := Finset.disjoint_left.mpr fun f hi hd =>
        Finset.disjoint_left.mp hdisj hi (hsub hd)
      rwa [Finset.card_union_of_disjoint hd] at hcard
  · rintro ⟨⟨hpj, hdb, hlen⟩, g, Ins, Del, h1, h2, h3, h4, h5⟩
    have hd : Disjoint Ins Del := Finset.disjoint_left.mpr fun f hi hd =>
      (h1 f hi).2 (h2 f hd)
    refine ⟨hpj, hdb, hlen, Ins, Del, ⟨⟨fun f hf => (h1 f hf).1,
      Finset.disjoint_left.mpr fun f hf hI => (h1 f hf).2 (List.mem_toFinset.mp hI),
      fun f hf => List.mem_toFinset.mpr (h2 f hf)⟩, g, (map_eq_iff_zip g _ _ hlen).mpr h3,
      fun α hα => ?_⟩, ?_⟩
    · have := h4 α hα
      simpa [applyUpdate, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset,
        or_comm] using this
    · rwa [Finset.card_union_of_disjoint hd]

private theorem getD_idxOf_of_mem_zip :
    ∀ (l₁ l₂ : List ℕ) (a b : ℕ), l₁.Nodup → (a, b) ∈ l₁.zip l₂ → l₂.getD (l₁.idxOf a) 0 = b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | a' :: l₁, b' :: l₂, a, b, hnd, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rw [List.nodup_cons] at hnd
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · have hne : a' ≠ a := fun he => hnd.1 (he ▸ (List.of_mem_zip h).1)
      rw [List.idxOf_cons_ne _ hne]
      simpa using getD_idxOf_of_mem_zip l₁ l₂ a b hnd.2 h

/-- A valid input always has a repair of size at most the number of body atoms. -/
theorem repairable_length (x : Instance) (hv : Valid q x) :
    Repairable q {α | α ∈ x.query.body} {p | p ∈ x.query.head.zip x.tuple}
      {f | f ∈ x.db} x.query.body.length := by
  classical
  let g : ℕ → ℕ := fun v => x.tuple.getD (x.query.head.idxOf v) 0
  let Ins : Finset Fact :=
    ((x.query.body.map fun α => (α.1, α.2.map g)).toFinset).filter (· ∉ x.db)
  refine ⟨g, Ins, ∅, ?_, by simp, ?_, ?_, ?_⟩
  · intro f hf
    simp only [Ins, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hf
    obtain ⟨⟨α, hα, rfl⟩, hnot⟩ := hf
    obtain ⟨hlt, hlen⟩ := (hv.1.1 α hα).1
    exact ⟨⟨hlt, by simpa using hlen⟩, hnot⟩
  · intro p hp
    exact getD_idxOf_of_mem_zip _ _ p.1 p.2 hv.1.2.1 hp
  · intro α hα
    refine ⟨?_, by simp⟩
    by_cases h : (α.1, α.2.map g) ∈ x.db
    · exact Or.inl h
    · refine Or.inr ?_
      simp only [Ins, Finset.mem_filter, List.mem_toFinset, List.mem_map]
      exact ⟨⟨α, hα, rfl⟩, h⟩
  · simp only [Finset.card_empty, add_zero]
    refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
    simp

/-- On a valid input, the bound can be capped at the number of body atoms. -/
theorem isYes_iff_cap (x : Instance) :
    IsYes q x ↔ Valid q x ∧
      Repairable q {α | α ∈ x.query.body} {p | p ∈ x.query.head.zip x.tuple}
        {f | f ∈ x.db} (min x.bound x.query.body.length) := by
  rw [isYes_iff]
  refine and_congr_right fun hv => ⟨fun h => ?_, fun h => h.mono (min_le_left _ _)⟩
  rcases le_total x.bound x.query.body.length with hk | hk
  · rwa [min_eq_left hk]
  · rw [min_eq_right hk]
    exact repairable_length x hv

end Concrete

/-! ### The problem on structures -/

section Structures

variable (q : Param) (A : Type) [(L q).Structure A]

/-- The body atoms of the query of a structure, over its elements as variables:
`(R, [x₁, …, xₖ])` for each `atom R x₁ … xₖ`. -/
def Atoms : Set (ℕ × List A) :=
  {α | ∃ (R : Fin q.arities.length) (y : Fin (arity q R) → A),
    RelMap (atomSym R) y ∧ α = (R.1, List.ofFn y)}

/-- The database of a structure, over the constant domain `A ⊕ ℕ` (the elements of `A`,
and countably many fresh constants): `(R, [c₁, …, cₖ])` for each `fact R c₁ … cₖ`. -/
def Facts : Set (ℕ × List (A ⊕ ℕ)) :=
  {f | ∃ (R : Fin q.arities.length) (c : Fin (arity q R) → A),
    RelMap (factSym R) c ∧ f = (R.1, List.ofFn fun i => Sum.inl (c i))}

/-- The head constraints of a structure: the variable `x` must be sent to the constant `c`
for each `ans x c`. -/
def Ans : Set (A × (A ⊕ ℕ)) :=
  {p | ∃ x c : A, RelMap (ansSym (q := q)) ![x, c] ∧ p = (x, Sum.inl c)}

/-- The size bound of a structure: the number of its marked elements. -/
noncomputable def boundCard : ℕ :=
  Nat.card {a : A // RelMap (boundSym (q := q)) ![a]}

/-- The semantics of `MA^PJ_bound` on a structure: there is a repair of the query of the
structure on its database, of size at most the number of marked elements, where inserted
facts may use fresh constants. -/
def Holds : Prop :=
  Repairable q (Atoms q A) (Ans q A) (Facts q A) (boundCard q A)

end Structures

section Invariance

variable {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

private theorem relMap_comp (e : A ≃[L q] B) {n : ℕ} (R : (L q).Relations n)
    (x : Fin n → A) : RelMap R (fun i => e (x i)) ↔ RelMap R x :=
  e.map_rel R x

private theorem holds_of_equiv (e : A ≃[L q] B) : Holds q A → Holds q B := by
  intro h
  let e' : A ⊕ ℕ ≃ B ⊕ ℕ := Equiv.sumCongr e.toEquiv (Equiv.refl ℕ)
  have hbound : boundCard q A = boundCard q B :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun a => relMap_equiv₁ e boundSym a)
  have step1 : Repairable q (Atoms q A) {p : A × (B ⊕ ℕ) | (e p.1, p.2) ∈ Ans q B}
      (Facts q B) (boundCard q A) := by
    refine (Repairable.congr_equiv e' (fun x c => ?_) (fun f => ?_)).mp h
    · constructor
      · rintro ⟨x', c', hr, hp⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        subst h1 h2
        exact ⟨e x, e c', (relMap_equiv₂ e ansSym x c').mp hr, rfl⟩
      · rintro ⟨x', c', hr, hp⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        rcases c with c | c
        · simp only [e', Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h2
          refine ⟨x, c, ?_, rfl⟩
          have h2' : e c = c' := h2
          rw [relMap_equiv₂ e ansSym x c, h2']
          simp only at h1
          rw [h1]
          exact hr
        · simp [e'] at h2
    · constructor
      · rintro ⟨R, c, hr, rfl⟩
        refine ⟨R, fun i => e (c i), (relMap_comp e _ c).mpr hr, ?_⟩
        simp only [e', List.map_ofFn, Function.comp_def, Equiv.sumCongr_apply, Sum.map_inl]
        rfl
      · rintro ⟨R, c, hr, hf⟩
        obtain ⟨f1, f2⟩ := f
        simp only [Prod.mk.injEq] at hf
        obtain ⟨rfl, hf⟩ := hf
        refine ⟨R, fun i => e.symm (c i), ?_, ?_⟩
        · rw [← relMap_comp e]
          simpa using hr
        · have hinj : Function.Injective (List.map e') :=
            List.map_injective_iff.mpr e'.injective
          refine Prod.ext rfl (hinj ?_)
          rw [hf]
          simp only [e', List.map_ofFn, Function.comp_def, Equiv.sumCongr_apply, Sum.map_inl]
          congr 1
          funext i
          congr 1
          exact (e.apply_symm_apply (c i)).symm
  have step2 := Repairable.comap (q := q) (B₁ := Atoms q B) (H₁ := Ans q B) e.symm
    (fun β hβ => ?_) (fun p hp => ?_) step1
  · show Repairable q (Atoms q B) (Ans q B) (Facts q B) (boundCard q B)
    rw [← hbound]
    exact step2
  · obtain ⟨R, y, hr, rfl⟩ := hβ
    refine ⟨R, fun i => e.symm (y i), ?_, by simp [List.map_ofFn, Function.comp_def]⟩
    rw [← relMap_comp e]
    simpa using hr
  · simpa using hp

/-- The semantics is invariant under isomorphism. -/
theorem holds_iso (e : A ≃[L q] B) : Holds q A ↔ Holds q B :=
  ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

end Invariance

/-- `MA^PJ_bound` over the schema `q`, as a decision problem on `L q`-structures. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => holds_iso e

/-! ### From structures to concrete inputs: renaming the constants -/

section Bridge

variable {q : Param}

private theorem exists_equiv_extend {A : Type} [Finite A] (cn : A → ℕ) (S : Set A)
    (hinj : Set.InjOn cn S) : ∃ e : ℕ ≃ A ⊕ ℕ, ∀ a ∈ S, e (cn a) = Sum.inl a := by
  classical
  by_cases hA : Nonempty A
  · let T : Set ℕ := cn '' S
    let f : T ↪ A ⊕ ℕ :=
      ⟨fun n => Sum.inl (Function.invFunOn cn S n.1), by
        rintro ⟨n, a, ha, rfl⟩ ⟨m, b, hb, rfl⟩ h
        simp only [Sum.inl.injEq] at h
        rw [hinj.leftInvOn_invFunOn ha, hinj.leftInvOn_invFunOn hb] at h
        simp [h]⟩
    have hT : Cardinal.mk T < Cardinal.mk ℕ := by
      rw [Cardinal.mk_nat]
      exact (Set.toFinite T).lt_aleph0
    obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt f hT nonempty_equiv_of_countable
    refine ⟨e, fun a ha => ?_⟩
    have := he ⟨cn a, a, ha, rfl⟩
    rw [this]
    show Sum.inl (Function.invFunOn cn S (cn a)) = Sum.inl a
    rw [hinj.leftInvOn_invFunOn ha]
  · obtain ⟨e⟩ : Nonempty (ℕ ≃ A ⊕ ℕ) := nonempty_equiv_of_countable
    exact ⟨e, fun a _ => absurd ⟨a⟩ hA⟩

/-- The structure semantics agrees with the repair problem on the database and head
constraints obtained by naming the constants of the structure by natural numbers through
`cn`, injective on the elements used as constants. -/
theorem repairable_bridge {A : Type} [Finite A] [(L q).Structure A]
    {B : Set (ℕ × List A)} {k : ℕ} (cn : A → ℕ) (S : Set A) (hinj : Set.InjOn cn S)
    (hfS : ∀ R (c : Fin (arity q R) → A), RelMap (factSym R) c → ∀ i, c i ∈ S)
    (haS : ∀ x c : A, RelMap (ansSym (q := q)) ![x, c] → c ∈ S)
    (Hm : Set (A × ℕ))
    (hH : ∀ x c, (x, c) ∈ Hm ↔ ∃ c' : A, RelMap (ansSym (q := q)) ![x, c'] ∧ c = cn c')
    (I : Set (ℕ × List ℕ))
    (hI : ∀ f, f ∈ I ↔ ∃ (R : Fin q.arities.length) (c : Fin (arity q R) → A),
      RelMap (factSym R) c ∧ f = (R.1, List.ofFn fun i => cn (c i))) :
    Repairable q B Hm I k ↔ Repairable q B (Ans q A) (Facts q A) k := by
  obtain ⟨e, he⟩ := exists_equiv_extend cn S hinj
  refine Repairable.congr_equiv e (fun x c => ?_) (fun f => ?_)
  · rw [hH]
    constructor
    · rintro ⟨c', hr, rfl⟩
      exact ⟨x, c', hr, by rw [he c' (haS x c' hr)]⟩
    · rintro ⟨x', c', hr, hp⟩
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hp
      refine ⟨c', hr, e.injective ?_⟩
      rw [h2, he c' (haS x c' hr)]
  · rw [hI]
    constructor
    · rintro ⟨R, c, hr, rfl⟩
      refine ⟨R, c, hr, ?_⟩
      simp only [List.map_ofFn, Function.comp_def, he _ (hfS R c hr _)]
    · rintro ⟨R, c, hr, hf⟩
      obtain ⟨f1, f2⟩ := f
      simp only [Prod.mk.injEq] at hf
      obtain ⟨rfl, hf⟩ := hf
      refine ⟨R, c, hr, Prod.ext rfl ((List.map_injective_iff.mpr e.injective) ?_)⟩
      rw [hf]
      simp only [List.map_ofFn, Function.comp_def, he _ (hfS R c hr _)]

end Bridge

/-! ### Well-formedness -/

section WellFormed

variable (q : Param)

/-- No element is marked `err`. -/
noncomputable def wfNoErr : (L q).Sentence :=
  Formula.iAlls (Fin 1) (∼ (errSym.formula₁ (Term.var (Sum.inr 0))))

/-- No body atom repeats a variable. -/
noncomputable def wfAtomsDistinct : (L q).Sentence :=
  Formula.iInf fun R : Fin q.arities.length =>
    Formula.iAlls (Fin (arity q R))
      ((atomSym R).formula (fun i => Term.var (Sum.inr i)) ⟹
        Formula.iInf fun p : {p : Fin (arity q R) × Fin (arity q R) // p.1 ≠ p.2} =>
          ∼ (Term.equal (Term.var (Sum.inr p.1.1)) (Term.var (Sum.inr p.1.2))))

/-- Each head variable is sent to at most one constant. -/
noncomputable def wfAnsFunctional : (L q).Sentence :=
  Formula.iAlls (Fin 3)
    (ansSym.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⟹
      (ansSym.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)) ⟹
        Term.equal (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))))

/-- Each head variable occurs in some body atom (safety). -/
noncomputable def wfAnsSafe : (L q).Sentence :=
  Formula.iAlls (Fin 2)
    (ansSym.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⟹
      Formula.iSup fun Ri : (Σ R : Fin q.arities.length, Fin (arity q R)) =>
        Formula.iExs (Fin (arity q Ri.1))
          ((atomSym Ri.1).formula (fun i => Term.var (Sum.inr i)) ⊓
            Term.equal (Term.var (Sum.inr Ri.2)) (Term.var (Sum.inl (Sum.inr 0)))))

/-- The well-formedness sentence: no `err` mark, no body atom with a repeated variable,
each head variable sent to at most one constant, and each head variable occurring in the
body. -/
noncomputable def wfSentence : (L q).Sentence :=
  wfNoErr q ⊓ wfAtomsDistinct q ⊓ wfAnsFunctional q ⊓ wfAnsSafe q

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness conditions, as a predicate on structures. -/
def WF (A : Type) [(L q).Structure A] : Prop :=
  (∀ a : A, ¬ RelMap (errSym (q := q)) ![a]) ∧
  (∀ (R : Fin q.arities.length) (y : Fin (arity q R) → A),
    RelMap (atomSym R) y → Function.Injective y) ∧
  (∀ x c c' : A, RelMap (ansSym (q := q)) ![x, c] → RelMap (ansSym (q := q)) ![x, c'] →
    c = c') ∧
  (∀ x c : A, RelMap (ansSym (q := q)) ![x, c] →
    ∃ (R : Fin q.arities.length) (y : Fin (arity q R) → A) (i : Fin (arity q R)),
      RelMap (atomSym R) y ∧ y i = x)

variable {q}

theorem realize_wfSentence (A : Type) [(L q).Structure A] :
    A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, WF, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [wfNoErr, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₁,
      Term.realize_var, Sum.elim_inr]
    exact ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
  · simp only [wfAtomsDistinct, Formula.realize_iInf, Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_rel, Formula.realize_not, Formula.realize_equal,
      Term.realize_var, Sum.elim_inr]
    refine forall_congr' fun R => forall_congr' fun y => imp_congr_right fun _ => ?_
    constructor
    · intro h i j hij
      by_contra hne
      exact h ⟨(i, j), hne⟩ hij
    · intro h p hp
      exact p.2 (h hp)
  · simp only [wfAnsFunctional, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
    constructor
    · intro h x c c' h1 h2
      exact h ![x, c, c'] h1 h2
    · intro h v h1 h2
      exact h (v 0) (v 1) (v 2) h1 h2
  · simp only [wfAnsSafe, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₂,
      Formula.realize_iSup, Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Sigma.exists]
    constructor
    · intro h x c hr
      obtain ⟨R, i, y, h1, h2⟩ := h ![x, c] hr
      exact ⟨R, y, i, h1, h2⟩
    · intro h v hr
      obtain ⟨R, y, i, h1, h2⟩ := h (v 0) (v 1) hr
      exact ⟨R, i, y, h1, h2⟩

end WellFormed

/-! ### The encoding -/

section Encoding

/-- The `j`-th entry of a list of names (`0` past its end). -/
def nameAt (l : List ℕ) (j : ℕ) : ℕ := l.getD j 0

/-- The variables of an input, without repetition: the head variables, then those of the
body atoms. Variable number `j` is encoded by the element `j`. -/
def vars (x : Instance) : List ℕ := (x.query.head ++ x.query.body.flatMap Prod.snd).dedup

/-- The constants of an input, without repetition: those of the tuple, then those of the
database facts. Constant number `j` is encoded by the element `j`. -/
def consts (x : Instance) : List ℕ := (x.tuple ++ x.db.flatMap Prod.snd).dedup

/-- The size bound, capped at the number of body atoms. -/
def cappedBound (x : Instance) : ℕ := min x.bound x.query.body.length

/-- The relations of the encoding of an input `x`, on the universe `Fin (size x)`:
* `atom R y` iff the `y i` are numbers of variables and the body has the atom `R` over these
  variables;
* `fact R c` iff the `c i` are numbers of constants and the database has the fact `R` over
  these constants;
* `ans x c` iff `x` is the number of a variable, `c` the number of a constant, and the
  variable occurs in the head at a position where the tuple has the constant;
* `bound a` iff `a < min k |body|`;
* `err` holds everywhere if the input is not valid, and nowhere otherwise. -/
def encRel (q : Param) (x : Instance) :
    {n : ℕ} → Rel q n → (Fin n → Fin (Problem.size x)) → Bool
  | _, .atom R, y =>
    decide ((∀ i, (y i : ℕ) < (vars x).length) ∧
      (R.1, List.ofFn fun i => nameAt (vars x) (y i)) ∈ x.query.body)
  | _, .fact R, c =>
    decide ((∀ i, (c i : ℕ) < (consts x).length) ∧
      (R.1, List.ofFn fun i => nameAt (consts x) (c i)) ∈ x.db)
  | _, .ans, v =>
    decide ((v 0 : ℕ) < (vars x).length ∧ (v 1 : ℕ) < (consts x).length ∧
      (nameAt (vars x) (v 0), nameAt (consts x) (v 1)) ∈ x.query.head.zip x.tuple)
  | _, .bound, v => decide ((v 0 : ℕ) < cappedBound x)
  | _, .err, _ => !decide (Valid q x)

/-- The encoding of inputs: the universe has one element per unit of `Problem.size`, and
the relations are `encRel`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ := fun x => Fin (Problem.size x)
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R => encRel q x R
  card_le := Encoding.linear_bound (c := 1) fun x => by simp
  le_card := Encoding.linear_bound (c := 1) fun x => by simp

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

end Encoding

/-! ### Faithfulness of the encoding -/

section Faithful

variable {q : Param}

private theorem nameAt_idxOf {l : List ℕ} {v : ℕ} (h : v ∈ l) : nameAt l (l.idxOf v) = v := by
  unfold nameAt
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

private theorem idxOf_nameAt {l : List ℕ} (hl : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l.idxOf (nameAt l j) = j := by
  unfold nameAt
  rw [List.getD_eq_getElem _ _ hj]
  exact hl.idxOf_getElem j hj

private theorem nameAt_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : nameAt l j ∈ l := by
  unfold nameAt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem nameAt_inj {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : nameAt l i = nameAt l j) : i = j := by
  rw [← idxOf_nameAt hl hi, ← idxOf_nameAt hl hj, h]

private theorem length_le_natList (l : List ℕ) :
    l.length ≤ (l.map fun n => bitLength n + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem flat_le_pairList (l : List (ℕ × List ℕ)) :
    (l.flatMap Prod.snd).length + l.length ≤ (l.map pairSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := length_le_natList a.2
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons, pairSize, natListSize]
    omega

private theorem vars_length_lt (x : Instance) : (vars x).length < Problem.size x := by
  have h1 : (vars x).length ≤ (x.query.head ++ x.query.body.flatMap Prod.snd).length :=
    (List.dedup_sublist _).length_le
  have h2 := length_le_natList x.query.head
  have h3 := flat_le_pairList x.query.body
  simp only [List.length_append] at h1
  unfold Problem.size querySize natListSize pairListSize
  omega

private theorem consts_length_lt (x : Instance) : (consts x).length < Problem.size x := by
  have h1 : (consts x).length ≤ (x.tuple ++ x.db.flatMap Prod.snd).length :=
    (List.dedup_sublist _).length_le
  have h2 := length_le_natList x.tuple
  have h3 := flat_le_pairList x.db
  simp only [List.length_append] at h1
  unfold Problem.size querySize natListSize pairListSize
  omega

private theorem body_length_lt (x : Instance) : x.query.body.length < Problem.size x := by
  have h3 := flat_le_pairList x.query.body
  unfold Problem.size querySize pairListSize
  omega

private theorem mem_vars {x : Instance} {v : ℕ} :
    v ∈ vars x ↔ v ∈ x.query.head ∨ ∃ α ∈ x.query.body, v ∈ α.2 := by
  simp [vars, List.mem_flatMap]

private theorem mem_consts {x : Instance} {v : ℕ} :
    v ∈ consts x ↔ v ∈ x.tuple ∨ ∃ f ∈ x.db, v ∈ f.2 := by
  simp [consts, List.mem_flatMap]

/-- The element encoding the variable `v`. -/
private def varElem (q : Param) (x : Instance) (v : ℕ) : (encoding q).Univ x :=
  (⟨(vars x).idxOf v, lt_of_le_of_lt List.idxOf_le_length (vars_length_lt x)⟩ :
    Fin (Problem.size x))

/-- The element encoding the constant `c`. -/
private def constElem (q : Param) (x : Instance) (c : ℕ) : (encoding q).Univ x :=
  (⟨(consts x).idxOf c, lt_of_le_of_lt List.idxOf_le_length (consts_length_lt x)⟩ :
    Fin (Problem.size x))

variable (x : Instance)

private theorem enc_atom (R : Fin q.arities.length)
    (y : Fin (arity q R) → (encoding q).Univ x) :
    RelMap (atomSym R) y ↔ (∀ i, Fin.val (y i) < (vars x).length) ∧
      (R.1, List.ofFn fun i => nameAt (vars x) (Fin.val (y i))) ∈ x.query.body := by
  change encRel q x (Rel.atom R) y = true ↔ _
  simp [encRel]

private theorem enc_fact (R : Fin q.arities.length)
    (c : Fin (arity q R) → (encoding q).Univ x) :
    RelMap (factSym R) c ↔ (∀ i, Fin.val (c i) < (consts x).length) ∧
      (R.1, List.ofFn fun i => nameAt (consts x) (Fin.val (c i))) ∈ x.db := by
  change encRel q x (Rel.fact R) c = true ↔ _
  simp [encRel]

private theorem enc_ans (a c : (encoding q).Univ x) :
    RelMap (ansSym (q := q)) ![a, c] ↔ Fin.val a < (vars x).length ∧
      Fin.val c < (consts x).length ∧
      (nameAt (vars x) (Fin.val a), nameAt (consts x) (Fin.val c)) ∈
        x.query.head.zip x.tuple := by
  change encRel q x Rel.ans ![a, c] = true ↔ _
  simp only [encRel]
  exact decide_eq_true_iff

private theorem enc_bound (a : (encoding q).Univ x) :
    RelMap (boundSym (q := q)) ![a] ↔ Fin.val a < cappedBound x := by
  change encRel q x Rel.bound ![a] = true ↔ _
  simp only [encRel]
  exact decide_eq_true_iff

private theorem enc_err (a : (encoding q).Univ x) :
    RelMap (errSym (q := q)) ![a] ↔ ¬ Valid q x := by
  change encRel q x Rel.err ![a] = true ↔ _
  simp [encRel]

private theorem boundCard_enc : boundCard q ((encoding q).Univ x) = cappedBound x := by
  have hle : cappedBound x ≤ Problem.size x :=
    (min_le_right _ _).trans (body_length_lt x).le
  unfold boundCard
  rw [Nat.card_congr (β := Fin (cappedBound x))
    { toFun := fun a => ⟨Fin.val a.1, (enc_bound x a.1).mp a.2⟩
      invFun := fun b => ⟨(⟨b.1, lt_of_lt_of_le b.2 hle⟩ : Fin (Problem.size x)),
        (enc_bound x _).mpr b.2⟩
      left_inv := fun a => rfl
      right_inv := fun b => rfl }]
  simp

/-- A list of names, read back through the elements encoding them. -/
private theorem ofFn_nameAt_idxOf {k : ℕ} (names l : List ℕ) (hlen : l.length = k)
    (hmem : ∀ v ∈ l, v ∈ names) :
    (List.ofFn fun i : Fin k =>
      nameAt names (names.idxOf (l[i.1]'(by rw [hlen]; exact i.2)))) = l := by
  refine List.ext_getElem (by simp [hlen]) fun n h1 h2 => ?_
  simp [nameAt_idxOf (hmem _ (List.getElem_mem h2))]

private theorem atom_of_mem_body (hv : Valid q x) {α : Atom} (hα : α ∈ x.query.body) :
    ∃ (R : Fin q.arities.length) (y : Fin (arity q R) → (encoding q).Univ x),
      RelMap (atomSym R) y ∧ (α.1, α.2.map (varElem q x)) = (R.1, List.ofFn y) := by
  obtain ⟨⟨hlt, hlen⟩, -⟩ := hv.1.1 α hα
  have hmem : ∀ v ∈ α.2, v ∈ vars x := fun v hv' => mem_vars.mpr (Or.inr ⟨α, hα, hv'⟩)
  refine ⟨⟨α.1, hlt⟩, fun i => varElem q x (α.2[i.1]'(by rw [hlen]; exact i.2)), ?_, ?_⟩
  · rw [enc_atom]
    refine ⟨fun i => List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem _)), ?_⟩
    have h := ofFn_nameAt_idxOf (k := arity q ⟨α.1, hlt⟩) (vars x) α.2 hlen hmem
    have : ((⟨α.1, hlt⟩ : Fin q.arities.length).1,
        List.ofFn fun i : Fin (arity q ⟨α.1, hlt⟩) =>
          nameAt (vars x) (varElem q x (α.2[i.1]'(by rw [hlen]; exact i.2))).1) = α :=
      Prod.ext rfl h
    rw [this]
    exact hα
  · refine Prod.ext rfl (List.ext_getElem (by simp [hlen, List.length_ofFn]) fun n h1 h2 => ?_)
    simp [List.getElem_ofFn]

private theorem fact_of_mem_db (hv : Valid q x) {f : Fact} (hf : f ∈ x.db) :
    ∃ (R : Fin q.arities.length) (c : Fin (arity q R) → (encoding q).Univ x),
      RelMap (factSym R) c ∧ f = (R.1, List.ofFn fun i => nameAt (consts x) (Fin.val (c i))) := by
  obtain ⟨hlt, hlen⟩ := hv.2.1 f hf
  have hmem : ∀ v ∈ f.2, v ∈ consts x := fun v hv' => mem_consts.mpr (Or.inr ⟨f, hf, hv'⟩)
  have h := ofFn_nameAt_idxOf (k := arity q ⟨f.1, hlt⟩) (consts x) f.2 hlen hmem
  have heq : f = ((⟨f.1, hlt⟩ : Fin q.arities.length).1,
      List.ofFn fun i : Fin (arity q ⟨f.1, hlt⟩) =>
        nameAt (consts x) (constElem q x (f.2[i.1]'(by rw [hlen]; exact i.2))).1) :=
    Prod.ext rfl h.symm
  refine ⟨⟨f.1, hlt⟩, fun i => constElem q x (f.2[i.1]'(by rw [hlen]; exact i.2)), ?_, heq⟩
  rw [enc_fact]
  refine ⟨fun i => List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem _)), ?_⟩
  rw [← heq]
  exact hf

/-- On a valid input, the encoded structure is a yes-instance exactly when the input has a
repair within the capped bound. -/
private theorem holds_enc_iff (hv : Valid q x) :
    Holds q ((encoding q).Univ x) ↔
      Repairable q {α | α ∈ x.query.body} {p | p ∈ x.query.head.zip x.tuple}
        {f | f ∈ x.db} (cappedBound x) := by
  let Hm : Set ((encoding q).Univ x × ℕ) :=
    {p | Fin.val p.1 < (vars x).length ∧
      (nameAt (vars x) (Fin.val p.1), p.2) ∈ x.query.head.zip x.tuple}
  have stepA : Repairable q {α | α ∈ x.query.body} {p | p ∈ x.query.head.zip x.tuple}
        {f | f ∈ x.db} (cappedBound x) ↔
      Repairable q (Atoms q ((encoding q).Univ x)) Hm {f | f ∈ x.db} (cappedBound x) := by
    constructor
    · refine Repairable.comap (fun j : (encoding q).Univ x => nameAt (vars x) (Fin.val j))
        (fun β hβ => ?_) (fun p hp => hp.2)
      obtain ⟨R, y, h, rfl⟩ := hβ
      have := ((enc_atom x R y).mp h).2
      simpa [List.map_ofFn, Function.comp_def] using this
    · refine Repairable.comap (varElem q x) (fun α hα => ?_) (fun p hp => ?_)
      · obtain ⟨R, y, h, heq⟩ := atom_of_mem_body x hv hα
        exact ⟨R, y, h, heq⟩
      · have hmem : p.1 ∈ vars x := mem_vars.mpr (Or.inl (List.of_mem_zip hp).1)
        refine ⟨List.idxOf_lt_length_of_mem hmem, ?_⟩
        show (nameAt (vars x) ((vars x).idxOf p.1), p.2) ∈ _
        rw [nameAt_idxOf hmem]
        exact hp
  have stepB := repairable_bridge (B := Atoms q ((encoding q).Univ x)) (k := cappedBound x)
    (fun j : (encoding q).Univ x => nameAt (consts x) (Fin.val j))
    {j | Fin.val j < (consts x).length}
    (fun a ha b hb h => Fin.ext (nameAt_inj (List.nodup_dedup _) ha hb h))
    (fun R c h i => ((enc_fact x R c).mp h).1 i)
    (fun a c h => ((enc_ans x a c).mp h).2.1) Hm
    (fun a c => by
      constructor
      · rintro ⟨ha, hz⟩
        have hmem : c ∈ consts x := mem_consts.mpr (Or.inl (List.of_mem_zip hz).2)
        refine ⟨constElem q x c, (enc_ans x a _).mpr ⟨ha, List.idxOf_lt_length_of_mem hmem, ?_⟩,
          (nameAt_idxOf hmem).symm⟩
        show (_, nameAt (consts x) ((consts x).idxOf c)) ∈ _
        rw [nameAt_idxOf hmem]
        exact hz
      · rintro ⟨c', h, rfl⟩
        obtain ⟨h1, -, h3⟩ := (enc_ans x a c').mp h
        exact ⟨h1, h3⟩)
    {f | f ∈ x.db}
    (fun f => by
      constructor
      · intro hf
        exact fact_of_mem_db x hv hf
      · rintro ⟨R, c, h, rfl⟩
        exact ((enc_fact x R c).mp h).2)
  unfold Holds
  rw [boundCard_enc, ← stepB, ← stepA]

/-- The encoding of a valid input is well-formed. -/
private theorem wf_enc (hv : Valid q x) : WF q ((encoding q).Univ x) := by
  refine ⟨fun a h => (enc_err x a).mp h hv, fun R y h => ?_, fun a c c' h h' => ?_,
    fun a c h => ?_⟩
  · obtain ⟨-, hb⟩ := (enc_atom x R y).mp h
    have hnd := (hv.1.1 _ hb).2
    rw [List.nodup_ofFn] at hnd
    exact Function.Injective.of_comp (f := fun j : (encoding q).Univ x =>
      nameAt (vars x) (Fin.val j)) hnd
  · obtain ⟨-, hc, hz⟩ := (enc_ans x a c).mp h
    obtain ⟨-, hc', hz'⟩ := (enc_ans x a c').mp h'
    have e1 := getD_idxOf_of_mem_zip _ _ _ _ hv.1.2.1 hz
    have e2 := getD_idxOf_of_mem_zip _ _ _ _ hv.1.2.1 hz'
    exact Fin.ext (nameAt_inj (List.nodup_dedup _) hc hc' (e1.symm.trans e2))
  · obtain ⟨ha, -, hz⟩ := (enc_ans x a c).mp h
    obtain ⟨α, hα, hin⟩ := hv.1.2.2 _ (List.of_mem_zip hz).1
    obtain ⟨R, y, hR, heq⟩ := atom_of_mem_body x hv hα
    have hmem : varElem q x (nameAt (vars x) (Fin.val a)) ∈ List.ofFn y := by
      have := congrArg Prod.snd heq
      simp only at this
      rw [← this]
      exact List.mem_map_of_mem hin
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    refine ⟨R, y, i, hR, ?_⟩
    rw [hi]
    exact Fin.ext (idxOf_nameAt (List.nodup_dedup _) ha)

theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  rw [DecisionProblem.min_holds]
  change IsYes q x ↔ ((encoding q).Univ x ⊨ wfSentence q) ∧ Holds q ((encoding q).Univ x)
  rw [realize_wfSentence, isYes_iff_cap]
  by_cases hv : Valid q x
  · rw [holds_enc_iff x hv]
    exact ⟨fun h => ⟨wf_enc x hv, h.2⟩, fun h => ⟨hv, h.2⟩⟩
  · refine iff_of_false (fun h => hv h.1) (fun h => ?_)
    have a : (encoding q).Univ x := ⟨0, lt_of_le_of_lt (Nat.zero_le _) (vars_length_lt x)⟩
    exact h.1.1 a ((enc_err x a).mpr hv)

end Faithful

/-! ### The decoding -/

section Decoding

variable {q : Param}

private theorem mem_tuples (N k : ℕ) (y : Fin k → Fin N) :
    ∃ m : Fin (N ^ k), finFunctionFinEquiv.symm m = y :=
  ⟨finFunctionFinEquiv y, Equiv.symm_apply_apply _ _⟩

variable (q) in
/-- The body atoms of a presented structure, its elements numbered as variables. -/
def decodeAtoms (S : FinPresentation (L q)) : List Atom :=
  (List.finRange q.arities.length).flatMap fun R =>
    (((List.finRange (S.card ^ arity q R)).map fun m => finFunctionFinEquiv.symm m).filter
      fun y => S.relBool (atomSym R) y).map
      fun y => (R.1, List.ofFn fun i => (y i : ℕ))

variable (q) in
/-- The database facts of a presented structure, its elements numbered as constants. -/
def decodeFacts (S : FinPresentation (L q)) : List Fact :=
  (List.finRange q.arities.length).flatMap fun R =>
    (((List.finRange (S.card ^ arity q R)).map fun m => finFunctionFinEquiv.symm m).filter
      fun c => S.relBool (factSym R) c).map
      fun c => (R.1, List.ofFn fun i => (c i : ℕ))

variable (q) in
/-- The pairs `(x, c)` with `ans x c` in a presented structure. -/
def decodePairs (S : FinPresentation (L q)) : List (Fin S.card × Fin S.card) :=
  (List.finRange S.card).flatMap fun i =>
    ((List.finRange S.card).filter fun j => S.relBool (ansSym (q := q)) ![i, j]).map
      fun j => (i, j)

variable (q) in
/-- The input read off a presented structure: element `j` is variable `j` and constant `j`;
the head and the tuple list the pairs of `ans`; the bound is the number of marked
elements. -/
def decodeRaw (S : FinPresentation (L q)) : Instance where
  query :=
    { head := (decodePairs q S).map fun p => (p.1 : ℕ)
      body := decodeAtoms q S }
  db := decodeFacts q S
  tuple := (decodePairs q S).map fun p => (p.2 : ℕ)
  bound := (Finset.univ.filter fun a : Fin S.card => S.relBool (boundSym (q := q)) ![a]).card

variable (q) in
/-- The decoder: the input read off the structure, when it is valid. -/
def decode (S : FinPresentation (L q)) : Option Instance :=
  if Valid q (decodeRaw q S) then some (decodeRaw q S) else none

variable (S : FinPresentation (L q))

private theorem mem_decodeAtoms (α : Atom) :
    α ∈ decodeAtoms q S ↔ ∃ (R : Fin q.arities.length) (y : Fin (arity q R) → Fin S.card),
      RelMap (atomSym R) y ∧ α = (R.1, List.ofFn fun i => (y i : ℕ)) := by
  simp only [decodeAtoms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, mem_tuples, true_and, FinPresentation.relMap_iff]
  constructor
  · rintro ⟨R, y, hy, rfl⟩
    exact ⟨R, y, hy, rfl⟩
  · rintro ⟨R, y, hy, rfl⟩
    exact ⟨R, y, hy, rfl⟩

private theorem mem_decodeFacts (f : Fact) :
    f ∈ decodeFacts q S ↔ ∃ (R : Fin q.arities.length) (c : Fin (arity q R) → Fin S.card),
      RelMap (factSym R) c ∧ f = (R.1, List.ofFn fun i => (c i : ℕ)) := by
  simp only [decodeFacts, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, mem_tuples, true_and, FinPresentation.relMap_iff]
  constructor
  · rintro ⟨R, c, hc, rfl⟩
    exact ⟨R, c, hc, rfl⟩
  · rintro ⟨R, c, hc, rfl⟩
    exact ⟨R, c, hc, rfl⟩

private theorem mem_decodePairs (p : Fin S.card × Fin S.card) :
    p ∈ decodePairs q S ↔ RelMap (ansSym (q := q)) ![p.1, p.2] := by
  simp only [decodePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, FinPresentation.relMap_iff]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    exact hj
  · intro h
    exact ⟨p.1, p.2, h, rfl⟩

private theorem nodup_decodePairs : (decodePairs q S).Nodup := by
  rw [decodePairs, List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange _).filter _).map (fun j j' h => (Prod.mk.inj h).2),
    (List.nodup_finRange _).pairwise_of_forall_ne fun i _ i' _ hne => ?_⟩
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨j, -, rfl⟩ := hp
  obtain ⟨j', -, hj'⟩ := hp'
  exact hne (Prod.mk.inj hj').1.symm

private theorem zip_decodeRaw :
    (decodeRaw q S).query.head.zip (decodeRaw q S).tuple =
      (decodePairs q S).map fun p => ((p.1 : ℕ), (p.2 : ℕ)) :=
  List.zip_map'

private theorem decode_sound (x : Instance) (hx : x ∈ decode q S) :
    IsYes q x ↔ problem q (Fin S.card) := by
  have hv : Valid q (decodeRaw q S) := by
    by_contra hv
    simp [decode, hv] at hx
  have hx' : x = decodeRaw q S := by
    simp only [decode, hv, ite_true, Option.mem_def, Option.some.injEq] at hx
    exact hx.symm
  subst hx'
  rw [isYes_iff, and_iff_right hv]
  change _ ↔ Holds q (Fin S.card)
  have hbound : boundCard q (Fin S.card) = (decodeRaw q S).bound := by
    have : boundCard q (Fin S.card) =
        Nat.card {a : Fin S.card // S.relBool (boundSym (q := q)) ![a] = true} := rfl
    rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  let Hm : Set (Fin S.card × ℕ) :=
    {p | ((p.1 : ℕ), p.2) ∈ (decodeRaw q S).query.head.zip (decodeRaw q S).tuple}
  have stepA : Repairable q {α | α ∈ (decodeRaw q S).query.body}
        {p | p ∈ (decodeRaw q S).query.head.zip (decodeRaw q S).tuple}
        {f | f ∈ (decodeRaw q S).db} (decodeRaw q S).bound ↔
      Repairable q (Atoms q (Fin S.card)) Hm {f | f ∈ (decodeRaw q S).db}
        (decodeRaw q S).bound := by
    constructor
    · refine Repairable.comap (fun j : Fin S.card => (j : ℕ)) (fun β hβ => ?_)
        (fun p hp => hp)
      obtain ⟨R, y, h, rfl⟩ := hβ
      exact (mem_decodeAtoms S _).mpr ⟨R, y, h, by simp [List.map_ofFn, Function.comp_def]⟩
    · refine Repairable.map_inj (fun j : Fin S.card => (j : ℕ)) Fin.val_injective
        (fun α hα => ?_) (fun p hp => ?_)
      · obtain ⟨R, y, h, rfl⟩ := (mem_decodeAtoms S α).mp hα
        exact ⟨(R.1, List.ofFn y), ⟨R, y, h, rfl⟩, by simp [List.map_ofFn, Function.comp_def]⟩
      · have hp' := hp
        simp only [zip_decodeRaw, List.mem_map] at hp'
        obtain ⟨⟨i, j⟩, -, rfl⟩ := hp'
        exact ⟨i, rfl, hp⟩
  have stepB := repairable_bridge (B := Atoms q (Fin S.card)) (k := (decodeRaw q S).bound)
    (fun j : Fin S.card => (j : ℕ)) Set.univ (Fin.val_injective.injOn)
    (fun _ _ _ _ => Set.mem_univ _) (fun _ _ _ => Set.mem_univ _) Hm
    (fun a c => by
      simp only [Hm, zip_decodeRaw, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, hp, hi, rfl⟩
        obtain rfl : i = a := Fin.ext hi
        exact ⟨j, (mem_decodePairs S (i, j)).mp hp, rfl⟩
      · rintro ⟨c', h, rfl⟩
        exact ⟨(a, c'), (mem_decodePairs S (a, c')).mpr h, rfl, rfl⟩)
    {f | f ∈ (decodeRaw q S).db} (fun f => mem_decodeFacts S f)
  unfold Holds
  rw [hbound, ← stepB, ← stepA]

private theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode q S).isSome := by
  have hwf : WF q (Fin S.card) := (realize_wfSentence _).mp hW
  obtain ⟨-, hinj, hfun, hsafe⟩ := hwf
  have hv : Valid q (decodeRaw q S) := by
    refine ⟨⟨fun α hα => ?_, ?_, fun v hv => ?_⟩, fun f hf => ?_, by simp [decodeRaw]⟩
    · obtain ⟨R, y, h, rfl⟩ := (mem_decodeAtoms S α).mp hα
      exact ⟨⟨R.2, by simp⟩, List.nodup_ofFn.mpr (Fin.val_injective.comp (hinj R y h))⟩
    · refine (nodup_decodePairs S).map_on fun p hp p' hp' he => ?_
      have h1 : p.1 = p'.1 := Fin.ext he
      have hp1 := (mem_decodePairs S p).mp hp
      have hp2 := (mem_decodePairs S p').mp hp'
      rw [← h1] at hp2
      exact Prod.ext h1 (hfun _ _ _ hp1 hp2)
    · simp only [decodeRaw, List.mem_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      obtain ⟨R, y, i, hR, hi⟩ := hsafe _ _ ((mem_decodePairs S p).mp hp)
      refine ⟨(R.1, List.ofFn fun i => (y i : ℕ)), (mem_decodeAtoms S _).mpr ⟨R, y, hR, rfl⟩,
        List.mem_ofFn.mpr ⟨i, by simp [hi]⟩⟩
    · obtain ⟨R, c, h, rfl⟩ := (mem_decodeFacts S f).mp hf
      exact ⟨R.2, by simp⟩
  simp [decode, hv]

variable (q) in
/-- The computable decoding of well-formed structures into inputs. -/
def decoding : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound
  total := decode_total

end Decoding

end Spec

/-- Theorem 4.6, item 1: `MA^PJ_bound` is in NP for every schema, and NP-hard for some
schema containing a unary and a binary relation symbol, on well-formed structures. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NP) ∧
  (∃ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
