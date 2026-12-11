import Problem
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# `eval-#ms_ACQ` (constant-free queries) on finite structures

The counting problem of `Problem.lean` – given a schema, a constant-free Boolean acyclic
conjunctive query `q` and a database `D`, count the minimal supports of `q` in `D` – as a
counting problem of the library on finite structures, with:

* `Spec.L`, the vocabulary of the encoded instances;
* `Spec.problem`, the count on structures;
* `Spec.wfSentence` / `Spec.wellFormed`, the first-order well-formedness condition;
* `Spec.encoding`, the encoding of `Problem.Instance`, with `Spec.encoding_size`;
* `Spec.faithful`, the encoding computes `Problem.count`;
* `Spec.decoding`, the computable decoding of well-formed structures;
* `MainStatement`, the statement of Theorem 6.3 (first sentence) of Bienvenu, Figueira,
  Lafourcade (PODS 2025).

## The encoding

An instance `I = (σ, q, D)` is encoded on a universe with six sorts of elements:

* one *relation* element per relation name `0, …, k-1` of the schema `σ` (`k = σ.length`);
* `size I` *position* elements `0, …, size I - 1`;
* one *variable* element per variable occurring in `q`;
* one *constant* element per constant occurring in `D`;
* one *atom* element per distinct atom of `q`;
* one *fact* element per fact of `D`.

Relations: the six sorts (unary), `hasPos(r, p)` (position `p` is below the arity of `r`,
so the arity of `r`, capped at `size I`, is the size of the marked set of positions),
`relOf(e, r)` (atom or fact `e` is over relation `r`), and `arg(e, p, t)` (the term of
atom or fact `e` at position `p` is `t`).
-/

namespace FirstOrder.Language

/-- The relational vocabulary of encoded `eval-#ms_ACQ` instances: six sorts (relation
names, positions, variables, constants, query atoms, database facts), the arities of
the relation names as sets of positions, the relation name of each atom and fact, and the
term at each position of each atom and fact. -/
fo_language acqms with aq where
  /-- `rel r`: `r` is a relation name of the schema. -/
  rel : 1
  /-- `pos p`: `p` is a position (an attribute index). -/
  pos : 1
  /-- `var x`: `x` is a variable of the query. -/
  var : 1
  /-- `cst c`: `c` is a constant of the database. -/
  cst : 1
  /-- `atom a`: `a` is an atom of the query. -/
  atom : 1
  /-- `fact f`: `f` is a fact of the database. -/
  fact : 1
  /-- `hasPos r p`: position `p` is one of the positions of relation name `r` (the
  arity of `r` is the number of such positions). -/
  hasPos : 2
  /-- `relOf e r`: the atom or fact `e` is over the relation name `r`. -/
  relOf : 2
  /-- `arg e p t`: the term of the atom or fact `e` at position `p` is `t`. -/
  arg : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of encoded instances. -/
abbrev L : FirstOrder.Language.{0, 0} := Language.acqms

/-! ## Reading the vocabulary off a structure -/

section Predicates

variable {A : Type} [L.Structure A]

/-- `x` is a relation name. -/
abbrev IsRel (x : A) : Prop := RelMap aqRel ![x]
/-- `x` is a position. -/
abbrev IsPos (x : A) : Prop := RelMap aqPos ![x]
/-- `x` is a variable. -/
abbrev IsVar (x : A) : Prop := RelMap aqVar ![x]
/-- `x` is a constant. -/
abbrev IsCst (x : A) : Prop := RelMap aqCst ![x]
/-- `x` is a query atom. -/
abbrev IsAtom (x : A) : Prop := RelMap aqAtom ![x]
/-- `x` is a database fact. -/
abbrev IsFact (x : A) : Prop := RelMap aqFact ![x]
/-- Position `p` is a position of relation name `r`. -/
abbrev HasPos (r p : A) : Prop := RelMap aqHasPos ![r, p]
/-- The atom or fact `e` is over relation name `r`. -/
abbrev RelOf (e r : A) : Prop := RelMap aqRelOf ![e, r]
/-- The term of the atom or fact `e` at position `p` is `t`. -/
abbrev Arg (e p t : A) : Prop := RelMap aqArg ![e, p, t]

end Predicates

/-! ## Well-formedness -/

/-- Well-formedness of a structure, as a Lean predicate (`wfSentence` is its first-order
form, `realize_wfSentence`):
* every element has exactly one sort;
* the relations are well typed;
* every relation name has at least one position (positive arity);
* every atom and every fact is over exactly one relation name;
* an atom or fact over `r` has exactly one term at each position of `r`, and none elsewhere;
* no two atoms, and no two facts, have the same relation name and the same terms;
* every variable occurs in an atom and every constant occurs in a fact (by typing). -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, IsRel x ∨ IsPos x ∨ IsVar x ∨ IsCst x ∨ IsAtom x ∨ IsFact x) ∧
  (∀ x : A, IsRel x → ¬IsPos x ∧ ¬IsVar x ∧ ¬IsCst x ∧ ¬IsAtom x ∧ ¬IsFact x) ∧
  (∀ x : A, IsPos x → ¬IsVar x ∧ ¬IsCst x ∧ ¬IsAtom x ∧ ¬IsFact x) ∧
  (∀ x : A, IsVar x → ¬IsCst x ∧ ¬IsAtom x ∧ ¬IsFact x) ∧
  (∀ x : A, IsCst x → ¬IsAtom x ∧ ¬IsFact x) ∧
  (∀ x : A, IsAtom x → ¬IsFact x) ∧
  (∀ r p : A, HasPos r p → IsRel r ∧ IsPos p) ∧
  (∀ e r : A, RelOf e r → (IsAtom e ∨ IsFact e) ∧ IsRel r) ∧
  (∀ e p t : A, Arg e p t → IsPos p ∧ ((IsAtom e ∧ IsVar t) ∨ (IsFact e ∧ IsCst t))) ∧
  (∀ r : A, IsRel r → ∃ p, HasPos r p) ∧
  (∀ e : A, IsAtom e ∨ IsFact e → ∃ r, RelOf e r) ∧
  (∀ e r r' : A, RelOf e r → RelOf e r' → r = r') ∧
  (∀ e r p : A, RelOf e r → HasPos r p → ∃ t, Arg e p t) ∧
  (∀ e p t : A, Arg e p t → ∃ r, RelOf e r ∧ HasPos r p) ∧
  (∀ e p t t' : A, Arg e p t → Arg e p t' → t = t') ∧
  (∀ e e' r : A, (IsAtom e ∧ IsAtom e') ∨ (IsFact e ∧ IsFact e') → RelOf e r → RelOf e' r →
    (∀ p t, Arg e p t → Arg e' p t) → e = e') ∧
  (∀ x : A, IsVar x → ∃ e p, Arg e p x) ∧
  (∀ x : A, IsCst x → ∃ e p, Arg e p x)

/-- The well-formedness condition `WF`, as a first-order sentence. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x, aqRel(x) ∨ aqPos(x) ∨ aqVar(x) ∨ aqCst(x) ∨ aqAtom(x) ∨ aqFact(x)) ⊓
  (fo% ∀ x, aqRel(x) → ¬ aqPos(x) ∧ ¬ aqVar(x) ∧ ¬ aqCst(x) ∧ ¬ aqAtom(x) ∧ ¬ aqFact(x)) ⊓
  (fo% ∀ x, aqPos(x) → ¬ aqVar(x) ∧ ¬ aqCst(x) ∧ ¬ aqAtom(x) ∧ ¬ aqFact(x)) ⊓
  (fo% ∀ x, aqVar(x) → ¬ aqCst(x) ∧ ¬ aqAtom(x) ∧ ¬ aqFact(x)) ⊓
  (fo% ∀ x, aqCst(x) → ¬ aqAtom(x) ∧ ¬ aqFact(x)) ⊓
  (fo% ∀ x, aqAtom(x) → ¬ aqFact(x)) ⊓
  (fo% ∀ r p, aqHasPos(r, p) → aqRel(r) ∧ aqPos(p)) ⊓
  (fo% ∀ e r, aqRelOf(e, r) → (aqAtom(e) ∨ aqFact(e)) ∧ aqRel(r)) ⊓
  (fo% ∀ e p t, aqArg(e, p, t) →
    aqPos(p) ∧ ((aqAtom(e) ∧ aqVar(t)) ∨ (aqFact(e) ∧ aqCst(t)))) ⊓
  (fo% ∀ r, aqRel(r) → ∃ p, aqHasPos(r, p)) ⊓
  (fo% ∀ e, aqAtom(e) ∨ aqFact(e) → ∃ r, aqRelOf(e, r)) ⊓
  (fo% ∀ e r r', aqRelOf(e, r) → aqRelOf(e, r') → r ≐ r') ⊓
  (fo% ∀ e r p, aqRelOf(e, r) → aqHasPos(r, p) → ∃ t, aqArg(e, p, t)) ⊓
  (fo% ∀ e p t, aqArg(e, p, t) → ∃ r, aqRelOf(e, r) ∧ aqHasPos(r, p)) ⊓
  (fo% ∀ e p t t', aqArg(e, p, t) → aqArg(e, p, t') → t ≐ t') ⊓
  (fo% ∀ e e' r, (aqAtom(e) ∧ aqAtom(e')) ∨ (aqFact(e) ∧ aqFact(e')) →
    aqRelOf(e, r) → aqRelOf(e', r) → (∀ p t, aqArg(e, p, t) → aqArg(e', p, t)) → e ≐ e') ⊓
  (fo% ∀ x, aqVar(x) → ∃ e p, aqArg(e, p, x)) ⊓
  (fo% ∀ x, aqCst(x) → ∃ e p, aqArg(e, p, x))

theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, WF, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, and_assoc]
  rfl

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-! ## The count on structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- The homomorphism `h` sends the atom `a` to the fact `f`: they are over the same
relation names, and the term `h x` is at position `p` of `f` whenever `x` is at
position `p` of `a`. -/
def Maps (h : A → A) (a f : A) : Prop :=
  (∀ r, RelOf a r ↔ RelOf f r) ∧ ∀ p x, Arg a p x → Arg f p (h x)

/-- The set of facts `T` satisfies the query of the structure: some map `h` sends every
atom to a fact of `T`. -/
def Supports (T : Set A) : Prop :=
  ∃ h : A → A, ∀ a, IsAtom a → ∃ f ∈ T, Maps h a f

/-- `T` is a minimal support: it satisfies the query and no proper subset does. -/
def IsMinSupport (T : Set A) : Prop :=
  Supports T ∧ ∀ T' ⊂ T, ¬Supports T'

/-- The variables of the atom `a`: the terms at its positions. -/
def atomVarsS (a : A) : Set A := {x | ∃ p, Arg a p x}

/-- A vertex type `V` has a join tree for the ternary condition `P`: a tree on `V` such
that `P α α' β` holds whenever `β` lies on a path between `α` and `α'`. -/
def HasJoinTree (V : Type) (P : V → V → V → Prop) : Prop :=
  ∃ G : SimpleGraph V, G.IsTree ∧
    ∀ (α α' β : V) (p : G.Walk α α'), p.IsPath → β ∈ p.support → P α α' β

/-- The query of the structure is acyclic: there is a tree on its atoms such that
`vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` lies on the path between `α` and `α'`. -/
def Acyclic (A : Type) [L.Structure A] : Prop :=
  ∃ G : SimpleGraph {a : A // IsAtom a}, G.IsTree ∧
    ∀ (α α' β : {a : A // IsAtom a}) (p : G.Walk α α'), p.IsPath → β ∈ p.support →
      atomVarsS α.1 ∩ atomVarsS α'.1 ⊆ atomVarsS β.1

open Classical in
/-- The number of minimal supports of the query of the structure (sets of facts), when
the query is acyclic; `0` otherwise. -/
noncomputable def msCount (A : Type) [L.Structure A] : ℕ :=
  if Acyclic A then Nat.card {T : Set A // T ⊆ {f | IsFact f} ∧ IsMinSupport T} else 0

end Semantics

/-! ### Transport along bijections -/

section Transport

theorem hasJoinTree_of_equiv {V W : Type} (e : V ≃ W) {P : V → V → V → Prop}
    {Q : W → W → W → Prop} (hPQ : ∀ a a' b, P a a' b → Q (e a) (e a') (e b)) :
    HasJoinTree V P → HasJoinTree W Q := by
  rintro ⟨G, hT, hP⟩
  refine ⟨G.map e.toEmbedding, (SimpleGraph.Iso.map e G).isTree_iff.mp hT, ?_⟩
  intro w w' u p hp hu
  let φ := (SimpleGraph.Iso.map e G).symm
  have h1 := hP (φ w) (φ w') (φ u) (p.map φ.toHom)
    ((SimpleGraph.Walk.isPath_map_iff_of_injective φ.injective).mpr hp)
    (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hu)
  have h2 := hPQ _ _ _ h1
  simpa [φ] using h2

variable {A B : Type} [L.Structure A] [L.Structure B]

theorem relMap_comp_equiv (u : A ≃ B) (hu : ∀ {n} (R : L.Relations n) (x : Fin n → A),
    RelMap R x ↔ RelMap R (u ∘ x)) {n} (R : L.Relations n) (y : Fin n → B) :
    RelMap R (u.symm ∘ y) ↔ RelMap R y := by
  rw [hu R, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]

section
variable (u : A ≃ B) (hu : ∀ {n} (R : L.Relations n) (x : Fin n → A),
    RelMap R x ↔ RelMap R (u ∘ x))
include hu

private theorem tr₁ (R : L.Relations 1) (a : A) : RelMap R ![a] ↔ RelMap R ![u a] := by
  rw [hu R]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

private theorem tr₂ (R : L.Relations 2) (a b : A) :
    RelMap R ![a, b] ↔ RelMap R ![u a, u b] := by
  rw [hu R]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

private theorem tr₃ (R : L.Relations 3) (a b c : A) :
    RelMap R ![a, b, c] ↔ RelMap R ![u a, u b, u c] := by
  rw [hu R]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

private theorem tr_relOf (e r : A) : RelOf e r ↔ RelOf (u e) (u r) := tr₂ u hu _ e r
private theorem tr_arg (e p t : A) : Arg e p t ↔ Arg (u e) (u p) (u t) := tr₃ u hu _ e p t
private theorem tr_isAtom (a : A) : IsAtom a ↔ IsAtom (u a) := tr₁ u hu _ a
private theorem tr_isFact (a : A) : IsFact a ↔ IsFact (u a) := tr₁ u hu _ a

private theorem maps_of_equiv (h : A → A) (a f : A) :
    Maps h a f ↔ Maps (u ∘ h ∘ u.symm) (u a) (u f) := by
  unfold Maps
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r => ?_, fun p x hx => ?_⟩
    · have := h1 (u.symm r)
      rwa [tr_relOf u hu a, tr_relOf u hu f, Equiv.apply_symm_apply] at this
    · have := h2 (u.symm p) (u.symm x)
        ((tr_arg u hu _ _ _).mpr (by simpa using hx))
      rw [tr_arg u hu] at this
      simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun r => ?_, fun p x hx => ?_⟩
    · rw [tr_relOf u hu a, tr_relOf u hu f]; exact h1 (u r)
    · have := h2 (u p) (u x) ((tr_arg u hu _ _ _).mp hx)
      rw [tr_arg u hu]
      simpa using this

private theorem supports_image (T : Set A) : Supports T → Supports (u '' T) := by
  rintro ⟨h, hh⟩
  refine ⟨u ∘ h ∘ u.symm, fun b hb => ?_⟩
  obtain ⟨f, hf, hm⟩ := hh (u.symm b) ((tr_isAtom u hu _).mpr (by simpa using hb))
  refine ⟨u f, Set.mem_image_of_mem u hf, ?_⟩
  have := (maps_of_equiv u hu h _ f).mp hm
  simpa using this

end

private theorem hu_symm (u : A ≃ B) (hu : ∀ {n} (R : L.Relations n) (x : Fin n → A),
    RelMap R x ↔ RelMap R (u ∘ x)) {n} (R : L.Relations n) (y : Fin n → B) :
    RelMap R y ↔ RelMap R (u.symm ∘ y) :=
  (relMap_comp_equiv u hu R y).symm

/-- The count is invariant under a bijection preserving all the relations. -/
theorem msCount_of_equiv (u : A ≃ B) (hu : ∀ {n} (R : L.Relations n) (x : Fin n → A),
    RelMap R x ↔ RelMap R (u ∘ x)) : msCount A = msCount B := by
  have hu' := @hu_symm A B _ _ u hu
  have hsupp : ∀ T : Set A, Supports T ↔ Supports (u '' T) := fun T =>
    ⟨supports_image u hu T, fun h => by
      have := supports_image u.symm hu' _ h
      rwa [← Set.image_comp, Equiv.symm_comp_self, Set.image_id] at this⟩
  have hacyc : Acyclic A ↔ Acyclic B := by
    have hv : ∀ a : A, u '' atomVarsS a = atomVarsS (u a) := fun a => by
      ext y
      simp only [atomVarsS, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨p, hp⟩, rfl⟩
        exact ⟨u p, (tr_arg u hu _ _ _).mp hp⟩
      · rintro ⟨p, hp⟩
        refine ⟨u.symm y, ⟨u.symm p, (tr_arg u hu _ _ _).mpr (by simpa using hp)⟩, by simp⟩
    let e : {a : A // IsAtom a} ≃ {b : B // IsAtom b} :=
      u.subtypeEquiv fun a => tr_isAtom u hu a
    have hcond : ∀ α α' β : {a : A // IsAtom a},
        atomVarsS α.1 ∩ atomVarsS α'.1 ⊆ atomVarsS β.1 ↔
          atomVarsS (e α).1 ∩ atomVarsS (e α').1 ⊆ atomVarsS (e β).1 := fun α α' β => by
      simp only [e, Equiv.subtypeEquiv_apply, ← hv, ← Set.image_inter u.injective,
        Set.image_subset_image_iff u.injective]
    constructor
    · intro h
      exact hasJoinTree_of_equiv e (fun a a' b hP => (hcond a a' b).mp hP) h
    · intro h
      refine hasJoinTree_of_equiv e.symm (fun a a' b hP => ?_) h
      rw [hcond]; simpa using hP
  unfold msCount
  by_cases hA : Acyclic A
  · simp only [hA, hacyc.mp hA, ↓reduceIte]
    let U : Set A ≃ Set B :=
      ⟨fun T => u '' T, fun T => u.symm '' T, fun T => u.symm_image_image T,
        fun T => u.image_symm_image T⟩
    refine Nat.card_congr (Equiv.subtypeEquiv U fun T => ?_)
    change _ ↔ u '' T ⊆ _ ∧ IsMinSupport (u '' T)
    have hfact : T ⊆ {f | IsFact f} ↔ u '' T ⊆ {f | IsFact f} := by
      constructor
      · rintro hT _ ⟨x, hx, rfl⟩; exact (tr_isFact u hu _).mp (hT hx)
      · intro hT x hx; exact (tr_isFact u hu _).mpr (hT (Set.mem_image_of_mem u hx))
    refine and_congr hfact (and_congr (hsupp T) ⟨fun hmin T' hT' => ?_, fun hmin T' hT' => ?_⟩)
    · have hsub : u.symm '' T' ⊂ T := by
        have := (Function.Injective.image_strictMono u.symm.injective) hT'
        rwa [← Set.image_comp, Equiv.symm_comp_self, Set.image_id] at this
      intro hs
      apply hmin _ hsub
      rw [hsupp, ← Set.image_comp, Equiv.self_comp_symm, Set.image_id]
      exact hs
    · exact fun hs => hmin _ ((Function.Injective.image_strictMono u.injective) hT') ((hsupp T').mp hs)
  · have hB : ¬Acyclic B := fun h => hA (hacyc.mpr h)
    simp only [hA, hB, ↓reduceIte]

end Transport

/-- **The problem on structures**: the number of minimal supports of the (acyclic)
query of the structure in its database (`msCount`). -/
noncomputable def problem : CountingProblem L where
  Count := fun A _ => msCount A
  iso_invariant := fun {_ _} _ _ e =>
    msCount_of_equiv e.toEquiv fun R x => (e.map_rel R x).symm

/-! ## Concrete instances and structures

`Corr I A` relates the concrete instance `I` and the structure `A`: the atoms of `A` are in
bijection with the atoms of the query of `I`, the facts of `A` with the facts of the
database of `I`, and each atom (fact) of `A` lists its terms, in the order of the
concrete tuple, through an injective naming of the variables (constants). -/

section Corr

/-- A correspondence between a concrete instance `I` and a structure `A` (see above). -/
structure Corr (I : Problem.Instance) (A : Type) [L.Structure A] where
  /-- The atoms of `A` are the atoms of the query. -/
  eA : {a : A // IsAtom a} ≃ {α // α ∈ Problem.atoms I.query}
  /-- The facts of `A` are the facts of the database. -/
  eF : {f : A // IsFact f} ≃ {φ // φ ∈ I.db}
  /-- The names of the variables. -/
  ν : A → ℕ
  /-- The names of the constants. -/
  μ : A → ℕ
  /-- The terms of an atom, in order. -/
  tA : A → List A
  /-- The terms of a fact, in order. -/
  tF : A → List A
  /-- The tuple of a concrete atom names the terms of the atom element. -/
  hA : ∀ a, (eA a).1.2 = (tA a.1).map ν
  /-- The tuple of a concrete fact names the terms of the fact element. -/
  hF : ∀ f, (eF f).1.2 = (tF f.1).map μ
  /-- Distinct variables have distinct names. -/
  νinj : ∀ (a a' : {a : A // IsAtom a}) x y, x ∈ tA a.1 → y ∈ tA a'.1 → ν x = ν y → x = y
  /-- Distinct constants have distinct names. -/
  μinj : ∀ (f f' : {f : A // IsFact f}) c d, c ∈ tF f.1 → d ∈ tF f'.1 → μ c = μ d → c = d
  /-- A map sends an atom to a fact exactly when it does so on the listed terms. -/
  hMaps : ∀ (h : A → A) (a : {a : A // IsAtom a}) (f : {f : A // IsFact f}),
    Maps h a.1 f.1 ↔ (eA a).1.1 = (eF f).1.1 ∧ (tA a.1).map h = tF f.1
  /-- The variables of an atom element are its listed terms. -/
  hVars : ∀ (a : {a : A // IsAtom a}) x, x ∈ atomVarsS a.1 ↔ x ∈ tA a.1

private theorem map_eq_of_pointwise {X Y Z : Type} (g : X → Z) (k : Y → Z) (h : X → Y) :
    ∀ (l₁ : List X) (l₂ : List Y), l₁.map g = l₂.map k →
      (∀ x ∈ l₁, ∀ y ∈ l₂, k y = g x → h x = y) → l₁.map h = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, he, _ => by simp at he
  | _ :: _, [], he, _ => by simp at he
  | x :: l₁, y :: l₂, he, hp => by
    simp only [List.map_cons, List.cons.injEq] at he ⊢
    exact ⟨hp x (by simp) y (by simp) he.1.symm,
      map_eq_of_pointwise g k h l₁ l₂ he.2
        (fun x hx y hy => hp x (by simp [hx]) y (by simp [hy]))⟩

variable {I : Problem.Instance} {A : Type} [L.Structure A] (c : Corr I A)

/-- The set of facts of `A` corresponding to a set of concrete facts. -/
def Corr.img (S : Problem.Database) : Set A := {x | ∃ hx : IsFact x, (c.eF ⟨x, hx⟩).1 ∈ S}

theorem Corr.img_sub (S : Problem.Database) : c.img S ⊆ {f | IsFact f} :=
  fun _ ⟨hx, _⟩ => hx

theorem Corr.img_mono {S S' : Problem.Database} (h : S' ⊆ S) : c.img S' ⊆ c.img S :=
  fun _ ⟨hx, hS⟩ => ⟨hx, h hS⟩

theorem Corr.img_subset_iff {S S' : Problem.Database} (hS' : S' ⊆ I.db) :
    c.img S' ⊆ c.img S ↔ S' ⊆ S := by
  refine ⟨fun h φ hφ => ?_, c.img_mono⟩
  let x := c.eF.symm ⟨φ, hS' hφ⟩
  have hx : x.1 ∈ c.img S' := ⟨x.2, by simp [x]; exact hφ⟩
  obtain ⟨_, hxS⟩ := h hx
  simpa [x] using hxS

theorem Corr.img_surj {T : Set A} (hT : T ⊆ {f | IsFact f}) :
    ∃ S ⊆ I.db, c.img S = T := by
  classical
  refine ⟨I.db.filter fun φ => ∃ hφ : φ ∈ I.db, (c.eF.symm ⟨φ, hφ⟩).1 ∈ T,
    Finset.filter_subset _ _, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hmem⟩
    obtain ⟨_, hφ, hT'⟩ := Finset.mem_filter.mp hmem
    simpa using hT'
  · intro hxT
    have hx : IsFact x := hT hxT
    refine ⟨hx, Finset.mem_filter.mpr ⟨(c.eF ⟨x, hx⟩).2, (c.eF ⟨x, hx⟩).2, ?_⟩⟩
    simpa using hxT

theorem Corr.satisfies_iff {S : Problem.Database} (hS : S ⊆ I.db) :
    Problem.Satisfies I.query S ↔ Supports (c.img S) := by
  classical
  constructor
  · rintro ⟨h', hh'⟩
    let h : A → A := fun x =>
      if hx : ∃ c', (∃ f : {f : A // IsFact f}, c' ∈ c.tF f.1) ∧ c.μ c' = h' (c.ν x) then
        hx.choose else x
    refine ⟨h, fun a ha => ?_⟩
    let a' : {a : A // IsAtom a} := ⟨a, ha⟩
    have hαq : (c.eA a').1 ∈ I.query := List.mem_toFinset.mp (c.eA a').2
    have hφS := hh' _ hαq
    let f := c.eF.symm ⟨_, hS hφS⟩
    have hfe : (c.eF f).1 = ((c.eA a').1.1, (c.eA a').1.2.map h') := by simp [f]
    refine ⟨f.1, ⟨f.2, by simpa [f] using hφS⟩, ?_⟩
    rw [c.hMaps h a' f, hfe]
    refine ⟨rfl, ?_⟩
    have hl : (c.tA a).map (h' ∘ c.ν) = (c.tF f.1).map c.μ := by
      rw [← c.hF f, hfe, ← List.map_map, ← c.hA a']
    refine map_eq_of_pointwise (h' ∘ c.ν) c.μ h _ _ hl fun x _ y hy hxy => ?_
    have hex : ∃ c', (∃ f : {f : A // IsFact f}, c' ∈ c.tF f.1) ∧ c.μ c' = h' (c.ν x) :=
      ⟨y, ⟨f, hy⟩, hxy⟩
    simp only [h, hex, ↓reduceDIte]
    obtain ⟨⟨f'', hc⟩, hμ⟩ := hex.choose_spec
    exact c.μinj f'' f _ _ hc hy (hμ.trans hxy.symm)
  · rintro ⟨h, hh⟩
    let h' : ℕ → ℕ := fun n =>
      if hn : ∃ x, (∃ a : {a : A // IsAtom a}, x ∈ c.tA a.1) ∧ c.ν x = n then
        c.μ (h hn.choose) else 0
    refine ⟨h', fun α hα => ?_⟩
    let a := c.eA.symm ⟨α, List.mem_toFinset.mpr hα⟩
    obtain ⟨f, ⟨hf, hfS⟩, hm⟩ := hh a.1 a.2
    rw [c.hMaps h a ⟨f, hf⟩] at hm
    have hea : (c.eA a).1 = α := by simp [a]
    have key : (α.1, α.2.map h') = (c.eF ⟨f, hf⟩).1 := by
      refine Prod.ext ?_ ?_
      · rw [← hea]; exact hm.1
      · rw [c.hF, ← hm.2, ← hea, c.hA, List.map_map, List.map_map]
        refine List.map_congr_left fun x hx => ?_
        have hex : ∃ x', (∃ a : {a : A // IsAtom a}, x' ∈ c.tA a.1) ∧ c.ν x' = c.ν x :=
          ⟨x, ⟨a, hx⟩, rfl⟩
        simp only [Function.comp, h', hex, ↓reduceDIte]
        obtain ⟨⟨a'', hx'⟩, hν⟩ := hex.choose_spec
        rw [c.νinj a'' a _ _ hx' hx hν]
    rw [key]; exact hfS

theorem Corr.isMinimalSupport_iff {S : Problem.Database} (hS : S ⊆ I.db) :
    Problem.IsMinimalSupport I.query S ↔ IsMinSupport (c.img S) := by
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨(c.satisfies_iff hS).mp hs, fun T' hT' hsup => ?_⟩
    obtain ⟨S', hS'D, rfl⟩ := c.img_surj (hT'.subset.trans (c.img_sub S))
    refine hmin S' ⟨(c.img_subset_iff hS'D).mp hT'.subset, fun hsub => hT'.ne ?_⟩
      ((c.satisfies_iff hS'D).mpr hsup)
    exact le_antisymm hT'.subset ((c.img_subset_iff hS).mpr hsub)
  · rintro ⟨hs, hmin⟩
    refine ⟨(c.satisfies_iff hS).mpr hs, fun S' hS' hsat => ?_⟩
    have hS'D : S' ⊆ I.db := hS'.subset.trans hS
    refine hmin (c.img S') ⟨c.img_mono hS'.subset, fun hsub => hS'.ne ?_⟩
      ((c.satisfies_iff hS'D).mp hsat)
    exact le_antisymm hS'.subset ((c.img_subset_iff hS).mp hsub)

include c in
theorem Corr.card_eq :
    (Problem.minimalSupports I.query I.db).card =
      Nat.card {T : Set A // T ⊆ {f | IsFact f} ∧ IsMinSupport T} := by
  rw [← Nat.card_eq_finsetCard]
  have hmem : ∀ S, S ∈ Problem.minimalSupports I.query I.db ↔
      S ⊆ I.db ∧ Problem.IsMinimalSupport I.query S := fun S => by
    simp [Problem.minimalSupports, Finset.mem_filter, Finset.mem_powerset]
  refine Nat.card_congr (Equiv.ofBijective
    (fun S => ⟨c.img S.1, c.img_sub _,
      (c.isMinimalSupport_iff ((hmem S.1).mp S.2).1).mp ((hmem S.1).mp S.2).2⟩) ⟨?_, ?_⟩)
  · rintro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ he
    have he' : c.img S₁ = c.img S₂ := congrArg Subtype.val he
    have h₁D := ((hmem S₁).mp h₁).1
    have h₂D := ((hmem S₂).mp h₂).1
    exact Subtype.ext (le_antisymm ((c.img_subset_iff h₁D).mp he'.le)
      ((c.img_subset_iff h₂D).mp he'.ge))
  · rintro ⟨T, hT, hmin⟩
    obtain ⟨S, hSD, rfl⟩ := c.img_surj hT
    exact ⟨⟨S, (hmem S).mpr ⟨hSD, (c.isMinimalSupport_iff hSD).mpr hmin⟩⟩, rfl⟩

include c in
theorem Corr.acyclic_iff : Problem.IsAcyclic I.query ↔ Acyclic A := by
  have hcond : ∀ a a' b : {a : A // IsAtom a},
      atomVarsS a.1 ∩ atomVarsS a'.1 ⊆ atomVarsS b.1 ↔
        Problem.atomVars (c.eA a).1 ∩ Problem.atomVars (c.eA a').1 ⊆
          Problem.atomVars (c.eA b).1 := by
    intro a a' b
    simp only [Problem.atomVars, c.hA, Finset.subset_iff, Finset.mem_inter, List.mem_toFinset,
      List.mem_map]
    constructor
    · rintro h n ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
      have hxe := c.νinj a' a _ _ hx' hx hxx'
      rw [hxe] at hx'
      have hb := h ⟨(c.hVars a x).mpr hx, (c.hVars a' x).mpr hx'⟩
      exact ⟨x, (c.hVars b x).mp hb, rfl⟩
    · rintro h x ⟨hx, hx'⟩
      rw [c.hVars] at hx hx' ⊢
      obtain ⟨y, hy, hyx⟩ := h ⟨⟨x, hx, rfl⟩, ⟨x, hx', rfl⟩⟩
      rwa [← c.νinj b a _ _ hy hx hyx]
  change HasJoinTree _ _ ↔ HasJoinTree _ _
  constructor
  · refine hasJoinTree_of_equiv c.eA.symm fun α α' β h => ?_
    rw [hcond]; simpa using h
  · exact hasJoinTree_of_equiv c.eA fun a a' b h => (hcond a a' b).mp h

include c in
/-- On a well-formed instance in correspondence with a structure, the concrete count is
the count on the structure. -/
theorem Corr.count_eq (hwf : Problem.WellFormed I) : Problem.count I = msCount A := by
  unfold Problem.count msCount
  by_cases hac : Problem.IsAcyclic I.query
  · have hA : Acyclic A := c.acyclic_iff.mp hac
    simp only [hwf, hac, hA, and_self, ↓reduceIte]
    exact c.card_eq
  · have hA : ¬Acyclic A := fun h => hac (c.acyclic_iff.mpr h)
    simp only [hac, hA, and_false, ↓reduceIte]

end Corr

/-! ## The encoding -/

section Encoding

variable (I : Problem.Instance)

/-- The elements of the encoding of an instance `I = (σ, q, D)`. -/
inductive Elem : Type
  /-- The relation name `r < σ.length`. -/
  | rel (r : Fin I.schema.length)
  /-- The position `p < size I`. -/
  | pos (p : Fin (Problem.size I))
  /-- A variable of `q`. -/
  | var (x : {x // x ∈ Problem.queryVars I.query})
  /-- A constant of `D`. -/
  | cst (c : {c // c ∈ Problem.dbConsts I.db})
  /-- An atom of `q`. -/
  | atom (a : {a // a ∈ Problem.atoms I.query})
  /-- A fact of `D`. -/
  | fact (f : {f // f ∈ I.db})
  deriving DecidableEq

/-- The elements, as a sum type. -/
def Elem.equivSum : Elem I ≃
    Fin I.schema.length ⊕ Fin (Problem.size I) ⊕ {x // x ∈ Problem.queryVars I.query} ⊕
      {c // c ∈ Problem.dbConsts I.db} ⊕ {a // a ∈ Problem.atoms I.query} ⊕ {f // f ∈ I.db} where
  toFun
    | .rel r => .inl r
    | .pos p => .inr (.inl p)
    | .var x => .inr (.inr (.inl x))
    | .cst c => .inr (.inr (.inr (.inl c)))
    | .atom a => .inr (.inr (.inr (.inr (.inl a))))
    | .fact f => .inr (.inr (.inr (.inr (.inr f))))
  invFun
    | .inl r => .rel r
    | .inr (.inl p) => .pos p
    | .inr (.inr (.inl x)) => .var x
    | .inr (.inr (.inr (.inl c))) => .cst c
    | .inr (.inr (.inr (.inr (.inl a)))) => .atom a
    | .inr (.inr (.inr (.inr (.inr f)))) => .fact f
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | _ | _ | _ | _ | _ <;> rfl

instance : Fintype (Elem I) := Fintype.ofEquiv _ (Elem.equivSum I).symm

variable {I}

/-- The sort of relation names. -/
def isRelB : Elem I → Bool
  | .rel _ => true
  | _ => false

/-- The sort of positions. -/
def isPosB : Elem I → Bool
  | .pos _ => true
  | _ => false

/-- The sort of variables. -/
def isVarB : Elem I → Bool
  | .var _ => true
  | _ => false

/-- The sort of constants. -/
def isCstB : Elem I → Bool
  | .cst _ => true
  | _ => false

/-- The sort of atoms. -/
def isAtomB : Elem I → Bool
  | .atom _ => true
  | _ => false

/-- The sort of facts. -/
def isFactB : Elem I → Bool
  | .fact _ => true
  | _ => false

/-- The positions of the relation name `r` are those below its arity `σ[r]`: the arity,
capped at `size I`, written in unary. -/
def hasPosB : Elem I → Elem I → Bool
  | .rel r, .pos p => decide (p.1 < I.schema[r])
  | _, _ => false

/-- The relation name of an atom or a fact. -/
def relOfB : Elem I → Elem I → Bool
  | .atom a, .rel r => decide (a.1.1 = r.1)
  | .fact f, .rel r => decide (f.1.1 = r.1)
  | _, _ => false

/-- The term at position `p` of an atom (a variable) or of a fact (a constant). -/
def argB : Elem I → Elem I → Elem I → Bool
  | .atom a, .pos p, .var x => decide (a.1.2[p.1]? = some x.1)
  | .fact f, .pos p, .cst c => decide (f.1.2[p.1]? = some c.1)
  | _, _, _ => false

variable (I) in
/-- **The encoder**: the relations of the encoding of `I`, as computations. -/
def encRel : ∀ {n}, L.Relations n → (Fin n → Elem I) → Bool
  | _, .rel => fun x => isRelB (x 0)
  | _, .pos => fun x => isPosB (x 0)
  | _, .var => fun x => isVarB (x 0)
  | _, .cst => fun x => isCstB (x 0)
  | _, .atom => fun x => isAtomB (x 0)
  | _, .fact => fun x => isFactB (x 0)
  | _, .hasPos => fun x => hasPosB (x 0) (x 1)
  | _, .relOf => fun x => relOfB (x 0) (x 1)
  | _, .arg => fun x => argB (x 0) (x 1) (x 2)

/-! ### Size bounds -/

private theorem length_le_sum_bitLength (l : List ℕ) :
    l.length ≤ (l.map Problem.bitLength).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Problem.bitLength]
    omega

private theorem length_add_two_le_atomSize (a : Problem.Atom) :
    a.2.length + 2 ≤ Problem.atomSize a := by
  have := length_le_sum_bitLength a.2
  simp only [Problem.atomSize, Problem.bitLength] at this ⊢
  omega

private theorem sum_map_le_of_le {X : Type} (l : List X) (f g : X → ℕ) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

private theorem atomSize_le_size_query {a : Problem.Atom} (ha : a ∈ I.query) :
    Problem.atomSize a ≤ Problem.size I := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.atomSize) ha)
  unfold Problem.size
  omega

private theorem atomSize_le_size_db {a : Problem.Atom} (ha : a ∈ I.db) :
    Problem.atomSize a ≤ Problem.size I := by
  have : Problem.atomSize a ≤ I.db.sum Problem.atomSize :=
    Finset.single_le_sum (f := Problem.atomSize) (fun _ _ => Nat.zero_le _) ha
  unfold Problem.size
  omega

/-- Every tuple of the query is shorter than the size of the instance. -/
theorem length_lt_size_query {a : Problem.Atom} (ha : a ∈ I.query) :
    a.2.length < Problem.size I := by
  have := length_add_two_le_atomSize a
  have := atomSize_le_size_query ha
  omega

/-- Every tuple of the database is shorter than the size of the instance. -/
theorem length_lt_size_db {a : Problem.Atom} (ha : a ∈ I.db) :
    a.2.length < Problem.size I := by
  have := length_add_two_le_atomSize a
  have := atomSize_le_size_db ha
  omega

private theorem card_elem_le : Nat.card (Elem I) ≤ 6 * Problem.size I := by
  rw [Nat.card_congr (Elem.equivSum I)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  have hk : I.schema.length ≤ Problem.size I := by
    have := length_le_sum_bitLength I.schema
    unfold Problem.size; omega
  have hqsum : (I.query.map fun a => a.2.length).sum ≤ (I.query.map Problem.atomSize).sum :=
    sum_map_le_of_le _ _ _ fun a => by have := length_add_two_le_atomSize a; omega
  have hv : (Problem.queryVars I.query).card ≤ Problem.size I := by
    unfold Problem.queryVars
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_flatMap]
    refine le_trans (le_of_eq ?_) (hqsum.trans ?_)
    · rfl
    · unfold Problem.size; omega
  have hc : (Problem.dbConsts I.db).card ≤ Problem.size I := by
    unfold Problem.dbConsts
    refine Finset.card_biUnion_le.trans ?_
    have : ∑ a ∈ I.db, a.2.toFinset.card ≤ I.db.sum Problem.atomSize :=
      Finset.sum_le_sum fun a _ => (List.toFinset_card_le _).trans
        (by have := length_add_two_le_atomSize a; omega)
    unfold Problem.size; omega
  have ha : (Problem.atoms I.query).card ≤ Problem.size I := by
    unfold Problem.atoms
    refine (List.toFinset_card_le _).trans ?_
    have : I.query.length ≤ (I.query.map Problem.atomSize).sum := by
      have h1 := sum_map_le_of_le I.query (fun _ => 1) Problem.atomSize
        fun a => by have := length_add_two_le_atomSize a; omega
      simpa using h1
    unfold Problem.size; omega
  have hd : I.db.card ≤ Problem.size I := by
    have : I.db.card ≤ I.db.sum Problem.atomSize := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a _ => by have := length_add_two_le_atomSize a; omega
    unfold Problem.size; omega
  omega

private theorem size_le_card_elem : Problem.size I ≤ Nat.card (Elem I) := by
  rw [Nat.card_congr (Elem.equivSum I)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

end Encoding

/-- **The encoding** of instances: the universe `Elem I`, the relations computed by
`encRel`, and the size `Problem.size`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Elem
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 6) fun I =>
    card_elem_le.trans (Nat.mul_le_mul_left 6 (Nat.le_succ _))
  le_card := Encoding.linear_bound (c := 1) fun I => by
    have := @size_le_card_elem I
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structures -/

section Encoded

variable {I : Problem.Instance}

/-- The encoded structure on `Elem I` (the structure `encoding.str I`). -/
instance Elem.instStructure : L.Structure (Elem I) := encoding.str I

theorem hasPosB_eq_true {x y : Elem I} :
    hasPosB x y = true ↔ ∃ r p, x = .rel r ∧ y = .pos p ∧ p.1 < I.schema[r] := by
  rcases x with _ | _ | _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ | _ | _ <;>
    simp [hasPosB]

theorem relOfB_eq_true {x y : Elem I} :
    relOfB x y = true ↔ (∃ a r, x = .atom a ∧ y = .rel r ∧ a.1.1 = r.1) ∨
      (∃ f r, x = .fact f ∧ y = .rel r ∧ f.1.1 = r.1) := by
  rcases x with _ | _ | _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ | _ | _ <;>
    simp [relOfB]

theorem argB_eq_true {e p t : Elem I} :
    argB e p t = true ↔
      (∃ a p' x, e = .atom a ∧ p = .pos p' ∧ t = .var x ∧ a.1.2[p'.1]? = some x.1) ∨
      (∃ f p' c, e = .fact f ∧ p = .pos p' ∧ t = .cst c ∧ f.1.2[p'.1]? = some c.1) := by
  rcases e with _ | _ | _ | _ | _ | _ <;> rcases p with _ | _ | _ | _ | _ | _ <;>
    rcases t with _ | _ | _ | _ | _ | _ <;> simp [argB]

theorem enc_isRel (x : Elem I) : IsRel x ↔ isRelB x = true := Iff.rfl
theorem enc_isPos (x : Elem I) : IsPos x ↔ isPosB x = true := Iff.rfl
theorem enc_isVar (x : Elem I) : IsVar x ↔ isVarB x = true := Iff.rfl
theorem enc_isCst (x : Elem I) : IsCst x ↔ isCstB x = true := Iff.rfl
theorem enc_isAtom (x : Elem I) : IsAtom x ↔ isAtomB x = true := Iff.rfl
theorem enc_isFact (x : Elem I) : IsFact x ↔ isFactB x = true := Iff.rfl
theorem enc_hasPos (x y : Elem I) : HasPos x y ↔ hasPosB x y = true := Iff.rfl
theorem enc_relOf (x y : Elem I) : RelOf x y ↔ relOfB x y = true := Iff.rfl
theorem enc_arg (e p t : Elem I) : Arg e p t ↔ argB e p t = true := Iff.rfl

theorem mem_queryVars {α : Problem.Atom} (hα : α ∈ Problem.atoms I.query) {n : ℕ}
    (hn : n ∈ α.2) : n ∈ Problem.queryVars I.query := by
  simp only [Problem.queryVars, List.mem_toFinset, List.mem_flatMap]
  exact ⟨α, List.mem_toFinset.mp hα, hn⟩

theorem mem_dbConsts {φ : Problem.Atom} (hφ : φ ∈ I.db) {n : ℕ} (hn : n ∈ φ.2) :
    n ∈ Problem.dbConsts I.db := by
  simp only [Problem.dbConsts, Finset.mem_biUnion, List.mem_toFinset]
  exact ⟨φ, hφ, hn⟩

theorem atomOver_iff {σ : Problem.Schema} {a : Problem.Atom} :
    Problem.AtomOver σ a ↔ ∃ h : a.1 < σ.length, σ[a.1] = a.2.length := by
  simp [Problem.AtomOver, List.getElem?_eq_some_iff]

theorem size_pos_of_rel (r : Fin I.schema.length) : 0 < Problem.size I := by
  have := length_le_sum_bitLength I.schema
  have := r.2
  unfold Problem.size
  omega

theorem enc_wf (hwf : Problem.WellFormed I) : WF (Elem I) := by
  obtain ⟨hpos, hq, hd⟩ := hwf
  simp only [WF, enc_isRel, enc_isPos, enc_isVar, enc_isCst, enc_isAtom, enc_isFact,
    enc_hasPos, enc_relOf, enc_arg, hasPosB_eq_true, relOfB_eq_true, argB_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | _ | _ | _ | _) <;> simp [isRelB, isPosB, isVarB, isCstB, isAtomB, isFactB]
  · rintro (_ | _ | _ | _ | _ | _) <;> simp [isRelB, isPosB, isVarB, isCstB, isAtomB, isFactB]
  · rintro (_ | _ | _ | _ | _ | _) <;> simp [isPosB, isVarB, isCstB, isAtomB, isFactB]
  · rintro (_ | _ | _ | _ | _ | _) <;> simp [isVarB, isCstB, isAtomB, isFactB]
  · rintro (_ | _ | _ | _ | _ | _) <;> simp [isCstB, isAtomB, isFactB]
  · rintro (_ | _ | _ | _ | _ | _) <;> simp [isAtomB, isFactB]
  · rintro r p ⟨r, p, rfl, rfl, -⟩
    simp [isRelB, isPosB]
  · rintro e r (⟨a, r, rfl, rfl, -⟩ | ⟨f, r, rfl, rfl, -⟩) <;> simp [isAtomB, isFactB, isRelB]
  · rintro e p t (⟨a, p, x, rfl, rfl, rfl, -⟩ | ⟨f, p, c, rfl, rfl, rfl, -⟩) <;>
      simp [isAtomB, isFactB, isPosB, isVarB, isCstB]
  · rintro (r | _ | _ | _ | _ | _) hr <;> simp [isRelB] at hr
    have h0 : 0 < I.schema[r] := hpos _ (List.getElem_mem _)
    exact ⟨.pos ⟨0, size_pos_of_rel r⟩, r, ⟨0, size_pos_of_rel r⟩, rfl, rfl, h0⟩
  · rintro (_ | _ | _ | _ | a | f) he <;> simp [isAtomB, isFactB] at he
    · obtain ⟨hlt, -⟩ := atomOver_iff.mp (hq _ (List.mem_toFinset.mp a.2))
      exact ⟨.rel ⟨a.1.1, hlt⟩, Or.inl ⟨a, ⟨a.1.1, hlt⟩, rfl, rfl, rfl⟩⟩
    · obtain ⟨hlt, -⟩ := atomOver_iff.mp (hd _ f.2)
      exact ⟨.rel ⟨f.1.1, hlt⟩, Or.inr ⟨f, ⟨f.1.1, hlt⟩, rfl, rfl, rfl⟩⟩
  · rintro e r r' (⟨a, r, rfl, rfl, h⟩ | ⟨f, r, rfl, rfl, h⟩) (⟨a', r', he, rfl, h'⟩ |
      ⟨f', r', he, rfl, h'⟩) <;> simp only [reduceCtorEq, Elem.atom.injEq, Elem.fact.injEq] at he
    · subst he; exact congrArg Elem.rel (Fin.ext (h.symm.trans h'))
    · subst he; exact congrArg Elem.rel (Fin.ext (h.symm.trans h'))
  · rintro e r p (⟨a, r, rfl, rfl, h⟩ | ⟨f, r, rfl, rfl, h⟩) ⟨r', p, hr, rfl, hp⟩ <;>
      simp only [Elem.rel.injEq] at hr <;> subst hr
    · obtain ⟨hlt, hlen⟩ := atomOver_iff.mp (hq _ (List.mem_toFinset.mp a.2))
      have hr : r = ⟨a.1.1, hlt⟩ := Fin.ext h.symm
      subst hr
      have hi : p.1 < a.1.2.length := hlen ▸ hp
      exact ⟨.var ⟨a.1.2[p.1], mem_queryVars a.2 (List.getElem_mem hi)⟩,
        Or.inl ⟨a, p, _, rfl, rfl, rfl, List.getElem?_eq_getElem hi⟩⟩
    · obtain ⟨hlt, hlen⟩ := atomOver_iff.mp (hd _ f.2)
      have hr : r = ⟨f.1.1, hlt⟩ := Fin.ext h.symm
      subst hr
      have hi : p.1 < f.1.2.length := hlen ▸ hp
      exact ⟨.cst ⟨f.1.2[p.1], mem_dbConsts f.2 (List.getElem_mem hi)⟩,
        Or.inr ⟨f, p, _, rfl, rfl, rfl, List.getElem?_eq_getElem hi⟩⟩
  · rintro e p t (⟨a, p, x, rfl, rfl, rfl, h⟩ | ⟨f, p, c, rfl, rfl, rfl, h⟩)
    · obtain ⟨hlt, hlen⟩ := atomOver_iff.mp (hq _ (List.mem_toFinset.mp a.2))
      have hi : p.1 < a.1.2.length := (List.getElem?_eq_some_iff.mp h).1
      exact ⟨.rel ⟨a.1.1, hlt⟩, Or.inl ⟨a, _, rfl, rfl, rfl⟩, _, p, rfl, rfl, hlen ▸ hi⟩
    · obtain ⟨hlt, hlen⟩ := atomOver_iff.mp (hd _ f.2)
      have hi : p.1 < f.1.2.length := (List.getElem?_eq_some_iff.mp h).1
      exact ⟨.rel ⟨f.1.1, hlt⟩, Or.inr ⟨f, _, rfl, rfl, rfl⟩, _, p, rfl, rfl, hlen ▸ hi⟩
  · rintro e p t t' (⟨a, p, x, rfl, rfl, rfl, h⟩ | ⟨f, p, c, rfl, rfl, rfl, h⟩)
      (⟨a', p', x', he, hp, rfl, h'⟩ | ⟨f', p', c', he, hp, rfl, h'⟩) <;>
      simp only [reduceCtorEq, Elem.atom.injEq, Elem.fact.injEq, Elem.pos.injEq] at he hp <;>
      subst he hp
    · rw [h] at h'; exact congrArg Elem.var (Subtype.ext (Option.some.inj h'))
    · rw [h] at h'; exact congrArg Elem.cst (Subtype.ext (Option.some.inj h'))
  · rintro e e' r hee (⟨a, r, rfl, rfl, h⟩ | ⟨f, r, rfl, rfl, h⟩)
      (⟨a', r', he', hr, h'⟩ | ⟨f', r', he', hr, h'⟩) hargs <;>
      simp only [Elem.rel.injEq] at hr
    · subst he' hr
      obtain ⟨_, hlen⟩ := atomOver_iff.mp (hq _ (List.mem_toFinset.mp a.2))
      obtain ⟨_, hlen'⟩ := atomOver_iff.mp (hq _ (List.mem_toFinset.mp a'.2))
      have hR : a.1.1 = a'.1.1 := h.trans h'.symm
      have hl : a.1.2.length = a'.1.2.length := by
        rw [← hlen, ← hlen']; simp only [hR]
      have hlist : a.1.2 = a'.1.2 := by
        refine List.ext_getElem hl fun i hi hi' => ?_
        have hN := length_lt_size_query (List.mem_toFinset.mp a.2)
        obtain h1 | h1 := hargs (.pos ⟨i, by omega⟩)
          (.var ⟨a.1.2[i], mem_queryVars a.2 (List.getElem_mem hi)⟩)
          (Or.inl ⟨a, _, _, rfl, rfl, rfl, List.getElem?_eq_getElem hi⟩)
        · obtain ⟨b, p, x, hb, hp, hx, hget⟩ := h1
          simp only [Elem.atom.injEq, Elem.pos.injEq, Elem.var.injEq] at hb hp hx
          subst hb hp hx
          rw [List.getElem?_eq_getElem hi'] at hget
          exact (Option.some.inj hget).symm
        · obtain ⟨b, p, x, hb, -⟩ := h1
          exact absurd hb (by simp)
      exact congrArg Elem.atom (Subtype.ext (Prod.ext hR hlist))
    · subst he'; simp [isAtomB, isFactB] at hee
    · subst he'; simp [isAtomB, isFactB] at hee
    · subst he' hr
      obtain ⟨_, hlen⟩ := atomOver_iff.mp (hd _ f.2)
      obtain ⟨_, hlen'⟩ := atomOver_iff.mp (hd _ f'.2)
      have hR : f.1.1 = f'.1.1 := h.trans h'.symm
      have hl : f.1.2.length = f'.1.2.length := by
        rw [← hlen, ← hlen']; simp only [hR]
      have hlist : f.1.2 = f'.1.2 := by
        refine List.ext_getElem hl fun i hi hi' => ?_
        have hN := length_lt_size_db f.2
        obtain h1 | h1 := hargs (.pos ⟨i, by omega⟩)
          (.cst ⟨f.1.2[i], mem_dbConsts f.2 (List.getElem_mem hi)⟩)
          (Or.inr ⟨f, _, _, rfl, rfl, rfl, List.getElem?_eq_getElem hi⟩)
        · obtain ⟨b, -, -, hb, -⟩ := h1
          exact absurd hb (by simp)
        · obtain ⟨b, p, x, hb, hp, hx, hget⟩ := h1
          simp only [Elem.fact.injEq, Elem.pos.injEq, Elem.cst.injEq] at hb hp hx
          subst hb hp hx
          rw [List.getElem?_eq_getElem hi'] at hget
          exact (Option.some.inj hget).symm
      exact congrArg Elem.fact (Subtype.ext (Prod.ext hR hlist))
  · rintro (_ | _ | v | _ | _ | _) hv <;> simp [isVarB] at hv
    obtain ⟨α, hα, hn⟩ : ∃ α ∈ I.query, v.1 ∈ α.2 := by
      simpa [Problem.queryVars, List.mem_flatMap] using v.2
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hn
    have hN := length_lt_size_query hα
    exact ⟨.atom ⟨α, List.mem_toFinset.mpr hα⟩, .pos ⟨i, by omega⟩,
      Or.inl ⟨_, _, v, rfl, rfl, rfl, by rw [List.getElem?_eq_getElem hi, hiv]⟩⟩
  · rintro (_ | _ | _ | c | _ | _) hc <;> simp [isCstB] at hc
    obtain ⟨φ, hφ, hn⟩ : ∃ φ ∈ I.db, c.1 ∈ φ.2 := by
      simpa [Problem.dbConsts] using c.2
    obtain ⟨i, hi, hic⟩ := List.getElem_of_mem hn
    have hN := length_lt_size_db hφ
    exact ⟨.fact ⟨φ, hφ⟩, .pos ⟨i, by omega⟩,
      Or.inr ⟨_, _, c, rfl, rfl, rfl, by rw [List.getElem?_eq_getElem hi, hic]⟩⟩

private theorem eq_of_forall_lt_iff {m l N : ℕ} (hl : l < N)
    (h : ∀ j < N, j < m ↔ j < l) : m = l := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact absurd ((h m (by omega)).mpr h') (lt_irrefl m)
  · exact absurd ((h l hl).mp h') (lt_irrefl l)

/-- A well-formed encoded structure comes from a well-formed instance. -/
theorem wellFormed_of_wf (hW : WF (Elem I)) : Problem.WellFormed I := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hrel, hex, -, hpa, hap, -, -, -, -⟩ := hW
  simp only [enc_isRel, enc_isAtom, enc_isFact, enc_hasPos, enc_relOf, enc_arg,
    hasPosB_eq_true, relOfB_eq_true, argB_eq_true] at hrel hex hpa hap
  refine ⟨fun n hn => ?_, fun a ha => ?_, fun f hf => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
    obtain ⟨_, r, p, hr, -, hp⟩ := hrel (.rel ⟨i, hi⟩) rfl
    simp only [Elem.rel.injEq] at hr
    subst hr
    exact lt_of_le_of_lt (Nat.zero_le _) hp
  · have haA : a ∈ Problem.atoms I.query := List.mem_toFinset.mpr ha
    obtain ⟨_, ⟨a', ⟨rv, hrv⟩, he, rfl, hR⟩ | ⟨f', r, he, -, -⟩⟩ :=
      hex (.atom ⟨a, haA⟩) (Or.inl rfl)
    · simp only [Elem.atom.injEq] at he
      subst he
      simp only at hR
      subst hR
      have hN := length_lt_size_query ha
      refine atomOver_iff.mpr ⟨hrv, eq_of_forall_lt_iff hN fun j hj => ⟨fun hjm => ?_, fun hjl => ?_⟩⟩
      · obtain ⟨t, ⟨b, p, x, hb, hp, -, hget⟩ | ⟨_, _, _, hb, -⟩⟩ :=
          hpa (.atom ⟨a, haA⟩) (.rel ⟨a.1, hrv⟩) (.pos ⟨j, hj⟩)
            (Or.inl ⟨_, _, rfl, rfl, rfl⟩) ⟨_, _, rfl, rfl, hjm⟩
        · simp only [Elem.pos.injEq, Elem.atom.injEq] at hp hb
          subst hp hb
          exact (List.getElem?_eq_some_iff.mp hget).1
        · exact absurd hb (by simp)
      · obtain ⟨_, ⟨b, r, hb, rfl, hbr⟩ | ⟨_, _, hb, -⟩, r', p', hr', hp', hlt⟩ :=
          hap (.atom ⟨a, haA⟩) (.pos ⟨j, hj⟩)
            (.var ⟨a.2[j], mem_queryVars haA (List.getElem_mem hjl)⟩)
            (Or.inl ⟨_, _, _, rfl, rfl, rfl, List.getElem?_eq_getElem hjl⟩)
        · simp only [Elem.atom.injEq, Elem.rel.injEq, Elem.pos.injEq] at hb hr' hp'
          subst hb hp'
          have hr : r' = ⟨a.1, hrv⟩ := Fin.ext (by rw [← hr']; exact hbr.symm)
          subst hr
          exact hlt
        · exact absurd hb (by simp)
    · exact absurd he (by simp)
  · obtain ⟨_, ⟨a', r, he, -, -⟩ | ⟨f', ⟨rv, hrv⟩, he, rfl, hR⟩⟩ :=
      hex (.fact ⟨f, hf⟩) (Or.inr rfl)
    · exact absurd he (by simp)
    · simp only [Elem.fact.injEq] at he
      subst he
      simp only at hR
      subst hR
      have hN := length_lt_size_db hf
      refine atomOver_iff.mpr ⟨hrv, eq_of_forall_lt_iff hN fun j hj => ⟨fun hjm => ?_, fun hjl => ?_⟩⟩
      · obtain ⟨t, ⟨_, _, _, hb, -⟩ | ⟨b, p, x, hb, hp, -, hget⟩⟩ :=
          hpa (.fact ⟨f, hf⟩) (.rel ⟨f.1, hrv⟩) (.pos ⟨j, hj⟩)
            (Or.inr ⟨_, _, rfl, rfl, rfl⟩) ⟨_, _, rfl, rfl, hjm⟩
        · exact absurd hb (by simp)
        · simp only [Elem.pos.injEq, Elem.fact.injEq] at hp hb
          subst hp hb
          exact (List.getElem?_eq_some_iff.mp hget).1
      · obtain ⟨_, ⟨_, _, hb, -⟩ | ⟨b, r, hb, rfl, hbr⟩, r', p', hr', hp', hlt⟩ :=
          hap (.fact ⟨f, hf⟩) (.pos ⟨j, hj⟩)
            (.cst ⟨f.2[j], mem_dbConsts hf (List.getElem_mem hjl)⟩)
            (Or.inr ⟨_, _, _, rfl, rfl, rfl, List.getElem?_eq_getElem hjl⟩)
        · exact absurd hb (by simp)
        · simp only [Elem.fact.injEq, Elem.rel.injEq, Elem.pos.injEq] at hb hr' hp'
          subst hb hp'
          have hr : r' = ⟨f.1, hrv⟩ := Fin.ext (by rw [← hr']; exact hbr.symm)
          subst hr
          exact hlt

/-! ### The correspondence of an instance with its encoding -/

/-- The variable element named `n`. -/
def varElem (α : {a // a ∈ Problem.atoms I.query}) (n : ℕ) : Elem I :=
  if h : n ∈ Problem.queryVars I.query then .var ⟨n, h⟩ else .atom α

/-- The constant element named `n`. -/
def cstElem (φ : {f // f ∈ I.db}) (n : ℕ) : Elem I :=
  if h : n ∈ Problem.dbConsts I.db then .cst ⟨n, h⟩ else .fact φ

/-- The terms of an encoded atom or fact, in order. -/
def encTerms : Elem I → List (Elem I)
  | .atom α => α.1.2.map (varElem α)
  | .fact φ => φ.1.2.map (cstElem φ)
  | _ => []

/-- The name of a variable element. -/
def varName : Elem I → ℕ
  | .var v => v.1
  | _ => 0

/-- The name of a constant element. -/
def cstName : Elem I → ℕ
  | .cst c => c.1
  | _ => 0

theorem varElem_of_mem {α : {a // a ∈ Problem.atoms I.query}} {n : ℕ} (hn : n ∈ α.1.2) :
    varElem α n = .var ⟨n, mem_queryVars α.2 hn⟩ := by
  simp [varElem, mem_queryVars α.2 hn]

theorem cstElem_of_mem {φ : {f // f ∈ I.db}} {n : ℕ} (hn : n ∈ φ.1.2) :
    cstElem φ n = .cst ⟨n, mem_dbConsts φ.2 hn⟩ := by
  simp [cstElem, mem_dbConsts φ.2 hn]

theorem atom_cases (x : {a : Elem I // IsAtom a}) : ∃ α, x = ⟨.atom α, rfl⟩ := by
  obtain ⟨x, hx⟩ := x
  rcases x with _ | _ | _ | _ | α | _ <;> simp [enc_isAtom, isAtomB] at hx
  exact ⟨α, rfl⟩

theorem fact_cases (x : {a : Elem I // IsFact a}) : ∃ φ, x = ⟨.fact φ, rfl⟩ := by
  obtain ⟨x, hx⟩ := x
  rcases x with _ | _ | _ | _ | _ | φ <;> simp [enc_isFact, isFactB] at hx
  exact ⟨φ, rfl⟩

/-- The atom an atom element encodes. -/
def Elem.getAtom : (x : Elem I) → isAtomB x = true → {α // α ∈ Problem.atoms I.query}
  | .atom α, _ => α
  | .rel _, h => absurd h (by simp [isAtomB])
  | .pos _, h => absurd h (by simp [isAtomB])
  | .var _, h => absurd h (by simp [isAtomB])
  | .cst _, h => absurd h (by simp [isAtomB])
  | .fact _, h => absurd h (by simp [isAtomB])

/-- The fact a fact element encodes. -/
def Elem.getFact : (x : Elem I) → isFactB x = true → {φ // φ ∈ I.db}
  | .fact φ, _ => φ
  | .rel _, h => absurd h (by simp [isFactB])
  | .pos _, h => absurd h (by simp [isFactB])
  | .var _, h => absurd h (by simp [isFactB])
  | .cst _, h => absurd h (by simp [isFactB])
  | .atom _, h => absurd h (by simp [isFactB])

/-- The atom elements are the atoms of the query. -/
def encAtomEquiv : {a : Elem I // IsAtom a} ≃ {α // α ∈ Problem.atoms I.query} where
  toFun x := Elem.getAtom x.1 x.2
  invFun α := ⟨.atom α, rfl⟩
  left_inv x := by obtain ⟨α, rfl⟩ := atom_cases x; rfl
  right_inv _ := rfl

/-- The fact elements are the facts of the database. -/
def encFactEquiv : {a : Elem I // IsFact a} ≃ {φ // φ ∈ I.db} where
  toFun x := Elem.getFact x.1 x.2
  invFun φ := ⟨.fact φ, rfl⟩
  left_inv x := by obtain ⟨φ, rfl⟩ := fact_cases x; rfl
  right_inv _ := rfl

theorem enc_maps (hwf : Problem.WellFormed I) (h : Elem I → Elem I)
    (α : {a // a ∈ Problem.atoms I.query}) (φ : {f // f ∈ I.db}) :
    Maps h (Elem.atom α) (Elem.fact φ) ↔
      α.1.1 = φ.1.1 ∧ (α.1.2.map (varElem α)).map h = φ.1.2.map (cstElem φ) := by
  obtain ⟨hlt, hlen⟩ := atomOver_iff.mp (hwf.2.1 _ (List.mem_toFinset.mp α.2))
  obtain ⟨hlt', hlen'⟩ := atomOver_iff.mp (hwf.2.2 _ φ.2)
  have hN := length_lt_size_query (List.mem_toFinset.mp α.2)
  unfold Maps
  simp only [enc_relOf, enc_arg]
  have hrel : (∀ r, relOfB (Elem.atom α) r = true ↔ relOfB (Elem.fact φ) r = true) ↔
      α.1.1 = φ.1.1 := by
    constructor
    · intro h1
      have := (h1 (.rel ⟨α.1.1, hlt⟩)).mp (by simp [relOfB])
      simpa [relOfB, eq_comm] using this
    · intro h1 r
      rcases r with _ | _ | _ | _ | _ | _ <;> simp [relOfB, h1]
  rw [hrel]
  refine and_congr_right fun hR => ?_
  have hl : α.1.2.length = φ.1.2.length := by
    rw [← hlen, ← hlen']; simp only [hR]
  constructor
  · intro h1
    refine List.ext_getElem (by simp [hl]) fun i hi hi' => ?_
    simp only [List.length_map] at hi hi'
    simp only [List.getElem_map, varElem_of_mem (List.getElem_mem hi),
      cstElem_of_mem (List.getElem_mem hi')]
    have h2 := h1 (.pos ⟨i, by omega⟩) (.var ⟨α.1.2[i], mem_queryVars α.2 (List.getElem_mem hi)⟩)
      (by simp [argB, List.getElem?_eq_getElem hi])
    rw [argB_eq_true] at h2
    obtain ⟨_, _, _, hb, -⟩ | ⟨b, p, c, hb, hp, hc, hget⟩ := h2
    · exact absurd hb (by simp)
    · simp only [Elem.fact.injEq, Elem.pos.injEq] at hb hp
      subst hb hp
      rw [hc]
      rw [List.getElem?_eq_getElem hi'] at hget
      exact congrArg Elem.cst (Subtype.ext (Option.some.inj hget).symm)
  · intro h1 p x hx
    rw [argB_eq_true] at hx
    obtain ⟨b, p', v, hb, rfl, rfl, hget⟩ | ⟨_, _, _, hb, -⟩ := hx
    · simp only [Elem.atom.injEq] at hb
      subst hb
      obtain ⟨hi, hiv⟩ := List.getElem?_eq_some_iff.mp hget
      have hi' : p'.1 < φ.1.2.length := hl ▸ hi
      have h2 := congrArg (fun l => l[p'.1]?) h1
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at h2
      rw [varElem_of_mem (List.getElem_mem hi), cstElem_of_mem (List.getElem_mem hi')] at h2
      have hv : (⟨α.1.2[p'.1], mem_queryVars α.2 (List.getElem_mem hi)⟩ :
          {x // x ∈ Problem.queryVars I.query}) = v := Subtype.ext hiv
      rw [hv] at h2
      rw [h2]
      simp [argB, List.getElem?_eq_getElem hi']
    · exact absurd hb (by simp)

theorem enc_vars (α : {a // a ∈ Problem.atoms I.query}) (x : Elem I) :
    x ∈ atomVarsS (Elem.atom α) ↔ x ∈ α.1.2.map (varElem α) := by
  have hN := length_lt_size_query (List.mem_toFinset.mp α.2)
  simp only [atomVarsS, Set.mem_ofPred_eq, enc_arg, argB_eq_true, List.mem_map]
  constructor
  · rintro ⟨p, ⟨b, p', v, hb, rfl, rfl, hget⟩ | ⟨_, _, _, hb, -⟩⟩
    · simp only [Elem.atom.injEq] at hb
      subst hb
      have hmem : v.1 ∈ α.1.2 := List.mem_of_getElem? hget
      exact ⟨v.1, hmem, by rw [varElem_of_mem hmem]⟩
    · exact absurd hb (by simp)
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
    refine ⟨.pos ⟨i, by omega⟩, Or.inl ⟨α, _, _, rfl, rfl, varElem_of_mem hn, ?_⟩⟩
    exact List.getElem?_eq_getElem hi

/-- An instance and its encoding correspond. -/
def encCorr (hwf : Problem.WellFormed I) : Corr I (Elem I) where
  eA := encAtomEquiv
  eF := encFactEquiv
  ν := varName
  μ := cstName
  tA := encTerms
  tF := encTerms
  hA a := by
    obtain ⟨α, rfl⟩ := atom_cases a
    change α.1.2 = (α.1.2.map (varElem α)).map varName
    rw [List.map_map]
    conv_lhs => rw [← List.map_id α.1.2]
    refine List.map_congr_left fun n hn => ?_
    simp [varElem_of_mem hn, varName]
  hF f := by
    obtain ⟨φ, rfl⟩ := fact_cases f
    change φ.1.2 = (φ.1.2.map (cstElem φ)).map cstName
    rw [List.map_map]
    conv_lhs => rw [← List.map_id φ.1.2]
    refine List.map_congr_left fun n hn => ?_
    simp [cstElem_of_mem hn, cstName]
  νinj a a' x y hx hy hxy := by
    obtain ⟨α, rfl⟩ := atom_cases a
    obtain ⟨α', rfl⟩ := atom_cases a'
    simp only [encTerms, List.mem_map] at hx hy
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    rw [varElem_of_mem hn, varElem_of_mem hm] at hxy ⊢
    simp only [varName] at hxy
    subst hxy
    rfl
  μinj f f' x y hx hy hxy := by
    obtain ⟨φ, rfl⟩ := fact_cases f
    obtain ⟨φ', rfl⟩ := fact_cases f'
    simp only [encTerms, List.mem_map] at hx hy
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    rw [cstElem_of_mem hn, cstElem_of_mem hm] at hxy ⊢
    simp only [cstName] at hxy
    subst hxy
    rfl
  hMaps h a f := by
    obtain ⟨α, rfl⟩ := atom_cases a
    obtain ⟨φ, rfl⟩ := fact_cases f
    exact enc_maps hwf h α φ
  hVars a x := by
    obtain ⟨α, rfl⟩ := atom_cases a
    exact enc_vars α x

end Encoded

/-- **The encoding is faithful**: on every instance, the concrete count is the count of
the restricted problem on the encoded structure. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) := by
  intro I
  change Problem.count I = (problem.restrict wfSentence) (Elem I)
  by_cases hwf : Problem.WellFormed I
  · have hW : Elem I ⊨ wfSentence := (realize_wfSentence _).mpr (enc_wf hwf)
    rw [CountingProblem.restrict_of_realize _ _ _ hW]
    exact (encCorr hwf).count_eq hwf
  · have hW : ¬Elem I ⊨ wfSentence := fun h =>
      hwf (wellFormed_of_wf ((realize_wfSentence _).mp h))
    rw [CountingProblem.restrict_of_not_realize _ _ _ hW]
    simp [Problem.count, hwf]

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation L)

instance presentation_decidable_relMap {n : ℕ} (R : L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

set_option synthInstance.maxSize 1000 in
instance presentation_decidable_wf : Decidable (WF (Fin S.card)) := by
  unfold WF; infer_instance

/-- The relation names of a presented structure, in increasing order. -/
def dRels : List (Fin S.card) :=
  (List.finRange S.card).filter fun r => S.relBool aqRel ![r]

/-- The positions of `r`, in increasing order. -/
def dPos (r : Fin S.card) : List (Fin S.card) :=
  (List.finRange S.card).filter fun p => S.relBool aqHasPos ![r, p]

/-- The relation name of the atom or fact `e` (the first one, if any). -/
def dRelOf (e : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun r => S.relBool aqRelOf ![e, r]).getD e

/-- The term at position `p` of the atom or fact `e` (the first one, if any). -/
def dArg (e p : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun t => S.relBool aqArg ![e, p, t]).getD e

/-- The terms of `e`, in the order of the positions of its relation name. -/
def dTerms (e : Fin S.card) : List (Fin S.card) :=
  (dPos S (dRelOf S e)).map (dArg S e)

/-- The atom or fact `e`, decoded: relation name `i` for the `i`-th relation name, and the
element `x` named by the number `x`. -/
def dAtom (e : Fin S.card) : Problem.Atom :=
  ((dRels S).idxOf (dRelOf S e), (dTerms S e).map Fin.val)

/-- The instance a presented structure presents. -/
def decodeInst : Problem.Instance where
  schema := (dRels S).map fun r => (dPos S r).length
  query := ((List.finRange S.card).filter fun a => S.relBool aqAtom ![a]).map (dAtom S)
  db := (Finset.univ.filter fun f => S.relBool aqFact ![f] = true).image (dAtom S)

/-- **The decoder**: the instance presented by a well-formed structure, `none` on the
others. -/
def decode : Option Problem.Instance :=
  if WF (Fin S.card) then some (decodeInst S) else none

variable {S}

private theorem find_spec {n : ℕ} (P : Fin n → Bool) (d : Fin n) (h : ∃ x, P x = true) :
    P (((List.finRange n).find? P).getD d) = true := by
  obtain ⟨x, hx⟩ := h
  have hs : ((List.finRange n).find? P).isSome := List.find?_isSome.mpr ⟨x, List.mem_finRange x, hx⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  rw [hy, Option.getD_some]
  exact List.find?_some hy

theorem mem_dRels (r : Fin S.card) : r ∈ dRels S ↔ IsRel r := by
  simp [dRels, List.mem_filter, List.mem_finRange]

theorem mem_dPos (r p : Fin S.card) : p ∈ dPos S r ↔ HasPos r p := by
  simp [dPos, List.mem_filter, List.mem_finRange]

variable (hW : WF (Fin S.card))
include hW

theorem relOf_dRelOf {e : Fin S.card} (he : IsAtom e ∨ IsFact e) : RelOf e (dRelOf S e) := by
  obtain ⟨r, hr⟩ := hW.2.2.2.2.2.2.2.2.2.2.1 e he
  exact find_spec (fun r => S.relBool aqRelOf ![e, r]) e ⟨r, hr⟩

theorem relOf_iff {e : Fin S.card} (he : IsAtom e ∨ IsFact e) (r : Fin S.card) :
    RelOf e r ↔ r = dRelOf S e :=
  ⟨fun h => hW.2.2.2.2.2.2.2.2.2.2.2.1 e r _ h (relOf_dRelOf hW he),
    fun h => h ▸ relOf_dRelOf hW he⟩

theorem isRel_dRelOf {e : Fin S.card} (he : IsAtom e ∨ IsFact e) : IsRel (dRelOf S e) :=
  (hW.2.2.2.2.2.2.2.1 _ _ (relOf_dRelOf hW he)).2

theorem arg_dArg {e r p : Fin S.card} (hr : RelOf e r) (hp : HasPos r p) :
    Arg e p (dArg S e p) := by
  obtain ⟨t, ht⟩ := hW.2.2.2.2.2.2.2.2.2.2.2.2.1 e r p hr hp
  exact find_spec (fun t => S.relBool aqArg ![e, p, t]) e ⟨t, ht⟩

theorem eq_dArg {e p t : Fin S.card} (ht : Arg e p t) : t = dArg S e p := by
  obtain ⟨r, hr, hp⟩ := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e p t ht
  exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e p t _ ht (arg_dArg hW hr hp)

theorem arg_iff {e : Fin S.card} (he : IsAtom e ∨ IsFact e) (p t : Fin S.card) :
    Arg e p t ↔ p ∈ dPos S (dRelOf S e) ∧ t = dArg S e p := by
  rw [mem_dPos]
  constructor
  · intro ht
    obtain ⟨r, hr, hp⟩ := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e p t ht
    rw [relOf_iff hW he] at hr
    exact ⟨hr ▸ hp, eq_dArg hW ht⟩
  · rintro ⟨hp, rfl⟩
    exact arg_dArg hW (relOf_dRelOf hW he) hp

theorem mem_atomVarsS {e : Fin S.card} (he : IsAtom e ∨ IsFact e) (x : Fin S.card) :
    x ∈ atomVarsS e ↔ x ∈ dTerms S e := by
  simp only [atomVarsS, Set.mem_ofPred_eq, arg_iff hW he, dTerms, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

theorem dAtom_injective {e e' : Fin S.card}
    (he : (IsAtom e ∧ IsAtom e') ∨ (IsFact e ∧ IsFact e')) (h : dAtom S e = dAtom S e') :
    e = e' := by
  have h1 : IsAtom e ∨ IsFact e := he.imp And.left And.left
  have h2 : IsAtom e' ∨ IsFact e' := he.imp And.right And.right
  simp only [dAtom, Prod.mk.injEq] at h
  have hr : dRelOf S e = dRelOf S e' :=
    (List.idxOf_inj ((mem_dRels _).mpr (isRel_dRelOf hW h1))).mp h.1
  have ht : dTerms S e = dTerms S e' := List.map_injective_iff.mpr Fin.val_injective h.2
  refine hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e e' (dRelOf S e) he (relOf_dRelOf hW h1)
    (hr ▸ relOf_dRelOf hW h2) fun p t hpt => ?_
  rw [arg_iff hW h1] at hpt
  rw [arg_iff hW h2, ← hr]
  refine ⟨hpt.1, ?_⟩
  simp only [dTerms, hr] at ht
  rw [hpt.2]
  exact List.map_inj_left.mp ht p (hr ▸ hpt.1)

omit hW in
theorem dTerms_length {e : Fin S.card} :
    (dTerms S e).length = (dPos S (dRelOf S e)).length := by
  simp [dTerms]

theorem decode_wellFormed : Problem.WellFormed (decodeInst S) := by
  have hover : ∀ e : Fin S.card, (IsAtom e ∨ IsFact e) →
      Problem.AtomOver (decodeInst S).schema (dAtom S e) := by
    intro e he
    have hmem := (mem_dRels _).mpr (isRel_dRelOf hW he)
    simp only [Problem.AtomOver, decodeInst, dAtom, List.getElem?_map, List.getElem?_idxOf hmem,
      Option.map_some, List.length_map, dTerms_length]
  refine ⟨fun n hn => ?_, fun α hα => ?_, fun φ hφ => ?_⟩
  · simp only [decodeInst, List.mem_map] at hn
    obtain ⟨r, hr, rfl⟩ := hn
    obtain ⟨p, hp⟩ := hW.2.2.2.2.2.2.2.2.2.1 r ((mem_dRels r).mp hr)
    exact List.length_pos_of_mem ((mem_dPos r p).mpr hp)
  · simp only [decodeInst, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hα
    obtain ⟨a, ha, rfl⟩ := hα
    exact hover a (Or.inl ha)
  · simp only [decodeInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hφ
    obtain ⟨f, hf, rfl⟩ := hφ
    exact hover f (Or.inr hf)

/-- A well-formed presented structure and its decoded instance correspond. -/
noncomputable def decCorr : Corr (decodeInst S) (Fin S.card) where
  eA := Equiv.ofBijective
    (fun a => ⟨dAtom S a.1, List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_finRange _, a.2⟩))⟩)
    ⟨fun a b h => Subtype.ext (dAtom_injective hW (Or.inl ⟨a.2, b.2⟩)
      (congrArg Subtype.val h)), fun ⟨α, hα⟩ => by
        have hα' := List.mem_toFinset.mp hα
        simp only [decodeInst, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and] at hα'
        obtain ⟨a, ha, rfl⟩ := hα'
        exact ⟨⟨a, ha⟩, rfl⟩⟩
  eF := Equiv.ofBijective
    (fun f => ⟨dAtom S f.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, f.2⟩)⟩)
    ⟨fun a b h => Subtype.ext (dAtom_injective hW (Or.inr ⟨a.2, b.2⟩)
      (congrArg Subtype.val h)), fun ⟨φ, hφ⟩ => by
        have hφ' := hφ
        simp only [decodeInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hφ'
        obtain ⟨f, hf, rfl⟩ := hφ'
        exact ⟨⟨f, hf⟩, rfl⟩⟩
  ν := Fin.val
  μ := Fin.val
  tA := dTerms S
  tF := dTerms S
  hA _ := rfl
  hF _ := rfl
  νinj _ _ _ _ _ _ h := Fin.ext h
  μinj _ _ _ _ _ _ h := Fin.ext h
  hMaps h a f := by
    have ha : IsAtom a.1 ∨ IsFact a.1 := Or.inl a.2
    have hf : IsAtom f.1 ∨ IsFact f.1 := Or.inr f.2
    change Maps h a.1 f.1 ↔ (dAtom S a.1).1 = (dAtom S f.1).1 ∧ _
    have hidx : (dAtom S a.1).1 = (dAtom S f.1).1 ↔ dRelOf S a.1 = dRelOf S f.1 :=
      List.idxOf_inj ((mem_dRels _).mpr (isRel_dRelOf hW ha))
    have hrel : (∀ r, RelOf a.1 r ↔ RelOf f.1 r) ↔ dRelOf S a.1 = dRelOf S f.1 := by
      simp only [relOf_iff hW ha, relOf_iff hW hf]
      exact ⟨fun h => (h _).mp rfl, fun h r => by rw [h]⟩
    unfold Maps
    rw [hidx, hrel]
    refine and_congr_right fun hr => ?_
    simp only [dTerms, List.map_map, ← hr, List.map_inj_left, Function.comp_apply]
    constructor
    · intro h1 p hp
      have := h1 p (dArg S a.1 p) ((arg_iff hW ha p _).mpr ⟨hp, rfl⟩)
      rw [arg_iff hW hf, ← hr] at this
      exact this.2
    · intro h1 p x hx
      obtain ⟨hp, rfl⟩ := (arg_iff hW ha p x).mp hx
      rw [arg_iff hW hf, ← hr]
      exact ⟨hp, h1 p hp⟩
  hVars a x := mem_atomVarsS hW (Or.inl a.2) x

end Decoder

/-- **The decoding**: every well-formed presented structure decodes to an instance with
the same count. -/
def decoding : CountDecoding L wellFormed Problem.count problem where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split_ifs at hi with hW
    · obtain rfl : decodeInst S = i := Option.some.inj hi
      exact (decCorr hW).count_eq (decode_wellFormed hW)
    · exact absurd hi (by simp)
  total S _ hW := by
    have hW' : WF (Fin S.card) := (realize_wfSentence _).mp hW
    simp [decode, hW']

end Spec

/-- **Theorem 6.3** (first sentence) of Bienvenu, Figueira, Lafourcade, *Shapley Revisited:
Tractable Responsibility Measures for Query Answers* (PODS 2025): `eval-#ms_ACQ`, with the
query part of the input and without constants, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
