import Problem
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# Theorem 4.4, stated over finite structures

For each non-hierarchical self-join-free Boolean conjunctive query `Q` (the parameter
`q : Problem.Param`), Bag-Set Maximization Decision for `Q` as a decision problem on finite
structures of a relational vocabulary `L q`, with:

* `L q`: unary relations `inD`, `inDr` (the fact elements of `D` and of `Dr`), `label_i`
  for each atom `i` of `Q` (the relation symbol of a fact element), `budget` and `target`
  (two marked sets, whose sizes are `θ` and `τ`), and a binary relation `arg_y` for each
  variable `y` of `Q` (the value a fact element gives to `y`);
* `problem q`: some set `S` of fact elements with `D ⊆ S ⊆ D ∪ Dr` and `|S \ D|` at most
  the size of the budget set has at least as many satisfying assignments of `Q` as the size
  of the target set;
* `wfSentence q` / `wellFormed q`: every fact element has exactly one label, gives exactly
  one value to each variable of its atom, and no two fact elements carry the same fact;
* `encoding q`: one element per fact of `D ∪ Dr`, one per value of the active domain,
  `min θ |Dr|` budget elements, `min τ (|D ∪ Dr| ^ m + 1)` target elements (`m` the number
  of atoms), and `size I` padding elements;
* `faithful q` and `decoding q`: the encoding is faithful, and well-formed structures decode
  computably to equidecided instances;
* `MainStatement`: the statement of Theorem 4.4.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The variables of the query `Q` of the parameter, as a type. -/
abbrev Var (q : Problem.Param) : Type := {y : ℕ // y ∈ q.1.vars}

/-- The relation symbols of the vocabulary for the query `Q` of the parameter. -/
inductive Rel (q : Problem.Param) : ℕ → Type
  /-- `inD(f)`: the fact element `f` belongs to the database `D`. -/
  | inD : Rel q 1
  /-- `inDr(f)`: the fact element `f` belongs to the repair database `Dr`. -/
  | inDr : Rel q 1
  /-- `label_i(f)`: the fact element `f` is a fact of the relation `R_i` of the `i`-th atom. -/
  | label : q.1.Atom → Rel q 1
  /-- `arg_y(f, v)`: the tuple of the fact element `f` maps the variable `y` to the value
  element `v`. -/
  | arg : Var q → Rel q 2
  /-- `budget(x)`: `x` belongs to the marked set whose size is the budget `θ`. -/
  | budget : Rel q 1
  /-- `target(x)`: `x` belongs to the marked set whose size is the target `τ`. -/
  | target : Rel q 1

/-- The relational vocabulary of Bag-Set Maximization Decision instances for the query `Q`
of the parameter. -/
def L (q : Problem.Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

section Shorthands

variable {q : Problem.Param} {A : Type}

/-- `x` is a fact element of `D`. -/
def InD [(L q).Structure A] (x : A) : Prop := RelMap (L := L q) Rel.inD ![x]

/-- `x` is a fact element of `Dr`. -/
def InDr [(L q).Structure A] (x : A) : Prop := RelMap (L := L q) Rel.inDr ![x]

/-- `x` is a fact element: an element of `D` or of `Dr`. -/
def IsFct [(L q).Structure A] (x : A) : Prop := InD (q := q) x ∨ InDr (q := q) x

/-- `x` is labelled by the atom `i`. -/
def Lab [(L q).Structure A] (i : q.1.Atom) (x : A) : Prop :=
  RelMap (L := L q) (Rel.label i) ![x]

/-- The tuple of `x` maps the variable `y` to `v`. -/
def Arg [(L q).Structure A] (y : Var q) (x v : A) : Prop :=
  RelMap (L := L q) (Rel.arg y) ![x, v]

/-- `x` is in the budget set. -/
def Budget [(L q).Structure A] (x : A) : Prop := RelMap (L := L q) Rel.budget ![x]

/-- `x` is in the target set. -/
def Target [(L q).Structure A] (x : A) : Prop := RelMap (L := L q) Rel.target ![x]

end Shorthands

/-! ### The problem on structures -/

section Semantics

variable (q : Problem.Param) {A : Type} [(L q).Structure A]

/-- The assignment `w` of the variables of `Q` satisfies `Q` over the set `S` of fact
elements: for every atom `R_i(X_i)` some fact element of `S` labelled `i` maps every
variable `y ∈ X_i` to `w y`. -/
def Satisfies (S : Set A) (w : Var q → A) : Prop :=
  ∀ i : q.1.Atom, ∃ f ∈ S, Lab i f ∧
    ∀ y : Var q, y.1 ∈ q.1.atomVars i → Arg y f (w y)

/-- Yes-instances on structures: some set `S` of fact elements with
`D ⊆ S ⊆ D ∪ Dr` and `|S \ D|` at most the size of the budget set has at least as many
satisfying assignments as the size of the target set. -/
def Holds (A : Type) [(L q).Structure A] : Prop :=
  ∃ S : Set A, (∀ x, InD (q := q) x → x ∈ S) ∧ (∀ x ∈ S, IsFct (q := q) x) ∧
    Nat.card ↥(S \ {x | InD (q := q) x}) ≤ Nat.card {x : A // Budget (q := q) x} ∧
    Nat.card {x : A // Target (q := q) x} ≤ Nat.card {w : Var q → A // Satisfies q S w}

end Semantics

section Iso

variable {q : Problem.Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

theorem inD_iso (e : A ≃[L q] B) (a : A) : InD (q := q) (e a) ↔ InD (q := q) a :=
  (relMap_equiv₁ e _ a).symm

theorem inDr_iso (e : A ≃[L q] B) (a : A) : InDr (q := q) (e a) ↔ InDr (q := q) a :=
  (relMap_equiv₁ e _ a).symm

theorem isFct_iso (e : A ≃[L q] B) (a : A) : IsFct (q := q) (e a) ↔ IsFct (q := q) a :=
  or_congr (inD_iso e a) (inDr_iso e a)

theorem lab_iso (e : A ≃[L q] B) (i : q.1.Atom) (a : A) : Lab i (e a) ↔ Lab i a :=
  (relMap_equiv₁ e _ a).symm

theorem arg_iso (e : A ≃[L q] B) (y : Var q) (a b : A) : Arg y (e a) (e b) ↔ Arg y a b :=
  (relMap_equiv₂ e _ a b).symm

theorem budget_iso (e : A ≃[L q] B) (a : A) : Budget (q := q) (e a) ↔ Budget (q := q) a :=
  (relMap_equiv₁ e _ a).symm

theorem target_iso (e : A ≃[L q] B) (a : A) : Target (q := q) (e a) ↔ Target (q := q) a :=
  (relMap_equiv₁ e _ a).symm

theorem holds_of_iso (e : A ≃[L q] B) (h : Holds q A) : Holds q B := by
  obtain ⟨S, hDS, hSF, hcost, hval⟩ := h
  have hmem : ∀ a, e a ∈ {b | e.symm b ∈ S} ↔ a ∈ S := fun a => by simp
  refine ⟨{b | e.symm b ∈ S}, fun b hb => ?_, fun b hb => ?_, ?_, ?_⟩
  · exact hDS _ ((inD_iso e.symm b).mpr hb)
  · exact (isFct_iso e.symm b).mp (hSF _ hb)
  · have h1 : Nat.card ↥({b | e.symm b ∈ S} \ {x | InD (q := q) x}) =
        Nat.card ↥(S \ {x | InD (q := q) x}) :=
      (Nat.card_congr (e.toEquiv.subtypeEquiv fun a => by
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
        exact and_congr (hmem a).symm (not_congr (inD_iso e a).symm))).symm
    have h2 : Nat.card {x : B // Budget (q := q) x} = Nat.card {x : A // Budget (q := q) x} :=
      (Nat.card_congr (e.toEquiv.subtypeEquiv fun a => (budget_iso e a).symm)).symm
    rw [h1, h2]
    exact hcost
  · have h1 : Nat.card {x : B // Target (q := q) x} = Nat.card {x : A // Target (q := q) x} :=
      (Nat.card_congr (e.toEquiv.subtypeEquiv fun a => (target_iso e a).symm)).symm
    have h2 : Nat.card {w : Var q → B // Satisfies q {b | e.symm b ∈ S} w} =
        Nat.card {w : Var q → A // Satisfies q S w} := by
      refine (Nat.card_congr
        ((Equiv.arrowCongr (Equiv.refl (Var q)) e.toEquiv).subtypeEquiv fun w => ?_)).symm
      show _ ↔ Satisfies q _ (fun y => e (w y))
      constructor
      · intro hw i
        obtain ⟨f, hf, hl, ha⟩ := hw i
        refine ⟨e f, (hmem f).mpr hf, (lab_iso e i f).mpr hl, fun y hy => ?_⟩
        exact (arg_iso e y f (w y)).mpr (ha y hy)
      · intro hw i
        obtain ⟨f, hf, hl, ha⟩ := hw i
        refine ⟨e.symm f, hf, (lab_iso e.symm i f).mpr hl, fun y hy => ?_⟩
        have := (arg_iso e.symm y f (e (w y))).mpr (ha y hy)
        rwa [FirstOrder.Language.Equiv.symm_apply_apply] at this
    rw [h1, h2]
    exact hval

end Iso

/-- Bag-Set Maximization Decision for the query `Q` of the parameter, on finite
structures of the vocabulary `L q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_of_iso e, holds_of_iso e.symm⟩

/-! ### Well-formedness -/

/-- The variables of the atom `i`, as a type. -/
abbrev AtomVar (q : Problem.Param) (i : q.1.Atom) : Type := {y : Var q // y.1 ∈ q.1.atomVars i}

/-- Well-formedness of a structure: every fact element (an element of `D` or `Dr`) carries
exactly one atom label; a fact element labelled `i` maps every variable of the atom `i` to
exactly one element; and two fact elements with the same label and the same tuple are
equal. -/
def WF (q : Problem.Param) (A : Type) [(L q).Structure A] : Prop :=
  (∀ x : A, IsFct (q := q) x → ∃ i : q.1.Atom, Lab i x) ∧
  (∀ x : A, IsFct (q := q) x → ∀ i : q.1.Atom, ∀ j : {j : q.1.Atom // j ≠ i},
    ¬(Lab i x ∧ Lab j.1 x)) ∧
  (∀ x : A, IsFct (q := q) x → ∀ i, Lab i x → ∀ y : AtomVar q i, ∃ v, Arg y.1 x v) ∧
  (∀ x : A, ∀ v : A, ∀ v' : A, IsFct (q := q) x → ∀ i, Lab i x → ∀ y : AtomVar q i,
    Arg y.1 x v ∧ Arg y.1 x v' → v = v') ∧
  (∀ x : A, ∀ x' : A, IsFct (q := q) x ∧ IsFct (q := q) x' → ∀ i, Lab i x ∧ Lab i x' →
    (∀ y : AtomVar q i, ∀ v, Arg y.1 x v → Arg y.1 x' v) → x = x')

/-- The symbol `inD`. -/
def rInD (q : Problem.Param) : (L q).Relations 1 := Rel.inD

/-- The symbol `inDr`. -/
def rInDr (q : Problem.Param) : (L q).Relations 1 := Rel.inDr

/-- The symbol `label_i`. -/
def rLab (q : Problem.Param) (i : q.1.Atom) : (L q).Relations 1 := Rel.label i

/-- The symbol `arg_y`. -/
def rArg (q : Problem.Param) (y : Var q) : (L q).Relations 2 := Rel.arg y

/-- The first-order sentence expressing `WF`. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  (fo% ∀ x, ((rInD q)(x) ∨ (rInDr q)(x)) → ⋁ i : q.1.Atom, (rLab q i)(x)) ⊓
  (fo% ∀ x, ((rInD q)(x) ∨ (rInDr q)(x)) → ⋀ i : q.1.Atom, ⋀ j : {j : q.1.Atom // j ≠ i},
    ¬ ((rLab q i)(x) ∧ (rLab q j.1)(x))) ⊓
  (fo% ∀ x, ((rInD q)(x) ∨ (rInDr q)(x)) → ⋀ i : q.1.Atom, (rLab q i)(x) →
    ⋀ y : AtomVar q i, ∃ v, (rArg q y.1)(x, v)) ⊓
  (fo% ∀ x, ∀ v, ∀ v', ((rInD q)(x) ∨ (rInDr q)(x)) → ⋀ i : q.1.Atom, (rLab q i)(x) →
    ⋀ y : AtomVar q i, ((rArg q y.1)(x, v) ∧ (rArg q y.1)(x, v')) → v ≐ v') ⊓
  (fo% ∀ x, ∀ x', (((rInD q)(x) ∨ (rInDr q)(x)) ∧ ((rInD q)(x') ∨ (rInDr q)(x'))) →
    ⋀ i : q.1.Atom, ((rLab q i)(x) ∧ (rLab q i)(x')) →
      (⋀ y : AtomVar q i, ∀ v, (rArg q y.1)(x, v) → (rArg q y.1)(x', v)) → x ≐ x')

theorem realize_wfSentence {q : Problem.Param} {A : Type} [(L q).Structure A] :
    A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iInf, Formula.realize_iSup, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, and_assoc]
  exact Iff.rfl

/-- Well-formed structures, as a decision problem. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ### Tuples, the bag-set value, and the caps -/

section Concrete

open Problem

theorem mem_vars {Q : Query} {y : ℕ} : y ∈ Q.vars ↔ ∃ i, y ∈ Q.atomVars i := by
  simp [Query.vars]

theorem _root_.Problem.IsTupleOver.fst_mem {t : Finset (ℕ × ℕ)} {X : Finset ℕ} (h : IsTupleOver t X)
    {p : ℕ × ℕ} (hp : p ∈ t) : p.1 ∈ X := by
  rw [← h.1]
  exact Finset.mem_image_of_mem _ hp

theorem _root_.Problem.IsTupleOver.exists_of_mem {t : Finset (ℕ × ℕ)} {X : Finset ℕ} (h : IsTupleOver t X)
    {y : ℕ} (hy : y ∈ X) : ∃ a, (y, a) ∈ t := by
  rw [← h.1] at hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨p.2, hp⟩

theorem _root_.Problem.IsTupleOver.eq_of_mem {t : Finset (ℕ × ℕ)} {X : Finset ℕ} (h : IsTupleOver t X)
    {y a b : ℕ} (ha : (y, a) ∈ t) (hb : (y, b) ∈ t) : a = b :=
  (Prod.ext_iff.mp (h.2 _ ha _ hb rfl)).2

theorem _root_.Problem.IsTupleOver.eq_of_subset {t t' : Finset (ℕ × ℕ)} {X : Finset ℕ} (h : IsTupleOver t X)
    (h' : IsTupleOver t' X) (hs : t ⊆ t') : t = t' := by
  refine Finset.Subset.antisymm hs fun p hp => ?_
  obtain ⟨a, ha⟩ := h.exists_of_mem (h'.fst_mem hp)
  have := h'.eq_of_mem (hs ha) (show (p.1, p.2) ∈ t' from hp)
  rw [this] at ha
  exact ha

/-- `Q(D') ≤ |D'| ^ m`, with `m` the number of atoms. -/
theorem bagSetValue_le (Q : Query) (D' : Database) :
    bagSetValue Q D' ≤ D'.card ^ Q.atoms.length := by
  unfold bagSetValue
  rw [← Nat.card_coe_set_eq]
  let F : {w : Finset (ℕ × ℕ) | IsSatisfyingAssignment Q D' w} → (Q.Atom → D') :=
    fun w i => ⟨((i : ℕ), restrict w.1 (Q.atomVars i)), w.2.2 i⟩
  have hF : Function.Injective F := by
    have key : ∀ w w' : {w : Finset (ℕ × ℕ) | IsSatisfyingAssignment Q D' w}, F w = F w' →
        w.1 ⊆ w'.1 := by
      intro w w' h p hp
      obtain ⟨i, hi⟩ := mem_vars.mp (w.2.1.fst_mem hp)
      have h1 : p ∈ restrict w.1 (Q.atomVars i) := Finset.mem_filter.mpr ⟨hp, hi⟩
      have h2 := congrArg (fun g => (g i).1.2) h
      simp only [F] at h2
      rw [h2] at h1
      exact (Finset.mem_filter.mp h1).1
    intro w w' h
    exact Subtype.ext (Finset.Subset.antisymm (key w w' h) (key w' w h.symm))
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  simp

/-- The capped budget: the minimum of `θ` with the number of facts of `Dr`. -/
def budgetCap (I : Instance) : ℕ := min I.θ I.Dr.card

/-- The capped target: the minimum of `τ` with `|D ∪ Dr| ^ m + 1`, `m` the number of atoms
of `Q`. -/
def targetCap (q : Param) (I : Instance) : ℕ :=
  min I.τ ((I.D ∪ I.Dr).card ^ q.1.atoms.length + 1)

/-- The instance with capped budget and target. -/
def capped (q : Param) (I : Instance) : Instance :=
  { I with θ := budgetCap I, τ := targetCap q I }

theorem isYes_capped (q : Param) (I : Instance) : IsYes q (capped q I) ↔ IsYes q I := by
  unfold IsYes
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun D' => ?_))
  simp only [IsValidRepair, capped, budgetCap, targetCap]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨h1, h2, h3.trans (min_le_left _ _)⟩, ?_⟩
    rcases le_total I.τ ((I.D ∪ I.Dr).card ^ q.1.atoms.length + 1) with h | h
    · rwa [min_eq_left h] at h4
    · rw [min_eq_right h] at h4
      have h5 := bagSetValue_le q.1 D'
      have h6 : D'.card ^ q.1.atoms.length ≤ (I.D ∪ I.Dr).card ^ q.1.atoms.length :=
        Nat.pow_le_pow_left (Finset.card_le_card h2) _
      omega
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨h1, h2, le_min h3 (Finset.card_le_card fun f hf => ?_)⟩,
      (min_le_left _ _).trans h4⟩
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.mp hf
    rcases Finset.mem_union.mp (h2 hf1) with h | h
    · exact absurd h hf2
    · exact h

end Concrete

/-! ### Structures representing instances -/

section Transfer

open Problem

/-- The structure `A` represents the instance `I` through the map `φ` from fact elements to
facts and the injective naming `ν` of the value elements `Val`. -/
structure Represents (q : Param) (A : Type) [(L q).Structure A] (I : Instance) (φ : A → Fact)
    (ν : A → ℕ) (Val : Set A) : Prop where
  hD : ∀ f, f ∈ I.D ↔ ∃ x, InD (q := q) x ∧ φ x = f
  hDr : ∀ f, f ∈ I.Dr ↔ ∃ x, InDr (q := q) x ∧ φ x = f
  inj : ∀ x x' : A, IsFct (q := q) x → IsFct (q := q) x' → φ x = φ x' → x = x'
  fact : ∀ x : A, IsFct (q := q) x → IsFactFor q.1 (φ x)
  lab : ∀ x : A, IsFct (q := q) x → ∀ i : q.1.Atom, Lab i x ↔ (φ x).1 = i.1
  arg : ∀ (x : A) (i : q.1.Atom), IsFct (q := q) x → Lab i x → ∀ y : Var q, y.1 ∈ q.1.atomVars i →
    ∀ v, Arg y x v ↔ (v ∈ Val ∧ (y.1, ν v) ∈ (φ x).2)
  ex : ∀ (x : A) (i : q.1.Atom), IsFct (q := q) x → Lab i x → ∀ y : Var q, y.1 ∈ q.1.atomVars i →
    ∃ v, Arg y x v
  val : Set.InjOn ν Val

variable {q : Param} {A : Type} [(L q).Structure A]

variable {I : Instance} {φ : A → Fact} {ν : A → ℕ} {Val : Set A}

theorem Represents.tuple (hR : Represents q A I φ ν Val) {x : A} (hx : IsFct (q := q) x)
    {i : q.1.Atom} (hi : Lab i x) : IsTupleOver (φ x).2 (q.1.atomVars i) := by
  obtain ⟨h, ht⟩ := hR.fact x hx
  have : (⟨(φ x).1, h⟩ : q.1.Atom) = i := Fin.ext ((hR.lab x hx i).mp hi)
  rwa [this] at ht

theorem Represents.wf (hR : Represents q A I φ ν Val) : WF q A := by
  refine ⟨fun x hx => ?_, fun x hx i j hij => ?_, fun x hx i hi y => hR.ex x i hx hi y.1 y.2,
    fun x v v' hx i hi y ⟨h1, h2⟩ => ?_, fun x x' ⟨hx, hx'⟩ i ⟨hi, hi'⟩ hargs => ?_⟩
  · obtain ⟨h, -⟩ := hR.fact x hx
    exact ⟨⟨(φ x).1, h⟩, (hR.lab x hx _).mpr rfl⟩
  · exact j.2 (Fin.ext (((hR.lab x hx j.1).mp hij.2).symm.trans ((hR.lab x hx i).mp hij.1)))
  · have ht := hR.tuple hx hi
    obtain ⟨hv, h1⟩ := (hR.arg x i hx hi y.1 y.2 v).mp h1
    obtain ⟨hv', h2⟩ := (hR.arg x i hx hi y.1 y.2 v').mp h2
    exact hR.val hv hv' (ht.eq_of_mem h1 h2)
  · refine hR.inj x x' hx hx' (Prod.ext ?_ ?_)
    · exact ((hR.lab x hx i).mp hi).trans ((hR.lab x' hx' i).mp hi').symm
    · refine (hR.tuple hx hi).eq_of_subset (hR.tuple hx' hi') fun p hp => ?_
      have hp1 := (hR.tuple hx hi).fst_mem hp
      have hy : p.1 ∈ q.1.vars := mem_vars.mpr ⟨i, hp1⟩
      obtain ⟨v, hv⟩ := hR.ex x i hx hi ⟨p.1, hy⟩ hp1
      obtain ⟨hvV, hv1⟩ := (hR.arg x i hx hi ⟨p.1, hy⟩ hp1 v).mp hv
      have he := (hR.tuple hx hi).eq_of_mem hv1 (show (p.1, p.2) ∈ (φ x).2 from hp)
      obtain ⟨-, hv2⟩ := (hR.arg x' i hx' hi' ⟨p.1, hy⟩ hp1 v).mp
        (hargs ⟨⟨p.1, hy⟩, hp1⟩ v hv)
      rw [he] at hv2
      exact hv2

/-- The graph of an assignment of the variables to elements, named by `ν`. -/
def graphOf (ν : A → ℕ) (w : Var q → A) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Var q)).image fun y => (y.1, ν (w y))

omit [(L q).Structure A] in
theorem mem_graphOf {w : Var q → A} {p : ℕ × ℕ} :
    p ∈ graphOf ν w ↔ ∃ y : Var q, (y.1, ν (w y)) = p := by
  simp [graphOf]

omit [(L q).Structure A] in
theorem graphOf_tuple (w : Var q → A) : IsTupleOver (graphOf ν w) q.1.vars := by
  refine ⟨Finset.ext fun z => ?_, fun p hp p' hp' h => ?_⟩
  · simp only [Finset.mem_image, mem_graphOf]
    constructor
    · rintro ⟨p, ⟨y, rfl⟩, rfl⟩
      exact y.2
    · intro hz
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  · obtain ⟨y, rfl⟩ := mem_graphOf.mp hp
    obtain ⟨y', rfl⟩ := mem_graphOf.mp hp'
    have : y = y' := Subtype.ext h
    subst this
    rfl

theorem Represents.of_eq (hR : Represents q A I φ ν Val) {I' : Instance} (hD : I'.D = I.D)
    (hDr : I'.Dr = I.Dr) : Represents q A I' φ ν Val :=
  ⟨fun f => hD ▸ hR.hD f, fun f => hDr ▸ hR.hDr f, hR.inj, hR.fact, hR.lab, hR.arg, hR.ex,
    hR.val⟩

theorem Represents.cost (hR : Represents q A I φ ν Val) {S : Set A}
    (hSF : ∀ x ∈ S, IsFct (q := q) x) {D' : Database} (hD' : ∀ f, f ∈ D' ↔ ∃ x ∈ S, φ x = f) :
    (D' \ I.D).card = Nat.card ↥(S \ {x | InD (q := q) x}) := by
  have hset : (↑(D' \ I.D) : Set Fact) = φ '' (S \ {x | InD (q := q) x}) := by
    ext f
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hf, hfD⟩
      obtain ⟨x, hx, rfl⟩ := (hD' f).mp hf
      exact ⟨x, ⟨hx, fun h => hfD ((hR.hD _).mpr ⟨x, h, rfl⟩)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
      refine ⟨(hD' _).mpr ⟨x, hx, rfl⟩, fun h => hxD ?_⟩
      obtain ⟨x', hx', he⟩ := (hR.hD _).mp h
      rw [hR.inj x' x (Or.inl hx') (hSF x hx) he] at hx'
      exact hx'
  rw [← Set.ncard_coe_finset, hset, Nat.card_coe_set_eq]
  exact Set.InjOn.ncard_image fun x hx x' hx' h => hR.inj x x' (hSF x hx.1) (hSF x' hx'.1) h

theorem Represents.val_mem (hR : Represents q A I φ ν Val) {S : Set A}
    (hSF : ∀ x ∈ S, IsFct (q := q) x) {w : Var q → A} (hw : Satisfies q S w) (y : Var q) :
    w y ∈ Val := by
  obtain ⟨i, hi⟩ := mem_vars.mp y.2
  obtain ⟨f, hf, hl, ha⟩ := hw i
  exact ((hR.arg f i (hSF f hf) hl y hi (w y)).mp (ha y hi)).1

theorem Represents.value (hR : Represents q A I φ ν Val) {S : Set A}
    (hSF : ∀ x ∈ S, IsFct (q := q) x) {D' : Database} (hD' : ∀ f, f ∈ D' ↔ ∃ x ∈ S, φ x = f) :
    bagSetValue q.1 D' = Nat.card {w : Var q → A // Satisfies q S w} := by
  have hrestr : ∀ (w : Var q → A) (i : q.1.Atom) (f : A), f ∈ S → Lab i f →
      (∀ y : Var q, y.1 ∈ q.1.atomVars i → Arg y f (w y)) →
      φ f = ((i : ℕ), restrict (graphOf ν w) (q.1.atomVars i)) := by
    intro w i f hf hl ha
    have ht := hR.tuple (hSF f hf) hl
    have hrt : IsTupleOver (restrict (graphOf ν w) (q.1.atomVars i)) (q.1.atomVars i) := by
      refine ⟨Finset.ext fun z => ?_, fun p hp p' hp' h => ?_⟩
      · simp only [restrict, Finset.mem_image, Finset.mem_filter, mem_graphOf]
        constructor
        · rintro ⟨p, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
          exact hy
        · intro hz
          exact ⟨_, ⟨⟨⟨z, mem_vars.mpr ⟨i, hz⟩⟩, rfl⟩, hz⟩, rfl⟩
      · exact (graphOf_tuple w).2 p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1 h
    refine Prod.ext ((hR.lab f (hSF f hf) i).mp hl) (hrt.eq_of_subset ht ?_).symm
    intro p hp
    obtain ⟨hp, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨y, rfl⟩ := mem_graphOf.mp hp
    exact ((hR.arg f i (hSF f hf) hl y hp1 _).mp (ha y hp1)).2
  have hinj : Set.InjOn (graphOf ν) {w : Var q → A | Satisfies q S w} := by
    intro w hw w' hw' h
    funext y
    have hy : (y.1, ν (w y)) ∈ graphOf ν w' := h ▸ mem_graphOf.mpr ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := mem_graphOf.mp hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hy'
    have : y' = y := Subtype.ext h1
    subst this
    exact (hR.val (hR.val_mem hSF hw' y') (hR.val_mem hSF hw y') h2).symm
  have himg : graphOf ν '' {w : Var q → A | Satisfies q S w} =
      {g | IsSatisfyingAssignment q.1 D' g} := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨graphOf_tuple w, fun i => ?_⟩
      obtain ⟨f, hf, hl, ha⟩ := hw i
      exact (hD' _).mpr ⟨f, hf, hrestr w i f hf hl ha⟩
    · rintro ⟨hg, hsat⟩
      have hex : ∀ y : Var q, ∃ v, v ∈ Val ∧ (y.1, ν v) ∈ g := by
        intro y
        obtain ⟨i, hi⟩ := mem_vars.mp y.2
        obtain ⟨f, hf, hφ⟩ := (hD' _).mp (hsat i)
        have hl : Lab i f := (hR.lab f (hSF f hf) i).mpr (by rw [hφ])
        obtain ⟨v, hv⟩ := hR.ex f i (hSF f hf) hl y hi
        obtain ⟨hvV, hv1⟩ := (hR.arg f i (hSF f hf) hl y hi v).mp hv
        rw [hφ] at hv1
        exact ⟨v, hvV, (Finset.mem_filter.mp hv1).1⟩
      choose w hwV hwg using hex
      have hsatw : Satisfies q S w := by
        intro i
        obtain ⟨f, hf, hφ⟩ := (hD' _).mp (hsat i)
        have hl : Lab i f := (hR.lab f (hSF f hf) i).mpr (by rw [hφ])
        refine ⟨f, hf, hl, fun y hy => ?_⟩
        obtain ⟨v, hv⟩ := hR.ex f i (hSF f hf) hl y hy
        obtain ⟨hvV, hv1⟩ := (hR.arg f i (hSF f hf) hl y hy v).mp hv
        rw [hφ] at hv1
        have := hR.val hvV (hwV y) (hg.eq_of_mem (Finset.mem_filter.mp hv1).1 (hwg y))
        rwa [this] at hv
      refine ⟨w, hsatw, Finset.ext fun p => ?_⟩
      constructor
      · intro hp
        obtain ⟨y, rfl⟩ := mem_graphOf.mp hp
        exact hwg y
      · intro hp
        have hy : p.1 ∈ q.1.vars := hg.fst_mem hp
        have he := hg.eq_of_mem (hwg ⟨p.1, hy⟩) (show (p.1, p.2) ∈ g from hp)
        exact mem_graphOf.mpr ⟨⟨p.1, hy⟩, by rw [he]⟩
  unfold bagSetValue
  rw [← himg, hinj.ncard_image]
  rfl

theorem Represents.holds_iff (hR : Represents q A I φ ν Val) [Finite A]
    (hθ : I.θ = Nat.card {x : A // Budget (q := q) x})
    (hτ : I.τ = Nat.card {x : A // Target (q := q) x}) :
    Holds q A ↔ IsYes q I := by
  have hdb : IsDatabaseFor q.1 I.D ∧ IsDatabaseFor q.1 I.Dr := by
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (hR.hD f).mp hf
      exact hR.fact x (Or.inl hx)
    · obtain ⟨x, hx, rfl⟩ := (hR.hDr f).mp hf
      exact hR.fact x (Or.inr hx)
  unfold IsYes
  rw [and_iff_right hdb.1, and_iff_right hdb.2, hθ, hτ]
  constructor
  · rintro ⟨S, hDS, hSF, hcost, hval⟩
    have hD' : ∀ f, f ∈ (Set.toFinite (φ '' S)).toFinset ↔ ∃ x ∈ S, φ x = f := by
      intro f
      simp
    refine ⟨(Set.toFinite (φ '' S)).toFinset, ⟨fun f hf => ?_, fun f hf => ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (hR.hD f).mp hf
      exact (hD' _).mpr ⟨x, hDS x hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (hD' f).mp hf
      rcases hSF x hx with h | h
      · exact Finset.mem_union_left _ ((hR.hD _).mpr ⟨x, h, rfl⟩)
      · exact Finset.mem_union_right _ ((hR.hDr _).mpr ⟨x, h, rfl⟩)
    · rw [hR.cost hSF hD']
      exact hcost
    · rw [hR.value hSF hD']
      exact hval
  · rintro ⟨D', ⟨h1, h2, h3⟩, h4⟩
    let S : Set A := {x | IsFct (q := q) x ∧ φ x ∈ D'}
    have hSF : ∀ x ∈ S, IsFct (q := q) x := fun x hx => hx.1
    have hD' : ∀ f, f ∈ D' ↔ ∃ x ∈ S, φ x = f := by
      intro f
      constructor
      · intro hf
        rcases Finset.mem_union.mp (h2 hf) with h | h
        · obtain ⟨x, hx, rfl⟩ := (hR.hD f).mp h
          exact ⟨x, ⟨Or.inl hx, hf⟩, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := (hR.hDr f).mp h
          exact ⟨x, ⟨Or.inr hx, hf⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
    refine ⟨S, fun x hx => ⟨Or.inl hx, h1 ((hR.hD _).mpr ⟨x, hx, rfl⟩)⟩, hSF, ?_, ?_⟩
    · rw [← hR.cost hSF hD']
      exact h3
    · rw [← hR.value hSF hD']
      exact h4

end Transfer

/-! ### The encoding -/

section Encoder

open Problem

instance (t : Finset (ℕ × ℕ)) (X : Finset ℕ) : Decidable (IsTupleOver t X) := by
  unfold IsTupleOver
  infer_instance

/-- The active domain of an instance: the values occurring in the facts of `D ∪ Dr`. -/
def adom (I : Instance) : Finset ℕ := (I.D ∪ I.Dr).biUnion fun f => f.2.image Prod.snd

/-- The universe encoding an instance `I`: one fact element per fact of `D ∪ Dr`, one value
element per value of the active domain, the `budgetCap I` budget elements, the
`targetCap q I` target elements, and `size I` padding elements. -/
abbrev Univ (q : Param) (I : Instance) : Type :=
  {f // f ∈ I.D ∪ I.Dr} ⊕ {v // v ∈ adom I} ⊕ Fin (budgetCap I) ⊕ Fin (targetCap q I) ⊕
    Fin (size I)

instance (q : Param) (I : Instance) : DecidableEq (Univ q I) :=
  letI : DecidableEq (Fin (budgetCap I) ⊕ Fin (targetCap q I) ⊕ Fin (size I)) := inferInstance
  inferInstance

/-- The relations of the encoded instance, as computations. -/
def encRel (q : Param) (I : Instance) : ∀ {n}, Rel q n → (Fin n → Univ q I) → Bool
  | _, .inD, x => match x 0 with
    | .inl f => decide (f.1 ∈ I.D)
    | _ => false
  | _, .inDr, x => match x 0 with
    | .inl f => decide (f.1 ∈ I.Dr)
    | _ => false
  | _, .label i, x => match x 0 with
    | .inl f => decide (f.1.1 = i.1 ∧ IsTupleOver f.1.2 (q.1.atomVars i))
    | _ => false
  | _, .arg y, x => match x 0, x 1 with
    | .inl f, .inr (.inl v) => decide ((y.1, v.1) ∈ f.1.2)
    | _, _ => false
  | _, .budget, x => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .target, x => match x 0 with
    | .inr (.inr (.inr (.inl _))) => true
    | _ => false

theorem numBits_pos (n : ℕ) : 1 ≤ numBits n := le_max_left _ _

theorem card_le_databaseSize (D : Database) : D.card ≤ databaseSize D := by
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun f _ => ?_
  exact (numBits_pos _).trans (Nat.le_add_right _ _)

theorem card_le_factSize (f : Fact) : f.2.card ≤ factSize f := by
  rw [Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Nat.le_add_left _ _)
  exact (numBits_pos _).trans (Nat.le_add_right _ _)

theorem sum_union_le (D D' : Database) (g : Fact → ℕ) :
    ∑ f ∈ D ∪ D', g f ≤ ∑ f ∈ D, g f + ∑ f ∈ D', g f := by
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

theorem facts_card_le (I : Instance) : (I.D ∪ I.Dr).card ≤ size I := by
  have := Finset.card_union_le I.D I.Dr
  have := card_le_databaseSize I.D
  have := card_le_databaseSize I.Dr
  unfold size
  omega

theorem adom_card_le (I : Instance) : (adom I).card ≤ size I := by
  refine Finset.card_biUnion_le.trans ?_
  have h1 : ∑ f ∈ I.D ∪ I.Dr, (f.2.image Prod.snd).card ≤ ∑ f ∈ I.D ∪ I.Dr, factSize f :=
    Finset.sum_le_sum fun f _ => Finset.card_image_le.trans (card_le_factSize f)
  have h2 := sum_union_le I.D I.Dr factSize
  unfold size databaseSize
  omega

theorem card_univ (q : Param) (I : Instance) :
    Nat.card (Univ q I) = (I.D ∪ I.Dr).card + (adom I).card + budgetCap I + targetCap q I +
      size I := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

/-- The encoding of the instances of Bag-Set Maximization Decision for `Q` by finite
`L q`-structures. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel q I R x
  card_le := ⟨6, q.1.atoms.length + 1, fun I => by
    rw [card_univ]
    have h1 := facts_card_le I
    have h2 := adom_card_le I
    have h3 : budgetCap I ≤ size I :=
      (min_le_right _ _).trans ((Finset.card_le_card Finset.subset_union_right).trans h1)
    have h4 : targetCap q I ≤ (I.D ∪ I.Dr).card ^ q.1.atoms.length + 1 := min_le_right _ _
    have h5 : (I.D ∪ I.Dr).card ^ q.1.atoms.length ≤ (size I + 1) ^ (q.1.atoms.length + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have h6 : size I + 1 ≤ (size I + 1) ^ (q.1.atoms.length + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    generalize (I.D ∪ I.Dr).card ^ q.1.atoms.length = X at *
    generalize (size I + 1) ^ (q.1.atoms.length + 1) = P at *
    omega⟩
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size (q : Param) : (encoding q).size = size := rfl

section EncodedRelations

set_option linter.unusedSimpArgs false

variable {q : Param} {I : Instance}

/-- The encoded structure, on `Univ q I`. -/
instance encStr : (L q).Structure (Univ q I) := (encoding q).str I

theorem enc_relMap {n : ℕ} (R : Rel q n) (x : Fin n → Univ q I) :
    RelMap (L := L q) R x ↔ encRel q I R x = true :=
  Iff.rfl

theorem enc_inD (x : Univ q I) :
    InD (q := q) x ↔ ∃ f, x = .inl f ∧ f.1 ∈ I.D := by
  rcases x with f | x
  · change decide (f.1 ∈ I.D) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun h => ⟨f, rfl, h⟩, fun ⟨g, hg, h⟩ => Sum.inl_injective hg ▸ h⟩
  · change false = true ↔ _
    simp

theorem enc_inDr (x : Univ q I) :
    InDr (q := q) x ↔ ∃ f, x = .inl f ∧ f.1 ∈ I.Dr := by
  rcases x with f | x
  · change decide (f.1 ∈ I.Dr) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun h => ⟨f, rfl, h⟩, fun ⟨g, hg, h⟩ => Sum.inl_injective hg ▸ h⟩
  · change false = true ↔ _
    simp

theorem enc_isFct (x : Univ q I) : IsFct (q := q) x ↔ ∃ f, x = .inl f := by
  unfold IsFct
  rw [enc_inD, enc_inDr]
  constructor
  · rintro (⟨f, rfl, -⟩ | ⟨f, rfl, -⟩) <;> exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    rcases Finset.mem_union.mp f.2 with h | h
    · exact Or.inl ⟨f, rfl, h⟩
    · exact Or.inr ⟨f, rfl, h⟩

theorem enc_lab_inl (i : q.1.Atom) (f : {f // f ∈ I.D ∪ I.Dr}) :
    Lab i (Sum.inl f : Univ q I) ↔
      f.1.1 = i.1 ∧ IsTupleOver f.1.2 (q.1.atomVars i) := by
  change decide (f.1.1 = i.1 ∧ IsTupleOver f.1.2 (q.1.atomVars i)) = true ↔ _
  rw [decide_eq_true_eq]

theorem enc_arg (y : Var q) (x v : Univ q I) :
    Arg y x v ↔ ∃ f u, x = .inl f ∧ v = .inr (.inl u) ∧ (y.1, u.1) ∈ f.1.2 := by
  rcases x with f | x
  · rcases v with v | v | v
    · change false = true ↔ _
      simp
    · change decide ((y.1, v.1) ∈ f.1.2) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨f, v, rfl, rfl, h⟩
      · rintro ⟨g, u, hg, hu, h⟩
        cases Sum.inl_injective hg
        cases Sum.inl_injective (Sum.inr_injective hu)
        exact h
    · change false = true ↔ _
      simp
  · change false = true ↔ _
    simp

theorem enc_budget (x : Univ q I) :
    Budget (q := q) x ↔ ∃ k, x = .inr (.inr (.inl k)) := by
  rcases x with f | x | x | x
  · change false = true ↔ _
    simp
  · change false = true ↔ _
    simp
  · change true = true ↔ _
    simp
  · change false = true ↔ _
    simp

theorem enc_target (x : Univ q I) :
    Target (q := q) x ↔ ∃ k, x = .inr (.inr (.inr (.inl k))) := by
  rcases x with f | x | x | x | x
  · change false = true ↔ _
    simp
  · change false = true ↔ _
    simp
  · change false = true ↔ _
    simp
  · change true = true ↔ _
    simp
  · change false = true ↔ _
    simp

theorem enc_card_budget :
    Nat.card {x : Univ q I // Budget (q := q) x} = budgetCap I := by
  let g : Fin (budgetCap I) → Univ q I := fun k => .inr (.inr (.inl k))
  have hg : Function.Injective g := fun a b h => by simpa [g] using h
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Set.range g)) fun x => by
    rw [enc_budget]
    simp [g, eq_comm]), Nat.card_coe_set_eq, Set.ncard_range_of_injective hg, Nat.card_fin]

theorem enc_card_target :
    Nat.card {x : Univ q I // Target (q := q) x} = targetCap q I := by
  let g : Fin (targetCap q I) → Univ q I := fun k => .inr (.inr (.inr (.inl k)))
  have hg : Function.Injective g := fun a b h => by simpa [g] using h
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Set.range g)) fun x => by
    rw [enc_target]
    simp [g, eq_comm]), Nat.card_coe_set_eq, Set.ncard_range_of_injective hg, Nat.card_fin]

/-- The fact of a fact element of the encoding. -/
def encFact : Univ q I → Fact
  | .inl f => f.1
  | .inr _ => (0, ∅)

/-- The value named by a value element of the encoding. -/
def encName : Univ q I → ℕ
  | .inr (.inl v) => v.1
  | _ => 0

/-- The value elements of the encoding. -/
def encVal : Set (Univ q I) := {x | ∃ v, x = .inr (.inl v)}

theorem enc_represents (hI : ∀ f ∈ I.D ∪ I.Dr, IsFactFor q.1 f) :
    Represents q (Univ q I) I encFact encName encVal := by
  refine ⟨fun f => ?_, fun f => ?_, fun x x' hx hx' h => ?_, fun x hx => ?_,
    fun x hx i => ?_, fun x i hx hi y hy v => ?_, fun x i hx hi y hy => ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨.inl ⟨f, Finset.mem_union_left _ h⟩, (enc_inD _).mpr ⟨_, rfl, h⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, rfl, hg⟩ := (enc_inD x).mp hx
      exact hg
  · constructor
    · intro h
      exact ⟨.inl ⟨f, Finset.mem_union_right _ h⟩, (enc_inDr _).mpr ⟨_, rfl, h⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, rfl, hg⟩ := (enc_inDr x).mp hx
      exact hg
  · obtain ⟨f, rfl⟩ := (enc_isFct x).mp hx
    obtain ⟨f', rfl⟩ := (enc_isFct x').mp hx'
    exact congrArg Sum.inl (Subtype.ext h)
  · obtain ⟨f, rfl⟩ := (enc_isFct x).mp hx
    exact hI f.1 f.2
  · obtain ⟨f, rfl⟩ := (enc_isFct x).mp hx
    rw [enc_lab_inl]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    obtain ⟨hlt, ht⟩ := hI f.1 f.2
    have : (⟨f.1.1, hlt⟩ : q.1.Atom) = i := Fin.ext h
    rwa [this] at ht
  · obtain ⟨f, rfl⟩ := (enc_isFct x).mp hx
    rw [enc_arg]
    constructor
    · rintro ⟨g, u, hg, rfl, h⟩
      cases Sum.inl_injective hg
      exact ⟨⟨u, rfl⟩, h⟩
    · rintro ⟨⟨u, rfl⟩, h⟩
      exact ⟨f, u, rfl, rfl, h⟩
  · obtain ⟨f, rfl⟩ := (enc_isFct x).mp hx
    obtain ⟨-, ht⟩ := (enc_lab_inl i f).mp hi
    obtain ⟨a, ha⟩ := ht.exists_of_mem hy
    have hu : a ∈ adom I :=
      Finset.mem_biUnion.mpr ⟨f.1, f.2, Finset.mem_image.mpr ⟨(y.1, a), ha, rfl⟩⟩
    exact ⟨.inr (.inl ⟨a, hu⟩), (enc_arg _ _ _).mpr ⟨f, ⟨a, hu⟩, rfl, rfl, ha⟩⟩
  · rintro x ⟨u, rfl⟩ x' ⟨u', rfl⟩ h
    exact congrArg (fun u => (Sum.inr (Sum.inl u) : Univ q I)) (Subtype.ext h)

theorem enc_not_wf (hI : ¬∀ f ∈ I.D ∪ I.Dr, IsFactFor q.1 f) : ¬WF q (Univ q I) := by
  obtain ⟨f, hf, hnf⟩ := not_forall₂.mp hI
  intro hW
  obtain ⟨i, hi⟩ := hW.1 (.inl ⟨f, hf⟩) ((enc_isFct _).mpr ⟨_, rfl⟩)
  obtain ⟨h1, h2⟩ := (enc_lab_inl i ⟨f, hf⟩).mp hi
  refine hnf ⟨h1 ▸ i.2, ?_⟩
  have : (⟨f.1, h1 ▸ i.2⟩ : q.1.Atom) = i := Fin.ext h1
  rw [this]
  exact h2

end EncodedRelations

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  change IsYes q I ↔ (Univ q I ⊨ wfSentence q) ∧ Holds q (Univ q I)
  rw [realize_wfSentence]
  by_cases hI : ∀ f ∈ I.D ∪ I.Dr, IsFactFor q.1 f
  · have hR := enc_represents hI
    have hR' : Represents q (Univ q I) (capped q I) encFact encName encVal := hR.of_eq rfl rfl
    rw [← isYes_capped, ← hR'.holds_iff enc_card_budget.symm enc_card_target.symm]
    exact ⟨fun h => ⟨hR.wf, h⟩, And.right⟩
  · refine iff_of_false (fun h => hI fun f hf => ?_) (fun h => enc_not_wf hI h.1)
    rcases Finset.mem_union.mp hf with h' | h'
    · exact h.1 f h'
    · exact h.2.1 f h'

end Encoder

/-! ### The decoding -/

section Decoder

open Problem

/-- The symbol `budget`. -/
def rBudget (q : Param) : (L q).Relations 1 := Rel.budget

/-- The symbol `target`. -/
def rTarget (q : Param) : (L q).Relations 1 := Rel.target

variable {q : Param} (S : FinPresentation (L q))

/-- `WF` on a presented structure, read off its relation table. -/
def WFp : Prop :=
  (∀ x : Fin S.card, S.relBool (rInD q) ![x] = true ∨ S.relBool (rInDr q) ![x] = true →
    ∃ i : q.1.Atom, S.relBool (rLab q i) ![x] = true) ∧
  (∀ x : Fin S.card, S.relBool (rInD q) ![x] = true ∨ S.relBool (rInDr q) ![x] = true →
    ∀ i : q.1.Atom, ∀ j : {j : q.1.Atom // j ≠ i},
      ¬(S.relBool (rLab q i) ![x] = true ∧ S.relBool (rLab q j.1) ![x] = true)) ∧
  (∀ x : Fin S.card, S.relBool (rInD q) ![x] = true ∨ S.relBool (rInDr q) ![x] = true →
    ∀ i, S.relBool (rLab q i) ![x] = true → ∀ y : AtomVar q i,
      ∃ v, S.relBool (rArg q y.1) ![x, v] = true) ∧
  (∀ x : Fin S.card, ∀ v : Fin S.card, ∀ v' : Fin S.card,
    S.relBool (rInD q) ![x] = true ∨ S.relBool (rInDr q) ![x] = true →
    ∀ i, S.relBool (rLab q i) ![x] = true → ∀ y : AtomVar q i,
      S.relBool (rArg q y.1) ![x, v] = true ∧ S.relBool (rArg q y.1) ![x, v'] = true → v = v') ∧
  (∀ x : Fin S.card, ∀ x' : Fin S.card,
    (S.relBool (rInD q) ![x] = true ∨ S.relBool (rInDr q) ![x] = true) ∧
      (S.relBool (rInD q) ![x'] = true ∨ S.relBool (rInDr q) ![x'] = true) →
    ∀ i, S.relBool (rLab q i) ![x] = true ∧ S.relBool (rLab q i) ![x'] = true →
      (∀ y : AtomVar q i, ∀ v, S.relBool (rArg q y.1) ![x, v] = true →
        S.relBool (rArg q y.1) ![x', v] = true) → x = x')

instance : Decidable (WFp S) := by
  unfold WFp
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_))) <;> infer_instance

theorem wfp_iff : WFp S ↔ WF q (Fin S.card) := Iff.rfl

/-- The label of an element: the first atom `i` with `label_i(x)`. -/
def dLabel (x : Fin S.card) : Option q.1.Atom :=
  (List.finRange q.1.atoms.length).find? fun i => S.relBool (rLab q i) ![x]

/-- The value of the variable `y` in the tuple of `x`: the index of the first element `v`
with `arg_y(x, v)`. -/
def dVal (x : Fin S.card) (y : ℕ) : ℕ :=
  if h : y ∈ q.1.vars then
    (((List.finRange S.card).find? fun v => S.relBool (rArg q ⟨y, h⟩) ![x, v]).map
      Fin.val).getD 0
  else 0

/-- The fact of an element labelled `i`: the relation symbol `i` with the tuple mapping each
variable `y` of the atom `i` to `dVal S x y`. -/
def dFact (x : Fin S.card) : Fact :=
  match dLabel S x with
  | some i => (i.1, (q.1.atomVars i).image fun y => (y, dVal S x y))
  | none => (0, ∅)

/-- The decoded instance: the facts of the elements of `D` and of `Dr`, and the sizes of the
budget and target sets. -/
def dInst : Instance where
  D := (Finset.univ.filter fun x => S.relBool (rInD q) ![x] = true).image (dFact S)
  Dr := (Finset.univ.filter fun x => S.relBool (rInDr q) ![x] = true).image (dFact S)
  θ := (Finset.univ.filter fun x => S.relBool (rBudget q) ![x] = true).card
  τ := (Finset.univ.filter fun x => S.relBool (rTarget q) ![x] = true).card

/-- The decoder: the decoded instance on well-formed structures, `none` otherwise. -/
def dec : Option Instance :=
  if WFp S then some (dInst S) else none

section Sound

variable {S} (hW : WF q (Fin S.card))
include hW

theorem dLabel_eq {x : Fin S.card} (hx : IsFct (q := q) x) {i : q.1.Atom} (hi : Lab i x) :
    dLabel S x = some i := by
  unfold dLabel
  cases h : (List.finRange q.1.atoms.length).find? fun i => S.relBool (rLab q i) ![x] with
  | none =>
    have hb : S.relBool (rLab q i) ![x] = false := by
      simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
    exact absurd (show S.relBool (rLab q i) ![x] = true from hi) (by simp [hb])
  | some j =>
    have hj' := List.find?_some h
    have hj : Lab j x := hj'
    by_contra hne
    exact hW.2.1 x hx i ⟨j, fun he => hne (by rw [he])⟩ ⟨hi, hj⟩

theorem dFact_eq {x : Fin S.card} (hx : IsFct (q := q) x) {i : q.1.Atom} (hi : Lab i x) :
    dFact S x = (i.1, (q.1.atomVars i).image fun y => (y, dVal S x y)) := by
  unfold dFact
  rw [dLabel_eq hW hx hi]

theorem arg_iff_dVal {x : Fin S.card} (hx : IsFct (q := q) x) {i : q.1.Atom} (hi : Lab i x)
    (y : Var q) (hy : y.1 ∈ q.1.atomVars i) (v : Fin S.card) :
    Arg y x v ↔ dVal S x y.1 = v.1 := by
  obtain ⟨v0, hv0⟩ := hW.2.2.1 x hx i hi ⟨y, hy⟩
  have hd : dVal S x y.1 =
      (((List.finRange S.card).find? fun v => S.relBool (rArg q y) ![x, v]).map
        Fin.val).getD 0 := by
    unfold dVal
    rw [dite_eq_left y.2]
  cases h : (List.finRange S.card).find? fun v => S.relBool (rArg q y) ![x, v] with
  | none =>
    have hb : S.relBool (rArg q y) ![x, v0] = false := by
      simpa using List.find?_eq_none.mp h v0 (List.mem_finRange v0)
    exact absurd (show S.relBool (rArg q y) ![x, v0] = true from hv0) (by simp [hb])
  | some u =>
    have hu' := List.find?_some h
    have hu : Arg y x u := hu'
    rw [hd, h]
    simp only [Option.map_some, Option.getD_some]
    constructor
    · intro hv
      exact congrArg Fin.val (hW.2.2.2.1 x u v hx i hi ⟨y, hy⟩ ⟨hu, hv⟩)
    · intro he
      rwa [← Fin.ext he]

theorem dec_represents :
    Represents q (Fin S.card) (dInst S) (dFact S) Fin.val Set.univ := by
  have hlab : ∀ x : Fin S.card, IsFct (q := q) x → ∀ i : q.1.Atom,
      Lab i x ↔ (dFact S x).1 = i.1 := by
    intro x hx i
    obtain ⟨i0, hi0⟩ := hW.1 x hx
    rw [dFact_eq hW hx hi0]
    constructor
    · intro hi
      by_contra hne
      exact hW.2.1 x hx i0 ⟨i, fun he => hne (by rw [he])⟩ ⟨hi0, hi⟩
    · intro he
      rwa [← Fin.ext he]
  have hmem : ∀ (x : Fin S.card) (i : q.1.Atom) (y : ℕ) (a : ℕ),
      y ∈ q.1.atomVars i →
      ((y, a) ∈ (q.1.atomVars i).image (fun y => (y, dVal S x y)) ↔ dVal S x y = a) := by
    intro x i y a hy
    simp only [Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨y', -, rfl, h⟩
      exact h
    · intro h
      exact ⟨y, hy, rfl, h⟩
  refine ⟨fun f => ?_, fun f => ?_, fun x x' hx hx' h => ?_, fun x hx => ?_, hlab,
    fun x i hx hi y hy v => ?_, fun x i hx hi y hy => hW.2.2.1 x hx i hi ⟨y, hy⟩,
    fun a _ b _ h => Fin.ext h⟩
  · simp only [dInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · simp only [dInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · obtain ⟨i, hi⟩ := hW.1 x hx
    obtain ⟨i', hi'⟩ := hW.1 x' hx'
    have hii : i' = i := Fin.ext (((hlab x' hx' i').mp hi').symm.trans
      ((congrArg Prod.fst h).symm.trans ((hlab x hx i).mp hi)))
    subst hii
    refine hW.2.2.2.2 x x' ⟨hx, hx'⟩ i' ⟨hi, hi'⟩ fun y v hv => ?_
    rw [arg_iff_dVal hW hx' hi' y.1 y.2] 
    rw [arg_iff_dVal hW hx hi y.1 y.2] at hv
    have h2 := congrArg Prod.snd h
    rw [dFact_eq hW hx hi, dFact_eq hW hx' hi'] at h2
    have h3 := (hmem x i' y.1.1 _ y.2).mpr rfl
    simp only at h2
    rw [h2, hmem x' i' y.1.1 _ y.2] at h3
    rw [h3, hv]
  · obtain ⟨i, hi⟩ := hW.1 x hx
    rw [dFact_eq hW hx hi]
    refine ⟨i.2, Finset.ext fun z => ?_, fun p hp p' hp' he => ?_⟩
    · simp
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hp'
      simp only at he
      rw [he]
  · rw [dFact_eq hW hx hi, arg_iff_dVal hW hx hi y hy, hmem x i y.1 v.1 hy]
    simp

end Sound

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := dec
  sound := fun S i hi => by
    unfold dec at hi
    by_cases hW : WFp S
    swap
    · simp [hW] at hi
    simp only [hW, ite_true, Option.mem_def, Option.some.injEq] at hi
    subst hi
    rw [wfp_iff] at hW
    refine ((dec_represents hW).holds_iff ?_ ?_).symm
    · change _ = Nat.card {x : Fin S.card // S.relBool (rBudget q) ![x] = true}
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    · change _ = Nat.card {x : Fin S.card // S.relBool (rTarget q) ![x] = true}
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
  total := fun S _ hW => by
    unfold dec
    have hW' : WFp S := (wfp_iff S).mpr (realize_wfSentence.mp hW)
    simp [hW']

end Decoder

/-! ### Examples -/

section Examples

open Problem

instance (Q : Query) : Decidable Q.IsHierarchical := by
  unfold Query.IsHierarchical
  infer_instance

/-- The query `Q() :- R(A), S(A, B), T(B)`, with `A = 0` and `B = 1`. -/
def exQuery : Query := ⟨[{0}, {0, 1}, {1}]⟩

theorem exQuery_not_hierarchical : ¬exQuery.IsHierarchical := by decide

/-- The parameter of `exQuery`. -/
def exParam : Param := ⟨exQuery, exQuery_not_hierarchical⟩

/-- The instance `D = {R(7), T(9)}`, `Dr = {S(7, 9), S(7, 8)}`, `θ = 1`, `τ = 1`. -/
def exInstance : Instance where
  D := {(0, {(0, 7)}), (2, {(1, 9)})}
  Dr := {(1, {(0, 7), (1, 9)}), (1, {(0, 7), (1, 8)})}
  θ := 1
  τ := 1

/-- A presented structure: elements `0`, `1` the facts `R(3)`, `T(4)` of `D`, element `2` the
fact `S(3, 4)` of `Dr`, elements `3`, `4` values, element `5` in the budget and target
sets. -/
def exPres : FinPresentation (L exParam) where
  card := 6
  relBool := fun {n} R x =>
    match n, R with
    | _, .inD => x 0 == 0 || x 0 == 1
    | _, .inDr => x 0 == 2
    | _, .label i => (x 0 == 0 && i.1 == 0) || (x 0 == 2 && i.1 == 1) || (x 0 == 1 && i.1 == 2)
    | _, .arg y => (x 0 == 0 && y.1 == 0 && x 1 == 3) || (x 0 == 1 && y.1 == 1 && x 1 == 4) ||
        (x 0 == 2 && y.1 == 0 && x 1 == 3) || (x 0 == 2 && y.1 == 1 && x 1 == 4)
    | _, .budget => x 0 == 5
    | _, .target => x 0 == 5

/-- A presented structure that is not well-formed: one element of `D` without a label. -/
def exJunk : FinPresentation (L exParam) where
  card := 1
  relBool := fun {n} R _ =>
    match n, R with
    | _, .inD => true
    | _, _ => false

set_option linter.hashCommand false

#guard size exInstance = 34
#guard Fintype.card (Univ exParam exInstance) = 43
#guard (Finset.univ.filter fun x : Univ exParam exInstance =>
  (encoding exParam).relBool exInstance (rInD exParam) ![x]).card = 2
#guard (Finset.univ.filter fun x : Univ exParam exInstance =>
  (encoding exParam).relBool exInstance (rBudget exParam) ![x]).card = 1
#guard (Finset.univ.filter fun p : Univ exParam exInstance × Univ exParam exInstance =>
  (encoding exParam).relBool exInstance (rArg exParam ⟨1, by decide⟩) ![p.1, p.2]).card = 3
#guard ((decoding exParam).dec exPres).map Instance.D =
  some ({(0, {(0, 3)}), (2, {(1, 4)})} : Database)
#guard ((decoding exParam).dec exPres).map Instance.Dr = some ({(1, {(0, 3), (1, 4)})} : Database)
#guard ((decoding exParam).dec exPres).map Instance.θ = some 1
#guard ((decoding exParam).dec exPres).map Instance.τ = some 1
#guard ((decoding exParam).dec exJunk).isNone

end Examples

end Spec

/-- Theorem 4.4: for every non-hierarchical self-join-free Boolean conjunctive query `Q`,
Bag-Set Maximization Decision for `Q`, on well-formed structures, is NP-complete. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)
