import Problem
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.Unary

/-!
# `RES_set(L)` on finite structures

The problems `RES_set(L)` of `Problem.lean` (one for each language `L` with a neutral letter
such that `reduce(L)` is not local), stated for the `DescriptiveComplexity` library: a relational
vocabulary `Spec.L q`, the problem `Spec.problem q` on finite structures, a first-order
well-formedness sentence `Spec.wfSentence q`, a computable size-honest encoding
`Spec.encoding q` of the concrete instances, proved faithful (`Spec.faithful`), and a computable
decoding `Spec.decoding q` of well-formed structures. `MainStatement` is the hardness claim of
Proposition 5.7 (Proposition 5.8 of the full version).

## The encoding

An instance `(D, k)` is encoded by a structure whose universe is the disjoint union of

* the **nodes** of `D` (the endpoints of its facts), marked `node`;
* the **facts** of `D`, marked `fact`, each linked by `src` and `tgt` to its two endpoints and
  marked `lab a` when its label is the letter `a` (a fact whose label is not a letter of the
  alphabet carries no `lab` mark);
* `min k |D|` **threshold elements**, marked `budget`: the threshold, capped at the number of
  facts, in unary;
* `Problem.size (D, k)` **padding elements**, carrying no relation, so that the universe is
  linearly related to the bit size of the instance.

See `Spec.NOTES.md` for the choices made.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The relation symbols of the vocabulary of graph databases over the alphabet `Fin n`. -/
inductive Rel (n : ℕ) : ℕ → Type
  /-- `node x`: `x` is a node of the database. -/
  | node : Rel n 1
  /-- `fact f`: `f` is a fact (an edge) of the database. -/
  | fact : Rel n 1
  /-- `src f u`: the fact `f` starts at the node `u`. -/
  | src : Rel n 2
  /-- `tgt f v`: the fact `f` ends at the node `v`. -/
  | tgt : Rel n 2
  /-- `lab a f`: the fact `f` is labeled by the letter `a`. -/
  | lab : Fin n → Rel n 1
  /-- `budget x`: `x` belongs to the marked set whose size is the threshold `k`. -/
  | budget : Rel n 1

/-- The vocabulary of `RES_set(L)` instances over the alphabet `Fin q.n`: unary `node`, `fact`,
`budget`, one unary `lab a` per letter `a`, and binary `src`, `tgt`. -/
def L (q : Problem.Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q.n⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

variable (q : Problem.Param)

/-- The symbol `node`. -/
abbrev rNode : (L q).Relations 1 := Rel.node
/-- The symbol `fact`. -/
abbrev rFact : (L q).Relations 1 := Rel.fact
/-- The symbol `src`. -/
abbrev rSrc : (L q).Relations 2 := Rel.src
/-- The symbol `tgt`. -/
abbrev rTgt : (L q).Relations 2 := Rel.tgt
/-- The symbol `lab a`. -/
abbrev rLab (a : Fin q.n) : (L q).Relations 1 := Rel.lab a
/-- The symbol `budget`. -/
abbrev rBudget : (L q).Relations 1 := Rel.budget

section Shorthands

variable {A : Type} [(L q).Structure A]

/-- `x` is a node. -/
def Node (x : A) : Prop := RelMap (rNode q) ![x]
/-- `f` is a fact. -/
def Fact (f : A) : Prop := RelMap (rFact q) ![f]
/-- The fact `f` starts at `u`. -/
def Src (f u : A) : Prop := RelMap (rSrc q) ![f, u]
/-- The fact `f` ends at `v`. -/
def Tgt (f v : A) : Prop := RelMap (rTgt q) ![f, v]
/-- The fact `f` is labeled by `a`. -/
def Lab (a : Fin q.n) (f : A) : Prop := RelMap (rLab q a) ![f]
/-- `x` is marked as a unit of the threshold. -/
def Budget (x : A) : Prop := RelMap (rBudget q) ![x]

/-- A walk labeled by the word `α`, starting at `u`, using only facts in `K`. -/
def WalkFrom (K : A → Prop) : A → List (Fin q.n) → Prop
  | _, [] => True
  | u, a :: α => ∃ f v, K f ∧ Lab q a f ∧ Src q f u ∧ Tgt q f v ∧ WalkFrom K v α

/-- The facts in `K` contain an `α`-walk (the empty walk always exists). -/
def HasWalk (K : A → Prop) (α : List (Fin q.n)) : Prop :=
  α = [] ∨ ∃ u, WalkFrom q K u α

/-- The facts in `K` satisfy `Q_L`: they contain an `L`-walk. -/
def Sat (K : A → Prop) : Prop :=
  ∃ α ∈ q.L, HasWalk q K α

end Shorthands

variable (A : Type) [(L q).Structure A]

/-- `RES_set(Q_L, D) ≤ k` on a structure: the structure is finite, every fact carries a letter
label, and some set `C` of facts with at most as many elements as the `budget` set leaves no
`L`-walk among the remaining facts. -/
def Holds : Prop :=
  Finite A ∧ (∀ f : A, Fact q f → ∃ a, Lab q a f) ∧
  ∃ C : Set A, (∀ f ∈ C, Fact q f) ∧ C.ncard ≤ {x : A | Budget q x}.ncard ∧
    ¬ Sat q (fun f => Fact q f ∧ f ∉ C)

/-- Well-formedness, semantically: the sorts `node`, `fact`, `budget` are pairwise disjoint;
`src` and `tgt` go from facts to nodes and are total functions on facts; `lab` marks only facts,
each fact with at most one letter; and no two facts with a letter label have the same source,
label and target. Elements of no sort are padding. -/
def WF : Prop :=
  (∀ x : A, ¬ (Node q x ∧ Fact q x)) ∧ (∀ x : A, ¬ (Node q x ∧ Budget q x)) ∧
  (∀ x : A, ¬ (Fact q x ∧ Budget q x)) ∧
  (∀ f u : A, Src q f u → Fact q f ∧ Node q u) ∧ (∀ f v : A, Tgt q f v → Fact q f ∧ Node q v) ∧
  (∀ (a : Fin q.n) (f : A), Lab q a f → Fact q f) ∧
  (∀ f : A, Fact q f → ∃ u, Src q f u) ∧ (∀ f u u' : A, Src q f u ∧ Src q f u' → u = u') ∧
  (∀ f : A, Fact q f → ∃ v, Tgt q f v) ∧ (∀ f v v' : A, Tgt q f v ∧ Tgt q f v' → v = v') ∧
  (∀ a b : Fin q.n, a ≠ b → ∀ f : A, ¬ (Lab q a f ∧ Lab q b f)) ∧
  (∀ (a : Fin q.n) (f g u v : A), Lab q a f ∧ Lab q a g ∧ Src q f u ∧ Src q g u ∧
    Tgt q f v ∧ Tgt q g v → f = g)

/-- The well-formedness sentence: the first-order sentence expressing `Spec.WF`. -/
noncomputable def wfSentence : (L q).Sentence :=
  (fo% ∀ x, ¬ ((rNode q)(x) ∧ (rFact q)(x))) ⊓
  (fo% ∀ x, ¬ ((rNode q)(x) ∧ (rBudget q)(x))) ⊓
  (fo% ∀ x, ¬ ((rFact q)(x) ∧ (rBudget q)(x))) ⊓
  (fo% ∀ f u, (rSrc q)(f, u) → (rFact q)(f) ∧ (rNode q)(u)) ⊓
  (fo% ∀ f v, (rTgt q)(f, v) → (rFact q)(f) ∧ (rNode q)(v)) ⊓
  (fo% ⋀ a, ∀ f, (rLab q a)(f) → (rFact q)(f)) ⊓
  (fo% ∀ f, (rFact q)(f) → ∃ u, (rSrc q)(f, u)) ⊓
  (fo% ∀ f u w, (rSrc q)(f, u) ∧ (rSrc q)(f, w) → u ≐ w) ⊓
  (fo% ∀ f, (rFact q)(f) → ∃ v, (rTgt q)(f, v)) ⊓
  (fo% ∀ f v w, (rTgt q)(f, v) ∧ (rTgt q)(f, w) → v ≐ w) ⊓
  (fo% ⋀ p : {p : Fin q.n × Fin q.n // p.1 ≠ p.2},
    ∀ f, ¬ ((rLab q p.1.1)(f) ∧ (rLab q p.1.2)(f))) ⊓
  (fo% ⋀ a, ∀ f g u v, (rLab q a)(f) ∧ (rLab q a)(g) ∧ (rSrc q)(f, u) ∧ (rSrc q)(g, u) ∧
    (rTgt q)(f, v) ∧ (rTgt q)(g, v) → f ≐ g)

/-- The well-formedness sentence expresses `Spec.WF`. -/
theorem realize_wfSentence : A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_iInf,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    Subtype.forall, Prod.forall, and_assoc]
  exact Iff.rfl

/-! ## Isomorphism invariance -/

section Invariance

variable {q}
variable {A B : Type} [(L q).Structure A] [(L q).Structure B] (e : A ≃[L q] B)

theorem fact_map (x : A) : Fact q (e x) ↔ Fact q x := (relMap_equiv₁ e (rFact q) x).symm

theorem budget_map (x : A) : Budget q (e x) ↔ Budget q x :=
  (relMap_equiv₁ e (rBudget q) x).symm

theorem lab_map (a : Fin q.n) (x : A) : Lab q a (e x) ↔ Lab q a x :=
  (relMap_equiv₁ e (rLab q a) x).symm

theorem src_map (f u : A) : Src q (e f) (e u) ↔ Src q f u :=
  (relMap_equiv₂ e (rSrc q) f u).symm

theorem tgt_map (f u : A) : Tgt q (e f) (e u) ↔ Tgt q f u :=
  (relMap_equiv₂ e (rTgt q) f u).symm

theorem walkFrom_map {K : A → Prop} {K' : B → Prop} (hK : ∀ a, K a ↔ K' (e a)) :
    ∀ (α : List (Fin q.n)) (u : A), WalkFrom q K u α → WalkFrom q K' (e u) α
  | [], _, _ => trivial
  | a :: α, u, ⟨f, v, hf, hl, hs, ht, hw⟩ =>
    ⟨e f, e v, (hK f).mp hf, (lab_map e a f).mpr hl, (src_map e f u).mpr hs,
      (tgt_map e f v).mpr ht, walkFrom_map hK α v hw⟩

theorem sat_map {K : A → Prop} {K' : B → Prop} (hK : ∀ a, K a ↔ K' (e a)) :
    Sat q K → Sat q K' := by
  rintro ⟨α, hα, h | ⟨u, hu⟩⟩
  · exact ⟨α, hα, Or.inl h⟩
  · exact ⟨α, hα, Or.inr ⟨e u, walkFrom_map e hK α u hu⟩⟩

theorem holds_map (e : A ≃[L q] B) : Holds q A → Holds q B := by
  rintro ⟨hfin, hlab, C, hC, hcard, hsat⟩
  refine ⟨e.toEquiv.finite_iff.mp hfin, ?_, e '' C, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, ha⟩ := hlab (e.symm f) ((fact_map e _).mp (by simpa using hf))
    exact ⟨a, by simpa using (lab_map e a _).mpr ha⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (fact_map e f).mpr (hC f hf)
  · rw [Set.ncard_image_of_injective _ e.injective,
      ← ncard_setOf_equiv e.toEquiv (fun b => (budget_map e b).symm)]
    exact hcard
  · intro hs
    apply hsat
    refine sat_map e.symm (fun b => ?_) hs
    have hmem : b ∈ e '' C ↔ e.symm b ∈ C := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro h
        exact ⟨e.symm b, h, by simp⟩
    rw [hmem, fact_map e.symm b]

end Invariance

/-- `RES_set(L)` as a decision problem on structures of `Spec.L q` (see `Spec.Holds`). -/
def problem : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_map e, holds_map e.symm⟩

/-- The well-formed structures: those satisfying `Spec.wfSentence q`. -/
noncomputable def wellFormed : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ## Structures read as databases -/

section Reading

variable {q}
variable {A : Type} [(L q).Structure A] (name : A → Option ℕ) (φ : A → ℕ × ℕ × ℕ)

/-- The hypotheses under which a structure is read as a database: each fact `f` is the
concrete fact `φ f`, its endpoints are the elements named by the endpoints of `φ f`, and its
label is the letter `(φ f).2.1` when this is a letter. -/
structure Reads : Prop where
  /-- The sources of a fact are the elements named by the source of `φ f`. -/
  src : ∀ f u, Fact q f → (Src q f u ↔ name u = some (φ f).1)
  /-- The targets of a fact are the elements named by the target of `φ f`. -/
  tgt : ∀ f v, Fact q f → (Tgt q f v ↔ name v = some (φ f).2.2)
  /-- The source of `φ f` names some element. -/
  srcEx : ∀ f, Fact q f → ∃ u, name u = some (φ f).1
  /-- The target of `φ f` names some element. -/
  tgtEx : ∀ f, Fact q f → ∃ v, name v = some (φ f).2.2
  /-- The letter labels of a fact are given by the label of `φ f`. -/
  lab : ∀ (a : Fin q.n) f, Fact q f → (Lab q a f ↔ (φ f).2.1 = a.1)

variable {name φ}

theorem walkFrom_iff (hr : Reads (q := q) name φ) {K : A → Prop} (hK : ∀ f, K f → Fact q f)
    {D : Problem.Database} (hD : ∀ t, t ∈ D ↔ ∃ f, K f ∧ φ f = t) :
    ∀ (α : List (Fin q.n)) (u : A) (x : ℕ), name u = some x →
      (WalkFrom q K u α ↔ Problem.HasWalkFrom D x (α.map Fin.val))
  | [], u, x, _ => by simp [WalkFrom, Problem.HasWalkFrom]
  | a :: α, u, x, hu => by
    simp only [WalkFrom, List.map_cons, Problem.HasWalkFrom]
    constructor
    · rintro ⟨f, v, hf, hl, hs, ht, hw⟩
      have hF := hK f hf
      have h1 := (hr.src f u hF).mp hs
      rw [hu, Option.some.injEq] at h1
      have h2 := (hr.lab a f hF).mp hl
      have h3 := (hr.tgt f v hF).mp ht
      refine ⟨(φ f).2.2, (hD _).mpr ⟨f, hf, Prod.ext h1.symm (Prod.ext h2 rfl)⟩,
        (walkFrom_iff hr hK hD α v _ h3).mp hw⟩
    · rintro ⟨y, hy, hw⟩
      obtain ⟨f, hf, hφ⟩ := (hD _).mp hy
      have hF := hK f hf
      obtain ⟨v, hv⟩ := hr.tgtEx f hF
      rw [hφ] at hv
      refine ⟨f, v, hf, (hr.lab a f hF).mpr (by rw [hφ]), (hr.src f u hF).mpr (by rw [hu, hφ]),
        (hr.tgt f v hF).mpr (by rw [hφ]; exact hv), (walkFrom_iff hr hK hD α v y hv).mpr hw⟩

theorem sat_iff (hr : Reads (q := q) name φ) {K : A → Prop} (hK : ∀ f, K f → Fact q f)
    {D : Problem.Database} (hD : ∀ t, t ∈ D ↔ ∃ f, K f ∧ φ f = t) :
    Sat q K ↔ Problem.Satisfies q.L D := by
  unfold Sat Problem.Satisfies Problem.HasWalk
  refine exists_congr fun α => and_congr_right fun _ => ?_
  cases α with
  | nil => simp [HasWalk, Problem.HasWalkFrom]
  | cons a β =>
    simp only [HasWalk, reduceCtorEq, false_or]
    constructor
    · rintro ⟨u, hw⟩
      obtain ⟨f, v, hf, -, hs, -, -⟩ := id hw
      have h1 := (hr.src f u (hK f hf)).mp hs
      exact ⟨_, (walkFrom_iff hr hK hD _ u _ h1).mp hw⟩
    · rintro ⟨x, hw⟩
      obtain ⟨y, hy, -⟩ := id hw
      obtain ⟨f, hf, hφ⟩ := (hD _).mp hy
      obtain ⟨u, hu⟩ := hr.srcEx f (hK f hf)
      rw [hφ] at hu
      exact ⟨u, (walkFrom_iff hr hK hD _ u x hu).mpr hw⟩

/-- A structure read as the database `db`, with threshold `k`, is a yes-instance exactly when
`(db, k)` is. -/
theorem isYes_iff_holds [Finite A] (hr : Reads (q := q) name φ) (db : Problem.Database) (k : ℕ)
    (hinj : ∀ f g, Fact q f → Fact q g → (φ f).2.1 < q.n → φ f = φ g → f = g)
    (hdb : ∀ t, t ∈ db ↔ ∃ f, Fact q f ∧ φ f = t)
    (hk : ∀ m ≤ db.card, (m ≤ {x : A | Budget q x}.ncard ↔ m ≤ k)) :
    Problem.IsYes q ⟨db, k⟩ ↔ Holds q A := by
  classical
  by_cases hbad : ∃ f, Fact q f ∧ ¬ (φ f).2.1 < q.n
  · obtain ⟨f, hf, hn⟩ := hbad
    refine iff_of_false (fun h => hn (h.1 _ ((hdb _).mpr ⟨f, hf, rfl⟩))) ?_
    rintro ⟨-, hlab, -⟩
    obtain ⟨a, ha⟩ := hlab f hf
    exact hn ((hr.lab a f hf).mp ha ▸ a.2)
  push Not at hbad
  have hlabs : ∀ t ∈ db, t.2.1 < q.n := by
    intro t ht
    obtain ⟨f, hf, rfl⟩ := (hdb t).mp ht
    exact hbad f hf
  have hlab : ∀ f : A, Fact q f → ∃ a, Lab q a f :=
    fun f hf => ⟨⟨_, hbad f hf⟩, (hr.lab _ f hf).mpr rfl⟩
  have hinjOn : ∀ C : Set A, (∀ f ∈ C, Fact q f) → Set.InjOn φ C :=
    fun C hC f hf g hg h => hinj f g (hC f hf) (hC g hg) (hbad f (hC f hf)) h
  simp only [Problem.IsYes, Holds]
  refine ⟨fun ⟨_, D', hsub, hcard, hsat⟩ => ?_, fun ⟨_, _, C, hC, hcard, hsat⟩ => ?_⟩
  · refine ⟨inferInstance, hlab, {f | Fact q f ∧ φ f ∈ D'}, fun f hf => hf.1, ?_, ?_⟩
    · have himg : φ '' {f | Fact q f ∧ φ f ∈ D'} = ↑D' := by
        ext t
        constructor
        · rintro ⟨f, ⟨-, hf⟩, rfl⟩
          exact hf
        · intro ht
          obtain ⟨f, hf, rfl⟩ := (hdb t).mp (hsub ht)
          exact ⟨f, ⟨hf, ht⟩, rfl⟩
      rw [← (hinjOn {f | Fact q f ∧ φ f ∈ D'} fun f hf => hf.1).ncard_image, himg, Set.ncard_coe_finset,
        hk _ (Finset.card_le_card hsub)]
      exact hcard
    · rw [sat_iff hr (fun f hf => hf.1) (D := db \ D')]
      · exact hsat
      · intro t
        rw [Finset.mem_sdiff]
        constructor
        · rintro ⟨ht, htD⟩
          obtain ⟨f, hf, rfl⟩ := (hdb t).mp ht
          exact ⟨f, ⟨hf, fun h => htD h.2⟩, rfl⟩
        · rintro ⟨f, ⟨hf, hfC⟩, rfl⟩
          exact ⟨(hdb _).mpr ⟨f, hf, rfl⟩, fun h => hfC ⟨hf, h⟩⟩
  · refine ⟨hlabs, db.filter (fun t => ∃ g ∈ C, φ g = t), Finset.filter_subset _ _, ?_, ?_⟩
    · have himg : (↑(db.filter (fun t => ∃ g ∈ C, φ g = t)) : Set (ℕ × ℕ × ℕ)) = φ '' C := by
        ext t
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · exact fun h => h.2
        · rintro ⟨g, hg, rfl⟩
          exact ⟨(hdb _).mpr ⟨g, hC g hg, rfl⟩, g, hg, rfl⟩
      have hc : (db.filter (fun t => ∃ g ∈ C, φ g = t)).card = C.ncard := by
        rw [← Set.ncard_coe_finset, himg, (hinjOn C hC).ncard_image]
      rw [← hk _ (Finset.card_le_card (Finset.filter_subset _ _)), hc]
      exact hcard
    · rw [← sat_iff hr (fun f hf => hf.1) (K := fun f => Fact q f ∧ f ∉ C)]
      · exact hsat
      · intro t
        rw [Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨ht, htC⟩
          obtain ⟨f, hf, rfl⟩ := (hdb t).mp ht
          exact ⟨f, ⟨hf, fun h => htC ⟨ht, f, h, rfl⟩⟩, rfl⟩
        · rintro ⟨f, ⟨hf, hfC⟩, rfl⟩
          refine ⟨(hdb _).mpr ⟨f, hf, rfl⟩, ?_⟩
          rintro ⟨-, g, hg, hgf⟩
          exact hfC (hinj g f (hC g hg) hf (hgf ▸ hbad f hf) hgf ▸ hg)

end Reading

/-! ## The encoding -/

/-- The nodes of a database: the endpoints of its facts. -/
def nodes (I : Problem.Instance) : Finset ℕ := I.db.image (·.1) ∪ I.db.image (·.2.2)

/-- The threshold capped at the number of facts. -/
def cap (I : Problem.Instance) : ℕ := min I.k I.db.card

/-- The universe of the encoding of an instance: its nodes, its facts, `cap I` threshold
elements, and `Problem.size I` padding elements. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {v // v ∈ nodes I} ⊕ ({t // t ∈ I.db} ⊕ (Fin (cap I) ⊕ Fin (Problem.size I)))

/-- The encoder: the relations of the encoded structure, as computations. -/
def encRel (I : Problem.Instance) : {m : ℕ} → Rel q.n m → (Fin m → Univ I) → Bool
  | _, .node, x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .fact, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .src, x => match x 0, x 1 with
    | .inr (.inl t), .inl v => decide (t.1.1 = v.1)
    | _, _ => false
  | _, .tgt, x => match x 0, x 1 with
    | .inr (.inl t), .inl v => decide (t.1.2.2 = v.1)
    | _, _ => false
  | _, .lab a, x => match x 0 with
    | .inr (.inl t) => decide (t.1.2.1 = a.1)
    | _ => false
  | _, .budget, x => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false

theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (nodes I).card + I.db.card + cap I + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, add_assoc]

theorem card_db_le_size (I : Problem.Instance) : I.db.card ≤ Problem.size I := by
  unfold Problem.size
  have : I.db.card ≤ ∑ f ∈ I.db,
      (1 + Problem.bitLength f.1 + Problem.bitLength f.2.1 + Problem.bitLength f.2.2) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => by omega
  omega

theorem card_nodes_le (I : Problem.Instance) : (nodes I).card ≤ 2 * I.db.card := by
  unfold nodes
  have h1 := Finset.card_union_le (I.db.image (·.1)) (I.db.image (·.2.2))
  have h2 : (I.db.image (·.1)).card ≤ I.db.card := Finset.card_image_le
  have h3 : (I.db.image (·.2.2)).card ≤ I.db.card := Finset.card_image_le
  omega

/-- The encoding of `RES_set(L)` instances (see the module docstring), with the declared size
`Problem.size`. -/
def encoding : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel q I R x
  card_le := Encoding.linear_bound (c := 5) fun I => by
    rw [card_univ]
    have := card_db_le_size I
    have := card_nodes_le I
    have : cap I ≤ I.db.card := min_le_right _ _
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size : (encoding q).size = Problem.size := rfl

section Faithful

variable {q} {I : Problem.Instance}

theorem encRel_node (x : Univ I) : encRel q I Rel.node ![x] = true ↔ ∃ v, x = .inl v := by
  rcases x with v | t | i | p <;> simp [encRel]

theorem encRel_fact (x : Univ I) :
    encRel q I Rel.fact ![x] = true ↔ ∃ t, x = .inr (.inl t) := by
  rcases x with v | t | i | p <;> simp [encRel]

theorem encRel_budget (x : Univ I) :
    encRel q I Rel.budget ![x] = true ↔ ∃ i, x = .inr (.inr (.inl i)) := by
  rcases x with v | t | i | p <;> simp [encRel]

theorem encRel_src (x u : Univ I) : encRel q I Rel.src ![x, u] = true ↔
    ∃ t v, x = .inr (.inl t) ∧ u = .inl v ∧ v.1 = t.1.1 := by
  rcases x with v | t | i | p <;> rcases u with v' | t' | i' | p' <;> simp [encRel, eq_comm]

theorem encRel_tgt (x u : Univ I) : encRel q I Rel.tgt ![x, u] = true ↔
    ∃ t v, x = .inr (.inl t) ∧ u = .inl v ∧ v.1 = t.1.2.2 := by
  rcases x with v | t | i | p <;> rcases u with v' | t' | i' | p' <;> simp [encRel, eq_comm]

theorem encRel_lab (a : Fin q.n) (x : Univ I) : encRel q I (Rel.lab a) ![x] = true ↔
    ∃ t, x = .inr (.inl t) ∧ t.1.2.1 = a.1 := by
  rcases x with v | t | i | p <;> simp [encRel]

theorem enc_node (x : (encoding q).Univ I) : Node q x ↔ ∃ v, (x : Univ I) = .inl v :=
  encRel_node (q := q) x

theorem enc_fact (x : (encoding q).Univ I) : Fact q x ↔ ∃ t, (x : Univ I) = .inr (.inl t) :=
  encRel_fact (q := q) x

theorem enc_budget (x : (encoding q).Univ I) :
    Budget q x ↔ ∃ i, (x : Univ I) = .inr (.inr (.inl i)) :=
  encRel_budget (q := q) x

theorem enc_src (x u : (encoding q).Univ I) : Src q x u ↔
    ∃ t v, (x : Univ I) = .inr (.inl t) ∧ (u : Univ I) = .inl v ∧ v.1 = t.1.1 :=
  encRel_src (q := q) x u

theorem enc_tgt (x u : (encoding q).Univ I) : Tgt q x u ↔
    ∃ t v, (x : Univ I) = .inr (.inl t) ∧ (u : Univ I) = .inl v ∧ v.1 = t.1.2.2 :=
  encRel_tgt (q := q) x u

theorem enc_lab (a : Fin q.n) (x : (encoding q).Univ I) : Lab q a x ↔
    ∃ t, (x : Univ I) = .inr (.inl t) ∧ t.1.2.1 = a.1 :=
  encRel_lab a x

theorem src_mem_nodes (t : {t // t ∈ I.db}) : t.1.1 ∈ nodes I :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ t.2)

theorem tgt_mem_nodes (t : {t // t ∈ I.db}) : t.1.2.2 ∈ nodes I :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ t.2)

theorem enc_wf : WF q ((encoding q).Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2⟩
    obtain ⟨v, h1⟩ := (enc_node x).mp h1
    obtain ⟨t, h2⟩ := (enc_fact x).mp h2
    exact Sum.inl_ne_inr (h1.symm.trans h2)
  · rintro x ⟨h1, h2⟩
    obtain ⟨v, h1⟩ := (enc_node x).mp h1
    obtain ⟨t, h2⟩ := (enc_budget x).mp h2
    exact Sum.inl_ne_inr (h1.symm.trans h2)
  · rintro x ⟨h1, h2⟩
    obtain ⟨v, h1⟩ := (enc_fact x).mp h1
    obtain ⟨t, h2⟩ := (enc_budget x).mp h2
    exact Sum.inl_ne_inr (Sum.inr_injective (h1.symm.trans h2))
  · intro f u h
    obtain ⟨t, v, h1, h2, -⟩ := (enc_src f u).mp h
    exact ⟨(enc_fact f).mpr ⟨t, h1⟩, (enc_node u).mpr ⟨v, h2⟩⟩
  · intro f u h
    obtain ⟨t, v, h1, h2, -⟩ := (enc_tgt f u).mp h
    exact ⟨(enc_fact f).mpr ⟨t, h1⟩, (enc_node u).mpr ⟨v, h2⟩⟩
  · intro a f h
    obtain ⟨t, h1, -⟩ := (enc_lab a f).mp h
    exact (enc_fact f).mpr ⟨t, h1⟩
  · intro f h
    obtain ⟨t, h1⟩ := (enc_fact f).mp h
    exact ⟨(Sum.inl ⟨t.1.1, src_mem_nodes t⟩ : Univ I), (enc_src _ _).mpr ⟨t, _, h1, rfl, rfl⟩⟩
  · rintro f u u' ⟨h, h'⟩
    obtain ⟨t, v, h1, h2, h3⟩ := (enc_src f u).mp h
    obtain ⟨t', v', h1', h2', h3'⟩ := (enc_src f u').mp h'
    have ht : t = t' := Sum.inl_injective (Sum.inr_injective (h1.symm.trans h1'))
    subst ht
    have hv : v = v' := Subtype.ext (h3.trans h3'.symm)
    subst hv
    exact h2.trans h2'.symm
  · intro f h
    obtain ⟨t, h1⟩ := (enc_fact f).mp h
    exact ⟨(Sum.inl ⟨t.1.2.2, tgt_mem_nodes t⟩ : Univ I), (enc_tgt _ _).mpr ⟨t, _, h1, rfl, rfl⟩⟩
  · rintro f u u' ⟨h, h'⟩
    obtain ⟨t, v, h1, h2, h3⟩ := (enc_tgt f u).mp h
    obtain ⟨t', v', h1', h2', h3'⟩ := (enc_tgt f u').mp h'
    have ht : t = t' := Sum.inl_injective (Sum.inr_injective (h1.symm.trans h1'))
    subst ht
    have hv : v = v' := Subtype.ext (h3.trans h3'.symm)
    subst hv
    exact h2.trans h2'.symm
  · rintro a b hab f ⟨ha, hb⟩
    obtain ⟨t, h1, h2⟩ := (enc_lab a f).mp ha
    obtain ⟨t', h1', h2'⟩ := (enc_lab b f).mp hb
    have ht : t = t' := Sum.inl_injective (Sum.inr_injective (h1.symm.trans h1'))
    subst ht
    exact hab (Fin.ext (h2.symm.trans h2'))
  · rintro a f g u v ⟨hfa, hga, hfu, hgu, hfv, hgv⟩
    obtain ⟨t1, hf, hl1⟩ := (enc_lab a f).mp hfa
    obtain ⟨t2, hg, hl2⟩ := (enc_lab a g).mp hga
    obtain ⟨t3, v3, hf3, hu3, hs3⟩ := (enc_src f u).mp hfu
    obtain ⟨t4, v4, hg4, hu4, hs4⟩ := (enc_src g u).mp hgu
    obtain ⟨t5, v5, hf5, hv5, hs5⟩ := (enc_tgt f v).mp hfv
    obtain ⟨t6, v6, hg6, hv6, hs6⟩ := (enc_tgt g v).mp hgv
    have e3 : t1 = t3 := Sum.inl_injective (Sum.inr_injective (hf.symm.trans hf3))
    have e4 : t2 = t4 := Sum.inl_injective (Sum.inr_injective (hg.symm.trans hg4))
    have e5 : t1 = t5 := Sum.inl_injective (Sum.inr_injective (hf.symm.trans hf5))
    have e6 : t2 = t6 := Sum.inl_injective (Sum.inr_injective (hg.symm.trans hg6))
    have e34 : v3 = v4 := Sum.inl_injective (hu3.symm.trans hu4)
    have e56 : v5 = v6 := Sum.inl_injective (hv5.symm.trans hv6)
    subst e3 e4 e5 e6 e34 e56
    have ht : t1 = t2 := Subtype.ext (Prod.ext (hs3.symm.trans hs4)
      (Prod.ext (hl1.trans hl2.symm) (hs5.symm.trans hs6)))
    subst ht
    exact hf.trans hg.symm

/-- The name of an element of the encoded universe: the node it represents, if any. -/
def encName : Univ I → Option ℕ
  | .inl v => some v.1
  | _ => none

/-- The concrete fact represented by an element of the encoded universe (a default value for
elements that are not facts). -/
def encFact : Univ I → ℕ × ℕ × ℕ
  | .inr (.inl t) => t.1
  | _ => (0, 0, 0)

theorem encRel_src_fact (t : {t // t ∈ I.db}) (u : Univ I) :
    encRel q I Rel.src ![.inr (.inl t), u] = true ↔ encName u = some t.1.1 := by
  rcases u with v | t' | i | p <;> simp [encRel, encName, eq_comm]

theorem encRel_tgt_fact (t : {t // t ∈ I.db}) (u : Univ I) :
    encRel q I Rel.tgt ![.inr (.inl t), u] = true ↔ encName u = some t.1.2.2 := by
  rcases u with v | t' | i | p <;> simp [encRel, encName, eq_comm]

theorem encRel_lab_fact (a : Fin q.n) (t : {t // t ∈ I.db}) :
    encRel q I (Rel.lab a) ![.inr (.inl t)] = true ↔ t.1.2.1 = a.1 := by
  simp [encRel]

theorem enc_reads :
    Reads (q := q) (A := (encoding q).Univ I) (fun x => encName x) (fun x => encFact x) where
  src := by
    intro f u hf
    obtain ⟨t, ht⟩ := (enc_fact f).mp hf
    subst ht
    exact encRel_src_fact (q := q) t u
  tgt := by
    intro f u hf
    obtain ⟨t, ht⟩ := (enc_fact f).mp hf
    subst ht
    exact encRel_tgt_fact (q := q) t u
  srcEx := by
    intro f hf
    obtain ⟨t, ht⟩ := (enc_fact f).mp hf
    subst ht
    exact ⟨(Sum.inl ⟨t.1.1, src_mem_nodes t⟩ : Univ I), rfl⟩
  tgtEx := by
    intro f hf
    obtain ⟨t, ht⟩ := (enc_fact f).mp hf
    subst ht
    exact ⟨(Sum.inl ⟨t.1.2.2, tgt_mem_nodes t⟩ : Univ I), rfl⟩
  lab := by
    intro a f hf
    obtain ⟨t, ht⟩ := (enc_fact f).mp hf
    subst ht
    exact encRel_lab_fact a t

theorem enc_inj (f g : (encoding q).Univ I) (hf : Fact q f) (hg : Fact q g)
    (h : encFact (I := I) f = encFact g) : f = g := by
  obtain ⟨t, ht⟩ := (enc_fact f).mp hf
  obtain ⟨t', ht'⟩ := (enc_fact g).mp hg
  subst ht ht'
  have : t = t' := Subtype.ext h
  subst this
  rfl

theorem enc_db (t : ℕ × ℕ × ℕ) :
    t ∈ I.db ↔ ∃ f : (encoding q).Univ I, Fact q f ∧ encFact f = t := by
  constructor
  · intro h
    exact ⟨(Sum.inr (Sum.inl ⟨t, h⟩) : Univ I), (enc_fact _).mpr ⟨_, rfl⟩, rfl⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨t', ht'⟩ := (enc_fact f).mp hf
    subst ht' h
    exact t'.2

/-- The threshold elements of the encoded universe. -/
def budgetElt (i : Fin (cap I)) : (encoding q).Univ I := Sum.inr (Sum.inr (Sum.inl i))

theorem enc_budget_ncard : {x : (encoding q).Univ I | Budget q x}.ncard = cap I := by
  have : {x : (encoding q).Univ I | Budget q x} = Set.range (budgetElt (q := q)) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_range, enc_budget]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  have hinj : Function.Injective (budgetElt (q := q) (I := I)) :=
    fun i j h => Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
  rw [this, Set.ncard_range_of_injective hinj]
  simp

end Faithful

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance. -/
theorem faithful : (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  rintro ⟨db, k⟩
  change _ ↔ ((encoding q).Univ ⟨db, k⟩ ⊨ wfSentence q) ∧ Holds q ((encoding q).Univ ⟨db, k⟩)
  rw [realize_wfSentence]
  refine (isYes_iff_holds enc_reads db k (fun f g hf hg _ h => enc_inj f g hf hg h) (enc_db (I := ⟨db, k⟩))
    fun m hm => ?_).trans ⟨fun h => ⟨enc_wf, h⟩, And.right⟩
  rw [enc_budget_ncard]
  change m ≤ min k db.card ↔ m ≤ k
  omega


/-! ## The decoding -/

section Decoding

variable {q} (S : FinPresentation (L q))

instance decRelMap {m : ℕ} (R : (L q).Relations m) (x : Fin m → Fin S.card) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

instance decWF : Decidable (WF q (Fin S.card)) := by
  unfold WF Node Fact Src Tgt Lab Budget
  infer_instance

/-- The source of a fact `f`: the index of the first element `u` with `src f u` (`0` if there
is none). -/
def decSrc (f : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun u => S.relBool (rSrc q) ![f, u]) with
  | some u => u.1
  | none => 0

/-- The target of a fact `f`: the index of the first element `v` with `tgt f v` (`0` if there
is none). -/
def decTgt (f : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun v => S.relBool (rTgt q) ![f, v]) with
  | some v => v.1
  | none => 0

/-- The label of a fact `f`: the first letter `a` with `lab a f`, or `n` (a label outside the
alphabet) if there is none. -/
def decLab (f : Fin S.card) : ℕ :=
  match (List.finRange q.n).find? (fun a => S.relBool (rLab q a) ![f]) with
  | some a => a.1
  | none => q.n

/-- The concrete fact read off an element: source, label, target. -/
def decFact (f : Fin S.card) : ℕ × ℕ × ℕ := (decSrc S f, decLab S f, decTgt S f)

/-- The decoded database: the facts read off the elements marked `fact`. -/
def decDb : Problem.Database :=
  (Finset.univ.filter (fun f => S.relBool (rFact q) ![f] = true)).image (decFact S)

/-- The decoded threshold: the number of elements marked `budget`. -/
def decK : ℕ := (Finset.univ.filter (fun x => S.relBool (rBudget q) ![x] = true)).card

/-- The decoder: `none` unless the presented structure is well-formed; otherwise the database
of the facts read off the `fact` elements (nodes named by their indices), with the number of
`budget` elements as threshold. -/
def decode : Option Problem.Instance :=
  if WF q (Fin S.card) then some ⟨decDb S, decK S⟩ else none

variable {S}

theorem decSrc_spec (hwf : WF q (Fin S.card)) (f : Fin S.card) (hf : Fact q f) :
    ∃ u, Src q f u ∧ decSrc S f = u.1 := by
  unfold decSrc
  split
  · next u h =>
    have hp := List.find?_some h
    exact ⟨u, hp, rfl⟩
  · next h =>
    obtain ⟨u, hu⟩ := hwf.2.2.2.2.2.2.1 f hf
    have hp : ¬ S.relBool (rSrc q) ![f, u] = true := List.find?_eq_none.mp h u (List.mem_finRange u)
    exact absurd hu hp

theorem decTgt_spec (hwf : WF q (Fin S.card)) (f : Fin S.card) (hf : Fact q f) :
    ∃ v, Tgt q f v ∧ decTgt S f = v.1 := by
  unfold decTgt
  split
  · next v h =>
    have hp := List.find?_some h
    exact ⟨v, hp, rfl⟩
  · next h =>
    obtain ⟨v, hv⟩ := hwf.2.2.2.2.2.2.2.2.1 f hf
    have hp : ¬ S.relBool (rTgt q) ![f, v] = true := List.find?_eq_none.mp h v (List.mem_finRange v)
    exact absurd hv hp

theorem decLab_spec (f : Fin S.card) :
    (∃ b, Lab q b f ∧ decLab S f = b.1) ∨ ((∀ b, ¬ Lab q b f) ∧ decLab S f = q.n) := by
  unfold decLab
  split
  · next b h =>
    have hp := List.find?_some h
    exact Or.inl ⟨b, hp, rfl⟩
  · next h =>
    refine Or.inr ⟨fun b hb => ?_, rfl⟩
    have hp : ¬ S.relBool (rLab q b) ![f] = true := List.find?_eq_none.mp h b (List.mem_finRange b)
    exact absurd hb hp

theorem dec_reads (hwf : WF q (Fin S.card)) :
    Reads (q := q) (A := Fin S.card) (fun u => some u.1) (decFact S) where
  src := by
    intro f u hf
    obtain ⟨w, hw, hd⟩ := decSrc_spec hwf f hf
    simp only [decFact, hd, Option.some.injEq]
    exact ⟨fun h => congrArg Fin.val (hwf.2.2.2.2.2.2.2.1 f u w ⟨h, hw⟩),
      fun h => (Fin.ext h : u = w) ▸ hw⟩
  tgt := by
    intro f u hf
    obtain ⟨w, hw, hd⟩ := decTgt_spec hwf f hf
    simp only [decFact, hd, Option.some.injEq]
    exact ⟨fun h => congrArg Fin.val (hwf.2.2.2.2.2.2.2.2.2.1 f u w ⟨h, hw⟩),
      fun h => (Fin.ext h : u = w) ▸ hw⟩
  srcEx := by
    intro f hf
    obtain ⟨w, -, hd⟩ := decSrc_spec hwf f hf
    exact ⟨w, by simp [decFact, hd]⟩
  tgtEx := by
    intro f hf
    obtain ⟨w, -, hd⟩ := decTgt_spec hwf f hf
    exact ⟨w, by simp [decFact, hd]⟩
  lab := by
    intro a f _
    simp only [decFact]
    rcases decLab_spec f with ⟨b, hb, hd⟩ | ⟨hn, hd⟩
    · rw [hd]
      constructor
      · intro ha
        by_contra hab
        exact hwf.2.2.2.2.2.2.2.2.2.2.1 b a (fun h => hab (congrArg Fin.val h)) f ⟨hb, ha⟩
      · intro h
        exact (Fin.ext h : b = a) ▸ hb
    · rw [hd]
      exact iff_of_false (hn a) (fun h => by have := a.2; omega)

theorem dec_inj (hwf : WF q (Fin S.card)) (f g : Fin S.card) (hf : Fact q f) (hg : Fact q g)
    (hn : (decFact S f).2.1 < q.n) (h : decFact S f = decFact S g) : f = g := by
  have hr := dec_reads hwf
  obtain ⟨u, hu, hdu⟩ := decSrc_spec hwf f hf
  obtain ⟨u', hu', hdu'⟩ := decSrc_spec hwf g hg
  obtain ⟨v, hv, hdv⟩ := decTgt_spec hwf f hf
  obtain ⟨v', hv', hdv'⟩ := decTgt_spec hwf g hg
  simp only [decFact, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have huu : u = u' := Fin.ext (hdu.symm.trans (h1.trans hdu'))
  have hvv : v = v' := Fin.ext (hdv.symm.trans (h3.trans hdv'))
  subst huu hvv
  have hfa := (hr.lab ⟨_, hn⟩ f hf).mpr rfl
  have hga := (hr.lab ⟨_, hn⟩ g hg).mpr (by simp only [decFact]; exact h2.symm)
  exact hwf.2.2.2.2.2.2.2.2.2.2.2 _ f g u v ⟨hfa, hga, hu, hu', hv, hv'⟩

theorem dec_db (t : ℕ × ℕ × ℕ) :
    t ∈ decDb S ↔ ∃ f : Fin S.card, Fact q f ∧ decFact S f = t := by
  simp only [decDb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem dec_budget_ncard : {x : Fin S.card | Budget q x}.ncard = decK S := by
  rw [decK, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi with hwf
  · obtain rfl := Option.some.inj hi
    exact isYes_iff_holds (dec_reads hwf) _ _ (dec_inj hwf) dec_db
      (fun m _ => by rw [dec_budget_ncard])
  · exact absurd hi (by simp)

theorem decode_total (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have hwf : WF q (Fin S.card) := (realize_wfSentence q _).mp hW
  simp [decode, hwf]

end Decoding

/-- The decoding of well-formed structures into `RES_set(L)` instances. -/
def decoding : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := fun _ i hi => decode_sound i hi
  total := fun _ _ hW => decode_total hW

end Spec

/-- Proposition 5.7, hardness part: for every language `L` with a neutral letter such that
`reduce(L)` is not local, `RES_set(L)` is NP-hard on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
