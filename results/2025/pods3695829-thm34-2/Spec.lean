import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.LogSpace

/-!
# WhyMinimal_PT[Q] for linear Datalog queries, on finite structures

Statement of Theorem 3.4, item 2, of Calautti, Livshits, Pieris and Schneider
(PODS 2024): for each class `PT ∈ {ALL, NR, UN}` of proof trees,
`WhyMinimal_PT[LDat]` is NL-complete in data complexity.

For a value `q` of the fixed part (the class `PT` and the linear Datalog query
`Q = (Σ, R)`), an instance `(D, t̄, D')` is a finite structure over the
vocabulary `Spec.L q`:

* the constants of the instance are elements of the universe;
* for each extensional predicate `P ∈ edb(Σ)` there is a relation symbol
  `db P` of arity `ar(P)`, holding the facts of `D` over `P`, and a relation
  symbol `cand P`, holding the facts of `D'` over `P`;
* for each position `i < ar(R)` a unary relation symbol `tup i` marks the
  `i`-th constant of `t̄`;
* the binary digits of each constant are elements as well, linked to their
  constant by `digit`, ordered by `digitSucc` and marked by `digitOne` when
  they are `1`;
* a unary relation symbol `junk` marks the elements standing for data that
  the vocabulary cannot represent (a fact over a predicate outside `edb(Σ)` or
  with the wrong number of arguments, or a tuple of the wrong length).

The question asked of a structure (`Spec.problem`) is stated with proof trees
whose labels are atoms over the universe of the structure (`Spec.Gen`),
mirroring `Problem.LabeledTree` with the constants replaced by an arbitrary
type; it reads only the symbols `db`, `cand` and `tup`. A structure is
well-formed (`Spec.wfSentence`) when no element is `junk` and each symbol
`tup i` marks exactly one element. The encoder (`Spec.encoding`) and the
decoder (`Spec.decoding`) are computable.
-/

namespace Spec

open Problem

/-! ## Proof trees over an arbitrary type of constants -/

namespace Gen

variable {τ τ' τ'' : Type}

/-- Renaming the constants of an atom along a function. -/
def renameAtom (f : τ → τ') (a : Atom τ) : Atom τ' :=
  ⟨a.pred, a.args.map f⟩

/-- Instantiation of a constant-free atom by a partial assignment of the
variables: the atom over `Option τ` in which every variable `x` is replaced by
`h x` (`none` when `h` is undefined on `x`). -/
def substP (h : Var → Option τ) (a : Atom Var) : Atom (Option τ) :=
  ⟨a.pred, a.args.map h⟩

/-- The active domain of a set of atoms. -/
def gdom (D : Set (Atom τ)) : Set τ :=
  {c | ∃ f ∈ D, c ∈ f.args}

/-- `base(D, Σ)` for a set of atoms `D` over `τ`. -/
def gbase (D : Set (Atom τ)) (prog : Program) : Set (Atom τ) :=
  {f | f.pred ∈ sch prog ∧ f.WellFormed ∧ ∀ c ∈ f.args, c ∈ gdom D}

/-- A set of atoms is over a set of predicates `S` if each of its atoms is a
well-formed atom over a predicate of `S`. -/
def GDatabaseOver (D : Set (Atom τ)) (S : Set Pred) : Prop :=
  ∀ f ∈ D, f.pred ∈ S ∧ f.WellFormed

/-- A finite labeled rooted tree whose labels are atoms over `τ` (as
`Problem.LabeledTree`, which is the case `τ = ℕ`). -/
structure GTree (τ : Type) where
  /-- The number of nodes. -/
  size : ℕ
  /-- The root. -/
  root : Fin size
  /-- The parent of each node (`none` for the root). -/
  parent : Fin size → Option (Fin size)
  /-- The label of each node. -/
  label : Fin size → Atom τ

namespace GTree

variable (T : GTree τ)

/-- `Edge u w` iff `w` is a child of `u`. -/
def Edge (u w : Fin T.size) : Prop :=
  T.parent w = some u

/-- The parent function describes a rooted tree with root `T.root`. -/
def IsTree : Prop :=
  T.parent T.root = none ∧ (∀ v, T.parent v = none → v = T.root) ∧
    ∃ rank : Fin T.size → ℕ, ∀ v p, T.parent v = some p → rank p < rank v

/-- A node is a leaf if it has no child. -/
def IsLeaf (v : Fin T.size) : Prop :=
  ∀ u, ¬ T.Edge v u

/-- The set of atoms labeling the leaves. -/
def support : Set (Atom τ) :=
  {f | ∃ v, T.IsLeaf v ∧ T.label v = f}

/-- The nodes of the subtree rooted at `v`. -/
def InSubtree (v w : Fin T.size) : Prop :=
  Relation.ReflTransGen T.Edge v w

/-- The subtrees rooted at `v` and `u` are isomorphic. -/
def SubtreeIso (v u : Fin T.size) : Prop :=
  ∃ e : {w // T.InSubtree v w} ≃ {w // T.InSubtree u w},
    (∀ w, T.label (e w).1 = T.label w.1) ∧
      ∀ a b, T.Edge a.1 b.1 ↔ T.Edge (e a).1 (e b).1

/-- Definition 2.1: `T` is a proof tree of `α` w.r.t. the set of atoms `D` and
the program `Σ`. In condition (3), the assignment `h` of the variables of the
rule is partial (`Var → Option τ`): it must be defined on every variable of
the rule, and is unconstrained elsewhere. -/
def IsProofTree (prog : Program) (D : Set (Atom τ)) (α : Atom τ) : Prop :=
  T.IsTree ∧
  (∀ v, T.label v ∈ gbase D prog) ∧
  T.label T.root = α ∧
  (∀ v, T.IsLeaf v → T.label v ∈ D) ∧
  (∀ v, (∃ u, T.Edge v u) →
    ∃ σ ∈ prog, ∃ h : Var → Option τ,
      ∃ e : Fin σ.body.length ≃ {u // T.Edge v u},
        renameAtom some (T.label v) = substP h σ.head ∧
          ∀ i, renameAtom some (T.label (e i).1) = substP h (σ.body.get i))

/-- Definition 2.3: non-recursive trees. -/
def NonRecursive : Prop :=
  ∀ v u, Relation.TransGen T.Edge v u → T.label v ≠ T.label u

/-- Definition 2.5: unambiguous trees. -/
def Unambiguous : Prop :=
  ∀ v u, T.label v = T.label u → T.SubtreeIso v u

/-- Renaming the labels of a tree along a function. -/
def rename (f : τ → τ') : GTree τ' :=
  ⟨T.size, T.root, T.parent, fun v => renameAtom f (T.label v)⟩

end GTree

/-- Membership of a tree in the class of proof trees given by the case. -/
def Mem : Case → GTree τ → Prop
  | .ALL, _ => True
  | .NR, T => T.NonRecursive
  | .UN, T => T.Unambiguous

/-- A proof tree `T` of `α` is `PT`-minimal. -/
def IsMinimal (pt : Case) (prog : Program) (D : Set (Atom τ)) (α : Atom τ)
    (T : GTree τ) : Prop :=
  ¬ ∃ T' : GTree τ, T'.IsProofTree prog D α ∧ Mem pt T' ∧ T'.support ⊂ T.support

/-- Definition 3.3: `D' ∈ whymin_PT(t̄, D, Q)` for `Q = (Σ, R)`. -/
def InWhyMin (pt : Case) (prog : Program) (R : Pred) (D : Set (Atom τ))
    (t : List τ) (D' : Set (Atom τ)) : Prop :=
  ∃ T : GTree τ, T.IsProofTree prog D ⟨R, t⟩ ∧ Mem pt T ∧
    IsMinimal pt prog D ⟨R, t⟩ T ∧ T.support = D'

/-- The question of `WhyMinimal_PT[Q]` together with its input restrictions,
for a database `D`, a tuple `t` and a candidate `D'` over `τ`. -/
def IsYes (pt : Case) (prog : Program) (R : Pred) (D : Set (Atom τ)) (t : List τ)
    (D' : Set (Atom τ)) : Prop :=
  GDatabaseOver D (edb prog) ∧ t.length = R.arity ∧ (∀ c ∈ t, c ∈ gdom D) ∧
    D' ⊆ D ∧ InWhyMin pt prog R D t D'

/-! ## Renaming the constants along an injective function -/

section Rename

variable (f : τ → τ')

private theorem renameAtom_comp (g : τ' → τ'') (a : Atom τ) :
    renameAtom g (renameAtom f a) = renameAtom (g ∘ f) a := by
  simp [renameAtom, List.map_map]

private theorem renameAtom_congr {g g' : τ → τ'} (h : g = g') (a : Atom τ) :
    renameAtom g a = renameAtom g' a := by
  rw [h]

private theorem substP_comp (g : Option τ → Option τ') (h : Var → Option τ) (b : Atom Var) :
    substP (g ∘ h) b = renameAtom g (substP h b) := by
  simp [substP, renameAtom, List.map_map]

variable {f}

private theorem renameAtom_injective (hf : Function.Injective f) :
    Function.Injective (renameAtom f) := by
  rintro ⟨p, l⟩ ⟨p', l'⟩ h
  simp only [renameAtom, Atom.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [List.map_injective_iff.mpr hf h2]

private theorem gdom_image (D : Set (Atom τ)) : gdom (renameAtom f '' D) = f '' gdom D := by
  ext y
  simp only [gdom, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
    simp only [renameAtom, List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact ⟨c, ⟨a, ha, hc⟩, rfl⟩
  · rintro ⟨c, ⟨a, ha, hc⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

private theorem mem_gdom_image (hf : Function.Injective f) (D : Set (Atom τ)) (c : τ) :
    f c ∈ gdom (renameAtom f '' D) ↔ c ∈ gdom D := by
  rw [gdom_image]
  exact hf.mem_set_image

private theorem mem_gbase_image (hf : Function.Injective f) (D : Set (Atom τ)) (prog : Program)
    (a : Atom τ) : renameAtom f a ∈ gbase (renameAtom f '' D) prog ↔ a ∈ gbase D prog := by
  simp only [gbase, Set.mem_ofPred_eq, Atom.WellFormed, renameAtom, List.length_map,
    List.forall_mem_map, mem_gdom_image hf]

private theorem gDatabaseOver_image (D : Set (Atom τ)) (S : Set Pred) :
    GDatabaseOver (renameAtom f '' D) S ↔ GDatabaseOver D S := by
  simp only [GDatabaseOver, Set.forall_mem_image, Atom.WellFormed, renameAtom, List.length_map]

open Classical in
/-- Partial inverse of `f`, on optional values. -/
private noncomputable def pull (f : τ → τ') (o : Option τ') : Option τ :=
  o.bind fun y => if hy : ∃ c, f c = y then some hy.choose else none

private theorem pull_comp (hf : Function.Injective f) : pull f ∘ some ∘ f = some := by
  funext c
  have h : ∃ c', f c' = f c := ⟨c, rfl⟩
  simp only [Function.comp, pull, Option.bind_some, h, ↓reduceDIte]
  exact congrArg some (hf h.choose_spec)

private theorem substP_pull (hf : Function.Injective f) {h : Var → Option τ'} {b : Atom Var}
    {a : Atom τ} (hab : renameAtom some (renameAtom f a) = substP h b) :
    renameAtom some a = substP (pull f ∘ h) b := by
  rw [substP_comp, ← hab, renameAtom_comp, renameAtom_comp]
  exact renameAtom_congr (pull_comp hf).symm a

private theorem substP_push {h : Var → Option τ} {b : Atom Var} {a : Atom τ}
    (hab : renameAtom some a = substP h b) :
    renameAtom some (renameAtom f a) = substP (Option.map f ∘ h) b := by
  rw [substP_comp, ← hab, renameAtom_comp, renameAtom_comp]
  rfl

namespace GTree

variable (T : GTree τ)

private theorem support_rename : (T.rename f).support = renameAtom f '' T.support := by
  ext a
  simp only [support, rename, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨T.label v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

private theorem isProofTree_rename (hf : Function.Injective f) (prog : Program)
    (D : Set (Atom τ)) (α : Atom τ) :
    (T.rename f).IsProofTree prog (renameAtom f '' D) (renameAtom f α) ↔
      T.IsProofTree prog D α := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun v => (mem_gbase_image hf D prog _).mp (h2 v),
      renameAtom_injective hf h3, fun v hv => (renameAtom_injective hf).mem_set_image.mp (h4 v hv),
      fun v hv => ?_⟩
    obtain ⟨σ, hσ, h, e, hh, hb⟩ := h5 v hv
    exact ⟨σ, hσ, pull f ∘ h, e, substP_pull hf hh, fun i => substP_pull hf (hb i)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun v => (mem_gbase_image hf D prog _).mpr (h2 v),
      congrArg (renameAtom f) h3, fun v hv => Set.mem_image_of_mem _ (h4 v hv), fun v hv => ?_⟩
    obtain ⟨σ, hσ, h, e, hh, hb⟩ := h5 v hv
    exact ⟨σ, hσ, Option.map f ∘ h, e, substP_push hh, fun i => substP_push (hb i)⟩

private theorem mem_rename (hf : Function.Injective f) (pt : Case) :
    Mem pt (T.rename f) ↔ Mem pt T := by
  cases pt with
  | ALL => exact Iff.rfl
  | NR =>
    exact forall_congr' fun v => forall_congr' fun u =>
      imp_congr_right fun _ => (renameAtom_injective hf).ne_iff
  | UN =>
    refine forall_congr' fun v => forall_congr' fun u =>
      imp_congr (renameAtom_injective hf).eq_iff ?_
    exact exists_congr fun e =>
      and_congr (forall_congr' fun w => (renameAtom_injective hf).eq_iff) Iff.rfl

end GTree

private theorem exists_map_eq {l : List τ'} (h : ∀ y ∈ l, y ∈ Set.range f) :
    ∃ l' : List τ, l'.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons y l ih =>
    obtain ⟨c, hc⟩ := h y (List.mem_cons_self ..)
    obtain ⟨l', hl'⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨c :: l', by simp [hc, hl']⟩

private theorem exists_rename_eq (T' : GTree τ')
    (h : ∀ v, ∀ y ∈ (T'.label v).args, y ∈ Set.range f) :
    ∃ T : GTree τ, T.rename f = T' := by
  have : ∀ v, ∃ a : Atom τ, renameAtom f a = T'.label v := by
    intro v
    obtain ⟨l', hl'⟩ := exists_map_eq (h v)
    exact ⟨⟨(T'.label v).pred, l'⟩, by simp [renameAtom, hl']⟩
  choose lab hlab using this
  refine ⟨⟨T'.size, T'.root, T'.parent, lab⟩, ?_⟩
  obtain ⟨n, r, p, l⟩ := T'
  simp only [GTree.rename, GTree.mk.injEq, heq_eq_eq, true_and]
  funext v
  exact hlab v

private theorem exists_rename_eq_of_isProofTree {prog : Program} {D : Set (Atom τ)}
    {α : Atom τ'} (T' : GTree τ') (hT : T'.IsProofTree prog (renameAtom f '' D) α) :
    ∃ T : GTree τ, T.rename f = T' := by
  refine exists_rename_eq T' fun v y hy => ?_
  have h := (hT.2.1 v).2.2 y hy
  rw [gdom_image] at h
  obtain ⟨c, -, rfl⟩ := h
  exact ⟨c, rfl⟩

private theorem image_ssubset_image_iff (hf : Function.Injective f) {s t : Set τ} :
    f '' s ⊂ f '' t ↔ s ⊂ t := by
  simp only [ssubset_iff_subset_not_subset, Set.image_subset_image_iff hf]

private theorem isMinimal_rename (hf : Function.Injective f) (pt : Case) (prog : Program)
    (D : Set (Atom τ)) (α : Atom τ) (T : GTree τ) :
    IsMinimal pt prog (renameAtom f '' D) (renameAtom f α) (T.rename f) ↔
      IsMinimal pt prog D α T := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨T'', hp, hm, hs⟩
    obtain ⟨T', rfl⟩ := exists_rename_eq_of_isProofTree T'' hp
    rw [GTree.support_rename, GTree.support_rename,
      image_ssubset_image_iff (renameAtom_injective hf)] at hs
    exact ⟨T', (T'.isProofTree_rename hf prog D α).mp hp, (T'.mem_rename hf pt).mp hm, hs⟩
  · rintro ⟨T', hp, hm, hs⟩
    refine ⟨T'.rename f, (T'.isProofTree_rename hf prog D α).mpr hp,
      (T'.mem_rename hf pt).mpr hm, ?_⟩
    rw [GTree.support_rename, GTree.support_rename,
      image_ssubset_image_iff (renameAtom_injective hf)]
    exact hs

private theorem inWhyMin_rename (hf : Function.Injective f) (pt : Case) (prog : Program)
    (R : Pred) (D : Set (Atom τ)) (t : List τ) (D' : Set (Atom τ)) :
    InWhyMin pt prog R (renameAtom f '' D) (t.map f) (renameAtom f '' D') ↔
      InWhyMin pt prog R D t D' := by
  have hα : (⟨R, t.map f⟩ : Atom τ') = renameAtom f ⟨R, t⟩ := rfl
  constructor
  · rintro ⟨T'', hp, hm, hmin, hs⟩
    rw [hα] at hp hmin
    obtain ⟨T, rfl⟩ := exists_rename_eq_of_isProofTree T'' hp
    rw [GTree.support_rename] at hs
    exact ⟨T, (T.isProofTree_rename hf prog D _).mp hp, (T.mem_rename hf pt).mp hm,
      (isMinimal_rename hf pt prog D _ T).mp hmin,
      Set.image_injective.mpr (renameAtom_injective hf) hs⟩
  · rintro ⟨T, hp, hm, hmin, hs⟩
    refine ⟨T.rename f, ?_, (T.mem_rename hf pt).mpr hm, ?_, ?_⟩
    · rw [hα]
      exact (T.isProofTree_rename hf prog D _).mpr hp
    · rw [hα]
      exact (isMinimal_rename hf pt prog D _ T).mpr hmin
    · rw [GTree.support_rename, hs]

/-- The question is invariant under an injective renaming of the constants. -/
theorem isYes_rename (hf : Function.Injective f) (pt : Case) (prog : Program) (R : Pred)
    (D : Set (Atom τ)) (t : List τ) (D' : Set (Atom τ)) :
    IsYes pt prog R (renameAtom f '' D) (t.map f) (renameAtom f '' D') ↔
      IsYes pt prog R D t D' := by
  unfold IsYes
  rw [gDatabaseOver_image, List.length_map, Set.image_subset_image_iff (renameAtom_injective hf),
    inWhyMin_rename hf]
  simp only [List.forall_mem_map, mem_gdom_image hf]

end Rename

/-! ## The case `τ = ℕ` is the problem of `Problem.lean` -/

section Concrete

/-- A tree of `Problem.lean` as a tree over `ℕ`. -/
def ofLT (T : LabeledTree) : GTree ℕ :=
  ⟨T.size, T.root, T.parent, T.label⟩

/-- A tree over `ℕ` as a tree of `Problem.lean`. -/
def toLT (T : GTree ℕ) : LabeledTree :=
  ⟨T.size, T.root, T.parent, T.label⟩

private theorem exists_ofLT {P : GTree ℕ → Prop} :
    (∃ T : LabeledTree, P (ofLT T)) ↔ ∃ T : GTree ℕ, P T :=
  ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨T, h⟩ => ⟨toLT T, h⟩⟩

private theorem renameAtom_subst (h : Var → Const) (a : Atom Var) :
    renameAtom some (a.subst h) = substP (some ∘ h) a := by
  simp [Atom.subst, renameAtom, substP, List.map_map]

private theorem subst_getD {h : Var → Option Const} {a : Atom Var} {L : Fact}
    (hL : renameAtom some L = substP h a) : L = a.subst fun x => (h x).getD 0 := by
  have := congrArg (renameAtom fun o => o.getD 0) hL
  rw [renameAtom_comp] at this
  simp only [Function.comp_def, Option.getD_some] at this
  rw [show renameAtom (fun x : Const => x) L = L from by simp [renameAtom]] at this
  rw [this]
  simp [renameAtom, substP, Atom.subst, List.map_map, Function.comp_def]

private theorem isProofTree_ofLT (T : LabeledTree) (prog : Program) (D : Database) (α : Fact) :
    T.IsProofTree prog D α ↔ (ofLT T).IsProofTree prog ↑D α := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine forall_congr' fun v => imp_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, h, e, hh, hb⟩
    refine ⟨σ, hσ, some ∘ h, e, ?_, fun i => ?_⟩
    · change renameAtom some (T.label v) = _
      rw [hh, renameAtom_subst]
    · change renameAtom some (T.label (e i).1) = _
      rw [hb i, renameAtom_subst]
  · rintro ⟨σ, hσ, h, e, hh, hb⟩
    exact ⟨σ, hσ, fun x => (h x).getD 0, e, subst_getD hh, fun i => subst_getD (hb i)⟩

private theorem mem_ofLT (pt : Case) (T : LabeledTree) : pt.Mem T ↔ Mem pt (ofLT T) := by
  cases pt <;> exact Iff.rfl

private theorem isMinimal_ofLT (pt : Case) (prog : Program) (D : Database) (α : Fact)
    (T : LabeledTree) : Problem.IsMinimal pt prog D α T ↔ IsMinimal pt prog ↑D α (ofLT T) := by
  refine not_congr ?_
  rw [← exists_ofLT]
  exact exists_congr fun T' =>
    and_congr (isProofTree_ofLT T' prog D α) (and_congr (mem_ofLT pt T') Iff.rfl)

/-- The question of `Problem.lean` is the case `τ = ℕ` of `Spec.Gen.IsYes`. -/
theorem isYes_iff (p : Param) (I : Problem.Instance) :
    Problem.IsYes p I ↔
      IsYes p.case p.program p.answer ↑I.database I.tuple ↑I.candidate := by
  unfold Problem.IsYes IsYes
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Finset.coe_subset.symm ?_)))
  unfold Problem.InWhyMin InWhyMin
  rw [← exists_ofLT]
  exact exists_congr fun T =>
    and_congr (isProofTree_ofLT T _ _ _) (and_congr (mem_ofLT _ T)
      (and_congr (isMinimal_ofLT _ _ _ _ T) Iff.rfl))

end Concrete

end Gen

/-! ## The vocabulary -/

/-- The relation symbols of the vocabulary for a value `q` of the fixed part. -/
inductive Rel (q : Param) : ℕ → Type
  /-- `db P`: the facts of the database `D` over the extensional predicate `P`. -/
  | db (P : Pred) (hP : P ∈ edb q.program) : Rel q P.arity
  /-- `cand P`: the facts of the candidate `D'` over the extensional predicate `P`. -/
  | cand (P : Pred) (hP : P ∈ edb q.program) : Rel q P.arity
  /-- `tup i`: the element is the `i`-th constant of the tuple `t̄`. -/
  | tup (i : Fin q.answer.arity) : Rel q 1
  /-- `digit b c`: the element `b` is a binary digit of the constant `c`. -/
  | digit : Rel q 2
  /-- `digitSucc b b'`: the digit `b'` comes right after the digit `b`
  (towards the most significant one), in the same constant. -/
  | digitSucc : Rel q 2
  /-- `digitOne b`: the digit `b` is `1`. -/
  | digitOne : Rel q 1
  /-- `junk a`: the element stands for data that the vocabulary cannot
  represent. -/
  | junk : Rel q 1

/-- The relational vocabulary of instances of `WhyMinimal_PT[Q]` for the
value `q` of the fixed part. -/
abbrev L (q : Param) : FirstOrder.Language :=
  ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational :=
  fun _ => (inferInstance : IsEmpty Empty)

open FirstOrder Language Structure

/-! ## The question asked of a structure -/

section Semantics

variable {q : Param} {A : Type} [(L q).Structure A]

/-- The atoms over the universe held by the relation symbols `r P` for the
extensional predicates `P`. -/
def atomsOf (A : Type) [(L q).Structure A]
    (r : (P : Pred) → P ∈ edb q.program → Rel q P.arity) : Set (Atom A) :=
  {a | ∃ (P : Pred) (hP : P ∈ edb q.program) (x : Fin P.arity → A),
    RelMap (L := L q) (r P hP) x ∧ a = ⟨P, List.ofFn x⟩}

/-- The facts of the database `D` held by a structure. -/
def factsOf (A : Type) [(L q).Structure A] : Set (Atom A) :=
  atomsOf A (Rel.db (q := q))

/-- The facts of the candidate `D'` held by a structure. -/
def candOf (A : Type) [(L q).Structure A] : Set (Atom A) :=
  atomsOf A (Rel.cand (q := q))

/-- `a` is marked as the `i`-th constant of the tuple. -/
def TupAt (i : Fin q.answer.arity) (a : A) : Prop :=
  RelMap (L := L q) (Rel.tup i) ![a]

/-- The question asked of a structure: for the elements `t̄` marked by the
symbols `tup i`, `D'` is a subset of `D`, `t̄` is in the active domain of `D`,
and `D'` is in `whymin_PT(t̄, D, Q)`, proof trees being labeled with atoms over
the universe. -/
def Holds (q : Param) (A : Type) [(L q).Structure A] : Prop :=
  ∃ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) ∧
    Gen.IsYes q.case q.program q.answer (factsOf (q := q) A) (List.ofFn x) (candOf (q := q) A)

end Semantics

section Invariance

variable {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

private theorem atomsOf_equiv (e : A ≃[L q] B)
    (r : (P : Pred) → P ∈ edb q.program → Rel q P.arity) :
    atomsOf B r = Gen.renameAtom e '' atomsOf A r := by
  ext a
  simp only [atomsOf, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨P, hP, y, hy, rfl⟩
    refine ⟨⟨P, List.ofFn (e.symm ∘ y)⟩, ⟨P, hP, e.symm ∘ y, ?_, rfl⟩, ?_⟩
    · rw [← e.map_rel (r P hP : (L q).Relations P.arity)]
      convert hy using 1
      funext j
      simp
    · simp [Gen.renameAtom, List.map_ofFn, Function.comp_def]
  · rintro ⟨_, ⟨P, hP, x, hx, rfl⟩, rfl⟩
    refine ⟨P, hP, e ∘ x, (e.map_rel (r P hP : (L q).Relations P.arity) x).mpr hx, ?_⟩
    simp [Gen.renameAtom, List.map_ofFn]

private theorem holds_of_equiv (e : A ≃[L q] B) (h : Holds q A) : Holds q B := by
  obtain ⟨x, hx, hy⟩ := h
  refine ⟨e ∘ x, fun i => ?_, ?_⟩
  · have := (e.map_rel (Rel.tup i : (L q).Relations 1) ![x i]).mpr (hx i)
    unfold TupAt
    convert this using 2
    funext j
    fin_cases j
    rfl
  · rw [factsOf, candOf, atomsOf_equiv e, atomsOf_equiv e, ← List.map_ofFn]
    exact (Gen.isYes_rename e.injective _ _ _ _ _ _).mpr hy

end Invariance

/-- The problem `WhyMinimal_PT[Q]` on finite structures of the vocabulary
`L q`, for `q = (PT, Q)`. -/
def problem (q : Param) : DescriptiveComplexity.DecisionProblem (L q) where
  Holds := Holds q
  iso_invariant := fun e => ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-! ## The encoding -/

section Encoding

/-- Decision of membership in `edb(Σ)`. -/
def edbB (prog : Program) (P : Pred) : Bool :=
  decide ((∃ σ ∈ prog, σ.head.pred = P ∨ ∃ a ∈ σ.body, a.pred = P) ∧
    ¬ ∃ σ ∈ prog, σ.head.pred = P)

theorem edbB_iff (prog : Program) (P : Pred) : edbB prog P = true ↔ P ∈ edb prog := by
  simp [edbB, edb, sch, idb]

/-- The predicates of `edb(Σ)`, as a finite set. -/
def edbFinset (q : Param) : Finset Pred :=
  (q.program.biUnion fun σ => insert σ.head.pred (σ.body.map Atom.pred).toFinset).filter
    fun P => edbB q.program P

theorem mem_edbFinset {q : Param} {P : Pred} : P ∈ edbFinset q ↔ P ∈ edb q.program := by
  simp only [edbFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
    List.mem_toFinset, List.mem_map, edbB_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨σ, hσ, h'⟩ := h.1
    refine ⟨σ, hσ, ?_⟩
    rcases h' with h' | ⟨a, ha, h'⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨a, ha, h'⟩

/-- A fact is over a predicate of `edb(Σ)` and has the arity of its
predicate. -/
def shapeB (q : Param) (f : Fact) : Bool :=
  edbB q.program f.pred && f.args.length == f.pred.arity

/-- The instance only holds data that the vocabulary represents: the facts of
`D` and of `D'` are well-formed facts over `edb(Σ)`, and `t̄` has length
`ar(R)`. -/
def representable (q : Param) (I : Problem.Instance) : Bool :=
  decide (∀ f ∈ I.database, shapeB q f = true) &&
    decide (∀ f ∈ I.candidate, shapeB q f = true) && I.tuple.length == q.answer.arity

/-- The constants occurring in an instance. -/
def consts (I : Problem.Instance) : Finset ℕ :=
  I.database.biUnion (fun f => f.args.toFinset) ∪ I.tuple.toFinset ∪
    I.candidate.biUnion (fun f => f.args.toFinset)

/-- The number of `junk` elements: none if the instance is representable,
`size + 1` otherwise. -/
def junkCount (q : Param) (I : Problem.Instance) : ℕ :=
  if representable q I then 0 else Problem.size I + 1

/-- The constants of an instance, as a type. -/
abbrev ConstOf (I : Problem.Instance) : Type :=
  {c // c ∈ consts I}

/-- The binary digits of the constants of an instance: digit `j` of `c`
(the least significant digit being digit `0`), for `j < binLen c`. -/
abbrev DigitOf (I : Problem.Instance) : Type :=
  Σ c : ConstOf I, Fin (binLen c.1)

/-- The universe of the encoding of an instance: its constants, the binary
digits of its constants, and the `junk` elements. -/
abbrev Univ (q : Param) (I : Problem.Instance) : Type :=
  ConstOf I ⊕ (DigitOf I ⊕ Fin (junkCount q I))

/-- The value of an element that is a constant (`0` otherwise). -/
def constVal {q : Param} {I : Problem.Instance} : Univ q I → ℕ
  | .inl c => c.1
  | .inr _ => 0

/-- Whether the entry `x̄ⱼ` of a tuple `x̄` of elements is the constant `c`,
for a pair `(c, j)`; `false` when `j` is out of the tuple. -/
def argMatch {q : Param} {I : Problem.Instance} {n : ℕ} (x : Fin n → Univ q I)
    (p : ℕ × ℕ) : Bool :=
  if h : p.2 < n then
    match x ⟨p.2, h⟩ with
    | .inl c => c.1 == p.1
    | .inr _ => false
  else false

/-- Whether `P(x̄)` is a fact of `F`, `x̄` being a tuple of constants: some
fact of `F` is over `P`, has as many arguments as `x̄`, and its `j`-th
argument is the constant `x̄ⱼ` for each `j`. -/
def factBool {q : Param} {I : Problem.Instance} (F : Finset Fact) (P : Pred) {n : ℕ}
    (x : Fin n → Univ q I) : Bool :=
  decide (∃ f ∈ F, f.pred = P ∧ f.args.length = n ∧ f.args.zipIdx.all (argMatch x) = true)

private theorem argMatch_iff {q : Param} {I : Problem.Instance} {n : ℕ}
    (x : Fin n → Univ q I) (a : ℕ) (j : Fin n) :
    argMatch x (a, j.1) = true ↔ ∃ c, x j = Sum.inl c ∧ c.1 = a := by
  simp only [argMatch, j.2, dite_true, Fin.eta]
  rcases x j with c | d
  · simp
  · simp

private theorem all_zipIdx_argMatch {q : Param} {I : Problem.Instance} {n : ℕ}
    (x : Fin n → Univ q I) (l : List ℕ) (hl : l.length = n) :
    l.zipIdx.all (argMatch x) = true ↔
      (∀ j, (x j).isLeft) ∧ l = List.ofFn fun j => constVal (x j) := by
  subst hl
  have h1 : l.zipIdx.all (argMatch x) = true ↔
      ∀ j : Fin l.length, ∃ c, x j = Sum.inl c ∧ c.1 = l[j.1] := by
    simp only [List.all_eq_true]
    constructor
    · intro h j
      refine (argMatch_iff x _ j).mp (h _ ?_)
      rw [List.mem_zipIdx_iff_getElem?]
      simp
    · rintro h ⟨a, k⟩ hm
      rw [List.mem_zipIdx_iff_getElem?] at hm
      have hk : k < l.length := (List.getElem?_eq_some_iff.mp hm).1
      have ha : l[k] = a := (List.getElem?_eq_some_iff.mp hm).2
      obtain ⟨c, hc, hc'⟩ := h ⟨k, hk⟩
      exact (argMatch_iff x a ⟨k, hk⟩).mpr ⟨c, hc, hc'.trans ha⟩
  rw [h1]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨c, hc, -⟩ := h j
      simp [hc]
    · apply List.ext_getElem (by simp)
      intro k hk _
      obtain ⟨c, hc, hc'⟩ := h ⟨k, hk⟩
      simp [hc, constVal, hc']
  · rintro ⟨hl, he⟩ j
    obtain ⟨c, hc⟩ := Sum.isLeft_iff.mp (hl j)
    refine ⟨c, hc, ?_⟩
    have : l[j.1] = constVal (x j) := by
      rw [List.getElem_of_eq he (by simp)]
      simp
    rw [this, hc]
    rfl

theorem factBool_eq {q : Param} {I : Problem.Instance} (F : Finset Fact) (P : Pred) {n : ℕ}
    (x : Fin n → Univ q I) :
    factBool F P x =
      (decide (∀ j, (x j).isLeft) && decide (⟨P, List.ofFn fun j => constVal (x j)⟩ ∈ F)) := by
  rw [Bool.eq_iff_iff]
  simp only [factBool, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨f, hf, hp, hl, ha⟩
    obtain ⟨h1, h2⟩ := (all_zipIdx_argMatch x f.args hl).mp ha
    refine ⟨h1, ?_⟩
    rw [← hp, ← h2]
    exact hf
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, rfl, by simp, ?_⟩
    exact (all_zipIdx_argMatch x _ (by simp)).mpr ⟨h1, rfl⟩

/-- The encoder: the relations of the encoding of an instance. -/
def relBool (q : Param) (I : Problem.Instance) : ∀ {n : ℕ}, Rel q n → (Fin n → Univ q I) → Bool
  | _, .db P _, x => factBool I.database P x
  | _, .cand P _, x => factBool I.candidate P x
  | _, .tup i, x =>
    match x 0 with
    | .inl c => decide (I.tuple[i.1]? = some c.1)
    | .inr _ => false
  | _, .digit, x =>
    match x 0, x 1 with
    | .inr (.inl d), .inl c => decide (d.1 = c)
    | _, _ => false
  | _, .digitSucc, x =>
    match x 0, x 1 with
    | .inr (.inl d), .inr (.inl d') => decide (d.1 = d'.1 ∧ d.2.1 + 1 = d'.2.1)
    | _, _ => false
  | _, .digitOne, x =>
    match x 0 with
    | .inr (.inl d) => d.1.1.testBit d.2.1
    | _ => false
  | _, .junk, x =>
    match x 0 with
    | .inr (.inr _) => true
    | _ => false


/-! ### Size bounds -/

section Size

variable {q : Param} {I : Problem.Instance}

private theorem mem_consts_db {f : Fact} (hf : f ∈ I.database) {c : ℕ} (hc : c ∈ f.args) :
    c ∈ consts I := by
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inl (Or.inl ⟨f, hf, hc⟩)

private theorem mem_consts_cand {f : Fact} (hf : f ∈ I.candidate) {c : ℕ} (hc : c ∈ f.args) :
    c ∈ consts I := by
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨f, hf, hc⟩

private theorem mem_consts_tup {c : ℕ} (hc : c ∈ I.tuple) : c ∈ consts I := by
  simp only [consts, Finset.mem_union, List.mem_toFinset]
  exact Or.inl (Or.inr hc)

private theorem representable_iff :
    representable q I = true ↔
      (∀ f ∈ I.database, f.pred ∈ edb q.program ∧ f.args.length = f.pred.arity) ∧
      (∀ f ∈ I.candidate, f.pred ∈ edb q.program ∧ f.args.length = f.pred.arity) ∧
      I.tuple.length = q.answer.arity := by
  unfold representable
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq]
  simp only [shapeB, Bool.and_eq_true, beq_iff_eq, edbB_iff, and_assoc]

private theorem one_le_binLen (n : ℕ) : 1 ≤ binLen n := by
  unfold binLen
  omega

private theorem sum_union_le (A B : Finset ℕ) (g : ℕ → ℕ) :
    ∑ c ∈ A ∪ B, g c ≤ ∑ c ∈ A, g c + ∑ c ∈ B, g c := by
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  omega

private theorem sum_biUnion_le {α : Type} [DecidableEq α] (s : Finset α) (t : α → Finset ℕ)
    (g : ℕ → ℕ) : ∑ c ∈ s.biUnion t, g c ≤ ∑ a ∈ s, ∑ c ∈ t a, g c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le _ _ g).trans (Nat.add_le_add_left ih _)

private theorem sum_toFinset_le (l : List ℕ) (g : ℕ → ℕ) :
    ∑ c ∈ l.toFinset, g c ≤ (l.map g).sum := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_le_sum fun c hc => ?_
  have : 1 ≤ l.count c := List.count_pos_iff.mpr (List.mem_toFinset.mp hc)
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ this

private theorem sum_facts_le (F : Finset Fact) :
    ∑ c ∈ F.biUnion (fun f => f.args.toFinset), binLen c ≤ F.sum factSize := by
  refine (sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  refine (sum_toFinset_le _ _).trans ?_
  unfold factSize
  omega

/-- The total length of the binary representations of the constants is at
most the size of the instance. -/
private theorem sum_consts_le (I : Problem.Instance) :
    ∑ c ∈ consts I, binLen c ≤ Problem.size I := by
  unfold consts Problem.size
  refine (sum_union_le _ _ _).trans ?_
  refine (Nat.add_le_add_right (sum_union_le _ _ _) _).trans ?_
  exact Nat.add_le_add (Nat.add_le_add (sum_facts_le _) (sum_toFinset_le _ _)) (sum_facts_le _)

private theorem card_consts_le (I : Problem.Instance) :
    (consts I).card ≤ ∑ c ∈ consts I, binLen c := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun c _ => one_le_binLen c

private theorem card_univ (q : Param) (I : Problem.Instance) :
    Nat.card (Univ q I) = (consts I).card + ∑ c ∈ consts I, binLen c + junkCount q I := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_coe, add_assoc]
  congr 2
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (consts I) binLen

/-- A set of well-formed facts over `edb(Σ)`, with at most `K` arguments each, all
of them constants of `I`, has at most `|edb(Σ)| · (|consts I| + 1) ^ K`
elements. -/
private theorem card_facts_le (F : Finset Fact) (K : ℕ)
    (hF : ∀ f ∈ F, f.pred ∈ edb q.program ∧ f.args.length = f.pred.arity)
    (hK : ∀ f ∈ F, f.args.length ≤ K) (hc : ∀ f ∈ F, ∀ c ∈ f.args, c ∈ consts I) :
    F.card ≤ (edbFinset q).card * ((consts I).card + 1) ^ K := by
  classical
  let φ : Fact → Pred × (Fin K → Option ℕ) := fun f => (f.pred, fun j => f.args[j.1]?)
  have hmaps : Set.MapsTo φ ↑F
      ↑((edbFinset q) ×ˢ Fintype.piFinset fun _ : Fin K => Finset.insertNone (consts I)) := by
    intro f hf
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_insertNone, φ]
    refine ⟨mem_edbFinset.mpr (hF f hf).1, fun j c hcj => hc f hf c ?_⟩
    exact List.mem_of_getElem? hcj
  have hinj : Set.InjOn φ ↑F := by
    intro f hf g hg hfg
    simp only [φ, Prod.mk.injEq] at hfg
    obtain ⟨hp, ha⟩ := hfg
    have hargs : f.args = g.args := by
      apply List.ext_getElem?
      intro n
      by_cases hn : n < K
      · exact congrFun ha ⟨n, hn⟩
      · rw [List.getElem?_eq_none (by have := hK f hf; omega),
          List.getElem?_eq_none (by have := hK g hg; omega)]
    cases f
    cases g
    simp_all
  refine (Finset.card_le_card_of_injOn φ hmaps hinj).trans ?_
  simp [Finset.card_product, Fintype.card_piFinset, Finset.card_insertNone]

/-- A bound on the arities of the extensional predicates and of the answer
predicate. -/
private def arBound (q : Param) : ℕ :=
  ∑ P ∈ edbFinset q, P.arity + q.answer.arity

/-- A bound on the sizes of the predicates of `edb(Σ)`. -/
private def predBound (q : Param) : ℕ :=
  ∑ P ∈ edbFinset q, (1 + binLen P.name + binLen P.arity)

private theorem factSize_le (F : Finset Fact) (N : ℕ)
    (hF : ∀ f ∈ F, f.pred ∈ edb q.program ∧ f.args.length = f.pred.arity)
    (hc : ∀ f ∈ F, ∀ c ∈ f.args, c ∈ consts I) (hN : ∑ c ∈ consts I, binLen c ≤ N) :
    ∀ f ∈ F, factSize f ≤ predBound q + arBound q * N := by
  intro f hf
  have hP : f.pred ∈ edbFinset q := mem_edbFinset.mpr (hF f hf).1
  have h1 : 1 + binLen f.pred.name + binLen f.pred.arity ≤ predBound q :=
    Finset.single_le_sum (f := fun P : Pred => 1 + binLen P.name + binLen P.arity)
      (fun _ _ => Nat.zero_le _) hP
  have h2 : f.pred.arity ≤ arBound q := by
    have := Finset.single_le_sum (f := fun P : Pred => P.arity) (fun _ _ => Nat.zero_le _) hP
    unfold arBound
    omega
  have h3 : (f.args.map binLen).sum ≤ f.args.length * N := by
    have := List.sum_le_length_nsmul (f.args.map binLen) N (by
      intro x hx
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hc f hf c hc')).trans hN)
    simpa using this
  have h4 : f.args.length * N ≤ arBound q * N :=
    Nat.mul_le_mul_right _ ((hF f hf).2 ▸ h2)
  unfold factSize
  omega

private theorem size_le_card (q : Param) (I : Problem.Instance) :
    Problem.size I ≤
      (2 * (edbFinset q).card * (predBound q + arBound q) + arBound q + 1) *
        (Nat.card (Univ q I) + 1) ^ (arBound q + 1) := by
  set N := Nat.card (Univ q I)
  set X := N + 1
  set Y := X ^ (arBound q + 1)
  have hcard := card_univ q I
  have hXY : X ≤ Y := Nat.le_self_pow (by omega) X
  cases hrep : representable q I with
  | false =>
    have hj : junkCount q I = Problem.size I + 1 := by simp [junkCount, hrep]
    have : Problem.size I ≤ Y := by omega
    have h' : Y ≤ (2 * (edbFinset q).card * (predBound q + arBound q) + arBound q + 1) * Y :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  | true =>
    obtain ⟨hD, hC, ht⟩ := representable_iff.mp hrep
    have hB : ∑ c ∈ consts I, binLen c ≤ N := by omega
    have hcN : (consts I).card ≤ N := by omega
    have hK : ∀ F : Finset Fact, (∀ f ∈ F, f.pred ∈ edb q.program ∧
        f.args.length = f.pred.arity) → ∀ f ∈ F, f.args.length ≤ arBound q := by
      intro F hF f hf
      rw [(hF f hf).2]
      have := Finset.single_le_sum (f := fun P : Pred => P.arity) (fun _ _ => Nat.zero_le _)
        (mem_edbFinset.mpr (hF f hf).1)
      unfold arBound
      omega
    have hpow : ((consts I).card + 1) ^ arBound q ≤ X ^ arBound q :=
      Nat.pow_le_pow_left (by omega) _
    have hsum : ∀ F : Finset Fact, (∀ f ∈ F, f.pred ∈ edb q.program ∧
        f.args.length = f.pred.arity) → (∀ f ∈ F, ∀ c ∈ f.args, c ∈ consts I) →
        F.sum factSize ≤ (edbFinset q).card * (predBound q + arBound q) * Y := by
      intro F hF hc
      have h1 := Finset.sum_le_card_nsmul F factSize _ (factSize_le F N hF hc hB)
      have h2 := card_facts_le F (arBound q) hF (hK F hF) hc
      rw [smul_eq_mul] at h1
      have h3 : predBound q + arBound q * N ≤ (predBound q + arBound q) * X := by
        have : (predBound q + arBound q) * X =
            predBound q * N + predBound q + arBound q * N + arBound q := by
          simp only [X]
          ring
        omega
      calc F.sum factSize ≤ F.card * (predBound q + arBound q * N) := h1
        _ ≤ ((edbFinset q).card * X ^ arBound q) * ((predBound q + arBound q) * X) :=
          Nat.mul_le_mul (h2.trans (Nat.mul_le_mul_left _ hpow)) h3
        _ = (edbFinset q).card * (predBound q + arBound q) * Y := by
          simp only [Y, pow_succ]
          ring
    have hD' := hsum I.database hD (fun f hf c hc => mem_consts_db hf hc)
    have hC' := hsum I.candidate hC (fun f hf c hc => mem_consts_cand hf hc)
    have ht' : (I.tuple.map binLen).sum ≤ arBound q * Y := by
      have := List.sum_le_length_nsmul (I.tuple.map binLen) N (by
        intro x hx
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_consts_tup hc')).trans hB)
      simp only [List.length_map, ht, smul_eq_mul] at this
      have h' : q.answer.arity ≤ arBound q := by unfold arBound; omega
      calc (I.tuple.map binLen).sum ≤ q.answer.arity * N := this
        _ ≤ arBound q * Y := Nat.mul_le_mul h' (by omega)
    have hexp : (2 * (edbFinset q).card * (predBound q + arBound q) + arBound q + 1) * Y =
        (edbFinset q).card * (predBound q + arBound q) * Y +
          (edbFinset q).card * (predBound q + arBound q) * Y + arBound q * Y + Y := by ring
    unfold Problem.size
    omega

private theorem card_le_size (q : Param) (I : Problem.Instance) :
    Nat.card (Univ q I) ≤ 3 * (Problem.size I + 1) := by
  rw [card_univ]
  have h1 := sum_consts_le I
  have h2 := card_consts_le I
  have h3 : junkCount q I ≤ Problem.size I + 1 := by
    unfold junkCount
    split <;> omega
  omega

end Size

/-- The encoding of instances of `WhyMinimal_PT[Q]` as finite structures over
`L q`. -/
def encoding (q : Param) : DescriptiveComplexity.Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool q I R
  card_le := DescriptiveComplexity.Encoding.linear_bound (card_le_size q)
  le_card := ⟨_, _, size_le_card q⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size :=
  rfl

/-- The structure of the encoding of an instance, on `Univ q I`. -/
instance encStr (q : Param) (I : Problem.Instance) : (L q).Structure (Univ q I) :=
  (encoding q).str I

end Encoding

/-! ## Well-formedness -/

/-- Well-formedness: no element is `junk`, and for each position `i < ar(R)`
exactly one element is marked by `tup i`. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  (∀' ∼(Relations.boundedFormula₁ (L := L q) Rel.junk &0)) ⊓
    BoundedFormula.iInf (fun i : Fin q.answer.arity =>
      ∃' (Relations.boundedFormula₁ (L := L q) (Rel.tup i) &0 ⊓
        ∀' (Relations.boundedFormula₁ (L := L q) (Rel.tup i) &1 ⟹ (&1 =' &0))))

/-- The well-formed structures, those satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Param) : DescriptiveComplexity.DecisionProblem (L q) :=
  DescriptiveComplexity.DecisionProblem.ofSentence (wfSentence q)

/-- `a` is marked `junk`. -/
def IsJunk {q : Param} {A : Type} [(L q).Structure A] (a : A) : Prop :=
  RelMap (L := L q) Rel.junk ![a]

private theorem realize_wfSentence {q : Param} {A : Type} [(L q).Structure A] :
    A ⊨ wfSentence q ↔ (∀ a : A, ¬ IsJunk (q := q) a) ∧
      ∀ i : Fin q.answer.arity, ∃ a : A, TupAt i a ∧ ∀ b : A, TupAt i b → b = a := by
  have h1 : ∀ (a : A), (![a] : Fin 1 → A) = fun _ => a := fun a => by
    funext j; fin_cases j; rfl
  simp only [wfSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_iInf,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, Relations.boundedFormula₁,
    BoundedFormula.realize_rel, BoundedFormula.realize_bdEqual, IsJunk, TupAt, h1]
  simp [Fin.snoc]

/-! ## Faithfulness of the encoding -/

section Faithful

variable {q : Param} {I : Problem.Instance}

private theorem ofFn_getElem_map {α β : Type} {l : List α} {n : ℕ} (h : l.length = n)
    (g : α → β) : List.ofFn (fun j : Fin n => g (l[j.1]'(by omega))) = l.map g := by
  subst h
  exact List.ofFn_getElem_eq_map l g

private theorem representable_of_isYes (h : Problem.IsYes q I) : representable q I = true := by
  obtain ⟨hD, ht, -, hsub, -⟩ := h
  exact representable_iff.mpr ⟨hD, fun f hf => hD f (hsub hf), ht⟩

private theorem atomsOf_enc (F : Finset Fact)
    (r : (P : Pred) → P ∈ edb q.program → Rel q P.arity)
    (hr : ∀ P hP (x : Fin P.arity → Univ q I),
      relBool q I (r P hP) x = factBool F P x)
    (hF : ∀ f ∈ F, f.pred ∈ edb q.program ∧ f.args.length = f.pred.arity) :
    atomsOf (Univ q I) r =
      Gen.renameAtom (Sum.inl : ConstOf I → Univ q I) ''
        (Gen.renameAtom (Subtype.val : ConstOf I → ℕ) ⁻¹' (↑F : Set Fact)) := by
  ext a
  constructor
  · rintro ⟨P, hP, x, hx, rfl⟩
    change relBool q I (r P hP) x = true at hx
    rw [hr] at hx
    simp only [factBool_eq, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hl, hmem⟩ := hx
    have : ∀ j, ∃ c, x j = Sum.inl c := fun j => Sum.isLeft_iff.mp (hl j)
    choose c hc using this
    refine ⟨⟨P, List.ofFn c⟩, ?_, ?_⟩
    · change Gen.renameAtom Subtype.val ⟨P, List.ofFn c⟩ ∈ (↑F : Set Fact)
      simp only [Gen.renameAtom, List.map_ofFn, Finset.mem_coe]
      convert hmem using 3
      funext j
      simp [hc, constVal]
    · simp only [Gen.renameAtom, List.map_ofFn]
      congr 2
      funext j
      simp [hc]
  · rintro ⟨⟨P, l⟩, hb, rfl⟩
    simp only [Set.mem_preimage, Gen.renameAtom, Finset.mem_coe] at hb
    obtain ⟨hP, hlen⟩ := hF _ hb
    simp only [List.length_map] at hlen
    refine ⟨P, hP, fun j => Sum.inl (l[j.1]'(by omega)), ?_, ?_⟩
    · refine Eq.trans (hr P hP _) ?_
      simp only [factBool_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun j => rfl, ?_⟩
      convert hb using 2
      exact ofFn_getElem_map hlen Subtype.val
    · simp only [Gen.renameAtom]
      exact congrArg _ (ofFn_getElem_map hlen _).symm

private theorem image_preimage_val (F : Finset Fact)
    (hF : ∀ f ∈ F, ∀ c ∈ f.args, c ∈ consts I) :
    Gen.renameAtom Subtype.val '' (Gen.renameAtom (Subtype.val : ConstOf I → ℕ) ⁻¹' ↑F) =
      (↑F : Set Fact) := by
  apply Set.image_preimage_eq_of_subset
  intro f hf
  obtain ⟨l', hl'⟩ := Gen.exists_map_eq (f := (Subtype.val : ConstOf I → ℕ)) (l := f.args)
    (fun y hy => ⟨⟨y, hF f hf y hy⟩, rfl⟩)
  exact ⟨⟨f.pred, l'⟩, by simp [Gen.renameAtom, hl']⟩

private theorem relBool_tup (i : Fin q.answer.arity) (a : Univ q I) :
    relBool q I (Rel.tup i) ![a] = true ↔
      ∃ c : ConstOf I, a = Sum.inl c ∧ I.tuple[i.1]? = some c.1 := by
  rcases a with c | d
  · simp only [relBool, Matrix.cons_val_zero, decide_eq_true_iff]
    constructor
    · exact fun h => ⟨c, rfl, h⟩
    · rintro ⟨c', h, h'⟩
      obtain rfl := Sum.inl_injective h
      exact h'
  · simp [relBool]

private theorem tupAt_enc (i : Fin q.answer.arity) (a : Univ q I) :
    TupAt i a ↔ ∃ c : ConstOf I, a = Sum.inl c ∧ I.tuple[i.1]? = some c.1 :=
  relBool_tup i a

/-- The encoding is faithful: an instance is a yes-instance exactly when its
encoding is well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  change Problem.IsYes q I ↔ Univ q I ⊨ wfSentence q ∧ Holds q (Univ q I)
  rw [realize_wfSentence]
  cases hrep : representable q I with
  | false =>
    have hj : 0 < junkCount q I := by simp [junkCount, hrep]
    refine iff_of_false (fun hy => ?_) (fun h => h.1.1 (Sum.inr (Sum.inr ⟨0, hj⟩)) ?_)
    · have := representable_of_isYes hy
      rw [hrep] at this
      exact absurd this (by simp)
    · show relBool q I Rel.junk ![Sum.inr (Sum.inr ⟨0, hj⟩)] = true
      rfl
  | true =>
    obtain ⟨hD, hC, ht⟩ := representable_iff.mp hrep
    have hj : junkCount q I = 0 := by simp [junkCount, hrep]
    let ct : Fin q.answer.arity → ConstOf I := fun i =>
      ⟨I.tuple[i.1]'(by omega), mem_consts_tup (List.getElem_mem _)⟩
    have htup : ∀ i (a : Univ q I), TupAt i a ↔ a = Sum.inl (ct i) := by
      intro i a
      rw [tupAt_enc]
      constructor
      · rintro ⟨c, rfl, hc⟩
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hc
        exact congrArg Sum.inl (Subtype.ext hc.symm)
      · rintro rfl
        exact ⟨ct i, rfl, List.getElem?_eq_getElem (by omega)⟩
    have hwf : (∀ a : Univ q I, ¬ IsJunk (q := q) a) ∧
        ∀ i : Fin q.answer.arity, ∃ a : Univ q I, TupAt i a ∧
          ∀ b, TupAt i b → b = a := by
      refine ⟨fun a ha => ?_, fun i => ⟨_, (htup i _).mpr rfl, fun b hb => (htup i b).mp hb⟩⟩
      rcases a with c | d | k
      · exact Bool.false_ne_true ha
      · exact Bool.false_ne_true ha
      · have := k.2
        omega
    rw [and_iff_right hwf]
    have hx : Holds q (Univ q I) ↔
        Gen.IsYes q.case q.program q.answer (factsOf (q := q) (Univ q I))
          ((List.ofFn ct).map (Sum.inl : ConstOf I → Univ q I))
          (candOf (q := q) (Univ q I)) := by
      rw [List.map_ofFn]
      constructor
      · rintro ⟨x, hx, h⟩
        have : x = Sum.inl ∘ ct := funext fun i => (htup i _).mp (hx i)
        subst this
        exact h
      · exact fun h => ⟨_, fun i => (htup i _).mpr rfl, h⟩
    rw [hx, factsOf, candOf, atomsOf_enc I.database Rel.db (fun _ _ _ => rfl) hD,
      atomsOf_enc I.candidate Rel.cand (fun _ _ _ => rfl) hC,
      Gen.isYes_rename Sum.inl_injective, Gen.isYes_iff,
      ← Gen.isYes_rename Subtype.val_injective,
      image_preimage_val _ (fun f hf c hc => mem_consts_db hf hc),
      image_preimage_val _ (fun f hf c hc => mem_consts_cand hf hc), List.map_ofFn]
    rw [show List.ofFn (Subtype.val ∘ ct) = I.tuple from
      (ofFn_getElem_map ht id).trans (List.map_id _)]

end Faithful

/-! ## The decoding -/

section Decoding

open DescriptiveComplexity

variable {q : Param} (S : FinPresentation (L q))

/-- Well-formedness of a presented structure, decided. -/
def wfB : Bool :=
  decide ((∀ a : Fin S.card, S.relBool Rel.junk ![a] = false) ∧
    ∀ i : Fin q.answer.arity,
      (Finset.univ.filter fun a : Fin S.card => S.relBool (Rel.tup i) ![a] = true).card = 1)

/-- The facts held by the relation symbols `r P` of a presented structure,
the element `a` being read as the constant `a`. -/
def decodeAtoms (r : (P : Pred) → P ∈ edb q.program → Rel q P.arity) : Finset Fact :=
  (edbFinset q).attach.biUnion fun P =>
    ((Finset.univ : Finset (Fin P.1.arity → Fin S.card)).filter fun x =>
      S.relBool (r P.1 (mem_edbFinset.mp P.2)) x = true).image
        fun x => ⟨P.1, List.ofFn fun j => (x j).1⟩

/-- The tuple of a presented structure: for each position, the first element
marked by `tup i`. -/
def decodeTuple : List ℕ :=
  List.ofFn fun i : Fin q.answer.arity =>
    (((List.finRange S.card).find? fun a => S.relBool (Rel.tup i) ![a]).map Fin.val).getD 0

/-- The instance read off a presented structure. -/
def decodeInstance : Problem.Instance :=
  ⟨decodeAtoms S Rel.db, decodeTuple S, decodeAtoms S Rel.cand⟩

/-- The decoder: `none` on structures that are not well-formed. -/
def decode : Option Problem.Instance :=
  if wfB S then some (decodeInstance S) else none

private theorem decodeAtoms_eq (r : (P : Pred) → P ∈ edb q.program → Rel q P.arity) :
    (↑(decodeAtoms S r) : Set Fact) =
      Gen.renameAtom Fin.val '' atomsOf (q := q) (Fin S.card) r := by
  ext f
  simp only [decodeAtoms, Finset.coe_biUnion, Finset.coe_image, Finset.coe_filter,
    Finset.mem_coe, Finset.mem_attach, Set.iUnion_true, Set.mem_iUnion, Set.mem_image,
    Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨P, hP⟩, x, hx, rfl⟩
    refine ⟨⟨P, List.ofFn x⟩, ⟨P, mem_edbFinset.mp hP, x, hx, rfl⟩, ?_⟩
    simp [Gen.renameAtom, List.map_ofFn, Function.comp_def]
  · rintro ⟨_, ⟨P, hP, x, hx, rfl⟩, rfl⟩
    refine ⟨⟨P, mem_edbFinset.mpr hP⟩, x, hx, ?_⟩
    simp [Gen.renameAtom, List.map_ofFn, Function.comp_def]

private theorem find?_eq_of_unique {n : ℕ} {p : Fin n → Bool} {a : Fin n}
    (h : Finset.univ.filter (fun b => p b = true) = {a}) :
    (List.finRange n).find? p = some a := by
  have ha : p a = true := by
    have : a ∈ Finset.univ.filter (fun b => p b = true) := by rw [h]; simp
    simpa using this
  cases hf : (List.finRange n).find? p with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ha (by simpa using hf a (List.mem_finRange a))
  | some b =>
    have hb : p b = true := List.find?_some hf
    have : b ∈ Finset.univ.filter (fun b => p b = true) := by simpa using hb
    rw [h, Finset.mem_singleton] at this
    rw [this]

private theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.IsYes q I ↔ problem q (Fin S.card) := by
  unfold decode at hI
  split at hI
  case isFalse => exact absurd hI (by simp)
  case isTrue hwf =>
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    simp only [wfB, decide_eq_true_eq] at hwf
    have hu : ∀ i : Fin q.answer.arity, ∃ a : Fin S.card,
        Finset.univ.filter (fun b : Fin S.card => S.relBool (Rel.tup i) ![b] = true) = {a} :=
      fun i => Finset.card_eq_one.mp (hwf.2 i)
    choose ta hta using hu
    have htup : ∀ i (b : Fin S.card), TupAt i b ↔ b = ta i := by
      intro i b
      change S.relBool (Rel.tup i) ![b] = true ↔ _
      have := congrArg (b ∈ ·) (hta i)
      simpa using this
    have hx : Holds q (Fin S.card) ↔
        Gen.IsYes q.case q.program q.answer (factsOf (q := q) (Fin S.card)) (List.ofFn ta)
          (candOf (q := q) (Fin S.card)) := by
      constructor
      · rintro ⟨x, hx, h⟩
        have : x = ta := funext fun i => (htup i _).mp (hx i)
        subst this
        exact h
      · exact fun h => ⟨_, fun i => (htup i _).mpr rfl, h⟩
    have ht : decodeTuple S = (List.ofFn ta).map Fin.val := by
      rw [List.map_ofFn]
      unfold decodeTuple
      congr 1
      funext i
      simp [find?_eq_of_unique (hta i)]
    change Problem.IsYes q (decodeInstance S) ↔ Holds q (Fin S.card)
    rw [hx, Gen.isYes_iff, ← Gen.isYes_rename Fin.val_injective, factsOf, candOf,
      ← decodeAtoms_eq, ← decodeAtoms_eq, ← ht]
    rfl

private theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode S).isSome := by
  have hw : Fin S.card ⊨ wfSentence q := hW
  rw [realize_wfSentence] at hw
  have hb : wfB S = true := by
    simp only [wfB, decide_eq_true_eq]
    refine ⟨fun a => ?_, fun i => ?_⟩
    · have := hw.1 a
      simpa [IsJunk] using this
    · obtain ⟨a, ha, hu⟩ := hw.2 i
      refine Finset.card_eq_one.mpr ⟨a, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hu b h, fun h => h ▸ ha⟩
  simp [decode, hb]

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound
  total := decode_total

end Decoding

end Spec

open DescriptiveComplexity in
/-- Theorem 3.4, item 2: for every value of the fixed part (a class `PT` of
proof trees and a linear Datalog query `Q`), `WhyMinimal_PT[Q]` on well-formed
structures is in NL, and for each class `PT ∈ {ALL, NR, UN}` there is a linear
Datalog query `Q` for which it is NL-hard. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q))
