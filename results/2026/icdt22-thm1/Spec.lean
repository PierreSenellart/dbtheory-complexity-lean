import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.PSpace
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Determinacy for regular path queries and views: the statement of Theorem 1

The family of problems of `Problem.lean` ("Query determinacy under semantics X", with
deterministic automata, for each semantics `X`), stated as a family of problems on finite
structures of the library, with a size-honest encoding of the concrete instances, a
first-order well-formedness condition, a computable decoding of well-formed structures,
and the statement `MainStatement` of Theorem 1 of N. Francis, *View-Based Query
Determinacy for Walk-Based Semantics* (ICDT 2026): the problem is PSPACE-hard under each of
the three semantics.

See `Spec.NOTES.md` for the encoding and the choices made in it.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of instances of view-based determinacy for regular path
queries: the symbols of the alphabet, the automata of the view and the query, their
states, transitions, initial and final states. -/
fo_language rpqViews with rv where
  /-- `sym a`: `a` is a symbol of the alphabet `Σ`. -/
  sym : 1
  /-- `view x`: `x` is one of the automata defining the view. -/
  view : 1
  /-- `query x`: `x` is the automaton defining the query. -/
  query : 1
  /-- `stateOf s x`: `s` is a state of the automaton `x`. -/
  stateOf : 2
  /-- `trans s a t`: a transition from state `s` to state `t` reading symbol `a`. -/
  trans : 3
  /-- `init s`: `s` is an initial state (of its automaton). -/
  init : 1
  /-- `final s`: `s` is a final state (of its automaton). -/
  final : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary, the same for the three semantics. -/
abbrev L (_q : Problem.Param) : FirstOrder.Language.{0, 0} := Language.rpqViews

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.rpqViews.IsRelational

fo_predicates Language.rpqViews rv

/-! ## Well-formedness -/

section WellFormedness

/-- Well-formed structures, as a Lean predicate: the elements are partitioned into
symbols, view automata, the query automaton (exactly one) and states, each state
belonging to exactly one automaton; transitions go between states of one automaton
and read a symbol; initial and final states are states; and every automaton is
deterministic (at most one initial state, at most one successor of a state by a
symbol). -/
structure WF (A : Type) [Language.rpqViews.Structure A] : Prop where
  /-- Exactly one query automaton. -/
  query_unique : ∃ x : A, RVQuery x ∧ ∀ y, RVQuery y → y = x
  /-- Every element is a symbol, a view automaton, the query automaton or a state. -/
  kind : ∀ x : A, RVSym x ∨ RVView x ∨ RVQuery x ∨ ∃ y, RVStateOf x y
  /-- Symbols, view automata and the query automaton are disjoint. -/
  disjoint : ∀ x : A, ¬ (RVSym x ∧ RVView x) ∧ ¬ (RVSym x ∧ RVQuery x) ∧ ¬ (RVView x ∧ RVQuery x)
  /-- States are neither symbols nor automata, and are states of automata. -/
  stateOf_typed : ∀ s x : A, RVStateOf s x →
    ¬ RVSym s ∧ ¬ RVView s ∧ ¬ RVQuery s ∧ (RVView x ∨ RVQuery x)
  /-- A state belongs to a single automaton. -/
  stateOf_unique : ∀ s x y : A, RVStateOf s x → RVStateOf s y → x = y
  /-- Transitions read a symbol and go between two states of the same automaton. -/
  trans_typed : ∀ s a t : A, RVTrans s a t → RVSym a ∧ ∃ x, RVStateOf s x ∧ RVStateOf t x
  /-- Initial states are states. -/
  init_typed : ∀ s : A, RVInit s → ∃ x, RVStateOf s x
  /-- Final states are states. -/
  final_typed : ∀ s : A, RVFinal s → ∃ x, RVStateOf s x
  /-- Determinism: an automaton has at most one initial state. -/
  init_det : ∀ s s' x : A, RVInit s → RVInit s' → RVStateOf s x → RVStateOf s' x → s = s'
  /-- Determinism: a state has at most one successor by each symbol. -/
  trans_det : ∀ s a t t' : A, RVTrans s a t → RVTrans s a t' → t = t'

/-- Exactly one query automaton. -/
noncomputable def wfQuery : Language.rpqViews.Sentence :=
  fo% ∃ x, rvQuery(x) ∧ ∀ y, rvQuery(y) → y ≐ x

/-- Every element is a symbol, an automaton or a state. -/
noncomputable def wfKind : Language.rpqViews.Sentence :=
  fo% ∀ x, rvSym(x) ∨ rvView(x) ∨ rvQuery(x) ∨ ∃ y, rvStateOf(x, y)

/-- Symbols, view automata and the query automaton are disjoint. -/
noncomputable def wfDisjoint : Language.rpqViews.Sentence :=
  fo% ∀ x, ¬ (rvSym(x) ∧ rvView(x)) ∧ ¬ (rvSym(x) ∧ rvQuery(x)) ∧ ¬ (rvView(x) ∧ rvQuery(x))

/-- States are neither symbols nor automata, and belong to automata. -/
noncomputable def wfStateOf : Language.rpqViews.Sentence :=
  fo% ∀ s x, rvStateOf(s, x) →
    ¬ rvSym(s) ∧ ¬ rvView(s) ∧ ¬ rvQuery(s) ∧ (rvView(x) ∨ rvQuery(x))

/-- A state belongs to a single automaton. -/
noncomputable def wfStateOfUnique : Language.rpqViews.Sentence :=
  fo% ∀ s x y, rvStateOf(s, x) → rvStateOf(s, y) → x ≐ y

/-- Transitions read a symbol and go between two states of the same automaton. -/
noncomputable def wfTrans : Language.rpqViews.Sentence :=
  fo% ∀ s a t, rvTrans(s, a, t) → rvSym(a) ∧ ∃ x, rvStateOf(s, x) ∧ rvStateOf(t, x)

/-- Initial states are states. -/
noncomputable def wfInit : Language.rpqViews.Sentence :=
  fo% ∀ s, rvInit(s) → ∃ x, rvStateOf(s, x)

/-- Final states are states. -/
noncomputable def wfFinal : Language.rpqViews.Sentence :=
  fo% ∀ s, rvFinal(s) → ∃ x, rvStateOf(s, x)

/-- Determinism: an automaton has at most one initial state. -/
noncomputable def wfInitDet : Language.rpqViews.Sentence :=
  fo% ∀ s s' x, rvInit(s) → rvInit(s') → rvStateOf(s, x) → rvStateOf(s', x) → s ≐ s'

/-- Determinism: a state has at most one successor by each symbol. -/
noncomputable def wfTransDet : Language.rpqViews.Sentence :=
  fo% ∀ s a t t', rvTrans(s, a, t) → rvTrans(s, a, t') → t ≐ t'

/-- The well-formedness sentence: the conjunction of the ten clauses above. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfQuery ⊓ wfKind ⊓ wfDisjoint ⊓ wfStateOf ⊓ wfStateOfUnique ⊓ wfTrans ⊓ wfInit ⊓
    wfFinal ⊓ wfInitDet ⊓ wfTransDet

/-- Well-formed structures: the models of `wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section Realize

variable {A : Type} [Language.rpqViews.Structure A]

theorem realize_wfSentence (q : Problem.Param) : A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, wfQuery, wfKind, wfDisjoint, wfStateOf, wfStateOfUnique, wfTrans,
    wfInit, wfFinal, wfInitDet, wfTransDet, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv, hu⟩ := h1
      exact ⟨v 0, hv, fun y hy => hu ![y] hy⟩
    · intro x
      rcases h2 ![x] with h | h | h | ⟨v, hv⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨v 0, hv⟩))
    · exact fun x => h3 ![x]
    · exact fun s x => h4 ![s, x]
    · exact fun s x y => h5 ![s, x, y]
    · intro s a t hT
      obtain ⟨hs, v, hv⟩ := h6 ![s, a, t] hT
      exact ⟨hs, v 0, hv⟩
    · intro s hs
      obtain ⟨v, hv⟩ := h7 ![s] hs
      exact ⟨v 0, hv⟩
    · intro s hs
      obtain ⟨v, hv⟩ := h8 ![s] hs
      exact ⟨v 0, hv⟩
    · exact fun s s' x => h9 ![s, s', x]
    · exact fun s a t t' => h10 ![s, a, t, t']
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨x, hx, hu⟩ := h1
      exact ⟨fun _ => x, hx, fun v hv => hu (v 0) hv⟩
    · intro v
      rcases h2 (v 0) with h | h | h | ⟨y, hy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨fun _ => y, hy⟩))
    · exact fun v => h3 (v 0)
    · exact fun v => h4 (v 0) (v 1)
    · exact fun v => h5 (v 0) (v 1) (v 2)
    · intro v hT
      obtain ⟨hs, x, hx⟩ := h6 (v 0) (v 1) (v 2) hT
      exact ⟨hs, fun _ => x, hx⟩
    · intro v hs
      obtain ⟨x, hx⟩ := h7 (v 0) hs
      exact ⟨fun _ => x, hx⟩
    · intro v hs
      obtain ⟨x, hx⟩ := h8 (v 0) hs
      exact ⟨fun _ => x, hx⟩
    · exact fun v => h9 (v 0) (v 1) (v 2)
    · exact fun v => h10 (v 0) (v 1) (v 2) (v 3)

theorem wellFormed_iff (q : Problem.Param) : wellFormed q A ↔ WF A :=
  realize_wfSentence q

end Realize

end WellFormedness



/-! ## Renaming symbols and states of concrete instances -/

section Renaming

/-- Extend a bijection of `Fin n` onto `Fin m` to a permutation of `ℕ` fixing every
number `≥ n`. -/
noncomputable def extendFin {n m : ℕ} (e : Fin n ≃ Fin m) : ℕ ≃ ℕ :=
  Equiv.Perm.subtypeCongr (p := fun x => x < n)
    ((Fin.equivSubtype.symm.trans
      (e.trans (finCongr (Fin.equiv_iff_eq.mp ⟨e⟩).symm))).trans Fin.equivSubtype)
    (Equiv.refl _)

theorem extendFin_lt {n m : ℕ} (e : Fin n ≃ Fin m) {x : ℕ} (hx : x < n) :
    extendFin e x = e ⟨x, hx⟩ := by
  unfold extendFin
  rw [Equiv.Perm.subtypeCongr.left_apply _ _ (p := fun x => x < n) hx]
  simp [Fin.equivSubtype]

theorem extendFin_ge {n m : ℕ} (e : Fin n ≃ Fin m) {x : ℕ} (hx : ¬ x < n) :
    extendFin e x = x := by
  unfold extendFin
  rw [Equiv.Perm.subtypeCongr.right_apply _ _ (p := fun x => x < n) hx]
  rfl

theorem extendFin_lt_iff {n m : ℕ} (e : Fin n ≃ Fin m) (x : ℕ) :
    extendFin e x < n ↔ x < n := by
  by_cases hx : x < n
  · rw [extendFin_lt e hx]
    have := (Fin.equiv_iff_eq.mp ⟨e⟩)
    subst this
    simp [hx]
  · rw [extendFin_ge e hx]

/-- The image of a transition under renamings `σ` of symbols and `τ` of states. -/
def renTrans (σ τ : ℕ ≃ ℕ) : ℕ × ℕ × ℕ ↪ ℕ × ℕ × ℕ :=
  (Equiv.prodCongr τ (Equiv.prodCongr σ τ)).toEmbedding

/-- `B` is `A` with its symbols renamed by `σ` and its states by `τ`. -/
def Renamed (σ τ : ℕ ≃ ℕ) (A B : Automaton) : Prop :=
  B.trans = A.trans.map (renTrans σ τ) ∧ B.initial = A.initial.map τ.toEmbedding ∧
    B.final = A.final.map τ.toEmbedding

/-- `B` recognizes the language of `A` with its symbols renamed by `σ`. -/
def LangRenamed (σ : ℕ ≃ ℕ) (A B : Automaton) : Prop :=
  ∀ w : List ℕ, B.Accepts (w.map σ) ↔ A.Accepts w

theorem Renamed.step {σ τ : ℕ ≃ ℕ} {A B : Automaton} (h : Renamed σ τ A B) (K : Set ℕ)
    (a : ℕ) : B.step (τ '' K) (σ a) = τ '' A.step K a := by
  ext p
  simp only [Automaton.step, Set.mem_image, Set.mem_ofPred_eq, h.1, Finset.mem_map, renTrans,
    Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨q₀, hq₀, rfl⟩, ⟨q₁, a₁, p₁⟩, ht, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine ⟨p₁, ⟨q₀, hq₀, ?_⟩, h3⟩
    rw [τ.injective h1, σ.injective h2] at ht
    exact ht
  · rintro ⟨p₀, ⟨q₀, hq₀, ht⟩, rfl⟩
    exact ⟨τ q₀, ⟨q₀, hq₀, rfl⟩, ⟨q₀, a, p₀⟩, ht, rfl, rfl, rfl⟩

theorem Renamed.foldl {σ τ : ℕ ≃ ℕ} {A B : Automaton} (h : Renamed σ τ A B) :
    ∀ (w : List ℕ) (K : Set ℕ), (w.map σ).foldl B.step (τ '' K) = τ '' w.foldl A.step K
  | [], _ => rfl
  | a :: w, K => by
    simp only [List.map_cons, List.foldl_cons]
    rw [h.step]
    exact h.foldl w _

theorem Renamed.langRenamed {σ τ : ℕ ≃ ℕ} {A B : Automaton} (h : Renamed σ τ A B) :
    LangRenamed σ A B := by
  intro w
  have hI : {q | q ∈ B.initial} = τ '' {q | q ∈ A.initial} := by
    ext q
    simp [h.2.1, Finset.mem_map_equiv]
  simp only [Automaton.Accepts, Automaton.reach, hI, h.foldl, h.2.2, Finset.mem_map,
    Equiv.toEmbedding_apply, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, p', hp', hpp⟩
    rw [τ.injective hpp] at hp'
    exact ⟨p, hp, hp'⟩
  · rintro ⟨p, hp, hp'⟩
    exact ⟨τ p, ⟨p, hp, rfl⟩, p, hp', rfl⟩

theorem Renamed.deterministic {σ τ : ℕ ≃ ℕ} {A B : Automaton} (h : Renamed σ τ A B)
    (hA : A.Deterministic) : B.Deterministic := by
  refine ⟨by rw [h.2.1, Finset.card_map]; exact hA.1, ?_⟩
  intro q a p p' hp hp'
  rw [h.1, Finset.mem_map] at hp hp'
  obtain ⟨⟨q₀, a₀, p₀⟩, h₀, he₀⟩ := hp
  obtain ⟨⟨q₁, a₁, p₁⟩, h₁, he₁⟩ := hp'
  simp only [renTrans, Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map,
    Prod.mk.injEq] at he₀ he₁
  obtain ⟨hq₀, ha₀, rfl⟩ := he₀
  obtain ⟨hq₁, ha₁, rfl⟩ := he₁
  have hq : q₀ = q₁ := τ.injective (hq₀.trans hq₁.symm)
  have ha : a₀ = a₁ := σ.injective (ha₀.trans ha₁.symm)
  subst hq ha
  rw [hA.2 q₀ a₀ p₀ p₁ h₀ h₁]

/-- Relabel the edges of a database by a permutation `σ` of the symbols. -/
def relabelDB (σ : ℕ ≃ ℕ) (D : Database) : Database :=
  { D with lbl := fun e => (D.lbl e).map σ.toEmbedding }

/-- Relabel the edge label recorded in one step of a walk by a permutation `σ` of the
symbols. -/
def relabelStep (σ : ℕ ≃ ℕ) (s : ℕ × Finset ℕ × ℕ) : ℕ × Finset ℕ × ℕ :=
  (s.1, s.2.1.map σ.toEmbedding, s.2.2)

/-- Relabel the edge labels recorded along a walk by a permutation `σ` of the symbols. -/
def relabelWalk (σ : ℕ ≃ ℕ) (π : Walk) : Walk :=
  ⟨π.start, π.steps.map (relabelStep σ)⟩

theorem finset_map_symm_map (σ : ℕ ≃ ℕ) (s : Finset ℕ) :
    (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
  rw [Finset.map_map]
  convert Finset.map_refl
  ext x
  simp

theorem relabelDB_symm (σ : ℕ ≃ ℕ) (D : Database) :
    relabelDB σ (relabelDB σ.symm D) = D := by
  have := finset_map_symm_map σ.symm
  simp only [Equiv.symm_symm] at this
  cases D
  simp [relabelDB, this]

theorem relabelWalk_symm (σ : ℕ ≃ ℕ) (π : Walk) :
    relabelWalk σ (relabelWalk σ.symm π) = π := by
  have := finset_map_symm_map σ.symm
  simp only [Equiv.symm_symm] at this
  cases π with
  | mk start steps =>
    simp only [relabelWalk, List.map_map, Walk.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id steps]
    apply List.map_congr_left
    intro s _
    simp [relabelStep, this]

theorem relabelDB_wellFormed {σ : ℕ ≃ ℕ} {k : ℕ} (hσ : ∀ a, σ a < k ↔ a < k)
    {D : Database} : (relabelDB σ D).WellFormed k ↔ D.WellFormed k := by
  simp only [Database.WellFormed, relabelDB, Finset.mem_map, Equiv.toEmbedding_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hσ]

theorem stepsIn_relabel (σ : ℕ ≃ ℕ) (D : Database) :
    ∀ (x : ℕ) (l : List (ℕ × Finset ℕ × ℕ)),
      Walk.StepsIn (relabelDB σ D) x (l.map (relabelStep σ)) ↔ Walk.StepsIn D x l
  | _, [] => Iff.rfl
  | x, (e, L, y) :: rest => by
    simp only [List.map_cons, relabelStep, Walk.StepsIn]
    rw [stepsIn_relabel σ D y rest]
    simp only [relabelDB]
    rw [(Finset.map_injective σ.toEmbedding).eq_iff]

theorem lastFrom_relabel (σ : ℕ ≃ ℕ) :
    ∀ (x : ℕ) (l : List (ℕ × Finset ℕ × ℕ)),
      Walk.lastFrom x (l.map (relabelStep σ)) = Walk.lastFrom x l
  | _, [] => rfl
  | _, (_, _, y) :: rest => lastFrom_relabel σ y rest

@[simp] theorem src_relabel (σ : ℕ ≃ ℕ) (π : Walk) : (relabelWalk σ π).src = π.src := rfl

@[simp] theorem tgt_relabel (σ : ℕ ≃ ℕ) (π : Walk) : (relabelWalk σ π).tgt = π.tgt :=
  lastFrom_relabel σ _ _

@[simp] theorem len_relabel (σ : ℕ ≃ ℕ) (π : Walk) : (relabelWalk σ π).len = π.len :=
  List.length_map _

theorem isTrail_relabel (σ : ℕ ≃ ℕ) (π : Walk) : (relabelWalk σ π).IsTrail ↔ π.IsTrail := by
  simp only [Walk.IsTrail, relabelWalk, List.map_map]
  rfl

theorem isIn_relabel (σ : ℕ ≃ ℕ) (D : Database) (π : Walk) :
    (relabelWalk σ π).IsIn (relabelDB σ D) ↔ π.IsIn D := by
  simp only [Walk.IsIn, relabelWalk]
  rw [stepsIn_relabel]
  rfl

theorem hasLabel_relabel (σ : ℕ ≃ ℕ) (π : Walk) (w : List ℕ) :
    (relabelWalk σ π).HasLabel w ↔ π.HasLabel (w.map σ.symm) := by
  simp only [Walk.HasLabel, relabelWalk, List.forall₂_map_right_iff, List.forall₂_map_left_iff,
    relabelStep, Finset.mem_map_equiv]

theorem matches_relabel {σ : ℕ ≃ ℕ} {A B : Automaton} (h : LangRenamed σ A B) (π : Walk) :
    (relabelWalk σ π).Matches B ↔ π.Matches A := by
  simp only [Walk.Matches, hasLabel_relabel]
  constructor
  · rintro ⟨w, hw, hB⟩
    refine ⟨w.map σ.symm, hw, (h _).mp ?_⟩
    rw [List.map_map]
    convert hB
    ext
    simp
  · rintro ⟨w, hw, hA⟩
    refine ⟨w.map σ, ?_, (h w).mpr hA⟩
    rw [List.map_map]
    convert hw
    ext
    simp

theorem mem_matchSet_relabel {σ : ℕ ≃ ℕ} {A B : Automaton} (h : LangRenamed σ A B)
    (D : Database) (π : Walk) :
    relabelWalk σ π ∈ matchSet B (relabelDB σ D) ↔ π ∈ matchSet A D := by
  simp only [matchSet, Set.mem_ofPred_eq, isIn_relabel, matches_relabel h]

theorem mem_answers_relabel (X : Semantics) {σ : ℕ ≃ ℕ} {A B : Automaton}
    (h : LangRenamed σ A B) (D : Database) (π : Walk) :
    relabelWalk σ π ∈ answers X B (relabelDB σ D) ↔ π ∈ answers X A D := by
  cases X with
  | walk => exact mem_matchSet_relabel h D π
  | trail =>
    simp only [answers, Set.mem_ofPred_eq]
    rw [mem_matchSet_relabel h, isTrail_relabel]
  | short =>
    simp only [answers, Set.mem_ofPred_eq]
    rw [mem_matchSet_relabel h]
    refine and_congr Iff.rfl ⟨fun H π' hπ' hs ht => ?_, fun H π' hπ' hs ht => ?_⟩
    · have := H (relabelWalk σ π') ((mem_matchSet_relabel h D π').mpr hπ')
        (by simpa using hs) (by simpa using ht)
      simpa using this
    · obtain ⟨π'', rfl⟩ : ∃ π'', π' = relabelWalk σ π'' := ⟨_, (relabelWalk_symm σ π').symm⟩
      have := H π'' ((mem_matchSet_relabel h D _).mp hπ') (by simpa using hs)
        (by simpa using ht)
      simpa using this

theorem answers_relabel_eq_iff (X : Semantics) {σ : ℕ ≃ ℕ} {A B : Automaton}
    (h : LangRenamed σ A B) (D₁ D₂ : Database) :
    answers X B (relabelDB σ D₁) = answers X B (relabelDB σ D₂) ↔
      answers X A D₁ = answers X A D₂ := by
  constructor
  · intro hB
    ext π
    rw [← mem_answers_relabel X h, ← mem_answers_relabel X h, hB]
  · intro hA
    ext π
    rw [← relabelWalk_symm σ π, mem_answers_relabel X h, mem_answers_relabel X h, hA]

/-- Determinacy is preserved by a renaming of the symbols that maps the alphabet onto
itself, applied to every automaton (the order of the view does not matter). -/
theorem determines_of_langRenamed (X : Semantics) {k : ℕ} {σ : ℕ ≃ ℕ}
    (hσ : ∀ a, σ a < k ↔ a < k) {V V' : List Automaton} {Q Q' : Automaton}
    (hV : ∀ A ∈ V, ∃ B ∈ V', LangRenamed σ A B) (hQ : LangRenamed σ Q Q')
    (h : Determines X k V Q) : Determines X k V' Q' := by
  intro D₁ D₂ hD₁ hD₂ hagree
  have hσ' : ∀ a, σ.symm a < k ↔ a < k := fun a => by
    rw [← hσ, Equiv.apply_symm_apply]
  have key := h (relabelDB σ.symm D₁) (relabelDB σ.symm D₂)
    ((relabelDB_wellFormed hσ').mpr hD₁) ((relabelDB_wellFormed hσ').mpr hD₂)
    (fun A hA => by
      obtain ⟨B, hB, hAB⟩ := hV A hA
      rw [← answers_relabel_eq_iff X hAB, relabelDB_symm, relabelDB_symm]
      exact hagree B hB)
  rw [← answers_relabel_eq_iff X hQ, relabelDB_symm, relabelDB_symm] at key
  exact key

end Renaming


/-! ## Presentations of concrete instances, and the problem on structures -/

section Presentations

/-- The automata of an instance, indexed by `Option (Fin n)` where `n` is the length of
the view: `none` is the query automaton, `some r` the `r`-th view automaton. -/
def aut (i : Instance) : Option (Fin i.view.length) → Automaton
  | none => i.query
  | some r => i.view[r]

theorem aut_some_mem (i : Instance) (r : Fin i.view.length) : aut i (some r) ∈ i.view :=
  List.getElem_mem _

theorem exists_aut_of_mem {i : Instance} {A : Automaton} (h : A ∈ i.view) :
    ∃ r, aut i (some r) = A := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨n, hn⟩, rfl⟩

theorem wellFormed_iff_aut (i : Instance) :
    i.WellFormed ↔ ∀ o, (aut i o).WellFormed i.numSymbols := by
  constructor
  · rintro ⟨hV, hQ⟩ (_ | r)
    · exact hQ
    · exact hV _ (aut_some_mem i r)
  · intro h
    refine ⟨fun A hA => ?_, h none⟩
    obtain ⟨r, rfl⟩ := exists_aut_of_mem hA
    exact h _

theorem deterministic_iff_aut (i : Instance) :
    i.Deterministic ↔ ∀ o, (aut i o).Deterministic := by
  constructor
  · rintro ⟨hV, hQ⟩ (_ | r)
    · exact hQ
    · exact hV _ (aut_some_mem i r)
  · intro h
    refine ⟨fun A hA => ?_, h none⟩
    obtain ⟨r, rfl⟩ := exists_aut_of_mem hA
    exact h _

variable {A : Type} [Language.rpqViews.Structure A]

/-- A reading of the structure `A` as the concrete instance `i`: an injective numbering
`sym` of the symbols of `A` by `0, …, |Σ| - 1`, the query automaton `qry`, an injective
numbering `vw` of the view automata of `A` by the positions `0, …, n - 1` of the view, and
for each automaton `o` of `i` an injective numbering `st o` of the states of the
corresponding automaton of `A` by `0, …, |S| - 1`, such that the transitions, initial
states and final states of the automata of `i` are exactly those of `A`, read through
these numberings. -/
structure Presentation (i : Instance) (A : Type) [Language.rpqViews.Structure A] where
  /-- The symbol numbered `a`. -/
  sym : ℕ → A
  /-- The query automaton. -/
  qry : A
  /-- The view automaton at position `r` of the view. -/
  vw : ℕ → A
  /-- The state numbered `p` of the automaton `o`. -/
  st : Option (Fin i.view.length) → ℕ → A
  /-- The numbering of the symbols is injective. -/
  sym_inj : ∀ a < i.numSymbols, ∀ b < i.numSymbols, sym a = sym b → a = b
  /-- The numbered symbols are exactly the symbols of `A`. -/
  sym_iff : ∀ x, RVSym x ↔ ∃ a < i.numSymbols, sym a = x
  /-- `qry` is the only query automaton of `A`. -/
  qry_iff : ∀ x, RVQuery x ↔ x = qry
  /-- The numbering of the view automata is injective. -/
  vw_inj : ∀ r < i.view.length, ∀ r' < i.view.length, vw r = vw r' → r = r'
  /-- The numbered view automata are exactly the view automata of `A`. -/
  vw_iff : ∀ x, RVView x ↔ ∃ r < i.view.length, vw r = x
  /-- The numbering of the states of each automaton is injective. -/
  st_inj : ∀ o, ∀ p < (aut i o).numStates, ∀ p' < (aut i o).numStates,
    st o p = st o p' → p = p'
  /-- The numbered states of the automaton `o` are exactly the states of the
  corresponding automaton of `A`. -/
  st_iff : ∀ o s, RVStateOf s (o.elim qry fun r => vw r) ↔
    ∃ p < (aut i o).numStates, st o p = s
  /-- The transitions of the automaton `o` are those of `A`. -/
  trans_iff : ∀ o, ∀ p < (aut i o).numStates, ∀ a < i.numSymbols,
    ∀ p' < (aut i o).numStates,
      ((p, a, p') ∈ (aut i o).trans ↔ RVTrans (st o p) (sym a) (st o p'))
  /-- The initial states of the automaton `o` are those of `A`. -/
  init_iff : ∀ o, ∀ p < (aut i o).numStates, (p ∈ (aut i o).initial ↔ RVInit (st o p))
  /-- The final states of the automaton `o` are those of `A`. -/
  final_iff : ∀ o, ∀ p < (aut i o).numStates, (p ∈ (aut i o).final ↔ RVFinal (st o p))

/-- The structure `A` presents the instance `i`: `i` is well formed and `A` can be read
as `i` (`Presentation`). -/
def Presents (i : Instance) (A : Type) [Language.rpqViews.Structure A] : Prop :=
  i.WellFormed ∧ Nonempty (Presentation i A)

section Transport

variable {B : Type} [Language.rpqViews.Structure B]

theorem relMap_equiv₃' (e : A ≃[Language.rpqViews] B) (r : Language.rpqViews.Relations 3)
    (a b c : A) : RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

theorem rel1_symm (e : A ≃[Language.rpqViews] B) {R : Language.rpqViews.Relations 1} (x : B) :
    RelMap R ![x] ↔ RelMap R ![e.symm x] := by
  have := relMap_equiv₁ e R (e.symm x)
  rw [e.apply_symm_apply] at this
  exact this.symm

theorem rel2_symm (e : A ≃[Language.rpqViews] B) {R : Language.rpqViews.Relations 2} (x : B)
    (y : A) : RelMap R ![x, e y] ↔ RelMap R ![e.symm x, y] := by
  have := relMap_equiv₂ e R (e.symm x) y
  rw [e.apply_symm_apply] at this
  exact this.symm

/-- A presentation transported along an isomorphism. -/
def Presentation.map {i : Instance} (P : Presentation i A) (e : A ≃[Language.rpqViews] B) :
    Presentation i B where
  sym a := e (P.sym a)
  qry := e P.qry
  vw r := e (P.vw r)
  st o p := e (P.st o p)
  sym_inj a ha b hb h := P.sym_inj a ha b hb (e.injective h)
  sym_iff x := (rel1_symm e x).trans ((P.sym_iff (e.symm x)).trans
    (exists_congr fun _ => and_congr Iff.rfl e.toEquiv.eq_symm_apply))
  qry_iff x := (rel1_symm e x).trans ((P.qry_iff (e.symm x)).trans e.toEquiv.symm_apply_eq)
  vw_inj r hr r' hr' h := P.vw_inj r hr r' hr' (e.injective h)
  vw_iff x := (rel1_symm e x).trans ((P.vw_iff (e.symm x)).trans
    (exists_congr fun _ => and_congr Iff.rfl e.toEquiv.eq_symm_apply))
  st_inj o p hp p' hp' h := P.st_inj o p hp p' hp' (e.injective h)
  st_iff o s := by
    have h1 : (o.elim (e P.qry) fun r => e (P.vw r)) = e (o.elim P.qry fun r => P.vw r) := by
      cases o <;> rfl
    rw [h1]
    exact (rel2_symm e s _).trans ((P.st_iff o (e.symm s)).trans
      (exists_congr fun _ => and_congr Iff.rfl e.toEquiv.eq_symm_apply))
  trans_iff o p hp a ha p' hp' := (P.trans_iff o p hp a ha p' hp').trans
    (relMap_equiv₃' e _ _ _ _)
  init_iff o p hp := (P.init_iff o p hp).trans (relMap_equiv₁ e _ _)
  final_iff o p hp := (P.final_iff o p hp).trans (relMap_equiv₁ e _ _)

theorem Presents.map {i : Instance} (h : Presents i A) (e : A ≃[Language.rpqViews] B) :
    Presents i B :=
  ⟨h.1, ⟨h.2.some.map e⟩⟩

end Transport

omit [Language.rpqViews.Structure A] in
/-- Two injective numberings of the same set, by `0, …, k - 1` and `0, …, k' - 1`, give
`k = k'` and a permutation of `ℕ` mapping the first numbering onto the second. -/
theorem numbering_unique {Pr : A → Prop} {k k' : ℕ} {f g : ℕ → A}
    (hf : ∀ a < k, ∀ b < k, f a = f b → a = b) (hfi : ∀ x, Pr x ↔ ∃ a < k, f a = x)
    (hg : ∀ a < k', ∀ b < k', g a = g b → a = b) (hgi : ∀ x, Pr x ↔ ∃ a < k', g a = x) :
    k = k' ∧ ∃ e : ℕ ≃ ℕ, (∀ a, e a < k ↔ a < k) ∧ ∀ a < k, g (e a) = f a := by
  have hex : ∀ a : Fin k, ∃ b : Fin k', g b = f a := fun a => by
    obtain ⟨b, hb, he⟩ := (hgi (f a)).mp ((hfi (f a)).mpr ⟨a, a.2, rfl⟩)
    exact ⟨⟨b, hb⟩, he⟩
  choose φ hφ using hex
  have inj : Function.Injective φ := fun a b h =>
    Fin.ext (hf a a.2 b b.2 (by rw [← hφ a, ← hφ b, h]))
  have surj : Function.Surjective φ := fun b => by
    obtain ⟨a, ha, he⟩ := (hfi (g b)).mp ((hgi _).mpr ⟨b, b.2, rfl⟩)
    refine ⟨⟨a, ha⟩, Fin.ext (hg _ (φ _).2 _ b.2 ?_)⟩
    rw [hφ]
    exact he
  let E := Equiv.ofBijective φ ⟨inj, surj⟩
  refine ⟨Fin.equiv_iff_eq.mp ⟨E⟩, extendFin E, extendFin_lt_iff E, fun a ha => ?_⟩
  rw [extendFin_lt E ha]
  exact hφ ⟨a, ha⟩

/-- Automata related by bijections of their states and of the alphabet that preserve
transitions, initial and final states are renamings of each other. -/
theorem renamed_of_corr {A₁ A₂ : Automaton} {k : ℕ} (h₁ : A₁.WellFormed k)
    (h₂ : A₂.WellFormed k) {σ τ : ℕ ≃ ℕ} (hσ : ∀ a, σ a < k ↔ a < k)
    (hτ : ∀ p, τ p < A₁.numStates ↔ p < A₁.numStates) (hn : A₁.numStates = A₂.numStates)
    (htr : ∀ p < A₁.numStates, ∀ a < k, ∀ p' < A₁.numStates,
      ((p, a, p') ∈ A₁.trans ↔ (τ p, σ a, τ p') ∈ A₂.trans))
    (hin : ∀ p < A₁.numStates, (p ∈ A₁.initial ↔ τ p ∈ A₂.initial))
    (hfi : ∀ p < A₁.numStates, (p ∈ A₁.final ↔ τ p ∈ A₂.final)) :
    Renamed σ τ A₁ A₂ := by
  have hτ' : ∀ x, x < A₁.numStates → τ.symm x < A₁.numStates := fun x hx => by
    rw [← hτ, Equiv.apply_symm_apply]
    exact hx
  have hσ' : ∀ x, x < k → σ.symm x < k := fun x hx => by
    rw [← hσ, Equiv.apply_symm_apply]
    exact hx
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y, z⟩
    rw [Finset.mem_map]
    constructor
    · intro hxyz
      obtain ⟨hx, hy, hz⟩ := h₂.1 _ hxyz
      rw [← hn] at hx hz
      refine ⟨(τ.symm x, σ.symm y, τ.symm z), ?_, ?_⟩
      · rw [htr _ (hτ' x hx) _ (hσ' y hy) _ (hτ' z hz)]
        simpa using hxyz
      · simp [renTrans]
    · rintro ⟨⟨p, a, p'⟩, hmem, heq⟩
      obtain ⟨hp, ha, hp'⟩ := h₁.1 _ hmem
      rw [← heq]
      exact (htr p hp a ha p' hp').mp hmem
  · ext x
    rw [Finset.mem_map_equiv]
    constructor
    · intro hx
      have hxn : x < A₁.numStates := hn ▸ h₂.2.1 x hx
      rw [hin _ (hτ' x hxn), Equiv.apply_symm_apply]
      exact hx
    · intro hx
      have := (hin _ (h₁.2.1 _ hx)).mp hx
      rwa [Equiv.apply_symm_apply] at this
  · ext x
    rw [Finset.mem_map_equiv]
    constructor
    · intro hx
      have hxn : x < A₁.numStates := hn ▸ h₂.2.2 x hx
      rw [hfi _ (hτ' x hxn), Equiv.apply_symm_apply]
      exact hx
    · intro hx
      have := (hfi _ (h₁.2.2 _ hx)).mp hx
      rwa [Equiv.apply_symm_apply] at this

/-- **Two instances presented by the same structure have the same answer.** -/
theorem isYes_of_presents (X : Param) {i j : Instance} (hi : Presents i A) (hj : Presents j A)
    (h : IsYes X i) : IsYes X j := by
  obtain ⟨hwi, ⟨P⟩⟩ := hi
  obtain ⟨hwj, ⟨Q⟩⟩ := hj
  obtain ⟨hk, eσ, heσ, hsym⟩ := numbering_unique P.sym_inj P.sym_iff Q.sym_inj Q.sym_iff
  obtain ⟨hm, ev, hev, hvw⟩ := numbering_unique P.vw_inj P.vw_iff Q.vw_inj Q.vw_iff
  have hq : Q.qry = P.qry := ((Q.qry_iff P.qry).mp ((P.qry_iff P.qry).mpr rfl)).symm
  -- the automaton of `j` corresponding to the automaton `o` of `i`
  let omap : Option (Fin i.view.length) → Option (Fin j.view.length) :=
    Option.map fun r => ⟨ev r, hm ▸ (hev r).mpr r.2⟩
  have helem : ∀ o, ((omap o).elim Q.qry fun r => Q.vw r) = o.elim P.qry fun r => P.vw r := by
    rintro (_ | r)
    · exact hq
    · exact hvw r r.2
  have hst : ∀ o, (aut i o).numStates = (aut j (omap o)).numStates ∧
      ∃ eτ : ℕ ≃ ℕ, (∀ p, eτ p < (aut i o).numStates ↔ p < (aut i o).numStates) ∧
        ∀ p < (aut i o).numStates, Q.st (omap o) (eτ p) = P.st o p := fun o =>
    numbering_unique (P.st_inj o) (P.st_iff o) (Q.st_inj (omap o))
      (fun s => by rw [← Q.st_iff, helem])
  have hren : ∀ o, ∃ eτ, Renamed eσ eτ (aut i o) (aut j (omap o)) := fun o => by
    obtain ⟨hn, eτ, heτ, hstt⟩ := hst o
    refine ⟨eτ, renamed_of_corr ((wellFormed_iff_aut i).mp hwi o)
      (hk ▸ (wellFormed_iff_aut j).mp hwj (omap o)) heσ heτ hn ?_ ?_ ?_⟩
    · intro p hp a ha p' hp'
      rw [P.trans_iff o p hp a ha p' hp', Q.trans_iff (omap o) _ (hn ▸ (heτ p).mpr hp) _
        (hk ▸ (heσ a).mpr ha) _ (hn ▸ (heτ p').mpr hp'), hstt p hp, hstt p' hp', hsym a ha]
    · intro p hp
      rw [P.init_iff o p hp, Q.init_iff (omap o) _ (hn ▸ (heτ p).mpr hp), hstt p hp]
    · intro p hp
      rw [P.final_iff o p hp, Q.final_iff (omap o) _ (hn ▸ (heτ p).mpr hp), hstt p hp]
  have hsurj : ∀ o', ∃ o, omap o = o' := by
    rintro (_ | r')
    · exact ⟨none, rfl⟩
    · have hr : ev.symm r' < i.view.length := by
        rw [← hev, Equiv.apply_symm_apply, hm]
        exact r'.2
      refine ⟨some ⟨ev.symm r', hr⟩, ?_⟩
      simp [omap]
  obtain ⟨-, hdet, hdetm⟩ := h
  refine ⟨hwj, (deterministic_iff_aut j).mpr fun o' => ?_, ?_⟩
  · obtain ⟨o, rfl⟩ := hsurj o'
    obtain ⟨eτ, hr⟩ := hren o
    exact hr.deterministic ((deterministic_iff_aut i).mp hdet o)
  · have hσk : ∀ a, eσ a < i.numSymbols ↔ a < i.numSymbols := heσ
    have := determines_of_langRenamed X hσk (V := i.view) (V' := j.view) (Q := i.query)
      (Q' := j.query) (fun A hA => by
        obtain ⟨r, rfl⟩ := exists_aut_of_mem hA
        obtain ⟨eτ, hr⟩ := hren (some r)
        exact ⟨_, aut_some_mem j _, hr.langRenamed⟩)
      (by obtain ⟨eτ, hr⟩ := hren none; exact hr.langRenamed) hdetm
    rwa [hk] at this

/-- "Query determinacy under semantics `q`", with deterministic automata, on structures:
the structure presents (`Presents`) a concrete yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ i, Presents i A ∧ IsYes q i
  iso_invariant e := ⟨fun ⟨i, hp, hy⟩ => ⟨i, hp.map e, hy⟩,
    fun ⟨i, hp, hy⟩ => ⟨i, hp.map e.symm, hy⟩⟩

theorem problem_iff_of_presents (q : Problem.Param) {i : Instance} (h : Presents i A) :
    problem q A ↔ IsYes q i :=
  ⟨fun ⟨_, hj, hy⟩ => isYes_of_presents q hj h hy, fun hy => ⟨i, h, hy⟩⟩

end Presentations

/-! ## The encoding -/

section Encoding

/-- One more than the largest state identifier occurring in a transition, initial state or
final state of `A` (`0` if there is none). -/
def stateBound (A : Automaton) : ℕ :=
  max (A.trans.sup fun t => max t.1 t.2.2 + 1) (max (A.initial.sup (· + 1)) (A.final.sup (· + 1)))

/-- One more than the largest symbol occurring in a transition of `A` (`0` if none). -/
def symBoundAut (A : Automaton) : ℕ :=
  A.trans.sup fun t => t.2.1 + 1

/-- One more than the largest symbol occurring in a transition of the instance. -/
def symBound (i : Instance) : ℕ :=
  Finset.univ.sup fun o => symBoundAut (aut i o)

/-- The number of state identifiers of `A` in the encoding: the states `0, …, |S| - 1`,
followed by the out-of-range identifiers that occur in `A`, capped at the size of `A`.
For a well-formed automaton this is `|S|`. -/
def stateIds (A : Automaton) : ℕ :=
  min (max A.numStates (stateBound A)) A.size

/-- The number of symbol identifiers in the encoding: the symbols `0, …, |Σ| - 1`, followed
by the out-of-range symbols that occur in the instance, capped at the size of the
instance. For a well-formed instance this is `|Σ|`. -/
def symIds (i : Instance) : ℕ :=
  min (max i.numSymbols (symBound i)) (Problem.size i)

/-- A state identifier of `A`, capped to the identifiers of the encoding. -/
def capState (A : Automaton) (x : ℕ) : ℕ := min x (stateIds A - 1)

/-- A symbol of the instance, capped to the identifiers of the encoding. -/
def capSym (i : Instance) (x : ℕ) : ℕ := min x (symIds i - 1)

/-- The universe encoding an instance: its symbol identifiers, its automata (the query
`none` and the view automata `some r`), and the state identifiers of each automaton. -/
abbrev Univ (i : Instance) : Type :=
  Fin (symIds i) ⊕ Option (Fin i.view.length) ⊕
    (Σ o : Option (Fin i.view.length), Fin (stateIds (aut i o)))

/-- The encoder: the relations of the structure encoding an instance. A symbol identifier
`a` is a symbol iff `a < |Σ|`; the automaton `some r` is a view automaton, `none` is the
query automaton; the state identifier `p` of the automaton `o` is a state of `o` iff
`p < |S|`; transitions, initial and final states are those of the automata, with their
identifiers capped (`capState`, `capSym`). -/
def encRel (i : Instance) : ∀ {n : ℕ}, Language.rpqViews.Relations n → (Fin n → Univ i) → Bool
  | _, .sym, x => match x 0 with
    | .inl a => decide (a.1 < i.numSymbols)
    | _ => false
  | _, .view, x => match x 0 with
    | .inr (.inl (some _)) => true
    | _ => false
  | _, .query, x => match x 0 with
    | .inr (.inl none) => true
    | _ => false
  | _, .stateOf, x => match x 0, x 1 with
    | .inr (.inr s), .inr (.inl o) => decide (s.1 = o ∧ s.2.1 < (aut i s.1).numStates)
    | _, _ => false
  | _, .trans, x => match x 0, x 1, x 2 with
    | .inr (.inr s), .inl a, .inr (.inr t) =>
      decide (s.1 = t.1 ∧ ∃ e ∈ (aut i s.1).trans, capState (aut i s.1) e.1 = s.2.1 ∧
        capSym i e.2.1 = a.1 ∧ capState (aut i s.1) e.2.2 = t.2.1)
    | _, _, _ => false
  | _, .init, x => match x 0 with
    | .inr (.inr s) => decide (∃ p ∈ (aut i s.1).initial, capState (aut i s.1) p = s.2.1)
    | _ => false
  | _, .final, x => match x 0 with
    | .inr (.inr s) => decide (∃ p ∈ (aut i s.1).final, capState (aut i s.1) p = s.2.1)
    | _ => false

/-! ### Arithmetic of the encoding -/

theorem numStates_lt_size (A : Automaton) : A.numStates < A.size := by
  unfold Automaton.size
  omega

theorem numSymbols_lt_size (i : Instance) : i.numSymbols < Problem.size i := by
  unfold Problem.size
  omega

theorem sum_aut_size (i : Instance) :
    ∑ o, (aut i o).size = i.query.size + (i.view.map Automaton.size).sum := by
  rw [Fintype.sum_option]
  simp [aut]

theorem sum_aut_size_lt (i : Instance) : ∑ o, (aut i o).size < Problem.size i := by
  rw [sum_aut_size]
  unfold Problem.size
  omega

theorem length_le_sum_size (l : List Automaton) : l.length ≤ (l.map Automaton.size).sum := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := (numStates_lt_size A)
    omega

theorem aut_size_le (i : Instance) (o : Option (Fin i.view.length)) :
    (aut i o).size ≤ Problem.size i := by
  have h := sum_aut_size_lt i
  have := Finset.single_le_sum (f := fun o => (aut i o).size) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ o)
  omega

theorem le_stateBound_trans {A : Automaton} {t : ℕ × ℕ × ℕ} (ht : t ∈ A.trans) :
    t.1 < stateBound A ∧ t.2.2 < stateBound A := by
  have := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => max t.1 t.2.2 + 1) ht
  unfold stateBound
  omega

theorem le_stateBound_initial {A : Automaton} {p : ℕ} (hp : p ∈ A.initial) :
    p < stateBound A := by
  have := Finset.le_sup (f := (· + 1)) hp
  unfold stateBound
  omega

theorem le_stateBound_final {A : Automaton} {p : ℕ} (hp : p ∈ A.final) :
    p < stateBound A := by
  have := Finset.le_sup (f := (· + 1)) hp
  unfold stateBound
  omega

theorem lt_symBound {i : Instance} {o : Option (Fin i.view.length)} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ (aut i o).trans) : t.2.1 < symBound i := by
  have h1 := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.1 + 1) ht
  have h2 := Finset.le_sup (f := fun o => symBoundAut (aut i o)) (Finset.mem_univ o)
  simp only [symBoundAut] at h1 h2
  unfold symBound
  simp only [symBoundAut]
  omega

theorem stateBound_le {A : Automaton} {k : ℕ} (h : A.WellFormed k) :
    stateBound A ≤ A.numStates := by
  unfold stateBound
  refine max_le (Finset.sup_le fun t ht => ?_) (max_le (Finset.sup_le fun p hp => ?_)
    (Finset.sup_le fun p hp => ?_))
  · have := h.1 t ht
    omega
  · exact h.2.1 p hp
  · exact h.2.2 p hp

theorem symBound_le {i : Instance} (h : i.WellFormed) : symBound i ≤ i.numSymbols := by
  unfold symBound
  refine Finset.sup_le fun o _ => Finset.sup_le fun t ht => ?_
  have := ((wellFormed_iff_aut i).mp h o).1 t ht
  omega

theorem stateIds_eq {A : Automaton} {k : ℕ} (h : A.WellFormed k) :
    stateIds A = A.numStates := by
  have h1 := stateBound_le h
  have h2 := numStates_lt_size A
  unfold stateIds
  omega

theorem symIds_eq {i : Instance} (h : i.WellFormed) : symIds i = i.numSymbols := by
  have h1 := symBound_le h
  have h2 := numSymbols_lt_size i
  unfold symIds
  omega

theorem numStates_le_stateIds (A : Automaton) : A.numStates ≤ stateIds A := by
  have := numStates_lt_size A
  unfold stateIds
  omega

theorem numSymbols_le_symIds (i : Instance) : i.numSymbols ≤ symIds i := by
  have := numSymbols_lt_size i
  unfold symIds
  omega

/-- Capping an identifier `x < b` with `n < z`, to `min x (min (max n b) z - 1)`: the
result is an identifier, it is `< n` iff `x` is, and it is `x` when `x < n`. -/
theorem cap_spec {n b z x : ℕ} (hn : n < z) (hx : x < b) :
    min x (min (max n b) z - 1) < min (max n b) z ∧
      (min x (min (max n b) z - 1) < n ↔ x < n) := by
  omega

theorem cap_of_lt {n b z x : ℕ} (hn : n < z) (hx : x < n) :
    min x (min (max n b) z - 1) = x := by
  omega

theorem capState_spec {A : Automaton} {x : ℕ} (hx : x < stateBound A) :
    capState A x < stateIds A ∧ (capState A x < A.numStates ↔ x < A.numStates) :=
  cap_spec (numStates_lt_size A) hx

theorem capState_of_lt {A : Automaton} {x : ℕ} (hx : x < A.numStates) : capState A x = x :=
  cap_of_lt (numStates_lt_size A) hx

theorem capSym_spec {i : Instance} {x : ℕ} (hx : x < symBound i) :
    capSym i x < symIds i ∧ (capSym i x < i.numSymbols ↔ x < i.numSymbols) :=
  cap_spec (numSymbols_lt_size i) hx

theorem capSym_of_lt {i : Instance} {x : ℕ} (hx : x < i.numSymbols) : capSym i x = x :=
  cap_of_lt (numSymbols_lt_size i) hx

/-! ### Size bounds -/

theorem card_univ (i : Instance) :
    Nat.card (Univ i) = symIds i + (i.view.length + 1) + ∑ o, stateIds (aut i o) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_option, Fintype.card_fin]
  ring

theorem bits_le (x : ℕ) : bits x ≤ x + 1 := by
  unfold bits
  have : Nat.size x ≤ x := Nat.size_le.mpr (Nat.lt_two_pow_self)
  omega

/-- The size of an automaton of the instance is polynomial in the number of its state
identifiers and of the symbol identifiers. -/
theorem aut_size_le_card (i : Instance) (o : Option (Fin i.view.length)) (C : ℕ)
    (hM : stateIds (aut i o) ≤ C) (hK : symIds i ≤ C) :
    (aut i o).size ≤ 7 * (C + 1) ^ 4 := by
  set A := aut i o with hA
  by_cases hcapA : A.size ≤ max A.numStates (stateBound A)
  · have : stateIds A = A.size := by unfold stateIds; omega
    have : C ≤ (C + 1) ^ 4 := by
      calc C ≤ C + 1 := Nat.le_succ C
        _ = (C + 1) ^ 1 := (pow_one _).symm
        _ ≤ (C + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos C) (by norm_num)
    omega
  by_cases hcapI : Problem.size i ≤ max i.numSymbols (symBound i)
  · have : symIds i = Problem.size i := by unfold symIds; omega
    have : A.size ≤ Problem.size i := aut_size_le i o
    have : C ≤ (C + 1) ^ 4 := by
      calc C ≤ C + 1 := Nat.le_succ C
        _ = (C + 1) ^ 1 := (pow_one _).symm
        _ ≤ (C + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos C) (by norm_num)
    omega
  -- no capping: every identifier is below `M = stateIds A ≤ C` or `K = symIds i ≤ C`
  have hMeq : stateIds A = max A.numStates (stateBound A) := by unfold stateIds; omega
  have hKeq : symIds i = max i.numSymbols (symBound i) := by unfold symIds; omega
  have hn : A.numStates ≤ C := by omega
  have htr : ∀ t ∈ A.trans, t.1 < C ∧ t.2.1 < C ∧ t.2.2 < C := fun t ht => by
    have := le_stateBound_trans ht
    have := lt_symBound (o := o) ht
    omega
  have hcard : A.trans.card ≤ C * (C * C) := by
    have hsub : A.trans ⊆ Finset.range C ×ˢ (Finset.range C ×ˢ Finset.range C) := by
      intro t ht
      have := htr t ht
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    simpa [Finset.card_product] using this
  have hsumT : A.trans.sum (fun t => bits t.1 + bits t.2.1 + bits t.2.2) ≤
      A.trans.card * (3 * C) := by
    have := Finset.sum_le_card_nsmul A.trans (fun t => bits t.1 + bits t.2.1 + bits t.2.2)
      (3 * C) fun t ht => by
        have := htr t ht
        have := bits_le t.1
        have := bits_le t.2.1
        have := bits_le t.2.2
        omega
    simpa [smul_eq_mul] using this
  have hsumI : A.initial.sum bits ≤ C * C := by
    have hsub : A.initial ⊆ Finset.range C := fun p hp => by
      have := le_stateBound_initial hp
      simp only [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    calc A.initial.sum bits ≤ A.initial.card • C :=
          Finset.sum_le_card_nsmul _ _ _ fun p hp => by
            have := hsub hp
            simp only [Finset.mem_range] at this
            have := bits_le p
            omega
      _ ≤ C * C := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ this
  have hsumF : A.final.sum bits ≤ C * C := by
    have hsub : A.final ⊆ Finset.range C := fun p hp => by
      have := le_stateBound_final hp
      simp only [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    calc A.final.sum bits ≤ A.final.card • C :=
          Finset.sum_le_card_nsmul _ _ _ fun p hp => by
            have := hsub hp
            simp only [Finset.mem_range] at this
            have := bits_le p
            omega
      _ ≤ C * C := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ this
  have hT : A.trans.card * (3 * C) ≤ 3 * (C + 1) ^ 4 := by
    calc A.trans.card * (3 * C) ≤ C * (C * C) * (3 * C) := Nat.mul_le_mul_right _ hcard
      _ ≤ 3 * (C + 1) ^ 4 := by ring_nf; nlinarith [Nat.zero_le C]
  have hCC : C * C ≤ (C + 1) ^ 4 := by
    calc C * C ≤ (C + 1) * (C + 1) := Nat.mul_le_mul (Nat.le_succ C) (Nat.le_succ C)
      _ = (C + 1) ^ 2 := (sq _).symm
      _ ≤ (C + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos C) (by norm_num)
  have hC1 : C + 1 ≤ (C + 1) ^ 4 := by
    calc C + 1 = (C + 1) ^ 1 := (pow_one _).symm
      _ ≤ (C + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos C) (by norm_num)
  unfold Automaton.size
  omega

theorem card_le_size (i : Instance) : Nat.card (Univ i) ≤ 3 * (Problem.size i + 1) := by
  rw [card_univ]
  have h1 : symIds i ≤ Problem.size i := by unfold symIds; omega
  have h2 : ∑ o, stateIds (aut i o) ≤ ∑ o, (aut i o).size :=
    Finset.sum_le_sum fun o _ => by unfold stateIds; omega
  have h3 := sum_aut_size_lt i
  have h4 := length_le_sum_size i.view
  have h5 : i.view.length + 1 ≤ Problem.size i := by unfold Problem.size; omega
  omega

theorem size_le_card (i : Instance) : Problem.size i ≤ 9 * (Nat.card (Univ i) + 1) ^ 5 := by
  set C := Nat.card (Univ i) with hC
  have hcard := card_univ i
  have hK : symIds i ≤ C := by omega
  have hM : ∀ o, stateIds (aut i o) ≤ C := fun o => by
    have := Finset.single_le_sum (f := fun o => stateIds (aut i o)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ o)
    omega
  have hm : i.view.length + 1 ≤ C := by omega
  have hsum : ∑ o, (aut i o).size ≤ (i.view.length + 1) * (7 * (C + 1) ^ 4) := by
    calc ∑ o, (aut i o).size ≤ ∑ _o : Option (Fin i.view.length), 7 * (C + 1) ^ 4 :=
          Finset.sum_le_sum fun o _ => aut_size_le_card i o C (hM o) hK
      _ = (i.view.length + 1) * (7 * (C + 1) ^ 4) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  have hk : i.numSymbols ≤ C := le_trans (numSymbols_le_symIds i) hK
  have hsz : Problem.size i = i.numSymbols + ∑ o, (aut i o).size + 1 := by
    rw [sum_aut_size]
    unfold Problem.size
    omega
  have h1 : (i.view.length + 1) * (7 * (C + 1) ^ 4) ≤ 7 * (C + 1) ^ 5 := by
    calc (i.view.length + 1) * (7 * (C + 1) ^ 4) ≤ (C + 1) * (7 * (C + 1) ^ 4) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 7 * (C + 1) ^ 5 := by ring
  have h2 : C + 1 ≤ (C + 1) ^ 5 := by
    calc C + 1 = (C + 1) ^ 1 := (pow_one _).symm
      _ ≤ (C + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos C) (by norm_num)
  omega

/-- The encoding of concrete instances (the same for the three semantics), with its two
size bounds. -/
def enc : Encoding Language.rpqViews Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => encRel i R
  card_le := Encoding.linear_bound (c := 3) card_le_size
  le_card := ⟨9, 5, size_le_card⟩

/-- The encoding of concrete instances by structures of `L q`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance := enc

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

end Encoding

/-! ## Faithfulness -/

section Faithfulness

variable (i : Instance)

/-- The structure encoding `i`. -/
@[reducible] def encStr : Language.rpqViews.Structure (Univ i) := enc.str i

attribute [local instance] encStr

theorem enc_relMap {n : ℕ} (R : Language.rpqViews.Relations n) (x : Fin n → Univ i) :
    RelMap R x ↔ encRel i R x = true :=
  Iff.rfl

variable {i}

@[simp] theorem enc_sym_inl (a : Fin (symIds i)) :
    RVSym (Sum.inl a : Univ i) ↔ a.1 < i.numSymbols := by
  simp [RVSym, enc_relMap, encRel]

@[simp] theorem enc_sym_inr (x : Option (Fin i.view.length) ⊕
    (Σ o : Option (Fin i.view.length), Fin (stateIds (aut i o)))) :
    ¬ RVSym (Sum.inr x : Univ i) := by
  simp [RVSym, enc_relMap, encRel]

theorem enc_view_iff (x : Univ i) : RVView x ↔ ∃ r, x = Sum.inr (Sum.inl (some r)) := by
  rcases x with a | (_ | r) | ⟨o, p⟩ <;> simp [RVView, enc_relMap, encRel]

theorem enc_query_iff (x : Univ i) : RVQuery x ↔ x = Sum.inr (Sum.inl none) := by
  rcases x with a | (_ | r) | ⟨o, p⟩ <;> simp [RVQuery, enc_relMap, encRel]

theorem enc_state_eq {o o' : Option (Fin i.view.length)} {p : Fin (stateIds (aut i o))}
    {p' : Fin (stateIds (aut i o'))} :
    (Sum.inr (Sum.inr ⟨o, p⟩) : Univ i) = Sum.inr (Sum.inr ⟨o', p'⟩) ↔ o = o' ∧ p.1 = p'.1 := by
  constructor
  · intro h
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, by rw [eq_of_heq h]⟩
  · rintro ⟨rfl, h⟩
    rw [Fin.ext h]

theorem enc_stateOf_mk (o o' : Option (Fin i.view.length)) (p : Fin (stateIds (aut i o))) :
    RVStateOf (Sum.inr (Sum.inr ⟨o, p⟩) : Univ i) (Sum.inr (Sum.inl o')) ↔
      o = o' ∧ p.1 < (aut i o).numStates := by
  simp [RVStateOf, enc_relMap, encRel]

theorem enc_stateOf_cases {s y : Univ i} (h : RVStateOf s y) :
    ∃ o p, s = Sum.inr (Sum.inr ⟨o, p⟩) ∧ y = Sum.inr (Sum.inl o) ∧
      p.1 < (aut i o).numStates := by
  rcases s with a | o | ⟨o, p⟩ <;> rcases y with b | o' | ⟨o', p'⟩ <;>
    simp [RVStateOf, enc_relMap, encRel] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨o, p, rfl, rfl, h⟩

theorem enc_trans_mk (o : Option (Fin i.view.length)) (p p' : Fin (stateIds (aut i o)))
    (b : Fin (symIds i)) :
    RVTrans (Sum.inr (Sum.inr ⟨o, p⟩) : Univ i) (Sum.inl b) (Sum.inr (Sum.inr ⟨o, p'⟩)) ↔
      ∃ e ∈ (aut i o).trans, capState (aut i o) e.1 = p.1 ∧ capSym i e.2.1 = b.1 ∧
        capState (aut i o) e.2.2 = p'.1 := by
  simp only [RVTrans, enc_relMap, encRel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, decide_eq_true_eq]

theorem enc_trans_cases {s a t : Univ i} (h : RVTrans s a t) :
    ∃ o p b p', s = Sum.inr (Sum.inr ⟨o, p⟩) ∧ a = Sum.inl b ∧
      t = Sum.inr (Sum.inr ⟨o, p'⟩) ∧
      ∃ e ∈ (aut i o).trans, capState (aut i o) e.1 = p.1 ∧ capSym i e.2.1 = b.1 ∧
        capState (aut i o) e.2.2 = p'.1 := by
  rcases s with _ | _ | ⟨o, p⟩ <;> rcases a with b | _ | _ <;>
    rcases t with _ | _ | ⟨o', p'⟩ <;>
    simp only [RVTrans, enc_relMap, encRel, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true,
      decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨o, p, b, p', rfl, rfl, rfl, h⟩

theorem enc_init_mk (o : Option (Fin i.view.length)) (p : Fin (stateIds (aut i o))) :
    RVInit (Sum.inr (Sum.inr ⟨o, p⟩) : Univ i) ↔
      ∃ x ∈ (aut i o).initial, capState (aut i o) x = p.1 := by
  simp only [RVInit, enc_relMap, encRel, Matrix.cons_val_zero, decide_eq_true_eq]

theorem enc_init_cases {s : Univ i} (h : RVInit s) :
    ∃ o p, s = Sum.inr (Sum.inr ⟨o, p⟩) ∧ ∃ x ∈ (aut i o).initial, capState (aut i o) x = p.1 := by
  rcases s with a | o | ⟨o, p⟩
  · simp [RVInit, enc_relMap, encRel] at h
  · simp [RVInit, enc_relMap, encRel] at h
  · exact ⟨o, p, rfl, (enc_init_mk o p).mp h⟩

theorem enc_final_mk (o : Option (Fin i.view.length)) (p : Fin (stateIds (aut i o))) :
    RVFinal (Sum.inr (Sum.inr ⟨o, p⟩) : Univ i) ↔
      ∃ x ∈ (aut i o).final, capState (aut i o) x = p.1 := by
  simp only [RVFinal, enc_relMap, encRel, Matrix.cons_val_zero, decide_eq_true_eq]

theorem enc_final_cases {s : Univ i} (h : RVFinal s) :
    ∃ o p, s = Sum.inr (Sum.inr ⟨o, p⟩) ∧ ∃ x ∈ (aut i o).final, capState (aut i o) x = p.1 := by
  rcases s with a | o | ⟨o, p⟩
  · simp [RVFinal, enc_relMap, encRel] at h
  · simp [RVFinal, enc_relMap, encRel] at h
  · exact ⟨o, p, rfl, (enc_final_mk o p).mp h⟩

/-- The encoding of a well-formed deterministic instance is well formed. -/
theorem enc_WF (hw : i.WellFormed) (hd : i.Deterministic) : WF (Univ i) := by
  have hk := symIds_eq hw
  have hwa := (wellFormed_iff_aut i).mp hw
  have hda := (deterministic_iff_aut i).mp hd
  have hn : ∀ o, stateIds (aut i o) = (aut i o).numStates := fun o => stateIds_eq (hwa o)
  refine ⟨⟨Sum.inr (Sum.inl none), (enc_query_iff _).mpr rfl, fun y hy => (enc_query_iff y).mp hy⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | (_ | r) | ⟨o, p⟩)
    · left
      rw [enc_sym_inl]
      omega
    · exact Or.inr (Or.inr (Or.inl ((enc_query_iff _).mpr rfl)))
    · exact Or.inr (Or.inl ((enc_view_iff _).mpr ⟨r, rfl⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨Sum.inr (Sum.inl o), (enc_stateOf_mk _ _ _).mpr
        ⟨rfl, ?_⟩⟩))
      have := p.2
      have := hn o
      omega
  · intro x
    simp only [enc_view_iff, enc_query_iff]
    rcases x with a | (_ | r) | ⟨o, p⟩ <;> simp
  · intro s x h
    obtain ⟨o, p, rfl, rfl, -⟩ := enc_stateOf_cases h
    simp only [enc_view_iff, enc_query_iff]
    cases o <;> simp
  · intro s x y hx hy
    obtain ⟨o, p, rfl, rfl, -⟩ := enc_stateOf_cases hx
    obtain ⟨o', p', h1, rfl, -⟩ := enc_stateOf_cases hy
    rw [(enc_state_eq.mp h1).1]
  · intro s a t h
    obtain ⟨o, p, b, p', rfl, rfl, rfl, e, he, h1, h2, h3⟩ := enc_trans_cases h
    obtain ⟨he1, he2, he3⟩ := (hwa o).1 e he
    rw [capState_of_lt he1] at h1
    rw [capSym_of_lt he2] at h2
    rw [capState_of_lt he3] at h3
    refine ⟨by rw [enc_sym_inl, ← h2]; exact he2, Sum.inr (Sum.inl o),
      (enc_stateOf_mk _ _ _).mpr ⟨rfl, h1 ▸ he1⟩,
      (enc_stateOf_mk _ _ _).mpr ⟨rfl, h3 ▸ he3⟩⟩
  · intro s h
    obtain ⟨o, p, rfl, x, hx, h1⟩ := enc_init_cases h
    have hx' := (hwa o).2.1 x hx
    rw [capState_of_lt hx'] at h1
    exact ⟨_, (enc_stateOf_mk _ _ _).mpr ⟨rfl, h1 ▸ hx'⟩⟩
  · intro s h
    obtain ⟨o, p, rfl, x, hx, h1⟩ := enc_final_cases h
    have hx' := (hwa o).2.2 x hx
    rw [capState_of_lt hx'] at h1
    exact ⟨_, (enc_stateOf_mk _ _ _).mpr ⟨rfl, h1 ▸ hx'⟩⟩
  · intro s s' x hs hs' hsx hs'x
    obtain ⟨o, p, rfl, x₀, hx₀, h1⟩ := enc_init_cases hs
    obtain ⟨o', p', rfl, x₁, hx₁, h2⟩ := enc_init_cases hs'
    obtain ⟨o₁, p₁, e1, rfl, -⟩ := enc_stateOf_cases hsx
    obtain ⟨o₂, p₂, e2, e3, -⟩ := enc_stateOf_cases hs'x
    simp only [Sum.inr.injEq, Sum.inl.injEq] at e3
    subst e3
    obtain ⟨rfl, -⟩ := enc_state_eq.mp e1
    obtain ⟨rfl, -⟩ := enc_state_eq.mp e2
    have : x₀ = x₁ := Finset.card_le_one.mp (hda _).1 _ hx₀ _ hx₁
    subst this
    have : p = p' := Fin.ext (h1.symm.trans h2)
    rw [this]
  · intro s a t t' h h'
    obtain ⟨o, p, b, p₁, rfl, rfl, rfl, e, he, h1, h2, h3⟩ := enc_trans_cases h
    obtain ⟨o', p', b', p₂, e1, e2, rfl, e', he', h1', h2', h3'⟩ := enc_trans_cases h'
    obtain ⟨rfl, e1⟩ := enc_state_eq.mp e1
    obtain rfl : p = p' := Fin.ext e1
    simp only [Sum.inl.injEq] at e2
    subst e2
    obtain ⟨he1, he2, he3⟩ := (hwa o).1 e he
    obtain ⟨he1', he2', he3'⟩ := (hwa o).1 e' he'
    rw [capState_of_lt he1] at h1
    rw [capSym_of_lt he2] at h2
    rw [capState_of_lt he3] at h3
    rw [capState_of_lt he1'] at h1'
    rw [capSym_of_lt he2'] at h2'
    rw [capState_of_lt he3'] at h3'
    have hdet := (hda o).2 e.1 e.2.1 e.2.2 e'.2.2 he (by
      rw [h1, h2, ← h1', ← h2']
      exact he')
    have : p₁ = p₂ := Fin.ext (h3.symm.trans (hdet.trans h3'))
    rw [this]

/-- An instance whose encoding is well formed is well formed. -/
theorem wellFormed_of_enc (h : WF (Univ i)) : i.WellFormed := by
  refine (wellFormed_iff_aut i).mpr fun o => ⟨fun e he => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h3⟩ := le_stateBound_trans he
    have h2 := lt_symBound he
    obtain ⟨c1, d1⟩ := capState_spec h1
    obtain ⟨c2, d2⟩ := capSym_spec h2
    obtain ⟨c3, d3⟩ := capState_spec h3
    have ht := h.trans_typed (Sum.inr (Sum.inr ⟨o, ⟨_, c1⟩⟩)) (Sum.inl ⟨_, c2⟩)
      (Sum.inr (Sum.inr ⟨o, ⟨_, c3⟩⟩)) ((enc_trans_mk o _ _ _).mpr ⟨e, he, rfl, rfl, rfl⟩)
    obtain ⟨hsym, y, hs, ht⟩ := ht
    rw [enc_sym_inl] at hsym
    obtain ⟨o₁, p₁, e1, -, hp1⟩ := enc_stateOf_cases hs
    obtain ⟨o₂, p₂, e2, -, hp2⟩ := enc_stateOf_cases ht
    obtain ⟨rfl, e1⟩ := enc_state_eq.mp e1
    obtain ⟨rfl, e2⟩ := enc_state_eq.mp e2
    simp only at e1 e2
    rw [e1] at d1
    rw [e2] at d3
    exact ⟨d1.mp hp1, d2.mp hsym, d3.mp hp2⟩
  · obtain ⟨c, d⟩ := capState_spec (le_stateBound_initial hx)
    obtain ⟨y, hy⟩ := h.init_typed (Sum.inr (Sum.inr ⟨o, ⟨_, c⟩⟩))
      ((enc_init_mk _ _).mpr ⟨x, hx, rfl⟩)
    obtain ⟨o₁, p₁, e1, -, hp1⟩ := enc_stateOf_cases hy
    obtain ⟨rfl, e1⟩ := enc_state_eq.mp e1
    simp only at e1
    rw [e1] at d
    exact d.mp hp1
  · obtain ⟨c, d⟩ := capState_spec (le_stateBound_final hx)
    obtain ⟨y, hy⟩ := h.final_typed (Sum.inr (Sum.inr ⟨o, ⟨_, c⟩⟩))
      ((enc_final_mk _ _).mpr ⟨x, hx, rfl⟩)
    obtain ⟨o₁, p₁, e1, -, hp1⟩ := enc_stateOf_cases hy
    obtain ⟨rfl, e1⟩ := enc_state_eq.mp e1
    simp only at e1
    rw [e1] at d
    exact d.mp hp1

/-- The canonical presentation of the encoding of a well-formed instance. -/
def encPresentation (hw : i.WellFormed) : Presentation i (Univ i) where
  sym a := if h : a < symIds i then Sum.inl ⟨a, h⟩ else Sum.inr (Sum.inl none)
  qry := Sum.inr (Sum.inl none)
  vw r := if h : r < i.view.length then Sum.inr (Sum.inl (some ⟨r, h⟩)) else Sum.inr (Sum.inl none)
  st o p := if h : p < stateIds (aut i o) then Sum.inr (Sum.inr ⟨o, ⟨p, h⟩⟩)
    else Sum.inr (Sum.inl none)
  sym_inj a ha b hb hab := by
    have ha' := lt_of_lt_of_le ha (numSymbols_le_symIds i)
    have hb' := lt_of_lt_of_le hb (numSymbols_le_symIds i)
    simpa [dite_eq_left ha', dite_eq_left hb'] using hab
  sym_iff x := by
    constructor
    · intro hx
      rcases x with a | x
      · rw [enc_sym_inl] at hx
        exact ⟨a.1, hx, by simp⟩
      · exact absurd hx (enc_sym_inr x)
    · rintro ⟨a, ha, rfl⟩
      have ha' := lt_of_lt_of_le ha (numSymbols_le_symIds i)
      rw [dite_eq_left ha', enc_sym_inl]
      exact ha
  qry_iff x := enc_query_iff x
  vw_inj r hr r' hr' h := by simpa [dite_eq_left hr, dite_eq_left hr'] using h
  vw_iff x := by
    rw [enc_view_iff]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r.1, r.2, by simp⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr⟩, by simp [dite_eq_left hr]⟩
  st_inj o p hp p' hp' h := by
    have h1 := lt_of_lt_of_le hp (numStates_le_stateIds _)
    have h2 := lt_of_lt_of_le hp' (numStates_le_stateIds _)
    simpa [dite_eq_left h1, dite_eq_left h2] using h
  st_iff o s := by
    have helem : (o.elim (Sum.inr (Sum.inl none) : Univ i) fun r =>
        if h : (r : ℕ) < i.view.length then Sum.inr (Sum.inl (some ⟨r, h⟩))
        else Sum.inr (Sum.inl none)) = Sum.inr (Sum.inl o) := by
      rcases o with _ | r
      · rfl
      · simp
    rw [helem]
    constructor
    · intro h
      obtain ⟨o', p, rfl, ho, hp⟩ := enc_stateOf_cases h
      simp only [Sum.inr.injEq, Sum.inl.injEq] at ho
      subst ho
      exact ⟨p.1, hp, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      have h1 := lt_of_lt_of_le hp (numStates_le_stateIds _)
      rw [dite_eq_left h1, enc_stateOf_mk]
      exact ⟨rfl, hp⟩
  trans_iff o p hp a ha p' hp' := by
    have hwa := (wellFormed_iff_aut i).mp hw o
    have h1 := lt_of_lt_of_le hp (numStates_le_stateIds _)
    have h2 := lt_of_lt_of_le ha (numSymbols_le_symIds i)
    have h3 := lt_of_lt_of_le hp' (numStates_le_stateIds _)
    simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
    rw [enc_trans_mk]
    constructor
    · intro h
      exact ⟨_, h, capState_of_lt hp, capSym_of_lt ha, capState_of_lt hp'⟩
    · rintro ⟨e, he, c1, c2, c3⟩
      obtain ⟨he1, he2, he3⟩ := hwa.1 e he
      rw [capState_of_lt he1] at c1
      rw [capSym_of_lt he2] at c2
      rw [capState_of_lt he3] at c3
      have : e = (p, a, p') := by
        obtain ⟨x, y, z⟩ := e
        simp only at c1 c2 c3
        rw [c1, c2, c3]
      rwa [← this]
  init_iff o p hp := by
    have hwa := (wellFormed_iff_aut i).mp hw o
    have h1 := lt_of_lt_of_le hp (numStates_le_stateIds _)
    simp only [dite_eq_left h1]
    rw [enc_init_mk]
    constructor
    · intro h
      exact ⟨p, h, capState_of_lt hp⟩
    · rintro ⟨x, hx, c⟩
      rw [capState_of_lt (hwa.2.1 x hx)] at c
      rw [c] at hx
      exact hx
  final_iff o p hp := by
    have hwa := (wellFormed_iff_aut i).mp hw o
    have h1 := lt_of_lt_of_le hp (numStates_le_stateIds _)
    simp only [dite_eq_left h1]
    rw [enc_final_mk]
    constructor
    · intro h
      exact ⟨p, h, capState_of_lt hp⟩
    · rintro ⟨x, hx, c⟩
      rw [capState_of_lt (hwa.2.2 x hx)] at c
      rw [c] at hx
      exact hx

theorem enc_presents (hw : i.WellFormed) : Presents i (Univ i) :=
  ⟨hw, ⟨encPresentation hw⟩⟩

end Faithfulness

/-- **The encoding is faithful**: a concrete instance is a yes-instance iff its encoding is
a well-formed yes-instance of the problem on structures. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  let := encStr i
  change IsYes q i ↔ wellFormed q (Univ i) ∧ problem q (Univ i)
  rw [wellFormed_iff]
  constructor
  · intro h
    exact ⟨enc_WF h.1 h.2.1, (problem_iff_of_presents q (enc_presents h.1)).mpr h⟩
  · rintro ⟨hW, hP⟩
    exact (problem_iff_of_presents q (enc_presents (wellFormed_of_enc hW))).mp hP

/-! ## The decoding -/

section Decoding

section Enumeration

variable {N : ℕ} (s : Finset (Fin N))

/-- The position of `x` in the increasing enumeration of the finite set `s`. -/
def rank (x : Fin N) : ℕ := (s.sort (· ≤ ·)).idxOf x

/-- The element at position `a` of the increasing enumeration of `s` (`d` if there is none). -/
def elemAt (d : Fin N) (a : ℕ) : Fin N := (s.sort (· ≤ ·)).getD a d

variable {s}

theorem rank_lt {x : Fin N} (hx : x ∈ s) : rank s x < s.card := by
  rw [← Finset.length_sort (· ≤ ·)]
  exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hx)

theorem elemAt_rank (d : Fin N) {x : Fin N} (hx : x ∈ s) : elemAt s d (rank s x) = x := by
  unfold elemAt rank
  have h : (s.sort (· ≤ ·)).idxOf x < (s.sort (· ≤ ·)).length :=
    List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hx)
  rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf]

theorem elemAt_eq (d : Fin N) {a : ℕ} (ha : a < s.card) :
    elemAt s d a = (s.sort (· ≤ ·))[a]'(by rw [Finset.length_sort]; exact ha) :=
  List.getD_eq_getElem _ _ _

theorem rank_elemAt (d : Fin N) {a : ℕ} (ha : a < s.card) : rank s (elemAt s d a) = a := by
  rw [elemAt_eq d ha]
  exact List.Nodup.idxOf_getElem (Finset.sort_nodup _ _) _ _

theorem elemAt_mem (d : Fin N) {a : ℕ} (ha : a < s.card) : elemAt s d a ∈ s := by
  rw [elemAt_eq d ha]
  exact (Finset.mem_sort _).mp (List.getElem_mem _)

theorem elemAt_inj (d : Fin N) {a b : ℕ} (ha : a < s.card) (hb : b < s.card)
    (h : elemAt s d a = elemAt s d b) : a = b := by
  rw [← rank_elemAt d ha, ← rank_elemAt d hb, h]

theorem mem_iff_elemAt (d : Fin N) (x : Fin N) : x ∈ s ↔ ∃ a < s.card, elemAt s d a = x :=
  ⟨fun hx => ⟨rank s x, rank_lt hx, elemAt_rank d hx⟩,
    fun ⟨_, ha, he⟩ => he ▸ elemAt_mem d ha⟩

end Enumeration

variable (S : FinPresentation Language.rpqViews)

/-- The elements of a presented structure in a unary relation. -/
def unarySet (R : Language.rpqViews.Relations 1) : Finset (Fin S.card) :=
  Finset.univ.filter fun x => S.relBool R ![x] = true

/-- The states of the element `x` of a presented structure. -/
def statesOf (x : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun s => S.relBool rvStateOf ![s, x] = true

/-- The automaton read off the element `x` of a presented structure: its states are the
states of `x`, numbered increasingly, the symbols are numbered increasingly, and the
transitions, initial and final states are those of the structure. -/
def decodeAut (x : Fin S.card) : Automaton where
  numStates := (statesOf S x).card
  trans := ((Finset.univ : Finset (Fin S.card × Fin S.card × Fin S.card)).filter fun t =>
      S.relBool rvTrans ![t.1, t.2.1, t.2.2] = true ∧ t.1 ∈ statesOf S x ∧
        t.2.1 ∈ unarySet S rvSym ∧ t.2.2 ∈ statesOf S x).image fun t =>
      (rank (statesOf S x) t.1, rank (unarySet S rvSym) t.2.1, rank (statesOf S x) t.2.2)
  initial := ((statesOf S x).filter fun s => S.relBool rvInit ![s] = true).image
    (rank (statesOf S x))
  final := ((statesOf S x).filter fun s => S.relBool rvFinal ![s] = true).image
    (rank (statesOf S x))

/-- The instance read off a presented structure whose query automaton is `qa`: the
alphabet is the set of symbols, the view automata are listed increasingly. -/
def decodeAt (qa : Fin S.card) : Instance where
  numSymbols := (unarySet S rvSym).card
  view := ((unarySet S rvView).sort (· ≤ ·)).map (decodeAut S)
  query := decodeAut S qa

/-- The decoder: `none` unless the presented structure has exactly one query automaton. -/
def decode : Option Instance :=
  match (unarySet S rvQuery).sort (· ≤ ·) with
  | [qa] => some (decodeAt S qa)
  | _ => none

variable {S}

theorem mem_unarySet {R : Language.rpqViews.Relations 1} {x : Fin S.card} :
    x ∈ unarySet S R ↔ RelMap R ![x] := by
  simp [unarySet]

theorem mem_statesOf {x s : Fin S.card} : s ∈ statesOf S x ↔ RVStateOf s x := by
  simp [statesOf, RVStateOf]

theorem length_view_decodeAt (qa : Fin S.card) :
    (decodeAt S qa).view.length = (unarySet S rvView).card := by
  simp [decodeAt]

/-- The automaton element of `decodeAt S qa` at an index. -/
def decElem (qa : Fin S.card) (o : Option (Fin (decodeAt S qa).view.length)) : Fin S.card :=
  o.elim qa fun r => elemAt (unarySet S rvView) qa r

theorem aut_decodeAt (qa : Fin S.card) (o : Option (Fin (decodeAt S qa).view.length)) :
    aut (decodeAt S qa) o = decodeAut S (decElem qa o) := by
  rcases o with _ | r
  · rfl
  · have hr : r.1 < (unarySet S rvView).card := length_view_decodeAt qa ▸ r.2
    simp only [aut, decElem, Option.elim_some, elemAt_eq qa hr]
    exact List.getElem_map (decodeAut S)

theorem decodeAut_wellFormed (x : Fin S.card) :
    (decodeAut S x).WellFormed (unarySet S rvSym).card := by
  refine ⟨fun t ht => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [decodeAut, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨t', ⟨-, h1, h2, h3⟩, rfl⟩ := ht
    exact ⟨rank_lt h1, rank_lt h2, rank_lt h3⟩
  · simp only [decodeAut, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨s, ⟨h1, -⟩, rfl⟩ := hp
    exact rank_lt h1
  · simp only [decodeAut, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨s, ⟨h1, -⟩, rfl⟩ := hp
    exact rank_lt h1

theorem decodeAt_wellFormed (qa : Fin S.card) : (decodeAt S qa).WellFormed :=
  (wellFormed_iff_aut _).mpr fun o => by
    rw [aut_decodeAt]
    exact decodeAut_wellFormed _

/-- The presented structure is a presentation of the decoded instance, when `qa` is its
only query automaton. -/
def decodePresentation (qa : Fin S.card) (hq : ∀ x, RVQuery x ↔ x = qa) :
    Presentation (decodeAt S qa) (Fin S.card) where
  sym := elemAt (unarySet S rvSym) qa
  qry := qa
  vw := elemAt (unarySet S rvView) qa
  st o := elemAt (statesOf S (decElem qa o)) qa
  sym_inj a ha b hb h := elemAt_inj (s := unarySet S rvSym) qa ha hb h
  sym_iff x := (mem_unarySet.symm).trans (mem_iff_elemAt qa x)
  qry_iff := hq
  vw_inj r hr r' hr' h := by
    rw [length_view_decodeAt] at hr hr'
    exact elemAt_inj qa hr hr' h
  vw_iff x := by
    rw [length_view_decodeAt]
    exact (mem_unarySet.symm).trans (mem_iff_elemAt qa x)
  st_inj o p hp p' hp' h := by
    rw [aut_decodeAt] at hp hp'
    exact elemAt_inj (s := statesOf S (decElem qa o)) qa hp hp' h
  st_iff o s := by
    rw [aut_decodeAt]
    exact (mem_statesOf.symm).trans (mem_iff_elemAt qa s)
  trans_iff o p hp a ha p' hp' := by
    rw [aut_decodeAt] at hp hp' ⊢
    simp only [decodeAut] at hp hp'
    change a < (unarySet S rvSym).card at ha
    have m1 := elemAt_mem qa hp
    have m2 := elemAt_mem qa ha
    have m3 := elemAt_mem qa hp'
    simp only [decodeAut, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s, b, t⟩, ⟨hT, h1, h2, h3⟩, e1, e2, e3⟩
      dsimp only at e1 e2 e3 h1 h2 h3 hT
      rw [← e1, ← e2, ← e3, elemAt_rank qa h1, elemAt_rank qa h2, elemAt_rank qa h3]
      exact hT
    · intro hT
      exact ⟨(_, _, _), ⟨hT, m1, m2, m3⟩, rank_elemAt qa hp, rank_elemAt qa ha,
        rank_elemAt qa hp'⟩
  init_iff o p hp := by
    rw [aut_decodeAt] at hp ⊢
    simp only [decodeAut] at hp
    have m1 := elemAt_mem qa hp
    simp only [decodeAut, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨s, ⟨h1, hI⟩, e1⟩
      rw [← e1, elemAt_rank qa h1]
      exact hI
    · intro hI
      exact ⟨_, ⟨m1, hI⟩, rank_elemAt qa hp⟩
  final_iff o p hp := by
    rw [aut_decodeAt] at hp ⊢
    simp only [decodeAut] at hp
    have m1 := elemAt_mem qa hp
    simp only [decodeAut, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨s, ⟨h1, hI⟩, e1⟩
      rw [← e1, elemAt_rank qa h1]
      exact hI
    · intro hI
      exact ⟨_, ⟨m1, hI⟩, rank_elemAt qa hp⟩

theorem decode_eq_some {i : Instance} (hi : i ∈ decode S) :
    ∃ qa, (∀ x, RVQuery x ↔ x = qa) ∧ i = decodeAt S qa := by
  unfold decode at hi
  split at hi
  · next qa hqa =>
    refine ⟨qa, fun x => ?_, (Option.some.inj hi).symm⟩
    show RelMap rvQuery ![x] ↔ x = qa
    rw [← mem_unarySet (R := rvQuery), ← Finset.mem_sort (· ≤ ·), hqa, List.mem_singleton]
  · exact absurd hi (by simp)

theorem decode_sound (q : Problem.Param) (i : Instance) (hi : i ∈ decode S) :
    IsYes q i ↔ problem q (Fin S.card) := by
  obtain ⟨qa, hq, rfl⟩ := decode_eq_some hi
  exact (problem_iff_of_presents q ⟨decodeAt_wellFormed qa, ⟨decodePresentation qa hq⟩⟩).symm

theorem decode_total (q : Problem.Param) (_hpos : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  obtain ⟨qa, hqa, hu⟩ := ((wellFormed_iff q).mp hW).query_unique
  have hset : unarySet S rvQuery = {qa} := by
    ext y
    rw [mem_unarySet, Finset.mem_singleton]
    exact ⟨fun hy => hu y hy, fun hy => hy ▸ hqa⟩
  unfold decode
  split
  · rfl
  · next hr =>
    rw [hset, Finset.sort_singleton] at hr
    exact absurd rfl (hr qa)

end Decoding

/-- **The computable decoding of well-formed structures** into concrete instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound _ i hi := decode_sound q i hi
  total _ hpos hW := decode_total q hpos hW

end Spec

/-- **Theorem 1** (N. Francis, *View-Based Query Determinacy for Walk-Based Semantics*,
ICDT 2026): determinacy for regular path queries and views is PSPACE-hard under all-walks,
trail and shortest walk semantics, even if the automata that define the queries and views
are deterministic. For each semantics `q`, the problem on well-formed structures is
PSPACE-hard. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
