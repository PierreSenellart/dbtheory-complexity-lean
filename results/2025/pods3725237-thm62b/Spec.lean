import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes

/-!
# Four-variable Boolean CRPQs equivalent to a single-atom CRPQ, on finite structures

For a fixed alphabet `Fin p`, this file states, with the `DescriptiveComplexity`
library, the problem of `Problem.lean`: given a Boolean CRPQ over `Fin p` with at
most four variables, is it equivalent to a Boolean CRPQ with at most one atom?

* `Spec.L p`: the relational vocabulary. An element `x` plays the role of an
  atom through the relations it has with other elements: `src(x, v)` and
  `tgt(x, w)` give its source and target variables, `init(x, s)` and
  `final(x, s)` the initial and final states of its NFA, and, for every letter
  `c : Fin p`, `trans c (x, s, t)` a transition `s —c→ t` of its NFA. One more
  symbol `trans (Fin.last p)` records transitions on letters outside the
  alphabet (letter numbers `≥ p`, all capped to `p`).
* `Spec.problem p`: the semantics, defined on every structure.
* `Spec.wfSentence p = ⊤`: every structure is read as a Boolean CRPQ (see
  `Spec.problem`), so no structure is excluded.
* `Spec.encoding p`, `Spec.faithful p`, `Spec.decoding p`: the encoding of
  concrete instances, its faithfulness, and the computable decoding.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The vocabulary -/

/-- Relation symbols of the vocabulary of Boolean CRPQs over the alphabet `Fin p`. -/
inductive Rel (p : ℕ) : ℕ → Type
  /-- `src(x, v)`: the atom `x` has source variable `v`. -/
  | src : Rel p 2
  /-- `tgt(x, w)`: the atom `x` has target variable `w`. -/
  | tgt : Rel p 2
  /-- `init(x, s)`: `s` is an initial state of the NFA of the atom `x`. -/
  | init : Rel p 2
  /-- `final(x, s)`: `s` is a final state of the NFA of the atom `x`. -/
  | final : Rel p 2
  /-- `trans c (x, s, t)`: the NFA of the atom `x` has a transition from `s` to `t`
  reading the letter `c`, for `c < p`; for `c = p` (`Fin.last p`), reading some
  letter number `≥ p`, outside the alphabet. -/
  | trans : Fin (p + 1) → Rel p 3
  deriving DecidableEq

/-- The relational vocabulary of Boolean CRPQs over the alphabet `Fin q`. -/
def L (q : Problem.Param) : Language := ⟨fun _ => Empty, Rel q⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => ⟨fun f => Empty.elim f⟩

/-! ### Semantics on structures -/

section Semantics

variable (p : ℕ) {A : Type} [(L p).Structure A]

/-- `x` has source variable `v`. -/
def Src (x v : A) : Prop := RelMap (L := L p) Rel.src ![x, v]

/-- `x` has target variable `w`. -/
def Tgt (x w : A) : Prop := RelMap (L := L p) Rel.tgt ![x, w]

/-- `s` is an initial state of the NFA of `x`. -/
def Init (x s : A) : Prop := RelMap (L := L p) Rel.init ![x, s]

/-- `s` is a final state of the NFA of `x`. -/
def Final (x s : A) : Prop := RelMap (L := L p) Rel.final ![x, s]

/-- The NFA of `x` has a transition `s —c→ t` (`c = Fin.last p`: a letter outside
the alphabet). -/
def Trans (c : Fin (p + 1)) (x s t : A) : Prop :=
  RelMap (L := L p) (Rel.trans c) ![x, s, t]

variable (A) in
/-- The atoms of the query a structure represents: the triples `(x, v, w)` with
`src(x, v)` and `tgt(x, w)`, read as the atom `v —L(x)→ w`. An element with
several sources or targets thus stands for one atom per pair of them, all with the
same language; an element with no source or no target stands for no atom. -/
def AtomOcc : Type := {t : A × A × A // Src p t.1 t.2.1 ∧ Tgt p t.1 t.2.2}

/-- The variables of the query a structure represents: the sources and targets of
its atoms. -/
def IsVar (v : A) : Prop :=
  (∃ x w : A, Src p x v ∧ Tgt p x w) ∨ ∃ x u : A, Src p x u ∧ Tgt p x v

/-- The NFA of the atom `x`, over the alphabet `Fin p`, with the elements of the
structure as states: its transitions, initial and final states are read off
`trans`, `init`, `final` at `x`. -/
def nfaOf (x : A) : NFA (Fin p) A where
  step s c := {t | Trans p c.castSucc x s t}
  start := {s | Init p x s}
  accept := {s | Final p x s}

variable {p} in
/-- Satisfaction of an abstract Boolean CRPQ in a graph database: the variables
`V`, the atoms `I`, each with a source, a target and a language. Some mapping of
the variables into the nodes sends every atom to a path labelled by a word of its
language. -/
def AbsSat {V I : Type} (src tgt : I → V) (lang : I → Language (Fin p))
    (G : Problem.GraphDB p) : Prop :=
  ∃ f : V → Fin G.n, ∀ i, ∃ w ∈ lang i, G.PathLabel (f (src i)) w (f (tgt i))

variable (A) in
/-- The Boolean CRPQ represented by the structure `A` holds in the graph database
`G`: `Problem.Satisfies`, with the variables `IsVar`, the atoms `AtomOcc` and the
languages `nfaOf`. -/
def SatIn (G : Problem.GraphDB p) : Prop :=
  AbsSat (V := {v : A // IsVar p v}) (I := AtomOcc p A)
    (fun o => ⟨o.1.2.1, Or.inl ⟨o.1.1, o.1.2.2, o.2⟩⟩)
    (fun o => ⟨o.1.2.2, Or.inr ⟨o.1.1, o.1.2.1, o.2⟩⟩)
    (fun o => (nfaOf p o.1.1).accepts) G

variable (A) in
/-- The query represented by `A` is over the alphabet: no atom has a transition on
a letter outside `Fin p`. -/
def OverAlph : Prop :=
  ∀ x v w : A, Src p x v → Tgt p x w → ∀ s t : A, ¬ Trans p (Fin.last p) x s t

variable (A) in
/-- Yes-instances on structures: the represented query is over the alphabet, has
at most four variables, and is equivalent (over all graph databases over `Fin p`)
to a Boolean CRPQ with at most one atom. -/
def Yes : Prop :=
  OverAlph p A ∧ Nat.card {v : A // IsVar p v} ≤ 4 ∧
    ∃ δ : Problem.BoolCRPQ, δ.atoms.length ≤ 1 ∧
      ∀ G : Problem.GraphDB p, SatIn p A G ↔ Problem.Satisfies G δ

end Semantics

/-! ### Transfer lemmas -/

/-- Two NFAs accept the same language when a map of states sends the initial
states onto the initial states, commutes with the transitions, and reflects and
preserves final states. -/
theorem accepts_eq_of_sim {α σ τ : Type} (M : NFA α σ) (N : NFA α τ) (g : σ → τ)
    (hstep : ∀ s a, N.step (g s) a = g '' M.step s a)
    (hstart : N.start = g '' M.start)
    (hacc : ∀ s, g s ∈ N.accept ↔ s ∈ M.accept) : M.accepts = N.accepts := by
  have hev : ∀ (w : List α) (S : Set σ), N.evalFrom (g '' S) w = g '' M.evalFrom S w := by
    intro w
    induction w with
    | nil => intro S; rfl
    | cons a w ih =>
      intro S
      rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ← ih]
      congr 1
      ext t
      simp only [NFA.mem_stepSet, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, ht⟩
        rw [hstep] at ht
        obtain ⟨t', ht', rfl⟩ := ht
        exact ⟨t', ⟨s, hs, ht'⟩, rfl⟩
      · rintro ⟨t', ⟨s, hs, ht'⟩, rfl⟩
        exact ⟨g s, ⟨s, hs, rfl⟩, by rw [hstep]; exact ⟨t', ht', rfl⟩⟩
  ext w
  simp only [NFA.mem_accepts, hstart, hev, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hm⟩
    exact ⟨g s, (hacc s).mpr hs, s, hm, rfl⟩
  · rintro ⟨_, ht, s, hm, rfl⟩
    exact ⟨s, (hacc s).mp ht, hm⟩

/-- Satisfaction of abstract Boolean CRPQs is preserved by a bijection of the
variables under which every atom of each side has an atom of the other side with
the same source, target and language. -/
theorem absSat_transfer {p : ℕ} {V I V' I' : Type} {src tgt : I → V}
    {lang : I → Language (Fin p)} {src' tgt' : I' → V'} {lang' : I' → Language (Fin p)}
    (e : V ≃ V')
    (h1 : ∀ i, ∃ j, e (src i) = src' j ∧ e (tgt i) = tgt' j ∧ lang i = lang' j)
    (h2 : ∀ j, ∃ i, e (src i) = src' j ∧ e (tgt i) = tgt' j ∧ lang i = lang' j)
    (G : Problem.GraphDB p) :
    AbsSat src tgt lang G ↔ AbsSat src' tgt' lang' G := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ e.symm, fun j => ?_⟩
    obtain ⟨i, hs, ht, hl⟩ := h2 j
    obtain ⟨w, hw, hp⟩ := hf i
    refine ⟨w, hl ▸ hw, ?_⟩
    simpa [← hs, ← ht] using hp
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ e, fun i => ?_⟩
    obtain ⟨j, hs, ht, hl⟩ := h1 i
    obtain ⟨w, hw, hp⟩ := hf j
    refine ⟨w, hl ▸ hw, ?_⟩
    simpa [hs, ht] using hp

/-- Concrete satisfaction is abstract satisfaction, with the variables `vars(q)`
and the atoms of the list. -/
theorem satisfies_iff_absSat {p : ℕ} (G : Problem.GraphDB p) (q : Problem.BoolCRPQ) :
    Problem.Satisfies G q ↔
      AbsSat (V := q.vars) (I := {a // a ∈ q.atoms})
        (fun a => ⟨a.1.src, Problem.BoolCRPQ.src_mem_vars a.2⟩)
        (fun a => ⟨a.1.tgt, Problem.BoolCRPQ.tgt_mem_vars a.2⟩)
        (fun a => a.1.lang.lang p) G := by
  unfold Problem.Satisfies AbsSat
  exact exists_congr fun f => ⟨fun h a => h a.1 a.2, fun h a ha => h ⟨a, ha⟩⟩

section Iso

variable {p : ℕ} {A B : Type} [(L p).Structure A] [(L p).Structure B]

theorem rel_iso2 (e : A ≃[L p] B) (r : (L p).Relations 2) (a b : A) :
    RelMap r ![e a, e b] ↔ RelMap r ![a, b] := by
  have h := StrongHomClass.map_rel e r ![a, b]
  have hv : e ∘ ![a, b] = ![e a, e b] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at h
  exact h

theorem rel_iso3 (e : A ≃[L p] B) (r : (L p).Relations 3) (a b c : A) :
    RelMap r ![e a, e b, e c] ↔ RelMap r ![a, b, c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at h
  exact h

theorem src_iso (e : A ≃[L p] B) (a b : A) : Src p (e a) (e b) ↔ Src p a b := rel_iso2 e _ a b
theorem tgt_iso (e : A ≃[L p] B) (a b : A) : Tgt p (e a) (e b) ↔ Tgt p a b := rel_iso2 e _ a b
theorem init_iso (e : A ≃[L p] B) (a b : A) : Init p (e a) (e b) ↔ Init p a b := rel_iso2 e _ a b
theorem final_iso (e : A ≃[L p] B) (a b : A) : Final p (e a) (e b) ↔ Final p a b :=
  rel_iso2 e _ a b
theorem trans_iso (e : A ≃[L p] B) (c : Fin (p + 1)) (a b d : A) :
    Trans p c (e a) (e b) (e d) ↔ Trans p c a b d := rel_iso3 e _ a b d

theorem isVar_iso (e : A ≃[L p] B) (v : A) : IsVar p (e v) ↔ IsVar p v := by
  unfold IsVar
  constructor
  · rintro (⟨x, w, h1, h2⟩ | ⟨x, u, h1, h2⟩)
    · refine Or.inl ⟨e.symm x, e.symm w, ?_, ?_⟩
      · rw [← src_iso e]; simpa using h1
      · rw [← tgt_iso e]; simpa using h2
    · refine Or.inr ⟨e.symm x, e.symm u, ?_, ?_⟩
      · rw [← src_iso e]; simpa using h1
      · rw [← tgt_iso e]; simpa using h2
  · rintro (⟨x, w, h1, h2⟩ | ⟨x, u, h1, h2⟩)
    · exact Or.inl ⟨e x, e w, (src_iso e _ _).mpr h1, (tgt_iso e _ _).mpr h2⟩
    · exact Or.inr ⟨e x, e u, (src_iso e _ _).mpr h1, (tgt_iso e _ _).mpr h2⟩

theorem nfaOf_iso (e : A ≃[L p] B) (x : A) : (nfaOf p x).accepts = (nfaOf p (e x)).accepts := by
  refine accepts_eq_of_sim _ _ e (fun s c => ?_) ?_ (fun s => ?_)
  · ext t
    simp only [nfaOf, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      refine ⟨e.symm t, ?_, by simp⟩
      rw [← trans_iso e]; simpa using h
    · rintro ⟨t', ht', rfl⟩
      exact (trans_iso e _ _ _ _).mpr ht'
  · ext t
    simp only [nfaOf, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      refine ⟨e.symm t, ?_, by simp⟩
      rw [← init_iso e]; simpa using h
    · rintro ⟨t', ht', rfl⟩
      exact (init_iso e _ _).mpr ht'
  · exact final_iso e x s

theorem yes_iso (e : A ≃[L p] B) : Yes p A ↔ Yes p B := by
  have hV : {v : A // IsVar p v} ≃ {v : B // IsVar p v} :=
    e.toEquiv.subtypeEquiv fun v => (isVar_iso e v).symm
  have hsat : ∀ G : Problem.GraphDB p, SatIn p A G ↔ SatIn p B G := by
    intro G
    refine absSat_transfer (e.toEquiv.subtypeEquiv fun v => (isVar_iso e v).symm)
      (fun o => ?_) (fun o => ?_) G
    · refine ⟨⟨(e o.1.1, e o.1.2.1, e o.1.2.2),
        (src_iso e _ _).mpr o.2.1, (tgt_iso e _ _).mpr o.2.2⟩, rfl, rfl, nfaOf_iso e _⟩
    · refine ⟨⟨(e.symm o.1.1, e.symm o.1.2.1, e.symm o.1.2.2),
        (src_iso e _ _).mp (by simpa using o.2.1),
        (tgt_iso e _ _).mp (by simpa using o.2.2)⟩, ?_, ?_, ?_⟩
      · apply Subtype.ext; exact e.apply_symm_apply _
      · apply Subtype.ext; exact e.apply_symm_apply _
      · simpa using nfaOf_iso e (e.symm o.1.1)
  have hov : OverAlph p A ↔ OverAlph p B := by
    constructor
    · intro h x v w hv hw s t ht
      refine h (e.symm x) (e.symm v) (e.symm w) ?_ ?_ (e.symm s) (e.symm t) ?_
      · rw [← src_iso e]; simpa using hv
      · rw [← tgt_iso e]; simpa using hw
      · rw [← trans_iso e]; simpa using ht
    · intro h x v w hv hw s t ht
      exact h (e x) (e v) (e w) ((src_iso e _ _).mpr hv) ((tgt_iso e _ _).mpr hw) (e s) (e t)
        ((trans_iso e _ _ _ _).mpr ht)
  unfold Yes
  rw [hov, Nat.card_congr hV]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun δ => and_congr Iff.rfl (forall_congr' fun G => by rw [hsat G])))

end Iso

/-- The problem on finite structures: the Boolean CRPQ represented by the
structure (`Spec.Yes`) is over the alphabet `Fin q`, has at most four variables,
and is equivalent to a Boolean CRPQ with at most one atom. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Yes q A
  iso_invariant := fun e => yes_iso e

/-! ### Symbols, by name -/

/-- The symbol `src`. -/
abbrev rSrc (p : ℕ) : (L p).Relations 2 := Rel.src
/-- The symbol `tgt`. -/
abbrev rTgt (p : ℕ) : (L p).Relations 2 := Rel.tgt
/-- The symbol `init`. -/
abbrev rInit (p : ℕ) : (L p).Relations 2 := Rel.init
/-- The symbol `final`. -/
abbrev rFinal (p : ℕ) : (L p).Relations 2 := Rel.final
/-- The symbol `trans c`. -/
abbrev rTrans (p : ℕ) (c : Fin (p + 1)) : (L p).Relations 3 := Rel.trans c

/-! ### Well-formedness -/

/-- The well-formedness sentence: `⊤`. Every structure is read as a Boolean CRPQ
by `Spec.problem` (atoms are the `src`/`tgt` pairs of an element, languages are
read off `init`, `final`, `trans`), and `Spec.decoding` decodes every structure. -/
def wfSentence (q : Problem.Param) : (L q).Sentence := ⊤

/-- The well-formed structures: all of them. -/
def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem wellFormed_holds (q : Problem.Param) (A : Type) [(L q).Structure A] :
    wellFormed q A := by
  change A ⊨ (⊤ : (L q).Sentence)
  simp [Sentence.Realize, Formula.Realize]

/-! ### The encoding -/

/-- The states occurring in an NFA (sources and targets of transitions, initial and
final states), as a list. -/
def nfaStates (M : Problem.NFAData) : List ℕ :=
  M.trans.flatMap (fun t => [t.1, t.2.2]) ++ M.init ++ M.final

/-- The state numbers occurring in the NFAs of an instance. -/
def stateSet (i : Problem.Instance) : Finset ℕ :=
  (i.atoms.flatMap fun a => nfaStates a.lang).toFinset

/-- The universe encoding an instance: one element per variable, one element per
entry of the list of atoms, one element per state number occurring in the NFAs,
and `Problem.size i` inert padding elements. -/
abbrev Univ (i : Problem.Instance) : Type :=
  {v // v ∈ i.vars} ⊕ (Fin i.atoms.length ⊕ ({s // s ∈ stateSet i} ⊕ Fin (Problem.size i)))

/-- The encoder: `src(j, v)` (resp. `tgt(j, v)`) when `v` is the source (resp.
target) variable of the atom at position `j`; `init(j, s)`, `final(j, s)` when the
state number `s` is initial, final in the NFA of atom `j`; `trans c (j, s, t)` when
that NFA has a transition `(s, a, t)` with `min a p = c`. -/
def relBool (p : ℕ) (i : Problem.Instance) :
    ∀ {n}, (L p).Relations n → (Fin n → Univ i) → Bool
  | _, .src, x =>
    match x 0, x 1 with
    | .inr (.inl j), .inl v => decide ((i.atoms.get j).src = v.1)
    | _, _ => false
  | _, .tgt, x =>
    match x 0, x 1 with
    | .inr (.inl j), .inl v => decide ((i.atoms.get j).tgt = v.1)
    | _, _ => false
  | _, .init, x =>
    match x 0, x 1 with
    | .inr (.inl j), .inr (.inr (.inl s)) => decide (s.1 ∈ (i.atoms.get j).lang.init)
    | _, _ => false
  | _, .final, x =>
    match x 0, x 1 with
    | .inr (.inl j), .inr (.inr (.inl s)) => decide (s.1 ∈ (i.atoms.get j).lang.final)
    | _, _ => false
  | _, .trans c, x =>
    match x 0, x 1, x 2 with
    | .inr (.inl j), .inr (.inr (.inl s)), .inr (.inr (.inl t)) =>
      (i.atoms.get j).lang.trans.any fun tr =>
        decide (tr.1 = s.1 ∧ min tr.2.1 p = c.1 ∧ tr.2.2 = t.1)
    | _, _, _ => false

theorem le_sum_map {α : Type} (l : List α) (f : α → ℕ) (k : ℕ) (h : ∀ x ∈ l, k ≤ f x) :
    k * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, mul_add, mul_one]
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    omega

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    omega

theorem sum_map_three_add (l : List Problem.Atom) :
    (l.map fun a => 3 + (nfaStates a.lang).length).sum =
      3 * l.length + (l.map fun a => (nfaStates a.lang).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem one_le_bitLen (n : ℕ) : 1 ≤ Problem.bitLen n := le_max_left _ _

theorem nfaStates_length_le (M : Problem.NFAData) : (nfaStates M).length ≤ M.size := by
  have h1 : (M.trans.flatMap fun t => [t.1, t.2.2]).length = 2 * M.trans.length := by
    rw [List.length_flatMap]
    have : ∀ l : List (ℕ × ℕ × ℕ),
        (l.map fun t => ([t.1, t.2.2] : List ℕ).length).sum = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.length_cons]
        simp only [List.length_cons, List.length_nil]
        ring
    exact this _
  have h2 := le_sum_map M.trans (fun t => 1 + Problem.bitLen t.1 + Problem.bitLen t.2.1 +
    Problem.bitLen t.2.2) 2 (fun t _ => by
      have := one_le_bitLen t.1; have := one_le_bitLen t.2.1; omega)
  have h3 := le_sum_map M.init (fun s => 1 + Problem.bitLen s) 1 (fun _ _ => by omega)
  have h4 := le_sum_map M.final (fun s => 1 + Problem.bitLen s) 1 (fun _ _ => by omega)
  simp only [nfaStates, List.length_append, h1, Problem.NFAData.size]
  omega

theorem mem_vars_iff (i : Problem.BoolCRPQ) (k : ℕ) :
    k ∈ i.vars ↔ ∃ a ∈ i.atoms, a.src = k ∨ a.tgt = k := by
  unfold Problem.BoolCRPQ.vars
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨a, ha, Or.inl h⟩
    · exact ⟨a, ha, Or.inr h⟩
  · rintro ⟨a, ha, h | h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩

theorem vars_card_le (i : Problem.Instance) : i.vars.card ≤ 2 * i.atoms.length := by
  unfold Problem.BoolCRPQ.vars
  have h1 := Finset.card_union_le (i.atoms.map Problem.Atom.src).toFinset
    (i.atoms.map Problem.Atom.tgt).toFinset
  have h2 := List.toFinset_card_le (i.atoms.map Problem.Atom.src)
  have h3 := List.toFinset_card_le (i.atoms.map Problem.Atom.tgt)
  simp only [List.length_map] at h2 h3
  omega

theorem card_univ (i : Problem.Instance) :
    Fintype.card (Univ i) = i.vars.card + i.atoms.length + (stateSet i).card +
      Problem.size i := by
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

theorem card_univ_le (i : Problem.Instance) : Fintype.card (Univ i) ≤ 2 * Problem.size i := by
  rw [card_univ]
  have hv := vars_card_le i
  have hs : (stateSet i).card ≤ (i.atoms.map fun a => (nfaStates a.lang).length).sum := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_flatMap]
  have hl := le_sum_map i.atoms (fun _ => 1) 1 (fun _ _ => le_refl 1)
  have key : 3 * i.atoms.length + (i.atoms.map fun a => (nfaStates a.lang).length).sum ≤
      (i.atoms.map Problem.Atom.size).sum := by
    have h1 := le_sum_map i.atoms (fun a => 3 + (nfaStates a.lang).length) 3
      (fun _ _ => by omega)
    have h2 := sum_map_le_sum_map i.atoms (fun a => 3 + (nfaStates a.lang).length)
      Problem.Atom.size (fun a _ => by
        have := nfaStates_length_le a.lang
        have := one_le_bitLen a.src
        have := one_le_bitLen a.tgt
        simp only [Problem.Atom.size]
        omega)
    have h3 : (i.atoms.map fun a => 3 + (nfaStates a.lang).length).sum =
        3 * i.atoms.length + (i.atoms.map fun a => (nfaStates a.lang).length).sum :=
      sum_map_three_add i.atoms
    omega
  have : (i.atoms.map Problem.Atom.size).sum + 1 = Problem.size i := rfl
  omega

/-- The encoding of instances: universe `Spec.Univ i`, relations `Spec.relBool`.
The universe has between `Problem.size i` and `2 * Problem.size i` elements. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => relBool q i R
  card_le := Encoding.linear_bound (c := 2) fun i => by
    have := card_univ_le i
    rw [Nat.card_eq_fintype_card]
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    have := card_univ i
    rw [Nat.card_eq_fintype_card]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### The relations of an encoded instance -/

section Encoded

variable {p : ℕ} {i : Problem.Instance}

/-- The structure of an encoded instance, on `Spec.Univ i`. -/
@[reducible] def encStr (p : ℕ) (i : Problem.Instance) : (L p).Structure (Univ i) :=
  (encoding p).str i

attribute [local instance] encStr

theorem src_enc (x v : Univ i) :
    Src p x v ↔ ∃ j, x = Sum.inr (Sum.inl j) ∧ ∃ w, v = Sum.inl w ∧ w.1 = (i.atoms.get j).src := by
  change relBool p i (rSrc p) ![x, v] = true ↔ _
  rcases x with x | j | x | x <;> rcases v with v | v | v | v <;>
    simp [relBool, eq_comm]

theorem tgt_enc (x v : Univ i) :
    Tgt p x v ↔ ∃ j, x = Sum.inr (Sum.inl j) ∧ ∃ w, v = Sum.inl w ∧ w.1 = (i.atoms.get j).tgt := by
  change relBool p i (rTgt p) ![x, v] = true ↔ _
  rcases x with x | j | x | x <;> rcases v with v | v | v | v <;>
    simp [relBool, eq_comm]

theorem init_enc (x s : Univ i) :
    Init p x s ↔ ∃ j, x = Sum.inr (Sum.inl j) ∧
      ∃ s', s = Sum.inr (Sum.inr (Sum.inl s')) ∧ s'.1 ∈ (i.atoms.get j).lang.init := by
  change relBool p i (rInit p) ![x, s] = true ↔ _
  rcases x with x | j | x | x <;> rcases s with v | v | v | v <;>
    simp [relBool]

theorem final_enc (x s : Univ i) :
    Final p x s ↔ ∃ j, x = Sum.inr (Sum.inl j) ∧
      ∃ s', s = Sum.inr (Sum.inr (Sum.inl s')) ∧ s'.1 ∈ (i.atoms.get j).lang.final := by
  change relBool p i (rFinal p) ![x, s] = true ↔ _
  rcases x with x | j | x | x <;> rcases s with v | v | v | v <;>
    simp [relBool]

theorem trans_enc (c : Fin (p + 1)) (x s t : Univ i) :
    Trans p c x s t ↔ ∃ j, x = Sum.inr (Sum.inl j) ∧
      ∃ s', s = Sum.inr (Sum.inr (Sum.inl s')) ∧ ∃ t', t = Sum.inr (Sum.inr (Sum.inl t')) ∧
        ∃ tr ∈ (i.atoms.get j).lang.trans, tr.1 = s'.1 ∧ min tr.2.1 p = c.1 ∧ tr.2.2 = t'.1 := by
  change relBool p i (rTrans p c) ![x, s, t] = true ↔ _
  rcases x with x | j | x | x
  · simp [relBool]
  · rcases s with v | v | v | v <;> rcases t with w | w | w | w <;> simp [relBool]
  · simp [relBool]
  · simp [relBool]

theorem mem_stateSet {a : Problem.Atom} (ha : a ∈ i.atoms) {s : ℕ}
    (hs : s ∈ nfaStates a.lang) : s ∈ stateSet i := by
  simp only [stateSet, List.mem_toFinset, List.mem_flatMap]
  exact ⟨a, ha, hs⟩

theorem trans_mem_nfaStates {M : Problem.NFAData} {tr : ℕ × ℕ × ℕ} (h : tr ∈ M.trans) :
    tr.1 ∈ nfaStates M ∧ tr.2.2 ∈ nfaStates M := by
  simp only [nfaStates, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  exact ⟨Or.inl (Or.inl ⟨tr, h, Or.inl rfl⟩), Or.inl (Or.inl ⟨tr, h, Or.inr rfl⟩)⟩

theorem init_mem_nfaStates {M : Problem.NFAData} {s : ℕ} (h : s ∈ M.init) :
    s ∈ nfaStates M := by
  simp only [nfaStates, List.mem_append]
  exact Or.inl (Or.inr h)

theorem final_mem_nfaStates {M : Problem.NFAData} {s : ℕ} (h : s ∈ M.final) :
    s ∈ nfaStates M := by
  simp only [nfaStates, List.mem_append]
  exact Or.inr h

theorem size_pos (i : Problem.Instance) : 0 < Problem.size i := Nat.succ_pos _

/-- State numbers, as elements of the encoded universe (a padding element for a
number that is not a state). -/
def gEnc (i : Problem.Instance) (s : ℕ) : Univ i :=
  if h : s ∈ stateSet i then Sum.inr (Sum.inr (Sum.inl ⟨s, h⟩))
  else Sum.inr (Sum.inr (Sum.inr ⟨0, size_pos i⟩))

theorem gEnc_pos {s : ℕ} (h : s ∈ stateSet i) :
    gEnc i s = Sum.inr (Sum.inr (Sum.inl ⟨s, h⟩)) := by simp [gEnc, h]

theorem gEnc_neg {s : ℕ} (h : s ∉ stateSet i) :
    gEnc i s = Sum.inr (Sum.inr (Sum.inr ⟨0, size_pos i⟩)) := by simp [gEnc, h]

theorem lang_enc (j : Fin i.atoms.length) :
    (i.atoms.get j).lang.lang p = (nfaOf p (Sum.inr (Sum.inl j) : Univ i)).accepts := by
  have hj : i.atoms.get j ∈ i.atoms := List.get_mem _ _
  refine accepts_eq_of_sim _ _ (gEnc i) (fun s c => ?_) ?_ (fun s => ?_)
  · ext u
    simp only [nfaOf, Set.mem_ofPred_eq, Set.mem_image, Problem.NFAData.toNFA]
    rw [trans_enc]
    by_cases hs : s ∈ stateSet i
    · rw [gEnc_pos hs]
      constructor
      · rintro ⟨j', hj', s', hs', t', rfl, tr, htr, h1, h2, h3⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq] at hj' hs'
        subst hj' hs'
        have hc : tr.2.1 = c.1 := by
          simp only [Fin.val_castSucc] at h2
          have := c.2
          omega
        refine ⟨t'.1, ?_, gEnc_pos t'.2⟩
        have : tr = (s, c.1, t'.1) := by
          obtain ⟨a, b, d⟩ := tr
          simp only at h1 hc h3
          rw [h1, hc, h3]
        exact this ▸ htr
      · rintro ⟨t, ht, rfl⟩
        have htm := mem_stateSet hj (trans_mem_nfaStates ht).2
        refine ⟨j, rfl, ⟨s, hs⟩, rfl, ⟨t, htm⟩, gEnc_pos htm, (s, c.1, t), ht, rfl, ?_, rfl⟩
        simp only [Fin.val_castSucc]
        exact min_eq_left c.2.le
    · rw [gEnc_neg hs]
      constructor
      · rintro ⟨j', hj', s', hs', _⟩
        simp at hs'
      · rintro ⟨t, ht, rfl⟩
        exact absurd (mem_stateSet hj (trans_mem_nfaStates ht).1) hs
  · ext u
    simp only [nfaOf, Set.mem_ofPred_eq, Set.mem_image, Problem.NFAData.toNFA]
    rw [init_enc]
    constructor
    · rintro ⟨j', hj', s', rfl, hs'⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq] at hj'
      subst hj'
      exact ⟨s'.1, hs', gEnc_pos s'.2⟩
    · rintro ⟨s, hs, rfl⟩
      have hm := mem_stateSet hj (init_mem_nfaStates hs)
      exact ⟨j, rfl, ⟨s, hm⟩, gEnc_pos hm, hs⟩
  · simp only [nfaOf, Set.mem_ofPred_eq, Problem.NFAData.toNFA]
    rw [final_enc]
    by_cases hs : s ∈ stateSet i
    · rw [gEnc_pos hs]
      constructor
      · rintro ⟨j', hj', s', hs', h⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq] at hj' hs'
        subst hj' hs'
        exact h
      · intro h
        exact ⟨j, rfl, ⟨s, hs⟩, rfl, h⟩
    · rw [gEnc_neg hs]
      constructor
      · rintro ⟨j', hj', s', hs', _⟩
        simp at hs'
      · intro h
        exact absurd (mem_stateSet hj (final_mem_nfaStates h)) hs

theorem isVar_enc (u : Univ i) : IsVar p u ↔ ∃ w, u = Sum.inl w := by
  constructor
  · rintro (⟨x, w, h1, _⟩ | ⟨x, w, _, h2⟩)
    · obtain ⟨_, _, w', hw', _⟩ := (src_enc x u).mp h1
      exact ⟨w', hw'⟩
    · obtain ⟨_, _, w', hw', _⟩ := (tgt_enc x u).mp h2
      exact ⟨w', hw'⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨a, ha, h | h⟩ := (mem_vars_iff i k).mp hk
    · obtain ⟨j, rfl⟩ := List.get_of_mem ha
      refine Or.inl ⟨Sum.inr (Sum.inl j),
        Sum.inl ⟨(i.atoms.get j).tgt, Problem.BoolCRPQ.tgt_mem_vars ha⟩, ?_, ?_⟩
      · exact (src_enc _ _).mpr ⟨j, rfl, _, rfl, h.symm⟩
      · exact (tgt_enc _ _).mpr ⟨j, rfl, _, rfl, rfl⟩
    · obtain ⟨j, rfl⟩ := List.get_of_mem ha
      refine Or.inr ⟨Sum.inr (Sum.inl j),
        Sum.inl ⟨(i.atoms.get j).src, Problem.BoolCRPQ.src_mem_vars ha⟩, ?_, ?_⟩
      · exact (src_enc _ _).mpr ⟨j, rfl, _, rfl, rfl⟩
      · exact (tgt_enc _ _).mpr ⟨j, rfl, _, rfl, h.symm⟩

/-- The variables of an instance are the variables of its encoding. -/
noncomputable def varsEquiv (p : ℕ) (i : Problem.Instance) :
    {v // v ∈ i.vars} ≃ {u : Univ i // IsVar p u} :=
  Equiv.ofBijective (fun w => ⟨Sum.inl w, (isVar_enc _).mpr ⟨w, rfl⟩⟩)
    ⟨fun w w' h => Sum.inl_injective (congrArg Subtype.val h), fun u => by
      obtain ⟨w, hw⟩ := (isVar_enc (p := p) u.1).mp u.2
      exact ⟨w, Subtype.ext hw.symm⟩⟩

theorem overAlph_enc : OverAlph p (Univ i) ↔ i.OverAlphabet p := by
  constructor
  · intro h a ha tr htr
    by_contra hlt
    obtain ⟨j, rfl⟩ := List.get_of_mem ha
    have hm := trans_mem_nfaStates htr
    refine h (Sum.inr (Sum.inl j)) (Sum.inl ⟨_, Problem.BoolCRPQ.src_mem_vars ha⟩)
      (Sum.inl ⟨_, Problem.BoolCRPQ.tgt_mem_vars ha⟩)
      ((src_enc _ _).mpr ⟨j, rfl, _, rfl, rfl⟩) ((tgt_enc _ _).mpr ⟨j, rfl, _, rfl, rfl⟩)
      (Sum.inr (Sum.inr (Sum.inl ⟨tr.1, mem_stateSet ha hm.1⟩)))
      (Sum.inr (Sum.inr (Sum.inl ⟨tr.2.2, mem_stateSet ha hm.2⟩))) ?_
    refine (trans_enc _ _ _ _).mpr ⟨j, rfl, _, rfl, _, rfl, tr, htr, rfl, ?_, rfl⟩
    simp only [Fin.val_last]
    omega
  · intro h x v w hv _ s t ht
    obtain ⟨j, rfl, _⟩ := (src_enc _ _).mp hv
    obtain ⟨j', hj', s', _, t', _, tr, htr, _, h2, _⟩ := (trans_enc _ _ _ _).mp ht
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hj'
    subst hj'
    have := h _ (List.get_mem _ _) tr htr
    simp only [Fin.val_last] at h2
    omega

theorem satIn_enc (G : Problem.GraphDB p) : Problem.Satisfies G i ↔ SatIn p (Univ i) G := by
  rw [satisfies_iff_absSat]
  refine absSat_transfer (varsEquiv p i) (fun a => ?_) (fun o => ?_) G
  · obtain ⟨j, hj⟩ := List.get_of_mem a.2
    refine ⟨⟨(Sum.inr (Sum.inl j), Sum.inl ⟨(i.atoms.get j).src,
        Problem.BoolCRPQ.src_mem_vars (List.get_mem _ _)⟩,
        Sum.inl ⟨(i.atoms.get j).tgt, Problem.BoolCRPQ.tgt_mem_vars (List.get_mem _ _)⟩),
        (src_enc _ _).mpr ⟨j, rfl, _, rfl, rfl⟩, (tgt_enc _ _).mpr ⟨j, rfl, _, rfl, rfl⟩⟩,
      ?_, ?_, ?_⟩
    · apply Subtype.ext
      change Sum.inl _ = Sum.inl _
      congr 2
      rw [hj]
    · apply Subtype.ext
      change Sum.inl _ = Sum.inl _
      congr 2
      rw [hj]
    · rw [← lang_enc, hj]
  · obtain ⟨⟨x, v, w⟩, hv, hw⟩ := o
    obtain ⟨j, rfl, v', rfl, hv'⟩ := (src_enc _ _).mp hv
    obtain ⟨j', hj', w', rfl, hw'⟩ := (tgt_enc _ _).mp hw
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hj'
    subst hj'
    refine ⟨⟨i.atoms.get j, List.get_mem _ _⟩, ?_, ?_, ?_⟩
    · apply Subtype.ext
      change Sum.inl _ = Sum.inl _
      congr 1
      exact Subtype.ext hv'.symm
    · apply Subtype.ext
      change Sum.inl _ = Sum.inl _
      congr 1
      exact Subtype.ext hw'.symm
    · exact lang_enc j

end Encoded

/-- The encoding is faithful: an instance is a yes-instance exactly when its
encoding is a (well-formed) yes-instance of `Spec.problem`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  let _ := encStr q i
  change Problem.IsYes q i ↔ wellFormed q (Univ i) ∧ Yes q (Univ i)
  have hcard : Nat.card {u : Univ i // IsVar q u} = i.vars.card := by
    rw [← Nat.card_congr (varsEquiv q i), Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold Problem.IsYes Yes Problem.Equivalent
  rw [hcard, overAlph_enc]
  simp only [satIn_enc, wellFormed_holds, true_and]

/-! ### The decoding -/

section Decoding

variable {p : ℕ} (S : FinPresentation (L p))

/-- The NFA of the element `x` of a presented structure: states are element
indices; a transition `(s, c, t)` for every `trans c (x, s, t)` (so `c = p` for
the symbol of the letters outside the alphabet); initial and final states read
off `init` and `final`. -/
def decNFA (x : Fin S.card) : Problem.NFAData where
  trans := (List.finRange S.card).flatMap fun s => (List.finRange S.card).flatMap fun t =>
    (List.finRange (p + 1)).filterMap fun c =>
      if S.relBool (rTrans p c) ![x, s, t] then some (s.1, c.1, t.1) else none
  init := ((List.finRange S.card).filter fun s => S.relBool (rInit p) ![x, s]).map Fin.val
  final := ((List.finRange S.card).filter fun s => S.relBool (rFinal p) ![x, s]).map Fin.val

/-- The Boolean CRPQ decoded from a presented structure: one atom
`v —L(x)→ w` for every element `x` and every pair of a source `v` and a target `w`
of `x`, with the NFA `Spec.decNFA S x`; variables are element indices. -/
def decode : Problem.BoolCRPQ where
  atoms := (List.finRange S.card).flatMap fun x => (List.finRange S.card).flatMap fun v =>
    (List.finRange S.card).filterMap fun w =>
      if S.relBool (rSrc p) ![x, v] && S.relBool (rTgt p) ![x, w] then
        some ⟨v.1, decNFA S x, w.1⟩
      else none

theorem mem_decode_atoms (a : Problem.Atom) :
    a ∈ (decode S).atoms ↔ ∃ x v w : Fin S.card, Src p x v ∧ Tgt p x w ∧
      a = ⟨v.1, decNFA S x, w.1⟩ := by
  simp only [decode, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true]
  constructor
  · rintro ⟨x, v, w, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, v, w, h1, h2, rfl⟩
  · rintro ⟨x, v, w, h1, h2, rfl⟩
    exact ⟨x, v, w, ⟨h1, h2⟩, rfl⟩

theorem mem_decNFA_trans (x : Fin S.card) (tr : ℕ × ℕ × ℕ) :
    tr ∈ (decNFA S x).trans ↔ ∃ (s t : Fin S.card) (c : Fin (p + 1)), Trans p c x s t ∧
      tr = (s.1, c.1, t.1) := by
  simp only [decNFA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨s, t, c, h, rfl⟩
    exact ⟨s, t, c, h, rfl⟩
  · rintro ⟨s, t, c, h, rfl⟩
    exact ⟨s, t, c, h, rfl⟩

theorem mem_decNFA_init (x : Fin S.card) (k : ℕ) :
    k ∈ (decNFA S x).init ↔ ∃ s : Fin S.card, Init p x s ∧ s.1 = k := by
  simp only [decNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  rfl

theorem mem_decNFA_final (x : Fin S.card) (k : ℕ) :
    k ∈ (decNFA S x).final ↔ ∃ s : Fin S.card, Final p x s ∧ s.1 = k := by
  simp only [decNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  rfl

theorem lang_dec (x : Fin S.card) : (nfaOf p x).accepts = (decNFA S x).lang p := by
  refine accepts_eq_of_sim _ _ Fin.val (fun s c => ?_) ?_ (fun s => ?_)
  · ext k
    simp only [nfaOf, Set.mem_ofPred_eq, Set.mem_image, Problem.NFAData.toNFA]
    rw [mem_decNFA_trans]
    constructor
    · rintro ⟨s', t', c', h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have hs : s' = s := Fin.ext h1.symm
      have hc : c' = c.castSucc := Fin.ext h2.symm
      subst hs hc
      exact ⟨t', h, h3.symm⟩
    · rintro ⟨t, h, rfl⟩
      exact ⟨s, t, c.castSucc, h, rfl⟩
  · ext k
    simp only [nfaOf, Set.mem_ofPred_eq, Set.mem_image, Problem.NFAData.toNFA]
    rw [mem_decNFA_init]
  · simp only [nfaOf, Set.mem_ofPred_eq, Problem.NFAData.toNFA]
    rw [mem_decNFA_final]
    constructor
    · rintro ⟨s', h, he⟩
      exact Fin.ext he ▸ h
    · intro h
      exact ⟨s, h, rfl⟩

theorem mem_decode_vars (k : ℕ) :
    k ∈ (decode S).vars ↔ ∃ x v w : Fin S.card, Src p x v ∧ Tgt p x w ∧ (v.1 = k ∨ w.1 = k) := by
  rw [mem_vars_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨x, v, w, hv, hw, rfl⟩ := (mem_decode_atoms S a).mp ha
    exact ⟨x, v, w, hv, hw, h⟩
  · rintro ⟨x, v, w, hv, hw, h⟩
    exact ⟨_, (mem_decode_atoms S _).mpr ⟨x, v, w, hv, hw, rfl⟩, h⟩

/-- The variables of a presented structure are the variables of its decoding. -/
noncomputable def varsDec : {u : Fin S.card // IsVar p u} ≃ {k // k ∈ (decode S).vars} :=
  Equiv.ofBijective
    (fun u => ⟨u.1.1, (mem_decode_vars S _).mpr (by
      rcases u.2 with ⟨x, w, h1, h2⟩ | ⟨x, w, h1, h2⟩
      · exact ⟨x, u.1, w, h1, h2, Or.inl rfl⟩
      · exact ⟨x, w, u.1, h1, h2, Or.inr rfl⟩)⟩)
    ⟨fun u u' h => Subtype.ext (Fin.ext (congrArg Subtype.val h)), fun k => by
      obtain ⟨x, v, w, hv, hw, h | h⟩ := (mem_decode_vars S k.1).mp k.2
      · exact ⟨⟨v, Or.inl ⟨x, w, hv, hw⟩⟩, Subtype.ext h⟩
      · exact ⟨⟨w, Or.inr ⟨x, v, hv, hw⟩⟩, Subtype.ext h⟩⟩

theorem overAlph_dec : OverAlph p (Fin S.card) ↔ (decode S).OverAlphabet p := by
  constructor
  · intro h a ha tr htr
    obtain ⟨x, v, w, hv, hw, rfl⟩ := (mem_decode_atoms S a).mp ha
    obtain ⟨s, t, c, hc, rfl⟩ := (mem_decNFA_trans S x tr).mp htr
    by_contra hlt
    simp only at hlt
    have : c = Fin.last p := Fin.ext (by have := c.2; simp only [Fin.val_last]; omega)
    subst this
    exact h x v w hv hw s t hc
  · intro h x v w hv hw s t ht
    have := h _ ((mem_decode_atoms S _).mpr ⟨x, v, w, hv, hw, rfl⟩) (s.1, p, t.1)
      ((mem_decNFA_trans S x _).mpr ⟨s, t, Fin.last p, ht, rfl⟩)
    exact lt_irrefl _ this

theorem satIn_dec (G : Problem.GraphDB p) :
    SatIn p (Fin S.card) G ↔ Problem.Satisfies G (decode S) := by
  rw [satisfies_iff_absSat]
  refine absSat_transfer (varsDec S) (fun o => ?_) (fun a => ?_) G
  · obtain ⟨⟨x, v, w⟩, hv, hw⟩ := o
    exact ⟨⟨_, (mem_decode_atoms S _).mpr ⟨x, v, w, hv, hw, rfl⟩⟩, rfl, rfl, lang_dec S x⟩
  · obtain ⟨a, ha⟩ := a
    obtain ⟨x, v, w, hv, hw, rfl⟩ := (mem_decode_atoms S a).mp ha
    exact ⟨⟨(x, v, w), hv, hw⟩, rfl, rfl, lang_dec S x⟩

theorem isYes_decode_iff : Problem.IsYes p (decode S) ↔ Yes p (Fin S.card) := by
  have hcard : Nat.card {u : Fin S.card // IsVar p u} = (decode S).vars.card := by
    rw [Nat.card_congr (varsDec S), Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold Problem.IsYes Yes Problem.Equivalent
  rw [hcard, overAlph_dec]
  simp only [satIn_dec]

end Decoding

/-- The decoding: every presented structure decodes to `Spec.decode S`. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec S := some (decode S)
  sound S i hi := by
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact isYes_decode_iff S
  total _ _ _ := rfl

end Spec

/-- Theorem 6.2, second sentence: for some fixed alphabet, deciding whether a
Boolean CRPQ with four variables is equivalent to a Boolean CRPQ with a single
atom is EXPSPACE-hard. -/
def MainStatement : Prop :=
  ∃ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
