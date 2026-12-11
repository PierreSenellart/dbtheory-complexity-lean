import Problem
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# UCRPQ minimization on finite structures

The minimization problem for UCRPQs (`Problem.IsYes`) as a decision problem on finite
structures of the vocabulary `Spec.L`, with a size-honest encoding of the concrete instances
(`Spec.encoding`), its faithfulness (`Spec.faithful`), and a computable decoding of
well-formed structures (`Spec.decoding`).

An encoded instance has one element per letter (of the alphabet, or labelling a transition),
per disjunct, per output entry of a disjunct, per variable of a disjunct, per atom of a
disjunct, and per state mentioned by the automaton of an atom; letters, variables and states
are thus represented by elements, not by their numbers. The arity and the bound `k` are
written in unary, as the numbers of marked elements, after capping. Padding elements, as many
as the size of the instance, make the universe linear in the size. See `Spec.NOTES.md`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ## Vocabulary -/

/-- The relational vocabulary of UCRPQ minimization instances. -/
fo_language L with uc where
  /-- `alph a`: the letter `a` belongs to the alphabet. -/
  alph : 1
  /-- `disj d`: `d` is a disjunct (a CRPQ) of the query. -/
  disj : 1
  /-- `out o d`: `o` is an entry of the output tuple of the disjunct `d`. -/
  out : 2
  /-- `outVar o x`: the output entry `o` is the variable `x`. -/
  outVar : 2
  /-- `outLt o o'`: the output entry `o` comes before the output entry `o'`. -/
  outLt : 2
  /-- `atom t d`: `t` is an atom of the disjunct `d`. -/
  atom : 2
  /-- `src t x`: the source variable of the atom `t` is `x`. -/
  src : 2
  /-- `tgt t x`: the target variable of the atom `t` is `x`. -/
  tgt : 2
  /-- `state t q`: `q` is a declared state of the automaton of the atom `t`. -/
  state : 2
  /-- `init t q`: `q` is an initial state of the automaton of the atom `t`. -/
  init : 2
  /-- `final t q`: `q` is a final state of the automaton of the atom `t`. -/
  final : 2
  /-- `trans t p a q`: the automaton of the atom `t` has the transition `p —a→ q`. -/
  trans : 4
  /-- `arity u`: `u` is one of the marked elements whose number is the arity. -/
  arity : 1
  /-- `bound u`: `u` is one of the marked elements whose number is the bound `k`. -/
  bound : 1

section Predicates

variable {A : Type} [Spec.L.Structure A]

/-- `a` is a letter of the alphabet. -/
def IsAlph (a : A) : Prop := RelMap ucAlph ![a]
/-- `d` is a disjunct. -/
def IsDisj (d : A) : Prop := RelMap ucDisj ![d]
/-- `o` is an output entry of `d`. -/
def Out (o d : A) : Prop := RelMap ucOut ![o, d]
/-- The output entry `o` is the variable `x`. -/
def OutVar (o x : A) : Prop := RelMap ucOutVar ![o, x]
/-- The output entry `o` precedes `o'`. -/
def OutLt (o o' : A) : Prop := RelMap ucOutLt ![o, o']
/-- `t` is an atom of `d`. -/
def AtomOf (t d : A) : Prop := RelMap ucAtom ![t, d]
/-- The source of the atom `t` is `x`. -/
def Src (t x : A) : Prop := RelMap ucSrc ![t, x]
/-- The target of the atom `t` is `x`. -/
def Tgt (t x : A) : Prop := RelMap ucTgt ![t, x]
/-- `q` is a declared state of the automaton of `t`. -/
def IsState (t q : A) : Prop := RelMap ucState ![t, q]
/-- `q` is an initial state of the automaton of `t`. -/
def Init (t q : A) : Prop := RelMap ucInit ![t, q]
/-- `q` is a final state of the automaton of `t`. -/
def Final (t q : A) : Prop := RelMap ucFinal ![t, q]
/-- The automaton of `t` has the transition `p —a→ q`. -/
def Trans (t p a q : A) : Prop := RelMap ucTrans ![t, p, a, q]
/-- `u` is an arity unit. -/
def ArityU (u : A) : Prop := RelMap ucArity ![u]
/-- `u` is a bound unit. -/
def BoundU (u : A) : Prop := RelMap ucBound ![u]

end Predicates

/-! ## Runs of labelled transition relations -/

/-- A run of a labelled transition relation `δ` from `p` to `r` reading `w`. Both the paths
of a graph database and the runs of an automaton are of this form. -/
inductive GRun {S β : Type*} (δ : S → β → S → Prop) : S → List β → S → Prop
  | nil (p : S) : GRun δ p [] p
  | cons {p q r : S} {a : β} {w : List β} : δ p a q → GRun δ q w r → GRun δ p (a :: w) r

theorem path_iff_grun {α : Finset ℕ} (G : GraphDB α) (u : Fin G.numNodes) (w : List ℕ)
    (v : Fin G.numNodes) : G.Path u w v ↔ GRun G.edge u w v := by
  constructor
  · intro h
    induction h with
    | nil u => exact .nil u
    | cons he _ ih => exact .cons he ih
  · intro h
    induction h with
    | nil u => exact .nil u
    | cons he _ ih => exact .cons he ih

theorem run_iff_grun (N : NFA) (p : ℕ) (w : List ℕ) (q : ℕ) :
    N.Run p w q ↔ GRun (fun p a q => (p, a, q) ∈ N.trans) p w q := by
  constructor
  · intro h
    induction h with
    | nil u => exact .nil u
    | cons he _ ih => exact .cons he ih
  · intro h
    induction h with
    | nil u => exact .nil u
    | cons he _ ih => exact .cons he ih

section GRunMap

variable {S S' β β' : Type*} {δ : S → β → S → Prop} {δ' : S' → β' → S' → Prop}

theorem grun_fwd (g : S → S') (f : β → β') (Q : Set S)
    (h : ∀ p ∈ Q, ∀ a q, δ p a q → q ∈ Q ∧ δ' (g p) (f a) (g q))
    {p : S} {w : List β} {q : S} (hr : GRun δ p w q) (hp : p ∈ Q) :
    GRun δ' (g p) (w.map f) (g q) ∧ q ∈ Q := by
  induction hr with
  | nil p => exact ⟨.nil _, hp⟩
  | cons hs _ ih =>
    obtain ⟨hq, hs'⟩ := h _ hp _ _ hs
    obtain ⟨r1, r2⟩ := ih hq
    exact ⟨.cons hs' r1, r2⟩

theorem grun_bwd (g : S → S') (f : β → β') (Q : Set S) (X : Set β)
    (h : ∀ p ∈ Q, ∀ a ∈ X, ∀ e, δ' (g p) (f a) e → ∃ q ∈ Q, δ p a q ∧ g q = e)
    {w : List β} (hw : ∀ a ∈ w, a ∈ X) {p : S} (hp : p ∈ Q) {e : S'}
    (hr : GRun δ' (g p) (w.map f) e) : ∃ q ∈ Q, GRun δ p w q ∧ g q = e := by
  induction w generalizing p with
  | nil =>
    cases hr
    exact ⟨p, hp, .nil p, rfl⟩
  | cons a w ih =>
    cases hr with
    | cons hs hr' =>
      obtain ⟨q, hq, hpq, rfl⟩ := h p hp a (hw a (by simp)) _ hs
      obtain ⟨r, hr, hrun, hre⟩ := ih (fun b hb => hw b (by simp [hb])) hq hr'
      exact ⟨r, hr, .cons hpq hrun, hre⟩

/-- Runs of a relation pushed forward along a letter map. -/
theorem grun_push (f : β → β') {E : S → β → S → Prop} {u : S} {w' : List β'} {v : S} :
    GRun (fun u b v => ∃ a, E u a v ∧ f a = b) u w' v ↔
      ∃ w, GRun E u w v ∧ w.map f = w' := by
  constructor
  · intro h
    induction h with
    | nil u => exact ⟨[], .nil u, rfl⟩
    | cons hs _ ih =>
      obtain ⟨a, he, rfl⟩ := hs
      obtain ⟨w, hw, rfl⟩ := ih
      exact ⟨a :: w, .cons he hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    induction hw with
    | nil u => exact .nil u
    | cons he _ ih => exact .cons ⟨_, he, rfl⟩ ih

end GRunMap

theorem grun_labels {S β : Type*} {E : S → β → S → Prop} (X : Set β)
    (hE : ∀ u a v, E u a v → a ∈ X) {u : S} {w : List β} {v : S} (h : GRun E u w v) :
    ∀ a ∈ w, a ∈ X := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hE _ _ _ he
    · exact ih b hb

theorem map_injOn {β β' : Type*} {f : β → β'} {X : Set β} (hf : Set.InjOn f X) :
    ∀ {w₁ w₂ : List β}, (∀ a ∈ w₁, a ∈ X) → (∀ a ∈ w₂, a ∈ X) → w₁.map f = w₂.map f → w₁ = w₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: w₁, b :: w₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf (h₁ a (by simp)) (h₂ b (by simp)) h.1,
      map_injOn hf (fun c hc => h₁ c (by simp [hc])) (fun c hc => h₂ c (by simp [hc])) h.2]

/-! ## Satisfaction without subtypes -/

/-- Satisfaction of a CRPQ, with the variable mapping a total function on `ℕ`; a CRPQ without
variables is handled separately, as it is the only one that can hold on the empty
database. -/
def SatT {α : Finset ℕ} (γ : CRPQ) (G : GraphDB α) (u : List (Fin G.numNodes)) : Prop :=
  (∃ f : ℕ → Fin G.numNodes, γ.outputs.map f = u ∧
    ∀ a ∈ γ.atoms, ∃ w : List ℕ, a.lang.Accepts w ∧ G.Path (f a.src) w (f a.tgt)) ∨
  (γ.vars = [] ∧ u = [])

theorem vars_eq_nil {γ : CRPQ} : γ.vars = [] ↔ γ.outputs = [] ∧ γ.atoms = [] := by
  simp only [CRPQ.vars, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using h2 a ha⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem satisfies_iff_satT {α : Finset ℕ} (γ : CRPQ) (G : GraphDB α)
    (u : List (Fin G.numNodes)) : γ.Satisfies G u ↔ SatT γ G u := by
  classical
  constructor
  · rintro ⟨f, hout, hat⟩
    by_cases hn : Nonempty (Fin G.numNodes)
    · obtain ⟨d⟩ := hn
      let f' : ℕ → Fin G.numNodes := fun x => if h : x ∈ γ.vars then f ⟨x, h⟩ else d
      refine Or.inl ⟨f', ?_, fun a ha => ?_⟩
      · rw [← hout]
        conv_lhs => rw [← List.attach_map_subtype_val γ.outputs]
        rw [List.map_map]
        refine List.map_congr_left fun z _ => ?_
        simp [f', γ.output_mem_vars z.2]
      · obtain ⟨w, hw, hp⟩ := hat a ha
        refine ⟨w, hw, ?_⟩
        simpa [f', γ.src_mem_vars ha, γ.tgt_mem_vars ha] using hp
    · have hv : γ.vars = [] := by
        rcases hγ : γ.vars with _ | ⟨x, l⟩
        · rfl
        · exact absurd ⟨f ⟨x, by simp [hγ]⟩⟩ hn
      have hu : u = [] := by
        rcases u with _ | ⟨x, l⟩
        · rfl
        · exact absurd ⟨x⟩ hn
      exact Or.inr ⟨hv, hu⟩
  · rintro (⟨f, hout, hat⟩ | ⟨hv, rfl⟩)
    · refine ⟨fun z => f z.1, ?_, fun a ha => hat a ha⟩
      rw [← hout]
      exact List.attach_map_val
    · obtain ⟨ho, ha⟩ := vars_eq_nil.1 hv
      refine ⟨fun z => absurd z.2 (by simp [hv]), ?_, fun a h => by simp [ha] at h⟩
      simp [ho]

/-! ## States of an automaton -/

/-- The states mentioned by an automaton: its initial and final states and the endpoints of
its transitions. -/
def statesN (N : NFA) : List ℕ :=
  N.initial ++ N.final ++ N.trans.flatMap fun t => [t.1, t.2.2]

theorem mem_statesN_init {N : NFA} {q : ℕ} (h : q ∈ N.initial) : q ∈ statesN N := by
  simp [statesN, h]

theorem mem_statesN_final {N : NFA} {q : ℕ} (h : q ∈ N.final) : q ∈ statesN N := by
  simp [statesN, h]

theorem mem_statesN_trans {N : NFA} {t : ℕ × ℕ × ℕ} (h : t ∈ N.trans) :
    t.1 ∈ statesN N ∧ t.2.2 ∈ statesN N := by
  constructor <;> simp only [statesN, List.mem_append, List.mem_flatMap] <;>
    exact Or.inr ⟨t, h, by simp⟩

/-- Acceptance by an automaton, read through a map of its states and a map of its letters
into another labelled transition system. -/
theorem accepts_iff {T β : Type*} (N : NFA) (sm : ℕ → T) (lm : ℕ → β) (X : Set ℕ)
    (I' F' : T → Prop) (δ' : T → β → T → Prop)
    (hX : ∀ tr ∈ N.trans, tr.2.1 ∈ X) (hlm : Set.InjOn lm X)
    (hsm : Set.InjOn sm {q | q ∈ statesN N})
    (hI : ∀ e, I' e ↔ ∃ q ∈ N.initial, sm q = e) (hF : ∀ e, F' e ↔ ∃ q ∈ N.final, sm q = e)
    (hδ : ∀ e b e', δ' e b e' ↔ ∃ tr ∈ N.trans, sm tr.1 = e ∧ lm tr.2.1 = b ∧ sm tr.2.2 = e')
    (w : List ℕ) (hw : ∀ a ∈ w, a ∈ X) :
    N.Accepts w ↔ ∃ e e', I' e ∧ F' e' ∧ GRun δ' e (w.map lm) e' := by
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    have := grun_fwd (δ' := δ') sm lm {q | q ∈ statesN N}
      (fun p _ a q h => ⟨(mem_statesN_trans h).2, (hδ _ _ _).2 ⟨(p, a, q), h, rfl, rfl, rfl⟩⟩)
      ((run_iff_grun N p w q).1 hr) (mem_statesN_init hp)
    exact ⟨sm p, sm q, (hI _).2 ⟨p, hp, rfl⟩, (hF _).2 ⟨q, hq, rfl⟩, this.1⟩
  · rintro ⟨e, e', he, he', hr⟩
    obtain ⟨p, hp, rfl⟩ := (hI e).1 he
    obtain ⟨q', hq', rfl⟩ := (hF e').1 he'
    obtain ⟨q, hq, hrun, hqq⟩ := grun_bwd (δ := fun p a q => (p, a, q) ∈ N.trans) sm lm
      {q | q ∈ statesN N} X (fun p hp a ha e h => by
        obtain ⟨tr, htr, h1, h2, h3⟩ := (hδ _ _ _).1 h
        have e1 : tr.1 = p := hsm (mem_statesN_trans htr).1 hp h1
        have e2 : tr.2.1 = a := hlm (hX tr htr) ha h2
        refine ⟨tr.2.2, (mem_statesN_trans htr).2, ?_, h3⟩
        rw [← e1, ← e2]
        exact htr) hw (mem_statesN_init hp) hr
    have : q = q' := hsm hq (mem_statesN_final hq') hqq
    subst this
    exact ⟨p, hp, q, hq', (run_iff_grun N p w q).2 hrun⟩

/-! ## Renaming letters -/

/-- Rename the letters of an automaton. -/
def mapNFA (σ : ℕ → ℕ) (N : NFA) : NFA :=
  { N with trans := N.trans.map fun t => (t.1, σ t.2.1, t.2.2) }

/-- Rename the letters of an atom. -/
def mapAtom (σ : ℕ → ℕ) (a : Atom) : Atom := { a with lang := mapNFA σ a.lang }

/-- Rename the letters of a CRPQ. -/
def mapCRPQ (σ : ℕ → ℕ) (γ : CRPQ) : CRPQ := { γ with atoms := γ.atoms.map (mapAtom σ) }

/-- Rename the letters of a UCRPQ. -/
def mapUCRPQ (σ : ℕ → ℕ) (Γ : UCRPQ) : UCRPQ :=
  { Γ with disjuncts := Γ.disjuncts.map (mapCRPQ σ) }

/-- The graph database over `α` whose `a`-edges are the `σ a`-edges of `G`. -/
def pullG {β : Finset ℕ} (σ : ℕ → ℕ) (G : GraphDB β) (α : Finset ℕ) : GraphDB α where
  numNodes := G.numNodes
  edge u a v := a ∈ α ∧ G.edge u (σ a) v
  edge_label _ _ _ h := h.1

theorem accepts_mapL (σ : ℕ → ℕ) (X : Set ℕ) (hσ : Set.InjOn σ X) (N : NFA)
    (hX : ∀ tr ∈ N.trans, tr.2.1 ∈ X) (w : List ℕ) (hw : ∀ a ∈ w, a ∈ X) :
    N.Accepts w ↔ (mapNFA σ N).Accepts (w.map σ) := by
  rw [accepts_iff N id σ X (· ∈ N.initial) (· ∈ N.final)
    (fun p a q => (p, a, q) ∈ (mapNFA σ N).trans) hX hσ (Set.injOn_id _) (by simp) (by simp)
    (fun e b e' => by simp [mapNFA]) w hw]
  constructor
  · rintro ⟨e, e', he, he', hr⟩
    exact ⟨e, he, e', he', (run_iff_grun _ _ _ _).2 hr⟩
  · rintro ⟨e, he, e', he', hr⟩
    exact ⟨e, e', he, he', (run_iff_grun _ _ _ _).1 hr⟩

theorem vars_mapL (σ : ℕ → ℕ) (γ : CRPQ) : (mapCRPQ σ γ).vars = γ.vars := by
  simp [CRPQ.vars, mapCRPQ, mapAtom, List.flatMap_map]

theorem satT_mapL {α β : Finset ℕ} (σ : ℕ → ℕ) (hinj : Set.InjOn σ α)
    (hsurj : ∀ b ∈ β, ∃ a ∈ α, σ a = b) (G : GraphDB β) (γ : CRPQ)
    (hγ : ∀ at_ ∈ γ.atoms, ∀ tr ∈ at_.lang.trans, tr.2.1 ∈ α) (u : List (Fin G.numNodes)) :
    SatT γ (pullG σ G α) u ↔ SatT (mapCRPQ σ γ) G u := by
  have hpath : ∀ x y (w' : List ℕ), G.Path x w' y ↔
      ∃ w, (pullG σ G α).Path x w y ∧ w.map σ = w' := by
    intro x y w'
    have he : G.edge = fun u b v => ∃ a, (a ∈ α ∧ G.edge u (σ a) v) ∧ σ a = b := by
      funext u b v
      apply propext
      constructor
      · intro h
        obtain ⟨a, ha, rfl⟩ := hsurj b (G.edge_label _ _ _ h)
        exact ⟨a, ⟨ha, h⟩, rfl⟩
      · rintro ⟨a, ⟨_, h⟩, rfl⟩
        exact h
    rw [path_iff_grun, he]
    exact (grun_push (E := fun u a v => a ∈ α ∧ G.edge u (σ a) v) σ).trans
      (exists_congr fun w => and_congr (path_iff_grun (pullG σ G α) x w y).symm Iff.rfl)
  have hatom : ∀ at_ ∈ γ.atoms, ∀ x y : Fin G.numNodes,
      (∃ w, at_.lang.Accepts w ∧ (pullG σ G α).Path x w y) ↔
        ∃ w', (mapAtom σ at_).lang.Accepts w' ∧ G.Path x w' y := by
    intro at_ hat x y
    constructor
    · rintro ⟨w, hw, hp⟩
      have hwα := grun_labels (α : Set ℕ) (fun _ _ _ h => h.1) ((path_iff_grun _ _ _ _).1 hp)
      exact ⟨w.map σ, (accepts_mapL σ α hinj _ (hγ at_ hat) w hwα).1 hw,
        (hpath x y _).2 ⟨w, hp, rfl⟩⟩
    · rintro ⟨w', hw', hp⟩
      obtain ⟨w, hp', rfl⟩ := (hpath x y w').1 hp
      have hwα := grun_labels (α : Set ℕ) (fun _ _ _ h => h.1) ((path_iff_grun _ _ _ _).1 hp')
      exact ⟨w, (accepts_mapL σ α hinj _ (hγ at_ hat) w hwα).2 hw', hp'⟩
  unfold SatT
  rw [vars_mapL]
  refine or_congr (exists_congr fun f => and_congr Iff.rfl ?_) Iff.rfl
  simp only [mapCRPQ, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun at_ hat => hatom at_ hat _ _

/-! ## Reading a structure -/

section Reading

variable {A : Type} [Spec.L.Structure A]

/-- The edges of `G`, with every letter replaced by its image under `lm`. -/
def pushG {α : Finset ℕ} (lm : ℕ → A) (G : GraphDB α) :
    Fin G.numNodes → A → Fin G.numNodes → Prop :=
  fun u e v => ∃ a, G.edge u a v ∧ lm a = e

/-- The automaton of the atom `t` accepts the word `w` of letters of the structure. -/
def AccA (t : A) (w : List A) : Prop :=
  ∃ e e', Init t e ∧ Final t e' ∧ GRun (Trans t) e w e'

/-- The number of output entries of `d`. -/
noncomputable def outCount (d : A) : ℕ := Set.ncard {o | Out o d}

/-- The position of the output entry `o` in the output tuple of `d`: the number of output
entries of `d` before it. -/
noncomputable def rank (d o : A) : ℕ := Set.ncard {o' | Out o' d ∧ OutLt o' o}

/-- The tuple `u` satisfies the disjunct `d` on the edge relation `E` (labelled by elements of
the structure). -/
def SatA {n : ℕ} (d : A) (E : Fin n → A → Fin n → Prop) (u : List (Fin n)) : Prop :=
  (∃ f : A → Fin n, u.length = outCount d ∧
      (∀ o x, Out o d → OutVar o x → u[rank d o]? = some (f x)) ∧
      ∀ t, AtomOf t d → ∀ x y, Src t x → Tgt t y → ∃ w, AccA t w ∧ GRun E (f x) w (f y)) ∨
    ((∀ o, ¬ Out o d) ∧ (∀ t, ¬ AtomOf t d) ∧ u = [])

/-- The tuple `u` satisfies some disjunct on `E`. -/
def QA {n : ℕ} (E : Fin n → A → Fin n → Prop) (u : List (Fin n)) : Prop :=
  ∃ d, IsDisj d ∧ SatA d E u

/-- The automaton of the atom `t` is well formed. -/
def WFAN (t : A) : Prop :=
  (∀ e, Init t e → IsState t e) ∧ (∀ e, Final t e → IsState t e) ∧
    ∀ p b q, Trans t p b q → IsState t p ∧ IsAlph b ∧ IsState t q

variable (A) in
/-- The query of the structure is well formed: every disjunct has as many output entries as
there are arity units, and the automata of its atoms are well formed. -/
def WFA : Prop :=
  ∀ d : A, IsDisj d → outCount d = Set.ncard {u : A | ArityU u} ∧ ∀ t, AtomOf t d → WFAN t

/-- The atom `t` represents the automaton `N`, through the letter map `lm`. -/
def RepN (lm : ℕ → A) (t : A) (N : NFA) : Prop :=
  ∃ sm : ℕ → A, Set.InjOn sm {q | q ∈ statesN N} ∧
    (∀ q ∈ statesN N, IsState t (sm q) ↔ q < N.numStates) ∧
    (∀ e, Init t e ↔ ∃ q ∈ N.initial, sm q = e) ∧
    (∀ e, Final t e ↔ ∃ q ∈ N.final, sm q = e) ∧
    (∀ e b e', Trans t e b e' ↔ ∃ tr ∈ N.trans, sm tr.1 = e ∧ lm tr.2.1 = b ∧ sm tr.2.2 = e')

/-- The atom `t` represents the atom `a`, through the letter map `lm` and the variable
map `vm`. -/
def RepAtom (lm vm : ℕ → A) (t : A) (a : Atom) : Prop :=
  (∀ x, Src t x ↔ x = vm a.src) ∧ (∀ x, Tgt t x ↔ x = vm a.tgt) ∧ RepN lm t a.lang

/-- The disjunct `d` represents the CRPQ `γ`, through the letter map `lm`. -/
def RepC (lm : ℕ → A) (d : A) (γ : CRPQ) : Prop :=
  ∃ vm om : ℕ → A, Set.InjOn vm {x | x ∈ γ.vars} ∧
    Set.InjOn om (Set.Iio γ.outputs.length) ∧
    (∀ o, Out o d ↔ ∃ i < γ.outputs.length, om i = o) ∧
    (∀ i < γ.outputs.length, ∀ j < γ.outputs.length, OutLt (om i) (om j) ↔ i < j) ∧
    (∀ i (h : i < γ.outputs.length), ∀ x, OutVar (om i) x ↔ x = vm γ.outputs[i]) ∧
    (∀ a ∈ γ.atoms, ∃ t, AtomOf t d ∧ RepAtom lm vm t a) ∧
    (∀ t, AtomOf t d → ∃ a ∈ γ.atoms, RepAtom lm vm t a)

end Reading

/-- The letters labelling the transitions of the automata of a UCRPQ. -/
def transLetters (Γ : UCRPQ) : List ℕ :=
  Γ.disjuncts.flatMap fun γ => γ.atoms.flatMap fun a => a.lang.trans.map fun t => t.2.1

/-- The letters of an instance: the alphabet and the transition letters. -/
def letters (I : Instance) : Set ℕ := {a | a ∈ I.alphabet ∨ a ∈ transLetters I.query}

theorem mem_letters_of_trans {I : Instance} {γ : CRPQ} (hγ : γ ∈ I.query.disjuncts)
    {a : Atom} (ha : a ∈ γ.atoms) {tr : ℕ × ℕ × ℕ} (htr : tr ∈ a.lang.trans) :
    tr.2.1 ∈ letters I :=
  Or.inr (List.mem_flatMap.2 ⟨γ, hγ, List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨tr, htr, rfl⟩⟩⟩)

/-- The structure `A` represents the instance `I`: there is a map `lm` from the letters of
`I` to elements of `A` such that the alphabet of `A` is the image of the alphabet of `I`,
every disjunct of `I` is represented by a disjunct of `A` and conversely, and the arity and
the bound of `I` are the numbers of arity units and of bound units of `A`. -/
def Rep (A : Type) [Spec.L.Structure A] (I : Instance) : Prop :=
  ∃ lm : ℕ → A, Set.InjOn lm (letters I) ∧
    (∀ a ∈ letters I, IsAlph (lm a) ↔ a ∈ I.alphabet) ∧
    (∀ e, IsAlph e → ∃ a ∈ I.alphabet, lm a = e) ∧
    (∀ γ ∈ I.query.disjuncts, ∃ d, IsDisj d ∧ RepC lm d γ) ∧
    (∀ d, IsDisj d → ∃ γ ∈ I.query.disjuncts, RepC lm d γ) ∧
    Set.ncard {u : A | ArityU u} = I.query.arity ∧
    Set.ncard {u : A | BoundU u} = I.k

section RepLemmas

variable {A : Type} [Spec.L.Structure A]

theorem accA_iff {lm : ℕ → A} {t : A} {N : NFA} (h : RepN lm t N) (X : Set ℕ)
    (hX : ∀ tr ∈ N.trans, tr.2.1 ∈ X) (hlm : Set.InjOn lm X) (w : List ℕ)
    (hw : ∀ a ∈ w, a ∈ X) : N.Accepts w ↔ AccA t (w.map lm) := by
  obtain ⟨sm, hsm, -, hI, hF, hT⟩ := h
  exact accepts_iff N sm lm X (Init t) (Final t) (Trans t) hX hlm hsm hI hF hT w hw

theorem wfN_iff {lm : ℕ → A} {t : A} {N : NFA} (h : RepN lm t N) (α : Finset ℕ) (X : Set ℕ)
    (hX : ∀ tr ∈ N.trans, tr.2.1 ∈ X) (hα : ∀ a ∈ X, IsAlph (lm a) ↔ a ∈ α) :
    N.WellFormed α ↔ WFAN t := by
  obtain ⟨sm, -, hS, hI, hF, hT⟩ := h
  unfold NFA.WellFormed WFAN
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [hI, forall_exists_index, and_imp]
    constructor
    · rintro h e q hq rfl
      exact (hS q (mem_statesN_init hq)).2 (h q hq)
    · intro h q hq
      exact (hS q (mem_statesN_init hq)).1 (h _ q hq rfl)
  · simp only [hF, forall_exists_index, and_imp]
    constructor
    · rintro h e q hq rfl
      exact (hS q (mem_statesN_final hq)).2 (h q hq)
    · intro h q hq
      exact (hS q (mem_statesN_final hq)).1 (h _ q hq rfl)
  · simp only [hT, forall_exists_index, and_imp]
    constructor
    · rintro h p b q tr htr rfl rfl rfl
      obtain ⟨h1, h2, h3⟩ := h tr htr
      exact ⟨(hS _ (mem_statesN_trans htr).1).2 h1, (hα _ (hX tr htr)).2 h2,
        (hS _ (mem_statesN_trans htr).2).2 h3⟩
    · intro h tr htr
      obtain ⟨h1, h2, h3⟩ := h _ _ _ tr htr rfl rfl rfl
      exact ⟨(hS _ (mem_statesN_trans htr).1).1 h1, (hα _ (hX tr htr)).1 h2,
        (hS _ (mem_statesN_trans htr).2).1 h3⟩

theorem ncard_image_Iio {B : Type*} {om : ℕ → B} {n : ℕ} (hom : Set.InjOn om (Set.Iio n)) {i : ℕ}
    (hi : i ≤ n) : (om '' Set.Iio i).ncard = i := by
  rw [(hom.mono (Set.Iio_subset_Iio hi)).ncard_image]
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

theorem repC_outputs {lm : ℕ → A} {d : A} {γ : CRPQ} (h : RepC lm d γ) :
    outCount d = γ.outputs.length := by
  obtain ⟨vm, om, -, hom, hout, -⟩ := h
  have : {o | Out o d} = om '' Set.Iio γ.outputs.length := by
    ext o
    simp [hout]
  rw [outCount, this, ncard_image_Iio hom le_rfl]

theorem repC_rank {om : ℕ → A} {d : A} {γ : CRPQ}
    (hom : Set.InjOn om (Set.Iio γ.outputs.length))
    (hout : ∀ o, Out o d ↔ ∃ i < γ.outputs.length, om i = o)
    (hlt : ∀ i < γ.outputs.length, ∀ j < γ.outputs.length, OutLt (om i) (om j) ↔ i < j)
    {i : ℕ} (hi : i < γ.outputs.length) : rank d (om i) = i := by
  have : {o' | Out o' d ∧ OutLt o' (om i)} = om '' Set.Iio i := by
    ext o
    simp only [Set.mem_ofPred_eq, hout, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h⟩
      exact ⟨j, (hlt j hj i hi).1 h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, by omega, rfl⟩, (hlt j (by omega) i hi).2 hj⟩
  rw [rank, this, ncard_image_Iio hom hi.le]

theorem satT_iff_satA {lm : ℕ → A} {d : A} {γ : CRPQ} (h : RepC lm d γ) {α : Finset ℕ}
    (X : Set ℕ) (hαX : ∀ a ∈ α, a ∈ X) (hX : ∀ a ∈ γ.atoms, ∀ tr ∈ a.lang.trans, tr.2.1 ∈ X)
    (hlm : Set.InjOn lm X) (G : GraphDB α) (u : List (Fin G.numNodes)) :
    SatT γ G u ↔ SatA d (pushG lm G) u := by
  have hcount := repC_outputs h
  obtain ⟨vm, om, hvm, hom, hout, hlt, hov, hat1, hat2⟩ := h
  have hrank : ∀ i < γ.outputs.length, rank d (om i) = i := fun i hi =>
    repC_rank hom hout hlt hi
  have hpath : ∀ x y (w' : List A), GRun (pushG lm G) x w' y ↔
      ∃ w, G.Path x w y ∧ w.map lm = w' := by
    intro x y w'
    exact (grun_push (E := G.edge) lm).trans
      (exists_congr fun w => and_congr (path_iff_grun G x w y).symm Iff.rfl)
  have hlab : ∀ {x y : Fin G.numNodes} {w : List ℕ}, G.Path x w y → ∀ a ∈ w, a ∈ X :=
    fun hp a ha => hαX a (grun_labels (α : Set ℕ) G.edge_label ((path_iff_grun _ _ _ _).1 hp) a ha)
  have key : ∀ (f : ℕ → Fin G.numNodes) (fA : A → Fin G.numNodes),
      (∀ x ∈ γ.vars, fA (vm x) = f x) →
      ((γ.outputs.map f = u ∧
        ∀ a ∈ γ.atoms, ∃ w : List ℕ, a.lang.Accepts w ∧ G.Path (f a.src) w (f a.tgt)) ↔
      (u.length = outCount d ∧ (∀ o x, Out o d → OutVar o x → u[rank d o]? = some (fA x)) ∧
        ∀ t, AtomOf t d → ∀ x y, Src t x → Tgt t y →
          ∃ w, AccA t w ∧ GRun (pushG lm G) (fA x) w (fA y))) := by
    intro f fA hf
    have hfo : ∀ i (hi : i < γ.outputs.length), fA (vm γ.outputs[i]) = f γ.outputs[i] :=
      fun i hi => hf _ (γ.output_mem_vars (List.getElem_mem hi))
    rw [← and_assoc]
    refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨by simp [hcount], ?_⟩
      intro o x ho hx
      obtain ⟨i, hi, rfl⟩ := (hout o).1 ho
      rw [(hov i hi x).1 hx, hrank i hi, hfo i hi]
      simp [hi]
    · rintro ⟨hl, hu⟩
      apply List.ext_getElem?
      intro i
      by_cases hi : i < γ.outputs.length
      · have := hu (om i) (vm γ.outputs[i]) ((hout _).2 ⟨i, hi, rfl⟩) ((hov i hi _).2 rfl)
        rw [hrank i hi, hfo i hi] at this
        simp [this, hi]
      · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]
    · intro hA t ht x y hx hy
      obtain ⟨a, ha, hsrc, htgt, hN⟩ := hat2 t ht
      obtain ⟨w, hw, hp⟩ := hA a ha
      rw [(hsrc x).1 hx, (htgt y).1 hy, hf _ (γ.src_mem_vars ha), hf _ (γ.tgt_mem_vars ha)]
      exact ⟨w.map lm, (accA_iff hN X (hX a ha) hlm w (hlab hp)).1 hw,
        (hpath _ _ _).2 ⟨w, hp, rfl⟩⟩
    · intro hB a ha
      obtain ⟨t, ht, hsrc, htgt, hN⟩ := hat1 a ha
      obtain ⟨w', hw', hp'⟩ := hB t ht _ _ ((hsrc _).2 rfl) ((htgt _).2 rfl)
      obtain ⟨w, hp, rfl⟩ := (hpath _ _ _).1 hp'
      rw [hf _ (γ.src_mem_vars ha), hf _ (γ.tgt_mem_vars ha)] at hp
      exact ⟨w, (accA_iff hN X (hX a ha) hlm w (hlab hp)).2 hw', hp⟩
  unfold SatT SatA
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨f, hf⟩
    refine ⟨fun e => f (Function.invFunOn vm {x | x ∈ γ.vars} e), (key _ _ ?_).1 hf⟩
    intro x hx
    rw [hvm.leftInvOn_invFunOn hx]
  · rintro ⟨fA, hfA⟩
    exact ⟨fun x => fA (vm x), (key _ _ fun _ _ => rfl).2 hfA⟩
  · rw [vars_eq_nil, and_assoc]
    refine and_congr ?_ (and_congr ?_ Iff.rfl)
    · simp only [hout, not_exists, not_and]
      constructor
      · intro h o i hi
        simp [h] at hi
      · intro h
        rcases hl : γ.outputs with _ | ⟨x, l⟩
        · rfl
        · exact absurd rfl (h (om 0) 0 (by simp [hl]))
    · constructor
      · intro h t ht
        obtain ⟨a, ha, -⟩ := hat2 t ht
        simp [h] at ha
      · intro h
        rcases hl : γ.atoms with _ | ⟨a, l⟩
        · rfl
        · obtain ⟨t, ht, -⟩ := hat1 a (by simp [hl])
          exact absurd ht (h t)

theorem rep_sat {I : Instance} {lm : ℕ → A} (hinj : Set.InjOn lm (letters I))
    (h1 : ∀ γ ∈ I.query.disjuncts, ∃ d, IsDisj d ∧ RepC lm d γ)
    (h2 : ∀ d, IsDisj d → ∃ γ ∈ I.query.disjuncts, RepC lm d γ)
    (G : GraphDB I.alphabet) (u : List (Fin G.numNodes)) :
    I.query.Satisfies G u ↔ QA (pushG lm G) u := by
  have key : ∀ γ ∈ I.query.disjuncts, ∀ d, RepC lm d γ →
      (γ.Satisfies G u ↔ SatA d (pushG lm G) u) := fun γ hγ d hd =>
    (satisfies_iff_satT γ G u).trans (satT_iff_satA hd (letters I) (fun a ha => Or.inl ha)
      (fun a ha tr htr => mem_letters_of_trans hγ ha htr) hinj G u)
  constructor
  · rintro ⟨γ, hγ, hs⟩
    obtain ⟨d, hd, hr⟩ := h1 γ hγ
    exact ⟨d, hd, (key γ hγ d hr).1 hs⟩
  · rintro ⟨d, hd, hs⟩
    obtain ⟨γ, hγ, hr⟩ := h2 d hd
    exact ⟨γ, hγ, (key γ hγ d hr).2 hs⟩

theorem rep_wf {I : Instance} {lm : ℕ → A}
    (hα : ∀ a ∈ letters I, IsAlph (lm a) ↔ a ∈ I.alphabet)
    (h1 : ∀ γ ∈ I.query.disjuncts, ∃ d, IsDisj d ∧ RepC lm d γ)
    (h2 : ∀ d, IsDisj d → ∃ γ ∈ I.query.disjuncts, RepC lm d γ)
    (har : Set.ncard {u : A | ArityU u} = I.query.arity) :
    I.query.WellFormed I.alphabet ↔ WFA A := by
  have key : ∀ γ ∈ I.query.disjuncts, ∀ d, RepC lm d γ →
      (γ.WellFormed I.alphabet I.query.arity ↔
        outCount d = Set.ncard {u : A | ArityU u} ∧ ∀ t, AtomOf t d → WFAN t) := by
    intro γ hγ d hd
    rw [har, repC_outputs hd]
    refine and_congr Iff.rfl ?_
    obtain ⟨vm, om, -, -, -, -, -, hat1, hat2⟩ := hd
    have hN : ∀ a ∈ γ.atoms, ∀ t, RepAtom lm vm t a → (a.lang.WellFormed I.alphabet ↔ WFAN t) :=
      fun a ha t ht => wfN_iff ht.2.2 I.alphabet (letters I)
        (fun tr htr => mem_letters_of_trans hγ ha htr) hα
    constructor
    · intro h t ht
      obtain ⟨a, ha, hr⟩ := hat2 t ht
      exact (hN a ha t hr).1 (h a ha)
    · intro h a ha
      obtain ⟨t, ht, hr⟩ := hat1 a ha
      exact (hN a ha t hr).2 (h t ht)
  constructor
  · intro h d hd
    obtain ⟨γ, hγ, hr⟩ := h2 d hd
    exact (key γ hγ d hr).1 (h γ hγ)
  · intro h γ hγ
    obtain ⟨d, hd, hr⟩ := h1 γ hγ
    exact (key γ hγ d hr).2 (h d hd)

end RepLemmas

theorem wf_mapUCRPQ {α β : Finset ℕ} (σ : ℕ → ℕ) (hmap : ∀ a ∈ α, σ a ∈ β) {Δ : UCRPQ}
    (hΔ : Δ.WellFormed α) : (mapUCRPQ σ Δ).WellFormed β := by
  intro γ' hγ'
  obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hγ'
  obtain ⟨hlen, hats⟩ := hΔ δ hδ
  refine ⟨hlen, ?_⟩
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  obtain ⟨h1, h2, h3⟩ := hats a ha
  refine ⟨h1, h2, ?_⟩
  intro t ht
  obtain ⟨tr, htr, rfl⟩ := List.mem_map.1 ht
  obtain ⟨x, y, z⟩ := h3 tr htr
  exact ⟨x, hmap _ y, z⟩

theorem sat_mapUCRPQ {α β : Finset ℕ} (σ : ℕ → ℕ) (hinj : Set.InjOn σ α)
    (hsurj : ∀ b ∈ β, ∃ a ∈ α, σ a = b) (G : GraphDB β) {Δ : UCRPQ} (hΔ : Δ.WellFormed α)
    (u : List (Fin G.numNodes)) :
    Δ.Satisfies (pullG σ G α) u ↔ (mapUCRPQ σ Δ).Satisfies G u := by
  have key : ∀ δ ∈ Δ.disjuncts,
      (δ.Satisfies (pullG σ G α) u ↔ (mapCRPQ σ δ).Satisfies G u) := fun δ hδ =>
    (satisfies_iff_satT δ (pullG σ G α) u).trans ((satT_mapL σ hinj hsurj G δ
      (fun a ha tr htr => ((hΔ δ hδ).2 a ha).2.2 tr htr |>.2.1) u).trans
      (satisfies_iff_satT _ G u).symm)
  simp only [UCRPQ.Satisfies, mapUCRPQ, List.mem_map, exists_exists_and_eq_and]
  exact exists_congr fun δ => and_congr_right fun hδ => key δ hδ

theorem atoms_mapUCRPQ (σ : ℕ → ℕ) (Δ : UCRPQ) (k : ℕ)
    (h : ∀ δ ∈ Δ.disjuncts, δ.atoms.length ≤ k) :
    ∀ δ ∈ (mapUCRPQ σ Δ).disjuncts, δ.atoms.length ≤ k := by
  intro δ' hδ'
  obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hδ'
  simpa [mapCRPQ] using h δ hδ

/-- Two instances represented by the same structure are both yes-instances or both
no-instances. -/
theorem isYes_of_rep {A : Type} [Spec.L.Structure A] {I J : Instance} (hI : Rep A I)
    (hJ : Rep A J) (hy : IsYes I) : IsYes J := by
  classical
  obtain ⟨lmI, injI, alphI, surjI, d1I, d2I, arI, kI⟩ := hI
  obtain ⟨lmJ, injJ, alphJ, surjJ, d1J, d2J, arJ, kJ⟩ := hJ
  obtain ⟨wfI, Δ, hΔwf, hΔk, hEq⟩ := hy
  have hwf : J.query.WellFormed J.alphabet :=
    (rep_wf alphJ d1J d2J arJ).2 ((rep_wf alphI d1I d2I arI).1 wfI)
  let σ : ℕ → ℕ := fun a => Function.invFunOn lmJ (letters J) (lmI a)
  have hσ : ∀ a ∈ I.alphabet, σ a ∈ J.alphabet ∧ lmJ (σ a) = lmI a := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := surjJ _ ((alphI a (Or.inl ha)).2 ha)
    have hex : ∃ c ∈ letters J, lmJ c = lmI a := ⟨b, Or.inl hb, hba⟩
    have h1 : σ a ∈ letters J := Function.invFunOn_mem hex
    have h2 : lmJ (σ a) = lmI a := Function.invFunOn_eq hex
    have h3 : σ a = b := injJ h1 (Or.inl hb) (h2.trans hba.symm)
    exact ⟨h3 ▸ hb, h2⟩
  have hσinj : Set.InjOn σ I.alphabet := by
    intro a ha a' ha' h
    apply injI (Or.inl ha) (Or.inl ha')
    rw [← (hσ a ha).2, ← (hσ a' ha').2, h]
  have hσsurj : ∀ b ∈ J.alphabet, ∃ a ∈ I.alphabet, σ a = b := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := surjI _ ((alphJ b (Or.inl hb)).2 hb)
    exact ⟨a, ha, injJ (Or.inl (hσ a ha).1) (Or.inl hb) ((hσ a ha).2.trans hab)⟩
  refine ⟨hwf, mapUCRPQ σ Δ, wf_mapUCRPQ σ (fun a ha => (hσ a ha).1) hΔwf,
    kJ ▸ kI ▸ atoms_mapUCRPQ σ Δ I.k hΔk, ?_, ?_⟩
  · rw [← arJ, arI]
    exact hEq.1
  · intro G u
    have hpush : pushG lmJ G = pushG lmI (pullG σ G I.alphabet) := by
      funext x e y
      apply propext
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, ha, rfl⟩ := hσsurj b (G.edge_label _ _ _ hb)
        exact ⟨a, ⟨ha, hb⟩, ((hσ a ha).2).symm⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨σ a, hb, (hσ a ha).2⟩
    rw [rep_sat injJ d1J d2J G u, hpush]
    exact (rep_sat injI d1I d2I (pullG σ G I.alphabet) u).symm.trans
      ((hEq.2 (pullG σ G I.alphabet) u).trans (sat_mapUCRPQ σ hσinj hσsurj G hΔwf u))

theorem isYes_iff_of_rep {A : Type} [Spec.L.Structure A] {I J : Instance} (hI : Rep A I)
    (hJ : Rep A J) : IsYes I ↔ IsYes J :=
  ⟨isYes_of_rep hI hJ, isYes_of_rep hJ hI⟩

/-! ## Transport along isomorphisms -/

section Transport

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (e : A ≃[Spec.L] B)

include e in
theorem relMap_e {n : ℕ} (R : Spec.L.Relations n) (v : Fin n → A) (w : Fin n → B)
    (h : ∀ i, w i = e (v i)) : RelMap R w ↔ RelMap R v := by
  rw [show w = e ∘ v from funext h]
  exact e.map_rel R v

theorem isAlph_e (a : A) : IsAlph (e a) ↔ IsAlph a :=
  relMap_e e _ _ _ fun i => by fin_cases i; rfl
theorem isDisj_e (a : A) : IsDisj (e a) ↔ IsDisj a :=
  relMap_e e _ _ _ fun i => by fin_cases i; rfl
theorem arityU_e (a : A) : ArityU (e a) ↔ ArityU a :=
  relMap_e e _ _ _ fun i => by fin_cases i; rfl
theorem boundU_e (a : A) : BoundU (e a) ↔ BoundU a :=
  relMap_e e _ _ _ fun i => by fin_cases i; rfl
theorem out_e (a b : A) : Out (e a) (e b) ↔ Out a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem outVar_e (a b : A) : OutVar (e a) (e b) ↔ OutVar a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem outLt_e (a b : A) : OutLt (e a) (e b) ↔ OutLt a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem atomOf_e (a b : A) : AtomOf (e a) (e b) ↔ AtomOf a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem src_e (a b : A) : Src (e a) (e b) ↔ Src a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem tgt_e (a b : A) : Tgt (e a) (e b) ↔ Tgt a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem isState_e (a b : A) : IsState (e a) (e b) ↔ IsState a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem init_e (a b : A) : Init (e a) (e b) ↔ Init a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem final_e (a b : A) : Final (e a) (e b) ↔ Final a b :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl
theorem trans_e (a b c d : A) : Trans (e a) (e b) (e c) (e d) ↔ Trans a b c d :=
  relMap_e e _ _ _ fun i => by fin_cases i <;> rfl

theorem ncard_e (P : B → Prop) (Q : A → Prop) (h : ∀ a, P (e a) ↔ Q a) :
    Set.ncard {u : B | P u} = Set.ncard {u : A | Q u} := by
  have : {u : B | P u} = e '' {u : A | Q u} := by
    ext u
    obtain ⟨u, rfl⟩ := e.surjective u
    simp [h, (EquivLike.injective e).eq_iff]
  rw [this, Set.ncard_image_of_injective _ (EquivLike.injective e)]

theorem repN_e {lm : ℕ → A} {t : A} {N : NFA} (h : RepN lm t N) : RepN (e ∘ lm) (e t) N := by
  obtain ⟨sm, hsm, hS, hI, hF, hT⟩ := h
  refine ⟨e ∘ sm, (EquivLike.injective e).comp_injOn hsm,
    fun q hq => (isState_e e _ _).trans (hS q hq), fun x => ?_, fun x => ?_, fun x b y => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp [init_e, hI, (EquivLike.injective e).eq_iff]
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp [final_e, hF, (EquivLike.injective e).eq_iff]
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨y, rfl⟩ := e.surjective y
    simp [trans_e, hT, (EquivLike.injective e).eq_iff]

theorem repAtom_e {lm vm : ℕ → A} {t : A} {a : Atom} (h : RepAtom lm vm t a) :
    RepAtom (e ∘ lm) (e ∘ vm) (e t) a := by
  obtain ⟨hs, ht, hN⟩ := h
  refine ⟨fun x => ?_, fun x => ?_, repN_e e hN⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp [src_e, hs, (EquivLike.injective e).eq_iff]
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp [tgt_e, ht, (EquivLike.injective e).eq_iff]

theorem repC_e {lm : ℕ → A} {d : A} {γ : CRPQ} (h : RepC lm d γ) : RepC (e ∘ lm) (e d) γ := by
  obtain ⟨vm, om, hvm, hom, hout, hlt, hov, hat1, hat2⟩ := h
  refine ⟨e ∘ vm, e ∘ om, (EquivLike.injective e).comp_injOn hvm,
    (EquivLike.injective e).comp_injOn hom, fun o => ?_, fun i hi j hj => ?_,
    fun i hi x => ?_, fun a ha => ?_, fun t ht => ?_⟩
  · obtain ⟨o, rfl⟩ := e.surjective o
    simp [out_e, hout, (EquivLike.injective e).eq_iff]
  · simpa [outLt_e] using hlt i hi j hj
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp [outVar_e, hov i hi, (EquivLike.injective e).eq_iff]
  · obtain ⟨t, ht, hr⟩ := hat1 a ha
    exact ⟨e t, (atomOf_e e _ _).2 ht, repAtom_e e hr⟩
  · obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨a, ha, hr⟩ := hat2 t ((atomOf_e e _ _).1 ht)
    exact ⟨a, ha, repAtom_e e hr⟩

include e in
theorem rep_e {I : Instance} (h : Rep A I) : Rep B I := by
  obtain ⟨lm, hinj, hα, hsurj, h1, h2, har, hk⟩ := h
  refine ⟨e ∘ lm, (EquivLike.injective e).comp_injOn hinj,
    fun a ha => (isAlph_e e _).trans (hα a ha), fun x hx => ?_, fun γ hγ => ?_,
    fun d hd => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨a, ha, rfl⟩ := hsurj x ((isAlph_e e _).1 hx)
    exact ⟨a, ha, rfl⟩
  · obtain ⟨d, hd, hr⟩ := h1 γ hγ
    exact ⟨e d, (isDisj_e e _).2 hd, repC_e e hr⟩
  · obtain ⟨d, rfl⟩ := e.surjective d
    obtain ⟨γ, hγ, hr⟩ := h2 d ((isDisj_e e _).1 hd)
    exact ⟨γ, hγ, repC_e e hr⟩
  · rw [ncard_e e _ _ (arityU_e e), har]
  · rw [ncard_e e _ _ (boundU_e e), hk]

end Transport

/-! ## The problem on finite structures -/

/-- UCRPQ minimization on structures: the structure represents (in the sense of `Rep`) an
instance whose UCRPQ is well formed and equivalent to a UCRPQ over the alphabet whose every
CRPQ has at most `k` atoms. -/
def problem : DecisionProblem Spec.L where
  Holds A _ := ∃ I : Instance, Rep A I ∧ IsYes I
  iso_invariant e := ⟨fun ⟨I, hr, hy⟩ => ⟨I, rep_e e hr, hy⟩,
    fun ⟨I, hr, hy⟩ => ⟨I, rep_e e.symm hr, hy⟩⟩

theorem problem_iff_of_rep {A : Type} [Spec.L.Structure A] {I : Instance} (h : Rep A I) :
    problem A ↔ IsYes I :=
  ⟨fun ⟨_, hJ, hy⟩ => isYes_of_rep hJ h hy, fun hy => ⟨I, h, hy⟩⟩

/-! ## Capping the arity and the bound -/

/-- The total length of the output tuples of the disjuncts. -/
def totalOut (Γ : UCRPQ) : ℕ := (Γ.disjuncts.map fun γ => γ.outputs.length).sum

/-- The total number of atoms of the disjuncts. -/
def totalAtoms (Γ : UCRPQ) : ℕ := (Γ.disjuncts.map fun γ => γ.atoms.length).sum

/-- The arity, capped at one more than the total length of the output tuples. -/
def capArity (I : Instance) : ℕ := min I.query.arity (totalOut I.query + 1)

/-- The bound `k`, capped at the total number of atoms. -/
def capK (I : Instance) : ℕ := min I.k (totalAtoms I.query)

/-- The instance with capped arity and capped bound. -/
def capInst (I : Instance) : Instance :=
  { I with query := { I.query with arity := capArity I }, k := capK I }

theorem le_totalAtoms {Γ : UCRPQ} {γ : CRPQ} (h : γ ∈ Γ.disjuncts) :
    γ.atoms.length ≤ totalAtoms Γ :=
  List.le_sum_of_mem (List.mem_map.2 ⟨γ, h, rfl⟩)

theorem le_totalOut {Γ : UCRPQ} {γ : CRPQ} (h : γ ∈ Γ.disjuncts) :
    γ.outputs.length ≤ totalOut Γ :=
  List.le_sum_of_mem (List.mem_map.2 ⟨γ, h, rfl⟩)

theorem isYes_of_ge {α : Finset ℕ} {Γ : UCRPQ} {k : ℕ} (hk : totalAtoms Γ ≤ k) :
    IsYes ⟨α, Γ, k⟩ ↔ Γ.WellFormed α :=
  ⟨fun h => h.1, fun h => ⟨h, Γ, h, fun _γ hγ => (le_totalAtoms hγ).trans hk,
    rfl, fun _ _ => Iff.rfl⟩⟩

theorem isYes_nil {α : Finset ℕ} {Γ : UCRPQ} (k : ℕ) (hD : Γ.disjuncts = []) :
    IsYes ⟨α, Γ, k⟩ := by
  have hwf : Γ.WellFormed α := fun γ hγ => by simp [hD] at hγ
  exact ⟨hwf, Γ, hwf, fun γ hγ => by simp [hD] at hγ, rfl, fun _ _ => Iff.rfl⟩

theorem not_isYes_of_gt {α : Finset ℕ} {Γ : UCRPQ} (k : ℕ) (hD : Γ.disjuncts ≠ [])
    (hr : totalOut Γ < Γ.arity) : ¬ IsYes ⟨α, Γ, k⟩ := by
  rintro ⟨hwf, -⟩
  obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ hD
  have h1 : γ.outputs.length = Γ.arity := (hwf γ hγ).1
  have := le_totalOut hγ
  omega

theorem isYes_capInst (I : Instance) : IsYes (capInst I) ↔ IsYes I := by
  obtain ⟨α, ⟨r, D⟩, k⟩ := I
  simp only [capInst, capArity, capK, totalOut, totalAtoms] at *
  by_cases hr : r ≤ totalOut ⟨r, D⟩
  · rw [min_eq_left (by simp only [totalOut] at hr; omega)]
    by_cases hk : k ≤ totalAtoms ⟨r, D⟩
    · rw [min_eq_left (by simpa only [totalAtoms] using hk)]
    · rw [min_eq_right (by simp only [totalAtoms] at hk; omega)]
      exact (isYes_of_ge (Γ := ⟨r, D⟩) le_rfl).trans (isYes_of_ge (by omega)).symm
  · by_cases hD : D = []
    · exact iff_of_true (isYes_nil _ hD) (isYes_nil _ hD)
    · refine iff_of_false (not_isYes_of_gt (Γ := ⟨_, D⟩) _ hD ?_)
        (not_isYes_of_gt (Γ := ⟨r, D⟩) _ hD (by show totalOut ⟨r, D⟩ < r; omega))
      simp only [totalOut] at hr ⊢
      omega

/-! ## The encoding -/

/-- The elements of an encoded instance. -/
inductive Elt where
  /-- A letter (of the alphabet, or labelling a transition). -/
  | letter (a : ℕ)
  /-- A disjunct. -/
  | disj (γ : CRPQ)
  /-- The output entry at position `i` of a disjunct. -/
  | out (γ : CRPQ) (i : ℕ)
  /-- A variable of a disjunct. -/
  | var (γ : CRPQ) (x : ℕ)
  /-- An atom of a disjunct. -/
  | atom (γ : CRPQ) (a : Atom)
  /-- A state mentioned by the automaton of an atom of a disjunct. -/
  | state (γ : CRPQ) (a : Atom) (q : ℕ)
  /-- An arity unit. -/
  | arityU (i : ℕ)
  /-- A bound unit. -/
  | boundU (i : ℕ)
  /-- A padding element. -/
  | pad (i : ℕ)
  deriving DecidableEq

/-- The elements of a disjunct: the disjunct itself, its output entries, its variables, its
atoms and the states of their automata. -/
def disjElts (γ : CRPQ) : List Elt :=
  Elt.disj γ :: ((List.range γ.outputs.length).map (Elt.out γ) ++ γ.vars.map (Elt.var γ) ++
    γ.atoms.flatMap fun a => Elt.atom γ a :: (statesN a.lang).map (Elt.state γ a))

/-- The elements of an encoded instance other than the letters of the alphabet: the
transition letters, the elements of the disjuncts, `capArity I` arity units, `capK I` bound
units, and `size I` padding elements. -/
def eltList (I : Instance) : List Elt :=
  (transLetters I.query).map Elt.letter ++ I.query.disjuncts.flatMap disjElts ++
    (List.range (capArity I)).map Elt.arityU ++ (List.range (capK I)).map Elt.boundU ++
    (List.range (size I)).map Elt.pad

/-- The universe of an encoded instance, as a finite set of elements. -/
def elems (I : Instance) : Finset Elt := I.alphabet.image Elt.letter ∪ (eltList I).toFinset

/-- The relations of an encoded instance, on elements. -/
def eltRel (I : Instance) : ∀ {n}, Spec.L.Relations n → (Fin n → Elt) → Bool
  | _, .alph, x => match x 0 with
    | .letter a => decide (a ∈ I.alphabet)
    | _ => false
  | _, .disj, x => match x 0 with
    | .disj _ => true
    | _ => false
  | _, .out, x => match x 0, x 1 with
    | .out γ _, .disj γ' => decide (γ = γ')
    | _, _ => false
  | _, .outVar, x => match x 0, x 1 with
    | .out γ i, .var γ' v => decide (γ = γ' ∧ γ.outputs[i]? = some v)
    | _, _ => false
  | _, .outLt, x => match x 0, x 1 with
    | .out γ i, .out γ' j => decide (γ = γ' ∧ i < j)
    | _, _ => false
  | _, .atom, x => match x 0, x 1 with
    | .atom γ _, .disj γ' => decide (γ = γ')
    | _, _ => false
  | _, .src, x => match x 0, x 1 with
    | .atom γ a, .var γ' v => decide (γ = γ' ∧ a.src = v)
    | _, _ => false
  | _, .tgt, x => match x 0, x 1 with
    | .atom γ a, .var γ' v => decide (γ = γ' ∧ a.tgt = v)
    | _, _ => false
  | _, .state, x => match x 0, x 1 with
    | .atom γ a, .state γ' a' q => decide (γ = γ' ∧ a = a' ∧ q < a.lang.numStates)
    | _, _ => false
  | _, .init, x => match x 0, x 1 with
    | .atom γ a, .state γ' a' q => decide (γ = γ' ∧ a = a' ∧ q ∈ a.lang.initial)
    | _, _ => false
  | _, .final, x => match x 0, x 1 with
    | .atom γ a, .state γ' a' q => decide (γ = γ' ∧ a = a' ∧ q ∈ a.lang.final)
    | _, _ => false
  | _, .trans, x => match x 0, x 1, x 2, x 3 with
    | .atom γ a, .state γ₁ a₁ p, .letter b, .state γ₂ a₂ q =>
      decide (γ = γ₁ ∧ a = a₁ ∧ γ = γ₂ ∧ a = a₂ ∧ (p, b, q) ∈ a.lang.trans)
    | _, _, _, _ => false
  | _, .arity, x => match x 0 with
    | .arityU _ => true
    | _ => false
  | _, .bound, x => match x 0 with
    | .boundU _ => true
    | _ => false

/-- The encoder: the relations of the encoded instance, on its universe. -/
def encRel (I : Instance) {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → {e // e ∈ elems I}) :
    Bool :=
  eltRel I R fun i => (x i).1

theorem one_le_binLen (n : ℕ) : 1 ≤ binLen n := le_max_right _ _

theorem mul_length_le_sum {β : Type*} (l : List β) (f : β → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, c ≤ f x) : c * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    rw [Nat.mul_succ]
    omega

theorem length_statesN (N : NFA) :
    (statesN N).length = N.initial.length + N.final.length + 2 * N.trans.length := by
  simp only [statesN, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil]
  simp [mul_comm]

theorem nfa_bound (N : NFA) : (statesN N).length + N.trans.length + 1 ≤ N.size := by
  rw [length_statesN]
  have h1 := mul_length_le_sum N.initial binLen 1 fun x _ => one_le_binLen x
  have h2 := mul_length_le_sum N.final binLen 1 fun x _ => one_le_binLen x
  have h3 := mul_length_le_sum N.trans (fun t => binLen t.1 + binLen t.2.1 + binLen t.2.2) 3
    fun t _ => by have := one_le_binLen t.1; have := one_le_binLen t.2.1;
                  have := one_le_binLen t.2.2; omega
  have h4 := one_le_binLen N.numStates
  unfold NFA.size
  omega

theorem length_vars (γ : CRPQ) : γ.vars.length = γ.outputs.length + 2 * γ.atoms.length := by
  simp only [CRPQ.vars, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil]
  simp [mul_comm]

theorem disj_bound (γ : CRPQ) :
    (disjElts γ).length + ((γ.atoms.map fun a => a.lang.trans.length).sum) ≤ 2 * γ.size := by
  have hA : ((γ.atoms.flatMap fun a => Elt.atom γ a :: (statesN a.lang).map (Elt.state γ a)).length)
      + (γ.atoms.map fun a => a.lang.trans.length).sum + 2 * γ.atoms.length ≤
      (γ.atoms.map fun a => binLen a.src + a.lang.size + binLen a.tgt).sum := by
    rw [List.length_flatMap]
    induction γ.atoms with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map]
      have := nfa_bound a.lang
      have := one_le_binLen a.src
      have := one_le_binLen a.tgt
      simp only [List.length_cons, List.length_map] at ih ⊢
      omega
  have hO := mul_length_le_sum γ.outputs binLen 1 fun x _ => one_le_binLen x
  simp only [disjElts, List.length_cons, List.length_append, List.length_map,
    List.length_range, length_vars]
  unfold CRPQ.size
  omega

theorem length_transLetters (Γ : UCRPQ) : (transLetters Γ).length =
    (Γ.disjuncts.map fun γ => (γ.atoms.map fun a => a.lang.trans.length).sum).sum := by
  simp [transLetters, List.length_flatMap]

theorem alph_bound (α : Finset ℕ) : α.card ≤ ∑ a ∈ α, binLen a := by
  calc α.card = ∑ _a ∈ α, 1 := by simp
    _ ≤ ∑ a ∈ α, binLen a := Finset.sum_le_sum fun a _ => one_le_binLen a

theorem totalOut_bound (Γ : UCRPQ) : totalOut Γ ≤ Γ.size := by
  have : ∀ γ ∈ Γ.disjuncts, γ.outputs.length ≤ γ.size := by
    intro γ _
    have := mul_length_le_sum γ.outputs binLen 1 fun x _ => one_le_binLen x
    unfold CRPQ.size
    omega
  unfold totalOut UCRPQ.size
  have := List.sum_le_sum this
  omega

theorem totalAtoms_bound (Γ : UCRPQ) : totalAtoms Γ ≤ Γ.size := by
  have : ∀ γ ∈ Γ.disjuncts, γ.atoms.length ≤ γ.size := by
    intro γ _
    have := mul_length_le_sum γ.atoms (fun a => binLen a.src + a.lang.size + binLen a.tgt) 1
      fun a _ => by have := one_le_binLen a.src; omega
    unfold CRPQ.size
    omega
  unfold totalAtoms UCRPQ.size
  have := List.sum_le_sum this
  omega

theorem eltList_bound (I : Instance) : (eltList I).length ≤ 5 * size I + 1 := by
  have hD : (I.query.disjuncts.flatMap disjElts).length + (transLetters I.query).length ≤
      2 * I.query.size := by
    rw [List.length_flatMap, length_transLetters, ← List.sum_map_add]
    have := List.sum_le_sum (l := I.query.disjuncts) fun γ _ => disj_bound γ
    rw [List.sum_map_mul_left] at this
    unfold UCRPQ.size
    omega
  have h1 : capArity I ≤ totalOut I.query + 1 := min_le_right _ _
  have h2 : capK I ≤ totalAtoms I.query := min_le_right _ _
  have h3 := totalOut_bound I.query
  have h4 := totalAtoms_bound I.query
  have h5 : I.query.size ≤ size I := by unfold size; omega
  simp only [eltList, List.length_append, List.length_map, List.length_range]
  omega

theorem card_elems_le (I : Instance) : (elems I).card ≤ 6 * (size I + 1) := by
  have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le (s := I.alphabet) (f := Elt.letter)) (List.toFinset_card_le (eltList I)))
  have h2 := alph_bound I.alphabet
  have h3 := eltList_bound I
  have h4 : ∑ a ∈ I.alphabet, binLen a ≤ size I := by unfold size; omega
  unfold elems
  omega

theorem le_card_elems (I : Instance) : size I ≤ (elems I).card := by
  have hsub : ((List.range (size I)).map Elt.pad).toFinset ⊆ elems I := by
    intro e he
    simp only [elems, Finset.mem_union, List.mem_toFinset, eltList, List.mem_append]
    exact Or.inr (Or.inr (List.mem_toFinset.1 he))
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [List.toFinset_card_of_nodup ((List.nodup_range).map fun _ _ h => by cases h; rfl)]
  simp

/-- The encoding of instances: universe `elems I`, relations `eltRel I`. -/
def encoding : Encoding Spec.L Instance where
  size := size
  Univ I := {e // e ∈ elems I}
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R x := encRel I R x
  card_le := Encoding.linear_bound (c := 6) fun I => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact card_elems_le I
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := le_card_elems I
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ## The encoded structure -/

section Encoded

variable {I : Instance}

theorem mem_letter {a : ℕ} : Elt.letter a ∈ elems I ↔ a ∈ letters I := by
  simp [elems, eltList, disjElts, letters]

theorem mem_disj {γ : CRPQ} : Elt.disj γ ∈ elems I ↔ γ ∈ I.query.disjuncts := by
  simp [elems, eltList, disjElts, transLetters]

theorem mem_out {γ : CRPQ} {i : ℕ} :
    Elt.out γ i ∈ elems I ↔ γ ∈ I.query.disjuncts ∧ i < γ.outputs.length := by
  simp [elems, eltList, disjElts, transLetters, and_comm]

theorem mem_var {γ : CRPQ} {x : ℕ} :
    Elt.var γ x ∈ elems I ↔ γ ∈ I.query.disjuncts ∧ x ∈ γ.vars := by
  simp [elems, eltList, disjElts, transLetters, and_comm]

theorem mem_atom {γ : CRPQ} {a : Atom} :
    Elt.atom γ a ∈ elems I ↔ γ ∈ I.query.disjuncts ∧ a ∈ γ.atoms := by
  simp [elems, eltList, disjElts, transLetters, and_comm]

theorem mem_state {γ : CRPQ} {a : Atom} {q : ℕ} :
    Elt.state γ a q ∈ elems I ↔ γ ∈ I.query.disjuncts ∧ a ∈ γ.atoms ∧ q ∈ statesN a.lang := by
  simp [elems, eltList, disjElts, transLetters]

theorem mem_arityU {i : ℕ} : Elt.arityU i ∈ elems I ↔ i < capArity I := by
  simp [elems, eltList, disjElts, transLetters]

theorem mem_boundU {i : ℕ} : Elt.boundU i ∈ elems I ↔ i < capK I := by
  simp [elems, eltList, disjElts, transLetters]

theorem mem_pad {i : ℕ} : Elt.pad i ∈ elems I ↔ i < size I := by
  simp [elems, eltList, disjElts, transLetters]

/-- The universe of the encoded instance `I`. -/
abbrev U (I : Instance) : Type := encoding.Univ I

theorem enc_relMap {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → U I) :
    RelMap R x ↔ eltRel I R (fun i => (x i).1) = true := Iff.rfl

theorem isAlph_enc (x : U I) : IsAlph x ↔ ∃ a, x.1 = .letter a ∧ a ∈ I.alphabet := by
  rw [IsAlph, enc_relMap]
  rcases x with ⟨e, he⟩
  cases e <;> simp [eltRel]

theorem isDisj_enc (x : U I) : IsDisj x ↔ ∃ γ, x.1 = .disj γ := by
  rw [IsDisj, enc_relMap]
  rcases x with ⟨e, he⟩
  cases e <;> simp [eltRel]

theorem arityU_enc (x : U I) : ArityU x ↔ ∃ i, x.1 = .arityU i := by
  rw [ArityU, enc_relMap]
  rcases x with ⟨e, he⟩
  cases e <;> simp [eltRel]

theorem boundU_enc (x : U I) : BoundU x ↔ ∃ i, x.1 = .boundU i := by
  rw [BoundU, enc_relMap]
  rcases x with ⟨e, he⟩
  cases e <;> simp [eltRel]

theorem out_enc (o d : U I) : Out o d ↔ ∃ γ i, o.1 = .out γ i ∧ d.1 = .disj γ := by
  rw [Out, enc_relMap]
  rcases o with ⟨o, ho⟩
  rcases d with ⟨d, hd⟩
  cases o <;> cases d <;> simp [eltRel, eq_comm]

theorem outVar_enc (o x : U I) : OutVar o x ↔
    ∃ γ i v, o.1 = .out γ i ∧ x.1 = .var γ v ∧ γ.outputs[i]? = some v := by
  rw [OutVar, enc_relMap]
  rcases o with ⟨o, ho⟩
  rcases x with ⟨x, hx⟩
  cases o <;> cases x <;> simp [eltRel]
  grind

theorem outLt_enc (o o' : U I) : OutLt o o' ↔
    ∃ γ i j, o.1 = .out γ i ∧ o'.1 = .out γ j ∧ i < j := by
  rw [OutLt, enc_relMap]
  rcases o with ⟨o, ho⟩
  rcases o' with ⟨o', ho'⟩
  cases o <;> cases o' <;> simp [eltRel]
  grind

theorem atomOf_enc (t d : U I) : AtomOf t d ↔ ∃ γ a, t.1 = .atom γ a ∧ d.1 = .disj γ := by
  rw [AtomOf, enc_relMap]
  rcases t with ⟨t, ht⟩
  rcases d with ⟨d, hd⟩
  cases t <;> cases d <;> simp [eltRel, eq_comm]

theorem src_enc (t x : U I) : Src t x ↔ ∃ γ a, t.1 = .atom γ a ∧ x.1 = .var γ a.src := by
  rw [Src, enc_relMap]
  rcases t with ⟨t, ht⟩
  rcases x with ⟨x, hx⟩
  cases t <;> cases x <;> simp [eltRel]
  grind

theorem tgt_enc (t x : U I) : Tgt t x ↔ ∃ γ a, t.1 = .atom γ a ∧ x.1 = .var γ a.tgt := by
  rw [Tgt, enc_relMap]
  rcases t with ⟨t, ht⟩
  rcases x with ⟨x, hx⟩
  cases t <;> cases x <;> simp [eltRel]
  grind

theorem isState_enc (t q : U I) : IsState t q ↔
    ∃ γ a q', t.1 = .atom γ a ∧ q.1 = .state γ a q' ∧ q' < a.lang.numStates := by
  rw [IsState, enc_relMap]
  rcases t with ⟨t, ht⟩
  rcases q with ⟨q, hq⟩
  cases t <;> cases q <;> simp [eltRel]
  grind

theorem init_enc (t q : U I) : Init t q ↔
    ∃ γ a q', t.1 = .atom γ a ∧ q.1 = .state γ a q' ∧ q' ∈ a.lang.initial := by
  rw [Init, enc_relMap]
  rcases t with ⟨t, ht⟩
  rcases q with ⟨q, hq⟩
  cases t <;> cases q <;> simp [eltRel]
  grind

theorem final_enc (t q : U I) : Final t q ↔
    ∃ γ a q', t.1 = .atom γ a ∧ q.1 = .state γ a q' ∧ q' ∈ a.lang.final := by
  rw [Final, enc_relMap]
  rcases t with ⟨t, ht⟩
  rcases q with ⟨q, hq⟩
  cases t <;> cases q <;> simp [eltRel]
  grind

theorem trans_enc (t p b q : U I) : Trans t p b q ↔
    ∃ γ a p' b' q', t.1 = .atom γ a ∧ p.1 = .state γ a p' ∧ b.1 = .letter b' ∧
      q.1 = .state γ a q' ∧ (p', b', q') ∈ a.lang.trans := by
  rw [Trans, enc_relMap]
  simp only [eltRel]
  split
  · next γ a γ₁ a₁ p' b' γ₂ a₂ q' h0 h1 h2 h3 =>
    simp at h0 h1 h2 h3
    simp only [h0, h1, h2, h3, decide_eq_true_eq, Elt.atom.injEq, Elt.state.injEq,
      Elt.letter.injEq]
    grind
  · next hne =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro γ a p' b' q' h0 h1 h2 h3 _
    exact hne γ a γ a p' b' γ a q' (by simpa using h0) (by simpa using h1) (by simpa using h2)
      (by simpa using h3)

end Encoded

section EncodedRep

variable {I : Instance}

theorem size_pos (I : Instance) : 0 < size I := by
  have := one_le_binLen I.k
  unfold size
  omega

/-- A default element of an encoded universe (the first padding element). -/
def dflt (I : Instance) : U I := ⟨Elt.pad 0, mem_pad.2 (size_pos I)⟩

/-- The element `e` of the encoded universe, or the default element if `e` is not in it. -/
def mk (I : Instance) (e : Elt) : U I := if h : e ∈ elems I then ⟨e, h⟩ else dflt I

theorem mk_val {e : Elt} (h : e ∈ elems I) : (mk I e).1 = e := by simp [mk, h]

theorem mk_eq_iff {e : Elt} (h : e ∈ elems I) (x : U I) : mk I e = x ↔ x.1 = e := by
  constructor
  · rintro rfl
    exact mk_val h
  · intro hx
    exact Subtype.ext ((mk_val h).trans hx.symm)

theorem mk_inj {e e' : Elt} (h : e ∈ elems I) (h' : e' ∈ elems I) (he : mk I e = mk I e') :
    e = e' := by
  rw [← mk_val h, ← mk_val h', he]

theorem repN_enc {γ : CRPQ} {a : Atom} (hγ : γ ∈ I.query.disjuncts) (ha : a ∈ γ.atoms) :
    RepN (fun b => mk I (.letter b)) (mk I (.atom γ a)) a.lang := by
  have hat : Elt.atom γ a ∈ elems I := mem_atom.2 ⟨hγ, ha⟩
  have hst : ∀ q ∈ statesN a.lang, Elt.state γ a q ∈ elems I := fun q hq =>
    mem_state.2 ⟨hγ, ha, hq⟩
  refine ⟨fun q => mk I (.state γ a q), fun q hq q' hq' h => ?_, fun q hq => ?_,
    fun e => ?_, fun e => ?_, fun e b e' => ?_⟩
  · simpa using mk_inj (hst q hq) (hst q' hq') h
  · rw [isState_enc, mk_val hat, mk_val (hst q hq)]
    simp
  · rw [init_enc, mk_val hat]
    constructor
    · rintro ⟨γ', a', q', h1, h2, h3⟩
      simp only [Elt.atom.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨q', h3, (mk_eq_iff (hst q' (mem_statesN_init h3)) e).2 h2⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨γ, a, q, rfl, mk_val (hst q (mem_statesN_init hq)), hq⟩
  · rw [final_enc, mk_val hat]
    constructor
    · rintro ⟨γ', a', q', h1, h2, h3⟩
      simp only [Elt.atom.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨q', h3, (mk_eq_iff (hst q' (mem_statesN_final h3)) e).2 h2⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨γ, a, q, rfl, mk_val (hst q (mem_statesN_final hq)), hq⟩
  · rw [trans_enc, mk_val hat]
    have hlet : ∀ tr ∈ a.lang.trans, Elt.letter tr.2.1 ∈ elems I := fun tr htr =>
      mem_letter.2 (mem_letters_of_trans hγ ha htr)
    constructor
    · rintro ⟨γ', a', p', b', q', h1, h2, h3, h4, h5⟩
      simp only [Elt.atom.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨(p', b', q'), h5, (mk_eq_iff (hst _ (mem_statesN_trans h5).1) e).2 h2,
        (mk_eq_iff (hlet _ h5) b).2 h3, (mk_eq_iff (hst _ (mem_statesN_trans h5).2) e').2 h4⟩
    · rintro ⟨tr, htr, rfl, rfl, rfl⟩
      exact ⟨γ, a, tr.1, tr.2.1, tr.2.2, rfl, mk_val (hst _ (mem_statesN_trans htr).1),
        mk_val (hlet _ htr), mk_val (hst _ (mem_statesN_trans htr).2), htr⟩

theorem repC_enc {γ : CRPQ} (hγ : γ ∈ I.query.disjuncts) :
    RepC (fun b => mk I (.letter b)) (mk I (.disj γ)) γ := by
  have hd : Elt.disj γ ∈ elems I := mem_disj.2 hγ
  have hv : ∀ x ∈ γ.vars, Elt.var γ x ∈ elems I := fun x hx => mem_var.2 ⟨hγ, hx⟩
  have ho : ∀ i < γ.outputs.length, Elt.out γ i ∈ elems I := fun i hi => mem_out.2 ⟨hγ, hi⟩
  have hat : ∀ a ∈ γ.atoms, Elt.atom γ a ∈ elems I := fun a ha => mem_atom.2 ⟨hγ, ha⟩
  have hratom : ∀ a ∈ γ.atoms, RepAtom (fun b => mk I (.letter b))
      (fun x => mk I (.var γ x)) (mk I (.atom γ a)) a := by
    intro a ha
    refine ⟨fun x => ?_, fun x => ?_, repN_enc hγ ha⟩
    · rw [src_enc, mk_val (hat a ha), eq_comm, mk_eq_iff (hv _ (γ.src_mem_vars ha))]
      simp
    · rw [tgt_enc, mk_val (hat a ha), eq_comm, mk_eq_iff (hv _ (γ.tgt_mem_vars ha))]
      simp
  refine ⟨fun x => mk I (.var γ x), fun i => mk I (.out γ i), fun x hx x' hx' h => ?_,
    fun i hi i' hi' h => ?_, fun o => ?_, fun i hi j hj => ?_, fun i hi x => ?_,
    fun a ha => ⟨_, ?_, hratom a ha⟩, fun t ht => ?_⟩
  · simpa using mk_inj (hv x hx) (hv x' hx') h
  · simpa using mk_inj (ho i hi) (ho i' hi') h
  · rw [out_enc, mk_val hd]
    constructor
    · rintro ⟨γ', i, h1, h2⟩
      simp only [Elt.disj.injEq] at h2
      subst h2
      have hi : i < γ.outputs.length := (mem_out.1 (h1 ▸ o.2)).2
      exact ⟨i, hi, (mk_eq_iff (ho i hi) o).2 h1⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨γ, i, mk_val (ho i hi), rfl⟩
  · rw [outLt_enc, mk_val (ho i hi), mk_val (ho j hj)]
    simp
  · rw [outVar_enc, mk_val (ho i hi), eq_comm, mk_eq_iff (hv _ (γ.output_mem_vars
      (List.getElem_mem hi)))]
    simp [List.getElem?_eq_getElem hi, eq_comm]
  · rw [atomOf_enc, mk_val (hat a ha), mk_val hd]
    exact ⟨γ, a, rfl, rfl⟩
  · rw [atomOf_enc, mk_val hd] at ht
    obtain ⟨γ', a, h1, h2⟩ := ht
    simp only [Elt.disj.injEq] at h2
    subst h2
    have ha : a ∈ γ.atoms := (mem_atom.1 (h1 ▸ t.2)).2
    refine ⟨a, ha, ?_⟩
    rw [← (mk_eq_iff (hat a ha) t).2 h1]
    exact hratom a ha

theorem ncard_units (P : U I → Prop) (c : ℕ → Elt) (n : ℕ) (hc : ∀ i, c i ∈ elems I ↔ i < n)
    (hcinj : Function.Injective c) (hP : ∀ x : U I, P x ↔ ∃ i, x.1 = c i) :
    Set.ncard {x : U I | P x} = n := by
  have : {x : U I | P x} = (fun i => mk I (c i)) '' Set.Iio n := by
    ext x
    simp only [Set.mem_ofPred_eq, hP, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi⟩
      have hin : i < n := (hc i).1 (hi ▸ x.2)
      exact ⟨i, hin, (mk_eq_iff ((hc i).2 hin) x).2 hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, mk_val ((hc i).2 hi)⟩
  rw [this]
  exact ncard_image_Iio (fun i hi j hj h => hcinj (mk_inj ((hc i).2 hi) ((hc j).2 hj) h))
    le_rfl

/-- The encoded structure represents the instance with capped arity and bound. -/
theorem rep_enc (I : Instance) : Rep (U I) (capInst I) := by
  have hL : letters (capInst I) = letters I := rfl
  refine ⟨fun b => mk I (.letter b), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    intro a ha a' ha' h
    simpa using mk_inj (mem_letter.2 ha) (mem_letter.2 ha') h
  · rw [hL]
    intro a ha
    rw [isAlph_enc, mk_val (mem_letter.2 ha)]
    simp [capInst]
  · intro e he
    obtain ⟨a, h1, h2⟩ := (isAlph_enc e).1 he
    exact ⟨a, h2, (mk_eq_iff (mem_letter.2 (Or.inl h2)) e).2 h1⟩
  · intro γ hγ
    exact ⟨mk I (.disj γ), (isDisj_enc _).2 ⟨γ, mk_val (mem_disj.2 hγ)⟩, repC_enc hγ⟩
  · intro d hd
    obtain ⟨γ, h⟩ := (isDisj_enc d).1 hd
    have hγ : γ ∈ I.query.disjuncts := mem_disj.1 (h ▸ d.2)
    refine ⟨γ, hγ, ?_⟩
    rw [← (mk_eq_iff (mem_disj.2 hγ) d).2 h]
    exact repC_enc hγ
  · exact ncard_units _ Elt.arityU _ (fun _ => mem_arityU) (fun _ _ h => by cases h; rfl)
      arityU_enc
  · exact ncard_units _ Elt.boundU _ (fun _ => mem_boundU) (fun _ _ h => by cases h; rfl)
      boundU_enc

end EncodedRep

/-! ## Well-formedness -/

/-- Every output entry has exactly one variable. -/
noncomputable def wfOutVar : Spec.L.Sentence :=
  fo% ∀ o d, ucOut(o, d) → ∃ x, ucOutVar(o, x) ∧ ∀ y, ucOutVar(o, y) → y ≐ x

/-- Every atom has exactly one source. -/
noncomputable def wfSrc : Spec.L.Sentence :=
  fo% ∀ t d, ucAtom(t, d) → ∃ x, ucSrc(t, x) ∧ ∀ y, ucSrc(t, y) → y ≐ x

/-- Every atom has exactly one target. -/
noncomputable def wfTgt : Spec.L.Sentence :=
  fo% ∀ t d, ucAtom(t, d) → ∃ x, ucTgt(t, x) ∧ ∀ y, ucTgt(t, y) → y ≐ x

/-- The order of output entries is irreflexive. -/
noncomputable def wfIrrefl : Spec.L.Sentence :=
  fo% ∀ o, ¬ ucOutLt(o, o)

/-- The order of output entries is transitive. -/
noncomputable def wfTrans : Spec.L.Sentence :=
  fo% ∀ o o' o'', (ucOutLt(o, o') ∧ ucOutLt(o', o'')) → ucOutLt(o, o'')

/-- The output entries of a disjunct are totally ordered. -/
noncomputable def wfTotal : Spec.L.Sentence :=
  fo% ∀ d o o', (ucOut(o, d) ∧ ucOut(o', d)) → (o ≐ o' ∨ ucOutLt(o, o') ∨ ucOutLt(o', o))

/-- The well-formedness sentence: output entries and atoms have exactly one variable, source
and target, and the output entries of each disjunct are strictly totally ordered. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  wfOutVar ⊓ wfSrc ⊓ wfTgt ⊓ wfIrrefl ⊓ wfTrans ⊓ wfTotal

/-- Well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-- The meaning of the well-formedness sentence. -/
def WFProp (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ o d : A, Out o d → ∃ x, OutVar o x ∧ ∀ y, OutVar o y → y = x) ∧
  (∀ t d : A, AtomOf t d → ∃ x, Src t x ∧ ∀ y, Src t y → y = x) ∧
  (∀ t d : A, AtomOf t d → ∃ x, Tgt t x ∧ ∀ y, Tgt t y → y = x) ∧
  (∀ o : A, ¬ OutLt o o) ∧
  (∀ o o' o'' : A, OutLt o o' ∧ OutLt o' o'' → OutLt o o'') ∧
  (∀ d o o' : A, Out o d ∧ Out o' d → o = o' ∨ OutLt o o' ∨ OutLt o' o)

theorem realize_wfSentence (A : Type) [Spec.L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, wfOutVar, wfSrc, wfTgt, wfIrrefl, wfTrans, wfTotal, Sentence.Realize,
    Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, WFProp, Out, OutVar, AtomOf, Src, Tgt, OutLt,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, and_assoc]
  have h2 : ∀ (a b c : A), (Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)) : Fin 3 → A) 2 = c :=
    fun _ _ _ => rfl
  simp only [h2]

theorem wfProp_enc (I : Instance) : WFProp (U I) := by
  refine ⟨fun o d h => ?_, fun t d h => ?_, fun t d h => ?_, fun o h => ?_,
    fun o o' o'' h => ?_, fun d o o' h => ?_⟩
  · obtain ⟨γ, i, ho, hd⟩ := (out_enc o d).1 h
    obtain ⟨hγ, hi⟩ := mem_out.1 (ho ▸ o.2)
    have hv : Elt.var γ γ.outputs[i] ∈ elems I :=
      mem_var.2 ⟨hγ, γ.output_mem_vars (List.getElem_mem hi)⟩
    refine ⟨mk I (.var γ γ.outputs[i]), (outVar_enc _ _).2 ⟨γ, i, _, ho, mk_val hv,
      List.getElem?_eq_getElem hi⟩, fun y hy => ?_⟩
    obtain ⟨γ', i', v, ho', hy', hv'⟩ := (outVar_enc _ _).1 hy
    rw [ho] at ho'
    simp only [Elt.out.injEq] at ho'
    obtain ⟨rfl, rfl⟩ := ho'
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv'
    rw [eq_comm, mk_eq_iff hv, hy', hv']
  · obtain ⟨γ, a, ht, hd⟩ := (atomOf_enc t d).1 h
    obtain ⟨hγ, ha⟩ := mem_atom.1 (ht ▸ t.2)
    have hv : Elt.var γ a.src ∈ elems I := mem_var.2 ⟨hγ, γ.src_mem_vars ha⟩
    refine ⟨mk I (.var γ a.src), (src_enc _ _).2 ⟨γ, a, ht, mk_val hv⟩, fun y hy => ?_⟩
    obtain ⟨γ', a', ht', hy'⟩ := (src_enc _ _).1 hy
    rw [ht] at ht'
    simp only [Elt.atom.injEq] at ht'
    obtain ⟨rfl, rfl⟩ := ht'
    rw [eq_comm, mk_eq_iff hv, hy']
  · obtain ⟨γ, a, ht, hd⟩ := (atomOf_enc t d).1 h
    obtain ⟨hγ, ha⟩ := mem_atom.1 (ht ▸ t.2)
    have hv : Elt.var γ a.tgt ∈ elems I := mem_var.2 ⟨hγ, γ.tgt_mem_vars ha⟩
    refine ⟨mk I (.var γ a.tgt), (tgt_enc _ _).2 ⟨γ, a, ht, mk_val hv⟩, fun y hy => ?_⟩
    obtain ⟨γ', a', ht', hy'⟩ := (tgt_enc _ _).1 hy
    rw [ht] at ht'
    simp only [Elt.atom.injEq] at ht'
    obtain ⟨rfl, rfl⟩ := ht'
    rw [eq_comm, mk_eq_iff hv, hy']
  · obtain ⟨γ, i, j, h1, h2, hij⟩ := (outLt_enc o o).1 h
    rw [h1] at h2
    simp only [Elt.out.injEq] at h2
    omega
  · obtain ⟨⟨γ, i, j, h1, h2, hij⟩, ⟨γ', j', k, h3, h4, hjk⟩⟩ :=
      And.intro ((outLt_enc o o').1 h.1) ((outLt_enc o' o'').1 h.2)
    rw [h2] at h3
    simp only [Elt.out.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact (outLt_enc o o'').2 ⟨γ, i, k, h1, h4, by omega⟩
  · obtain ⟨⟨γ, i, h1, h2⟩, ⟨γ', i', h3, h4⟩⟩ :=
      And.intro ((out_enc o d).1 h.1) ((out_enc o' d).1 h.2)
    rw [h2] at h4
    simp only [Elt.disj.injEq] at h4
    subst h4
    rcases lt_trichotomy i i' with hlt | rfl | hgt
    · exact Or.inr (Or.inl ((outLt_enc o o').2 ⟨γ, i, i', h1, h3, hlt⟩))
    · exact Or.inl (Subtype.ext (h1.trans h3.symm))
    · exact Or.inr (Or.inr ((outLt_enc o' o).2 ⟨γ, i', i, h3, h1, hgt⟩))

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro I
  change IsYes I ↔ wellFormed (U I) ∧ problem (U I)
  rw [problem_iff_of_rep (rep_enc I), isYes_capInst]
  exact ⟨fun h => ⟨(realize_wfSentence (U I)).2 (wfProp_enc I), h⟩, fun h => h.2⟩

/-! ## The decoder -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- The first element satisfying `p`, or `dflt` if there is none. -/
def pick (p : Fin S.card → Bool) (dflt : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? p).getD dflt

/-- The output entries of `d`. -/
def outsF (d : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun o => S.relBool ucOut ![o, d]

/-- The number of output entries of `d` before `o`. -/
def rankF (d o : Fin S.card) : ℕ :=
  ((outsF S d).filter fun o' => S.relBool ucOutLt ![o', o]).card

/-- The output entry of `d` at position `i`. -/
def entryAt (d : Fin S.card) (i : ℕ) : Fin S.card :=
  pick S (fun o => S.relBool ucOut ![o, d] && rankF S d o == i) d

/-- The variable of the output entry `o`. -/
def varOf (o : Fin S.card) : Fin S.card := pick S (fun x => S.relBool ucOutVar ![o, x]) o

/-- The source of the atom `t`. -/
def srcOf (t : Fin S.card) : Fin S.card := pick S (fun x => S.relBool ucSrc ![t, x]) t

/-- The target of the atom `t`. -/
def tgtOf (t : Fin S.card) : Fin S.card := pick S (fun x => S.relBool ucTgt ![t, x]) t

/-- The name of the state `e` of the automaton of `t`: its index if it is declared, and its
index shifted past the number of states otherwise. -/
def sname (t e : Fin S.card) : ℕ :=
  if S.relBool ucState ![t, e] then e.val else S.card + e.val

/-- The automaton of the atom `t`. -/
def readNFA (t : Fin S.card) : NFA where
  numStates := S.card
  initial := ((List.finRange S.card).filter fun e => S.relBool ucInit ![t, e]).map (sname S t)
  final := ((List.finRange S.card).filter fun e => S.relBool ucFinal ![t, e]).map (sname S t)
  trans := (List.finRange S.card).flatMap fun p => (List.finRange S.card).flatMap fun b =>
    ((List.finRange S.card).filter fun q => S.relBool ucTrans ![t, p, b, q]).map
      fun q => (sname S t p, b.val, sname S t q)

/-- The atom `t`. -/
def readAtom (t : Fin S.card) : Atom := ⟨(srcOf S t).val, readNFA S t, (tgtOf S t).val⟩

/-- The disjunct `d`. -/
def readC (d : Fin S.card) : CRPQ where
  outputs := (List.range (outsF S d).card).map fun i => (varOf S (entryAt S d i)).val
  atoms := ((List.finRange S.card).filter fun t => S.relBool ucAtom ![t, d]).map (readAtom S)

/-- The instance read off a presented structure; letters and variables are named by their
indices. -/
def readInst : Instance where
  alphabet := (Finset.univ.filter fun a => S.relBool ucAlph ![a]).image Fin.val
  query :=
    { arity := (Finset.univ.filter fun u => S.relBool ucArity ![u]).card
      disjuncts := ((List.finRange S.card).filter fun d => S.relBool ucDisj ![d]).map (readC S) }
  k := (Finset.univ.filter fun u => S.relBool ucBound ![u]).card

/-- The well-formedness condition on a presented structure, as a decidable proposition. -/
def WFPropB : Prop :=
  (∀ o d : Fin S.card, S.relBool ucOut ![o, d] = true →
    ∃ x, S.relBool ucOutVar ![o, x] = true ∧ ∀ y, S.relBool ucOutVar ![o, y] = true → y = x) ∧
  (∀ t d : Fin S.card, S.relBool ucAtom ![t, d] = true →
    ∃ x, S.relBool ucSrc ![t, x] = true ∧ ∀ y, S.relBool ucSrc ![t, y] = true → y = x) ∧
  (∀ t d : Fin S.card, S.relBool ucAtom ![t, d] = true →
    ∃ x, S.relBool ucTgt ![t, x] = true ∧ ∀ y, S.relBool ucTgt ![t, y] = true → y = x) ∧
  (∀ o : Fin S.card, ¬ S.relBool ucOutLt ![o, o] = true) ∧
  (∀ o o' o'' : Fin S.card, S.relBool ucOutLt ![o, o'] = true ∧
    S.relBool ucOutLt ![o', o''] = true → S.relBool ucOutLt ![o, o''] = true) ∧
  (∀ d o o' : Fin S.card, S.relBool ucOut ![o, d] = true ∧ S.relBool ucOut ![o', d] = true →
    o = o' ∨ S.relBool ucOutLt ![o, o'] = true ∨ S.relBool ucOutLt ![o', o] = true)

theorem wfPropB_iff : WFPropB S ↔ WFProp (Fin S.card) := Iff.rfl

instance : Decidable (WFPropB S) := by
  unfold WFPropB
  infer_instance

/-- The decoder: the instance read off a nonempty well-formed presented structure. -/
def dec : Option Instance :=
  if 0 < S.card ∧ WFPropB S then some (readInst S) else none

end Decoder

/-! ## Soundness of the decoder -/

section DecoderSound

variable {S : FinPresentation Spec.L}

theorem pick_eq {p : Fin S.card → Bool} {dflt x : Fin S.card} (hx : p x = true)
    (hu : ∀ y, p y = true → y = x) : pick S p dflt = x := by
  unfold pick
  obtain ⟨y, hy⟩ : ∃ y, (List.finRange S.card).find? p = some y :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, List.mem_finRange x, hx⟩)
  rw [hy, Option.getD_some]
  exact hu y (List.find?_some hy)

/-- The element of index `n`, or the first element if there is none. -/
def finOf (hN : 0 < S.card) (n : ℕ) : Fin S.card := if h : n < S.card then ⟨n, h⟩ else ⟨0, hN⟩

theorem finOf_val (hN : 0 < S.card) (e : Fin S.card) : finOf hN e.val = e := by
  simp [finOf, e.2]

theorem mem_outsF {d o : Fin S.card} : o ∈ outsF S d ↔ Out o d := by
  simp [outsF, Out]

variable (hW : WFProp (Fin S.card))
include hW

theorem rank_lt_of_lt {d o o' : Fin S.card} (_ho : o ∈ outsF S d) (ho' : o' ∈ outsF S d)
    (h : OutLt o' o) : rankF S d o' < rankF S d o := by
  obtain ⟨-, -, -, hirr, htr, -⟩ := hW
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨o', Finset.mem_filter.2 ⟨ho', h⟩, fun hm => hirr o' (Finset.mem_filter.1 hm).2⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx1, htr x o' o ⟨hx2, h⟩⟩

theorem rank_lt_iff {d o o' : Fin S.card} (ho : o ∈ outsF S d) (ho' : o' ∈ outsF S d) :
    OutLt o' o ↔ rankF S d o' < rankF S d o := by
  refine ⟨rank_lt_of_lt hW ho ho', fun h => ?_⟩
  rcases hW.2.2.2.2.2 d o' o ⟨mem_outsF.1 ho', mem_outsF.1 ho⟩ with rfl | h' | h'
  · omega
  · exact h'
  · have := rank_lt_of_lt hW ho' ho h'
    omega

theorem rank_inj {d o o' : Fin S.card} (ho : o ∈ outsF S d) (ho' : o' ∈ outsF S d)
    (h : rankF S d o = rankF S d o') : o = o' := by
  rcases hW.2.2.2.2.2 d o o' ⟨mem_outsF.1 ho, mem_outsF.1 ho'⟩ with h' | h' | h'
  · exact h'
  · have := rank_lt_of_lt hW ho' ho h'
    omega
  · have := rank_lt_of_lt hW ho ho' h'
    omega

theorem rank_lt_card {d o : Fin S.card} (ho : o ∈ outsF S d) : rankF S d o < (outsF S d).card := by
  have hsub : ((outsF S d).filter fun o' => S.relBool ucOutLt ![o', o]) ⊆ (outsF S d).erase o := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_erase.2 ⟨fun h => ?_, hx1⟩
    subst h
    exact hW.2.2.2.1 x hx2
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ho] at this
  have := Finset.card_pos.2 ⟨o, ho⟩
  unfold rankF
  omega

theorem rank_surj {d : Fin S.card} {i : ℕ} (hi : i < (outsF S d).card) :
    ∃ o ∈ outsF S d, rankF S d o = i := by
  obtain ⟨o, ho, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := outsF S d)
    (t := Finset.range (outsF S d).card) (fun o _ => rankF S d o)
    (fun o ho => Finset.mem_range.2 (rank_lt_card hW ho))
    (fun o o' ho ho' h => rank_inj hW ho ho' h) (by simp) i (Finset.mem_range.2 hi)
  exact ⟨o, ho, h.symm⟩

theorem entryAt_spec {d : Fin S.card} {i : ℕ} (hi : i < (outsF S d).card) :
    entryAt S d i ∈ outsF S d ∧ rankF S d (entryAt S d i) = i := by
  obtain ⟨o, ho, hr⟩ := rank_surj hW hi
  have : entryAt S d i = o := by
    refine pick_eq ?_ fun y hy => ?_
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨mem_outsF.1 ho, hr⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hy
      exact rank_inj hW (mem_outsF.2 hy.1) ho (hy.2.trans hr.symm)
  rw [this]
  exact ⟨ho, hr⟩

theorem varOf_spec {o d : Fin S.card} (ho : Out o d) (x : Fin S.card) :
    OutVar o x ↔ x = varOf S o := by
  obtain ⟨x₀, hx₀, hu⟩ := hW.1 o d ho
  have : varOf S o = x₀ := pick_eq hx₀ hu
  rw [this]
  exact ⟨hu x, fun h => h ▸ hx₀⟩

theorem srcOf_spec {t d : Fin S.card} (ht : AtomOf t d) (x : Fin S.card) :
    Src t x ↔ x = srcOf S t := by
  obtain ⟨x₀, hx₀, hu⟩ := hW.2.1 t d ht
  have : srcOf S t = x₀ := pick_eq hx₀ hu
  rw [this]
  exact ⟨hu x, fun h => h ▸ hx₀⟩

theorem tgtOf_spec {t d : Fin S.card} (ht : AtomOf t d) (x : Fin S.card) :
    Tgt t x ↔ x = tgtOf S t := by
  obtain ⟨x₀, hx₀, hu⟩ := hW.2.2.1 t d ht
  have : tgtOf S t = x₀ := pick_eq hx₀ hu
  rw [this]
  exact ⟨hu x, fun h => h ▸ hx₀⟩

omit hW in
theorem repN_dec (hN : 0 < S.card) (t : Fin S.card) : RepN (finOf hN) t (readNFA S t) := by
  let sm : ℕ → Fin S.card := fun n => if n < S.card then finOf hN n else finOf hN (n - S.card)
  have hsm : ∀ e, sm (sname S t e) = e := by
    intro e
    unfold sm sname
    split_ifs with h1 h2 h2
    · exact finOf_val hN e
    · exact absurd e.2 h2
    · omega
    · rw [Nat.add_sub_cancel_left]
      exact finOf_val hN e
  have hstates : ∀ q ∈ statesN (readNFA S t), ∃ e, sname S t e = q := by
    intro q hq
    simp only [statesN, readNFA, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and] at hq
    rcases hq with (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) | ⟨tr, ⟨p, b, q', -, rfl⟩, rfl | rfl | h⟩
    · exact ⟨e, rfl⟩
    · exact ⟨e, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨q', rfl⟩
    · simp at h
  refine ⟨sm, fun q hq q' hq' h => ?_, fun q hq => ?_, fun e => ?_, fun e => ?_,
    fun e b e' => ?_⟩
  · obtain ⟨e, rfl⟩ := hstates q hq
    obtain ⟨e', rfl⟩ := hstates q' hq'
    rw [hsm, hsm] at h
    rw [h]
  · obtain ⟨e, rfl⟩ := hstates q hq
    rw [hsm]
    change S.relBool ucState ![t, e] = true ↔ _
    unfold sname
    split_ifs with h
    · simp [h, readNFA]
    · simp [h, readNFA]
  · change S.relBool ucInit ![t, e] = true ↔ _
    simp only [readNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · intro h
      exact ⟨_, ⟨e, h, rfl⟩, hsm e⟩
    · rintro ⟨q, ⟨e', h, rfl⟩, rfl⟩
      rw [hsm]
      exact h
  · change S.relBool ucFinal ![t, e] = true ↔ _
    simp only [readNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · intro h
      exact ⟨_, ⟨e, h, rfl⟩, hsm e⟩
    · rintro ⟨q, ⟨e', h, rfl⟩, rfl⟩
      rw [hsm]
      exact h
  · change S.relBool ucTrans ![t, e, b, e'] = true ↔ _
    simp only [readNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      List.mem_flatMap]
    constructor
    · intro h
      exact ⟨_, ⟨e, b, e', h, rfl⟩, hsm e, finOf_val hN b, hsm e'⟩
    · rintro ⟨_, ⟨p, b', q, h, rfl⟩, h1, h2, h3⟩
      rw [hsm] at h1 h3
      rw [finOf_val] at h2
      subst h1 h2 h3
      exact h

theorem repC_dec (hN : 0 < S.card) (d : Fin S.card) : RepC (finOf hN) d (readC S d) := by
  have hlen : (readC S d).outputs.length = (outsF S d).card := by simp [readC]
  have hvars : ∀ x ∈ (readC S d).vars, ∃ e : Fin S.card, e.val = x := by
    intro x hx
    simp only [CRPQ.vars, readC, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨i, -, rfl⟩ | ⟨a, ⟨t, -, rfl⟩, rfl | rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hratom : ∀ t, AtomOf t d → RepAtom (finOf hN) (finOf hN) t (readAtom S t) := by
    intro t ht
    refine ⟨fun x => ?_, fun x => ?_, repN_dec hN t⟩
    · rw [srcOf_spec hW ht, readAtom, finOf_val]
    · rw [tgtOf_spec hW ht, readAtom, finOf_val]
  refine ⟨finOf hN, entryAt S d, fun x hx x' hx' h => ?_, fun i hi j hj h => ?_,
    fun o => ?_, fun i hi j hj => ?_, fun i hi x => ?_, fun a ha => ?_, fun t ht => ?_⟩
  · obtain ⟨e, rfl⟩ := hvars x hx
    obtain ⟨e', rfl⟩ := hvars x' hx'
    rw [finOf_val, finOf_val] at h
    rw [h]
  · rw [Set.mem_Iio, hlen] at hi hj
    have := (entryAt_spec hW hi).2
    rw [h, (entryAt_spec hW hj).2] at this
    exact this.symm
  · rw [hlen]
    constructor
    · intro ho
      have ho' := mem_outsF.2 ho
      refine ⟨rankF S d o, rank_lt_card hW ho', ?_⟩
      have h := entryAt_spec hW (rank_lt_card hW ho')
      exact rank_inj hW h.1 ho' h.2
    · rintro ⟨i, hi, rfl⟩
      exact mem_outsF.1 (entryAt_spec hW hi).1
  · rw [hlen] at hi hj
    have h1 := entryAt_spec hW hi
    have h2 := entryAt_spec hW hj
    rw [rank_lt_iff hW h2.1 h1.1, h1.2, h2.2]
  · have hi' : i < (outsF S d).card := hlen ▸ hi
    have h1 := entryAt_spec hW hi'
    rw [varOf_spec hW (mem_outsF.1 h1.1)]
    simp [readC, finOf_val]
  · simp only [readC, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    exact ⟨t, ht, hratom t ht⟩
  · exact ⟨readAtom S t, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨List.mem_finRange t, ht⟩, rfl⟩,
      hratom t ht⟩

theorem rep_dec (hN : 0 < S.card) : Rep (Fin S.card) (readInst S) := by
  have hlet : ∀ a ∈ letters (readInst S), ∃ e : Fin S.card, e.val = a := by
    intro a ha
    rcases ha with ha | ha
    · simp only [readInst, Finset.mem_image] at ha
      obtain ⟨e, -, rfl⟩ := ha
      exact ⟨e, rfl⟩
    · simp only [transLetters, readInst, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and] at ha
      obtain ⟨_, ⟨d, -, rfl⟩, a', ha', tr, htr, rfl⟩ := ha
      simp only [readC, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ha'
      obtain ⟨t, -, rfl⟩ := ha'
      simp only [readAtom, readNFA, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and] at htr
      obtain ⟨p, b, q, -, rfl⟩ := htr
      exact ⟨b, rfl⟩
  have hncard : ∀ (R : Spec.L.Relations 1),
      Set.ncard {u : Fin S.card | RelMap R ![u]} =
        (Finset.univ.filter fun u => S.relBool R ![u]).card := by
    intro R
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp
  refine ⟨finOf hN, fun a ha a' ha' h => ?_, fun a ha => ?_, fun e he => ?_, fun γ hγ => ?_,
    fun d hd => ?_, hncard _, hncard _⟩
  · obtain ⟨e, rfl⟩ := hlet a ha
    obtain ⟨e', rfl⟩ := hlet a' ha'
    rw [finOf_val, finOf_val] at h
    rw [h]
  · obtain ⟨e, rfl⟩ := hlet a ha
    rw [finOf_val]
    simp only [readInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨e, h, rfl⟩
    · rintro ⟨e', h, he'⟩
      rw [← Fin.ext he']
      exact h
  · exact ⟨e.val, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩,
      finOf_val hN e⟩
  · simp only [readInst, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hγ
    obtain ⟨d, hd, rfl⟩ := hγ
    exact ⟨d, hd, repC_dec hW hN d⟩
  · exact ⟨readC S d, List.mem_map.2 ⟨d, List.mem_filter.2 ⟨List.mem_finRange d, hd⟩, rfl⟩,
      repC_dec hW hN d⟩

end DecoderSound

/-- The decoding of well-formed structures into concrete instances. -/
def decoding : Decoding Spec.L wellFormed IsYes problem where
  dec := dec
  sound S I hI := by
    unfold dec at hI
    split_ifs at hI with h
    · rw [Option.mem_def, Option.some.injEq] at hI
      subst hI
      exact (problem_iff_of_rep (rep_dec h.2 h.1)).symm
    · simp at hI
  total S hpos hW := by
    have : WFPropB S := (realize_wfSentence (Fin S.card)).1 hW
    simp [dec, hpos, this]

/-! ## Tests -/

/-- A small instance: the alphabet `{0}`, the unary UCRPQ with one CRPQ `x₀ —0*→ x₀` with
output `(x₀)`, and `k = 1`. -/
def testInst : Instance :=
  ⟨{0}, ⟨1, [⟨[0], [⟨0, ⟨1, [0], [0], [(0, 0, 0)]⟩, 0⟩]⟩]⟩, 1⟩

#guard (elems testInst).card == 21

#guard
  let γ : CRPQ := ⟨[0], [⟨0, ⟨1, [0], [0], [(0, 0, 0)]⟩, 0⟩]⟩
  let a : Atom := ⟨0, ⟨1, [0], [0], [(0, 0, 0)]⟩, 0⟩
  eltRel testInst ucTrans ![.atom γ a, .state γ a 0, .letter 0, .state γ a 0] &&
    eltRel testInst ucOutVar ![.out γ 0, .var γ 0] && !eltRel testInst ucOutLt ![.out γ 0, .out γ 0]

/-- A presented three-element structure: a disjunct with one atom from a variable to itself,
whose automaton has one declared state, initial and final, and no transition. -/
def testPres : FinPresentation Spec.L where
  card := 3
  relBool := fun {n} R x =>
    match n, R with
    | _, .disj => x 0 == 0
    | _, .atom => x 0 == 1 && x 1 == 0
    | _, .src => x 0 == 1 && x 1 == 2
    | _, .tgt => x 0 == 1 && x 1 == 2
    | _, .state => x 0 == 1 && x 1 == 0
    | _, .init => x 0 == 1 && x 1 == 0
    | _, .final => x 0 == 1 && x 1 == 0
    | _, _ => false

#guard ((dec testPres).map fun I => (I.query.disjuncts, I.query.arity, I.k)) ==
  some ([⟨[], [⟨2, ⟨3, [0], [0], []⟩, 2⟩]⟩], 0, 0)


/-! ## Size certificates

The capped arity and the capped bound are at most one more than the size of the instance. -/

namespace Bound

theorem capArity_le : ∀ I : Instance, capArity I ≤ Problem.size I + 1 := by
  intro I
  have h1 : capArity I ≤ totalOut I.query + 1 := min_le_right _ _
  have h2 := totalOut_bound I.query
  have h3 : I.query.size ≤ Problem.size I := by unfold Problem.size; omega
  omega

theorem capK_le : ∀ I : Instance, capK I ≤ Problem.size I + 1 := by
  intro I
  have h1 : capK I ≤ totalAtoms I.query := min_le_right _ _
  have h2 := totalAtoms_bound I.query
  have h3 : I.query.size ≤ Problem.size I := by unfold Problem.size; omega
  omega

end Bound

end Spec

/-- **Corollary 5.4**: testing whether a UCRPQ is equivalent to a UCRPQ of at most `k` atoms
is EXPSPACE-complete, on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.EXPSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)
