import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# The minimization problem for CRPQs as a problem on finite structures

An instance `(A, γ, k)` of the minimization problem for CRPQs (`Problem.Instance`) is
represented by a finite structure over the vocabulary `Spec.L`:

* the letters of the alphabet are elements marked `letter`;
* the output tuple of `γ` is a set of elements marked `pos` (one per entry of the tuple),
  linearly ordered by `posLt`, each pointing by `posVar` to the element of its variable;
* each atom of `γ` is an element marked `atom`, pointing by `src` and `tgt` to the elements
  of its two variables;
* the variables of `γ` are the elements pointed to by `posVar`, `src` and `tgt`;
* the NFA of an atom `e` has its states among the elements `s` with `stateOf s e`; each
  entry of its list of initial (resp. final) states is an element `x` with `initOf x e`
  (resp. `finalOf x e`), pointing to its state by `initState` (resp. `finalState`); each
  entry of its list of transitions is an element `t` with `transOf t e`, pointing to its
  source state, letter and target state by `transSrc`, `transLetter` and `transTgt`;
* the bound `k`, capped at the number of atoms of `γ`, is the number of elements marked
  `bound`.

The encoder adds `Problem.size` unmarked padding elements. `Spec.NOTES.md` documents the
choices.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of instances of the minimization problem for CRPQs. -/
fo_language crpqMin with cm where
  /-- `letter x`: `x` is a letter of the alphabet. -/
  letter : 1
  /-- `pos p`: `p` is a position of the output tuple. -/
  pos : 1
  /-- `posLt p q`: position `p` comes before position `q` in the output tuple. -/
  posLt : 2
  /-- `posVar p x`: the variable at position `p` of the output tuple is `x`. -/
  posVar : 2
  /-- `atom e`: `e` is an atom of the query. -/
  atom : 1
  /-- `src e x`: the source variable of atom `e` is `x`. -/
  src : 2
  /-- `tgt e x`: the target variable of atom `e` is `x`. -/
  tgt : 2
  /-- `stateOf s e`: `s` is a state of the NFA of atom `e`. -/
  stateOf : 2
  /-- `initOf x e`: `x` is an entry of the list of initial states of the NFA of atom `e`. -/
  initOf : 2
  /-- `initState x s`: the initial-state entry `x` designates the state `s`. -/
  initState : 2
  /-- `finalOf x e`: `x` is an entry of the list of final states of the NFA of atom `e`. -/
  finalOf : 2
  /-- `finalState x s`: the final-state entry `x` designates the state `s`. -/
  finalState : 2
  /-- `transOf t e`: `t` is an entry of the list of transitions of the NFA of atom `e`. -/
  transOf : 2
  /-- `transSrc t s`: the transition `t` leaves the state `s`. -/
  transSrc : 2
  /-- `transLetter t l`: the transition `t` reads the letter `l`. -/
  transLetter : 2
  /-- `transTgt t s`: the transition `t` enters the state `s`. -/
  transTgt : 2
  /-- `bound x`: `x` is one of the elements whose number is the bound `k`. -/
  bound : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem. -/
abbrev L : Language := Language.crpqMin

fo_predicates Language.crpqMin cm

/-! ### Relabelling letters in concrete queries and databases -/

section Concrete

open Problem

/-- The NFA `M` with every letter `a` of its transitions replaced by `π a`. -/
def relabelNFA (π : ℕ → ℕ) (M : NFA) : NFA :=
  { M with trans := M.trans.map fun t => (t.1, π t.2.1, t.2.2) }

/-- The CRPQ `γ` with every letter `a` of its NFAs replaced by `π a`. -/
def relabelCRPQ (π : ℕ → ℕ) (γ : CRPQ) : CRPQ :=
  { γ with atoms := γ.atoms.map fun at_ => { at_ with lang := relabelNFA π at_.lang } }

/-- The graph database over `{0, …, n - 1}` with the nodes of `G` and an edge `x —a→ y`
whenever `a < n` and `G` has the edge `x —π a→ y`. -/
@[reducible] def pullDB (π : ℕ → ℕ) (n : ℕ) {n' : ℕ} (G : GraphDB n') : GraphDB n where
  V := G.V
  fin := G.fin
  E x a y := a < n ∧ G.E x (π a) y
  label_lt _ _ _ h := h.1

theorem path_pullDB (π : ℕ → ℕ) (n : ℕ) {n' : ℕ} (G : GraphDB n') :
    ∀ (w : List ℕ) (x y : G.V),
      (pullDB π n G).Path x w y ↔ (∀ a ∈ w, a < n) ∧ G.Path x (w.map π) y
  | [], x, y => by simp [GraphDB.Path, pullDB]
  | a :: w, x, y => by
    simp only [GraphDB.Path, List.map_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨t, ⟨ha, he⟩, hp⟩
      obtain ⟨hw, hp'⟩ := (path_pullDB π n G w t y).mp hp
      exact ⟨⟨ha, hw⟩, t, he, hp'⟩
    · rintro ⟨⟨ha, hw⟩, t, he, hp⟩
      exact ⟨t, ⟨ha, he⟩, (path_pullDB π n G w t y).mpr ⟨hw, hp⟩⟩

theorem run_relabelNFA (π : ℕ → ℕ) (M : NFA) :
    ∀ (w' : List ℕ) (p q : ℕ),
      (relabelNFA π M).Run p w' q ↔ ∃ w : List ℕ, w.map π = w' ∧ M.Run p w q
  | [], p, q => by simp [NFA.Run]
  | b :: w', p, q => by
    simp only [NFA.Run, relabelNFA, List.mem_map]
    constructor
    · rintro ⟨r, ⟨⟨p0, a, r0⟩, ht, he⟩, hr⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨w, rfl, hw⟩ := (run_relabelNFA π M w' r0 q).mp hr
      exact ⟨a :: w, rfl, r0, ht, hw⟩
    · rintro ⟨w, hw, hrun⟩
      cases w with
      | nil => cases hw
      | cons a w =>
        simp only [List.map_cons, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨r, ht, hr⟩ := hrun
        exact ⟨r, ⟨(p, a, r), ht, rfl⟩, (run_relabelNFA π M _ r q).mpr ⟨w, rfl, hr⟩⟩

theorem run_letters {n : ℕ} {M : NFA} (hM : M.WellFormed n) :
    ∀ (w : List ℕ) (p q : ℕ), M.Run p w q → ∀ a ∈ w, a < n
  | [], _, _, _ => by simp
  | a :: w, p, q, ⟨r, ht, hr⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨(hM.2.2 _ ht).2.1, run_letters hM w r q hr⟩

theorem accepts_pullDB (π : ℕ → ℕ) {n n' : ℕ} (G : GraphDB n') {M : NFA}
    (hM : M.WellFormed n) (a b : G.V) :
    (∃ w, M.Accepts w ∧ (pullDB π n G).Path a w b) ↔
      ∃ w, (relabelNFA π M).Accepts w ∧ G.Path a w b := by
  constructor
  · rintro ⟨w, ⟨p, hp, q, hq, hr⟩, hpath⟩
    obtain ⟨-, hpath⟩ := (path_pullDB π n G w a b).mp hpath
    exact ⟨w.map π, ⟨p, hp, q, hq, (run_relabelNFA π M _ p q).mpr ⟨w, rfl, hr⟩⟩, hpath⟩
  · rintro ⟨w', ⟨p, hp, q, hq, hr⟩, hpath⟩
    obtain ⟨w, rfl, hr'⟩ := (run_relabelNFA π M _ p q).mp hr
    exact ⟨w, ⟨p, hp, q, hq, hr'⟩,
      (path_pullDB π n G w a b).mpr ⟨run_letters hM w p q hr', hpath⟩⟩

theorem satisfies_pullDB (π : ℕ → ℕ) {n n' : ℕ} (G : GraphDB n') {δ : CRPQ}
    (hδ : δ.WellFormed n) (u : List G.V) :
    CRPQ.Satisfies (pullDB π n G) δ u ↔ CRPQ.Satisfies G (relabelCRPQ π δ) u := by
  unfold CRPQ.Satisfies
  refine exists_congr fun f => and_congr Iff.rfl ?_
  simp only [relabelCRPQ, List.forall_mem_map]
  refine forall₂_congr fun at_ hat => ?_
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact accepts_pullDB π G (hδ at_ hat) a b

theorem relabelCRPQ_wellFormed {n : ℕ} (π : ℕ → ℕ) (hπ : ∀ a < n, π a < n) {δ : CRPQ}
    (hδ : δ.WellFormed n) : (relabelCRPQ π δ).WellFormed n := by
  intro at_ hat
  simp only [relabelCRPQ, List.mem_map] at hat
  obtain ⟨at0, h0, rfl⟩ := hat
  obtain ⟨h1, h2, h3⟩ := hδ at0 h0
  refine ⟨h1, h2, fun t ht => ?_⟩
  simp only [relabelNFA, List.mem_map] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  obtain ⟨g1, g2, g3⟩ := h3 t0 ht0
  exact ⟨g1, hπ _ g2, g3⟩

theorem containedIn_refl (n : ℕ) (γ : CRPQ) : CRPQ.ContainedIn n γ γ :=
  ⟨rfl, fun _ _ h => h⟩

/-- Capping the bound at the number of atoms of the query does not change the answer. -/
theorem isYes_cap (n : ℕ) (γ : CRPQ) (k : ℕ) :
    IsYes ⟨n, γ, k⟩ ↔ IsYes ⟨n, γ, min k γ.numAtoms⟩ := by
  constructor
  · rintro ⟨hwf, δ, hδ, hk, he⟩
    rcases le_total k γ.numAtoms with h | h
    · rw [min_eq_left h]
      exact ⟨hwf, δ, hδ, hk, he⟩
    · rw [min_eq_right h]
      exact ⟨hwf, γ, hwf, le_rfl, containedIn_refl n γ, containedIn_refl n γ⟩
  · rintro ⟨hwf, δ, hδ, hk, he⟩
    exact ⟨hwf, δ, hδ, hk.trans (min_le_left _ _), he⟩

end Concrete

/-! ### Reading a structure as a query -/

section Semantics

variable {A : Type} [L.Structure A]

/-- `StepA e s l r`: in the NFA of atom `e`, a transition leads from `s` to the state `r`
reading the letter `l`. -/
def StepA (e s l r : A) : Prop :=
  CMStateOf r e ∧ CMLetter l ∧
    ∃ t, CMTransOf t e ∧ CMTransSrc t s ∧ CMTransLetter t l ∧ CMTransTgt t r

/-- `RunA e s w s'`: in the NFA of atom `e`, a run leads from `s` to `s'` reading the
word `w` of letter elements. -/
def RunA (e : A) : A → List A → A → Prop
  | s, [], s' => s = s'
  | s, l :: w, s' => ∃ r, StepA e s l r ∧ RunA e r w s'

/-- `AccA e w`: the NFA of atom `e` accepts the word `w` of letter elements. -/
def AccA (e : A) (w : List A) : Prop :=
  ∃ s s', CMStateOf s e ∧ (∃ x, CMInitOf x e ∧ CMInitState x s) ∧
    CMStateOf s' e ∧ (∃ x, CMFinalOf x e ∧ CMFinalState x s') ∧ RunA e s w s'

/-- The query presented by the structure is satisfied by the tuple `u` on the graph
database `G`, letters being named by `name`. -/
def SatA (name : A → ℕ) {n : ℕ} (G : Problem.GraphDB n) (u : List G.V) : Prop :=
  ∃ g : A → Option G.V,
    (∃ ps : List A, ps.Nodup ∧ (∀ x, CMPos x ↔ x ∈ ps) ∧ ps.Pairwise CMPosLt ∧
      List.Forall₂ (fun p v => ∀ x, CMPosVar p x → g x = some v) ps u) ∧
    ∀ e, CMAtom e → ∃ x y, CMSrc e x ∧ CMTgt e y ∧ ∃ a b, g x = some a ∧ g y = some b ∧
      ∃ w, AccA e w ∧ G.Path a (w.map name) b

theorem runA_letters (e : A) : ∀ (w : List A) (s s' : A), RunA e s w s' → ∀ l ∈ w, CMLetter l
  | [], _, _, _ => by simp
  | l :: w, s, s', ⟨r, ⟨_, hl, _⟩, hr⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hl, runA_letters e w r s' hr⟩

theorem accA_letters {e : A} {w : List A} (h : AccA e w) : ∀ l ∈ w, CMLetter l := by
  obtain ⟨s, s', -, -, -, -, hr⟩ := h
  exact runA_letters e w s s' hr

theorem satA_congr {name name' : A → ℕ} (h : ∀ l, CMLetter l → name l = name' l) {n : ℕ}
    (G : Problem.GraphDB n) (u : List G.V) : SatA name G u ↔ SatA name' G u := by
  have hw : ∀ e (w : List A), AccA e w → w.map name = w.map name' := fun e w hw =>
    List.map_congr_left fun l hl => h l (accA_letters hw l hl)
  unfold SatA
  refine exists_congr fun g => and_congr Iff.rfl ?_
  refine forall₂_congr fun e _ => ?_
  refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun ⟨w, hw', hp⟩ => ⟨w, hw', hw e w hw' ▸ hp⟩,
    fun ⟨w, hw', hp⟩ => ⟨w, hw', (hw e w hw').symm ▸ hp⟩⟩

theorem satA_pullDB (name : A → ℕ) (π : ℕ → ℕ) {n n' : ℕ} (G : Problem.GraphDB n')
    (hname : ∀ l, CMLetter l → name l < n) (u : List G.V) :
    SatA name (pullDB π n G) u ↔ SatA (π ∘ name) G u := by
  unfold SatA
  refine exists_congr fun g => and_congr Iff.rfl ?_
  refine forall₂_congr fun e _ => ?_
  refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine exists_congr fun w => ?_
  constructor
  · rintro ⟨hw, hp⟩
    refine ⟨hw, ?_⟩
    have := ((path_pullDB π n G _ a b).mp hp).2
    rwa [List.map_map] at this
  · rintro ⟨hw, hp⟩
    refine ⟨hw, (path_pullDB π n G _ a b).mpr ⟨?_, by rwa [List.map_map]⟩⟩
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact hname l (accA_letters hw l hl)

/-- The variable `v` occurs in the query `γ`, in its output tuple or in one of its atoms. -/
def Occ (γ : Problem.CRPQ) (v : ℕ) : Prop :=
  v ∈ γ.outputs ∨ ∃ at_ ∈ γ.atoms, v = at_.src ∨ v = at_.tgt

/-- A reading of the structure `A` as the concrete instance `I`: an identification of the
letters, positions, atoms and states of `I` with elements of `A`, and of the variables of
`I` with elements of `A` (distinct variables with distinct elements), under which the
relations of `A` are those of `I`. The query of `I` is required to be well-formed, and the
bound of `I` is the number of elements marked `bound`. -/
structure Reading (A : Type) [L.Structure A] (I : Problem.Instance) where
  /-- The element of each letter. -/
  letterOf : Fin I.numLetters → A
  letterOf_inj : Function.Injective letterOf
  letter_iff : ∀ x, CMLetter x ↔ ∃ a, letterOf a = x
  bound_card : Nat.card {x : A // CMBound x} = I.k
  /-- The element of each variable. -/
  varOf : ℕ → A
  varOf_inj : ∀ v w, Occ I.query v → Occ I.query w → varOf v = varOf w → v = w
  /-- The element of each position of the output tuple. -/
  posOf : Fin I.query.outputs.length → A
  posOf_inj : Function.Injective posOf
  pos_iff : ∀ x, CMPos x ↔ ∃ i, posOf i = x
  posOf_lt : ∀ i j, CMPosLt (posOf i) (posOf j) ↔ i < j
  posOf_var : ∀ i x, CMPosVar (posOf i) x ↔ x = varOf I.query.outputs[i]
  /-- The element of each atom. -/
  atomOf : Fin I.query.atoms.length → A
  atomOf_inj : Function.Injective atomOf
  atom_iff : ∀ x, CMAtom x ↔ ∃ j, atomOf j = x
  atomOf_src : ∀ j x, CMSrc (atomOf j) x ↔ x = varOf I.query.atoms[j].src
  atomOf_tgt : ∀ j x, CMTgt (atomOf j) x ↔ x = varOf I.query.atoms[j].tgt
  /-- The element of each state of the NFA of each atom. -/
  stOf : (j : Fin I.query.atoms.length) → Fin I.query.atoms[j].lang.numStates → A
  stOf_inj : ∀ j, Function.Injective (stOf j)
  state_iff : ∀ j x, CMStateOf x (atomOf j) ↔ ∃ p, stOf j p = x
  init_iff : ∀ j p, (∃ x, CMInitOf x (atomOf j) ∧ CMInitState x (stOf j p)) ↔
    p.val ∈ I.query.atoms[j].lang.initial
  final_iff : ∀ j p, (∃ x, CMFinalOf x (atomOf j) ∧ CMFinalState x (stOf j p)) ↔
    p.val ∈ I.query.atoms[j].lang.final
  trans_iff : ∀ j p (a : Fin I.numLetters) q,
    (∃ t, CMTransOf t (atomOf j) ∧ CMTransSrc t (stOf j p) ∧ CMTransLetter t (letterOf a) ∧
      CMTransTgt t (stOf j q)) ↔ (p.val, a.val, q.val) ∈ I.query.atoms[j].lang.trans
  wf : I.query.WellFormed I.numLetters


namespace Reading

variable {I : Problem.Instance} (R : Reading A I)

open Classical in
/-- The name of a letter element: the letter it is the element of. -/
noncomputable def name (x : A) : ℕ :=
  if h : ∃ a, R.letterOf a = x then (Classical.choose h).val else 0

theorem name_letterOf (a : Fin I.numLetters) : R.name (R.letterOf a) = a.val := by
  have h : ∃ b, R.letterOf b = R.letterOf a := ⟨a, rfl⟩
  simp only [name, h, ↓reduceDIte]
  exact congrArg Fin.val (R.letterOf_inj (Classical.choose_spec h))

theorem name_lt (x : A) (hx : CMLetter x) : R.name x < I.numLetters := by
  obtain ⟨a, rfl⟩ := (R.letter_iff x).mp hx
  rw [R.name_letterOf]
  exact a.isLt

theorem lang_wf (R : Reading A I) (j : Fin I.query.atoms.length) :
    I.query.atoms[j].lang.WellFormed I.numLetters :=
  R.wf _ (List.getElem_mem _)

theorem run_iff (j : Fin I.query.atoms.length) :
    ∀ (word : List ℕ) (p q : Fin I.query.atoms[j].lang.numStates),
      I.query.atoms[j].lang.Run p word q ↔
        ∃ w : List A, w.map R.name = word ∧ RunA (R.atomOf j) (R.stOf j p) w (R.stOf j q)
  | [], p, q => by
    simp only [Problem.NFA.Run, List.map_eq_nil_iff, exists_eq_left, RunA]
    exact ⟨fun h => congrArg _ (Fin.ext h), fun h => congrArg Fin.val (R.stOf_inj j h)⟩
  | a :: word, p, q => by
    constructor
    · rintro ⟨r, ht, hr⟩
      obtain ⟨-, h2, h3⟩ := (R.lang_wf j).2.2 _ ht
      obtain ⟨w, hw, hrun⟩ := (run_iff j word ⟨r, h3⟩ q).mp hr
      refine ⟨R.letterOf ⟨a, h2⟩ :: w, by simp [R.name_letterOf, hw], R.stOf j ⟨r, h3⟩,
        ⟨(R.state_iff j _).mpr ⟨_, rfl⟩, (R.letter_iff _).mpr ⟨_, rfl⟩, ?_⟩, hrun⟩
      exact (R.trans_iff j p ⟨a, h2⟩ ⟨r, h3⟩).mpr ht
    · rintro ⟨w, hw, hrun⟩
      cases w with
      | nil => cases hw
      | cons l w =>
        simp only [List.map_cons, List.cons.injEq] at hw
        obtain ⟨rfl, hw⟩ := hw
        obtain ⟨r, ⟨hrs, hl, ht⟩, hr⟩ := hrun
        obtain ⟨r', rfl⟩ := (R.state_iff j r).mp hrs
        obtain ⟨b, rfl⟩ := (R.letter_iff l).mp hl
        refine ⟨r'.val, ?_, (run_iff j word r' q).mpr ⟨w, hw, hr⟩⟩
        rw [R.name_letterOf]
        exact (R.trans_iff j p b r').mp ht

theorem accepts_iff (j : Fin I.query.atoms.length) (word : List ℕ) :
    I.query.atoms[j].lang.Accepts word ↔
      ∃ w : List A, w.map R.name = word ∧ AccA (R.atomOf j) w := by
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    have hp' := (R.lang_wf j).1 p hp
    have hq' := (R.lang_wf j).2.1 q hq
    obtain ⟨w, hw, hrun⟩ := (R.run_iff j word ⟨p, hp'⟩ ⟨q, hq'⟩).mp hr
    exact ⟨w, hw, R.stOf j ⟨p, hp'⟩, R.stOf j ⟨q, hq'⟩, (R.state_iff j _).mpr ⟨_, rfl⟩,
      (R.init_iff j ⟨p, hp'⟩).mpr hp, (R.state_iff j _).mpr ⟨_, rfl⟩,
      (R.final_iff j ⟨q, hq'⟩).mpr hq, hrun⟩
  · rintro ⟨w, hw, s, s', hs, hi, hs', hf, hrun⟩
    obtain ⟨p, rfl⟩ := (R.state_iff j s).mp hs
    obtain ⟨q, rfl⟩ := (R.state_iff j s').mp hs'
    exact ⟨p, (R.init_iff j p).mp hi, q, (R.final_iff j q).mp hf,
      (R.run_iff j word p q).mpr ⟨w, hw, hrun⟩⟩

end Reading

/-- Two lists ordered by a relation that is asymmetric on their elements, and with the same
elements and no repetition, are equal. -/
theorem eq_of_perm_of_pairwise {α : Type} {r : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise r → l₂.Pairwise r →
      (∀ a ∈ l₁, ∀ b ∈ l₁, r a b → ¬ r b a) → l₁ = l₂
  | [], l₂, hp, _, _, _ => (List.Perm.nil_eq hp)
  | a :: t₁, [], hp, _, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, h₁, h₂, has => by
    by_cases hab : a = b
    · subst hab
      have ht := hp.cons_inv
      rw [eq_of_perm_of_pairwise ht (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
        (fun x hx y hy => has x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
    · exfalso
      have ha2 : a ∈ t₂ := by
        have := hp.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hab
        · exact h
      have hb1 : b ∈ t₁ := by
        have := hp.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h.symm hab
        · exact h
      have hba : r b a := (List.pairwise_cons.mp h₂).1 a ha2
      have hab' : r a b := (List.pairwise_cons.mp h₁).1 b hb1
      exact has a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb1) hab' hba

namespace Reading

variable {I : Problem.Instance} (R : Reading A I)

theorem ofFn_posOf_eq {ps : List A} (hnd : ps.Nodup) (hmem : ∀ x, CMPos x ↔ x ∈ ps)
    (hpw : ps.Pairwise CMPosLt) : ps = List.ofFn R.posOf := by
  have hnd' : (List.ofFn R.posOf).Nodup := List.nodup_ofFn.mpr R.posOf_inj
  have hmem' : ∀ x, x ∈ ps ↔ x ∈ List.ofFn R.posOf := fun x => by
    rw [← hmem, R.pos_iff, List.mem_ofFn]
  refine eq_of_perm_of_pairwise ((List.perm_ext_iff_of_nodup hnd hnd').mpr hmem') hpw
    (List.pairwise_ofFn.mpr fun i j hij => (R.posOf_lt i j).mpr hij) ?_
  intro a ha b hb hab hba
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((hmem' a).mp ha)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ((hmem' b).mp hb)
  exact lt_asymm ((R.posOf_lt i j).mp hab) ((R.posOf_lt j i).mp hba)

theorem forall₂_ofFn_posOf {V : Type} (P : A → V → Prop) (u : List V) :
    List.Forall₂ P (List.ofFn R.posOf) u ↔
      ∃ h : I.query.outputs.length = u.length, ∀ i, P (R.posOf i) (u[i.val]'(h ▸ i.isLt)) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn]
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨h, fun i => hi i.val i.isLt (h ▸ i.isLt)⟩
  · rintro ⟨h, hi⟩
    exact ⟨h, fun i h₁ _ => hi ⟨i, h₁⟩⟩

theorem forall₂_outputs' {V : Type} (f : ℕ → Option V) (u : List V) :
    List.Forall₂ (fun z v => f z = some v) I.query.outputs u ↔
      ∃ h : I.query.outputs.length = u.length,
        ∀ i : Fin I.query.outputs.length, f I.query.outputs[i] = some (u[i.val]'(h ▸ i.isLt)) := by
  rw [List.forall₂_iff_get]
  simp only [List.get_eq_getElem, Fin.getElem_fin]
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨h, fun i => hi i.val i.isLt (h ▸ i.isLt)⟩
  · rintro ⟨h, hi⟩
    exact ⟨h, fun i h₁ _ => hi ⟨i, h₁⟩⟩

/-- Under a reading, the concrete query is satisfied exactly where the query presented by
the structure is. -/
theorem satisfies_iff {n : ℕ} (G : Problem.GraphDB n) (u : List G.V) :
    I.query.Satisfies G u ↔ SatA R.name G u := by
  classical
  constructor
  · rintro ⟨f, hout, hat⟩
    let g : A → Option G.V := fun x =>
      if h : ∃ v, Occ I.query v ∧ R.varOf v = x then f (Classical.choose h) else none
    have hg : ∀ v, Occ I.query v → g (R.varOf v) = f v := by
      intro v hv
      have h : ∃ w, Occ I.query w ∧ R.varOf w = R.varOf v := ⟨v, hv, rfl⟩
      simp only [g, h, ↓reduceDIte]
      have hs := Classical.choose_spec h
      rw [R.varOf_inj _ _ hs.1 hv hs.2]
    refine ⟨g, ⟨List.ofFn R.posOf, List.nodup_ofFn.mpr R.posOf_inj,
      fun x => by rw [R.pos_iff, List.mem_ofFn],
      List.pairwise_ofFn.mpr fun i j hij => (R.posOf_lt i j).mpr hij, ?_⟩, ?_⟩
    · obtain ⟨h, hi⟩ := (forall₂_outputs' (I := I) f u).mp hout
      refine (R.forall₂_ofFn_posOf _ u).mpr ⟨h, fun i x hx => ?_⟩
      rw [(R.posOf_var i x).mp hx, hg I.query.outputs[i] (Or.inl (List.getElem_mem _))]
      exact hi i
    · intro e he
      obtain ⟨j, rfl⟩ := (R.atom_iff e).mp he
      obtain ⟨a, b, hfa, hfb, word, hacc, hpath⟩ := hat I.query.atoms[j] (List.getElem_mem _)
      obtain ⟨w, rfl, hw⟩ := (R.accepts_iff j word).mp hacc
      refine ⟨R.varOf I.query.atoms[j].src, R.varOf I.query.atoms[j].tgt,
        (R.atomOf_src j _).mpr rfl, (R.atomOf_tgt j _).mpr rfl, a, b, ?_, ?_, w, hw, hpath⟩
      · rw [hg I.query.atoms[j].src (Or.inr ⟨_, List.getElem_mem j.isLt, Or.inl rfl⟩)]
        exact hfa
      · rw [hg I.query.atoms[j].tgt (Or.inr ⟨_, List.getElem_mem j.isLt, Or.inr rfl⟩)]
        exact hfb
  · rintro ⟨g, ⟨ps, hnd, hmem, hpw, hf2⟩, hat⟩
    refine ⟨fun v => g (R.varOf v), ?_, ?_⟩
    · rw [R.ofFn_posOf_eq hnd hmem hpw] at hf2
      obtain ⟨h, hi⟩ := (R.forall₂_ofFn_posOf _ u).mp hf2
      exact (forall₂_outputs' (I := I) _ u).mpr ⟨h, fun i => hi i _ ((R.posOf_var i _).mpr rfl)⟩
    · intro at_ hat_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hat_
      obtain ⟨x, y, hx, hy, a, b, hga, hgb, w, hw, hpath⟩ :=
        hat (R.atomOf ⟨i, hi⟩) ((R.atom_iff _).mpr ⟨_, rfl⟩)
      rw [(R.atomOf_src _ x).mp hx] at hga
      rw [(R.atomOf_tgt _ y).mp hy] at hgb
      exact ⟨a, b, hga, hgb, w.map R.name, (R.accepts_iff ⟨i, hi⟩ _).mpr ⟨w, rfl, hw⟩, hpath⟩

end Reading

omit [L.Structure A] in
theorem card_of_enum {P : A → Prop} {n : ℕ} (f : Fin n → A) (hf : Function.Injective f)
    (hP : ∀ x, P x ↔ ∃ i, f i = x) : Nat.card {x // P x} = n := by
  have e : Fin n ≃ {x // P x} :=
    Equiv.ofBijective (fun i => ⟨f i, (hP _).mpr ⟨i, rfl⟩⟩)
      ⟨fun i j h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ =>
        let ⟨i, hi⟩ := (hP x).mp hx; ⟨i, Subtype.ext hi⟩⟩
  rw [← Nat.card_congr e, Nat.card_fin]

/-- Two readings of the same structure give instances with the same answer. -/
theorem Reading.isYes_of {I J : Problem.Instance} (RI : Reading A I) (RJ : Reading A J)
    (h : Problem.IsYes I) : Problem.IsYes J := by
  obtain ⟨nI, γI, kI⟩ := I
  obtain ⟨nJ, γJ, kJ⟩ := J
  have hn : nI = nJ :=
    (card_of_enum _ RI.letterOf_inj RI.letter_iff).symm.trans
      (card_of_enum _ RJ.letterOf_inj RJ.letter_iff)
  have hk : kI = kJ := RI.bound_card.symm.trans RJ.bound_card
  have hm : γI.outputs.length = γJ.outputs.length :=
    (card_of_enum _ RI.posOf_inj RI.pos_iff).symm.trans (card_of_enum _ RJ.posOf_inj RJ.pos_iff)
  have hna : γI.atoms.length = γJ.atoms.length :=
    (card_of_enum _ RI.atomOf_inj RI.atom_iff).symm.trans
      (card_of_enum _ RJ.atomOf_inj RJ.atom_iff)
  subst hn hk
  let π : ℕ → ℕ := fun a => if h : a < nI then RJ.name (RI.letterOf ⟨a, h⟩) else a
  have hπ : ∀ l, CMLetter l → RJ.name l = π (RI.name l) := by
    intro l hl
    obtain ⟨a, rfl⟩ := (RI.letter_iff l).mp hl
    simp only [π, RI.name_letterOf, a.isLt, ↓reduceDIte]
  have hπlt : ∀ a < nI, π a < nI := by
    intro a ha
    simp only [π, ha, ↓reduceDIte]
    exact RJ.name_lt _ ((RI.letter_iff _).mpr ⟨_, rfl⟩)
  obtain ⟨-, δ, hδ, hkδ, ⟨hlen, hc1⟩, ⟨-, hc2⟩⟩ := h
  have key : ∀ (G : Problem.GraphDB nI) (u : List G.V),
      γJ.Satisfies G u ↔ (relabelCRPQ π δ).Satisfies G u := by
    intro G u
    exact (RJ.satisfies_iff G u).trans ((satA_congr (name' := π ∘ RI.name) hπ G u).trans
      ((satA_pullDB RI.name π G RI.name_lt u).symm.trans
        ((RI.satisfies_iff (pullDB π nI G) u).symm.trans
          ((⟨hc1 _ _, hc2 _ _⟩ : _ ↔ _).trans (satisfies_pullDB π G hδ u)))))
  have hlen' : γJ.outputs.length = (relabelCRPQ π δ).outputs.length := hm.symm.trans hlen
  refine ⟨RJ.wf, relabelCRPQ π δ, relabelCRPQ_wellFormed π hπlt hδ, ?_,
    ⟨hlen', fun G u hu => (key G u).mp hu⟩, ⟨hlen'.symm, fun G u hu => (key G u).mpr hu⟩⟩
  simpa [Problem.CRPQ.numAtoms, relabelCRPQ] using hkδ

section Transport

variable {B : Type} [L.Structure B] (φ : A ≃[L] B)

theorem rel1_map {r : L.Relations 1} (x : A) : RelMap r ![φ x] ↔ RelMap r ![x] := by
  have h := φ.map_rel r ![x]
  rwa [show (φ ∘ ![x]) = ![φ x] from by ext i; fin_cases i; rfl] at h

theorem rel2_map {r : L.Relations 2} (x y : A) : RelMap r ![φ x, φ y] ↔ RelMap r ![x, y] := by
  have h := φ.map_rel r ![x, y]
  rwa [show (φ ∘ ![x, y]) = ![φ x, φ y] from by ext i; fin_cases i <;> rfl] at h

/-- A reading transported along an isomorphism. -/
def Reading.map {I : Problem.Instance} (R : Reading A I) : Reading B I where
  letterOf a := φ (R.letterOf a)
  letterOf_inj a b h := R.letterOf_inj (φ.injective h)
  letter_iff y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel1_map φ x).trans (R.letter_iff x)
  bound_card := by
    rw [← R.bound_card]
    exact Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv fun x => (rel1_map φ x).symm).symm
  varOf v := φ (R.varOf v)
  varOf_inj v w hv hw h := R.varOf_inj v w hv hw (φ.injective h)
  posOf i := φ (R.posOf i)
  posOf_inj i j h := R.posOf_inj (φ.injective h)
  pos_iff y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel1_map φ x).trans (R.pos_iff x)
  posOf_lt i j := (rel2_map φ _ _).trans (R.posOf_lt i j)
  posOf_var i y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel2_map φ _ _).trans (R.posOf_var i x)
  atomOf j := φ (R.atomOf j)
  atomOf_inj i j h := R.atomOf_inj (φ.injective h)
  atom_iff y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel1_map φ x).trans (R.atom_iff x)
  atomOf_src j y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel2_map φ _ _).trans (R.atomOf_src j x)
  atomOf_tgt j y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel2_map φ _ _).trans (R.atomOf_tgt j x)
  stOf j p := φ (R.stOf j p)
  stOf_inj j p q h := R.stOf_inj j (φ.injective h)
  state_iff j y := by
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [φ.injective.eq_iff]
    exact (rel2_map φ _ _).trans (R.state_iff j x)
  init_iff j p := by
    rw [← R.init_iff j p, φ.surjective.exists]
    exact exists_congr fun x => and_congr (rel2_map φ _ _) (rel2_map φ _ _)
  final_iff j p := by
    rw [← R.final_iff j p, φ.surjective.exists]
    exact exists_congr fun x => and_congr (rel2_map φ _ _) (rel2_map φ _ _)
  trans_iff j p a q := by
    rw [← R.trans_iff j p a q, φ.surjective.exists]
    exact exists_congr fun x => and_congr (rel2_map φ _ _)
      (and_congr (rel2_map φ _ _) (and_congr (rel2_map φ _ _) (rel2_map φ _ _)))
  wf := R.wf

end Transport

end Semantics

/-- **The problem on structures.** A structure is a yes-instance when it has a reading as a
concrete instance (`Spec.Reading`) that is a yes-instance of the minimization problem for
CRPQs. All readings of a structure give the same answer (`Spec.Reading.isYes_of`). -/
def problem : DecisionProblem L where
  Holds A _ := ∃ I, Nonempty (Reading A I) ∧ Problem.IsYes I
  iso_invariant φ :=
    ⟨fun ⟨I, ⟨R⟩, h⟩ => ⟨I, ⟨R.map φ⟩, h⟩, fun ⟨I, ⟨R⟩, h⟩ => ⟨I, ⟨R.map φ.symm⟩, h⟩⟩

theorem problem_iff_of_reading {A : Type} [L.Structure A] {I : Problem.Instance}
    (R : Reading A I) : problem A ↔ Problem.IsYes I :=
  ⟨fun ⟨_, ⟨R'⟩, h⟩ => R'.isYes_of R h, fun h => ⟨I, ⟨R⟩, h⟩⟩


/-! ### Well-formedness -/

/-- The well-formedness conditions: the positions are strictly and totally ordered by
`posLt`; each position has exactly one variable, each atom exactly one source and exactly
one target; each entry of a list of initial or final states designates a state of its NFA;
each transition has a source state and a target state in its NFA and reads a letter. -/
def WFProp (A : Type) [L.Structure A] : Prop :=
  (∀ p : A, CMPos p → ¬ CMPosLt p p) ∧
  (∀ p q r : A, CMPos p → CMPos q → CMPos r → CMPosLt p q → CMPosLt q r → CMPosLt p r) ∧
  (∀ p q : A, CMPos p → CMPos q → p = q ∨ CMPosLt p q ∨ CMPosLt q p) ∧
  (∀ p : A, CMPos p → ∃ x, CMPosVar p x ∧ ∀ y, CMPosVar p y → y = x) ∧
  (∀ e : A, CMAtom e → ∃ x, CMSrc e x ∧ ∀ y, CMSrc e y → y = x) ∧
  (∀ e : A, CMAtom e → ∃ x, CMTgt e x ∧ ∀ y, CMTgt e y → y = x) ∧
  (∀ x e : A, CMInitOf x e → ∃ s, CMInitState x s ∧ CMStateOf s e) ∧
  (∀ x e : A, CMFinalOf x e → ∃ s, CMFinalState x s ∧ CMStateOf s e) ∧
  (∀ t e : A, CMTransOf t e → (∃ s, CMTransSrc t s ∧ CMStateOf s e) ∧
    (∃ l, CMTransLetter t l ∧ CMLetter l) ∧ (∃ s, CMTransTgt t s ∧ CMStateOf s e))

/-- The well-formedness conditions `Spec.WFProp`, as a first-order sentence. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ p, cmPos(p) → ¬ cmPosLt(p, p)) ∧
    (∀ p, ∀ q, ∀ r, cmPos(p) → cmPos(q) → cmPos(r) → cmPosLt(p, q) → cmPosLt(q, r) →
      cmPosLt(p, r)) ∧
    (∀ p, ∀ q, cmPos(p) → cmPos(q) → p ≐ q ∨ cmPosLt(p, q) ∨ cmPosLt(q, p)) ∧
    (∀ p, cmPos(p) → ∃ x, cmPosVar(p, x) ∧ ∀ y, cmPosVar(p, y) → y ≐ x) ∧
    (∀ e, cmAtom(e) → ∃ x, cmSrc(e, x) ∧ ∀ y, cmSrc(e, y) → y ≐ x) ∧
    (∀ e, cmAtom(e) → ∃ x, cmTgt(e, x) ∧ ∀ y, cmTgt(e, y) → y ≐ x) ∧
    (∀ x, ∀ e, cmInitOf(x, e) → ∃ s, cmInitState(x, s) ∧ cmStateOf(s, e)) ∧
    (∀ x, ∀ e, cmFinalOf(x, e) → ∃ s, cmFinalState(x, s) ∧ cmStateOf(s, e)) ∧
    (∀ t, ∀ e, cmTransOf(t, e) → (∃ s, cmTransSrc(t, s) ∧ cmStateOf(s, e)) ∧
      (∃ l, cmTransLetter(t, l) ∧ cmLetter(l)) ∧ (∃ s, cmTransTgt(t, s) ∧ cmStateOf(s, e)))

/-- The well-formed structures: those satisfying `Spec.wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]
  rfl

theorem wellFormed_iff {A : Type} [L.Structure A] : wellFormed A ↔ WFProp A :=
  realize_wfSentence

/-! ### The encoding -/

/-- The variables of an instance, without repetition: those of the output tuple, then those
of the atoms. -/
def vars (I : Problem.Instance) : List ℕ :=
  (I.query.outputs ++ I.query.atoms.flatMap fun at_ => [at_.src, at_.tgt]).dedup

/-- The elements of the structure encoding an instance `I`: its letters, its variables, the
positions of its output tuple, its atoms, the states of the NFA of each atom, the entries of
the lists of initial states, final states and transitions of the NFA of each atom,
`min k ‖γ‖_at` bound elements, and `Problem.size I` padding elements. -/
inductive Elt (I : Problem.Instance) : Type
  | letter (a : Fin I.numLetters)
  | var (v : Fin (vars I).length)
  | pos (i : Fin I.query.outputs.length)
  | atom (j : Fin I.query.atoms.length)
  | state (j : Fin I.query.atoms.length) (p : Fin I.query.atoms[j].lang.numStates)
  | init (j : Fin I.query.atoms.length) (c : Fin I.query.atoms[j].lang.initial.length)
  | final (j : Fin I.query.atoms.length) (c : Fin I.query.atoms[j].lang.final.length)
  | trans (j : Fin I.query.atoms.length) (c : Fin I.query.atoms[j].lang.trans.length)
  | bound (c : Fin (min I.k I.query.numAtoms))
  | pad (c : Fin (Problem.size I))
  deriving DecidableEq

/-- The relations of the structure encoding an instance `I`. A variable element points to
the variable at its index in `Spec.vars I`; an entry of a list designates the state, or
the letter, written in it, when there is one. -/
def relBool (I : Problem.Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → Elt I) → Bool
  | _, .letter, x => match x 0 with
    | .letter _ => true
    | _ => false
  | _, .pos, x => match x 0 with
    | .pos _ => true
    | _ => false
  | _, .posLt, x => match x 0, x 1 with
    | .pos i, .pos i' => decide (i < i')
    | _, _ => false
  | _, .posVar, x => match x 0, x 1 with
    | .pos i, .var v => decide ((vars I)[v] = I.query.outputs[i])
    | _, _ => false
  | _, .atom, x => match x 0 with
    | .atom _ => true
    | _ => false
  | _, .src, x => match x 0, x 1 with
    | .atom j, .var v => decide ((vars I)[v] = I.query.atoms[j].src)
    | _, _ => false
  | _, .tgt, x => match x 0, x 1 with
    | .atom j, .var v => decide ((vars I)[v] = I.query.atoms[j].tgt)
    | _, _ => false
  | _, .stateOf, x => match x 0, x 1 with
    | .state j _, .atom j' => decide (j = j')
    | _, _ => false
  | _, .initOf, x => match x 0, x 1 with
    | .init j _, .atom j' => decide (j = j')
    | _, _ => false
  | _, .initState, x => match x 0, x 1 with
    | .init j c, .state j' p => decide (j = j' ∧ I.query.atoms[j].lang.initial[c] = p.val)
    | _, _ => false
  | _, .finalOf, x => match x 0, x 1 with
    | .final j _, .atom j' => decide (j = j')
    | _, _ => false
  | _, .finalState, x => match x 0, x 1 with
    | .final j c, .state j' p => decide (j = j' ∧ I.query.atoms[j].lang.final[c] = p.val)
    | _, _ => false
  | _, .transOf, x => match x 0, x 1 with
    | .trans j _, .atom j' => decide (j = j')
    | _, _ => false
  | _, .transSrc, x => match x 0, x 1 with
    | .trans j c, .state j' p => decide (j = j' ∧ I.query.atoms[j].lang.trans[c].1 = p.val)
    | _, _ => false
  | _, .transLetter, x => match x 0, x 1 with
    | .trans j c, .letter a => decide (I.query.atoms[j].lang.trans[c].2.1 = a.val)
    | _, _ => false
  | _, .transTgt, x => match x 0, x 1 with
    | .trans j c, .state j' p => decide (j = j' ∧ I.query.atoms[j].lang.trans[c].2.2 = p.val)
    | _, _ => false
  | _, .bound, x => match x 0 with
    | .bound _ => true
    | _ => false

/-- The elements of the encoding, as a sum of finite types. -/
abbrev EltSum (I : Problem.Instance) : Type :=
  Fin I.numLetters ⊕ Fin (vars I).length ⊕ Fin I.query.outputs.length ⊕
    Fin I.query.atoms.length ⊕
    (Σ j : Fin I.query.atoms.length, Fin I.query.atoms[j].lang.numStates) ⊕
    (Σ j : Fin I.query.atoms.length, Fin I.query.atoms[j].lang.initial.length) ⊕
    (Σ j : Fin I.query.atoms.length, Fin I.query.atoms[j].lang.final.length) ⊕
    (Σ j : Fin I.query.atoms.length, Fin I.query.atoms[j].lang.trans.length) ⊕
    Fin (min I.k I.query.numAtoms) ⊕ Fin (Problem.size I)

/-- The elements of the encoding are in bijection with `Spec.EltSum`. -/
def eltEquiv (I : Problem.Instance) : Elt I ≃ EltSum I where
  toFun
    | .letter a => .inl a
    | .var v => .inr (.inl v)
    | .pos i => .inr (.inr (.inl i))
    | .atom j => .inr (.inr (.inr (.inl j)))
    | .state j p => .inr (.inr (.inr (.inr (.inl ⟨j, p⟩))))
    | .init j c => .inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩)))))
    | .final j c => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩))))))
    | .trans j c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩)))))))
    | .bound c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))))
    | .pad c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c))))))))
  invFun
    | .inl a => .letter a
    | .inr (.inl v) => .var v
    | .inr (.inr (.inl i)) => .pos i
    | .inr (.inr (.inr (.inl j))) => .atom j
    | .inr (.inr (.inr (.inr (.inl ⟨j, p⟩)))) => .state j p
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩))))) => .init j c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩)))))) => .final j c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩))))))) => .trans j c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))) => .bound c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c)))))))) => .pad c
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with a | v | i | j | ⟨j, p⟩ | ⟨j, c⟩ | ⟨j, c⟩ | ⟨j, c⟩ | c | c <;> rfl

instance (I : Problem.Instance) : Fintype (Elt I) := Fintype.ofEquiv _ (eltEquiv I).symm

theorem one_le_binLen (x : ℕ) : 1 ≤ Problem.binLen x := Nat.le_add_left 1 _

theorem length_le_sum_binLen {α : Type} (l : List α) (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  have := List.length_le_sum_of_one_le (l.map f) (by simp [hf])
  simpa using this

theorem sum_fin_getElem {α : Type} (l : List α) (f : α → ℕ) :
    ∑ j : Fin l.length, f l[j] = (l.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The size of an atom, as counted in `Problem.CRPQ.size`. -/
def atomSize (at_ : Problem.Atom) : ℕ :=
  Problem.binLen at_.src + at_.lang.size + Problem.binLen at_.tgt

theorem size_eq (I : Problem.Instance) :
    Problem.size I = I.numLetters + (1 + (I.query.outputs.map Problem.binLen).sum +
      (I.query.atoms.map atomSize).sum) + Problem.binLen I.k := rfl

theorem sum_atoms_le (I : Problem.Instance) (f : Problem.Atom → ℕ)
    (hf : ∀ at_, f at_ ≤ atomSize at_) :
    ∑ j : Fin I.query.atoms.length, f I.query.atoms[j] ≤ Problem.size I := by
  rw [sum_fin_getElem]
  have h1 : (I.query.atoms.map f).sum ≤ (I.query.atoms.map atomSize).sum :=
    List.sum_le_sum fun at_ _ => hf at_
  have h2 := size_eq I
  omega

theorem card_elt (I : Problem.Instance) :
    Nat.card (Elt I) = I.numLetters + (vars I).length + I.query.outputs.length +
      I.query.atoms.length +
      ∑ j : Fin I.query.atoms.length, I.query.atoms[j].lang.numStates +
      ∑ j : Fin I.query.atoms.length, I.query.atoms[j].lang.initial.length +
      ∑ j : Fin I.query.atoms.length, I.query.atoms[j].lang.final.length +
      ∑ j : Fin I.query.atoms.length, I.query.atoms[j].lang.trans.length +
      min I.k I.query.numAtoms + Problem.size I := by
  rw [Nat.card_congr (eltEquiv I), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  ring

theorem size_bounds (I : Problem.Instance) :
    I.numLetters ≤ Problem.size I ∧ I.query.outputs.length ≤ Problem.size I ∧
      I.query.atoms.length ≤ Problem.size I := by
  have h1 := length_le_sum_binLen I.query.outputs Problem.binLen one_le_binLen
  have h2 := length_le_sum_binLen I.query.atoms atomSize
    (fun at_ => by have := one_le_binLen at_.src; simp only [atomSize]; omega)
  have h3 := size_eq I
  omega

theorem vars_length_le (I : Problem.Instance) :
    (vars I).length ≤ I.query.outputs.length + 2 * I.query.atoms.length := by
  have h := (List.dedup_sublist
    (I.query.outputs ++ I.query.atoms.flatMap fun at_ => [at_.src, at_.tgt])).length_le
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul] at h
  simp only [vars]
  omega

theorem nfa_parts_le (M : Problem.NFA) :
    M.numStates ≤ M.size ∧ M.initial.length ≤ M.size ∧ M.final.length ≤ M.size ∧
      M.trans.length ≤ M.size := by
  have h1 := length_le_sum_binLen M.initial Problem.binLen one_le_binLen
  have h2 := length_le_sum_binLen M.final Problem.binLen one_le_binLen
  have h3 := length_le_sum_binLen M.trans
    (fun t => Problem.binLen t.1 + Problem.binLen t.2.1 + Problem.binLen t.2.2)
    (fun t => by have := one_le_binLen t.1; omega)
  simp only [Problem.NFA.size]
  omega

/-- **The encoding** of instances of the minimization problem for CRPQs. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Elt
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 12) fun I => by
    rw [card_elt]
    obtain ⟨h1, h2, h3⟩ := size_bounds I
    have h4 := vars_length_le I
    have h5 := sum_atoms_le I (fun at_ => at_.lang.numStates)
      (fun at_ => by have := (nfa_parts_le at_.lang).1; simp only [atomSize]; omega)
    have h6 := sum_atoms_le I (fun at_ => at_.lang.initial.length)
      (fun at_ => by have := (nfa_parts_le at_.lang).2.1; simp only [atomSize]; omega)
    have h7 := sum_atoms_le I (fun at_ => at_.lang.final.length)
      (fun at_ => by have := (nfa_parts_le at_.lang).2.2.1; simp only [atomSize]; omega)
    have h8 := sum_atoms_le I (fun at_ => at_.lang.trans.length)
      (fun at_ => by have := (nfa_parts_le at_.lang).2.2.2; simp only [atomSize]; omega)
    have h9 : min I.k I.query.numAtoms ≤ I.query.atoms.length := min_le_right _ _
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_elt]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Encoded structures are readings of their instances -/

instance (I : Problem.Instance) : L.Structure (Elt I) := encoding.str I

section EncodingReading

variable (I : Problem.Instance)

theorem relMap_elt {n : ℕ} (R : L.Relations n) (x : Fin n → Elt I) :
    RelMap R x ↔ relBool I R x = true := Iff.rfl

theorem size_pos : 0 < Problem.size I := by
  have := size_eq I
  omega

/-- The element of a variable in the encoding: the variable element at its index in
`Spec.vars I` (a padding element if it is not a variable of `I`). -/
def encVarOf (v : ℕ) : Elt I :=
  if h : (vars I).idxOf v < (vars I).length then .var ⟨_, h⟩ else .pad ⟨0, size_pos I⟩

variable {I}

theorem mem_vars_of_occ {v : ℕ} (hv : Occ I.query v) : v ∈ vars I := by
  simp only [vars, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases hv with h | ⟨at_, hat, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨at_, hat, h⟩

theorem encVarOf_eq {v : ℕ} (hv : v ∈ vars I) :
    encVarOf I v = .var ⟨(vars I).idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ := by
  simp only [encVarOf, List.idxOf_lt_length_iff.mpr hv, ↓reduceDIte]

theorem getElem_vars_eq_iff (c : Fin (vars I).length) {v : ℕ} (hv : v ∈ vars I) :
    (vars I)[c] = v ↔ c = ⟨(vars I).idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ := by
  constructor
  · rintro rfl
    ext
    exact ((List.nodup_dedup _).idxOf_getElem c.val c.isLt).symm
  · rintro rfl
    exact List.getElem_idxOf _

theorem enc_posVar (i : Fin I.query.outputs.length) (x : Elt I) :
    CMPosVar (Elt.pos i) x ↔ x = encVarOf I I.query.outputs[i] := by
  have hv : I.query.outputs[i] ∈ vars I := mem_vars_of_occ (Or.inl (List.getElem_mem _))
  rw [encVarOf_eq hv]
  cases x <;> simp [CMPosVar, relMap_elt, relBool]
  exact getElem_vars_eq_iff _ hv

theorem enc_src (j : Fin I.query.atoms.length) (x : Elt I) :
    CMSrc (Elt.atom j) x ↔ x = encVarOf I I.query.atoms[j].src := by
  have hv : I.query.atoms[j].src ∈ vars I :=
    mem_vars_of_occ (Or.inr ⟨_, List.getElem_mem _, Or.inl rfl⟩)
  rw [encVarOf_eq hv]
  cases x <;> simp [CMSrc, relMap_elt, relBool]
  exact getElem_vars_eq_iff _ hv

theorem enc_tgt (j : Fin I.query.atoms.length) (x : Elt I) :
    CMTgt (Elt.atom j) x ↔ x = encVarOf I I.query.atoms[j].tgt := by
  have hv : I.query.atoms[j].tgt ∈ vars I :=
    mem_vars_of_occ (Or.inr ⟨_, List.getElem_mem _, Or.inr rfl⟩)
  rw [encVarOf_eq hv]
  cases x <;> simp [CMTgt, relMap_elt, relBool]
  exact getElem_vars_eq_iff _ hv

theorem enc_stateOf (j : Fin I.query.atoms.length) (x : Elt I) :
    CMStateOf x (Elt.atom j) ↔ ∃ p, Elt.state j p = x := by
  cases x with
  | state j' p' =>
    simp only [CMStateOf, relMap_elt, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
      decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨p', rfl⟩
    · rintro ⟨p, h⟩
      cases h
      rfl
  | _ => simp [CMStateOf, relMap_elt, relBool]

theorem enc_init (j : Fin I.query.atoms.length) (p : Fin I.query.atoms[j].lang.numStates) :
    (∃ x, CMInitOf x (Elt.atom j) ∧ CMInitState x (Elt.state j p)) ↔
      p.val ∈ I.query.atoms[j].lang.initial := by
  constructor
  · rintro ⟨x, h1, h2⟩
    cases x with
    | init j' c =>
      simp only [CMInitOf, CMInitState, relMap_elt, relBool, Matrix.cons_val_zero,
        Matrix.cons_val_one, decide_eq_true_eq] at h1 h2
      subst h1
      rw [← h2.2]
      exact List.getElem_mem _
    | _ => simp [CMInitOf, relMap_elt, relBool] at h1
  · intro h
    obtain ⟨c, hc, he⟩ := List.mem_iff_getElem.mp h
    refine ⟨Elt.init j ⟨c, hc⟩, ?_, ?_⟩
    · simp [CMInitOf, relMap_elt, relBool]
    · simp only [CMInitState, relMap_elt, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
        decide_eq_true_eq]
      simp_all

theorem enc_final (j : Fin I.query.atoms.length) (p : Fin I.query.atoms[j].lang.numStates) :
    (∃ x, CMFinalOf x (Elt.atom j) ∧ CMFinalState x (Elt.state j p)) ↔
      p.val ∈ I.query.atoms[j].lang.final := by
  constructor
  · rintro ⟨x, h1, h2⟩
    cases x with
    | final j' c =>
      simp only [CMFinalOf, CMFinalState, relMap_elt, relBool, Matrix.cons_val_zero,
        Matrix.cons_val_one, decide_eq_true_eq] at h1 h2
      subst h1
      rw [← h2.2]
      exact List.getElem_mem _
    | _ => simp [CMFinalOf, relMap_elt, relBool] at h1
  · intro h
    obtain ⟨c, hc, he⟩ := List.mem_iff_getElem.mp h
    refine ⟨Elt.final j ⟨c, hc⟩, ?_, ?_⟩
    · simp [CMFinalOf, relMap_elt, relBool]
    · simp only [CMFinalState, relMap_elt, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
        decide_eq_true_eq]
      simp_all

theorem enc_trans (j : Fin I.query.atoms.length) (p q : Fin I.query.atoms[j].lang.numStates)
    (a : Fin I.numLetters) :
    (∃ t, CMTransOf t (Elt.atom j) ∧ CMTransSrc t (Elt.state j p) ∧
      CMTransLetter t (Elt.letter a) ∧ CMTransTgt t (Elt.state j q)) ↔
      (p.val, a.val, q.val) ∈ I.query.atoms[j].lang.trans := by
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    cases x with
    | trans j' c =>
      simp only [CMTransOf, CMTransSrc, CMTransLetter, CMTransTgt, relMap_elt, relBool,
        Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq] at h1 h2 h3 h4
      subst h1
      have he : I.query.atoms[j'].lang.trans[c] = (p.val, a.val, q.val) :=
        Prod.ext h2.2 (Prod.ext h3 h4.2)
      rw [← he]
      exact List.getElem_mem _
    | _ => simp [CMTransOf, relMap_elt, relBool] at h1
  · intro h
    obtain ⟨c, hc, he⟩ := List.mem_iff_getElem.mp h
    refine ⟨Elt.trans j ⟨c, hc⟩, ?_, ?_, ?_, ?_⟩
    · simp [CMTransOf, relMap_elt, relBool]
    · simp only [CMTransSrc, relMap_elt, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
        decide_eq_true_eq]
      simp_all
    · simp only [CMTransLetter, relMap_elt, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
        decide_eq_true_eq]
      simp_all
    · simp only [CMTransTgt, relMap_elt, relBool, Matrix.cons_val_zero, Matrix.cons_val_one,
        decide_eq_true_eq]
      simp_all

variable (I) in
/-- The encoding of a well-formed instance is a reading of the instance with its bound
capped at the number of atoms. -/
def encReading (hwf : I.query.WellFormed I.numLetters) :
    Reading (Elt I) ⟨I.numLetters, I.query, min I.k I.query.numAtoms⟩ where
  letterOf a := Elt.letter (I := I) a
  letterOf_inj _ _ h := by cases h; rfl
  letter_iff x := by cases x <;> simp [CMLetter, relMap_elt, relBool]
  bound_card := card_of_enum (Elt.bound (I := I)) (fun _ _ h => by cases h; rfl)
    (fun x => by cases x <;> simp [CMBound, relMap_elt, relBool])
  varOf := encVarOf I
  varOf_inj v w hv hw h := by
    have hv' := mem_vars_of_occ (I := I) hv
    have hw' := mem_vars_of_occ (I := I) hw
    rw [encVarOf_eq hv', encVarOf_eq hw'] at h
    simp only [Elt.var.injEq, Fin.mk.injEq] at h
    exact (List.idxOf_inj hv').mp h
  posOf i := Elt.pos (I := I) i
  posOf_inj _ _ h := by cases h; rfl
  pos_iff x := by cases x <;> simp [CMPos, relMap_elt, relBool]
  posOf_lt i j := by simp [CMPosLt, relMap_elt, relBool]
  posOf_var := enc_posVar (I := I)
  atomOf j := Elt.atom (I := I) j
  atomOf_inj _ _ h := by cases h; rfl
  atom_iff x := by cases x <;> simp [CMAtom, relMap_elt, relBool]
  atomOf_src := enc_src (I := I)
  atomOf_tgt := enc_tgt (I := I)
  stOf j p := Elt.state (I := I) j p
  stOf_inj j _ _ h := by cases h; rfl
  state_iff := enc_stateOf (I := I)
  init_iff := enc_init (I := I)
  final_iff := enc_final (I := I)
  trans_iff j p a q := enc_trans (I := I) j p q a
  wf := hwf

theorem wfProp_of_wf (hwf : I.query.WellFormed I.numLetters) : WFProp (Elt I) := by
  have R := encReading I hwf
  have hM : ∀ j : Fin I.query.atoms.length, I.query.atoms[j].lang.WellFormed I.numLetters :=
    fun j => hwf _ (List.getElem_mem _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    cases p <;> simp [CMPos, CMPosLt, relMap_elt, relBool] at hp ⊢
  · intro p q r hp hq hr
    cases p <;> cases q <;> cases r <;> simp [CMPos, CMPosLt, relMap_elt, relBool] at hp hq hr ⊢
    exact lt_trans
  · intro p q hp hq
    cases p <;> cases q <;> simp [CMPos, CMPosLt, relMap_elt, relBool] at hp hq ⊢
    next i i' =>
      have := lt_trichotomy i i'
      tauto
  · intro p hp
    cases p <;> simp [CMPos, relMap_elt, relBool] at hp
    next i => exact ⟨_, (enc_posVar i _).mpr rfl, fun y hy => (enc_posVar i y).mp hy⟩
  · intro e he
    cases e <;> simp [CMAtom, relMap_elt, relBool] at he
    next j => exact ⟨_, (enc_src j _).mpr rfl, fun y hy => (enc_src j y).mp hy⟩
  · intro e he
    cases e <;> simp [CMAtom, relMap_elt, relBool] at he
    next j => exact ⟨_, (enc_tgt j _).mpr rfl, fun y hy => (enc_tgt j y).mp hy⟩
  · intro x e h
    cases x <;> cases e <;> simp [CMInitOf, relMap_elt, relBool] at h
    next j c j' =>
      subst h
      have hc := (hM j).1 _ (List.getElem_mem c.isLt)
      exact ⟨Elt.state j ⟨_, hc⟩, by simp [CMInitState, relMap_elt, relBool],
        (enc_stateOf j _).mpr ⟨_, rfl⟩⟩
  · intro x e h
    cases x <;> cases e <;> simp [CMFinalOf, relMap_elt, relBool] at h
    next j c j' =>
      subst h
      have hc := (hM j).2.1 _ (List.getElem_mem c.isLt)
      exact ⟨Elt.state j ⟨_, hc⟩, by simp [CMFinalState, relMap_elt, relBool],
        (enc_stateOf j _).mpr ⟨_, rfl⟩⟩
  · intro x e h
    cases x <;> cases e <;> simp [CMTransOf, relMap_elt, relBool] at h
    next j c j' =>
      subst h
      obtain ⟨h1, h2, h3⟩ := (hM j).2.2 _ (List.getElem_mem c.isLt)
      exact ⟨⟨Elt.state j ⟨_, h1⟩, by simp [CMTransSrc, relMap_elt, relBool],
          (enc_stateOf j _).mpr ⟨_, rfl⟩⟩,
        ⟨Elt.letter ⟨_, h2⟩, by simp [CMTransLetter, relMap_elt, relBool],
          by simp [CMLetter, relMap_elt, relBool]⟩,
        ⟨Elt.state j ⟨_, h3⟩, by simp [CMTransTgt, relMap_elt, relBool],
          (enc_stateOf j _).mpr ⟨_, rfl⟩⟩⟩

theorem wf_of_wfProp (h : WFProp (Elt I)) : I.query.WellFormed I.numLetters := by
  obtain ⟨-, -, -, -, -, -, hi, hf, ht⟩ := h
  intro at_ hat
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hat
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun t htr => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨s, hs1, hs2⟩ := hi (Elt.init ⟨j, hj⟩ ⟨c, hc⟩) (Elt.atom ⟨j, hj⟩)
      (by simp [CMInitOf, relMap_elt, relBool])
    cases s <;> simp [CMInitState, relMap_elt, relBool] at hs1
    next j' p' =>
      obtain ⟨rfl, he⟩ := hs1
      rw [he]
      exact p'.isLt
  · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨s, hs1, hs2⟩ := hf (Elt.final ⟨j, hj⟩ ⟨c, hc⟩) (Elt.atom ⟨j, hj⟩)
      (by simp [CMFinalOf, relMap_elt, relBool])
    cases s <;> simp [CMFinalState, relMap_elt, relBool] at hs1
    next j' p' =>
      obtain ⟨rfl, he⟩ := hs1
      rw [he]
      exact p'.isLt
  · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp htr
    obtain ⟨⟨s, hs1, -⟩, ⟨l, hl1, -⟩, ⟨s', hs1', -⟩⟩ :=
      ht (Elt.trans ⟨j, hj⟩ ⟨c, hc⟩) (Elt.atom ⟨j, hj⟩) (by simp [CMTransOf, relMap_elt, relBool])
    refine ⟨?_, ?_, ?_⟩
    · cases s <;> simp [CMTransSrc, relMap_elt, relBool] at hs1
      next j' p' =>
        obtain ⟨rfl, he⟩ := hs1
        rw [he]
        exact p'.isLt
    · cases l <;> simp [CMTransLetter, relMap_elt, relBool] at hl1
      next a =>
        rw [hl1]
        exact a.isLt
    · cases s' <;> simp [CMTransTgt, relMap_elt, relBool] at hs1'
      next j' p' =>
        obtain ⟨rfl, he⟩ := hs1'
        rw [he]
        exact p'.isLt

end EncodingReading

/-- **Faithfulness of the encoding**: an instance is a yes-instance exactly when its encoding
is well-formed and a yes-instance of `Spec.problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  change Problem.IsYes I ↔ wellFormed (Elt I) ∧ problem (Elt I)
  rw [wellFormed_iff]
  obtain ⟨n, γ, k⟩ := I
  constructor
  · intro h
    exact ⟨wfProp_of_wf h.1,
      (problem_iff_of_reading (encReading _ h.1)).mpr ((isYes_cap n γ k).mp h)⟩
  · rintro ⟨hW, hP⟩
    exact (isYes_cap n γ k).mpr ((problem_iff_of_reading (encReading _ (wf_of_wfProp hW))).mp hP)

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation L)

instance decidableRelMap {n : ℕ} (R : L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

instance decidableWFProp : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp CMPos CMPosLt CMPosVar CMAtom CMSrc CMTgt CMInitOf CMInitState CMFinalOf
    CMFinalState CMTransOf CMTransSrc CMTransLetter CMTransTgt CMStateOf CMLetter
  refine instDecidableAnd (dp := ?_) (dq := instDecidableAnd (dp := ?_) (dq := instDecidableAnd
    (dp := ?_) (dq := instDecidableAnd (dp := ?_) (dq := instDecidableAnd (dp := ?_)
    (dq := instDecidableAnd (dp := ?_) (dq := instDecidableAnd (dp := ?_)
    (dq := instDecidableAnd (dp := ?_) (dq := ?_)))))))) <;> infer_instance

/-- The elements of a presented structure satisfying a computable predicate, in order. -/
def dFilter (P : Fin S.card → Bool) : List (Fin S.card) := (List.finRange S.card).filter P

/-- The unary relation `R` of a presented structure, as a computation. -/
def dRel1 (R : L.Relations 1) (x : Fin S.card) : Bool := S.relBool R ![x]

/-- The binary relation `R` of a presented structure, as a computation. -/
def dRel2 (R : L.Relations 2) (x y : Fin S.card) : Bool := S.relBool R ![x, y]

/-- The first element `y` with `R x y` (or `x` itself if there is none). -/
def dTarget (R : L.Relations 2) (x : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun y => dRel2 S R x y).getD x

/-- The letter elements, in order. -/
def dLetters : List (Fin S.card) := dFilter S (dRel1 S cmLetter)

/-- The position elements, in order. -/
def dPosRaw : List (Fin S.card) := dFilter S (dRel1 S cmPos)

/-- The comparison of positions used to sort them: equal, or ordered by `posLt`. -/
def dPosLe (a b : {x // x ∈ dPosRaw S}) : Bool :=
  decide (a.val = b.val) || dRel2 S cmPosLt a.val b.val

/-- The position elements, sorted by `posLt`. -/
def dPositions : List (Fin S.card) :=
  ((dPosRaw S).attach.mergeSort (dPosLe S)).map Subtype.val

/-- The atom elements, in order. -/
def dAtoms : List (Fin S.card) := dFilter S (dRel1 S cmAtom)

/-- The state elements of the NFA of the atom element `e`, in order. -/
def dStates (e : Fin S.card) : List (Fin S.card) := dFilter S fun s => dRel2 S cmStateOf s e

/-- The NFA of the atom element `e`: its states are numbered by `Spec.dStates`, its letters
by `Spec.dLetters`. -/
def dNFA (e : Fin S.card) : Problem.NFA where
  numStates := (dStates S e).length
  initial := ((List.finRange (dStates S e).length).filter fun p =>
      (List.finRange S.card).any fun x =>
        dRel2 S cmInitOf x e && dRel2 S cmInitState x (dStates S e)[p]).map Fin.val
  final := ((List.finRange (dStates S e).length).filter fun p =>
      (List.finRange S.card).any fun x =>
        dRel2 S cmFinalOf x e && dRel2 S cmFinalState x (dStates S e)[p]).map Fin.val
  trans := (List.finRange (dStates S e).length).flatMap fun p =>
    (List.finRange (dLetters S).length).flatMap fun a =>
      ((List.finRange (dStates S e).length).filter fun q =>
        (List.finRange S.card).any fun t =>
          dRel2 S cmTransOf t e && dRel2 S cmTransSrc t (dStates S e)[p] &&
            dRel2 S cmTransLetter t (dLetters S)[a] &&
              dRel2 S cmTransTgt t (dStates S e)[q]).map fun q => (p.val, a.val, q.val)

/-- The atom of the atom element `e`; variables are named by the index of their element. -/
def dAtom (e : Fin S.card) : Problem.Atom :=
  ⟨(dTarget S cmSrc e).val, dNFA S e, (dTarget S cmTgt e).val⟩

/-- The instance read off a presented structure. -/
def decodeInst : Problem.Instance :=
  ⟨(dLetters S).length,
    ⟨(dPositions S).map fun p => (dTarget S cmPosVar p).val, (dAtoms S).map (dAtom S)⟩,
    (dFilter S (dRel1 S cmBound)).length⟩

/-- **The decoder**: the instance read off a nonempty well-formed presented structure. -/
def decode : Option Problem.Instance :=
  if 0 < S.card ∧ WFProp (Fin S.card) then some (decodeInst S) else none

variable {S}

theorem rel1_iff (R : L.Relations 1) (x : Fin S.card) : RelMap R ![x] ↔ dRel1 S R x = true :=
  Iff.rfl

theorem rel2_iff (R : L.Relations 2) (x y : Fin S.card) :
    RelMap R ![x, y] ↔ dRel2 S R x y = true :=
  Iff.rfl

theorem nodup_dFilter (P : Fin S.card → Bool) : (dFilter S P).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_dFilter (P : Fin S.card → Bool) (x : Fin S.card) : x ∈ dFilter S P ↔ P x = true := by
  simp [dFilter]

theorem getElem_inj {l : List (Fin S.card)} (h : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (he : l[i] = l[j]) : i = j :=
  (h.getElem_inj_iff).mp he

theorem dTarget_spec {R : L.Relations 2} {x : Fin S.card}
    (h : ∃ y, RelMap R ![x, y] ∧ ∀ z, RelMap R ![x, z] → z = y) (z : Fin S.card) :
    RelMap R ![x, z] ↔ z = dTarget S R x := by
  obtain ⟨y, hy, hu⟩ := h
  have hfind : (List.finRange S.card).find? (fun y => dRel2 S R x y) = some y := by
    cases hf : (List.finRange S.card).find? (fun y => dRel2 S R x y) with
    | none =>
      exact absurd hy ((List.find?_eq_none.mp hf) y (List.mem_finRange y))
    | some y' =>
      rw [hu y' (List.find?_some (p := fun y => dRel2 S R x y) hf)]
  have ht : dTarget S R x = y := by simp [dTarget, hfind]
  rw [ht]
  exact ⟨hu z, fun h => h ▸ hy⟩

theorem mem_iff_fin {α : Type} {l : List α} {x : α} : x ∈ l ↔ ∃ i : Fin l.length, l[i] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i, h⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩

theorem mem_dPositions (x : Fin S.card) : x ∈ dPositions S ↔ CMPos x := by
  simp only [dPositions, List.mem_map, List.mem_mergeSort, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_dFilter _ _).mp ha
  · intro h
    exact ⟨x, (mem_dFilter _ _).mpr h, rfl⟩

theorem nodup_dPositions : (dPositions S).Nodup :=
  (((List.mergeSort_perm _ _).nodup_iff).mpr (nodup_dFilter _).attach).map Subtype.val_injective

theorem pairwise_dPositions (hW : WFProp (Fin S.card)) : (dPositions S).Pairwise CMPosLt := by
  obtain ⟨_, htr, htot, -⟩ := hW
  have hpos : ∀ a : {x // x ∈ dPosRaw S}, CMPos a.val := fun a => (mem_dFilter _ _).mp a.2
  have hle : ∀ a b : {x // x ∈ dPosRaw S}, dPosLe S a b = true ↔ a.val = b.val ∨ CMPosLt a.val b.val :=
    fun a b => by simp only [dPosLe, Bool.or_eq_true, decide_eq_true_eq]; rfl
  have hsort := List.pairwise_mergeSort (le := dPosLe S)
    (fun a b c hab hbc => by
      rw [hle] at hab hbc ⊢
      rcases hab with hab | hab <;> rcases hbc with hbc | hbc
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr (hab ▸ hbc)
      · exact Or.inr (hbc ▸ hab)
      · exact Or.inr (htr _ _ _ (hpos a) (hpos b) (hpos c) hab hbc))
    (fun a b => by
      rcases htot a.val b.val (hpos a) (hpos b) with h | h | h
      · simp [(hle a b).mpr (Or.inl h)]
      · simp [(hle a b).mpr (Or.inr h)]
      · simp [(hle b a).mpr (Or.inr h)])
    (dPosRaw S).attach
  have h1 : (dPositions S).Pairwise fun x y => x = y ∨ CMPosLt x y :=
    List.Pairwise.map _ (fun a b h => (hle a b).mp h) hsort
  exact (h1.and nodup_dPositions).imp fun ⟨h, hne⟩ => h.resolve_left hne

theorem dPositions_lt_iff (hW : WFProp (Fin S.card)) {i j : ℕ} (hi : i < (dPositions S).length)
    (hj : j < (dPositions S).length) :
    CMPosLt (dPositions S)[i] (dPositions S)[j] ↔ i < j := by
  have hsort := List.pairwise_iff_getElem.mp (pairwise_dPositions hW)
  constructor
  · intro h
    by_contra hij
    have hp : ∀ (k : ℕ) (hk : k < (dPositions S).length), CMPos (dPositions S)[k] :=
      fun k hk => (mem_dPositions _).mp (List.getElem_mem hk)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hij) with h' | h'
    · exact hW.1 _ (hp i hi) (hW.2.1 _ _ _ (hp i hi) (hp j hj) (hp i hi) h (hsort j i hj hi h'))
    · subst h'
      exact hW.1 _ (hp j hj) h
  · exact hsort i j hi hj

variable (S) in
/-- The element named by a variable of the decoded instance. -/
def dVarOf (hpos : 0 < S.card) (v : ℕ) : Fin S.card := ⟨v % S.card, Nat.mod_lt _ hpos⟩

theorem dVarOf_val (hpos : 0 < S.card) (y : Fin S.card) : dVarOf S hpos y.val = y :=
  Fin.ext (Nat.mod_eq_of_lt y.isLt)

theorem decodeInst_atom (j : Fin (decodeInst S).query.atoms.length) :
    (decodeInst S).query.atoms[j] =
      dAtom S ((dAtoms S)[j.val]'(by simpa [decodeInst] using j.isLt)) := by
  exact List.getElem_map (dAtom S)

theorem numStates_decode (j : Fin (decodeInst S).query.atoms.length) :
    (decodeInst S).query.atoms[j].lang.numStates =
      (dStates S ((dAtoms S)[j.val]'(by simpa [decodeInst] using j.isLt))).length := by
  rw [decodeInst_atom]
  rfl

theorem mem_dNFA_initial (e : Fin S.card) (q : ℕ) :
    q ∈ (dNFA S e).initial ↔ ∃ h : q < (dStates S e).length,
      ∃ x, CMInitOf x e ∧ CMInitState x (dStates S e)[q] := by
  simp only [dNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨p, ⟨x, h1, h2⟩, rfl⟩
    exact ⟨p.isLt, x, h1, h2⟩
  · rintro ⟨h, x, h1, h2⟩
    exact ⟨⟨q, h⟩, ⟨x, h1, h2⟩, rfl⟩

theorem mem_dNFA_final (e : Fin S.card) (q : ℕ) :
    q ∈ (dNFA S e).final ↔ ∃ h : q < (dStates S e).length,
      ∃ x, CMFinalOf x e ∧ CMFinalState x (dStates S e)[q] := by
  simp only [dNFA, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨p, ⟨x, h1, h2⟩, rfl⟩
    exact ⟨p.isLt, x, h1, h2⟩
  · rintro ⟨h, x, h1, h2⟩
    exact ⟨⟨q, h⟩, ⟨x, h1, h2⟩, rfl⟩

theorem mem_dNFA_trans (e : Fin S.card) (p a q : ℕ) :
    (p, a, q) ∈ (dNFA S e).trans ↔ ∃ (hp : p < (dStates S e).length)
      (ha : a < (dLetters S).length) (hq : q < (dStates S e).length),
      ∃ t, CMTransOf t e ∧ CMTransSrc t (dStates S e)[p] ∧
        CMTransLetter t (dLetters S)[a] ∧ CMTransTgt t (dStates S e)[q] := by
  simp only [dNFA, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, List.any_eq_true, Bool.and_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨p', a', q', ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl, rfl, rfl⟩
    exact ⟨p'.isLt, a'.isLt, q'.isLt, t, h1, h2, h3, h4⟩
  · rintro ⟨hp, ha, hq, t, h1, h2, h3, h4⟩
    exact ⟨⟨p, hp⟩, ⟨a, ha⟩, ⟨q, hq⟩, ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl, rfl, rfl⟩

theorem dNFA_wellFormed (e : Fin S.card) : (dNFA S e).WellFormed (dLetters S).length := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun t ht => ?_⟩
  · exact ((mem_dNFA_initial e q).mp hq).1
  · exact ((mem_dNFA_final e q).mp hq).1
  · obtain ⟨p, a, q⟩ := t
    obtain ⟨hp, ha, hq, -⟩ := (mem_dNFA_trans e p a q).mp ht
    exact ⟨hp, ha, hq⟩

variable (S) in
/-- A nonempty well-formed presented structure is a reading of its decoded instance. -/
def decReading (hpos : 0 < S.card) (hW : WFProp (Fin S.card)) :
    Reading (Fin S.card) (decodeInst S) where
  letterOf a := (dLetters S)[a]
  letterOf_inj a b h := Fin.ext (getElem_inj (nodup_dFilter _) _ _ h)
  letter_iff x := (mem_dFilter (dRel1 S cmLetter) x).symm.trans mem_iff_fin
  bound_card := card_of_enum (fun i : Fin (dFilter S (dRel1 S cmBound)).length =>
      (dFilter S (dRel1 S cmBound))[i])
    (fun a b h => Fin.ext (getElem_inj (nodup_dFilter _) _ _ h))
    (fun x => (mem_dFilter (dRel1 S cmBound) x).symm.trans mem_iff_fin)
  varOf := dVarOf S hpos
  varOf_inj v w hv hw h := by
    have hlt : ∀ u, Occ (decodeInst S).query u → u < S.card := by
      intro u hu
      rcases hu with hu | ⟨at_, hat, hu⟩
      · simp only [decodeInst, List.mem_map] at hu
        obtain ⟨p, -, rfl⟩ := hu
        exact Fin.isLt _
      · simp only [decodeInst, List.mem_map] at hat
        obtain ⟨e, -, rfl⟩ := hat
        rcases hu with rfl | rfl <;> exact Fin.isLt _
    have := congrArg Fin.val h
    simp only [dVarOf, Nat.mod_eq_of_lt (hlt v hv), Nat.mod_eq_of_lt (hlt w hw)] at this
    exact this
  posOf i := (dPositions S)[i.val]'(by simpa [decodeInst] using i.isLt)
  posOf_inj a b h := Fin.ext (getElem_inj nodup_dPositions _ _ h)
  pos_iff x := by
    rw [← mem_dPositions, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, by simpa [decodeInst] using h⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, _, rfl⟩
  posOf_lt i j := by
    rw [dPositions_lt_iff hW]
    rfl
  posOf_var i x := by
    have hp : CMPos ((dPositions S)[i.val]'(by simpa [decodeInst] using i.isLt)) :=
      (mem_dPositions _).mp (List.getElem_mem _)
    have ho : (decodeInst S).query.outputs[i] =
        (dTarget S cmPosVar ((dPositions S)[i.val]'(by simpa [decodeInst] using i.isLt))).val :=
      List.getElem_map _
    rw [ho, dVarOf_val]
    exact dTarget_spec (hW.2.2.2.1 _ hp) x
  atomOf j := (dAtoms S)[j.val]'(by simpa [decodeInst] using j.isLt)
  atomOf_inj a b h := Fin.ext (getElem_inj (nodup_dFilter _) _ _ h)
  atom_iff x := by
    rw [show CMAtom x ↔ x ∈ dAtoms S from (mem_dFilter (dRel1 S cmAtom) x).symm,
      List.mem_iff_getElem]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, by simpa [decodeInst] using h⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, _, rfl⟩
  atomOf_src j x := by
    have he : CMAtom ((dAtoms S)[j.val]'(by simpa [decodeInst] using j.isLt)) :=
      (mem_dFilter (dRel1 S cmAtom) _).mp (List.getElem_mem _)
    rw [decodeInst_atom, dAtom, dVarOf_val]
    exact dTarget_spec (hW.2.2.2.2.1 _ he) x
  atomOf_tgt j x := by
    have he : CMAtom ((dAtoms S)[j.val]'(by simpa [decodeInst] using j.isLt)) :=
      (mem_dFilter (dRel1 S cmAtom) _).mp (List.getElem_mem _)
    rw [decodeInst_atom, dAtom, dVarOf_val]
    exact dTarget_spec (hW.2.2.2.2.2.1 _ he) x
  stOf j p := (dStates S ((dAtoms S)[j.val]'(by simpa [decodeInst] using j.isLt)))[p.val]'
    (lt_of_lt_of_eq p.isLt (numStates_decode j))
  stOf_inj j a b h := Fin.ext (getElem_inj (nodup_dFilter _) _ _ h)
  state_iff j x := by
    rw [show CMStateOf x _ ↔ x ∈ dStates S _ from
      (mem_dFilter (fun s => dRel2 S cmStateOf s _) x).symm, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, by rw [decodeInst_atom]; exact h⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, _, rfl⟩
  init_iff j p := by
    rw [show (decodeInst S).query.atoms[j].lang.initial = (dNFA S _).initial by
      rw [decodeInst_atom]; rfl, mem_dNFA_initial]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
  final_iff j p := by
    rw [show (decodeInst S).query.atoms[j].lang.final = (dNFA S _).final by
      rw [decodeInst_atom]; rfl, mem_dNFA_final]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
  trans_iff j p a q := by
    rw [show (decodeInst S).query.atoms[j].lang.trans = (dNFA S _).trans by
      rw [decodeInst_atom]; rfl, mem_dNFA_trans]
    exact ⟨fun h => ⟨_, a.isLt, _, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  wf at_ hat := by
    simp only [decodeInst, List.mem_map] at hat
    obtain ⟨e, -, rfl⟩ := hat
    exact dNFA_wellFormed e

variable (S) in
theorem decode_sound (I : Problem.Instance) (h : I ∈ decode S) :
    Problem.IsYes I ↔ problem (Fin S.card) := by
  unfold decode at h
  split at h
  · next hc =>
    rw [Option.mem_def, Option.some.injEq] at h
    subst h
    exact (problem_iff_of_reading (decReading S hc.1 hc.2)).symm
  · exact absurd h (by simp)

variable (S) in
theorem decode_total (hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hW' := wellFormed_iff.mp hW
  simp [decode, hpos, hW']

end Decoder

/-- **The decoding** of well-formed presented structures into concrete instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- **Theorem 6.2, first sentence** (Figueira, Morvan, Romero): the minimization problem
for CRPQs is ExpSpace-hard. -/
def MainStatement : Prop := DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed ⊓ Spec.problem)
