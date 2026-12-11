import Spec
import Proof.Determinacy

/-!
# From well-formed structures to the determinacy criterion

For a finite well-formed `rpqViews`-structure `B`, `problem q B` is read off the languages
of the automata of `B` itself (`BAcc`), through a presentation obtained from the decoder of
`Spec`. Together with `Thm1.determines_iff` this gives `Thm1.problem_iff`.
-/

namespace Thm1

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

section Lang

variable {B : Type} [Language.rpqViews.Structure B]

/-- One step of the automaton `x` of `B`, on sets of states. -/
def bstep (x : B) (K : Set B) (a : B) : Set B :=
  {t | ∃ s ∈ K, RVTrans s a t ∧ RVStateOf t x}

/-- The states of the automaton `x` of `B` reached by reading `w`. -/
def breach (x : B) (w : List B) : Set B :=
  w.foldl (bstep x) {s | RVInit s ∧ RVStateOf s x}

/-- The automaton `x` of `B` accepts `w`. -/
def BAcc (x : B) (w : List B) : Prop :=
  ∃ s ∈ breach x w, RVFinal s

end Lang

section Translate

variable {B : Type} [Language.rpqViews.Structure B] {i : Instance}

/-- The automaton element of index `o`. -/
def pelem (P : Presentation i B) (o : Option (Fin i.view.length)) : B :=
  o.elim P.qry fun r => P.vw r

/-- Correspondence of a set of state numbers with a set of states. -/
def Corr (P : Presentation i B) (o : Option (Fin i.view.length)) (K : Set ℕ) (K' : Set B) :
    Prop :=
  (∀ p ∈ K, p < (aut i o).numStates) ∧ (∀ s ∈ K', RVStateOf s (pelem P o)) ∧
    ∀ p < (aut i o).numStates, (p ∈ K ↔ P.st o p ∈ K')

theorem corr_step (P : Presentation i B) (hw : i.WellFormed) (o : Option (Fin i.view.length))
    {K : Set ℕ} {K' : Set B} (h : Corr P o K K') {a : ℕ} (ha : a < i.numSymbols) :
    Corr P o ((aut i o).step K a) (bstep (pelem P o) K' (P.sym a)) := by
  have hwf := (wellFormed_iff_aut i).1 hw o
  refine ⟨?_, fun s hs => by obtain ⟨_, _, _, h⟩ := hs; exact h, fun p hp => ?_⟩
  · rintro p ⟨q, -, hq⟩
    exact (hwf.1 _ hq).2.2
  constructor
  · rintro ⟨q, hqK, hq⟩
    have hqn := (hwf.1 _ hq).1
    refine ⟨P.st o q, (h.2.2 q hqn).1 hqK, (P.trans_iff o q hqn a ha p hp).1 hq, ?_⟩
    exact (P.st_iff o _).2 ⟨p, hp, rfl⟩
  · rintro ⟨s, hsK, hT, -⟩
    obtain ⟨q, hqn, rfl⟩ := (P.st_iff o s).1 (h.2.1 s hsK)
    exact ⟨q, (h.2.2 q hqn).2 hsK, (P.trans_iff o q hqn a ha p hp).2 hT⟩

theorem corr_foldl (P : Presentation i B) (hw : i.WellFormed) (o : Option (Fin i.view.length)) :
    ∀ (w : List ℕ), (∀ a ∈ w, a < i.numSymbols) → ∀ {K : Set ℕ} {K' : Set B},
      Corr P o K K' →
        Corr P o (w.foldl (aut i o).step K) ((w.map P.sym).foldl (bstep (pelem P o)) K')
  | [], _, _, _, h => h
  | a :: w, hw', _, _, h => by
      simp only [List.foldl_cons, List.map_cons]
      exact corr_foldl P hw o w (fun b hb => hw' b (List.mem_cons_of_mem _ hb))
        (corr_step P hw o h (hw' a List.mem_cons_self))

theorem accepts_iff (P : Presentation i B) (hw : i.WellFormed) (o : Option (Fin i.view.length))
    (w : List ℕ) (hw' : ∀ a ∈ w, a < i.numSymbols) :
    (aut i o).Accepts w ↔ BAcc (pelem P o) (w.map P.sym) := by
  have hwf := (wellFormed_iff_aut i).1 hw o
  have h0 : Corr P o {q | q ∈ (aut i o).initial} {s | RVInit s ∧ RVStateOf s (pelem P o)} := by
    refine ⟨fun p hp => hwf.2.1 p hp, fun s hs => hs.2, fun p hp => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [P.init_iff o p hp]
    exact ⟨fun h => ⟨h, (P.st_iff o _).2 ⟨p, hp, rfl⟩⟩, fun h => h.1⟩
  have hc := corr_foldl P hw o w hw' h0
  constructor
  · rintro ⟨p, hpF, hpR⟩
    have hpn := hwf.2.2 p hpF
    exact ⟨P.st o p, (hc.2.2 p hpn).1 hpR, (P.final_iff o p hpn).1 hpF⟩
  · rintro ⟨s, hsR, hsF⟩
    obtain ⟨p, hpn, rfl⟩ := (P.st_iff o s).1 (hc.2.1 s hsR)
    exact ⟨p, (P.final_iff o p hpn).2 hsF, (hc.2.2 p hpn).2 hsR⟩

theorem foldl_step_empty (A : Automaton) : ∀ w : List ℕ, w.foldl A.step ∅ = ∅
  | [] => rfl
  | a :: w => by
      have : A.step ∅ a = ∅ := by ext p; simp [Automaton.step]
      simp only [List.foldl_cons, this]
      exact foldl_step_empty A w

theorem letters_lt_of_accepts {A : Automaton} {k : ℕ} (hA : A.WellFormed k) :
    ∀ (w : List ℕ) (K : Set ℕ), (∃ p, p ∈ w.foldl A.step K) → ∀ a ∈ w, a < k
  | [], _, _ => by simp
  | a :: w, K, h => by
      simp only [List.foldl_cons] at h
      have ha : a < k := by
        by_contra hk
        have : A.step K a = ∅ := by
          ext p
          simp only [Automaton.step, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_exists, not_and]
          intro q _ hq
          exact hk (hA.1 _ hq).2.1
        rw [this, foldl_step_empty] at h
        obtain ⟨p, hp⟩ := h
        exact hp
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact letters_lt_of_accepts hA w _ h b hb

theorem letters_lt {A : Automaton} {k : ℕ} (hA : A.WellFormed k) {w : List ℕ}
    (h : A.Accepts w) : ∀ a ∈ w, a < k := by
  obtain ⟨p, -, hp⟩ := h
  exact letters_lt_of_accepts hA w _ ⟨p, hp⟩

theorem deterministic_of_WF (P : Presentation i B) (hw : i.WellFormed) (hWF : WF B) :
    i.Deterministic := by
  refine (deterministic_iff_aut i).2 fun o => ?_
  have hwf := (wellFormed_iff_aut i).1 hw o
  refine ⟨Finset.card_le_one.2 fun p hp p' hp' => ?_, fun q a p p' h1 h2 => ?_⟩
  · have hpn := hwf.2.1 p hp
    have hpn' := hwf.2.1 p' hp'
    refine P.st_inj o p hpn p' hpn' (hWF.init_det _ _ (pelem P o) ((P.init_iff o p hpn).1 hp)
      ((P.init_iff o p' hpn').1 hp') ((P.st_iff o _).2 ⟨p, hpn, rfl⟩)
      ((P.st_iff o _).2 ⟨p', hpn', rfl⟩))
  · obtain ⟨hq, ha, hp⟩ := hwf.1 _ h1
    obtain ⟨-, -, hp'⟩ := hwf.1 _ h2
    exact P.st_inj o p hp p' hp' (hWF.trans_det _ _ _ _ ((P.trans_iff o q hq a ha p hp).1 h1)
      ((P.trans_iff o q hq a ha p' hp').1 h2))

/-- A finite well-formed structure presents some instance. -/
theorem exists_presents [Finite B] (q : Problem.Param) (hWF : WF B) :
    ∃ i, Presents i B := by
  have : Fintype B := Fintype.ofFinite B
  let S := FinPresentation.ofStructure (L := Language.rpqViews) B
  let g := FinPresentation.equivOfStructure (L := Language.rpqViews) B
  have hW' : wellFormed q (Fin S.card) :=
    ((wellFormed q).iso_invariant g).1 ((wellFormed_iff q).2 hWF)
  obtain ⟨x, -, -⟩ := hWF.query_unique
  have hpos : 0 < S.card := Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (decode_total q hpos hW')
  obtain ⟨qa, hq, rfl⟩ := decode_eq_some (S := S) hi
  exact ⟨_, decodeAt_wellFormed qa, ⟨(decodePresentation qa hq).map g.symm⟩⟩

end Translate

/-! ### The criterion on structures -/

section Criterion

variable {B : Type} [Language.rpqViews.Structure B]

theorem mem_wrap {α : Type} {a st en : α} {u : List α} :
    a ∈ st :: (u ++ [en]) ↔ a = st ∨ a ∈ u ∨ a = en := by
  simp

/-- Inner symbols of `B`: symbols other than the two markers. -/
def BInner (stB enB : B) (a : B) : Prop := RVSym a ∧ a ≠ stB ∧ a ≠ enB

theorem exists_list_of_syms {i : Instance} (P : Presentation i B) :
    ∀ uB : List B, (∀ b ∈ uB, RVSym b) →
      ∃ u : List ℕ, (∀ a ∈ u, a < i.numSymbols) ∧ u.map P.sym = uB
  | [], _ => ⟨[], by simp, rfl⟩
  | b :: uB, h => by
      obtain ⟨a, ha, rfl⟩ := (P.sym_iff b).1 (h b List.mem_cons_self)
      obtain ⟨u, hu, hmap⟩ := exists_list_of_syms P uB fun c hc => h c (List.mem_cons_of_mem _ hc)
      refine ⟨a :: u, ?_, by simp [hmap]⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ha
      · exact hu c hc

theorem map_sym_inj {i : Instance} (P : Presentation i B) :
    ∀ u v : List ℕ, (∀ a ∈ u, a < i.numSymbols) → (∀ a ∈ v, a < i.numSymbols) →
      u.map P.sym = v.map P.sym → u = v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: u, b :: v, hu, hv, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [P.sym_inj a (hu a List.mem_cons_self) b (hv b List.mem_cons_self) h.1,
        map_sym_inj P u v (fun c hc => hu c (List.mem_cons_of_mem _ hc))
          (fun c hc => hv c (List.mem_cons_of_mem _ hc)) h.2]

/-- **The determinacy criterion on structures.** -/
theorem problem_iff [Finite B] (q : Problem.Param) (hWF : WF B) (qB stB enB : B)
    (hqB : RVQuery qB) (hst : RVSym stB) (hen : RVSym enB) (hne : stB ≠ enB)
    (hQ : ∀ w : List B, (∀ a ∈ w, RVSym a) →
      (BAcc qB w ↔ ∃ u, w = stB :: (u ++ [enB]) ∧ ∀ a ∈ u, BInner stB enB a))
    (hV : ∀ v : B, RVView v → ∀ w : List B, (∀ a ∈ w, RVSym a) → BAcc v w → BAcc qB w) :
    problem q B ↔
      ∀ u : List B, (∀ a ∈ u, BInner stB enB a) →
        ∃ v, RVView v ∧ BAcc v (stB :: (u ++ [enB])) := by
  obtain ⟨i, hpres⟩ := exists_presents q hWF
  obtain ⟨hw, ⟨P⟩⟩ := hpres
  rw [problem_iff_of_presents q ⟨hw, ⟨P⟩⟩]
  have hdet := deterministic_of_WF P hw hWF
  have hqry : P.qry = qB := ((P.qry_iff qB).1 hqB).symm
  set k := i.numSymbols
  obtain ⟨st, hstk, hstB⟩ := (P.sym_iff stB).1 hst
  obtain ⟨en, henk, henB⟩ := (P.sym_iff enB).1 hen
  have hsten : st ≠ en := by rintro rfl; exact hne (hstB.symm.trans henB)
  have hwfQ : i.query.WellFormed k := hw.2
  have hinner : ∀ a, a < k → (Inner k st en a ↔ BInner stB enB (P.sym a)) := by
    intro a ha
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨(P.sym_iff _).2 ⟨a, ha, rfl⟩, ?_, ?_⟩, fun ⟨_, h1, h2⟩ => ⟨ha, ?_, ?_⟩⟩
    · rw [← hstB]; exact fun h => h1 (P.sym_inj a ha st hstk h)
    · rw [← henB]; exact fun h => h2 (P.sym_inj a ha en henk h)
    · rintro rfl; exact h1 hstB
    · rintro rfl; exact h2 henB
  have hsyms : ∀ w : List ℕ, (∀ a ∈ w, a < k) → ∀ b ∈ w.map P.sym, RVSym b := by
    intro w hw b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (P.sym_iff _).2 ⟨a, hw a ha, rfl⟩
  have hmapw : ∀ u : List ℕ, (st :: (u ++ [en])).map P.sym = stB :: (u.map P.sym ++ [enB]) := by
    intro u; simp [hstB, henB]
  -- the language of the query, on natural numbers
  have hQn : ∀ w, i.query.Accepts w ↔ ∃ u, w = st :: (u ++ [en]) ∧ ∀ a ∈ u, Inner k st en a := by
    intro w
    constructor
    · intro hacc
      have hlt := letters_lt hwfQ hacc
      have h1 := (accepts_iff P hw none w hlt).1 hacc
      simp only [pelem, Option.elim_none, hqry] at h1
      obtain ⟨uB, huB, hinB⟩ := (hQ _ (hsyms w hlt)).1 h1
      obtain ⟨u, hu, rfl⟩ := exists_list_of_syms P uB fun b hb => (hinB b hb).1
      refine ⟨u, ?_, fun a ha => (hinner a (hu a ha)).2 ?_⟩
      · refine map_sym_inj P _ _ hlt ?_ (by rw [huB, hmapw])
        intro a ha
        rw [mem_wrap] at ha
        rcases ha with rfl | ha | rfl
        · exact hstk
        · exact hu a ha
        · exact henk
      · exact hinB _ (List.mem_map_of_mem ha)
    · rintro ⟨u, rfl, hu⟩
      have hlt : ∀ a ∈ st :: (u ++ [en]), a < k := by
        intro a ha
        rw [mem_wrap] at ha
        rcases ha with rfl | ha | rfl
        · exact hstk
        · exact (hu a ha).1
        · exact henk
      refine (accepts_iff P hw none _ hlt).2 ?_
      simp only [pelem, Option.elim_none, hqry]
      refine (hQ _ (hsyms _ hlt)).2 ⟨u.map P.sym, hmapw u, ?_⟩
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact (hinner a (hu a ha).1).1 (hu a ha)
  have hVn : ∀ A ∈ i.view, ∀ w, A.Accepts w → i.query.Accepts w := by
    intro A hA w hacc
    obtain ⟨r, rfl⟩ := exists_aut_of_mem hA
    have hlt := letters_lt ((wellFormed_iff_aut i).1 hw (some r)) hacc
    have h1 := (accepts_iff P hw (some r) w hlt).1 hacc
    have hview : RVView (P.vw r) := (P.vw_iff _).2 ⟨r, r.2, rfl⟩
    have h2 := hV _ hview _ (hsyms w hlt) h1
    have := (accepts_iff P hw none w hlt).2
    simp only [pelem, Option.elim_none, hqry] at this
    exact this h2
  have hcrit := determines_iff q hstk henk hsten hQn hVn
  refine ⟨fun ⟨_, _, hD⟩ => ?_, fun h => ⟨hw, hdet, hcrit.2 ?_⟩⟩
  · intro uB huB
    obtain ⟨u, hu, rfl⟩ := exists_list_of_syms P uB fun b hb => (huB b hb).1
    obtain ⟨A, hA, hacc⟩ := hcrit.1 hD u fun a ha => (hinner a (hu a ha)).2 (huB _
      (List.mem_map_of_mem ha))
    obtain ⟨r, rfl⟩ := exists_aut_of_mem hA
    have hlt := letters_lt ((wellFormed_iff_aut i).1 hw (some r)) hacc
    refine ⟨P.vw r, (P.vw_iff _).2 ⟨r, r.2, rfl⟩, ?_⟩
    have := (accepts_iff P hw (some r) _ hlt).1 hacc
    rwa [hmapw] at this
  · intro u hu
    obtain ⟨v, hv, hacc⟩ := h (u.map P.sym) fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact (hinner a (hu a ha).1).1 (hu a ha)
    obtain ⟨r, hr, rfl⟩ := (P.vw_iff v).1 hv
    refine ⟨aut i (some ⟨r, hr⟩), aut_some_mem i _, ?_⟩
    have hlt : ∀ a ∈ st :: (u ++ [en]), a < k := by
      intro a ha
      rw [mem_wrap] at ha
      rcases ha with rfl | ha | rfl
      · exact hstk
      · exact (hu a ha).1
      · exact henk
    refine (accepts_iff P hw (some ⟨r, hr⟩) _ hlt).2 ?_
    rw [hmapw]
    exact hacc

end Criterion

end Thm1
