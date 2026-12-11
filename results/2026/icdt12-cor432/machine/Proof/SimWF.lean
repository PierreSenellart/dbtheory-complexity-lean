import Proof.SimCommon

/-!
# The simulation program is a well-formed Datalog program
-/

namespace ProofSim

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {tm : MultiTapeTM k Bool State} {m : ℕ} {x : List Bool}

theorem vars_tms (vs : List ℕ) : (tms vs).flatMap Problem.Term.vars = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [tms, Problem.Term.vars] at ih ⊢; exact ih

@[simp] theorem vars_atomF {s : FSym k State} {vs : List ℕ} : (atomF m s vs).vars = vs := by
  simp only [atomF, Problem.Literal.vars, vars_tms]

@[simp] theorem vars_atomI {j : ℕ} {vs : List ℕ} : (atomI k State m j vs).vars = vs := by
  simp only [atomI, Problem.Literal.vars, vars_tms]

@[simp] theorem vars_eqc {v c : ℕ} : (eqc v c).vars = [v] := by
  simp [eqc, Problem.Literal.vars, Problem.Term.vars]

@[simp] theorem vars_eqv {u v : ℕ} : (eqv u v).vars = [u, v] := by
  simp [eqv, Problem.Literal.vars, Problem.Term.vars]

/-- A literal of the program: positive, of the right arity, and with an IDB symbol that heads a
rule. -/
def GoodLit (sch : Schema) (n : ℕ) (l : Literal) : Prop :=
  l.IsPositive ∧ l.ArityOk sch ∧ ∀ S ∈ l.idbSyms,
    (∃ s : FSym k State, S = symF m s) ∨ ∃ j < n + 2, S = symInp k State m j

theorem goodF (sch : Schema) (n : ℕ) (s : FSym k State) (vs : List ℕ)
    (h : vs.length = arityF m s) : GoodLit (k := k) (State := State) (m := m) sch n (atomF m s vs) := by
  refine ⟨trivial, ?_, ?_⟩
  · simp [atomF, Problem.Literal.ArityOk, tms, h, symF]
  · intro S hS
    simp only [atomF, Problem.Literal.idbSyms, List.mem_singleton] at hS
    exact Or.inl ⟨s, hS⟩

theorem goodI (sch : Schema) (n j : ℕ) (hj : j < n + 2) :
    GoodLit (k := k) (State := State) (m := m) sch n (atomI k State m j (vT m)) := by
  refine ⟨trivial, ?_, ?_⟩
  · simp [atomI, Problem.Literal.ArityOk, tms, symInp, vT, vblk]
  · intro S hS
    simp only [atomI, Problem.Literal.idbSyms, List.mem_singleton] at hS
    exact Or.inr ⟨j, hj, hS⟩

theorem goodEqc (sch : Schema) (n v c : ℕ) :
    GoodLit (k := k) (State := State) (m := m) sch n (eqc v c) :=
  ⟨trivial, trivial, by simp [eqc, Problem.Literal.idbSyms]⟩

theorem goodEqv (sch : Schema) (n u v : ℕ) :
    GoodLit (k := k) (State := State) (m := m) sch n (eqv u v) :=
  ⟨trivial, trivial, by simp [eqv, Problem.Literal.idbSyms]⟩

/-- A rule of the program with good literals, the head arity, and covered head variables. -/
def GoodRule (sch : Schema) (n : ℕ) (r : Rule) : Prop :=
  r.headVars.length = r.headSym.arity ∧
    (∀ l ∈ r.body, GoodLit (k := k) (State := State) (m := m) sch n l) ∧
    ∀ v ∈ r.headVars, ∃ l ∈ r.body, v ∈ l.vars

theorem vblk_mem {b l v : ℕ} : v ∈ vblk b l ↔ b ≤ v ∧ v < b + l := by
  simp only [vblk, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨v - b, by omega, by omega⟩

@[simp] theorem vT_mem {v : ℕ} : v ∈ vT m ↔ v < m := by rw [vT, vblk_mem]; omega
@[simp] theorem vT'_mem {v : ℕ} : v ∈ vT' m ↔ m ≤ v ∧ v < 2 * m := by rw [vT', vblk_mem]; omega
@[simp] theorem vC_mem {v : ℕ} : v ∈ vC m ↔ 2 * m ≤ v ∧ v < 3 * m + 1 := by
  rw [vC, vblk_mem]; omega
@[simp] theorem vC'_mem {v : ℕ} : v ∈ vC' m ↔ 3 * m + 1 ≤ v ∧ v < 4 * m + 2 := by
  rw [vC', vblk_mem]; omega


variable {sch : Schema} {n : ℕ}

theorem goodT (s : FSym k State) (h : arityF m s = m) :
    GoodLit (k := k) (State := State) (m := m) sch n (atomF m s (vT m)) :=
  goodF sch n s _ (by simp [h])

theorem goodTC (s : FSym k State) (h : arityF m s = m + (m + 1)) :
    GoodLit (k := k) (State := State) (m := m) sch n (atomF m s (vT m ++ vC m)) :=
  goodF sch n s _ (by simp [h])

theorem goodTC' (s : FSym k State) (h : arityF m s = m + (m + 1)) :
    GoodLit (k := k) (State := State) (m := m) sch n (atomF m s (vT m ++ vC' m)) :=
  goodF sch n s _ (by simp [h])

theorem goodTsucc : GoodLit (k := k) (State := State) (m := m) sch n (tsuccAtom k State m) :=
  goodF sch n _ _ (by simp [arityF]; ring)

theorem goodBit (v : ℕ) : GoodLit (k := k) (State := State) (m := m) sch n (bitAtom k State m v) :=
  goodF sch n _ _ (by simp [arityF])

@[simp] theorem vars_tsucc : (tsuccAtom k State m).vars = vT m ++ vT' m := by
  simp [tsuccAtom]

/-- The literals of position `i` of the successor rule with lowest `0` at `j`. -/
noncomputable def succLits (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] (m w j i : ℕ) :
    List Literal :=
  if i < j then [eqc i 1, eqc (w + i) 0] else if i = j then [eqc i 0, eqc (w + i) 1]
  else [bitAtom k State m i, eqv i (w + i)]

theorem good_succ {S : IdbSym} {w : ℕ} (hS : S.arity = 2 * w) (r : Rule)
    (hr : r ∈ succRules k State m S w) : GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [succRules, List.mem_map, List.mem_range] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  have hmem : ∀ i < w, ∀ l ∈ succLits k State m w j i,
      l ∈ (List.range w).flatMap (fun i => succLits k State m w j i) :=
    fun i hi l hl => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hl⟩
  refine ⟨by simp [vblk, hS], fun l hl => ?_, fun v hv => ?_⟩
  · obtain ⟨i, -, hl⟩ := List.mem_flatMap.mp hl
    split_ifs at hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl <;>
      first | exact goodEqc sch n _ _ | exact goodEqv sch n _ _ | exact goodBit _
  · rw [vblk_mem] at hv
    by_cases hvw : v < w
    · refine ⟨if v < j then eqc v 1 else if v = j then eqc v 0 else bitAtom k State m v,
        hmem v hvw _ ?_, ?_⟩
      · simp only [succLits]; split_ifs <;> simp
      · split_ifs <;> simp [bitAtom]
    · obtain ⟨i, rfl⟩ : ∃ i, v = w + i := ⟨v - w, by omega⟩
      refine ⟨if i < j then eqc (w + i) 0 else if i = j then eqc (w + i) 1 else eqv i (w + i),
        hmem i (by omega) _ ?_, ?_⟩
      · simp only [succLits]; split_ifs <;> simp
      · split_ifs <;> simp

theorem good_diff {S : IdbSym} {w : ℕ} (hS : S.arity = 2 * w) (r : Rule)
    (hr : r ∈ diffRules k State m S w) : GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [diffRules, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  obtain ⟨j, hj, hr⟩ := hr
  have key : ∀ b₁ b₂ : ℕ, GoodRule (k := k) (State := State) (m := m) sch n
      ⟨S, vblk 0 (2 * w), (List.range (2 * w)).map (bitAtom k State m) ++
        [eqc j b₁, eqc (w + j) b₂]⟩ := by
    intro b₁ b₂
    refine ⟨by simp [vblk, hS], fun l hl => ?_, fun v hv => ?_⟩
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl; exact goodBit p
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact goodEqc sch n _ _
    · rw [vblk_mem] at hv
      exact ⟨bitAtom k State m v, List.mem_append_left _ (List.mem_map.mpr
        ⟨v, List.mem_range.mpr (by omega), rfl⟩), by simp [bitAtom]⟩
  rcases hr with rfl | rfl
  · exact key 0 1
  · exact key 1 0

theorem good_helper (r : Rule) (hr : r ∈ helperRules k State m) :
    GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [helperRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((((hr | rfl) | hr) | hr) | hr) | rfl | rfl
  · simp only [bitRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    exact ⟨by simp [symF, arityF], by simpa using goodEqc sch n 0 _, by simp⟩
  · refine ⟨by simp [zeroRule, symF, arityF, vblk], fun l hl => ?_, fun v hv => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; exact goodEqc sch n i 0
    · rw [zeroRule, vblk_mem] at hv
      exact ⟨eqc v 0, List.mem_map.mpr ⟨v, List.mem_range.mpr (by omega), rfl⟩, by simp⟩
  · exact good_succ (by simp [symF, arityF]) r hr
  · exact good_succ (by simp [symF, arityF]) r hr
  · exact good_diff (by simp [symF, arityF]) r hr
  · refine ⟨by simp [offRule, symF, arityF, vblk], fun l hl => ?_, fun v hv => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; exact goodEqc sch n _ _
    · rw [offRule, vblk_mem] at hv
      exact ⟨eqc v (if v = m then 1 else 0),
        List.mem_map.mpr ⟨v, List.mem_range.mpr (by omega), rfl⟩, by simp⟩
  · refine ⟨by simp [allRule, symF, arityF, vblk], fun l hl => ?_, fun v hv => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; exact goodBit i
    · rw [allRule, vblk_mem] at hv
      exact ⟨bitAtom k State m v, List.mem_map.mpr ⟨v, List.mem_range.mpr (by omega), rfl⟩,
        by simp [bitAtom]⟩


/-- Coverage of a block of head variables by a literal. -/
theorem cover {r : Rule} {l : Literal} (hl : l ∈ r.body) {B : List ℕ} (hB : ∀ v ∈ B, v ∈ l.vars) :
    ∀ v ∈ B, ∃ l' ∈ r.body, v ∈ l'.vars := fun v hv => ⟨l, hl, hB v hv⟩

theorem cover_app {r : Rule} {B₁ B₂ : List ℕ} (h₁ : ∀ v ∈ B₁, ∃ l ∈ r.body, v ∈ l.vars)
    (h₂ : ∀ v ∈ B₂, ∃ l ∈ r.body, v ∈ l.vars) : ∀ v ∈ B₁ ++ B₂, ∃ l ∈ r.body, v ∈ l.vars := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact h₁ v h
  · exact h₂ v h

theorem good_loop (r : Rule) (hr : r ∈ loopRules k State m) :
    GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [loopRules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hr
  obtain ⟨s, rfl⟩ := hr
  refine ⟨by simp [symF, vblk], fun l hl => ?_, cover (List.mem_singleton_self _) (by simp)⟩
  simp only [List.mem_singleton] at hl; subst hl
  exact goodF sch n s _ (by simp [vblk])

theorem good_inpLoop (r : Rule) (hr : r ∈ inpLoopRules k State m n) :
    GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [inpLoopRules, List.mem_map, List.mem_range] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  refine ⟨by simp [symInp], fun l hl => ?_, cover (List.mem_singleton_self _) (by simp)⟩
  simp only [List.mem_singleton] at hl; subst hl
  exact goodI sch n j hj

theorem good_mv (d : SignType) : ∀ l ∈ mvLits k State m d,
    GoodLit (k := k) (State := State) (m := m) sch n l := by
  intro l hl
  rcases d with _ | _ | _ <;> simp only [mvLits, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hl
  · rcases hl with rfl | ⟨i, -, rfl⟩
    · exact goodF sch n _ _ (by simp [arityF])
    · exact goodEqv sch n _ _
  · subst hl; exact goodF sch n _ _ (by simp [arityF]; ring)
  · subst hl; exact goodF sch n _ _ (by simp [arityF]; ring)

theorem cover_mv (d : SignType) : ∀ v ∈ vC' m, ∃ l ∈ mvLits k State m d, v ∈ l.vars := by
  intro v hv
  rw [vC'_mem] at hv
  rcases d with _ | _ | _
  · refine ⟨eqv (2 * m + (v - (3 * m + 1))) v, ?_, by simp⟩
    simp only [mvLits, List.mem_append, List.mem_map, List.mem_range]
    right
    exact ⟨v - (3 * m + 1), by omega, by congr 1; omega⟩
  · exact ⟨_, List.mem_singleton_self _, by simp; left; omega⟩
  · exact ⟨_, List.mem_singleton_self _, by simp; right; omega⟩

theorem good_sit (σ : Situation k State) (r : Rule) (hr : r ∈ sitRules tm m n σ) :
    GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [sitRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.mem_flatMap, List.mem_finRange, true_and] at hr
  rcases hr with (((((rfl | rfl) | ⟨o, -, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, rfl⟩) | ⟨i, s, -, rfl⟩)
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover (List.mem_append_left _ List.mem_cons_self)
      (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and] at hl
    rcases hl with (rfl | rfl) | ⟨i, rfl⟩ <;> exact goodT _ (by simp [arityF])
  · refine ⟨by simp [symF, arityF], fun l hl => ?_,
      cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_,
      cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodT _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symInp], fun l hl => ?_,
      cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodI sch n j hj
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) (by intro v hv; simp at hv ⊢; try omega))
      (fun v hv => by
        obtain ⟨l, hl, hv⟩ := cover_mv (k := k) (State := State) (m := m)
          ((tm.actionOf σ).workTapes i).2 v hv
        exact ⟨l, List.mem_append_right _ hl, hv⟩)⟩
    rcases List.mem_append.mp hl with hl | hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact goodT _ (by simp [arityF])
      · exact goodTC _ (by simp [arityF])
      · exact goodTsucc
    · exact good_mv _ l hl
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) (by intro v hv; simp at hv ⊢; try omega))
      (cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodTC _ (by simp [arityF])
    · exact goodTC _ (by simp [arityF])
    · exact goodTsucc

theorem good_tape (r : Rule) (hr : r ∈ tapeRules k State m) :
    GoodRule (k := k) (State := State) (m := m) sch n r := by
  simp only [tapeRules, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨i, s, -, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl | rfl | rfl⟩
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega))
      (cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodTC _ (by simp [arityF])
    · exact goodTC _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega))
      (cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodTC _ (by simp [arityF])
    · exact goodT _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact goodTC _ (by simp [arityF])
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega))
      (cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact goodTC' _ (by simp [arityF])
    · exact goodF sch n _ _ (by simp [arityF]; ring)
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega))
      (cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodTC _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega))
      (cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodF sch n _ _ (by simp [arityF])
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover_app
      (cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega))
      (cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodF sch n _ _ (by simp [arityF])

theorem good_ctrl (r : Rule) (hr : r ∈ ctrlRules tm m x) :
    GoodRule (k := k) (State := State) (m := m) sch x.length r := by
  simp only [ctrlRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range] at hr
  rcases hr with ((rfl | rfl | rfl | rfl | rfl) | ⟨o, -, rfl⟩) | ⟨j, hj, rfl | rfl⟩
  · refine ⟨by simp [symF, arityF], fun l hl => ?_,
      cover (List.mem_cons_of_mem _ List.mem_cons_self) (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact goodT _ (by simp [arityF])
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact goodT _ (by simp [arityF])
  · refine ⟨by simp [symInp], fun l hl => ?_, cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact goodT _ (by simp [arityF])
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact goodT _ (by simp [arityF])
  · refine ⟨by simp [symF, arityF], fun l hl => ?_,
      cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodT _ (by simp [arityF])
    · exact goodTsucc
  · refine ⟨by simp [symInp], fun l hl => ?_,
      cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact goodT _ (by simp [arityF])
    · exact goodI sch _ j hj
    · exact goodTsucc
  · refine ⟨by simp [symF, arityF], fun l hl => ?_, cover List.mem_cons_self (by intro v hv; simp at hv ⊢; try omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact goodI sch _ j hj

theorem good_all (r : Rule) (hr : r ∈ simRules tm m x) :
    GoodRule (k := k) (State := State) (m := m) sch x.length r := by
  simp only [simRules, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and] at hr
  rcases hr with ((((h | h) | h) | ⟨σ, h⟩) | h) | h
  · exact good_helper r h
  · exact good_loop r h
  · exact good_inpLoop r h
  · exact good_sit σ r h
  · exact good_tape r h
  · exact good_ctrl r h

/-- **The simulation program is well formed**, in both query classes. -/
theorem wf_simProg (L : QueryLang) (sch : Schema) :
    (simProg tm m x).WellFormed L sch := by
  intro r hr
  obtain ⟨hlen, hlit, hhead⟩ := good_all (sch := sch) r hr
  have hall : ∀ l ∈ r.body, l.AllowedIn L := fun l hl => by
    cases L
    · exact (hlit l hl).1
    · trivial
  refine ⟨hlen, fun l hl => ⟨hall l hl, (hlit l hl).2.1⟩, hhead, fun v hv => ?_, fun l hl S hS => ?_⟩
  · simp only [Rule.vars, List.mem_append, List.mem_flatMap] at hv
    rcases hv with hv | ⟨l, hl, hv⟩
    · obtain ⟨l, hl, hvl⟩ := hhead v hv
      exact ⟨l, hl, (hlit l hl).1, hvl⟩
    · exact ⟨l, hl, (hlit l hl).1, hv⟩
  · rcases (hlit l hl).2.2 S hS with ⟨s, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨⟨symF m s, vblk 0 (arityF m s), [atomF m s (vblk 0 (arityF m s))]⟩, ?_, rfl⟩
      simp only [simProg, simRules, List.mem_append]
      left; left; left; left; right
      exact List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩
    · refine ⟨⟨symInp k State m j, vT m, [atomI k State m j (vT m)]⟩, ?_, rfl⟩
      simp only [simProg, simRules, List.mem_append]
      left; left; left; right
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

end ProofSim
