import Proof.Rainworm.Proof.Sim

/-!
# The preamble, and correctness of the reduction

The rainworm `delta M l` creeps forever iff the machine `M` does not halt on input `l`.
-/

namespace RW.Sim

open Rainworm Turing Letter Mode Relation StateTransition

set_option linter.unusedSectionVars false

variable {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Fintype Λ] [DecidableEq Λ]
  [Inhabited Λ]

variable (M : TM0.Machine Γ Λ) (l : List Γ)

/-! ### The preamble -/

theorem finT_nxt (j : ℕ) (hj : j + 1 < l.length) :
    finT l ((nxt l j, normal) : St Γ Λ) = some (nxt l j) := by
  unfold nxt
  split_ifs with h
  · rfl
  · simp [finT]; omega

theorem rrun_pre (j : ℕ) (hj : j + 1 < l.length) : ∀ (cs : List (Cell Γ Λ)) (p : Cell Γ Λ),
    NoHead cs →
    rrun (mach M l) (cell p, normal) (cs.map cell ++ [pre j, raw]) =
      some (cell p :: cs.map cell ++ [cell (untag l j), nxt l j])
  | [], p, _ => by
    have h1 : (mach M l).rd (cell p, normal) (pre j) = some (cell p, (pre j, normal)) := by
      simp [mach, rdT]; omega
    have h2 : (mach M l).rd (pre j, normal) raw = some (cell (untag l j), (nxt l j, normal)) := by
      simp [mach, rdT]; omega
    have h3 : (mach M l).fin (nxt l j, normal) = some (nxt l j) := finT_nxt l j hj
    simp [rrun, h1, h2, h3]
  | x :: cs, p, hx => by
    simp only [noHead_cons] at hx
    have h1 : (mach M l).rd (cell p, normal) (cell x) = some (cell p, (cell x, normal)) := by
      simp [mach, rdT, rdC, hx.1, liftR]
    simp [rrun, h1, rrun_pre j hj cs x hx.2]

theorem cycle_pre (j : ℕ) (hj : j + 1 < l.length) (cs : List (Cell Γ Λ)) (hcs : NoHead cs) :
    cycle (mach M l) (cs.map cell ++ [pre j]) =
      some (cs.map cell ++ [cell (untag l j), nxt l j]) := by
  cases cs with
  | nil =>
    have h0 : consT M l (pre j) = some (pre j, normal) := by
      simp [consT]; omega
    have h2 : rdT M l (pre j, normal) raw = some (cell (untag l j), (nxt l j, normal)) := by
      simp [rdT]; omega
    have h3 : finT l ((nxt l j, normal) : St Γ Λ) = some (nxt l j) := finT_nxt l j hj
    simp [cycle, h0, rrun, h2, h3, mach]
  | cons c cs =>
    simp only [noHead_cons] at hcs
    have h0 : (mach M l).cons (cell c) = some (cell c, normal) := by
      simp [mach, consT, consC, hcs.1]
    have := rrun_pre M l j hj cs c hcs.2
    simp only [cycle, List.map_cons, List.cons_append, List.append_assoc, h0, Option.bind_some]
    simpa [mach] using this

theorem finT_first : finT l ((first l, normal) : St Γ Λ) = some (first l) := by
  unfold first
  split_ifs with h0 h1
  · rfl
  · rfl
  · simp only [finT]
    rw [if_pos (by omega)]

theorem cycle_empty : cycle (mach M l) [] = some [first l] := by
  simp [cycle, mach, consT, rrun, finT_first]

/-- The contents encoding the initial configuration. -/
def finC : List (Cell Γ Λ) :=
  if l.length = 0 then [(default, default, some (default, false))]
  else (List.range (l.length - 1)).map (untag l) ++ [headCell l (l.length - 1)]

theorem noHead_untag (j : ℕ) : NoHead ((List.range j).map (untag (Λ := Λ) l)) := by
  simp [NoHead, untag]

theorem lok_cells (cs : List (Cell Γ Λ)) : ∀ x ∈ cs.map cell, (mach M l).lok x := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  trivial

theorem reach_cycle {xs ys : List (Letter Γ Λ)} (hx : ∀ x ∈ xs, (mach M l).lok x)
    (h : cycle (mach M l) xs = some ys) :
    TransGen (Step (delta M l)) (cfg (xs.map cL)) (cfg (ys.map cL)) :=
  cycle_some (good M l) xs ys hx trivial h

theorem lok_pre (j : ℕ) (hj : j < l.length) :
    ∀ x ∈ ((List.range j).map (untag l)).map cell ++ [(pre j : Letter Γ Λ)],
      (mach M l).lok x := by
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact lok_cells M l _ x hx
  · exact hj

theorem reach_pre (j : ℕ) (hj : j + 1 < l.length) :
    Reach (delta M l) initial
      (cfg ((((List.range j).map (untag l)).map cell ++ [(pre j : Letter Γ Λ)]).map cL)) := by
  induction j with
  | zero =>
    have h := reach_cycle M l (xs := []) (by simp) (cycle_empty M l)
    have hf : first (Λ := Λ) l = pre 0 := by
      unfold first; rw [if_neg (by omega), if_neg (by omega)]
    rw [hf] at h
    exact ReflTransGen.head (init_step (good M l)) h.to_reflTransGen
  | succ j ih =>
    have ih := ih (by omega)
    have h := reach_cycle M l (lok_pre M l j (by omega)) (cycle_pre M l j (by omega) _
      (noHead_untag l j))
    have hn : nxt (Λ := Λ) l j = pre (j + 1) := by unfold nxt; rw [if_neg (by omega)]
    rw [hn] at h
    refine ih.trans (TransGen.to_reflTransGen ?_)
    convert h using 3
    simp [List.range_succ]

theorem reach_fin : Reach (delta M l) initial (cfg (((finC l).map (cell (Λ := Λ))).map cL)) := by
  by_cases h0 : l.length = 0
  · have h := reach_cycle M l (xs := []) (by simp) (cycle_empty M l)
    have hf : first (Λ := Λ) l = cell (default, default, some (default, false)) := by
      unfold first; rw [if_pos h0]
    rw [hf] at h
    have : finC (Λ := Λ) l = [(default, default, some (default, false))] := by
      unfold finC; rw [if_pos h0]
    rw [this]
    exact ReflTransGen.head (init_step (good M l)) h.to_reflTransGen
  · by_cases h1 : l.length = 1
    · have h := reach_cycle M l (xs := []) (by simp) (cycle_empty M l)
      have hf : first (Λ := Λ) l = cell (headCell l 0) := by
        unfold first; rw [if_neg h0, if_pos h1]
      rw [hf] at h
      have : finC (Λ := Λ) l = [headCell l 0] := by
        unfold finC; rw [if_neg h0, h1]; rfl
      rw [this]
      exact ReflTransGen.head (init_step (good M l)) h.to_reflTransGen
    · obtain ⟨j, hj⟩ : ∃ j, l.length = j + 2 := ⟨l.length - 2, by omega⟩
      have ih := reach_pre M l j (by omega)
      have h := reach_cycle M l (lok_pre M l j (by omega))
        (cycle_pre M l j (by omega) _ (noHead_untag l j))
      have hn : nxt (Λ := Λ) l j = cell (headCell l (j + 1)) := by
        unfold nxt; rw [if_pos (by omega)]
      rw [hn] at h
      refine ih.trans (TransGen.to_reflTransGen ?_)
      convert h using 3
      have : finC (Λ := Λ) l = (List.range (j + 1)).map (untag l) ++ [headCell l (j + 1)] := by
        unfold finC; rw [if_neg h0, hj]; rfl
      rw [this]
      simp [List.range_succ]

/-! ### The initial configuration -/

theorem init_nth (z : ℤ) : (Tape.mk₁ l).nth z = if 0 ≤ z then l.getI z.toNat else default := by
  rcases z with n | n
  · simp [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]
  · simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk'_left, ListBlank.nth_mk]

theorem getI_reverse (n : ℕ) (hn : n < l.length) :
    l.reverse.getI (l.length - 1 - n) = l.getI n := by
  rw [List.getI_eq_getElem _ (by simp; omega), List.getI_eq_getElem _ hn, List.getElem_reverse]
  congr 1; omega

theorem finC_getD (h0 : l.length ≠ 0) (n : ℕ) :
    ((finC (Λ := Λ) l).getD n dflt).1 = l.reverse.getI n ∧
      ((finC (Λ := Λ) l).getD n dflt).2.1 = default := by
  unfold finC
  rw [if_neg h0]
  rcases lt_trichotomy n (l.length - 1) with h | h | h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [untag]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [h, headCell]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp only [dflt, and_true]
    rw [List.getI_eq_default _ (by simp; omega)]

theorem rel_init : Rel (finC (Λ := Λ) l) (TM0.init l) := by
  by_cases h0 : l.length = 0
  · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
    have : finC (Λ := Λ) l = [(default, default, some (default, false))] := by
      unfold finC; rw [if_pos h0]
    rw [this]
    refine ⟨[], _, [], false, rfl, by simp, by simp, rfl, fun z => ?_⟩
    simp only [TM0.init, init_nth, hl, List.getI_nil, ite_self, val, posOf, List.length_nil,
      Bool.false_eq_true, ite_false, Nat.cast_zero, zero_add]
    split_ifs with hz
    · rcases (show z.toNat = 0 ∨ 0 < z.toNat by omega) with h | h
      · rw [h]; rfl
      · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
    · rcases (show (-z - 1).toNat = 0 ∨ 0 < (-z - 1).toNat by omega) with h | h
      · rw [h]; rfl
      · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
  · have hfin : finC (Λ := Λ) l = (List.range (l.length - 1)).map (untag l) ++
        [headCell l (l.length - 1)] := by
      unfold finC; rw [if_neg h0]
    refine ⟨(List.range (l.length - 1)).map (untag l), headCell l (l.length - 1), [], true,
      by rw [hfin], noHead_untag l _, by simp, rfl, fun z => ?_⟩
    simp only [TM0.init, init_nth, val, List.length_map, List.length_range, posOf, ite_true]
    split_ifs with hz hp hp
    · rw [(finC_getD l h0 _).2]
      exact List.getI_eq_default _ (by omega)
    · have := (finC_getD (Λ := Λ) l h0 (-(-((l.length - 1 : ℕ) : ℤ) - 1 + z) - 1).toNat).1
      rw [this, ← getI_reverse l z.toNat (by omega)]
      congr 1; omega
    · rw [(finC_getD l h0 _).2]
    · have := (finC_getD (Λ := Λ) l h0 (-(-((l.length - 1 : ℕ) : ℤ) - 1 + z) - 1).toNat).1
      rw [this, List.getI_eq_default _ (by simp; omega)]

/-! ### Correctness -/

theorem cycle_cells (cs : List (Cell Γ Λ)) (C : TM0.Cfg Γ Λ) (hR : Rel cs C) :
    cycle (mach M l) (cs.map cell) = (cycleC M cs).map (List.map cell) := by
  obtain ⟨A, h, B, t, rfl, -⟩ := hR
  cases A with
  | nil => exact cycle_lift M l h B
  | cons a A => exact cycle_lift M l a (A ++ h :: B)

theorem reach_of_reaches {C : TM0.Cfg Γ Λ} (h : Reaches (TM0.step M) (TM0.init l) C) :
    ∃ cs, Rel cs C ∧ Reach (delta M l) initial (cfg ((cs.map cell).map cL)) := by
  induction h with
  | refl => exact ⟨finC l, rel_init l, reach_fin M l⟩
  | @tail C C' _ hs ih =>
    obtain ⟨cs, hR, hr⟩ := ih
    obtain ⟨cs', hc, hR'⟩ := (sim M cs C hR).2 C' hs
    have := reach_cycle M l (lok_cells M l cs) (by rw [cycle_cells M l cs C hR, hc]; rfl)
    exact ⟨cs', hR', hr.trans this.to_reflTransGen⟩

theorem creeps_iff_not_halts : CreepsForever (delta M l) ↔ ¬ TM0.Halts M l := by
  constructor
  · rintro hc ⟨C, hC, hs⟩
    obtain ⟨cs, hR, hr⟩ := reach_of_reaches M l hC
    have hn := (sim M cs C hR).1 hs
    obtain ⟨w, hw, hst⟩ := cycle_none (good M l) (cs.map cell) (lok_cells M l cs) trivial
      (by rw [cycle_cells M l cs C hR, hn]; rfl)
    exact not_creeps_of_stuck (pf M l) (hr.trans hw) hst hc
  · intro hh
    apply creeps_of_unbounded (pf M l)
    have key : ∀ m, ∃ C cs n, Reaches (TM0.step M) (TM0.init l) C ∧ Rel cs C ∧ m ≤ n ∧
        Path (delta M l) n initial (cfg ((cs.map cell).map cL)) := by
      intro m
      induction m with
      | zero =>
        obtain ⟨n, hn⟩ := path_of_reach (reach_fin M l)
        exact ⟨_, _, n, ReflTransGen.refl, rel_init l, by omega, hn⟩
      | succ m ih =>
        obtain ⟨C, cs, n, hC, hR, hmn, hp⟩ := ih
        cases hs : TM0.step M C with
        | none => exact absurd ⟨C, hC, hs⟩ hh
        | some C' =>
          obtain ⟨cs', hc, hR'⟩ := (sim M cs C hR).2 C' hs
          have := reach_cycle M l (lok_cells M l cs) (by rw [cycle_cells M l cs C hR, hc]; rfl)
          obtain ⟨n', hn', hp'⟩ := path_of_transGen this
          exact ⟨C', cs', n + n', hC.tail (by simp [hs]), hR', by omega, path_trans hp hp'⟩
    intro m
    obtain ⟨C, cs, n, -, -, hmn, hp⟩ := key m
    exact ⟨n, hmn, _, hp⟩

theorem isYes_iff : IsYes (delta M l) ↔ ¬ (TM0.eval M l).Dom := by
  rw [TM0.eval_dom_iff, ← creeps_iff_not_halts]
  exact ⟨fun h => h.2, fun h => ⟨pf M l, h⟩⟩

end RW.Sim
