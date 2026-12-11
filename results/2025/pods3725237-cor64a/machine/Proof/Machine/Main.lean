import Proof.Machine.Step

/-!
# Tilings and runs of the machine

`ProofMachine.tiles_iff`: the tile system of a machine has a tiling of width `2 ^ m` from the
initial row of the input `x` iff the machine halts on `x` with output `[false]` (provided the
heads stay well inside the rows).
-/

set_option linter.unusedSectionVars false

namespace ProofMachine

open Turing ProofTiling

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)
variable {x : List Bool}

/-! ### A row is determined by its own part -/

/-- Same own part. -/
def SameOwn (σ σ' : Letter k State) : Prop :=
  σ.st = σ'.st ∧ σ.ov = σ'.ov ∧ σ.isym = σ'.isym ∧ σ.ifl = σ'.ifl ∧ σ.cnt = σ'.cnt ∧ σ.fl = σ'.fl

theorem sameOwn_of_V {σ σ' σ'' : Letter k State} (h1 : V tm σ σ') (h2 : V tm σ σ'') :
    SameOwn σ' σ'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm,
    a5.trans b5.symm, a6.trans b6.symm⟩

theorem ok_of_H {W : ℕ} (hW : 2 ≤ W) {ρ : ℕ → Letter k State}
    (hH : ∀ a, a + 1 < W → H (ρ a) (ρ (a + 1))) : ∀ a < W, Ok (ρ a) := by
  intro a ha
  by_cases h : a + 1 < W
  · exact (hH a h).1
  · have := (hH (a - 1) (by omega)).2.1
    rwa [show a - 1 + 1 = a by omega] at this

theorem glob_const {W : ℕ} {ρ : ℕ → Letter k State}
    (hH : ∀ a, a + 1 < W → H (ρ a) (ρ (a + 1))) :
    ∀ a < W, (ρ a).inR = (ρ 0).inR ∧ (ρ a).rd = (ρ 0).rd := by
  intro a
  induction a with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ a ih =>
    intro ha
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨-, -, -, e1, e2, -⟩ := hH a ha
    exact ⟨e1.symm.trans h1, e2.symm.trans h2⟩

theorem row_unique {W : ℕ} (hW : 2 ≤ W) {ρ ρ' : ℕ → Letter k State}
    (hown : ∀ a < W, SameOwn (ρ a) (ρ' a))
    (hH : ∀ a, a + 1 < W → H (ρ a) (ρ (a + 1))) (hH' : ∀ a, a + 1 < W → H (ρ' a) (ρ' (a + 1)))
    (hEL : EL (ρ 0)) (hEL' : EL (ρ' 0)) (hER : ER (ρ (W - 1))) (hER' : ER (ρ' (W - 1)))
    (hhead : ∀ i, ∃ a < W, (ρ' a).fl i = true) (hihead : ∃ a < W, (ρ' a).ifl = true) :
    ∀ a < W, ρ a = ρ' a := by
  have hok := ok_of_H hW hH
  have hok' := ok_of_H hW hH'
  have hg := glob_const hH
  have hg' := glob_const hH'
  -- the symbols read
  have hrd : ∀ a < W, (ρ a).rd = (ρ' a).rd := by
    intro a ha
    funext i
    obtain ⟨b, hb, hbi⟩ := hhead i
    obtain ⟨-, -, -, -, e5, e6⟩ := hown b hb
    have h1 : (ρ b).fl i = true := by rw [e6]; exact hbi
    have h2 := (hok b hb).1 i h1
    have h3 := (hok' b hb).1 i hbi
    rw [(hg a ha).2, (hg' a ha).2, ← (hg b hb).2, ← (hg' b hb).2, h2, h3, e5]
  have hinR : ∀ a < W, (ρ a).inR = (ρ' a).inR := by
    intro a ha
    obtain ⟨b, hb, hbi⟩ := hihead
    obtain ⟨-, -, e3, e4, -, -⟩ := hown b hb
    have h1 : (ρ b).ifl = true := by rw [e4]; exact hbi
    have h2 := (hok b hb).2 h1
    have h3 := (hok' b hb).2 hbi
    rw [(hg a ha).1, (hg' a ha).1, ← (hg b hb).1, ← (hg' b hb).1, h2, h3, e3]
  intro a ha
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hown a ha
  -- the neighbour fields
  have hL : (ρ a).flL = (ρ' a).flL ∧ (ρ a).iflL = (ρ' a).iflL := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact ⟨hEL.2.trans hEL'.2.symm, hEL.1.trans hEL'.1.symm⟩
    · obtain ⟨_, _, _, _, _, _, _, _, f1, f2⟩ := hH (a - 1) (by omega)
      obtain ⟨_, _, _, _, _, _, _, _, g1, g2⟩ := hH' (a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega] at f1 f2 g1 g2
      obtain ⟨-, -, -, o4, -, o6⟩ := hown (a - 1) (by omega)
      exact ⟨f1.trans (o6.trans g1.symm), f2.trans (o4.trans g2.symm)⟩
  have hR : (ρ a).flR = (ρ' a).flR ∧ (ρ a).iflR = (ρ' a).iflR := by
    by_cases h : a + 1 < W
    · obtain ⟨_, _, _, _, _, _, f1, f2, _, _⟩ := hH a h
      obtain ⟨_, _, _, _, _, _, g1, g2, _, _⟩ := hH' a h
      obtain ⟨-, -, -, o4, -, o6⟩ := hown (a + 1) h
      exact ⟨f1.trans (o6.trans g1.symm), f2.trans (o4.trans g2.symm)⟩
    · have : a = W - 1 := by omega
      subst this
      exact ⟨hER.2.trans hER'.2.symm, hER.1.trans hER'.1.symm⟩
  exact Letter.ext e1 (hinR a ha) (hrd a ha) e2 e3 e4 hL.2 hR.2 e5 e6 hL.1 hR.1

theorem dec_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q :=
  decide_eq_decide.2 h

/-! ### The initial row -/

theorem inputSymbol_init (q₀ : State) :
    (Cfg.init q₀ x : Cfg k Bool State x).inputSymbol = x.head? := by
  rw [inputSymbol_eq]
  simp only [Cfg.init, Fin.val_one', Nat.one_mod_eq_one]
  rcases x with _ | ⟨b, x⟩
  · simp [isymAt, ISym.read]
  · simp only [isymAt]
    split_ifs <;> simp_all [ISym.read] <;> omega

theorem rep_init (q₀ : State) {m : ℕ} (hm : 2 ≤ m) (hc : x.length + 4 ≤ 2 ^ (m - 1)) (a : ℕ)
    (ha : a < 2 ^ m) :
    rep (2 ^ (m - 1)) (2 ^ m) (Cfg.init q₀ x : Cfg k Bool State x) a =
      initRow m (blank q₀ x) (preL q₀ x) a := by
  have hW := two_pow_eq (m := m) (by omega)
  set c := 2 ^ (m - 1) with hcdef
  have hc0 : c0 m = c - 1 := rfl
  have hlenp : (preL q₀ x : List (Letter k State)).length = x.length + 4 := by simp [preL]
  -- the tile, as a function of the relative position
  have key : ∀ z : ℤ, z = (a : ℤ) - c →
      rep c (2 ^ m) (Cfg.init q₀ x : Cfg k Bool State x) a = initLetter q₀ x z := by
    intro z hz
    apply Letter.ext
    · rfl
    · exact inputSymbol_init q₀
    · rfl
    · rfl
    · simp only [rep, initLetter, hz]
    · simp only [rep, initLetter, Cfg.init, Fin.val_one]; apply dec_eq; push_cast; omega
    · simp only [rep, initLetter, Cfg.init, Fin.val_one]; apply dec_eq; push_cast; omega
    · simp only [rep, initLetter, Cfg.init, Fin.val_one]; apply dec_eq; push_cast; omega
    · rfl
    · funext i; simp only [rep, initLetter, Cfg.init]; apply dec_eq; push_cast; omega
    · funext i; simp only [rep, initLetter, Cfg.init]; apply dec_eq; push_cast; omega
    · funext i; simp only [rep, initLetter, Cfg.init]; apply dec_eq; push_cast; omega
  unfold initRow
  split_ifs with h
  · rw [key ((a : ℤ) - c) rfl, preL, hc0, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map]
    congr 1
    simp
    omega
  · rw [key ((a : ℤ) - c) rfl, blank]
    have hout : (a : ℤ) - c < -1 ∨ (a : ℤ) - c > x.length + 2 := by
      rw [hc0, hlenp] at h; omega
    apply Letter.ext <;> simp only [initLetter]
    · simp only [isymAt]; split_ifs <;> first | rfl | omega
    · apply dec_eq; omega
    · apply dec_eq; omega
    · apply dec_eq; omega
    · funext i; apply dec_eq; omega
    · funext i; apply dec_eq; omega
    · funext i; apply dec_eq; omega

/-! ### Heads stay inside the rows -/

theorem bnd_of_space {s c : ℕ} (h : tm.RunsInSpace x s) (hs : s + 2 ≤ c) (t : ℕ) :
    Bnd c (tm.runFrom (tm.initCfg x) t) := by
  intro i
  have hsp := MultiTapeTM.space_le_of_runsInSpace h t
  have hw := MultiTapeNTM.RunPath.inWindow_of_space_le
    (p := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) t) (fun _ => rfl) hsp
  have h1 := hw _ (RelSeries.last_mem _) i
  rw [mem_window, MultiTapeNTM.RunPath.last_ofDeterministic] at h1
  have h2 : |(tm.runFrom (tm.initCfg x) t).workTapePos i| ≤ s := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  omega

/-! ### The main equivalence -/

theorem runFrom_succ' (t : ℕ) :
    tm.runFrom (tm.initCfg x) (t + 1) = tm.step (tm.runFrom (tm.initCfg x) t) :=
  Function.iterate_succ_apply' _ _ _

theorem tiles_iff {m : ℕ} (hm : 2 ≤ m) (hc : x.length + 4 ≤ 2 ^ (m - 1))
    (hbnd : ∀ t, Bnd (2 ^ (m - 1)) (tm.runFrom (tm.initCfg x) t)) :
    Tiles (sys tm) m (blank tm.q₀ x) (preL tm.q₀ x) ↔
      ∃ T, (tm.runFrom (tm.initCfg x) T).state = none ∧
        (tm.runFrom (tm.initCfg x) T).output = [false] := by
  have hW := two_pow_eq (m := m) (by omega)
  set c := 2 ^ (m - 1) with hcdef
  have hW2 : 2 ≤ 2 ^ m := by omega
  constructor
  · rintro ⟨T, hT, r, h0, hH, hE, hV, hacc⟩
    have hrow : ∀ t ≤ T, ∀ a < 2 ^ m,
        r t a = rep c (2 ^ m) (tm.runFrom (tm.initCfg x) t) a := by
      intro t
      induction t with
      | zero =>
        intro _ a ha
        rw [h0 a ha]
        exact (rep_init tm.q₀ hm hc a ha).symm
      | succ t ih =>
        intro ht
        set cfg := tm.runFrom (tm.initCfg x) (t + 1) with hcfg
        apply row_unique hW2 (ρ := r (t + 1)) (ρ' := rep c (2 ^ m) cfg)
        · intro a ha
          have h1 := hV t (by omega) a ha
          rw [ih (by omega) a ha] at h1
          have h2 := rep_V tm (tm.runFrom (tm.initCfg x) t) hc hW (hbnd t) a ha
          rw [← runFrom_succ'] at h2
          exact sameOwn_of_V tm h1 h2
        · exact hH (t + 1) ht
        · exact fun a ha => rep_H _ a ha
        · exact (hE (t + 1) ht).1
        · exact rep_EL _
        · exact (hE (t + 1) ht).2
        · exact rep_ER _ (by omega)
        · intro i
          have hb : |cfg.workTapePos i| + 2 ≤ (c : ℤ) := hbnd (t + 1) i
          have h3 := le_abs_self (cfg.workTapePos i)
          have h4 := neg_abs_le (cfg.workTapePos i)
          refine ⟨((c : ℤ) + cfg.workTapePos i).toNat, by omega, ?_⟩
          simp only [rep, decide_eq_true_eq]
          omega
        · have hj := cfg.inputPos.isLt
          refine ⟨c + cfg.inputPos.val, by omega, ?_⟩
          simp only [rep, decide_eq_true_eq]
          push_cast; omega
    have h := hrow T le_rfl 0 (by omega)
    rw [h] at hacc
    obtain ⟨h1, h2⟩ := hacc
    exact ⟨T, h1, OutView.ofList_eq_one_iff.1 h2⟩
  · rintro ⟨T₀, h1, h2⟩
    refine ⟨T₀ + 1, by omega, fun t a => rep c (2 ^ m) (tm.runFrom (tm.initCfg x) t) a, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro a ha; exact rep_init tm.q₀ hm hc a ha
    · intro t _ a ha; exact rep_H _ a ha
    · intro t _; exact ⟨rep_EL _, rep_ER _ (by omega)⟩
    · intro t _ a ha
      simp only
      rw [runFrom_succ']
      exact rep_V tm _ hc hW (hbnd t) a ha
    · have e : tm.runFrom (tm.initCfg x) (T₀ + 1) = tm.runFrom (tm.initCfg x) T₀ :=
        MultiTapeTM.runFrom_eq_of_halt tm _ (by omega) h1
      show Acc (rep c (2 ^ m) (tm.runFrom (tm.initCfg x) (T₀ + 1)) 0)
      rw [e]
      exact ⟨h1, by show OutView.ofList _ = _; rw [h2]; rfl⟩

end ProofMachine
