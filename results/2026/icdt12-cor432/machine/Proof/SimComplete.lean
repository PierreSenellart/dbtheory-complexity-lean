import Proof.SimSound

/-!
# Completeness of the simulation program: every intended fact is derived
-/

namespace ProofSim

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {tm : MultiTapeTM k Bool State} {m : ℕ} {x : List Bool} {J : Set Fact}

/-- What a body literal needs, for a rule to fire. -/
def LitOK (P : Program) (J : Set Fact) (ν : ℕ → ℕ) : Literal → Prop
  | .idb S ts => Derives P J S (ts.map (Term.eval ν))
  | l => l.HoldsExt J ν

theorem fire {P : Program} {r : Rule} (hr : r ∈ P.rules) (ν : ℕ → ℕ)
    (H : ∀ l ∈ r.body, LitOK P J ν l) : Derives P J r.headSym (r.headVars.map ν) := by
  refine Derives.rule r hr ν (fun S ts hl => H _ hl) (fun l hl => ?_)
  have := H l hl
  cases l <;> first | exact this | trivial

theorem fire' {P : Program} (r : Rule) (hr : r ∈ P.rules) (ν : ℕ → ℕ)
    (H : ∀ l ∈ r.body, LitOK P J ν l) {S : IdbSym} {a : List ℕ} (hS : r.headSym = S)
    (ha : r.headVars.map ν = a) : Derives P J S a := hS ▸ ha ▸ fire hr ν H

@[simp] theorem litOK_atomF {P : Program} {ν : ℕ → ℕ} {s : FSym k State} {vs : List ℕ} :
    LitOK P J ν (atomF m s vs) ↔ Derives P J (symF m s) (vs.map ν) := by
  simp only [LitOK, atomF, map_tms]

@[simp] theorem litOK_atomI {P : Program} {ν : ℕ → ℕ} {j : ℕ} {vs : List ℕ} :
    LitOK P J ν (atomI k State m j vs) ↔ Derives P J (symInp k State m j) (vs.map ν) := by
  simp only [LitOK, atomI, map_tms]

@[simp] theorem litOK_eqc {P : Program} {ν : ℕ → ℕ} {v c : ℕ} :
    LitOK P J ν (eqc v c) ↔ ν v = c := Iff.rfl

@[simp] theorem litOK_eqv {P : Program} {ν : ℕ → ℕ} {u v : ℕ} :
    LitOK P J ν (eqv u v) ↔ ν u = ν v := Iff.rfl

theorem mem_rules {r : Rule} (h : r ∈ simRules tm m x) : r ∈ (simProg tm m x).rules := h

/-! ### The helper facts -/

theorem helper_mem {r : Rule} (h : r ∈ helperRules k State m) : r ∈ (simProg tm m x).rules := by
  simp only [simProg, simRules, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

theorem der_bit {v : ℕ} (hv : v ≤ 1) :
    Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.bit) [v] := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
  · exact fire' ⟨symF m FSym.bit, [0], [eqc 0 0]⟩
      (helper_mem (by simp [helperRules, bitRules])) (fun _ => 0) (by simp) rfl rfl
  · exact fire' ⟨symF m FSym.bit, [0], [eqc 0 1]⟩
      (helper_mem (by simp [helperRules, bitRules])) (fun _ => 1) (by simp) rfl rfl

theorem der_tzero : Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.tzero) (bitsR m 0) := by
  refine fire' (zeroRule (symF m FSym.tzero) m) (helper_mem (by simp [helperRules])) (fun _ => 0)
    ?_ rfl ?_
  · intro l hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    rfl
  · simp only [zeroRule, map_vblk, bitsR_zero]

/-- The assignment of the bits of two numbers to two blocks of `w` variables. -/
def asgBits (w u v : ℕ) : ℕ → ℕ := fun p => if p < w then u / 2 ^ p % 2 else v / 2 ^ (p - w) % 2

theorem asgBits_head (w u v : ℕ) :
    (vblk 0 (2 * w)).map (asgBits w u v) = bitsR w u ++ bitsR w v := by
  rw [vblk_two]
  congr 1
  · simp only [bitsR]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    simp [asgBits, hi]
  · simp only [bitsR]
    refine List.map_congr_left fun i hi => ?_
    simp [asgBits]

theorem der_succ_aux {S : IdbSym} {w : ℕ} (hmem : ∀ r ∈ succRules k State m S w,
    r ∈ (simProg tm m x).rules) {v : ℕ} (hv : v + 1 < 2 ^ w) :
    Derives (simProg tm m x) J S (bitsR w v ++ bitsR w (v + 1)) := by
  obtain ⟨j, hj, hp⟩ := exists_succPat w v hv
  refine fire' _ (hmem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    (asgBits w v (v + 1)) ?_ rfl (asgBits_head w v (v + 1))
  intro l hl
  simp only [List.mem_flatMap, List.mem_range] at hl
  obtain ⟨i, hi, hl⟩ := hl
  obtain ⟨h1, h2, h3⟩ := hp i hi
  have e1 : asgBits w v (v + 1) i = v / 2 ^ i % 2 := by simp [asgBits, hi]
  have e2 : asgBits w v (v + 1) (w + i) = (v + 1) / 2 ^ i % 2 := by simp [asgBits]
  split_ifs at hl with ha hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp only [litOK_eqc, e1]; exact (h1 ha).1
    · simp only [litOK_eqc, e2]; exact (h1 ha).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp only [litOK_eqc, e1]; exact (h2 hb).1
    · simp only [litOK_eqc, e2]; exact (h2 hb).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hji : j < i := by omega
    rcases hl with rfl | rfl
    · simp only [bitAtom, litOK_atomF, List.map_cons, List.map_nil, e1]
      exact der_bit (h3 hji).1
    · simp only [litOK_eqv, e1, e2]; exact (h3 hji).2.symm

theorem der_tsucc {v : ℕ} (hv : v + 1 < 2 ^ m) :
    Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.tsucc) (bitsR m v ++ bitsR m (v + 1)) :=
  der_succ_aux (fun r hr => helper_mem (by simp only [helperRules, List.mem_append]; tauto)) hv

theorem der_csucc {v : ℕ} (hv : v + 1 < 2 ^ (m + 1)) :
    Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.csucc) (bitsR (m + 1) v ++ bitsR (m + 1) (v + 1)) :=
  der_succ_aux (fun r hr => helper_mem (by simp only [helperRules, List.mem_append]; tauto)) hv

theorem der_cdiff {u v : ℕ} (hu : u < 2 ^ (m + 1)) (hv : v < 2 ^ (m + 1)) (huv : u ≠ v) :
    Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.cdiff) (bitsR (m + 1) u ++ bitsR (m + 1) v) := by
  set w := m + 1
  obtain ⟨j, hj, hne⟩ : ∃ j < w, u / 2 ^ j % 2 ≠ v / 2 ^ j % 2 := by
    by_contra hall
    push Not at hall
    apply huv
    refine bitsR_injective hu hv ?_
    simp only [bitsR]
    exact List.map_congr_left fun i hi => hall i (List.mem_range.mp hi)
  have hb : ∀ p < 2 * w, asgBits w u v p ≤ 1 := by
    intro p _
    simp only [asgBits]
    split_ifs <;> omega
  have hmem : ∀ r ∈ diffRules k State m (symF (k := k) (State := State) m FSym.cdiff) w, r ∈ (simProg tm m x).rules :=
    fun r hr => helper_mem (by simp only [helperRules, List.mem_append]; tauto)
  have e1 : asgBits w u v j = u / 2 ^ j % 2 := by simp [asgBits, hj]
  have e2 : asgBits w u v (w + j) = v / 2 ^ j % 2 := by simp [asgBits]
  have hbits : ∀ l ∈ (List.range (2 * w)).map (bitAtom k State m),
      LitOK (simProg tm m x) J (asgBits w u v) l := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    simp only [bitAtom, litOK_atomF, List.map_cons, List.map_nil]
    exact der_bit (hb p (List.mem_range.mp hp))
  rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with h0 | h0
  · refine fire' ⟨symF m FSym.cdiff, vblk 0 (2 * w), (List.range (2 * w)).map (bitAtom k State m) ++
      [eqc j 0, eqc (w + j) 1]⟩ (hmem _ (by
      simp only [diffRules, List.mem_flatMap, List.mem_range]
      exact ⟨j, hj, by simp⟩)) (asgBits w u v) ?_ rfl (asgBits_head w u v)
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hbits l hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp only [litOK_eqc, e1]; exact h0
      · simp only [litOK_eqc, e2]; omega
  · refine fire' ⟨symF m FSym.cdiff, vblk 0 (2 * w), (List.range (2 * w)).map (bitAtom k State m) ++
      [eqc j 1, eqc (w + j) 0]⟩ (hmem _ (by
      simp only [diffRules, List.mem_flatMap, List.mem_range]
      exact ⟨j, hj, by simp⟩)) (asgBits w u v) ?_ rfl (asgBits_head w u v)
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hbits l hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp only [litOK_eqc, e1]; exact h0
      · simp only [litOK_eqc, e2]; omega

theorem der_coff : Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.coff) (bitsR (m + 1) (2 ^ m)) := by
  refine fire' (offRule k State m) (helper_mem (by simp [helperRules]))
    (fun p => if p = m then 1 else 0) ?_ rfl ?_
  · intro l hl
    simp only [offRule, List.mem_map, List.mem_range] at hl
    obtain ⟨i, -, rfl⟩ := hl
    simp
  · simp only [offRule, map_vblk, zero_add, bitsR_two_pow]

theorem der_call {c : ℕ} (_hc : c < 2 ^ (m + 1)) :
    Derives (simProg tm m x) J (symF (k := k) (State := State) m FSym.call) (bitsR (m + 1) c) := by
  refine fire' (allRule k State m (symF m FSym.call) (m + 1)) (helper_mem (by simp [helperRules]))
    (fun p => c / 2 ^ p % 2) ?_ rfl ?_
  · intro l hl
    simp only [allRule, List.mem_map, List.mem_range] at hl
    obtain ⟨i, -, rfl⟩ := hl
    simp only [bitAtom, litOK_atomF, List.map_cons, List.map_nil]
    exact der_bit (by omega)
  · simp [allRule, map_vblk, bitsR]


/-! ### Rule membership -/

theorem sit_mem (σ : Situation k State) {r : Rule} (h : r ∈ sitRules tm m x.length σ) :
    r ∈ (simProg tm m x).rules := by
  simp only [simProg, simRules, List.mem_append, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨σ, h⟩))

theorem tape_mem {r : Rule} (h : r ∈ tapeRules k State m) : r ∈ (simProg tm m x).rules := by
  simp only [simProg, simRules, List.mem_append]
  exact Or.inl (Or.inr h)

theorem ctrl_mem {r : Rule} (h : r ∈ ctrlRules tm m x) : r ∈ (simProg tm m x).rules := by
  simp only [simProg, simRules, List.mem_append]
  exact Or.inr h

/-! ### Assignments -/

/-- The assignment of times `t`, `t'` and columns `c`, `c'`. -/
def asgTC (m t t' c c' : ℕ) : ℕ → ℕ := asg4 (bitsR m t) (bitsR m t') (bitsR (m + 1) c) (bitsR (m + 1) c')

@[simp] theorem asgTC_vT (t t' c c' : ℕ) : (vT m).map (asgTC m t t' c c') = bitsR m t :=
  asg4_vT (by simp)
@[simp] theorem asgTC_vT' (t t' c c' : ℕ) : (vT' m).map (asgTC m t t' c c') = bitsR m t' :=
  asg4_vT' (by simp) (by simp)
@[simp] theorem asgTC_vC (t t' c c' : ℕ) : (vC m).map (asgTC m t t' c c') = bitsR (m + 1) c :=
  asg4_vC (by simp) (by simp) (by simp)
@[simp] theorem asgTC_vC' (t t' c c' : ℕ) : (vC' m).map (asgTC m t t' c c') = bitsR (m + 1) c' :=
  asg4_vC' (by simp) (by simp) (by simp) (by simp)

/-! ### The features at one time -/

open Turing.MultiTapeTM.Feature

variable (tm m x J) in
/-- The basic features at time `t` are derived. -/
def Basic (t : ℕ) : Prop :=
  (∀ q, (state q).Holds (run tm x t) →
    Derives (simProg tm m x) J (symF m (FSym.st (k := k) q)) (bitsR m t)) ∧
  (∀ o, (out o).Holds (run tm x t) →
    Derives (simProg tm m x) J (symF m (FSym.out (k := k) (State := State) o)) (bitsR m t)) ∧
  (∀ j, (inPos j).Holds (run tm x t) →
    Derives (simProg tm m x) J (symInp k State m j) (bitsR m t)) ∧
  (∀ (i : Fin k) (c : ℕ), c < 2 ^ (m + 1) → (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t) →
    Derives (simProg tm m x) J (symF m (FSym.hd (State := State) i)) (bitsR m t ++ bitsR (m + 1) c)) ∧
  (∀ (i : Fin k) (c : ℕ) (s : Option Bool), c < 2 ^ (m + 1) →
    (cell i ((c : ℤ) - 2 ^ m) s).Holds (run tm x t) →
    Derives (simProg tm m x) J (symF m (FSym.cl (State := State) i s)) (bitsR m t ++ bitsR (m + 1) c))

/-- The column of a work head. -/
noncomputable def hcol (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) (t : ℕ) (i : Fin k) :
    ℕ := ((run tm x t).workTapePos i + 2 ^ m).toNat

theorem hcol_spec {t : ℕ} (ht : t < 2 ^ m) (i : Fin k) :
    hcol tm m x t i < 2 ^ (m + 1) ∧ ((hcol tm m x t i : ℕ) : ℤ) - 2 ^ m = (run tm x t).workTapePos i := by
  have hb := head_abs (tm := tm) (x := x) t i
  rw [abs_le] at hb
  have h2 : ((2 : ℕ) ^ m : ℤ) = 2 ^ m := by push_cast; rfl
  have ht' : (t : ℤ) < 2 ^ m := by exact_mod_cast ht
  unfold hcol
  constructor
  · have : (run tm x t).workTapePos i + 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have h0 : 0 ≤ (run tm x t).workTapePos i + 2 ^ m := by omega
    have := Int.toNat_lt_toNat (by positivity) |>.mpr this
    simpa [Int.toNat_pow_of_nonneg] using this
  · rw [Int.toNat_of_nonneg (by omega)]; ring

theorem aux_inr {t : ℕ} (hB : Basic tm m x J t) (a : Option Bool)
    (h : (inRead a).Holds (run tm x t)) :
    Derives (simProg tm m x) J (symF m (FSym.inr (k := k) (State := State) a)) (bitsR m t) := by
  obtain ⟨j, hj, hp, rfl⟩ := (holds_inRead_iff a).mp h
  refine fire' ⟨symF m (.inr (inputAt x j)), vT m, [atomI k State m j (vT m)]⟩
    (ctrl_mem (by
      simp only [ctrlRules, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨j, Finset.mem_range.mp hj, by simp⟩)) (asgTC m t t 0 0) ?_ rfl (asgTC_vT ..)
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  rw [litOK_atomI, asgTC_vT]
  exact hB.2.2.1 j hp

theorem aux_wr {t : ℕ} (ht : t < 2 ^ m) (hB : Basic tm m x J t) (i : Fin k) (s : Option Bool)
    (h : (read i s).Holds (run tm x t)) :
    Derives (simProg tm m x) J (symF m (FSym.wr (State := State) i s)) (bitsR m t) := by
  obtain ⟨hc, hcz⟩ := hcol_spec (tm := tm) (x := x) ht i
  refine fire' ⟨symF m (.wr i s), vT m, [atomF m (.hd i) (vT m ++ vC m),
      atomF m (.cl i s) (vT m ++ vC m)]⟩
    (tape_mem (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨s, Feature.mem_symbols s, by
        simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))⟩⟩)))
    (asgTC m t t (hcol tm m x t i) 0) ?_ rfl (asgTC_vT ..)
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]
  · exact hB.2.2.2.1 i _ hc (by simp only [holds_head]; rw [hcz])
  · refine hB.2.2.2.2 i _ s hc ?_
    simp only [holds_cell]; rw [hcz]; exact h

theorem aux_sit {t : ℕ} (ht : t < 2 ^ m) (hB : Basic tm m x J t) (σ : Situation k State)
    (h : (Feature.sit σ).Holds (run tm x t)) :
    Derives (simProg tm m x) J (symF m (FSym.sit σ)) (bitsR m t) := by
  obtain ⟨hst, hin, hrd⟩ := (holds_sit_iff σ).mp h
  refine fire' ⟨symF m (.sit σ), vT m, [atomF m (.st (some σ.1)) (vT m),
      atomF m (.inr σ.2.1) (vT m)] ++ (List.finRange k).map (fun i => atomF m (.wr i (σ.2.2 i)) (vT m))⟩
    (sit_mem σ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ List.mem_cons_self)))))
    (asgTC m t t 0 0) ?_ rfl (asgTC_vT ..)
  intro l hl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_finRange, true_and] at hl
  rcases hl with (rfl | rfl) | ⟨i, rfl⟩ <;> rw [litOK_atomF, asgTC_vT]
  · exact hB.1 _ hst
  · exact aux_inr hB _ hin
  · exact aux_wr ht hB i _ (hrd i)

theorem aux_nhd {t : ℕ} (ht : t < 2 ^ m) (hB : Basic tm m x J t) (i : Fin k) {c : ℕ}
    (hc : c < 2 ^ (m + 1)) (h : ¬ (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t)) :
    Derives (simProg tm m x) J (symF m (FSym.nhd (State := State) i)) (bitsR m t ++ bitsR (m + 1) c) := by
  obtain ⟨hc0, hcz⟩ := hcol_spec (tm := tm) (x := x) ht i
  have hne : c ≠ hcol tm m x t i := by
    rintro rfl
    exact h (by simp only [holds_head]; rw [hcz])
  refine fire' ⟨symF m (.nhd i), vT m ++ vC m, [atomF m (.hd i) (vT m ++ vC' m),
      atomF m .cdiff (vC m ++ vC' m)]⟩
    (tape_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by
      simp only [List.mem_cons]; exact Or.inl rfl⟩)))
    (asgTC m t t c (hcol tm m x t i)) ?_ rfl
    (by simp only [List.map_append, asgTC_vT, asgTC_vC])
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rw [litOK_atomF, List.map_append]
  · rw [asgTC_vT, asgTC_vC']
    exact hB.2.2.2.1 i _ hc0 (by simp only [holds_head]; rw [hcz])
  · rw [asgTC_vC, asgTC_vC']
    exact der_cdiff hc hc0 hne


theorem run_zero : run tm x 0 = tm.initCfg x := rfl

theorem basic_zero : Basic tm m x J 0 := by
  have h0 : (0 : ℕ) < 2 ^ m := by positivity
  refine ⟨fun q hq => ?_, fun o ho => ?_, fun j hj => ?_, fun i c hc hh => ?_, fun i c s hc hcl => ?_⟩
  · have : q = some tm.q₀ := by
      simp only [holds_state, run_zero, MultiTapeNTM.initCfg, Cfg.init] at hq; exact hq.symm
    subst this
    refine fire' ⟨symF m (.st (some tm.q₀)), vT m, [atomF m .tzero (vT m)]⟩
      (ctrl_mem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self)))) (asgTC m 0 0 0 0) ?_ rfl (asgTC_vT ..)
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    rw [litOK_atomF, asgTC_vT]; exact der_tzero
  · have : o = .empty := by
      simp only [holds_out, run_zero, MultiTapeNTM.initCfg, Cfg.init] at ho; exact ho.symm
    subst this
    refine fire' ⟨symF m (.out .empty), vT m, [atomF m .tzero (vT m)]⟩
      (ctrl_mem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      (asgTC m 0 0 0 0) ?_ rfl (asgTC_vT ..)
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    rw [litOK_atomF, asgTC_vT]; exact der_tzero
  · have : j = 1 := by
      simp only [holds_inPos, run_zero, MultiTapeNTM.initCfg, Cfg.init] at hj; simpa using hj.symm
    subst this
    refine fire' ⟨symInp k State m 1, vT m, [atomF m .tzero (vT m)]⟩
      (ctrl_mem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      (asgTC m 0 0 0 0) ?_ rfl (asgTC_vT ..)
    intro l hl; simp only [List.mem_singleton] at hl; subst hl
    rw [litOK_atomF, asgTC_vT]; exact der_tzero
  · have : c = 2 ^ m := by
      simp only [holds_head, run_zero, MultiTapeNTM.initCfg, Cfg.init] at hh
      have : ((c : ℕ) : ℤ) = 2 ^ m := by omega
      exact_mod_cast this
    subst this
    refine fire' ⟨symF m (.hd i), vT m ++ vC m, [atomF m .tzero (vT m), atomF m .coff (vC m)]⟩
      (tape_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))
      (asgTC m 0 0 (2 ^ m) 0) ?_ rfl (by simp only [List.map_append, asgTC_vT, asgTC_vC])
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [litOK_atomF, asgTC_vT]; exact der_tzero
    · rw [litOK_atomF, asgTC_vC]; exact der_coff
  · have : s = none := by
      simp only [holds_cell, run_zero, MultiTapeNTM.initCfg, Cfg.init] at hcl; exact hcl.symm
    subst this
    refine fire' ⟨symF m (.cl i none), vT m ++ vC m, [atomF m .tzero (vT m), atomF m .call (vC m)]⟩
      (tape_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩)))
      (asgTC m 0 0 c 0) ?_ rfl (by simp only [List.map_append, asgTC_vT, asgTC_vC])
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [litOK_atomF, asgTC_vT]; exact der_tzero
    · rw [litOK_atomF, asgTC_vC]; exact der_call hc


theorem tsucc_ok {t c c' : ℕ} (ht : t + 1 < 2 ^ m) :
    LitOK (simProg tm m x) J (asgTC m t (t + 1) c c') (tsuccAtom k State m) := by
  rw [tsuccAtom, litOK_atomF, List.map_append, asgTC_vT, asgTC_vT']
  exact der_tsucc ht

theorem basic_succ {t : ℕ} (ht : t + 1 < 2 ^ m) (hB : Basic tm m x J t) :
    Basic tm m x J (t + 1) := by
  have ht0 : t < 2 ^ m := by omega
  refine ⟨fun q hq => ?_, fun o ho => ?_, fun j hj => ?_, fun i c' hc' hh => ?_,
    fun i c s hc hcl => ?_⟩
  · -- the state
    rw [run_succ, holds_step_state_iff] at hq
    rcases hq with ⟨hst, rfl⟩ | ⟨y, hy, hsit⟩
    · refine fire' ⟨symF m (.st none), vT' m, [atomF m (.st none) (vT m), tsuccAtom k State m]⟩
        (ctrl_mem (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
        (asgTC m t (t + 1) 0 0) ?_ rfl (asgTC_vT' ..)
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact hB.1 none hst
      · exact tsucc_ok ht
    · have hq : (tm.actionOf y).state = q := (Finset.mem_filter.mp hy).2
      refine fire' ⟨symF m (.st (tm.actionOf y).state), vT' m, [atomF m (.sit y) (vT m),
          tsuccAtom k State m]⟩
        (sit_mem y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
        (asgTC m t (t + 1) 0 0) ?_ (by rw [hq]) (asgTC_vT' ..)
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact aux_sit ht0 hB y hsit
      · exact tsucc_ok ht
  · -- the output
    rw [run_succ, holds_step_out_iff] at ho
    rcases ho with ⟨hst, ho⟩ | ⟨⟨y, o'⟩, hy, hsit, ho'⟩
    · refine fire' ⟨symF m (.out o), vT' m, [atomF m (.st none) (vT m), atomF m (.out o) (vT m),
          tsuccAtom k State m]⟩
        (ctrl_mem (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨o, OutView.mem_all o, rfl⟩))))
        (asgTC m t (t + 1) 0 0) ?_ rfl (asgTC_vT' ..)
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact hB.1 none hst
      · rw [litOK_atomF, asgTC_vT]; exact hB.2.1 o ho
      · exact tsucc_ok ht
    · have hpo : o'.push (tm.actionOf y).output = o := (Finset.mem_filter.mp hy).2
      refine fire' ⟨symF m (.out (o'.push (tm.actionOf y).output)), vT' m,
          [atomF m (.sit y) (vT m), atomF m (.out o') (vT m), tsuccAtom k State m]⟩
        (sit_mem y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨o', OutView.mem_all o', rfl⟩))))))
        (asgTC m t (t + 1) 0 0) ?_ (by rw [hpo]) (asgTC_vT' ..)
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact aux_sit ht0 hB y hsit
      · rw [litOK_atomF, asgTC_vT]; exact hB.2.1 o' ho'
      · exact tsucc_ok ht
  · -- the input head
    rw [run_succ, holds_step_inPos_iff] at hj
    rcases hj with ⟨hst, hj⟩ | ⟨⟨y, j'⟩, hy, hsit, hj'⟩
    · have hjl : j < x.length + 2 := by simp only [holds_inPos] at hj; rw [← hj]; exact inPos_lt t
      refine fire' ⟨symInp k State m j, vT' m, [atomF m (.st none) (vT m), atomI k State m j (vT m),
          tsuccAtom k State m]⟩
        (ctrl_mem (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hjl, List.mem_cons_self⟩)))
        (asgTC m t (t + 1) 0 0) ?_ rfl (asgTC_vT' ..)
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact hB.1 none hst
      · rw [litOK_atomI, asgTC_vT]; exact hB.2.2.1 j hj
      · exact tsucc_ok ht
    · obtain ⟨hjl, hmv⟩ := (Finset.mem_filter.mp hy).2
      refine fire' ⟨symInp k State m (moveInputPosNat x.length j' (tm.actionOf y).inputTape), vT' m,
          [atomF m (.sit y) (vT m), atomI k State m j' (vT m), tsuccAtom k State m]⟩
        (sit_mem y (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨j', List.mem_range.mpr hjl, rfl⟩)))))
        (asgTC m t (t + 1) 0 0) ?_ (by rw [hmv]) (asgTC_vT' ..)
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact aux_sit ht0 hB y hsit
      · rw [litOK_atomI, asgTC_vT]; exact hB.2.2.1 j' hj'
      · exact tsucc_ok ht
  · -- a work head
    rw [run_succ, holds_step_head_iff tm (T := t) (head_abs t i)] at hh
    rcases hh with ⟨hst, hh0⟩ | ⟨y, hy, hsit, hh0⟩
    · refine fire' ⟨symF m (.hd i), vT' m ++ vC m, [atomF m (.st none) (vT m),
          atomF m (.hd i) (vT m ++ vC m), tsuccAtom k State m]⟩
        (tape_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_cons_of_mem _ List.mem_cons_self⟩)))
        (asgTC m t (t + 1) c' 0) ?_ rfl (by simp only [List.map_append, asgTC_vT', asgTC_vC])
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact hB.1 none hst
      · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact hB.2.2.2.1 i c' hc' hh0
      · exact tsucc_ok ht
    · have hy' := (Finset.mem_filter.mp hy).2
      set d := ((tm.actionOf y).workTapes i).2 with hd
      have hdv : (d : ℤ) = -1 ∨ (d : ℤ) = 0 ∨ (d : ℤ) = 1 := by
        rcases d with _ | _ | _ <;> simp
      rw [abs_le] at hy'
      have ht' : (t : ℤ) < 2 ^ m := by exact_mod_cast ht0
      have hm2 : ((2 : ℤ) ^ (m + 1)) = 2 * 2 ^ m := by ring
      have hc'z : ((c' : ℕ) : ℤ) < 2 ^ (m + 1) := by exact_mod_cast hc'
      set c : ℕ := ((c' : ℤ) - d).toNat with hcdef
      have hcz : (c : ℤ) = (c' : ℤ) - d := by rw [hcdef, Int.toNat_of_nonneg (by omega)]
      have hc : c < 2 ^ (m + 1) := by
        have : (c : ℤ) < 2 ^ (m + 1) := by omega
        exact_mod_cast this
      have hhc : (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t) := by
        rw [hcz]; convert hh0 using 2; ring
      refine fire' ⟨symF m (.hd i), vT' m ++ vC' m, [atomF m (.sit y) (vT m),
          atomF m (.hd i) (vT m ++ vC m), tsuccAtom k State m] ++ mvLits k State m d⟩
        (sit_mem y (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
        (asgTC m t (t + 1) c c') ?_ rfl (by simp only [List.map_append, asgTC_vT', asgTC_vC'])
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · rw [litOK_atomF, asgTC_vT]; exact aux_sit ht0 hB y hsit
        · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact hB.2.2.2.1 i c hc hhc
        · exact tsucc_ok ht
      · rcases hdd : d with _ | _ | _
        · rw [hdd] at hl hcz
          have hcc : c = c' := by simp at hcz; omega
          simp only [mvLits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at hl
          rcases hl with rfl | ⟨l', hl', rfl⟩
          · rw [litOK_atomF, asgTC_vC]; exact der_call hc
          · rw [litOK_eqv]
            have h1 : (vC m).map (asgTC m t (t + 1) c c') = bitsR (m + 1) c' := by
              rw [asgTC_vC, hcc]
            have h2 := asgTC_vC' (m := m) t (t + 1) c c'
            rw [vC, map_vblk] at h1
            rw [vC', map_vblk] at h2
            have := congrArg (fun l => l.getD l' 0) (h1.trans h2.symm)
            simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl'] using this
        · rw [hdd] at hl hcz
          have hcc : c = c' + 1 := by simp at hcz; omega
          simp only [mvLits, List.mem_singleton] at hl
          subst hl
          rw [litOK_atomF, List.map_append, asgTC_vC, asgTC_vC', hcc]
          exact der_csucc (by omega)
        · rw [hdd] at hl hcz
          have hcc : c' = c + 1 := by simp at hcz; omega
          simp only [mvLits, List.mem_singleton] at hl
          subst hl
          rw [litOK_atomF, List.map_append, asgTC_vC, asgTC_vC', hcc]
          exact der_csucc (by omega)
  · -- a work cell
    rw [run_succ, holds_step_cell_iff] at hcl
    rcases hcl with ⟨hcl0, hst | hnh⟩ | ⟨⟨y, s'⟩, hy, hsit, hh, hcl0⟩
    · refine fire' ⟨symF m (.cl i s), vT' m ++ vC m, [atomF m (.cl i s) (vT m ++ vC m),
          atomF m (.st none) (vT m), tsuccAtom k State m]⟩
        (tape_mem (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_flatMap.mpr ⟨s, Feature.mem_symbols s,
            List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)))
        (asgTC m t (t + 1) c 0) ?_ rfl (by simp only [List.map_append, asgTC_vT', asgTC_vC])
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact hB.2.2.2.2 i c s hc hcl0
      · rw [litOK_atomF, asgTC_vT]; exact hB.1 none hst
      · exact tsucc_ok ht
    · refine fire' ⟨symF m (.cl i s), vT' m ++ vC m, [atomF m (.cl i s) (vT m ++ vC m),
          atomF m (.nhd i) (vT m ++ vC m), tsuccAtom k State m]⟩
        (tape_mem (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_flatMap.mpr ⟨s, Feature.mem_symbols s, List.mem_cons_self⟩⟩)))
        (asgTC m t (t + 1) c 0) ?_ rfl (by simp only [List.map_append, asgTC_vT', asgTC_vC])
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact hB.2.2.2.2 i c s hc hcl0
      · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact aux_nhd ht0 hB i hc hnh
      · exact tsucc_ok ht
    · have hs : ((tm.actionOf y).workTapes i).1.getD s' = s := (Finset.mem_filter.mp hy).2
      refine fire' ⟨symF m (.cl i (((tm.actionOf y).workTapes i).1.getD s')), vT' m ++ vC m,
          [atomF m (.sit y) (vT m), atomF m (.hd i) (vT m ++ vC m),
            atomF m (.cl i s') (vT m ++ vC m), tsuccAtom k State m]⟩
        (sit_mem y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨s', Feature.mem_symbols s', rfl⟩⟩)))
        (asgTC m t (t + 1) c 0) ?_ (by rw [hs]) (by simp only [List.map_append, asgTC_vT', asgTC_vC])
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · rw [litOK_atomF, asgTC_vT]; exact aux_sit ht0 hB y hsit
      · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact hB.2.2.2.1 i c hc hh
      · rw [litOK_atomF, List.map_append, asgTC_vT, asgTC_vC]; exact hB.2.2.2.2 i c s' hc hcl0
      · exact tsucc_ok ht

theorem basic_all : ∀ t, t < 2 ^ m → Basic tm m x J t
  | 0, _ => basic_zero
  | t + 1, ht => basic_succ ht (basic_all t (by omega))

/-- **Completeness**: an accepting run within `2 ^ m` steps derives the answer. -/
theorem derives_acc {t : ℕ} (ht : t < 2 ^ m) (hst : (run tm x t).state = none)
    (ho : OutView.ofList (run tm x t).output = .one true) :
    Derives (simProg tm m x) J (symF m (FSym.acc (k := k) (State := State))) [] := by
  have hB := basic_all (tm := tm) (x := x) (J := J) t ht
  refine fire' ⟨symF m .acc, [], [atomF m (.st none) (vT m), atomF m (.out (.one true)) (vT m)]⟩
    (ctrl_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    (asgTC m t t 0 0) ?_ rfl rfl
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · rw [litOK_atomF, asgTC_vT]; exact hB.1 none hst
  · rw [litOK_atomF, asgTC_vT]; exact hB.2.1 _ ho

end ProofSim
