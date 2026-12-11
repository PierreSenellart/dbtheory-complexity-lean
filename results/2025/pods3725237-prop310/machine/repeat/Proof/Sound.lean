import Proof.KPat
import Proof.Run

/-!
# Soundness of the encoding

A described word (`KCond`) without errors encodes the run of the machine up to an accepting
configuration.
-/

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

/-- The absence of errors in a described word. -/
structure Good (tm : MultiTapeTM k Bool St) (x : List Bool) (m B : ℕ) (β : ℕ → ℕ → Bool)
    (ls : ℕ → Letter k St) : Prop where
  kc : KCond tm.q₀ x m B β ls
  e1 : ∀ b, b + 1 < B → ctr m β (b + 1) = (ctr m β b + 1) % 2 ^ m
  e2 : ∀ b, b + 1 < B → HC (decide (ctr m β (b + 1) = 0)) (ls b) (ls (b + 1))
  e5 : ∀ b < B, (ls b).init = true → ¬ ((ctr m β b = orig m ∧ ∃ j, (ls b).mid.heads j = false) ∨
    (ctr m β b ≠ orig m ∧ ∃ j, (ls b).mid.heads j = true))
  eG : ∀ b b', b < b' → b' < B → ctr m β b = ctr m β b' → OneFirst ls b b' → VC tm (ls b) (ls b')

omit [Fintype St] [DecidableEq St] in
/-- With first letters exactly at multiples of `M`, `OneFirst` holds between a block and the same
block of the next configuration. -/
lemma oneFirst_next {ls : ℕ → Letter k St} {M : ℕ} (hM : 0 < M) (b : ℕ)
    (hfirst : ∀ c ≤ b + M, (ls c).left = none ↔ c % M = 0) : OneFirst ls b (b + M) := by
  by_cases h0 : b % M = 0
  · left
    refine ⟨(hfirst _ le_rfl).mpr (by rw [Nat.add_mod_right]; exact h0), fun c h1 h2 => ?_⟩
    rw [Ne, hfirst _ (by omega)]
    intro hc
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero hc
    have e1 : M * q < M * q' := h1
    have e2 : M * q' < M * q + M := h2
    have := lt_of_mul_lt_mul_left e1 (Nat.zero_le _)
    have e3 : M * q' < M * (q + 1) := by rw [Nat.mul_add, mul_one]; exact e2
    have := lt_of_mul_lt_mul_left e3 (Nat.zero_le _)
    omega
  · right
    have hb := Nat.div_add_mod b M
    have hr := Nat.mod_lt b hM
    have hle : M * (b / M + 1) ≤ b + M := by rw [Nat.mul_add, mul_one]; omega
    refine ⟨fun h => h0 (by rw [← Nat.add_mod_right]; exact (hfirst _ le_rfl).mp h), M * (b / M + 1),
      ?_, ?_, (hfirst _ hle).mpr (by simp), fun c h1 h2 hne => ?_⟩
    · rw [Nat.mul_add, mul_one]; omega
    · rw [Nat.mul_add, mul_one]; omega
    · rw [Ne, hfirst _ (by omega)]
      intro hc
      obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero hc
      have e1 : M * (b / M) < M * q' := by omega
      have e2 : M * q' < M * (b / M + 2) := by rw [Nat.mul_add]; omega
      have := lt_of_mul_lt_mul_left e1 (Nat.zero_le _)
      have := lt_of_mul_lt_mul_left e2 (Nat.zero_le _)
      apply hne
      congr 1; omega


section Sound

variable (tm : MultiTapeTM k Bool St) (x : List Bool) {m B : ℕ} {β : ℕ → ℕ → Bool}
  {ls : ℕ → Letter k St}

lemma ctr_mod (hg : Good tm x m B β ls) : ∀ b < B, ctr m β b = b % 2 ^ m := by
  intro b hb
  induction b with
  | zero =>
    rw [Nat.zero_mod, ctr_eq_zero_iff]
    intro r hr
    rw [hg.kc.pbits 0 (by omega) r hr]; simp
  | succ b ih =>
    rw [hg.e1 b hb, ih (by omega), Nat.mod_add_mod]

/-- **Soundness.** -/
theorem sound (hm : 0 < m) (hn : x.length + 2 < 2 ^ m) (hg : Good tm x m B β ls) :
    ∃ t, (runC tm x t).state = none ∧ (runC tm x t).output = [true] := by
  set M := 2 ^ m with hMdef
  have hM : 0 < M := by positivity
  have hoM : orig m < M := orig_lt hm
  have hB3 := hg.kc.hB
  have hctr := ctr_mod tm x hg
  -- the number of blocks is a multiple of `M`
  have hBM : B % M = 0 := by
    have h1 : ctr m β (B - 1) = M - 1 := by
      have := (bval_all_true_iff (β (B - 1)) m).mpr hg.kc.lbits
      simp only [ctr]; omega
    rw [hctr _ (by omega)] at h1
    have := Nat.mod_add_mod (B - 1) M 1
    rw [h1, show M - 1 + 1 = M by omega, Nat.mod_self, show B - 1 + 1 = B by omega] at this
    exact this.symm
  obtain ⟨T, hT⟩ : ∃ T, B = (T + 1) * M := by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hBM
    refine ⟨c - 1, ?_⟩
    rcases c with _ | c
    · simp at hc; omega
    · simp [hc, Nat.mul_comm]
  have hMB : M ≤ B := by rw [hT]; exact Nat.le_mul_of_pos_left _ (by omega)
  -- horizontal consistency
  have hhc : ∀ b, b + 1 < B → (b + 1) % M ≠ 0 → HC false (ls b) (ls (b + 1)) := by
    intro b hb hne
    have := hg.e2 b hb
    rwa [hctr _ hb, decide_eq_false hne] at this
  have hhc0 : ∀ b, b + 1 < B → (b + 1) % M = 0 → HC true (ls b) (ls (b + 1)) := by
    intro b hb he
    have := hg.e2 b hb
    rwa [hctr _ hb, decide_eq_true he] at this
  -- letters starting a configuration
  have hfirst : ∀ c < B, ((ls c).left = none ↔ c % M = 0) := by
    intro c hc
    rcases c with _ | c
    · simp only [Nat.zero_mod, iff_true]; exact (hg.kc.plet 0 (by omega)).2.2.2.2 rfl
    · by_cases h : (c + 1) % M = 0
      · simp only [h, iff_true]; exact (hhc0 c hc h).2.1
      · simp only [h, iff_false]
        rw [(hhc c hc h).2.1]; simp
  -- vertical consistency
  have hvc : ∀ b, b + M < B → VC tm (ls b) (ls (b + M)) := by
    intro b hb
    refine hg.eG b (b + M) (by omega) hb ?_ (oneFirst_next hM b fun c hc => hfirst c (by omega))
    rw [hctr _ (by omega), hctr _ hb, Nat.add_mod_right]
  -- configuration `t`
  let C : ℕ → Cfg k Bool St x := fun t => runC tm x t
  have hCs : ∀ t, C (t + 1) = tm.step (C t) := fun t => runC_succ tm t
  have hlett : ∀ t ≤ T, ∀ i < M, t * M + i < B := by
    intro t ht i hi
    have : (t + 1) * M ≤ (T + 1) * M := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  -- the initial configuration is not the last one
  have hT1 : 1 ≤ T := by
    by_contra hT0
    have hT0 : T = 0 := by omega
    subst hT0
    -- all letters of the only configuration are initial
    have hinit : ∀ i < M, (ls i).init = true := by
      intro i hi
      induction i with
      | zero => exact (hg.kc.plet 0 (by omega)).2.1
      | succ i ih =>
        have := hhc i (by omega) (by rw [Nat.mod_eq_of_lt hi]; omega)
        exact this.2.2.2 ▸ ih (by omega)
    have h1 := (hg.kc.sane (B - 1) (by omega)).2.2.2.2 (hinit (B - 1) (by omega))
    rw [hg.kc.lacc.2.1] at h1
    exact absurd h1.1 (by simp)
  have h2MB : 2 * M ≤ B := by
    rw [hT]; have : 2 * M ≤ (T + 1) * M := Nat.mul_le_mul_right _ (by omega)
    exact this
  -- the representation of configurations
  have hrep : ∀ t < T, (∀ i < M, ls (t * M + i) = letterOf (orig m) M (C t) (decide (t = 0)) i) ∧
      InWin (orig m) M (C t) ∧ (C t).output.length ≤ 1 := by
    intro t ht
    induction t with
    | zero =>
      have hC0 : C 0 = Cfg.init tm.q₀ x := rfl
      have hwin : InWin (orig m) M (C 0) := fun j => by rw [hC0]; simp; omega
      refine ⟨fun i hi => ?_, hwin, by rw [hC0]; simp⟩
      simp only [zero_mul, zero_add, decide_true]
      have hinit : ∀ i < M, (ls i).init = true := by
        intro i hi
        induction i with
        | zero => exact (hg.kc.plet 0 (by omega)).2.1
        | succ i ih =>
          have := hhc i (by omega) (by rw [Nat.mod_eq_of_lt hi]; omega)
          exact this.2.2.2 ▸ ih (by omega)
      have htrk : ∀ i < M, (ls i).mid.trk = trkOf x i := by
        intro i hi
        induction i with
        | zero => exact (hg.kc.plet 0 (by omega)).2.2.1
        | succ i ih =>
          by_cases hi' : i + 1 < x.length + 2
          · exact (hg.kc.plet (i + 1) hi').2.2.1
          · have h1 := ih (by omega)
            have h2 : (ls i).mid.trk = .rend ∨ (ls i).mid.trk = .out := by
              rw [h1]; unfold trkOf; split_ifs <;> simp <;> omega
            have h3 := (hhc i (by omega) (by rw [Nat.mod_eq_of_lt hi]; omega)).1
            have h4 := (hg.kc.sane i (by omega)).2.2.1 h2 _ h3
            rw [h4]; unfold trkOf; split_ifs <;> first | rfl | omega
      refine eq_letterOf tm.q₀ (C 0) true hwin hn (fun i => ls i)
        (fun i hi => hg.kc.sane i (by omega))
        (fun i hi => hhc i (by omega) (by rw [Nat.mod_eq_of_lt hi]; omega))
        ((hg.kc.plet 0 (by omega)).2.2.2.2 rfl)
        ((hhc0 (M - 1) (by omega) (by rw [show M - 1 + 1 = M by omega, Nat.mod_self])).1)
        (fun i hi => ?_) ?_ ?_ (hinit 0 hM) i hi
      · -- middle contents
        have hs := hg.kc.sane i (by omega)
        have hin := hinit i hi
        ext j
        · rw [(hs.2.2.2.2 hin).2.2 j]; rw [hC0]; simp [contentOf]
        · have h5 := hg.e5 i (by omega) hin
          rw [hctr i (by omega), Nat.mod_eq_of_lt hi] at h5
          rw [hC0]; simp only [contentOf, Cfg.init]
          by_cases hio : i = orig m
          · subst hio
            have : (ls (orig m)).mid.heads j = true := by
              by_contra hc; exact h5 (Or.inl ⟨rfl, j, by simpa using hc⟩)
            rw [this]; simp
          · have : (ls i).mid.heads j = false := by
              by_contra hc; exact h5 (Or.inr ⟨hio, j, by simpa using hc⟩)
            rw [this]; exact (decide_eq_false (fun h => by change (0:ℤ) = _ at h; omega)).symm
        · rw [htrk i hi]; rfl
        · rw [hC0]; simp only [contentOf, Cfg.init]
          by_cases hi' : i < x.length + 2
          · rw [(hg.kc.plet i hi').2.2.2.1]; simp [eq_comm]
          · have h1 : (ls i).mid.trk = .out := by
              rw [htrk i hi]; unfold trkOf; split_ifs <;> first | rfl | omega
            rw [(hs.2.2.2.1 h1)]; simp; omega
      · rw [((hg.kc.sane 0 (by omega)).2.2.2.2 (hinit 0 hM)).1, hC0]; rfl
      · rw [((hg.kc.sane 0 (by omega)).2.2.2.2 (hinit 0 hM)).2.1, hC0]; rfl
    | succ t ih =>
      obtain ⟨hl, hwin, hout⟩ := ih (by omega)
      have hv : ∀ i < M, VC tm (letterOf (orig m) M (C t) (decide (t = 0)) i) (ls ((t + 1) * M + i)) := by
        intro i hi
        rw [← hl i hi, show (t + 1) * M + i = t * M + i + M by ring]
        exact hvc _ (by have := hlett (t + 1) (by omega) i hi; rw [Nat.add_mul, one_mul] at this; omega)
      obtain ⟨q, hq, hwin', hoc, hrest⟩ := of_vc tm (C t) _ hwin hn _ hv
      rw [← hCs] at hwin' hrest
      have hout' : (C (t + 1)).output.length ≤ 1 := by
        rw [hCs, step_output tm (C t) hq]
        rcases hoc with h | h
        · rw [h]; cases (tm.tr q (C t).inputSymbol (C t).workTapeSymbols).output <;> simp
        · rw [h]; simpa using hout
      refine ⟨fun i hi => ?_, hwin', hout'⟩
      have hidx : ∀ i < M, (t + 1) * M + i < B := fun i hi => hlett (t + 1) (by omega) i hi
      refine eq_letterOf tm.q₀ (C (t + 1)) false hwin' hn (fun i => ls ((t + 1) * M + i))
        (fun i hi => hg.kc.sane _ (hidx i hi))
        (fun i hi => hhc _ (by have := hidx (i + 1) hi; omega)
          (by rw [show (t + 1) * M + i + 1 = (i + 1) + M * (t + 1) by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hi]; omega))
        ((hfirst _ (hidx 0 hM)).mpr (by simp)) ?_ (fun i hi => (hrest i hi).1) (hrest 0 hM).2.1
        (hrest 0 hM).2.2 ?_ i hi
      · -- the last letter of the configuration
        have := hhc0 ((t + 1) * M + (M - 1)) (by
          have := hlett (t + 2) (by omega) 0 hM; rw [show (t + 2) * M = (t + 1) * M + M by ring] at this
          omega) (by rw [show (t + 1) * M + (M - 1) + 1 = M * (t + 2) by
            rw [show t + 2 = t + 1 + 1 by ring, Nat.mul_add, mul_one, Nat.mul_comm]; omega,
            Nat.mul_mod_right])
        exact this.1
      · -- not initial
        have := hhc0 ((t + 1) * M - 1) (by have := hidx 0 hM; omega) (by
          rw [show (t + 1) * M - 1 + 1 = (t + 1) * M by
            have : M ≤ (t + 1) * M := Nat.le_mul_of_pos_left _ (by omega); omega, Nat.mul_mod_left])
        show (ls ((t + 1) * M + 0)).init = decide (t + 1 = 0)
        rw [decide_eq_false (by omega)]
        rw [show (t + 1) * M - 1 + 1 = (t + 1) * M + 0 by
          have : M ≤ (t + 1) * M := Nat.le_mul_of_pos_left _ (by omega); omega] at this
        exact this.2.2
  -- the last configuration
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  obtain ⟨hl, hwin, hout⟩ := hrep T' (by omega)
  have hv : ∀ i < M, VC tm (letterOf (orig m) M (C T') (decide (T' = 0)) i) (ls ((T' + 1) * M + i)) := by
    intro i hi
    rw [← hl i hi, show (T' + 1) * M + i = T' * M + i + M by ring]
    exact hvc _ (by have := hlett (T' + 1) le_rfl i hi; rw [show (T' + 1) * M + i = T' * M + i + M by ring] at this; exact this)
  obtain ⟨q, hq, -, hoc, hrest⟩ := of_vc tm (C T') _ hwin hn _ hv
  have hCT : C (T' + 1) = tm.step (C T') := hCs _
  rw [← hCT] at hrest
  set T := T' + 1 with hTdef
  have hlast : B - 1 = T * M + (M - 1) := by rw [hT, Nat.add_mul, one_mul]; omega
  obtain ⟨-, hst, hou⟩ := hrest (M - 1) (by omega)
  rw [← hlast, hg.kc.lacc.2.1] at hst
  rw [← hlast, hg.kc.lacc.2.2] at hou
  refine ⟨T, hst.symm, ?_⟩
  have hlen : (C T).output.length ≤ 1 := by
    rw [hCT, step_output tm (C T') hq]
    rcases hoc with h | h
    · rw [h]; cases (tm.tr q (C T').inputSymbol (C T').workTapeSymbols).output <;> simp
    · rw [h]; simpa using hout
  show (C T).output = [true]
  match h : (C T).output, hlen, hou with
  | [], _, hou => simp [h] at hou
  | [b], _, hou => simp [h] at hou; rw [hou]
  | _ :: _ :: _, hl, _ => simp [h] at hl

end Sound

end Proof
