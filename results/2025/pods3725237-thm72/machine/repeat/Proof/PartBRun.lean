import Proof.PartBMain

/-!
# Part B: soundness and completeness of the encoding
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

theorem inWin_of_space {s : ℕ} (hs : M.RunsInSpace x s) (hZ : s + 1 ≤ Z N) (t : ℕ) :
    InWin x N (cfg M x t) := by
  intro i
  have := MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hs t i
  unfold cfg
  omega

theorem at'_wfWord (E : Enc k Q) {i : ℕ} (hi : i < (wfWord N E).length) :
    at' (wfWord N E) i = wfSym N E i := by
  rw [at'_eq hi, getElem_wfWord]

theorem slang_whole (w : List (Ltr k Q)) (st : List (Pred k Q × Pred k Q)) :
    SLang pFalse st w ↔ MatchSteps (at' w) 0 pFalse st w.length := by
  have := slang_factor_iff w pFalse st 0 w.length (by omega)
  simpa using this

/-- **Soundness**: an accepting run in space `s` gives a word of `K` without bad factors. -/
theorem sound (hN : 0 < N) {s : ℕ} (hs : M.RunsInSpace x s) (hZ : s + 1 ≤ Z N) {T : ℕ}
    (hT : (cfg M x T).state = none) (hout : (cfg M x T).output = [true]) :
    ¬ PartA.FactorContained (autK M x N) (autLs M x N) := by
  rw [notFC_iff M x hN]
  set E := runEnc M x N T
  have hwin := inWin_of_space M x hs hZ
  obtain ⟨LC1', LC2', LC3'⟩ := runEnc_LC M x hN T (fun t _ => hwin t)
  have hat : ∀ i < wfLen N E, at' (wfWord N E) i = wfSym N E i :=
    fun i hi => at'_wfWord E (by simpa using hi)
  refine ⟨wfWord N E, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    rw [getElem_wfWord]
    unfold wfSym
    split_ifs <;> try trivial
    exact (cfg M x _).inputPos.isLt
  · rw [slang_whole, length_wfWord, matchSteps_congr _ _ (fun i _ hi => hat i hi)]
    refine matchK_wf M hN E (fun v _ => encCont_init M x v) (encHdr_init M x) ⟨hT, ?_⟩
    show OutView.ofList (cfg M x T).output = _
    rw [hout]; rfl
  · intro p q hpq hq
    rw [length_wfWord] at hq
    have hcongr : ∀ st, MatchSteps (at' (wfWord N E)) p pFalse st q ↔
        MatchSteps (wfSym N E) p pFalse st q :=
      fun st => matchSteps_congr _ _ (fun i _ hi => hat i (by omega))
    constructor
    · rintro ⟨st, hst, hm⟩
      rw [hcongr] at hm
      rcases fSpecs_cases M x hst with ⟨ps, rfl, hstr, -⟩ | ⟨i, σ, rfl⟩ | ⟨hd, hhd, rfl⟩
      · exact hstr E p ((matchSteps_fixedS _ _ _ _).mp hm).1
      · obtain ⟨t, ht, v, hv, h1, h2, h3⟩ := (readErr_iff E i σ).mp ⟨p, q, hq, hm⟩
        exact h3 (by rw [LC1' t ht v hv i h1, h2])
      · obtain ⟨t, ht, -, hne⟩ := (hdrErr_iff M x E).mp ⟨hd, hhd, p, q, hq, hm⟩
        exact hne (LC2' t ht)
    · intro hall
      exact gErr_sound M x E hN LC3' ⟨p, q, hq, fun j hj =>
        let ⟨st, hst, hm⟩ := hall j hj; ⟨st, hst, (hcongr st).mp hm⟩⟩

/-- **Completeness**: a word of `K` without bad factors encodes an accepting run. -/
theorem complete (hN : 0 < N) {s : ℕ} (hs : M.RunsInSpace x s) (hZ : s + 1 ≤ Z N)
    (h : ¬ PartA.FactorContained (autK M x N) (autLs M x N)) :
    ∃ T, (cfg M x T).state = none ∧ (cfg M x T).output = [true] := by
  rw [notFC_iff M x hN] at h
  obtain ⟨w, hv, hK, herr⟩ := h
  have H : ParseHyp M x N w :=
    ⟨hN, (slang_whole w _).mp hK, fun st hst p q hq hm => (herr p q hm.le hq).1 ⟨st, hst, hm⟩⟩
  obtain ⟨E, rfl, hc0, hh0, hacc1, hacc2⟩ := H.parse
  have hwin := inWin_of_space M x hs hZ
  have hat : ∀ i < wfLen N E, at' (wfWord N E) i = wfSym N E i :=
    fun i hi => at'_wfWord E (by simpa using hi)
  have hcongr : ∀ p q, q ≤ wfLen N E → ∀ st, MatchSteps (at' (wfWord N E)) p pFalse st q ↔
      MatchSteps (wfSym N E) p pFalse st q :=
    fun p q hq st => matchSteps_congr _ _ (fun i _ hi => hat i (by omega))
  have herr' : ∀ p q, q ≤ wfLen N E →
      (¬ ∃ st ∈ fSpecs M x N, MatchSteps (wfSym N E) p pFalse st q) ∧
      ¬ (∀ j < N, ∃ st ∈ gSpecs M x N j, MatchSteps (wfSym N E) p pFalse st q) := by
    intro p q hq
    by_cases hpq : p ≤ q
    · obtain ⟨h1, h2⟩ := herr p q hpq (by simpa using hq)
      refine ⟨fun ⟨st, hst, hm⟩ => h1 ⟨st, hst, (hcongr p q hq st).mpr hm⟩, fun hall => h2 ?_⟩
      intro j hj
      obtain ⟨st, hst, hm⟩ := hall j hj
      exact ⟨st, hst, (hcongr p q hq st).mpr hm⟩
    · have hN' : ∀ st, ¬ MatchSteps (wfSym N E) p pFalse st q := fun st hm => hpq hm.le
      exact ⟨fun ⟨st, _, hm⟩ => hN' st hm, fun hall => let ⟨st, _, hm⟩ := hall 0 hN; hN' st hm⟩
  have hvalid : ∀ t ≤ E.T, (E.hdr t).ip < x.length + 2 := by
    intro t ht
    have hlt : hpos N t < wfLen N E := (hpos_lt_wfLen_iff E t).mpr ht
    have := hv _ (List.getElem_mem (l := wfWord N E) (n := hpos N t) (by simpa using hlt))
    rwa [getElem_wfWord, wfSym_hpos] at this
  have LC1' : LC1 N E := by
    by_contra hc
    simp only [LC1, not_forall] at hc
    obtain ⟨t, ht, v, hv', i, hflag, hne⟩ := hc
    obtain ⟨p, q, hq, hm⟩ := (readErr_iff E i (E.cont t v i).1).mpr ⟨t, ht, v, hv', hflag, rfl, hne⟩
    exact (herr' p q hq).1 ⟨_, fRead_mem M x i _, hm⟩
  have LC2' : LC2 M x E := by
    by_contra hc
    simp only [LC2, not_forall] at hc
    obtain ⟨t, ht, hne⟩ := hc
    obtain ⟨hd, hhd, p, q, hq, hm⟩ := (hdrErr_iff M x E).mpr ⟨t, ht, hvalid t ht.le, hne⟩
    exact (herr' p q hq).1 ⟨_, fHdr_mem M x hhd, hm⟩
  have LC3' : LC3 M x N E := by
    by_contra hc
    simp only [LC3, not_forall] at hc
    obtain ⟨t, ht, v, hv', hne⟩ := hc
    obtain ⟨p, q, hq, hall⟩ := gErr_complete M x E ht hv' (hvalid t ht.le) hne
    exact (herr' p q hq).2 hall
  have hc0' : ∀ v < S N, E.cont 0 v = encCont x N (cfg M x 0) v := by
    intro v hv'; rw [encCont_init, hc0 v hv']
  obtain ⟨-, hTT⟩ := LC_eq_run M x hN E LC1' LC2' LC3' (fun t _ => hwin t) hc0'
    (hh0.trans (encHdr_init M x).symm) E.T le_rfl
  refine ⟨E.T, ?_, ?_⟩
  · rw [← hacc1, hTT]; rfl
  · have := hacc2
    rw [hTT] at this
    exact OutView.ofList_eq_one_iff.mp this

/-- **Part B.** -/
theorem accepts_iff (hN : 0 < N) {s : ℕ} (hs : M.RunsInSpace x s) (hZ : s + 1 ≤ Z N) :
    (∃ T, (cfg M x T).state = none ∧ (cfg M x T).output = [true]) ↔
      ¬ PartA.FactorContained (autK M x N) (autLs M x N) :=
  ⟨fun ⟨_, hT, hout⟩ => sound M x hN hs hZ hT hout, complete M x hN hs hZ⟩

end PartB
