import Proof.SysFacts

/-!
# The instance built from a machine and an input, and its correctness
-/

namespace Proof

open Problem Turing Turing.MultiTapeTM

section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- An injective numbering of the letters. -/
noncomputable def cidx : TM.Letter k State → ℕ :=
  fun c => ((Fintype.equivFin (TM.Letter k State)) c : ℕ)

theorem cidx_injective : Function.Injective (cidx (k := k) (State := State)) := by
  intro a b h; exact (Fintype.equivFin _).injective (Fin.ext h)

theorem cidx_lt (c : TM.Letter k State) : cidx c < Fintype.card (TM.Letter k State) :=
  (Fintype.equivFin _ c).isLt

/-- The size of the alphabet. -/
def numLettersOf (m NC : ℕ) : ℕ := 4 * (m + NC) + 7

/-- The bound on the lengths of the patterns. -/
def bound (m n : ℕ) : ℕ := (m + 1) * (n + 2) + m + 10

/-- The NFA of `K`. -/
noncomputable def kNFA (tm : MultiTapeTM k Bool State) (w : List Bool) (m : ℕ) : NFA :=
  patsNFA (bound m w.length) (numPats cidx [(TM.sys tm w m).Kpat])

/-- The NFA of `Lⱼ`. -/
noncomputable def lNFA (tm : MultiTapeTM k Bool State) (w : List Bool) (m j : ℕ) : NFA :=
  patsNFA (bound m w.length) (numPats cidx ((TM.sys tm w m).Lpats j))

/-- The instance of the minimization problem built from `tm`, `w` and `m`. -/
noncomputable def redInstance (tm : MultiTapeTM k Bool State) (w : List Bool) (m : ℕ) : Instance :=
  deltaInstance (numLettersOf m (Fintype.card (TM.Letter k State))) (kNFA tm w m)
    ((List.range m).map (lNFA tm w m))

theorem good_sys (tm : MultiTapeTM k Bool State) (w : List Bool) {m : ℕ} (hm : 2 ≤ m)
    (hn : w.length + 2 ≤ 2 ^ (m - 1)) : (TM.sys tm w m).Good where
  two_le_m := hm
  initSets_ne_nil := by simp [TM.sys]
  init_le := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    simp [TM.sys]; omega
  initSets_cells := by
    intro D hD c hc
    simp only [TM.sys, List.mem_map, List.mem_range] at hD
    obtain ⟨p, -, rfl⟩ := hD
    exact (List.mem_filter.1 hc).1

theorem code_lt {tm : MultiTapeTM k Bool State} {w : List Bool} {m : ℕ}
    {x : Sym (TM.sys tm w m).C} (hx : x ∈ (TM.sys tm w m).alph) :
    code cidx x < numLettersOf m (Fintype.card (TM.Letter k State)) := by
  rw [Sys.mem_alph] at hx
  unfold numLettersOf
  rcases hx with rfl | rfl | rfl | ⟨j, hj, b, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨c, -, rfl⟩
  · simp [code]
  · simp [code]
  · simp [code]
  · change j < m at hj; simp only [code]; split_ifs <;> omega
  · change j < m at hj; simp only [code]; omega
  · simp only [code]; have := cidx_lt (k := k) (State := State) c; omega

theorem numPats_lt {tm : MultiTapeTM k Bool State} {w : List Bool} {m : ℕ}
    {pats : List (TM.sys tm w m).Pat} (h : ∀ pat ∈ pats, Sys.PatOk _ pat) :
    ∀ pat ∈ numPats cidx pats, ∀ s ∈ pat,
      (∀ a ∈ s.1, a < numLettersOf m (Fintype.card (TM.Letter k State))) ∧
      (∀ a ∈ s.2, a < numLettersOf m (Fintype.card (TM.Letter k State))) := by
  intro pat hpat s hs
  simp only [numPats, List.mem_map] at hpat
  obtain ⟨p, hp, rfl⟩ := hpat
  simp only [List.mem_map] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  obtain ⟨h1, h2⟩ := h p hp s' hs'
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact code_lt (h1 x hx)
  · simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact code_lt (h2 x hx)

theorem infix_singleton {α : Type} {f : List α} {d : α} (h : f <:+: [d]) : f = [] ∨ f = [d] := by
  have hl := h.length_le
  simp only [List.length_singleton] at hl
  rcases Nat.lt_or_ge f.length 1 with h1 | h1
  · left; exact List.length_eq_zero_iff.1 (by omega)
  · right; exact h.eq_of_length (by simp; omega)

/-- **Correctness for a fixed machine.** -/
theorem redInstance_iff (tm : MultiTapeTM k Bool State) (w : List Bool) {m : ℕ} (hm : 2 ≤ m)
    (hn : w.length + 2 ≤ 2 ^ (m - 1)) :
    IsYes (redInstance tm w m) ↔ ¬ ∃ B, (TM.sys tm w m).Valid B := by
  classical
  have hG := good_sys tm w hm hn
  have hSm : (TM.sys tm w m).m = m := rfl
  have hinitlen : (TM.sys tm w m).initSets.length = w.length + 2 := by simp [TM.sys]
  set N := numLettersOf m (Fintype.card (TM.Letter k State)) with hN
  set R := bound m w.length with hR
  set Ls := (List.range m).map (lNFA tm w m) with hLs
  have hRK : ∀ pat ∈ [(TM.sys tm w m).Kpat], pat.length ≤ R := by
    intro pat hpat
    simp only [List.mem_singleton] at hpat
    subst hpat
    rw [Sys.length_Kpat, hinitlen, hSm, hR, bound]
    nlinarith
  have hRL : ∀ j, ∀ pat ∈ (TM.sys tm w m).Lpats j, pat.length ≤ R := by
    intro j pat hpat
    simp only [Sys.Lpats, List.mem_append, List.mem_singleton] at hpat
    rw [hR, bound]
    rcases hpat with (h | h) | rfl
    · have := (Sys.length_le_F (by rw [hSm]; omega) pat h).2; rw [hSm] at this; nlinarith
    · have := (Sys.length_le_G pat h).2; nlinarith
    · simp
  have hK : ∀ u, (kNFA tm w m).Accepts u ↔
      ∃ su, u = su.map (code cidx) ∧ PMatch (TM.sys tm w m).Kpat su := by
    intro u
    rw [kNFA, accepts_numPats cidx_injective hRK]
    constructor
    · rintro ⟨pat, hpat, h⟩
      simp only [List.mem_singleton] at hpat
      subst hpat; exact h
    · intro h; exact ⟨_, List.mem_singleton_self _, h⟩
  have hL : ∀ j u, (lNFA tm w m j).Accepts u ↔
      ∃ pat ∈ (TM.sys tm w m).Lpats j, ∃ su, u = su.map (code cidx) ∧ PMatch pat su := by
    intro j u
    rw [lNFA, accepts_numPats cidx_injective (hRL j)]
  have hWFK : (kNFA tm w m).WellFormed N :=
    wellFormed_patsNFA (by
      intro pat hpat; simp only [numPats, List.mem_map] at hpat
      obtain ⟨p, hp, rfl⟩ := hpat; simpa using hRK p hp)
      (numPats_lt (fun pat hpat => by simp only [List.mem_singleton] at hpat; subst hpat; exact Sys.patOk_K hG))
  have hWFL : ∀ L ∈ Ls, L.WellFormed N := by
    intro L hL'
    simp only [hLs, List.mem_map, List.mem_range] at hL'
    obtain ⟨j, hj, rfl⟩ := hL'
    exact wellFormed_patsNFA (by
      intro pat hpat; simp only [numPats, List.mem_map] at hpat
      obtain ⟨p, hp, rfl⟩ := hpat; simpa using hRL j p hp)
      (numPats_lt (Sys.patOk_L (by rw [hSm]; omega) (by rw [hSm]; exact hj)))
  have hKe : ¬ (kNFA tm w m).Accepts [] := by
    rw [hK]
    rintro ⟨su, hsu, hmt⟩
    have := hmt.length_le
    rw [List.map_eq_nil_iff.1 hsu.symm, Sys.length_Kpat] at this
    simp at this
  have hLe0 : ∀ j, ¬ (lNFA tm w m j).Accepts [] := by
    intro j
    rw [hL]
    rintro ⟨pat, hpat, su, hsu, hmt⟩
    have h1 := hmt.length_le
    rw [List.map_eq_nil_iff.1 hsu.symm] at h1
    simp only [Sys.Lpats, List.mem_append, List.mem_singleton] at hpat
    rcases hpat with (h | h) | rfl
    · have := (Sys.length_le_F (by rw [hSm]; omega) pat h).1
      simp only [List.length_nil] at h1; omega
    · have := (Sys.length_le_G pat h).1; simp only [List.length_nil] at h1; omega
    · simp at h1
  have hLe : ∀ L ∈ Ls, ¬ L.Accepts [] := by
    intro L hL'
    simp only [hLs, List.mem_map, List.mem_range] at hL'
    obtain ⟨j, -, rfl⟩ := hL'
    exact hLe0 j
  have hne : Ls ≠ [] := by simp [hLs]; omega
  -- the words `v L`
  have hv : ∀ L ∈ Ls, L.Accepts [code cidx (Sym.dollar (Ls.idxOf L) : Sym (TM.sys tm w m).C)] ∧
      (∀ a ∈ [code cidx (Sym.dollar (Ls.idxOf L) : Sym (TM.sys tm w m).C)], a < N) ∧
      ∀ f, f <:+: [code cidx (Sym.dollar (Ls.idxOf L) : Sym (TM.sys tm w m).C)] → ¬ ∀ L' ∈ Ls, L'.Accepts f := by
    intro L hL'
    have hidx : Ls.idxOf L < Ls.length := List.idxOf_lt_length_iff.2 hL'
    have hLeq : Ls[Ls.idxOf L] = L := List.getElem_idxOf hidx
    set j := Ls.idxOf L with hj
    have hjm : j < m := by simpa [hLs] using hidx
    have hLj : L = lNFA tm w m j := by
      have := hLeq; simp only [hLs, List.getElem_map, List.getElem_range] at this; exact this.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hLj, hL]
      exact ⟨[([Sym.dollar j], [])], by simp [Sys.Lpats], [Sym.dollar j], rfl,
        PMatch.cons (u := []) (v := []) (List.mem_singleton_self _) (by simp) .nil⟩
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact code_lt (Sys.alph_dollar (by rw [hSm]; exact hjm))
    · intro f hf hall
      rcases infix_singleton hf with rfl | rfl
      · exact hLe L hL' (hall L hL')
      · set j' := if j = 0 then 1 else 0 with hj'
        have hj'm : j' < m := by rw [hj']; split_ifs <;> omega
        have hjj : j' ≠ j := by rw [hj']; split_ifs <;> omega
        have hacc := hall (lNFA tm w m j') (List.mem_map.2 ⟨j', List.mem_range.2 hj'm, rfl⟩)
        rw [hL] at hacc
        obtain ⟨pat, hpat, su, hsu, hmt⟩ := hacc
        have hsu' : su = [Sym.dollar j] := by
          apply List.map_injective_iff.2 (code_injective cidx_injective)
          rw [← hsu]; rfl
        subst hsu'
        have h1 := hmt.length_le
        simp only [Sys.Lpats, List.mem_append, List.mem_singleton] at hpat
        rcases hpat with (h | h) | rfl
        · have := (Sys.length_le_F (by rw [hSm]; omega) pat h).1
          simp only [List.length_singleton] at h1; omega
        · have := (Sys.length_le_G pat h).1; simp only [List.length_singleton] at h1; omega
        · simp only [pmatch_cons_iff, List.mem_singleton, Sym.dollar.injEq] at hmt
          obtain ⟨_, _, _, h2, h3, -⟩ := hmt
          simp only [List.cons.injEq] at h2
          rw [← h2.1] at h3
          exact hjj (Sym.dollar.inj h3.symm)
  rw [redInstance, isYes_delta_iff hWFK hWFL hKe hLe hne _ hv]
  rw [← Sys.exists_word_iff_valid hG]
  constructor
  · rintro H ⟨sw, hKw, hno⟩
    obtain ⟨f, hf, hfL⟩ := H (sw.map (code cidx)) ((hK _).2 ⟨sw, rfl, hKw⟩) (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨s, hs, hxs⟩ := hKw.mem x hx
      have := Sys.patOk_K hG s hs
      exact code_lt (hxs.elim (this.1 x) (this.2 x)))
    obtain ⟨sf, hsf, rfl⟩ := infix_map_iff hf
    apply hno sf hsf
    intro j hj
    obtain ⟨pat, hpat, su, hsu, hmt⟩ := (hL j _).1 (hfL _ (List.mem_map.2 ⟨j, List.mem_range.2 (by rw [hSm] at hj; exact hj), rfl⟩))
    have : su = sf := List.map_injective_iff.2 (code_injective cidx_injective) hsu.symm
    subst this
    exact ⟨pat, hpat, hmt⟩
  · intro H u hu _
    obtain ⟨su, rfl, hsu⟩ := (hK u).1 hu
    have := not_and.1 (fun h => H ⟨su, h⟩) hsu
    push Not at this
    obtain ⟨sf, hsf, hall⟩ := this
    refine ⟨sf.map (code cidx), hsf.map _, ?_⟩
    intro L hL'
    simp only [hLs, List.mem_map, List.mem_range] at hL'
    obtain ⟨j, hj, rfl⟩ := hL'
    obtain ⟨pat, hpat, hmt⟩ := hall j (by rw [hSm]; exact hj)
    exact (hL j _).2 ⟨pat, hpat, sf, rfl, hmt⟩

end

end Proof
