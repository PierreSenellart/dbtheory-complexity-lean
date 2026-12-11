import Proof.SimCommon

/-!
# Soundness of the simulation program: every derived fact is intended
-/

namespace ProofSim

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool)

/-- A rule maps intended body facts to an intended head fact. -/
def Sound (r : Rule) : Prop :=
  ∀ (J : Set Fact) (ν : ℕ → ℕ),
    (∀ S ts, Literal.idb S ts ∈ r.body → ∀ ps, symP m ps = S →
      Intd tm m x ps (ts.map (Term.eval ν))) →
    (∀ l ∈ r.body, l.HoldsExt J ν) →
    ∀ ps, symP m ps = r.headSym → Intd tm m x ps (r.headVars.map ν)

variable {tm m x}

theorem ihF {r : Rule} {ν : ℕ → ℕ}
    (hih : ∀ S ts, Literal.idb S ts ∈ r.body → ∀ ps, symP m ps = S →
      Intd tm m x ps (ts.map (Term.eval ν))) {s : FSym k State} {vs : List ℕ}
    (h : atomF m s vs ∈ r.body) : Intd tm m x (.inl s) (vs.map ν) := by
  have := hih _ _ h (.inl s) rfl
  rwa [map_tms] at this

theorem ihI {r : Rule} {ν : ℕ → ℕ}
    (hih : ∀ S ts, Literal.idb S ts ∈ r.body → ∀ ps, symP m ps = S →
      Intd tm m x ps (ts.map (Term.eval ν))) {j : ℕ} {vs : List ℕ}
    (h : atomI k State m j vs ∈ r.body) : Intd tm m x (.inr j) (vs.map ν) := by
  have := hih _ _ h (.inr j) rfl
  rwa [map_tms] at this

theorem extEqc {r : Rule} {J : Set Fact} {ν : ℕ → ℕ} (hext : ∀ l ∈ r.body, l.HoldsExt J ν)
    {v c : ℕ} (h : eqc v c ∈ r.body) : ν v = c := hext _ h

theorem extEqv {r : Rule} {J : Set Fact} {ν : ℕ → ℕ} (hext : ∀ l ∈ r.body, l.HoldsExt J ν)
    {u v : ℕ} (h : eqv u v ∈ r.body) : ν u = ν v := hext _ h

theorem vblk_two (w : ℕ) (ν : ℕ → ℕ) :
    (vblk 0 (2 * w)).map ν = (List.range w).map ν ++ (List.range w).map (fun i => ν (w + i)) := by
  rw [map_vblk, two_mul, List.range_add, List.map_append, List.map_map]
  simp [Function.comp_def]

theorem bitsR_zero (w : ℕ) : bitsR w 0 = (List.range w).map (fun _ => 0) := by
  simp [bitsR]

theorem bitsR_two_pow (m : ℕ) :
    bitsR (m + 1) (2 ^ m) = (List.range (m + 1)).map (fun i => if i = m then 1 else 0) := by
  simp only [bitsR]
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  split_ifs with h
  · subst h; simp
  · have hlt : i < m := by omega
    rw [show 2 ^ m = 2 ^ (m - i) * 2 ^ i by rw [← pow_add]; congr 1; omega,
      Nat.mul_div_cancel _ (by positivity)]
    obtain ⟨e, he⟩ : ∃ e, m - i = e + 1 := ⟨m - i - 1, by omega⟩
    rw [he, pow_succ]; simp

/-! ### The helper rules -/

theorem sound_bit (r : Rule) (hr : r ∈ bitRules k State m) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [bitRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (rw [symP_eq_symF] at hps; subst hps) <;>
    refine ⟨ν 0, ?_, rfl⟩ <;> have := extEqc hext (List.mem_singleton_self _) <;> omega

theorem sound_zero : Sound tm m x (zeroRule (symF m (FSym.tzero : FSym k State)) m) := by
  intro J ν hih hext ps hps
  rw [symP_eq_symF.mp hps]
  show (vblk 0 m).map ν = bitsR m 0
  rw [map_vblk, bitsR_zero]
  simp only [zero_add]
  refine List.map_congr_left fun i hi => ?_
  exact extEqc hext (List.mem_map_of_mem (f := fun i => eqc i 0) hi)

theorem succ_body {w j : ℕ} {J : Set Fact} {ν : ℕ → ℕ}
    (hih : ∀ S' ts, Literal.idb S' ts ∈ (List.range w).flatMap (fun i =>
        if i < j then [eqc i 1, eqc (w + i) 0] else if i = j then [eqc i 0, eqc (w + i) 1]
        else [bitAtom k State m i, eqv i (w + i)]) → ∀ ps, symP m ps = S' →
      Intd tm m x ps (ts.map (Term.eval ν)))
    (hext : ∀ l ∈ (List.range w).flatMap (fun i =>
        if i < j then [eqc i 1, eqc (w + i) 0] else if i = j then [eqc i 0, eqc (w + i) 1]
        else [bitAtom k State m i, eqv i (w + i)]), l.HoldsExt J ν) (hj : j < w) :
    SuccPat w j ν (fun i => ν (w + i)) := by
  refine ⟨hj, fun i hi => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have hm : ∀ l ∈ [eqc i 1, eqc (w + i) 0], l ∈ (List.range w).flatMap (fun i =>
        if i < j then [eqc i 1, eqc (w + i) 0] else if i = j then [eqc i 0, eqc (w + i) 1]
        else [bitAtom k State m i, eqv i (w + i)]) :=
      fun l hl => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simpa [h] using hl⟩
    exact ⟨hext (eqc i 1) (hm _ (by simp)), hext (eqc (w + i) 0) (hm _ (by simp))⟩
  · subst h
    have hm : ∀ l ∈ [eqc i 0, eqc (w + i) 1], l ∈ (List.range w).flatMap (fun i' =>
        if i' < i then [eqc i' 1, eqc (w + i') 0] else if i' = i then [eqc i' 0, eqc (w + i') 1]
        else [bitAtom k State m i', eqv i' (w + i')]) :=
      fun l hl => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simpa using hl⟩
    exact ⟨hext (eqc i 0) (hm _ (by simp)), hext (eqc (w + i) 1) (hm _ (by simp))⟩
  · have hm : ∀ l ∈ [bitAtom k State m i, eqv i (w + i)], l ∈ (List.range w).flatMap (fun i' =>
        if i' < j then [eqc i' 1, eqc (w + i') 0] else if i' = j then [eqc i' 0, eqc (w + i') 1]
        else [bitAtom k State m i', eqv i' (w + i')]) :=
      fun l hl => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by
        rw [if_neg (by omega), if_neg (by omega)]; exact hl⟩
    have hb := hih (symF m FSym.bit) (tms [i]) (hm (bitAtom k State m i) (by simp)) (.inl .bit) rfl
    simp only [Intd, tms, List.map_cons, List.map_nil, Problem.Term.eval,
      List.cons.injEq, and_true] at hb
    obtain ⟨v, hv, rfl⟩ := hb
    exact ⟨hv, (hext (eqv i (w + i)) (hm _ (by simp)) : ν i = ν (w + i)).symm⟩

theorem sound_succ_aux {w : ℕ} {S : IdbSym} {s : FSym k State}
    (hS : ∀ ps : PSym k State, symP m ps = S → ps = .inl s)
    (hI : ∀ l, Intd tm m x (.inl s) l ↔ ∃ v, v + 1 < 2 ^ w ∧ l = bitsR w v ++ bitsR w (v + 1))
    (r : Rule) (hr : r ∈ succRules k State m S w) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [succRules, List.mem_map, List.mem_range] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  rw [hS ps hps, hI]
  have hp := succ_body hih hext hj
  obtain ⟨hf, hg⟩ := succPat_bits hp
  have hv := succPat_val w j _ _ hp
  refine ⟨valF w ν, ?_, ?_⟩
  · have := valF_lt w (fun i => ν (w + i)) hg
    omega
  · show (vblk 0 (2 * w)).map ν = _
    rw [vblk_two, range_map_eq_bitsR w ν hf, range_map_eq_bitsR w _ hg, hv]

theorem sound_diff_aux {w : ℕ} {S : IdbSym} {s : FSym k State}
    (hS : ∀ ps : PSym k State, symP m ps = S → ps = .inl s)
    (hI : ∀ l, Intd tm m x (.inl s) l ↔ ∃ u v, u < 2 ^ w ∧ v < 2 ^ w ∧ u ≠ v ∧
      l = bitsR w u ++ bitsR w v)
    (r : Rule) (hr : r ∈ diffRules k State m S w) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [diffRules, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  obtain ⟨j, hj, hr⟩ := hr
  have key : ∀ (b₁ b₂ : ℕ), b₁ ≠ b₂ → r = ⟨S, vblk 0 (2 * w),
      (List.range (2 * w)).map (bitAtom k State m) ++ [eqc j b₁, eqc (w + j) b₂]⟩ →
      Intd tm m x ps (r.headVars.map ν) := by
    intro b₁ b₂ hb hrr
    subst hrr
    rw [hS ps hps, hI]
    have hbit : ∀ i < 2 * w, ν i ≤ 1 := by
      intro i hi
      have := hih _ _ (List.mem_append_left _ (List.mem_map_of_mem (f := bitAtom k State m)
        (List.mem_range.mpr hi))) (.inl .bit) rfl
      simp only [Intd, bitAtom, atomF, tms, List.map_cons, List.map_nil, Problem.Term.eval,
        List.cons.injEq, and_true] at this
      obtain ⟨v, hv, h⟩ := this
      omega
    have hf : ∀ i < w, ν i ≤ 1 := fun i hi => hbit i (by omega)
    have hg : ∀ i < w, (fun i => ν (w + i)) i ≤ 1 := fun i hi => hbit (w + i) (by omega)
    have e1 : ν j = b₁ := extEqc hext (List.mem_append_right _ (by simp))
    have e2 : ν (w + j) = b₂ := extEqc hext (List.mem_append_right _ (by simp))
    refine ⟨valF w ν, valF w (fun i => ν (w + i)), valF_lt _ _ hf, valF_lt _ _ hg, ?_, ?_⟩
    · intro heq
      have h1 := range_map_eq_bitsR w ν hf
      have h2 := range_map_eq_bitsR w _ hg
      rw [heq, ← h2] at h1
      have := congrArg (fun l => l.getD j 0) h1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some] at this
      exact hb (e1 ▸ e2 ▸ this)
    · show (vblk 0 (2 * w)).map ν = _
      rw [vblk_two, range_map_eq_bitsR w ν hf, range_map_eq_bitsR w _ hg]
  rcases hr with h | h
  · exact key 0 1 (by omega) h
  · exact key 1 0 (by omega) h

theorem sound_off : Sound tm m x (offRule k State m) := by
  intro J ν hih hext ps hps
  rw [show (offRule k State m).headSym = symF m FSym.coff from rfl, symP_eq_symF] at hps
  subst hps
  show (vblk 0 (m + 1)).map ν = bitsR (m + 1) (2 ^ m)
  rw [map_vblk, bitsR_two_pow]
  simp only [zero_add]
  refine List.map_congr_left fun i hi => ?_
  exact extEqc hext (List.mem_map_of_mem (f := fun i => eqc i (if i = m then 1 else 0)) hi)

theorem sound_all_bits {S : IdbSym} {s : FSym k State} {w : ℕ}
    (hS : ∀ ps : PSym k State, symP m ps = S → ps = .inl s)
    (hI : ∀ l, Intd tm m x (.inl s) l ↔ ∃ c < 2 ^ w, l = bitsR w c) :
    Sound tm m x (allRule k State m S w) := by
  intro J ν hih hext ps hps
  rw [hS ps hps, hI]
  have hb : ∀ i < w, ν i ≤ 1 := by
    intro i hi
    have := hih _ _ (List.mem_map_of_mem (f := bitAtom k State m) (List.mem_range.mpr hi))
      (.inl .bit) rfl
    simp only [Intd, bitAtom, atomF, tms, List.map_cons, List.map_nil, Problem.Term.eval,
      List.cons.injEq, and_true] at this
    obtain ⟨v, hv, h⟩ := this
    omega
  refine ⟨valF w ν, valF_lt _ _ hb, ?_⟩
  show (vblk 0 w).map ν = _
  rw [map_vblk, ← range_map_eq_bitsR w ν hb]
  simp

theorem sound_helper (r : Rule) (hr : r ∈ helperRules k State m) : Sound tm m x r := by
  simp only [helperRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((((hr | rfl) | hr) | hr) | hr) | rfl | rfl
  · exact sound_bit r hr
  · exact sound_zero
  · exact sound_succ_aux (s := .tsucc) (fun ps h => symP_eq_symF.mp h) (fun l => Iff.rfl) r hr
  · exact sound_succ_aux (s := .csucc) (fun ps h => symP_eq_symF.mp h) (fun l => Iff.rfl) r hr
  · exact sound_diff_aux (s := .cdiff) (fun ps h => symP_eq_symF.mp h) (fun l => Iff.rfl) r hr
  · exact sound_off
  · exact sound_all_bits (s := .call) (fun ps h => symP_eq_symF.mp h) (fun l => Iff.rfl)


/-! ### Extracting times and columns -/

theorem split_map {A B : List ℕ} {ν : ℕ → ℕ} {u v : List ℕ} (h : (A ++ B).map ν = u ++ v)
    (hl : A.length = u.length) : A.map ν = u ∧ B.map ν = v := by
  rw [List.map_append] at h
  exact List.append_inj h (by simpa using hl)

theorem teq {ν : ℕ → ℕ} {t₁ t₂ : ℕ} (h1 : (vT m).map ν = bitsR m t₁) (h2 : (vT m).map ν = bitsR m t₂)
    (l1 : t₁ < 2 ^ m) (l2 : t₂ < 2 ^ m) : t₁ = t₂ :=
  bitsR_injective l1 l2 (h1.symm.trans h2)

theorem ceq {B : List ℕ} {ν : ℕ → ℕ} {c₁ c₂ : ℕ} (h1 : B.map ν = bitsR (m + 1) c₁)
    (h2 : B.map ν = bitsR (m + 1) c₂) (l1 : c₁ < 2 ^ (m + 1)) (l2 : c₂ < 2 ^ (m + 1)) :
    c₁ = c₂ :=
  bitsR_injective l1 l2 (h1.symm.trans h2)

theorem get_tsucc {ν : ℕ → ℕ} (h : Intd tm m x (.inl .tsucc) ((vT m ++ vT' m).map ν)) :
    ∃ v, v + 1 < 2 ^ m ∧ (vT m).map ν = bitsR m v ∧ (vT' m).map ν = bitsR m (v + 1) := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, (split_map h (by simp)).1, (split_map h (by simp)).2⟩

theorem get_csucc {A B : List ℕ} (hA : A.length = m + 1) {ν : ℕ → ℕ}
    (h : Intd tm m x (.inl .csucc) ((A ++ B).map ν)) :
    ∃ v, v + 1 < 2 ^ (m + 1) ∧ A.map ν = bitsR (m + 1) v ∧ B.map ν = bitsR (m + 1) (v + 1) := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, (split_map h (by simp [hA])).1, (split_map h (by simp [hA])).2⟩

theorem get_T {s : FSym k State} {ν : ℕ → ℕ} {P : ℕ → Prop}
    (h : Intd tm m x (.inl s) ((vT m).map ν))
    (hs : ∀ l, Intd tm m x (.inl s) l ↔ ∃ t < 2 ^ m, l = bitsR m t ∧ P t) :
    ∃ t < 2 ^ m, (vT m).map ν = bitsR m t ∧ P t := (hs _).mp h

theorem get_TC {s : FSym k State} {B : List ℕ} (hB : B.length = m + 1) {ν : ℕ → ℕ}
    {P : ℕ → ℕ → Prop} (h : Intd tm m x (.inl s) ((vT m ++ B).map ν))
    (hs : ∀ l, Intd tm m x (.inl s) l ↔ ∃ t < 2 ^ m, ∃ c < 2 ^ (m + 1),
      l = bitsR m t ++ bitsR (m + 1) c ∧ P t c) :
    ∃ t < 2 ^ m, ∃ c < 2 ^ (m + 1), (vT m).map ν = bitsR m t ∧ B.map ν = bitsR (m + 1) c ∧
      P t c := by
  obtain ⟨t, ht, c, hc, h, hp⟩ := (hs _).mp h
  exact ⟨t, ht, c, hc, (split_map h (by simp)).1, (split_map h (by simp)).2, hp⟩

theorem head_abs (t : ℕ) (i : Fin k) : |(run tm x t).workTapePos i| ≤ t :=
  abs_workTapePos_runFrom_le x t i

theorem inPos_lt (t : ℕ) : (run tm x t).inputPos.val < x.length + 2 := (run tm x t).inputPos.isLt


/-! ### The rules of a situation -/

open Turing.MultiTapeTM.Feature in
theorem sound_sit (σ : Situation k State) (r : Rule)
    (hr : r ∈ sitRules tm m x.length σ) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [sitRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.mem_flatMap, List.mem_finRange, true_and] at hr
  rcases hr with (((((rfl | rfl) | ⟨o, -, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, rfl⟩) | ⟨i, s, -, rfl⟩)
  · -- the situation
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hst⟩ := get_T (P := fun t => (state (some σ.1)).Holds (run tm x t))
      (ihF hih (s := .st (some σ.1)) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h2, hin⟩ := get_T (P := fun t => (inRead σ.2.1).Holds (run tm x t))
      (ihF hih (s := .inr σ.2.1) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    have hrd : ∀ i, (read i (σ.2.2 i)).Holds (run tm x t) := by
      intro i
      obtain ⟨t'', ht'', h3, hrd⟩ := get_T (P := fun t => (read i (σ.2.2 i)).Holds (run tm x t))
        (ihF hih (s := .wr i (σ.2.2 i)) (vs := vT m) (by simp)) (fun l => Iff.rfl)
      rwa [teq h1 h3 ht ht'']
    rw [teq h1 h2 ht ht'] at hst
    rw [← teq h1 h2 ht ht'] at hin
    exact ⟨t, ht, h1, (holds_sit_iff σ).mpr ⟨by rwa [teq h1 h2 ht ht'] , hin, hrd⟩⟩
  · -- the state
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hs⟩ := get_T (P := fun t => (sit σ).Holds (run tm x t))
      (ihF hih (s := .sit σ) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    refine ⟨t + 1, hv, h3, ?_⟩
    rw [run_succ, holds_step_state_iff]
    exact Or.inr ⟨σ, by simp, hs⟩
  · -- the output
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hs⟩ := get_T (P := fun t => (sit σ).Holds (run tm x t))
      (ihF hih (s := .sit σ) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', ho⟩ := get_T (P := fun t => (out o).Holds (run tm x t))
      (ihF hih (s := .out o) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at ho
    refine ⟨t + 1, hv, h3, ?_⟩
    rw [run_succ, holds_step_out_iff]
    exact Or.inr ⟨(σ, o), by simp, hs, ho⟩
  · -- the input head
    rw [symP_eq_symInp.mp hps]
    obtain ⟨t, ht, h1, hs⟩ := get_T (P := fun t => (sit σ).Holds (run tm x t))
      (ihF hih (s := .sit σ) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', hp⟩ := (show Intd tm m x (.inr j) ((vT m).map ν) from
      ihI hih (j := j) (vs := vT m) (by simp))
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at hp
    refine ⟨t + 1, hv, h3, ?_⟩
    rw [run_succ, holds_step_inPos_iff]
    right
    have hjl : j < x.length + 2 := by rw [← hp]; exact inPos_lt t
    have hb := le_add_one_of_moveInputPosNat_eq (d := (tm.actionOf σ).inputTape) hjl rfl
    refine ⟨(σ, j), ?_, hs, hp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by omega, hjl, by simp⟩
  · -- a work head
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hs⟩ := get_T (P := fun t => (sit σ).Holds (run tm x t))
      (ihF hih (s := .sit σ) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', c, hc, h1', hC, hh⟩ := get_TC (by simp)
      (P := fun t c => (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t))
      (ihF hih (s := .hd i) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at hh
    -- the new column
    have hpos := hh
    simp only [holds_head] at hpos
    have hab := head_abs (tm := tm) (x := x) t i
    rw [hpos, abs_le] at hab
    obtain ⟨c', hc', hC', hcc⟩ : ∃ c' < 2 ^ (m + 1), (vC' m).map ν = bitsR (m + 1) c' ∧
        (c' : ℤ) = c + (((tm.actionOf σ).workTapes i).2 : ℤ) := by
      rcases hd : ((tm.actionOf σ).workTapes i).2 with _ | _ | _
      · -- no move
        have heq : (vC' m).map ν = (vC m).map ν := by
          simp only [vC, vC', map_vblk]
          refine List.map_congr_left fun l hl => ?_
          simp only [List.mem_range] at hl
          refine (extEqv hext (u := 2 * m + l) (v := 3 * m + 1 + l)
            (List.mem_append_right _ (show _ ∈ mvLits k State m ((tm.actionOf σ).workTapes i).2 by
              rw [hd]
              simp only [mvLits, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
              right; exact ⟨l, hl, rfl⟩))).symm
        exact ⟨c, hc, heq.trans hC, by simp⟩
      · -- left
        obtain ⟨u, hu, h4, h5⟩ := get_csucc (A := vC' m) (B := vC m) (by simp)
          (ihF hih (s := .csucc) (vs := vC' m ++ vC m) (List.mem_append_right _
            (show _ ∈ mvLits k State m ((tm.actionOf σ).workTapes i).2 by rw [hd]; simp [mvLits])))
        have := ceq h5 hC (by omega) hc
        exact ⟨u, by omega, h4, by simp; omega⟩
      · -- right
        obtain ⟨u, hu, h4, h5⟩ := get_csucc (A := vC m) (B := vC' m) (by simp)
          (ihF hih (s := .csucc) (vs := vC m ++ vC' m) (List.mem_append_right _
            (show _ ∈ mvLits k State m ((tm.actionOf σ).workTapes i).2 by rw [hd]; simp [mvLits])))
        have := ceq h4 hC (by omega) hc
        exact ⟨u + 1, hu, h5, by simp; omega⟩
    refine ⟨t + 1, hv, c', hc', ?_, ?_⟩
    · simp only [List.map_append, h3, hC']
    · rw [run_succ, holds_step_head_iff tm (T := t) (head_abs t i)]
      right
      refine ⟨σ, ?_, hs, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [abs_le]; constructor <;> push_cast <;> omega
      · simp only [holds_head]; rw [hpos]; push_cast; omega
  · -- a work cell
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hs⟩ := get_T (P := fun t => (sit σ).Holds (run tm x t))
      (ihF hih (s := .sit σ) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', c, hc, h1', hC, hh⟩ := get_TC (by simp)
      (P := fun t c => (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t))
      (ihF hih (s := .hd i) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t'', ht'', c'', hc'', h1'', hC'', hcl⟩ := get_TC (by simp)
      (P := fun t c => (cell i ((c : ℤ) - 2 ^ m) s).Holds (run tm x t))
      (ihF hih (s := .cl i s) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at hh
    rw [teq h1'' h1 ht'' ht, ceq hC'' hC hc'' hc] at hcl
    refine ⟨t + 1, hv, c, hc, by simp only [List.map_append, h3, hC], ?_⟩
    rw [run_succ, holds_step_cell_iff]
    exact Or.inr ⟨(σ, s), by simp, hs, hh, hcl⟩


/-! ### The tape rules -/

open Turing.MultiTapeTM.Feature in
theorem sound_tape (r : Rule) (hr : r ∈ tapeRules k State m) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [tapeRules, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨i, s, -, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl | rfl | rfl⟩
  · -- frame
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, c, hc, h1, hC, hcl⟩ := get_TC (by simp)
      (P := fun t c => (cell i ((c : ℤ) - 2 ^ m) s).Holds (run tm x t))
      (ihF hih (s := .cl i s) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', c', hc', h1', hC', hnh⟩ := get_TC (by simp)
      (P := fun t c => ¬ (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t))
      (ihF hih (s := .nhd i) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht, ceq hC' hC hc' hc] at hnh
    refine ⟨t + 1, hv, c, hc, by simp only [List.map_append, h3, hC], ?_⟩
    rw [run_succ, holds_step_cell_iff]
    exact Or.inl ⟨hcl, Or.inr hnh⟩
  · -- halted cell
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, c, hc, h1, hC, hcl⟩ := get_TC (by simp)
      (P := fun t c => (cell i ((c : ℤ) - 2 ^ m) s).Holds (run tm x t))
      (ihF hih (s := .cl i s) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', hst⟩ := get_T (P := fun t => (state none).Holds (run tm x t))
      (ihF hih (s := .st none) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at hst
    refine ⟨t + 1, hv, c, hc, by simp only [List.map_append, h3, hC], ?_⟩
    rw [run_succ, holds_step_cell_iff]
    exact Or.inl ⟨hcl, Or.inl hst⟩
  · -- read
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, c, hc, h1, hC, hh⟩ := get_TC (by simp)
      (P := fun t c => (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t))
      (ihF hih (s := .hd i) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', c', hc', h1', hC', hcl⟩ := get_TC (by simp)
      (P := fun t c => (cell i ((c : ℤ) - 2 ^ m) s).Holds (run tm x t))
      (ihF hih (s := .cl i s) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    rw [teq h1' h1 ht' ht, ceq hC' hC hc' hc] at hcl
    refine ⟨t, ht, h1, (holds_read_iff (T := t) (head_abs t i) s).mpr ⟨_, ?_, hh, hcl⟩⟩
    rw [mem_window_iff_abs_le]
    have := head_abs (tm := tm) (x := x) t i
    simp only [holds_head] at hh
    rwa [hh] at this
  · -- not the head
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, c', hc', h1, hC', hh⟩ := get_TC (by simp)
      (P := fun t c => (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t))
      (ihF hih (s := .hd i) (vs := vT m ++ vC' m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨u, v, hu, hv, huv, hd⟩ := (show Intd tm m x (.inl .cdiff) ((vC m ++ vC' m).map ν) from
      ihF hih (s := .cdiff) (vs := vC m ++ vC' m) (by simp))
    obtain ⟨h5, h6⟩ := split_map hd (by simp)
    have := ceq h6 hC' hv hc'
    subst this
    refine ⟨t, ht, u, hu, by simp only [List.map_append, h1, h5], fun hh' => ?_⟩
    simp only [holds_head] at hh hh'
    rw [hh] at hh'
    exact huv (by omega)
  · -- halted head
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, c, hc, h1, hC, hh⟩ := get_TC (by simp)
      (P := fun t c => (head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t))
      (ihF hih (s := .hd i) (vs := vT m ++ vC m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', hst⟩ := get_T (P := fun t => (state none).Holds (run tm x t))
      (ihF hih (s := .st none) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at hst
    refine ⟨t + 1, hv, c, hc, by simp only [List.map_append, h3, hC], ?_⟩
    rw [run_succ, holds_step_head_iff tm (T := t) (head_abs t i)]
    exact Or.inl ⟨hst, hh⟩
  · -- initial head
    rw [symP_eq_symF.mp hps]
    have h1 : (vT m).map ν = bitsR m 0 := ihF hih (s := .tzero) (vs := vT m) (by simp)
    have h2 : (vC m).map ν = bitsR (m + 1) (2 ^ m) := ihF hih (s := .coff) (vs := vC m) (by simp)
    refine ⟨0, by positivity, 2 ^ m, by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega,
      by simp only [List.map_append, h1, h2], ?_⟩
    simp [run, runFrom, MultiTapeNTM.initCfg, Cfg.init]
  · -- initial cell
    rw [symP_eq_symF.mp hps]
    have h1 : (vT m).map ν = bitsR m 0 := ihF hih (s := .tzero) (vs := vT m) (by simp)
    obtain ⟨c, hc, h2⟩ := (show Intd tm m x (.inl .call) ((vC m).map ν) from
      ihF hih (s := .call) (vs := vC m) (by simp))
    refine ⟨0, by positivity, c, hc, by simp only [List.map_append, h1, h2], ?_⟩
    simp [run, runFrom, MultiTapeNTM.initCfg, Cfg.init]

/-! ### Control rules -/

open Turing.MultiTapeTM.Feature in
theorem sound_ctrl (r : Rule) (hr : r ∈ ctrlRules tm m x) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [ctrlRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range] at hr
  rcases hr with ((rfl | rfl | rfl | rfl | rfl) | ⟨o, -, rfl⟩) | ⟨j, hj, rfl | rfl⟩
  · -- halted state
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hst⟩ := get_T (P := fun t => (state none).Holds (run tm x t))
      (ihF hih (s := .st none) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    refine ⟨t + 1, hv, h3, ?_⟩
    rw [run_succ, holds_step_state_iff]
    exact Or.inl ⟨hst, rfl⟩
  · rw [symP_eq_symF.mp hps]
    have h1 : (vT m).map ν = bitsR m 0 := ihF hih (s := .tzero) (vs := vT m) (by simp)
    exact ⟨0, by positivity, h1, by simp [run, runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
  · rw [symP_eq_symF.mp hps]
    have h1 : (vT m).map ν = bitsR m 0 := ihF hih (s := .tzero) (vs := vT m) (by simp)
    exact ⟨0, by positivity, h1, by simp [run, runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
  · rw [symP_eq_symInp.mp hps]
    have h1 : (vT m).map ν = bitsR m 0 := ihF hih (s := .tzero) (vs := vT m) (by simp)
    exact ⟨0, by positivity, h1, by simp [run, runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
  · -- acceptance
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hst⟩ := get_T (P := fun t => (state none).Holds (run tm x t))
      (ihF hih (s := .st none) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', ho⟩ := get_T (P := fun t => (out (.one true)).Holds (run tm x t))
      (ihF hih (s := .out (.one true)) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    rw [teq h1' h1 ht' ht] at ho
    exact ⟨rfl, t, ht, hst, ho⟩
  · -- halted output
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hst⟩ := get_T (P := fun t => (state none).Holds (run tm x t))
      (ihF hih (s := .st none) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', ho⟩ := get_T (P := fun t => (out o).Holds (run tm x t))
      (ihF hih (s := .out o) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at ho
    refine ⟨t + 1, hv, h3, ?_⟩
    rw [run_succ, holds_step_out_iff]
    exact Or.inl ⟨hst, ho⟩
  · -- halted input head
    rw [symP_eq_symInp.mp hps]
    obtain ⟨t, ht, h1, hst⟩ := get_T (P := fun t => (state none).Holds (run tm x t))
      (ihF hih (s := .st none) (vs := vT m) (by simp)) (fun l => Iff.rfl)
    obtain ⟨t', ht', h1', hp⟩ := (show Intd tm m x (.inr j) ((vT m).map ν) from
      ihI hih (j := j) (vs := vT m) (by simp))
    obtain ⟨v, hv, h2, h3⟩ := get_tsucc (ihF hih (s := .tsucc) (vs := vT m ++ vT' m) (by simp [tsuccAtom]))
    rw [teq h2 h1 (by omega) ht] at h3 hv
    rw [teq h1' h1 ht' ht] at hp
    refine ⟨t + 1, hv, h3, ?_⟩
    rw [run_succ, holds_step_inPos_iff]
    exact Or.inl ⟨hst, hp⟩
  · -- the input symbol
    rw [symP_eq_symF.mp hps]
    obtain ⟨t, ht, h1, hp⟩ := (show Intd tm m x (.inr j) ((vT m).map ν) from
      ihI hih (j := j) (vs := vT m) (by simp))
    refine ⟨t, ht, h1, (holds_inRead_iff _).mpr ⟨j, ?_, hp, rfl⟩⟩
    rw [Finset.mem_range]
    simp only [holds_inPos] at hp
    rw [← hp]; exact inPos_lt t

/-! ### Loops and all rules -/

theorem sound_loop (r : Rule) (hr : r ∈ loopRules k State m) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [loopRules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hr
  obtain ⟨s, rfl⟩ := hr
  rw [symP_eq_symF.mp hps]
  exact ihF hih (s := s) (by simp)

theorem sound_inpLoop (r : Rule) (hr : r ∈ inpLoopRules k State m x.length) : Sound tm m x r := by
  intro J ν hih hext ps hps
  simp only [inpLoopRules, List.mem_map, List.mem_range] at hr
  obtain ⟨j, -, rfl⟩ := hr
  rw [symP_eq_symInp.mp hps]
  exact ihI hih (j := j) (by simp)

theorem sound_simRules (r : Rule) (hr : r ∈ simRules tm m x) : Sound tm m x r := by
  simp only [simRules, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and] at hr
  rcases hr with ((((h | h) | h) | ⟨σ, h⟩) | h) | h
  · exact sound_helper r h
  · exact sound_loop r h
  · exact sound_inpLoop r h
  · exact sound_sit σ r h
  · exact sound_tape r h
  · exact sound_ctrl r h

/-- **Soundness**: every derived fact is intended. -/
theorem derives_intd {J : Set Fact} {S : IdbSym} {l : List ℕ}
    (h : Derives (simProg tm m x) J S l) : ∀ ps, symP m ps = S → Intd tm m x ps l := by
  induction h with
  | rule r hr ν hidb hext ih =>
    exact sound_simRules r hr J ν (fun S ts hl ps hps => ih S ts hl ps hps) hext

end ProofSim
