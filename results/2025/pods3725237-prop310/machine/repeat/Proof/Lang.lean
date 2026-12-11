import Proof.Complete
import Proof.StrongMin

/-!
# The NFAs of the reduction

`kN` is the NFA of `K`, and `lsN` the list `L₀, …, Lₘ`: `L₀` holds the vertical-error patterns, `Lⱼ₊₁`
the patterns comparing bit `j` of counters; all hold the error patterns and a fresh letter `@ⱼ`.
-/

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

/-- Every item of a pattern reads at least one letter. -/
lemma linLang_length_le {p : List Item} {w : List ℕ} (h : LinLang p w) : p.length ≤ w.length := by
  induction p generalizing w with
  | nil => simp
  | cons it p ih =>
    obtain ⟨L, S⟩ := it
    obtain ⟨u, a, v, rfl, -, -, hv⟩ := h
    have := ih hv
    simp; omega

lemma linLang_one {c : ℕ} {w : List ℕ} : LinLang [one [c]] w ↔ w = [c] := by
  rw [one, linLang_single]
  constructor
  · rintro ⟨u, a, rfl, hu, ha⟩
    have : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => by simpa using hu y hy
    subst this; simp at ha; simp [ha]
  · rintro rfl; exact ⟨[], c, rfl, by simp, by simp⟩

section Defs

variable (tm : MultiTapeTM k Bool St) (x : List Bool) (m : ℕ)

/-- The bound on the lengths of the patterns. -/
def wB : ℕ := (x.length + 3) * (m + 2) + 3 * m + 10

noncomputable def l0pats : List (List Item) :=
  g0pats k St tm m ++ fpats k St m ++ [[one [atC k St m 0]]]

noncomputable def ljpats (j : ℕ) : List (List Item) :=
  gjpats k St m j ++ fpats k St m ++ [[one [atC k St m (j + 1)]]]

/-- The NFA of `K`. -/
noncomputable def kN : Problem.NFAData := linNFA (wB x m) [kpat k St tm.q₀ m x]

/-- The NFAs `L₀, …, Lₘ`. -/
noncomputable def lsN : List Problem.NFAData :=
  linNFA (wB x m) (l0pats tm m) :: (List.range m).map fun j => linNFA (wB x m) (ljpats (k := k) (St := St) m j)

end Defs

section Lengths

variable {tm : MultiTapeTM k Bool St} {x : List Bool} {m : ℕ}

lemma fpats_len (hm : 0 < m) {P : List Item} (hP : P ∈ fpats k St m) :
    2 ≤ P.length ∧ P.length ≤ 2 * m + 2 := by
  simp only [fpats, List.mem_append, f1pats, f2pats, f5pats, f6pats, List.mem_flatMap,
    List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hP
  rcases hP with ((⟨j, hj, x, -, rfl | ⟨i0, -, rfl⟩⟩ | ⟨l, -, rfl | ⟨i0, -, rfl⟩⟩) |
    (rfl | ⟨i0, -, rfl⟩)) | (rfl | rfl | ⟨r, -, rfl⟩) <;>
    simp [f1carry, f1nocarry, f2zero, f2nz, f5eq, f5neq, f6a, f6b, f6c] <;> omega

lemma g0pats_len {P : List Item} (hP : P ∈ g0pats k St tm m) :
    2 * m + 2 ≤ P.length ∧ P.length ≤ 2 * m + 3 := by
  simp only [g0pats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hP
  obtain ⟨l, -, rfl | rfl⟩ := hP <;> simp [g0a, g0b, g0first, g0last] <;> omega

lemma gjpats_len {j : ℕ} (hj : j < m) {P : List Item} (hP : P ∈ gjpats k St m j) :
    m + 2 ≤ P.length ∧ P.length ≤ m + 2 := by
  simp only [gjpats, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl <;> simp [gj] <;> omega

lemma kpat_len : (kpat k St tm.q₀ m x).length < wB x m := by
  simp only [kpat, List.length_append, fpat_length, List.length_singleton, wB]
  have : (x.length + 2) * (m + 1) ≤ (x.length + 3) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

lemma l0pats_len (hm : 0 < m) : ∀ P ∈ l0pats tm m, P.length < wB x m := by
  intro P hP
  simp only [l0pats, List.mem_append, List.mem_singleton] at hP
  have : 3 * m + 10 ≤ wB x m := by simp [wB]
  rcases hP with (h | h) | rfl
  · have := g0pats_len h; omega
  · have := fpats_len hm h; omega
  · simp; omega

lemma ljpats_len (hm : 0 < m) {j : ℕ} (hj : j < m) :
    ∀ P ∈ ljpats (k := k) (St := St) m j, P.length < wB x m := by
  intro P hP
  simp only [ljpats, List.mem_append, List.mem_singleton] at hP
  have : 3 * m + 10 ≤ wB x m := by simp [wB]
  rcases hP with (h | h) | rfl
  · have := gjpats_len hj h; omega
  · have := fpats_len hm h; omega
  · simp; omega

end Lengths

section Mem

variable {tm : MultiTapeTM k Bool St} {x : List Bool} {m : ℕ}

@[simp] lemma lsN_length : (lsN tm x m).length = m + 1 := by simp [lsN]

lemma lsAt_zero : LsAt (lsN tm x m) 0 = linNFA (wB x m) (l0pats tm m) := by
  simp [LsAt, lsN]

lemma lsAt_succ {j : ℕ} (hj : j < m) :
    LsAt (lsN tm x m) (j + 1) = linNFA (wB x m) (ljpats (k := k) (St := St) m j) := by
  simp [LsAt, lsN, List.getElem?_range hj]

/-- Membership in `L₀`. -/
lemma mem_l0 (hm : 0 < m) (w : List ℕ) : w ∈ (LsAt (lsN tm x m) 0).lang ↔
    (∃ P ∈ g0pats k St tm m, LinLang P w) ∨ (∃ P ∈ fpats k St m, LinLang P w) ∨
      w = [atC k St m 0] := by
  rw [lsAt_zero, mem_linNFA (l0pats_len hm)]
  simp only [l0pats, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨P, (h | h) | rfl, hl⟩
    · exact Or.inl ⟨P, h, hl⟩
    · exact Or.inr (Or.inl ⟨P, h, hl⟩)
    · exact Or.inr (Or.inr (linLang_one.mp hl))
  · rintro (⟨P, h, hl⟩ | ⟨P, h, hl⟩ | rfl)
    · exact ⟨P, Or.inl (Or.inl h), hl⟩
    · exact ⟨P, Or.inl (Or.inr h), hl⟩
    · exact ⟨_, Or.inr rfl, linLang_one.mpr rfl⟩

/-- Membership in `Lⱼ₊₁`. -/
lemma mem_lj (hm : 0 < m) {j : ℕ} (hj : j < m) (w : List ℕ) : w ∈ (LsAt (lsN tm x m) (j + 1)).lang ↔
    (∃ P ∈ gjpats k St m j, LinLang P w) ∨ (∃ P ∈ fpats k St m, LinLang P w) ∨
      w = [atC k St m (j + 1)] := by
  rw [lsAt_succ hj, mem_linNFA (ljpats_len hm hj)]
  simp only [ljpats, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨P, (h | h) | rfl, hl⟩
    · exact Or.inl ⟨P, h, hl⟩
    · exact Or.inr (Or.inl ⟨P, h, hl⟩)
    · exact Or.inr (Or.inr (linLang_one.mp hl))
  · rintro (⟨P, h, hl⟩ | ⟨P, h, hl⟩ | rfl)
    · exact ⟨P, Or.inl (Or.inl h), hl⟩
    · exact ⟨P, Or.inl (Or.inr h), hl⟩
    · exact ⟨_, Or.inr rfl, linLang_one.mpr rfl⟩

/-- Membership in all of `L₀, …, Lₘ`. -/
lemma mem_all (hm : 0 < m) (w : List ℕ) :
    (∀ j < (lsN tm x m).length, w ∈ (LsAt (lsN tm x m) j).lang) ↔
      (∃ P ∈ fpats k St m, LinLang P w) ∨
      ((∃ P ∈ g0pats k St tm m, LinLang P w) ∧ ∀ j < m, ∃ P ∈ gjpats k St m j, LinLang P w) := by
  rw [lsN_length]
  constructor
  · intro h
    by_cases hF : ∃ P ∈ fpats k St m, LinLang P w
    · exact Or.inl hF
    right
    have h0 := (mem_l0 hm w).mp (h 0 (by omega))
    rcases h0 with h0 | h0 | h0
    · refine ⟨h0, fun j hj => ?_⟩
      have := (mem_lj hm hj w).mp (h (j + 1) (by omega))
      rcases this with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hF
      · obtain ⟨P, hP, hl⟩ := h0
        have := linLang_length_le hl
        have := (g0pats_len hP).1
        rw [h1] at *; simp at *; omega
    · exact absurd h0 hF
    · exfalso
      have := (mem_lj hm hm w).mp (h 1 (by omega))
      rcases this with ⟨P, hP, hl⟩ | h1 | h1
      · have h1 := linLang_length_le hl; have h2 := (gjpats_len hm hP).1
        rw [h0] at h1; simp at h1; omega
      · exact hF h1
      · rw [h0] at h1; simp at h1; exact absurd (atC_inj h1) (by omega)
  · rintro (hF | ⟨h0, hj⟩) j hj'
    · rcases j with _ | j
      · exact (mem_l0 hm w).mpr (Or.inr (Or.inl hF))
      · exact (mem_lj hm (by omega) w).mpr (Or.inr (Or.inl hF))
    · rcases j with _ | j
      · exact (mem_l0 hm w).mpr (Or.inl h0)
      · exact (mem_lj hm (by omega) w).mpr (Or.inl (hj j (by omega)))

end Mem

section Short

variable {tm : MultiTapeTM k Bool St} {x : List Bool} {m : ℕ}

lemma short_mem (hm : 0 < m) {j : ℕ} (hj : j < m + 1) {w : List ℕ} (hw : w.length ≤ 1) :
    w ∈ (LsAt (lsN tm x m) j).lang ↔ w = [atC k St m j] := by
  rcases j with _ | j
  · rw [mem_l0 hm]
    constructor
    · rintro (⟨P, hP, hl⟩ | ⟨P, hP, hl⟩ | h)
      · have := linLang_length_le hl; have := (g0pats_len hP).1; omega
      · have := linLang_length_le hl; have := (fpats_len hm hP).1; omega
      · exact h
    · intro h; exact Or.inr (Or.inr h)
  · rw [mem_lj hm (by omega)]
    constructor
    · rintro (⟨P, hP, hl⟩ | ⟨P, hP, hl⟩ | h)
      · have := linLang_length_le hl; have := (gjpats_len (by omega) hP).1; omega
      · have := linLang_length_le hl; have := (fpats_len hm hP).1; omega
      · exact h
    · intro h; exact Or.inr (Or.inr h)

end Short

section Assembly

variable (tm : MultiTapeTM k Bool St) (x : List Bool) {m : ℕ}

/-- The hypotheses of the strong-minimality lemma. -/
theorem hyps (hm : 0 < m) : Hyps (kN tm x m) (lsN tm x m) hashC (atC k St m) := by
  refine ⟨by simp [lsN], fun w hw => ?_, fun i => ?_, fun j hj => ?_, fun i j hj => ?_⟩
  · rw [kN, mem_linNFA (fun P hP => by simp at hP; rw [hP]; exact kpat_len)] at hw
    simp only [List.mem_singleton, exists_eq_left] at hw
    obtain ⟨h2, h0, hl, hint⟩ := kpat_interior tm.q₀ hm hw
    refine ⟨(w.drop 1).take (w.length - 2), ?_, fun a ha => ?_⟩
    · apply List.ext_getElem (by simp; omega)
      intro p h1 h2'
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2']
      rcases p with _ | p
      · simpa using h0
      · rw [List.getD_cons_succ]
        rcases Nat.lt_or_ge p (w.length - 2) with h3 | h3
        · rw [List.getD_append _ _ _ _ (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_take, h3, Nat.add_comm]
        · have : p = w.length - 2 := by simp at h2'; omega
          subst this
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp only [List.length_take, List.length_drop, show min (w.length - 2) (w.length - 1) =
            w.length - 2 by omega, Nat.sub_self, List.getD_cons_zero]
          rw [show w.length - 2 + 1 = w.length - 1 by omega]; exact hl
    · obtain ⟨q, hq, rfl⟩ := mem_slice (w := w) (p := 1) (l := w.length - 2) (by simpa [slice] using ha)
      have := hint (1 + q) (by omega) (by omega)
      rw [List.mem_append, mem_allBits, lamS, mem_lset] at this
      refine ⟨?_, fun i => ?_⟩
      · rcases this with ⟨r, -, y, hy⟩ | ⟨l, -, hl⟩
        · rw [hy]; exact (hashC_ne_bitC _ _).symm
        · rw [← hl]; exact (hashC_ne_code _).symm
      · rcases this with ⟨r, hr, y, hy⟩ | ⟨l, -, hl⟩
        · rw [hy]; exact (atC_ne_bitC hr _ _).symm
        · rw [← hl]; exact (atC_ne_code _ _ _).symm
  · simp only [hashC, atC]; omega
  · intro h
    have := (short_mem hm (by simpa using hj) (by simp)).mp h
    simp at this
  · simp only [lsN_length] at hj
    rw [short_mem hm (by omega) (by simp)]
    constructor
    · intro h; simp at h; exact atC_inj h
    · rintro rfl; rfl

/-- **The words of `K` without a factor in every `Lⱼ` are the error-free encoded words.** -/
theorem escape_iff_good (hm : 0 < m) :
    (∃ w ∈ (kN tm x m).lang, ∀ f, f <:+: w → ∃ j < (lsN tm x m).length,
        f ∉ (LsAt (lsN tm x m) j).lang) ↔
      ∃ B β, ∃ ls : ℕ → Letter k St, Good tm x m B β ls := by
  have hK : ∀ w, w ∈ (kN tm x m).lang ↔ LinLang (kpat k St tm.q₀ m x) w := by
    intro w
    rw [kN, mem_linNFA (fun P hP => by simp at hP; rw [hP]; exact kpat_len)]
    simp
  have hall := mem_all (tm := tm) (x := x) hm
  constructor
  · rintro ⟨w, hw, hno⟩
    rw [hK] at hw
    -- no factor of `w` is in every `Lⱼ`
    have hno' : ∀ f, f <:+: w → ¬ ((∃ P ∈ fpats k St m, LinLang P f) ∨
        ((∃ P ∈ g0pats k St tm m, LinLang P f) ∧ ∀ j < m, ∃ P ∈ gjpats k St m j, LinLang P f)) := by
      intro f hf h
      obtain ⟨j, hj, hnot⟩ := hno f hf
      exact hnot ((hall f).mpr h j hj)
    have hF : ∀ (Q : List (List Item)), (∀ P ∈ Q, P ∈ fpats k St m) →
        ¬ ∃ g, g <:+: w ∧ ∃ P ∈ Q, LinLang P g := by
      rintro Q hQ ⟨g, hg, P, hP, hl⟩
      exact hno' g hg (Or.inl ⟨P, hQ P hP, hl⟩)
    obtain ⟨B, β, ls, rfl, hkc⟩ := kpat_struct tm.q₀ hm hw
      (hF _ fun P hP => by simp [fpats, hP])
    refine ⟨B, β, ls, hkc, fun b hb => ?_, fun b hb => ?_, fun b hb hi => ?_,
      fun b b' h1 h2 h3 h4 => ?_⟩
    · by_contra hc
      exact hF _ (fun P hP => by simp [fpats, hP]) ((factor_f1).mpr ⟨b, hb, hc⟩)
    · by_contra hc
      exact hF _ (fun P hP => by simp [fpats, hP]) ((factor_f2 hm).mpr ⟨b, hb, hc⟩)
    · intro hc
      exact hF _ (fun P hP => by simp [fpats, hP]) ((factor_f5 hm).mpr ⟨b, hb, hi, hc⟩)
    · by_contra hc
      obtain ⟨g, hg, h0, hj⟩ := (factor_g tm hm).mpr ⟨b, b', h1, h2, h3, h4, hc⟩
      exact hno' g hg (Or.inr ⟨h0, hj⟩)
  · rintro ⟨B, β, ls, hg⟩
    refine ⟨encW m B β ls, (hK _).mpr (kpat_of tm.q₀ hm hg.kc), fun f hf => ?_⟩
    by_contra hc
    push_neg at hc
    rcases (hall f).mp hc with ⟨P, hP, hl⟩ | ⟨h0, hj⟩
    · simp only [fpats, List.mem_append] at hP
      rcases hP with ((h | h) | h) | h
      · obtain ⟨b, hb, hne⟩ := (factor_f1).mp ⟨f, hf, P, h, hl⟩
        exact hne (hg.e1 b hb)
      · obtain ⟨b, hb, hne⟩ := (factor_f2 hm).mp ⟨f, hf, P, h, hl⟩
        exact hne (hg.e2 b hb)
      · obtain ⟨b, hb, hi, hne⟩ := (factor_f5 hm).mp ⟨f, hf, P, h, hl⟩
        exact hg.e5 b hb hi hne
      · exact factor_f6 hm ⟨f, hf, P, h, hl⟩
    · obtain ⟨b, b', h1, h2, h3, h4, hne⟩ := (factor_g tm hm).mp ⟨f, hf, h0, hj⟩
      exact hne (hg.eG b b' h1 h2 h3 h4)

end Assembly

end Proof
