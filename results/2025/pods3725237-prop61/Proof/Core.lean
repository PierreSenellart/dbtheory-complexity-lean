import Proof.Encode
import Proof.Crpq

/-! # The language-theoretic core of the reduction -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]

theorem single_mem {S : Type} (M : NFA (Fin 8) S) (ℓ : Fin 8) :
    [ℓ] ∈ M.accepts ↔ ∃ s ∈ M.start, ∃ t ∈ M.step s ℓ, t ∈ M.accept := by
  rw [mem_accepts_iff]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩; exact ⟨s, hs, t, reach_single.mp h, ht⟩
  · rintro ⟨s, hs, t, h, ht⟩; exact ⟨s, hs, t, ht, reach_single.mpr h⟩

theorem nil_not_mem {o : OTag} (ho : o ≠ .K) (y : B) : [] ∉ (semNFA o y).accepts := by
  rw [mem_accepts_iff]
  rintro ⟨s, hs, t, ht, h⟩
  rw [reach_nil] at h
  subst h
  rcases s with ⟨σ, s1, s2⟩
  rw [start_iff] at hs
  rw [accept_iff] at ht
  cases o
  · exact ho rfl
  all_goals
    rcases σ with t | t | t | t | t | t <;> cases t <;>
      simp_all [initCond, finalCond]

theorem dollar_bang_mem {o : OTag} (ho : o ≠ .K) (y : B) :
    [LDol, LBang] ∈ (semNFA o y).accepts := by
  cases o
  · exact absurd rfl ho
  · rw [mem_accepts_union _ _ _ _ _ (start_L0 y)]
    exact Or.inl ((lang_Z (by decide) y _).mpr rfl)
  · rw [mem_accepts_union _ _ _ _ _ (start_Ly y)]
    exact Or.inl ((lang_Z (by decide) y _).mpr rfl)

theorem bang_mem_L0 : [LBang] ∈ (semNFA .L0 (m0 B)).accepts := by
  rw [single_mem]
  refine ⟨st0 B (.V .v0), (start_L0 _ _).mpr (Or.inr (Or.inr (Or.inr rfl))), st0 B (.V .bang),
    (vstep_v0 _ _ _ _ _).mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, (vacc _ _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

theorem dol_mem_Ly (y : B) : [LDol] ∈ (semNFA .Ly y).accepts := by
  rw [single_mem]
  refine ⟨st0 B (.G .g0), (start_Ly _ _).mpr (Or.inr (Or.inr (Or.inr rfl))), st0 B (.G .dol),
    (gstep_g0 _ _ _ _ _).mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, (gacc _ _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

theorem bang_not_mem_Ly (y : B) : [LBang] ∉ (semNFA .Ly y).accepts := by
  rw [single_mem]
  rintro ⟨s, hs, t, hst, -⟩
  rw [start_Ly] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · rw [st0, zstep (by decide)] at hst
    obtain ⟨-, -, ⟨-, h, -⟩ | ⟨h, -, -⟩⟩ := hst <;> exact absurd h (by decide)
  · rw [st0, istep_i0 (by decide)] at hst
    obtain ⟨-, -, h, -⟩ := hst; exact absurd h (by decide)
  · rw [st0, fstep_f0 (by decide)] at hst
    obtain ⟨-, -, h, -⟩ := hst; exact absurd h (by decide)
  · rw [st0, gstep_g0] at hst
    obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hst <;> exact absurd h (by decide)

theorem dol_not_mem_L0 : [LDol] ∉ (semNFA .L0 (m0 B)).accepts := by
  rw [single_mem]
  rintro ⟨s, hs, t, hst, ht⟩
  rw [start_L0] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · rw [st0, zstep (by decide)] at hst
    obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, h, -⟩⟩ := hst
    · rw [st0, zacc (by decide)] at ht; exact absurd ht.1 (by decide)
    · exact absurd h (by decide)
  · rw [st0, istep_i0 (by decide)] at hst
    obtain ⟨-, -, h, -⟩ := hst; exact absurd h (by decide)
  · rw [st0, fstep_f0 (by decide)] at hst
    obtain ⟨-, -, -, rfl⟩ := hst
    rw [st0, facc (by decide)] at ht
    rcases ht.1 with h | h <;> exact absurd h (by decide)
  · rw [st0, vstep_v0] at hst
    obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hst <;> exact absurd h (by decide)

/-- The factors of a one-letter word. -/
theorem fc_single {L : _root_.Language (Fin 8)} (ℓ : Fin 8) (h : [ℓ] ∈ Problem.factorClosure L) :
    [] ∈ L ∨ [ℓ] ∈ L := by
  obtain ⟨a, x, b, hx, he⟩ := h
  have hlen := congrArg List.length he
  simp only [List.length_singleton, List.length_append] at hlen
  rcases x with _ | ⟨c, x⟩
  · exact Or.inl hx
  · have ha : a = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    have hb : b = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    have hx' : x = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    subst ha hb hx'
    simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at he
    subst he
    exact Or.inr hx

theorem cond1 : Problem.NonemptyNoEps (semNFA .K (m0 B)).accepts :=
  ⟨⟨_, k_dollar_bang _⟩, k_nil _⟩

theorem cond1' (j : Option B) : Problem.NonemptyNoEps (rhsLang B j) := by
  cases j with
  | none => exact ⟨⟨_, dollar_bang_mem (by decide) _⟩, nil_not_mem (by decide) _⟩
  | some y => exact ⟨⟨_, dollar_bang_mem (by decide) _⟩, nil_not_mem (by decide) _⟩

theorem cond2 : ¬ ∃ i, Problem.factorClosure (rhsLang B i) =
    Problem.factorClosure {w | ∀ j, w ∈ rhsLang B j} := by
  rintro ⟨i, hi⟩
  cases i with
  | none =>
    have : [LBang] ∈ Problem.factorClosure (rhsLang B none) :=
      ⟨[], [LBang], [], bang_mem_L0, rfl⟩
    rw [hi] at this
    rcases fc_single _ this with h | h
    · exact nil_not_mem (by decide) _ (h none)
    · exact bang_not_mem_Ly (m0 B) (h (some (m0 B)))
  | some y =>
    have : [LDol] ∈ Problem.factorClosure (rhsLang B (some y)) :=
      ⟨[], [LDol], [], dol_mem_Ly y, rfl⟩
    rw [hi] at this
    rcases fc_single _ this with h | h
    · exact nil_not_mem (by decide) _ (h none)
    · exact dol_not_mem_L0 (h none)

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]

theorem dollar_bang_M : [LDol, LBang] ∈ {w | ∀ j, w ∈ rhsLang B j} := by
  intro j
  cases j with
  | none => exact dollar_bang_mem (by decide) _
  | some y => exact dollar_bang_mem (by decide) _

theorem key_iff :
    (∀ w ∈ (semNFA .K (m0 B)).accepts, w ∈ Problem.factorClosure {w | ∀ j, w ∈ rhsLang B j}) ↔
      ¬ WideCorridor B := by
  show _ ↔ ¬ ((wideTileData B).WellFormed ∧ (wideTileData B).CorridorTileable)
  by_cases hlin : IsLinOrd (WTLe (A := B))
  · obtain ⟨es, hs⟩ := exists_scan hlin
    obtain ⟨y0, rest, hes⟩ : ∃ y0 rest, es = y0 :: rest :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hs.mem (m0 B)))
    constructor
    · rintro hall ⟨-, h, τ, hcor⟩
      have hw : wd es (encBlks hs hlin (y0 := y0) h τ) ∈ (semNFA .K (m0 B)).accepts :=
        (k_accepts_flat hs hlin hes (m0 B) _).mpr (Or.inr ⟨_, rfl, enc_kv hs hlin hcor⟩)
      obtain ⟨a, x, b, hx, he⟩ := hall _ hw
      exact enc_noErr hs hlin hcor x ⟨a, b, he.symm⟩ ((mem_M hs hlin hes x).mp hx)
    · intro hnot w hw
      by_contra hnfc
      rcases (k_accepts_flat hs hlin hes (m0 B) w).mp hw with rfl | ⟨blks, rfl, hkv⟩
      · exact hnfc ⟨[], _, [], dollar_bang_M, by simp⟩
      · refine hnot ⟨lin_imp_wf hlin, decode hs hlin hkv fun u hu hM => ?_⟩
        obtain ⟨s, t, hst⟩ := hu
        exact hnfc ⟨s, u, t, (mem_M hs hlin hes u).mpr hM, hst.symm⟩
  · constructor
    · rintro - ⟨hwf, -⟩
      exact hlin (wf_imp_lin hwf)
    · intro _ w hw
      rw [k_accepts_nolin _ hlin] at hw
      subst hw
      exact ⟨[], _, [], dollar_bang_M, by simp⟩

/-- **The language-theoretic core of the reduction.** -/
theorem core_iff :
    Spec.SemYes 8 True (semNFA .K (m0 B)).accepts (fun _ : Option B => True) (rhsLang B) ↔
      ¬ WideCorridor B := by
  unfold Spec.SemYes
  constructor
  · rintro ⟨-, -, -, -, -, h⟩
    exact key_iff.mp ((contained_iff _ _).mp h)
  · intro h
    exact ⟨trivial, fun _ => trivial, cond1, cond1', cond2, (contained_iff _ _).mpr (key_iff.mpr h)⟩

end Proof
