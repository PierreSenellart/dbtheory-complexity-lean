import Proof.HSem3

/-!
# Hardness: what the symbols of the constructed program derive
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

section Syms

variable (hq : QsatWf A)
include hq

theorem headSym_of {r s : Out A} {t : Tag} {sl : SelT} (hs : lk headSym r.1.1 = some (s.1.1, sl))
    (he : s.1.2 = selC sl r.1.2) : HeadSym r s := (out_headSym).mpr ⟨sl, hs, he⟩

theorem headSym_sv {r : Out A} {x : A} (hx : IsQVar x) : HeadSym r (sv x) ↔ r.1 = (tRS, c1 x) := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := link_inv1 (o := (sv x).1) (tP := tRS) (sP := s0) (by rw [sv_val hq hx]; exact (by decide : srcs headSym tS = [tRS]))
      (by rw [sv_val hq hx]; rfl) ((out_headSym).mp h)
    rw [sv_val hq hx] at he
    have hd := r.2; rw [ht] at hd
    exact Prod.ext ht ((hc_c1 rfl _ hd).mp he)
  · intro h
    exact (out_headSym).mpr ⟨s0, by rw [h, sv_val hq hx]; try rfl, by rw [h, sv_val hq hx, selC_s0]; try rfl⟩

theorem headSym_mv {r : Out A} : HeadSym r mv ↔ r.1 = (tRM, c0) := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := link_inv1 (o := (mv : Out A).1) (tP := tRM) (sP := sN) (by rw [mv_val hq]; exact (by decide : srcs headSym tM = [tRM]))
      (by rw [mv_val hq]; rfl) ((out_headSym).mp h)
    have hd := r.2; rw [ht] at hd
    exact Prod.ext ht (eq_c0 hd.2.2 rfl)
  · intro h
    exact (out_headSym).mpr ⟨sN, by rw [h, mv_val hq]; try rfl, by rw [h, mv_val hq, selC_sN]; try rfl⟩

theorem headSym_av {r : Out A} : HeadSym r av ↔ r.1 = (tRAns, c0) := by
  constructor
  · intro h
    obtain ⟨ht, he⟩ := link_inv1 (o := (av : Out A).1) (tP := tRAns) (sP := sN) (by rw [av_val hq]; exact (by decide : srcs headSym tAns = [tRAns]))
      (by rw [av_val hq]; rfl) ((out_headSym).mp h)
    have hd := r.2; rw [ht] at hd
    exact Prod.ext ht (eq_c0 hd.2.2 rfl)
  · intro h
    exact (out_headSym).mpr ⟨sN, by rw [h, av_val hq]; try rfl, by rw [h, av_val hq, selC_sN]; try rfl⟩

theorem atomSym_KA {a s' : Out A} {c : A} (ha : a.1 = (tKA, c1 c)) (hc : IsCl c) :
    AtomSym a s' ↔ s' = kv c := by
  rw [out_atomSym, AtomSymL]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · rw [link_target (by rw [ha]; rfl : lk atomSym a.1.1 = some (tK, s0)), ha, selC_s0] at h
      exact out_ext (h.trans (kv_val hq hc).symm)
    · rw [ha] at h; cases h
    · rw [ha] at h; rcases h with h | h <;> cases h
  · rintro rfl
    exact Or.inl ⟨s0, by rw [ha, kv_val hq hc]; try rfl, by rw [ha, kv_val hq hc, selC_s0]; try rfl⟩

theorem sv_of {s' : Out A} (h1 : s'.1.1 = tS) (hp : Pad tS s'.1.2) : s' = sv (s'.1.2 0) := by
  have hv : IsQVar (s'.1.2 0) := by have := s'.2.2.1; rw [h1] at this; exact this
  exact out_ext (by rw [sv_val hq hv]; exact Prod.ext h1 (eq_c1 hp rfl))

theorem mv_of {s' : Out A} (h1 : s'.1.1 = tM) (hp : Pad tM s'.1.2) : s' = mv :=
  out_ext (by rw [mv_val hq]; exact Prod.ext h1 (eq_c0 hp rfl))

theorem atomSym_A1 {a s' : Out A} (ha : a.1 = (tA1, c0)) :
    AtomSym a s' ↔ (NoVar A ∧ s' = mv) ∨ (∃ x0, FirstVar x0 ∧ s' = sv x0) := by
  rw [out_atomSym, AtomSymL]
  constructor
  · rintro (⟨s, hs, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    · rw [ha] at hs; cases hs
    · rcases h with ⟨h1, hf, hp⟩ | ⟨h1, hn, hp⟩
      · exact Or.inr ⟨_, hf, sv_of hq h1 hp⟩
      · exact Or.inl ⟨hn, mv_of hq h1 hp⟩
    · rw [ha] at h; rcases h with h | h <;> cases h
  · rintro (⟨hn, rfl⟩ | ⟨x0, hf, rfl⟩)
    · exact Or.inr (Or.inl ⟨by rw [ha], Or.inr ⟨by rw [mv_val hq], hn, by rw [mv_val hq]; exact pad_c0 _⟩⟩)
    · exact Or.inr (Or.inl ⟨by rw [ha], Or.inl ⟨by rw [sv_val hq hf.1], by rw [sv_val hq hf.1]; exact hf,
        by rw [sv_val hq hf.1]; exact pad_c1 rfl _⟩⟩)

theorem atomSym_N {a s' : Out A} {x : A} (ha : a.1 = (tN0, c1 x) ∨ a.1 = (tN1, c1 x)) :
    AtomSym a s' ↔ (LastVar x ∧ s' = mv) ∨ (∃ x', NextVar x x' ∧ s' = sv x') := by
  have ha1 : a.1.1 = tN0 ∨ a.1.1 = tN1 := by rcases ha with h | h <;> rw [h] <;> simp
  have ha2 : a.1.2 0 = x := by rcases ha with h | h <;> rw [h] <;> rfl
  rw [out_atomSym, AtomSymL]
  constructor
  · rintro (⟨s, hs, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · rcases ha with h | h <;> rw [h] at hs <;> cases hs
    · rcases ha1 with h' | h' <;> rw [h'] at h <;> cases h
    · rw [ha2] at h
      rcases h with ⟨h1, hf, hp⟩ | ⟨h1, hn, hp⟩
      · exact Or.inr ⟨_, hf, sv_of hq h1 hp⟩
      · exact Or.inl ⟨hn, mv_of hq h1 hp⟩
  · rintro (⟨hn, rfl⟩ | ⟨x', hf, rfl⟩)
    · exact Or.inr (Or.inr ⟨ha1, Or.inr ⟨by rw [mv_val hq], by rw [ha2]; exact hn,
        by rw [mv_val hq]; exact pad_c0 _⟩⟩)
    · exact Or.inr (Or.inr ⟨ha1, Or.inl ⟨by rw [sv_val hq hf.1], by rw [sv_val hq hf.1, ha2]; exact hf,
        by rw [sv_val hq hf.1]; exact pad_c1 rfl _⟩⟩)

end Syms

end FCProof
