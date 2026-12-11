import Proof.ESem

/-!
# The language of the error automaton: the scanners
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

section

variable {es : List A} (hl : IsLinOrd (WTLe (A := A))) (hes : IsEs es) (hN : 0 < es.length)
  (va : Fin 2 → A)

/-- Words accepted from a state of the error automaton. -/
def AccE (q : St A EQ) (w : List Lt) : Prop := ∃ t, eFinal t.1 = true ∧ Reach (ENFA va) q w t

include hl hes hN

theorem es_min0 : ∀ z, WTLe (es[0]'hN) z := (es_min_iff hl hes hN).mpr rfl

theorem es_maxL : ∀ z, WTLe z (es[es.length - 1]'(by omega)) :=
  (es_max_iff hl hes (by omega)).mpr (by omega)

theorem min_eq {y : A} (h : ∀ z, WTLe y z) : y = es[0]'hN :=
  hl.2.2.1 _ _ (h _) (es_min0 hl hes hN _)

omit hl hes hN in
theorem st_eq (t : St A EQ) : t = (t.1, ![t.2 0, t.2 1]) := by
  obtain ⟨q, v⟩ := t
  simp only [Prod.mk.injEq, true_and]
  exact (vec_self v).symm

theorem acc_step_scan {s : ESc} (hs : s ≠ .sl) {d : Dat} {v : Fin 2 → A} {y : Lt}
    {t : St A EQ} (ht : t ∈ (ENFA va).step (.scan s d, v) y) : t.1 ≠ .acc := by
  intro hacc
  by_cases hyb : y.isBl
  · obtain ⟨b, m, rfl⟩ : ∃ b m, y = .bl b m := by cases y <;> simp_all [Lt.isBl]
    rw [eStep_scan_bl] at ht
    rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hacc] at h1 <;> simp at h1
  · rw [eStep_scan_nbl va s _ _ hyb] at ht
    exact hs ht.1

/-- **Scanners ending in a sink**: soundness. -/
theorem sound_sink {s : ESc} (hs : s ∈ [.rz, .el, .er, .f0, .fa, .fb, .iy, .hy]) (x : A)
    (d : Dat) {w : List Lt} (h : AccE va (.scan s d, ![es[0]'hN, x]) w) :
    ∃ β, w = blkw es β ∧ eFinB s (foldU (eU s va x) es β d) = true := by
  obtain ⟨t, hf, hr⟩ := h
  have hsl : s ≠ .sl := by intro h; subst h; simp at hs
  have SC := eScanner hl va s x _ (es_maxL hl hes hN)
  by_cases hacc : t.1 = .acc
  · rcases scan_inv_acc hl hes SC 0 hN d w t hr hacc with ⟨β, w', hw, hw'⟩ |
      ⟨k, hk, β, y, hw, hy⟩
    · rw [reach_sink (out_sink va hs _ _)] at hw'
      obtain ⟨-, rfl⟩ := hw'
      simp at hacc
    · exact absurd hacc (acc_step_scan hl hes hN va hsl hy)
  · obtain ⟨β, w', hw, hw'⟩ := scan_inv hl hes SC 0 hN d w t hr hacc (by
      rintro e d' rfl; simp [eFinal] at hf)
    rw [reach_sink (out_sink va hs _ _)] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    exact ⟨β, by simpa using hw, by simpa [eFinal] using hf⟩

/-- **Scanners ending in a sink**: completeness. -/
theorem comp_sink (s : ESc) (x : A) (d : Dat) (β : A → Bool × Bool)
    (h : eFinB s (foldU (eU s va x) es β d) = true) :
    AccE va (.scan s d, ![es[0]'hN, x]) (blkw es β) := by
  have SC := eScanner hl va s x _ (es_maxL hl hes hN)
  refine ⟨(.out s (foldU (eU s va x) es β d), ![es[es.length - 1]'(by omega), x]),
    by simpa [eFinal] using h, ?_⟩
  have := scan_fwd hl hes SC β 0 hN d [] _ (reach_nil.mpr rfl)
  simpa using this

/-- After a full block, a scanner is at its end. -/
theorem reach_out (s : ESc) (x : A) (d : Dat) (β : A → Bool × Bool) {w : List Lt}
    {t : St A EQ} (h : Reach (ENFA va)
      (.out s (foldU (eU s va x) es β d), ![es[es.length - 1]'(by omega), x]) w t) :
    Reach (ENFA va) (.scan s d, ![es[0]'hN, x]) (blkw es β ++ w) t := by
  have SC := eScanner hl va s x _ (es_maxL hl hes hN)
  have := scan_fwd hl hes SC β 0 hN d w t (by simpa using h)
  simpa using this

/-- A run of a scanner that leaves it in a non-sink state has read a block. -/
theorem scan_out {s : ESc} (x : A) (d : Dat) {w : List Lt} {t : St A EQ}
    (hr : Reach (ENFA va) (.scan s d, ![es[0]'hN, x]) w t) (hacc : t.1 ≠ .acc)
    (hnot : ∀ d', t.1 ≠ .scan s d') :
    ∃ β w', w = blkw es β ++ w' ∧
      Reach (ENFA va) (.out s (foldU (eU s va x) es β d), ![es[es.length - 1]'(by omega), x]) w' t := by
  have SC := eScanner hl va s x _ (es_maxL hl hes hN)
  obtain ⟨β, w', hw, hw'⟩ := scan_inv hl hes SC 0 hN d w t hr hacc (by
    rintro e d' rfl; exact hnot d' rfl)
  exact ⟨β, w', by simpa using hw, by simpa using hw'⟩

/-- A run of a scanner other than `sl` into the sink has read a block. -/
theorem scan_out_acc {s : ESc} (hs : s ≠ .sl) (x : A) (d : Dat) {w : List Lt} {t : St A EQ}
    (hr : Reach (ENFA va) (.scan s d, ![es[0]'hN, x]) w t) (hacc : t.1 = .acc) :
    ∃ β w', w = blkw es β ++ w' ∧
      Reach (ENFA va) (.out s (foldU (eU s va x) es β d), ![es[es.length - 1]'(by omega), x]) w' t := by
  have SC := eScanner hl va s x _ (es_maxL hl hes hN)
  rcases scan_inv_acc hl hes SC 0 hN d w t hr hacc with ⟨β, w', hw, hw'⟩ |
    ⟨k, hk, β, y, hw, hy⟩
  · exact ⟨β, w', by simpa using hw, by simpa using hw'⟩
  · exact absurd hacc (acc_step_scan hl hes hN va hs hy)

end

end Proof
