import Proof.MainF3

/-!
# Main nodes and nodes of the derivation graph

A valid main node stands for a well-formed node of the derivation graph within the window
of the walk, and conversely every well-formed node within the window is the image of a
valid main node.
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param} {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

theorem good_of_valid {I : Instance} {μ : MM q} {X : Slot q → A} (hv : ValidM I μ X) :
    GoodS q.1.prog I.db (dec I μ X).1 := by
  have hg : GoodG (π := q.1.prog) (D := I.db) (gAtom μ.c X) := by
    refine ⟨idbR_isIDB q μ.c, ?_, by simp [gAtom]⟩
    intro d hd
    simp only [gAtom, List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact (hv.1 i).2
  obtain ⟨sk, c, z⟩ := μ
  cases sk with
  | none => exact hg
  | some p =>
    obtain ⟨k, n⟩ := p
    refine ⟨hg, ?_⟩
    have := n.isLt
    rw [abs_le]
    simp only [K1, KK] at this ⊢
    constructor <;> omega

variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

theorem window_of_valid {μ : MM q} {X : Slot q → A} (hv : ValidM I μ X) :
    lo I.db - ((KK q : ℤ) + cap A (mB q)) ≤ (dec I μ X).2 ∧
      (dec I μ X).2 ≤ hi I.db + ((KK q : ℤ) + cap A (mB q)) := by
  have hlen : (I.db.slices.length : ℤ) = tmCount q A := by rw [tmCount_eq hW hI]
  obtain ⟨sk, c, z⟩ := μ
  simp only [dec, lo, hi]
  have hl := lexv_lt (ctr X)
  have hl' : ((lexv (ctr X) : ℕ) : ℤ) < cap A (mB q) := by exact_mod_cast hl
  cases z with
  | inl δ =>
    have ht := hv.2 δ rfl
    have h0 := tix_nonneg (q := q) (X tS)
    have h1 := tix_lt hW ht
    have := δ.isLt
    simp only [relIdx]
    constructor <;> omega
  | inr b =>
    have : (0 : ℤ) ≤ lexv (ctr X) := by positivity
    cases b <;> simp only [relIdx] <;> constructor <;> omega

theorem enc_exists (hn : 1 ≤ tmCount q A) {u : Nd} (hu : GoodS q.1.prog I.db u.1)
    (h1 : lo I.db - ((KK q : ℤ) + cap A (mB q)) ≤ u.2)
    (h2 : u.2 ≤ hi I.db + ((KK q : ℤ) + cap A (mB q))) :
    ∃ (μ : MM q) (X : Slot q → A), ValidM I μ X ∧ dec I μ X = u := by
  classical
  have hlen : (I.db.slices.length : ℤ) = tmCount q A := by rw [tmCount_eq hW hI]
  simp only [lo, hi] at h1 h2
  obtain ⟨t0, ht0, ht0i⟩ := exists_tm_of hW (q := q) (A := A) (i := 0) le_rfl (by omega)
  obtain ⟨s, ℓ⟩ := u
  -- the atom
  obtain ⟨g, hg, hsk⟩ : ∃ g, GoodG (π := q.1.prog) (D := I.db) g ∧
      ∃ sk : Option (Kd × Fin (2 * K1 q + 1)), s = skSt sk g := by
    cases s with
    | goal g => exact ⟨g, hu, none, rfl⟩
    | pend k n g =>
      refine ⟨g, hu.1, some (k, ⟨(n + K1 q).toNat, ?_⟩), ?_⟩
      · have := hu.2; rw [abs_le] at this; simp only [K1, KK] at this ⊢; omega
      · have := hu.2; rw [abs_le] at this
        simp only [skSt]
        congr 1
        simp only [K1, KK] at this ⊢
        omega
  obtain ⟨sk, rfl⟩ := hsk
  obtain ⟨hgi, hgd, hgl⟩ := hg
  obtain ⟨c, hc⟩ := exists_idbR q hgi
  let oOf : ℕ → A := fun d => if h : ∃ o : A, Rel1 (q := q) .obj o ∧ name (q := q) o = d then
    Classical.choose h else t0
  have hoOf : ∀ d ∈ g.args, Rel1 (q := q) .obj (oOf d) ∧ name (q := q) (oOf d) = d := by
    intro d hd
    obtain ⟨o, ho1, ho2, -⟩ := (inDomain_iff hW hI).mp (hgd d hd)
    have hex : ∃ o : A, Rel1 (q := q) .obj o ∧ name (q := q) o = d := ⟨o, ho1, ho2⟩
    simp only [oOf, dif_pos hex]
    exact Classical.choose_spec hex
  have harc : g.args.length = ar q c := by rw [hgl, ← hc]
  let fo : Fin (aB q) → A := fun i => if h : (i : ℕ) < g.args.length then oOf g.args[i] else t0
  -- the timestamp
  set i := ℓ - I.db.start with hi
  obtain ⟨z, t, uc, hzt, hrel⟩ : ∃ (z : Fin (2 * KK q + 1) ⊕ Bool) (t : A) (uc : Fin (mB q) → A),
      (∀ δ, z = .inl δ → Rel1 (q := q) .tm t) ∧
      relIdx z (Sum.elim fo (Sum.elim uc (fun _ => t)) : Slot q → A) = i := by
    by_cases hL : i < -(KK q : ℤ)
    · obtain ⟨uc, huc⟩ := exists_lexv (A := A) (m := mB q) (i := (-(KK q : ℤ) - 1 - i).toNat)
        (by omega)
      refine ⟨.inr false, t0, uc, (fun δ h => by cases h), ?_⟩
      simp only [relIdx]
      rw [show ctr (Sum.elim fo (Sum.elim uc fun _ => t0) : Slot q → A) = uc from rfl, huc]
      omega
    · by_cases hR : (tmCount q A : ℤ) - 1 + KK q < i
      · obtain ⟨uc, huc⟩ := exists_lexv (A := A) (m := mB q)
          (i := (i - tmCount q A - KK q).toNat) (by omega)
        refine ⟨.inr true, t0, uc, (fun δ h => by cases h), ?_⟩
        simp only [relIdx]
        rw [show ctr (Sum.elim fo (Sum.elim uc fun _ => t0) : Slot q → A) = uc from rfl, huc]
        omega
      · -- near tem(D)
        obtain ⟨t, ht, hti, hδ⟩ : ∃ t : A, Rel1 (q := q) .tm t ∧ -(KK q : ℤ) ≤ i - tix (q := q) t ∧
            i - tix (q := q) t ≤ KK q := by
          by_cases hlo : i < 0
          · exact ⟨t0, ht0, by omega, by omega⟩
          · by_cases hhi : (tmCount q A : ℤ) - 1 < i
            · obtain ⟨tl, htl, htli⟩ := exists_tm_of hW (q := q) (A := A)
                (i := (tmCount q A : ℤ) - 1) (by omega) (by omega)
              exact ⟨tl, htl, by omega, by omega⟩
            · obtain ⟨ti, hti, htii⟩ := exists_tm_of hW (q := q) (A := A) (i := i) (by omega)
                (by omega)
              exact ⟨ti, hti, by omega, by omega⟩
        refine ⟨.inl ⟨(i - tix (q := q) t + KK q).toNat, by omega⟩, t, fun _ => t0,
          fun _ _ => ht, ?_⟩
        simp only [relIdx]
        rw [show (Sum.elim fo (Sum.elim (fun _ => t0) fun _ => t) : Slot q → A) tS = t from rfl]
        omega
  refine ⟨⟨sk, c, z⟩, Sum.elim fo (Sum.elim uc (fun _ => t)), ⟨fun j => ?_, hzt⟩, ?_⟩
  · have hj : (j : ℕ) < g.args.length := by have := j.isLt; simp only at this; omega
    have hfo : ∀ (k : Fin (aB q)) (hk : (k : ℕ) < g.args.length), fo k = oOf g.args[(k : ℕ)] :=
      fun k hk => dif_pos hk
    have : (Sum.elim fo (Sum.elim uc (fun _ => t)) : Slot q → A) (oSl c j) = oOf g.args[(j : ℕ)] :=
      hfo _ hj
    rw [this]
    have h := hoOf _ (List.getElem_mem hj)
    exact ⟨h.1, by rw [h.2]; exact hgd _ (List.getElem_mem hj)⟩
  · simp only [dec]
    rw [hrel]
    refine Prod.ext ?_ (by simp only [hi]; ring)
    simp only
    congr 1
    obtain ⟨gr, ga⟩ := g
    simp only [gAtom, GroundAtom.mk.injEq, hc, true_and]
    apply List.ext_getElem
    · simp [harc]
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, oSl, oS, Sum.elim_inl, fo]
      rw [dif_pos hn2]
      exact (hoOf _ (List.getElem_mem hn2)).2

end Proof
