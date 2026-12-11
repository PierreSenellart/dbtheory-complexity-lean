import Proof.Complete

/-!
# Part B: tilings of the wide corridor and words without errors

`WideCorridor A` holds iff some word of `K₀` has no infix in every `L_j`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The order of the wide tiling is linear when the instance's is. -/
theorem isLinOrd_wtpLe' (h : IsLinOrd (WTLe (A := A))) : IsLinOrd (wtpLe (A := A)) := by
  have hs := isLinOrd_wmSetLe (α := A) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact h.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact h.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (h.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact h.2.2.2 x y

theorem wellFormed_iff : (wideTileData A).WellFormed ↔ IsLinOrd (WTLe (A := A)) := by
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun a => h.1 (Sum.inr a), fun a b c h1 h2 => h.2.1 (Sum.inr a) (Sum.inr b) (Sum.inr c)
      h1 h2, fun a b h1 h2 => Sum.inr_injective (h.2.2.1 (Sum.inr a) (Sum.inr b) h1 h2),
      fun a b => h.2.2.2 (Sum.inr a) (Sum.inr b)⟩
  · intro h
    exact ⟨isLinOrd_wtpLe' h, ⟨Sum.inl fun _ => False, fun _ hc => hc.elim⟩⟩

section Build

variable (hlin : IsLinOrd (WTLe (A := A))) {rows : List (List (Cell A))} (hok : RowsOk rows)
  (hno : NoErr (enc rows))
include hlin hok hno

/-- The address of a cell, as a set. -/
def addrOf (c : Cell A) : A → Prop := fun x => c.1 x = true

theorem row_addrs {k : ℕ} (hk : k < rows.length) :
    rows[k].length = (posL hlin).length ∧
      ∀ i (hi : i < rows[k].length) (hi' : i < (posL hlin).length),
        addrOf rows[k][i] = (posL hlin)[i] := by
  have hN := posL_length_pos hlin
  have hr := row_ne hok hno hk
  -- the addresses agree as long as both lists go on
  have hagree : ∀ i (hi : i < rows[k].length) (hi' : i < (posL hlin).length),
      addrOf rows[k][i] = (posL hlin)[i] := by
    intro i
    induction i with
    | zero =>
      intro hi hi'
      funext x
      apply propext
      exact iff_of_false (by simp [addrOf, rowStart_zero hok hno hk x]) (posL_zero hlin x)
    | succ i ih =>
      intro hi hi'
      have e1 := ih (by omega) (by omega)
      funext x
      apply propext
      rw [posL_inc hlin hi', ← e1]
      exact inc_ok hok hno hk hi x
  refine ⟨?_, hagree⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have e := hagree (rows[k].length - 1) (by omega) (by omega)
    have hf : Full (addrOf rows[k][rows[k].length - 1]) := fun a ha =>
      rowEnd_full hok hno hk a ha
    rw [e] at hf
    exact posL_not_full hlin (i := rows[k].length - 1) (by omega) hf
  · have e := hagree ((posL hlin).length - 1) (by omega) (by omega)
    have hf := posL_last hlin
    rw [← e] at hf
    exact not_full_inner hok hno hk (i := (posL hlin).length - 1) (by omega) hf

/-- The tile of a row at a column. -/
noncomputable def tileAt (rows : List (List (Cell A))) (k : ℕ) (s : A → Prop) : A :=
  ((rows.getD k []).getD (idxP hlin s) (fun _ => false, amin A)).2

/-- The tiling read off the rows. -/
noncomputable def tauOf (rows : List (List (Cell A))) : ℕ → WPoint A → WPoint A :=
  fun k x => match x with
    | Sum.inl s => Sum.inr (tileAt hlin rows k s)
    | Sum.inr y => Sum.inr y

omit hok hno in
theorem tileAt_eq {k i : ℕ} (hk : k < rows.length) (hi : i < rows[k].length)
    (hi' : i < (posL hlin).length) :
    tileAt hlin rows k (posL hlin)[i] = rows[k][i].2 := by
  simp only [tileAt, idxP_posL hlin hi', List.getD_eq_getElem _ _ hk,
    List.getD_eq_getElem _ _ hi]

theorem corridor_of_rows :
    (wideTileData A).IsCorridor (rows.length - 1) (tauOf hlin rows) := by
  have hR : 0 < rows.length := List.length_pos_iff.2 hok.1
  have hN := posL_length_pos hlin
  have hlen : ∀ k (hk : k < rows.length), rows[k].length = (posL hlin).length :=
    fun k hk => (row_addrs hlin hok hno hk).1
  -- every column is a listed one
  have hcol : ∀ x : WPoint A, (wideTileData A).Posn x →
      ∃ i, ∃ hi : i < (posL hlin).length, x = Sum.inl (posL hlin)[i] := by
    rintro (s | y) hx
    · exact ⟨idxP hlin s, idxP_lt hlin hx, by rw [posL_idxP hlin hx]⟩
    · exact hx.elim
  have htau : ∀ k (hk : k < rows.length) i (hi : i < (posL hlin).length),
      tauOf hlin rows k (Sum.inl (posL hlin)[i]) = Sum.inr (rows[k][i]'(by rw [hlen k hk]; exact hi)).2 :=
    fun k hk i hi => by simp only [tauOf]; rw [tileAt_eq hlin hk (by rw [hlen k hk]; exact hi) hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x hk hx
    obtain ⟨i, hi, rfl⟩ := hcol x hx
    rw [htau k (by omega) i hi]
    exact (cell_ok hok hno (by omega) _).2
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := hcol x hx
    rw [htau 0 hR i hi, posL_minPos_iff hlin hi]
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · subst h0; exact start_ok hok hno hR
    · have hi0 : i < rows[0].length := by rw [hlen 0 hR]; exact hi
      have e := (row_addrs hlin hok hno hR).2 i hi0 hi
      have hne : ∃ x, rows[0][i].1 x = true := by
        by_contra hc
        simp only [not_exists, Bool.not_eq_true] at hc
        have : (posL hlin)[i] = (posL hlin)[0] := by
          funext x; apply propext
          rw [← e]
          exact iff_of_false (by simp [addrOf, hc x]) (posL_zero hlin x)
        exact h0 (posL_inj hlin this)
      have := first_ok hok hno hlin hR hi0 hne
      rw [show (fun x => rows[0][i].1 x = true) = (posL hlin)[i] from e] at this
      exact this
  · intro k x hk hx
    obtain ⟨i, hi, rfl⟩ := hcol x hx.1
    rw [posL_minPos_iff hlin hi] at hx
    subst hx
    rw [htau k (by omega) 0 hi]
    exact edgeL_ok hok hno (by omega)
  · intro k x hk hx
    obtain ⟨i, hi, rfl⟩ := hcol x hx.1
    rw [posL_maxPos_iff hlin hi] at hx
    subst hx
    rw [htau k (by omega) _ hi]
    have := edgeR_ok hok hno (k := k) (by omega)
    simp only [hlen k (by omega)] at this
    exact this
  · intro k x x' hk hx
    obtain ⟨i, hi, rfl⟩ := hcol x hx.1
    obtain ⟨i', hi', rfl⟩ := hcol x' hx.2.1
    rw [posL_succPos_iff hlin hi hi'] at hx
    subst hx
    rw [htau k (by omega) i hi, htau k (by omega) (i + 1) hi']
    exact horiz_ok hok hno (by omega) (by rw [hlen k (by omega)]; exact hi')
  · intro k x hk hx
    obtain ⟨i, hi, rfl⟩ := hcol x hx
    rw [htau k (by omega) i hi, htau (k + 1) (by omega) i hi]
    refine vert_ok hok hno (by omega) (by rw [hlen k (by omega)]; exact hi)
      (by rw [hlen (k + 1) (by omega)]; exact hi) fun a => ?_
    have e1 := (row_addrs hlin hok hno (k := k) (by omega)).2 i
      (by rw [hlen k (by omega)]; exact hi) hi
    have e2 := (row_addrs hlin hok hno (k := k + 1) (by omega)).2 i
      (by rw [hlen (k + 1) (by omega)]; exact hi) hi
    have := congrFun (e1.trans e2.symm) a
    simp only [addrOf] at this
    exact Bool.eq_iff_iff.2 (iff_of_eq this)
  · obtain ⟨c, hc, hacc⟩ := acc_ok hok hno hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < (posL hlin).length := by rw [← hlen (rows.length - 1) (by omega)]; exact hi
    refine ⟨Sum.inl (posL hlin)[i], posL_isPos hlin hi', ?_⟩
    rw [htau _ (by omega) i hi']
    exact hacc

end Build

/-- **Part B.** -/
theorem wideCorridor_iff (hlin : IsLinOrd (WTLe (A := A))) :
    WideCorridor A ↔ ∃ v ∈ K0 A, ∀ f, f <:+: v →
      ¬ (f ∈ (nfa A .Ls (amin A)).accepts ∧ ∀ d, WTDig d → f ∈ (nfa A .Ld d).accepts) := by
  constructor
  · rintro ⟨-, h, τ, hτ⟩
    have hT := tilingFacts hlin h τ hτ
    exact ⟨word hlin h τ, word_mem_K0 hlin h τ hT,
      fun f hf ⟨h1, h2⟩ => no_common_infix hlin h τ hT f hf h1 h2⟩
  · rintro ⟨v, hv, hno⟩
    obtain ⟨rows, hok, rfl⟩ := mem_K0_iff.1 hv
    exact ⟨(wellFormed_iff).2 hlin, _, _,
      corridor_of_rows hlin hok fun f hf h1 h2 => hno f hf ⟨h1, h2⟩⟩

end Proof
