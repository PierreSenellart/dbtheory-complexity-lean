import Spec
import Proof.Count
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# `p`-BMCF is in NP

The certificate is the bit mask `c` of the set `T` of flipped columns. The check verifies that
the matrix is well formed, that `ℓ ≤ n`, that `c` has one bit per column, that `|T| ≤ ℓ` and that
enough rows are light. Row lengths are compared in unary with the length of the first row, so that
the binary number `n` is only compared once with a unary length.
-/

open Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

namespace BMCF

attribute [local fun_prop] Spec.encInstance_rows_polyTime Spec.encInstance_numCols_polyTime
  Spec.encInstance_ell_polyTime Spec.encInstance_mk_polyTime

/-- Whether row `r` is light for the flipping mask `c`. -/
def lightB (c r : List Bool) : Bool :=
  decide ((List.zipWith (fun a b => a != b) r c).count true + 1 ≤ c.count true)

/-- The check of a certificate `c` (the mask of the flipped columns) for an instance. -/
def check (p : ℕ) (x : Problem.Instance × List Bool) : Bool :=
  x.1.rows.all (fun r => decide (r.length = (x.1.rows.headD []).length)) &&
  (x.1.rows.isEmpty || decide ((x.1.rows.headD []).length = x.1.numCols)) &&
  decide (x.1.ell ≤ (x.1.numCols : ℤ)) &&
  decide (x.2.length = (x.1.rows.headD []).length) &&
  decide (((x.2.count true : ℕ) : ℤ) ≤ x.1.ell) &&
  decide (x.1.rows.length ≤ (x.1.rows.filter (lightB x.2)).length + p)

/-! ### Polynomial time -/

section PolyTime

local notation "E" => encPair Spec.encInstance encBits

theorem lightB_polyTime : ComputableInPolyTime (fun x : List Bool × List Bool => lightB x.1 x.2)
    (encPair encBits encBits) encBool := by
  unfold lightB
  fun_prop

private theorem rows_pt : ComputableInPolyTime (fun x : Problem.Instance × List Bool => x.1.rows)
    E (encList encBits) := by fun_prop

private theorem h_pt : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    (x.1.rows.headD []).length) E encUnary := by fun_prop

private theorem c1 : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    x.1.rows.all (fun r => decide (r.length = (x.1.rows.headD []).length))) E encBool := by
  fun_prop

private theorem c2 : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    (x.1.rows.isEmpty || decide ((x.1.rows.headD []).length = x.1.numCols))) E encBool :=
  bool_or' (by fun_prop) (decide_eq' (unary_to_binary.comp h_pt) (by fun_prop))

private theorem c3 : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    decide (x.1.ell ≤ (x.1.numCols : ℤ))) E encBool := by fun_prop

private theorem c4 : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    decide (x.2.length = (x.1.rows.headD []).length)) E encBool := by fun_prop

private theorem cnt_pt : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    x.2.count true) E encUnary := by fun_prop

private theorem c5 : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    decide (((x.2.count true : ℕ) : ℤ) ≤ x.1.ell)) E encBool :=
  intBin_le' (intBin_natCast.comp (unary_to_binary.comp cnt_pt)) (by fun_prop)

private theorem filt_pt : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    x.1.rows.filter (lightB x.2)) E (encList encBits) :=
  filterWithInput rows_pt (lightB_polyTime.comp ((snd _ _).comp (fst _ _) |>.prod (snd _ _)))

private theorem c6 (p : ℕ) : ComputableInPolyTime (fun x : Problem.Instance × List Bool =>
    decide (x.1.rows.length ≤ (x.1.rows.filter (lightB x.2)).length + p)) E encBool :=
  unary_le' ((length_list encBits).comp rows_pt)
    (unary_add' ((length_list encBits).comp filt_pt) (const p))

/-- The check is polynomial-time. -/
theorem check_polyTime (p : ℕ) : ComputableInPolyTime (check p) E encBool := by
  unfold check
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' c1 c2) c3) c4) c5) (c6 p)

end PolyTime

/-! ### Correctness -/

/-- The flipped weight of a row of length `n` under the set `T` described by a mask `c` of
length `n`. -/
theorem flippedWeight_mask {n : ℕ} (T : Finset (Fin n)) (c : List Bool) (hc : c.length = n)
    (hT : ∀ j : Fin n, c.getD j false = decide (j ∈ T)) (r : List Bool) (hr : r.length = n) :
    Problem.flippedWeight T r = (List.zipWith (fun a b => a != b) r c).count true := by
  unfold Problem.flippedWeight
  rw [← card_filter_getD _ n (by simp [hc, hr])]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hj : (j : ℕ) < (List.zipWith (fun a b => a != b) r c).length := by
    simp [hc, hr]
  rw [List.getD_eq_getElem _ _ hj, List.getElem_zipWith, ← hT j,
    ← List.getD_eq_getElem _ false, ← List.getD_eq_getElem _ false]

theorem card_mask {n : ℕ} (T : Finset (Fin n)) (c : List Bool) (hc : c.length = n)
    (hT : ∀ j : Fin n, c.getD j false = decide (j ∈ T)) : T.card = c.count true := by
  rw [← card_filter_getD c n hc.le]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT j, decide_eq_true_eq]

theorem numLightRows_mask {n : ℕ} (T : Finset (Fin n)) (c : List Bool) (hc : c.length = n)
    (hT : ∀ j : Fin n, c.getD j false = decide (j ∈ T)) (rows : List (List Bool))
    (hrows : ∀ r ∈ rows, r.length = n) :
    Problem.numLightRows T rows = (rows.filter (lightB c)).length := by
  unfold Problem.numLightRows
  congr 1
  refine List.filter_congr fun r hr => ?_
  rw [lightB, flippedWeight_mask T c hc hT r (hrows r hr), card_mask T c hc hT]

theorem check_sound (p : ℕ) (I : Problem.Instance) (c : List Bool) (h : check p (I, c) = true) :
    Problem.IsYes p I := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rcases hrows : I.rows with _ | ⟨r0, rest⟩
  · refine ⟨fun r hr => by simp [hrows] at hr, h3, ∅, ?_, ?_⟩
    · simp only [hrows, List.headD_nil, List.length_nil, List.length_eq_zero_iff] at h4
      simpa [h4] using h5
    · simp [hrows]
  · rw [hrows] at h1 h2 h4 h6
    have hn : r0.length = I.numCols := by simpa using h2
    have hwf : ∀ r ∈ I.rows, r.length = I.numCols := fun r hr => by
      rw [hrows] at hr; rw [h1 r hr]; simpa using hn
    have hc : c.length = I.numCols := by simpa [hn] using h4
    refine ⟨hwf, h3, Finset.univ.filter (fun j : Fin I.numCols => c.getD j false = true), ?_, ?_⟩
    · rw [card_filter_getD c _ hc.le]; exact h5
    · rw [numLightRows_mask _ c hc (fun j => by simp) _ hwf, hrows]
      exact h6

theorem check_complete (p : ℕ) (I : Problem.Instance) (h : Problem.IsYes p I) :
    ∃ c, check p (I, c) = true ∧ c.length ≤ (Spec.enc I).length := by
  obtain ⟨hwf, hell, T, hT, hcount⟩ := h
  rcases hrows : I.rows with _ | ⟨r0, rest⟩
  · refine ⟨[], ?_, by simp⟩
    simp only [check, hrows, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨by simp, by simp⟩, hell⟩, by simp⟩, ?_⟩, by simp⟩
    simp only [List.count_nil, Nat.cast_zero]
    exact le_trans (by positivity) hT
  · have hn : r0.length = I.numCols := hwf r0 (by simp [hrows])
    let c := List.ofFn (fun j : Fin I.numCols => decide (j ∈ T))
    have hc : c.length = I.numCols := by simp [c]
    have hcT : ∀ j : Fin I.numCols, c.getD j false = decide (j ∈ T) := by
      intro j
      rw [List.getD_eq_getElem _ _ (by simp [c])]
      simp [c]
    refine ⟨c, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, hell⟩, ?_⟩, ?_⟩, ?_⟩
      · intro r hr
        rw [hwf r hr, hrows]; simp [hn]
      · right; simp [hrows, hn]
      · simp [hrows, hn, hc]
      · rw [← card_mask T c hc hcT]; exact hT
      · rw [← numLightRows_mask T c hc hcT _ hwf]; exact hcount
    · have hmem : r0 ∈ I.rows := by simp [hrows]
      have hle : r0.length ≤ (I.rows.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [Spec.length_enc, Spec.sum_map_rows, hc, ← hn]
      omega

/-- `p`-BMCF is in NP. -/
theorem mem_NP (p : ℕ) : {I | Problem.IsYes p I} ∈ NP Spec.enc :=
  mem_NP_of_check (p := Polynomial.X) Decoder.bits (check_polyTime p)
    (fun I c h => check_sound p I c h)
    (fun I hI => by
      obtain ⟨c, hc, hlen⟩ := check_complete p I hI
      exact ⟨c, hc, by simpa using hlen⟩)

end BMCF
