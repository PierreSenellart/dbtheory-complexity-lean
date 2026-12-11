import Proof.SigMax

/-!
# The reduction from SAT
-/

open Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM

namespace Thm57

/-- The block of a formula. -/
def key (φ : CNF ℕ) : ℕ := ofBits (encCNF φ ++ [true])

theorem bits_key (φ : CNF ℕ) : (key φ).bits = encCNF φ ++ [true] := by
  rw [key, bits_ofBits, List.rdropWhile_concat_neg]; simp

theorem decKey_key (φ : CNF ℕ) : decKey (key φ) = φ := by
  unfold decKey; rw [bits_key, List.dropLast_concat]; exact cnfDecoder.decode_enc φ

theorem NN_key (φ : CNF ℕ) : NN (key φ) = (encCNF φ).length + 3 := by
  unfold NN; rw [← Nat.size_eq_bits_len, bits_key]; simp

/-- The list of elements of the instance. -/
def redL (φ : CNF ℕ) : List ℕ := (List.range (5 * NN (key φ))).map (Nat.pair (key φ))

/-- The set of the instance. -/
def redS (φ : CNF ℕ) : Finset ℕ := (redL φ).toFinset

/-- The reduction. -/
def red (φ : CNF ℕ) : Problem.Instance := ⟨redS φ, 4 * NN (key φ), 4 * NN (key φ), 1⟩

theorem mem_redS {φ : CNF ℕ} {a : ℕ} :
    a ∈ redS φ ↔ ∃ m < 5 * NN (key φ), Nat.pair (key φ) m = a := by
  simp [redS, redL]

theorem redS_block {φ : CNF ℕ} : ∀ a ∈ redS φ, valid a ∧ blk a = key φ := by
  intro a ha
  obtain ⟨m, hm, rfl⟩ := mem_redS.mp ha
  simp [valid, blk_pair, ix_pair, hm]

theorem redL_sorted (φ : CNF ℕ) : (redS φ).sort (· ≤ ·) = redL φ := by
  have hnd : (redL φ).Nodup := by
    unfold redL
    exact (List.nodup_range).map (fun a b h => by
      have := congrArg Nat.unpair h; simpa using this)
  rw [redS, List.toFinset_sort _ hnd]
  unfold redL
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => (Nat.pair_lt_pair_right _ h).le)

/-- The yes-instances, for the diversity function `δ`. -/
def IsYesδ (x : Problem.Instance) : Prop :=
  1 < x.k ∧ x.thDen ≠ 0 ∧
    ∃ S' : Finset ℕ, S' ⊆ x.S ∧ S'.card = x.k ∧
      ((x.thNum : ℚ≥0) / (x.thDen : ℚ≥0)) ≤ δ S'

/-! ### Soundness -/

theorem sat_of_yes {φ : CNF ℕ} (h : IsYesδ (red φ)) : φ ∈ SAT := by
  obtain ⟨-, -, S', hsub, hcard, hth⟩ := h
  simp only [red] at hsub hcard hth
  set x := key φ
  have hN := two_le_NN x
  have hS'blk : ∀ a ∈ S', valid a ∧ blk a = x := fun a ha => redS_block a (hsub ha)
  rw [δ_card_ge_three (by omega), hcard] at hth
  have hg : good S' := by
    by_contra hg
    rw [if_neg hg, Nat.cast_one, div_one, add_zero] at hth
    exact absurd (Nat.cast_le.mp hth) (by omega)
  rcases hg with ⟨a, ha, b, hb, hab⟩ | ⟨y, hy, hcy, hcond⟩
  · obtain ⟨hne, hns⟩ := u_eq_one_iff.mp hab
    exact absurd ⟨(hS'blk a ha).1, (hS'blk b hb).1, (hS'blk a ha).2.trans (hS'blk b hb).2.symm⟩
      hns
  · obtain ⟨a0, ha0⟩ : S'.Nonempty := card_pos.mp (by omega)
    have hyx : y = x := (hy a0 ha0).2.symm.trans (hS'blk a0 ha0).2
    subst hyx
    have hle := SigN_le hS'blk hcard
    rcases hcond with hlt | ⟨-, hP⟩
    · exact absurd hle (not_le.mpr hlt)
    unfold Pv SAT.verifier at hP
    rw [decKey_key] at hP
    exact ⟨_, hP⟩

/-! ### Completeness -/

/-- The point dropped from cluster `i`. -/
def dropPt (b : ℕ → Bool) (i : ℕ) : ℕ := if b i then 0 else 2

/-- The candidate set describing the bits `b`. -/
def cand (φ : CNF ℕ) (b : ℕ → Bool) : Finset ℕ :=
  (redS φ).filter (fun a => pt a ≠ dropPt b (cl a))

theorem mem_cand {φ : CNF ℕ} {b : ℕ → Bool} {c j : ℕ} (hc : c < NN (key φ)) (hj : j < 5) :
    Nat.pair (key φ) (5 * c + j) ∈ cand φ b ↔ j ≠ dropPt b c := by
  have hm : 5 * c + j < 5 * NN (key φ) := by omega
  have hcl : cl (Nat.pair (key φ) (5 * c + j)) = c := by simp [cl, ix_pair]; omega
  have hpt : pt (Nat.pair (key φ) (5 * c + j)) = j := by simp [pt, ix_pair]; omega
  simp only [cand, mem_filter, hcl, hpt]
  exact ⟨fun h => h.2, fun h => ⟨mem_redS.mpr ⟨_, hm, rfl⟩, h⟩⟩

theorem cand_block {φ : CNF ℕ} {b : ℕ → Bool} : ∀ a ∈ cand φ b, valid a ∧ blk a = key φ :=
  fun a ha => redS_block a (mem_filter.mp ha).1

theorem cand_cluster {φ : CNF ℕ} {b : ℕ → Bool} :
    ∀ c < NN (key φ), ((cand φ b).filter (fun a => cl a = c)).card = 4 := by
  intro c hc
  have h := card_cluster (cand_block (φ := φ) (b := b)) (c := c)
  have e : ∀ j ∈ range 5, (if Nat.pair (key φ) (5 * c + j) ∈ cand φ b then (1 : ℤ) else 0) =
      if j ≠ dropPt b c then 1 else 0 := fun j hj => by
    rw [mem_range] at hj; simp only [mem_cand hc hj]
  rw [sum_congr rfl e] at h
  have : ((cand φ b).filter (fun a => cl a = c)).card = (4 : ℤ) := by
    rw [h]; unfold dropPt; split_ifs <;> simp [sum_range_succ]
  exact_mod_cast this

theorem wbits_cand {φ : CNF ℕ} {b : ℕ → Bool} :
    wbits (key φ) (cand φ b) = (List.range (NN (key φ))).map b := by
  unfold wbits
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have h0 := mem_cand (φ := φ) (b := b) hi (j := 0) (by norm_num)
  have h1 := mem_cand (φ := φ) (b := b) hi (j := 1) (by norm_num)
  simp only [add_zero] at h0
  unfold dropPt at h0 h1
  cases hb : b i <;> simp_all

theorem yes_of_sat {φ : CNF ℕ} (h : φ ∈ SAT) : IsYesδ (red φ) := by
  obtain ⟨σ, hσ⟩ := h
  have hN := two_le_NN (key φ)
  set bl := φ.vars.map σ
  let b : ℕ → Bool := fun i => bl.getD i false
  have hlen : bl.length ≤ NN (key φ) := by
    have := SAT.length_vars_le φ
    simp only [bl, List.length_map]
    rw [NN_key]; omega
  obtain ⟨hcard, hsig⟩ := SigN_eq (cand_block (φ := φ) (b := b)) cand_cluster
  refine ⟨by simp [red]; omega, by simp [red], cand φ b, filter_subset _ _, hcard, ?_⟩
  simp only [red]
  rw [δ_card_ge_three (by omega), hcard, if_pos]
  · rw [Nat.cast_one, div_one]
    exact_mod_cast (by omega : 4 * NN (key φ) ≤ 4 * NN (key φ) - 1 + 1)
  right
  refine ⟨key φ, cand_block, hcard, Or.inr ⟨hsig, ?_⟩⟩
  unfold Pv SAT.verifier
  rw [decKey_key, wbits_cand]
  have hw : (List.range (NN (key φ))).map b = bl ++ List.replicate (NN (key φ) - bl.length) false := by
    apply List.ext_getElem (by
      simp only [List.length_map, List.length_range, List.length_append, List.length_replicate]
      simp only [bl, List.length_map] at hlen ⊢; omega)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, b]
    rcases lt_or_ge i bl.length with hi | hi
    · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
    · rw [List.getElem_append_right hi, List.getElem_replicate, List.getD_eq_default _ _ hi]
  rw [hw]
  rw [CNF.eval_congr fun v hv => SAT.assignment_vars_map_append φ σ _ hv]
  exact hσ

theorem red_correct (φ : CNF ℕ) : φ ∈ SAT ↔ IsYesδ (red φ) := ⟨yes_of_sat, sat_of_yes⟩

end Thm57
