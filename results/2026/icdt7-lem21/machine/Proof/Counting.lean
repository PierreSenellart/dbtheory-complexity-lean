import Proof.Construction

/-!
# The models with `n` elements are the satisfying assignments; the interpolation identity
-/

open Finset Cslib.Logic.PL Cslib.Complexity

namespace Lemma21

variable (ψ : CNF ℕ)

/-- The models with exactly `n` elements. -/
def layer : Finset (Finset ℕ) := (models ψ).filter (fun S => S.card = (dv ψ).length)

/-- The coalition of an assignment `β` of the indices of the distinct variables. -/
def setOf (β : Fin (dv ψ).length → Bool) : Finset ℕ :=
  Finset.univ.image fun i : Fin (dv ψ).length => if β i then 2 * i.1 + 1 else 2 * i.1 + 2

/-- The assignment of the variables read from `β` through their indices. -/
def asgn (β : Fin (dv ψ).length → Bool) (v : ℕ) : Bool :=
  if h : (dv ψ).idxOf v < (dv ψ).length then β ⟨_, h⟩ else false

theorem asgn_getElem (β : Fin (dv ψ).length → Bool) (i : Fin (dv ψ).length) :
    asgn ψ β (dv ψ)[i] = β i := by
  have hnd : (dv ψ).Nodup := CNF.nodup_distinctVars ψ
  have : (dv ψ).idxOf (dv ψ)[i] = i := List.Nodup.idxOf_getElem hnd i i.2
  simp only [asgn, this, i.2, dite_true]

theorem sharpSAT_eq_card :
    SharpSAT ψ = (Finset.univ.filter fun β => ψ.eval (asgn ψ β) = true).card := by
  have hnd : (dv ψ).Nodup := CNF.nodup_distinctVars ψ
  refine CNF.modelCount_eq_card_filter (fun σ (i : Fin (dv ψ).length) => σ (dv ψ)[i]) _
    (fun σ τ _ _ => ⟨fun h v hv => ?_, fun h => funext fun i => h _ ?_⟩) fun β => ⟨fun hβ => ?_, ?_⟩
  · have hv' : v ∈ dv ψ := (mem_dv ψ).2 hv
    have hlt := List.idxOf_lt_length_iff.2 hv'
    have := congrFun h ⟨_, hlt⟩
    simpa only [Fin.getElem_fin, List.getElem_idxOf hlt] using this
  · exact (mem_dv ψ).1 (List.getElem_mem _)
  · exact ⟨asgn ψ β, hβ, funext fun i => asgn_getElem ψ β i⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine (CNF.eval_congr fun v hv => ?_).trans hσ
    have hv' : v ∈ dv ψ := (mem_dv ψ).2 hv
    have hlt := List.idxOf_lt_length_iff.2 hv'
    simp only [asgn, hlt, dite_true, Fin.getElem_fin, List.getElem_idxOf hlt]

theorem mem_setOf {β : Fin (dv ψ).length → Bool} {x : ℕ} :
    x ∈ setOf ψ β ↔ ∃ i : Fin (dv ψ).length, x = if β i then 2 * i.1 + 1 else 2 * i.1 + 2 := by
  simp only [setOf, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem odd_mem_setOf {β : Fin (dv ψ).length → Bool} (i : Fin (dv ψ).length) :
    2 * i.1 + 1 ∈ setOf ψ β ↔ β i = true := by
  rw [mem_setOf]
  constructor
  · rintro ⟨k, hk⟩
    split at hk
    · have : k = i := Fin.ext (by omega)
      subst this; assumption
    · omega
  · intro h
    exact ⟨i, by simp [h]⟩

theorem card_setOf (β : Fin (dv ψ).length → Bool) : (setOf ψ β).card = (dv ψ).length := by
  rw [setOf, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i k h
  simp only at h
  ext
  split at h <;> split at h <;> omega

theorem setOf_mem_layer {β : Fin (dv ψ).length → Bool} (hβ : ψ.eval (asgn ψ β) = true) :
    setOf ψ β ∈ layer ψ := by
  simp only [layer, models, Finset.mem_filter, Finset.mem_powerset, card_setOf, and_true]
  refine ⟨fun x hx => ?_, fun D hD => ?_⟩
  · obtain ⟨i, rfl⟩ := (mem_setOf ψ).1 hx
    have := i.2
    simp only [Finset.mem_Icc]
    split <;> omega
  · simp only [baseClauses, pairClauses, List.mem_append, List.mem_map, List.mem_range] at hD
    rcases hD with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
    · refine ⟨if β ⟨i, hi⟩ then 2 * i + 1 else 2 * i + 2, by split <;> simp, ?_⟩
      exact (mem_setOf ψ).2 ⟨⟨i, hi⟩, rfl⟩
    · obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff _ _).1 ((CNF.eval_eq_true_iff _ _).1 hβ c hc)
      have hlt := idxOf_lt ψ hc (b := l.2) (v := l.1) hl
      refine ⟨lit ψ l, List.mem_map_of_mem hl, (mem_setOf ψ).2 ⟨⟨_, hlt⟩, ?_⟩⟩
      simp only [asgn, hlt, dite_true] at hlσ
      simp only [lit, hlσ]
      split <;> rfl

theorem card_layer : (layer ψ).card = SharpSAT ψ := by
  rw [sharpSAT_eq_card]
  symm
  refine Finset.card_bij (fun β _ => setOf ψ β) (fun β hβ => setOf_mem_layer ψ
    (Finset.mem_filter.1 hβ).2) (fun β _ γ _ h => funext fun i => ?_) fun S hS => ?_
  · have h1 := odd_mem_setOf ψ (β := β) i
    have h2 := odd_mem_setOf ψ (β := γ) i
    rw [h] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  · simp only [layer, Finset.mem_filter] at hS
    obtain ⟨hSm, hcard⟩ := hS
    have hsub := subset_of_mem_models ψ hSm
    have hbase := (Finset.mem_filter.1 hSm).2
    -- the map `x ↦ (x - 1) / 2` is injective on `S`
    have himage : S.image (fun x => (x - 1) / 2) = range (dv ψ).length := by
      refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
      · exact range_subset_image ψ hbase hy
      · rw [Finset.card_range]
        refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_range _).le
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        have := Finset.mem_Icc.1 (hsub hx)
        exact Finset.mem_range.2 (by omega)
    have hinj : Set.InjOn (fun x => (x - 1) / 2) (S : Set ℕ) := by
      rw [← Finset.card_image_iff, himage, Finset.card_range, hcard]
    let β : Fin (dv ψ).length → Bool := fun i => decide (2 * i.1 + 1 ∈ S)
    have hset : setOf ψ β = S := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hcard, card_setOf])
      obtain ⟨i, rfl⟩ := (mem_setOf ψ).1 hx
      by_cases h : 2 * i.1 + 1 ∈ S
      · simp [β, h]
      · simp only [β, h, decide_false, Bool.false_eq_true, ite_false]
        exact (pair_mem ψ hbase i.2).resolve_left h
    refine ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hset⟩
    refine (CNF.eval_eq_true_iff _ _).2 fun c hc => (Clause.eval_eq_true_iff _ _).2 ?_
    obtain ⟨x, hx, hxS⟩ := hbase (c.map (lit ψ))
      (List.mem_append_right _ (List.mem_map_of_mem hc))
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    refine ⟨l, hl, ?_⟩
    have hlt := idxOf_lt ψ hc (b := l.2) (v := l.1) hl
    simp only [asgn, hlt, dite_true, β]
    obtain ⟨v, b⟩ := l
    cases b
    · simp only [lit, Bool.false_eq_true, ite_false] at hxS ⊢
      rw [decide_eq_false_iff_not]
      intro h
      have := hinj h hxS (by simp only; omega)
      omega
    · simp only [lit, ite_true] at hxS ⊢
      exact decide_eq_true hxS

/-- The `L`-th forward difference at `0` of `j ↦ C(j + r, r)` is `1` when `r = L` and `0` when
`r < L`. -/
theorem alt_sum_choose (L r : ℕ) (hr : r ≤ L) :
    ∑ j ∈ range (L + 1), (-1 : ℤ) ^ (L - j) * (L.choose j : ℤ) * ((j + r).choose r : ℤ) =
      if r = L then 1 else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (h := (1 : ℕ)) (fun x : ℕ => (((x + r).choose r : ℕ) : ℤ))
    L 0
  simp only [zero_add, smul_eq_mul, mul_one] at h
  rw [← h, fwdDiff_iter_comp_add (h := 1) (fun x : ℕ => ((x.choose r : ℕ) : ℤ)) r L 0, zero_add]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show r + t = t + r by omega, Function.iterate_add_apply]
  have hc := fwdDiff_iter_choose (R := ℤ) 0 r
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one] at hc
  rw [hc]
  rcases t with _ | t
  · simp
  · rw [Function.iterate_succ_apply, fwdDiff_const]
    have : ∀ s : ℕ, (fwdDiff 1)^[s] (fun _ : ℕ => (0 : ℤ)) = fun _ => 0 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply, fwdDiff_const, ih]
    rw [this]
    simp

/-- One coalition `S` with `n ≤ |S| ≤ 2n` contributes `(n!)³` to the alternating sum if it has
`n` elements, and nothing otherwise. -/
theorem alt_sum_term (n s : ℕ) (hns : n ≤ s) (hs : s ≤ 2 * n) :
    ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
        ((n.factorial / j.factorial : ℕ) : ℤ) *
        ((s.factorial * (2 * n + j - s).factorial : ℕ) : ℤ) =
      if s = n then ((n.factorial ^ 3 : ℕ) : ℤ) else 0 := by
  obtain ⟨r, hr⟩ : ∃ r, s + r = 2 * n := ⟨2 * n - s, by omega⟩
  have hterm : ∀ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
      ((n.factorial / j.factorial : ℕ) : ℤ) *
      ((s.factorial * (2 * n + j - s).factorial : ℕ) : ℤ) =
      ((n.factorial * s.factorial * r.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * ((j + r).choose r : ℤ)) := by
    intro j hj
    have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : 2 * n + j - s = j + r := by omega
    have h2 : (n.factorial / j.factorial) * j.factorial = n.factorial :=
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
    have h3 := Nat.add_choose_mul_factorial_mul_factorial j r
    have key : (n.factorial / j.factorial) * (s.factorial * (2 * n + j - s).factorial) =
        n.factorial * s.factorial * r.factorial * (j + r).choose r := by
      rw [h1, ← h3]
      have e : n.factorial / j.factorial * (s.factorial * ((j + r).choose r * j.factorial *
          r.factorial)) = (n.factorial / j.factorial * j.factorial) * s.factorial * r.factorial *
          (j + r).choose r := by ring
      rw [e, h2]
    have key' : ((n.factorial / j.factorial : ℕ) : ℤ) *
        ((s.factorial * (2 * n + j - s).factorial : ℕ) : ℤ) =
        ((n.factorial * s.factorial * r.factorial : ℕ) : ℤ) * ((j + r).choose r : ℤ) := by
      exact_mod_cast key
    calc _ = (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (((n.factorial / j.factorial : ℕ) : ℤ) *
          ((s.factorial * (2 * n + j - s).factorial : ℕ) : ℤ)) := by ring
      _ = _ := by rw [key']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_sum_choose n r (by omega)]
  by_cases h : s = n
  · subst h
    have : r = s := by omega
    subst this
    simp [pow_succ]
  · have : r ≠ n := by omega
    simp [h, this]

/-- **The interpolation identity**: the `n`-th finite difference of the values
`count (inst ψ j) · n! / j!`, `0 ≤ j ≤ n`, is `(n!)³` times the number of satisfying assignments
of `ψ`. -/
theorem alternating_sum :
    ∑ j ∈ range ((dv ψ).length + 1), (-1 : ℤ) ^ ((dv ψ).length - j) *
        ((dv ψ).length.choose j : ℤ) *
        (((dv ψ).length.factorial / j.factorial : ℕ) : ℤ) * (Problem.count (inst ψ j) : ℤ) =
      (((dv ψ).length.factorial ^ 3 * SharpSAT ψ : ℕ) : ℤ) := by
  simp_rw [count_inst]
  set n := (dv ψ).length with hn
  simp only [Nat.cast_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS : ∀ S ∈ models ψ, ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
      ((n.factorial / j.factorial : ℕ) : ℤ) *
      ((S.card.factorial * (2 * n + j - S.card).factorial : ℕ) : ℤ) =
      if S.card = n then ((n.factorial ^ 3 : ℕ) : ℤ) else 0 :=
    fun S hS => alt_sum_term n S.card (le_card ψ hS) (card_le ψ hS)
  rw [Finset.sum_congr rfl hS, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((models ψ).filter fun S => S.card = n) = layer ψ := rfl
  rw [this, card_layer]
  push_cast
  ring

end Lemma21
