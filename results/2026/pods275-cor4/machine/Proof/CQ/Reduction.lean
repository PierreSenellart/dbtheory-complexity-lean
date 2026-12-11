import Mathlib
import Proof.CQ.Count

/-!
# Correctness of the reduction (Theorem 3 for `ε = 1`, i.e. Corollary 4)

For polynomials `P_s`, `P_b` (lists of monomials, each a list of variable indices) with
`(3/2) · Coef(M, P_s) ≤ Coef(M, P_b)` for every monomial `M`:
`(β_s ∨ β_s) ≤^nt_∀ β_b` iff `2 (1 + P_s(Ξ)) ≤ 1 + P_b(Ξ)` for every valuation `Ξ`.
-/

open Problem Finset Function

namespace CQRed

/-- Value of a monomial. -/
def evalMon (Ξ : ℕ → ℕ) (M : List ℕ) : ℕ := (M.map Ξ).prod

/-- Value of a polynomial (a list of monomials, repetitions being coefficients). -/
def evalP (Ξ : ℕ → ℕ) (P : List (List ℕ)) : ℕ := (P.map (evalMon Ξ)).sum

theorem ucq_two {V : Type} (φ : CQ) (D : Structure V) :
    UCQ.apply [φ, φ] D = 2 * φ.apply D := by
  simp [UCQ.apply]; ring

section Hard

variable {V : Type} [Fintype V] [DecidableEq V] (D : Structure V)

theorem venus_mem_planets (h : Rr D D.venusVal D.venusVal) : D.venusVal ∈ planets D := by
  simp [planets, h]

theorem fD_venus_pos (Ps Pb : List (List ℕ)) (hG : GoodD D Ps Pb) {i : ℕ}
    (hi : i ∈ (Ps ++ Pb).flatten) : 1 ≤ fD D D.venusVal i := by
  unfold fD
  apply Finset.card_pos.mpr
  exact ⟨D.venusVal, by simp [hG.2.2 i hi, hG.1]⟩

theorem wD_venus_pos (Ps Pb : List (List ℕ)) (hG : GoodD D Ps Pb) {M : List ℕ}
    (hM : M ∈ Ps ++ Pb) : 1 ≤ wD D D.venusVal M := by
  unfold wD
  apply List.one_le_prod_of_one_le
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact fD_venus_pos D Ps Pb hG (List.mem_flatten.mpr ⟨M, hM, hi⟩)

/-- The hard direction, for a fixed structure. -/
theorem hard (Ps Pb : List (List ℕ)) (hdom : ∀ M, 3 * Ps.count M ≤ 2 * Pb.count M)
    (H : ∀ Ξ, 2 * (1 + evalP Ξ Ps) ≤ 1 + evalP Ξ Pb) (hnt : D.NonTrivial) :
    2 * (phiS Ps Pb).apply D ≤ (phiB Pb).apply D := by
  classical
  rw [apply_phiS, apply_phiB]
  split_ifs with hG
  swap
  · simp
  obtain ⟨hG, hM⟩ := hG
  have hadj : ∀ p ∈ planets D, Adj (Rr D) D.venusVal p ∧ Adj (Rr D) p D.venusVal := by
    intro p hp
    simp only [planets, mem_filter, mem_univ, true_and] at hp
    exact ⟨⟨hp.1, hp.2⟩, ⟨hp.2, hp.1⟩⟩
  have hvP : D.venusVal ∈ planets D := venus_mem_planets D hG.2.1
  -- Lemma 39
  have hsub : Ps.Subperm Pb := by
    rw [List.subperm_ext_iff]
    intro M _
    have := hdom M; omega
  have h39 : funSum (Rr D) (wD D) (planets D) Ps ≤ funSum (Rr D) (wD D) (planets D) Pb := by
    rw [funSum_eq_recSum, funSum_eq_recSum]
    exact recSum_subperm_mono (wD D) D.venusVal (planets D) (adj_symm (Rr D)) hadj hsub
      (fun M hM => wD_venus_pos D Ps Pb hG (List.mem_append_right _ hM)) _ hvP le_rfl
  set ηV := (univ.filter fun v => Vr D D.venusVal v).card
  set ηR := (univ.filter fun v => Rr D v v).card
  have hηV : 1 ≤ ηV := Finset.card_pos.mpr ⟨D.venusVal, by simp [hG.1]⟩
  have hηR : 1 ≤ ηR := Finset.card_pos.mpr ⟨D.venusVal, by simp [hG.2.1]⟩
  by_cases hη : 2 ≤ ηV * ηR
  · calc 2 * funSum (Rr D) (wD D) (planets D) Ps ≤ 2 * funSum (Rr D) (wD D) (planets D) Pb :=
          Nat.mul_le_mul_left _ h39
      _ ≤ ηV * ηR * funSum (Rr D) (wD D) (planets D) Pb := Nat.mul_le_mul_right _ hη
  -- the very good case
  have hV1 : ηV = 1 := by
    have : ηV * ηR ≤ 1 := by omega
    nlinarith
  have hR1 : ηR = 1 := by
    have : ηV * ηR ≤ 1 := by omega
    nlinarith
  rw [hV1, hR1, one_mul, one_mul]
  have hfog : ∀ v, Vr D D.venusVal v → v = D.venusVal := by
    intro v hv
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hV1
    have h1 : v ∈ univ.filter fun v => Vr D D.venusVal v := by simp [hv]
    have h2 : D.venusVal ∈ univ.filter fun v => Vr D D.venusVal v := by simp [hG.1]
    rw [ha, mem_singleton] at h1 h2
    rw [h1, h2]
  have hloop : ∀ v, Rr D v v → v = D.venusVal := by
    intro v hv
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hR1
    have h1 : v ∈ univ.filter fun v => Rr D v v := by simp [hv]
    have h2 : D.venusVal ∈ univ.filter fun v => Rr D v v := by simp [hG.2.1]
    rw [ha, mem_singleton] at h1 h2
    rw [h1, h2]
  have hw1 : ∀ M ∈ Ps ++ Pb, wD D D.venusVal M = 1 := by
    intro M hM
    unfold wD
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    unfold fD
    rw [Finset.card_eq_one]
    refine ⟨D.venusVal, ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, hv⟩; exact hfog v hv
    · rintro rfl; exact ⟨hG.2.2 i (List.mem_flatten.mpr ⟨M, hM, hi⟩), hG.1⟩
  set Pl' := (planets D).erase D.venusVal
  have hPl : planets D = insert D.venusVal Pl' := (Finset.insert_erase hvP).symm
  have hvPl : D.venusVal ∉ Pl' := Finset.notMem_erase _ _
  have hv : ∀ p ∈ insert D.venusVal Pl', Adj (Rr D) D.venusVal p :=
    fun p hp => (hadj p (hPl ▸ hp)).1
  have hirr : ∀ p ∈ Pl', ¬ Rr D p p := by
    intro p hp hpp
    exact (Finset.ne_of_mem_erase hp) (hloop p hpp)
  have hmars : D.marsVal ∈ Pl' := by
    refine Finset.mem_erase.mpr ⟨fun h => hnt h, ?_⟩
    simp [planets, hM.1, hM.2]
  have hdec : ∀ P : List (List ℕ), (∀ M ∈ P, wD D D.venusVal M = 1) →
      funSum (Rr D) (wD D) (planets D) P = ∑ A ∈ cliques (Rr D) Pl', G (wD D) A P := by
    intro P hP
    rw [funSum_eq_recSum, hPl]
    exact recSum_eq_sum_cliques (Rr D) (wD D) D.venusVal Pl' hvPl hv hirr P hP Pl' le_rfl
  rw [hdec Ps (fun M hM => hw1 M (List.mem_append_left _ hM)),
    hdec Pb (fun M hM => hw1 M (List.mem_append_right _ hM))]
  apply vg_ineq (Rr D) (wD D) Pl' ⟨_, hmars⟩ Ps Pb hdom
  intro p _
  exact H (fD D p)

end Hard

section Easy

/-- The marsification `mr(D_Ξ)` of a structure realising the valuation `Ξ`. -/
def mrFacts (L : List ℕ) (Ξ : ℕ → ℕ) (K : ℕ) : Finset (ℕ × List (Fin (K + 2))) :=
  {((0 : ℕ), [0, 0]), ((1 : ℕ), [0, 0]), ((1 : ℕ), [0, 1]), ((1 : ℕ), [1, 0])} ∪
    (L.toFinset.image fun i => (i + 2, [(0 : Fin (K + 2))])) ∪
    ((univ.filter fun v : Fin (K + 2) => 2 ≤ v.val).image fun v => ((0 : ℕ), [1, v])) ∪
    (L.toFinset.biUnion fun i =>
      (univ.filter fun v : Fin (K + 2) => 2 ≤ v.val ∧ v.val < Ξ i + 2).image fun v => (i + 2, [v]))

def mrStruct (L : List ℕ) (Ξ : ℕ → ℕ) (K : ℕ) : Structure (Fin (K + 2)) where
  facts := mrFacts L Ξ K
  constVal := fun _ => 0
  marsVal := 1
  venusVal := 0

variable (L : List ℕ) (Ξ : ℕ → ℕ) (K : ℕ)

theorem mr_Vr (a b : Fin (K + 2)) :
    Vr (mrStruct L Ξ K) a b ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ 2 ≤ b.val) := by
  simp only [Vr, mrStruct, mrFacts, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
    List.cons.injEq, mem_image, List.mem_toFinset, mem_filter, mem_univ, true_and,
    mem_biUnion]
  constructor
  · intro h
    aesop
  · intro h
    aesop

theorem mr_Rr (a b : Fin (K + 2)) :
    Rr (mrStruct L Ξ K) a b ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  simp only [Rr, mrStruct, mrFacts, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
    List.cons.injEq, mem_image, List.mem_toFinset, mem_filter, mem_univ, true_and,
    mem_biUnion]
  constructor
  · intro h
    aesop
  · intro h
    aesop

theorem mr_Xr (i : ℕ) (a : Fin (K + 2)) :
    Xr (mrStruct L Ξ K) i a ↔ i ∈ L ∧ (a = 0 ∨ (2 ≤ a.val ∧ a.val < Ξ i + 2)) := by
  simp only [Xr, mrStruct, mrFacts, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
    List.cons.injEq, mem_image, List.mem_toFinset, mem_filter, mem_univ, true_and,
    mem_biUnion]
  constructor
  · intro h
    aesop
  · intro h
    aesop

theorem card_window (c : ℕ) (hc : c ≤ K) :
    (univ.filter fun v : Fin (K + 2) => 2 ≤ v.val ∧ v.val < c + 2).card = c := by
  have : (univ.filter fun v : Fin (K + 2) => 2 ≤ v.val ∧ v.val < c + 2).card =
      (Finset.range c).card := by
    apply Finset.card_nbij' (fun v => v.val - 2) (fun t => ⟨min (t + 2) (K + 1), by omega⟩)
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      simp only [coe_range, Set.mem_Iio]; omega
    · intro t ht
      simp only [coe_range, Set.mem_Iio] at ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]; omega
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      apply Fin.ext; simp only; omega
    · intro t ht
      simp only [coe_range, Set.mem_Iio] at ht
      simp only; omega
  rw [this, Finset.card_range]

/-- The easy direction: the counterexample `mr(D_Ξ)`. -/
theorem easy (Ps Pb : List (List ℕ)) (hY : IsYes (mkInstance Ps Pb)) (Ξ : ℕ → ℕ) :
    2 * (1 + evalP Ξ Ps) ≤ 1 + evalP Ξ Pb := by
  classical
  set L := (Ps ++ Pb).flatten
  set K := (L.map Ξ).sum
  set D := mrStruct L Ξ K
  have hnt : D.NonTrivial := by
    show (1 : Fin (K + 2)) ≠ 0
    exact Fin.one_pos.ne'
  have hmain := hY (K + 2) D hnt
  simp only [mkInstance] at hmain
  rw [ucq_two] at hmain
  have hΞ : ∀ i ∈ L, Ξ i ≤ K := fun i hi => List.le_sum_of_mem (List.mem_map_of_mem hi)
  have hV : ∀ a b, Vr D a b ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ 2 ≤ b.val) := mr_Vr L Ξ K
  have hR : ∀ a b, Rr D a b ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := mr_Rr L Ξ K
  have hX : ∀ i a, Xr D i a ↔ i ∈ L ∧ (a = 0 ∨ (2 ≤ a.val ∧ a.val < Ξ i + 2)) := mr_Xr L Ξ K
  have h10 : (1 : Fin (K + 2)) ≠ 0 := Fin.one_pos.ne'
  have hven : D.venusVal = 0 := rfl
  have hv0 : ((0 : Fin (K + 2)) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin (K + 2)) : ℕ) = 1 := Nat.one_mod_eq_one.mpr (by omega)
  have hG : GoodD D Ps Pb := by
    refine ⟨(hV _ _).mpr (Or.inl ⟨rfl, rfl⟩), (hR _ _).mpr (Or.inl ⟨rfl, rfl⟩),
      fun i hi => (hX _ _).mpr ⟨hi, Or.inl rfl⟩⟩
  have hM : MarsD D := ⟨(hR _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (hR _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hpl : planets D = {0, 1} := by
    ext p
    simp only [planets, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hR, hven,
      Fin.ext_iff, hv0, hv1, and_true]
    constructor <;> intro h <;> omega
  have hf0 : ∀ i ∈ L, fD D 0 i = 1 := by
    intro i hi
    unfold fD
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hX, hV, hi, Fin.ext_iff,
      hv0, hv1, and_true]
    constructor <;> intro h <;> omega
  have hf1 : ∀ i ∈ L, fD D 1 i = Ξ i := by
    intro i hi
    unfold fD
    rw [← card_window K (Ξ i) (hΞ i hi)]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, hX, hV, hi, Fin.ext_iff, hv0, hv1, and_true]
    constructor <;> intro h <;> omega
  have hcount : ∀ P : List (List ℕ), (∀ M ∈ P, M ∈ Ps ++ Pb) →
      funSum (Rr D) (wD D) (planets D) P = 1 + evalP Ξ P := by
    intro P hP
    have hw0 : ∀ M ∈ P, wD D 0 M = 1 := by
      intro M hM
      unfold wD
      apply List.prod_eq_one
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hf0 i (List.mem_flatten.mpr ⟨M, hP M hM, hi⟩)
    have hw1 : ∀ M ∈ P, wD D 1 M = evalMon Ξ M := by
      intro M hM
      unfold wD evalMon
      congr 1
      apply List.map_congr_left
      intro i hi
      exact hf1 i (List.mem_flatten.mpr ⟨M, hP M hM, hi⟩)
    have hirr : ∀ p ∈ ({1} : Finset (Fin (K + 2))), ¬ Rr D p p := by
      intro p hp hpp
      rw [mem_singleton] at hp
      subst hp
      rw [hR] at hpp
      simp only [Fin.ext_iff, hv0, hv1] at hpp
      omega
    have hv : ∀ p ∈ insert (0 : Fin (K + 2)) ({1} : Finset (Fin (K + 2))), Adj (Rr D) 0 p := by
      intro p hp
      have : p ∈ planets D := by rw [hpl]; exact hp
      simp only [planets, mem_filter, mem_univ, true_and, hven] at this
      exact this
    rw [funSum_eq_recSum, hpl]
    rw [recSum_eq_sum_cliques (Rr D) (wD D) 0 {1} (by simp [Fin.ext_iff]) hv hirr P hw0 {1} le_rfl,
      sum_cliques_split]
    rw [Finset.sum_eq_zero (s := (cliques (Rr D) {1}).filter fun A => ¬ A.card ≤ 1)]
    · simp only [Finset.sum_singleton, add_zero, evalP]
      congr 1
      exact congrArg List.sum (List.map_congr_left hw1)
    · intro A hA
      simp only [mem_filter, cliques, mem_powerset] at hA
      exact absurd (Finset.card_le_card hA.1.1) (by simpa using hA.2)
  have hS : (phiS Ps Pb).apply D = 1 + evalP Ξ Ps := by
    rw [apply_phiS, if_pos ⟨hG, hM⟩]
    exact hcount Ps fun M hM => List.mem_append_left _ hM
  have hηV : (univ.filter fun v => Vr D D.venusVal v).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hV, hven, Fin.ext_iff,
      hv0, hv1, and_true]
    constructor <;> intro h <;> omega
  have hηR : (univ.filter fun v => Rr D v v).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hR, Fin.ext_iff, hv0, hv1, and_true]
    constructor <;> intro h <;> omega
  have hB : (phiB Pb).apply D = 1 + evalP Ξ Pb := by
    rw [apply_phiB, hηV, hηR, one_mul, one_mul]
    exact hcount Pb fun M hM => List.mem_append_right _ hM
  rw [hS, hB] at hmain
  exact hmain

end Easy

/-- **Correctness of the reduction.** -/
theorem reduction_correct (Ps Pb : List (List ℕ)) (hdom : ∀ M, 3 * Ps.count M ≤ 2 * Pb.count M) :
    IsYes (mkInstance Ps Pb) ↔ ∀ Ξ : ℕ → ℕ, 2 * (1 + evalP Ξ Ps) ≤ 1 + evalP Ξ Pb := by
  constructor
  · exact easy Ps Pb
  · intro H n D hnt
    classical
    rw [ucq_two]
    exact hard D Ps Pb hdom H hnt

end CQRed
