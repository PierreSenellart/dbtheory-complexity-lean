import Mathlib

/-!
# Combinatorics of trips (Section 10 of the paper)

Abstract counting lemmas about sums over "trips": assignments of aliens (one per monomial)
to planets forming an `R`-clique.
-/

open Finset

namespace CQRed

variable {V : Type} [DecidableEq V]

section Rec

variable (Adj : V → V → Prop) [DecidableRel Adj] (w : V → List ℕ → ℕ)

/-- Recursive form of the trip sum: the first alien goes to some `p ∈ C`, the others to
planets adjacent to `p`. -/
def recSum : Finset V → List (List ℕ) → ℕ
  | _, [] => 1
  | C, M :: P => ∑ p ∈ C, w p M * recSum (C.filter (Adj p)) P

omit [DecidableEq V] in
variable {Adj} in
theorem recSum_swap (hsymm : ∀ p q, Adj p q ↔ Adj q p) (C : Finset V) (M M' : List ℕ)
    (P : List (List ℕ)) :
    recSum Adj w C (M :: M' :: P) = recSum Adj w C (M' :: M :: P) := by
  simp only [recSum, Finset.mul_sum, Finset.filter_filter]
  rw [Finset.sum_comm' (t' := C) (s' := fun q => C.filter (Adj q))]
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    have : C.filter (fun x => Adj p x ∧ Adj q x) = C.filter (fun x => Adj q x ∧ Adj p x) := by
      congr 1; funext x; exact propext and_comm
    rw [this]; ring
  · intro p q
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, hq, hpq⟩; exact ⟨⟨hp, (hsymm p q).mp hpq⟩, hq⟩
    · rintro ⟨⟨hp, hqp⟩, hq⟩; exact ⟨hp, hq, (hsymm p q).mpr hqp⟩

omit [DecidableEq V] in
variable {Adj} in
theorem recSum_perm (hsymm : ∀ p q, Adj p q ↔ Adj q p) {P P' : List (List ℕ)}
    (h : P.Perm P') : ∀ C, recSum Adj w C P = recSum Adj w C P' := by
  induction h with
  | nil => intro C; rfl
  | cons M _ ih => intro C; simp only [recSum, ih]
  | swap M M' P => intro C; exact recSum_swap w hsymm C M' M P
  | trans _ _ ih1 ih2 => intro C; rw [ih1, ih2]

omit [DecidableEq V] in
variable {Adj} in
/-- Adding aliens can only increase the trip sum, when every planet is adjacent to `♀` and
`♀`'s weights are at least 1. -/
theorem recSum_sublist_mono (venus : V) (Pl : Finset V) (hadj : ∀ p ∈ Pl, Adj venus p ∧ Adj p venus)
    {P P' : List (List ℕ)} (h : P.Sublist P') (hw : ∀ M ∈ P', 1 ≤ w venus M) :
    ∀ C, venus ∈ C → C ⊆ Pl → recSum Adj w C P ≤ recSum Adj w C P' := by
  induction h with
  | slnil => intro C _ _; rfl
  | @cons P P' M _ ih =>
    intro C hv hC
    have h1 := ih (fun M' hM' => hw M' (List.mem_cons_of_mem _ hM')) C hv hC
    have hfilt : C.filter (Adj venus) = C := by
      apply Finset.filter_true_of_mem
      intro x hx; exact (hadj x (hC hx)).1
    calc recSum Adj w C P ≤ recSum Adj w C P' := h1
      _ ≤ w venus M * recSum Adj w (C.filter (Adj venus)) P' := by
          rw [hfilt]; exact Nat.le_mul_of_pos_left _ (hw M (by simp))
      _ ≤ ∑ p ∈ C, w p M * recSum Adj w (C.filter (Adj p)) P' :=
          Finset.single_le_sum (f := fun p => w p M * recSum Adj w (C.filter (Adj p)) P')
            (fun _ _ => Nat.zero_le _) hv
  | @cons_cons P P' M _ ih =>
    intro C hv hC
    simp only [recSum]
    apply Finset.sum_le_sum
    intro p hp
    apply Nat.mul_le_mul_left
    apply ih (fun M' hM' => hw M' (List.mem_cons_of_mem _ hM'))
    · simp only [mem_filter]; exact ⟨hv, (hadj p (hC hp)).2⟩
    · exact (Finset.filter_subset _ _).trans hC

omit [DecidableEq V] in
variable {Adj} in
theorem recSum_subperm_mono (venus : V) (Pl : Finset V)
    (hsymm : ∀ p q, Adj p q ↔ Adj q p)
    (hadj : ∀ p ∈ Pl, Adj venus p ∧ Adj p venus)
    {P P' : List (List ℕ)} (h : P.Subperm P') (hw : ∀ M ∈ P', 1 ≤ w venus M)
    (C : Finset V) (hv : venus ∈ C) (hC : C ⊆ Pl) :
    recSum Adj w C P ≤ recSum Adj w C P' := by
  obtain ⟨l, hl, hsub⟩ := h
  rw [← recSum_perm w hsymm hl C]
  exact recSum_sublist_mono w venus Pl hadj hsub hw C hv hC

end Rec

theorem count_inst (P : List (List ℕ)) (M : List ℕ) :
    @List.count _ instBEqOfDecidableEq M P = P.count M := by
  congr 1
  exact lawful_beq_subsingleton _ _

section G

variable (w : V → List ℕ → ℕ)

/-- `G A P`: the sum over the ways to send aliens of `P` injectively onto exactly the planets
of `A` (the others staying on `♀`, with weight 1). -/
def G : Finset V → List (List ℕ) → ℕ
  | A, [] => if A = ∅ then 1 else 0
  | A, M :: P => G A P + ∑ p ∈ A, w p M * G (A.erase p) P

theorem G_empty : ∀ P, G w ∅ P = 1
  | [] => by simp [G]
  | M :: P => by simp [G, G_empty P]

theorem G_singleton (p : V) : ∀ P, G w {p} P = (P.map (w p)).sum
  | [] => by simp [G]
  | M :: P => by simp [G, G_singleton p P, G_empty]; ring

theorem G_swap (A : Finset V) (M M' : List ℕ) (P : List (List ℕ)) :
    G w A (M :: M' :: P) = G w A (M' :: M :: P) := by
  simp only [G, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have key : ∑ p ∈ A, ∑ q ∈ A.erase p, w p M * (w q M' * G w ((A.erase p).erase q) P) =
      ∑ q ∈ A, ∑ p ∈ A.erase q, w q M' * (w p M * G w ((A.erase q).erase p) P) := by
    rw [Finset.sum_comm' (t' := A) (s' := fun q => A.erase q)]
    · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.erase_right_comm]; ring
    · intro p q
      simp only [mem_erase]
      constructor
      · rintro ⟨hp, hqp, hq⟩; exact ⟨⟨fun h => hqp h.symm, hp⟩, hq⟩
      · rintro ⟨⟨hpq, hp⟩, hq⟩; exact ⟨hp, fun h => hpq h.symm, hq⟩
  rw [key]; ring

theorem G_perm {P P' : List (List ℕ)} (h : P.Perm P') : ∀ A, G w A P = G w A P' := by
  induction h with
  | nil => intro A; rfl
  | cons M _ ih => intro A; simp only [G, ih]
  | swap M M' P => intro A; exact G_swap w A M' M P
  | trans _ _ ih1 ih2 => intro A; rw [ih1, ih2]

/-- Choosing the alien for planet `p`. -/
theorem G_insert (p : V) : ∀ (P : List (List ℕ)) (A : Finset V), p ∉ A →
    G w (insert p A) P = ∑ j : Fin P.length, w p P[j] * G w A (P.eraseIdx j)
  | [], A, _ => by simp [G]
  | M :: P, A, hp => by
    rw [G, Finset.sum_insert hp, Finset.erase_insert hp, G_insert p P A hp]
    rw [show (∑ j : Fin (M :: P).length, w p (M :: P)[j] * G w A ((M :: P).eraseIdx j)) =
      ∑ j : Fin (P.length + 1), w p (M :: P)[j] * G w A ((M :: P).eraseIdx j) from rfl,
      Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.eraseIdx_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, G]
    have : ∀ q ∈ A, w q M * G w ((insert p A).erase q) P =
        w q M * ∑ j : Fin P.length, w p P[j] * G w (A.erase q) (P.eraseIdx j) := by
      intro q hq
      have hpq : p ≠ q := fun h => hp (h ▸ hq)
      rw [Finset.erase_insert_of_ne hpq, G_insert p P (A.erase q) (fun h => hp (mem_of_mem_erase h))]
    rw [Finset.sum_congr rfl this]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := A)]
    simp only [Fin.getElem_fin]
    ac_rfl

theorem G_insert_count (p : V) (P : List (List ℕ)) (A : Finset V) (hp : p ∉ A) :
    G w (insert p A) P = ∑ M ∈ P.toFinset, P.count M * (w p M * G w A (P.erase M)) := by
  rw [G_insert w p P A hp]
  have e1 : (P.map (fun M => w p M * G w A (P.erase M))).sum =
      ∑ M ∈ P.toFinset, P.count M * (w p M * G w A (P.erase M)) := by
    rw [Finset.sum_list_map_count]; simp only [smul_eq_mul, count_inst]
  rw [← e1, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun j _ => ?_
  show w p P[j] * G w A (P.eraseIdx j) = w p P[j] * G w A (P.erase P[j])
  congr 1
  exact G_perm w (List.Perm.symm (List.erase_getElem j.isLt)) A

/-- Lemma 45 of the paper, for `c = 2` and `¢ = 3/2`. -/
theorem G_dom (A : Finset V) : ∀ (Ps Pb : List (List ℕ)),
    (∀ M, 3 * Ps.count M ≤ 2 * Pb.count M) → 3 ^ A.card * G w A Ps ≤ 2 ^ A.card * G w A Pb := by
  induction A using Finset.induction_on with
  | empty => intro Ps Pb _; simp [G_empty]
  | @insert p A hp ih =>
    intro Ps Pb hdom
    rw [G_insert_count w p Ps A hp, G_insert_count w p Pb A hp, Finset.card_insert_of_notMem hp,
      Finset.mul_sum, Finset.mul_sum]
    have hsub : Ps.toFinset ⊆ Pb.toFinset := by
      intro M hM
      rw [List.mem_toFinset, ← List.count_pos_iff] at hM ⊢
      have := hdom M; omega
    calc ∑ M ∈ Ps.toFinset, 3 ^ (A.card + 1) * (Ps.count M * (w p M * G w A (Ps.erase M)))
        ≤ ∑ M ∈ Ps.toFinset, 2 ^ (A.card + 1) * (Pb.count M * (w p M * G w A (Pb.erase M))) := by
          apply Finset.sum_le_sum
          intro M hM
          have hdom' : ∀ M', 3 * (Ps.erase M).count M' ≤ 2 * (Pb.erase M).count M' := by
            intro M'
            rw [List.count_erase, List.count_erase]
            have := hdom M'
            have hMs : 0 < Ps.count M := List.count_pos_iff.mpr (List.mem_toFinset.mp hM)
            by_cases h : M = M'
            · subst h; simp; omega
            · simp [h]; exact this
          have h1 := ih (Ps.erase M) (Pb.erase M) hdom'
          have h2 := hdom M
          calc 3 ^ (A.card + 1) * (Ps.count M * (w p M * G w A (Ps.erase M)))
              = (3 * Ps.count M) * w p M * (3 ^ A.card * G w A (Ps.erase M)) := by ring
            _ ≤ (2 * Pb.count M) * w p M * (2 ^ A.card * G w A (Pb.erase M)) := by
                apply Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h1
            _ = _ := by ring
      _ ≤ ∑ M ∈ Pb.toFinset, 2 ^ (A.card + 1) * (Pb.count M * (w p M * G w A (Pb.erase M))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

theorem G_dom_two (A : Finset V) (hA : 2 ≤ A.card) (Ps Pb : List (List ℕ))
    (hdom : ∀ M, 3 * Ps.count M ≤ 2 * Pb.count M) : 2 * G w A Ps ≤ G w A Pb := by
  have h := G_dom w A Ps Pb hdom
  have aux : ∀ k : ℕ, 2 * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ihk =>
      calc 2 * 2 ^ (k + 1 + 2) = 2 * (2 * 2 ^ (k + 2)) := by ring
        _ ≤ 2 * 3 ^ (k + 2) := Nat.mul_le_mul_left _ ihk
        _ ≤ 3 * 3 ^ (k + 2) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 3 ^ (k + 1 + 2) := by ring
  have h2 : 2 * 2 ^ A.card ≤ 3 ^ A.card := by
    obtain ⟨k, hk⟩ : ∃ k, A.card = k + 2 := ⟨A.card - 2, by omega⟩
    rw [hk]; exact aux k
  have : 2 ^ A.card * (2 * G w A Ps) ≤ 2 ^ A.card * G w A Pb := by
    calc 2 ^ A.card * (2 * G w A Ps) = (2 * 2 ^ A.card) * G w A Ps := by ring
      _ ≤ 3 ^ A.card * G w A Ps := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left this (by positivity)

end G

section VeryGood

variable (R : V → V → Prop) [DecidableRel R] (w : V → List ℕ → ℕ)

/-- Symmetric adjacency. -/
def Adj (p q : V) : Prop := R p q ∧ R q p

instance : DecidableRel (Adj R) := fun p q => inferInstanceAs (Decidable (R p q ∧ R q p))

omit [DecidableEq V] [DecidableRel R] in
theorem adj_symm (p q : V) : Adj R p q ↔ Adj R q p := and_comm

/-- `A` is a clique for the adjacency relation. -/
def IsClique (A : Finset V) : Prop := ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Adj R p q

instance (A : Finset V) : Decidable (IsClique R A) := by unfold IsClique; infer_instance

/-- The cliques of `C`. -/
def cliques (C : Finset V) : Finset (Finset V) := C.powerset.filter (IsClique R)

theorem sum_cliques_erase (C : Finset V) (hirr : ∀ p ∈ C, ¬ R p p) (F : V → Finset V → ℕ) :
    ∑ A ∈ cliques R C, ∑ p ∈ A, F p (A.erase p) =
      ∑ p ∈ C, ∑ A' ∈ cliques R (C.filter (Adj R p)), F p A' := by
  rw [Finset.sum_comm' (t' := C) (s' := fun p => (cliques R C).filter (p ∈ ·))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    apply Finset.sum_nbij' (fun A => A.erase p) (fun A' => insert p A')
    · intro A hA
      simp only [cliques, coe_filter, mem_filter, mem_powerset, Set.mem_ofPred_eq] at hA ⊢
      obtain ⟨⟨hAC, hcl⟩, hpA⟩ := hA
      refine ⟨fun q hq => ?_, fun q hq q' hq' hne => hcl q (mem_of_mem_erase hq) q'
        (mem_of_mem_erase hq') hne⟩
      rw [mem_filter]
      exact ⟨hAC (mem_of_mem_erase hq), hcl p hpA q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm⟩
    · intro A' hA'
      simp only [cliques, coe_filter, mem_filter, mem_powerset, Set.mem_ofPred_eq] at hA' ⊢
      obtain ⟨hA'C, hcl⟩ := hA'
      refine ⟨⟨Finset.insert_subset hp (hA'C.trans (filter_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      intro q hq q' hq' hne
      rcases mem_insert.mp hq with h1 | h1 <;> rcases mem_insert.mp hq' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · subst h1; exact (mem_filter.mp (hA'C h2)).2
      · subst h2; exact (adj_symm R _ _).mp (mem_filter.mp (hA'C h1)).2
      · exact hcl q h1 q' h2 hne
    · intro A hA
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hA
      exact Finset.insert_erase hA.2
    · intro A' hA'
      simp only [cliques, coe_filter, mem_filter, mem_powerset, Set.mem_ofPred_eq] at hA'
      apply Finset.erase_insert
      intro hpA'
      exact hirr p hp (mem_filter.mp (hA'.1 hpA')).2.1
    · intro A _; rfl
  · intro A p
    simp only [mem_filter, cliques, mem_powerset]
    constructor
    · rintro ⟨hA, hpA⟩; exact ⟨⟨hA, hpA⟩, hA.1 hpA⟩
    · rintro ⟨⟨hA, hpA⟩, -⟩; exact ⟨hA, hpA⟩

/-- In a very good structure, the trip sum decomposes over cliques of non-♀ planets. -/
theorem recSum_eq_sum_cliques (venus : V) (Pl' : Finset V) (hvPl : venus ∉ Pl')
    (hv : ∀ p ∈ insert venus Pl', Adj R venus p) (hirr : ∀ p ∈ Pl', ¬ R p p) :
    ∀ P : List (List ℕ), (∀ M ∈ P, w venus M = 1) → ∀ C ⊆ Pl',
      recSum (Adj R) w (insert venus C) P = ∑ A ∈ cliques R C, G w A P
  | [], _, C, _ => by
    simp only [recSum, G]
    rw [Finset.sum_ite_eq']
    simp [cliques, IsClique]
  | M :: P, hw, C, hC => by
    have hvC : venus ∉ C := fun h => hvPl (hC h)
    have hw' : ∀ M ∈ P, w venus M = 1 := fun M hM => hw M (List.mem_cons_of_mem _ hM)
    have ih := recSum_eq_sum_cliques venus Pl' hvPl hv hirr P hw'
    rw [recSum, Finset.sum_insert hvC]
    have h1 : (insert venus C).filter (Adj R venus) = insert venus C := by
      apply Finset.filter_true_of_mem
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hv _ (mem_insert_self _ _)
      · exact hv _ (mem_insert_of_mem (hC hx))
    have h2 : ∀ p ∈ C, (insert venus C).filter (Adj R p) = insert venus (C.filter (Adj R p)) := by
      intro p hp
      rw [Finset.filter_insert, if_pos ((adj_symm R _ _).mp (hv p (mem_insert_of_mem (hC hp))))]
    have h3 : ∑ p ∈ C, w p M * recSum (Adj R) w ((insert venus C).filter (Adj R p)) P =
        ∑ p ∈ C, w p M * ∑ A' ∈ cliques R (C.filter (Adj R p)), G w A' P :=
      Finset.sum_congr rfl fun p hp => by rw [h2 p hp, ih _ ((filter_subset _ _).trans hC)]
    rw [h1, hw M (by simp), one_mul, ih C hC, h3]
    simp only [G.eq_2, Finset.sum_add_distrib]
    congr 1
    rw [sum_cliques_erase R C (fun p hp => hirr p (hC hp))
      (fun p A' => w p M * G w A' P)]
    simp only [Finset.mul_sum]

theorem cliques_small (Pl' : Finset V) :
    (cliques R Pl').filter (fun A => A.card ≤ 1) = insert ∅ (Pl'.image fun p => {p}) := by
  ext A
  simp only [mem_filter, cliques, mem_powerset, mem_insert, mem_image]
  constructor
  · rintro ⟨⟨hA, -⟩, hc⟩
    rcases Nat.lt_or_ge A.card 1 with h | h
    · left; exact Finset.card_eq_zero.mp (by omega : A.card = 0)
    · right
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
      exact ⟨p, hA (mem_singleton_self p), rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨⟨empty_subset _, fun p hp => absurd hp (notMem_empty p)⟩, by simp⟩
    · refine ⟨⟨singleton_subset_iff.mpr hp, fun q hq q' hq' hne => ?_⟩, by simp⟩
      rw [mem_singleton] at hq hq'
      exact absurd (hq.trans hq'.symm) hne

theorem sum_cliques_split (Pl' : Finset V) (P : List (List ℕ)) :
    ∑ A ∈ cliques R Pl', G w A P =
      (1 + ∑ p ∈ Pl', (P.map (w p)).sum) +
        ∑ A ∈ (cliques R Pl').filter (fun A => ¬ A.card ≤ 1), G w A P := by
  rw [← Finset.sum_filter_add_sum_filter_not (cliques R Pl') (fun A => A.card ≤ 1),
    cliques_small, Finset.sum_insert (by simp [eq_comm]),
    Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  simp only [G_empty, G_singleton]

/-- The final inequality in a very good structure (Lemma 40). -/
theorem vg_ineq (Pl' : Finset V) (hne : Pl'.Nonempty) (Ps Pb : List (List ℕ))
    (hdom : ∀ M, 3 * Ps.count M ≤ 2 * Pb.count M)
    (hpl : ∀ p ∈ Pl', 2 * (1 + (Ps.map (w p)).sum) ≤ 1 + (Pb.map (w p)).sum) :
    2 * ∑ A ∈ cliques R Pl', G w A Ps ≤ ∑ A ∈ cliques R Pl', G w A Pb := by
  have split := sum_cliques_split R w Pl'
  rw [split Ps, split Pb, mul_add]
  apply Nat.add_le_add
  · have hsum := Finset.sum_le_sum hpl
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have hcard : 1 ≤ Pl'.card := Finset.card_pos.mpr hne
    rw [mul_add] at hsum ⊢
    omega
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A hA
    exact G_dom_two w A (by simp only [mem_filter] at hA; omega) Ps Pb hdom

end VeryGood

section FunSum

variable [Fintype V] (R : V → V → Prop) [DecidableRel R] (w : V → List ℕ → ℕ)

omit [DecidableEq V] in
theorem sum_fin_succ_fun {n : ℕ} (F : (Fin (n + 1) → V) → ℕ) :
    ∑ a, F a = ∑ p : V, ∑ a' : Fin n → V, F (Fin.cons p a') := by
  rw [← (Fin.consEquiv (fun _ => V)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The trip sum as a sum over all assignments of the aliens. -/
def funSum (C : Finset V) (P : List (List ℕ)) : ℕ :=
  ∑ a : Fin P.length → V,
    if (∀ j, a j ∈ C) ∧ (∀ j j', j ≠ j' → R (a j) (a j')) then ∏ j, w (a j) P[j] else 0

theorem funSum_eq_recSum : ∀ (P : List (List ℕ)) (C : Finset V),
    funSum R w C P = recSum (Adj R) w C P
  | [], C => by
    simp only [funSum, recSum]
    show ∑ a : Fin 0 → V, _ = 1
    rw [Fintype.sum_unique]
    simp
  | M :: P, C => by
    rw [recSum]
    simp only [← funSum_eq_recSum P]
    unfold funSum
    rw [show (∑ a : Fin (M :: P).length → V, (if (∀ j, a j ∈ C) ∧
          (∀ j j', j ≠ j' → R (a j) (a j')) then ∏ j, w (a j) (M :: P)[j] else 0)) =
        ∑ a : Fin (P.length + 1) → V, (if (∀ j, a j ∈ C) ∧
          (∀ j j', j ≠ j' → R (a j) (a j')) then ∏ j, w (a j) (M :: P)[j] else 0) from rfl]
    rw [sum_fin_succ_fun]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun p => p ∉ C)) (fun p hp =>
      Finset.sum_eq_zero fun a' _ => if_neg (fun h => (mem_filter.mp hp).2 (by simpa using h.1 0))),
      add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hcond : ((∀ j, (Fin.cons p a' : Fin (P.length + 1) → V) j ∈ C) ∧
          (∀ j j', j ≠ j' → R ((Fin.cons p a' : Fin (P.length + 1) → V) j)
            ((Fin.cons p a' : Fin (P.length + 1) → V) j'))) ↔
        ((∀ j, a' j ∈ C.filter (Adj R p)) ∧ (∀ j j', j ≠ j' → R (a' j) (a' j'))) := by
      have h0 : ∀ j : Fin P.length, ((0 : Fin (P.length + 1)) = j.succ) ↔ False :=
        fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_filter, Adj, ne_eq,
        Fin.succ_ne_zero, not_false_eq_true, forall_const, Fin.succ_inj, h0,
        not_true_eq_false, false_implies, IsEmpty.forall_iff, true_and]
      constructor
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        exact ⟨fun j => ⟨h1 j, h2 j, (h3 j).1⟩, fun j j' hne => (h3 j).2 j' hne⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hp, fun j => (h1 j).1⟩, fun j => (h1 j).2.1,
          fun j => ⟨(h1 j).2.2, fun j' hne => h2 j j' hne⟩⟩
    by_cases hc : (∀ j, a' j ∈ C.filter (Adj R p)) ∧ (∀ j j', j ≠ j' → R (a' j) (a' j'))
    · rw [if_pos (hcond.mpr hc), if_pos hc]
      rw [show (∏ j : Fin (P.length + 1), w ((Fin.cons p a' : Fin (P.length + 1) → V) j)
          (M :: P)[j]) = ∏ j : Fin (P.length + 1), w ((Fin.cons p a' : Fin (P.length + 1) → V) j)
          (M :: P)[(j : ℕ)] from rfl, Fin.prod_univ_succ]
      simp
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]

end FunSum

end CQRed
