import Proof.MemArith
import DescriptiveComplexity.OrderWalk

/-!
# Reading a structure, for the membership proof

The database, its active domain, the multiplicities and the answer tuple of the instance
read from a structure, in terms of the relations of the structure; and the running sums
of a certificate compute the multiplicities.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A]

theorem isPosR_iff (y : A) : isPosR (rbOf q A) y = true ↔ Pos q y := rbOf_eq_true _ _

theorem constTuple_iff' {m : ℕ} (x : Fin m → A) :
    ConstTuple (rbOf q A) x ↔ ∀ i, ¬ Pos q (x i) := by
  unfold ConstTuple
  refine forall_congr' fun i => ?_
  rw [← isPosR_iff]
  simp

theorem mem_D (ν : A → ℕ) {α : Fact} :
    α ∈ dbR (rbOf q A) ν ↔
      ∃ (E : EI q) (x : Fin (ar q E.1) → A), (∀ i, ¬ Pos q (x i)) ∧ FactS E x ∧
        factR ν E.1 x = α := by
  rw [mem_dbR]
  constructor
  · rintro ⟨P, hP, x, hc, hf, he⟩
    exact ⟨⟨P, hP⟩, x, (constTuple_iff' x).mp hc, (rbOf_eq_true _ _).mp hf, he⟩
  · rintro ⟨E, x, hc, hf, he⟩
    exact ⟨E.1, E.2, x, (constTuple_iff' x).mpr hc, (rbOf_eq_true _ _).mpr hf, he⟩

theorem mem_dom (ν : A → ℕ) {c : ℕ} :
    c ∈ dom (dbR (rbOf q A) ν) ↔ ∃ y, Dom q y ∧ ν y = c := by
  constructor
  · rintro ⟨f, hf, hcf⟩
    obtain ⟨E, x, hc, hfa, rfl⟩ := (mem_D ν).mp hf
    simp only [factR, List.mem_ofFn] at hcf
    obtain ⟨i, rfl⟩ := hcf
    exact ⟨x i, ⟨E, x, hc, hfa, i, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨E, x, hc, hfa, i, rfl⟩, rfl⟩
    exact ⟨factR ν E.1 x, (mem_D ν).mpr ⟨E, x, hc, hfa, rfl⟩,
      by simp only [factR, List.mem_ofFn]; exact ⟨i, rfl⟩⟩

theorem Dom.not_pos {y : A} (h : Dom q y) : ¬ Pos q y := by
  obtain ⟨E, x, hc, -, i, rfl⟩ := h
  exact hc i

theorem rankR_eq (p : A) :
    rankR (rbOf q A) p = ({y | Pos q y ∧ LeS q y p ∧ y ≠ p} : Set A).ncard := by
  unfold rankR
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, isPosR_iff,
    rbOf_eq_true]
  rfl

open Classical in
theorem multR_eq' (E : EI q) (x : Fin (ar q E.1) → A) :
    multR (rbOf q A) E.1 E.2 x =
      ∑ p ∈ Finset.univ.filter (fun p => Pos q p ∧ MultS E x p), 2 ^ rankR (rbOf q A) p := by
  unfold multR
  congr 1

theorem tupR_eq (ν : A → ℕ) (j : Fin (ar q q.query.answerPred)) (t : A)
    (ht : ¬ Pos q t ∧ TupS j t) (huniq : ∀ y, ¬ Pos q y → TupS j y → y = t) :
    tupR (rbOf q A) ν j = some (ν t) := by
  unfold tupR
  have hs : (Finset.univ.filter fun y : A => isPosR (rbOf q A) y = false ∧
      rbOf q A (relTup q j) ![y] = true) = {t} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have h1 : isPosR (rbOf q A) y = false ↔ ¬ Pos q y := by rw [← isPosR_iff]; simp
    rw [h1, rbOf_eq_true]
    constructor
    · rintro ⟨h2, h3⟩
      exact huniq y h2 h3
    · rintro rfl
      exact ht
  simp only [hs, Finset.card_singleton, if_true, Finset.sum_singleton]

theorem tuple_eq (ν : A → ℕ) (t : Fin (ar q q.query.answerPred) → A)
    (ht : ∀ j, ¬ Pos q (t j) ∧ TupS j (t j))
    (huniq : ∀ j y, ¬ Pos q y → TupS j y → y = t j) :
    (readG (rbOf q A) ν).tuple = List.ofFn (fun j => ν (t j)) := by
  change (List.ofFn (tupR (rbOf q A) ν)).filterMap id = _
  have : List.ofFn (tupR (rbOf q A) ν) = (List.ofFn fun j => ν (t j)).map some := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact tupR_eq ν j (t j) (ht j) (huniq j)
  rw [this, List.filterMap_map]
  simp

/-! ## Bijections and cardinalities -/

theorem ncard_eq_of_rel {K S : A → Prop} {F : A → A → Prop}
    (h1 : ∀ y y', F y y' → K y ∧ S y') (h2 : ∀ y, K y → ∃ y', F y y')
    (h3 : ∀ y', S y' → ∃ y, F y y') (h4 : ∀ y y1 y2, F y y1 → F y y2 → y1 = y2)
    (h5 : ∀ y1 y2 y', F y1 y' → F y2 y' → y1 = y2) :
    ({y | K y} : Set A).ncard = ({y | S y} : Set A).ncard := by
  classical
  refine Set.ncard_congr (fun y hy => Classical.choose (h2 y hy)) (fun y hy => ?_)
    (fun a b ha hb he => ?_) (fun y' hy' => ?_)
  · exact (h1 _ _ (Classical.choose_spec (h2 y hy))).2
  · exact h5 a b _ (Classical.choose_spec (h2 a ha)) (he ▸ Classical.choose_spec (h2 b hb))
  · obtain ⟨y, hy⟩ := h3 y' hy'
    have hK := (h1 y y' hy).1
    exact ⟨y, hK, h4 y _ _ (Classical.choose_spec (h2 y hK)) hy⟩

/-! ## The running sums compute the multiplicities -/

section Acc

variable [Nonempty A] {ρ : (blk q).Assignment A} (hc : Cert ρ)
include hc

omit hc in
open Classical in
theorem num_addB' (hlin : IsLinOrd (GOrd ρ)) (hrkEx : ∀ p : A, Pos q p → ∃ b, GRk ρ p b)
    (hrkUniq : ∀ p b b' : A, GRk ρ p b → GRk ρ p b' → b = b')
    (hrkBij : ∀ p b : A, GRk ρ p b → BijOK ρ p b) (E : EI q) (x : Fin (ar q E.1) → A) (p : A) :
    num (GOrd ρ) (AddB ρ E x p) =
      if Pos q p ∧ MultS E x p then 2 ^ rankR (rbOf q A) p else 0 := by
  by_cases hpm : Pos q p ∧ MultS E x p
  · rw [if_pos hpm]
    obtain ⟨b, hb⟩ := hrkEx p hpm.1
    rw [num_congr (s' := fun w => isMinO (GOrd ρ) w.1 ∧ w.2 = b) (fun w => by
      unfold AddB
      constructor
      · rintro ⟨-, -, h1, h2⟩
        exact ⟨h1, hrkUniq p _ _ h2 hb⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨hpm.1, hpm.2, h1, hb⟩), num_rank hlin, rankR_eq]
    obtain ⟨k1, k2, k3, k4, k5⟩ := hrkBij p b hb
    rw [ncard_eq_of_rel (F := GBij ρ p) (K := fun y => Pos q y ∧ LeS q y p ∧ y ≠ p)
      (S := fun y => GOrd ρ y b ∧ y ≠ b) k1 (fun y hy => k2 y hy.1 hy.2.1 hy.2.2)
      (fun y hy => k3 y hy.1 hy.2) k4 k5]
  · rw [if_neg hpm, num_congr (s' := fun _ => False) (fun w => by
      unfold AddB
      simp only [iff_false, not_and]
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hpm)]
    simp [num]

open Classical in
theorem num_addB (E : EI q) (x : Fin (ar q E.1) → A) (p : A) :
    num (GOrd ρ) (AddB ρ E x p) =
      if Pos q p ∧ MultS E x p then 2 ^ rankR (rbOf q A) p else 0 :=
  num_addB' hc.lin hc.rkEx hc.rkUniq hc.rkBij E x p

open Classical in
theorem num_acc (E : EI q) (x : Fin (ar q E.1) → A) :
    ∀ p, num (GOrd ρ) (GAcc ρ E x p) =
      ∑ p' ∈ Finset.univ.filter (fun p' => GOrd ρ p' p),
        (if Pos q p' ∧ MultS E x p' then 2 ^ rankR (rbOf q A) p' else 0) := by
  letI := hc.lin.toLinearOrder
  have hle : ∀ a b : A, a ≤ b ↔ GOrd ρ a b := fun _ _ => Iff.rfl
  intro p
  induction p using order_induction with
  | hmin z hz =>
    rw [num_congr (fun w => hc.accBase E x z (fun y => (hle _ _).mp (hz y)) w), num_addB hc]
    have : (Finset.univ.filter fun p' => GOrd ρ p' z) = {z} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm h (hz y), fun h => h ▸ hc.lin.1 z⟩
    rw [this, Finset.sum_singleton]
  | hstep w z hwz hnb ih =>
    have hsucc : succO (GOrd ρ) w z := by
      refine ⟨hwz.le, hwz.ne, fun y h1 h2 => ?_⟩
      by_contra hne
      push Not at hne
      exact hnb y ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩
    rw [num_ripple hc.lin (hc.accStep E x w z hsucc), ih, num_addB hc]
    have : (Finset.univ.filter fun p' => GOrd ρ p' z) =
        insert z (Finset.univ.filter fun p' => GOrd ρ p' w) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change y ≤ z ↔ y = z ∨ y ≤ w
      constructor
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · exact Or.inl h
        · right
          by_contra hcon
          exact hnb y ⟨lt_of_not_ge hcon, h⟩
      · rintro (rfl | h)
        · exact hc.lin.1 _
        · exact h.trans hwz.le
    have hz : z ∉ (Finset.univ.filter fun p' => GOrd ρ p' w) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (h : z ≤ w) (not_le.mpr hwz)
    rw [this, Finset.sum_insert hz]
    exact Nat.add_comm _ _

theorem acc_eq_multR (E : EI q) (x : Fin (ar q E.1) → A) (p : A) (hp : isMaxO (GOrd ρ) p) :
    num (GOrd ρ) (GAcc ρ E x p) = multR (rbOf q A) E.1 E.2 x := by
  classical
  have : (Finset.univ.filter fun p' => GOrd ρ p' p) = Finset.univ := by
    ext y
    simp [hp y]
  rw [num_acc hc, multR_eq', this, Finset.sum_filter]

end Acc

end ProofDC.Mem
