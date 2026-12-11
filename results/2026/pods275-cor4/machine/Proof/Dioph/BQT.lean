import Mathlib
import Proof.Dioph.Fns
import Proof.Dioph.PolyLemmas

/-!
# The bounded quantifier theorem

If `S ⊆ ℕ^(1+α)` is Diophantine and `X` is a Diophantine function, then
`{v | ∀ y < X v, (y, v) ∈ S}` is Diophantine (Davis, *Hilbert's tenth problem is
unsolvable*, 1973, Section 4; here following the proof via `∏ (1 + k·Q!)`).
-/

open Dioph Function Finset

namespace DPRM

local infixr:67 " ::ₒ " => Option.elim'
local infixr:65 " ⊗ " => Sum.elim

theorem prime_dvd_descFactorial {p a : ℕ} (hp : p.Prime) :
    ∀ k, p ∣ a.descFactorial k → ∃ j < k, a ≡ j [MOD p]
  | 0, h => by
    simp only [Nat.descFactorial_zero, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | k + 1, h => by
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · by_cases hk : k ≤ a
      · exact ⟨k, by omega, ((Nat.modEq_iff_dvd' hk).mpr h1).symm⟩
      · exact ⟨a, by omega, rfl⟩
    · obtain ⟨j, hj, hj'⟩ := prime_dvd_descFactorial hp k h1
      exact ⟨j, by omega, hj'⟩

theorem sub_dvd_descFactorial (a j k : ℕ) (hj : j < k) : (a - j) ∣ a.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  exact Finset.dvd_prod_of_mem _ (by simpa using hj)

theorem prodF_succ (T X : ℕ) : prodF T (X + 1) = prodF T X * (1 + (X + 1) * T) := by
  simp [prodF, Finset.prod_range_succ]

theorem prodF_form (T : ℕ) : ∀ X, ∃ k, prodF T X = 1 + k * T ∧ (0 < X → 0 < k)
  | 0 => ⟨0, by simp [prodF], by simp⟩
  | X + 1 => by
    obtain ⟨k, hk, -⟩ := prodF_form T X
    refine ⟨k + (X + 1) + k * (X + 1) * T, ?_, fun _ => by omega⟩
    rw [prodF_succ, hk]; ring

theorem coprime_of_dvd_one_add {m T u : ℕ} (h : m ∣ 1 + (u + 1) * T) : Nat.Coprime T m := by
  have : Nat.Coprime T (1 + (u + 1) * T) := by
    rw [Nat.Coprime, show 1 + (u + 1) * T = T * (u + 1) + 1 by ring, Nat.gcd_comm,
      Nat.gcd_mul_left_add_left]
    simp
  exact Nat.Coprime.coprime_dvd_right h this

theorem modEq_of_dvd_one_add {m T u u' : ℕ} (hc : Nat.Coprime T m)
    (h1 : m ∣ 1 + (u + 1) * T) (h2 : m ∣ 1 + (u' + 1) * T) : u ≡ u' [MOD m] := by
  have e1 : 1 + (u + 1) * T ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr h1
  have e2 : 1 + (u' + 1) * T ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr h2
  have e : 1 + (u + 1) * T ≡ 1 + (u' + 1) * T [MOD m] := e1.trans e2.symm
  have e' := Nat.ModEq.add_left_cancel' 1 e
  have e'' : u + 1 ≡ u' + 1 [MOD m] :=
    Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hc) e'
  exact Nat.ModEq.add_right_cancel' 1 e''

theorem prod_dvd_of_pairwise_coprime (m : ℕ → ℕ) (z : ℕ) :
    ∀ X, (∀ y < X, ∀ y' < X, y ≠ y' → Nat.Coprime (m y) (m y')) → (∀ y < X, m y ∣ z) →
      (∏ y ∈ range X, m y) ∣ z
  | 0, _, _ => by simp
  | X + 1, hc, hd => by
    rw [Finset.prod_range_succ]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_left
      intro i hi
      simp only [mem_range] at hi
      exact hc i (by omega) X (by omega) (by omega)
    · exact prod_dvd_of_pairwise_coprime m z X (fun y hy y' hy' => hc y (by omega) y' (by omega))
        (fun y hy => hd y (by omega))
    · exact hd X (by omega)

/-- The arithmetic core of the bounded quantifier theorem. -/
theorem bqt_core {n : ℕ} (P : ℕ → (Fin n → ℕ) → ℤ)
    (hcong : ∀ (m : ℕ) (y y' : ℕ) (t t' : Fin n → ℕ), y ≡ y' [MOD m] →
      (∀ i, t i ≡ t' i [MOD m]) → P y t ≡ P y' t' [ZMOD m])
    (X Y Q : ℕ) (hQX : X < Q) (hQY : Y < Q)
    (hQ : ∀ y < X, ∀ t : Fin n → ℕ, (∀ i, t i ≤ Y) → (P y t).natAbs < Q) :
    (∀ y < X, ∃ t : Fin n → ℕ, (∀ i, t i ≤ Y) ∧ P y t = 0) ↔
    (X = 0 ∨ ∃ (c : ℕ) (a : Fin n → ℕ), 1 + (c + 1) * Q.factorial = prodF Q.factorial X ∧
      (1 + (c + 1) * Q.factorial) ∣ (P c a).natAbs ∧
      ∀ i, (1 + (c + 1) * Q.factorial) ∣ (a i).descFactorial (Y + 1)) := by
  set T := Q.factorial with hTdef
  have hT : 0 < T := Nat.factorial_pos Q
  have hQT : Q ≤ T := Nat.self_le_factorial Q
  -- primes dividing `1 + (u+1) T` are larger than `Q`
  have hbig : ∀ (k u : ℕ), k.Prime → k ∣ 1 + (u + 1) * T → Q < k := by
    intro k u hk hdvd
    by_contra hle
    replace hle := not_lt.mp hle
    have hkT : k ∣ T := Nat.dvd_factorial hk.pos hle
    have : k ∣ 1 := by
      have h2 : k ∣ (u + 1) * T := dvd_mul_of_dvd_right hkT _
      exact (Nat.dvd_add_right h2).mp (by rwa [add_comm] at hdvd)
    exact hk.one_lt.ne' (Nat.dvd_one.mp this)
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos X with hX | hX
    · exact Or.inl hX
    right
    have h' : ∀ y, ∃ t : Fin n → ℕ, y < X → (∀ i, t i ≤ Y) ∧ P y t = 0 := by
      intro y
      by_cases hy : y < X
      · obtain ⟨t, ht⟩ := h y hy; exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hy⟩
    choose t ht using h'
    set m : ℕ → ℕ := fun y => 1 + (y + 1) * T with hm
    have hm0 : ∀ y, m y ≠ 0 := fun y => by simp [hm]
    have hmQ : ∀ y, Q < m y := fun y => by
      have : T ≤ (y + 1) * T := Nat.le_mul_of_pos_left _ (by omega)
      simp only [hm]; omega
    have hcop : ∀ y < X, ∀ y' < X, y ≠ y' → Nat.Coprime (m y) (m y') := by
      intro y hy y' hy' hne
      apply Nat.coprime_of_dvd
      intro k hk h1 h2
      have hc : Nat.Coprime T k := coprime_of_dvd_one_add h1
      have hmod := modEq_of_dvd_one_add hc h1 h2
      have hkQ := hbig k y hk h1
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := (Nat.modEq_iff_dvd' hlt.le).mp hmod
        have := Nat.le_of_dvd (by omega) this
        omega
      · have := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
        have := Nat.le_of_dvd (by omega) this
        omega
    have hpair : Set.Pairwise (↑(range X) : Set ℕ) (Nat.Coprime on m) := by
      intro y hy y' hy' hne
      simp only [coe_range, Set.mem_Iio] at hy hy'
      exact hcop y hy y' hy' hne
    let a : Fin n → ℕ := fun i =>
      (Nat.chineseRemainderOfFinset (fun y => t y i) m (range X) (fun y _ => hm0 y) hpair).val
    have ha : ∀ i, ∀ y < X, a i ≡ t y i [MOD m y] := fun i y hy =>
      (Nat.chineseRemainderOfFinset (fun y => t y i) m (range X) (fun y _ => hm0 y)
        hpair).prop y (by simpa using hy)
    obtain ⟨k, hk, hkpos⟩ := prodF_form T X
    have hk1 := hkpos hX
    refine ⟨k - 1, a, ?_, ?_, ?_⟩
    · rw [hk, show k - 1 + 1 = k by omega]
    · have hM : 1 + (k - 1 + 1) * T = ∏ y ∈ range X, m y := by
        rw [show k - 1 + 1 = k by omega, ← hk]; rfl
      rw [hM]
      apply prod_dvd_of_pairwise_coprime m _ X hcop
      intro y hy
      have hdvd : m y ∣ 1 + (k - 1 + 1) * T := by
        rw [hM]; exact Finset.dvd_prod_of_mem _ (by simpa using hy)
      have hc : Nat.Coprime T (m y) := coprime_of_dvd_one_add (dvd_refl _)
      have hcy : k - 1 ≡ y [MOD m y] := modEq_of_dvd_one_add hc hdvd (dvd_refl _)
      have hP := hcong (m y) (k - 1) y a (t y) hcy (fun i => ha i y hy)
      rw [(ht y hy).2] at hP
      have : ((m y : ℕ) : ℤ) ∣ P (k - 1) a := Int.ModEq.dvd hP.symm |>.trans (by simp)
      exact Int.natCast_dvd.mp this
    · intro i
      have hM : 1 + (k - 1 + 1) * T = ∏ y ∈ range X, m y := by
        rw [show k - 1 + 1 = k by omega, ← hk]; rfl
      rw [hM]
      apply prod_dvd_of_pairwise_coprime m _ X hcop
      intro y hy
      have hty : t y i ≤ Y := (ht y hy).1 i
      have hmod := ha i y hy
      have hle : t y i ≤ a i := by
        have h1 : a i % m y = t y i := by
          rw [hmod]; exact Nat.mod_eq_of_lt (by have := hmQ y; omega)
        rw [← h1]; exact Nat.mod_le _ _
      have h1 : m y ∣ a i - t y i := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      exact h1.trans (sub_dvd_descFactorial _ _ _ (by omega))
  · rintro (hX | ⟨c, a, hM, hP, hD⟩) y hy
    · omega
    set m := 1 + (y + 1) * T with hm
    have hmM : m ∣ 1 + (c + 1) * T := by
      rw [hM]; exact Finset.dvd_prod_of_mem _ (by simpa using hy)
    have hm1 : m ≠ 1 := by
      have : 0 < (y + 1) * T := by positivity
      omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpM : p ∣ 1 + (c + 1) * T := hpm.trans hmM
    have hpQ : Q < p := hbig p y hp hpm
    have hcT : Nat.Coprime T p := coprime_of_dvd_one_add hpm
    have hcy : c ≡ y [MOD p] := modEq_of_dvd_one_add hcT hpM hpm
    have hti : ∀ i, ∃ j < Y + 1, a i ≡ j [MOD p] := fun i =>
      prime_dvd_descFactorial hp _ (hpM.trans (hD i))
    choose t ht using hti
    refine ⟨t, fun i => by have := (ht i).1; omega, ?_⟩
    have hcong' := hcong p c y a t hcy (fun i => (ht i).2)
    have hpP : (p : ℤ) ∣ P c a := Int.natCast_dvd.mpr (hpM.trans hP)
    have hpP' : (p : ℤ) ∣ P y t := by
      have := Int.ModEq.dvd hcong'
      have h2 : P y t = (P y t - P c a) + P c a := by ring
      rw [h2]; exact dvd_add this hpP
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hpP'
    have := hQ y hy t (fun i => by have := (ht i).1; omega)
    simp only [Int.natAbs_natCast]
    omega

theorem exists_bound {n X : ℕ} (R : ℕ → (Fin n → ℕ) → Prop) :
    (∀ y < X, ∃ t, R y t) ↔ ∃ Y, ∀ y < X, ∃ t : Fin n → ℕ, (∀ i, t i ≤ Y) ∧ R y t := by
  constructor
  · intro h
    have h' : ∀ y, ∃ t : Fin n → ℕ, y < X → R y t := by
      intro y
      by_cases hy : y < X
      · obtain ⟨t, ht⟩ := h y hy; exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hy⟩
    choose t ht using h'
    refine ⟨∑ y ∈ range X, ∑ i, t y i, fun y hy => ⟨t y, fun i => ?_, ht y hy⟩⟩
    calc t y i ≤ ∑ i, t y i := Finset.single_le_sum (f := t y) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      _ ≤ ∑ y ∈ range X, ∑ i, t y i :=
          Finset.single_le_sum (f := fun y => ∑ i, t y i) (fun _ _ => Nat.zero_le _)
            (by simpa using hy)
  · rintro ⟨Y, h⟩ y hy
    obtain ⟨t, -, ht⟩ := h y hy
    exact ⟨t, ht⟩

theorem dioph_forall_fin {β : Type} : ∀ (n : ℕ) (A : Fin n → Set (β → ℕ)),
    (∀ i, Dioph (A i)) → Dioph {u | ∀ i, u ∈ A i}
  | 0, A, _ => Dioph.of_no_dummies _ (0 : Poly β) fun u => by simp
  | n + 1, A, h => Dioph.ext ((h 0).inter (dioph_forall_fin n (fun i => A i.succ) fun i => h _))
      fun u => by simp [Fin.forall_fin_succ]

theorem sum_proj_dioph {β : Type} : ∀ (l : List β), DiophFn fun u : β → ℕ => (l.map u).sum
  | [] => DiophFn.congr (const_dioph 0) fun u => by simp
  | b :: l => DiophFn.congr (add_dioph (proj_dioph b) (sum_proj_dioph l)) fun u => by simp

/-- **Bounded quantifier theorem.** -/
theorem bqt {α : Type} {S : Set (Option α → ℕ)} (d : Dioph S) {X : (α → ℕ) → ℕ}
    (dX : DiophFn X) : Dioph {v | ∀ y < X v, (y ::ₒ v) ∈ S} := by
  classical
  obtain ⟨n, p, hp⟩ := dioph_fin_dummies d
  obtain ⟨L, C, e, -, hL2⟩ := poly_support_bound p
  set La : List α := L.filterMap (Sum.elim (fun o => o) (fun _ => none)) with hLa
  have memLa : ∀ a, Sum.inl (some a) ∈ L → a ∈ La := by
    intro a ha
    rw [hLa, List.mem_filterMap]
    exact ⟨Sum.inl (some a), ha, rfl⟩
  -- the bound Q
  let Qf : ℕ → ℕ → ℕ → ℕ := fun X Y s => C * (1 + L.length * (X + Y + s)) ^ e + X + Y + 1
  have hQbound : ∀ (v : α → ℕ) (Y y : ℕ) (t : Fin n → ℕ), y < X v → (∀ i, t i ≤ Y) →
      (p ((y ::ₒ v) ⊗ t)).natAbs < Qf (X v) Y (La.map v).sum := by
    intro v Y y t hy ht
    have hx : ∀ i ∈ L, ((y ::ₒ v) ⊗ t) i ≤ X v + Y + (La.map v).sum := by
      intro i hi
      rcases i with (_ | a) | j
      · simp only [Sum.elim_inl, Option.elim']; omega
      · simp only [Sum.elim_inl, Option.elim']
        have : v a ≤ (La.map v).sum := List.le_sum_of_mem (List.mem_map_of_mem (memLa a hi))
        omega
      · simp only [Sum.elim_inr]; have := ht j; omega
    have hs : (L.map ((y ::ₒ v) ⊗ t)).sum ≤ L.length * (X v + Y + (La.map v).sum) := by
      have := List.sum_le_length_nsmul (L.map ((y ::ₒ v) ⊗ t)) (X v + Y + (La.map v).sum)
        (by intro x hx'; rw [List.mem_map] at hx'; obtain ⟨i, hi, rfl⟩ := hx'; exact hx i hi)
      simpa using this
    have := hL2 ((y ::ₒ v) ⊗ t)
    calc (p ((y ::ₒ v) ⊗ t)).natAbs ≤ C * (1 + (L.map ((y ::ₒ v) ⊗ t)).sum) ^ e := this
      _ ≤ C * (1 + L.length * (X v + Y + (La.map v).sum)) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < Qf (X v) Y (La.map v).sum := by simp only [Qf]; omega
  -- the Diophantine set with the extra variables `Y`, `c` and `a`
  let g : Option α ⊕ Fin n → α ⊕ (Fin 2 ⊕ Fin n) :=
    Sum.elim (fun o => Option.elim' (Sum.inr (Sum.inl 1)) Sum.inl o) (fun i => Sum.inr (Sum.inr i))
  let S' : Set (α ⊕ (Fin 2 ⊕ Fin n) → ℕ) := {u |
    X (u ∘ Sum.inl) = 0 ∨
    ((1 + (u (Sum.inr (Sum.inl 1)) + 1) *
        (Qf (X (u ∘ Sum.inl)) (u (Sum.inr (Sum.inl 0))) ((La.map (u ∘ Sum.inl)).sum)).factorial =
      prodF (Qf (X (u ∘ Sum.inl)) (u (Sum.inr (Sum.inl 0)))
        ((La.map (u ∘ Sum.inl)).sum)).factorial (X (u ∘ Sum.inl))) ∧
    ((1 + (u (Sum.inr (Sum.inl 1)) + 1) *
        (Qf (X (u ∘ Sum.inl)) (u (Sum.inr (Sum.inl 0))) ((La.map (u ∘ Sum.inl)).sum)).factorial) ∣
      ((p.map g) u).natAbs) ∧
    ∀ i : Fin n, (1 + (u (Sum.inr (Sum.inl 1)) + 1) *
        (Qf (X (u ∘ Sum.inl)) (u (Sum.inr (Sum.inl 0))) ((La.map (u ∘ Sum.inl)).sum)).factorial) ∣
      (u (Sum.inr (Sum.inr i))).descFactorial (u (Sum.inr (Sum.inl 0)) + 1))}
  have dS' : Dioph S' := by
    have dXu : DiophFn fun u : α ⊕ (Fin 2 ⊕ Fin n) → ℕ => X (u ∘ Sum.inl) :=
      reindex_diophFn Sum.inl dX
    have dY := proj_dioph (α := α ⊕ (Fin 2 ⊕ Fin n)) (Sum.inr (Sum.inl 0))
    have dc := proj_dioph (α := α ⊕ (Fin 2 ⊕ Fin n)) (Sum.inr (Sum.inl 1))
    have ds : DiophFn fun u : α ⊕ (Fin 2 ⊕ Fin n) → ℕ => (La.map (u ∘ Sum.inl)).sum :=
      DiophFn.congr (sum_proj_dioph (La.map Sum.inl)) fun u => by simp [Function.comp_def]
    have dQ : DiophFn fun u : α ⊕ (Fin 2 ⊕ Fin n) → ℕ =>
        Qf (X (u ∘ Sum.inl)) (u (Sum.inr (Sum.inl 0))) ((La.map (u ∘ Sum.inl)).sum) :=
      add_dioph (add_dioph (add_dioph (mul_dioph (const_dioph C) (pow_dioph
        (add_dioph (const_dioph 1) (mul_dioph (const_dioph L.length)
          (add_dioph (add_dioph dXu dY) ds))) (const_dioph e))) dXu) dY) (const_dioph 1)
    have dT := factorial_dioph dQ
    have dM := add_dioph (const_dioph 1) (mul_dioph (add_dioph dc (const_dioph 1)) dT)
    refine Dioph.ext (Dioph.union (eq_dioph dXu (const_dioph 0))
      (Dioph.inter (eq_dioph dM (prodF_dioph dT dXu))
        (Dioph.inter (dvd_dioph dM (abs_poly_dioph (p.map g)))
          (dioph_forall_fin n _ fun i => dvd_dioph dM
            (descFactorial_dioph (proj_dioph (Sum.inr (Sum.inr i)))
              (add_dioph dY (const_dioph 1))))))) fun u => Iff.rfl
  refine Dioph.ext (ex_dioph dS') fun v => ?_
  show (∃ w, (v ⊗ w) ∈ S') ↔ ∀ y < X v, (y ::ₒ v) ∈ S
  have hv : (v ⊗ (fun _ => 0 : Fin 2 ⊕ Fin n → ℕ)) ∘ Sum.inl = v := rfl
  have hmem : ∀ y, (y ::ₒ v) ∈ S ↔ ∃ t, p ((y ::ₒ v) ⊗ t) = 0 := fun y => hp _
  have hcong : ∀ (m : ℕ) (y y' : ℕ) (t t' : Fin n → ℕ), y ≡ y' [MOD m] →
      (∀ i, t i ≡ t' i [MOD m]) → p ((y ::ₒ v) ⊗ t) ≡ p ((y' ::ₒ v) ⊗ t') [ZMOD m] := by
    intro m y y' t t' hy ht
    apply poly_modEq
    rintro ((_ | a) | j)
    · exact hy
    · rfl
    · exact ht j
  rw [show (∀ y < X v, (y ::ₒ v) ∈ S) ↔ ∀ y < X v, ∃ t, p ((y ::ₒ v) ⊗ t) = 0 from
    forall₂_congr fun y _ => hmem y]
  rw [exists_bound (fun y t => p ((y ::ₒ v) ⊗ t) = 0)]
  have hgv : ∀ (w : Fin 2 ⊕ Fin n → ℕ), (p.map g) (v ⊗ w) =
      p ((w (Sum.inl 1) ::ₒ v) ⊗ (fun i => w (Sum.inr i))) := by
    intro w
    rw [Poly.map_apply]
    congr 1
    funext i
    rcases i with (_ | a) | j <;> rfl
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w (Sum.inl 0), ?_⟩
    rw [bqt_core (fun y t => p ((y ::ₒ v) ⊗ t)) hcong (X v) (w (Sum.inl 0))
      (Qf (X v) (w (Sum.inl 0)) (La.map v).sum) (by simp only [Qf]; omega)
      (by simp only [Qf]; omega) (fun y hy t ht => hQbound v _ y t hy ht)]
    rcases hw with hw | ⟨h1, h2, h3⟩
    · exact Or.inl hw
    · refine Or.inr ⟨w (Sum.inl 1), fun i => w (Sum.inr i), h1, ?_, h3⟩
      have := hgv w
      change _ ∣ ((p.map g) (v ⊗ w)).natAbs at h2
      rw [this] at h2
      exact h2
  · rintro ⟨Y, hY⟩
    rw [bqt_core (fun y t => p ((y ::ₒ v) ⊗ t)) hcong (X v) Y
      (Qf (X v) Y (La.map v).sum) (by simp only [Qf]; omega)
      (by simp only [Qf]; omega) (fun y hy t ht => hQbound v _ y t hy ht)] at hY
    rcases hY with hY | ⟨c, a, h1, h2, h3⟩
    · exact ⟨fun _ => 0, Or.inl hY⟩
    · refine ⟨Sum.elim ![Y, c] a, Or.inr ⟨h1, ?_, h3⟩⟩
      have := hgv (Sum.elim ![Y, c] a)
      show _ ∣ ((p.map g) (v ⊗ Sum.elim ![Y, c] a)).natAbs
      rw [this]
      exact h2

end DPRM
