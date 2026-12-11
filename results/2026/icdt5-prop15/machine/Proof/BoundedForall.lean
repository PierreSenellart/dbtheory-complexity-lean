import Proof.Arith
import Proof.NTerm

/-!
# Davis's bounded universal quantifier theorem

Diophantine sets are closed under bounded universal quantification
(M. Davis, *Hilbert's tenth problem is unsolvable*, 1973, Section 4). The proof uses the
moduli `1 + k t` (`1 ≤ k ≤ B`, `t = R!`), which are pairwise coprime and have only prime
factors larger than `R`.
-/

open Dioph

namespace H10

/-- The valuation `(index ↦ e, parameters ↦ v, witnesses ↦ y)`. -/
def sigma {α β : Type} (e : ℕ) (v : α → ℕ) (y : β → ℕ) : Option α ⊕ β → ℕ :=
  Sum.elim (Option.elim' e v) y

/-! ### Number-theoretic lemmas -/

theorem apProd_succ (B t : ℕ) : apProd (B + 1) t = apProd B t * (1 + (B + 1) * t) :=
  Finset.prod_range_succ _ _

theorem apProd_eq_one_add (B t : ℕ) : ∃ c, apProd B t = 1 + c * t := by
  induction B with
  | zero => exact ⟨0, by simp [apProd]⟩
  | succ B ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (B + 1) + c * (B + 1) * t, ?_⟩
    rw [apProd_succ, hc]; ring

theorem dvd_apProd {B t k : ℕ} (hk : k < B) : 1 + (k + 1) * t ∣ apProd B t :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hk)

theorem coprime_one_add_mul (c t : ℕ) : Nat.Coprime (1 + c * t) t :=
  (Nat.coprime_add_mul_right_left 1 t c).2 (Nat.coprime_one_left t)

theorem coprime_moduli {R k k' : ℕ} (hk : k < k') (hk' : k' ≤ R) :
    Nat.Coprime (1 + (k + 1) * R.factorial) (1 + (k' + 1) * R.factorial) := by
  rw [add_comm 1, add_comm 1]
  exact Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))

theorem modEq_apProd {a b R : ℕ} : ∀ {B : ℕ}, B ≤ R →
    (∀ k < B, a ≡ b [MOD 1 + (k + 1) * R.factorial]) → a ≡ b [MOD apProd B R.factorial]
  | 0, _, _ => by simp [apProd, Nat.modEq_one]
  | B + 1, hB, h => by
    rw [apProd_succ]
    have hcop : Nat.Coprime (apProd B R.factorial) (1 + (B + 1) * R.factorial) :=
      Nat.Coprime.prod_left fun k hk =>
        coprime_moduli (Finset.mem_range.1 hk) (by omega)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
      ⟨modEq_apProd (by omega) fun k hk => h k (by omega), h B (by omega)⟩

theorem prime_dvd_descFactorial {p n : ℕ} (hp : p.Prime) :
    ∀ k, p ∣ n.descFactorial k → ∃ l < k, n % p = l % p
  | 0, h => absurd (Nat.dvd_one.1 (by simpa using h)) hp.one_lt.ne'
  | k + 1, h => by
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · by_cases hnk : k ≤ n
      · exact ⟨k, by omega, ((Nat.modEq_iff_dvd' hnk).2 h1).symm⟩
      · exact ⟨n, by omega, rfl⟩
    · obtain ⟨l, hl, e⟩ := prime_dvd_descFactorial hp k h1
      exact ⟨l, by omega, e⟩

theorem sub_dvd_descFactorial (n : ℕ) : ∀ k l, l < k → (n - l) ∣ n.descFactorial k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, l, h => by
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact Dvd.dvd.mul_left (sub_dvd_descFactorial n k l h) _
    · exact dvd_mul_right _ _

/-! ### The core equivalence -/

/-- The bound `R` used to choose `t = R!`. -/
def Rb {α β : Type} (P N : NTerm (Option α ⊕ β)) (v : α → ℕ) (B u : ℕ) : ℕ :=
  P.eval (sigma B v fun _ => u) + N.eval (sigma B v fun _ => u) + u + B + 1

theorem bforall_core {α β : Type} (P N : NTerm (Option α ⊕ β)) (L : List β)
    (hL : ∀ j, (Sum.inr j ∈ P.vars ∨ Sum.inr j ∈ N.vars) → j ∈ L) (v : α → ℕ) (B : ℕ) :
    (∀ i < B, ∃ y : β → ℕ, P.eval (sigma i v y) = N.eval (sigma i v y)) ↔
    ∃ u t K M : ℕ, ∃ Y : β → ℕ,
      t = (Rb P N v B u).factorial ∧ M = apProdFormula B t ∧ 1 + K * t = M ∧
      (∀ j ∈ L, M ∣ (Y j).choose (u + 1)) ∧
      P.eval (sigma (K - 1) v Y) ≡ N.eval (sigma (K - 1) v Y) [MOD M] := by
  classical
  constructor
  · intro h
    choose! yy hyy using h
    set u := ∑ i ∈ Finset.range B, ∑ j ∈ L.toFinset, yy i j with hu_def
    have hu : ∀ i < B, ∀ j ∈ L, yy i j ≤ u := by
      intro i hi j hj
      calc yy i j ≤ ∑ j ∈ L.toFinset, yy i j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 hj)
        _ ≤ u := Finset.single_le_sum (f := fun i => ∑ j ∈ L.toFinset, yy i j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    set R := Rb P N v B u with hR
    have hBR : B ≤ R := by simp only [hR, Rb]; omega
    have huR : u + 1 ≤ R := by simp only [hR, Rb]; omega
    set t := R.factorial with ht
    have htpos : 1 ≤ t := Nat.factorial_pos R
    obtain ⟨K, hK⟩ := apProd_eq_one_add B t
    have hpair : (↑(Finset.range B) : Set ℕ).Pairwise
        (Function.onFun Nat.Coprime fun k => 1 + (k + 1) * t) := by
      intro k hk k' hk' hne
      simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact coprime_moduli h (by omega)
      · exact (coprime_moduli h (by omega)).symm
    have hY : ∀ j, ∃ Yj, ∀ k < B, Yj ≡ yy k j [MOD 1 + (k + 1) * t] := fun j =>
      let c := Nat.chineseRemainderOfFinset (fun k => yy k j) (fun k => 1 + (k + 1) * t)
        (Finset.range B) (fun _ _ => by omega) hpair
      ⟨c.1, fun k hk => c.2 k (Finset.mem_range.2 hk)⟩
    choose Y hY using hY
    -- the index `K` is congruent to `k + 1` modulo the `k`-th modulus
    have hKk : ∀ k < B, K - 1 ≡ k [MOD 1 + (k + 1) * t] := by
      intro k hk
      have hdvd := dvd_apProd (t := t) hk
      have h1 : 1 + K * t ≡ 0 [MOD 1 + (k + 1) * t] := Nat.modEq_zero_iff_dvd.2 (hK ▸ hdvd)
      have h2 : 1 + (k + 1) * t ≡ 0 [MOD 1 + (k + 1) * t] := Nat.modEq_zero_iff_dvd.2 dvd_rfl
      have h3 : K * t ≡ (k + 1) * t [MOD 1 + (k + 1) * t] :=
        Nat.ModEq.add_left_cancel' 1 (h1.trans h2.symm)
      have h4 : K ≡ k + 1 [MOD 1 + (k + 1) * t] :=
        Nat.ModEq.cancel_right_of_coprime (coprime_one_add_mul _ _) h3
      have hlt : k + 1 < 1 + (k + 1) * t := by
        have : k + 1 ≤ (k + 1) * t := Nat.le_mul_of_pos_right _ htpos
        omega
      have hKpos : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0] at h4
        have := Nat.ModEq.eq_of_lt_of_lt h4 (by omega) hlt
        omega
      have : K - 1 + 1 ≡ k + 1 [MOD 1 + (k + 1) * t] := by rwa [Nat.sub_add_cancel hKpos]
      exact Nat.ModEq.add_right_cancel' 1 this
    refine ⟨u, t, K, apProd B t, Y, rfl, apProd_eq_formula B t htpos, hK.symm, ?_, ?_⟩
    · intro j hj
      rw [← Nat.modEq_zero_iff_dvd]
      refine modEq_apProd hBR fun k hk => ?_
      rw [Nat.modEq_zero_iff_dvd]
      have hcopf : Nat.Coprime (1 + (k + 1) * t) (u + 1).factorial :=
        Nat.Coprime.coprime_dvd_right (Nat.factorial_dvd_factorial huR) (coprime_one_add_mul _ _)
      apply hcopf.dvd_of_dvd_mul_left
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      by_cases hYle : Y j ≤ u
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; exact dvd_zero _
      · have hyk := hu k hk j hj
        exact ((Nat.modEq_iff_dvd' (by omega)).1 (hY j k hk).symm).trans
          (sub_dvd_descFactorial _ _ _ (by omega))
    · refine modEq_apProd hBR fun k hk => ?_
      have hv : ∀ x, sigma (K - 1) v Y x ≡ sigma k v (yy k) x [MOD 1 + (k + 1) * t] := by
        rintro ((_ | a) | j)
        · exact hKk k hk
        · rfl
        · exact hY j k hk
      calc P.eval (sigma (K - 1) v Y) ≡ P.eval (sigma k v (yy k)) [MOD 1 + (k + 1) * t] :=
            P.eval_modEq _ _ _ fun x _ => hv x
        _ = N.eval (sigma k v (yy k)) := hyy k hk
        _ ≡ N.eval (sigma (K - 1) v Y) [MOD 1 + (k + 1) * t] :=
            (N.eval_modEq _ _ _ fun x _ => hv x).symm
  · rintro ⟨u, t, K, M, Y, ht, hM, hK, hY, hPN⟩ i hi
    set R := Rb P N v B u with hR
    have htpos : 1 ≤ t := ht ▸ Nat.factorial_pos _
    rw [← apProd_eq_formula B t htpos] at hM
    have hmM : 1 + (i + 1) * t ∣ M := hM ▸ dvd_apProd hi
    have hm1 : 1 + (i + 1) * t ≠ 1 := by
      have : 1 ≤ (i + 1) * t := Nat.mul_pos (by omega) htpos
      omega
    set p := (1 + (i + 1) * t).minFac with hp_def
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ 1 + (i + 1) * t := Nat.minFac_dvd _
    have hpM : p ∣ M := hpm.trans hmM
    have hpt : ¬ p ∣ t := by
      intro hpt
      have : p ∣ 1 := (Nat.dvd_add_left (Dvd.dvd.mul_left hpt (i + 1))).1 hpm
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    have hRp : R < p := by
      by_contra hle
      exact hpt (ht ▸ hp.dvd_factorial.2 (by omega))
    have hBR : B < R := by simp only [hR, Rb]; omega
    have hKi : K ≡ i + 1 [MOD p] := by
      have h1 : 1 + K * t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (hK ▸ hpM)
      have h2 : 1 + (i + 1) * t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 hpm
      have h3 : K * t ≡ (i + 1) * t [MOD p] := Nat.ModEq.add_left_cancel' 1 (h1.trans h2.symm)
      exact Nat.ModEq.cancel_right_of_coprime ((hp.coprime_iff_not_dvd).2 hpt) h3
    have hK1 : K - 1 ≡ i [MOD p] := by
      have hKpos : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0] at hKi
        have := Nat.ModEq.eq_of_lt_of_lt hKi (by omega) (by omega)
        omega
      have : K - 1 + 1 ≡ i + 1 [MOD p] := by rwa [Nat.sub_add_cancel hKpos]
      exact Nat.ModEq.add_right_cancel' 1 this
    have hy : ∀ j ∈ L, Y j % p ≤ u := by
      intro j hj
      have h1 : p ∣ (Y j).choose (u + 1) := hpM.trans (hY j hj)
      have h2 : p ∣ (Y j).descFactorial (u + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; exact Dvd.dvd.mul_left h1 _
      obtain ⟨l, hl, hle⟩ := prime_dvd_descFactorial hp _ h2
      have huR : u < R := by simp only [hR, Rb]; omega
      rw [hle, Nat.mod_eq_of_lt (by omega : l < p)]; omega
    refine ⟨fun j => Y j % p, ?_⟩
    have hv : ∀ x, sigma i v (fun j => Y j % p) x ≡ sigma (K - 1) v Y x [MOD p] := by
      rintro ((_ | a) | j)
      · exact hK1.symm
      · rfl
      · exact Nat.mod_modEq (Y j) p
    have hb : ∀ x, (x ∈ P.vars ∨ x ∈ N.vars) →
        sigma i v (fun j => Y j % p) x ≤ sigma B v (fun _ => u) x := by
      rintro ((_ | a) | j) hx
      · exact (show i ≤ B by omega)
      · exact le_rfl
      · exact hy j (hL j hx)
    have hfin : P.eval (sigma i v fun j => Y j % p) ≡ N.eval (sigma i v fun j => Y j % p) [MOD p] :=
      ((P.eval_modEq _ _ _ fun x _ => hv x).trans (Nat.ModEq.of_dvd hpM hPN)).trans
        (N.eval_modEq _ _ _ fun x _ => hv x).symm
    have hbP := P.eval_mono _ _ fun x hx => hb x (Or.inl hx)
    have hbN := N.eval_mono _ _ fun x hx => hb x (Or.inr hx)
    have hRP : P.eval (sigma B v fun _ => u) + N.eval (sigma B v fun _ => u) < R := by
      simp only [hR, Rb]; omega
    exact Nat.ModEq.eq_of_lt_of_lt hfin (by omega) (by omega)

/-! ### Diophantine closure -/

theorem dioph_univ {δ : Type} : Dioph (Set.univ : Set (δ → ℕ)) :=
  Dioph.ext (eq_dioph (const_dioph 0) (const_dioph 0)) fun _ => by simp

theorem list_forall_dioph {δ β : Type} (Q : β → Set (δ → ℕ)) (hQ : ∀ j, Dioph (Q j)) :
    ∀ L : List β, Dioph {z | ∀ j ∈ L, z ∈ Q j}
  | [] => Dioph.ext dioph_univ fun _ => by simp
  | j :: L => Dioph.ext (Dioph.inter (hQ j) (list_forall_dioph Q hQ L)) fun _ => by simp

theorem eval_sigma_dioph {α β δ : Type} (P : NTerm (Option α ⊕ β)) {e : (δ → ℕ) → ℕ}
    (de : DiophFn e) (v : (δ → ℕ) → α → ℕ) (dv : ∀ a, DiophFn fun z => v z a)
    (y : (δ → ℕ) → β → ℕ) (dy : ∀ j, DiophFn fun z => y z j) :
    DiophFn fun z => P.eval (sigma (e z) (v z) (y z)) :=
  P.eval_dioph (fun x z => sigma (e z) (v z) (y z) x) (by
    rintro ((_ | a) | j)
    · exact de
    · exact dv a
    · exact dy j)

/-- **Bounded universal quantification** preserves Diophantine sets. -/
theorem bforall_dioph {α : Type} {S : Set (Option α → ℕ)} (d : Dioph S)
    {b : (α → ℕ) → ℕ} (db : DiophFn b) :
    Dioph {v : α → ℕ | ∀ i < b v, Option.elim' i v ∈ S} := by
  obtain ⟨β, P, N, hS⟩ := exists_nterm_of_dioph d
  let L : List β := (P.vars ++ N.vars).filterMap Sum.getRight?
  have hL : ∀ j, (Sum.inr j ∈ P.vars ∨ Sum.inr j ∈ N.vars) → j ∈ L := by
    intro j hj
    simp only [L, List.mem_filterMap, List.mem_append]
    exact ⟨Sum.inr j, hj, rfl⟩
  -- variables of the new representation
  let V : (α ⊕ (Fin 4 ⊕ β) → ℕ) → α → ℕ := fun z a => z (Sum.inl a)
  let C : Fin 4 → (α ⊕ (Fin 4 ⊕ β) → ℕ) → ℕ := fun i z => z (Sum.inr (Sum.inl i))
  let Y : (α ⊕ (Fin 4 ⊕ β) → ℕ) → β → ℕ := fun z j => z (Sum.inr (Sum.inr j))
  let S' : Set (α ⊕ (Fin 4 ⊕ β) → ℕ) := {z |
    C 1 z = (Rb P N (V z) (b (V z)) (C 0 z)).factorial ∧
    C 3 z = apProdFormula (b (V z)) (C 1 z) ∧ 1 + C 2 z * C 1 z = C 3 z ∧
    (∀ j ∈ L, C 3 z ∣ (Y z j).choose (C 0 z + 1)) ∧
    P.eval (sigma (C 2 z - 1) (V z) (Y z)) ≡ N.eval (sigma (C 2 z - 1) (V z) (Y z)) [MOD C 3 z]}
  have dV : ∀ a, DiophFn fun z => V z a := fun a => proj_dioph _
  have dC : ∀ i, DiophFn (C i) := fun i => proj_dioph _
  have dY : ∀ j, DiophFn fun z => Y z j := fun j => proj_dioph _
  have dB : DiophFn fun z => b (V z) := reindex_diophFn Sum.inl db
  have dR : DiophFn fun z => Rb P N (V z) (b (V z)) (C 0 z) :=
    add_dioph (add_dioph (add_dioph (add_dioph
      (eval_sigma_dioph P dB V dV (fun z _ => C 0 z) fun _ => dC 0)
      (eval_sigma_dioph N dB V dV (fun z _ => C 0 z) fun _ => dC 0)) (dC 0)) dB) (const_dioph 1)
  have dK : DiophFn fun z => C 2 z - 1 := sub_dioph (dC 2) (const_dioph 1)
  have dS' : Dioph S' :=
    Dioph.inter (eq_dioph (dC 1) (factorial_dioph dR)) <|
    Dioph.inter (eq_dioph (dC 3) (apProdFormula_dioph dB (dC 1))) <|
    Dioph.inter (eq_dioph (add_dioph (const_dioph 1) (mul_dioph (dC 2) (dC 1))) (dC 3)) <|
    Dioph.inter (list_forall_dioph (fun j => {z | C 3 z ∣ (Y z j).choose (C 0 z + 1)})
      (fun j => dvd_dioph (dC 3) (choose_dioph (dY j) (add_dioph (dC 0) (const_dioph 1)))) L) <|
    modEq_dioph (eval_sigma_dioph P dK V dV Y dY) (eval_sigma_dioph N dK V dV Y dY) (dC 3)
  refine Dioph.ext (ex_dioph dS') fun v => ?_
  simp only [Set.mem_ofPred_eq]
  rw [show (∀ i < b v, Option.elim' i v ∈ S) ↔
      ∀ i < b v, ∃ y : β → ℕ, P.eval (sigma i v y) = N.eval (sigma i v y) from
    forall₂_congr fun i _ => hS _, bforall_core P N L hL v (b v)]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x (Sum.inl 0), x (Sum.inl 1), x (Sum.inl 2), x (Sum.inl 3), fun j => x (Sum.inr j), h⟩
  · rintro ⟨u, t, K, M, Yw, h⟩
    exact ⟨Sum.elim ![u, t, K, M] Yw, h⟩

end H10
