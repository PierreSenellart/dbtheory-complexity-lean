import Proof.Inst
import Proof.Comb

/-!
# The number of weight vectors hitting every support

Modulo `2 ^ t`, the number of `u ∈ {0,1}^m` hitting every support of `supps φ` is the number of
satisfying assignments of `φ`, which is less than `2 ^ t`.
-/

namespace Thm12

open Cslib.Logic.PL Cslib.Complexity

variable (φ : CNF ℕ)

/-- The value of a literal under the pair assignment `x`. -/
def litVal (x : Fin (nv φ) → Fin 2 → Bool) (l : Literal ℕ) : Bool :=
  if h : (vs φ).idxOf l.1 < nv φ then x ⟨_, h⟩ (if l.2 then 0 else 1) else false

/-- The clauses of `φ` hold under the pair assignment `x`. -/
def Acl (x : Fin (nv φ) → Fin 2 → Bool) : Prop := ∀ C ∈ φ, ∃ l ∈ C, litVal φ x l = true

/-- Every pair has a true literal. -/
def Apair (x : Fin (nv φ) → Fin 2 → Bool) : Prop := ∀ j, (x j 0 || x j 1) = true

instance : DecidablePred (Acl φ) := by intro x; unfold Acl; infer_instance
instance : DecidablePred (Apair φ) := by intro x; unfold Apair; infer_instance

/-- The decomposition of the columns of `φ`. -/
def Eφ : (Fin (mcols φ) → Bool) ≃ (Fin (nv φ) → Fin 2 → Bool) × (Fin (nv φ) → Fin (tt φ) → Bool) :=
  E (nv φ) (tt φ)

variable {φ}

theorem colP_lt' (j : Fin (nv φ)) (b : Fin 2) : b.val + 2 * j.val < mcols φ := colP_lt j b

theorem colY_lt' (j : Fin (nv φ)) (s : Fin (tt φ)) :
    nv φ * 2 + (s.val + tt φ * j.val) < mcols φ := colY_lt j s

theorem Eφ_fst (u : Fin (mcols φ) → Bool) (j : Fin (nv φ)) (b : Fin 2) :
    (Eφ φ u).1 j b = u ⟨b.val + 2 * j.val, colP_lt' j b⟩ := rfl

theorem Eφ_snd (u : Fin (mcols φ) → Bool) (j : Fin (nv φ)) (s : Fin (tt φ)) :
    (Eφ φ u).2 j s = u ⟨nv φ * 2 + (s.val + tt φ * j.val), colY_lt' j s⟩ := rfl

theorem mem_vars_of_mem {C : Clause ℕ} {l : Literal ℕ} (hC : C ∈ φ) (hl : l ∈ C) :
    l.1 ∈ φ.vars := by
  unfold CNF.vars
  exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨C, hC, hl⟩, rfl⟩

theorem idxOf_lt {v : ℕ} (hv : v ∈ φ.vars) : (vs φ).idxOf v < nv φ :=
  List.idxOf_lt_length_iff.2 (CNF.mem_distinctVars.2 hv)

theorem hits_iff (m : ℕ) (u : Fin m → Bool) (S : List ℕ) :
    Hits m u S ↔ ∃ c ∈ S, ∃ h : c < m, u ⟨c, h⟩ = true := by
  unfold Hits
  constructor
  · rintro ⟨j, hj, hu⟩
    exact ⟨j.val, hj, j.2, hu⟩
  · rintro ⟨c, hc, h, hu⟩
    exact ⟨⟨c, h⟩, hc, hu⟩

theorem hits_pair (m : ℕ) (u : Fin m → Bool) (a b : ℕ) (ha : a < m) (hb : b < m) :
    Hits m u [a, b] ↔ (u ⟨a, ha⟩ || u ⟨b, hb⟩) = true := by
  rw [hits_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true]
  constructor
  · rintro ⟨c, rfl | rfl, h, hu⟩
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (h | h)
    · exact ⟨a, Or.inl rfl, ha, h⟩
    · exact ⟨b, Or.inr rfl, hb, h⟩

theorem hits_pair' {m : ℕ} (u : Fin m → Bool) (a b : Fin m) {S : List ℕ}
    (hS : S = [a.val, b.val]) : Hits m u S ↔ (u a || u b) = true := by
  subst hS
  exact hits_pair m u a.val b.val a.2 b.2

theorem hits_clause (u : Fin (mcols φ) → Bool) {C : Clause ℕ} (hC : C ∈ φ) :
    Hits (mcols φ) u (clauseSupp φ C) ↔
      ∃ l ∈ C, litVal φ (Eφ φ u).1 l = true := by
  rw [hits_iff]
  unfold clauseSupp
  simp only [List.mem_map]
  constructor
  · rintro ⟨c, ⟨l, hl, rfl⟩, h, hu⟩
    refine ⟨l, hl, ?_⟩
    have hi := idxOf_lt (mem_vars_of_mem hC hl)
    rw [litVal, dif_pos hi, Eφ_fst]
    convert hu using 3
    unfold litCol
    split <;> rfl
  · rintro ⟨l, hl, hv⟩
    have hi := idxOf_lt (mem_vars_of_mem hC hl)
    rw [litVal, dif_pos hi, Eφ_fst] at hv
    refine ⟨litCol φ l, ⟨l, hl, rfl⟩, ?_, ?_⟩
    · have := colP_lt' (⟨_, hi⟩ : Fin (nv φ)) (if l.2 then 0 else 1)
      unfold litCol
      convert this using 2
      split <;> rfl
    · convert hv using 3
      unfold litCol
      split <;> rfl

/-- **The positive formula, decomposed.** -/
theorem pu_iff (u : Fin (mcols φ) → Bool) :
    Pu φ u ↔ Acl φ (Eφ φ u).1 ∧ Apair φ (Eφ φ u).1 ∧
      ∀ j s, (both (Eφ φ u).1 j || (Eφ φ u).2 j s) = true := by
  unfold Pu supps
  simp only [List.mem_append, or_imp, forall_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun C hC => hits_clause u hC
  · unfold pairSupps Apair
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h j
      have := h j.val j.2
      rwa [hits_pair' u ⟨_, colP_lt' j 0⟩ ⟨_, colP_lt' j 1⟩ (by simp)] at this
    · intro h j hj
      rw [hits_pair' u ⟨_, colP_lt' ⟨j, hj⟩ 0⟩ ⟨_, colP_lt' ⟨j, hj⟩ 1⟩ (by simp)]
      exact h ⟨j, hj⟩
  · unfold auxSupps both
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      forall_exists_index, and_imp]
    constructor
    · intro h j s
      have hs : s.val < nv φ + 1 := s.2
      have h1 := h _ j.val j.2 s.val hs (Or.inl rfl)
      have h2 := h _ j.val j.2 s.val hs (Or.inr rfl)
      rw [hits_pair' u ⟨_, colP_lt' j 0⟩ ⟨_, colY_lt' j s⟩ (by simp [tt])] at h1
      rw [hits_pair' u ⟨_, colP_lt' j 1⟩ ⟨_, colY_lt' j s⟩ (by simp [tt])] at h2
      rw [Eφ_fst, Eφ_fst, Eφ_snd]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 h2 ⊢
      tauto
    · intro h S j hj s hs hS
      have := h ⟨j, hj⟩ ⟨s, hs⟩
      rw [Eφ_fst, Eφ_fst, Eφ_snd] at this
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this
      rcases hS with rfl | rfl
      · rw [hits_pair' u ⟨_, colP_lt' ⟨j, hj⟩ 0⟩ ⟨_, colY_lt' ⟨j, hj⟩ (⟨s, hs⟩ : Fin (tt φ))⟩
          (by simp [tt])]
        simp only [Bool.or_eq_true]
        tauto
      · rw [hits_pair' u ⟨_, colP_lt' ⟨j, hj⟩ 1⟩ ⟨_, colY_lt' ⟨j, hj⟩ (⟨s, hs⟩ : Fin (tt φ))⟩
          (by simp [tt])]
        simp only [Bool.or_eq_true]
        tauto

/-- **The count as a weighted sum over pair assignments.** -/
theorem card_pu :
    (Finset.univ.filter (Pu φ)).card =
      ∑ x ∈ Finset.univ.filter (fun x => Acl φ x ∧ Apair φ x),
        ∏ j, (if both x j then 2 ^ tt φ else 1) := by
  rw [Finset.card_equiv (Eφ φ)
    (t := Finset.univ.filter fun w => (Acl φ w.1 ∧ Apair φ w.1) ∧
      ∀ j s, (both w.1 j || w.2 j s) = true) (fun u => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [and_assoc]
        exact pu_iff u)]
  refine (card_filter_prod (fun x => Acl φ x ∧ Apair φ x)
    (fun x (y : Fin (nv φ) → Fin (tt φ) → Bool) => ∀ j s, (both x j || y j s) = true)).trans ?_
  exact Finset.sum_congr rfl fun x _ => card_aux _ _ _

variable (φ) in
/-- The assignment of the variables of `φ` given by values of its distinct variables. -/
def asg (z : Fin (nv φ) → Bool) (v : ℕ) : Bool :=
  if h : (vs φ).idxOf v < nv φ then z ⟨_, h⟩ else false

/-- The pair assignment of `z`: `p_j = z_j` and `q_j = ¬z_j`. -/
def encz {n : ℕ} (z : Fin n → Bool) : Fin n → Fin 2 → Bool :=
  fun j b => if b = 0 then z j else !z j

theorem litVal_encz (z : Fin (nv φ) → Bool) {l : Literal ℕ} (hl : l.1 ∈ φ.vars) :
    litVal φ (encz z) l = Literal.eval (asg φ z) l := by
  have hi := idxOf_lt hl
  rw [litVal, dif_pos hi, Literal.eval, asg, dif_pos hi, encz]
  cases l.2 <;> cases z ⟨_, hi⟩ <;> rfl

theorem acl_encz (z : Fin (nv φ) → Bool) : Acl φ (encz z) ↔ φ.eval (asg φ z) = true := by
  simp only [Acl, CNF.eval, Clause.eval, List.all_eq_true, List.any_eq_true]
  refine forall₂_congr fun C hC => exists_congr fun l => and_congr_right fun hl => ?_
  rw [litVal_encz z (mem_vars_of_mem hC hl)]

theorem encz_fst {n : ℕ} (x : Fin n → Fin 2 → Bool) (hp : ∀ j, (x j 0 || x j 1) = true)
    (hb : ∀ j, both x j = false) : encz (fun j => x j 0) = x := by
  funext j b
  have h1 := hp j
  have h2 := hb j
  unfold both at h2
  fin_cases b
  · simp [encz]
  · simp only [encz]
    cases h : x j 0 <;> cases h' : x j 1 <;> simp_all

/-- **The satisfying assignments as pair assignments.** -/
theorem card_noBoth :
    ((Finset.univ.filter fun x => Acl φ x ∧ Apair φ x).filter
      fun x => ∀ j, both x j = false).card = φ.modelCount := by
  have h1 : ((Finset.univ.filter fun x => Acl φ x ∧ Apair φ x).filter
      fun x => ∀ j, both x j = false).card =
      (Finset.univ.filter fun z : Fin (nv φ) → Bool => φ.eval (asg φ z) = true).card := by
    symm
    refine Finset.card_bij' (fun z _ => encz z) (fun x _ => fun j => x j 0) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨⟨(acl_encz z).2 hz, fun j => ?_⟩, fun j => ?_⟩
      · simp [encz]
      · simp [both, encz]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← acl_encz, encz_fst x hx.1.2 hx.2]
      exact hx.1.1
    · intro z _
      funext j
      simp [encz]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact encz_fst x hx.1.2 hx.2
  rw [h1]
  symm
  have hnd : (vs φ).Nodup := CNF.nodup_distinctVars φ
  have key : ∀ v, ∀ (h : (vs φ).idxOf v < nv φ), (vs φ)[(vs φ).idxOf v]'h = v :=
    fun v h => List.getElem_idxOf h
  refine CNF.modelCount_eq_card_filter (fun σ j => σ ((vs φ)[j.val]'j.2)) _ ?_ ?_
  · intro σ τ _ _
    constructor
    · intro h v hv
      have hv' : v ∈ vs φ := CNF.mem_distinctVars.2 hv
      have := congrFun h ⟨_, idxOf_lt hv⟩
      simp only at this
      rwa [key v] at this
    · intro h
      funext j
      exact h _ (CNF.mem_distinctVars.1 (List.getElem_mem _))
  · intro z
    constructor
    · intro hz
      refine ⟨asg φ z, hz, ?_⟩
      funext j
      have hj : (vs φ).idxOf ((vs φ)[j.val]'j.2) = j.val := List.Nodup.idxOf_getElem hnd _ j.2
      have hlt : (vs φ).idxOf ((vs φ)[j.val]'j.2) < nv φ := by rw [hj]; exact j.2
      simp only [asg]
      rw [dif_pos hlt]
      congr 1
      exact Fin.ext hj
    · rintro ⟨σ, hσ, rfl⟩
      rw [← hσ]
      refine CNF.eval_congr fun v hv => ?_
      simp only [asg, dif_pos (idxOf_lt hv)]
      rw [key v]

/-- **The count modulo `2 ^ t` is the number of satisfying assignments.** -/
theorem card_pu_mod : (Finset.univ.filter (Pu φ)).card % 2 ^ tt φ = SharpSAT φ := by
  rw [card_pu, sum_prod_mod (by simp [tt]), card_noBoth, SharpSAT]
  apply Nat.mod_eq_of_lt
  have h1 := CNF.modelCount_le_two_pow_numVars φ
  have h2 : φ.numVars = nv φ := by rw [nv, vs, CNF.length_distinctVars]
  have h3 : 2 ^ nv φ < 2 ^ tt φ := Nat.pow_lt_pow_right (by norm_num) (by simp [tt])
  rw [h2] at h1
  omega

end Thm12
