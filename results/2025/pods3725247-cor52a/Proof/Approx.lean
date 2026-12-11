import Proof.Lift

/-!
# Proposition 5.1: the solver returns `0` exactly when some repair falsifies `q`

When every non-zero annotation is at least `N > ε`, a non-zero value of `q` on a repair is at
least `N`, so it is not an admissible output when `mCA = 0`.
-/

namespace Problem

open Query

section Eval

variable {q : Query}

theorem eval_eq_zero_of_not_sat {D' : NDatabase} (h : ¬ Sat q D') : q.eval D' = 0 := by
  classical
  unfold Query.eval
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  rw [finsum_eq_if]
  split_ifs
  swap
  · rfl
  apply List.prod_eq_zero
  simp only [Sat, not_exists, not_forall, not_not] at h
  obtain ⟨j, hj⟩ := h β
  exact List.mem_map.mpr ⟨q.atom j, atom_mem' j, hj⟩

theorem le_prod_of_forall {N : ℕ} (hN : 1 ≤ N) :
    ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, N ≤ x) → N ≤ l.prod
  | [], h, _ => absurd rfl h
  | [x], _, h => by simpa using h x (by simp)
  | x :: y :: l, _, h => by
    rw [List.prod_cons]
    have hx : N ≤ x := h x (by simp)
    have hr : N ≤ (y :: l).prod :=
      le_prod_of_forall hN (y :: l) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    calc N ≤ x := hx
      _ ≤ x * (y :: l).prod := Nat.le_mul_of_pos_right x (by omega)

theorem finite_assignments (vars : List ℕ) (S : Set ℕ) (hS : S.Finite) :
    {β : ℕ → ℕ | (∀ x ∈ vars, β x ∈ S) ∧ (∀ x, x ∉ vars → β x = 0)}.Finite := by
  let g : (ℕ → ℕ) → (Fin vars.length → ℕ) := fun β i => β (vars.get i)
  apply Set.Finite.of_finite_image (f := g)
  · apply (Set.Finite.pi (t := fun _ => S) (fun _ => hS)).subset
    rintro _ ⟨β, ⟨h1, _⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_const]
    intro i
    exact h1 _ (List.get_mem _ _)
  · intro β hβ β' hβ' heq
    funext x
    by_cases hx : x ∈ vars
    · obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact congrFun heq i
    · rw [hβ.2 x hx, hβ'.2 x hx]

theorem eval_ge {D' : NDatabase} {N : ℕ} (hN : 1 ≤ N) (hq : 0 < q.length)
    (hfin : D'.adom.Finite) (hval : ∀ r t, D' r t ≠ 0 → N ≤ D' r t) (h : Sat q D') :
    N ≤ q.eval D' := by
  classical
  obtain ⟨β, hβ⟩ := h
  let β' : ℕ → ℕ := fun x => if x ∈ q.vars then β x else 0
  have hmap : ∀ a ∈ q, a.vars.map β' = a.vars.map β := fun a ha =>
    List.map_inj_left.mpr fun x hx => if_pos (List.mem_flatMap.mpr ⟨a, ha, hx⟩)
  have hβ'a : ∀ a ∈ q, D' a.rel (a.vars.map β') ≠ 0 := by
    intro a ha
    obtain ⟨j, rfl⟩ := exists_atom_of_mem' ha
    rw [hmap _ ha]
    exact hβ j
  have hcond : (∀ x ∈ q.vars, β' x ∈ D'.adom) ∧ (∀ x, x ∉ q.vars → β' x = 0) := by
    constructor
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
      exact ⟨a.rel, a.vars.map β', hβ'a a ha, List.mem_map.mpr ⟨x, hxa, rfl⟩⟩
    · intro x hx
      exact if_neg hx
  let f : (ℕ → ℕ) → ℕ := fun β =>
    ∑ᶠ (_ : (∀ x ∈ q.vars, β x ∈ D'.adom) ∧ (∀ x, x ∉ q.vars → β x = 0)),
      (q.map (fun a => D' a.rel (a.vars.map β))).prod
  have hterm : N ≤ f β' := by
    simp only [f]
    rw [finsum_eq_if, if_pos hcond]
    apply le_prod_of_forall hN
    · intro hnil
      rw [List.map_eq_nil_iff] at hnil
      subst hnil
      simp at hq
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hval _ _ (hβ'a a ha)
  have hsupp : Function.HasFiniteSupport f := by
    apply (finite_assignments q.vars _ hfin).subset
    intro β hβ
    by_contra hn
    apply hβ
    simp only [f]
    rw [finsum_eq_if]
    exact if_neg hn
  calc N ≤ f β' := hterm
    _ ≤ ∑ᶠ β, f β := single_le_finsum β' hsupp (fun _ => Nat.zero_le _)

end Eval

theorem toDB_ne_zero {D : Instance} {r : ℕ} {t : List ℕ} (h : D.toDB r t ≠ 0) :
    ∃ f ∈ D, f.rel = r ∧ f.args = t := by
  unfold Instance.toDB at h
  by_contra hn
  push Not at hn
  apply h
  have : List.filter (fun f : Fact => decide (f.rel = r ∧ f.args = t)) D = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    simp only [decide_eq_true_eq, not_and]
    exact hn f hf
  rw [this]
  rfl

theorem adom_finite_of_sub {D : Instance} {D' : NDatabase} (h : D'.Sub D.toDB) :
    D'.adom.Finite := by
  apply (List.finite_toSet (D.flatMap Fact.args)).subset
  rintro c ⟨r, t, ht, hc⟩
  have : D.toDB r t ≠ 0 := by rw [h r t ht]; exact ht
  obtain ⟨f, hf, _, rfl⟩ := toDB_ne_zero this
  exact List.mem_flatMap.mpr ⟨f, hf, hc⟩

/-- **Proposition 5.1**, in the form used here. -/
theorem solver_eq_zero_iff (p : Param) (D : Instance) (hwf : D.WellFormed p.q) (N : ℕ)
    (hN : p.ε < N) (hval : ∀ r t, D.toDB r t ≠ 0 → N ≤ D.toDB r t) (hq : 0 < p.q.length) :
    p.solver D = 0 ↔ ∃ D', D.toDB.IsRepair p.q D' ∧ ¬ Sat p.q D' := by
  have hN1 : 1 ≤ N := by
    have := p.one_le_ε
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hge : ∀ D', D.toDB.IsRepair p.q D' → Sat p.q D' → N ≤ p.q.eval D' := by
    intro D' hr hs
    refine eval_ge hN1 hq (adom_finite_of_sub hr.2.1) (fun r t ht => ?_) hs
    have h1 := hr.2.1 r t ht
    rw [← h1]
    exact hval r t (by rw [h1]; exact ht)
  obtain ⟨D'', hr'', hev, hle⟩ := p.solver_admissible D hwf
  constructor
  · intro h0
    refine ⟨D'', hr'', fun hs => ?_⟩
    have := hge D'' hr'' hs
    rw [hev, h0] at this
    omega
  · rintro ⟨D', hr, hns⟩
    have hmca : p.q.mCA D.toDB = 0 :=
      Nat.sInf_eq_zero.mpr (Or.inl ⟨D', hr, eval_eq_zero_of_not_sat hns⟩)
    by_contra hne
    have hs : Sat p.q D'' := by
      by_contra hns''
      exact hne (hev ▸ eval_eq_zero_of_not_sat hns'')
    have h1 := hge D'' hr'' hs
    rw [hev] at h1
    rw [hmca] at hle
    simp only [Nat.cast_zero, zero_add, div_one] at hle
    have : (N : ℝ) ≤ p.solver D := by exact_mod_cast h1
    linarith

end Problem
