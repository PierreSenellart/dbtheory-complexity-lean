import Proof.UpperAlg

/-!
# Correctness of the naive evaluation algorithm
-/

namespace FCProof.Upper

open Problem FCProof

variable (P : Program) (w : Word)

theorem run_succ (t : ℕ) : run P w (t + 1) = stepFn P w (run P w t) := by
  simp only [run, Function.iterate_succ_apply']

theorem run_zero : run P w 0 = ([], 0) := rfl

theorem run_ctr (t : ℕ) : (run P w t).2 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ]; unfold stepFn; split_ifs <;> simp [ih]

theorem run_prefix_succ (t : ℕ) : (run P w t).1 <+: (run P w (t + 1)).1 := by
  rw [run_succ]; unfold stepFn; split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem run_prefix {t t' : ℕ} (h : t ≤ t') : (run P w t).1 <+: (run P w t').1 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (run_prefix_succ P w _)

theorem run_nodup (t : ℕ) : (run P w t).1.Nodup := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ]; unfold stepFn
    split_ifs with h
    · simp only [fires, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rw [List.nodup_append]
      exact ⟨ih, List.nodup_singleton _, fun a ha b hb => by
        simp at hb; subst hb; rintro rfl; exact h.2 ha⟩
    · exact ih

theorem fires_spec {facts : List (RelSym × List Word)} {c : ℕ} (h : fires P w facts c = true) :
    ruleAt P c ∈ P.rules ∧
      ∀ φ ∈ (ruleAt P c).body, AtomHolds w (interp facts) (substAt P w c) φ := by
  simp only [fires, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlt, hall⟩, -⟩ := h
  refine ⟨?_, fun φ hφ => (atomOK_iff (isWSubst_substAt P w c) φ).mp (hall φ hφ)⟩
  unfold ruleAt
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

/-- Soundness of the algorithm: every fact found is derived. -/
theorem run_sound (t : ℕ) : ∀ f ∈ (run P w t).1, f.2 ∈ E P w f.1 := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ]; unfold stepFn
    split_ifs with h
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ih f hf
      · simp only [List.mem_singleton] at hf
        subst hf
        obtain ⟨hρ, hbody⟩ := fires_spec P w h
        exact E_closed hρ (isWSubst_substAt P w _) fun φ hφ =>
          atomHolds_mono (fun R x hx => ih (R, x) hx) (hbody φ hφ)
    · exact ih

/-- The finite universe of possible facts. -/
def univFacts : List (RelSym × List Word) :=
  P.rules.flatMap fun ρ =>
    (List.sections (List.replicate ρ.headArgs.length (factors w))).map fun τ => (ρ.head, τ)

theorem factAt_mem_univ {c : ℕ} (hρ : ruleAt P c ∈ P.rules) : factAt P w c ∈ univFacts P w := by
  simp only [univFacts, List.mem_flatMap, List.mem_map]
  refine ⟨ruleAt P c, hρ, _, ?_, rfl⟩
  rw [List.mem_sections]
  generalize (ruleAt P c).headArgs = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (substOf_mem (asgOf_mem w _ _) x) ih

theorem run_univ (t : ℕ) : ∀ f ∈ (run P w t).1, f ∈ univFacts P w := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ]; unfold stepFn
    split_ifs with h
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ih f hf
      · simp only [List.mem_singleton] at hf
        subst hf
        exact factAt_mem_univ P w (fires_spec P w h).1
    · exact ih

theorem run_length_le (t : ℕ) : (run P w t).1.length ≤ (univFacts P w).length := by
  classical
  rw [← List.toFinset_card_of_nodup (run_nodup P w t)]
  exact (Finset.card_le_card fun f hf => List.mem_toFinset.mpr
    (run_univ P w t f (List.mem_toFinset.mp hf))).trans (List.toFinset_card_le _)

theorem fire_mem {t : ℕ} (hlt : ruleIdx P t < P.rules.length)
    (hall : ∀ φ ∈ (ruleAt P t).body, atomOK (run P w t).1 (substAt P w t) φ = true) :
    factAt P w t ∈ (run P w (t + 1)).1 := by
  rw [run_succ]; unfold stepFn
  rw [run_ctr]
  by_cases hin : factAt P w t ∈ (run P w t).1
  · split_ifs
    · exact List.mem_append_left _ hin
    · exact hin
  · have hf : fires P w (run P w t).1 t = true := by
      simp only [fires, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨⟨hlt, hall⟩, hin⟩
    simp [hf]

theorem prefix_eq_of_eq {a b c : List (RelSym × List Word)} (hab : a <+: b) (hbc : b <+: c)
    (hac : a = c) : b = a := by
  subst hac
  exact (hab.eq_of_length (le_antisymm hab.length_le hbc.length_le)).symm

/-- Pigeonhole: some sweep of length `S` adds nothing. -/
theorem exists_stable (S : ℕ) :
    ∃ j ≤ (univFacts P w).length, (run P w (j * S)).1 = (run P w ((j + 1) * S)).1 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ (univFacts P w).length + 1, j ≤ (run P w (j * S)).1.length := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have hpre := run_prefix P w (t := j * S) (t' := (j + 1) * S) (Nat.mul_le_mul_right _ (by omega))
      have hne := hcon j (by omega)
      have : (run P w (j * S)).1.length ≠ (run P w ((j + 1) * S)).1.length :=
        fun h => hne (hpre.eq_of_length h)
      have := hpre.length_le
      omega
  have := key _ le_rfl
  have := run_length_le P w (((univFacts P w).length + 1) * S)
  omega

theorem ruleVars_atomVars {ρ : Rule} {φ : Atom} (hφ : φ ∈ ρ.body) {x : Var} (hx : x ∈ atomVars φ) :
    x ∈ ruleVars ρ := by
  simp only [ruleVars, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨φ, hφ, hx⟩

theorem ruleVars_head {ρ : Rule} {x : Var} (hx : x ∈ ρ.headArgs) : x ∈ ruleVars ρ := by
  simp only [ruleVars, List.mem_append]
  exact Or.inl hx

/-- A sweep that adds nothing leaves a set of facts closed under all rules. -/
theorem closed_of_stable (Vmax : ℕ) (hV : ∀ ρ ∈ P.rules, (ruleVars ρ).length ≤ Vmax) (j : ℕ)
    (hstab : (run P w (j * (P.rules.length * (factors w).length ^ Vmax))).1 =
      (run P w ((j + 1) * (P.rules.length * (factors w).length ^ Vmax))).1) :
    ∀ ρ ∈ P.rules, ∀ θ : Subst, IsWSubst P.univ w θ →
      (∀ φ ∈ ρ.body, AtomHolds w
        (interp (run P w (j * (P.rules.length * (factors w).length ^ Vmax))).1) θ φ) →
      ρ.headArgs.map θ ∈
        interp (run P w (j * (P.rules.length * (factors w).length ^ Vmax))).1 ρ.head := by
  intro ρ hρ θ hθ hbody
  set R := P.rules.length
  set F := factors w
  set S := R * F.length ^ Vmax
  set Fc := (run P w (j * S)).1
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hρ
  set ρ := P.rules[r]
  set xs := ruleVars ρ
  set code := Nat.ofDigits F.length (xs.map fun x => F.idxOf (θ x))
  have hFpos : 0 < F.length := factors_length_pos w
  have hcode : code < F.length ^ Vmax := by
    have := ofDigits_lt hFpos (xs.map fun x => F.idxOf (θ x)) (by
      intro d hd
      simp only [List.mem_map] at hd
      obtain ⟨z, -, rfl⟩ := hd
      exact List.idxOf_lt_length_of_mem (mem_factors.mpr (hθ.2 z)))
    simp only [List.length_map] at this
    exact this.trans_le (Nat.pow_le_pow_right hFpos (hV ρ hρ))
  set c := R * (j * F.length ^ Vmax + code) + r
  have hRpos : 0 < R := by omega
  have hcmod : c % R = r := by
    simp only [c]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hcdiv : c / R = j * F.length ^ Vmax + code := by
    simp only [c]; rw [Nat.mul_add_div hRpos, Nat.div_eq_of_lt hr, add_zero]
  have hidx : ruleIdx P c = r := by
    unfold ruleIdx; rw [hcmod]; exact min_eq_right hr.le
  have hrule : ruleAt P c = ρ := by
    unfold ruleAt; rw [hidx, List.getD_eq_getElem _ _ hr]
  have hagree : ∀ x ∈ xs, substAt P w c x = θ x := by
    intro x hx
    unfold substAt
    rw [hrule, hcdiv]
    exact substOf_asgOf_eq hθ xs j Vmax (hV ρ hρ) x hx
  -- the round `c` lies in the stable sweep
  have hc1 : j * S ≤ c := by
    simp only [S, c]
    calc j * (R * F.length ^ Vmax) = R * (j * F.length ^ Vmax) := by ring
      _ ≤ R * (j * F.length ^ Vmax + code) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by omega
  have hc2 : c + 1 ≤ (j + 1) * S := by
    simp only [S, c]
    have : R * (j * F.length ^ Vmax + code) + r + 1 ≤ R * (j * F.length ^ Vmax + code + 1) := by
      rw [Nat.mul_add R _ 1]; omega
    calc R * (j * F.length ^ Vmax + code) + r + 1 ≤ R * (j * F.length ^ Vmax + code + 1) := this
      _ ≤ R * ((j + 1) * F.length ^ Vmax) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
      _ = (j + 1) * (R * F.length ^ Vmax) := by ring
  have hFc_c : (run P w c).1 = Fc :=
    prefix_eq_of_eq (run_prefix P w hc1) (run_prefix P w (by omega)) hstab
  have hFc_c1 : (run P w (c + 1)).1 = Fc :=
    prefix_eq_of_eq (run_prefix P w (by omega)) (run_prefix P w hc2) hstab
  have hall : ∀ φ ∈ (ruleAt P c).body, atomOK (run P w c).1 (substAt P w c) φ = true := by
    intro φ hφ
    rw [hrule] at hφ
    rw [atomOK_iff (isWSubst_substAt P w c), hFc_c]
    exact (atomHolds_congr fun x hx => hagree x (ruleVars_atomVars hφ hx)).mpr (hbody φ hφ)
  have hmem := fire_mem P w (by rw [hidx]; exact hr) hall
  rw [hFc_c1] at hmem
  have hfact : factAt P w c = (ρ.head, ρ.headArgs.map θ) := by
    unfold factAt
    rw [hrule]
    congr 1
    exact List.map_congr_left fun x hx => hagree x (ruleVars_head hx)
  rw [hfact] at hmem
  exact hmem

/-- **Correctness of the naive algorithm.** -/
theorem accepts_iff_run (Vmax : ℕ) (hV : ∀ ρ ∈ P.rules, (ruleVars ρ).length ≤ Vmax) (N : ℕ)
    (hN : ((univFacts P w).length + 1) * (P.rules.length * (factors w).length ^ Vmax) ≤ N) :
    Accepts P w ↔ (P.ans, []) ∈ (run P w N).1 := by
  constructor
  · intro hacc
    obtain ⟨j, hj, hstab⟩ := exists_stable P w (P.rules.length * (factors w).length ^ Vmax)
    have hsub := eval_subset P w _ (closed_of_stable P w Vmax hV j hstab) hacc
    have hle : j * (P.rules.length * (factors w).length ^ Vmax) ≤ N :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hN
    exact (run_prefix P w hle).subset hsub
  · intro h
    exact run_sound P w N _ h

end FCProof.Upper
