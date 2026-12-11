import Proof.CompState

/-!
# Completeness of the walk: the run
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

section Build

variable (h4 : 4 ≤ nA A)

/-! ### Horner witnesses -/

include h4 in
theorem H1ex (a : A) (ha : a ∈ atoms A) : ∃ T K : A → (Fin 3 → A) → Prop,
    HornerSem (fun e => R2 sDenBit a e) (nb h (qst h a)) (nb h (Qst h)) T K := by
  apply horner_exists_sem h
  · rw [num3_nb h (Qst_lt h h4), num1_numOf h, num3_nb h (qst_lt h h4 a)]
    exact (dn_qst h ha).symm
  · rw [num1_numOf h, num3_nb h (qst_lt h h4 a)]
    have := dn_qst h ha
    simp only [dn] at this
    rw [this]; exact Qst_lt h h4

include h4 in
theorem H2ex (a : A) (ha : a ∈ atoms A) : ∃ T K : A → (Fin 3 → A) → Prop,
    HornerSem (fun e => R2 sNumBit a e) (nb h (qst h a)) (nb h (Cst h a)) T K := by
  apply horner_exists_sem h
  · rw [num3_nb h (Cst_lt h h4 a), num1_numOf h, num3_nb h (qst_lt h h4 a)]; rfl
  · rw [num1_numOf h, num3_nb h (qst_lt h h4 a)]
    exact Cst_lt h h4 a

/-- The first tableau. -/
noncomputable def T1c (a : A) : A → (Fin 3 → A) → Prop :=
  if ha : a ∈ atoms A then Classical.choose (H1ex h h4 a ha) else fun _ _ => False
/-- The first carries. -/
noncomputable def K1c (a : A) : A → (Fin 3 → A) → Prop :=
  if ha : a ∈ atoms A then Classical.choose (Classical.choose_spec (H1ex h h4 a ha))
  else fun _ _ => False
/-- The second tableau. -/
noncomputable def T2c (a : A) : A → (Fin 3 → A) → Prop :=
  if ha : a ∈ atoms A then Classical.choose (H2ex h h4 a ha) else fun _ _ => False
/-- The second carries. -/
noncomputable def K2c (a : A) : A → (Fin 3 → A) → Prop :=
  if ha : a ∈ atoms A then Classical.choose (Classical.choose_spec (H2ex h h4 a ha))
  else fun _ _ => False

theorem H1c (a : A) (ha : a ∈ atoms A) :
    HornerSem (fun e => R2 sDenBit a e) (nb h (qst h a)) (nb h (Qst h)) (T1c h h4 a)
      (K1c h h4 a) := by
  simp only [T1c, K1c, dif_pos ha]
  exact Classical.choose_spec (Classical.choose_spec (H1ex h h4 a ha))

theorem H2c (a : A) (ha : a ∈ atoms A) :
    HornerSem (fun e => R2 sNumBit a e) (nb h (qst h a)) (nb h (Cst h a)) (T2c h h4 a)
      (K2c h h4 a) := by
  simp only [T2c, K2c, dif_pos ha]
  exact Classical.choose_spec (Classical.choose_spec (H2ex h h4 a ha))

variable (m : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (e : ℕ → Event) (j : ℕ → ℕ)

/-- The value of a clock, in units of `1 / Q`. -/
noncomputable def nv (k : ℕ) (w : A) : ℕ :=
  if hz : ∃ n : ℕ, ν k (pos h w).val = some ((n : ℚ) / Qst h) then Classical.choose hz else 0

/-- The delayed valuation of step `k`. -/
noncomputable def νd (k : ℕ) : Valuation := (ν k).add ((j k : ℚ) / Qst h)

/-- **The state `k` of the walk.** -/
noncomputable def St (k : ℕ) : wB.Assignment A := fun i =>
  match i with
  | .QB => fun (x : Fin 3 → A) => nb h (Qst h) ![x 0, x 1, x 2]
  | .QA => fun (x : Fin 4 → A) => nb h (qst h (x 0)) ![x 1, x 2, x 3]
  | .CA => fun (x : Fin 4 → A) => nb h (Cst h (x 0)) ![x 1, x 2, x 3]
  | .T1 => fun (x : Fin 5 → A) => T1c h h4 (x 0) (x 1) ![x 2, x 3, x 4]
  | .K1 => fun (x : Fin 5 → A) => K1c h h4 (x 0) (x 1) ![x 2, x 3, x 4]
  | .T2 => fun (x : Fin 5 → A) => T2c h h4 (x 0) (x 1) ![x 2, x 3, x 4]
  | .K2 => fun (x : Fin 5 → A) => K2c h h4 (x 0) (x 1) ![x 2, x 3, x 4]
  | .ST => fun (x : Fin 1 → A) => (pos h (x 0)).val = p k
  | .ST2 => fun (x : Fin 1 → A) => (pos h (x 0)).val = p' k
  | .DF => fun (x : Fin 1 → A) => (ν k (pos h (x 0)).val).isSome
  | .VL => fun (x : Fin 4 → A) => nb h (nv h ν k (x 0)) ![x 1, x 2, x 3]
  | .BD => fun _ => k = m + 1
  | .DL => fun (x : Fin 3 → A) => nb h (j (k - 1)) ![x 0, x 1, x 2]
  | .SM => fun (x : Fin 4 → A) =>
      sumBits (bits3 (nb h (nv h ν (k - 1) (x 0)))) (bits3 (nb h (j (k - 1))))
        (r3 h ![x 1, x 2, x 3]) = true
  | .SK => fun (x : Fin 4 → A) =>
      carry (bits3 (nb h (nv h ν (k - 1) (x 0)))) (bits3 (nb h (j (k - 1))))
        (r3 h ![x 1, x 2, x 3]) = true
  | .PT => fun (x : Fin 1 → A) =>
      Pred.Sat (evOf h (Pc0 h) (σE h (e (k - 1)))) (treeP A (pos h (x 0)))
  | .GT => fun (x : Fin 1 → A) => (treeG A (pos h (x 0))).eval (νd h ν j (k - 1))
  | .GD => fun (x : Fin 1 → A) =>
      ∀ z ∈ (treeG A (pos h (x 0))).clocks, (νd h ν j (k - 1) z).isSome
  | .EU => fun (x : Fin 1 → A) => EUg h (e (k - 1)) (x 0)
  | .EB => fun (x : Fin 1 → A) => EBg h (e (k - 1)) (x 0)
  | .EP => fun (x : Fin 2 → A) => EPg h (e (k - 1)) (x 0) (x 1)
  | .EG => fun (x : Fin 2 → A) => EGg h (e (k - 1)) (x 0) (x 1)
  | .TY => fun (x : Fin 1 → A) => TYg h (e (k - 1)) (x 0)

end Build

section Facts

variable (h4 : 4 ≤ nA A) (m : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition)
  (e : ℕ → Event) (j : ℕ → ℕ)

/-- The hypotheses of a grid path, for the completeness constants. -/
structure GPH : Prop where
  p0 : p 0 = (TA A).init
  p'0 : p' 0 = (TA A).init
  ν0 : ν 0 = Valuation.empty
  grid : ∀ k z v, ν k z = some v →
    ∃ n : ℕ, n ≤ (Mst h + 1) * Gr A ∧ v = n / ((Gr A : ℕ) * (Dst h : ℚ))
  all : ∀ k ≤ m, τ k ∈ (TA A).trans ∧ τ' k ∈ (TA A).trans ∧ (τ k).src = p k ∧
    (τ' k).src = p' k ∧ (τ k).labels = (τ' k).labels ∧ (e k).Valid ∧ Pred.Sat (e k) (τ k).pred ∧
    Pred.Sat (e k) (τ' k).pred ∧ 0 < j k ∧ j k ≤ (Mst h + 1) * Gr A ∧
    ClockCond.Sat ((ν k).add (j k / ((Gr A : ℕ) * (Dst h : ℚ)))) (τ k).guard ∧
    ClockCond.Sat ((ν k).add (j k / ((Gr A : ℕ) * (Dst h : ℚ)))) (τ' k).guard
  lt : ∀ k < m, (τ k).resets = (τ' k).resets ∧ (τ k).dst = p (k + 1) ∧
    (τ' k).dst = p' (k + 1) ∧
    RegEq (Dst h : ℚ) (Mst h)
      (Valuation.reset (τ k).resets ((ν k).add (j k / ((Gr A : ℕ) * (Dst h : ℚ))))) (ν (k + 1))
  last : (τ m).resets ≠ (τ' m).resets

theorem GD_eq : ((Gr A : ℕ) : ℚ) * (Dst h : ℚ) = (Qst h : ℚ) := by
  simp [Qst]

variable {h m p p' ν τ τ' e j}

theorem nv_spec (hg : GPH h m p p' ν τ τ' e j) {k : ℕ} {w : A} {v : ℚ}
    (hv : ν k (pos h w).val = some v) :
    v = (nv h ν k w : ℚ) / Qst h ∧ nv h ν k w ≤ (Mst h + 1) * Gr A := by
  obtain ⟨n, hn, rfl⟩ := hg.grid k _ v hv
  rw [GD_eq] at hv ⊢
  have hex : ∃ n' : ℕ, ν k (pos h w).val = some ((n' : ℚ) / Qst h) := ⟨n, hv⟩
  have hQ : (Qst h : ℚ) ≠ 0 := by exact_mod_cast (Qst_pos h).ne'
  have e1 := (Classical.choose_spec hex).symm.trans hv
  rw [Option.some.injEq, div_left_inj' hQ] at e1
  have e2 : Classical.choose hex = n := by exact_mod_cast e1
  refine ⟨?_, ?_⟩ <;> simp only [nv, dif_pos hex, e2] <;> first | rfl | trivial | exact hn

theorem nv_bound (hg : GPH h m p p' ν τ τ' e j) (k : ℕ) (w : A) :
    nv h ν k w ≤ (Mst h + 1) * Gr A := by
  by_cases hex : ∃ n : ℕ, ν k (pos h w).val = some ((n : ℚ) / Qst h)
  · obtain ⟨n, hn⟩ := hex
    exact (nv_spec hg hn).2
  · simp [nv, hex]

theorem MG1_lt : (Mst h + 1) * Gr A ≤ 2 ^ (2 * nA A + nA A * nA A + 1) := by
  have := MG_le h
  have hG : Gr A ≤ 2 ^ (2 * nA A + nA A * nA A) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  rw [pow_succ, add_mul, one_mul]
  omega

include h4 in
theorem small_lt {x : ℕ} (hx : x ≤ (Mst h + 1) * Gr A) : x < 2 ^ (nA A ^ 3) := by
  have := MG1_lt (h := h)
  have hr := room h4
  have : 2 ^ (2 * nA A + nA A * nA A + 1) < 2 ^ (2 * nA A + nA A * nA A + 3) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

include h4 in
theorem small_sum_lt {x y : ℕ} (hx : x ≤ (Mst h + 1) * Gr A) (hy : y ≤ (Mst h + 1) * Gr A) :
    x + y < 2 ^ (nA A ^ 3) := by
  have := MG1_lt (h := h)
  have hr := room h4
  have : 2 * 2 ^ (2 * nA A + nA A * nA A + 1) < 2 ^ (2 * nA A + nA A * nA A + 3) := by
    rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

variable (h m p p' ν e j)

theorem st_VL (k : ℕ) (w : A) : N1 (St h h4 m p p' ν e j k) .VL w = nb h (nv h ν k w) := by
  funext q
  have e : (![q 0, q 1, q 2] : Fin 3 → A) = q := by funext i; fin_cases i <;> rfl
  show nb h (nv h ν k w) ![q 0, q 1, q 2] = nb h (nv h ν k w) q
  rw [e]

theorem st_DL (k : ℕ) : N0 (St h h4 m p p' ν e j k) .DL = nb h (j (k - 1)) := by
  funext q
  have e : (![q 0, q 1, q 2] : Fin 3 → A) = q := by funext i; fin_cases i <;> rfl
  show nb h (j (k - 1)) ![q 0, q 1, q 2] = nb h (j (k - 1)) q
  rw [e]

theorem st_SM (k : ℕ) (w : A) : N1 (St h h4 m p p' ν e j k) .SM w = fun q =>
    sumBits (bits3 (nb h (nv h ν (k - 1) w))) (bits3 (nb h (j (k - 1)))) (r3 h q) = true := by
  funext q
  have e : (![q 0, q 1, q 2] : Fin 3 → A) = q := by funext i; fin_cases i <;> rfl
  show (sumBits _ _ (r3 h ![q 0, q 1, q 2]) = true) = _
  rw [e]; rfl

theorem st_SK (k : ℕ) (w : A) : N1 (St h h4 m p p' ν e j k) .SK w = fun q =>
    carry (bits3 (nb h (nv h ν (k - 1) w))) (bits3 (nb h (j (k - 1)))) (r3 h q) = true := by
  funext q
  have e : (![q 0, q 1, q 2] : Fin 3 → A) = q := by funext i; fin_cases i <;> rfl
  show (carry _ _ (r3 h ![q 0, q 1, q 2]) = true) = _
  rw [e]; rfl

theorem st_T (k : ℕ) (a : A) : N2 (St h h4 m p p' ν e j k) .T1 a = T1c h h4 a ∧
    N2 (St h h4 m p p' ν e j k) .K1 a = K1c h h4 a ∧
    N2 (St h h4 m p p' ν e j k) .T2 a = T2c h h4 a ∧
    N2 (St h h4 m p p' ν e j k) .K2 a = K2c h h4 a := by
  have e : ∀ q : Fin 3 → A, (![q 0, q 1, q 2] : Fin 3 → A) = q := fun q => by
    funext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext x q; first
    | (show T1c h h4 a x ![q 0, q 1, q 2] = _; rw [e])
    | (show K1c h h4 a x ![q 0, q 1, q 2] = _; rw [e])
    | (show T2c h h4 a x ![q 0, q 1, q 2] = _; rw [e])
    | (show K2c h h4 a x ![q 0, q 1, q 2] = _; rw [e]))

theorem st_QB (k : ℕ) : N0 (St h h4 m p p' ν e j k) .QB = nb h (Qst h) :=
  N0_QB h _ (fun _ => Iff.rfl)
theorem st_QA (k : ℕ) (a : A) : N1 (St h h4 m p p' ν e j k) .QA a = nb h (qst h a) :=
  N1_QA h _ (fun _ => Iff.rfl) a
theorem st_CA (k : ℕ) (a : A) : N1 (St h h4 m p p' ν e j k) .CA a = nb h (Cst h a) :=
  N1_CA h _ (fun _ => Iff.rfl) a

theorem cQ_St (k : ℕ) : cQ (St h h4 m p p' ν e j k) = Qst h := by
  rw [cQ, st_QB, num3_nb h (Qst_lt h h4)]

theorem cC_St (k : ℕ) (a : A) : cC (St h h4 m p p' ν e j k) a = Cst h a := by
  rw [cC, st_CA, num3_nb h (Cst_lt h h4 a)]

theorem cq_St (k : ℕ) (a : A) : cq (St h h4 m p p' ν e j k) a = qst h a := by
  rw [cq, st_QA, num3_nb h (qst_lt h h4 a)]

theorem constOK_St (k : ℕ) : ConstOK h (St h h4 m p p' ν e j k) := by
  have hP := constOK_Pc h h4
  refine ⟨by rw [cQ_St]; exact Qst_pos h, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [cq_St, cQ_St]; have := hP.den a ha; rwa [cq_Pc h h4, cQ_Pc h h4] at this
  · rw [cq_St, cC_St]; rfl
  · rw [cC_St]; have := hP.mod a ha; rwa [cC_Pc h h4] at this

theorem cval_St (k : ℕ) (b : A) : cval (St h h4 m p p' ν e j k) b = cval (Pc0 h) b := by
  simp only [cval, cQ_St, cQ_Pc h h4, st_CA, N1_CA h (Pc0 h) (fun _ => Iff.rfl)]

theorem cMG_St (k : ℕ) : cMG (St h h4 m p p' ν e j k) = Mst h * Gr A := by
  have hcf : cC (St h h4 m p p' ν e j k) = Cst h := funext (cC_St h h4 m p p' ν e j k)
  simp only [cMG, hcf]
  have hfil : (Finset.univ.filter fun a : A => Kd .cAtom a) =
      ((atoms A).filter fun a => Kd .cAtom a) := by
    ext a; simp only [atoms, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hfil]
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    have hfa := Finset.mem_filter.mp ha
    exact Cst_le_Mst h hfa.1 hfa.2
  · rcases Finset.eq_empty_or_nonempty ((atoms A).filter fun a => Kd .cAtom a) with he | hne
    · simp [Mst, he]
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hne (fun a => Cst h a / Gr A)
      simp only [Mst, he]
      have hfa := Finset.mem_filter.mp ha
      rw [Nat.div_mul_cancel (Gr_dvd_Cst h hfa.1)]
      exact Finset.le_sup (f := Cst h) ha

theorem cM_St (k : ℕ) : cM (St h h4 m p p' ν e j k) = Mst h := by
  simp only [cM, cMG_St]
  exact Nat.mul_div_cancel _ (by positivity)

theorem cD_St (k : ℕ) : cD (St h h4 m p p' ν e j k) = (Dst h : ℚ) := by
  simp only [cD, cQ_St, Qst]
  push_cast
  field_simp

end Facts

section Steps

variable (h4 : 4 ≤ nA A) {m : ℕ} {p p' : ℕ → ℕ} {ν : ℕ → Valuation} {τ τ' : ℕ → Transition}
  {e : ℕ → Event} {j : ℕ → ℕ} (hg : GPH h m p p' ν τ τ' e j)
include hg

theorem hdomG : ∀ k ≤ m, ∀ z, (ν k z).isSome → z < nA A :=
  gridPath_dom h hg.ν0 (fun k hk => (hg.all k hk).1) (fun k hk => (hg.lt k hk).2.2.2)

include h4 in
theorem encV_St {k : ℕ} (hk : k ≤ m) : encV (St h h4 m p p' ν e j k) (Qst h) = ν k := by
  funext z
  by_cases hz : z < nA A
  · simp only [encV, dif_pos hz]
    have hp : (pos h (elN z hz)).val = z := pos_elN h hz
    have hd : V1 (St h h4 m p p' ν e j k) .DF (elN z hz) ↔ (ν k z).isSome := by
      show (ν k (pos h (elN z hz)).val).isSome = true ↔ _
      rw [hp]
    rw [st_VL, num3_nb h (small_lt h4 (nv_bound hg k _))]
    by_cases hdf : V1 (St h h4 m p p' ν e j k) .DF (elN z hz)
    · rw [if_pos hdf]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hd.mp hdf)
      have := nv_spec hg (w := elN z hz) (by rw [hp]; exact hv)
      rw [hv, this.1]
    · rw [if_neg hdf]
      cases hv : ν k z with
      | none => rfl
      | some v => exact absurd (hd.mpr (by rw [hv]; rfl)) hdf
  · rw [encV_ge _ _ hz]
    cases hv : ν k z with
    | none => rfl
    | some v => exact absurd (hdomG h hg k hk z (by rw [hv]; rfl)) hz

include h4 in
theorem delV_St {k : ℕ} (hk : k ≤ m) :
    delV (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) = νd h ν j k := by
  simp only [delV, cQ_St, encV_St h h4 hg hk, νd, st_DL, Nat.add_sub_cancel]
  rw [num3_nb h (small_lt h4 (hg.all k hk).2.2.2.2.2.2.2.2.2.1)]

include h4 in
theorem sum_St {k : ℕ} (hk : k ≤ m) (w : A) :
    let X := N1 (St h h4 m p p' ν e j k) .VL w
    let Y := N0 (St h h4 m p p' ν e j (k + 1)) .DL
    let S := N1 (St h h4 m p p' ν e j (k + 1)) .SM w
    let K := N1 (St h h4 m p p' ν e j (k + 1)) .SK w
    (∀ q, IsFirst3 q → ¬ K q) ∧ (∀ q q', IsSucc3 q q' → (K q' ↔ Maj (X q) (Y q) (K q))) ∧
    (∀ q, S q ↔ Xor3 (X q) (Y q) (K q)) ∧ (∀ q, IsLast3 q → ¬ Maj (X q) (Y q) (K q)) ∧
    num3 S = num3 X + num3 Y := by
  intro X Y S K
  have eX : X = nb h (nv h ν k w) := st_VL h h4 m p p' ν e j k w
  have eY : Y = nb h (j k) := by
    have := st_DL h h4 m p p' ν e j (k + 1); simpa using this
  have eS : S = fun q => sumBits (bits3 (nb h (nv h ν k w))) (bits3 (nb h (j k))) (r3 h q) = true := by
    have := st_SM h h4 m p p' ν e j (k + 1) w; simpa using this
  have eK : K = fun q => carry (bits3 (nb h (nv h ν k w))) (bits3 (nb h (j k))) (r3 h q) = true := by
    have := st_SK h h4 m p p' ν e j (k + 1) w; simpa using this
  rw [eX, eY, eS, eK]
  apply add_exists h
  rw [num3_nb h (small_lt h4 (nv_bound hg k w)), num3_nb h (small_lt h4 (hg.all k hk).2.2.2.2.2.2.2.2.2.1)]
  exact small_sum_lt h4 (nv_bound hg k w) (hg.all k hk).2.2.2.2.2.2.2.2.2.1

include h4 in
theorem sumSem_St {k : ℕ} (hk : k ≤ m) :
    SumSem (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) := by
  intro w _
  obtain ⟨a1, a2, a3, a4, -⟩ := sum_St h h4 hg hk w
  exact ⟨a1, a2, a3, a4⟩

include h4 in
theorem hsum_St {k : ℕ} (hk : k ≤ m) : ∀ w, V1 (St h h4 m p p' ν e j k) .DF w →
    num3 (N1 (St h h4 m p p' ν e j (k + 1)) .SM w) =
      num3 (N1 (St h h4 m p p' ν e j k) .VL w) + num3 (N0 (St h h4 m p p' ν e j (k + 1)) .DL) :=
  fun w _ => (sum_St h h4 hg hk w).2.2.2.2

include h4 in
theorem guardSem_St {k : ℕ} (hk : k ≤ m) :
    GuardSem (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) := by
  have hdv := delV_St h h4 hg hk
  have hc := constOK_St h h4 m p p' ν e j k
  have hs := hsum_St h h4 hg hk
  intro n
  have eGT : ∀ x, V1 (St h h4 m p p' ν e j (k + 1)) .GT x ↔
      (treeG A (pos h x)).eval (νd h ν j k) := fun x => Iff.rfl
  have eGD : ∀ x, V1 (St h h4 m p p' ν e j (k + 1)) .GD x ↔
      ∀ z ∈ (treeG A (pos h x)).clocks, (νd h ν j k z).isSome := fun x => Iff.rfl
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · rw [eGT, eGD, treeG_other (pos h n) (by
      rw [el_pos]; intro hh
      rcases hh with hh | hh | hh <;> exact absurd (kd_unique h hn hh) (by decide))]
    simp [ClockCond.eval, ClockCond.clocks]
  · have := guard_atom h _ _ hc hs n hn
    rw [hdv] at this
    rw [eGT, eGD]
    exact ⟨this.2, this.1⟩
  · obtain ⟨-, -, l1, l2, -⟩ := fe_bin h (pos h n) (by rw [el_pos]; exact Or.inr (Or.inl hn))
    have fa := forall_children h n (Or.inr (Or.inl hn))
    rw [eGT, eGD, fa (fun l r => V1 _ .GT l ∧ V1 _ .GT r), fa (fun l r => V1 _ .GD l ∧ V1 _ .GD r),
      eGT, eGT, eGD, eGD, pos_el, pos_el, treeG_and h (pos h n) (by rw [el_pos]; exact hn)]
    simp [ClockCond.eval, ClockCond.clocks, or_imp, forall_and]
  · obtain ⟨-, -, l1, l2, -⟩ := fe_bin h (pos h n) (by rw [el_pos]; exact Or.inr (Or.inr hn))
    have fa := forall_children h n (Or.inr (Or.inr hn))
    rw [eGT, eGD, fa (fun l r => V1 _ .GT l ∨ V1 _ .GT r), fa (fun l r => V1 _ .GD l ∧ V1 _ .GD r),
      eGT, eGT, eGD, eGD, pos_el, pos_el, treeG_or h (pos h n) (by rw [el_pos]; exact hn)]
    simp [ClockCond.eval, ClockCond.clocks, or_imp, forall_and]

include h4 in
theorem eventSem_St (k : ℕ) : EventSem (St h h4 m p p' ν e j (k + 1)) :=
  eventSem_σE h (e k)

include h4 in
theorem predSem_St (k : ℕ) :
    PredSem (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) := by
  have hE := eventSem_σE h (e k)
  have hcP := constOK_Pc h h4
  have ePT : ∀ x, V1 (St h h4 m p p' ν e j (k + 1)) .PT x ↔
      Pred.Sat (evOf h (Pc0 h) (σE h (e k))) (treeP A (pos h x)) := fun x => Iff.rfl
  have eAttr : ∀ n, AttrSem (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) n ↔
      AttrSem (Pc0 h) (σE h (e k)) n := by
    intro n
    have e1 : N1 (St h h4 m p p' ν e j k) .CA = N1 (Pc0 h) .CA := by
      funext b; rw [st_CA, N1_CA h (Pc0 h) (fun _ => Iff.rfl)]
    simp only [AttrSem, e1]
    exact Iff.rfl
  intro n
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · rw [ePT, treeP_other (pos h n) (by
      rw [el_pos]; intro hh
      rcases hh with hh | hh | hh | hh <;> exact absurd (kd_unique h hn hh) (by decide))]
    trivial
  · rw [ePT, type_atom h _ _ hE n hn]; exact Iff.rfl
  · rw [ePT, attr_atom h _ _ hcP hE n hn, eAttr]; exact Iff.rfl
  · obtain ⟨-, -, l1, l2, -⟩ := fe_bin h (pos h n) (by rw [el_pos]; exact Or.inl hn)
    have fa := forall_children h n (Or.inl hn)
    rw [ePT, fa (fun l r => V1 _ .PT l ∧ V1 _ .PT r), ePT, ePT, pos_el, pos_el,
      treeP_inter h (pos h n) (by rw [el_pos]; exact hn)]
    rfl
  · obtain ⟨-, -, l1, -⟩ := fe_compl h (pos h n) (by rw [el_pos]; exact hn)
    have fa := forall_child h n hn
    rw [ePT, fa (fun c => ¬ V1 _ .PT c), ePT, pos_el, treeP_compl h (pos h n) (by rw [el_pos]; exact hn)]
    rfl

end Steps

theorem mem_labels (t w : A) : (pos h w).val ∈ (trE h t).labels ↔ R2 sLabel t w := by
  simp only [trE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [pos_injective h (Fin.ext e)] at hy
  · intro hw; exact ⟨w, hw, rfl⟩

section Final

variable (h4 : 4 ≤ nA A) {m : ℕ} {p p' : ℕ → ℕ} {ν : ℕ → Valuation} {τ τ' : ℕ → Transition}
  {e : ℕ → Event} {j : ℕ → ℕ} (hg : GPH h m p p' ν τ τ' e j)
include hg

include h4 in
theorem stepT_St {k : ℕ} (hk : k ≤ m) {t t' : A} (ht : Kd .trans t) (ht' : Kd .trans t')
    (hτ : τ k = trE h t) (hτ' : τ' k = trE h t') :
    StepT (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) t t' := by
  obtain ⟨-, -, hsrc, hsrc', hlab, -, hpr, hpr', -, -, hgu, hgu'⟩ := hg.all k hk
  rw [hτ] at hsrc hlab hpr hgu
  rw [hτ'] at hsrc' hlab hpr'
  rw [hτ'] at hgu'
  have hGD : ((Gr A : ℕ) : ℚ) * (Dst h : ℚ) = (Qst h : ℚ) := GD_eq h
  rw [hGD] at hgu hgu'
  have hfs := h.fields t ht
  have hfs' := h.fields t' ht'
  have hsrcE : ∀ {tt : A} {pk : ℕ} {P : A → Prop} (hu : Uniq sSrc tt)
      (hP : ∀ q, P q ↔ (pos h q).val = pk) (he : (trE h tt).src = pk),
      ∀ q, R2 sSrc tt q → P q := by
    intro tt pk P hu hP he q hq
    rw [hP, (uq_spec hu).2 q hq]; exact he
  have hroot : ∀ {tt : A} (hu : Uniq sPRoot tt) (hs : Pred.Sat (e k) (trE h tt).pred),
      ∀ r, R2 sPRoot tt r → V1 (St h h4 m p p' ν e j (k + 1)) .PT r := by
    intro tt hu hs r hr
    rw [(uq_spec hu).2 r hr]
    show Pred.Sat (evOf h (Pc0 h) (σE h (e k))) (treeP A (pos h (uq sPRoot tt)))
    rw [pred_agree h h4 (e k) _ (by rw [el_pos]; exact pn_root h (uq_spec hu).1)]
    exact hs
  have hgroot : ∀ {tt : A} (hu : Uniq sGRoot tt) (hs : ClockCond.Sat (νd h ν j k) (trE h tt).guard),
      ∀ g, R2 sGRoot tt g → V1 (St h h4 m p p' ν e j (k + 1)) .GT g ∧
        V1 (St h h4 m p p' ν e j (k + 1)) .GD g := by
    intro tt hu hs g hgg
    rw [(uq_spec hu).2 g hgg]
    exact ⟨hs.2, hs.1⟩
  refine ⟨ht, ht', hsrcE hfs.1 (fun q => Iff.rfl) hsrc, hsrcE hfs'.1 (fun q => Iff.rfl) hsrc',
    fun x => ?_, hroot hfs.2.2.1 hpr, hroot hfs'.2.2.1 hpr', hgroot hfs.2.2.2 hgu,
    hgroot hfs'.2.2.2 hgu', ?_⟩
  · rw [← mem_labels h t x, ← mem_labels h t' x, hlab]
  · rcases lt_or_eq_of_le hk with hk' | rfl
    · right
      obtain ⟨hres, hdst, hdst', hreg⟩ := hg.lt k hk'
      rw [hτ, hτ'] at hres
      rw [hτ] at hdst hreg
      rw [hτ'] at hdst'
      rw [hGD] at hreg
      have hres' : ∀ z, R2 sReset t z ↔ R2 sReset t' z := fun z => by
        rw [← mem_resets h t z, ← mem_resets h t' z, hres]
      have hdf : ∀ z, V1 (St h h4 m p p' ν e j (k + 1)) .DF z ↔
          V1 (St h h4 m p p' ν e j k) .DF z ∨ R2 sReset t z := by
        intro z
        show (ν (k + 1) (pos h z).val).isSome = true ↔ (ν k (pos h z).val).isSome = true ∨ _
        rw [← hreg.1 (pos h z).val]
        simp only [Valuation.reset, Valuation.add, mem_resets h]
        by_cases hr : R2 sReset t z
        · simp [hr]
        · simp [hr]
      have hreg' : RegEq (cD (St h h4 m p p' ν e j k)) (cM (St h h4 m p p' ν e j k))
          (Valuation.reset (trE h t).resets (delV (St h h4 m p p' ν e j k)
            (St h h4 m p p' ν e j (k + 1))))
          (encV (St h h4 m p p' ν e j (k + 1)) (cQ (St h h4 m p p' ν e j k))) := by
        rw [cD_St, cM_St, delV_St h h4 hg hk, cQ_St, encV_St h h4 hg (by omega : k + 1 ≤ m)]
        exact hreg
      refine ⟨fun ⟨z, hz⟩ => hz (hres' z), fun x hx => by
        have : k + 1 = m + 1 := hx
        omega, fun q => ?_, fun q => ?_, hdf, region_complete h _ _ (constOK_St h h4 m p p' ν e j k)
          t (hsum_St h h4 hg hk) hdf hreg'⟩
      · show (pos h q).val = p (k + 1) ↔ R2 sDst t q
        rw [← hdst]
        constructor
        · intro hq; rw [pos_injective h (Fin.ext hq)]; exact (uq_spec hfs.2.1).1
        · intro hq; rw [(uq_spec hfs.2.1).2 q hq]; rfl
      · show (pos h q).val = p' (k + 1) ↔ R2 sDst t' q
        rw [← hdst']
        constructor
        · intro hq; rw [pos_injective h (Fin.ext hq)]; exact (uq_spec hfs'.2.1).1
        · intro hq; rw [(uq_spec hfs'.2.1).2 q hq]; rfl
    · left
      have hne := hg.last
      rw [hτ, hτ'] at hne
      refine ⟨?_, initE h, rfl⟩
      by_contra hc
      exact hne (trE_resets h (fun z => by
        by_contra hz; exact hc ⟨z, hz⟩))

include h4 in
theorem step_St {k : ℕ} (hk : k ≤ m) :
    StepSem (St h h4 m p p' ν e j k) (St h h4 m p p' ν e j (k + 1)) := by
  obtain ⟨hτm, hτm', -⟩ := hg.all k hk
  obtain ⟨t, ht, hτ⟩ := (mem_trans_iff h _).mp hτm
  obtain ⟨t', ht', hτ'⟩ := (mem_trans_iff h _).mp hτm'
  refine ⟨⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, ?_, sumSem_St h h4 hg hk,
    eventSem_St h h4 hg k, predSem_St h h4 hg k, guardSem_St h h4 hg hk,
    t, t', stepT_St h h4 hg hk ht ht' hτ hτ'⟩
  have hj := (hg.all k hk).2.2.2.2.2.2.2.2.1
  have e1 : N0 (St h h4 m p p' ν e j (k + 1)) .DL = nb h (j k) := by
    have := st_DL h h4 m p p' ν e j (k + 1); simpa using this
  rw [e1]
  by_contra hc
  push_neg at hc
  have := (nz_iff h _).mp hc
  rw [num3_nb h (small_lt h4 (hg.all k hk).2.2.2.2.2.2.2.2.2.1)] at this
  omega

include h4 in
theorem src_St (hwf : A ⊨ wfSentence) : SrcSem (St h h4 m p p' ν e j 0) := by
  refine Or.inr ⟨hwf, ⟨fun q => ?_, fun q => ?_, fun z => ?_, fun x hx => ?_⟩, ?_, fun a ha => ?_⟩
  · show (pos h q).val = p 0 ↔ R1 sInit q
    rw [hg.p0, init_eq h]
    constructor
    · intro hq; rw [pos_injective h (Fin.ext hq)]; exact (initE_spec h).1
    · intro hq; rw [(initE_spec h).2 q hq]
  · show (pos h q).val = p' 0 ↔ R1 sInit q
    rw [hg.p'0, init_eq h]
    constructor
    · intro hq; rw [pos_injective h (Fin.ext hq)]; exact (initE_spec h).1
    · intro hq; rw [(initE_spec h).2 q hq]
  · show ¬ (ν 0 (pos h z).val).isSome = true
    simp [hg.ν0, Valuation.empty]
  · have : (0 : ℕ) = m + 1 := hx
    omega
  · rw [st_QB]
    by_contra hc
    push_neg at hc
    have := (nz_iff h _).mp hc
    rw [num3_nb h (Qst_lt h h4)] at this
    exact absurd this (Qst_pos h).ne'
  · have hm : a ∈ atoms A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    obtain ⟨e1, e2, e3, e4⟩ := st_T h h4 m p p' ν e j 0 a
    rw [st_QA, st_QB, e1, e2, e3, e4, st_CA]
    refine ⟨H1c h h4 a hm, H2c h h4 a hm, fun hc q hq => ?_⟩
    have := (lozero_iff h (nb h (Cst h a))).mpr (by
      rw [num3_nb h (Cst_lt h h4 a)]
      exact Nat.eq_zero_of_dvd_of_lt (by
        have := Gr_dvd_Cst h hm
        exact (Nat.dvd_iff_mod_eq_zero).mp this ▸ dvd_zero _) (Nat.mod_lt _ (by positivity)))
    exact this q hq

include h4 in
theorem tgt_St : TgtSem (St h h4 m p p' ν e j (m + 1)) :=
  Or.inr ⟨initE h, rfl⟩

include h4 in
theorem reach_St [LinearOrder A] :
    ∀ k ≤ m + 1, wSpec.Reach (A := A) (St h h4 m p p' ν e j 0) (St h h4 m p p' ν e j k) := by
  intro k
  induction k with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro hk
    exact (ih (by omega)).tail ((wSpec_step _ _).mpr (step_St h h4 hg (by omega)))

end Final

/-- **Completeness of the walk.** -/
theorem comp_main [LinearOrder A] (hwf : A ⊨ wfSentence) (hb : BadPath (TA A)) :
    wSpec.Accepts A := by
  have h := wfP_iff.mp hwf
  obtain ⟨m0, p0, p0', ν0, τ0, τ0', e0, δ0, -, -, -, hall0, -, -⟩ := id hb
  obtain ⟨t0, ht0, -⟩ := (mem_trans_iff h _).mp (hall0 0 (Nat.zero_le _)).1
  obtain ⟨h4, hcl⟩ := room_of_trans h t0 ht0
  have hD : (0 : ℚ) < (Dst h : ℚ) := by exact_mod_cast Dst_pos h
  have hGe : Even (Gr A) := by
    simp only [Gr]; exact (Nat.even_pow' (by omega)).mpr even_two
  have hG : 2 * ((Finset.range (TA A).numClocks).card + 1) ≤ Gr A := by
    rw [Finset.card_range]
    exact (two_mul_le_pow _).trans (Nat.pow_le_pow_right (by norm_num) hcl)
  have hZ : ∀ τ ∈ (TA A).trans, τ.resets ⊆ Finset.range (TA A).numClocks :=
    fun τ hτ => ((TA_wf h).2.2 τ hτ).2.2.2.1
  have hgp := grid_of_bad hD hGe _ hG hZ (guardsInt_st h) hb
  obtain ⟨m, p, p', ν, τ, τ', e, j, hp0, hp'0, hν0, hgrid, hall, hlt, hm⟩ := hgp
  have hg : GPH h m p p' ν τ τ' e j := ⟨hp0, hp'0, hν0, hgrid, hall, hlt, hm⟩
  exact ⟨St h h4 m p p' ν e j 0, St h h4 m p p' ν e j (m + 1),
    (wSpec_src _).mpr (src_St h h4 hg hwf), (wSpec_tgt _).mpr (tgt_St h h4 hg),
    reach_St h h4 hg (m + 1) le_rfl⟩

end Proof
