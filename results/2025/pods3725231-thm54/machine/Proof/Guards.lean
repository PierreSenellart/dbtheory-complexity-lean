import Proof.Region

/-!
# Guards under region equivalence

Clock values are scaled by the product `D` of the denominators of the guard constants, so that
every constant becomes an integer at most `K`.
-/

namespace Memb

open Problem Hard

/-- Scaling of the clock values. -/
def scaleV (D : ℚ) (ν : Valuation) : Valuation := fun z => (ν z).map (· * D)

theorem scaleV_add (D : ℚ) (ν : Valuation) (δ : ℚ) :
    scaleV D (ν.add δ) = (scaleV D ν).add (δ * D) := by
  funext z; simp only [scaleV, Valuation.add_apply, Option.map_map]
  congr 1; funext a; simp; ring

theorem scaleV_reset (D : ℚ) (Z : Finset ℕ) (ν : Valuation) :
    scaleV D (Valuation.reset Z ν) = Valuation.reset Z (scaleV D ν) := by
  funext z; simp only [scaleV, Valuation.reset_apply]; split_ifs <;> simp

theorem scaleV_empty (D : ℚ) : scaleV D Valuation.empty = Valuation.empty := by
  funext z; simp [scaleV]

theorem scaleV_nonneg {D : ℚ} (hD : 0 ≤ D) {ν : Valuation} (h : NonNeg ν) :
    NonNeg (scaleV D ν) := by
  intro z a ha
  simp only [scaleV, Option.map_eq_some_iff] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact mul_nonneg (h z b hb) hD

theorem scaleV_scaleV (D E : ℚ) (ν : Valuation) : scaleV D (scaleV E ν) = scaleV (E * D) ν := by
  funext z; simp only [scaleV, Option.map_map]; congr 1; funext a; simp; ring

theorem scaleV_one (ν : Valuation) : scaleV 1 ν = ν := by
  funext z; simp [scaleV]

/-- The atoms of a clock condition. -/
def _root_.Problem.ClockCond.atoms : ClockCond → List (ℕ × Cmp × ℕ × ℕ)
  | .top => []
  | .atom z op num den => [(z, op, num, den)]
  | .and γ₁ γ₂ => γ₁.atoms ++ γ₂.atoms
  | .or γ₁ γ₂ => γ₁.atoms ++ γ₂.atoms

/-- The atoms of a clock condition are on clocks below `N`, with positive denominators, and
their constants scaled by `D` are integers at most `K`. -/
def GoodAtom (N K D : ℕ) (a : ℕ × Cmp × ℕ × ℕ) : Prop :=
  a.1 < N ∧ 0 < a.2.2.2 ∧ ∃ c : ℕ, c ≤ K ∧ ((a.2.2.1 : ℚ) / a.2.2.2) * D = c

theorem mem_clocks_of {γ : ClockCond} {z : ℕ} (h : z ∈ γ.clocks) :
    ∃ a ∈ γ.atoms, a.1 = z := by
  induction γ with
  | top => simp [ClockCond.clocks] at h
  | atom z' op num den =>
    simp only [ClockCond.clocks, Finset.mem_singleton] at h
    exact ⟨(z', op, num, den), by simp [ClockCond.atoms], h.symm⟩
  | and γ₁ γ₂ ih₁ ih₂ | or γ₁ γ₂ ih₁ ih₂ =>
    simp only [ClockCond.clocks, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨a, ha, e⟩ := ih₁ h; exact ⟨a, by simp [ClockCond.atoms, ha], e⟩
    · obtain ⟨a, ha, e⟩ := ih₂ h; exact ⟨a, by simp [ClockCond.atoms, ha], e⟩

theorem cmp_scale (op : Cmp) {a c D : ℚ} (hD : 0 < D) :
    op.holds a c ↔ op.holds (a * D) (c * D) := by
  cases op <;> simp only [Cmp.holds, ge_iff_le, gt_iff_lt]
  · constructor
    · rintro rfl; rfl
    · intro h; exact mul_right_cancel₀ hD.ne' h
  · exact (mul_lt_mul_iff_left₀ hD).symm
  · exact (mul_le_mul_iff_left₀ hD).symm
  · exact (mul_le_mul_iff_left₀ hD).symm
  · exact (mul_lt_mul_iff_left₀ hD).symm

/-- **Guards are preserved by region equivalence** of the scaled valuations. -/
theorem sat_transfer {N K D : ℕ} (hD : 0 < D) {γ : ClockCond}
    (hγ : ∀ a ∈ γ.atoms, GoodAtom N K D a) {ν μ : Valuation}
    (h : RR N K (scaleV D ν) (scaleV D μ)) : ClockCond.Sat ν γ ↔ ClockCond.Sat μ γ := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hsome : ∀ z, z < N → ((ν z).isSome ↔ (μ z).isSome) := by
    intro z hz; have := h.1 z hz; simpa [scaleV] using this
  have heval : ClockCond.eval ν γ ↔ ClockCond.eval μ γ := by
    induction γ with
    | top => exact Iff.rfl
    | atom z op num den =>
      obtain ⟨hz, hden, c, hcK, hc⟩ := hγ (z, op, num, den) (by simp [ClockCond.atoms])
      simp only [ClockCond.eval]
      have key : ∀ a b, ν z = some a → μ z = some b →
          (op.holds a ((num : ℚ) / den) ↔ op.holds b ((num : ℚ) / den)) := by
        intro a b ha hb
        rw [cmp_scale op hDq, cmp_scale op hDq (a := b), hc]
        exact h.atom hz (by simp [scaleV, ha]) (by simp [scaleV, hb]) c hcK op
      constructor
      · rintro ⟨a, ha, hop⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hsome z hz).mp (by rw [ha]; rfl))
        exact ⟨b, hb, (key a b ha hb).mp hop⟩
      · rintro ⟨b, hb, hop⟩
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hsome z hz).mpr (by rw [hb]; rfl))
        exact ⟨a, ha, (key a b ha hb).mpr hop⟩
    | and γ₁ γ₂ ih₁ ih₂ =>
      simp only [ClockCond.eval]
      rw [ih₁ (fun a ha => hγ a (by simp [ClockCond.atoms, ha])),
        ih₂ (fun a ha => hγ a (by simp [ClockCond.atoms, ha]))]
    | or γ₁ γ₂ ih₁ ih₂ =>
      simp only [ClockCond.eval]
      rw [ih₁ (fun a ha => hγ a (by simp [ClockCond.atoms, ha])),
        ih₂ (fun a ha => hγ a (by simp [ClockCond.atoms, ha]))]
  unfold ClockCond.Sat
  rw [heval]
  refine and_congr ⟨fun hd z hz => ?_, fun hd z hz => ?_⟩ Iff.rfl
  · obtain ⟨a, ha, rfl⟩ := mem_clocks_of hz
    exact (hsome _ (hγ a ha).1).mp (hd _ hz)
  · obtain ⟨a, ha, rfl⟩ := mem_clocks_of hz
    exact (hsome _ (hγ a ha).1).mpr (hd _ hz)

/-! ### The constants of an instance -/

/-- The atoms of the guards of an instance. -/
def gAtoms (T : Instance) : List (ℕ × Cmp × ℕ × ℕ) := T.trans.flatMap fun τ => τ.guard.atoms

/-- The product of the denominators of the guard constants. -/
def DD (T : Instance) : ℕ := ((gAtoms T).map fun a => a.2.2.2).prod

/-- A bound on the scaled guard constants. -/
def KK (T : Instance) : ℕ := DD T * ((gAtoms T).map fun a => a.2.2.1).sum

theorem atoms_wf {γ : ClockCond} (h : γ.WellFormed) : ∀ a ∈ γ.atoms, 0 < a.2.2.2 := by
  induction γ with
  | top => simp [ClockCond.atoms]
  | atom z op num den =>
    simp only [ClockCond.atoms, List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl; exact Nat.pos_of_ne_zero h
  | and γ₁ γ₂ ih₁ ih₂ | or γ₁ γ₂ ih₁ ih₂ =>
    simp only [ClockCond.atoms, List.mem_append]
    rintro a (ha | ha)
    · exact ih₁ h.1 a ha
    · exact ih₂ h.2 a ha

theorem atoms_clocks {γ : ClockCond} : ∀ a ∈ γ.atoms, a.1 ∈ γ.clocks := by
  induction γ with
  | top => simp [ClockCond.atoms]
  | atom z op num den => simp [ClockCond.atoms, ClockCond.clocks]
  | and γ₁ γ₂ ih₁ ih₂ | or γ₁ γ₂ ih₁ ih₂ =>
    simp only [ClockCond.atoms, List.mem_append, ClockCond.clocks, Finset.mem_union]
    rintro a (ha | ha)
    · exact Or.inl (ih₁ a ha)
    · exact Or.inr (ih₂ a ha)

theorem DD_pos {T : Instance} (hT : T.WellFormed) : 0 < DD T := by
  unfold DD
  apply List.prod_pos
  intro d hd
  simp only [List.mem_map, gAtoms, List.mem_flatMap] at hd
  obtain ⟨a, ⟨τ, hτ, ha⟩, rfl⟩ := hd
  exact atoms_wf (hT.2.2 τ hτ).2.2.2.2.2.1 a ha

theorem goodAtom {T : Instance} (hT : T.WellFormed) {τ : Transition} (hτ : τ ∈ T.trans) :
    ∀ a ∈ τ.guard.atoms, GoodAtom T.numClocks (KK T) (DD T) a := by
  intro a ha
  have hmem : a ∈ gAtoms T := by simp only [gAtoms, List.mem_flatMap]; exact ⟨τ, hτ, ha⟩
  have hden := atoms_wf (hT.2.2 τ hτ).2.2.2.2.2.1 a ha
  refine ⟨?_, hden, ?_⟩
  · have := (hT.2.2 τ hτ).2.2.2.2.1 (atoms_clocks a ha)
    simpa using this
  · have hdvd : a.2.2.2 ∣ DD T := List.dvd_prod (List.mem_map.mpr ⟨a, hmem, rfl⟩)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨a.2.2.1 * q, ?_, ?_⟩
    · unfold KK
      have h1 : a.2.2.1 ≤ ((gAtoms T).map fun a => a.2.2.1).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨a, hmem, rfl⟩)
      have h2 : q ≤ DD T := by
        rw [hq]; exact Nat.le_mul_of_pos_left q hden
      calc a.2.2.1 * q ≤ ((gAtoms T).map fun a => a.2.2.1).sum * DD T :=
            Nat.mul_le_mul h1 h2
        _ = _ := Nat.mul_comm _ _
    · rw [hq]; push_cast
      have : (a.2.2.2 : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
      field_simp

end Memb
