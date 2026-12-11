import Problem
import Proof.NTerm

/-!
# Compiling polynomial equations into filter formulas

Following the translation `r` in the proof of Proposition 15: every subterm of a polynomial
gets a positional marker, and the formula states with `␣ ≈ ␣ + ␣`, `␣ ≈ ␣ · ␣` and `␣ ≈ n`
atoms that the value at each marker is the value of its subterm.
-/

open Problem

namespace H10

/-- Markers mentioned in an atom. -/
def atomMarkers : FilterAtom → List ℕ
  | .add i j l => [i, j, l]
  | .mul i j l => [i, j, l]
  | .eqNat _ i => [i]

/-- Markers mentioned in a formula. -/
def fmarkers : Formula → List ℕ
  | .atom a => atomMarkers a
  | .top => []
  | .bot => []
  | .and F G => fmarkers F ++ fmarkers G
  | .or F G => fmarkers F ++ fmarkers G

theorem atom_holds_congr {k : ℕ} (a : FilterAtom) (c c' : Fin k → Const)
    (h : ∀ m ∈ atomMarkers a, markerVal c m = markerVal c' m) : a.Holds c ↔ a.Holds c' := by
  cases a with
  | add i j l =>
    simp only [atomMarkers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [FilterAtom.Holds, h.1, h.2.1, h.2.2]
  | mul i j l =>
    simp only [atomMarkers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [FilterAtom.Holds, h.1, h.2.1, h.2.2]
  | eqNat n i =>
    simp only [atomMarkers, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h
    simp only [FilterAtom.Holds, h]

theorem holds_congr {k : ℕ} (F : Formula) (c c' : Fin k → Const)
    (h : ∀ m ∈ fmarkers F, markerVal c m = markerVal c' m) : F.Holds c ↔ F.Holds c' := by
  induction F with
  | atom a => exact atom_holds_congr a c c' h
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | and F G ihF ihG =>
    simp only [Formula.Holds]
    rw [ihF fun m hm => h m (by simp [fmarkers, hm]), ihG fun m hm => h m (by simp [fmarkers, hm])]
  | or F G ihF ihG =>
    simp only [Formula.Holds]
    rw [ihF fun m hm => h m (by simp [fmarkers, hm]), ihG fun m hm => h m (by simp [fmarkers, hm])]

theorem wellFormed_of_markers {k : ℕ} (F : Formula) (h : ∀ m ∈ fmarkers F, MarkerOk k m) :
    F.WellFormed k := by
  induction F with
  | atom a =>
    cases a <;> simp_all [fmarkers, atomMarkers, Formula.WellFormed, FilterAtom.WellFormed]
  | top => trivial
  | bot => trivial
  | and F G ihF ihG =>
    exact ⟨ihF fun m hm => h m (by simp [fmarkers, hm]), ihG fun m hm => h m (by simp [fmarkers, hm])⟩
  | or F G ihF ihG =>
    exact ⟨ihF fun m hm => h m (by simp [fmarkers, hm]), ihG fun m hm => h m (by simp [fmarkers, hm])⟩

/-- Compile a term, given the markers `mk` of its variables and the next free marker.
Returns the formula, the marker holding the value of the term, and the next free marker. -/
def comp {γ : Type} (mk : γ → ℕ) : NTerm γ → ℕ → Formula × ℕ × ℕ
  | .var x, nx => (.top, mk x, nx)
  | .const n, nx => (.atom (.eqNat n nx), nx, nx + 1)
  | .add P Q, nx =>
    let r1 := comp mk P nx
    let r2 := comp mk Q r1.2.2
    (.and r1.1 (.and r2.1 (.atom (.add r2.2.2 r1.2.1 r2.2.1))), r2.2.2, r2.2.2 + 1)
  | .mul P Q, nx =>
    let r1 := comp mk P nx
    let r2 := comp mk Q r1.2.2
    (.and r1.1 (.and r2.1 (.atom (.mul r2.2.2 r1.2.1 r2.2.1))), r2.2.2, r2.2.2 + 1)

/-- Numeric value of marker `m` (`0` if it is not a number). -/
def valOf {k : ℕ} (c : Fin k → Const) (m : ℕ) : ℕ :=
  match markerVal c m with
  | some (.num a) => a
  | _ => 0

theorem valOf_eq {k : ℕ} {c : Fin k → Const} {m a : ℕ} (h : markerVal c m = some (.num a)) :
    valOf c m = a := by
  simp [valOf, h]

/-- Soundness of the compilation. -/
theorem comp_sound {γ : Type} (mk : γ → ℕ) {k : ℕ} (c : Fin k → Const) :
    ∀ (P : NTerm γ) (nx : ℕ), (comp mk P nx).1.Holds c →
      ∀ a, markerVal c (comp mk P nx).2.1 = some (.num a) → a = P.eval fun x => valOf c (mk x)
  | .var x, nx, _, a, h => (valOf_eq h).symm
  | .const n, nx, hF, a, h => by
    simp only [comp, Formula.Holds, FilterAtom.Holds] at hF h
    rw [hF] at h
    simp only [Option.some.injEq, Const.num.injEq] at h
    simp [NTerm.eval, h]
  | .add P Q, nx, hF, a, h => by
    simp only [comp, Formula.Holds, FilterAtom.Holds] at hF h
    obtain ⟨h1, h2, a', b, d, ha, hb, hd, e⟩ := hF
    rw [ha] at h
    simp only [Option.some.injEq, Const.num.injEq] at h
    rw [NTerm.eval, ← comp_sound mk c P nx h1 b hb, ← comp_sound mk c Q _ h2 d hd, ← h, e]
  | .mul P Q, nx, hF, a, h => by
    simp only [comp, Formula.Holds, FilterAtom.Holds] at hF h
    obtain ⟨h1, h2, a', b, d, ha, hb, hd, e⟩ := hF
    rw [ha] at h
    simp only [Option.some.injEq, Const.num.injEq] at h
    rw [NTerm.eval, ← comp_sound mk c P nx h1 b hb, ← comp_sound mk c Q _ h2 d hd, ← h, e]

/-- Marker bookkeeping of the compilation. -/
theorem comp_markers {γ : Type} (mk : γ → ℕ) :
    ∀ (P : NTerm γ) (nx : ℕ), 1 ≤ nx → (∀ x ∈ P.vars, 1 ≤ mk x ∧ mk x < nx) →
      nx ≤ (comp mk P nx).2.2 ∧ 1 ≤ (comp mk P nx).2.1 ∧
      (comp mk P nx).2.1 < (comp mk P nx).2.2 ∧
      ∀ m ∈ fmarkers (comp mk P nx).1, 1 ≤ m ∧ m < (comp mk P nx).2.2
  | .var x, nx, h1, hv => by
    have := hv x (by simp [NTerm.vars])
    simp only [comp, fmarkers, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    omega
  | .const n, nx, h1, _ => by
    simp only [comp, fmarkers, atomMarkers, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq]
    omega
  | .add P Q, nx, h1, hv => by
    have ih1 := comp_markers mk P nx h1 fun x hx => hv x (by simp [NTerm.vars, hx])
    have ih2 := comp_markers mk Q (comp mk P nx).2.2 (by omega) fun x hx => by
      have := hv x (by simp [NTerm.vars, hx]); omega
    simp only [comp, fmarkers, atomMarkers, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro m hm
    rcases hm with hm | hm | hm
    · have := ih1.2.2.2 m hm; omega
    · have := ih2.2.2.2 m hm; omega
    · rcases hm with rfl | rfl | rfl <;> omega
  | .mul P Q, nx, h1, hv => by
    have ih1 := comp_markers mk P nx h1 fun x hx => hv x (by simp [NTerm.vars, hx])
    have ih2 := comp_markers mk Q (comp mk P nx).2.2 (by omega) fun x hx => by
      have := hv x (by simp [NTerm.vars, hx]); omega
    simp only [comp, fmarkers, atomMarkers, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro m hm
    rcases hm with hm | hm | hm
    · have := ih1.2.2.2 m hm; omega
    · have := ih2.2.2.2 m hm; omega
    · rcases hm with rfl | rfl | rfl <;> omega

/-- The tuple of `C^k` given by numeric values of markers `1, …, k`. -/
def tup (k : ℕ) (g : ℕ → ℕ) : Fin k → Const := fun i => .num (g (i.1 + 1))

theorem markerVal_tup {k : ℕ} (g : ℕ → ℕ) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ k) :
    markerVal (tup k g) m = some (.num (g m)) := by
  unfold markerVal
  split_ifs with h
  · simp only [tup, Option.some.injEq, Const.num.injEq]; congr 1; omega
  · exact absurd ⟨h1, h2⟩ h

/-- Completeness of the compilation. -/
theorem comp_complete {γ : Type} (mk : γ → ℕ) (k : ℕ) :
    ∀ (P : NTerm γ) (nx : ℕ), 1 ≤ nx → (∀ x ∈ P.vars, 1 ≤ mk x ∧ mk x < nx) →
      (comp mk P nx).2.2 ≤ k + 1 → ∀ g : ℕ → ℕ, ∃ g' : ℕ → ℕ, (∀ m < nx, g' m = g m) ∧
        (comp mk P nx).1.Holds (tup k g') ∧
        g' (comp mk P nx).2.1 = P.eval fun x => g (mk x)
  | .var x, nx, h1, hv, hk, g => ⟨g, fun _ _ => rfl, trivial, rfl⟩
  | .const n, nx, h1, hv, hk, g => by
    refine ⟨Function.update g nx n, fun m hm => by simp [Function.update, show m ≠ nx by omega],
      ?_, by simp [comp, NTerm.eval]⟩
    simp only [comp, Formula.Holds, FilterAtom.Holds]
    simp only [comp] at hk
    rw [markerVal_tup _ h1 (by omega)]
    simp
  | .add P Q, nx, h1, hv, hk, g => by
    have hv1 : ∀ x ∈ P.vars, 1 ≤ mk x ∧ mk x < nx := fun x hx => hv x (by simp [NTerm.vars, hx])
    have m1 := comp_markers mk P nx h1 hv1
    have hv2 : ∀ x ∈ Q.vars, 1 ≤ mk x ∧ mk x < (comp mk P nx).2.2 := fun x hx => by
      have := hv x (by simp [NTerm.vars, hx]); omega
    have m2 := comp_markers mk Q _ (by omega) hv2
    simp only [comp] at hk
    obtain ⟨g1, a1, f1, o1⟩ := comp_complete mk k P nx h1 hv1 (by omega) g
    obtain ⟨g2, a2, f2, o2⟩ := comp_complete mk k Q _ (by omega) hv2 (by omega) g1
    set n2 := (comp mk Q (comp mk P nx).2.2).2.2
    refine ⟨Function.update g2 n2 (g2 (comp mk P nx).2.1 + g2 (comp mk Q (comp mk P nx).2.2).2.1),
      fun m hm => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), a2 m (by omega), a1 m hm]
    · simp only [comp, Formula.Holds]
      refine ⟨(holds_congr _ _ _ fun m hm => ?_).1 f1, (holds_congr _ _ _ fun m hm => ?_).1 f2, ?_⟩
      · have := m1.2.2.2 m hm
        rw [markerVal_tup _ this.1 (by omega), markerVal_tup _ this.1 (by omega),
          Function.update_of_ne (by omega), a2 m (by omega)]
      · have := m2.2.2.2 m hm
        rw [markerVal_tup _ this.1 (by omega), markerVal_tup _ this.1 (by omega),
          Function.update_of_ne (by omega)]
      · simp only [FilterAtom.Holds]
        refine ⟨_, _, _, markerVal_tup _ (by omega) (by omega),
          markerVal_tup _ (by omega) (by omega), markerVal_tup _ (by omega) (by omega), ?_⟩
        rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp only [comp, NTerm.eval]
      rw [a2 _ m1.2.2.1, o1, o2, show (comp mk Q (comp mk P nx).2.2).2.2 = n2 from rfl,
        Function.update_self]
      congr 1
      exact NTerm.eval_congr Q _ _ fun x hx => a1 _ (hv x (by simp [NTerm.vars, hx])).2
  | .mul P Q, nx, h1, hv, hk, g => by
    have hv1 : ∀ x ∈ P.vars, 1 ≤ mk x ∧ mk x < nx := fun x hx => hv x (by simp [NTerm.vars, hx])
    have m1 := comp_markers mk P nx h1 hv1
    have hv2 : ∀ x ∈ Q.vars, 1 ≤ mk x ∧ mk x < (comp mk P nx).2.2 := fun x hx => by
      have := hv x (by simp [NTerm.vars, hx]); omega
    have m2 := comp_markers mk Q _ (by omega) hv2
    simp only [comp] at hk
    obtain ⟨g1, a1, f1, o1⟩ := comp_complete mk k P nx h1 hv1 (by omega) g
    obtain ⟨g2, a2, f2, o2⟩ := comp_complete mk k Q _ (by omega) hv2 (by omega) g1
    set n2 := (comp mk Q (comp mk P nx).2.2).2.2
    refine ⟨Function.update g2 n2 (g2 (comp mk P nx).2.1 * g2 (comp mk Q (comp mk P nx).2.2).2.1),
      fun m hm => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), a2 m (by omega), a1 m hm]
    · simp only [comp, Formula.Holds]
      refine ⟨(holds_congr _ _ _ fun m hm => ?_).1 f1, (holds_congr _ _ _ fun m hm => ?_).1 f2, ?_⟩
      · have := m1.2.2.2 m hm
        rw [markerVal_tup _ this.1 (by omega), markerVal_tup _ this.1 (by omega),
          Function.update_of_ne (by omega), a2 m (by omega)]
      · have := m2.2.2.2 m hm
        rw [markerVal_tup _ this.1 (by omega), markerVal_tup _ this.1 (by omega),
          Function.update_of_ne (by omega)]
      · simp only [FilterAtom.Holds]
        refine ⟨_, _, _, markerVal_tup _ (by omega) (by omega),
          markerVal_tup _ (by omega) (by omega), markerVal_tup _ (by omega) (by omega), ?_⟩
        rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp only [comp, NTerm.eval]
      rw [a2 _ m1.2.2.1, o1, o2, show (comp mk Q (comp mk P nx).2.2).2.2 = n2 from rfl,
        Function.update_self]
      congr 1
      exact NTerm.eval_congr Q _ _ fun x hx => a1 _ (hv x (by simp [NTerm.vars, hx])).2

end H10
