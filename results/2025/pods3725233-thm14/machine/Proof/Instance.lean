import Proof.Basic

namespace NormalBoundHardness

open Problem Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- The set of positions where a Boolean vector is `true`. -/
def setOf (n : ℕ) (v : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v.getD i false = true)

/-- A degree constraint from its plain data. -/
def ofRawDC (n : ℕ) (r : Spec.RawDC) : DegreeConstraint n :=
  ⟨setOf n r.1, setOf n r.2.1, r.2.2.1, r.2.2.2⟩

/-- The reduction from NAE-SAT. -/
def red (φ : CNF ℕ) : Instance :=
  ⟨slots φ + slots φ, (rawConstraints φ).map (ofRawDC (slots φ + slots φ)), 2, 1⟩

@[simp] theorem mem_setOf {n : ℕ} {v : List Bool} {i : Fin n} :
    i ∈ setOf n v ↔ v.getD i false = true := by
  simp [setOf]

theorem charVec_setOf {n : ℕ} {v : List Bool} (h : v.length = n) :
    Spec.charVec (setOf n v) = v := by
  apply List.ext_getElem
  · simp [Spec.length_charVec, h]
  · intro i h1 h2
    simp [Spec.charVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem length_unitVec (m j : ℕ) (p : Bool) : (unitVec m j p).length = m + m := by
  simp [unitVec]; omega

theorem length_pairVec (m j : ℕ) : (pairVec m j).length = m + m := by
  simp [pairVec]; omega

theorem length_clauseVec (φ : CNF ℕ) (C : Clause ℕ) (p : Bool) :
    (clauseVec φ C p).length = slots φ + slots φ := by
  simp [clauseVec, slots]; omega

theorem length_rawConstraints (φ : CNF ℕ) :
    ∀ r ∈ rawConstraints φ, r.1.length = slots φ + slots φ ∧
      r.2.1.length = slots φ + slots φ := by
  intro r hr
  simp only [rawConstraints, capDCs, pairDCs, clauseDCs, List.mem_append, List.mem_map,
    List.mem_range] at hr
  rcases hr with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | (⟨C, _, rfl⟩ | ⟨C, _, rfl⟩) <;>
    simp [length_unitVec, length_pairVec, length_clauseVec]

theorem toRaw_red (φ : CNF ℕ) : Spec.toRaw (red φ) = rawF φ := by
  simp only [Spec.toRaw, red, rawF, List.map_map, Prod.mk.injEq, and_true, true_and]
  conv_rhs => rw [← List.map_id (rawConstraints φ)]
  apply List.map_congr_left
  intro r hr
  obtain ⟨h1, h2⟩ := length_rawConstraints φ r hr
  obtain ⟨a, b, c, d⟩ := r
  simp [Spec.dcRaw, ofRawDC, charVec_setOf h1, charVec_setOf h2]

theorem computableInPolyTime_red : ComputableInPolyTime red encCNF Spec.enc := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hrawF
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a => ?_⟩
  have : Spec.enc (red a) = Spec.encRaw (rawF a) := by
    simp [Spec.enc, toRaw_red]
  rw [this]
  exact htm a

end NormalBoundHardness
