import Proof.Program

/-!
# The program is a connected linear monadic plain datalog query
-/

namespace Proof

open Problem

variable {W : ℕ} {init : List Bool} {cls : List (List (ℕ × Bool))}

/-- Relation names that may be IDB. -/
def IdbName (p : ℕ) : Prop := (∃ j, p = pH j) ∨ p = pGoal

theorem idbName_of_isIDB {p : ℕ} (h : IsIDB (prog W init cls) p) : IdbName p := by
  obtain ⟨r, hr, rfl⟩ := h
  rcases mem_prog.1 hr with ⟨j, hj, b, rfl⟩ | rfl | rfl | rfl | ⟨⟨n, b, rfl⟩, -⟩ | ⟨pat, -, rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl ⟨0, rfl⟩

@[simp] theorem not_idbName_pLab (n : ℕ) (b : Bool) : ¬ IdbName (pLab n b) := by
  rintro (⟨j, h⟩ | h)
  · exact pH_ne_pLab j n b h.symm
  · exact pGoal_ne_pLab n b h.symm

@[simp] theorem not_idbName_pNext : ¬ IdbName pNext := by
  rintro (⟨j, h⟩ | h)
  · exact pH_ne_pNext j h.symm
  · exact pGoal_ne_pNext h.symm

@[simp] theorem not_idbName_pStop : ¬ IdbName pStop := by
  rintro (⟨j, h⟩ | h)
  · exact pH_ne_pStop j h.symm
  · exact pGoal_ne_pStop h.symm

@[simp] theorem idbName_pH (j : ℕ) : IdbName (pH j) := Or.inl ⟨j, rfl⟩

/-- The arity of a relation name of the program. -/
def arity (p : ℕ) : ℕ := if p = pNext then 2 else 1

theorem arity_atoms {a : Atom} (ha : a ∈ programAtoms (prog W init cls)) :
    a.args.length = arity a.pred := by
  simp only [programAtoms, List.mem_flatMap, List.mem_cons] at ha
  obtain ⟨r, hr, ha⟩ := ha
  rcases mem_prog.1 hr with ⟨j, hj, b, rfl⟩ | rfl | rfl | rfl | ⟨⟨n, b, rfl⟩, -⟩ | ⟨pat, -, rfl⟩
  · simp only [chainRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [arity]
  · simp only [stepRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [arity]
  · simp only [stopRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [arity]
  · simp only [goalRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [arity]
  · simp only [initRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [arity]
  · simp only [patRule, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | rfl | ⟨l, -, rfl⟩ <;> simp [arity, labAtom]

/-- A rule body over the variables `0` and `1`, with an atom containing both when `1` occurs,
is connected. -/
theorem connected_of {r : Rule} (h01 : ∀ v ∈ bodyVars r.body, v = 0 ∨ v = 1)
    (hlink : 1 ∈ bodyVars r.body → ∃ a ∈ r.body, 0 ∈ a.args ∧ 1 ∈ a.args) :
    RuleConnected r := by
  intro u hu v hv
  rcases h01 u hu with rfl | rfl <;> rcases h01 v hv with rfl | rfl
  · exact .refl
  · obtain ⟨a, ha, h0, h1⟩ := hlink hv
    exact .single ⟨a, ha, h0, h1⟩
  · obtain ⟨a, ha, h0, h1⟩ := hlink hu
    exact .single ⟨a, ha, h1, h0⟩
  · exact .refl

theorem wellFormed_inst : WellFormed (inst W init cls) := by
  refine ⟨fun a ha b hb hab => ?_, fun r hr => ?_, ⟨goalRule, ?_, rfl⟩⟩
  · rw [arity_atoms ha, arity_atoms hb, hab]
  · have hlin : ∀ body : List Atom, (∀ a ∈ body, ∀ b ∈ body, IdbName a.pred → IdbName b.pred →
        a = b) → RuleLinear (prog W init cls) ⟨r.head, body⟩ := fun body h a ha b hb hia hib =>
      h a ha b hb (idbName_of_isIDB hia) (idbName_of_isIDB hib)
    rcases mem_prog.1 hr with ⟨j, hj, b, rfl⟩ | rfl | rfl | rfl | ⟨⟨n, b, rfl⟩, -⟩ |
      ⟨pat, hpat, rfl⟩
    · refine ⟨fun v hv => ⟨⟨pLab (bitList W cls)[j] b, [0]⟩, by simp [chainRule], by simpa [chainRule] using hv⟩,
        rfl, hlin _ ?_, connected_of ?_ ?_⟩
      · simp
      · simp [bodyVars, chainRule]
      · simp [bodyVars, chainRule]
    · refine ⟨fun v hv => ⟨⟨pNext, [0, 1]⟩, by simp [stepRule], by
          simp [stepRule] at hv; simp [hv]⟩, rfl, hlin _ ?_, connected_of ?_ ?_⟩
      · simp
      · simp [bodyVars, stepRule]
      · intro _; exact ⟨⟨pNext, [0, 1]⟩, by simp [stepRule], by simp, by simp⟩
    · refine ⟨fun v hv => ⟨⟨pStop, [0]⟩, by simp [stopRule], by simpa [stopRule] using hv⟩,
        rfl, hlin _ ?_, connected_of ?_ ?_⟩
      · simp
      · simp [bodyVars, stopRule]
      · simp [bodyVars, stopRule]
    · refine ⟨fun v hv => ⟨⟨pH 0, [0]⟩, by simp [goalRule], by simpa [goalRule] using hv⟩,
        rfl, hlin _ ?_, connected_of ?_ ?_⟩
      · simp
      · simp [bodyVars, goalRule]
      · simp [bodyVars, goalRule]
    · refine ⟨fun v hv => ⟨⟨pLab n b, [0]⟩, by simp [initRule], by simpa [initRule] using hv⟩,
        rfl, hlin _ ?_, connected_of ?_ ?_⟩
      · simp
      · simp [bodyVars, initRule]
      · simp [bodyVars, initRule]
    · have hv01 := lit_var_of_mem_allPats hpat
      refine ⟨fun v hv => ⟨⟨pNext, [0, 1]⟩, by simp [patRule], by
          simp [patRule] at hv; simp [hv]⟩, rfl, hlin _ ?_, connected_of ?_ ?_⟩
      · simp only [List.mem_cons, List.mem_map]
        rintro a (rfl | ⟨l, -, rfl⟩) b (rfl | ⟨l', -, rfl⟩) ha hb <;>
          simp_all [labAtom]
      · simp only [bodyVars, patRule, List.flatMap_cons, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map]
        rintro v (h | ⟨_, ⟨l, hl, rfl⟩, hv⟩)
        · omega
        · simp only [labAtom, List.mem_cons, List.not_mem_nil, or_false] at hv
          subst hv; exact hv01 l hl
      · intro _; exact ⟨⟨pNext, [0, 1]⟩, by simp [patRule], by simp, by simp⟩
  · simp [inst, prog]

end Proof
