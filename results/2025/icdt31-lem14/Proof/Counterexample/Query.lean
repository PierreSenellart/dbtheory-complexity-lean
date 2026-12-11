import Problem

/-!
# A counterexample to `MainStatement`: the query

The program `π` (relation symbols: `G = 0` (IDB), `R = 1` (binary EDB), `P = 2` (nullary EDB);
variables `X = 0`, `Y = 1`):

* `r₁ : G(X) ← R(X, Y) ∧ P()`
* `r₂ : G(X) ← R(X, Y) ∧ G(Y)`

with goal `G`. It is well formed, linear, monadic and connected (the nullary atom `P()` has no
variables, so it adds nothing to the Gaifman graph), and `D, π, t ⊨ G(d)` iff
`∃ y, R(d, y) ∈ D_t` and `P() ∈ D_t`.
-/

namespace Counterexample

open Problem

def atR : TAtom := ⟨[], 1, [0, 1]⟩
def atP : TAtom := ⟨[], 2, []⟩
def atG : TAtom := ⟨[], 0, [1]⟩
def r1 : Rule := ⟨0, [0], [atR, atP]⟩
def r2 : Rule := ⟨0, [0], [atR, atG]⟩
def prog : Program := [r1, r2]
def query : Query := ⟨prog, 0⟩

theorem isIDB_iff (R : ℕ) : prog.IsIDB R ↔ R = 0 := by
  simp [Program.IsIDB, prog, r1, r2, eq_comm]

@[simp] theorem offset_atR : atR.offset = 0 := rfl
@[simp] theorem offset_atP : atP.offset = 0 := rfl
@[simp] theorem offset_atG : atG.offset = 0 := rfl

theorem wellFormed : prog.WellFormed := by
  refine ⟨?_, ?_⟩
  · intro r hr r' hr' p hp p' hp' h
    simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr hr'
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
      simp [Rule.relOccs, r1, r2, atR, atP, atG] at hp hp' <;>
      rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;> simp_all
  · intro r hr v hv
    simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [r1, r2] at hv <;> subst hv <;>
      exact ⟨atR, by simp [r1, r2], by simp [atR]⟩

theorem isLinear : prog.IsLinear := by
  intro r hr
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [r1, r2, atR, atP, atG, isIDB_iff, List.filter]

theorem isMonadic : prog.IsMonadic := by
  intro r hr
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

theorem isConnected : prog.IsConnected := by
  intro r hr u v hu hv
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
  have key : ∀ w, r.BodyVar w → w ∈ atR.args := by
    rintro w ⟨a, ha, hw⟩
    rcases hr with rfl | rfl <;> simp [r1, r2] at ha <;> rcases ha with rfl | rfl <;>
      simp_all [atR, atP, atG]
  refine Relation.ReflTransGen.single ⟨atR, ?_, key u hu, key v hv⟩
  rcases hr with rfl | rfl <;> simp [r1, r2]

theorem isIDB_goal : prog.IsIDB 0 := (isIDB_iff 0).2 rfl

/-! ## Certain answers -/

section CA

variable {α : Type} (F : ℤ → ℕ → List α → Prop)

theorem atomHolds_R (E : ℤ → ℕ → List α → Prop) (t : ℤ) (ν : ℕ → α) :
    AtomHolds prog F E t ν atR ↔ F t 1 [ν 0, ν 1] := by
  simp [AtomHolds, isIDB_iff, atR, TAtom.offset]

theorem atomHolds_P (E : ℤ → ℕ → List α → Prop) (t : ℤ) (ν : ℕ → α) :
    AtomHolds prog F E t ν atP ↔ F t 2 [] := by
  simp [AtomHolds, isIDB_iff, atP, TAtom.offset]

theorem atomHolds_G (E : ℤ → ℕ → List α → Prop) (t : ℤ) (ν : ℕ → α) :
    AtomHolds prog F E t ν atG ↔ E t 0 [ν 1] := by
  simp [AtomHolds, isIDB_iff, atG, TAtom.offset]

/-- `D, π, t ⊨ G(d)` iff `R(d, y) ∈ D_t` for some `y` and `P() ∈ D_t`. -/
theorem certainAnswer_iff (t : ℤ) (d : α) :
    CertainAnswer prog F 0 t d ↔ (∃ y, F t 1 [d, y]) ∧ F t 2 [] := by
  constructor
  · intro h
    let E : ℤ → ℕ → List α → Prop := fun t R ds =>
      R = 0 ∧ ∃ o, ds = [o] ∧ (∃ y, F t 1 [o, y]) ∧ F t 2 []
    have hE : IsModel prog F E := by
      refine ⟨?_, ?_⟩
      · rintro t R ds ⟨rfl, o, rfl, ⟨y, hy⟩, -⟩
        refine ⟨isIDB_goal, fun d hd => ?_⟩
        simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨t, 1, [d, y], hy, by simp⟩
      · intro r hr t ν _ hbody
        simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have h1 := (atomHolds_R F E t ν).1 (hbody atR (by simp [r1]))
          have h2 := (atomHolds_P F E t ν).1 (hbody atP (by simp [r1]))
          exact ⟨rfl, ν 0, rfl, ⟨ν 1, h1⟩, h2⟩
        · have h1 := (atomHolds_R F E t ν).1 (hbody atR (by simp [r2]))
          have h2 := (atomHolds_G F E t ν).1 (hbody atG (by simp [r2]))
          obtain ⟨-, o, ho, -, hP⟩ := h2
          exact ⟨rfl, ν 0, rfl, ⟨ν 1, h1⟩, hP⟩
    obtain ⟨-, o, ho, hy, hP⟩ := h E hE
    simp only [List.cons.injEq, and_true] at ho
    subst ho
    exact ⟨hy, hP⟩
  · rintro ⟨⟨y, hy⟩, hP⟩ E hE
    let ν : ℕ → α := fun v => if v = 0 then d else y
    have := hE.2 r1 (by simp [prog]) t ν ?_ ?_
    · simpa [r1, ν] using this
    · intro v _
      by_cases hv : v = 0
      · exact ⟨t, 1, [d, y], hy, by simp [ν, hv]⟩
      · exact ⟨t, 1, [d, y], hy, by simp [ν, hv]⟩
    · intro a ha
      simp only [r1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (atomHolds_R F E t ν).2 (by simpa [ν] using hy)
      · exact (atomHolds_P F E t ν).2 hP

end CA

end Counterexample
