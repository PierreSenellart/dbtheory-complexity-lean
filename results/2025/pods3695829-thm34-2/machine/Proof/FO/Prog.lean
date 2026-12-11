import Proof.FO.Parts
import Proof.WhyMin

/-!
# Finite data of a fixed linear Datalog query
-/

namespace WM.FO
open Problem

variable (q : Param)

noncomputable def rules : List Rule := q.program.toList

theorem mem_rules {σ : Rule} : σ ∈ rules q ↔ σ ∈ q.program := Finset.mem_toList

noncomputable def idbL : List Pred := ((rules q).map (·.head.pred)).dedup

theorem mem_idbL {P : Pred} : P ∈ idbL q ↔ P ∈ idb q.program := by
  simp [idbL, idb, mem_rules]

noncomputable def edbL : List Pred :=
  ((((rules q).flatMap (·.body)).map (·.pred)).dedup).filter (· ∉ idbL q)

theorem mem_edbL {P : Pred} : P ∈ edbL q ↔ P ∈ edb q.program := by
  simp only [edbL, List.mem_filter, List.mem_dedup, List.mem_map, List.mem_flatMap, mem_rules,
    decide_not, Bool.not_eq_true', decide_eq_false_iff_not, edb, sch, Set.mem_diff,
    Set.mem_setOf_eq, mem_idbL]
  constructor
  · rintro ⟨⟨a, ⟨σ, hσ, ha⟩, rfl⟩, hn⟩
    exact ⟨⟨σ, hσ, Or.inr ⟨a, ha, rfl⟩⟩, hn⟩
  · rintro ⟨⟨σ, hσ, h | ⟨a, ha, rfl⟩⟩, hn⟩
    · exact absurd ⟨σ, hσ, h⟩ hn
    · exact ⟨⟨a, ⟨σ, hσ, ha⟩, rfl⟩, hn⟩

noncomputable def NI : ℕ := (idbL q).length

noncomputable def AR : ℕ := ((idbL q).map Pred.arity).foldr max 0

noncomputable def W : ℕ := NI q + AR q + 1

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem arity_le_AR {P : Pred} (h : P ∈ idbL q) : P.arity ≤ AR q :=
  le_foldr_max (List.mem_map.mpr ⟨P, h, rfl⟩)

noncomputable def idx (P : Pred) : ℕ := (idbL q).idxOf P

theorem idx_lt {P : Pred} (h : P ∈ idbL q) : idx q P < NI q := List.idxOf_lt_length_iff.mpr h

theorem getElem_idx {P : Pred} (h : P ∈ idbL q) : (idbL q)[idx q P]'(idx_lt q h) = P :=
  List.getElem_idxOf (idx_lt q h)

theorem idx_getElem {k : ℕ} (hk : k < NI q) : idx q ((idbL q)[k]'hk) = k :=
  (List.nodup_dedup _).idxOf_getElem k hk

theorem getElem_mem_idbL {k : ℕ} (hk : k < NI q) : (idbL q)[k]'hk ∈ idbL q :=
  List.getElem_mem hk

/-- The position of the `j`-th argument slot of a state. -/
noncomputable def uArg (j : ℕ) : Fin (W q) := ⟨(NI q + j) % W q, Nat.mod_lt _ (by unfold W; omega)⟩

theorem uArg_val {j : ℕ} (hj : j < AR q + 1) : (uArg q j).val = NI q + j := by
  unfold uArg; simp only; rw [Nat.mod_eq_of_lt (by unfold W; omega)]

/-- The one-hot slots. -/
noncomputable def uHot (k : Fin (NI q)) : Fin (W q) := ⟨k.val, by unfold W; omega⟩

/-! ### Rules -/

def vars (σ : Rule) : List Var := σ.head.args ++ σ.body.flatMap (·.args)

def V (σ : Rule) : ℕ := (vars σ).foldr max 0 + 1

theorem V_pos (σ : Rule) : 0 < V σ := Nat.succ_pos _

theorem lt_V {σ : Rule} {v : Var} (h : v ∈ vars σ) : v < V σ := by
  unfold V
  suffices ∀ l : List Var, v ∈ l → v ≤ l.foldr max 0 from Nat.lt_succ_of_le (this _ h)
  intro l hl
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hl with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

/-- A variable as a binding index. -/
def fv (σ : Rule) (v : Var) : Fin (V σ) := ⟨v % V σ, Nat.mod_lt _ (V_pos σ)⟩

theorem fv_val {σ : Rule} {v : Var} (h : v ∈ vars σ) : (fv σ v).val = v :=
  Nat.mod_eq_of_lt (lt_V h)

theorem head_var_mem {σ : Rule} {v : Var} (h : v ∈ σ.head.args) : v ∈ vars σ :=
  List.mem_append_left _ h

theorem body_var_mem {σ : Rule} {a : Atom Var} (ha : a ∈ σ.body) {v : Var} (h : v ∈ a.args) :
    v ∈ vars σ :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, h⟩)

open Classical in
/-- The intensional atom of the body, if any. -/
noncomputable def idbAtom (σ : Rule) : Option (Atom Var) := σ.body.find? fun a => a.pred ∈ idbL q

open Classical in
/-- The extensional atoms of the body. -/
noncomputable def edbAtoms (σ : Rule) : List (Atom Var) := σ.body.filter fun a => a.pred ∉ idbL q

theorem idbAtom_spec {σ : Rule} {b : Atom Var} (h : idbAtom q σ = some b) :
    b ∈ σ.body ∧ b.pred ∈ idbL q := by
  classical
  unfold idbAtom at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, by simpa using h2⟩

theorem idbAtom_none {σ : Rule} (h : idbAtom q σ = none) {a : Atom Var} (ha : a ∈ σ.body) :
    a.pred ∉ idbL q := by
  classical
  unfold idbAtom at h
  have := List.find?_eq_none.mp h a ha
  simpa using this

/-- Linearity: every intensional body atom is the intensional atom. -/
theorem idbAtom_eq {σ : Rule} (hσ : σ ∈ q.program) {a : Atom Var} (ha : a ∈ σ.body)
    (hai : a.pred ∈ idbL q) : idbAtom q σ = some a := by
  rcases hb : idbAtom q σ with _ | b
  · exact absurd hai (idbAtom_none q hb ha)
  · obtain ⟨hb1, hb2⟩ := idbAtom_spec q hb
    rw [q.linear σ hσ b hb1 a ha ((mem_idbL q).mp hb2) ((mem_idbL q).mp hai)]

theorem mem_edbAtoms {σ : Rule} {a : Atom Var} : a ∈ edbAtoms q σ ↔ a ∈ σ.body ∧ a.pred ∉ idbL q := by
  classical
  simp [edbAtoms]

theorem head_mem_idbL {σ : Rule} (hσ : σ ∈ q.program) : σ.head.pred ∈ idbL q :=
  (mem_idbL q).mpr ⟨σ, hσ, rfl⟩

theorem nI_pos : 0 < NI q := List.length_pos_of_mem ((mem_idbL q).mpr q.answer_idb)

end WM.FO
