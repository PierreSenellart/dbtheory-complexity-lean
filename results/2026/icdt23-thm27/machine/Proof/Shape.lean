import Proof.Basic
import Proof.Reduction

namespace Proof

open Problem Cslib.Complexity

/-- The variable `x`. -/
abbrev X : QTerm := .var 0
/-- The variable `y`. -/
abbrev Y : QTerm := .var 2
/-- The variable `z_v`. -/
abbrev Z (v : ℕ) : QTerm := .var (zv v)
/-- The constant `c`. -/
abbrev C (c : ℕ) : QTerm := .cst c

/-- `P(t)`. -/
def pAt (t : QTerm) : Atom QTerm := ⟨0, [t]⟩
/-- `F(x, t)`. -/
def fAt (t : QTerm) : Atom QTerm := ⟨1, [X, t]⟩
/-- `F'(t, y)`. -/
def gAt (t : QTerm) : Atom QTerm := ⟨2, [t, Y]⟩
/-- `E(s, t)`. -/
def eAt (s t : QTerm) : Atom QTerm := ⟨3, [s, t]⟩

/-- The body `Γ`. -/
def gamma (G : Graph) : List (Atom QTerm) := (rawConst ++ (rawVertices G ++ rawEdges G)).map decA

theorem red_eq (G : Graph) : red G = (⟨pAt X :: gamma G, [pAt Y]⟩ : Query) := rfl

/-- Terms of the `F` and `F'` atoms. -/
def GoodT (G : Graph) (t : QTerm) : Prop := (∃ c < 3, t = C c) ∨ (∃ v ∈ G.vertices, t = Z v)

theorem mem_goodEdges {G : Graph} {u v : ℕ} :
    (u, v) ∈ goodEdges G ↔ (u, v) ∈ G.edges ∧ u ∈ G.vertices ∧ v ∈ G.vertices ∧ u ≠ v := by
  simp [goodEdges, List.mem_filter]

/-- The shape of the atoms of `Γ`. -/
def Shape (G : Graph) (a : Atom QTerm) : Prop :=
  (∃ t, GoodT G t ∧ (a = fAt t ∨ a = gAt t)) ∨
  (∃ c d, c < 3 ∧ d < 3 ∧ c ≠ d ∧ a = eAt (C c) (C d)) ∨
  (∃ u v, (u, v) ∈ goodEdges G ∧ a = eAt (Z u) (Z v))

theorem shape_of_mem {G : Graph} {a : Atom QTerm} (h : a ∈ gamma G) : Shape G a := by
  simp only [gamma, List.map_append, List.mem_append] at h
  rcases h with h | h | h
  · simp only [rawConst, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst h
    all_goals first
      | exact Or.inl ⟨_, Or.inl ⟨_, by norm_num, rfl⟩, Or.inl rfl⟩
      | exact Or.inl ⟨_, Or.inl ⟨_, by norm_num, rfl⟩, Or.inr rfl⟩
      | exact Or.inr (Or.inl ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩)
  · simp only [rawVertices, List.map_flatMap, List.mem_flatMap, rawVertex, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨v, hv, h | h⟩ := h <;> subst h
    · exact Or.inl ⟨_, Or.inr ⟨v, hv, rfl⟩, Or.inl rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨v, hv, rfl⟩, Or.inr rfl⟩
  · simp only [rawEdges, List.map_map, List.mem_map] at h
    obtain ⟨⟨u, v⟩, he, rfl⟩ := h
    exact Or.inr (Or.inr ⟨u, v, he, rfl⟩)

theorem pred_ne_zero {G : Graph} {a : Atom QTerm} (h : a ∈ gamma G) : a.pred ≠ 0 := by
  rcases shape_of_mem h with ⟨t, _, rfl | rfl⟩ | ⟨c, d, -, -, -, rfl⟩ | ⟨u, v, -, rfl⟩ <;>
    simp [fAt, gAt, eAt]

theorem const_mem {G : Graph} {a : Atom QTerm} (h : a ∈ rawConst.map decA) : a ∈ gamma G := by
  simp only [gamma, List.map_append, List.mem_append]
  exact Or.inl h

theorem fC_mem (G : Graph) {c : ℕ} (hc : c < 3) : fAt (C c) ∈ gamma G := by
  apply const_mem
  interval_cases c <;> decide

theorem gC_mem (G : Graph) {c : ℕ} (hc : c < 3) : gAt (C c) ∈ gamma G := by
  apply const_mem
  interval_cases c <;> decide

theorem eC_mem (G : Graph) {c d : ℕ} (hc : c < 3) (hd : d < 3) (hcd : c ≠ d) :
    eAt (C c) (C d) ∈ gamma G := by
  apply const_mem
  interval_cases c <;> interval_cases d <;> first | decide | exact absurd rfl hcd

theorem fZ_mem {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) : fAt (Z v) ∈ gamma G := by
  simp only [gamma, List.map_append, List.mem_append]
  refine Or.inr (Or.inl ?_)
  simp only [rawVertices, List.map_flatMap, List.mem_flatMap]
  exact ⟨v, hv, by simp [rawVertex, decA, decT, fAt]⟩

theorem gZ_mem {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) : gAt (Z v) ∈ gamma G := by
  simp only [gamma, List.map_append, List.mem_append]
  refine Or.inr (Or.inl ?_)
  simp only [rawVertices, List.map_flatMap, List.mem_flatMap]
  exact ⟨v, hv, by simp [rawVertex, decA, decT, gAt]⟩

theorem eZ_mem {G : Graph} {u v : ℕ} (he : (u, v) ∈ goodEdges G) :
    eAt (Z u) (Z v) ∈ gamma G := by
  simp only [gamma, List.map_append, List.mem_append]
  refine Or.inr (Or.inr ?_)
  rw [rawEdges, List.map_map, List.mem_map]
  exact ⟨(u, v), he, rfl⟩

end Proof
