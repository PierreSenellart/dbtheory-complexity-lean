import Proof.Defs
import Proof.Paths

/-!
# Structure of the gadget trees
-/

namespace Proof

open Problem Problem.OTree

variable {α : Type}

/-- Generic comb. -/
def combG (a : α) : List (OTree α) → OTree α
  | [] => .node a []
  | x :: L => .node a [x, combG a L]

theorem comb_eq (L : List STree) : comb L = combG false L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [comb, combG, ih]

@[simp] theorem label_combG (a : α) (L : List (OTree α)) : (combG a L).label = a := by
  cases L <;> rfl

theorem children_combG_length (a : α) (L : List (OTree α)) :
    (combG a L).children.length = if L = [] then 0 else 2 := by
  cases L <;> simp [combG, children]

theorem combG_inj {a : α} : ∀ {L L' : List (OTree α)}, combG a L = combG a L' → L = L'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [combG] at h
  | _ :: _, [], h => by simp [combG] at h
  | x :: L, y :: L', h => by
    simp only [combG, OTree.node.injEq, List.cons.injEq, and_true, true_and] at h
    rw [h.1, combG_inj h.2]

theorem get?_combG_spine (a : α) : ∀ (L : List (OTree α)) (i : ℕ), i ≤ L.length →
    get? (combG a L) (List.replicate i 1) = some (combG a (L.drop i))
  | L, 0, _ => by simp
  | [], i + 1, h => by simp at h
  | x :: L, i + 1, h => by
    rw [List.replicate_succ, combG, get?_cons]
    simp only [List.length_cons] at h
    simp [get?_combG_spine a L i (by omega)]

theorem get?_combG_side (a : α) : ∀ (L : List (OTree α)) (i : ℕ) (t : OTree α) (r : List ℕ),
    L[i]? = some t → get? (combG a L) (List.replicate i 1 ++ 0 :: r) = get? t r
  | [], i, t, r, h => by simp at h
  | x :: L, 0, t, r, h => by
    simp at h; subst h; simp [combG, get?_cons]
  | x :: L, i + 1, t, r, h => by
    rw [List.replicate_succ, List.cons_append, combG, get?_cons]
    simp only [List.getElem?_cons_succ] at h
    simp [get?_combG_side a L i t r h]

theorem get?_combG_inv (a : α) : ∀ (L : List (OTree α)) (q : List ℕ) (T : OTree α),
    get? (combG a L) q = some T →
    (∃ i ≤ L.length, q = List.replicate i 1 ∧ T = combG a (L.drop i)) ∨
    (∃ i t r, L[i]? = some t ∧ q = List.replicate i 1 ++ 0 :: r ∧ get? t r = some T)
  | L, [], T, h => by
    simp at h; left; exact ⟨0, by simp, rfl, by simp [h]⟩
  | [], j :: q, T, h => by simp [combG, get?_cons] at h
  | x :: L, 0 :: q, T, h => by
    rw [combG, get?_cons] at h
    simp only [List.getElem?_cons_zero, Option.bind_some] at h
    right; exact ⟨0, x, q, rfl, by simp, h⟩
  | x :: L, 1 :: q, T, h => by
    rw [combG, get?_cons] at h
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some] at h
    rcases get?_combG_inv a L q T h with ⟨i, hi, hq, hT⟩ | ⟨i, t, r, ht, hq, hr⟩
    · left; exact ⟨i + 1, by simp; omega, by simp [hq, List.replicate_succ], by simp [hT]⟩
    · right; exact ⟨i + 1, t, r, by simpa using ht, by simp [hq, List.replicate_succ], hr⟩
  | x :: L, (j + 2) :: q, T, h => by
    rw [combG, get?_cons] at h
    simp at h

/-- A `true` leaf inside a comb lies inside one of its side children (when the spine is
`false`-labelled). -/
theorem combG_false_true_leaf (L : List STree) (r : List ℕ)
    (h : get? (combG false L) r = some (lf true)) : ∃ t ∈ L, ∃ r', get? t r' = some (lf true) := by
  rcases get?_combG_inv false L r _ h with ⟨i, _, _, hT⟩ | ⟨i, t, r', ht, _, hr⟩
  · have := congrArg OTree.label hT
    rw [label_combG] at this
    simp [lf, label] at this
  · exact ⟨t, List.mem_of_getElem? ht, r', hr⟩

/-! ## The gadget -/

/-- The side leaves of the marker tree. -/
def marks (V : List ℕ) (e : ℕ × ℕ) : List STree := V.map fun d => lf (isEnd e d)

theorem markT_eq (V : List ℕ) (e : ℕ × ℕ) : markT V e = combG false (marks V e) := by
  rw [markT, comb_eq]; rfl

theorem srcT_eq (V : List ℕ) (e : ℕ × ℕ) :
    srcT V e = .node false [combG false (sides V e)] := by
  rw [srcT, comb_eq]

theorem children_markT (V : List ℕ) (e : ℕ × ℕ) (hV : V ≠ []) :
    (markT V e).children.length = 2 := by
  rw [markT_eq, children_combG_length]; simp [marks, hV]

theorem markT_ne_lf (V : List ℕ) (e : ℕ × ℕ) (hV : V ≠ []) (b : Bool) : markT V e ≠ lf b := by
  intro h
  have := children_markT V e hV
  rw [h] at this; simp [lf, children] at this

theorem srcT_ne_markT (V : List ℕ) (e : ℕ × ℕ) (hV : V ≠ []) : srcT V e ≠ markT V e := by
  intro h
  have := children_markT V e hV
  rw [← h] at this; simp [srcT, children] at this

theorem mem_sides {V : List ℕ} {e : ℕ × ℕ} {t : STree} (h : t ∈ sides V e) :
    t = markT V e ∨ t = lf false := by
  simp only [sides, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  split <;> simp

theorem label_of_mem_sides {V : List ℕ} {e : ℕ × ℕ} {t : STree} (h : t ∈ sides V e) :
    t.label = false := by
  rcases mem_sides h with rfl | rfl
  · rw [markT_eq]; simp
  · rfl

theorem lf_true_not_mem_sides (V : List ℕ) (e : ℕ × ℕ) (hV : V ≠ []) :
    lf true ∉ sides V e := by
  intro h
  rcases mem_sides h with h | h
  · exact markT_ne_lf V e hV true h.symm
  · simp [lf] at h

theorem mem_marks {V : List ℕ} {e : ℕ × ℕ} {t : STree} (h : t ∈ marks V e) : ∃ b, t = lf b := by
  simp only [marks, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- Positions of `cpos j`. -/
def cpos (j : ℕ) : List ℕ := 0 :: (List.replicate j 1 ++ [0])

/-- Positions of `mpos j`. -/
def mpos (j : ℕ) : List ℕ := List.replicate j 1 ++ [0]

theorem cpos_append (j : ℕ) (r : List ℕ) : cpos j ++ r = 0 :: (List.replicate j 1 ++ 0 :: r) := by
  simp [cpos]

theorem get?_srcT_cpos (V : List ℕ) (e : ℕ × ℕ) (j : ℕ) (t : STree) (r : List ℕ)
    (ht : (sides V e)[j]? = some t) : get? (srcT V e) (cpos j ++ r) = get? t r := by
  rw [cpos_append, srcT_eq, get?_cons]
  simp [get?_combG_side false _ j t r ht]

theorem get?_markT_mpos (V : List ℕ) (e : ℕ × ℕ) (j : ℕ) (hj : j < V.length) :
    get? (markT V e) (mpos j) = some (lf (isEnd e V[j])) := by
  rw [markT_eq, mpos, get?_combG_side false _ j (lf (isEnd e V[j])) []]
  · simp
  · simp [marks, hj]

/-- The positions of the source tree. -/
theorem get?_srcT_inv (V : List ℕ) (e : ℕ × ℕ) (q : List ℕ) (T : STree)
    (h : get? (srcT V e) q = some T) :
    T = srcT V e ∨ (∃ i, T = combG false ((sides V e).drop i)) ∨
    (∃ j t r, (sides V e)[j]? = some t ∧ q = cpos j ++ r ∧ get? t r = some T) := by
  cases q with
  | nil => simp at h; left; exact h.symm
  | cons i q =>
    rw [srcT_eq, get?_cons] at h
    cases i with
    | succ i => simp at h
    | zero =>
      simp only [List.getElem?_cons_zero, Option.bind_some] at h
      rcases get?_combG_inv false _ q T h with ⟨i, _, _, hT⟩ | ⟨j, t, r, ht, hq, hr⟩
      · right; left; exact ⟨i, hT⟩
      · right; right; exact ⟨j, t, r, ht, by rw [cpos_append, hq], hr⟩

end Proof
