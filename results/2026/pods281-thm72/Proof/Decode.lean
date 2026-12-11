import Proof.Values

/-! # The instance described by the word -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem Tok Cell Dig Pin

/-- The schema: every relation name, `0` (the arcs `E`) binary and the others unary (`1` is
the start `S`, `2` the vertices `V`). -/
def schema : Schema := ⟨Set.univ, fun r => if r = 0 then 2 else 1⟩

/-- The fixed part for each case; the weights of `V^w_elem` are the values themselves. -/
noncomputable def param : Case → Param
  | .elem => ⟨schema, .elem⟩
  | .elemW => ⟨schema, .elemW fun k => (k : NNReal)⟩
  | .qd => ⟨schema, .qd⟩

theorem caseOf_param (c : Case) : caseOf (param c) = c := by cases c <;> rfl

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

open Classical in
/-- The database: `E(u, v)` for the arcs, `S(min)`, and `V(v)` for the vertices. -/
noncomputable def dbI : List Fact :=
  ((As A).flatMap fun u => (As A).flatMap fun v =>
    if R u v then [⟨0, [val u, val v]⟩] else []) ++
  [⟨1, [val (bot A)]⟩] ++ (As A).map fun v => ⟨2, [val v]⟩

/-- The body of the query: `S(x_min), E(x_v, x_{v+1}) …, E(x_max, y), S(y), V(x_v) …`, where
`y = 0`. -/
noncomputable def bodyI (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : List Atom :=
  [⟨1, [val (bot A)]⟩] ++ ((As A).map fun v => ⟨0, [val v, valS v]⟩) ++ [⟨1, [0]⟩] ++
    (As A).map fun v => ⟨2, [val v]⟩

/-- The query. -/
noncomputable def queryI (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : CQ :=
  ⟨(As A).map val, bodyI A⟩

/-- The threshold. -/
noncomputable def thrI (A : Type) [Fintype A] [LinearOrder A] : Case → ℚ
  | .elem => Fintype.card A
  | .qd => 2 * Fintype.card A + 1
  | .elemW => ((∑ a : A, val a : ℕ) : ℚ)

/-- The instance. -/
noncomputable def Iex (c : Case) : Instance := ⟨dbI R, queryI A, [], thrI A c⟩

theorem dgl_digits (d : Dig) (a0 a1 : A) : ∀ t ∈ dgl d a0 a1, t = b0 ∨ t = b1 := by
  intro t ht
  simp only [dgl, cellList, List.mem_map] at ht
  obtain ⟨a, -, rfl⟩ := ht
  split_ifs <;> simp

theorem digits_Dsecs (c : Case) : Digits (Dsecs R c) := by
  have hd := dgl_digits (A := A)
  intro sec hsec l hl x hx t ht
  cases c <;>
  · simp only [Dsecs, dbSec, headSec, bodySec, thSecD, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false] at hsec
    rcases hsec with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hl <;>
    aesop

theorem tailW_no_e3 (c : Case) : e3 ∉ tailW (A := A) c := by
  cases c <;> simp [tailW]

theorem count_tailW (c : Case) : (tailW (A := A) c).count Tok.u = match c with
    | .elem => Fintype.card A
    | .qd => 2 * Fintype.card A + 1
    | .elemW => 0 := by
  have hl : (As A).length = Fintype.card A := by simp [As]
  cases c
  · simp only [tailW, List.count_flatMap]
    have : ∀ l : List A, (List.map (List.count Tok.u ∘ fun _ => [Tok.u]) l).sum = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; simp; ring
    rw [this, hl]
  · rfl
  · simp only [tailW, List.count_append, List.count_flatMap]
    have : ∀ l : List A, (List.map (List.count Tok.u ∘ fun _ => [Tok.u, Tok.u]) l).sum =
        2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; simp; ring
    rw [this, hl]
    simp

@[simp] theorem tokVal_b0 : tokVal [b0] = 0 := rfl
@[simp] theorem tokVal_b1 : tokVal [b1] = 1 := rfl
@[simp] theorem tokVal_b1b0 : tokVal [b1, b0] = 2 := rfl

theorem decode_W (c : Case) : decodeWord (param c) (W R c) = Iex R c := by
  rw [W_eq_ser]
  unfold decodeWord
  rw [decSecs_serD _ _ (digits_Dsecs R c) (tailW_no_e3 c)]
  have hc := count_tailW (A := A) c
  cases c <;>
  · simp only [param, countCase, ↓reduceIte, Bool.false_eq_true, List.count_append,
      count_u_serD _ (digits_Dsecs R _), hc]
    simp [Iex, ofSecs, Dsecs, dbSec, headSec, bodySec, thSecD, queryI, bodyI, dbI, thrI,
      tokVal_eq0, tokVal_eq1, tokVal_isMin, tokVal_false, tokVal_true, valS, List.map_flatMap,
      apply_ite, thresholdOf, Function.comp_def]

end Proof
