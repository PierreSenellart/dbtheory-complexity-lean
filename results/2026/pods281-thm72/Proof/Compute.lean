import Proof.Layout

/-! # Computing the word segment by segment -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem Tok Cell Dig Pin

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

open Classical in
/-- The letters of a cell in the block `a₀ a₁`. -/
noncomputable def cellList (a0 a1 : A) : Cell → List Tok
  | pt t => [t]
  | dg d => (As A).map fun a2 => if DigHolds d a0 a1 a2 then b1 else b0

open Classical in
/-- The letters of a segment. -/
noncomputable def segment : Pin × List Cell → List Tok
  | (arc, cells) => (As A).flatMap fun a0 => (As A).flatMap fun a1 =>
      if R a0 a1 then cells.flatMap (cellList a0 a1) else []
  | (both, cells) => cells.flatMap (cellList (bot A) (bot A))
  | (first, cells) => (As A).flatMap fun a0 => cells.flatMap (cellList a0 (bot A))

theorem W_eq_flat (c : Case) :
    W R c = (List.finRange 15).flatMap fun s => (As A).flatMap fun a0 => (As A).flatMap fun a1 =>
      (List.finRange 8).flatMap fun r => (As A).filterMap fun a2 => Gc R c s a0 a1 r a2 := by
  unfold W Lk
  simp only [filterMap_lexList]
  rfl

theorem filterMap_eq_single {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α}
    (ha : a ∈ l) (t : Tok) : (l.filterMap fun b => if b = a then some t else none) = [t] := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    by_cases hb : b = a
    · subst hb
      have : (l.filterMap fun b' => if b' = b then some t else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        have : x ≠ b := fun h => hl.1 (h ▸ hx)
        simp [this]
      simp [this]
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hb
        · exact h
      simp [hb, ih hl.2 ha']

theorem flatMap_eq_single {α β : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α}
    (ha : a ∈ l) (f : α → List β) : (l.flatMap fun b => if b = a then f b else []) = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    by_cases hb : b = a
    · subst hb
      have : (l.flatMap fun b' => if b' = b then f b' else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        have : x ≠ b := fun h => hl.1 (h ▸ hx)
        simp [this]
      simp [this]
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hb
        · exact h
      simp [hb, ih hl.2 ha']

open Classical in
theorem filterMap_cellOut (a0 a1 : A) (cl : Cell) :
    (As A).filterMap (cellOut cl a0 a1) = cellList a0 a1 cl := by
  cases cl with
  | pt t =>
    simp only [cellOut, cellList]
    convert filterMap_eq_single nodup_As (mem_As (bot A)) t using 2
    simp [cellOut]
  | dg d =>
    simp only [cellList]
    rw [show cellOut (dg d) a0 a1 = some ∘ (fun a2 => if DigHolds d a0 a1 a2 then b1 else b0)
      from rfl, List.filterMap_eq_map]

theorem flatMap_range_getElem? {β : Type} (f : Cell → List β) :
    ∀ (cells : List Cell) (k : ℕ), cells.length ≤ k →
      ((List.range k).flatMap fun r => (cells[r]?).elim [] f) = cells.flatMap f
  | [], k, _ => by simp
  | cl :: cells, k + 1, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
    rw [flatMap_range_getElem? f cells k (by simpa using h)]

open Classical in
theorem block_eq (c : Case) (s : Fin 15) (a0 a1 : A) :
    ((List.finRange 8).flatMap fun r => (As A).filterMap fun a2 => Gc R c s a0 a1 r a2) =
      if PinHolds R (layout c s).1 a0 a1 then (layout c s).2.flatMap (cellList a0 a1)
      else [] := by
  by_cases hp : PinHolds R (layout c s).1 a0 a1
  · simp only [hp, ↓reduceIte]
    rw [← flatMap_range_getElem? _ _ 8 (length_cells_le c s), ← List.map_coe_finRange_eq_range,
      List.flatMap_map]
    congr 1
    funext r
    simp only [Gc, hp, ↓reduceIte]
    rcases h : (layout c s).2[r.1]? with _ | cl
    · simp
    · simp only [Option.bind_some, Option.elim_some]
      exact filterMap_cellOut a0 a1 cl
  · simp only [hp, ↓reduceIte]
    rw [List.flatMap_eq_nil_iff]
    intro r _
    rw [List.filterMap_eq_nil_iff]
    intro a2 _
    simp [Gc, hp]

end Proof

namespace Proof

open Spec Problem Tok Cell Dig Pin

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

theorem flatMap_eq_single' {α β : Type} {l : List α} (hl : l.Nodup) {a : α}
    (ha : a ∈ l) (p : α → Prop) [DecidablePred p] (hp : ∀ b, p b ↔ b = a) (f : α → List β) :
    (l.flatMap fun b => if p b then f b else []) = f a := by
  classical
  have : (fun b => if p b then f b else []) = fun b => if b = a then f b else [] := by
    funext b
    by_cases h : b = a
    · subst h
      simp [(hp b).mpr rfl]
    · simp [h, mt (hp b).mp h]
  rw [this]
  exact flatMap_eq_single hl ha f

theorem flatMap_eq_nil' {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p]
    (hp : ∀ b, ¬p b) (f : α → List β) : (l.flatMap fun b => if p b then f b else []) = [] := by
  simp [hp]

open Classical in
theorem pin_segment (p : Pin) (cells : List Cell) :
    ((As A).flatMap fun a0 => (As A).flatMap fun a1 =>
      if PinHolds R p a0 a1 then cells.flatMap (cellList a0 a1) else []) = segment R (p, cells) := by
  cases p with
  | arc => rfl
  | both =>
    have : ∀ a0 : A, ((As A).flatMap fun a1 =>
        if PinHolds R both a0 a1 then cells.flatMap (cellList a0 a1) else []) =
        if a0 = bot A then cells.flatMap (cellList a0 (bot A)) else [] := by
      intro a0
      by_cases h : a0 = bot A
      · simp only [h, ↓reduceIte]
        exact flatMap_eq_single' nodup_As (mem_As _) _ (fun a1 => by simp [PinHolds]) _
      · simp only [h, ↓reduceIte]
        exact flatMap_eq_nil' _ _ (fun a1 hp => h hp.1) _
    simp_rw [this]
    exact flatMap_eq_single' nodup_As (mem_As _) _ (fun _ => Iff.rfl) _
  | first =>
    simp only [segment]
    congr 1
    funext a0
    exact flatMap_eq_single' nodup_As (mem_As _) (fun a1 => PinHolds R first a0 a1)
      (fun a1 => Iff.rfl) _

theorem W_eq_segments (c : Case) : W R c = (layoutList c).flatMap (segment R) := by
  classical
  rw [W_eq_flat]
  simp_rw [block_eq]
  have : ∀ s : Fin 15, ((As A).flatMap fun a0 => (As A).flatMap fun a1 =>
      if PinHolds R (layout c s).1 a0 a1 then (layout c s).2.flatMap (cellList a0 a1) else []) =
      segment R (layout c s) := fun s => pin_segment R _ _
  simp_rw [this]
  conv_rhs => rw [← List.map_getElem_finRange (layoutList c)]
  rw [List.flatMap_map]
  rfl

end Proof
