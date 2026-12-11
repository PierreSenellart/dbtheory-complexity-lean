import Proof.Compute

/-! # The word as the serialization of nested lists of digit strings -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem Tok Cell Dig Pin

/-! ## Serialization with arbitrary digit strings -/

/-- A word built from sections of lists of digit strings. -/
def serD (D : List (List (List (List Tok)))) : List Tok :=
  serList e3 (serList e2 (serList e1 id)) D

theorem decList_serList_append' {α β : Type} (t : Tok) (f : α → List Tok) (g : List Tok → β)
    (as : List α) (rest : List Tok) (h1 : ∀ a ∈ as, t ∉ f a) (hr : t ∉ rest) :
    decList t g (serList t f as ++ rest) = as.map (g ∘ f) := by
  induction as with
  | nil => simp [decList, serList, List.splitOn_eq_singleton hr]
  | cons a as ih =>
    have hs : serList t f (a :: as) ++ rest = f a ++ t :: (serList t f as ++ rest) := by
      simp [serList]
    rw [decList, hs, List.splitOn_append_cons_self_of_not_mem (h1 a (by simp)),
      List.dropLast_cons_of_ne_nil (List.splitOn_ne_nil _ _), List.map_cons]
    rw [List.map_cons]
    congr 1
    exact ih (fun b hb => h1 b (by simp [hb]))

/-- All letters of a nested list are binary digits. -/
def Digits (D : List (List (List (List Tok)))) : Prop :=
  ∀ sec ∈ D, ∀ l ∈ sec, ∀ x ∈ l, ∀ t ∈ x, t = b0 ∨ t = b1

theorem decSecs_serD (D : List (List (List (List Tok)))) (rest : List Tok) (hD : Digits D)
    (hr : e3 ∉ rest) : decSecs (serD D ++ rest) = D.map (·.map (·.map tokVal)) := by
  unfold decSecs serD
  rw [decList_serList_append' _ _ _ _ _ _ hr]
  · apply List.map_congr_left
    intro sec hsec
    simp only [Function.comp, decSec]
    rw [← List.append_nil (serList e2 (serList e1 id) sec),
      decList_serList_append' _ _ _ _ _ _ (by simp)]
    · apply List.map_congr_left
      intro l hl
      simp only [Function.comp, decNums]
      rw [← List.append_nil (serList e1 id l), decList_serList_append' _ _ _ _ _ _ (by simp)]
      · rfl
      · intro x hx hm
        rcases hD sec hsec l hl x hx _ hm with h | h <;> cases h
    · intro l hl
      refine not_mem_serList _ _ _ _ (by decide) fun x hx hm => ?_
      rcases hD sec hsec l hl x hx _ hm with h | h <;> cases h
  · intro sec hsec
    refine not_mem_serList _ _ _ _ (by decide) fun l hl => ?_
    refine not_mem_serList _ _ _ _ (by decide) fun x hx hm => ?_
    rcases hD sec hsec l hl x hx _ hm with h | h <;> cases h

theorem count_u_serD (D : List (List (List (List Tok)))) (hD : Digits D) :
    (serD D).count Tok.u = 0 := by
  rw [List.count_eq_zero]
  unfold serD
  refine not_mem_serList _ _ _ _ (by decide) fun sec hsec => ?_
  refine not_mem_serList _ _ _ _ (by decide) fun l hl => ?_
  refine not_mem_serList _ _ _ _ (by decide) fun x hx hm => ?_
  rcases hD sec hsec l hl x hx _ hm with h | h <;> cases h

/-! ## Serialization lemmas -/

section SerList

variable {α : Type} (t : Tok) (f : α → List Tok)

@[simp] theorem serList_nil' : serList t f [] = [] := rfl

@[simp] theorem serList_cons' (a : α) (as : List α) :
    serList t f (a :: as) = f a ++ t :: serList t f as := by
  simp [serList]

@[simp] theorem serList_append' (as bs : List α) :
    serList t f (as ++ bs) = serList t f as ++ serList t f bs := by
  simp [serList]

@[simp] theorem serList_flatMap' {β : Type} (l : List β) (g : β → List α) :
    serList t f (l.flatMap g) = l.flatMap fun b => serList t f (g b) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]

@[simp] theorem serList_map' {β : Type} (l : List β) (g : β → α) :
    serList t f (l.map g) = l.flatMap fun b => f (g b) ++ [t] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

@[simp] theorem serList_ite' (p : Prop) [Decidable p] (x : List α) :
    serList t f (if p then x else []) = if p then serList t f x else [] := by
  split_ifs <;> rfl

end SerList

@[simp] theorem cellList_pt {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (a0 a1 : A) (t : Tok) :
    cellList a0 a1 (pt t) = [t] := rfl

/-! ## The nested lists of the word -/

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

/-- A number given by a digit cell. -/
noncomputable abbrev dgl (d : Dig) (a0 a1 : A) : List Tok := cellList a0 a1 (dg d)

open Classical in
/-- The database section. -/
noncomputable def dbSec : List (List (List Tok)) :=
  ((As A).flatMap fun u => (As A).flatMap fun v =>
    if R u v then [[[b0], dgl eq0 u v, dgl eq1 u v]] else []) ++
  [[[b1], dgl isMin (bot A) (bot A)]] ++
  (As A).map fun v => [[b1, b0], dgl eq0 v (bot A)]

/-- The head of the query. -/
noncomputable def headSec : List (List (List Tok)) :=
  [(As A).map fun v => dgl eq0 v (bot A)]

/-- The body of the query. -/
noncomputable def bodySec : List (List (List Tok)) :=
  [[[b1], dgl isMin (bot A) (bot A)]] ++
  ((As A).map fun v => [[b0], dgl eq0 v (bot A), dgl succ0 v (bot A)]) ++
  [[[b1], dgl (const false) (bot A) (bot A)]] ++
  (As A).map fun v => [[b1, b0], dgl eq0 v (bot A)]

/-- The threshold section. -/
noncomputable def thSecD : Case → List (List (List Tok))
  | .elemW => [[[b0], dgl (const true) (bot A) (bot A), [b1]]]
  | _ => []

/-- The five sections. -/
noncomputable def Dsecs (c : Case) : List (List (List (List Tok))) :=
  [dbSec R, headSec (A := A), bodySec (A := A), [], thSecD (A := A) c]

/-- The unary threshold after the sections. -/
noncomputable def tailW : Case → List Tok
  | .elem => (As A).flatMap fun _ => [Tok.u]
  | .qd => ((As A).flatMap fun _ => [Tok.u, Tok.u]) ++ [Tok.u]
  | .elemW => []

theorem W_eq_ser (c : Case) : W R c = serD (Dsecs R c) ++ tailW (A := A) c := by
  rw [W_eq_segments]
  cases c <;>
  simp [layoutList, segment, serD, Dsecs, dbSec, headSec, bodySec, thSecD, tailW, thCells,
    uCells, uLast, List.flatMap_cons]

end Proof
