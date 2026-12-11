import Proof.History
import Proof.NFA

/-! # Letter patterns for cells -/

namespace Proof

open Problem

/-- The number of the letter of a bit. -/
def bitN (b : Bool) : ℕ := if b then 1 else 0

theorem bitL_val (b : Bool) : (bitL b).val = bitN b := by cases b <;> rfl

/-- The pattern of bits: any bit, or a fixed one. -/
def bpat (bc : List (Option Bool)) : List (List ℕ) :=
  bc.map fun o => match o with
    | none => [0, 1]
    | some b => [bitN b]

/-- A bit list matches a list of bit constraints. -/
def Matches (a : List Bool) (bc : List (Option Bool)) : Prop :=
  List.Forall₂ (fun b o => o = none ∨ o = some b) a bc

theorem forall₂_append_right_iff' {α β : Type*} (R : α → β → Prop) (w : List α)
    (p1 p2 : List β) :
    List.Forall₂ R w (p1 ++ p2) ↔ ∃ u v, w = u ++ v ∧ List.Forall₂ R u p1 ∧ List.Forall₂ R v p2 := by
  induction p1 generalizing w with
  | nil => simp
  | cons b p1 ih =>
    cases w with
    | nil => simp
    | cons a w =>
      simp only [List.cons_append, List.forall₂_cons, ih]
      constructor
      · rintro ⟨h1, u, v, rfl, h2, h3⟩; exact ⟨a :: u, v, rfl, List.Forall₂.cons h1 h2, h3⟩
      · rintro ⟨u, v, h, hu, hv⟩
        cases u with
        | nil => cases hu
        | cons a' u =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [List.forall₂_cons] at hu
          exact ⟨hu.1, u, v, rfl, hu.2, hv⟩

theorem matches_append (a : List Bool) (bc1 bc2 : List (Option Bool)) :
    Matches a (bc1 ++ bc2) ↔ ∃ a1 a2, a = a1 ++ a2 ∧ Matches a1 bc1 ∧ Matches a2 bc2 :=
  forall₂_append_right_iff' _ _ _ _

theorem matches_length {a : List Bool} {bc : List (Option Bool)} (h : Matches a bc) :
    a.length = bc.length := List.Forall₂.length_eq h

theorem matches_some (a c : List Bool) : Matches a (c.map some) ↔ a = c := by
  induction c generalizing a with
  | nil => cases a <;> simp [Matches]
  | cons b c ih =>
    cases a with
    | nil => simp [Matches]
    | cons x a =>
      simp only [Matches, List.map_cons, List.forall₂_cons] at ih ⊢
      rw [ih]
      simp [eq_comm]

theorem matches_none (a : List Bool) (N : ℕ) : Matches a (List.replicate N none) ↔ a.length = N := by
  induction N generalizing a with
  | zero => cases a <;> simp [Matches]
  | succ N ih =>
    cases a with
    | nil => simp [Matches]
    | cons x a =>
      simp only [Matches, List.replicate_succ, List.forall₂_cons] at ih ⊢
      rw [ih]
      simp

theorem forall₂_bpat (w : List (Fin 5)) (bc : List (Option Bool)) :
    List.Forall₂ (fun (x : Fin 5) S => x.val ∈ S) w (bpat bc) ↔
      ∃ a, Matches a bc ∧ w = a.map bitL := by
  induction bc generalizing w with
  | nil => cases w <;> simp [bpat, Matches]
  | cons o bc ih =>
    cases w with
    | nil => simp [bpat, Matches]
    | cons x w =>
      simp only [bpat, List.map_cons, List.forall₂_cons] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨hx, a, ha, rfl⟩
        cases o with
        | none =>
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with hx | hx
          · exact ⟨false :: a, List.Forall₂.cons (Or.inl rfl) ha, by simp [bitL]; exact Fin.ext hx⟩
          · exact ⟨true :: a, List.Forall₂.cons (Or.inl rfl) ha, by simp [bitL]; exact Fin.ext hx⟩
        | some b =>
          simp only [List.mem_singleton] at hx
          refine ⟨b :: a, List.Forall₂.cons (Or.inr rfl) ha, ?_⟩
          simp only [List.map_cons, List.cons.injEq, and_true]
          exact Fin.ext (by rw [hx, bitL_val])
      · rintro ⟨a, ha, h⟩
        cases a with
        | nil => cases ha
        | cons b a =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [Matches, List.forall₂_cons] at ha
          refine ⟨?_, a, ha.2, rfl⟩
          rcases ha.1 with rfl | rfl
          · cases b <;> simp [bitL]
          · simp [bitL_val]

/-- The pattern of a cell: `|`, the code `c` and an address matching `bc`. -/
def cellPat (c : List Bool) (bc : List (Option Bool)) : List (List ℕ) :=
  [2] :: bpat (c.map some ++ bc)

theorem mem_chain_cellPat (c : List Bool) (bc : List (Option Bool)) (w : List (Fin 5)) :
    w ∈ (chain (cellPat c bc)).lang 5 ↔ ∃ a, Matches a bc ∧ w = bar :: (c ++ a).map bitL := by
  rw [mem_chain_lang]
  cases w with
  | nil => simp [cellPat]
  | cons x w =>
    simp only [cellPat, List.forall₂_cons, List.mem_singleton, forall₂_bpat, matches_append,
      matches_some]
    constructor
    · rintro ⟨hx, a, ⟨a1, a2, rfl, rfl, h2⟩, rfl⟩
      exact ⟨a2, h2, by rw [show x = bar from Fin.ext hx]⟩
    · rintro ⟨a, ha, h⟩
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, c ++ a, ⟨c, a, rfl, rfl, ha⟩, rfl⟩

/-- Cells with a code among `cs` and an address matching `bc`. -/
def cellNFA (cs : List (List Bool)) (bc : List (Option Bool)) : NFAData :=
  union (cs.map fun c => chain (cellPat c bc))

theorem mem_cellNFA (cs : List (List Bool)) (bc : List (Option Bool)) (w : List (Fin 5)) :
    w ∈ (cellNFA cs bc).lang 5 ↔ ∃ c ∈ cs, ∃ a, Matches a bc ∧ w = bar :: (c ++ a).map bitL := by
  rw [cellNFA, mem_union_lang]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hw⟩
    exact ⟨c, hc, (mem_chain_cellPat c bc w).1 hw⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨_, ⟨c, hc, rfl⟩, (mem_chain_cellPat c bc w).2 h⟩

theorem nil_not_mem_cellNFA (cs : List (List Bool)) (bc : List (Option Bool)) :
    [] ∉ (cellNFA cs bc).lang 5 := by
  rw [mem_cellNFA]; simp

namespace Sys

variable (S : Sys)

theorem mem_cellNFA_tiles (ts : List S.T) (bc : List (Option Bool)) (w : List (Fin 5)) :
    w ∈ (cellNFA (ts.map S.code) bc).lang 5 ↔ ∃ t ∈ ts, ∃ a, Matches a bc ∧ w = S.cellW t a := by
  rw [mem_cellNFA]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, rfl⟩; exact ⟨t, ht, a, ha, rfl⟩
  · rintro ⟨t, ht, a, ha, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, a, ha, rfl⟩

end Sys

end Proof
