import Proof.XX

/-!
# A gadget for four-legged languages with body the neutral letter

Let `A = a A₁`, `B`, `C`, `D` be nonempty words with `A eee B ∈ reduce(L)`,
`C eee D ∈ reduce(L)` and no infix of `A eee D` in `L` (stable legs with body `e`, after
inserting the neutral letter twice, see `Proof.witness`). This file builds a gadget for such
a language, in the spirit of the gadgets of Figures 5 and 6 of the paper.

Unlike the paper, which uses two gadgets depending on whether some infix of `C e B` is in `L`
(Cases 1 and 2 of the proof of Theorem 5.3), we use a single gadget (found by a small
exhaustive search) whose cut sets hit every walk reading `… C e … e B …` through a junction,
so that it works in both cases: the potentials below never contain a word ending with
`C eee`-and-then-a-prefix-of-`B`.

Junctions: in-legs end at `p0, …, p4`, out-legs start at `q0, q1, q2`, and the body facts
(labelled `e`) are `x01 : p0 → q1`, `x12 : p1 → q2`, `x20 : p2 → q0`, `x21 : p2 → q1`,
`x30 : p3 → q0`, `x32 : p3 → q2`, `x41 : p4 → q1`. In-legs: `tin -A₁e-> p0`,
`tout -A₁e-> p1` (after the endpoint facts `a`), `C e` into `p2`, `Ae` and `Ce` into `p3` and
into `p4`; out-legs: `eD` from `q0`, `eB` and `eD` from `q1` and from `q2`. The legs that are
cut are split so that the cut fact is a single `e`.
-/

namespace Proof

open Problem

/-- Junction nodes. -/
inductive FJ
  | p0 | p1 | p2 | p3 | p4 | q0 | q1 | q2
  | sC2 | sA3 | sC3 | sA4 | sC4 | mC2 | mC3
  | mD0 | mB1 | mD1 | mB2 | kD0 | kB1 | kD1 | kB2 | kD2
  deriving DecidableEq

instance : Fintype FJ := ⟨{.p0, .p1, .p2, .p3, .p4, .q0, .q1, .q2, .sC2, .sA3, .sC3, .sA4, .sC4,
  .mC2, .mC3, .mD0, .mB1, .mD1, .mB2, .kD0, .kB1, .kD1, .kB2, .kD2}, by
    intro x; cases x <;> simp⟩

/-- Edges. -/
inductive FW
  | fin | fout | c2b | c2e | a3 | c3b | c3e | a4 | c4
  | x01 | x12 | x20 | x21 | x30 | x32 | x41
  | d0e | d0b | b1e | b1b | d1e | d1b | b2e | b2b | d2
  deriving DecidableEq

instance : Fintype FW := ⟨{.fin, .fout, .c2b, .c2e, .a3, .c3b, .c3e, .a4, .c4, .x01, .x12, .x20,
  .x21, .x30, .x32, .x41, .d0e, .d0b, .b1e, .b1b, .d1e, .d1b, .b2e, .b2b, .d2}, by
    intro x; cases x <;> simp⟩

variable {n : ℕ}

/-- Source of an edge. -/
def FW.src : FW → Pt FJ
  | .fin => .tin
  | .fout => .tout
  | .c2b => .int .sC2
  | .c2e => .int .mC2
  | .a3 => .int .sA3
  | .c3b => .int .sC3
  | .c3e => .int .mC3
  | .a4 => .int .sA4
  | .c4 => .int .sC4
  | .x01 => .int .p0
  | .x12 => .int .p1
  | .x20 => .int .p2
  | .x21 => .int .p2
  | .x30 => .int .p3
  | .x32 => .int .p3
  | .x41 => .int .p4
  | .d0e => .int .q0
  | .d0b => .int .mD0
  | .b1e => .int .q1
  | .b1b => .int .mB1
  | .d1e => .int .q1
  | .d1b => .int .mD1
  | .b2e => .int .q2
  | .b2b => .int .mB2
  | .d2 => .int .q2

/-- Target of an edge. -/
def FW.tgt : FW → FJ
  | .fin => .p0
  | .fout => .p1
  | .c2b => .mC2
  | .c2e => .p2
  | .a3 => .p3
  | .c3b => .mC3
  | .c3e => .p3
  | .a4 => .p4
  | .c4 => .p4
  | .x01 => .q1
  | .x12 => .q2
  | .x20 => .q0
  | .x21 => .q1
  | .x30 => .q0
  | .x32 => .q2
  | .x41 => .q1
  | .d0e => .mD0
  | .d0b => .kD0
  | .b1e => .mB1
  | .b1b => .kB1
  | .d1e => .mD1
  | .d1b => .kD1
  | .b2e => .mB2
  | .b2b => .kB2
  | .d2 => .kD2

section Words

variable (a e : Fin n) (A₁ B C D : List (Fin n))

/-- Word of an edge. -/
def FW.word : FW → List (Fin n)
  | .fin => A₁ ++ [e]
  | .fout => A₁ ++ [e]
  | .c2b => C
  | .c2e => [e]
  | .a3 => a :: A₁ ++ [e]
  | .c3b => C
  | .c3e => [e]
  | .a4 => a :: A₁ ++ [e]
  | .c4 => C ++ [e]
  | .x01 => [e]
  | .x12 => [e]
  | .x20 => [e]
  | .x21 => [e]
  | .x30 => [e]
  | .x32 => [e]
  | .x41 => [e]
  | .d0e => [e]
  | .d0b => D
  | .b1e => [e]
  | .b1b => B
  | .d1e => [e]
  | .d1b => D
  | .b2e => [e]
  | .b2b => B
  | .d2 => e :: D

/-- The four-legged gadget. -/
abbrev flGadget (hC : C ≠ []) (hB : B ≠ []) (hD : D ≠ []) : WGadget n where
  J := FJ
  W := FW
  src := FW.src
  tgt := FW.tgt
  word := FW.word a e A₁ B C D
  word_ne w := by cases w <;> simp [FW.word, hB, hC, hD]
  a := a

/-! Base words of the potentials. -/

/-- `A e`. -/ def uAe : List (Fin n) := a :: A₁ ++ [e]
/-- `A₁ e`. -/ def uA₁e : List (Fin n) := A₁ ++ [e]
/-- `A ee`. -/ def uAee : List (Fin n) := a :: A₁ ++ [e, e]
/-- `A₁ ee`. -/ def uA₁ee : List (Fin n) := A₁ ++ [e, e]
/-- `A eee`. -/ def uAeee : List (Fin n) := a :: A₁ ++ [e, e, e]
/-- `A₁ eee`. -/ def uA₁eee : List (Fin n) := A₁ ++ [e, e, e]
/-- `A eee D`. -/ def uAeeeD : List (Fin n) := a :: A₁ ++ [e, e, e] ++ D
/-- `A₁ eee B`. -/ def uA₁eeeB : List (Fin n) := A₁ ++ [e, e, e] ++ B
/-- `A₁ eee D`. -/ def uA₁eeeD : List (Fin n) := A₁ ++ [e, e, e] ++ D
/-- `C e`. -/ def uCe : List (Fin n) := C ++ [e]
/-- `C ee`. -/ def uCee : List (Fin n) := C ++ [e, e]

/-- Base words for the pattern where the in-fact is cut. -/
def base₁ : FJ → List (List (Fin n))
  | .p0 => [uA₁e e A₁]
  | .p1 => [uAe a e A₁]
  | .p2 => [[]]
  | .p3 => [uAe a e A₁]
  | .p4 => [uAe a e A₁, uCe e C]
  | .q0 => [uAee a e A₁]
  | .q1 => [uA₁ee e A₁]
  | .q2 => [uAee a e A₁]
  | .mC2 => [C]
  | .mC3 => [C]
  | .mD0 => [uAeee a e A₁]
  | .kD0 => [uAeeeD a e A₁ D]
  | .mB1 => [uA₁eee e A₁]
  | .kB1 => [uA₁eeeB e A₁ B]
  | .mD1 => [uA₁eee e A₁]
  | .kD1 => [uA₁eeeD e A₁ D]
  | .mB2 => [[]]
  | .kB2 => [B]
  | .kD2 => [uAeeeD a e A₁ D]
  | _ => [[]]

/-- Base words for the pattern where the out-fact is cut. -/
def base₂ : FJ → List (List (Fin n))
  | .p0 => [uAe a e A₁]
  | .p1 => [uA₁e e A₁]
  | .p2 => [uCe e C]
  | .p3 => [uAe a e A₁, uCe e C]
  | .p4 => [uAe a e A₁, uCe e C]
  | .q0 => [uAee a e A₁, uCee e C]
  | .q1 => [uAee a e A₁, uCee e C]
  | .q2 => [uA₁ee e A₁]
  | .mC2 => [C]
  | .mC3 => [C]
  | .mD0 => [[]]
  | .kD0 => [D]
  | .mB1 => [[]]
  | .kB1 => [B]
  | .mD1 => [[]]
  | .kD1 => [D]
  | .mB2 => [uA₁eee e A₁]
  | .kB2 => [uA₁eeeB e A₁ B]
  | .kD2 => [uA₁eeeD e A₁ D]
  | _ => [[]]

end Words

theorem flGadget_good {L : Set (List (Fin n))} (a e : Fin n) (A₁ B C D : List (Fin n))
    (hB : B ≠ []) (hC : C ≠ []) (hD : D ≠ [])
    (hAB : a :: A₁ ++ [e, e, e] ++ B ∈ reduce L) (hCD : C ++ [e, e, e] ++ D ∈ reduce L)
    (hAD : Safe L (a :: A₁ ++ [e, e, e] ++ D)) :
    (flGadget a e A₁ B C D hC hB hD).toGadget.Good L 4 := by
  have hBl : 0 < B.length := List.length_pos_iff.mpr hB
  have hCl : 0 < C.length := List.length_pos_iff.mpr hC
  have hDl : 0 < D.length := List.length_pos_iff.mpr hD
  -- safe words
  have s0 : Safe L [] := safe_of_strict hAB List.nil_infix (by simp)
  have sa : Safe L [a] := safe_of_strict hAB ⟨[], A₁ ++ [e, e, e] ++ B, by simp⟩ (by simp)
  have sAe : Safe L (uAe a e A₁) :=
    safe_of_strict hAB ⟨[], [e, e] ++ B, by simp [uAe]⟩ (by simp [uAe])
  have sA₁e : Safe L (uA₁e e A₁) :=
    safe_of_strict hAB ⟨[a], [e, e] ++ B, by simp [uA₁e]⟩ (by simp [uA₁e])
  have sAee : Safe L (uAee a e A₁) :=
    safe_of_strict hAB ⟨[], [e] ++ B, by simp [uAee]⟩ (by simp [uAee])
  have sA₁ee : Safe L (uA₁ee e A₁) :=
    safe_of_strict hAB ⟨[a], [e] ++ B, by simp [uA₁ee]⟩ (by simp [uA₁ee])
  have sAeee : Safe L (uAeee a e A₁) :=
    safe_of_strict hAB ⟨[], B, by simp [uAeee]⟩ (by simp [uAeee] <;> omega)
  have sA₁eee : Safe L (uA₁eee e A₁) :=
    safe_of_strict hAB ⟨[a], B, by simp [uA₁eee]⟩ (by simp [uA₁eee] <;> omega)
  have sAeeeD : Safe L (uAeeeD a e A₁ D) := hAD
  have sA₁eeeB : Safe L (uA₁eeeB e A₁ B) :=
    safe_of_strict hAB ⟨[a], [], by simp [uA₁eeeB]⟩ (by simp [uA₁eeeB])
  have sA₁eeeD : Safe L (uA₁eeeD e A₁ D) := hAD.mono ⟨[a], [], by simp [uA₁eeeD]⟩
  have sC : Safe L C := safe_of_strict hCD ⟨[], [e, e, e] ++ D, by simp⟩ (by simp)
  have sCe : Safe L (uCe e C) :=
    safe_of_strict hCD ⟨[], [e, e] ++ D, by simp [uCe]⟩ (by simp [uCe])
  have sCee : Safe L (uCee e C) :=
    safe_of_strict hCD ⟨[], [e] ++ D, by simp [uCee]⟩ (by simp [uCee])
  have sB : Safe L B :=
    safe_of_strict hAB ⟨a :: A₁ ++ [e, e, e], [], by simp⟩ (by simp <;> omega)
  have sD : Safe L D :=
    safe_of_strict hCD ⟨C ++ [e, e, e], [], by simp⟩ (by simp <;> omega)
  have hE : ∀ X : List (Fin n), [e] <:+ X ++ [e, e] := fun X => ⟨X ++ [e], by simp⟩
  refine (flGadget a e A₁ B C D hC hB hD).good_of (L := L) (j := 4) ?_ s0.not_mem sa.not_mem
    ({FW.c2e, FW.c3e, FW.b2e, FW.x41} : Set FW) (base₁ a e A₁ B C D) ?_ ?_
    ({FW.d0e, FW.b1e, FW.d1e, FW.x32} : Set FW) (base₂ a e A₁ B C D) ?_ ?_
    ![⟨none, .int .sA4, [.a4, .x41, .b1e, .b1b]⟩, ⟨none, .int .sC2, [.c2b, .c2e, .x21, .d1e, .d1b]⟩,
      ⟨none, .int .sC3, [.c3b, .c3e, .x30, .d0e, .d0b]⟩, ⟨none, .int .sA3, [.a3, .x32, .b2e, .b2b]⟩]
    ?_ ?_
    ![⟨some true, .tin, [.fin, .x01, .b1e, .b1b]⟩, ⟨none, .int .sC4, [.c4, .x41, .d1e, .d1b]⟩,
      ⟨none, .int .sC2, [.c2b, .c2e, .x20, .d0e, .d0b]⟩, ⟨none, .int .sC3, [.c3b, .c3e, .x32, .d2]⟩,
      ⟨some false, .tout, [.fout, .x12, .b2e, .b2b]⟩]
    ?_ ?_
  · show ∀ w w' : FW, w.src = w'.src → w.tgt = w'.tgt → w = w'
    decide
  · refine ⟨?_, ?_, s0, sa, ?_, ?_⟩
    · intro y; cases y <;> simp [base₁]
    · intro y b hb
      cases y <;> simp only [base₁, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
        rcases hb with rfl | rfl <;> assumption
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    · intro w hw b hb
      cases w <;> simp [WGadget.baseAt, FW.src, FW.tgt, FW.word, base₁, uAe, uA₁e, uAee, uA₁ee,
        uAeee, uA₁eee, uAeeeD, uA₁eeeB, uA₁eeeD, uCe, uCee] at hw hb ⊢ <;> subst hb <;> simp <;>
        first | exact hE A₁ | exact hE (a :: A₁)
  · show Set.ncard ({FW.c2e, FW.c3e, FW.b2e, FW.x41} : Set FW) ≤ 4
    rw [show ({FW.c2e, FW.c3e, FW.b2e, FW.x41} : Set FW) =
      ↑({FW.c2e, FW.c3e, FW.b2e, FW.x41} : Finset FW) by simp, Set.ncard_coe_finset]
    exact Finset.card_le_four
  · refine ⟨?_, ?_, sa, s0, ?_, ?_⟩
    · intro y; cases y <;> simp [base₂]
    · intro y b hb
      cases y <;> simp only [base₂, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
        rcases hb with rfl | rfl <;> assumption
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    · intro w hw b hb
      cases w <;> simp [WGadget.baseAt, FW.src, FW.tgt, FW.word, base₂, uAe, uA₁e, uAee, uA₁ee,
        uAeee, uA₁eee, uAeeeD, uA₁eeeB, uA₁eeeD, uCe, uCee] at hw hb ⊢ <;>
        rcases hb with rfl | rfl <;> simp
  · show Set.ncard ({FW.d0e, FW.b1e, FW.d1e, FW.x32} : Set FW) ≤ 4
    rw [show ({FW.d0e, FW.b1e, FW.d1e, FW.x32} : Set FW) =
      ↑({FW.d0e, FW.b1e, FW.d1e, FW.x32} : Finset FW) by simp, Set.ncard_coe_finset]
    exact Finset.card_le_four
  · intro k
    fin_cases k <;>
      simp [WGadget.LChain.Valid, WGadget.LChain.read, WGadget.IsChain, FW.src, FW.tgt, FW.word] <;>
      first | simpa using hAB.1 | simpa using hCD.1
  · intro k k' hne w hw hw'
    fin_cases k <;> fin_cases k' <;> (try exact absurd rfl hne) <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, List.mem_cons, List.not_mem_nil,
        or_false] at hw hw' <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp at hw'
  · intro k
    fin_cases k <;>
      simp [WGadget.LChain.Valid, WGadget.LChain.read, WGadget.IsChain, FW.src, FW.tgt, FW.word] <;>
      first | simpa using hAB.1 | simpa using hCD.1
  · intro k k' hne w hw hw'
    fin_cases k <;> fin_cases k' <;> (try exact absurd rfl hne) <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, List.mem_cons, List.not_mem_nil,
        or_false] at hw hw' <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp at hw'

end Proof
