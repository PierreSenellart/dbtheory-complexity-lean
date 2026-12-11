import Proof.CRPQ
import Proof.Machine.Main

/-!
# The reduction, for a fixed machine

The instance of the minimization problem built from a machine `tm` and an input `w`: the letters
of the system `TM.sys tm w m` are coded by natural numbers (`Proof.code`), the pattern `K` and
the patterns `Lⱼ` become NFAs, and the query `δ` of Theorem 6.2 is built from them.
-/

namespace Proof

open Problem Turing Turing.MultiTapeTM

/-- The code of a letter, from an injective numbering of the cells. -/
def code {C : Type} (idx : C → ℕ) : Sym C → ℕ
  | .start => 0
  | .stop => 1
  | .sep => 2
  | .bit j b => 3 + 4 * j + (if b then 1 else 0)
  | .dollar j => 3 + 4 * j + 2
  | .cell c => 3 + 4 * idx c + 3

theorem code_injective {C : Type} {idx : C → ℕ} (h : Function.Injective idx) :
    Function.Injective (code idx) := by
  intro x y hxy
  cases x <;> cases y <;> simp only [code] at hxy
  all_goals first
    | rfl
    | (exfalso; omega)
    | (exfalso; split_ifs at hxy <;> omega)
    | skip
  · rename_i j b j' b'
    simp only [Sym.bit.injEq]
    cases b <;> cases b' <;> simp at hxy ⊢ <;> omega
  · simp only [Sym.dollar.injEq]; omega
  · simp only [Sym.cell.injEq]; exact h (by omega)


/-! ### Generic facts -/

theorem PMatch.length_le {α : Type} {pat : List (List α × List α)} {w : List α}
    (h : PMatch pat w) : pat.length ≤ w.length := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => simp; omega

theorem PMatch.mem {α : Type} {pat : List (List α × List α)} {w : List α}
    (h : PMatch pat w) : ∀ x ∈ w, ∃ s ∈ pat, x ∈ s.1 ∨ x ∈ s.2 := by
  induction h with
  | nil => simp
  | @cons S T rest a u v ha hu _ ih =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨(S, T), by simp, Or.inl ha⟩
    · exact ⟨(S, T), by simp, Or.inr (hu x hx)⟩
    · obtain ⟨s, hs, h⟩ := ih x hx
      exact ⟨s, by simp [hs], h⟩

theorem infix_map_iff {α β : Type} {g : α → β} {f : List β} {l : List α} (h : f <:+: l.map g) :
    ∃ l', l' <:+: l ∧ f = l'.map g := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hst.symm
  obtain ⟨l3, l4, rfl, h3, h4⟩ := List.map_eq_append_iff.1 h1
  exact ⟨l4, ⟨l3, l2, rfl⟩, h4.symm⟩

/-- Coding patterns. -/
def numPats {C : Type} (idx : C → ℕ) (pats : List (List (List (Sym C) × List (Sym C)))) :
    List (List (List ℕ × List ℕ)) :=
  pats.map fun pat => pat.map fun s => (s.1.map (code idx), s.2.map (code idx))

theorem accepts_numPats {C : Type} {idx : C → ℕ} (hidx : Function.Injective idx) {R : ℕ}
    {pats : List (List (List (Sym C) × List (Sym C)))} (hR : ∀ pat ∈ pats, pat.length ≤ R)
    (u : List ℕ) :
    (patsNFA R (numPats idx pats)).Accepts u ↔
      ∃ pat ∈ pats, ∃ su, u = su.map (code idx) ∧ PMatch pat su := by
  rw [accepts_patsNFA_iff (by
    intro pat hpat
    simp only [numPats, List.mem_map] at hpat
    obtain ⟨p, hp, rfl⟩ := hpat
    simpa using hR p hp)]
  simp only [numPats, List.mem_map]
  constructor
  · rintro ⟨_, ⟨pat, hpat, rfl⟩, h⟩
    exact ⟨pat, hpat, (pmatch_map_iff _ (code_injective hidx) pat u).1 h⟩
  · rintro ⟨pat, hpat, h⟩
    exact ⟨_, ⟨pat, hpat, rfl⟩, (pmatch_map_iff _ (code_injective hidx) pat u).2 h⟩

end Proof
