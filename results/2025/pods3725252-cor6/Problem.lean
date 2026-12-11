import Mathlib

/-!
# MCS Counting on binary strings

The counting problem of Corollary 6 of "The Complexity of Maximal Common
Subsequence Enumeration" (Buzzega, Conte, Kobayashi, Kurita, Punzi):
*MCS Counting* (Problem 5), restricted to instances whose strings are binary.

Given a set `S = {S₁, …, S_k}` of strings over a binary alphabet, MCS Counting
asks for the number of maximal common subsequences (MCSs) of `S`.

The binary alphabet `Σ` (with `|Σ| = 2`) is modelled by `Bool`, and a binary
string (an element of `Σ*`) by `List Bool`.
-/

namespace Problem

/-- A binary string: an element of `Σ*` for the two-letter alphabet `Σ = Bool`. -/
abbrev BinString : Type := List Bool

/-- An instance of MCS Counting on binary strings: the strings `S₁, …, S_k`
of the input set `S`, listed in some order. -/
abbrev Instance : Type := List BinString

/-- `Y` is a subsequence of `X` (equivalently, `X` is a supersequence of `Y`):
there is an increasing sequence of positions `δ₁ < ⋯ < δ_|Y|` of `X` with
`X[δ₁] X[δ₂] ⋯ X[δ_|Y|] = Y`. This is `List.Sublist` (`Y <+ X`). -/
def IsSubseq (Y X : BinString) : Prop := List.Sublist Y X

/-- `X` is a common subsequence of `S`: every string `Sᵢ` of `S` contains `X`
as a subsequence. -/
def IsCommonSubseq (S : Instance) (X : BinString) : Prop :=
  ∀ Si ∈ S, IsSubseq X Si

/-- `X` is a maximal common subsequence (MCS) of `S`: `X` is a common
subsequence of `S`, and no supersequence of `X` other than `X` itself is a
common subsequence of `S`. -/
def IsMCS (S : Instance) (X : BinString) : Prop :=
  IsCommonSubseq S X ∧ ∀ Y : BinString, IsSubseq X Y → IsCommonSubseq S Y → Y = X

/-- The size of an instance: the total size `‖S‖ = Σᵢ |Sᵢ|` of the strings,
plus one per string (one delimiter per string in the encoding). -/
def size (S : Instance) : ℕ := (S.map List.length).sum + S.length

instance (Y X : BinString) : Decidable (IsSubseq Y X) :=
  inferInstanceAs (Decidable (List.Sublist Y X))

instance (S : Instance) (X : BinString) : Decidable (IsCommonSubseq S X) :=
  inferInstanceAs (Decidable (∀ Si ∈ S, IsSubseq X Si))

/-- The maximality condition of `IsMCS` with the supersequences `Y` ranging
over the subsequences of a given string `a`. -/
def IsMCSWithin (a : BinString) (S : Instance) (X : BinString) : Prop :=
  IsCommonSubseq S X ∧ ∀ Y ∈ a.sublists, IsSubseq X Y → IsCommonSubseq S Y → Y = X

instance (a : BinString) (S : Instance) (X : BinString) :
    Decidable (IsMCSWithin a S X) :=
  inferInstanceAs (Decidable (IsCommonSubseq S X ∧
    ∀ Y ∈ a.sublists, IsSubseq X Y → IsCommonSubseq S Y → Y = X))

/-- When `a` is one of the strings of the instance, every common subsequence is
a subsequence of `a`, so `IsMCSWithin a` coincides with `IsMCS`. -/
theorem isMCS_iff_isMCSWithin (a : BinString) (rest : Instance) (X : BinString) :
    IsMCS (a :: rest) X ↔ IsMCSWithin a (a :: rest) X := by
  constructor
  · rintro ⟨hX, hmax⟩
    exact ⟨hX, fun Y _ hXY hY => hmax Y hXY hY⟩
  · rintro ⟨hX, hmax⟩
    refine ⟨hX, fun Y hXY hY => hmax Y ?_ hXY hY⟩
    exact List.mem_sublists.mpr (hY a List.mem_cons_self)

/-- An instance with no string has no MCS: every binary string is then a common
subsequence, and appending a symbol gives a strictly longer one. -/
theorem not_isMCS_nil (X : BinString) : ¬ IsMCS [] X := by
  rintro ⟨_, hmax⟩
  have h := hmax (X ++ [true]) (List.sublist_append_left X [true])
    (fun Si hSi => absurd hSi List.not_mem_nil)
  have := congrArg List.length h
  simp at this

/-- The number of maximal common subsequences of `S`, computed by checking each
subsequence of the first string of `S` (when `S` has no string, there is no MCS
and the count is `0`). It equals `Set.ncard {X | IsMCS S X}`, see
`count_eq_ncard`. -/
def count : Instance → ℕ
  | [] => 0
  | a :: rest => (a.sublists.toFinset.filter (IsMCSWithin a (a :: rest))).card

/-- `count S` is the number of maximal common subsequences of `S`. -/
theorem count_eq_ncard (S : Instance) : count S = Set.ncard {X : BinString | IsMCS S X} := by
  cases S with
  | nil =>
    have : {X : BinString | IsMCS [] X} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr not_isMCS_nil
    simp [count, this]
  | cons a rest =>
    have : {X : BinString | IsMCS (a :: rest) X} =
        ↑(a.sublists.toFinset.filter (IsMCSWithin a (a :: rest))) := by
      ext X
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, List.mem_toFinset]
      rw [isMCS_iff_isMCSWithin]
      constructor
      · intro h
        exact ⟨List.mem_sublists.mpr (h.1 a List.mem_cons_self), h⟩
      · exact fun h => h.2
    rw [this, Set.ncard_coe_finset]
    rfl

end Problem
