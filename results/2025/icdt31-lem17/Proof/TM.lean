import DescriptiveComplexity.Machines

/-!
# Local windows of a deterministic space-bounded run

Labels of tape cells: `sep` (a separator), `c0 s` (a cell holding `s`, head elsewhere),
`c1 s q` (a cell holding `s`, with the head on it in state `q`). `Succ3 a b c d` says that
`d` is the correct successor, one configuration later, of the middle cell `b` of the
window `a b c` (`a`/`c` being its left/right neighbours, `sep` at the borders). A
configuration with no step is followed by itself.
-/

namespace Proof

open DescriptiveComplexity

inductive Lab (A : Type) where
  | sep : Lab A
  | c0 : A → Lab A
  | c1 : A → A → Lab A
  deriving DecidableEq

namespace TMP

variable {A : Type} (M : TMData A)

def MvR (q s q' w : A) : Prop :=
  ∃ τ, M.Tr τ ∧ M.Src τ q ∧ M.Read τ s ∧ M.Dst τ q' ∧ M.Write τ w ∧ M.Right τ

def MvL (q s q' w : A) : Prop :=
  ∃ τ, M.Tr τ ∧ M.Src τ q ∧ M.Read τ s ∧ M.Dst τ q' ∧ M.Write τ w ∧ ¬ M.Right τ

/-- The head is on the left neighbour and moves right, into state `q'`. -/
def LR (a : Lab A) (q' : A) : Prop := ∃ sa qa w, a = .c1 sa qa ∧ MvR M qa sa q' w

/-- The head is on the right neighbour and moves left, into state `q'`. -/
def RL (c : Lab A) (q' : A) : Prop := ∃ sc qc w, c = .c1 sc qc ∧ MvL M qc sc q' w

/-- The head (in state `q` reading `s`) can move, writing `w`. -/
def CanW (a c : Lab A) (q s w : A) : Prop :=
  ∃ q', (MvR M q s q' w ∧ c ≠ .sep) ∨ (MvL M q s q' w ∧ a ≠ .sep)

def Succ3 (a b c d : Lab A) : Prop :=
  match b with
  | .sep => d = .sep
  | .c0 s => (∃ q', LR M a q' ∧ d = .c1 s q') ∨
      ((¬ ∃ q', LR M a q') ∧ ∃ q', RL M c q' ∧ d = .c1 s q') ∨
      ((¬ ∃ q', LR M a q') ∧ (¬ ∃ q', RL M c q') ∧ d = .c0 s)
  | .c1 s q => (∃ w, CanW M a c q s w ∧ d = .c0 w) ∨ ((¬ ∃ w, CanW M a c q s w) ∧ d = .c1 s q)

def Stop (b : Lab A) : Prop := ∃ s q, b = .c1 s q ∧ M.Acc q

variable {M}

section Det

variable (hdet : M.Deterministic)
include hdet

theorem mvR_mvR {q s q1 w1 q2 w2 : A} (h1 : MvR M q s q1 w1) (h2 : MvR M q s q2 w2) :
    q1 = q2 ∧ w1 = w2 := by
  obtain ⟨τ, ht, hs, hr, hd, hw, -⟩ := h1
  obtain ⟨τ', ht', hs', hr', hd', hw', -⟩ := h2
  obtain rfl := hdet.2.1 τ τ' q s ht ht' hs hs' hr hr'
  exact ⟨hdet.2.2.1 _ _ _ hd hd', hdet.2.2.2 _ _ _ hw hw'⟩

theorem mvL_mvL {q s q1 w1 q2 w2 : A} (h1 : MvL M q s q1 w1) (h2 : MvL M q s q2 w2) :
    q1 = q2 ∧ w1 = w2 := by
  obtain ⟨τ, ht, hs, hr, hd, hw, -⟩ := h1
  obtain ⟨τ', ht', hs', hr', hd', hw', -⟩ := h2
  obtain rfl := hdet.2.1 τ τ' q s ht ht' hs hs' hr hr'
  exact ⟨hdet.2.2.1 _ _ _ hd hd', hdet.2.2.2 _ _ _ hw hw'⟩

theorem mvR_mvL {q s q1 w1 q2 w2 : A} (h1 : MvR M q s q1 w1) (h2 : MvL M q s q2 w2) : False := by
  obtain ⟨τ, ht, hs, hr, -, -, hR⟩ := h1
  obtain ⟨τ', ht', hs', hr', -, -, hR'⟩ := h2
  obtain rfl := hdet.2.1 τ τ' q s ht ht' hs hs' hr hr'
  exact hR' hR

theorem LR_unique {a : Lab A} {q1 q2 : A} (h1 : LR M a q1) (h2 : LR M a q2) : q1 = q2 := by
  obtain ⟨s, q, w, rfl, h1⟩ := h1
  obtain ⟨s', q', w', he, h2⟩ := h2
  cases he
  exact (mvR_mvR hdet h1 h2).1

theorem RL_unique {a : Lab A} {q1 q2 : A} (h1 : RL M a q1) (h2 : RL M a q2) : q1 = q2 := by
  obtain ⟨s, q, w, rfl, h1⟩ := h1
  obtain ⟨s', q', w', he, h2⟩ := h2
  cases he
  exact (mvL_mvL hdet h1 h2).1

theorem CanW_unique {a c : Lab A} {q s w1 w2 : A} (h1 : CanW M a c q s w1)
    (h2 : CanW M a c q s w2) : w1 = w2 := by
  obtain ⟨q1, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h1 <;> obtain ⟨q2, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := h2
  · exact (mvR_mvR hdet h1 h2).2
  · exact (mvR_mvL hdet h1 h2).elim
  · exact (mvR_mvL hdet h2 h1).elim
  · exact (mvL_mvL hdet h1 h2).2

/-- **The successor of a window is unique.** -/
theorem succ3_functional {a b c d d' : Lab A} (h : Succ3 M a b c d) (h' : Succ3 M a b c d') :
    d = d' := by
  cases b with
  | sep => simp only [Succ3] at h h'; rw [h, h']
  | c0 s =>
    simp only [Succ3] at h h'
    rcases h with ⟨q, hq, rfl⟩ | ⟨hn, q, hq, rfl⟩ | ⟨hn, hn', rfl⟩ <;>
      rcases h' with ⟨q', hq', rfl⟩ | ⟨hn2, q', hq', rfl⟩ | ⟨hn2, hn2', rfl⟩
    · rw [LR_unique hdet hq hq']
    · exact (hn2 ⟨q, hq⟩).elim
    · exact (hn2 ⟨q, hq⟩).elim
    · exact (hn ⟨q', hq'⟩).elim
    · rw [RL_unique hdet hq hq']
    · exact (hn2' ⟨q, hq⟩).elim
    · exact (hn ⟨q', hq'⟩).elim
    · exact (hn' ⟨q', hq'⟩).elim
    · rfl
  | c1 s q =>
    simp only [Succ3] at h h'
    rcases h with ⟨w, hw, rfl⟩ | ⟨hn, rfl⟩ <;> rcases h' with ⟨w', hw', rfl⟩ | ⟨hn', rfl⟩
    · rw [CanW_unique hdet hw hw']
    · exact (hn' ⟨w, hw⟩).elim
    · exact (hn ⟨w', hw'⟩).elim
    · rfl

end Det

end TMP

end Proof
