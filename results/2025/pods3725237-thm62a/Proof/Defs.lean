import Proof.Wide

/-!
# The languages of the reduction

Following Figueira's reduction (the variation of Proposition 6.1 of the paper), a tiling of
a wide corridor is written as a word, and the query of the reduction compares

* `K`: the words starting with a correct bottom row (checked letter by letter), and
* `F`: the local errors (a union of "skip patterns" `ℓ₁ X* ℓ₂`), and
* `G₀ ∩ ⋂_d G_d`: the vertical errors, found by comparing the bits of two cells digit by digit.

A tiling is encoded as `$ cell cell ⋯ cell §`, the cells being listed row by row; a cell is a
tile letter `tile t r` (`r`: the cell starts a row) followed by one letter per digit, the
least significant first, each carrying its bit and the carry into it.
-/

set_option linter.unusedSectionVars false

namespace Enc

open DescriptiveComplexity FirstOrder Language

/-! ### Automata as relations -/

/-- A nondeterministic automaton with states `Q` over the alphabet `Λ`, given by relations. -/
structure Aut (Q Λ : Type) where
  init : Q → Prop
  final : Q → Prop
  step : Q → Λ → Q → Prop

namespace Aut

variable {Q Λ : Type} (N : Aut Q Λ)

/-- A run reading a word. -/
def Run : Q → List Λ → Q → Prop
  | p, [], q => p = q
  | p, a :: w, q => ∃ r, N.step p a r ∧ Run r w q

/-- Acceptance. -/
def Acc (w : List Λ) : Prop := ∃ p q, N.init p ∧ N.final q ∧ N.Run p w q

theorem run_nil (p q : Q) : N.Run p [] q ↔ p = q := Iff.rfl

theorem run_cons (p q : Q) (a : Λ) (w : List Λ) :
    N.Run p (a :: w) q ↔ ∃ r, N.step p a r ∧ N.Run r w q := Iff.rfl

theorem run_append : ∀ (u v : List Λ) (p q : Q), N.Run p (u ++ v) q ↔ ∃ r, N.Run p u r ∧ N.Run r v q
  | [], v, p, q => by simp [Run]
  | a :: u, v, p, q => by
    simp only [List.cons_append, Run]
    constructor
    · rintro ⟨r, hs, hr⟩
      obtain ⟨m, h1, h2⟩ := (run_append u v r q).mp hr
      exact ⟨m, ⟨r, hs, h1⟩, h2⟩
    · rintro ⟨m, ⟨r, hs, h1⟩, h2⟩
      exact ⟨r, hs, (run_append u v r q).mpr ⟨m, h1, h2⟩⟩

theorem run_singleton (p q : Q) (a : Λ) : N.Run p [a] q ↔ N.step p a q := by
  simp [Run]

/-- Union of two automata. -/
def union {Q' : Type} (M : Aut Q' Λ) : Aut (Q ⊕ Q') Λ where
  init := Sum.elim N.init M.init
  final := Sum.elim N.final M.final
  step p a q := match p, q with
    | Sum.inl p, Sum.inl q => N.step p a q
    | Sum.inr p, Sum.inr q => M.step p a q
    | _, _ => False

theorem run_union_inl {Q' : Type} (M : Aut Q' Λ) : ∀ (w : List Λ) (p : Q) (q : Q ⊕ Q'),
    (N.union M).Run (Sum.inl p) w q ↔ ∃ q', q = Sum.inl q' ∧ N.Run p w q'
  | [], p, q => by simp [Run, eq_comm]
  | a :: w, p, q => by
    simp only [Run]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases r with r | r
      · obtain ⟨q', rfl, h⟩ := (run_union_inl M w r q).mp hr
        exact ⟨q', rfl, r, hs, h⟩
      · exact hs.elim
    · rintro ⟨q', rfl, r, hs, hr⟩
      exact ⟨Sum.inl r, hs, (run_union_inl M w r _).mpr ⟨q', rfl, hr⟩⟩

theorem run_union_inr {Q' : Type} (M : Aut Q' Λ) : ∀ (w : List Λ) (p : Q') (q : Q ⊕ Q'),
    (N.union M).Run (Sum.inr p) w q ↔ ∃ q', q = Sum.inr q' ∧ M.Run p w q'
  | [], p, q => by simp [Run, eq_comm]
  | a :: w, p, q => by
    simp only [Run]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases r with r | r
      · exact hs.elim
      · obtain ⟨q', rfl, h⟩ := (run_union_inr M w r q).mp hr
        exact ⟨q', rfl, r, hs, h⟩
    · rintro ⟨q', rfl, r, hs, hr⟩
      exact ⟨Sum.inr r, hs, (run_union_inr M w r _).mpr ⟨q', rfl, hr⟩⟩

theorem acc_union {Q' : Type} (M : Aut Q' Λ) (w : List Λ) :
    (N.union M).Acc w ↔ N.Acc w ∨ M.Acc w := by
  constructor
  · rintro ⟨p, q, hp, hq, hr⟩
    rcases p with p | p
    · obtain ⟨q', rfl, h⟩ := (N.run_union_inl M w p q).mp hr
      exact Or.inl ⟨p, q', hp, hq, h⟩
    · obtain ⟨q', rfl, h⟩ := (N.run_union_inr M w p q).mp hr
      exact Or.inr ⟨p, q', hp, hq, h⟩
  · rintro (⟨p, q, hp, hq, hr⟩ | ⟨p, q, hp, hq, hr⟩)
    · exact ⟨Sum.inl p, Sum.inl q, hp, hq, (N.run_union_inl M w p _).mpr ⟨q, rfl, hr⟩⟩
    · exact ⟨Sum.inr p, Sum.inr q, hp, hq, (N.run_union_inr M w p _).mpr ⟨q, rfl, hr⟩⟩

/-- The automaton of a single word of one letter. -/
def single (a : Λ) : Aut Bool Λ where
  init p := p = false
  final p := p = true
  step p b q := p = false ∧ b = a ∧ q = true

theorem acc_single (a : Λ) (w : List Λ) : (single a).Acc w ↔ w = [a] := by
  constructor
  · rintro ⟨p, q, rfl, rfl, hr⟩
    rcases w with _ | ⟨b, w⟩
    · simp [Run] at hr
    · obtain ⟨r, ⟨-, rfl, rfl⟩, hr⟩ := hr
      rcases w with _ | ⟨c, w⟩
      · rfl
      · obtain ⟨r', ⟨h, -⟩, -⟩ := hr
        simp at h
  · rintro rfl
    exact ⟨false, true, rfl, rfl, true, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The automaton of all words over the letters satisfying `V`. -/
def univ (V : Λ → Prop) : Aut Unit Λ where
  init _ := True
  final _ := True
  step _ a _ := V a

theorem acc_univ (V : Λ → Prop) (w : List Λ) : (univ V).Acc w ↔ ∀ a ∈ w, V a := by
  have : ∀ w : List Λ, (univ V).Run () w () ↔ ∀ a ∈ w, V a := by
    intro w
    induction w with
    | nil => simp [Run]
    | cons a w ih =>
      constructor
      · rintro ⟨⟨⟩, h, hr⟩
        exact List.forall_mem_cons.mpr ⟨h, ih.mp hr⟩
      · intro h
        exact ⟨(), (List.forall_mem_cons.mp h).1, ih.mpr (List.forall_mem_cons.mp h).2⟩
  exact ⟨fun ⟨_, _, _, _, h⟩ => (this w).mp h, fun h => ⟨(), (), trivial, trivial, (this w).mpr h⟩⟩

end Aut

/-- `w` has a factor satisfying `P`. -/
def HasFactor {α : Type} (P : List α → Prop) (w : List α) : Prop := ∃ v, v <:+: w ∧ P v

/-! ### Letters -/

/-- The letters: the end markers, the tile letters, and the bit letters. -/
inductive Ltr (A : Type)
  | dollar
  | fin
  | tile (t : A) (r : Bool)
  | bit (d : A) (b c : Bool)

variable {A : Type} [Language.wtile.Structure A]

/-- The letters of the alphabet of the reduction. -/
def Ltr.Valid : Ltr A → Prop
  | .tile t r => WTTile t ∧ (r = true → WTEdgeL t)
  | .bit d _ _ => WTDig d
  | _ => True

/-- Bit letters. -/
def Ltr.IsBit : Ltr A → Prop
  | .bit .. => True
  | _ => False

/-- The tile letters of cells starting a row. -/
def Ltr.IsRS : Ltr A → Prop
  | .tile _ true => True
  | _ => False

/-- The bit letters of the digit `d`. -/
def Ltr.IsDBit (d : A) : Ltr A → Prop
  | .bit e _ _ => e = d
  | _ => False

/-! ### Digits -/

/-- The least significant digit (the greatest one). -/
def DMax (d : A) : Prop := WTDig d ∧ ∀ e, WTDig e → WTLe e d

/-- The most significant digit (the least one). -/
def DMin (d : A) : Prop := WTDig d ∧ ∀ e, WTDig e → WTLe d e

/-- `d'` is the digit just more significant than `d`. -/
def DPred (d d' : A) : Prop := WTDig d' ∧ Wd.Lt d' d ∧ ∀ e, WTDig e → Wd.Lt e d → WTLe e d'

/-- There are no digits. -/
def NoDig : Prop := ∀ e : A, ¬WTDig e

/-! ### The local errors -/

/-- The letter `ℓ'` may follow the letter `ℓ`. -/
def Next : Ltr A → Ltr A → Prop
  | .dollar, .tile _ r => r = true
  | .tile _ _, .bit d _ c => DMax d ∧ c = true
  | .tile _ _, .tile _ r' => NoDig (A := A) ∧ r' = true
  | .tile _ _, .fin => NoDig (A := A)
  | .bit d b c, .bit d' _ c' => DPred d d' ∧ c' = (c && b)
  | .bit d b c, .tile _ r' => DMin d ∧ r' = (c && b)
  | .bit d b c, .fin => DMin d ∧ (c && b) = true
  | _, _ => False

/-- The kinds of local errors. -/
inductive Mode
  | win | edgeR | horiz | incr | noacc
  deriving DecidableEq

/-- The first letter of a local error. -/
def SStart : Mode → Ltr A → Prop
  | .win, _ => True
  | .edgeR, .tile t _ => ¬WTEdgeR t
  | .horiz, .tile _ _ => True
  | .incr, .bit _ _ _ => True
  | .noacc, .tile t true => ¬WTAcc t
  | _, _ => False

/-- The letters inside a local error. -/
def SMid : Mode → Ltr A → Ltr A → Prop
  | .win, _, _ => False
  | .edgeR, _, x => x.IsBit
  | .horiz, _, x => x.IsBit
  | .incr, .bit d _ _, x => ¬x.IsDBit d
  | .noacc, _, x => x.IsBit ∨ ∃ t, x = .tile t false ∧ ¬WTAcc t
  | _, _, _ => False

/-- The last letter of a local error. -/
def SStop : Mode → Ltr A → Ltr A → Prop
  | .win, ℓ, ℓ' => ¬Next ℓ ℓ'
  | .edgeR, _, ℓ' => ℓ' = .fin ∨ ℓ'.IsRS
  | .horiz, .tile t _, .tile t' false => ¬WTHoriz t t'
  | .incr, .bit d b c, .bit d' b' _ => d' = d ∧ b' ≠ xor b c
  | .noacc, _, .fin => True
  | _, _, _ => False

/-- The states of the automaton of local errors. -/
inductive FSt (A : Type)
  | init
  | mid (m : Mode) (ℓ : Ltr A)
  | final

/-- The transitions of the automaton of local errors. -/
def FStep : FSt A → Ltr A → FSt A → Prop
  | .init, ℓ, .mid m ℓ' => ℓ' = ℓ ∧ SStart m ℓ
  | .mid m ℓ₁, x, .mid m' ℓ₁' => m' = m ∧ ℓ₁' = ℓ₁ ∧ SMid m ℓ₁ x
  | .mid m ℓ₁, x, .final => SStop m ℓ₁ x
  | _, _, _ => False

/-- The automaton of local errors. -/
def FAut : Aut (FSt A) (Ltr A) where
  init p := p = .init
  final p := p = .final
  step := FStep

/-! ### The vertical errors -/

/-- The states of the automaton comparing the tiles of two cells one row apart. -/
inductive GSt (A : Type)
  | q0
  | p (t : A)
  | p' (t : A)
  | f

/-- Its transitions. -/
def GStep : GSt A → Ltr A → GSt A → Prop
  | .q0, .tile t _, .p t' => t' = t
  | .p t, x, .p t' => t' = t ∧ ¬x.IsRS
  | .p t, .tile _ true, .p' t' => t' = t
  | .p t, .tile t' true, .f => ¬WTVert t t'
  | .p' t, x, .p' t' => t' = t ∧ ¬x.IsRS
  | .p' t, .tile t' false, .f => ¬WTVert t t'
  | .f, x, .f => x.IsBit
  | _, _, _ => False

/-- The automaton comparing the tiles of two cells one row apart. -/
def GAut : Aut (GSt A) (Ltr A) where
  init p := p = .q0
  final p := p = .f
  step := GStep

/-- The states of the automaton comparing the bit of a digit in two cells one row apart. -/
inductive DSt
  | q0
  | q1
  | q2 (b : Bool)
  | q3 (b : Bool)
  | q4 (b : Bool)
  | q5

/-- Its transitions, for the digit `d`. -/
def DStep (d : A) : DSt → Ltr A → DSt → Prop
  | .q0, .tile _ _, .q1 => True
  | .q1, .bit e _ _, .q1 => e ≠ d
  | .q1, .bit e b _, .q2 b' => e = d ∧ b' = b
  | .q2 b, x, .q2 b' => b' = b ∧ ¬x.IsRS
  | .q2 b, .tile _ true, .q3 b' => b' = b
  | .q2 b, .tile _ true, .q4 b' => b' = b
  | .q3 b, x, .q3 b' => b' = b ∧ ¬x.IsRS
  | .q3 b, .tile _ false, .q4 b' => b' = b
  | .q4 b, .bit e _ _, .q4 b' => b' = b ∧ e ≠ d
  | .q4 b, .bit e b' _, .q5 => e = d ∧ b' = b
  | .q5, x, .q5 => x.IsBit
  | _, _, _ => False

/-- The automaton comparing the bit of the digit `d` in two cells one row apart. -/
def DAut (d : A) : Aut DSt (Ltr A) where
  init p := p = .q0
  final p := p = .q5
  step := DStep d

/-! ### The bottom row -/

/-- The elements below `m` with a bottom-row tile are all digits. -/
def Static (m : A) : Prop := ∀ y, ¬WTDig y → ¬(WTLe y m ∧ WTHasFirst y)

/-- The states of the automaton checking the bottom row. -/
inductive KSt (A : Type)
  | k0 | k1 | kz
  | seg (m : A)
  | nsa | nsb0 | nsb1
  | nsc (y : A) (f1 f2 : Bool)
  | kr | kf

/-- The states at the end of a correct cell of the bottom row. -/
def KComplete : KSt A → Prop
  | .kz => True
  | .seg _ => True
  | .nsa => True
  | .nsb1 => True
  | .nsc _ true true => True
  | _ => False

/-- The transitions of the automaton checking the bottom row, from a given state. -/
def KStepA : KSt A → Ltr A → KSt A → Prop
  | .k0, .dollar, .k1 => True
  | .k1, .tile t true, .kz => WTStart t
  | .kz, .bit _ false _, .kz => True
  | .seg m, .bit d b _, .seg m' => m' = m ∧ (b = true ↔ WTLe d m ∧ WTHasFirst d)
  | .nsa, .bit _ false _, .nsa => True
  | .nsb0, .bit _ _ _, .nsb0 => True
  | .nsb0, .bit d true _, .nsb1 => ¬WTHasFirst d
  | .nsb1, .bit _ _ _, .nsb1 => True
  | .nsc y f1 f2, .bit d b _, .nsc y' f1' f2' =>
      y' = y ∧ (f1' = true ↔ (f1 = true ∨ (d = y ∧ b = false))) ∧
        (f2' = true ↔ (f2 = true ∨ (b = true ∧ Wd.Lt y d)))
  | .kr, .tile _ _, .kr => True
  | .kr, .bit _ _ _, .kr => True
  | .kr, .fin, .kf => True
  | _, _, _ => False

/-- The transitions of the automaton checking the bottom row, from a complete state. -/
def KStepC : Ltr A → KSt A → Prop
  | .tile t false, .seg m => WTFirst m t ∧ Static m
  | .tile t false, .nsa => WTBase t
  | .tile t false, .nsb0 => WTBase t
  | .tile t false, .nsc y f1 f2 =>
      WTBase t ∧ WTHasFirst y ∧ (f1 = true ↔ ¬WTDig y) ∧ f2 = false
  | .tile _ true, .kr => True
  | .fin, .kf => True
  | _, _ => False

/-- The automaton checking the bottom row. -/
def KAut : Aut (KSt A) (Ltr A) where
  init p := p = .k0
  final p := p = .kf
  step p a q := KStepA p a q ∨ (KComplete p ∧ KStepC a q)

/-! ### The encoding of a tiling -/

open Classical in
/-- The digits, least significant first. -/
noncomputable def ds : List A :=
  if h : ∃ l : List A, l.Nodup ∧ (∀ x, x ∈ l ↔ WTDig x) ∧ l.Pairwise (fun a b => WTLe b a)
  then h.choose else []

/-- A cell: its tile, whether it starts a row, and its column. -/
structure Cell (A : Type) where
  t : A
  r : Bool
  s : A → Prop

open Classical in
/-- The letters of a cell. -/
noncomputable def cellL (c : Cell A) : List (Ltr A) :=
  .tile c.t c.r :: (ds (A := A)).map fun d => .bit d (decide (c.s d)) (decide (Wd.carry c.s d))

/-- The word of a list of cells. -/
noncomputable def fmt (cs : List (Cell A)) : List (Ltr A) :=
  .dollar :: (cs.flatMap cellL ++ [.fin])

end Enc
