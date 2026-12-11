import Proof.Enc

/-!
# The patterns of the reduction

All languages of the reduction are unions of patterns (`Proof.LinLang`).
-/

namespace Proof

open Classical Turing

/-- An item without loop. -/
def one (S : List ℕ) : Item := ([], S)

/-- The fixed pattern of length `L` with letter sets `f i`. -/
def fpat (L : ℕ) (f : ℕ → List ℕ) : List Item := (List.range L).map fun i => one (f i)

@[simp] lemma fpat_length (L : ℕ) (f : ℕ → List ℕ) : (fpat L f).length = L := by simp [fpat]

lemma fpat_getD (L : ℕ) (f : ℕ → List ℕ) (i : ℕ) (d : Item) :
    (fpat L f).getD i d = if i < L then ([], f i) else d := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [fpat, one]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

lemma linLang_fpat (L : ℕ) (f : ℕ → List ℕ) (w : List ℕ) :
    LinLang (fpat L f) w ↔ w.length = L ∧ ∀ i < L, w.getD i 0 ∈ f i := by
  have : fpat L f = fixedPat ((List.range L).map f) := by simp [fpat, fixedPat, one]
  rw [this, linLang_fixed]
  simp only [List.length_map, List.length_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 i (by omega) (by simpa using hi)
    rw [List.getD_eq_getElem _ _ (by omega)]; simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i h h' => ?_⟩
    have := h2 i (by simpa using h')
    rw [List.getD_eq_getElem _ _ h] at this; simpa using this

/-- Fixed patterns occurring as factors. -/
lemma infix_fpat (L : ℕ) (f : ℕ → List ℕ) (w : List ℕ) :
    (∃ g, g <:+: w ∧ LinLang (fpat L f) g) ↔
      ∃ s, s + L ≤ w.length ∧ ∀ i < L, w.getD (s + i) 0 ∈ f i := by
  constructor
  · rintro ⟨g, hg, hl⟩
    rw [linLang_fpat] at hl
    obtain ⟨s, hs, hsg⟩ := infix_iff_slice.mp hg
    refine ⟨s, by omega, fun i hi => ?_⟩
    rw [← hsg i (by omega)]; exact hl.2 i hi
  · rintro ⟨s, hs, h⟩
    refine ⟨slice w s L, slice_infix w s L, (linLang_fpat L f _).mpr
      ⟨slice_length hs, fun i hi => ?_⟩⟩
    rw [slice_getD _ _ _ _ hi]; exact h i hi

section Defs

variable (k : ℕ) (St : Type) [Fintype St] [DecidableEq St]

/-- All letters. -/
noncomputable def lamAll : List ℕ := lset (k := k) (St := St) fun _ => True

/-- All letters and bits. -/
noncomputable def sig (m : ℕ) : List ℕ := allBits (k := k) (St := St) m ++ lamAll k St

/-- The list of all letters. -/
noncomputable def letters : List (Letter k St) := (Finset.univ : Finset (Letter k St)).toList

/-! ### Counter increment errors -/

/-- Increment error at bit `j` with a carry into `j`. -/
noncomputable def f1carry (m j : ℕ) (x : Bool) : List Item :=
  fpat (m + 2 + j) fun i =>
    if i < j then [bitC k St i true] else if i = j then [bitC k St j x]
    else if i < m then bitAt (k := k) (St := St) i else if i = m then lamAll k St
    else if i < m + 1 + j then bitAt (k := k) (St := St) (i - (m + 1)) else [bitC k St j x]

/-- Increment error at bit `j` without carry (bit `i0 < j` is `0`). -/
noncomputable def f1nocarry (m i0 j : ℕ) (x : Bool) : List Item :=
  fpat (m + 2 + j) fun i =>
    if i = i0 then [bitC k St i0 false] else if i < j then bitAt (k := k) (St := St) i
    else if i = j then [bitC k St j x]
    else if i < m then bitAt (k := k) (St := St) i else if i = m then lamAll k St
    else if i < m + 1 + j then bitAt (k := k) (St := St) (i - (m + 1)) else [bitC k St j (!x)]

noncomputable def f1pats (m : ℕ) : List (List Item) :=
  (List.range m).flatMap fun j => [false, true].flatMap fun x =>
    f1carry k St m j x :: (List.range j).map fun i0 => f1nocarry k St m i0 j x

/-! ### Horizontal errors -/

noncomputable def f2zero (m : ℕ) (l : Letter k St) : List Item :=
  fpat (m + 2) fun i =>
    if i = 0 then [code k St l] else if i ≤ m then [bitC k St (i - 1) false]
    else lset fun l' => ¬ HC true l l'

noncomputable def f2nz (m i0 : ℕ) (l : Letter k St) : List Item :=
  fpat (m + 2) fun i =>
    if i = 0 then [code k St l] else if i = i0 + 1 then [bitC k St i0 true]
    else if i ≤ m then bitAt (k := k) (St := St) (i - 1)
    else lset fun l' => ¬ HC false l l'

noncomputable def f2pats (m : ℕ) : List (List Item) :=
  (letters k St).flatMap fun l => f2zero k St m l :: (List.range m).map fun i0 => f2nz k St m i0 l

/-! ### Errors in the initial work heads -/

/-- The work origin. -/
def orig (m : ℕ) : ℕ := 2 ^ (m - 1)

noncomputable def f5eq (m : ℕ) : List Item :=
  fpat (m + 1) fun i =>
    if i < m then [bitC k St i ((orig m).testBit i)]
    else lset fun l : Letter k St => l.init = true ∧ ∃ j, l.mid.heads j = false

noncomputable def f5neq (m i0 : ℕ) : List Item :=
  fpat (m + 1) fun i =>
    if i = i0 then [bitC k St i0 (!(orig m).testBit i0)]
    else if i < m then bitAt (k := k) (St := St) i
    else lset fun l : Letter k St => l.init = true ∧ ∃ j, l.mid.heads j = true

noncomputable def f5pats (m : ℕ) : List (List Item) :=
  f5eq k St m :: (List.range m).map fun i0 => f5neq k St m i0

/-! ### Structure errors -/

noncomputable def f6a (m : ℕ) : List Item :=
  fpat 2 fun i => if i = 0 then lamAll k St else
    lamAll k St ++ (List.range m).flatMap fun r => if r = 0 then [] else bitAt (k := k) (St := St) r

noncomputable def f6b (m r : ℕ) : List Item :=
  fpat 2 fun i => if i = 0 then bitAt (k := k) (St := St) r else
    lamAll k St ++ (List.range m).flatMap fun r' =>
      if r' = r + 1 then [] else bitAt (k := k) (St := St) r'

noncomputable def f6c (m : ℕ) : List Item :=
  fpat 2 fun i => if i = 0 then bitAt (k := k) (St := St) (m - 1) else allBits (k := k) (St := St) m

noncomputable def f6pats (m : ℕ) : List (List Item) :=
  f6a k St m :: f6c k St m :: (List.range (m - 1)).map fun r => f6b k St m r

/-- All error patterns. -/
noncomputable def fpats (m : ℕ) : List (List Item) :=
  f1pats k St m ++ f2pats k St m ++ f5pats k St m ++ f6pats k St m

/-! ### Vertical errors -/

/-- Letters starting a configuration. -/
noncomputable def lamF : List ℕ := lset fun l : Letter k St => l.left = none

/-- Bits and letters not starting a configuration. -/
noncomputable def sigNF (m : ℕ) : List ℕ :=
  allBits (k := k) (St := St) m ++ lset fun l : Letter k St => l.left ≠ none

/-- The first block. -/
noncomputable def g0first (m : ℕ) (l : Letter k St) : List Item :=
  fpat (m + 1) fun i => if i < m then bitAt (k := k) (St := St) i else [code k St l]

/-- The rest of the last block. -/
noncomputable def g0last (m : ℕ) (S : List ℕ) : List Item :=
  fpat m fun i => if i + 1 < m then bitAt (k := k) (St := St) (i + 1) else S

variable (tm : MultiTapeTM k Bool St)

/-- The second letter starts a configuration. -/
noncomputable def g0a (m : ℕ) (l : Letter k St) : List Item :=
  g0first k St m l ++ [(sigNF k St m, bitAt (k := k) (St := St) 0)] ++
    g0last k St m (lset fun l' => l'.left = none ∧ ¬ VC tm l l')

/-- A configuration starts in between. -/
noncomputable def g0b (m : ℕ) (l : Letter k St) : List Item :=
  g0first k St m l ++ [(sigNF k St m, lamF k St), (sigNF k St m, bitAt (k := k) (St := St) 0)] ++
    g0last k St m (lset fun l' => l'.left ≠ none ∧ ¬ VC tm l l')

noncomputable def g0pats (m : ℕ) : List (List Item) :=
  (letters k St).flatMap fun l => [g0a k St tm m l, g0b k St tm m l]

/-- Bit `j` of the first block equals bit `j` of the last block. -/
noncomputable def gj (m j : ℕ) (x : Bool) : List Item :=
  fpat j (fun _ => sig k St m) ++ [one [bitC k St j x], (sig k St m, [bitC k St j x])] ++
    fpat (m - j) fun _ => sig k St m

noncomputable def gjpats (m j : ℕ) : List (List Item) := [gj k St m j false, gj k St m j true]

/-! ### The words of `K` -/

variable (q0 : St)

/-- Letters allowed at cell `q` of the initial configuration, for `q ≤ |x| + 1`. -/
noncomputable def preSet (x : List Bool) (q : ℕ) : List ℕ :=
  lset fun l : Letter k St => Sane q0 l ∧ l.init = true ∧ l.mid.trk = trkOf x q ∧
    l.mid.inHead = decide (q = 1) ∧ (q = 0 → l.left = none)

/-- Sane letters. -/
noncomputable def lamS : List ℕ := lset (Sane (k := k) q0)

/-- Accepting letters. -/
noncomputable def lamA : List ℕ :=
  lset fun l : Letter k St => Sane q0 l ∧ l.state = none ∧ l.out = some true

/-- The prefix: `#` and the first `|x| + 2` blocks of the initial configuration. -/
noncomputable def kpre (m : ℕ) (x : List Bool) (i : ℕ) : List ℕ :=
  if i = 0 then [hashC] else
    if (i - 1) % (m + 1) < m then
      [bitC k St ((i - 1) % (m + 1)) (((i - 1) / (m + 1)).testBit ((i - 1) % (m + 1)))]
    else preSet k St q0 x ((i - 1) / (m + 1))

/-- The suffix: the bits `1, …, m - 1` of the last block, its letter, and `#`. -/
noncomputable def kpost (m : ℕ) (i : ℕ) : List ℕ :=
  if i + 1 < m then [bitC k St (i + 1) true] else if i + 1 = m then lamA k St q0 else [hashC]

/-- The pattern of `K`. -/
noncomputable def kpat (m : ℕ) (x : List Bool) : List Item :=
  fpat (1 + (x.length + 2) * (m + 1)) (kpre k St q0 m x) ++
  [(allBits (k := k) (St := St) m ++ lamS k St q0, [bitC k St 0 true])] ++
  fpat (m + 1) (kpost k St q0 m)

end Defs

end Proof
