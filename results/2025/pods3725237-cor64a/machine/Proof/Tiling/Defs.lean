import Proof.Lang
import Proof.CRPQ

/-!
# Exponential-width corridor tilings and their regular-expression encoding

A *tile system* over a finite set `Γ` of tiles has a vertical relation `V`, a horizontal
relation `H`, sets `EL`, `ER` of tiles allowed on the left and right borders and a set `Acc` of
accepting tiles. A tiling of width `2 ^ m` is a sequence of rows `r 0, …, r T` (`T ≥ 1`) with
`r 0` the initial row (`b` everywhere except for the word `pre` starting at `2 ^ (m-1) - 1`),
`H` between horizontal neighbours, `V` between vertical neighbours, border conditions, and an
accepting tile at the start of the last row.

Words encoding tilings: `▷ row₀ # row₁ # … # row_T #`, each row a sequence of cells, a cell being
a tile letter followed by the `m` bits (least significant first) of its address.
-/

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

/-! ### Letters -/

/-- The row separator `#`. -/
def LH : ℕ := 2
/-- The start marker `▷`. -/
def LS : ℕ := 3
/-- Letters of bits. -/
def bitL (b : Bool) : ℕ := if b then 1 else 0

theorem bitL_lt (b : Bool) : bitL b < 2 := by cases b <;> simp [bitL]

theorem bitL_injective : Function.Injective bitL := by
  intro a b h; cases a <;> cases b <;> simp_all [bitL]

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- Letter of a tile. -/
noncomputable def code (σ : Γ) : ℕ := 6 + (Fintype.equivFin Γ σ : ℕ)

theorem code_injective : Function.Injective (code (Γ := Γ)) := by
  intro a b h
  simp only [code, Nat.add_left_cancel_iff] at h
  exact (Fintype.equivFin Γ).injective (Fin.ext h)

theorem six_le_code (σ : Γ) : 6 ≤ code σ := by simp [code]

theorem code_lt (σ : Γ) : code σ < 6 + Fintype.card Γ := by
  simp [code]

/-- All tiles. -/
noncomputable def tiles : List Γ := Finset.univ.toList

theorem mem_tiles (σ : Γ) : σ ∈ (tiles : List Γ) := by simp [tiles]

/-- Letters of all tiles. -/
noncomputable def tileCodes : List ℕ := (tiles (Γ := Γ)).map code

theorem mem_tileCodes {x : ℕ} : x ∈ tileCodes (Γ := Γ) ↔ ∃ σ : Γ, x = code σ := by
  simp [tileCodes, mem_tiles, eq_comm]

/-! ### Tile systems and tilings -/

/-- A tile system. -/
structure Sys (Γ : Type) where
  V : Γ → Γ → Prop
  H : Γ → Γ → Prop
  EL : Γ → Prop
  ER : Γ → Prop
  Acc : Γ → Prop

/-- Position of the first letter of `pre` in the initial row. -/
def c0 (m : ℕ) : ℕ := 2 ^ (m - 1) - 1

/-- The initial row. -/
def initRow (m : ℕ) (b : Γ) (pre : List Γ) (a : ℕ) : Γ :=
  if c0 m ≤ a ∧ a < c0 m + pre.length then pre.getD (a - c0 m) b else b

/-- There is a tiling of width `2 ^ m` for the initial row given by `b` and `pre`. -/
def Tiles (S : Sys Γ) (m : ℕ) (b : Γ) (pre : List Γ) : Prop :=
  ∃ T, 1 ≤ T ∧ ∃ r : ℕ → ℕ → Γ,
    (∀ a < 2 ^ m, r 0 a = initRow m b pre a) ∧
    (∀ t ≤ T, ∀ a, a + 1 < 2 ^ m → S.H (r t a) (r t (a + 1))) ∧
    (∀ t ≤ T, S.EL (r t 0) ∧ S.ER (r t (2 ^ m - 1))) ∧
    (∀ t < T, ∀ a < 2 ^ m, S.V (r t a) (r (t + 1) a)) ∧
    S.Acc (r T 0)

/-! ### Bit patterns -/

/-- The letters allowed by a bit constraint. -/
def allowed : Option Bool → List ℕ
  | none => [0, 1]
  | some b => [bitL b]

theorem lt_two_of_mem_allowed {o : Option Bool} {x : ℕ} (h : x ∈ allowed o) : x < 2 := by
  cases o with
  | none => simp [allowed] at h; omega
  | some b => simp [allowed] at h; subst h; exact bitL_lt b

/-- `m` bits, the `i`-th constrained by `p i`. -/
def bitsPat (p : ℕ → Option Bool) (m : ℕ) : RE :=
  cat ((List.range m).map (fun i => cls (allowed (p i))))

theorem mem_bitsPat {p : ℕ → Option Bool} {m : ℕ} {w : List ℕ} :
    w ∈ (bitsPat p m).matches' ↔ w.length = m ∧ ∀ i (hi : i < w.length), w[i] ∈ allowed (p i) := by
  have : (List.range m).map (fun i => cls (allowed (p i))) =
      ((List.range m).map (fun i => allowed (p i))).map cls := by simp [List.map_map, Function.comp_def]
  rw [bitsPat, this, mem_cat_cls]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => h2 i hi (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi _ => h2 i hi⟩

/-- The address of a cell: `m` bits of `a`, least significant first. -/
def addrW (m a : ℕ) : List ℕ := (List.range m).map (fun i => bitL (a.testBit i))

@[simp] theorem length_addrW (m a : ℕ) : (addrW m a).length = m := by simp [addrW]

@[simp] theorem getElem_addrW (m a i : ℕ) (h : i < (addrW m a).length) :
    (addrW m a)[i] = bitL (a.testBit i) := by simp [addrW]

theorem addrW_injective {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : addrW m a = addrW m b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have := congrArg (fun l => l[i]?) h
    simp only [addrW, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq] at this
    exact bitL_injective this
  · push Not at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hi))]

theorem testBit_succ_eq (a l : ℕ) :
    (a + 1).testBit l = (a.testBit l ^^ decide (∀ i < l, a.testBit i = true)) := by
  induction l generalizing a with
  | zero =>
    simp only [Nat.testBit_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, decide_true,
      Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [h, Nat.add_mod]
    · simp [h, Nat.add_mod]
  | succ l ih =>
    rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · have e : (a + 1) / 2 = a / 2 := by omega
      rw [e]
      have : ¬ (∀ i < l + 1, a.testBit i = true) := by
        intro hall
        have := hall 0 (by omega)
        simp [Nat.testBit_zero, h] at this
      rw [decide_eq_false this, Bool.xor_false]
    · have e : (a + 1) / 2 = a / 2 + 1 := by omega
      rw [e, ih]
      congr 1
      apply decide_eq_decide.2
      constructor
      · intro hall i hi
        cases i with
        | zero => simp [Nat.testBit_zero, h]
        | succ i => rw [← Nat.testBit_div_two]; exact hall i (by omega)
      · intro hall i hi
        have := hall (i + 1) (by omega)
        rwa [← Nat.testBit_div_two] at this

theorem testBit_lt_of_all {m a : ℕ} (ha : a < 2 ^ m) (h : ∀ i < m, a.testBit i = true) :
    a = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · simp [hi, h i hi]
  · push Not at hi
    simp only [show ¬ i < m by omega, decide_false]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi))

/-! ### Cells and rows -/

/-- The word of a cell. -/
noncomputable def cellW (c : Γ × List ℕ) : List ℕ := code c.1 :: c.2

/-- The word of a row. -/
noncomputable def rowW (cs : List (Γ × List ℕ)) : List ℕ := cs.flatMap cellW

/-- The honest row of a tiling row `r`. -/
def hrow (m : ℕ) (r : ℕ → Γ) : List (Γ × List ℕ) :=
  (List.range (2 ^ m)).map (fun a => (r a, addrW m a))

/-- The honest word of a tiling. -/
noncomputable def honest (m T : ℕ) (r : ℕ → ℕ → Γ) : List ℕ :=
  LS :: (List.range (T + 1)).flatMap (fun t => rowW (hrow m (r t)) ++ [LH])

/-! ### Regular expressions -/

section Regexes

open Classical

/-- Tile letters satisfying `P`. -/
noncomputable def tileIn (P : Γ → Prop) : RE :=
  cls ((tiles.filter (fun σ => decide (P σ))).map code)

/-- Any tile letter. -/
noncomputable def anyTile : RE := cls (tileCodes (Γ := Γ))

def zerosP : ℕ → Option Bool := fun _ => some false
def onesP : ℕ → Option Bool := fun _ => some true
def anyP : ℕ → Option Bool := fun _ => none
def singleP (l : ℕ) (v : Bool) : ℕ → Option Bool := fun i => if i = l then some v else none
def p1 (l : ℕ) (v : Bool) : ℕ → Option Bool :=
  fun i => if i < l then some true else if i = l then some v else none
def p2 (j l : ℕ) (v : Bool) : ℕ → Option Bool :=
  fun i => if i = j then some false else if i = l then some v else none
def c0P (m : ℕ) : ℕ → Option Bool := fun i => some (decide (i + 1 < m))

/-- Any cell. -/
noncomputable def anyCell (m : ℕ) : RE := cat [anyTile (Γ := Γ), bitsPat anyP m]

/-- A row whose first tile matches `first`. -/
noncomputable def rowRE (first : RE) (m : ℕ) : RE :=
  cat [first, bitsPat zerosP m, star (anyCell (Γ := Γ) m), anyTile (Γ := Γ), bitsPat onesP m]

/-- A blank cell. -/
noncomputable def blankCell (b : Γ) (m : ℕ) : RE := cat [char (code b), bitsPat anyP m]

/-- The initial row. -/
noncomputable def initRE (m : ℕ) (b : Γ) (pre : List Γ) : RE :=
  cat ([char (code b), bitsPat zerosP m, star (blankCell b m), char (code (pre.headD b)),
      bitsPat (c0P m) m] ++ pre.tail.map (fun σ => cat [char (code σ), bitsPat anyP m]) ++
    [star (blankCell b m), char (code b), bitsPat onesP m])

/-- The language of encodings of candidate tilings. -/
noncomputable def Kre (S : Sys Γ) (m : ℕ) (b : Γ) (pre : List Γ) : RE :=
  cat [char LS, initRE m b pre, char LH, star (cat [rowRE (Γ := Γ) (anyTile (Γ := Γ)) m, char LH]),
    rowRE (Γ := Γ) (tileIn S.Acc) m, char LH]

/-- Pairs of tiles violating a relation. -/
noncomputable def pairs (P : Γ → Γ → Prop) : List (Γ × Γ) :=
  tiles.flatMap (fun σ => (tiles.filter (fun τ => decide (¬ P σ τ))).map (fun τ => (σ, τ)))

theorem mem_pairs {P : Γ → Γ → Prop} {σ τ : Γ} : (σ, τ) ∈ pairs P ↔ ¬ P σ τ := by
  simp [pairs, mem_tiles]

/-- Horizontal errors. -/
noncomputable def errH (S : Sys Γ) (m : ℕ) : RE :=
  alt ((pairs S.H).map (fun p => cat [char (code p.1), bitsPat anyP m, char (code p.2)]))

/-- Left border errors. -/
noncomputable def errEL (S : Sys Γ) : RE :=
  alt ((tiles.filter (fun σ => decide (¬ S.EL σ))).map (fun σ => cat [cls [LH, LS], char (code σ)]))

/-- Right border errors. -/
noncomputable def errER (S : Sys Γ) (m : ℕ) : RE :=
  alt ((tiles.filter (fun σ => decide (¬ S.ER σ))).map
    (fun σ => cat [char (code σ), bitsPat anyP m, char LH]))

/-- Counter error: a cell after the last address. -/
noncomputable def errC3 (m : ℕ) : RE :=
  cat [anyTile (Γ := Γ), bitsPat onesP m, anyTile (Γ := Γ)]

/-- Counter errors, first kind. -/
noncomputable def errC1 (m : ℕ) : RE :=
  alt ((List.range m).flatMap (fun l => [false, true].map (fun v =>
    cat [anyTile (Γ := Γ), bitsPat (p1 l v) m, anyTile (Γ := Γ), bitsPat (singleP l v) m])))

/-- Counter errors, second kind. -/
noncomputable def errC2 (m : ℕ) : RE :=
  alt ((List.range m).flatMap (fun l => (List.range l).flatMap (fun j =>
    [false, true].map (fun v =>
      cat [anyTile (Γ := Γ), bitsPat (p2 j l v) m, anyTile (Γ := Γ), bitsPat (singleP l (!v)) m]))))

/-- All local errors. -/
noncomputable def errF (S : Sys Γ) (m : ℕ) : RE :=
  alt [errH S m, errEL S, errER S m, errC3 (Γ := Γ) m, errC1 (Γ := Γ) m, errC2 (Γ := Γ) m]

/-- Letters other than the separators. -/
noncomputable def nonSep : RE := cls (0 :: 1 :: tileCodes (Γ := Γ))

/-- Letters other than the start marker. -/
noncomputable def anyL : RE := cls (0 :: 1 :: LH :: tileCodes (Γ := Γ))

/-- Vertical errors: the shape (the addresses are compared by `errG`). -/
noncomputable def errG0 (S : Sys Γ) (m : ℕ) : RE :=
  alt ((pairs S.V).map (fun p => cat [char (code p.1), bitsPat anyP m, star (nonSep (Γ := Γ)),
    char LH, star (nonSep (Γ := Γ)), char (code p.2), bitsPat anyP m]))

/-- Vertical errors: the bit `l` of the two addresses agrees. -/
noncomputable def errG (m l : ℕ) : RE :=
  alt ([false, true].map (fun v => cat [anyTile (Γ := Γ), bitsPat (singleP l v) m,
    star (anyL (Γ := Γ)), anyTile (Γ := Γ), bitsPat (singleP l v) m]))

/-- The languages whose common factors are the errors. -/
noncomputable def Lres (S : Sys Γ) (m : ℕ) : List RE :=
  plus (errG0 S m) (errF S m) :: (List.range m).map (fun l => plus (errG (Γ := Γ) m l) (errF S m))

end Regexes

end ProofTiling
