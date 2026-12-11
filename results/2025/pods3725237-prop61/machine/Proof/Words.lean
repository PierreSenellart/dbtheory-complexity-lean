import Proof.Bits

/-!
# Histories of exponentially wide tilings as words

A *tile system* gives a finite set of tiles with binary codes of a fixed length and local
constraints. A history is a list of rows of `2 ^ N` tiles; it is written as a word over the
five-letter alphabet `{0, 1, |, #, $}`: every cell is `|`, the code of its tile, and its column in
binary on `N` bits, and every row is followed by `#`.
-/

namespace Proof

/-- The letters `0` and `1`. -/
def bitL (b : Bool) : Fin 5 := if b then 1 else 0
/-- The cell marker `|`. -/
def bar : Fin 5 := 2
/-- The row separator `#`. -/
def sep : Fin 5 := 3

theorem bitL_ne_bar (b : Bool) : bitL b ≠ bar := by cases b <;> decide
theorem bitL_ne_sep (b : Bool) : bitL b ≠ sep := by cases b <;> decide
theorem bitL_injective : Function.Injective bitL := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- A tile system. -/
structure Sys where
  T : Type
  [fT : Fintype T]
  [dT : DecidableEq T]
  B : ℕ
  code : T → List Bool
  code_len : ∀ t, (code t).length = B
  code_inj : Function.Injective code
  wall : T
  tout : T
  okCell : T → Bool
  okPair : T → T → Bool
  okVert : T → T → T → T → Bool
  acc : T → Bool

attribute [instance] Sys.fT Sys.dT

namespace Sys

variable (S : Sys)

/-- The word of a cell with tile `t` and address bits `a`. -/
def cellW (t : S.T) (a : List Bool) : List (Fin 5) := bar :: (S.code t ++ a).map bitL

theorem length_cellW (t : S.T) (a : List Bool) : (S.cellW t a).length = 1 + S.B + a.length := by
  simp [cellW, S.code_len]; omega

theorem sep_not_mem_cellW (t : S.T) (a : List Bool) : sep ∉ S.cellW t a := by
  simp only [cellW, List.mem_cons, List.mem_map, not_or]
  exact ⟨by decide, fun ⟨b, _, h⟩ => bitL_ne_sep b h⟩

theorem cellW_inj {t t' : S.T} {a a' : List Bool} (h : S.cellW t a = S.cellW t' a') :
    t = t' ∧ a = a' := by
  simp only [cellW, List.cons.injEq, true_and] at h
  have h := List.map_injective_iff.2 bitL_injective h
  have h1 := List.append_inj h (by rw [S.code_len, S.code_len])
  exact ⟨S.code_inj h1.1, h1.2⟩

/-- Tokens: cells with their column, and row separators. -/
inductive Tok (T : Type) where
  | cell (t : T) (a : ℕ)
  | sep

variable {S}

/-- The word of a token, addresses on `N` bits. -/
def tokW (N : ℕ) : Tok S.T → List (Fin 5)
  | .cell t a => S.cellW t (addrBits N a)
  | .sep => [Proof.sep]

variable (S)

/-- The tokens of a row. -/
def rowToks (r : List S.T) : List (Tok S.T) := r.zipIdx.map (fun p => .cell p.1 p.2) ++ [.sep]

/-- The tokens of a history. -/
def histToks (rows : List (List S.T)) : List (Tok S.T) := rows.flatMap S.rowToks

/-- The word of a history. -/
def histW (N : ℕ) (rows : List (List S.T)) : List (Fin 5) := (S.histToks rows).flatMap (tokW N)

theorem length_rowToks (r : List S.T) : (S.rowToks r).length = r.length + 1 := by
  simp [rowToks]

theorem rowToks_getElem? (r : List S.T) (c : ℕ) (hc : c ≤ r.length) :
    (S.rowToks r)[c]? = some (if h : c < r.length then .cell r[c] c else .sep) := by
  unfold rowToks
  split
  · rename_i h
    rw [List.getElem?_append_left (by simp; exact h)]
    simp [h]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    have : c - (List.map (fun p => Tok.cell p.1 p.2) r.zipIdx).length = 0 := by simp; omega
    rw [this]; rfl

/-- The token at a position of a history, when all rows have `W` tiles. -/
theorem histToks_getElem? (rows : List (List S.T)) (W : ℕ) (hW : ∀ r ∈ rows, r.length = W)
    (t c : ℕ) (hc : c ≤ W) :
    (S.histToks rows)[t * (W + 1) + c]? =
      (rows[t]?).map fun r => if h : c < r.length then .cell r[c] c else .sep := by
  unfold histToks
  rw [getElem?_flatMap_const _ (W + 1) _ (fun r hr => by rw [length_rowToks, hW r hr]) t c
    (by omega)]
  cases h : rows[t]? with
  | none => simp
  | some r =>
    have hr := hW r (List.mem_of_getElem? h)
    simp only [Option.bind_some, Option.map_some]
    rw [rowToks_getElem? _ _ _ (by omega)]

theorem length_histToks (rows : List (List S.T)) (W : ℕ) (hW : ∀ r ∈ rows, r.length = W) :
    (S.histToks rows).length = rows.length * (W + 1) := by
  unfold histToks
  exact length_flatMap_const _ _ _ (fun r hr => by rw [length_rowToks, hW r hr])

/-- What a token of a history is. -/
theorem histToks_cases (rows : List (List S.T)) (W : ℕ) (hW : ∀ r ∈ rows, r.length = W)
    (i : ℕ) (tk : Tok S.T) (h : (S.histToks rows)[i]? = some tk) :
    ∃ t c r, i = t * (W + 1) + c ∧ c ≤ W ∧ rows[t]? = some r ∧
      tk = if h : c < r.length then .cell r[c] c else .sep := by
  have hW1 : 0 < W + 1 := by omega
  refine ⟨i / (W + 1), i % (W + 1), ?_⟩
  have hi : i = i / (W + 1) * (W + 1) + i % (W + 1) := (Nat.div_add_mod' i (W + 1)).symm
  have hc : i % (W + 1) ≤ W := Nat.lt_succ_iff.1 (Nat.mod_lt _ hW1)
  rw [hi, histToks_getElem? S rows W hW _ _ hc] at h
  cases hr : rows[i / (W + 1)]? with
  | none => rw [hr] at h; simp at h
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨r, hi, hc, rfl, h.symm⟩

/-! ## Alignment -/

theorem bar_mem_tokW_tail (N : ℕ) (tk : Tok S.T) (u rest : List (Fin 5)) (hu : u ≠ [])
    (h : tokW N tk = u ++ bar :: rest) : False := by
  cases tk with
  | cell t a =>
    obtain ⟨x, u', rfl⟩ := List.exists_cons_of_ne_nil hu
    simp only [tokW, cellW, List.cons_append, List.cons.injEq] at h
    have : bar ∈ (S.code t ++ addrBits N a).map bitL := by rw [h.2]; simp
    obtain ⟨b, -, hb⟩ := List.mem_map.1 this
    exact bitL_ne_bar b hb
  | sep =>
    simp only [tokW] at h
    have := congrArg List.length h
    simp at this
    have : u.length ≠ 0 := by simpa using hu
    omega

theorem align_bar (N : ℕ) (toks : List (Tok S.T)) (u rest : List (Fin 5))
    (h : toks.flatMap (tokW N) = u ++ bar :: rest) :
    ∃ i t a, toks[i]? = some (.cell t a) ∧ u = (toks.take i).flatMap (tokW N) ∧
      bar :: rest = (toks.drop i).flatMap (tokW N) := by
  induction toks generalizing u with
  | nil => simp at h
  | cons tk toks ih =>
    rw [List.flatMap_cons] at h
    by_cases hu : u = []
    · subst hu
      cases tk with
      | cell t a => exact ⟨0, t, a, rfl, by simp, by simpa using h.symm⟩
      | sep => simp [tokW, sep, bar] at h
    · rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h2⟩ | ⟨c', h1, h2⟩
      · obtain ⟨i, t, a, h3, h4, h5⟩ := ih a' h2
        exact ⟨i + 1, t, a, by simpa using h3, by simp [h4], by simpa using h5⟩
      · cases c' with
        | nil =>
          simp only [List.append_nil] at h1
          subst h1
          obtain ⟨i, t, a, h3, h4, h5⟩ := ih [] (by simpa using h2.symm)
          exact ⟨i + 1, t, a, by simpa using h3, by simp [h4], by simpa using h5⟩
        | cons x c' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          exact (bar_mem_tokW_tail S N tk u c' hu h1).elim

theorem sep_mem_tokW (N : ℕ) (tk : Tok S.T) (h : sep ∈ tokW N tk) : tk = .sep := by
  cases tk with
  | cell t a => exact absurd h (S.sep_not_mem_cellW t _)
  | sep => rfl

theorem align_sep (N : ℕ) (toks : List (Tok S.T)) (u rest : List (Fin 5)) (hu : sep ∉ u)
    (h : toks.flatMap (tokW N) = u ++ sep :: rest) :
    ∃ i, toks[i]? = some .sep ∧ (∀ j < i, ∀ tk, toks[j]? = some tk → tk ≠ .sep) ∧
      sep :: rest = (toks.drop i).flatMap (tokW N) := by
  induction toks generalizing u with
  | nil => simp at h
  | cons tk toks ih =>
    rw [List.flatMap_cons] at h
    by_cases hu' : u = []
    · subst hu'
      cases tk with
      | cell t a =>
        simp [tokW, cellW] at h
        exact absurd h.1 (by decide)
      | sep => exact ⟨0, rfl, fun j hj => by omega, by simpa using h.symm⟩
    · rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h2⟩ | ⟨c', h1, h2⟩
      · obtain ⟨i, h3, h4, h5⟩ := ih a' (fun hm => hu (List.mem_append_right _ hm)) h2
        refine ⟨i + 1, by simpa using h3, ?_, by simpa using h5⟩
        intro j hj tk' htk'
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at htk'
          subst htk'
          intro hs; subst hs
          exact hu (List.mem_append_left _ (by simp [tokW]))
        | succ j => exact h4 j (by omega) tk' (by simpa using htk')
      · cases c' with
        | nil =>
          simp only [List.append_nil] at h1
          subst h1
          obtain ⟨i, h3, h4, h5⟩ := ih [] (by simp) (by simpa using h2.symm)
          refine ⟨i + 1, by simpa using h3, ?_, by simpa using h5⟩
          intro j hj tk' htk'
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at htk'
            subst htk'
            intro hs; subst hs
            exact hu (by simp [tokW])
          | succ j => exact h4 j (by omega) tk' (by simpa using htk')
        | cons x c' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          exact absurd (h1 ▸ List.mem_append_right u (List.mem_cons_self) :
            sep ∈ tokW N tk) (fun hm => hu (by
              have := sep_mem_tokW S N tk hm; subst this
              simp only [tokW] at h1
              have := congrArg List.length h1; simp at this
              have : u.length ≠ 0 := by simpa using hu'
              omega))

/-- The first token of a word starting with a cell is that cell. -/
theorem parse_cell (N : ℕ) (toks : List (Tok S.T)) (t : S.T) (a : List Bool) (ha : a.length = N)
    (rest : List (Fin 5)) (h : toks.flatMap (tokW N) = S.cellW t a ++ rest) :
    ∃ c, toks[0]? = some (.cell t c) ∧ a = addrBits N c ∧
      rest = (toks.drop 1).flatMap (tokW N) := by
  cases toks with
  | nil => simp [cellW] at h
  | cons tk toks =>
    rw [List.flatMap_cons] at h
    cases tk with
    | sep => simp [tokW, cellW, sep, bar] at h
    | cell t' c =>
      simp only [tokW] at h
      have h1 := List.append_inj h (by rw [S.length_cellW, S.length_cellW, ha]; simp)
      obtain ⟨rfl, rfl⟩ := S.cellW_inj h1.1
      exact ⟨c, rfl, rfl, by simpa using h1.2.symm⟩

theorem sep_not_mem_flatMap_take (N : ℕ) (toks : List (Tok S.T)) (i : ℕ)
    (h : sep ∉ (toks.take i).flatMap (tokW N)) : ∀ j < i, ∀ tk, toks[j]? = some tk → tk ≠ .sep := by
  intro j hj tk htk hs
  subst hs
  apply h
  rw [List.mem_flatMap]
  refine ⟨.sep, ?_, by simp [tokW]⟩
  rw [List.mem_iff_getElem?]
  exact ⟨j, by rw [List.getElem?_take, if_pos hj, htk]⟩

end Sys

end Proof
