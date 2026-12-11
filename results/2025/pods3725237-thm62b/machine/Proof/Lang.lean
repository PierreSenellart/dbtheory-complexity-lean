import Proof.Words
import Proof.Lists

/-!
# The languages of the reduction

Cells are words `# c x` where `c` is an `N`-bit counter and `x` the code of a cell content
`γ : Γ`. Rows are concatenations of cells, and rows are separated by `$`.
-/

namespace Red

open Problem

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-! ### Codes of cell contents -/

/-- The code of a cell content: a word over `{a, b}` of length `|Γ|` with a single `b`. -/
noncomputable def code (γ : Γ) : List Ltr :=
  (List.finRange (Fintype.card Γ)).map fun i => if i = Fintype.equivFin Γ γ then lb else la

theorem length_code (γ : Γ) : (code γ).length = Fintype.card Γ := by simp [code]

theorem code_inj {γ γ' : Γ} (h : code γ = code γ') : γ = γ' := by
  by_contra hne
  have hlt : (Fintype.equivFin Γ γ).val < (code γ).length := by simp [length_code]
  have e := List.getElem_of_eq h hlt
  simp only [code, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, if_true] at e
  have : Fintype.equivFin Γ γ ≠ Fintype.equivFin Γ γ' := fun h' =>
    hne ((Fintype.equivFin Γ).injective h')
  rw [if_neg this] at e
  exact absurd e (by decide)

theorem mem_code {γ : Γ} {a : Ltr} (h : a ∈ code γ) : a = la ∨ a = lb := by
  simp only [code, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Any content code. -/
def anyCodeP (Γ : Type) [Fintype Γ] : List (List ℕ) := List.replicate (Fintype.card Γ) contS

theorem mt_code_any (γ : Γ) : Mt (code γ) (anyCodeP Γ) := by
  rw [anyCodeP, mt_replicate]
  refine ⟨length_code γ, fun a ha => ?_⟩
  rcases mem_code ha with rfl | rfl <;> simp [contS, la, lb]

theorem length_anyCodeP : (anyCodeP Γ).length = Fintype.card Γ := by simp [anyCodeP]

/-! ### Cells and rows -/

/-- A cell: `#`, a counter, a content code. -/
noncomputable def cellW (cw : List Ltr) (γ : Γ) : List Ltr := hs :: (cw ++ code γ)

/-- A row: a list of cells. -/
noncomputable def rowW (R : List (List Ltr × Γ)) : List Ltr := (R.map fun x => cellW x.1 x.2).flatten

/-- Rows separated by `$`. -/
noncomputable def rowsW (R0 : List (List Ltr × Γ)) (Rs : List (List (List Ltr × Γ))) : List Ltr :=
  jn dl (rowW R0) (Rs.map rowW)

theorem rowW_nil : rowW ([] : List (List Ltr × Γ)) = [] := rfl

theorem rowW_cons (x : List Ltr × Γ) (R : List (List Ltr × Γ)) :
    rowW (x :: R) = cellW x.1 x.2 ++ rowW R := by simp [rowW]

theorem rowW_append (R R' : List (List Ltr × Γ)) : rowW (R ++ R') = rowW R ++ rowW R' := by
  simp [rowW]

theorem length_cellW (cw : List Ltr) (γ : Γ) :
    (cellW cw γ).length = 1 + cw.length + Fintype.card Γ := by
  simp [cellW, length_code]; omega

/-- Bit words of length `N`. -/
def IsBits (N : ℕ) (cw : List Ltr) : Prop := Mt cw (List.replicate N bitS)

theorem IsBits.length {N : ℕ} {cw : List Ltr} (h : IsBits N cw) : cw.length = N :=
  (mt_replicate.1 h).1

theorem IsBits.mem {N : ℕ} {cw : List Ltr} (h : IsBits N cw) {a : Ltr} (ha : a ∈ cw) :
    a = b0 ∨ a = b1 := mem_bitS.1 ((mt_replicate.1 h).2 a ha)

theorem hs_not_mem_bits {N : ℕ} {cw : List Ltr} (h : IsBits N cw) : hs ∉ cw := by
  intro ha; rcases h.mem ha with h | h <;> exact absurd h (by decide)

theorem dl_not_mem_bits {N : ℕ} {cw : List Ltr} (h : IsBits N cw) : dl ∉ cw := by
  intro ha; rcases h.mem ha with h | h <;> exact absurd h (by decide)

theorem hs_not_mem_code (γ : Γ) : hs ∉ code γ := by
  intro ha; rcases mem_code ha with h | h <;> exact absurd h (by decide)

theorem dl_not_mem_code (γ : Γ) : dl ∉ code γ := by
  intro ha; rcases mem_code ha with h | h <;> exact absurd h (by decide)

theorem dl_not_mem_cellW {N : ℕ} {cw : List Ltr} (h : IsBits N cw) (γ : Γ) :
    dl ∉ cellW cw γ := by
  simp only [cellW, List.mem_cons, List.mem_append, not_or]
  exact ⟨by decide, dl_not_mem_bits h, dl_not_mem_code γ⟩

/-- All cells of a row have counters of `N` bits. -/
def RowBits (N : ℕ) (R : List (List Ltr × Γ)) : Prop := ∀ x ∈ R, IsBits N x.1

theorem dl_not_mem_rowW {N : ℕ} {R : List (List Ltr × Γ)} (h : RowBits N R) :
    dl ∉ rowW R := by
  intro hd
  obtain ⟨w, hw, hdw⟩ := List.mem_flatten.1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  exact dl_not_mem_cellW (h x hx) x.2 hdw

/-- Matching a cell against a cell pattern. -/
theorem mt_cellW {cw : List Ltr} {γ γ' : Γ} {cp : List (List ℕ)} :
    Mt (cellW cw γ) ([4] :: cp ++ wpat (code γ')) ↔ Mt cw cp ∧ γ = γ' := by
  rw [cellW, List.cons_append, mt_cons]
  constructor
  · rintro ⟨a, w', he, -, hw'⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨w1, w2, he, h1, h2⟩ := mt_append.1 hw'
    rw [mt_wpat] at h2
    subst h2
    have hl : w1.length = cw.length := by
      have := congrArg List.length he; simp [length_code] at this; omega
    obtain ⟨rfl, h⟩ := List.append_inj he.symm hl
    exact ⟨h1, code_inj h.symm⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨hs, _, rfl, by simp [hs], mt_append_of h1 (mt_wpat.2 rfl)⟩

/-- Pattern of a cell with a given content. -/
noncomputable def cellP (cp : List (List ℕ)) (γ : Γ) : List (List ℕ) := [4] :: cp ++ wpat (code γ)

theorem length_cellP (cp : List (List ℕ)) (γ : Γ) :
    (cellP cp γ).length = 1 + cp.length + Fintype.card Γ := by
  simp [cellP, length_wpat, length_code]; omega

theorem mt_cellP_iff {v : List Ltr} {cp : List (List ℕ)} {γ : Γ} :
    Mt v (cellP cp γ) ↔ ∃ cw, Mt cw cp ∧ v = cellW cw γ := by
  constructor
  · intro h
    obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 h
    obtain ⟨w1, w2, rfl, h1, h2⟩ := mt_append.1 hw'
    rw [mt_wpat] at h2
    subst h2
    simp only [List.mem_singleton] at ha
    refine ⟨w1, h1, ?_⟩
    rw [cellW, show a = hs from Fin.ext ha]
  · rintro ⟨cw, h, rfl⟩
    exact mt_cellW.2 ⟨h, rfl⟩

/-! ### Patterns of counters -/

/-- Any `N` bits. -/
def bitsP (N : ℕ) : List (List ℕ) := List.replicate N bitS
/-- Counter `0`. -/
def zeroP (N : ℕ) : List (List ℕ) := List.replicate N [0]
/-- Counter `2 ^ N - 1`. -/
def oneP (N : ℕ) : List (List ℕ) := List.replicate N [1]
/-- Counter `2 ^ (N - 1)`. -/
def headP (N : ℕ) : List (List ℕ) := List.replicate (N - 1) [0] ++ [[1]]
/-- Any `N` bits with bit `j` equal to `x`. -/
def bitjP (N j : ℕ) (x : Bool) : List (List ℕ) :=
  List.replicate j bitS ++ [(bitL x).val] :: List.replicate (N - 1 - j) bitS

theorem mt_bitsP {N : ℕ} {cw : List Ltr} : Mt cw (bitsP N) ↔ IsBits N cw := Iff.rfl

theorem mt_zeroP {N : ℕ} {cw : List Ltr} : Mt cw (zeroP N) ↔ cw = List.replicate N b0 := by
  rw [zeroP, mt_replicate]
  constructor
  · rintro ⟨h1, h2⟩
    exact List.eq_replicate_iff.2 ⟨h1, fun a ha => Fin.ext (List.mem_singleton.1 (h2 a ha))⟩
  · rintro rfl; simp [b0]

theorem mt_oneP {N : ℕ} {cw : List Ltr} : Mt cw (oneP N) ↔ cw = List.replicate N b1 := by
  rw [oneP, mt_replicate]
  constructor
  · rintro ⟨h1, h2⟩
    exact List.eq_replicate_iff.2 ⟨h1, fun a ha => Fin.ext (List.mem_singleton.1 (h2 a ha))⟩
  · rintro rfl; simp [b1]

theorem headWord_eq (N : ℕ) (hN : 1 ≤ N) :
    ctr N (2 ^ (N - 1)) = List.replicate (N - 1) b0 ++ [b1] := by
  apply List.ext_getElem (by simp [length_ctr]; omega)
  intro j h1 h2
  rw [length_ctr] at h1
  rw [getElem_ctr, Nat.testBit_two_pow]
  by_cases hj : j < N - 1
  · rw [List.getElem_append_left (by simpa using hj)]
    simp [bitL, show N - 1 ≠ j by omega]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [bitL, show N - 1 = j by omega]

theorem mt_headP {N : ℕ} (hN : 1 ≤ N) {cw : List Ltr} :
    Mt cw (headP N) ↔ cw = ctr N (2 ^ (N - 1)) := by
  rw [headWord_eq N hN, headP, mt_append]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    have := mt_replicate.1 h1
    have hw1 : w1 = List.replicate (N - 1) b0 :=
      List.eq_replicate_iff.2 ⟨this.1, fun a ha => Fin.ext (List.mem_singleton.1 (this.2 a ha))⟩
    rw [hw1]
    obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 h2
    rw [mt_nil] at hw'
    subst hw'
    simp only [List.mem_singleton] at ha
    rw [show a = b1 from Fin.ext ha]
  · rintro rfl
    exact ⟨_, _, rfl, mt_replicate.2 ⟨by simp, by simp [b0]⟩, mt_cons.2 ⟨b1, [], rfl, by simp [b1],
      mt_nil.2 rfl⟩⟩

theorem mt_bitjP {N j : ℕ} {x : Bool} (hj : j < N) {cw : List Ltr} :
    Mt cw (bitjP N j x) ↔ IsBits N cw ∧ ∃ h : j < cw.length, cw[j] = bitL x := by
  rw [bitjP, mt_append]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 h2
    simp only [List.mem_singleton] at ha
    have ha' : a = bitL x := Fin.ext ha
    subst ha'
    have e1 := mt_replicate.1 h1
    have e2 := mt_replicate.1 hw'
    refine ⟨mt_replicate.2 ⟨by simp [e1.1, e2.1]; omega, ?_⟩, by simp [e1.1], ?_⟩
    · intro b hb
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact e1.2 b hb
      · exact bitL_mem_bitS x
      · exact e2.2 b hb
    · rw [List.getElem_append_right (by omega)]; simp [e1.1]
  · rintro ⟨h1, hj', hx⟩
    have hl := h1.length
    refine ⟨cw.take j, cw.drop j, (List.take_append_drop _ _).symm,
      mt_replicate.2 ⟨by simp; omega, fun a ha => (mt_replicate.1 h1).2 a (List.mem_of_mem_take ha)⟩, ?_⟩
    rw [List.drop_eq_getElem_cons hj', hx]
    refine mt_cons.2 ⟨_, _, rfl, by simp, mt_replicate.2 ⟨by simp; omega, fun a ha =>
      (mt_replicate.1 h1).2 a (List.mem_of_mem_drop ha)⟩⟩

end Red
