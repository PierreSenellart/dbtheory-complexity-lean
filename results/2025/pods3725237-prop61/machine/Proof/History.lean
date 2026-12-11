import Proof.Words

/-! # Error languages and valid histories -/

namespace Proof.Sys

variable (S : Sys) (N : ℕ)

/-- Two consecutive cells whose addresses do not increase by one. -/
def F1 : Set (List (Fin 5)) :=
  {x | ∃ t1 a1 t2 a2, a1.length = N ∧ a2.length = N ∧ bval a2 ≠ (bval a1 + 1) % 2 ^ N ∧
    x = S.cellW t1 a1 ++ S.cellW t2 a2}

/-- A cell other than a wall in the last column. -/
def F2 : Set (List (Fin 5)) :=
  {x | ∃ t, t ≠ S.wall ∧ x = S.cellW t (List.replicate N true)}

/-- Two consecutive cells with incompatible tiles. -/
def F3 : Set (List (Fin 5)) :=
  {x | ∃ t1 a1 t2 a2, a1.length = N ∧ a2.length = N ∧ S.okPair t1 t2 = false ∧
    x = S.cellW t1 a1 ++ S.cellW t2 a2}

/-- A cell with an incorrect tile. -/
def F4 : Set (List (Fin 5)) :=
  {x | ∃ t a, a.length = N ∧ S.okCell t = false ∧ x = S.cellW t a}

/-- Three consecutive cells and the cell below the middle one, in the next row, with incompatible
tiles. -/
def Gall : Set (List (Fin 5)) :=
  {x | ∃ l a1 m a2 r a3 X Y m', a1.length = N ∧ a2.length = N ∧ a3.length = N ∧ sep ∉ X ∧
    sep ∉ Y ∧ S.okVert l m r m' = false ∧
    x = S.cellW l a1 ++ S.cellW m a2 ++ S.cellW r a3 ++ X ++ [sep] ++ Y ++ S.cellW m' a2}

/-- All errors. -/
def E : Set (List (Fin 5)) := S.F1 N ∪ S.F2 N ∪ S.F3 N ∪ S.F4 N ∪ S.Gall N

/-- No factor of `w` is in `L`. -/
def NoFactor (L : Set (List (Fin 5))) (w : List (Fin 5)) : Prop :=
  ∀ u x v, w = u ++ x ++ v → x ∉ L

/-- The first row. -/
def initRow (M0 : ℕ) (pre : List S.T) : List S.T :=
  [S.wall] ++ List.replicate (M0 - 1) S.tout ++ pre ++
    List.replicate (2 ^ N - 1 - M0 - pre.length) S.tout ++ [S.wall]

/-- Valid histories. -/
structure ValidHist (M0 : ℕ) (pre : List S.T) (rows : List (List S.T)) : Prop where
  two : 2 ≤ rows.length
  len : ∀ r ∈ rows, r.length = 2 ^ N
  wall0 : ∀ r ∈ rows, r[0]? = some S.wall
  wall1 : ∀ r ∈ rows, r[2 ^ N - 1]? = some S.wall
  nonwall : ∀ r ∈ rows, ∀ c t, 0 < c → c < 2 ^ N - 1 → r[c]? = some t → t ≠ S.wall
  cell : ∀ r ∈ rows, ∀ t ∈ r, S.okCell t = true
  pair : ∀ r ∈ rows, ∀ c t t', r[c]? = some t → r[c + 1]? = some t' → S.okPair t t' = true
  init : rows[0]? = some (S.initRow N M0 pre)
  acc : ∀ r, rows.getLast? = some r → ∃ t, r[1]? = some t ∧ S.acc t = true
  vert : ∀ i r r', rows[i]? = some r → rows[i + 1]? = some r' →
    ∀ c l m rr m', r[c]? = some l → r[c + 1]? = some m → r[c + 2]? = some rr →
      r'[c + 1]? = some m' → S.okVert l m rr m' = true

section Tokens

variable {S N}
variable {rows : List (List S.T)} (hW : ∀ r ∈ rows, r.length = 2 ^ N)
include hW

theorem tok_cell {i : ℕ} {t : S.T} {c : ℕ} (h : (S.histToks rows)[i]? = some (.cell t c)) :
    ∃ ρ r, i = ρ * (2 ^ N + 1) + c ∧ c < 2 ^ N ∧ rows[ρ]? = some r ∧ r[c]? = some t := by
  obtain ⟨ρ, c', r, hi, hc', hr, htk⟩ := S.histToks_cases rows _ hW i _ h
  have hrl := hW r (List.mem_of_getElem? hr)
  split at htk
  · rename_i hlt
    simp only [Tok.cell.injEq] at htk
    obtain ⟨rfl, rfl⟩ := htk
    exact ⟨ρ, r, hi, by omega, hr, by simp [hlt]⟩
  · cases htk

theorem tok_sep {i : ℕ} (h : (S.histToks rows)[i]? = some .sep) :
    ∃ ρ, i = ρ * (2 ^ N + 1) + 2 ^ N ∧ ρ < rows.length := by
  obtain ⟨ρ, c', r, hi, hc', hr, htk⟩ := S.histToks_cases rows _ hW i _ h
  have hrl := hW r (List.mem_of_getElem? hr)
  split at htk
  · cases htk
  · rename_i hlt
    refine ⟨ρ, by rw [hi]; congr 1; omega, ?_⟩
    exact (List.getElem?_eq_some_iff.1 hr).1

theorem tok_at_sep {ρ : ℕ} (hρ : ρ < rows.length) :
    (S.histToks rows)[ρ * (2 ^ N + 1) + 2 ^ N]? = some .sep := by
  rw [S.histToks_getElem? rows _ hW _ _ le_rfl, List.getElem?_eq_getElem hρ]
  simp [hW _ (List.getElem_mem hρ)]

theorem tok_at_lt_length {i : ℕ} {tk} (h : (S.histToks rows)[i]? = some tk) :
    i < rows.length * (2 ^ N + 1) := by
  have := (List.getElem?_eq_some_iff.1 h).1
  rwa [S.length_histToks rows _ hW] at this

end Tokens

theorem parse_at (toks : List (Tok S.T)) (i : ℕ) (t : S.T) (a : List Bool) (ha : a.length = N)
    (rest : List (Fin 5)) (h : (toks.drop i).flatMap (tokW N) = S.cellW t a ++ rest) :
    ∃ c, toks[i]? = some (.cell t c) ∧ a = addrBits N c ∧
      rest = (toks.drop (i + 1)).flatMap (tokW N) := by
  obtain ⟨c, h1, h2, h3⟩ := S.parse_cell N _ t a ha rest h
  refine ⟨c, by simpa using h1, h2, by simpa [List.drop_drop, Nat.add_comm] using h3⟩

theorem cellW_append_ne_nil (t : S.T) (a : List Bool) (rest : List (Fin 5)) :
    S.cellW t a ++ rest = bar :: ((S.code t ++ a).map bitL ++ rest) := rfl

theorem bval_addrBits_lt {c : ℕ} (hc : c < 2 ^ N) : bval (addrBits N c) = c := by
  rw [bval_addrBits, Nat.mod_eq_of_lt hc]

/-- A valid history has no factor in `E`. -/
theorem noFactor_of_valid {M0 : ℕ} {pre : List S.T} {rows : List (List S.T)}
    (h : S.ValidHist N M0 pre rows) : NoFactor (S.E N) (S.histW N rows) := by
  have hW := h.len
  intro u x v hw hx
  unfold histW at hw
  set toks := S.histToks rows with htoks
  -- every error starts with a cell: align it
  have start : ∀ t a rest, a.length = N → x = S.cellW t a ++ rest →
      ∃ i, (toks.drop i).flatMap (tokW N) = S.cellW t a ++ (rest ++ v) := by
    intro t a rest _ hx
    rw [hx, List.append_assoc, List.append_assoc, cellW_append_ne_nil] at hw
    obtain ⟨i, -, -, -, -, h5⟩ := S.align_bar N toks u _ hw
    refine ⟨i, ?_⟩
    rw [cellW_append_ne_nil]
    exact h5.symm
  -- two consecutive cells are in the same row
  have adj : ∀ i t1 c1 t2 c2, toks[i]? = some (.cell t1 c1) → toks[i + 1]? = some (.cell t2 c2) →
      ∃ ρ r, rows[ρ]? = some r ∧ c2 = c1 + 1 ∧ c1 + 1 < 2 ^ N ∧ r[c1]? = some t1 ∧
        r[c1 + 1]? = some t2 ∧ i = ρ * (2 ^ N + 1) + c1 := by
    intro i t1 c1 t2 c2 h1 h2
    obtain ⟨ρ, r, hi, hc1, hr, ht1⟩ := tok_cell hW h1
    obtain ⟨ρ', r', hi', hc2, hr', ht2⟩ := tok_cell hW h2
    have e : ρ * (2 ^ N + 1) + (c1 + 1) = ρ' * (2 ^ N + 1) + c2 := by omega
    obtain ⟨rfl, rfl⟩ := mul_add_inj' (show c1 + 1 < 2 ^ N + 1 by omega)
      (show c2 < 2 ^ N + 1 by omega) e
    rw [hr] at hr'; cases hr'
    exact ⟨ρ, r, hr, rfl, hc2, ht1, ht2, hi⟩
  rcases hx with ((((hx | hx) | hx) | hx) | hx)
  · -- F1
    obtain ⟨t1, a1, t2, a2, ha1, ha2, hne, rfl⟩ := hx
    obtain ⟨i, hi⟩ := start t1 a1 _ ha1 rfl
    obtain ⟨c1, h1, rfl, hi'⟩ := S.parse_at N toks i t1 a1 ha1 _ hi
    obtain ⟨c2, h2, rfl, -⟩ := S.parse_at N toks (i + 1) t2 a2 ha2 _ hi'.symm
    obtain ⟨ρ, r, -, rfl, hlt, -, -, -⟩ := adj i t1 c1 t2 c2 h1 h2
    apply hne
    rw [bval_addrBits_lt N hlt, bval_addrBits_lt N (by omega), Nat.mod_eq_of_lt hlt]
  · -- F2
    obtain ⟨t, hne, rfl⟩ := hx
    obtain ⟨i, hi⟩ := start t (List.replicate N true) [] (by simp) (by simp)
    obtain ⟨c, h1, hc, -⟩ := S.parse_at N toks i t _ (by simp) _ hi
    obtain ⟨ρ, r, -, hlt, hr, ht⟩ := tok_cell hW h1
    have hc' := congrArg bval hc
    rw [bval_replicate_true, bval_addrBits_lt N hlt] at hc'
    subst hc'
    rw [h.wall1 r (List.mem_of_getElem? hr)] at ht
    exact hne (Option.some.inj ht).symm
  · -- F3
    obtain ⟨t1, a1, t2, a2, ha1, ha2, hne, rfl⟩ := hx
    obtain ⟨i, hi⟩ := start t1 a1 _ ha1 rfl
    obtain ⟨c1, h1, rfl, hi'⟩ := S.parse_at N toks i t1 a1 ha1 _ hi
    obtain ⟨c2, h2, rfl, -⟩ := S.parse_at N toks (i + 1) t2 a2 ha2 _ hi'.symm
    obtain ⟨ρ, r, hr, rfl, hlt, ht1, ht2, -⟩ := adj i t1 c1 t2 c2 h1 h2
    rw [h.pair r (List.mem_of_getElem? hr) c1 t1 t2 ht1 ht2] at hne
    cases hne
  · -- F4
    obtain ⟨t, a, ha, hne, rfl⟩ := hx
    obtain ⟨i, hi⟩ := start t a [] ha (by simp)
    obtain ⟨c, h1, -, -⟩ := S.parse_at N toks i t a ha _ hi
    obtain ⟨ρ, r, -, hlt, hr, ht⟩ := tok_cell hW h1
    rw [h.cell r (List.mem_of_getElem? hr) t (List.mem_of_getElem? ht)] at hne
    cases hne
  · -- Gall
    obtain ⟨l, a1, m, a2, rr, a3, X, Y, m', ha1, ha2, ha3, hX, hY, hne, rfl⟩ := hx
    obtain ⟨i, hi⟩ := start l a1
      (S.cellW m a2 ++ (S.cellW rr a3 ++ (X ++ (sep :: (Y ++ S.cellW m' a2))))) ha1
      (by simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append])
    simp only [List.append_assoc] at hi
    obtain ⟨c1, h1, rfl, hi1⟩ := S.parse_at N toks i l a1 ha1 _ hi
    obtain ⟨c2, h2, rfl, hi2⟩ := S.parse_at N toks (i + 1) m a2 ha2 _ hi1.symm
    obtain ⟨c3, h3, rfl, hi3'⟩ := S.parse_at N toks (i + 1 + 1) rr a3 ha3 _ hi2.symm
    obtain ⟨ρ, r, hr, rfl, hlt1, hl, hm, hiρ⟩ := adj i l c1 m c2 h1 h2
    obtain ⟨ρ', r', hr', rfl, hlt2, -, hrr, hiρ'⟩ := adj (i + 1) m (c1 + 1) rr c3 h2 h3
    -- find the separator ending the row
    have hi3 : (toks.drop (i + 3)).flatMap (tokW N) = X ++ sep :: (Y ++ S.cellW m' (addrBits N (c1 + 1)) ++ v) := by
      rw [show i + 3 = i + 1 + 1 + 1 by ring, ← hi3']; simp [List.append_assoc]
    obtain ⟨s, hs, hcells, hrest⟩ := S.align_sep N _ X _ hX hi3
    rw [List.getElem?_drop] at hs
    obtain ⟨ρs, hρs, hρslt⟩ := tok_sep hW hs
    -- the separator is that of row ρ
    have hρ'ρ : ρ' = ρ := by
      have e : ρ * (2 ^ N + 1) + (c1 + 1) = ρ' * (2 ^ N + 1) + (c1 + 1) := by omega
      exact (mul_add_inj' (show c1 + 1 < 2 ^ N + 1 by omega) (show c1 + 1 < 2 ^ N + 1 by omega)
        e).1.symm
    subst ρ'
    rw [hr] at hr'; cases hr'
    have hρlen : ρ < rows.length := (List.getElem?_eq_some_iff.1 hr).1
    have hρρs : ρs = ρ := by
      rcases lt_trichotomy ρs ρ with hlt | heq | hgt
      · exfalso
        have : (ρs + 1) * (2 ^ N + 1) ≤ ρ * (2 ^ N + 1) := Nat.mul_le_mul_right _ hlt
        nlinarith
      · exact heq
      · exfalso
        have : (ρ + 1) * (2 ^ N + 1) ≤ ρs * (2 ^ N + 1) := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, one_mul] at this
        have hsep := tok_at_sep hW hρlen
        apply hcells (ρ * (2 ^ N + 1) + 2 ^ N - (i + 3)) (by omega) .sep _ rfl
        rw [List.getElem?_drop, ← hsep]
        congr 1
        omega
    subst ρs
    -- the row below
    have hdrop : toks.drop (i + 3 + s) = .sep :: toks.drop (i + 3 + s + 1) := by
      rw [List.drop_eq_getElem_cons (i := i + 3 + s)]
      · congr 1
        exact (List.getElem_eq_iff _).2 hs
      · exact (List.getElem?_eq_some_iff.1 hs).1
    rw [List.drop_drop, hdrop, List.flatMap_cons] at hrest
    simp only [tokW, List.singleton_append, List.cons.injEq, true_and] at hrest
    rw [List.append_assoc, cellW_append_ne_nil] at hrest
    obtain ⟨s', -, -, -, hY', hrest'⟩ := S.align_bar N _ Y _ hrest.symm
    have hYcells := S.sep_not_mem_flatMap_take N _ s' (hY' ▸ hY)
    rw [List.drop_drop, ← cellW_append_ne_nil] at hrest'
    obtain ⟨c', h4, hc', -⟩ := S.parse_at N toks _ m' _ (by simp) _ hrest'.symm
    obtain ⟨ρ'', r'', hi4, hc'lt, hr'', hm'⟩ := tok_cell hW h4
    have hbase : i + 3 + s + 1 = (ρ + 1) * (2 ^ N + 1) := by
      rw [hρs, Nat.add_mul, one_mul]; omega
    have hs'le : s' ≤ 2 ^ N := by
      by_contra hgt
      push Not at hgt
      have hρ1 : ρ + 1 < rows.length := by
        have := tok_at_lt_length hW h4
        by_contra hge
        push Not at hge
        have : rows.length * (2 ^ N + 1) ≤ (ρ + 1) * (2 ^ N + 1) := Nat.mul_le_mul_right _ hge
        omega
      have hsep := tok_at_sep hW hρ1
      apply hYcells (2 ^ N) hgt .sep _ rfl
      rw [List.getElem?_drop, ← hsep, hbase]
      done
    have e : (ρ + 1) * (2 ^ N + 1) + s' = ρ'' * (2 ^ N + 1) + c' := by
      rw [Nat.add_mul, one_mul] at hbase ⊢; omega
    obtain ⟨rfl, rfl⟩ := mul_add_inj' (show s' < 2 ^ N + 1 by omega)
      (show c' < 2 ^ N + 1 by omega) e
    have := addrBits_inj (by omega) hc'lt hc'
    subst this
    rw [h.vert ρ r r'' hr hr'' c1 l m rr m' hl hm hrr hm'] at hne
    cases hne

/-! ## Words with explicit addresses -/

/-- A row of cells with explicit addresses, followed by `#`. -/
def preRowW (r : List (S.T × List Bool)) : List (Fin 5) :=
  r.flatMap (fun p => S.cellW p.1 p.2) ++ [sep]

/-- Rows of cells with explicit addresses. -/
def preW (rs : List (List (S.T × List Bool))) : List (Fin 5) := rs.flatMap S.preRowW

/-- The shape of the words of `K`. -/
structure KShape (M0 : ℕ) (pre : List S.T) (rs : List (List (S.T × List Bool))) : Prop where
  two : 2 ≤ rs.length
  alen : ∀ r ∈ rs, ∀ p ∈ r, p.2.length = N
  shape : ∀ r ∈ rs, ∃ mid, mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall) ∧
    r = (S.wall, List.replicate N false) :: mid ++ [(S.wall, List.replicate N true)]
  first : ∃ r a b, rs[0]? = some r ∧ 1 ≤ a ∧ 1 ≤ b ∧
    r.map Prod.fst = [S.wall] ++ List.replicate a S.tout ++ pre ++ List.replicate b S.tout ++
      [S.wall] ∧ (r[a + 1]?).map Prod.snd = some (addrBits N M0)
  last : ∃ r p, rs.getLast? = some r ∧ r[1]? = some p ∧ S.acc p.1 = true

theorem flatMap_split {α β : Type*} (f : α → List β) (l : List α) (j : ℕ) (a : α)
    (h : l[j]? = some a) :
    l.flatMap f = (l.take j).flatMap f ++ f a ++ (l.drop (j + 1)).flatMap f := by
  have hj := (List.getElem?_eq_some_iff.1 h)
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj.1]
  rw [hj.2]
  simp

theorem fac_row {rs : List (List (S.T × List Bool))} {t : ℕ} {r : List (S.T × List Bool)}
    (hr : rs[t]? = some r) : ∃ u v, S.preW rs = u ++ S.preRowW r ++ v :=
  ⟨_, _, flatMap_split _ _ t r hr⟩

theorem fac_cell {rs : List (List (S.T × List Bool))} {t j : ℕ} {r : List (S.T × List Bool)}
    {p : S.T × List Bool} (hr : rs[t]? = some r) (hp : r[j]? = some p) :
    ∃ u v, S.preW rs = u ++ S.cellW p.1 p.2 ++ v := by
  obtain ⟨u, v, h⟩ := S.fac_row hr
  rw [preRowW, flatMap_split _ _ j p hp] at h
  exact ⟨u ++ (r.take j).flatMap (fun p => S.cellW p.1 p.2),
    (r.drop (j + 1)).flatMap (fun p => S.cellW p.1 p.2) ++ [sep] ++ v, by rw [h]; simp⟩

theorem fac_pair {rs : List (List (S.T × List Bool))} {t j : ℕ} {r : List (S.T × List Bool)}
    {p p' : S.T × List Bool} (hr : rs[t]? = some r) (hp : r[j]? = some p)
    (hp' : r[j + 1]? = some p') :
    ∃ u v, S.preW rs = u ++ (S.cellW p.1 p.2 ++ S.cellW p'.1 p'.2) ++ v := by
  obtain ⟨u, v, h⟩ := S.fac_row hr
  rw [preRowW, flatMap_split _ _ j p hp] at h
  have hp'' : (r.drop (j + 1))[0]? = some p' := by simpa using hp'
  rw [flatMap_split _ _ 0 p' hp''] at h
  exact ⟨u ++ (r.take j).flatMap (fun p => S.cellW p.1 p.2),
    (r.drop (j + 2)).flatMap (fun p => S.cellW p.1 p.2) ++ [sep] ++ v,
    by rw [h]; simp only [List.drop_drop, List.take_zero, List.flatMap_nil, List.nil_append,
      List.append_assoc, show 0 + 1 + (j + 1) = j + 2 by omega]⟩

theorem fac_vert {rs : List (List (S.T × List Bool))} {t c : ℕ} {r r' : List (S.T × List Bool)}
    {p1 p2 p3 p4 : S.T × List Bool} (hr : rs[t]? = some r) (hr' : rs[t + 1]? = some r')
    (h1 : r[c]? = some p1) (h2 : r[c + 1]? = some p2) (h3 : r[c + 2]? = some p3)
    (h4 : r'[c + 1]? = some p4) :
    ∃ u v X Y, sep ∉ X ∧ sep ∉ Y ∧ S.preW rs = u ++ (S.cellW p1.1 p1.2 ++ S.cellW p2.1 p2.2 ++
      S.cellW p3.1 p3.2 ++ X ++ [sep] ++ Y ++ S.cellW p4.1 p4.2) ++ v := by
  have hsep : ∀ l : List (S.T × List Bool), sep ∉ l.flatMap (fun p => S.cellW p.1 p.2) := by
    intro l hm
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hm
    exact S.sep_not_mem_cellW _ _ hp
  have e : S.preW rs = S.preW (rs.take t) ++ (S.preRowW r ++ S.preRowW r') ++
      S.preW (rs.drop (t + 2)) := by
    unfold preW
    rw [flatMap_split _ _ t r hr]
    have : (rs.drop (t + 1))[0]? = some r' := by simpa using hr'
    rw [flatMap_split _ _ 0 r' this]
    simp only [List.drop_drop, List.take_zero, List.flatMap_nil, List.nil_append,
      List.append_assoc, show 0 + 1 + (t + 1) = t + 2 by omega, List.flatMap_append]
  have e1 : S.preRowW r = (r.take c).flatMap (fun p => S.cellW p.1 p.2) ++
      (S.cellW p1.1 p1.2 ++ S.cellW p2.1 p2.2 ++ S.cellW p3.1 p3.2) ++
      ((r.drop (c + 3)).flatMap (fun p => S.cellW p.1 p.2) ++ [sep]) := by
    unfold preRowW
    rw [flatMap_split _ _ c p1 h1]
    have : (r.drop (c + 1))[0]? = some p2 := by simpa using h2
    rw [flatMap_split _ (r.drop (c + 1)) 0 p2 this]
    have : ((r.drop (c + 1)).drop 1)[0]? = some p3 := by
      simpa [List.drop_drop, show 1 + (c + 1) = c + 2 by omega] using h3
    rw [flatMap_split _ ((r.drop (c + 1)).drop 1) 0 p3 this]
    simp only [List.drop_drop, List.take_zero, List.flatMap_nil, List.nil_append,
      List.append_assoc, show 0 + 1 + (1 + (c + 1)) = c + 3 by omega]
  have e2 : S.preRowW r' = (r'.take (c + 1)).flatMap (fun p => S.cellW p.1 p.2) ++
      S.cellW p4.1 p4.2 ++ ((r'.drop (c + 2)).flatMap (fun p => S.cellW p.1 p.2) ++ [sep]) := by
    unfold preRowW
    rw [flatMap_split _ _ (c + 1) p4 h4]
    simp
  refine ⟨S.preW (rs.take t) ++ (r.take c).flatMap (fun p => S.cellW p.1 p.2),
    (r'.drop (c + 2)).flatMap (fun p => S.cellW p.1 p.2) ++ [sep] ++ S.preW (rs.drop (t + 2)),
    (r.drop (c + 3)).flatMap (fun p => S.cellW p.1 p.2),
    (r'.take (c + 1)).flatMap (fun p => S.cellW p.1 p.2),
    hsep _, hsep _, ?_⟩
  rw [e, e1, e2]
  simp

theorem not_mem_of_noFactor {L : Set (List (Fin 5))} {w u x v : List (Fin 5)}
    (h : NoFactor L w) (hw : w = u ++ x ++ v) : x ∉ L := h u x v hw

/-- From a word of the shape of `K` with no error factor, a valid history. -/
theorem valid_of_noFactor {M0 : ℕ} {pre : List S.T} {rs : List (List (S.T × List Bool))}
    (hN : 1 ≤ N) (hM0 : M0 < 2 ^ N) (hK : S.KShape N M0 pre rs)
    (hnf : NoFactor (S.E N) (S.preW rs)) :
    S.ValidHist N M0 pre (rs.map (List.map Prod.fst)) := by
  have hE : ∀ {x u v}, S.preW rs = u ++ x ++ v → x ∉ S.E N := fun hw => hnf _ _ _ hw
  -- addresses
  have haddr : ∀ (t : ℕ) (r : List (S.T × List Bool)), rs[t]? = some r → r.length = 2 ^ N ∧
      ∀ j p, r[j]? = some p → bval p.2 = j := by
    intro t r hr
    have hrm := List.mem_of_getElem? hr
    obtain ⟨mid, hmid, hmw, hreq⟩ := hK.shape r hrm
    have hlen : r.length = mid.length + 2 := by rw [hreq]; simp
    have step : ∀ j, j < r.length → ∃ p, r[j]? = some p ∧ bval p.2 = j := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨_, by rw [hreq]; rfl, bval_replicate_false N⟩
      | succ j ih =>
        intro hj
        obtain ⟨p, hp, hpv⟩ := ih (by omega)
        obtain ⟨p', hp'⟩ : ∃ p', r[j + 1]? = some p' := ⟨r[j + 1], by simp [hj]⟩
        have hpl := hK.alen r hrm p (List.mem_of_getElem? hp)
        have hpl' := hK.alen r hrm p' (List.mem_of_getElem? hp')
        obtain ⟨u, v, hw⟩ := S.fac_pair hr hp hp'
        have h1 : bval p'.2 = (bval p.2 + 1) % 2 ^ N := by
          by_contra hne
          exact hE hw (Or.inl (Or.inl (Or.inl (Or.inl ⟨p.1, p.2, p'.1, p'.2, hpl, hpl', hne, rfl⟩))))
        have hlt := bval_lt p.2
        rw [hpl] at hlt
        have hj1 : j + 1 < 2 ^ N := by
          by_contra hge
          have hjv : j = 2 ^ N - 1 := by omega
          -- the cell at `j` is in the middle and has the last address
          have hpmid : p ∈ mid := by
            rw [hreq] at hp
            have h2N : 2 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN)
            have hj0 : 1 ≤ j := by omega
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            simp only [List.cons_append, List.getElem?_cons_succ] at hp
            rw [List.getElem?_append_left (by omega)] at hp
            exact List.mem_of_getElem? hp
          have hpa : p.2 = List.replicate N true := by
            rw [eq_addrBits_of_length hpl, hpv, hjv]
            rw [eq_addrBits_of_length (N := N) (l := List.replicate N true) (by simp),
              bval_replicate_true]
          obtain ⟨u1, v1, hw1⟩ := S.fac_cell hr hp
          exact hE hw1 (Or.inl (Or.inl (Or.inl (Or.inr ⟨p.1, hmw p hpmid, by rw [← hpa]⟩))))
        exact ⟨p', hp', by rw [h1, hpv, Nat.mod_eq_of_lt hj1]⟩
    obtain ⟨p, hp, hpv⟩ := step (r.length - 1) (by omega)
    have hp2 : p = (S.wall, List.replicate N true) := by
      rw [hreq] at hp
      rw [List.getElem?_eq_some_iff] at hp
      obtain ⟨_, hp⟩ := hp
      rw [← hp]
      simp [List.getElem_append_right, hlen]
    rw [hp2, bval_replicate_true] at hpv
    refine ⟨by have := Nat.one_le_two_pow (n := N); omega, ?_⟩
    intro j p' hp'
    obtain ⟨p'', hp'', hv⟩ := step j (List.getElem?_eq_some_iff.1 hp').1
    rw [hp'] at hp''; cases hp''; exact hv
  have hget : ∀ (r' : List (S.T × List Bool)) (c : ℕ) (x : S.T), (r'.map Prod.fst)[c]? = some x →
      ∃ p, r'[c]? = some p ∧ p.1 = x := by
    intro r' c x h
    rw [List.getElem?_map] at h
    cases hc : r'[c]? with
    | none => rw [hc] at h; cases h
    | some p => rw [hc] at h; exact ⟨p, rfl, Option.some.inj h⟩
  have hrows : ∀ r ∈ rs.map (List.map Prod.fst), ∃ (t : ℕ) (r' : List (S.T × List Bool)),
      rs[t]? = some r' ∧ r = r'.map Prod.fst := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hr'
    exact ⟨t, r', ht, rfl⟩
  have hshape : ∀ (t : ℕ) (r' : List (S.T × List Bool)), rs[t]? = some r' →
      r'[0]? = some (S.wall, List.replicate N false) ∧
      r'[2 ^ N - 1]? = some (S.wall, List.replicate N true) ∧
      ∀ c p, 0 < c → c < 2 ^ N - 1 → r'[c]? = some p → p.1 ≠ S.wall := by
    intro t r' hr'
    obtain ⟨mid, hmid, hmw, hreq⟩ := hK.shape r' (List.mem_of_getElem? hr')
    have hlen := (haddr t r' hr').1
    have hlen' : r'.length = mid.length + 2 := by rw [hreq]; simp
    refine ⟨by rw [hreq]; rfl, ?_, ?_⟩
    · rw [show 2 ^ N - 1 = mid.length + 1 by omega, hreq]
      simp
    · intro c p hc0 hc1 hp
      rw [hreq] at hp
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simp only [List.cons_append, List.getElem?_cons_succ] at hp
      rw [List.getElem?_append_left (by omega)] at hp
      exact hmw p (List.mem_of_getElem? hp)
  refine ⟨by simpa using hK.two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, r', hr', rfl⟩ := hrows r hr
    simpa using (haddr t r' hr').1
  · intro r hr
    obtain ⟨t, r', hr', rfl⟩ := hrows r hr
    rw [List.getElem?_map, (hshape t r' hr').1]; rfl
  · intro r hr
    obtain ⟨t, r', hr', rfl⟩ := hrows r hr
    rw [List.getElem?_map, (hshape t r' hr').2.1]; rfl
  · intro r hr c x hc0 hc1 hx
    obtain ⟨t, r', hr', rfl⟩ := hrows r hr
    obtain ⟨p, hp, rfl⟩ := hget r' c x hx
    exact (hshape t r' hr').2.2 c p hc0 hc1 hp
  · intro r hr x hx
    obtain ⟨t, r', hr', rfl⟩ := hrows r hr
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨p, hp, rfl⟩ := hget r' c x hc
    obtain ⟨u, v, hw⟩ := S.fac_cell hr' hp
    by_contra hne
    exact hE hw (Or.inl (Or.inr ⟨p.1, p.2, hK.alen r' (List.mem_of_getElem? hr') p
      (List.mem_of_getElem? hp), by simpa using hne, rfl⟩))
  · intro r hr c x x' hx hx'
    obtain ⟨t, r', hr', rfl⟩ := hrows r hr
    obtain ⟨p, hp, rfl⟩ := hget r' c x hx
    obtain ⟨p', hp', rfl⟩ := hget r' (c + 1) x' hx'
    obtain ⟨u, v, hw⟩ := S.fac_pair hr' hp hp'
    by_contra hne
    have hrm := List.mem_of_getElem? hr'
    exact hE hw (Or.inl (Or.inl (Or.inr ⟨p.1, p.2, p'.1, p'.2,
      hK.alen r' hrm p (List.mem_of_getElem? hp), hK.alen r' hrm p' (List.mem_of_getElem? hp'),
      by simpa using hne, rfl⟩)))
  · obtain ⟨r, a, b, hr, ha, hb, hfst, haddrM⟩ := hK.first
    rw [List.getElem?_map, hr]
    simp only [Option.map_some, Option.some.injEq]
    rw [hfst]
    have hra := haddr 0 r hr
    have hlen : r.length = 2 ^ N := hra.1
    have hlen' := congrArg List.length hfst
    simp only [List.length_map, List.length_append, List.length_replicate, List.length_singleton]
      at hlen'
    cases hra1 : r[a + 1]? with
    | none => rw [hra1] at haddrM; cases haddrM
    | some p =>
      rw [hra1] at haddrM
      simp only [Option.map_some, Option.some.injEq] at haddrM
      have h1 := hra.2 (a + 1) p hra1
      rw [haddrM, bval_addrBits, Nat.mod_eq_of_lt hM0] at h1
      subst h1
      unfold initRow
      congr 3
      all_goals first | rfl | (congr 1; omega) | omega
  · intro r hr
    rw [List.getLast?_map] at hr
    obtain ⟨r', p, hr', hp, hacc⟩ := hK.last
    rw [hr'] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    exact ⟨p.1, by rw [List.getElem?_map, hp]; rfl, hacc⟩
  · intro i r r' hr hr' c l m rr m' hl hm hrr hm'
    rw [List.getElem?_map] at hr hr'
    cases h1 : rs[i]? with
    | none => rw [h1] at hr; cases hr
    | some r1 =>
    cases h2 : rs[i + 1]? with
    | none => rw [h2] at hr'; cases hr'
    | some r2 =>
    rw [h1] at hr; rw [h2] at hr'
    simp only [Option.map_some, Option.some.injEq] at hr hr'
    subst hr hr'
    obtain ⟨p1, hp1, rfl⟩ := hget r1 c l hl
    obtain ⟨p2, hp2, rfl⟩ := hget r1 (c + 1) m hm
    obtain ⟨p3, hp3, rfl⟩ := hget r1 (c + 2) rr hrr
    obtain ⟨p4, hp4, rfl⟩ := hget r2 (c + 1) m' hm'
    obtain ⟨u, v, X, Y, hX, hY, hw⟩ := S.fac_vert h1 h2 hp1 hp2 hp3 hp4
    have hm1 := List.mem_of_getElem? h1
    have hm2 := List.mem_of_getElem? h2
    have hl2 := hK.alen r1 hm1 p2 (List.mem_of_getElem? hp2)
    have hl4 := hK.alen r2 hm2 p4 (List.mem_of_getElem? hp4)
    have h24 : p4.2 = p2.2 := by
      rw [eq_addrBits_of_length hl2, eq_addrBits_of_length hl4, (haddr _ _ h1).2 _ _ hp2,
        (haddr _ _ h2).2 _ _ hp4]
    by_contra hne
    rw [h24] at hw
    exact hE hw (Or.inr ⟨p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, X, Y, p4.1,
      hK.alen r1 hm1 p1 (List.mem_of_getElem? hp1), hl2,
      hK.alen r1 hm1 p3 (List.mem_of_getElem? hp3), hX, hY, by simpa using hne, rfl⟩)

end Proof.Sys
