import Proof.Tiling.Pos

/-!
# The honest word of a tiling belongs to `K`
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

theorem mem_cat_of_forall₂ : ∀ {ws : List (List ℕ)} {rs : List RE},
    List.Forall₂ (fun w r => w ∈ r.matches') ws rs → ws.flatten ∈ (cat rs).matches'
  | [], [], _ => by simp
  | w :: ws, r :: rs, h => by
    rw [List.forall₂_cons] at h
    rw [mem_cat_cons]
    exact ⟨w, h.1, ws.flatten, mem_cat_of_forall₂ h.2, by simp⟩

theorem mem_star_of {r : RE} {L : List (List ℕ)} (h : ∀ y ∈ L, y ∈ r.matches') :
    L.flatten ∈ (star r).matches' :=
  (mem_star r _).2 ⟨L, rfl, h⟩

theorem range'_split (s a b : ℕ) : List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, List.range'_succ, List.range'_succ, ih]
    simp [Nat.add_assoc, Nat.add_comm 1 a]

theorem mem_bitsPat_addrW {m a : ℕ} {p : ℕ → Option Bool}
    (h : ∀ i < m, bitL (a.testBit i) ∈ allowed (p i)) : addrW m a ∈ (bitsPat p m).matches' := by
  rw [mem_bitsPat]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [length_addrW] at hi
  simpa using h i hi

theorem addrW_any (m a : ℕ) : addrW m a ∈ (bitsPat anyP m).matches' :=
  mem_bitsPat_addrW (fun i _ => by
    simp only [anyP, allowed, List.mem_cons, List.not_mem_nil, or_false]
    cases a.testBit i <;> simp [bitL])

theorem addrW_zeros (m : ℕ) : addrW m 0 ∈ (bitsPat zerosP m).matches' :=
  mem_bitsPat_addrW (fun i _ => by simp [zerosP, allowed])

theorem addrW_ones (m : ℕ) : addrW m (2 ^ m - 1) ∈ (bitsPat onesP m).matches' :=
  mem_bitsPat_addrW (fun i hi => by simp [onesP, allowed, Nat.testBit_two_pow_sub_one, hi])

theorem addrW_c0 {m : ℕ} (hm : 1 ≤ m) : addrW m (c0 m) ∈ (bitsPat (c0P m) m).matches' :=
  mem_bitsPat_addrW (fun i hi => by
    simp only [c0, Nat.testBit_two_pow_sub_one, c0P, allowed, List.mem_singleton]
    congr 2
    apply propext
    omega)

theorem tile_mem_anyTile (σ : Γ) : [code σ] ∈ (anyTile (Γ := Γ)).matches' := by
  rw [anyTile, mem_cls]
  exact ⟨code σ, List.mem_map.2 ⟨σ, mem_tiles σ, rfl⟩, rfl⟩

theorem tile_mem_tileIn {P : Γ → Prop} {σ : Γ} (h : P σ) : [code σ] ∈ (tileIn P).matches' := by
  classical
  rw [tileIn, mem_cls]
  refine ⟨code σ, List.mem_map.2 ⟨σ, ?_, rfl⟩, rfl⟩
  simp [mem_tiles, h]

theorem cellW_mem_anyCell (m a : ℕ) (σ : Γ) : cellW (σ, addrW m a) ∈ (anyCell (Γ := Γ) m).matches' := by
  rw [anyCell, show cellW (σ, addrW m a) = [[code σ], addrW m a].flatten by simp [cellW]]
  exact mem_cat_of_forall₂ (by simp [tile_mem_anyTile, addrW_any])

/-- Cells with arbitrary addresses, as a row word. -/
def cellsOf (m : ℕ) (ρ : ℕ → Γ) (s n : ℕ) : List (Γ × List ℕ) :=
  (List.range' s n).map (fun a => (ρ a, addrW m a))

theorem rowW_append (cs ds : List (Γ × List ℕ)) : rowW (cs ++ ds) = rowW cs ++ rowW ds := by
  simp [rowW]

theorem rowW_cellsOf_mem_star (m : ℕ) (ρ : ℕ → Γ) (s n : ℕ) :
    rowW (cellsOf m ρ s n) ∈ (star (anyCell (Γ := Γ) m)).matches' := by
  rw [rowW, List.flatMap_def]
  apply mem_star_of
  intro y hy
  simp only [cellsOf, List.map_map, List.mem_map, Function.comp] at hy
  obtain ⟨a, -, rfl⟩ := hy
  exact cellW_mem_anyCell m a _

theorem rowW_cellsOf_mem_blank (m : ℕ) (ρ : ℕ → Γ) (s n : ℕ) (b : Γ)
    (hb : ∀ a, s ≤ a → a < s + n → ρ a = b) :
    rowW (cellsOf m ρ s n) ∈ (star (blankCell b m)).matches' := by
  rw [rowW, List.flatMap_def]
  apply mem_star_of
  intro y hy
  simp only [cellsOf, List.map_map, List.mem_map, Function.comp, List.mem_range'_1] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  rw [hb a ha.1 ha.2, blankCell, show cellW (b, addrW m a) = [[code b], addrW m a].flatten by
    simp [cellW]]
  exact mem_cat_of_forall₂ (List.Forall₂.cons ((mem_char _ _).2 rfl)
    (List.Forall₂.cons (addrW_any m a) List.Forall₂.nil))

theorem hrow_split (m : ℕ) (ρ : ℕ → Γ) (hm : 1 ≤ m) :
    hrow m ρ = (ρ 0, addrW m 0) :: cellsOf m ρ 1 (2 ^ m - 2) ++ [(ρ (2 ^ m - 1), addrW m (2 ^ m - 1))] := by
  have hW : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [hrow, List.range_eq_range', show 2 ^ m = 1 + (2 ^ m - 2) + 1 by omega, range'_split,
    range'_split]
  simp only [cellsOf, List.range'_one, List.map_append, List.map_cons, List.map_nil]
  simp [show 1 + (2 ^ m - 2) = 2 ^ m - 1 by omega]
  rfl

theorem rowW_hrow_mem_rowRE (m : ℕ) (hm : 1 ≤ m) (ρ : ℕ → Γ) {first : RE}
    (hfirst : [code (ρ 0)] ∈ first.matches') :
    rowW (hrow m ρ) ∈ (rowRE (Γ := Γ) first m).matches' := by
  rw [hrow_split m ρ hm, List.cons_append, rowW, List.flatMap_cons, List.flatMap_append,
    List.flatMap_singleton]
  have : cellW (ρ 0, addrW m 0) ++ ((cellsOf m ρ 1 (2 ^ m - 2)).flatMap cellW ++
      cellW (ρ (2 ^ m - 1), addrW m (2 ^ m - 1))) =
      [[code (ρ 0)], addrW m 0, rowW (cellsOf m ρ 1 (2 ^ m - 2)), [code (ρ (2 ^ m - 1))],
        addrW m (2 ^ m - 1)].flatten := by
    simp [cellW, rowW]
  rw [this, rowRE]
  exact mem_cat_of_forall₂ (by
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨hfirst, addrW_zeros m, rowW_cellsOf_mem_star m ρ 1 _, tile_mem_anyTile _,
      addrW_ones m⟩)

theorem rowW_mem_cat_cells (m : ℕ) : ∀ (cs : List (Γ × List ℕ)),
    (∀ c ∈ cs, c.2 ∈ (bitsPat anyP m).matches') →
    rowW cs ∈ (cat ((cs.map Prod.fst).map (fun σ => cat [char (code σ), bitsPat anyP m]))).matches'
  | [], _ => by simp [rowW]
  | c :: cs, h => by
    rw [rowW, List.flatMap_cons, List.map_cons, List.map_cons, mem_cat_cons]
    refine ⟨cellW c, ?_, rowW cs, rowW_mem_cat_cells m cs (fun d hd => h d (by simp [hd])), rfl⟩
    rw [show cellW c = [[code c.1], c.2].flatten by simp [cellW]]
    exact mem_cat_of_forall₂ (List.Forall₂.cons ((mem_char _ _).2 rfl)
      (List.Forall₂.cons (h c (by simp)) List.Forall₂.nil))

theorem pow_two_sub_one_le {m : ℕ} (hm : 2 ≤ m) : 2 ≤ 2 ^ (m - 1) := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_eq {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem cellsOf_cut (m : ℕ) (ρ : ℕ → Γ) (s n k t : ℕ) (hk : k ≤ n) (ht : t = s + k) :
    cellsOf m ρ s n = cellsOf m ρ s k ++ cellsOf m ρ t (n - k) := by
  rw [cellsOf, cellsOf, cellsOf, ← List.map_append, ht, ← range'_split]
  congr 2; omega

theorem cellsOf_one (m : ℕ) (ρ : ℕ → Γ) (s : ℕ) : cellsOf m ρ s 1 = [(ρ s, addrW m s)] := by
  simp [cellsOf]

theorem hrow_eq_cellsOf (m : ℕ) (ρ : ℕ → Γ) : hrow m ρ = cellsOf m ρ 0 (2 ^ m) := by
  simp [hrow, cellsOf, List.range_eq_range']

theorem init_mem (m : ℕ) (hm : 2 ≤ m) (b : Γ) (pre : List Γ) (hpre : pre ≠ [])
    (hlen : pre.length + 2 ≤ 2 ^ (m - 1)) :
    rowW (hrow m (initRow m b pre)) ∈ (initRE m b pre).matches' := by
  have h2 := pow_two_sub_one_le hm
  have hW := two_pow_eq (m := m) (by omega)
  have hc' : c0 m = 2 ^ (m - 1) - 1 := rfl
  have hn1 : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre
  set ρ := initRow m b pre with hρ
  set c := c0 m with hc
  set n := pre.length with hn
  set W := 2 ^ m with hWdef
  rw [hrow_eq_cellsOf, cellsOf_cut m ρ 0 W 1 1 (by omega) (by omega),
    cellsOf_cut m ρ 1 (W - 1) (c - 1) c (by omega) (by omega),
    cellsOf_cut m ρ c (W - 1 - (c - 1)) 1 (c + 1) (by omega) rfl,
    cellsOf_cut m ρ (c + 1) (W - 1 - (c - 1) - 1) (n - 1) (c + n) (by omega) (by omega),
    cellsOf_cut m ρ (c + n) (W - 1 - (c - 1) - 1 - (n - 1)) (W - 1 - c - n) (W - 1) (by omega)
      (by omega)]
  have e1 : W - 1 - (c - 1) - 1 - (n - 1) - (W - 1 - c - n) = 1 := by omega
  rw [e1, cellsOf_one, cellsOf_one, cellsOf_one]
  simp only [rowW_append]
  have hρ0 : ρ 0 = b := by
    simp only [hρ, initRow]; rw [if_neg (by omega)]
  have hρc : ρ c = pre.headD b := by
    simp only [hρ, initRow]; rw [if_pos (by omega)]
    cases pre with
    | nil => exact absurd rfl hpre
    | cons x xs => simp [← hc]
  have hρW : ρ (W - 1) = b := by
    simp only [hρ, initRow]; rw [if_neg (by omega)]
  have hmid : (cellsOf m ρ (c + 1) (n - 1)).map Prod.fst = pre.tail := by
    apply List.ext_getElem
    · simp [cellsOf]; omega
    · intro i h1 h2
      simp only [cellsOf, List.map_map, List.getElem_map, List.getElem_range', Function.comp,
        one_mul]
      simp only [hρ, initRow]
      rw [if_pos (by simp [cellsOf] at h1; omega)]
      cases pre with
      | nil => exact absurd rfl hpre
      | cons x xs =>
        simp only [← hc, show c + 1 + i - c = i + 1 by omega, List.tail_cons]
        simp [List.getElem?_eq_getElem (show i < xs.length by simpa using h2)]
  have hw : rowW [(ρ 0, addrW m 0)] ++ (rowW (cellsOf m ρ 1 (c - 1)) ++
      (rowW [(ρ c, addrW m c)] ++ (rowW (cellsOf m ρ (c + 1) (n - 1)) ++
        (rowW (cellsOf m ρ (c + n) (W - 1 - c - n)) ++ rowW [(ρ (W - 1), addrW m (W - 1))])))) =
      [[code b], addrW m 0, rowW (cellsOf m ρ 1 (c - 1)), [code (pre.headD b)], addrW m c].flatten ++
      rowW (cellsOf m ρ (c + 1) (n - 1)) ++
      [rowW (cellsOf m ρ (c + n) (W - 1 - c - n)), [code b], addrW m (W - 1)].flatten := by
    simp [rowW, cellW, hρ0, hρc, hρW]
  rw [hw, initRE, mem_cat_append, ]
  refine ⟨_, ?_, _, mem_cat_of_forall₂ ?_, rfl⟩
  · rw [mem_cat_append]
    refine ⟨_, mem_cat_of_forall₂ ?_, _, ?_, rfl⟩
    · simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
      refine ⟨(mem_char _ _).2 rfl, addrW_zeros m, ?_, (mem_char _ _).2 rfl, addrW_c0 (by omega)⟩
      exact rowW_cellsOf_mem_blank m ρ 1 (c - 1) b (fun a h1 h2 => by
        simp only [hρ, initRow]; rw [if_neg (by omega)])
    · rw [← hmid]
      exact rowW_mem_cat_cells m _ (fun x hx => by
        simp only [cellsOf, List.mem_map] at hx
        obtain ⟨a, -, rfl⟩ := hx
        exact addrW_any m a)
  · simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    refine ⟨?_, (mem_char _ _).2 rfl, ?_⟩
    · exact rowW_cellsOf_mem_blank m ρ (c + n) _ b (fun a h1 h2 => by
        simp only [hρ, initRow]; rw [if_neg (by omega)])
    · have := addrW_ones m
      rwa [← hWdef] at this

theorem honest_mem_K (S : Sys Γ) (m : ℕ) (hm : 2 ≤ m) (b : Γ) (pre : List Γ) (hpre : pre ≠ [])
    (hlen : pre.length + 2 ≤ 2 ^ (m - 1)) (T : ℕ) (hT : 1 ≤ T) (r : ℕ → ℕ → Γ)
    (h0 : ∀ a < 2 ^ m, r 0 a = initRow m b pre a) (hacc : S.Acc (r T 0)) :
    honest m T r ∈ (Kre S m b pre).matches' := by
  have hr0 : hrow m (r 0) = hrow m (initRow m b pre) := by
    simp only [hrow]
    apply List.map_congr_left
    intro a ha
    rw [h0 a (List.mem_range.1 ha)]
  have hsplit : List.range (T + 1) = [0] ++ List.range' 1 (T - 1) ++ [T] := by
    rw [List.range_eq_range', show T + 1 = 1 + (T - 1) + 1 by omega, range'_split, range'_split]
    simp [show 1 + (T - 1) = T by omega]
  have hw : honest m T r = [[LS], rowW (hrow m (r 0)), [LH],
      ((List.range' 1 (T - 1)).map (fun t => rowW (hrow m (r t)) ++ [LH])).flatten,
      rowW (hrow m (r T)), [LH]].flatten := by
    rw [honest, hsplit]
    simp [List.flatMap_def]
  rw [hw, Kre]
  apply mem_cat_of_forall₂
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨(mem_char _ _).2 rfl, ?_, (mem_char _ _).2 rfl, ?_, ?_, (mem_char _ _).2 rfl⟩
  · rw [hr0]; exact init_mem m hm b pre hpre hlen
  · apply mem_star_of
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨t, -, rfl⟩ := hy
    rw [show rowW (hrow m (r t)) ++ [LH] = [rowW (hrow m (r t)), [LH]].flatten by simp]
    exact mem_cat_of_forall₂ (by
      simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
      exact ⟨rowW_hrow_mem_rowRE m (by omega) _ (tile_mem_anyTile _), (mem_char _ _).2 rfl⟩)
  · exact rowW_hrow_mem_rowRE m (by omega) _ (tile_mem_tileIn hacc)

end ProofTiling
