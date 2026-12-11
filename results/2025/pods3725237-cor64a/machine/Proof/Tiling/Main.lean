import Proof.Tiling.Sound

/-!
# Corridor tilings and the common-factor problem

`ProofTiling.cf_iff`: every word of `K` has a factor in all the languages of `Lres` iff there is
no tiling.
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- `x` is a factor of `u`. -/
def Fac (u x : List ℕ) : Prop := ∃ v₁ v₂, u = v₁ ++ x ++ v₂

theorem Fac.left {u x y : List ℕ} (h : Fac u (x ++ y)) : Fac u x := by
  obtain ⟨v₁, v₂, rfl⟩ := h; exact ⟨v₁, y ++ v₂, by simp⟩

theorem Fac.right {u x y : List ℕ} (h : Fac u (x ++ y)) : Fac u y := by
  obtain ⟨v₁, v₂, rfl⟩ := h; exact ⟨v₁ ++ x, v₂, by simp⟩

theorem Fac.of_eq {u x y : List ℕ} (h : Fac u x) (e : x = y) : Fac u y := e ▸ h

theorem _root_.Membership.mem.of_eq' {x y : List ℕ} {r : RE} (h : x ∈ r.matches') (e : x = y) :
    y ∈ r.matches' := e ▸ h

theorem flatMap_split {α β : Type*} (l : List α) (f : α → List β) (t : ℕ) (ht : t < l.length) :
    l.flatMap f = (l.take t).flatMap f ++ (f l[t] ++ (l.drop (t + 1)).flatMap f) := by
  calc l.flatMap f = (l.take t ++ l.drop t).flatMap f := by rw [List.take_append_drop]
    _ = _ := by rw [List.drop_eq_getElem_cons ht, List.flatMap_append, List.flatMap_cons]

theorem wordOf_split (rows : List (List (Γ × List ℕ))) (t : ℕ) (ht : t < rows.length) :
    wordOf rows = (LS :: (rows.take t).flatMap (fun cs => rowW cs ++ [LH])) ++ rowW rows[t] ++
      (LH :: (rows.drop (t + 1)).flatMap (fun cs => rowW cs ++ [LH])) := by
  rw [wordOf, flatMap_split rows _ t ht]
  simp

theorem fac_row (rows : List (List (Γ × List ℕ))) (t : ℕ) (ht : t < rows.length) :
    Fac (wordOf rows) (rowW rows[t] ++ [LH]) := by
  refine ⟨LS :: (rows.take t).flatMap (fun cs => rowW cs ++ [LH]),
    (rows.drop (t + 1)).flatMap (fun cs => rowW cs ++ [LH]), ?_⟩
  rw [wordOf_split rows t ht]; simp

theorem fac_rows (rows : List (List (Γ × List ℕ))) (t : ℕ) (ht : t + 1 < rows.length) :
    Fac (wordOf rows) (rowW rows[t] ++ LH :: rowW rows[t + 1]) := by
  refine ⟨LS :: (rows.take t).flatMap (fun cs => rowW cs ++ [LH]),
    LH :: (rows.drop (t + 2)).flatMap (fun cs => rowW cs ++ [LH]), ?_⟩
  have e : (rows.drop (t + 1)).flatMap (fun cs => rowW cs ++ [LH]) =
      rowW rows[t + 1] ++ LH :: (rows.drop (t + 2)).flatMap (fun cs => rowW cs ++ [LH]) := by
    rw [List.drop_eq_getElem_cons ht, List.flatMap_cons]
    simp only [List.append_assoc, List.singleton_append]
  rw [wordOf_split rows t (by omega), e]; simp

theorem fac_sep_row (rows : List (List (Γ × List ℕ))) (t : ℕ) (ht : t < rows.length) :
    Fac (wordOf rows) ((if t = 0 then LS else LH) :: rowW rows[t]) := by
  rcases t with _ | t
  · refine ⟨[], LH :: (rows.drop 1).flatMap (fun cs => rowW cs ++ [LH]), ?_⟩
    rw [wordOf_split rows 0 ht]; simp
  · have := fac_rows rows t ht
    exact (Fac.right (x := rowW rows[t]) (this.of_eq (by simp)))

theorem rowW_split (cs : List (Γ × List ℕ)) (i : ℕ) (hi : i < cs.length) :
    rowW cs = rowW (cs.take i) ++ cellW cs[i] ++ rowW (cs.drop (i + 1)) := by
  rw [rowW, flatMap_split cs _ i hi]
  simp [rowW]

theorem letters_rowW {m : ℕ} {cs : List (Γ × List ℕ)}
    (h : ∀ c ∈ cs, c.2 ∈ (bitsPat anyP m).matches') :
    ∀ z ∈ rowW cs, z ∈ 0 :: 1 :: tileCodes (Γ := Γ) := by
  intro z hz
  simp only [rowW, List.mem_flatMap, cellW, List.mem_cons] at hz
  obtain ⟨c, hc, hz | hz⟩ := hz
  · subst hz; simp [mem_tileCodes]
  · have := bits_lt_two (h c hc) z hz
    simp only [List.mem_cons]; omega

theorem rep_getElem (b : Γ) (pre : List Γ) (c k a : ℕ) (ha : a < c + pre.length + k) :
    (List.replicate c b ++ pre ++ List.replicate k b)[a]'(by simp; omega) =
      if c ≤ a ∧ a < c + pre.length then pre.getD (a - c) b else b := by
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · rw [List.getElem_append]
    split_ifs with h3
    · simp at h3; omega
    · simp only [List.length_replicate]
      rw [List.getD_eq_getElem]
  · rw [List.getElem_append]
    split_ifs with h3
    · simp
    · simp at h1 h3; omega
  · simp at h1 h2; omega
  · simp

theorem init_tiles {m : ℕ} (hm : 2 ≤ m) {b : Γ} {pre : List Γ} (hpre : pre ≠ [])
    {cs : List (Γ × List ℕ)} (hi : InitShape m b pre cs) (hlen : cs.length = 2 ^ m)
    (haddr : ∀ i (h : i < cs.length), cs[i].2 = addrW m i) :
    ∀ a (h : a < cs.length), cs[a].1 = initRow m b pre a := by
  obtain ⟨p0, ptl, rfl⟩ := List.exists_cons_of_ne_nil hpre
  obtain ⟨w₀, bl₁, wc, pm, bl₂, w₁, rfl, hb₁, hb₂, hpm, hwc⟩ := hi
  simp only [List.headD_cons, List.tail_cons] at hpm hlen haddr ⊢
  have hW := two_pow_eq (m := m) (by omega)
  have h2 := pow_two_sub_one_le hm
  -- position of the first letter of `pre`
  have hpos : 1 + bl₁.length = c0 m := by
    have hget : ((b, w₀) :: bl₁ ++ (p0, wc) :: pm ++ bl₂ ++ [(b, w₁)])[1 + bl₁.length]? =
        some (p0, wc) := by
      rw [show 1 + bl₁.length = bl₁.length + 1 by omega]
      simp [List.getElem?_append_right]
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hget
    have h := haddr _ hlt
    rw [heq, c0_eq (by omega) hwc] at h
    have hc0 : c0 m < 2 ^ m := by simp only [c0]; omega
    exact (addrW_injective hc0 (by simp at hlen ⊢; omega) h).symm
  have hmap : ((b, w₀) :: bl₁ ++ (p0, wc) :: pm ++ bl₂ ++ [(b, w₁)]).map Prod.fst =
      List.replicate (c0 m) b ++ (p0 :: ptl) ++ List.replicate (bl₂.length + 1) b := by
    have e1 : bl₁.map Prod.fst = List.replicate bl₁.length b :=
      List.eq_replicate_iff.2 ⟨by simp, fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact hb₁ c hc⟩
    have e2 : bl₂.map Prod.fst = List.replicate bl₂.length b :=
      List.eq_replicate_iff.2 ⟨by simp, fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact hb₂ c hc⟩
    rw [← hpos]
    simp only [List.cons_append, List.map_cons, List.map_append, e1, e2, hpm, List.map_nil,
      List.append_assoc]
    rw [List.replicate_succ', show 1 + bl₁.length = bl₁.length + 1 by omega, List.replicate_succ]
    simp
  intro a ha
  have h1 := congrArg (fun l => l[a]?) hmap
  simp only [List.getElem?_map] at h1
  rw [List.getElem?_eq_getElem ha] at h1
  have hlen' : a < c0 m + (ptl.length + 1) + (bl₂.length + 1) := by
    have := congrArg List.length hmap
    have ha' := ha
    simp only [List.length_map, List.length_append, List.length_replicate, List.length_cons,
      List.length_singleton, List.length_nil] at this ha'
    omega
  rw [List.getElem?_eq_getElem (by simp; omega)] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [h1, rep_getElem b (p0 :: ptl) _ _ a hlen', initRow]

theorem mem_errH {S : Sys Γ} {m : ℕ} {σ τ : Γ} (h : ¬ S.H σ τ) {w : List ℕ}
    (hw : w ∈ (bitsPat anyP m).matches') : code σ :: (w ++ [code τ]) ∈ (errH S m).matches' := by
  rw [errH, mem_alt]
  refine ⟨_, List.mem_map.2 ⟨(σ, τ), mem_pairs.2 h, rfl⟩, ?_⟩
  rw [show code σ :: (w ++ [code τ]) = [[code σ], w, [code τ]].flatten by simp]
  exact mem_cat_of_forall₂ (List.Forall₂.cons ((mem_char _ _).2 rfl)
    (List.Forall₂.cons hw (List.Forall₂.cons ((mem_char _ _).2 rfl) List.Forall₂.nil)))

theorem mem_errEL {S : Sys Γ} {σ : Γ} (h : ¬ S.EL σ) {c : ℕ} (hc : c = LH ∨ c = LS) :
    [c, code σ] ∈ (errEL S).matches' := by
  classical
  rw [errEL, mem_alt]
  refine ⟨_, List.mem_map.2 ⟨σ, by simp [mem_tiles, h], rfl⟩, ?_⟩
  rw [show [c, code σ] = [[c], [code σ]].flatten by simp]
  exact mem_cat_of_forall₂ (List.Forall₂.cons ((mem_cls _ _).2 ⟨c, by rcases hc with rfl | rfl <;>
    simp, rfl⟩) (List.Forall₂.cons ((mem_char _ _).2 rfl) List.Forall₂.nil))

theorem mem_errER {S : Sys Γ} {m : ℕ} {σ : Γ} (h : ¬ S.ER σ) {w : List ℕ}
    (hw : w ∈ (bitsPat anyP m).matches') : code σ :: (w ++ [LH]) ∈ (errER S m).matches' := by
  classical
  rw [errER, mem_alt]
  refine ⟨_, List.mem_map.2 ⟨σ, by simp [mem_tiles, h], rfl⟩, ?_⟩
  rw [show code σ :: (w ++ [LH]) = [[code σ], w, [LH]].flatten by simp]
  exact mem_cat_of_forall₂ (List.Forall₂.cons ((mem_char _ _).2 rfl)
    (List.Forall₂.cons hw (List.Forall₂.cons ((mem_char _ _).2 rfl) List.Forall₂.nil)))

theorem mem_errG0 {S : Sys Γ} {m : ℕ} {σ τ : Γ} (h : ¬ S.V σ τ) {w n₁ n₂ w' : List ℕ}
    (hw : w ∈ (bitsPat anyP m).matches') (hn₁ : ∀ z ∈ n₁, z ∈ 0 :: 1 :: tileCodes (Γ := Γ))
    (hn₂ : ∀ z ∈ n₂, z ∈ 0 :: 1 :: tileCodes (Γ := Γ)) (hw' : w' ∈ (bitsPat anyP m).matches') :
    code σ :: (w ++ n₁ ++ LH :: (n₂ ++ code τ :: w')) ∈ (errG0 S m).matches' := by
  rw [errG0, mem_alt]
  refine ⟨_, List.mem_map.2 ⟨(σ, τ), mem_pairs.2 h, rfl⟩, ?_⟩
  rw [show code σ :: (w ++ n₁ ++ LH :: (n₂ ++ code τ :: w')) =
    [[code σ], w, n₁, [LH], n₂, [code τ], w'].flatten by simp]
  apply mem_cat_of_forall₂
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  exact ⟨(mem_char _ _).2 rfl, hw, by rw [nonSep, mem_star_cls]; exact hn₁, (mem_char _ _).2 rfl,
    by rw [nonSep, mem_star_cls]; exact hn₂, (mem_char _ _).2 rfl, hw'⟩

theorem mem_errG {m l : ℕ} (v : Bool) {σ τ : Γ} {w mid w' : List ℕ}
    (hw : w ∈ (bitsPat (singleP l v) m).matches')
    (hmid : ∀ z ∈ mid, z ∈ 0 :: 1 :: LH :: tileCodes (Γ := Γ))
    (hw' : w' ∈ (bitsPat (singleP l v) m).matches') :
    code σ :: (w ++ mid ++ code τ :: w') ∈ (errG (Γ := Γ) m l).matches' := by
  rw [errG, mem_alt]
  refine ⟨_, List.mem_map.2 ⟨v, by cases v <;> simp, rfl⟩, ?_⟩
  rw [show code σ :: (w ++ mid ++ code τ :: w') = [[code σ], w, mid, [code τ], w'].flatten by simp]
  apply mem_cat_of_forall₂
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  exact ⟨tile_mem_anyTile σ, hw, by rw [anyL, mem_star_cls]; exact hmid, tile_mem_anyTile τ, hw'⟩

theorem addrW_single {m a l : ℕ} : addrW m a ∈ (bitsPat (singleP l (a.testBit l)) m).matches' :=
  addrW_mem (fun i _ => by
    simp only [singleP, allowed]
    split_ifs with h
    · subst h; simp
    · cases a.testBit i <;> simp [bitL])

theorem tiles_of_word {S : Sys Γ} {m : ℕ} {b : Γ} {pre : List Γ} (hm : 2 ≤ m) (hpre : pre ≠ [])
    {u : List ℕ} (hu : u ∈ (Kre S m b pre).matches')
    (hF : ∀ x, Fac u x → x ∉ (errF S m).matches')
    (hG : ∀ x, Fac u x → x ∈ (errG0 S m).matches' →
      (∀ l < m, x ∈ (errG (Γ := Γ) m l).matches') → False) :
    Tiles S m b pre := by
  obtain ⟨rows, rfl, hlen2, hshape, hinit, σ, w, rest, hlast, hacc⟩ := parse_K hu
  have hbits : ∀ t (ht : t < rows.length), ∀ c ∈ rows[t], c.2 ∈ (bitsPat anyP m).matches' := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hshape _ (List.getElem_mem ht)
    exact h
  -- facts about each row
  have hrow : ∀ t (ht : t < rows.length), rows[t].length = 2 ^ m ∧
      ∀ i (h : i < rows[t].length), rows[t][i].2 = addrW m i := by
    intro t ht
    apply row_addr (hshape _ (List.getElem_mem _))
    intro A B c₁ c₂ hcs
    have hfac : Fac (wordOf rows) (cellW c₁ ++ cellW c₂) := by
      obtain ⟨v₁, v₂, hv⟩ := fac_row rows t ht
      rw [hcs] at hv
      exact ⟨v₁ ++ rowW A, rowW B ++ [LH] ++ v₂, by rw [hv]; simp [rowW]⟩
    refine ⟨fun h => hF _ (Fac.left (y := c₂.2) (hfac.of_eq (by simp [cellW])))
        (mem_errF_of (by simp) h),
      fun h => hF _ (hfac.of_eq (by simp [cellW])) (mem_errF_of (by simp) h),
      fun h => hF _ (hfac.of_eq (by simp [cellW])) (mem_errF_of (by simp) h)⟩
  have hfac2 : ∀ t (ht : t < rows.length) a (ha : a + 1 < rows[t].length),
      Fac (wordOf rows) (cellW rows[t][a] ++ cellW rows[t][a + 1]) := by
    intro t ht a ha
    obtain ⟨v₁, v₂, hv⟩ := fac_row rows t ht
    have hcs : rows[t] = rows[t].take a ++ rows[t][a] :: rows[t][a + 1] :: rows[t].drop (a + 2) := by
      conv_lhs => rw [← List.take_append_drop a rows[t]]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rw [hcs] at hv
    exact ⟨v₁ ++ rowW (rows[t].take a), rowW (rows[t].drop (a + 2)) ++ [LH] ++ v₂,
      by rw [hv]; simp only [rowW, List.flatMap_append, List.flatMap_cons, List.append_assoc]⟩
  let r : ℕ → ℕ → Γ := fun t a => ((rows.getD t []).getD a (b, [])).1
  have hr : ∀ t (ht : t < rows.length) a (ha : a < rows[t].length), r t a = rows[t][a].1 := by
    intro t ht a ha
    simp [r, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ha]
  refine ⟨rows.length - 1, by omega, r, ?_, ?_, ?_, ?_, ?_⟩
  · -- initial row
    intro a ha
    have h0 : rows.headD [] = rows[0] := by
      cases rows with
      | nil => simp at hlen2
      | cons x xs => rfl
    rw [h0] at hinit
    obtain ⟨hl, hadd⟩ := hrow 0 (by omega)
    rw [hr 0 (by omega) a (by omega)]
    exact init_tiles hm hpre hinit hl hadd a (by omega)
  · -- horizontal
    intro t ht a ha
    obtain ⟨hl, hadd⟩ := hrow t (by omega)
    rw [hr t (by omega) a (by omega), hr t (by omega) (a + 1) (by omega)]
    by_contra hn
    have hf := hfac2 t (by omega) a (by omega)
    have hf' : Fac (wordOf rows) (code rows[t][a].1 :: (rows[t][a].2 ++ [code rows[t][a + 1].1])) :=
      Fac.left (y := (rows[t][a + 1]).2) (hf.of_eq (by simp [cellW]))
    exact hF _ hf' (mem_errF_of (by simp) (mem_errH hn (hbits t (by omega) _ (List.getElem_mem _))))
  · -- borders
    intro t ht
    obtain ⟨hl, hadd⟩ := hrow t (by omega)
    have hW : 0 < 2 ^ m := by positivity
    constructor
    · rw [hr t (by omega) 0 (by omega)]
      by_contra hn
      have hf := fac_sep_row rows t (by omega)
      rw [rowW_split _ 0 (by omega)] at hf
      have hf' : Fac (wordOf rows) ([if t = 0 then LS else LH, code rows[t][0].1]) :=
        Fac.left (y := rows[t][0].2 ++ rowW (rows[t].drop 1)) (hf.of_eq (by simp [cellW, rowW]))
      exact hF _ hf' (mem_errF_of (by simp) (mem_errEL hn (by split_ifs <;> simp)))
    · rw [hr t (by omega) (2 ^ m - 1) (by omega)]
      by_contra hn
      have hf := fac_row rows t (by omega)
      rw [rowW_split _ (2 ^ m - 1) (by omega)] at hf
      have hdrop : rows[t].drop (2 ^ m - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop] at hf
      have hf' : Fac (wordOf rows) (code rows[t][2 ^ m - 1].1 :: (rows[t][2 ^ m - 1].2 ++ [LH])) :=
        Fac.right (x := rowW (rows[t].take (2 ^ m - 1))) (hf.of_eq (by simp [cellW, rowW]))
      exact hF _ hf' (mem_errF_of (by simp)
        (mem_errER hn (hbits t (by omega) _ (List.getElem_mem _))))
  · -- vertical
    intro t ht a ha
    obtain ⟨hl, hadd⟩ := hrow t (by omega)
    obtain ⟨hl', hadd'⟩ := hrow (t + 1) (by omega)
    rw [hr t (by omega) a (by omega), hr (t + 1) (by omega) a (by omega)]
    by_contra hn
    have hf := fac_rows rows t (by omega)
    rw [rowW_split rows[t] a (by omega), rowW_split rows[t + 1] a (by omega)] at hf
    have hw1 := hadd a (by omega)
    have hw2 := hadd' a (by omega)
    have hB : ∀ c ∈ rows[t].drop (a + 1), c.2 ∈ (bitsPat anyP m).matches' :=
      fun c hc => hbits t (by omega) c (List.mem_of_mem_drop hc)
    have hA' : ∀ c ∈ rows[t + 1].take a, c.2 ∈ (bitsPat anyP m).matches' :=
      fun c hc => hbits (t + 1) (by omega) c (List.mem_of_mem_take hc)
    generalize rows[t][a] = c₁ at hf hn hw1
    generalize rows[t + 1][a] = c₂ at hf hn hw2
    generalize rows[t].drop (a + 1) = B at hf hB
    generalize rows[t + 1].take a = A' at hf hA'
    generalize rowW (rows[t].take a) = P at hf
    generalize rowW (rows[t + 1].drop (a + 1)) = Q at hf
    obtain ⟨σ, w⟩ := c₁
    obtain ⟨τ, w'⟩ := c₂
    simp only at hn hw1 hw2
    subst hw1 hw2
    have hf' : Fac (wordOf rows) (code σ :: (addrW m a ++ (rowW B ++ LH :: rowW A') ++
        code τ :: addrW m a)) := by
      have h1 : Fac (wordOf rows) (cellW (σ, addrW m a) ++ rowW B ++
          LH :: (rowW A' ++ cellW (τ, addrW m a)) ++ Q) :=
        Fac.right (x := P) (hf.of_eq (by simp))
      exact Fac.left (y := Q) (h1.of_eq (by simp [cellW]))
    apply hG _ hf'
    · have := mem_errG0 (S := S) hn (addrW_any m a) (letters_rowW hB) (letters_rowW hA')
        (addrW_any m a)
      exact this.of_eq' (by simp)
    · intro l _
      refine mem_errG (a.testBit l) addrW_single ?_ addrW_single
      intro z hz
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | hz | hz
      · have := letters_rowW hB z hz
        simp only [List.mem_cons] at this ⊢; tauto
      · simp [hz]
      · have := letters_rowW hA' z hz
        simp only [List.mem_cons] at this ⊢; tauto
  · -- acceptance
    have hT : rows[rows.length - 1]? = some ((σ, w) :: rest) := by
      rw [← hlast, List.getLast?_eq_getElem?]
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hT
    have : r (rows.length - 1) 0 = σ := by
      simp [r, List.getElem?_eq_getElem hlt, heq]
    rw [this]; exact hacc

/-- **Corridor tilings and the common-factor problem.** -/
theorem cf_iff {S : Sys Γ} {m : ℕ} {b : Γ} {pre : List Γ} (hm : 2 ≤ m) (hpre : pre ≠ [])
    (hlen : pre.length + 2 ≤ 2 ^ (m - 1)) :
    ProofCRPQ.CF (Kre S m b pre) (Lres S m) ↔ ¬ Tiles S m b pre := by
  constructor
  · intro hcf ht
    exact not_cf_of_tiles hm hpre hlen ht hcf
  · intro hnt u hu
    by_contra hno
    apply hnt
    refine tiles_of_word hm hpre hu ?_ ?_
    · rintro x ⟨v₁, v₂, hv⟩ hx
      apply hno
      refine ⟨v₁, x, v₂, hv, fun L hL => ?_⟩
      simp only [Lres, List.mem_cons, List.mem_map] at hL
      rcases hL with rfl | ⟨l, -, rfl⟩
      · exact (mem_plus _ _ _).2 (Or.inr hx)
      · exact (mem_plus _ _ _).2 (Or.inr hx)
    · rintro x ⟨v₁, v₂, hv⟩ hx0 hxl
      apply hno
      refine ⟨v₁, x, v₂, hv, fun L hL => ?_⟩
      simp only [Lres, List.mem_cons, List.mem_map, List.mem_range] at hL
      rcases hL with rfl | ⟨l, hl, rfl⟩
      · exact (mem_plus _ _ _).2 (Or.inl hx0)
      · exact (mem_plus _ _ _).2 (Or.inl (hxl l hl))

end ProofTiling
