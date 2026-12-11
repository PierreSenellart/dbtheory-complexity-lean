import Proof.Els
import Proof.Path

/-!
# Words of `K₀`: rows of cells

A cell is an address (a boolean per element) and a tile; it is written as the bits
of its address in the ambient order, then the tile. A word of `K₀` is
`▷ R₀ $ R₁ $ … $ R_h ◁` with nonempty rows of cells; the `K` automaton accepts
exactly `# K₀ #`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- Cells: an address and a tile. -/
abbrev Cell (A : Type) := (A → Bool) × A

variable (A) in
/-- The separator letter. -/
noncomputable def sepL : LTag × A := (.sep, amin A)
variable (A) in
noncomputable def begL : LTag × A := (.beg, amin A)
variable (A) in
noncomputable def finL : LTag × A := (.fin, amin A)
variable (A) in
noncomputable def hashL : LTag × A := (.hash, amin A)

/-- The bits of an address. -/
noncomputable def bitsW (b : A → Bool) : List (LTag × A) := (els A).map fun a => (.bit (b a), a)

/-- A cell. -/
noncomputable def cellW (c : Cell A) : List (LTag × A) := bitsW c.1 ++ [(.tile, c.2)]

/-- A row. -/
noncomputable def rowW (r : List (Cell A)) : List (LTag × A) := r.flatMap cellW

/-- Rows, separated. -/
noncomputable def joinR : List (List (Cell A)) → List (LTag × A)
  | [] => []
  | [r] => rowW r
  | r :: r' :: rs => rowW r ++ sepL A :: joinR (r' :: rs)

/-- The word of a list of rows. -/
noncomputable def enc (rows : List (List (Cell A))) : List (LTag × A) :=
  begL A :: (joinR rows ++ [finL A])

/-- A well-formed cell: its bits are at digits, and its tile is a tile. -/
def CellOk (c : Cell A) : Prop := (∀ a, c.1 a = true → WTDig a) ∧ WTTile c.2

/-- Well-formed rows. -/
def RowsOk (rows : List (List (Cell A))) : Prop :=
  rows ≠ [] ∧ ∀ r ∈ rows, r ≠ [] ∧ ∀ c ∈ r, CellOk c

variable (A) in
/-- The language `K₀`. -/
def K0 : Set (List (LTag × A)) :=
  {v | NPath (nfa A .K (amin A)) (.qI, amin A) v (.qF, amin A)}

theorem mkStep {κ : Kind} {j : A} {q : STag × A} {l : LTag × A} {r : STag × A} (n : Rule)
    (h1 : n.applies κ = true) (h2 : n.tags = (q.1, l.1, r.1)) (hq : OkS q) (hl : OkL l)
    (hr : OkS r) (hs : n.sem j q.2 l.2 r.2) : r ∈ (nfa A κ j).step q l :=
  ⟨n, h1, h2, hq, hl, hr, hs⟩

theorem okS_amin (T : STag) : OkS (T, amin A) := Or.inr rfl
theorem okL_amin (T : LTag) : OkL (T, amin A) := Or.inr rfl

theorem length_bitsW (b : A → Bool) : (bitsW b).length = (els A).length := by simp [bitsW]

/-! ### Inversion of the steps of the `K` automaton -/

section Inv

variable {j : A}

theorem K_step_qB {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.qB, a) l) :
    ∃ b, l = (.bit b, a) ∧ (b = true → Dg a) ∧
      ((∃ a', r = (.qB, a') ∧ ANext a a') ∨ (r = (.qT, amin A) ∧ a = amax A)) := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags
  all_goals (obtain ⟨rfl, rfl⟩ := htags; simp only [Rule.sem] at hs; simp only [OkS, STag.coord] at hr)
  · obtain ⟨rfl, h2, h3⟩ := hs; exact ⟨_, rfl, h3, Or.inl ⟨_, rfl, h2⟩⟩
  · obtain ⟨rfl, h2, h3⟩ := hs; simp at hr; exact ⟨_, rfl, h3, Or.inr ⟨by rw [hr], h2⟩⟩

theorem K_step_qT {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.qT, a) l) :
    ∃ t, l = (.tile, t) ∧ WTTile t ∧ (r = (.qB, amin A) ∨ r = (.qE, amin A)) := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags
  all_goals (obtain ⟨rfl, rfl⟩ := htags; simp only [Rule.sem] at hs; simp only [OkS, STag.coord] at hr)
  · obtain ⟨h1, rfl⟩ := hs; exact ⟨_, rfl, h1, Or.inl rfl⟩
  · simp at hr; exact ⟨_, rfl, hs, Or.inr (by rw [hr])⟩

theorem K_step_qE {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.qE, a) l) :
    (l = sepL A ∧ r = (.qB, amin A)) ∨ (l = finL A ∧ r = (.qF, amin A)) := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags
  all_goals obtain ⟨rfl, rfl⟩ := htags
  all_goals simp only [OkS, STag.coord, OkL, LTag.coord, Bool.false_eq_true, false_or] at hr hl
  · left; simp only [Rule.sem] at hs; subst hs hl; exact ⟨rfl, rfl⟩
  · right; subst hr hl; exact ⟨rfl, rfl⟩

theorem K_step_qI {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.qI, a) l) : l = begL A ∧ r = (.qB, amin A) := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags
  obtain ⟨rfl, rfl⟩ := htags
  simp only [OkL, LTag.coord, Bool.false_eq_true, false_or] at hl
  simp only [Rule.sem] at hs
  subst hs hl; exact ⟨rfl, rfl⟩

theorem K_step_qF {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.qF, a) l) : l = hashL A ∧ r = (.kF, amin A) := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags
  obtain ⟨rfl, rfl⟩ := htags
  simp only [OkS, STag.coord, OkL, LTag.coord, Bool.false_eq_true, false_or] at hr hl
  subst hr hl; exact ⟨rfl, rfl⟩

theorem K_step_kS {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.kS, a) l) : l = hashL A ∧ r = (.qI, amin A) := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags
  obtain ⟨rfl, rfl⟩ := htags
  simp only [OkS, STag.coord, OkL, LTag.coord, Bool.false_eq_true, false_or] at hr hl
  subst hr hl; exact ⟨rfl, rfl⟩

theorem K_step_kF {a : A} {l : LTag × A} {r : STag × A}
    (h : r ∈ (nfa A .K j).step (.kF, a) l) : False := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and] at happ htags

theorem K_step_to_kF {q : STag × A} {l : LTag × A} {a : A}
    (h : (.kF, a) ∈ (nfa A .K j).step q l) : q = (.qF, amin A) ∧ l = hashL A := by
  obtain ⟨n, happ, htags, hq, hl, hr, hs⟩ := h
  obtain ⟨q1, q2⟩ := q
  obtain ⟨l1, l2⟩ := l
  cases n <;> simp only [Rule.applies, Rule.isK, Rule.tags, Prod.mk.injEq, reduceCtorEq,
    false_and, Bool.false_eq_true, true_and, and_false] at happ htags
  obtain ⟨rfl, rfl, -⟩ := htags
  simp only [OkS, STag.coord, OkL, LTag.coord, Bool.false_eq_true, false_or] at hq hl
  subst hq hl; exact ⟨rfl, rfl⟩

end Inv

/-! ### Building runs -/

section Build

theorem bits_path (b : A → Bool) (hb : ∀ a, b a = true → WTDig a) :
    ∀ i (hi : i < (els A).length), NPath (nfa A .K (amin A)) (.qB, (els A)[i])
      (((els A).drop i).map fun a => (.bit (b a), a)) (.qT, amin A) := by
  intro i hi
  induction h : (els A).length - i generalizing i with
  | zero => omega
  | succ m ih =>
    rw [List.drop_eq_getElem_cons hi, List.map_cons]
    by_cases hlast : i + 1 < (els A).length
    · refine .cons ?_ (ih (i + 1) hlast (by omega))
      exact mkStep (.kbit _) rfl rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        ⟨rfl, aNext_els i hlast, hb _⟩
    · have hi' : i = (els A).length - 1 := by omega
      have hdrop : (els A).drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, List.map_nil]
      refine .cons ?_ (.nil _)
      refine mkStep (.kbitL _) rfl rfl (Or.inl rfl) (Or.inl rfl) (okS_amin _)
        ⟨rfl, ?_, hb _⟩
      simp only [hi']; exact els_last

theorem bitsW_path (b : A → Bool) (hb : ∀ a, b a = true → WTDig a) :
    NPath (nfa A .K (amin A)) (.qB, amin A) (bitsW b) (.qT, amin A) := by
  have := bits_path b hb 0 els_pos
  rwa [List.drop_zero, els_zero] at this

theorem cell_path {c : Cell A} (hc : CellOk c) {T : STag} (hT : T = .qB ∨ T = .qE) :
    NPath (nfa A .K (amin A)) (.qB, amin A) (cellW c) (T, amin A) := by
  refine (bitsW_path c.1 hc.1).snoc ?_
  rcases hT with rfl | rfl
  · exact mkStep .ktile rfl rfl (okS_amin _) (Or.inl rfl) (okS_amin _) ⟨hc.2, rfl⟩
  · exact mkStep .ktileE rfl rfl (okS_amin _) (Or.inl rfl) (okS_amin _) hc.2

theorem row_path {r : List (Cell A)} (hr : r ≠ []) (hc : ∀ c ∈ r, CellOk c) :
    NPath (nfa A .K (amin A)) (.qB, amin A) (rowW r) (.qE, amin A) := by
  induction r with
  | nil => exact absurd rfl hr
  | cons c r ih =>
    rw [rowW, List.flatMap_cons]
    by_cases hr' : r = []
    · subst hr'; simp only [List.flatMap_nil, List.append_nil]
      exact cell_path (hc c (by simp)) (Or.inr rfl)
    · exact (cell_path (hc c (by simp)) (Or.inl rfl)).append
        (ih hr' fun c' h => hc c' (by simp [h]))

theorem rows_path {rows : List (List (Cell A))} (h : RowsOk rows) :
    NPath (nfa A .K (amin A)) (.qB, amin A) (joinR rows ++ [finL A]) (.qF, amin A) := by
  obtain ⟨hne, hall⟩ := h
  induction rows with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
    rcases rs with _ | ⟨r', rs⟩
    · simp only [joinR]
      exact (row_path (hall r (by simp)).1 (hall r (by simp)).2).snoc
        (mkStep .kfin rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial)
    · simp only [joinR, List.append_assoc, List.cons_append]
      refine (row_path (hall r (by simp)).1 (hall r (by simp)).2).append
        (NPath.cons (r := (.qB, amin A)) ?_ ?_)
      · exact mkStep .ksep rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) rfl
      · exact ih (by simp) fun r'' h => hall r'' (by simp_all)

theorem enc_mem_K0 {rows : List (List (Cell A))} (h : RowsOk rows) : enc rows ∈ K0 A :=
  .cons (mkStep .kbeg rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) rfl) (rows_path h)

end Build

/-! ### Parsing runs -/

section Parse

theorem bits_parse : ∀ i (hi : i < (els A).length) (w : List (LTag × A)),
    NPath (nfa A .K (amin A)) (.qB, (els A)[i]) w (.qF, amin A) →
    ∃ bs : List Bool, bs.length = (els A).length - i ∧ ∃ t w',
      w = (List.zipWith (fun b a => (LTag.bit b, a)) bs ((els A).drop i)) ++ (.tile, t) :: w' ∧
      (∀ k (hk : k < bs.length) (hk' : i + k < (els A).length), bs[k] = true →
        WTDig ((els A)[i + k])) ∧
      WTTile t ∧ (NPath (nfa A .K (amin A)) (.qB, amin A) w' (.qF, amin A) ∨
        NPath (nfa A .K (amin A)) (.qE, amin A) w' (.qF, amin A)) := by
  intro i hi
  induction h : (els A).length - i generalizing i with
  | zero => omega
  | succ m ih =>
    intro w hw
    cases hw with
    | cons hstep hrest =>
      obtain ⟨b, rfl, hb, hnext⟩ := K_step_qB hstep
      rcases hnext with ⟨a', rfl, hna⟩ | ⟨rfl, hmax⟩
      · rw [aNext_iff, idx_els] at hna
        have hi1 : i + 1 < (els A).length := by rw [← hna]; exact idx_lt a'
        have ea : a' = (els A)[i + 1] := by rw [← els_idx a']; simp only [hna]
        subst ea
        obtain ⟨bs, hlen, t, w', rfl, hbs, ht, hcont⟩ := ih (i + 1) hi1 (by omega) _ hrest
        refine ⟨b :: bs, by simp; omega, t, w', ?_, ?_, ht, hcont⟩
        · rw [List.drop_eq_getElem_cons hi]; rfl
        · intro k hk hk' hbk
          rcases k with _ | k
          · exact hb hbk
          · have := hbs k (by simp at hk; omega) (by omega) hbk
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · cases hrest with
        | @cons _ r' _ _ w'' hstep' hrest' =>
          obtain ⟨t, rfl, ht, hr⟩ := K_step_qT hstep'
          have hi' : i = (els A).length - 1 := by
            rw [eq_amax_iff, idx_els] at hmax; exact hmax
          refine ⟨[b], by simp; omega, t, w'', ?_, ?_, ht, ?_⟩
          · rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]; rfl
          · intro k hk _ hbk
            simp at hk; subst hk; exact hb hbk
          · rcases hr with rfl | rfl
            · exact Or.inl hrest'
            · exact Or.inr hrest'

/-- The address of a list of bits. -/
noncomputable def ofBits (bs : List Bool) : A → Bool := fun a => bs.getD (idx a) false

theorem bitsW_ofBits {bs : List Bool} (h : bs.length = (els A).length) :
    bitsW (ofBits bs) = List.zipWith (fun b a => (LTag.bit b, a)) bs (els A) := by
  apply List.ext_getElem
  · simp [bitsW, h]
  · intro k h1 h2
    simp only [bitsW, List.getElem_map, List.getElem_zipWith, ofBits, idx_els]
    rw [List.getD_eq_getElem _ _ (by simp [bitsW] at h1; omega)]

theorem cell_parse {w : List (LTag × A)}
    (hw : NPath (nfa A .K (amin A)) (.qB, amin A) w (.qF, amin A)) :
    ∃ c w', CellOk c ∧ w = cellW c ++ w' ∧
      (NPath (nfa A .K (amin A)) (.qB, amin A) w' (.qF, amin A) ∨
        NPath (nfa A .K (amin A)) (.qE, amin A) w' (.qF, amin A)) := by
  have hw' : NPath (nfa A .K (amin A)) (.qB, (els A)[0]'els_pos) w (.qF, amin A) := by
    rw [els_zero]; exact hw
  obtain ⟨bs, hlen, t, w', rfl, hbs, ht, hcont⟩ := bits_parse 0 els_pos w hw'
  rw [Nat.sub_zero] at hlen
  refine ⟨(ofBits bs, t), w', ⟨fun a ha => ?_, ht⟩, ?_, hcont⟩
  · simp only [ofBits] at ha
    have hk : idx a < bs.length := by rw [hlen]; exact idx_lt a
    rw [List.getD_eq_getElem _ _ hk] at ha
    have := hbs _ hk (by simpa using idx_lt a) ha
    simpa using this
  · rw [cellW, bitsW_ofBits hlen, List.drop_zero, List.append_assoc]; rfl

theorem E_parse {w : List (LTag × A)}
    (hw : NPath (nfa A .K (amin A)) (.qE, amin A) w (.qF, amin A)) :
    w = [finL A] ∨ ∃ w', w = sepL A :: w' ∧
      NPath (nfa A .K (amin A)) (.qB, amin A) w' (.qF, amin A) := by
  cases hw with
  | cons hstep hrest =>
    rcases K_step_qE hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨_, rfl, hrest⟩
    · cases hrest with
      | nil => exact Or.inl rfl
      | cons h' h'' =>
        obtain ⟨-, rfl⟩ := K_step_qF h'
        cases h'' with
        | cons h3 _ => exact (K_step_kF h3).elim

theorem cellW_ne_nil (c : Cell A) : cellW c ≠ [] := by simp [cellW]

theorem joinR_cons_cell (c : Cell A) (r : List (Cell A)) (rs : List (List (Cell A))) :
    joinR ((c :: r) :: rs) = cellW c ++ joinR (r :: rs) := by
  rcases rs with _ | ⟨r', rs⟩
  · simp [joinR, rowW]
  · simp [joinR, rowW]

theorem rows_parse : ∀ (w : List (LTag × A)),
    NPath (nfa A .K (amin A)) (.qB, amin A) w (.qF, amin A) →
    ∃ rows, RowsOk rows ∧ w = joinR rows ++ [finL A] := by
  intro w
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    intro hw
    obtain ⟨c, w', hc, rfl, hcont⟩ := cell_parse hw
    have hlen : w'.length < (cellW c ++ w').length := by
      simp only [List.length_append]; have := List.length_pos_iff.2 (cellW_ne_nil c); omega
    rcases hcont with hB | hE
    · obtain ⟨rows, ⟨hne, hall⟩, rfl⟩ := ih _ (h ▸ hlen) w' rfl hB
      rcases rows with _ | ⟨r, rs⟩
      · exact absurd rfl hne
      refine ⟨(c :: r) :: rs, ⟨by simp, ?_⟩, ?_⟩
      · intro r' hr'
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · refine ⟨by simp, fun c' hc' => ?_⟩
          simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · exact hc
          · exact (hall r (by simp)).2 c' hc'
        · exact hall r' (by simp [hr'])
      · rw [joinR_cons_cell, List.append_assoc]
    · rcases E_parse hE with rfl | ⟨w'', rfl, hB⟩
      · exact ⟨[ [c] ], ⟨by simp, fun r hr => by simp at hr; subst hr; exact ⟨by simp, fun c' hc' => by simp at hc'; exact hc' ▸ hc⟩⟩, by simp [joinR, rowW]⟩
      · have hlen' : w''.length < (cellW c ++ sepL A :: w'').length := by
          simp only [List.length_append, List.length_cons]; omega
        obtain ⟨rows, ⟨hne, hall⟩, rfl⟩ := ih _ (h ▸ hlen') w'' rfl hB
        rcases rows with _ | ⟨r, rs⟩
        · exact absurd rfl hne
        refine ⟨[c] :: r :: rs, ⟨by simp, ?_⟩, ?_⟩
        · intro r' hr'
          simp only [List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · exact ⟨by simp, fun c' hc' => by simp at hc'; exact hc' ▸ hc⟩
          · exact hall r' (by simpa using hr')
        · simp [joinR, rowW]

/-- **The words of `K₀` are the encodings of rows of cells.** -/
theorem mem_K0_iff {v : List (LTag × A)} : v ∈ K0 A ↔ ∃ rows, RowsOk rows ∧ v = enc rows := by
  constructor
  · intro hv
    cases hv with
    | cons hstep hrest =>
      obtain ⟨rfl, rfl⟩ := K_step_qI hstep
      obtain ⟨rows, hok, rfl⟩ := rows_parse _ hrest
      exact ⟨rows, hok, rfl⟩
  · rintro ⟨rows, hok, rfl⟩
    exact enc_mem_K0 hok

end Parse

end Proof
