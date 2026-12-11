import Proof.Parse

/-!
# Valid rows, and why a word without error has them

`Proof.ValidRows` collects the local conditions on the rows of an encoding: every cell
has a marked tile, every row's addresses go from the empty column to the full one by
increments, the edge, horizontal, bottom-row and vertical constraints hold, and the
last row has an accepting tile.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

/-- The address of a cell: its digits with bit `1`. -/
def addr (β : Cell A) : A → Prop := fun a => WTDig a ∧ (β a).1 = true

/-- **Valid rows.** -/
structure ValidRows (rows : List (List (Cell A))) : Prop where
  ne : rows ≠ []
  rne : ∀ r ∈ rows, r ≠ []
  mark : ∀ r ∈ rows, ∀ β ∈ r, (∃ a, (β a).2 = true) ∧ ∀ a, (β a).2 = true → WTTile a
  chain : ∀ r ∈ rows, IsChain (r.map addr)
  edgeL : ∀ r ∈ rows, ∀ β ∈ r, (∀ x, ¬addr β x) → ∀ a, (β a).2 = true → WTEdgeL a
  edgeR : ∀ r ∈ rows, ∀ β ∈ r, Full (addr β) → ∀ a, (β a).2 = true → WTEdgeR a
  horiz : ∀ r ∈ rows, ∀ c1 β β' c2, r = c1 ++ β :: β' :: c2 →
    ∀ t e, (β t).2 = true → (β' e).2 = true → WTHoriz t e
  first : ∀ r R, rows = r :: R → ∀ β ∈ r, ¬FirstBad β
  acc : ∀ R r, rows = R ++ [r] → ∃ β ∈ r, ∃ a, (β a).2 = true ∧ WTAcc a
  vert : ∀ R1 r r' R2, rows = R1 ++ r :: r' :: R2 → ∀ β ∈ r, ∀ β' ∈ r', addr β = addr β' →
    ∀ t e, (β t).2 = true → (β' e).2 = true → WTVert t e

/-- No prefix of the encoding is an error. -/
def NoE (es : List A) (rows : List (List (Cell A))) : Prop :=
  ∀ x s, tl es rows = x ++ s → ¬ESem es x

/-- No factor of the encoding is a vertical error. -/
def NoV (es : List A) (rows : List (List (Cell A))) : Prop :=
  ∀ p β u' β' s, tl es rows = p ++ (.cel :: blkw es β ++ u' ++ .cel :: blkw es β') ++ s →
    u'.count .sep = 1 → .z1 ∉ u' → .z2 ∉ u' → (∀ j, WTDig j → (β' j).1 = (β j).1) →
    ∀ t e, (β t).2 = true → (β' e).2 = true → WTVert t e

section

variable {es : List A}

theorem split_cell (R1 : List (List (Cell A))) (c1 : List (Cell A)) (β : Cell A)
    (c2 : List (Cell A)) (R2 : List (List (Cell A))) :
    tl es (R1 ++ (c1 ++ β :: c2) :: R2) =
      (preW es R1 ++ rowW es c1) ++ (.cel :: blkw es β ++ rowW es c2 ++ postW es R2) := by
  rw [tl_split]; simp

theorem mem_split {rows : List (List (Cell A))} {r : List (Cell A)} (hr : r ∈ rows)
    {β : Cell A} (hβ : β ∈ r) :
    ∃ R1 c1 c2 R2, rows = R1 ++ (c1 ++ β :: c2) :: R2 ∧ r = c1 ++ β :: c2 := by
  obtain ⟨R1, R2, rfl⟩ := List.append_of_mem hr
  obtain ⟨c1, c2, rfl⟩ := List.append_of_mem hβ
  exact ⟨R1, c1, c2, R2, rfl, rfl⟩

theorem postW_head (R : List (List (Cell A))) :
    ∃ y rest, postW es R = y :: rest ∧ (y = .sep ∨ y = .stop) ∧ (y = .stop ↔ R = []) := by
  rcases R with _ | ⟨r, R⟩
  · exact ⟨.stop, [], rfl, Or.inr rfl, by simp⟩
  · exact ⟨.sep, _, postW_cons r R, Or.inl rfl, by simp⟩

theorem lastW_of_noAcc (r : List (Cell A)) (hr : r ≠ []) (h : ∀ β ∈ r, NoAcc β) :
    ∃ w', rowW es r ++ [.stop] = .cel :: w' ∧ LastW es w' := by
  induction r with
  | nil => exact absurd rfl hr
  | cons β r ih =>
    rcases r with _ | ⟨β', r'⟩
    · exact ⟨_, by simp, LastW.stop β (h β (by simp))⟩
    · obtain ⟨w', hw', hl⟩ := ih (by simp) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      refine ⟨blkw es β ++ .cel :: w', ?_, LastW.more β w' (h β (by simp)) hl⟩
      rw [rowW_cons]
      simp only [List.cons_append, List.append_assoc]
      rw [← hw']

theorem carry_iff (β : Cell A) (j : A) :
    Carry β j = true ↔ ∀ a, WTDig a → WLt j a → (β a).1 = true := by
  unfold Carry; simp only [decide_eq_true_eq]

theorem isIncr_of (β β' : Cell A) (h1 : ¬IncrBad β β') (h2 : ¬Full (addr β)) :
    IsIncr (addr β) (addr β') := by
  refine ⟨h2, fun j => ?_⟩
  have h1' : ∀ j, WTDig j → (β' j).1 = ((β j).1 ^^ Carry β j) := by
    intro j hj; by_contra h; exact h1 ⟨j, hj, h⟩
  have hcp : CarryP (addr β) j ↔ Carry β j = true := by
    rw [carry_iff]; simp only [CarryP, addr]
    exact ⟨fun h a ha hja => (h a ha hja).2, fun h a ha hja => ⟨ha, h a ha hja⟩⟩
  simp only [addr]
  rw [hcp]
  by_cases hd : WTDig j
  · rw [h1' j hd]
    cases (β j).1 <;> cases Carry β j <;> simp [hd]
  · simp [hd]

end

section Dec

variable [LinearOrder A] {es : List A} (hes : IsEs es) (hN : 0 < es.length)
  {rows : List (List (Cell A))} (hne : rows ≠ []) (hrne : ∀ r ∈ rows, r ≠ [])
  (hE : NoE es rows) (hV : NoV es rows)

include hes hN hne hrne hE hV

/-- **A word without error has valid rows.** -/
theorem valid_of_noErr : ValidRows rows := by
  -- an error in a cell, found after a prefix
  have cerr : ∀ R1 c1 β c2 R2, rows = R1 ++ (c1 ++ β :: c2) :: R2 → ∀ z s,
      CSem es z → blkw es β ++ rowW es c2 ++ postW es R2 = z ++ s → False := by
    intro R1 c1 β c2 R2 hr z s hz hzs
    apply hE ((preW es R1 ++ rowW es c1) ++ .cel :: z) s
    · rw [hr, split_cell]; simp [hzs]
    · exact Or.inr (Or.inl ⟨_, .cel :: z, rfl, Or.inr ⟨z, hz, rfl⟩⟩)
  refine ⟨hne, hrne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- markers
    intro r hr β hβ
    obtain ⟨R1, c1, c2, R2, hrows, -⟩ := mem_split hr hβ
    by_contra hc
    refine cerr R1 c1 β c2 R2 hrows (blkw es β) (rowW es c2 ++ postW es R2)
      (Or.inr (Or.inl ⟨β, ?_, rfl⟩)) (by simp)
    by_cases h : ∃ a, (β a).2 = true
    · right
      push_neg at hc
      obtain ⟨a, ha1, ha2⟩ := hc h
      exact ⟨a, ha1, ha2⟩
    · left; push_neg at h; simpa using h
  · -- each row is a chain of addresses
    intro r hr
    obtain ⟨R1, R2, hrows⟩ := List.append_of_mem hr
    have hrne' := hrne r hr
    refine ⟨by simpa using hrne', fun s hs => ?_, fun hpos x => ?_, fun hpos x hx => ?_,
      fun i hi => ?_⟩
    · obtain ⟨β, -, rfl⟩ := List.mem_map.mp hs
      exact fun a ha => ha.1
    · -- the first cell is at the empty column
      obtain ⟨β, c2, rfl⟩ : ∃ β c2, r = β :: c2 := by
        rcases r with _ | ⟨β, c2⟩
        · exact absurd rfl hrne'
        · exact ⟨β, c2, rfl⟩
      have h0 : ((β :: c2).map addr)[0]'hpos = addr β := rfl
      rw [h0]
      intro hx
      rcases R1.eq_nil_or_concat with rfl | ⟨R1', rl, rfl⟩
      · apply hE (.cel :: blkw es β) (rowW es c2 ++ postW es R2)
        · rw [hrows, tl_split]; simp
        · exact Or.inl (Or.inr (Or.inl ⟨β, ⟨x, hx.1, hx.2⟩, rfl⟩))
      · apply hE (preW es R1' ++ rowW es rl ++ .sep :: .cel :: blkw es β) (rowW es c2 ++ postW es R2)
        · rw [hrows, tl_split]; simp
        · exact Or.inr (Or.inl ⟨preW es R1' ++ rowW es rl, .sep :: .cel :: blkw es β, by simp,
            Or.inl ⟨_, Or.inr (Or.inl ⟨β, ⟨x, hx.1, hx.2⟩, rfl⟩), rfl⟩⟩)
    · -- the last cell is at the full column
      obtain ⟨c1, β, rfl⟩ : ∃ c1 β, r = c1 ++ [β] := by
        rcases r.eq_nil_or_concat with h | ⟨c1, β, h⟩
        · exact absurd h hrne'
        · exact ⟨c1, β, by rw [h, List.concat_eq_append]⟩
      have hlast : ((c1 ++ [β]).map addr)[((c1 ++ [β]).map addr).length - 1]'(by simp) =
          addr β := by
        simp [List.getElem_append_right]
      rw [hlast]
      by_contra hc
      obtain ⟨y, rest, hpost, hy, -⟩ := postW_head (es := es) R2
      refine cerr R1 c1 β [] R2 (by rw [hrows]) (blkw es β ++ [y]) rest
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, y, hy, ⟨x, hx, by simpa [addr, hx] using hc⟩, rfl⟩))))
        (by rw [hpost]; simp)
    · -- consecutive cells
      have hi' : i + 1 < r.length := by simpa using hi
      have hdec : r = r.take i ++ r[i] :: r[i + 1] :: r.drop (i + 1 + 1) := by
        rw [← List.drop_eq_getElem_cons hi', ← List.drop_eq_getElem_cons (by omega : i < r.length),
          List.take_append_drop]
      simp only [List.getElem_map]
      have hrows' : rows = R1 ++ (r.take i ++ r[i] :: (r[i + 1] :: r.drop (i + 1 + 1))) :: R2 := by
        rw [hrows, ← hdec]
      have hfull : ¬Full (addr r[i]) := by
        intro hf
        refine cerr R1 _ r[i] _ R2 hrows' (blkw es r[i] ++ [.cel])
          (blkw es r[i + 1] ++ rowW es (r.drop (i + 1 + 1)) ++ postW es R2)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨r[i], fun a ha => (hf a ha).2, rfl⟩))))))))
          (by simp only [rowW_cons, List.append_assoc, List.cons_append, List.nil_append])
      refine isIncr_of r[i] r[i + 1] (fun hb => ?_) hfull
      exact cerr R1 _ r[i] _ R2 hrows' (blkw es r[i] ++ .cel :: blkw es r[i + 1])
          (rowW es (r.drop (i + 1 + 1)) ++ postW es R2)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r[i], r[i + 1], hb, rfl⟩)))))))
          (by simp only [rowW_cons, List.append_assoc, List.cons_append, List.nil_append])
  · -- left edge
    intro r hr β hβ h0 a ha
    obtain ⟨R1, c1, c2, R2, hrows, -⟩ := mem_split hr hβ
    by_contra hc
    exact cerr R1 c1 β c2 R2 hrows (blkw es β) (rowW es c2 ++ postW es R2)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨β, fun x hx => by by_contra h; exact h0 x ⟨hx, by simpa using h⟩, ⟨a, ha, hc⟩, rfl⟩)))))
      (by simp)
  · -- right edge
    intro r hr β hβ hf a ha
    obtain ⟨R1, c1, c2, R2, hrows, -⟩ := mem_split hr hβ
    by_contra hc
    exact cerr R1 c1 β c2 R2 hrows (blkw es β) (rowW es c2 ++ postW es R2)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨β, fun x hx => (hf x hx).2, ⟨a, ha, hc⟩, rfl⟩))))))
      (by simp)
  · -- horizontal
    intro r hr c1 β β' c2 hrc t e ht he
    obtain ⟨R1, R2, hrows⟩ := List.append_of_mem hr
    subst hrc
    by_contra hc
    exact cerr R1 c1 β (β' :: c2) R2 hrows (blkw es β ++ .cel :: blkw es β')
      (rowW es c2 ++ postW es R2)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨β, β', ⟨t, e, ht, he, hc⟩, rfl⟩)))))))) (by simp)
  · -- bottom row
    intro r R hrows β hβ hfb
    obtain ⟨c1, c2, rfl⟩ := List.append_of_mem hβ
    apply hE (rowW es c1 ++ .cel :: blkw es β) (rowW es c2 ++ postW es R)
    · rw [hrows, tl_cons]; simp
    · exact Or.inr (Or.inr ⟨rowW es c1, β, fun a ha => by
        rintro rfl; exact not_mem_rowW (by decide) (by simp [Lt.isBl]) c1 ha, hfb, rfl⟩)
  · -- the last row has an accepting tile
    intro R r hrows
    by_contra hc
    push_neg at hc
    obtain ⟨w', hw', hl⟩ := lastW_of_noAcc (es := es) r (hrne r (by rw [hrows]; simp))
      (fun β hβ a ha => hc β hβ a ha)
    rcases R.eq_nil_or_concat with rfl | ⟨R', rl, hR⟩
    · apply hE (.cel :: w') []
      · rw [hrows, ← hw']; simp [tl]
      · exact Or.inl (Or.inr (Or.inr ⟨w', hl, rfl⟩))
    · rw [List.concat_eq_append] at hR
      subst hR
      apply hE (preW es R' ++ rowW es rl ++ .sep :: .cel :: w') []
      · rw [hrows, List.append_assoc, List.singleton_append, tl_split, postW_cons, postW_nil,
          ← hw']; simp
      · exact Or.inr (Or.inl ⟨preW es R' ++ rowW es rl, .sep :: .cel :: w', by simp,
          Or.inl ⟨_, Or.inr (Or.inr ⟨w', hl, rfl⟩), rfl⟩⟩)
  · -- vertical
    intro R1 r r' R2 hrows β hβ β' hβ' hab t e ht he
    obtain ⟨c1, c2, rfl⟩ := List.append_of_mem hβ
    obtain ⟨d1, d2, rfl⟩ := List.append_of_mem hβ'
    have hnot : ∀ y, y ≠ .cel → ¬y.isBl → y ≠ .sep → y ∉ rowW es c2 ++ .sep :: rowW es d1 := by
      intro y h1 h2 h3 hy
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | hy | hy
      · exact not_mem_rowW h1 h2 c2 hy
      · exact h3 hy
      · exact not_mem_rowW h1 h2 d1 hy
    refine hV (preW es R1 ++ rowW es c1) β (rowW es c2 ++ .sep :: rowW es d1) β'
      (rowW es d2 ++ postW es R2) ?_ ?_ (hnot _ (by decide) (by simp [Lt.isBl]) (by decide))
      (hnot _ (by decide) (by simp [Lt.isBl]) (by decide)) ?_ t e ht he
    · rw [hrows, tl_split, postW_cons]; simp
    · simp [List.count_append, count_sep_rowW]
    · intro j hj
      have := congrFun hab j
      simp only [addr, hj, true_and] at this
      cases h1 : (β j).1 <;> cases h2 : (β' j).1 <;> simp_all

end Dec

end Proof
