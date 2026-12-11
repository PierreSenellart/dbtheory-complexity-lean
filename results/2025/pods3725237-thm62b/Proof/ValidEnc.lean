import Proof.ValidDec

/-!
# Valid rows have no error
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

theorem not_incrBad_of_isIncr {β β' : Cell A} (h : IsIncr (addr β) (addr β')) :
    ¬IncrBad β β' := by
  rintro ⟨j, hj, hb⟩
  have hcp : CarryP (addr β) j ↔ Carry β j = true := by
    rw [carry_iff]; simp only [CarryP, addr]
    exact ⟨fun h a ha hja => (h a ha hja).2, fun h a ha hja => ⟨ha, h a ha hja⟩⟩
  have := h.2 j
  simp only [addr, hj, true_and] at this
  rw [hcp] at this
  apply hb
  cases h1 : (β j).1 <;> cases h2 : (β' j).1 <;> cases h3 : Carry β j <;> simp_all

theorem rowW_head (es : List A) {r : List (Cell A)} (hr : r ≠ []) :
    ∃ rest, rowW es r = .cel :: rest := by
  rcases r with _ | ⟨β, r⟩
  · exact absurd rfl hr
  · exact ⟨_, by rw [rowW_cons]; rfl⟩

section

variable {es : List A} (hes : IsEs es)
include hes

theorem postW_ne_cel (R : List (List (Cell A))) (w : List Lt) : postW es R ≠ .cel :: w := by
  obtain ⟨y, rest, h, hy, -⟩ := postW_head (es := es) R
  rw [h]; intro h'; simp only [List.cons.injEq] at h'
  rcases hy with rfl | rfl <;> exact absurd h'.1 (by decide)

theorem lastW_rows {w' : List Lt} (hw : LastW es w') :
    ∀ (r : List (Cell A)) (R : List (List (Cell A))) (s : List Lt), r ≠ [] →
      rowW es r ++ postW es R = .cel :: w' ++ s → R = [] ∧ s = [] ∧ ∀ β ∈ r, NoAcc β := by
  induction hw with
  | stop β hβ =>
    intro r R s hr h
    rcases r with _ | ⟨β0, r'⟩
    · exact absurd rfl hr
    rw [rowW_cons] at h
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := blkw_eq_of_append h
    have hβ0 : β0 = β := cell_eq_of_blkw hes h1
    subst hβ0
    rcases r' with _ | ⟨β1, r''⟩
    · simp only [rowW_nil, List.nil_append, List.singleton_append] at h2
      rcases R with _ | ⟨r1, R'⟩
      · simp only [postW_nil, List.cons.injEq, true_and] at h2
        exact ⟨rfl, h2.symm, by simpa using hβ⟩
      · simp at h2
    · rw [rowW_cons] at h2; simp at h2
  | more β w hβ hw ih =>
    intro r R s hr h
    rcases r with _ | ⟨β0, r'⟩
    · exact absurd rfl hr
    rw [rowW_cons] at h
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := blkw_eq_of_append h
    have hβ0 : β0 = β := cell_eq_of_blkw hes h1
    subst hβ0
    rcases r' with _ | ⟨β1, r''⟩
    · simp only [rowW_nil, List.nil_append] at h2
      exact absurd h2 (postW_ne_cel hes R _)
    · obtain ⟨hR, hs, hacc⟩ := ih (β1 :: r'') R s (by simp) (by simpa using h2)
      refine ⟨hR, hs, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hβ
      · exact hacc b hb

variable [LinearOrder A] (hN : 0 < es.length) {rows : List (List (Cell A))}
  (hv : ValidRows rows)
include hN hv

theorem noH (R1 R2 : List (List (Cell A))) (hR : rows = R1 ++ R2) (hR2 : R2 ≠ [])
    (z s : List Lt) (hz : tl es R2 = z ++ s) : ¬HSem es z := by
  obtain ⟨r, R, rfl⟩ : ∃ r R, R2 = r :: R := by
    rcases R2 with _ | ⟨r, R⟩
    · exact absurd rfl hR2
    · exact ⟨r, R, rfl⟩
  have hr : r ∈ rows := by rw [hR]; simp
  have hrne := hv.rne r hr
  obtain ⟨β0, r', rfl⟩ : ∃ β0 r', r = β0 :: r' := by
    rcases r with _ | ⟨β0, r'⟩
    · exact absurd rfl hrne
    · exact ⟨β0, r', rfl⟩
  rw [tl_cons, rowW_cons] at hz
  rintro (⟨y, hy, rfl⟩ | ⟨β, ⟨x, hx1, hx2⟩, rfl⟩ | ⟨w', hw', rfl⟩)
  · simp only [List.cons_append, List.singleton_append, List.cons.injEq] at hz
    exact hy hz.1.symm
  · simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at hz
    obtain ⟨h1, -⟩ := blkw_eq_of_append hz
    have := cell_eq_of_blkw hes h1
    subst this
    have hc := (hv.chain _ hr).head (by simp) x
    exact hc ⟨hx1, hx2⟩
  · obtain ⟨hR', -, hacc⟩ := lastW_rows hes hw' (β0 :: r') R s (by simp) (by rw [← rowW_cons] at hz; exact hz)
    subst hR'
    obtain ⟨β, hβ, a, ha1, ha2⟩ := hv.acc R1 (β0 :: r') hR
    exact hacc β hβ a ha1 ha2

theorem chain_step_at (r : List (Cell A)) (hr : r ∈ rows) (c1 : List (Cell A)) (β β' : Cell A)
    (c2 : List (Cell A)) (h : r = c1 ++ β :: β' :: c2) : IsIncr (addr β) (addr β') := by
  have hc := (hv.chain r hr).step c1.length (by rw [h]; simp)
  subst h
  simp only [List.getElem_map] at hc
  rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by omega)] at hc
  simpa using hc

theorem noC (R1 : List (List (Cell A))) (c1 : List (Cell A)) (β : Cell A) (c2 : List (Cell A))
    (R2 : List (List (Cell A))) (hR : rows = R1 ++ (c1 ++ β :: c2) :: R2) (z s : List Lt)
    (hz : blkw es β ++ rowW es c2 ++ postW es R2 = z ++ s) : ¬CSem es z := by
  have hr : c1 ++ β :: c2 ∈ rows := by rw [hR]; simp
  have hβ : β ∈ c1 ++ β :: c2 := by simp
  -- what follows the block
  have hnext : ∀ y w, rowW es c2 ++ postW es R2 = y :: w →
      (y = .cel ∧ ∃ β2 c2', c2 = β2 :: c2' ∧ w = blkw es β2 ++ rowW es c2' ++ postW es R2) ∨
      ((y = .sep ∨ y = .stop) ∧ c2 = []) := by
    intro y w h
    rcases c2 with _ | ⟨β2, c2'⟩
    · right
      obtain ⟨y', rest, h', hy', -⟩ := postW_head (es := es) R2
      simp only [rowW_nil, List.nil_append, h', List.cons.injEq] at h
      exact ⟨h.1 ▸ hy', rfl⟩
    · left
      rw [rowW_cons] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact ⟨h.1.symm, β2, c2', rfl, by rw [← h.2]⟩
  rintro (⟨k, hk, β', y, hy, rfl⟩ | ⟨β', hβ', rfl⟩ | ⟨β', b, m, rfl⟩ | ⟨β', y, hy, ⟨x, hx1, hx2⟩, rfl⟩ |
    ⟨β', h0, ⟨a, ha1, ha2⟩, rfl⟩ | ⟨β', h0, ⟨a, ha1, ha2⟩, rfl⟩ | ⟨β', β'', hb, rfl⟩ |
    ⟨β', h0, rfl⟩ | ⟨β', β'', ⟨t, e, ht, he, hh⟩, rfl⟩)
  · -- too short
    have hlen : (blkw (es.take k) β').length = k := by simp; omega
    have h1 := congrArg (fun l => l[k]?) hz
    simp only [List.append_assoc] at h1
    rw [List.getElem?_append_left (by simp; omega)] at h1
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self] at h1
    simp only [blkw, List.getElem?_map, List.getElem?_cons_zero, List.cons_append] at h1
    rw [List.getElem?_eq_getElem (by omega)] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact hy (h1 ▸ trivial)
  · obtain ⟨h1, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc, List.append_nil] at hz ⊢; exact hz)
    have := cell_eq_of_blkw hes h1; subst this
    obtain ⟨⟨a, ha⟩, hm⟩ := hv.mark _ hr _ hβ
    rcases hβ' with h | ⟨a', ha', hna'⟩
    · simp [h a] at ha
    · exact hna' (hm a' ha')
  · simp only [List.append_assoc, List.singleton_append, List.cons_append] at hz
    obtain ⟨h1, h2⟩ := blkw_eq_of_append hz
    rcases hnext _ _ h2 with ⟨h, -⟩ | ⟨h | h, -⟩ <;> exact absurd h nofun
  · simp only [List.append_assoc, List.singleton_append, List.cons_append] at hz
    obtain ⟨h1, h2⟩ := blkw_eq_of_append hz
    have := cell_eq_of_blkw hes h1; subst this
    rcases hnext _ _ h2 with ⟨h, -⟩ | ⟨-, rfl⟩
    · rcases hy with rfl | rfl <;> exact absurd h nofun
    · have hf := (hv.chain _ hr).last (by simp)
      have hlast : ((c1 ++ [β]).map addr)[((c1 ++ [β]).map addr).length - 1]'(by simp) =
          addr β := by simp [List.getElem_append_right]
      rw [hlast] at hf
      have := (hf x hx1).2
      simp [this] at hx2
  · obtain ⟨h1, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc, List.append_nil] at hz ⊢; exact hz)
    have := cell_eq_of_blkw hes h1; subst this
    exact ha2 (hv.edgeL _ hr _ hβ (fun x hx => by simp [addr, h0 x hx.1] at hx) a ha1)
  · obtain ⟨h1, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc, List.append_nil] at hz ⊢; exact hz)
    have := cell_eq_of_blkw hes h1; subst this
    exact ha2 (hv.edgeR _ hr _ hβ (fun x hx => ⟨hx, h0 x hx⟩) a ha1)
  · simp only [List.append_assoc, List.singleton_append, List.cons_append] at hz
    obtain ⟨h1, h2⟩ := blkw_eq_of_append hz
    have := cell_eq_of_blkw hes h1; subst this
    rcases hnext _ _ h2 with ⟨-, β2, c2', rfl, h3⟩ | ⟨h, -⟩
    · obtain ⟨h4, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc] at h3; exact h3.symm)
      have := cell_eq_of_blkw hes h4; subst this
      exact not_incrBad_of_isIncr (chain_step_at hes hN hv _ hr c1 _ _ c2' rfl) hb
    · rcases h with h | h <;> exact absurd h nofun
  · simp only [List.append_assoc, List.singleton_append, List.cons_append] at hz
    obtain ⟨h1, h2⟩ := blkw_eq_of_append hz
    have := cell_eq_of_blkw hes h1; subst this
    rcases hnext _ _ h2 with ⟨-, β2, c2', rfl, -⟩ | ⟨h, -⟩
    · exact (chain_step_at hes hN hv _ hr c1 _ _ c2' rfl).1 (fun x hx => ⟨hx, h0 x hx⟩)
    · rcases h with h | h <;> exact absurd h nofun
  · simp only [List.append_assoc, List.singleton_append, List.cons_append] at hz
    obtain ⟨h1, h2⟩ := blkw_eq_of_append hz
    have := cell_eq_of_blkw hes h1; subst this
    rcases hnext _ _ h2 with ⟨-, β2, c2', rfl, h3⟩ | ⟨h, -⟩
    · obtain ⟨h4, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc] at h3; exact h3.symm)
      have := cell_eq_of_blkw hes h4; subst this
      exact hh (hv.horiz _ hr c1 _ _ c2' rfl t e ht he)
    · rcases h with h | h <;> exact absurd h nofun

/-- **Valid rows have no error prefix.** -/
theorem noE_of_valid : NoE es rows := by
  intro x s hxs hx
  rcases hx with hx | ⟨y, z, rfl, hz⟩ | ⟨y, β', hy, hfb, rfl⟩
  · exact noH hes hN hv [] rows rfl hv.ne x s hxs hx
  · rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
    · rcases align rows hv.ne y (z' ++ s) .sep (by simp [Lt.isBl]) (by rw [hxs]; simp) with
        ⟨h, -⟩ | ⟨-, R1, r, R2, hR2, hR, -, hS⟩ | ⟨h, -⟩
      · simp at h
      · exact noH hes hN hv (R1 ++ [r]) R2 (by rw [hR]; simp) hR2 z' s hS.symm hz'
      · simp at h
    · rcases align rows hv.ne y (z' ++ s) .cel (by simp [Lt.isBl]) (by rw [hxs]; simp) with
        ⟨-, R1, c1, β, c2, R2, hR, -, hS⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact noC hes hN hv R1 c1 β c2 R2 hR z' s hS.symm hz'
      · simp at h
      · simp at h
  · rcases align rows hv.ne y (blkw es β' ++ s) .cel (by simp [Lt.isBl]) (by rw [hxs]; simp) with
      ⟨-, R1, c1, β, c2, R2, hR, hP, hS⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨h1, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc] at hS; exact hS.symm)
      have := cell_eq_of_blkw hes h1; subst this
      have hR1 : R1 = [] := by
        rcases R1 with _ | ⟨r1, R1'⟩
        · rfl
        · exfalso; exact hy .sep (by rw [hP]; simp) rfl
      subst hR1
      exact hv.first _ R2 hR β (by simp) hfb
    · simp at h
    · simp at h

/-- **Valid rows have no vertical error.** -/
theorem noV_of_valid : NoV es rows := by
  intro p β u' β' s hxs hcount hz1 hz2 hbits t e ht he
  rcases align rows hv.ne p (blkw es β ++ u' ++ .cel :: blkw es β' ++ s) .cel (by simp [Lt.isBl])
      (by rw [hxs]; simp) with
    ⟨-, R1, c1, β0, c2, R2, hR, hP, hS⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rcases align rows hv.ne (p ++ .cel :: blkw es β ++ u') (blkw es β' ++ s) .cel
        (by simp [Lt.isBl]) (by rw [hxs]; simp) with
      ⟨-, R1', c1', β1, c2', R2', hR', hP', hS'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨h1, -⟩ := blkw_eq_of_append (by simp only [List.append_assoc] at hS; exact hS.symm)
      have := cell_eq_of_blkw hes h1; subst this
      obtain ⟨h1', -⟩ := blkw_eq_of_append (by simp only [List.append_assoc] at hS'; exact hS'.symm)
      have := cell_eq_of_blkw hes h1'; subst this
      -- the second block is in the next row
      have hc := congrArg (List.count .sep) hP'
      rw [hP] at hc
      simp only [List.count_append, List.count_cons, count_sep_preW, count_sep_rowW,
        count_sep_blkw, hcount] at hc
      simp at hc
      have hlen : R1'.length = R1.length + 1 := by omega
      have hR2 : R2 = (c1' ++ β1 :: c2') :: R2' := by
        have e1 : rows.drop (R1.length + 1) = R2 := by rw [hR]; simp
        have e2 : rows.drop R1'.length = (c1' ++ β1 :: c2') :: R2' := by rw [hR']; simp
        rw [← e1, ← e2, hlen]
      rw [hR2] at hR
      refine hv.vert R1 _ _ R2' hR β0 (by simp) β1 (by simp) ?_ t e ht he
      funext j
      simp only [addr]
      by_cases hj : WTDig j
      · simp [hj, hbits j hj]
      · simp [hj]
    · simp at h
    · simp at h
  · simp at h
  · simp at h

end

end Proof
