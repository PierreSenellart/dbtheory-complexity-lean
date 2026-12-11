import Proof.HList

/-!
# Hardness: the positions, atoms and rules of the constructed program
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- Inverting a link: the source has one of the listed tags. -/
theorem link_inv {R : LinkR} {p o : Tag × (Fin 3 → A)} {l : List Tag} (hl : srcs R o.1 = l)
    (h : LinkL R p o) : p.1 ∈ l := hl ▸ link_src h

/-- Inverting a link with a single source tag. -/
theorem link_inv1 {R : LinkR} {p o : Tag × (Fin 3 → A)} {tP : Tag} {sP : SelT}
    (hl : srcs R o.1 = [tP]) (hP : lk R tP = some (o.1, sP)) (h : LinkL R p o) :
    p.1 = tP ∧ o.2 = selC sP p.2 := by
  have hm := link_inv hl h
  simp only [List.mem_singleton] at hm
  obtain ⟨s, hs, he⟩ := h
  rw [hm, hP, Option.some.injEq, Prod.mk.injEq] at hs
  exact ⟨hm, hs.2 ▸ he⟩

section Pos

variable (hq : QsatWf A)
include hq

/-! #### Rules and relation atoms: rows -/

theorem posL_row {o : Out A} {t' tP : Tag} {sP : SelT} {g : A → Fin 3 → A}
    (ht' : o.1.1 = t') (hl : srcs posOf t' = [tP]) (hP : lk posOf tP = some (t', sP))
    (hd : ∀ y, IsQVar y → DomL tP (g y)) (hg : ∀ y y', y < y' → LtL (tP, g y) (tP, g y'))
    (hc : ∀ c : Fin 3 → A, DomL tP c → (o.1.2 = selC sP c ↔ ∃ y, IsQVar y ∧ c = g y)) :
    posL o = row tP g := by
  refine ordList_eq (out_wf hq) (row_pairwise hd hg) fun p => ?_
  rw [mem_row hd, out_posOf]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨sP, by rw [he]; show lk posOf tP = some (o.1.1, sP); rw [ht']; exact hP, ?_⟩
    rw [he]
    exact (hc _ (hd y hy)).mpr ⟨y, hy, rfl⟩
  · intro h
    obtain ⟨ht, he⟩ := link_inv1 (ht' ▸ hl) (ht' ▸ hP) h
    have hdp : DomL tP p.1.2 := ht ▸ p.2
    obtain ⟨y, hy, hcy⟩ := (hc _ hdp).mp he
    exact ⟨y, hy, Prod.ext ht hcy⟩

end Pos

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The variable element `X_y`. -/
noncomputable def xv (y : A) : Out A := mkD tX (c1 y)
noncomputable def uv : Out A := mkD tU c0
noncomputable def y0v : Out A := mkD tY0 c0
noncomputable def y1v : Out A := mkD tY1 c0

section Pos2

variable (hq : QsatWf A)
include hq

theorem dom1 {t : Tag} (h : arT t = 1) {x : A} (hv : vcond t (c1 x)) : DomL t (c1 x) :=
  ⟨Or.inr hq, hv, pad_c1 h x⟩
theorem dom2 {t : Tag} (h : arT t = 2) {x y : A} (hv : vcond t (c2 x y)) : DomL t (c2 x y) :=
  ⟨Or.inr hq, hv, pad_c2 h x y⟩
theorem dom3 {t : Tag} (h : arT t = 3) {x y z : A} (hv : vcond t (c3 x y z)) : DomL t (c3 x y z) :=
  ⟨Or.inr hq, hv, pad_c3 h x y z⟩
theorem dom0 (t : Tag) (hv : vcond t (c0 : Fin 3 → A)) : DomL t (c0 : Fin 3 → A) :=
  ⟨Or.inr hq, hv, pad_c0 t⟩

theorem xv_val {y : A} (hy : IsQVar y) : (xv y).1 = (tX, c1 y) := mkD_val (dom1 hq rfl hy)
theorem uv_val : (uv : Out A).1 = (tU, c0) := mkD_val (dom0 hq tU trivial)
theorem y0v_val : (y0v : Out A).1 = (tY0, c0) := mkD_val (dom0 hq tY0 trivial)
theorem y1v_val : (y1v : Out A).1 = (tY1, c0) := mkD_val (dom0 hq tY1 trivial)

/-- The variable of a position, through `PosVarL`. -/
theorem varOf_eq {p v : Out A} (h : PosVarL p.1 v.1) : varOf p = v :=
  theF_posVar (out_wf hq) ((out_posVar).mpr h)

theorem posVar_link {p : Out A} {t : Tag} {s : SelT} (hs : lk posVar p.1.1 = some (t, s))
    {v : Out A} (hv : v.1 = (t, selC s p.1.2)) : varOf p = v :=
  varOf_eq hq (Or.inl ⟨s, hv ▸ hs, by rw [hv]⟩)

/-! #### Rows of positions -/

theorem posL_RS {o : Out A} {x : A} (ho : o.1 = (tRS, c1 x)) : posL o = row tHS (c2 x) := by
  have hx : IsQVar x := by have := o.2.2.1; rw [ho] at this; exact this
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom2 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c2 h) fun c hc => ?_
  rw [ho]
  show c1 _ = selC s0 c ↔ _
  rw [selC_s0]
  constructor
  · intro h; exact ⟨c 1, hc.2.1.2, (eq_c2 hc.2.2 rfl).trans (by rw [← c1_inj h])⟩
  · rintro ⟨y, -, rfl⟩; rfl

theorem posL_RM {o : Out A} (ho : o.1 = (tRM, c0)) : posL o = row tHM c1 := by
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom1 hq rfl hy) (fun _ _ h => ltL_c1 h) fun c hc => ?_
  rw [ho]
  show c0 = selC sN c ↔ _
  rw [selC_sN]
  exact ⟨fun _ => ⟨c 0, hc.2.1, eq_c1 hc.2.2 rfl⟩, fun _ => rfl⟩

theorem posL_RL {o : Out A} {c' x : A} (ho : o.1 = (tRL, c2 c' x)) :
    posL o = row tHL (c3 c' x) := by
  have hx : IsCl c' ∧ IsQVar x ∧ PosIn c' x := by have := o.2.2.1; rw [ho] at this; exact this
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom3 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c3 h) fun c hc => ?_
  rw [ho]
  show c2 _ _ = selC s01 c ↔ _
  rw [selC_s01]
  constructor
  · intro h; obtain ⟨h1, h2⟩ := c2_inj h
    exact ⟨c 2, hc.2.1.2, (eq_c3 c).trans (by rw [← h1, ← h2])⟩
  · rintro ⟨y, -, rfl⟩; rfl

theorem posL_RN {o : Out A} {c' x : A} (ho : o.1 = (tRN, c2 c' x)) :
    posL o = row tHN (c3 c' x) := by
  have hx : IsCl c' ∧ IsQVar x ∧ NegIn c' x := by have := o.2.2.1; rw [ho] at this; exact this
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom3 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c3 h) fun c hc => ?_
  rw [ho]
  show c2 _ _ = selC s01 c ↔ _
  rw [selC_s01]
  constructor
  · intro h; obtain ⟨h1, h2⟩ := c2_inj h
    exact ⟨c 2, hc.2.1.2, (eq_c3 c).trans (by rw [← h1, ← h2])⟩
  · rintro ⟨y, -, rfl⟩; rfl

theorem posL_A1 {o : Out A} (ho : o.1 = (tA1, c0)) : posL o = row tPA1 c1 := by
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom1 hq rfl hy) (fun _ _ h => ltL_c1 h) fun c hc => ?_
  rw [ho]
  show c0 = selC sN c ↔ _
  rw [selC_sN]
  exact ⟨fun _ => ⟨c 0, hc.2.1, eq_c1 hc.2.2 rfl⟩, fun _ => rfl⟩

theorem posL_N0 {o : Out A} {x : A} (ho : o.1 = (tN0, c1 x)) : posL o = row tPN0 (c2 x) := by
  have hx : IsQVar x := by have := o.2.2.1; rw [ho] at this; exact this
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom2 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c2 h) fun c hc => ?_
  rw [ho]
  show c1 _ = selC s0 c ↔ _
  rw [selC_s0]
  constructor
  · intro h; exact ⟨c 1, hc.2.1.2, (eq_c2 hc.2.2 rfl).trans (by rw [← c1_inj h])⟩
  · rintro ⟨y, -, rfl⟩; rfl

theorem posL_N1 {o : Out A} {x : A} (ho : o.1 = (tN1, c1 x)) : posL o = row tPN1 (c2 x) := by
  have hx : IsQVar x ∧ IsQAll x := by have := o.2.2.1; rw [ho] at this; exact this
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom2 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c2 h) fun c hc => ?_
  rw [ho]
  show c1 _ = selC s0 c ↔ _
  rw [selC_s0]
  constructor
  · intro h; exact ⟨c 1, hc.2.1.2, (eq_c2 hc.2.2 rfl).trans (by rw [← c1_inj h])⟩
  · rintro ⟨y, -, rfl⟩; rfl

theorem posL_KA {o : Out A} {c' : A} (ho : o.1 = (tKA, c1 c')) : posL o = row tPKA (c2 c') := by
  have hx : IsCl c' := by have := o.2.2.1; rw [ho] at this; exact this
  refine posL_row hq (by rw [ho]) (by decide) rfl
    (fun y hy => dom2 hq rfl ⟨hx, hy⟩) (fun _ _ h => ltL_c2 h) fun c hc => ?_
  rw [ho]
  show c1 _ = selC s0 c ↔ _
  rw [selC_s0]
  constructor
  · intro h; exact ⟨c 1, hc.2.1.2, (eq_c2 hc.2.2 rfl).trans (by rw [← c1_inj h])⟩
  · rintro ⟨y, -, rfl⟩; rfl

/-! #### The variables of the positions of rows -/

theorem varOf_row_x {t : Tag} {g : A → Fin 3 → A} {s : SelT} (hs : lk posVar t = some (tX, s))
    (hd : ∀ y, IsQVar y → DomL t (g y)) (hsel : ∀ y, selC s (g y) = c1 y) {y : A}
    (hy : IsQVar y) : varOf (mkD t (g y)) = xv y := by
  refine posVar_link hq (t := tX) (s := s) (by rw [mkD_val (hd y hy)]; exact hs) ?_
  rw [xv_val hq hy, mkD_val (hd y hy), hsel]

/-- The values of the variables, along the variables. -/
noncomputable def vals (θ : Out A → List ℕ) : List (List ℕ) := (sortedV A).map fun y => θ (xv y)

theorem argT_row_x {t : Tag} {g : A → Fin 3 → A} {s : SelT} (hs : lk posVar t = some (tX, s))
    (hd : ∀ y, IsQVar y → DomL t (g y)) (hsel : ∀ y, selC s (g y) = c1 y) (θ : Out A → List ℕ)
    {o : Out A} (ho : posL o = row t g) : argT θ o = vals θ := by
  rw [argT, ho, row, vals, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp_apply]
  rw [varOf_row_x hq hs hd hsel (mem_sortedV.mp hy)]

theorem argT_RS (θ : Out A → List ℕ) {o : Out A} {x : A} (ho : o.1 = (tRS, c1 x)) :
    argT θ o = vals θ := by
  have hx : IsQVar x := by have := o.2.2.1; rw [ho] at this; exact this
  exact argT_row_x hq (t := tHS) (g := c2 x) (s := s1) rfl (fun y hy => dom2 hq rfl ⟨hx, hy⟩)
    (fun y => by rw [selC_s1]; rfl) θ (posL_RS hq ho)

theorem argT_RM (θ : Out A → List ℕ) {o : Out A} (ho : o.1 = (tRM, c0)) : argT θ o = vals θ :=
  argT_row_x hq (t := tHM) (g := c1) (s := s0) rfl (fun y hy => dom1 hq rfl hy) (fun y => by rw [selC_s0]; rfl) θ
    (posL_RM hq ho)

theorem argT_RL (θ : Out A → List ℕ) {o : Out A} {c' x : A} (ho : o.1 = (tRL, c2 c' x)) :
    argT θ o = vals θ := by
  have hx : IsCl c' ∧ IsQVar x ∧ PosIn c' x := by have := o.2.2.1; rw [ho] at this; exact this
  exact argT_row_x hq (t := tHL) (g := c3 c' x) (s := s2) rfl (fun y hy => dom3 hq rfl ⟨hx, hy⟩)
    (fun y => by rw [selC_s2]; rfl) θ (posL_RL hq ho)

theorem argT_RN (θ : Out A → List ℕ) {o : Out A} {c' x : A} (ho : o.1 = (tRN, c2 c' x)) :
    argT θ o = vals θ := by
  have hx : IsCl c' ∧ IsQVar x ∧ NegIn c' x := by have := o.2.2.1; rw [ho] at this; exact this
  exact argT_row_x hq (t := tHN) (g := c3 c' x) (s := s2) rfl (fun y hy => dom3 hq rfl ⟨hx, hy⟩)
    (fun y => by rw [selC_s2]; rfl) θ (posL_RN hq ho)

theorem argT_A1 (θ : Out A → List ℕ) {o : Out A} (ho : o.1 = (tA1, c0)) : argT θ o = vals θ :=
  argT_row_x hq (t := tPA1) (g := c1) (s := s0) rfl (fun y hy => dom1 hq rfl hy) (fun y => by rw [selC_s0]; rfl) θ
    (posL_A1 hq ho)

theorem argT_KA (θ : Out A → List ℕ) {o : Out A} {c' : A} (ho : o.1 = (tKA, c1 c')) :
    argT θ o = vals θ := by
  have hx : IsCl c' := by have := o.2.2.1; rw [ho] at this; exact this
  exact argT_row_x hq (t := tPKA) (g := c2 c') (s := s1) rfl (fun y hy => dom2 hq rfl ⟨hx, hy⟩)
    (fun y => by rw [selC_s1]; rfl) θ (posL_KA hq ho)

/-- The values of the variables, with the value of `x` replaced. -/
noncomputable def valsUpd (θ : Out A → List ℕ) (x : A) (e : List ℕ) : List (List ℕ) :=
  (sortedV A).map fun y => if y = x then e else θ (xv y)

theorem argT_N0 (θ : Out A → List ℕ) {o : Out A} {x : A} (ho : o.1 = (tN0, c1 x)) :
    argT θ o = valsUpd θ x (θ y0v) := by
  have hx : IsQVar x := by have := o.2.2.1; rw [ho] at this; exact this
  rw [argT, posL_N0 hq ho, row, valsUpd, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  have hy' := mem_sortedV.mp hy
  have hd : DomL tPN0 (c2 x y) := dom2 hq rfl ⟨hx, hy'⟩
  simp only [Function.comp_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [if_pos rfl, varOf_eq hq (p := mkD tPN0 (c2 y y)) (v := y0v)]
    rw [mkD_val hd, y0v_val hq]
    exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, pad_c0 _⟩⟩)
  · rw [if_neg hyx, varOf_eq hq (p := mkD tPN0 (c2 x y)) (v := xv y)]
    rw [mkD_val hd, xv_val hq hy']
    exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨fun h => hyx h.symm, rfl, rfl, pad_c1 rfl y⟩⟩)

theorem argT_N1 (θ : Out A → List ℕ) {o : Out A} {x : A} (ho : o.1 = (tN1, c1 x)) :
    argT θ o = valsUpd θ x (θ y1v) := by
  have hx : IsQVar x ∧ IsQAll x := by have := o.2.2.1; rw [ho] at this; exact this
  rw [argT, posL_N1 hq ho, row, valsUpd, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  have hy' := mem_sortedV.mp hy
  have hd : DomL tPN1 (c2 x y) := dom2 hq rfl ⟨hx, hy'⟩
  simp only [Function.comp_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [if_pos rfl, varOf_eq hq (p := mkD tPN1 (c2 y y)) (v := y1v)]
    rw [mkD_val hd, y1v_val hq]
    exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, pad_c0 _⟩⟩)
  · rw [if_neg hyx, varOf_eq hq (p := mkD tPN1 (c2 x y)) (v := xv y)]
    rw [mkD_val hd, xv_val hq hy']
    exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨fun h => hyx h.symm, rfl, rfl, pad_c1 rfl y⟩⟩)

end Pos2

end FCProof
