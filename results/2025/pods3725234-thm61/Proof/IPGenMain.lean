import Proof.IPGenVal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The program has a solution iff the system has one

`hasSol_iff`: the 0-1 program interpreted by `ipI S` in a finite nonempty ordered input has a
solution exactly when the abstract system `Solv S A` has one. A solution of the program gives
the numbers (read in binary off the number columns) and the bits; conversely the binary digits
of the numbers give the columns.
-/

namespace CF.IPGen

open FirstOrder Language Structure DescriptiveComplexity
open Classical

attribute [local instance] ftA

variable {L : FirstOrder.Language.{0, 0}} {S : Sys L}
variable {A : Type} [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

noncomputable instance instFintypeOut : Fintype (Out S A) :=
  inferInstanceAs (Fintype (Tg S.NF S.BF S.RF S.mN × (Fin 5 → A)))

/-! ### Reindexing sums -/

section Sums

theorem toSum_surjective :
    Function.Surjective (Tg.toSum (NF := S.NF) (BF := S.BF) (RF := S.RF) (mN := S.mN)) := by
  rintro (j | ⟨f, j⟩ | ⟨f, j⟩ | g | g | ρ | ⟨f, j⟩ | g)
  · exact ⟨.pos j, rfl⟩
  · exact ⟨.num f j, rfl⟩
  · exact ⟨.cnum f j, rfl⟩
  · exact ⟨.bit g, rfl⟩
  · exact ⟨.cbit g, rfl⟩
  · exact ⟨.row ρ, rfl⟩
  · exact ⟨.crow f j, rfl⟩
  · exact ⟨.cbrow g, rfl⟩

/-- The tags as a sum type. -/
noncomputable def tgEquiv : Tg S.NF S.BF S.RF S.mN ≃
    (Fin (S.mN + 1) ⊕ (S.NF × Fin S.mN) ⊕ (S.NF × Fin S.mN) ⊕ S.BF ⊕ S.BF ⊕ S.RF ⊕
      (S.NF × Fin S.mN) ⊕ S.BF) :=
  Equiv.ofBijective _ ⟨Tg.toSum_injective, toSum_surjective (S := S)⟩

theorem sum_tg (K : Tg S.NF S.BF S.RF S.mN → ℕ) (h1 : ∀ j, K (.pos j) = 0)
    (h2 : ∀ ρ, K (.row ρ) = 0) (h3 : ∀ f j, K (.crow f j) = 0) (h4 : ∀ g, K (.cbrow g) = 0) :
    ∑ t, K t = (∑ f, ∑ j, K (.num f j)) + (∑ f, ∑ j, K (.cnum f j)) + (∑ g, K (.bit g)) +
      ∑ g, K (.cbit g) := by
  rw [← (tgEquiv (S := S)).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e : ∀ s, (tgEquiv (S := S)).symm s = Classical.choose (toSum_surjective (S := S) s) := by
    intro s
    apply (tgEquiv (S := S)).injective
    rw [Equiv.apply_symm_apply]
    exact (Classical.choose_spec (toSum_surjective (S := S) s)).symm
  have hs : ∀ t, (tgEquiv (S := S)).symm (Tg.toSum t) = t := fun t =>
    (tgEquiv (S := S)).symm_apply_apply t
  simp only [show ∀ j, (tgEquiv (S := S)).symm (Sum.inl j) = .pos j from fun j => hs (.pos j),
    show ∀ f j, (tgEquiv (S := S)).symm (Sum.inr (Sum.inl (f, j))) = .num f j from
      fun f j => hs (.num f j),
    show ∀ f j, (tgEquiv (S := S)).symm (Sum.inr (Sum.inr (Sum.inl (f, j)))) = .cnum f j from
      fun f j => hs (.cnum f j),
    show ∀ g, (tgEquiv (S := S)).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))) = .bit g from
      fun g => hs (.bit g),
    show ∀ g, (tgEquiv (S := S)).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl g))))) =
      .cbit g from fun g => hs (.cbit g),
    show ∀ ρ, (tgEquiv (S := S)).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl ρ)))))) = .row ρ from fun ρ => hs (.row ρ),
    show ∀ f j, (tgEquiv (S := S)).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl (f, j)))))))) = .crow f j from fun f j => hs (.crow f j),
    show ∀ g, (tgEquiv (S := S)).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr g))))))) = .cbrow g from fun g => hs (.cbrow g),
    h1, h2, h3, h4, Finset.sum_const_zero, zero_add, add_zero]
  ring

theorem sum_out (H : Out S A → ℕ) : ∑ o, H o = ∑ t, ∑ v, H (ot S t v) :=
  Fintype.sum_prod_type _

theorem sum_tup (F : (Fin 5 → A) → ℕ) :
    ∑ v, F v = ∑ idx : Fin 3 → A, ∑ a, ∑ b, F (mkv idx a b) := by
  rw [← (tupEquiv (A' := A)).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The positions of the numbers, enumerated. -/
noncomputable def posEquiv : Fin S.mN × A × A ≃ Fin (W S A) :=
  ((Equiv.refl _).prodCongr (((ea A).symm.toEquiv).prodCongr (ea A).symm.toEquiv)).trans
    (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)

theorem posEquiv_val (j : Fin S.mN) (a b : A) :
    ((posEquiv (S := S) (j, a, b) : Fin (W S A)) : ℕ) = prk (j : ℕ) a b := by
  rw [posEquiv, Equiv.trans_apply, Equiv.trans_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    finProdFinEquiv_apply_val, prk, RelIso.coe_fn_toEquiv, ra]
  ring

theorem sum_prk (G : ℕ → ℕ) :
    ∑ j : Fin S.mN, ∑ a : A, ∑ b : A, G (prk (j : ℕ) a b) =
      ∑ i ∈ Finset.range (W S A), G i := by
  rw [← Fin.sum_univ_eq_sum_range, ← (posEquiv (S := S) (A := A)).sum_comp]
  simp only [Fintype.sum_prod_type, posEquiv_val]

theorem sum_testBit {w : ℕ} (hw : w < 2 ^ W S A) :
    ∑ i ∈ Finset.range (W S A), (if w.testBit i then 2 ^ i else 0) = w := by
  have := binValue_binEncode (P := Fin (W S A)) (k := w) (by simpa using hw)
  rw [binValue] at this
  simp only [binEncode, posRank_fin] at this
  rw [← Fin.sum_univ_eq_sum_range (fun i => if w.testBit i then 2 ^ i else 0)]
  convert this using 2

theorem sum_two_pow : ∑ i ∈ Finset.range (W S A), 2 ^ i = 2 ^ W S A - 1 := by
  rw [Nat.geomSum_eq (le_refl 2)]
  simp

end Sums

/-! ### Row sums -/

section RowSums

theorem finsum_eq_sum_ite (x : Out S A → Prop) (F : Out S A → ℕ) :
    (∑ᶠ j ∈ {j | x j}, F j) = ∑ j, if x j then F j else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Set.indicator_apply]

/-- The value of a number, read off the columns. -/
noncomputable def Vx (x : Out S A → Prop) (f : S.NF) (idx : Fin 3 → A) : ℕ :=
  ∑ j : Fin S.mN, ∑ a, ∑ b, if x (ot S (Tg.num f j) (mkv idx a b)) then 2 ^ prk (j : ℕ) a b else 0

/-- The value of a complement, read off the columns. -/
noncomputable def Cx (x : Out S A → Prop) (f : S.NF) (idx : Fin 3 → A) : ℕ :=
  ∑ j : Fin S.mN, ∑ a, ∑ b, if x (ot S (Tg.cnum f j) (mkv idx a b)) then 2 ^ prk (j : ℕ) a b else 0

theorem canon_of_col {x : Out S A → Prop} (hx : ∀ j, x j → IPCol j) {t v} (h : x (ot S t v))
    (ht : (∃ g, t = .bit g) ∨ ∃ g, t = .cbit g) : v 3 = m0 A ∧ v 4 = m0 A := by
  have := (ipCol_iff _).mp (hx _ h)
  simp only [ot_fst, ot_snd] at this
  rcases this with ⟨f, j, hf⟩ | ⟨f, j, hf⟩ | ⟨-, h3, h4⟩
  · rcases ht with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> cases hf
  · rcases ht with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> cases hf
  · exact ⟨eq_m0 h3, eq_m0 h4⟩

theorem rowsum (x : Out S A → Prop) (hx : ∀ j, x j → IPCol j) (ρ : S.RF) (ι : Fin 3 → A) :
    (∑ᶠ j ∈ {j | x j}, IPCoefVal (rowE ρ ι) j) =
      (∑ f, ∑ idx, ((if Inc S A ρ f ι idx then Vx x f idx else 0) +
        (if IncC S A ρ f ι idx then Cx x f idx else 0))) +
      ∑ g, ∑ idx, ((if B1 S A ρ g ι idx ∧ x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) then 1
          else 0) +
        (if BM S A ρ g ι idx ∧ x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) then Mv S A else 0) +
        (if BCM S A ρ g ι idx ∧ x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) then Mv S A
          else 0)) := by
  rw [finsum_eq_sum_ite, sum_out]
  rw [sum_tg (fun t => ∑ v, if x (ot S t v) then IPCoefVal (rowE ρ ι) (ot S t v) else 0)]
  rotate_left
  · intro j; refine Finset.sum_eq_zero fun v _ => ?_
    rw [coefVal_row_other ρ ι _ (Or.inr trivial) v (by simp) (by simp) (by simp) (by simp)]
    simp
  · intro ρ'; refine Finset.sum_eq_zero fun v _ => ?_
    rw [coefVal_row_other ρ ι _ (Or.inr trivial) v (by simp) (by simp) (by simp) (by simp)]
    simp
  · intro f j; refine Finset.sum_eq_zero fun v _ => ?_
    rw [coefVal_row_other ρ ι _ (Or.inr trivial) v (by simp) (by simp) (by simp) (by simp)]
    simp
  · intro g; refine Finset.sum_eq_zero fun v _ => ?_
    rw [coefVal_row_other ρ ι _ (Or.inr trivial) v (by simp) (by simp) (by simp) (by simp)]
    simp
  -- the numbers
  have hnum : ∀ f, ∑ j, ∑ v, (if x (ot S (Tg.num f j) v) then
      IPCoefVal (rowE ρ ι) (ot S (Tg.num f j) v) else 0) =
      ∑ idx, if Inc S A ρ f ι idx then Vx x f idx else 0 := by
    intro f
    simp only [sum_tup, coefVal_num, ix_mkv, mkv_three, mkv_four]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs with h
    · rfl
    · simp
  have hcnum : ∀ f, ∑ j, ∑ v, (if x (ot S (Tg.cnum f j) v) then
      IPCoefVal (rowE ρ ι) (ot S (Tg.cnum f j) v) else 0) =
      ∑ idx, if IncC S A ρ f ι idx then Cx x f idx else 0 := by
    intro f
    simp only [sum_tup, coefVal_cnum, ix_mkv, mkv_three, mkv_four]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs with h
    · rfl
    · simp
  have hbit : ∀ g, ∑ v, (if x (ot S (Tg.bit g) v) then
      IPCoefVal (rowE ρ ι) (ot S (Tg.bit g) v) else 0) =
      ∑ idx, ((if B1 S A ρ g ι idx ∧ x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) then 1 else 0) +
        (if BM S A ρ g ι idx ∧ x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) then Mv S A else 0)) := by
    intro g
    rw [sum_tup]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single (m0 A), Finset.sum_eq_single (m0 A)]
    · rw [coefVal_bit]
      by_cases hxb : x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) <;> simp [hxb]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (canon_of_col hx h (Or.inl ⟨g, rfl⟩)).2
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro h
      exact ha (canon_of_col hx h (Or.inl ⟨g, rfl⟩)).1
    · simp
  have hcbit : ∀ g, ∑ v, (if x (ot S (Tg.cbit g) v) then
      IPCoefVal (rowE ρ ι) (ot S (Tg.cbit g) v) else 0) =
      ∑ idx, (if BCM S A ρ g ι idx ∧ x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) then Mv S A
        else 0) := by
    intro g
    rw [sum_tup]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single (m0 A), Finset.sum_eq_single (m0 A)]
    · rw [coefVal_cbit]
      by_cases hxb : x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) <;> simp [hxb]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (canon_of_col hx h (Or.inr ⟨g, rfl⟩)).2
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro h
      exact ha (canon_of_col hx h (Or.inr ⟨g, rfl⟩)).1
    · simp
  simp only [hnum, hcnum, hbit, hcbit]
  simp only [Finset.sum_add_distrib]
  ring

theorem rowsum_crow (x : Out S A → Prop) (f : S.NF) (j : Fin S.mN) (w : Fin 5 → A) :
    (∑ᶠ o ∈ {o | x o}, IPCoefVal (crowE f j w) o) =
      (if x (ot S (Tg.num f j) w) then 1 else 0) + (if x (ot S (Tg.cnum f j) w) then 1 else 0) := by
  rw [finsum_eq_sum_ite]
  rw [Finset.sum_eq_add (ot S (Tg.num f j) w) (ot S (Tg.cnum f j) w)]
  · rw [show IPCoefVal (crowE f j w) (ot S (Tg.num f j) w) = 1 by rw [coefVal_crow]; simp,
      show IPCoefVal (crowE f j w) (ot S (Tg.cnum f j) w) = 1 by rw [coefVal_crow]; simp]
  · intro h
    have := congrArg Prod.fst h
    simp at this
  · rintro ⟨t, v⟩ _ ⟨h1, h2⟩
    have : IPCoefVal (crowE f j w) (ot S t v) = 0 := by
      rw [coefVal_crow, if_neg]
      rintro ⟨ht, rfl⟩
      rcases ht with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    change (if x (ot S t v) then IPCoefVal (crowE f j w) (ot S t v) else 0) = 0
    rw [this]; simp
  · simp
  · simp

theorem rowsum_cbrow (x : Out S A → Prop) (g : S.BF) (idx : Fin 3 → A) :
    (∑ᶠ o ∈ {o | x o}, IPCoefVal (cbrowE g idx) o) =
      (if x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) then 1 else 0) +
        (if x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) then 1 else 0) := by
  rw [finsum_eq_sum_ite]
  rw [Finset.sum_eq_add (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A)))
    (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A)))]
  · rw [show IPCoefVal (cbrowE g idx) (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) = 1 by
        rw [coefVal_cbrow]; simp,
      show IPCoefVal (cbrowE g idx) (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) = 1 by
        rw [coefVal_cbrow]; simp]
  · intro h
    have := congrArg Prod.fst h
    simp at this
  · rintro ⟨t, v⟩ _ ⟨h1, h2⟩
    have : IPCoefVal (cbrowE g idx) (ot S t v) = 0 := by
      rw [coefVal_cbrow, if_neg]
      rintro ⟨ht, rfl⟩
      rcases ht with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    change (if x (ot S t v) then IPCoefVal (cbrowE g idx) (ot S t v) else 0) = 0
    rw [this]; simp
  · simp
  · simp

end RowSums

/-! ### The equivalence -/

section Main

theorem Vx_le (x : Out S A → Prop) (f : S.NF) (idx : Fin 3 → A) :
    Vx x f idx ≤ 2 ^ W S A - 1 := by
  rw [← sum_two_pow, ← sum_prk (S := S) (A := A) (fun i => 2 ^ i), Vx]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs <;> simp

theorem Vx_add_Cx (x : Out S A → Prop) (f : S.NF) (idx : Fin 3 → A)
    (h : ∀ j v, x (ot S (Tg.cnum f j) v) ↔ ¬ x (ot S (Tg.num f j) v)) :
    Vx x f idx + Cx x f idx = 2 ^ W S A - 1 := by
  rw [← sum_two_pow, ← sum_prk (S := S) (A := A) (fun i => 2 ^ i), Vx, Cx,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h]
  split_ifs <;> simp

theorem Vx_testBit (val : S.NF → (Fin 3 → A) → ℕ) (hval : ∀ f idx, val f idx < 2 ^ W S A)
    (x : Out S A → Prop)
    (hx : ∀ f j v, x (ot S (Tg.num f j) v) ↔ (val f (ix v)).testBit (prk (j : ℕ) (v 3) (v 4)))
    (f : S.NF) (idx : Fin 3 → A) : Vx x f idx = val f idx := by
  rw [← sum_testBit (hval f idx), ← sum_prk (S := S) (A := A)
    (fun i => if (val f idx).testBit i then 2 ^ i else 0), Vx]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [hx]
  simp

/-- **The program has a solution iff the system has one.** -/
theorem hasSol_iff : HasZeroOneSolution (Out S A) ↔ Solv S A := by
  constructor
  · rintro ⟨-, -, x, hx, hrows⟩
    -- complements
    have hcomp : ∀ f j v, x (ot S (Tg.cnum f j) v) ↔ ¬ x (ot S (Tg.num f j) v) := by
      intro f j v
      have hr : IPRow (crowE f j v) := by
        rw [ipRow_iff]; exact Or.inr (Or.inl ⟨f, j, rfl⟩)
      have := hrows _ hr
      rw [rowsum_crow, rhsVal_crow] at this
      by_cases h1 : x (ot S (Tg.num f j) v) <;> by_cases h2 : x (ot S (Tg.cnum f j) v) <;>
        simp [h1, h2] at this ⊢
    have hbcomp : ∀ g idx, x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) ↔
        ¬ x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) := by
      intro g idx
      have hr : IPRow (cbrowE g idx) := by
        rw [ipRow_iff]
        exact Or.inr (Or.inr ⟨⟨g, rfl⟩, m0_le, m0_le⟩)
      have := hrows _ hr
      rw [rowsum_cbrow, rhsVal_cbrow] at this
      by_cases h1 : x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) <;>
        by_cases h2 : x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) <;>
        simp [h1, h2] at this ⊢
    refine ⟨fun f idx => Vx x f idx, fun g idx => x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))),
      fun f idx => ?_, fun ρ ι hd => ?_⟩
    · show Vx x f idx < 2 ^ W S A
      have := Vx_le x f idx
      have : 1 ≤ 2 ^ W S A := Nat.one_le_two_pow
      omega
    · have hr : IPRow (rowE ρ ι) := by
        rw [ipRow_iff]
        refine Or.inl ⟨ρ, rfl, ?_, m0_le, m0_le⟩
        simpa [rowE, Dom] using hd
      have := hrows _ hr
      rw [rowsum x hx, rhsVal_row] at this
      rw [← this, lhs]
      congr 1
      · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun idx _ => ?_
        congr 1
        split_ifs
        · have := Vx_add_Cx x f idx (hcomp f)
          omega
        · rfl
      · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun idx _ => ?_
        rw [hbcomp]
        congr
  · rintro ⟨val, bt, hval, hrows⟩
    let x : Out S A → Prop := fun o => match o.1 with
      | .num f j => (val f (ix o.2)).testBit (prk (j : ℕ) (o.2 3) (o.2 4))
      | .cnum f j => ¬ (val f (ix o.2)).testBit (prk (j : ℕ) (o.2 3) (o.2 4))
      | .bit g => ((∀ a, o.2 3 ≤ a) ∧ ∀ a, o.2 4 ≤ a) ∧ bt g (ix o.2)
      | .cbit g => ((∀ a, o.2 3 ≤ a) ∧ ∀ a, o.2 4 ≤ a) ∧ ¬ bt g (ix o.2)
      | _ => False
    have hxn : ∀ f j v, x (ot S (Tg.num f j) v) ↔
        (val f (ix v)).testBit (prk (j : ℕ) (v 3) (v 4)) := fun _ _ _ => Iff.rfl
    have hxc : ∀ f j v, x (ot S (Tg.cnum f j) v) ↔ ¬ x (ot S (Tg.num f j) v) :=
      fun _ _ _ => Iff.rfl
    have hxb : ∀ g idx, x (ot S (Tg.bit g) (mkv idx (m0 A) (m0 A))) ↔ bt g idx := by
      intro g idx
      show (((∀ a, m0 A ≤ a) ∧ ∀ a, m0 A ≤ a) ∧ bt g (ix (mkv idx (m0 A) (m0 A)))) ↔ _
      simp [m0_le]
    have hxcb : ∀ g idx, x (ot S (Tg.cbit g) (mkv idx (m0 A) (m0 A))) ↔ ¬ bt g idx := by
      intro g idx
      show (((∀ a, m0 A ≤ a) ∧ ∀ a, m0 A ≤ a) ∧ ¬ bt g (ix (mkv idx (m0 A) (m0 A)))) ↔ _
      simp [m0_le]
    have hcol : ∀ o, x o → IPCol o := by
      rintro ⟨t, v⟩ h
      refine (ipCol_iff (ot S t v)).mpr ?_
      simp only [ot_fst, ot_snd]
      rcases t with _ | ⟨f, j⟩ | ⟨f, j⟩ | g | g | _ | _ | _
      · exact absurd h id
      · exact Or.inl ⟨f, j, rfl⟩
      · exact Or.inr (Or.inl ⟨f, j, rfl⟩)
      · exact Or.inr (Or.inr ⟨Or.inl ⟨g, rfl⟩, h.1⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨g, rfl⟩, h.1⟩)
      · exact absurd h id
      · exact absurd h id
      · exact absurd h id
    refine ⟨inferInstance, isLinOrd_ipLe, x, hcol, fun r hr => ?_⟩
    rcases (ipRow_iff r).mp hr with ⟨ρ, hρ, hd, h3, h4⟩ | ⟨f, j, hj⟩ | ⟨⟨g, hg⟩, h3, h4⟩
    · have hr' : r = rowE ρ (ix r.2) := by
        obtain ⟨t, v⟩ := r
        simp only at hρ
        subst hρ
        refine Prod.ext rfl ?_
        show v = mkv (ix v) (m0 A) (m0 A)
        have h3' : v 3 = m0 A := eq_m0 h3
        have h4' : v 4 = m0 A := eq_m0 h4
        conv_lhs => rw [← mkv_ix v]
        rw [h3', h4']
      rw [hr', rowsum x hcol, rhsVal_row, ← hrows ρ (ix r.2) hd, lhs]
      congr 1
      · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun idx _ => ?_
        have h1 := Vx_testBit val hval x hxn f idx
        have h2 := Vx_add_Cx x f idx (hxc f)
        rw [h1] at h2 ⊢
        congr 1
        split_ifs
        · omega
        · rfl
      · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun idx _ => ?_
        rw [hxb, hxcb]
        congr
    · obtain ⟨t, v⟩ := r
      simp only at hj
      subst hj
      show (∑ᶠ o ∈ {o | x o}, IPCoefVal (crowE f j v) o) = IPRhsVal (crowE f j v)
      rw [rowsum_crow, rhsVal_crow, hxc]
      by_cases h : x (ot S (Tg.num f j) v) <;> simp [h]
    · obtain ⟨t, v⟩ := r
      simp only at hg
      subst hg
      have hv : v = mkv (ix v) (m0 A) (m0 A) := by
        have h3' : v 3 = m0 A := eq_m0 h3
        have h4' : v 4 = m0 A := eq_m0 h4
        conv_lhs => rw [← mkv_ix v]
        rw [h3', h4']
      show (∑ᶠ o ∈ {o | x o}, IPCoefVal (ot S (Tg.cbrow g) v) o) = IPRhsVal (ot S (Tg.cbrow g) v)
      rw [hv]
      show (∑ᶠ o ∈ {o | x o}, IPCoefVal (cbrowE g (ix v)) o) = IPRhsVal (cbrowE g (ix v))
      rw [rowsum_cbrow, rhsVal_cbrow, hxb, hxcb]
      by_cases h : bt g (ix v) <;> simp [h]

end Main

end CF.IPGen
