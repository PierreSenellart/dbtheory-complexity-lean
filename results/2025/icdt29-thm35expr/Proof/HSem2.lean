import Proof.HSem

/-!
# Hardness: atoms, rules and symbols of the constructed program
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

theorem link_cases {R : LinkR} {p o : Tag × (Fin 3 → A)} (h : LinkL R p o) :
    ∃ s, p.1 ∈ srcs R o.1 ∧ lk R p.1 = some (o.1, s) ∧ o.2 = selC s p.2 := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨s, lk_inv hs, hs, he⟩

theorem link_of {R : LinkR} {p o : Tag × (Fin 3 → A)} {s : SelT} (hs : lk R p.1 = some (o.1, s))
    (he : o.2 = selC s p.2) : LinkL R p o := ⟨s, hs, he⟩

theorem link_target {R : LinkR} {p o : Tag × (Fin 3 → A)} {t' : Tag} {s : SelT}
    (hs : lk R p.1 = some (t', s)) : LinkL R p o ↔ o = (t', selC s p.2) := by
  constructor
  · rintro ⟨s', hs', he⟩
    rw [hs, Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨h1, rfl⟩ := hs'
    exact Prod.ext h1.symm he
  · rintro rfl; exact ⟨s, hs, rfl⟩

/-- The values of the factors of `0`. -/
theorem infix_zero {l : List ℕ} (h : l <:+: [0]) : l = [] ∨ l = [0] := by
  have hl := h.length_le
  simp only [List.length_singleton] at hl
  rcases Nat.lt_or_ge l.length 1 with h1 | h1
  · left; exact List.length_eq_zero_iff.mp (by omega)
  · right
    obtain ⟨a, ha⟩ : ∃ a, l = [a] := List.length_eq_one_iff.mp (by omega)
    subst ha
    have := h.subset (List.mem_singleton_self a)
    rw [List.mem_singleton] at this
    rw [this]

section Units

variable (hq : QsatWf A)
include hq

/-- A position has no unit. -/
theorem cntA_units_pos {p : Out A} (hp : sortT p.1.1 = 8) : cntA (UnitOf · p) = 0 := by
  rw [cntA_eq_zero (out_wf hq)]
  intro e he
  obtain ⟨s, hs, -⟩ := (out_unitOf).mp he
  rcases lk_unitOf_target hs with h | h | h <;> rw [h] at hp <;> exact absurd hp (by decide)

/-- A position that holds no variable. -/
theorem noVar_of {p : Out A} (h1 : lk posVar p.1.1 = none) (h2 : p.1.1 ≠ tPN0)
    (h3 : p.1.1 ≠ tPN1) : ¬ ∃ v, PosVar p v := by
  rintro ⟨v, hv⟩
  rcases (out_posVar).mp hv with ⟨s, hs, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [h1] at hs; cases hs
  · exact h2 h
  · exact h3 h

/-- The image of a single position. -/
theorem imgA_single {o p : Out A} (θ : Out A → List ℕ) (h : posL o = [p]) :
    imgA θ o = imgP θ p := by
  rw [imgA_eq, h, List.flatMap_singleton]

theorem imgA_nil {o : Out A} (θ : Out A → List ℕ) (h : posL o = []) : imgA θ o = [] := by
  rw [imgA_eq, h, List.flatMap_nil]

theorem posL_nil {o : Out A} {t' : Tag} (ht : o.1.1 = t') (hl : srcs posOf t' = []) :
    posL o = [] := by
  rw [posL, ordList_eq_nil (out_wf hq)]
  intro p hp
  have := link_inv (ht ▸ hl) ((out_posOf).mp hp)
  simp at this

theorem posL_single {o : Out A} {t' tP : Tag} {sP : SelT} {cp : Fin 3 → A} (ht : o.1.1 = t')
    (hl : srcs posOf t' = [tP]) (hP : lk posOf tP = some (t', sP)) (hcp : DomL tP cp)
    (hc : ∀ c, DomL tP c → (o.1.2 = selC sP c ↔ c = cp)) : posL o = [mkD tP cp] := by
  refine ordList_eq (out_wf hq) (List.pairwise_singleton _ _) fun p => ?_
  rw [List.mem_singleton, out_posOf]
  constructor
  · rintro rfl
    rw [mkD_val hcp]
    refine ⟨sP, by rw [ht]; exact hP, (hc cp hcp).mpr rfl⟩
  · intro h
    obtain ⟨h1, h2⟩ := link_inv1 (ht ▸ hl) (ht ▸ hP) h
    have hdp : DomL tP p.1.2 := h1 ▸ p.2
    exact out_ext (by rw [mkD_val hcp, ← (hc _ hdp).mp h2]; exact Prod.ext h1 rfl)

end Units

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ### Valuations as tuples -/

/-- The value of a truth value. -/
noncomputable def bv (b : Prop) : List ℕ := if b then [0] else []

theorem bv_infix (b : Prop) : bv b <:+: [0] := by
  unfold bv; split
  · exact List.infix_refl _
  · exact List.nil_infix

theorem bv_eq_iff (b : Prop) : bv b = [0] ↔ b := by
  unfold bv; split <;> simp_all

/-- The tuple of a valuation. -/
noncomputable def tup (τ : A → Prop) : List (List ℕ) := (sortedV A).map fun y => bv (τ y)

theorem valsUpd_one (θ : Out A → List ℕ) (x : A) :
    valsUpd θ x [0] = valsUpd θ x (bv (true = true)) := by simp [bv]

theorem valsUpd_nil (θ : Out A → List ℕ) (x : A) :
    valsUpd θ x [] = valsUpd θ x (bv (false = true)) := by simp [bv]

theorem tup_inj {τ τ' : A → Prop} (h : tup τ = tup τ') {y : A} (hy : IsQVar y) : τ y ↔ τ' y := by
  have hm : y ∈ sortedV A := mem_sortedV.mpr hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have := congrArg (fun l => l[i]?) h
  simp only [tup, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.some.injEq] at this
  rw [← bv_eq_iff (τ _), this, bv_eq_iff]

/-- The valuation of the values of the variables. -/
def valOf (θ : Out A → List ℕ) : A → Prop := fun y => θ (xv y) = [0]

theorem vals_eq_tup {θ : Out A → List ℕ} (hf : ∀ v, θ v <:+: [0]) : vals θ = tup (valOf θ) := by
  rw [vals, tup]
  refine List.map_congr_left fun y _ => ?_
  rcases infix_zero (hf (xv y)) with h | h <;> simp [bv, valOf, h]

theorem valsUpd_eq_tup {θ : Out A → List ℕ} (hf : ∀ v, θ v <:+: [0]) (x : A) (b : Bool) :
    valsUpd θ x (bv (b = true)) = tup (qUpd (valOf θ) x b) := by
  rw [valsUpd, tup]
  refine List.map_congr_left fun y _ => ?_
  by_cases hyx : y = x
  · subst hyx; simp [qUpd]
  · rw [if_neg hyx]
    rcases infix_zero (hf (xv y)) with h | h <;> simp [bv, valOf, qUpd, h, hyx]

/-- The values given by a valuation `τ` (and the truth value `b` of `Y₀`). -/
noncomputable def thetaOf (τ : A → Prop) (b : Prop) : Out A → List ℕ := fun v =>
  if v.1.1 = tX then bv (τ (v.1.2 0)) else if v.1.1 = tU then [0] else
  if v.1.1 = tY0 then bv b else if v.1.1 = tY1 then [0] else []

theorem thetaOf_infix (τ : A → Prop) (b : Prop) (v : Out A) : thetaOf τ b v <:+: [0] := by
  unfold thetaOf
  split
  · exact bv_infix _
  split
  · exact List.infix_refl _
  split
  · exact bv_infix _
  split
  · exact List.infix_refl _
  · exact List.nil_infix

section Theta

variable (hq : QsatWf A)
include hq

theorem thetaOf_xv (τ : A → Prop) (b : Prop) {y : A} (hy : IsQVar y) :
    thetaOf τ b (xv y) = bv (τ y) := by
  rw [thetaOf, xv_val hq hy]; simp

theorem thetaOf_uv (τ : A → Prop) (b : Prop) : thetaOf τ b uv = [0] := by
  rw [thetaOf, uv_val hq]; simp

theorem thetaOf_y0 (τ : A → Prop) (b : Prop) : thetaOf τ b y0v = bv b := by
  rw [thetaOf, y0v_val hq]; simp

theorem thetaOf_y1 (τ : A → Prop) (b : Prop) : thetaOf τ b y1v = [0] := by
  rw [thetaOf, y1v_val hq]; simp

theorem thetaOf_univ (τ : A → Prop) (b : Prop) {u : Out A} (hu : IsUniv u) :
    thetaOf τ b u = [0] := by
  rw [thetaOf]; simp [out_isUniv.mp hu]

theorem vals_thetaOf (τ : A → Prop) (b : Prop) : vals (thetaOf τ b) = tup τ := by
  rw [vals, tup]
  exact List.map_congr_left fun y hy => thetaOf_xv hq τ b (mem_sortedV.mp hy)

theorem valsUpd_thetaOf (τ : A → Prop) (b : Prop) (x : A) (e : Bool) :
    valsUpd (thetaOf τ b) x (bv (e = true)) = tup (qUpd τ x e) := by
  rw [valsUpd, tup]
  refine List.map_congr_left fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp [qUpd]
  · rw [if_neg hyx, thetaOf_xv hq τ b (mem_sortedV.mp hy)]
    simp [qUpd, hyx]

end Theta

/-! ### QSAT: congruences -/

theorem qsatMatrix_congr' {τ τ' : A → Prop} (h : ∀ y : A, IsQVar y → (τ y ↔ τ' y))
    (hm : QsatMatrix τ) : QsatMatrix τ' := by
  intro c hc
  obtain ⟨x, hx, hlit⟩ := hm c hc
  refine ⟨x, hx, ?_⟩
  rcases hlit with ⟨hp, hv⟩ | ⟨hn, hv⟩
  · exact Or.inl ⟨hp, (h x hx).mp hv⟩
  · exact Or.inr ⟨hn, fun hv' => hv ((h x hx).mpr hv')⟩

theorem qsatWins_congr' {D τ : A → Prop} (h : QsatWins D τ) :
    ∀ τ' : A → Prop, (∀ y : A, D y → (τ y ↔ τ' y)) → QsatWins D τ' := by
  induction h with
  | leaf hD hm => exact fun τ' hτ => .leaf hD (qsatMatrix_congr' (fun y hy => hτ y (hD y hy)) hm)
  | @ex D τ x hx hq b _ ih =>
    refine fun τ' hτ => .ex hx hq b (ih _ fun y hy => ?_)
    by_cases hyx : y = x
    · subst hyx
      exact (qUpd_self τ y b).trans (qUpd_self τ' y b).symm
    · rw [qUpd_ne τ b hyx, qUpd_ne τ' b hyx]
      exact hτ y (hy.resolve_left hyx)
  | @all D τ x hx hq _ ih =>
    refine fun τ' hτ => .all hx hq fun b => (ih b _ fun y hy => ?_)
    by_cases hyx : y = x
    · subst hyx
      exact (qUpd_self τ y b).trans (qUpd_self τ' y b).symm
    · rw [qUpd_ne τ b hyx, qUpd_ne τ' b hyx]
      exact hτ y (hy.resolve_left hyx)

end FCProof
