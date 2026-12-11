import Proof.FrameHyp

/-!
# The interpreted structure is a yes-instance iff `δ₁ ⊆ γ₂`
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PF

namespace Gadget

variable {VK AK LK : Type} [DecidableEq VK] [DecidableEq AK] [DecidableEq LK]
  [Fintype VK] [Fintype AK] [Fintype LK] {G : Gadget VK AK LK}
  {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Counting the units of `k` -/

theorem card_filter_ord (p : Fin (S G A).card → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun x : G.M A => p (ordS G A x))).card := by
  apply Finset.card_nbij' (fun j => (ordS G A).symm j) (fun x => ordS G A x)
  · intro j hj; simpa using hj
  · intro x hx; simpa using hx
  · intro j _; simp
  · intro x _; simp

theorem kunit_tag (x : G.M A) : CMKunit x ↔ ∃ a, tag x = .kunit a := by
  rw [kunit_iff]
  rcases tag x <;> simp [Tag.sort]

/-- The atom of a unit of `k`. -/
noncomputable def toAtom (x : G.M A) : G.M A :=
  match tag x with
  | .kunit a => mkElt (.atom a) (co x)
  | _ => x

/-- The unit of `k` of an atom. -/
noncomputable def toKunit (T : G.M A) : G.M A :=
  match tag T with
  | .atom a => mkElt (.kunit a) (co T)
  | _ => T

theorem toAtom_eq {x : G.M A} {a : AK ⊕ VK} (h : tag x = .kunit a) :
    ∃ hd, toAtom x = elt (.atom a) (co x) hd ∧ G.isD1 a = true := by
  have hp : G.DomParts (tag x) (co x) := dom_parts (dom_of x)
  rw [h] at hp
  have hd : (G.domF (.atom a : Tag VK AK LK)).Realize (co x) :=
    (domF_iff _ _).mpr ⟨hp.1, hp.2.1⟩
  refine ⟨hd, ?_, hp.2.2⟩
  simp only [toAtom, h]; exact mkElt_of hd

theorem toKunit_eq {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) (hd1 : G.isD1 a = true) :
    ∃ hd, toKunit T = elt (.kunit a) (co T) hd := by
  have hp : G.DomParts (tag T) (co T) := dom_parts (dom_of T)
  rw [h] at hp
  have hd : (G.domF (.kunit a : Tag VK AK LK)).Realize (co T) :=
    (domF_iff _ _).mpr ⟨hp.1, hp.2, hd1⟩
  refine ⟨hd, ?_⟩
  simp only [toKunit, h]; exact mkElt_of hd

open Classical in
theorem card_kunit :
    (Finset.univ.filter (fun x : G.M A => CMKunit x)).card =
      (Finset.univ.filter (fun T : G.M A => IsD1A T)).card := by
  apply Finset.card_nbij' toAtom toKunit
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨a, ha⟩ := (kunit_tag x).mp hx
    obtain ⟨hd, he, h1⟩ := toAtom_eq ha
    exact ⟨a, by rw [he]; rfl, h1⟩
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hT ⊢
    obtain ⟨a, ha, h1⟩ := hT
    obtain ⟨hd, he⟩ := toKunit_eq ha h1
    exact (kunit_tag _).mpr ⟨a, by rw [he]; rfl⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    obtain ⟨a, ha⟩ := (kunit_tag x).mp hx
    obtain ⟨hd, he, h1⟩ := toAtom_eq ha
    rw [he]
    obtain ⟨hd', he'⟩ := toKunit_eq (T := elt (.atom a) (co x) hd) rfl h1
    rw [he']
    exact eq_of_tag_co ha.symm rfl
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hT
    obtain ⟨a, ha, h1⟩ := hT
    obtain ⟨hd, he⟩ := toKunit_eq ha h1
    rw [he]
    obtain ⟨hd', he', -⟩ := toAtom_eq (x := elt (.kunit a) (co T) hd) rfl
    rw [he']
    exact eq_of_tag_co ha.symm rfl

theorem pA_injOn (hG : G.Good) {T₁ T₂ : G.M A} (h₁ : IsD1A T₁) (h₂ : IsAtom T₂)
    (he : pA T₁ = pA T₂) : T₁ = T₂ := by
  obtain ⟨a₁, ha₁, hd₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  have hs := congrArg SREAtom.src he
  have ht := congrArg SREAtom.tgt he
  have hl := congrArg PG.lets he
  rw [pA_src hG.toOk ha₁, pA_src hG.toOk ha₂] at hs
  rw [pA_tgt hG.toOk ha₁, pA_tgt hG.toOk ha₂] at ht
  rw [lets_pA hG.toOk ha₁, lets_pA hG.toOk ha₂] at hl
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ (letL_ne hG.toOk ⟨a₁, ha₁⟩)
  have hn₂ : n ∈ letL T₂ := hl ▸ hn
  obtain ⟨ℓ₁, hℓ₁, rfl⟩ := (mem_letL' hG.toOk ⟨a₁, ha₁⟩ n).mp hn
  obtain ⟨ℓ₂, hℓ₂, he'⟩ := (mem_letL' hG.toOk ⟨a₂, ha₂⟩ _).mp hn₂
  have := rk_inj (letter_of_letE hG.toOk hℓ₁) (letter_of_letE hG.toOk hℓ₂) he'
  subst this
  exact atom_eq_of hG ⟨a₁, ha₁, hd₁⟩ ⟨a₂, ha₂⟩ (ordS_val_inj hs) (ordS_val_inj ht) hℓ₁ hℓ₂

theorem isD1A_iff (hG : G.Good) {T : G.M A} (hT : IsAtom T) :
    (pA T).src ∈ V1 G A ↔ IsD1A T := by
  obtain ⟨a, ha⟩ := hT
  rw [pA_src hG.toOk ha, mem_V1_ord, isD1V_srcOf hG ha]
  constructor
  · intro h; exact ⟨a, ha, h⟩
  · rintro ⟨a', ha', h⟩; rw [ha] at ha'; cases ha'; exact h

open Classical in
theorem At1_eq (hG : G.Good) :
    PG.At1 (gam (G := G) (A := A)) (V1 G A) =
      (Finset.univ.filter (fun T : G.M A => IsD1A T)).image pA := by
  ext β
  simp only [PG.At1, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hβ, hv⟩
    obtain ⟨T, hT, rfl⟩ := (mem_gam_atoms hG.toOk β).mp hβ
    exact ⟨T, (isD1A_iff hG hT).mp hv, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    have hTa : IsAtom T := let ⟨a, ha, _⟩ := hT; ⟨a, ha⟩
    exact ⟨(mem_gam_atoms hG.toOk _).mpr ⟨T, hTa, rfl⟩, (isD1A_iff hG hTa).mpr hT⟩

theorem k_eq (hG : G.Good) :
    (elems (S G A) (U (S G A) cmKunit)).length = (PG.At1 (gam (G := G) (A := A)) (V1 G A)).card := by
  classical
  rw [PP.length_elems, card_filter_ord, At1_eq hG, Finset.card_image_of_injOn]
  · rw [← card_kunit]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact U_S cmKunit x
  · intro T₁ h₁ T₂ h₂ he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h₁ h₂
    exact pA_injOn hG h₁ (let ⟨a, ha, _⟩ := h₂; ⟨a, ha⟩) he

/-! ### Containment, on the elements -/

theorem pA_mem (hG : G.Good) {T : G.M A} (hT : IsAtom T) : pA T ∈ (gam (G := G) (A := A)).atoms :=
  (mem_gam_atoms hG.toOk _).mpr ⟨T, hT, rfl⟩

theorem rk_mem_letL (hG : G.Good) {T ℓ : G.M A} (hT : IsAtom T) (h : LetE T ℓ) :
    rk ℓ ∈ PG.lets (pA T) := by
  obtain ⟨a, ha⟩ := hT
  rw [lets_pA hG.toOk ha]
  exact (mem_letL' hG.toOk ⟨a, ha⟩ _).mpr ⟨ℓ, h, rfl⟩

theorem contained_iff (hG : G.Good) :
    PG.Contained (gam (G := G) (A := A)) (V1 G A) ↔ ContainedE G A := by
  classical
  have isAtom_of : ∀ {T : G.M A}, IsD1A T → IsAtom T := fun ⟨a, ha, _⟩ => ⟨a, ha⟩
  constructor
  · intro hc χ hχ
    let ν : SREAtom → ℕ := fun α =>
      if h : ∃ T, IsD1A T ∧ pA T = α then rk (χ h.choose) else 0
    have hν : ∀ T : G.M A, IsD1A T → ν (pA T) = rk (χ T) := by
      intro T hT
      have h : ∃ T', IsD1A T' ∧ pA T' = pA T := ⟨T, hT, rfl⟩
      simp only [ν, dif_pos h]
      rw [pA_injOn hG h.choose_spec.1 (isAtom_of hT) h.choose_spec.2]
    obtain ⟨h, hh⟩ := hc ν (by
      intro β hβ hv
      obtain ⟨T, hT, rfl⟩ := (mem_gam_atoms hG.toOk β).mp hβ
      have hd := (isD1A_iff hG hT).mp hv
      rw [hν T hd]
      exact rk_mem_letL hG hT (hχ T hd))
    refine ⟨fun x => if hx : h (ordS G A x).val < (S G A).card then
      (ordS G A).symm ⟨_, hx⟩ else x, fun T hT hnd => ?_⟩
    obtain ⟨β, hβ, hβv, hs, ht, hl⟩ := hh (pA T) (pA_mem hG hT)
      (fun hv => hnd ((isD1A_iff hG hT).mp hv))
    obtain ⟨T', hT', rfl⟩ := (mem_gam_atoms hG.toOk β).mp hβ
    have hd := (isD1A_iff hG hT').mp hβv
    obtain ⟨a, ha⟩ := hT
    obtain ⟨a', ha'⟩ := hT'
    rw [pA_src hG.toOk ha', pA_src hG.toOk ha] at hs
    rw [pA_tgt hG.toOk ha', pA_tgt hG.toOk ha] at ht
    refine ⟨T', hd, ?_, ?_, ?_⟩
    · have hlt : h (ordS G A (srcOf T)).val < (S G A).card := hs ▸ (ordS G A (srcOf T')).isLt
      simp only [dif_pos hlt]
      apply (ordS G A).injective
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext hs
    · have hlt : h (ordS G A (tgtOf T)).val < (S G A).card := ht ▸ (ordS G A (tgtOf T')).isLt
      simp only [dif_pos hlt]
      apply (ordS G A).injective
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext ht
    · rw [hν T' hd, lets_pA hG.toOk ha] at hl
      obtain ⟨ℓ, hℓ, he⟩ := (mem_letL' hG.toOk ⟨a, ha⟩ _).mp hl
      rw [rk_inj (letter_of_letE hG.toOk (hχ T' hd)) (letter_of_letE hG.toOk hℓ) he]
      exact hℓ
  · intro hc ν hν
    have key : ∀ T : G.M A, IsD1A T → ∃ ℓ : G.M A, LetE T ℓ ∧ rk ℓ = ν (pA T) := by
      intro T hT
      have hm := hν (pA T) (pA_mem hG (isAtom_of hT)) ((isD1A_iff hG (isAtom_of hT)).mpr hT)
      obtain ⟨a, ha, -⟩ := hT
      rw [lets_pA hG.toOk ha] at hm
      obtain ⟨ℓ, hℓ, he⟩ := (mem_letL' hG.toOk ⟨a, ha⟩ _).mp hm
      exact ⟨ℓ, hℓ, he.symm⟩
    let χ : G.M A → G.M A := fun T =>
      if h : ∃ ℓ, LetE T ℓ ∧ rk ℓ = ν (pA T) then h.choose else T
    have hχ : ∀ T : G.M A, IsD1A T → LetE T (χ T) ∧ rk (χ T) = ν (pA T) := by
      intro T hT
      have h := key T hT
      simp only [χ, dif_pos h]
      exact h.choose_spec
    obtain ⟨H, hH⟩ := hc χ (fun T hT => (hχ T hT).1)
    refine ⟨fun n => if hn : n < (S G A).card then (ordS G A (H ((ordS G A).symm ⟨n, hn⟩))).val
      else 0, ?_⟩
    intro α hα hv
    obtain ⟨T, hT, rfl⟩ := (mem_gam_atoms hG.toOk α).mp hα
    have hnd : ¬IsD1A T := fun hd => hv ((isD1A_iff hG hT).mpr hd)
    obtain ⟨T', hT', hs, ht, hl⟩ := hH T hT hnd
    refine ⟨pA T', pA_mem hG (isAtom_of hT'), (isD1A_iff hG (isAtom_of hT')).mpr hT', ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hT
      obtain ⟨a', ha', -⟩ := hT'
      rw [pA_src hG.toOk ha', pA_src hG.toOk ha]
      beta_reduce
      rw [dif_pos (ordS G A (srcOf T)).isLt, Fin.eta, Equiv.symm_apply_apply, hs]
    · obtain ⟨a, ha⟩ := hT
      obtain ⟨a', ha', -⟩ := hT'
      rw [pA_tgt hG.toOk ha', pA_tgt hG.toOk ha]
      beta_reduce
      rw [dif_pos (ordS G A (tgtOf T)).isLt, Fin.eta, Equiv.symm_apply_apply, ht]
    · rw [← (hχ T' hT').2]
      exact rk_mem_letL hG hT hl

/-! ### The end-to-end statement -/

theorem yes_iff (hG : G.Good) (q : Param) :
    (wellFormed q ⊓ problem q) (G.M A) ↔ ContainedE G A := by
  rw [DecisionProblem.min_holds]
  rw [and_iff_right (wellFormed_M hG.toOk q)]
  change Spec.Holds q (G.M A) ↔ _
  rw [holds_iff_of_isOrd (ord G A) isOrd_ord q]
  change IsYes q (parse (S G A)) ↔ _
  rw [parse_eq, PG.isYes_iff q _ rfl (hyp hG) (k_eq hG), contained_iff hG]

end Gadget

end PF
