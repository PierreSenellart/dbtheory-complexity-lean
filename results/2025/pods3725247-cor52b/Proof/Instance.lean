import Proof.Present

/-!
# The instance read from the interpreted structure
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc

variable {P : Param} {A : Type} [Language.sat.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

omit [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem nkOf_eq_none {o : Option (Node A)} : nkOf o = .none ↔ o = none := by
  rcases o with _ | (a | a | a) <;> simp [nkOf]

omit [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem lkOf_eq_none {o : Option (A × Bool)} : lkOf o = .none ↔ o = none := by
  rcases o with _ | ⟨a, _ | _⟩ <;> simp [lkOf]

omit [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem patK_kindOf_projV_full (S : Pat) (τ : Trip A) : patK (kindOf (projV S (full τ))) = S := by
  obtain ⟨X, ℓ, Z⟩ := τ
  obtain ⟨s1, s2, s3⟩ := S
  rcases X with x | x | x <;> rcases ℓ with ⟨y, _ | _⟩ <;> rcases Z with z | z | z <;>
    cases s1 <;> cases s2 <;> cases s3 <;> rfl

omit [Language.sat.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem val_eq_of_proj {h : Fin P.q.length} {π π' : Val A} (hπ : patK (kindOf π) = shp P h)
    (hπ' : patK (kindOf π') = shp P h)
    (hall : ∀ u ∈ P.q[h].args, projV (pat P u) π = projV (pat P u) π') : π = π' := by
  obtain ⟨a, b, c⟩ := π
  obtain ⟨a', b', c'⟩ := π'
  have e1 : (nkOf a != NK.none) = (shp P h).1 := congrArg Prod.fst hπ
  have e2 : (lkOf b != LK.none) = (shp P h).2.1 := congrArg (fun v => v.2.1) hπ
  have e3 : (nkOf c != NK.none) = (shp P h).2.2 := congrArg (fun v => v.2.2) hπ
  have e1' : (nkOf a' != NK.none) = (shp P h).1 := congrArg Prod.fst hπ'
  have e2' : (lkOf b' != LK.none) = (shp P h).2.1 := congrArg (fun v => v.2.1) hπ'
  have e3' : (nkOf c' != NK.none) = (shp P h).2.2 := congrArg (fun v => v.2.2) hπ'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · by_cases hs : (shp P h).1 = true
    · obtain ⟨u, hu, hpu⟩ : ∃ u ∈ P.q[h].args, (pat P u).1 = true := by
        simpa [shp] using hs
      have := congrArg Prod.fst (hall u hu)
      simpa [projV, hpu] using this
    · have h1 : nkOf a = .none := by
        have := e1.trans (Bool.eq_false_iff.mpr hs); simpa using this
      have h1' : nkOf a' = .none := by
        have := e1'.trans (Bool.eq_false_iff.mpr hs); simpa using this
      simp only
      rw [nkOf_eq_none.mp h1, nkOf_eq_none.mp h1']
  · by_cases hs : (shp P h).2.1 = true
    · obtain ⟨u, hu, hpu⟩ : ∃ u ∈ P.q[h].args, (pat P u).2.1 = true := by
        simpa [shp] using hs
      have := congrArg (fun v => v.2.1) (hall u hu)
      simpa [projV, hpu] using this
    · have h1 : lkOf b = .none := by
        have := e2.trans (Bool.eq_false_iff.mpr hs); simpa using this
      have h1' : lkOf b' = .none := by
        have := e2'.trans (Bool.eq_false_iff.mpr hs); simpa using this
      simp only
      rw [lkOf_eq_none.mp h1, lkOf_eq_none.mp h1']
  · by_cases hs : (shp P h).2.2 = true
    · obtain ⟨u, hu, hpu⟩ : ∃ u ∈ P.q[h].args, (pat P u).2.2 = true := by
        simpa [shp] using hs
      have := congrArg (fun v => v.2.2) (hall u hu)
      simpa [projV, hpu] using this
    · have h1 : nkOf c = .none := by
        have := e3.trans (Bool.eq_false_iff.mpr hs); simpa using this
      have h1' : nkOf c' = .none := by
        have := e3'.trans (Bool.eq_false_iff.mpr hs); simpa using this
      simp only
      rw [nkOf_eq_none.mp h1, nkOf_eq_none.mp h1']

/-! ### Real facts -/

/-- The gadget database, with the values encoded by their bits. -/
noncomputable def FSP (P : Param) (A : Type) [Language.sat.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] : Set (ℕ × List ℕ) :=
  gFS (cnfOf A) P.keys P.q (cF P) (cG P) (enc P A)

/-- The element of a real fact. -/
noncomputable def realElem (h : Fin P.q.length) (τ : Trip A) (hτ : Emb (cnfOf A) τ)
    (hne : (cnfOf A).NoEmpty) : XM P A :=
  ⟨(.fct h (kindOf (projV (shp P h) (full τ))), coordsOf (b0 A) (projV (shp P h) (full τ))),
    (dom_fct h _ _).mpr ⟨patK_kindOf_projV_full _ _, canon_coordsOf _ _,
      ⟨τ, hτ, (decode_kindOf _ _).symm⟩, hne⟩⟩

theorem content_fct_eq {x : XM P A} {h : Fin P.q.length} {k : Kind} (hx : x.1.1 = .fct h k)
    {τ : Trip A} (hτ : projV (shp P h) (full τ) = decode k x.1.2) :
    content P A x = ((gfact P.keys P.q (cF P) (cG P) (enc P A) h τ).1,
      (gfact P.keys P.q (cF P) (cG P) (enc P A) h τ).2, annB P A) := by
  obtain ⟨⟨t, w⟩, hxd⟩ := x
  obtain rfl : t = .fct h k := hx
  simp only [content, gfact, Prod.mk.injEq, true_and, and_true]
  apply List.map_congr_left
  intro u hu
  rw [← hτ, projV_projV (pat_le_shp P hu), theta_eq]

theorem content_realElem (h : Fin P.q.length) (τ : Trip A) (hτ : Emb (cnfOf A) τ)
    (hne : (cnfOf A).NoEmpty) :
    content P A (realElem h τ hτ hne) = ((gfact P.keys P.q (cF P) (cG P) (enc P A) h τ).1,
      (gfact P.keys P.q (cF P) (cG P) (enc P A) h τ).2, annB P A) :=
  content_fct_eq (x := realElem h τ hτ hne) rfl (by simp [realElem, decode_kindOf])

theorem fct_content {x : XM P A} {h : Fin P.q.length} {k : Kind} (hx : x.1.1 = .fct h k) :
    ∃ τ, Emb (cnfOf A) τ ∧ content P A x = ((gfact P.keys P.q (cF P) (cG P) (enc P A) h τ).1,
      (gfact P.keys P.q (cF P) (cG P) (enc P A) h τ).2, annB P A) := by
  have hd := x.2
  rw [hx] at hd
  obtain ⟨-, -, ⟨τ, hτ, he⟩, -⟩ := (dom_fct h k _).mp hd
  exact ⟨τ, hτ, content_fct_eq hx he⟩

theorem fct_noEmpty {x : XM P A} {h : Fin P.q.length} {k : Kind} (hx : x.1.1 = .fct h k) :
    (cnfOf A).NoEmpty := by
  have hd := x.2
  rw [hx] at hd
  exact ((dom_fct h k _).mp hd).2.2.2

theorem cnt_content {x : XM P A} {i : Fin (NC P)} (hx : x.1.1 = .cnt i) :
    content P A x = (P.q[cF P].rel, List.replicate P.q[cF P].args.length (2 ^ (i : ℕ)), 0) := by
  obtain ⟨⟨t, w⟩, hxd⟩ := x
  simp only at hx
  subst hx
  rfl

theorem arF_pos : 0 < P.q[cF P].args.length := by
  have := (P.keysValid _ (List.getElem_mem (l := P.q) (cF P).isLt))
  simp only [Fin.getElem_fin] at this ⊢
  omega

theorem enc_ge (v : Val A) : ∀ i : Fin (NC P), 2 ^ (i : ℕ) ≠ enc P A v := by
  intro i h
  unfold enc at h
  have h1 := Nat.pow_right_injective (le_refl 2) h
  have h2 := rank_ge_of_not_cnt (P := P) (A := A) (x := valElem v) (by
    intro j hj; simp [valElem] at hj)
  have := i.isLt
  omega

/-- Distinct fact elements give distinct facts. -/
theorem content_inj {x y : XM P A} (hx : IsFactTag P x.1.1) (hy : IsFactTag P y.1.1)
    (h1 : (content P A x).1 = (content P A y).1) (h2 : (content P A x).2.1 = (content P A y).2.1) :
    x = y := by
  have hsjf := P.selfJoinFree
  rcases hxt : x.1.1 with i | ⟨h, k⟩ | k <;> rw [hxt] at hx
  · rcases hyt : y.1.1 with i' | ⟨h', k'⟩ | k' <;> rw [hyt] at hy
    · rw [cnt_content hxt, cnt_content hyt] at h2
      have := congrArg (fun l => l[0]?) h2
      simp only [List.getElem?_replicate, arF_pos, ↓reduceIte, Option.some.injEq] at this
      have := Nat.pow_right_injective (le_refl 2) this
      rw [eq_cElem hxt, eq_cElem hyt, Fin.ext this]
    · exfalso
      rw [cnt_content hxt] at h1 h2
      obtain ⟨τ, -, hc⟩ := fct_content hyt
      rw [hc] at h1 h2
      simp only [gfact] at h1 h2
      have hh := rel_inj hsjf h1
      subst hh
      have := congrArg (fun l => l[0]?) h2
      have hlen := arF_pos (P := P)
      simp only [List.getElem?_replicate, hlen, ↓reduceIte, List.getElem?_map,
        List.getElem?_eq_getElem hlen, Option.map_some, Option.some.injEq] at this
      exact enc_ge _ i this
    · exact absurd hy id
  · rcases hyt : y.1.1 with i' | ⟨h', k'⟩ | k' <;> rw [hyt] at hy
    · exfalso
      rw [cnt_content hyt] at h1 h2
      obtain ⟨τ, -, hc⟩ := fct_content hxt
      rw [hc] at h1 h2
      simp only [gfact] at h1 h2
      have hh := rel_inj hsjf h1.symm
      subst hh
      have := congrArg (fun l => l[0]?) h2
      have hlen := arF_pos (P := P)
      simp only [List.getElem?_replicate, hlen, ↓reduceIte, List.getElem?_map,
        List.getElem?_eq_getElem hlen, Option.map_some, Option.some.injEq] at this
      exact enc_ge _ i' this.symm
    · obtain ⟨⟨tx, wx⟩, hxd⟩ := x
      obtain ⟨⟨ty, wy⟩, hyd⟩ := y
      simp only at hxt hyt
      subst hxt hyt
      have hh : h = h' := rel_inj hsjf h1
      subst hh
      have dx := (dom_fct h k wx).mp hxd
      have dy := (dom_fct h k' wy).mp hyd
      simp only [content] at h2
      have hall : ∀ u ∈ P.q[h].args, projV (pat P u) (decode k wx) =
          projV (pat P u) (decode k' wy) := by
        intro u hu
        exact enc_injective P A (List.map_inj_left.mp h2 u hu)
      have hπ := val_eq_of_proj (P := P) (h := h) (by rw [kindOf_decode]; exact dx.1)
        (by rw [kindOf_decode]; exact dy.1) hall
      obtain ⟨rfl, rfl⟩ := decode_inj dx.2.1 dy.2.1 hπ
      rfl
    · exact absurd hy id
  · exact absurd hx id

end Proof
