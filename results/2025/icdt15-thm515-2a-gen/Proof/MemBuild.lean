import Proof.MemExtract

/-!
# From a homomorphism of the product to a satisfied kernel
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec
open Classical

section Build

variable {A : Type} [Spec.L.Structure A] [Fintype A]

/-- Vectors of elements, one per factor. -/
abbrev Vec (A : Type) [Spec.L.Structure A] [Fintype A] : Type := Ix A → A

/-- The number of invented values. -/
noncomputable def mB (A : Type) [Spec.L.Structure A] [Fintype A] : ℕ :=
  Fintype.card (Vec A ⊕ Vec A)

noncomputable def enumB : Fin (mB A) ≃ (Vec A ⊕ Vec A) := (Fintype.equivFin _).symm

noncomputable def nPt (u : Vec A) : A ⊕ Fin (mB A) := Sum.inr (enumB.symm (Sum.inl u))
noncomputable def cPt (F : Vec A) : A ⊕ Fin (mB A) := Sum.inr (enumB.symm (Sum.inr F))

theorem nPt_inj {u u' : Vec A} (h : nPt u = nPt u') : u = u' := by
  unfold nPt at h
  exact Sum.inl.inj (enumB.symm.injective (Sum.inr.inj h))

theorem cPt_inj {u u' : Vec A} (h : cPt u = cPt u') : u = u' := by
  unfold cPt at h
  exact Sum.inr.inj (enumB.symm.injective (Sum.inr.inj h))

theorem nPt_ne_cPt (u F : Vec A) : nPt u ≠ cPt F := by
  unfold nPt cPt
  intro h
  have := enumB.symm.injective (Sum.inr.inj h)
  cases this

variable (img : Vec A → A)

/-- The guessed relations. -/
def rhoB : memBlock.Assignment (A ⊕ Fin (mB A)) := fun i => match i with
  | .ne => fun (w : Fin 1 → A ⊕ Fin (mB A)) => ∃ u, w 0 = nPt u
  | .me => fun (w : Fin 1 → A ⊕ Fin (mB A)) => ∃ F, w 0 = cPt F
  | .val => fun (w : Fin 3 → A ⊕ Fin (mB A)) => ∃ u a, ∃ hi : SQry a ∨ SPosEx a,
      w 0 = nPt u ∧ w 1 = Sum.inl a ∧ w 2 = Sum.inl (u ⟨a, hi⟩)
  | .ch => fun (w : Fin 3 → A ⊕ Fin (mB A)) => ∃ F a, ∃ hi : SQry a ∨ SPosEx a,
      w 0 = cPt F ∧ w 1 = Sum.inl a ∧ w 2 = Sum.inl (F ⟨a, hi⟩)
  | .hh => fun (w : Fin 2 → A ⊕ Fin (mB A)) => ∃ u, w 0 = nPt u ∧ w 1 = Sum.inl (img u)

theorem rhoB_ne (x : A ⊕ Fin (mB A)) : rhoB img .ne ![x] ↔ ∃ u, x = nPt u := Iff.rfl
theorem rhoB_me (x : A ⊕ Fin (mB A)) : rhoB img .me ![x] ↔ ∃ F, x = cPt F := Iff.rfl
theorem rhoB_val (u : Vec A) (i y : A ⊕ Fin (mB A)) :
    rhoB img .val ![nPt u, i, y] ↔ ∃ a, ∃ hi : SQry a ∨ SPosEx a,
      i = Sum.inl a ∧ y = Sum.inl (u ⟨a, hi⟩) := by
  change (∃ u' a, ∃ hi : SQry a ∨ SPosEx a, nPt u = nPt u' ∧ i = Sum.inl a ∧
    y = Sum.inl (u' ⟨a, hi⟩)) ↔ _
  constructor
  · rintro ⟨u', a, hi, he, hi', hy⟩
    cases nPt_inj he
    exact ⟨a, hi, hi', hy⟩
  · rintro ⟨a, hi, hi', hy⟩; exact ⟨u, a, hi, rfl, hi', hy⟩
theorem rhoB_val_cPt (F : Vec A) (i y : A ⊕ Fin (mB A)) : ¬ rhoB img .val ![cPt F, i, y] := by
  rintro ⟨u', a, hi, he, -, -⟩
  exact nPt_ne_cPt u' F he.symm
theorem rhoB_val_inl (b : A) (i y : A ⊕ Fin (mB A)) :
    ¬ rhoB img .val ![Sum.inl b, i, y] := by
  rintro ⟨u', a, hi, he, -, -⟩
  exact Sum.inl_ne_inr he
theorem rhoB_ch (F : Vec A) (i y : A ⊕ Fin (mB A)) :
    rhoB img .ch ![cPt F, i, y] ↔ ∃ a, ∃ hi : SQry a ∨ SPosEx a,
      i = Sum.inl a ∧ y = Sum.inl (F ⟨a, hi⟩) := by
  change (∃ F' a, ∃ hi : SQry a ∨ SPosEx a, cPt F = cPt F' ∧ i = Sum.inl a ∧
    y = Sum.inl (F' ⟨a, hi⟩)) ↔ _
  constructor
  · rintro ⟨F', a, hi, he, hi', hy⟩
    cases cPt_inj he
    exact ⟨a, hi, hi', hy⟩
  · rintro ⟨a, hi, hi', hy⟩; exact ⟨F, a, hi, rfl, hi', hy⟩
theorem rhoB_hh (u : Vec A) (y : A ⊕ Fin (mB A)) :
    rhoB img .hh ![nPt u, y] ↔ y = Sum.inl (img u) := by
  change (∃ u', nPt u = nPt u' ∧ y = Sum.inl (img u')) ↔ _
  constructor
  · rintro ⟨u', he, hy⟩; cases nPt_inj he; exact hy
  · intro hy; exact ⟨u, rfl, hy⟩

end Build

section BuildK

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A) {q0 : A} (hq0 : SQry q0)

/-- The image of a product point: an element named by `h` of its names, if any. -/
noncomputable def imgB (d : A) (h : (Ix A → ℕ) → ℕ) (u : Vec A) : A :=
  if hx : ∃ a : A, nm a = h (fun i => nm (u i)) then hx.choose else d

theorem nm_imgB {d : A} {h : (Ix A → ℕ) → ℕ} {u : Vec A} {a : A}
    (ha : nm a = h (fun i => nm (u i))) : nm (imgB d h u) = h (fun i => nm (u i)) := by
  have hx : ∃ a : A, nm a = h (fun i => nm (u i)) := ⟨a, ha⟩
  simp only [imgB, dif_pos hx]
  exact hx.choose_spec

include hw hq0

theorem hix' {m : ℕ} (i : A ⊕ Fin m) (hi : XIx i) : ∃ a, ∃ hi : SQry a ∨ SPosEx a, i = Sum.inl a := by
  rcases i with a | k
  · exact ⟨a, (XIx_inl a).mp hi, rfl⟩
  · exact absurd hi (XIx_inr k)

/-- **Construction**: a homomorphism of the product gives a satisfied kernel. -/
theorem build_kernel (hWF : WFs q0) {e : A} (h : (Ix A → ℕ) → ℕ) (hPH : PHs q0 e h) :
    XK (rhoB (imgB q0 h)) (Sum.inl q0) (Sum.inl e) := by
  have hne : ∀ x, (rhoB (imgB q0 h)) .ne ![x] ↔ ∃ u, x = nPt u := rhoB_ne _
  have hme : ∀ x, (rhoB (imgB q0 h)) .me ![x] ↔ ∃ F, x = cPt F := rhoB_me _
  have hval : ∀ n i x, (rhoB (imgB q0 h)) .val ![n, i, x] → ∃ u a, ∃ hi : SQry a ∨ SPosEx a,
      n = nPt u ∧ i = Sum.inl a ∧ x = Sum.inl (u ⟨a, hi⟩) := fun n i x hx => hx
  have hch : ∀ n i x, (rhoB (imgB q0 h)) .ch ![n, i, x] → ∃ F a, ∃ hi : SQry a ∨ SPosEx a,
      n = cPt F ∧ i = Sum.inl a ∧ x = Sum.inl (F ⟨a, hi⟩) := fun n i x hx => hx
  have hsn : ∀ x : A ⊕ Fin (mB A), XSN x x := fun x b => Iff.rfl
  -- validity of choice points
  have hvalid : ∀ F, XValidM (rhoB (imgB q0 h)) (cPt F) → ValidS F := by
    intro F ⟨h1, h2⟩
    have hfact : ∀ i : Ix A, SFactOf (F i) i.1 := by
      intro i
      obtain ⟨f, hf, hfo⟩ := h1 (Sum.inl i.1) ((XIx_inl _).mpr i.2)
      obtain ⟨a, hi, ha, rfl⟩ := (rhoB_ch _ F _ _).mp hf
      cases ha
      exact (XB2_inl _ _ _).mp hfo
    refine ⟨hfact, fun i j => ?_⟩
    have := h2 (Sum.inl i.1) (Sum.inl j.1) _ _ ⟨(XIx_inl _).mpr i.2, (XIx_inl _).mpr j.2,
      (rhoB_ch _ F _ _).mpr ⟨i.1, i.2, rfl, rfl⟩, (rhoB_ch _ F _ _).mpr ⟨j.1, j.2, rfl, rfl⟩⟩
    rw [XSS_inl, XSA_inl] at this
    exact ⟨(ASS_iff hw (hfact i) (hfact j)).mp this.1, (ASA_iff _ _).mp this.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- K0
    intro n i x y ⟨hx, hy⟩
    obtain ⟨u, a, hi, rfl, rfl, rfl⟩ := hval _ _ _ hx
    obtain ⟨a', hi', ha', rfl⟩ := (rhoB_val _ u _ _).mp hy
    cases ha'
    exact ⟨XOld_inl _, hsn _⟩
  · -- K0'
    intro n i f g ⟨hf, hg⟩
    obtain ⟨F, a, hi, rfl, rfl, rfl⟩ := hch _ _ _ hf
    obtain ⟨a', hi', ha', rfl⟩ := (rhoB_ch _ F _ _).mp hg
    cases ha'
    rfl
  · -- K1a
    refine ⟨nPt (fun _ => q0), (hne _).mpr ⟨_, rfl⟩, fun i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hix' hw hq0 i hi
    exact ⟨_, (rhoB_val _ _ _ _).mpr ⟨a, ha, rfl, rfl⟩⟩
  · -- K1b
    intro n i x ⟨hn, hi, hx⟩
    obtain ⟨u, rfl⟩ := (hne n).mp hn
    obtain ⟨a, ha, rfl⟩ := hix' hw hq0 i hi
    obtain ⟨b, rfl⟩ := hx
    refine ⟨nPt (Function.update u ⟨a, ha⟩ b), (hne _).mpr ⟨_, rfl⟩,
      (rhoB_val _ _ _ _).mpr ⟨a, ha, rfl, by rw [Function.update_self]⟩, fun j ⟨hj, hji⟩ y => ?_⟩
    obtain ⟨c, hc, rfl⟩ := hix' hw hq0 j hj
    have hca : c ≠ a := fun h => hji (by rw [h])
    rw [rhoB_val, rhoB_val]
    constructor
    · rintro ⟨c', hc', hcc, rfl⟩
      cases hcc
      refine ⟨c, hc, rfl, ?_⟩
      rw [Function.update_of_ne (fun h => hca (congrArg Subtype.val h))]
    · rintro ⟨c', hc', hcc, rfl⟩
      cases hcc
      refine ⟨c, hc, rfl, ?_⟩
      rw [Function.update_of_ne (fun h => hca (congrArg Subtype.val h))]
  · -- K2
    intro n hn
    obtain ⟨u, rfl⟩ := (hne n).mp hn
    exact ⟨_, XOld_inl _, (rhoB_hh _ u _).mpr rfl⟩
  · -- K3a
    refine ⟨cPt (fun _ => q0), (hme _).mpr ⟨_, rfl⟩, fun i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hix' hw hq0 i hi
    exact ⟨_, (rhoB_ch _ _ _ _).mpr ⟨a, ha, rfl, rfl⟩⟩
  · -- K3b
    intro n i f ⟨hn, hi, hf⟩
    obtain ⟨F, rfl⟩ := (hme n).mp hn
    obtain ⟨a, ha, rfl⟩ := hix' hw hq0 i hi
    obtain ⟨b, a', rfl, -, -⟩ := XB2_cases hf
    refine ⟨cPt (Function.update F ⟨a, ha⟩ b), (hme _).mpr ⟨_, rfl⟩,
      (rhoB_ch _ _ _ _).mpr ⟨a, ha, rfl, by rw [Function.update_self]⟩, fun j ⟨hj, hji⟩ y => ?_⟩
    obtain ⟨c, hc, rfl⟩ := hix' hw hq0 j hj
    have hca : c ≠ a := fun h => hji (by rw [h])
    rw [rhoB_ch, rhoB_ch]
    constructor
    · rintro ⟨c', hc', hcc, rfl⟩
      cases hcc
      refine ⟨c, hc, rfl, ?_⟩
      rw [Function.update_of_ne (fun h => hca (congrArg Subtype.val h))]
    · rintro ⟨c', hc', hcc, rfl⟩
      cases hcc
      refine ⟨c, hc, rfl, ?_⟩
      rw [Function.update_of_ne (fun h => hca (congrArg Subtype.val h))]
  · -- K4
    intro c ⟨hc, hcv⟩
    obtain ⟨F, rfl⟩ := (hme c).mp hc
    have hV := hvalid F hcv
    let i0 : Ix A := ⟨q0, Or.inl hq0⟩
    obtain ⟨g, hg, hsym, harg, hcols⟩ := hPH.1 F hV i0
    refine ⟨Sum.inl g, (XB2_inl _ _ _).mpr hg, fun i f ⟨hi, hf⟩ => ?_⟩
    obtain ⟨a, ha, rfl, rfl⟩ := (rhoB_ch _ F _ _).mp hf
    let ii : Ix A := ⟨a, ha⟩
    refine ⟨?_, ?_, fun p x hpx n ⟨hn, hcol⟩ z hz w hw' => ?_⟩
    · rw [XSS_inl, ASS_iff hw hg (hV.1 ii), hsym, (hV.2 i0 ii).1]
    · rw [XSA_inl, ASA_iff, harg, (hV.2 i0 ii).2]
    · obtain ⟨u, rfl⟩ := (hne n).mp hn
      rw [rhoB_hh] at hz
      subst hz
      obtain ⟨f₁, p', x', hf₁, rfl, rfl, hx'⟩ := XB3_cases hpx
      cases hf₁
      obtain ⟨g₁, p₁, w', hg₁, hp₁, rfl, hw''⟩ := XB3_cases hw'
      cases hg₁; cases hp₁
      have hp' : p' ∈ argSet (F i0) := by
        rw [(hV.2 i0 ii).2]; exact mem_tS.mpr ⟨x', hx'⟩
      have hu : (fun j => nm (u j)) = colS F p' := by
        funext j
        have hpj : p' ∈ argSet (F j) := by rw [(hV.2 j i0).2]; exact hp'
        obtain ⟨xj, hxj⟩ := mem_tS.mp hpj
        have := hcol (Sum.inl j.1) (Sum.inl (F j)) (Sum.inl xj) (Sum.inl (u j))
          ⟨(XIx_inl _).mpr j.2, (rhoB_ch _ F _ _).mpr ⟨j.1, j.2, rfl, rfl⟩,
            (XB3_inl _ _ _ _).mpr hxj, (rhoB_val _ u _ _).mpr ⟨j.1, j.2, rfl, rfl⟩⟩
        rw [XSN_inl, SB_iff hw] at this
        simp only [colS, argN]
        rw [tN_eq (goodT_arg hw _) hxj]
        exact this
      have hgw : argN g p' = nm w' := tN_eq (goodT_arg hw _) hw''
      have hh := hcols p' hp'
      rw [← hu, hgw] at hh
      rw [XSN_inl, SB_iff hw, nm_imgB hh]; exact hh.symm
  · -- K5
    obtain ⟨hst, htup⟩ := hPH.2
    refine ⟨by rw [XST_inl, AST_iff]; exact hst, fun p x hpx n ⟨hn, hcol⟩ z hz w hw' => ?_⟩
    obtain ⟨u, rfl⟩ := (hne n).mp hn
    rw [rhoB_hh] at hz
    subst hz
    obtain ⟨q₁, p', x', hq₁, rfl, rfl, hx'⟩ := XB3_cases hpx
    cases hq₁
    obtain ⟨e₁, p₁, w', he₁, hp₁, rfl, hw''⟩ := XB3_cases hw'
    cases he₁; cases hp₁
    have hp' : p' ∈ tupSet q0 := mem_tS.mpr ⟨x', hx'⟩
    have hu : (fun j => nm (u j)) = tcolS p' := by
      funext j
      have hpj : p' ∈ tupSet j.1 := by
        rcases j.2 with hj | hj
        · rw [qry_unique hw hq0 hj]; exact hp'
        · rw [hWF.2.2.2 j.1 (Or.inl hj)]; exact hp'
      obtain ⟨xj, hxj⟩ := mem_tS.mp hpj
      have := hcol (Sum.inl j.1) (Sum.inl xj) (Sum.inl (u j))
        ⟨(XIx_inl _).mpr j.2, (XB3_inl _ _ _ _).mpr hxj, (rhoB_val _ u _ _).mpr ⟨j.1, j.2, rfl, rfl⟩⟩
      rw [XSN_inl, SB_iff hw] at this
      simp only [tcolS, tupN]
      rw [tN_eq (goodT_tup hw _) hxj]
      exact this
    have hew : tupN e p' = nm w' := tN_eq (goodT_tup hw _) hw''
    have hh := htup p' hp'
    rw [← hu, hew] at hh
    rw [XSN_inl, SB_iff hw, nm_imgB hh]; exact hh.symm

end BuildK

end Gen
