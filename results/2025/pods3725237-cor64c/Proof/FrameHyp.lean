import Proof.FrameParse

/-!
# The parsed query satisfies the hypotheses of the general theorem

For a gadget satisfying the conditions `Good`, the parsed query satisfies
`PG.Hyp`, its bound is the number of atoms of `δ₁`, and the containment
`δ₁ ⊆ γ₂` reads as a statement about the elements of the interpreted
structure (`ContainedE`).
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PF

namespace Gadget

variable {VK AK LK : Type} [DecidableEq VK] [DecidableEq AK] [DecidableEq LK]
  [Fintype VK] [Fintype AK] [Fintype LK]

/-- The letters of an atom kind. -/
def letsK (G : Gadget VK AK LK) (a : AK) : List (LK × Sel) := G.l1 a :: (G.l2 a).toList

/-- The conditions on a gadget. -/
structure Good (G : Gadget VK AK LK) : Prop extends Ok G where
  endp : ∀ a, G.d1 (G.src a).1 = G.d1 (G.tgt a).1
  disj_ok : ∀ (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a₁ a₂ : AK)
    (w₁ w₂ : Fin 3 → A),
    Canon (G.atom_ar a₁) w₁ → (G.adom a₁).Realize w₁ → Canon (G.atom_ar a₂) w₂ →
    (G.adom a₂).Realize w₂ → G.d1 (G.src a₁).1 = true →
    (G.src a₁).1 = (G.src a₂).1 →
    (∀ i : Fin 3, i.val < G.var_ar (G.src a₁).1 → w₁ ((G.src a₁).2 i) = w₂ ((G.src a₂).2 i)) →
    (G.tgt a₁).1 = (G.tgt a₂).1 →
    (∀ i : Fin 3, i.val < G.var_ar (G.tgt a₁).1 → w₁ ((G.tgt a₁).2 i) = w₂ ((G.tgt a₂).2 i)) →
    ∀ (l : LK) (σ₁ σ₂ : Sel), (l, σ₁) ∈ G.letsK a₁ → (l, σ₂) ∈ G.letsK a₂ →
    (∀ i : Fin 3, i.val < G.let_ar l → w₁ (σ₁ i) = w₂ (σ₂ i)) →
    a₁ = a₂ ∧ ∀ i : Fin 3, i.val < G.atom_ar a₁ → w₁ i = w₂ i

variable {G : Gadget VK AK LK}
  {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Element-level notions -/

/-- An atom element. -/
def IsAtom (T : G.M A) : Prop := ∃ a, tag T = .atom a

/-- An atom element of `δ₁`. -/
def IsD1A (T : G.M A) : Prop := ∃ a, tag T = .atom a ∧ G.isD1 a = true

/-- A variable element of `δ₁`. -/
def IsD1V (x : G.M A) : Prop := ∃ v, tag x = .var v ∧ G.d1 v = true

/-- `ℓ` is a letter of the atom `T`. -/
def LetE (T ℓ : G.M A) : Prop :=
  ∃ a b, tag T = .atom a ∧ (G.aLet a b).isSome = true ∧ ℓ = labOf (occOf T b)

variable (G A) in
/-- `δ₁ ⊆ γ₂`, on the elements of the interpreted structure. -/
def ContainedE : Prop :=
  ∀ χ : G.M A → G.M A, (∀ T, IsD1A T → LetE T (χ T)) →
    ∃ H : G.M A → G.M A, ∀ T, IsAtom T → ¬IsD1A T →
      ∃ T', IsD1A T' ∧ srcOf T' = H (srcOf T) ∧ tgtOf T' = H (tgtOf T) ∧ LetE T (χ T')

variable (G A) in
open Classical in
/-- The variables of `δ₁`, as names. -/
noncomputable def V1 : Finset ℕ :=
  (Finset.univ.filter (fun x : G.M A => IsD1V x)).image (fun x => (ordS G A x).val)

/-- The marker letter of a variable. -/
noncomputable def markOf (x : G.M A) : G.M A :=
  match tag x with
  | .var v => mkElt (.letter (.inr v)) (co x)
  | _ => x

variable (G A) in
/-- The marker letters, as names. -/
noncomputable def mkF (n : ℕ) : ℕ :=
  if h : n < (S G A).card then rk (markOf ((ordS G A).symm ⟨n, h⟩)) else 0

theorem mem_V1 (n : ℕ) : n ∈ V1 G A ↔ ∃ x, IsD1V x ∧ n = (ordS G A x).val := by
  classical
  simp only [V1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem ordS_val_inj {x y : G.M A} (h : (ordS G A x).val = (ordS G A y).val) : x = y :=
  (ordS G A).injective (Fin.ext h)

theorem mem_V1_ord (x : G.M A) : (ordS G A x).val ∈ V1 G A ↔ IsD1V x := by
  rw [mem_V1]
  constructor
  · rintro ⟨y, hy, he⟩; rw [ordS_val_inj he]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isD1V_srcOf (hG : G.Good) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    IsD1V (srcOf T) ↔ G.isD1 a = true := by
  rw [srcOf_eq hG.toOk h]
  simp only [IsD1V, tag_elt, Tag.var.injEq, exists_eq_left']
  rcases a with a | v
  · rfl
  · have := (atom_parts h).2
    simp only [aDom, Formula.realize_inf, realize_boolF] at this
    simp [aSrc, isD1, this.2]

theorem isD1V_tgtOf (hG : G.Good) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    IsD1V (tgtOf T) ↔ G.isD1 a = true := by
  rw [tgtOf_eq hG.toOk h]
  simp only [IsD1V, tag_elt, Tag.var.injEq, exists_eq_left']
  rcases a with a | v
  · simp [aTgt, isD1, hG.endp a]
  · have := (atom_parts h).2
    simp only [aDom, Formula.realize_inf, realize_boolF] at this
    simp [aTgt, isD1, this.2]

theorem letter_labOf (hG : G.Ok) {o : G.M A} {a : AK ⊕ VK} {b : Bool} (h : tag o = .occ a b) :
    CMLetter (labOf o) := by
  have hs : (G.aLet a b).isSome = true := by
    have := dom_parts (dom_of o); rw [h] at this; exact this.2.2
  obtain ⟨⟨l, σ⟩, hl⟩ := Option.isSome_iff_exists.mp hs
  rw [labOf_eq hG h hl, letter_iff]
  rfl

theorem tag_occOf {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) {b : Bool}
    (hb : (G.aLet a b).isSome = true) : tag (occOf T b) = .occ a b := by
  rw [occOf_eq h hb]; rfl

theorem letter_of_letE (hG : G.Ok) {T ℓ : G.M A} (h : LetE T ℓ) : CMLetter ℓ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact letter_labOf hG (tag_occOf ha hb)

theorem U_letter (ℓ : G.M A) : U (S G A) cmLetter (ordS G A ℓ) = true ↔ CMLetter ℓ := U_S _ _

theorem rk_inj {ℓ₁ ℓ₂ : G.M A} (h₁ : CMLetter ℓ₁) (h₂ : CMLetter ℓ₂) (h : rk ℓ₁ = rk ℓ₂) :
    ℓ₁ = ℓ₂ :=
  (ordS G A).injective (PP.rkS_injective (S G A) ((U_letter ℓ₁).mpr h₁) ((U_letter ℓ₂).mpr h₂) h)

theorem rk_lt {ℓ : G.M A} (h : CMLetter ℓ) : rk ℓ < numLetters (S G A) :=
  PP.rkS_lt (S G A) _ ((U_letter ℓ).mpr h)

theorem mem_letL' (hG : G.Ok) {T : G.M A} (hT : IsAtom T) (n : ℕ) :
    n ∈ letL T ↔ ∃ ℓ, LetE T ℓ ∧ n = rk ℓ := by
  obtain ⟨a, ha⟩ := hT
  rw [mem_letL hG ha]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
  · rintro ⟨ℓ, ⟨a', b, ha', hb, rfl⟩, rfl⟩
    rw [ha] at ha'; cases ha'
    exact ⟨b, hb, rfl⟩

theorem aLet_false (a : AK ⊕ VK) : (G.aLet a false).isSome = true := by
  rcases a with a | v <;> rfl

theorem letL_ne (hG : G.Ok) {T : G.M A} (hT : IsAtom T) : letL T ≠ [] := by
  obtain ⟨a, ha⟩ := hT
  intro he
  have := (mem_letL hG ha (rk (labOf (occOf T false)))).mpr ⟨false, aLet_false a, rfl⟩
  rw [he] at this
  simp at this

theorem letL_marker (hG : G.Ok) {T : G.M A} {v : VK} (h : tag T = .atom (.inr v)) :
    letL T = [rk (labOf (occOf T false))] := by
  unfold letL occsOf
  rw [PP.elems_eq_singleton (S G A) _ (ordS G A (occOf T false))]
  · simp only [List.map_cons, List.map_nil]
    rw [occOf_eq h (aLet_false _)]
    rw [letterOf_occ hG (by rfl)]
  · rw [forall_fin]
    intro x
    simp only [Bool.and_eq_true]
    rw [U_S, B_S]
    refine (occ_own_iff h).trans ⟨?_, ?_⟩
    · rintro ⟨b, hb, rfl⟩
      cases b
      · rfl
      · simp [aLet] at hb
    · intro hx
      rw [(ordS G A).injective hx]
      exact ⟨false, aLet_false _, rfl⟩

/-! ### Auxiliary facts -/

theorem selW_id_canon {r : ℕ} {w : Fin 3 → A} (h : Canon r w) : selW id r w = w :=
  canon_eq (canon_selW _ _ _) h (fun i hi => by simp [selW_lt i hi])

theorem pA_src (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    (pA T).src = (ordS G A (srcOf T)).val := by rw [pA_eq hG h]

theorem pA_tgt (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    (pA T).tgt = (ordS G A (tgtOf T)).val := by rw [pA_eq hG h]

theorem labOf_occ (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) {b : Bool}
    {l : LK ⊕ VK} {σ : Sel} (hl : G.aLet a b = some (l, σ)) :
    tag (labOf (occOf T b)) = .letter l ∧ co (labOf (occOf T b)) = selW σ (G.lar l) (co T) := by
  have hb : (G.aLet a b).isSome = true := by rw [hl]; rfl
  rw [labOf_eq hG (tag_occOf h hb) hl]
  refine ⟨rfl, ?_⟩
  show selW σ (G.lar l) (co (occOf T b)) = _
  rw [occOf_eq h hb]; rfl

theorem srcOf_parts (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    tag (srcOf T) = .var (G.aSrc a).1 ∧
      co (srcOf T) = selW (G.aSrc a).2 (G.var_ar (G.aSrc a).1) (co T) := by
  rw [srcOf_eq hG h]; exact ⟨rfl, rfl⟩

theorem tgtOf_parts (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    tag (tgtOf T) = .var (G.aTgt a).1 ∧
      co (tgtOf T) = selW (G.aTgt a).2 (G.var_ar (G.aTgt a).1) (co T) := by
  rw [tgtOf_eq hG h]; exact ⟨rfl, rfl⟩

theorem aLet_inl {a : AK} {b : Bool} {l : LK ⊕ VK} {σ : Sel}
    (h : G.aLet (.inl a) b = some (l, σ)) : ∃ l', l = .inl l' ∧ (l', σ) ∈ G.letsK a := by
  cases b
  · simp only [aLet, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, List.mem_cons_self⟩
  · simp only [aLet, Option.map_eq_some_iff] at h
    obtain ⟨⟨l', σ'⟩, h2, he⟩ := h
    cases he
    refine ⟨l', rfl, List.mem_cons_of_mem _ ?_⟩
    simp [h2]

theorem aLet_inr {v : VK} {b : Bool} {l : LK ⊕ VK} {σ : Sel}
    (h : G.aLet (.inr v) b = some (l, σ)) : b = false ∧ l = .inr v ∧ σ = id := by
  cases b
  · simp only [aLet, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  · simp [aLet] at h

theorem eq_of_tag_co {x y : G.M A} (ht : tag x = tag y) (hc : co x = co y) : x = y :=
  Subtype.ext (Prod.ext ht hc)

theorem selW_agree {σ₁ σ₂ : Sel} {r : ℕ} {w₁ w₂ : Fin 3 → A}
    (h : selW σ₁ r w₁ = selW σ₂ r w₂) (i : Fin 3) (hi : i.val < r) : w₁ (σ₁ i) = w₂ (σ₂ i) := by
  have := congrFun h i
  rwa [selW_lt i hi, selW_lt i hi] at this

/-- Two atoms of `δ₁` with the same endpoints and a common letter are equal. -/
theorem atom_eq_of (hG : G.Good) {T₁ T₂ ℓ : G.M A} (h₁ : IsD1A T₁) (hT₂ : IsAtom T₂)
    (hs : srcOf T₁ = srcOf T₂) (ht : tgtOf T₁ = tgtOf T₂) (hl₁ : LetE T₁ ℓ) (hl₂ : LetE T₂ ℓ) :
    T₁ = T₂ := by
  obtain ⟨a₁, ha₁, hd⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := hT₂
  obtain ⟨a₁', b₁, ha₁', hb₁, rfl⟩ := hl₁
  obtain ⟨a₂', b₂, ha₂', hb₂, he⟩ := hl₂
  rw [ha₁] at ha₁'; cases ha₁'
  rw [ha₂] at ha₂'; cases ha₂'
  obtain ⟨⟨l₁, σ₁⟩, hl₁⟩ := Option.isSome_iff_exists.mp hb₁
  obtain ⟨⟨l₂, σ₂⟩, hl₂⟩ := Option.isSome_iff_exists.mp hb₂
  obtain ⟨hlt₁, hlc₁⟩ := labOf_occ hG.toOk ha₁ hl₁
  obtain ⟨hlt₂, hlc₂⟩ := labOf_occ hG.toOk ha₂ hl₂
  rw [he] at hlt₁ hlc₁
  rw [hlt₁] at hlt₂
  cases hlt₂
  rw [hlc₁] at hlc₂
  obtain ⟨hst₁, hsc₁⟩ := srcOf_parts hG.toOk ha₁
  obtain ⟨hst₂, hsc₂⟩ := srcOf_parts hG.toOk ha₂
  obtain ⟨htt₁, htc₁⟩ := tgtOf_parts hG.toOk ha₁
  obtain ⟨htt₂, htc₂⟩ := tgtOf_parts hG.toOk ha₂
  have hk : (G.aSrc a₁).1 = (G.aSrc a₂).1 := by
    have := hst₁.symm.trans (hs ▸ hst₂); simpa using this
  have hk' : (G.aTgt a₁).1 = (G.aTgt a₂).1 := by
    have := htt₁.symm.trans (ht ▸ htt₂); simpa using this
  have hsc : selW (G.aSrc a₁).2 (G.var_ar (G.aSrc a₁).1) (co T₁) =
      selW (G.aSrc a₂).2 (G.var_ar (G.aSrc a₁).1) (co T₂) := by
    rw [← hsc₁, hs, hsc₂, hk]
  have htc : selW (G.aTgt a₁).2 (G.var_ar (G.aTgt a₁).1) (co T₁) =
      selW (G.aTgt a₂).2 (G.var_ar (G.aTgt a₁).1) (co T₂) := by
    rw [← htc₁, ht, htc₂, hk']
  have hp₁ := atom_parts ha₁
  have hp₂ := atom_parts ha₂
  rcases a₁ with a₁ | v₁ <;> rcases a₂ with a₂ | v₂
  · obtain ⟨l, rfl, hm₁⟩ := aLet_inl hl₁
    obtain ⟨l', hl', hm₂⟩ := aLet_inl hl₂
    cases hl'
    obtain ⟨rfl, hw⟩ := hG.disj_ok A a₁ a₂ (co T₁) (co T₂) hp₁.1 hp₁.2 hp₂.1 hp₂.2 hd
      hk (fun i hi => selW_agree hsc i hi) hk' (fun i hi => selW_agree htc i hi)
      l σ₁ σ₂ hm₁ hm₂ (fun i hi => selW_agree hlc₂ i hi)
    exact eq_of_tag_co (ha₁.trans ha₂.symm) (canon_eq hp₁.1 hp₂.1 hw)
  · obtain ⟨l, rfl, -⟩ := aLet_inl hl₁
    obtain ⟨-, h', -⟩ := aLet_inr hl₂
    cases h'
  · obtain ⟨-, rfl, -⟩ := aLet_inr hl₁
    obtain ⟨l, h', -⟩ := aLet_inl hl₂
    cases h'
  · simp only [aSrc] at hk
    subst hk
    simp only [aSrc] at hsc
    rw [selW_id_canon (r := G.var_ar v₁) hp₁.1, selW_id_canon (r := G.var_ar v₁) hp₂.1] at hsc
    exact eq_of_tag_co (ha₁.trans ha₂.symm) hsc

theorem markOf_eq {x : G.M A} {v : VK} (hx : tag x = .var v) (hd : G.d1 v = true) :
    ∃ h, markOf x = elt (.letter (.inr v)) (co x) h := by
  have hp : G.DomParts (tag x) (co x) := dom_parts (dom_of x)
  rw [hx] at hp
  have h : (G.domF (.letter (.inr v) : Tag VK AK LK)).Realize (co x) := by
    rw [domF_iff]
    simp only [DomParts, lar, lDom, Formula.realize_inf, realize_boolF]
    exact ⟨hp.1, hp.2, hd⟩
  refine ⟨h, ?_⟩
  simp only [markOf, hx]
  exact mkElt_of h

theorem mkF_ord (x : G.M A) : mkF G A (ordS G A x).val = rk (markOf x) := by
  unfold mkF
  rw [dif_pos (ordS G A x).isLt]
  congr 2
  rw [Fin.eta, Equiv.symm_apply_apply]

/-! ### The hypotheses -/

theorem hyp (hG : G.Good) :
    PG.Hyp (numLetters (S G A)) (gam (G := G) (A := A)) (V1 G A) (mkF G A) where
  out := gam_outputs
  shape := by
    intro α hα
    obtain ⟨T, ⟨a, ha⟩, rfl⟩ := (mem_gam_atoms hG.toOk α).mp hα
    rw [lets_pA hG.toOk ha]
    refine ⟨by rw [pA_eq hG.toOk ha], letL_ne hG.toOk ⟨a, ha⟩, fun n hn => ?_⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := (mem_letL' hG.toOk ⟨a, ha⟩ n).mp hn
    exact rk_lt (letter_of_letE hG.toOk hℓ)
  endp := by
    intro α hα
    obtain ⟨T, ⟨a, ha⟩, rfl⟩ := (mem_gam_atoms hG.toOk α).mp hα
    rw [pA_src hG.toOk ha, pA_tgt hG.toOk ha, mem_V1_ord, mem_V1_ord, isD1V_srcOf hG ha,
      isD1V_tgtOf hG ha]
  loop := by
    intro n hn
    obtain ⟨x, ⟨v, hx, hd⟩, rfl⟩ := (mem_V1 n).mp hn
    have hp : G.DomParts (tag x) (co x) := dom_parts (dom_of x)
    rw [hx] at hp
    have hT : (G.domF (.atom (.inr v) : Tag VK AK LK)).Realize (co x) := by
      rw [domF_iff]
      simp only [DomParts, aar, aDom, Formula.realize_inf, realize_boolF]
      exact ⟨hp.1, hp.2, hd⟩
    let T : G.M A := elt (.atom (.inr v)) (co x) hT
    have hTa : tag T = .atom (.inr v) := rfl
    have hsrc : srcOf T = x := by
      obtain ⟨h1, h2⟩ := srcOf_parts hG.toOk hTa
      refine eq_of_tag_co (h1.trans hx.symm) ?_
      rw [h2]; exact selW_id_canon hp.1
    have htgt : tgtOf T = x := by
      obtain ⟨h1, h2⟩ := tgtOf_parts hG.toOk hTa
      refine eq_of_tag_co (h1.trans hx.symm) ?_
      rw [h2]; exact selW_id_canon hp.1
    have hlab : labOf (occOf T false) = markOf x := by
      obtain ⟨hm, hme⟩ := markOf_eq hx hd
      rw [hme]
      obtain ⟨h1, h2⟩ := labOf_occ hG.toOk hTa (b := false) (l := .inr v) (σ := id) rfl
      refine eq_of_tag_co h1 ?_
      rw [h2]; exact selW_id_canon hp.1
    rw [mem_gam_atoms hG.toOk]
    refine ⟨T, ⟨_, hTa⟩, ?_⟩
    rw [pA_eq hG.toOk hTa, letL_marker hG.toOk hTa, hsrc, htgt, hlab, mkF_ord]
  mark := by
    intro α hα n hn hm
    obtain ⟨T, ⟨a, ha⟩, rfl⟩ := (mem_gam_atoms hG.toOk α).mp hα
    obtain ⟨x, ⟨v, hx, hd⟩, rfl⟩ := (mem_V1 n).mp hn
    rw [lets_pA hG.toOk ha, mkF_ord] at hm
    obtain ⟨ℓ, hℓ, he⟩ := (mem_letL' hG.toOk ⟨a, ha⟩ _).mp hm
    obtain ⟨hmk, hme⟩ := markOf_eq hx hd
    have hlm : CMLetter (markOf x) := by rw [hme, letter_iff]; rfl
    have hℓe := rk_inj hlm (letter_of_letE hG.toOk hℓ) he
    obtain ⟨a', b, ha', hb, rfl⟩ := hℓ
    rw [ha] at ha'; cases ha'
    obtain ⟨⟨l, σ⟩, hl⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨h1, h2⟩ := labOf_occ hG.toOk ha hl
    rw [← hℓe, hme] at h1 h2
    simp only [tag_elt, co_elt, Tag.letter.injEq] at h1 h2
    subst h1
    rcases a with a | v'
    · obtain ⟨l', h', -⟩ := aLet_inl hl; cases h'
    obtain ⟨rfl, hvv, rfl⟩ := aLet_inr hl
    simp only [Sum.inr.injEq] at hvv
    subst hvv
    have hp : G.DomParts (tag T) (co T) := dom_parts (dom_of T)
    rw [ha] at hp
    have hco : co T = co x := by
      rw [h2]; exact (selW_id_canon (r := G.var_ar v) hp.1).symm
    obtain ⟨hs1, hs2⟩ := srcOf_parts hG.toOk ha
    obtain ⟨ht1, ht2⟩ := tgtOf_parts hG.toOk ha
    have hs : srcOf T = x := eq_of_tag_co (hs1.trans hx.symm) (by
      rw [hs2]; simp only [aSrc]; rw [selW_id_canon (r := G.var_ar v) hp.1, hco])
    have ht : tgtOf T = x := eq_of_tag_co (ht1.trans hx.symm) (by
      rw [ht2]; simp only [aTgt]; rw [selW_id_canon (r := G.var_ar v) hp.1, hco])
    rw [pA_src hG.toOk ha, pA_tgt hG.toOk ha, hs, ht]
    exact ⟨rfl, rfl⟩
  disj := by
    intro α hα β hβ hv hs ht n hn₁ hn₂
    obtain ⟨T₁, ⟨a₁, ha₁⟩, rfl⟩ := (mem_gam_atoms hG.toOk α).mp hα
    obtain ⟨T₂, ⟨a₂, ha₂⟩, rfl⟩ := (mem_gam_atoms hG.toOk β).mp hβ
    rw [pA_src hG.toOk ha₁, mem_V1_ord, isD1V_srcOf hG ha₁] at hv
    rw [pA_src hG.toOk ha₁, pA_src hG.toOk ha₂] at hs
    rw [pA_tgt hG.toOk ha₁, pA_tgt hG.toOk ha₂] at ht
    rw [lets_pA hG.toOk ha₁] at hn₁
    rw [lets_pA hG.toOk ha₂] at hn₂
    obtain ⟨ℓ₁, hℓ₁, rfl⟩ := (mem_letL' hG.toOk ⟨a₁, ha₁⟩ n).mp hn₁
    obtain ⟨ℓ₂, hℓ₂, he⟩ := (mem_letL' hG.toOk ⟨a₂, ha₂⟩ _).mp hn₂
    have := rk_inj (letter_of_letE hG.toOk hℓ₁) (letter_of_letE hG.toOk hℓ₂) he
    subst this
    rw [atom_eq_of hG ⟨a₁, ha₁, hv⟩ ⟨a₂, ha₂⟩ (ordS_val_inj hs) (ordS_val_inj ht) hℓ₁ hℓ₂]

end Gadget

end PF
