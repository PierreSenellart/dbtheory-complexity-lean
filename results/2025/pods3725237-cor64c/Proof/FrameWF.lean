import Proof.FrameSem

/-!
# The interpreted structures are well formed
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace PF

namespace Gadget

variable {VK AK LK : Type} [DecidableEq VK] [DecidableEq AK] [DecidableEq LK]
  [Fintype VK] [Fintype AK] [Fintype LK]

/-- The closure conditions of a gadget: the source, target and letters of an
atom in the domain are in the domain. -/
structure Ok (G : Gadget VK AK LK) : Prop where
  src_ok : ∀ (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a : AK)
    (w w' : Fin 3 → A), Canon (G.atom_ar a) w → (G.adom a).Realize w →
    (∀ i : Fin 3, i.val < G.var_ar (G.src a).1 → w' i = w ((G.src a).2 i)) →
    Canon (G.var_ar (G.src a).1) w' → (G.vdom (G.src a).1).Realize w'
  tgt_ok : ∀ (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a : AK)
    (w w' : Fin 3 → A), Canon (G.atom_ar a) w → (G.adom a).Realize w →
    (∀ i : Fin 3, i.val < G.var_ar (G.tgt a).1 → w' i = w ((G.tgt a).2 i)) →
    Canon (G.var_ar (G.tgt a).1) w' → (G.vdom (G.tgt a).1).Realize w'
  l1_ok : ∀ (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a : AK)
    (w w' : Fin 3 → A), Canon (G.atom_ar a) w → (G.adom a).Realize w →
    (∀ i : Fin 3, i.val < G.let_ar (G.l1 a).1 → w' i = w ((G.l1 a).2 i)) →
    Canon (G.let_ar (G.l1 a).1) w' → (G.ldom (G.l1 a).1).Realize w'
  l2_ok : ∀ (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a : AK) (l : LK) (σ : Sel)
    (w w' : Fin 3 → A), G.l2 a = some (l, σ) → Canon (G.atom_ar a) w → (G.adom a).Realize w →
    (∀ i : Fin 3, i.val < G.let_ar l → w' i = w (σ i)) →
    Canon (G.let_ar l) w' → (G.ldom l).Realize w'

variable {G : Gadget VK AK LK}
  {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

variable (A) in
/-- The minimum of the order. -/
noncomputable def m0 : A := (Finite.exists_min (id : A → A)).choose

theorem m0_le (y : A) : m0 A ≤ y := (Finite.exists_min (id : A → A)).choose_spec y

/-- Select coordinates, completing with the minimum. -/
noncomputable def selW (σ : Sel) (r : ℕ) (w : Fin 3 → A) : Fin 3 → A :=
  fun i => if i.val < r then w (σ i) else m0 A

theorem canon_selW (σ : Sel) (r : ℕ) (w : Fin 3 → A) : Canon r (selW σ r w) := by
  intro i hi y
  simp only [selW, show ¬ i.val < r by omega, if_false]
  exact m0_le y

theorem selW_lt {σ : Sel} {r : ℕ} {w : Fin 3 → A} (i : Fin 3) (hi : i.val < r) :
    selW σ r w i = w (σ i) := by simp [selW, hi]

theorem dom_disj : (G.domF (.disj : Tag VK AK LK)).Realize (fun _ : Fin 3 => m0 A) := by
  simp only [domF, realize_canonF]
  intro i _ y; exact m0_le y

variable (G A) in
/-- The disjunct. -/
noncomputable def D0 : G.M A := ⟨(.disj, fun _ => m0 A), dom_disj (G := G)⟩

variable (G) in
/-- The content of the domain formula of a tag. -/
def DomParts : Tag VK AK LK → (Fin 3 → A) → Prop
  | .letter l, w => Canon (G.lar l) w ∧ (G.lDom l).Realize w
  | .kunit a, w => Canon (G.aar a) w ∧ (G.aDom a).Realize w ∧ G.isD1 a = true
  | .disj, w => Canon 0 w
  | .var v, w => Canon (G.var_ar v) w ∧ (G.vdom v).Realize w
  | .atom a, w => Canon (G.aar a) w ∧ (G.aDom a).Realize w
  | .fac a, w => Canon (G.aar a) w ∧ (G.aDom a).Realize w
  | .occ a b, w => Canon (G.aar a) w ∧ (G.aDom a).Realize w ∧ (G.aLet a b).isSome = true

omit [Finite A] [Nonempty A] in
theorem domF_iff (t : Tag VK AK LK) (w : Fin 3 → A) : (G.domF t).Realize w ↔ G.DomParts t w := by
  cases t <;> simp only [domF, DomParts, Formula.realize_inf, realize_canonF, realize_boolF] <;>
    tauto

omit [Finite A] [Nonempty A] in
theorem dom_parts {t : Tag VK AK LK} {w : Fin 3 → A} (h : (G.domF t).Realize w) :
    G.DomParts t w := (domF_iff t w).mp h

omit [Finite A] [Nonempty A] in
theorem dom_parts_i {t : Tag VK AK LK} {w : Fin 3 → A} (h : (G.interp.domFormula t).Realize w) :
    G.DomParts t w := (domF_iff t w).mp h

theorem dom_of (x : G.M A) : (G.domF (tag x)).Realize (co x) := x.2

theorem eq_D0 (x : G.M A) (h : tag x = .disj) : x = D0 G A := by
  have hx := dom_of x
  rcases x with ⟨⟨t, w⟩, _⟩
  simp only [tag, co] at h hx
  subst h
  have hc : Canon 0 w := dom_parts hx
  apply Subtype.ext
  simp only [D0, Prod.mk.injEq, true_and]
  funext i
  exact le_antisymm (hc i (Nat.zero_le _) _) (m0_le _)

theorem ext_of {x y : G.M A} (ht : tag x = tag y) (hw : co x = co y) : x = y :=
  Subtype.ext (Prod.ext ht hw)

/-! ### Existence of sources, targets and letters -/

theorem aDom_src_ok (hG : G.Ok) (a : AK ⊕ VK) (w : Fin 3 → A) (hc : Canon (G.aar a) w)
    (hd : (G.aDom a).Realize w) :
    (G.domF (.var (G.aSrc a).1)).Realize (selW (G.aSrc a).2 (G.var_ar (G.aSrc a).1) w) := by
  simp only [domF, Formula.realize_inf, realize_canonF]
  refine ⟨canon_selW _ _ _, ?_⟩
  rcases a with a | v
  · exact hG.src_ok A a w _ hc hd (fun i hi => selW_lt i hi) (canon_selW _ _ _)
  · simp only [aDom, Formula.realize_inf] at hd
    simp only [aSrc]
    have : selW id (G.var_ar v) w = w := canon_eq (canon_selW _ _ _) hc
      (fun i hi => by simp [selW_lt i hi])
    rw [this]; exact hd.1

theorem aDom_tgt_ok (hG : G.Ok) (a : AK ⊕ VK) (w : Fin 3 → A) (hc : Canon (G.aar a) w)
    (hd : (G.aDom a).Realize w) :
    (G.domF (.var (G.aTgt a).1)).Realize (selW (G.aTgt a).2 (G.var_ar (G.aTgt a).1) w) := by
  simp only [domF, Formula.realize_inf, realize_canonF]
  refine ⟨canon_selW _ _ _, ?_⟩
  rcases a with a | v
  · exact hG.tgt_ok A a w _ hc hd (fun i hi => selW_lt i hi) (canon_selW _ _ _)
  · simp only [aDom, Formula.realize_inf] at hd
    simp only [aTgt]
    have : selW id (G.var_ar v) w = w := canon_eq (canon_selW _ _ _) hc
      (fun i hi => by simp [selW_lt i hi])
    rw [this]; exact hd.1

theorem aDom_let_ok (hG : G.Ok) (a : AK ⊕ VK) (b : Bool) (l : LK ⊕ VK) (σ : Sel)
    (hl : G.aLet a b = some (l, σ)) (w : Fin 3 → A) (hc : Canon (G.aar a) w)
    (hd : (G.aDom a).Realize w) :
    (G.domF (.letter l)).Realize (selW σ (G.lar l) w) := by
  simp only [domF, Formula.realize_inf, realize_canonF]
  refine ⟨canon_selW _ _ _, ?_⟩
  rcases a with a | v
  · cases b
    · simp only [aLet, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact hG.l1_ok A a w _ hc hd (fun i hi => selW_lt i hi) (canon_selW _ _ _)
    · simp only [aLet, Option.map_eq_some_iff] at hl
      obtain ⟨⟨l', σ'⟩, h2, he⟩ := hl
      cases he
      exact hG.l2_ok A a l' σ' w _ h2 hc hd (fun i hi => selW_lt i hi) (canon_selW _ _ _)
  · cases b
    · simp only [aLet, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [aDom, Formula.realize_inf] at hd
      have : selW id (G.var_ar v) w = w := canon_eq (canon_selW _ _ _) hc
        (fun i hi => by simp [selW_lt i hi])
      simp only [lDom, lar, Formula.realize_inf]
      rw [this]; exact hd
    · simp [aLet] at hl

theorem exists_src (hG : G.Ok) (x : G.M A) (a : AK ⊕ VK) (hx : tag x = .atom a) :
    ∃ y, CMSrc x y := by
  have hd := dom_of x
  rcases x with ⟨⟨t, w⟩, _⟩
  simp only [tag, co] at hx hd; subst hx
  obtain ⟨hc, hd'⟩ := dom_parts hd
  exact ⟨⟨(.var (G.aSrc a).1, _), aDom_src_ok hG a w hc hd'⟩,
    (src_iff _ _).mpr ⟨rfl, fun i hi => selW_lt i hi⟩⟩

theorem exists_tgt (hG : G.Ok) (x : G.M A) (a : AK ⊕ VK) (hx : tag x = .atom a) :
    ∃ y, CMTgt x y := by
  have hd := dom_of x
  rcases x with ⟨⟨t, w⟩, _⟩
  simp only [tag, co] at hx hd; subst hx
  obtain ⟨hc, hd'⟩ := dom_parts hd
  exact ⟨⟨(.var (G.aTgt a).1, _), aDom_tgt_ok hG a w hc hd'⟩,
    (tgt_iff _ _).mpr ⟨rfl, fun i hi => selW_lt i hi⟩⟩

theorem exists_lab (hG : G.Ok) (x : G.M A) (a : AK ⊕ VK) (b : Bool) (hx : tag x = .occ a b) :
    ∃ y, CMLab x y := by
  have hd := dom_of x
  rcases x with ⟨⟨t, w⟩, _⟩
  simp only [tag, co] at hx hd; subst hx
  obtain ⟨hc, hd', hs⟩ := dom_parts hd
  obtain ⟨⟨l, σ⟩, hl⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨⟨(.letter l, _), aDom_let_ok hG a b l σ hl w hc hd'⟩,
    (lab_iff _ _).mpr ⟨σ, hl, fun i hi => selW_lt i hi⟩⟩

/-! ### Uniqueness -/

theorem src_unique {x y z : G.M A} (hy : CMSrc x y) (hz : CMSrc x z) : y = z := by
  rw [src_iff] at hy hz
  rcases x with ⟨⟨tx, wx⟩, hx⟩
  rcases y with ⟨⟨ty, wy⟩, hy'⟩
  rcases z with ⟨⟨tz, wz⟩, hz'⟩
  cases tx <;> cases ty <;> cases tz <;> simp only [SrcP] at hy hz
  rename_i a v v'
  obtain ⟨rfl, hy⟩ := hy
  obtain ⟨rfl, hz⟩ := hz
  apply Subtype.ext
  simp only [Prod.mk.injEq, true_and]
  exact canon_eq (dom_parts_i (G := G) hy').1 (dom_parts_i (G := G) hz').1 (fun i hi => (hy i hi).trans (hz i hi).symm)

theorem tgt_unique {x y z : G.M A} (hy : CMTgt x y) (hz : CMTgt x z) : y = z := by
  rw [tgt_iff] at hy hz
  rcases x with ⟨⟨tx, wx⟩, hx⟩
  rcases y with ⟨⟨ty, wy⟩, hy'⟩
  rcases z with ⟨⟨tz, wz⟩, hz'⟩
  cases tx <;> cases ty <;> cases tz <;> simp only [TgtP] at hy hz
  rename_i a v v'
  obtain ⟨rfl, hy⟩ := hy
  obtain ⟨rfl, hz⟩ := hz
  apply Subtype.ext
  simp only [Prod.mk.injEq, true_and]
  exact canon_eq (dom_parts_i (G := G) hy').1 (dom_parts_i (G := G) hz').1 (fun i hi => (hy i hi).trans (hz i hi).symm)

theorem lab_unique {x y z : G.M A} (hy : CMLab x y) (hz : CMLab x z) : y = z := by
  rw [lab_iff] at hy hz
  rcases x with ⟨⟨tx, wx⟩, hx⟩
  rcases y with ⟨⟨ty, wy⟩, hy'⟩
  rcases z with ⟨⟨tz, wz⟩, hz'⟩
  cases tx <;> cases ty <;> cases tz <;> simp only [LabP] at hy hz
  rename_i a b l l'
  obtain ⟨σ, h1, hy⟩ := hy
  obtain ⟨σ', h2, hz⟩ := hz
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  apply Subtype.ext
  simp only [Prod.mk.injEq, true_and]
  exact canon_eq (dom_parts_i (G := G) hy').1 (dom_parts_i (G := G) hz').1 (fun i hi => (hy i hi).trans (hz i hi).symm)

theorem own_unique {x y z : G.M A} (hy : CMOwn x y) (hz : CMOwn x z) : y = z := by
  rw [own_iff] at hy hz
  rcases x with ⟨⟨tx, wx⟩, hx⟩
  rcases y with ⟨⟨ty, wy⟩, hy'⟩
  rcases z with ⟨⟨tz, wz⟩, hz'⟩
  cases tx <;> cases ty <;> cases tz <;> simp only [OwnP] at hy hz <;>
    first
    | (exact (eq_D0 ⟨(_, wy), hy'⟩ rfl).trans (eq_D0 ⟨(_, wz), hz'⟩ rfl).symm)
    | (obtain ⟨rfl, rfl⟩ := hy; obtain ⟨rfl, rfl⟩ := hz; rfl)

/-! ### Owners -/

theorem own_D0 (x : G.M A) (h : (∃ v, tag x = .var v) ∨ ∃ a, tag x = .atom a) :
    CMOwn x (D0 G A) := by
  rw [own_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases h with ⟨v, h⟩ | ⟨a, h⟩ <;> simp only [tag] at h <;> subst h <;> simp [OwnP, D0]

theorem exists_owner (x : G.M A)
    (h : CMVar x ∨ CMOut x ∨ CMAtom x ∨ CMFac x ∨ CMOcc x ∨ CMDigit x) : ∃ y, CMOwn x y := by
  simp only [var_iff, out_iff, atom_iff, fac_iff, occ_iff, digit_iff] at h
  rcases x with ⟨⟨t, w⟩, hx⟩
  cases t <;> simp [Tag.sort] at h
  · exact ⟨D0 G A, own_D0 _ (Or.inl ⟨_, rfl⟩)⟩
  · exact ⟨D0 G A, own_D0 _ (Or.inr ⟨_, rfl⟩)⟩
  · rename_i a
    obtain ⟨hc, hd⟩ := dom_parts_i (G := G) hx
    refine ⟨⟨(.atom a, w), ?_⟩, (own_iff _ _).mpr ⟨rfl, rfl⟩⟩
    exact (domF_iff (G := G) (.atom a) w).mpr ⟨hc, hd⟩
  · rename_i a b
    obtain ⟨hc, hd, -⟩ := dom_parts_i (G := G) hx
    refine ⟨⟨(.fac a, w), ?_⟩, (own_iff _ _).mpr ⟨rfl, rfl⟩⟩
    exact (domF_iff (G := G) (.fac a) w).mpr ⟨hc, hd⟩

/-! ### Well-formedness -/

theorem lex3_irrefl (w : Fin 3 → A) : ¬Lex3 w w := by
  simp [Lex3]

theorem lex3_trans {u v w : Fin 3 → A} (h1 : Lex3 u v) (h2 : Lex3 v w) : Lex3 u w := by
  unfold Lex3 at *
  rcases h1 with h1 | ⟨e1, h1 | ⟨f1, h1⟩⟩ <;> rcases h2 with h2 | ⟨e2, h2 | ⟨f2, h2⟩⟩
  all_goals first
    | exact Or.inl (lt_trans h1 h2)
    | exact Or.inl (h1.trans_eq e2)
    | exact Or.inl (e1 ▸ h2)
    | exact Or.inr ⟨e1.trans e2, Or.inl (lt_trans h1 h2)⟩
    | exact Or.inr ⟨e1.trans e2, Or.inl (h1.trans_eq f2)⟩
    | exact Or.inr ⟨e1.trans e2, Or.inl (f1 ▸ h2)⟩
    | exact Or.inr ⟨e1.trans e2, Or.inr ⟨f1.trans f2, lt_trans h1 h2⟩⟩

theorem lex3_total (u v : Fin 3 → A) : Lex3 u v ∨ u = v ∨ Lex3 v u := by
  unfold Lex3
  rcases lt_trichotomy (u 0) (v 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (u 1) (v 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
    · rcases lt_trichotomy (u 2) (v 2) with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
      · refine Or.inr (Or.inl (funext fun i => ?_))
        fin_cases i <;> assumption
      · exact Or.inr (Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩))
  · exact Or.inr (Or.inr (Or.inl h0))

theorem wfOrder : WFOrder (G.M A) := by
  refine ⟨fun x h => ?_, fun x y z h1 h2 => ?_, fun x y => ?_⟩
  · rw [lt_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact lex3_irrefl _ h
  · rw [lt_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lex3_trans h1 h2⟩
  · simp only [lt_iff]
    rcases lt_trichotomy (rank (tag x)) (rank (tag y)) with h | h | h
    · exact Or.inl (Or.inl h)
    · have ht := rank_injective h
      rcases lex3_total (co x) (co y) with h' | h' | h'
      · exact Or.inl (Or.inr ⟨ht, h'⟩)
      · exact Or.inr (Or.inl (ext_of ht h'))
      · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem wfSorts : WFSorts (G.M A) := by
  intro x
  refine ⟨⟨(tag x).sort, (srt_iff x _).mpr rfl⟩, fun i j hi hj => ?_⟩
  rw [srt_iff] at hi hj
  exact hi.symm.trans hj

omit [Finite A] [Nonempty A] in
theorem srcP_shape {t₁ t₂ : Tag VK AK LK} {w₁ w₂ : Fin 3 → A} (h : G.SrcP t₁ t₂ w₁ w₂) :
    ∃ a v, t₁ = .atom a ∧ t₂ = .var v := by
  cases t₁ <;> cases t₂ <;> simp_all [SrcP]

omit [Finite A] [Nonempty A] in
theorem tgtP_shape {t₁ t₂ : Tag VK AK LK} {w₁ w₂ : Fin 3 → A} (h : G.TgtP t₁ t₂ w₁ w₂) :
    ∃ a v, t₁ = .atom a ∧ t₂ = .var v := by
  cases t₁ <;> cases t₂ <;> simp_all [TgtP]

omit [Finite A] [Nonempty A] in
theorem labP_shape {t₁ t₂ : Tag VK AK LK} {w₁ w₂ : Fin 3 → A} (h : G.LabP t₁ t₂ w₁ w₂) :
    ∃ a b l, t₁ = .occ a b ∧ t₂ = .letter l := by
  cases t₁ <;> cases t₂ <;> simp_all [LabP]

omit [Finite A] [Nonempty A] in
theorem ownP_shape {t₁ t₂ : Tag VK AK LK} {w₁ w₂ : Fin 3 → A} (h : OwnP t₁ t₂ w₁ w₂) :
    ((∃ v, t₁ = .var v) ∨ (∃ a, t₁ = .atom a)) ∧ t₂ = .disj ∨
    (∃ a, t₁ = .fac a ∧ t₂ = .atom a ∧ w₁ = w₂) ∨
    (∃ a b, t₁ = .occ a b ∧ t₂ = .fac a ∧ w₁ = w₂) := by
  cases t₁ <;> cases t₂ <;> simp_all [OwnP]

theorem wfTyping : WFTyping (G.M A) := by
  refine ⟨fun x h => absurd h (plus_iff x), fun x h => absurd h (one_iff x), ?_,
    fun x y h => absurd h (ptr_iff x y), ?_, ?_, ?_⟩
  · intro x y h
    rw [own_iff] at h
    simp only [var_iff, out_iff, atom_iff, disj_iff, fac_iff, occ_iff, digit_iff]
    rcases ownP_shape h with ⟨⟨v, hv⟩ | ⟨a, ha⟩, hd⟩ | ⟨a, h1, h2, -⟩ | ⟨a, b, h1, h2, -⟩
    · simp [hv, hd, Tag.sort]
    · simp [ha, hd, Tag.sort]
    · simp [h1, h2, Tag.sort]
    · simp [h1, h2, Tag.sort]
  · intro x y h
    obtain ⟨a, v, hx, hy⟩ := srcP_shape ((src_iff x y).mp h)
    exact ⟨(atom_iff x).mpr (by simp [hx, Tag.sort]), (var_iff y).mpr (by simp [hy, Tag.sort]),
      D0 G A, own_D0 x (Or.inr ⟨a, hx⟩), own_D0 y (Or.inl ⟨v, hy⟩)⟩
  · intro x y h
    obtain ⟨a, v, hx, hy⟩ := tgtP_shape ((tgt_iff x y).mp h)
    exact ⟨(atom_iff x).mpr (by simp [hx, Tag.sort]), (var_iff y).mpr (by simp [hy, Tag.sort]),
      D0 G A, own_D0 x (Or.inr ⟨a, hx⟩), own_D0 y (Or.inl ⟨v, hy⟩)⟩
  · intro x y h
    obtain ⟨a, b, l, hx, hy⟩ := labP_shape ((lab_iff x y).mp h)
    exact ⟨(occ_iff x).mpr (by simp [hx, Tag.sort]), (letter_iff y).mpr (by simp [hy, Tag.sort])⟩

theorem wfFunctional (hG : G.Ok) : WFFunctional (G.M A) := by
  refine ⟨fun x h => ?_, fun x h => absurd h ?_, fun x h => ?_, fun x h => ?_,
    fun x y z => lab_unique, fun x h => absurd h (plus_iff x)⟩
  · obtain ⟨y, hy⟩ := exists_owner x h
    exact ⟨y, hy, fun z hz => own_unique hz hy⟩
  · rw [out_iff]
    rcases x with ⟨⟨t, w⟩, hx⟩
    cases t <;> simp [Tag.sort]
  · rw [atom_iff] at h
    rcases hx : tag x with _ | _ | _ | _ | a | _ | _ <;> rw [hx] at h <;> simp [Tag.sort] at h
    obtain ⟨y, hy⟩ := exists_src hG x a hx
    exact ⟨y, hy, fun z hz => src_unique hz hy⟩
  · rw [atom_iff] at h
    rcases hx : tag x with _ | _ | _ | _ | a | _ | _ <;> rw [hx] at h <;> simp [Tag.sort] at h
    obtain ⟨y, hy⟩ := exists_tgt hG x a hx
    exact ⟨y, hy, fun z hz => tgt_unique hz hy⟩

theorem wellFormed_M (hG : G.Ok) (q : Problem.Param) : wellFormed q (G.M A) :=
  (wellFormed_iff q _).mpr ⟨wfOrder, wfSorts, wfTyping, wfFunctional hG⟩

end Gadget

end PF
