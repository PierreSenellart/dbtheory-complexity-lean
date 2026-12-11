import Proof.Realize

/-!
# The interpreted structure
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc
open DescriptiveComplexity (RelFOInterpretation)

variable (P : Param) (A : Type) [Language.sat.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev XM := (interp P).MapRel A

section Bottom

variable [Finite A] [Nonempty A]

/-- The least element. -/
noncomputable def b0 : A := (Finite.exists_min (id : A → A)).choose

theorem isBot_b0 : IsBot (b0 A) := (Finite.exists_min (id : A → A)).choose_spec

variable {A}

theorem isBot_iff (a : A) : IsBot a ↔ a = b0 A :=
  ⟨fun h => le_antisymm (h _) (isBot_b0 A _), fun h => h ▸ isBot_b0 A⟩

theorem canonB_iff (k : Kind) (w : Fin 3 → A) : CanonB k w ↔ Canon (b0 A) k w := by
  simp only [CanonB, Canon, isBot_iff]

end Bottom

/-! ### Domains -/

section Domain

variable {P A} [Finite A] [Nonempty A]

theorem dom_cnt (i : Fin (NC P)) (w : Fin 3 → A) :
    (domF P (.cnt i)).Realize w ↔ w = fun _ => b0 A := by
  simp only [domF, Formula.realize_inf, DescriptiveComplexity.realize_botF, isBot_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    funext c
    fin_cases c <;> assumption
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

theorem dom_val (k : Kind) (w : Fin 3 → A) :
    (domF P (.val k)).Realize w ↔ Canon (b0 A) k w := by
  simp only [domF, realize_canonKF, canonB_iff]
  rfl

theorem dom_fct (h : Fin P.q.length) (k : Kind) (w : Fin 3 → A) :
    (domF P (.fct h k)).Realize w ↔ patK k = shp P h ∧ Canon (b0 A) k w ∧
      (∃ τ, Emb (cnfOf A) τ ∧ projV (shp P h) (full τ) = decode k w) ∧ (cnfOf A).NoEmpty := by
  simp only [domF]
  split_ifs with hk
  · simp only [Formula.realize_inf, realize_canonKF, canonB_iff, realize_projExF hk,
      realize_noEmptyF]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  · simp only [Formula.realize_bot, false_iff]
    exact fun h => hk h.1

end Domain

/-! ### Elements -/

section Elements

variable {P A} [Finite A] [Nonempty A]

/-- The counter elements. -/
noncomputable def cElem (i : Fin (NC P)) : XM P A :=
  ⟨(.cnt i, fun _ => b0 A), (dom_cnt i _).mpr rfl⟩

/-- The value elements. -/
noncomputable def valElem (v : Val A) : XM P A :=
  ⟨(.val (kindOf v), coordsOf (b0 A) v), (dom_val (P := P) _ _).mpr (canon_coordsOf _ v)⟩

theorem eq_cElem {x : XM P A} {i : Fin (NC P)} (h : x.1.1 = .cnt i) : x = cElem i := by
  obtain ⟨⟨t, w⟩, hx⟩ := x
  simp only at h
  subst h
  have := (dom_cnt i w).mp hx
  subst this
  rfl

theorem cElem_injective : Function.Injective (cElem (P := P) (A := A)) := by
  intro i j h
  have := congrArg (fun x : XM P A => x.1.1) h
  simp only [cElem, Tag.cnt.injEq] at this
  exact this

theorem valElem_eq_iff {y : XM P A} {k : Kind} (hy : y.1.1 = .val k) (v : Val A) :
    y = valElem v ↔ decode k y.1.2 = v := by
  obtain ⟨⟨t, w⟩, hyd⟩ := y
  simp only at hy ⊢
  subst hy
  have hc := (dom_val (P := P) k w).mp hyd
  constructor
  · intro e
    have e1 := congrArg (fun x : XM P A => x.1.1) e
    have e2 := congrArg (fun x : XM P A => x.1.2) e
    simp only [valElem, Tag.val.injEq] at e1 e2
    rw [e1, e2, decode_kindOf]
  · intro e
    apply Subtype.ext
    simp only [valElem]
    rw [← e, kindOf_decode, coordsOf_decode hc]

theorem valElem_injective : Function.Injective (valElem (P := P) (A := A)) := by
  intro v v' h
  have := (valElem_eq_iff (y := valElem v) (k := kindOf v) rfl v').mp h
  simp only [valElem] at this
  rwa [decode_kindOf] at this

end Elements

/-! ### The order -/

section Order

/-- The sort key of an element. -/
noncomputable def key (x : XM P A) : ℕ ×ₗ (A ×ₗ (A ×ₗ A)) :=
  toLex (tagRank x.1.1, toLex (x.1.2 0, toLex (x.1.2 1, x.1.2 2)))

theorem key_injective : Function.Injective (key P A) := by
  intro x y h
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply Subtype.ext
  apply Prod.ext (tagRank_inj h1)
  funext c
  fin_cases c <;> assumption

noncomputable instance instLinearOrderXM : LinearOrder (XM P A) :=
  LinearOrder.lift' (key P A) (key_injective P A)

theorem le_iff_key {x y : XM P A} : x ≤ y ↔ key P A x ≤ key P A y := Iff.rfl

theorem tagRank_le_of_le {x y : XM P A} (h : x ≤ y) : tagRank x.1.1 ≤ tagRank y.1.1 := by
  rw [le_iff_key] at h
  simp only [key, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem lt_of_tagRank_lt {x y : XM P A} (h : tagRank x.1.1 < tagRank y.1.1) : x < y := by
  apply lt_of_le_of_ne
  · rw [le_iff_key]
    simp only [key, Prod.Lex.toLex_le_toLex]
    exact Or.inl h
  · rintro rfl; exact lt_irrefl _ h

variable [Finite A]

noncomputable instance instFintypeXM : Fintype (XM P A) :=
  @Fintype.ofFinite _ ((interp P).mapRel_finite A)

/-- The number of elements. -/
noncomputable def NN : ℕ := Fintype.card (XM P A)

/-- The enumeration of the elements along the order. -/
noncomputable def eo : Fin (NN P A) ≃o XM P A := Fintype.orderIsoFinOfCardEq _ rfl

end Order

/-! ### The relations -/

section Relations

variable {P A}

theorem relMap_le (x y : XM P A) : RelMap (Spec.sLe P) ![x, y] ↔ x ≤ y := by
  rw [RelFOInterpretation.relMap_mapRel, le_iff_key]
  change (leTF P x.1.1 y.1.1).Realize _ ↔ _
  unfold leTF
  split_ifs with h1 h2
  · simp only [Formula.realize_top, true_iff]
    simp only [key, Prod.Lex.toLex_le_toLex]
    exact Or.inl h1
  · simp only [Formula.realize_bot, false_iff, not_le]
    simp only [key, Prod.Lex.toLex_lt_toLex]
    exact Or.inl h2
  · have he : tagRank x.1.1 = tagRank y.1.1 := by omega
    rw [realize_lex3F]
    simp only [key, Prod.Lex.toLex_le_toLex, he, lt_irrefl, false_or, true_and]
    rfl

theorem relMap_fact (x : XM P A) : RelMap (Spec.sFact P) ![x] ↔ IsFactTag P x.1.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (if IsFactTag P x.1.1 then (⊤ : satOrd.Formula (Fin 1 × Fin 3)) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem relMap_rel (x k : XM P A) :
    RelMap (Spec.sRel P) ![x, k] ↔ ∃ i, k.1.1 = .cnt i ∧ (i : ℕ) < relOf P x.1.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (if ∃ i, k.1.1 = .cnt i ∧ (i : ℕ) < relOf P x.1.1 then
    (⊤ : satOrd.Formula (Fin 2 × Fin 3)) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem relMap_arg (x k : XM P A) :
    RelMap (Spec.sArg P) ![x, k] ↔ ∃ i, k.1.1 = .cnt i ∧ (i : ℕ) < arOf P x.1.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (if ∃ i, k.1.1 = .cnt i ∧ (i : ℕ) < arOf P x.1.1 then
    (⊤ : satOrd.Formula (Fin 2 × Fin 3)) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem relMap_annBit (x p : XM P A) :
    RelMap (Spec.sAnnBit P) ![x, p] ↔ IsFctTag P x.1.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (if IsFctTag P x.1.1 then (⊤ : satOrd.Formula (Fin 2 × Fin 3)) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem relMap_argBit (x i p : XM P A) :
    RelMap (Spec.sArgBit P) ![x, i, p] ↔
      (argBitF P x.1.1 i.1.1 p.1.1).Realize
        (fun q : Fin 3 × Fin 3 => (![x, i, p] q.1).1.2 q.2) := by
  rw [RelFOInterpretation.relMap_mapRel]
  rfl

end Relations

end Proof
