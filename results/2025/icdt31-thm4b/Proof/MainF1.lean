import Proof.Params

/-!
# Formulas of the main phase, part 1: domain, validity, time
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param}

section Defs

variable {α : Type}

/-- `if P then φ else ⊤`. -/
noncomputable def impF (P : Prop) [Decidable P] (φ : (Lq q).Formula α) : (Lq q).Formula α :=
  if P then φ else ⊤

/-- An atom relation. -/
noncomputable def atomRF (j : Fin (edbList q).length) (x : Fin (edbArity q j + 1) → α) :
    (Lq q).Formula α :=
  Relations.formula ((LHom.sumInl : L q →ᴸ Lq q).onRelation (asRel (Rel.atom j)))
    fun i => Term.var (x i)

/-- `o` is an object of the active domain. -/
noncomputable def inDomF (o : α) : (Lq q).Formula α :=
  r1F .obj o ⊓ Formula.iSup fun j : Fin (edbList q).length =>
    Formula.iExs (Fin (edbArity q j + 1))
      (atomRF j (fun i => Sum.inr i) ⊓
        Formula.iSup fun i : Fin (edbArity q j) => eqF (Sum.inr i.succ) (Sum.inl o))

/-- The validity of a main node. -/
noncomputable def validMF (μ : MM q) (s : Slot q → α) : (Lq q).Formula α :=
  Formula.iInf (fun i : Fin (ar q μ.c) => inDomF (s (oSl μ.c i))) ⊓
    match μ.z with
    | .inl _ => r1F .tm (s tS)
    | .inr _ => ⊤

/-- Equality of two counters. -/
noncomputable def tupEqF {m : ℕ} (s s' : Fin m → α) : (Lq q).Formula α :=
  Formula.iInf fun j => eqF (s j) (s' j)

/-- The second counter is the successor of the first. -/
noncomputable def tupSuccF {m : ℕ} (s s' : Fin m → α) : (Lq q).Formula α :=
  Formula.iSup fun p : Fin m =>
    Formula.iInf (fun j : Fin m => impF (j < p) (eqF (s j) (s' j))) ⊓ succF (s p) (s' p) ⊓
      Formula.iInf fun j : Fin m => impF (p < j) (maxF (s j) ⊓ minF (s' j))

/-- The timestamp of the second node is that of the first plus `d`. -/
noncomputable def timeRelF (z z' : Fin (2 * KK q + 1) ⊕ Bool) (d : ℤ) (s s' : Slot q → α) :
    (Lq q).Formula α :=
  match z, z' with
  | .inl δ, .inl δ' => distF ((δ : ℤ) - KK q + d - ((δ' : ℤ) - KK q)) (s tS) (s' tS)
  | .inl δ, .inr true => ifF ((δ : ℤ) - KK q + d = KK q + 1)
      (lastF (s tS) ⊓ minTupF (fun j => s' (cS j)))
  | .inl δ, .inr false => ifF ((δ : ℤ) - KK q + d = -(KK q : ℤ) - 1)
      (firstF (s tS) ⊓ minTupF (fun j => s' (cS j)))
  | .inr true, .inl δ' => ifF (d = -1 ∧ (δ' : ℤ) - KK q = KK q)
      (minTupF (fun j => s (cS j)) ⊓ lastF (s' tS))
  | .inr false, .inl δ' => ifF (d = 1 ∧ (δ' : ℤ) - KK q = -(KK q : ℤ))
      (minTupF (fun j => s (cS j)) ⊓ firstF (s' tS))
  | .inr true, .inr true =>
      if d = 0 then tupEqF (fun j => s (cS j)) (fun j => s' (cS j))
      else if d = 1 then tupSuccF (fun j => s (cS j)) (fun j => s' (cS j))
      else tupSuccF (fun j => s' (cS j)) (fun j => s (cS j))
  | .inr false, .inr false =>
      if d = 0 then tupEqF (fun j => s (cS j)) (fun j => s' (cS j))
      else if d = 1 then tupSuccF (fun j => s' (cS j)) (fun j => s (cS j))
      else tupSuccF (fun j => s (cS j)) (fun j => s' (cS j))
  | .inr true, .inr false => ⊥
  | .inr false, .inr true => ⊥

/-- The argument slots of two nodes agree. -/
noncomputable def argsEqF (c : Fin (nI q)) (s s' : Slot q → α) : (Lq q).Formula α :=
  Formula.iInf fun i : Fin (ar q c) => eqF (s (oSl c i)) (s' (oSl c i))

end Defs

section Realize

variable {α : Type} {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] {v : α → A}

@[simp] theorem realize_impF (P : Prop) [Decidable P] (φ : (Lq q).Formula α) :
    (impF P φ).Realize v ↔ (P → φ.Realize v) := by
  unfold impF
  split_ifs with h <;> simp [h]

@[simp] theorem realize_atomRF (j : Fin (edbList q).length) (x : Fin (edbArity q j + 1) → α) :
    (atomRF j x).Realize v ↔ RelMap (L := L q) (Rel.atom j) (v ∘ x) := by
  rw [atomRF, Formula.realize_rel]
  rfl

theorem realize_tupEqF {m : ℕ} (s s' : Fin m → α) :
    (tupEqF (q := q) s s').Realize v ↔ (v ∘ s) = (v ∘ s') := by
  simp only [tupEqF, Formula.realize_iInf, realize_eqF, funext_iff, Function.comp_apply]

theorem realize_tupSuccF {m : ℕ} (s s' : Fin m → α) :
    (tupSuccF (q := q) s s').Realize v ↔ TupSucc (v ∘ s) (v ∘ s') := by
  simp only [tupSuccF, Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf,
    realize_impF, realize_eqF, realize_succF, realize_maxF, realize_minF, TupSucc,
    Function.comp_apply]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, h3⟩
    exact ⟨p, h1, h2, h3⟩
  · rintro ⟨p, h1, h2, h3⟩
    exact ⟨p, ⟨h1, h2⟩, h3⟩

theorem realize_validMF' (μ : MM q) (s : Slot q → α) :
    (validMF μ s).Realize v ↔ (∀ i, (inDomF (q := q) (s (oSl μ.c i))).Realize v) ∧
      ∀ δ, μ.z = .inl δ → Rel1 (q := q) .tm (v (s tS)) := by
  unfold validMF
  rw [Formula.realize_inf, Formula.realize_iInf]
  refine and_congr_right' ?_
  rcases μ with ⟨sk, c, z⟩
  cases z with
  | inl δ => simp
  | inr b => simp

variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

theorem realize_inDomF (o : α) :
    (inDomF (q := q) o).Realize v ↔ Rel1 (q := q) .obj (v o) ∧ I.db.InDomain (name (q := q) (v o)) := by
  simp only [inDomF, Formula.realize_inf, realize_r1F, Formula.realize_iSup, Formula.realize_iExs,
    realize_atomRF, realize_eqF, Sum.elim_inr, Sum.elim_inl]
  refine and_congr_right fun ho => ?_
  rw [inDomain_iff hW hI]
  constructor
  · rintro ⟨j, x, hx, i, hi⟩
    exact ⟨v o, ho, rfl, j, x, hx, i, hi⟩
  · rintro ⟨o', ho', hn, j, x, hx, i, hi⟩
    have : o' = v o := name_inj hW ho' ho hn
    subst this
    exact ⟨j, x, hx, i, hi⟩

theorem realize_validMF (μ : MM q) (s : Slot q → α) :
    (validMF μ s).Realize v ↔ ValidM I μ (v ∘ s) := by
  rw [realize_validMF', ValidM]
  simp only [realize_inDomF hW hI, Function.comp_apply]

omit hI in
theorem realize_timeRelF (hn : 1 ≤ tmCount q A) (z z' : Fin (2 * KK q + 1) ⊕ Bool) (d : ℤ)
    (hd : -1 ≤ d ∧ d ≤ 1) (s s' : Slot q → α)
    (hz : ∀ δ, z = .inl δ → Rel1 (q := q) .tm (v (s tS)))
    (hz' : ∀ δ, z' = .inl δ → Rel1 (q := q) .tm (v (s' tS))) :
    (timeRelF z z' d s s').Realize v ↔ relIdx z' (v ∘ s') = relIdx z (v ∘ s) + d := by
  have hnz : ((tmCount q A : ℕ) : ℤ) ≥ 1 := by exact_mod_cast hn
  have hl0 : ∀ u : Fin (mB q) → A, (0 : ℤ) ≤ lexv u := fun u => by positivity
  cases z with
  | inl δ =>
    have ht := hz δ rfl
    have h0 := tix_nonneg (q := q) (v (s tS))
    have h1 := tix_lt hW ht
    have hδ := δ.isLt
    cases z' with
    | inl δ' =>
      have ht' := hz' δ' rfl
      simp only [timeRelF, realize_distF hW, relIdx, Function.comp_apply]
      constructor
      · rintro ⟨-, -, h⟩; omega
      · intro h; exact ⟨ht, ht', by omega⟩
    | inr b =>
      cases b with
      | true =>
        simp only [timeRelF, realize_ifF, Formula.realize_inf, realize_lastF hW, realize_minTupF,
          relIdx, Function.comp_apply]
        have hl : lexv (ctr (v ∘ s')) = 0 ↔ ∀ p a, v (s' (cS p)) ≤ a := lexv_zero_iff _
        rw [← hl]
        have := hl0 (ctr (v ∘ s'))
        constructor
        · rintro ⟨h1', ⟨-, h2⟩, h3⟩
          simp only [tix] at *
          omega
        · intro h
          simp only [tix] at *
          refine ⟨by omega, ⟨ht, by omega⟩, by omega⟩
      | false =>
        simp only [timeRelF, realize_ifF, Formula.realize_inf, realize_firstF hW, realize_minTupF,
          relIdx, Function.comp_apply]
        have hl : lexv (ctr (v ∘ s')) = 0 ↔ ∀ p a, v (s' (cS p)) ≤ a := lexv_zero_iff _
        rw [← hl]
        have := hl0 (ctr (v ∘ s'))
        constructor
        · rintro ⟨h1', ⟨-, h2⟩, h3⟩
          simp only [tix] at *
          omega
        · intro h
          simp only [tix] at *
          refine ⟨by omega, ⟨ht, by omega⟩, by omega⟩
  | inr b =>
    have hl : lexv (ctr (v ∘ s)) = 0 ↔ ∀ p a, v (s (cS p)) ≤ a := lexv_zero_iff _
    have hls := hl0 (ctr (v ∘ s))
    cases z' with
    | inl δ' =>
      have ht' := hz' δ' rfl
      have h0 := tix_nonneg (q := q) (v (s' tS))
      have h1 := tix_lt hW ht'
      have hδ := δ'.isLt
      cases b with
      | true =>
        simp only [timeRelF, realize_ifF, Formula.realize_inf, realize_lastF hW, realize_minTupF,
          relIdx, Function.comp_apply]
        rw [← hl]
        constructor
        · rintro ⟨⟨h1', h1''⟩, h2, -, h3⟩
          simp only [tix] at *
          omega
        · intro h
          simp only [tix] at *
          refine ⟨⟨by omega, by omega⟩, by omega, ht', by omega⟩
      | false =>
        simp only [timeRelF, realize_ifF, Formula.realize_inf, realize_firstF hW, realize_minTupF,
          relIdx, Function.comp_apply]
        rw [← hl]
        constructor
        · rintro ⟨⟨h1', h1''⟩, h2, -, h3⟩
          simp only [tix] at *
          omega
        · intro h
          simp only [tix] at *
          refine ⟨⟨by omega, by omega⟩, by omega, ht', by omega⟩
    | inr b' =>
      have hls' := hl0 (ctr (v ∘ s'))
      have key : ∀ u u' : Fin (mB q) → A, (u = u' ↔ lexv u = lexv u') := fun u u' =>
        ⟨fun h => h ▸ rfl, fun h => ofLex_toLex u ▸ ofLex_toLex u' ▸
          congrArg ofLex (orank_inj' h)⟩
      cases b <;> cases b' <;> simp only [timeRelF, relIdx]
      · rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with rfl | rfl | rfl
        · simp only [if_true, realize_tupEqF]
          rw [show (v ∘ fun j => s (cS j)) = ctr (v ∘ s) from rfl,
            show (v ∘ fun j => s' (cS j)) = ctr (v ∘ s') from rfl, key]
          omega
        · simp only [show (1 : ℤ) ≠ 0 by omega, if_false, if_true, realize_tupSuccF]
          rw [show (v ∘ fun j => s (cS j)) = ctr (v ∘ s) from rfl,
            show (v ∘ fun j => s' (cS j)) = ctr (v ∘ s') from rfl, lexv_succ_iff]
          omega
        · simp only [show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, if_false,
            realize_tupSuccF]
          rw [show (v ∘ fun j => s (cS j)) = ctr (v ∘ s) from rfl,
            show (v ∘ fun j => s' (cS j)) = ctr (v ∘ s') from rfl, lexv_succ_iff]
          omega
      · simp only [Formula.realize_bot, false_iff]
        omega
      · simp only [Formula.realize_bot, false_iff]
        omega
      · rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with rfl | rfl | rfl
        · simp only [if_true, realize_tupEqF]
          rw [show (v ∘ fun j => s (cS j)) = ctr (v ∘ s) from rfl,
            show (v ∘ fun j => s' (cS j)) = ctr (v ∘ s') from rfl, key]
          omega
        · simp only [show (1 : ℤ) ≠ 0 by omega, if_false, if_true, realize_tupSuccF]
          rw [show (v ∘ fun j => s (cS j)) = ctr (v ∘ s) from rfl,
            show (v ∘ fun j => s' (cS j)) = ctr (v ∘ s') from rfl, lexv_succ_iff]
          omega
        · simp only [show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, if_false,
            realize_tupSuccF]
          rw [show (v ∘ fun j => s (cS j)) = ctr (v ∘ s) from rfl,
            show (v ∘ fun j => s' (cS j)) = ctr (v ∘ s') from rfl, lexv_succ_iff]
          omega

theorem gAtom_eq_iff {c c' : Fin (nI q)} {X Y : Slot q → A} :
    gAtom c X = gAtom c' Y ↔ c = c' ∧ ∀ i : Fin (ar q c), name (q := q) (X (oSl c i)) =
      name (q := q) (Y (oSl c ⟨i, i.2⟩)) := by
  constructor
  · intro h
    have hc : c = c' := idbR_inj q (congrArg GroundAtom.rel h)
    subst hc
    refine ⟨rfl, fun i => ?_⟩
    have := congrArg (fun g => g.args[(i : ℕ)]?) h
    simpa [gAtom] using this
  · rintro ⟨rfl, h⟩
    simp only [gAtom, GroundAtom.mk.injEq, true_and]
    exact congrArg List.ofFn (funext h)

theorem realize_argsEqF (c : Fin (nI q)) (s s' : Slot q → α)
    (ho : ∀ i, Rel1 (q := q) .obj (v (s (oSl c i))))
    (ho' : ∀ i, Rel1 (q := q) .obj (v (s' (oSl c i)))) :
    (argsEqF c s s').Realize v ↔ gAtom c (v ∘ s) = gAtom c (v ∘ s') := by
  rw [gAtom_eq_iff hW hI]
  simp only [argsEqF, Formula.realize_iInf, realize_eqF, Function.comp_apply, true_and]
  exact forall_congr' fun i => ⟨fun h => h ▸ rfl, fun h => name_inj hW (ho i) (ho' i) h⟩

end Realize

end Proof
