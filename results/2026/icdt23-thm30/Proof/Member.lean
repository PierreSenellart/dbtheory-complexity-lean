import Proof.Kernel6

/-!
# Membership in NP

For every bound `k`, the kernel sentence, under one existential second-order block, defines
`wellFormed k ⊓ problem k` on finite structures.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Kr

variable {k : ℕ}

theorem realize_kernel {A : Type} [Language.negQuery.Structure A] [Fintype A] [Nonempty A]
    (ρ : (blk k).Assignment A) :
    @Sentence.Realize (L' k) A (kStr ρ) (kernel k) ↔
      ∃ hwf : Spec.WellFormedStr A, RestProp hwf ρ := by
  letI := (blk k).structure ρ
  letI := kStr ρ
  have hw : Sentence.Realize (L := L' k) (M := A) (LHom.sumInl.onSentence Spec.wfSent) ↔
      Spec.WellFormedStr A := by
    rw [LHom.sumInl.realize_onSentence (M := A) Spec.wfSent]
    exact Spec.realize_wfSentence
  have hr : (Formula.iAlls (Fin 1) ((restF (k := k)).relabel fun _ => Sum.inr 0)).Realize
      (default : Empty → A) ↔ ∀ a : A, Rz ρ restF (fun _ => a) := by
    rw [Formula.realize_iAlls]
    constructor
    · intro h a
      have := h fun _ => a
      rw [Formula.realize_relabel] at this
      exact this
    · intro h i
      rw [Formula.realize_relabel]
      exact h (i 0)
  unfold kernel
  rw [Sentence.Realize, Formula.realize_inf]
  change Sentence.Realize (L := L' k) (M := A) (LHom.sumInl.onSentence Spec.wfSent) ∧ _ ↔ _
  rw [hw, hr]
  constructor
  · rintro ⟨hwf, h⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨hwf, (rz_rest hwf _).mp (h a)⟩
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, fun a => (rz_rest hwf _).mpr h⟩

/-! ### Skolemization -/

section Skolem

variable {A : Type} [Language.negQuery.Structure A] [Fintype A] [Nonempty A]
  (hwf : Spec.WellFormedStr A)

/-- The relations of a certificate of the criterion. -/
abbrev CC (k : ℕ) (A : Type) :=
  (Pres.Slot k A A → Pres.Slot k A A → Prop) × (Pres.Slot k A A → Pres.Slot k A A → Prop) ×
    (A → Option (Fin k) → A → Prop)

/-- The relations of a certificate of non-unifiability. -/
abbrev CU (A : Type) :=
  (Pres.Slot 1 A A → Pres.Slot 1 A A → Prop) × (Pres.Slot 1 A A → Pres.Slot 1 A A → Prop)

/-- The assignment built from certificates. -/
def mkρ (cc : (Fin k → A) → CC k A) (cu : A → CU A) : (blk k).Assignment A
  | .E c c' => fun w => (cc fun i => w (Fin.castAdd 4 i)).1
      (c, w (Fin.natAdd k 0), w (Fin.natAdd k 1)) (c', w (Fin.natAdd k 2), w (Fin.natAdd k 3))
  | .O c c' => fun w => (cc fun i => w (Fin.castAdd 4 i)).2.1
      (c, w (Fin.natAdd k 0), w (Fin.natAdd k 1)) (c', w (Fin.natAdd k 2), w (Fin.natAdd k 3))
  | .H c => fun w => (cc fun i => w (Fin.castAdd 2 i)).2.2 (w (Fin.natAdd k 0)) c
      (w (Fin.natAdd k 1))
  | .E1 c c' => fun w => (cu (w (Fin.castAdd 4 0))).1
      (c, w (Fin.natAdd 1 0), w (Fin.natAdd 1 1)) (c', w (Fin.natAdd 1 2), w (Fin.natAdd 1 3))
  | .O1 c c' => fun w => (cu (w (Fin.castAdd 4 0))).2
      (c, w (Fin.natAdd 1 0), w (Fin.natAdd 1 1)) (c', w (Fin.natAdd 1 2), w (Fin.natAdd 1 3))

omit [Fintype A] [Nonempty A] in
theorem Erel_mk (cc : (Fin k → A) → CC k A) (cu : A → CU A) (s : Fin k → A) :
    Erel (mkρ cc cu) s = (cc s).1 := by
  funext u v
  simp [Erel, mkρ, Fin.append_left, Fin.append_right]

omit [Fintype A] [Nonempty A] in
theorem Orel_mk (cc : (Fin k → A) → CC k A) (cu : A → CU A) (s : Fin k → A) :
    Orel (mkρ cc cu) s = (cc s).2.1 := by
  funext u v
  simp [Orel, mkρ, Fin.append_left, Fin.append_right]

omit [Fintype A] [Nonempty A] in
theorem Hrel_mk (cc : (Fin k → A) → CC k A) (cu : A → CU A) (s : Fin k → A) :
    Hrel (mkρ cc cu) s = (cc s).2.2 := by
  funext x c x'
  simp [Hrel, mkρ, Fin.append_left, Fin.append_right]

omit [Fintype A] [Nonempty A] in
theorem E1rel_mk (cc : (Fin k → A) → CC k A) (cu : A → CU A) (x : A) :
    E1rel (mkρ cc cu) ![x] = (cu x).1 := by
  funext u v
  simp only [E1rel, mkρ, Fin.append_left, Fin.append_right]
  rfl

omit [Fintype A] [Nonempty A] in
theorem O1rel_mk (cc : (Fin k → A) → CC k A) (cu : A → CU A) (x : A) :
    O1rel (mkρ cc cu) ![x] = (cu x).2 := by
  funext u v
  simp only [O1rel, mkρ, Fin.append_left, Fin.append_right]
  rfl

theorem pres_isYes_iff :
    IsYes k (Spec.pres hwf).query ↔ ∃ ρ : (blk k).Assignment A, RestProp hwf ρ := by
  classical
  set P := Spec.pres hwf
  have hinj : ∀ x x', P.isP x → P.isP x' → P.atm x = P.atm x' → x = x' :=
    fun x x' hx hx' h => Spec.pres_inj hwf (Or.inl ⟨hx, hx'⟩) h
  have hninj : ∀ x x', P.isN x → P.isN x' → P.atm x = P.atm x' → x = x' :=
    fun x x' hx hx' h => Spec.pres_inj hwf (Or.inr ⟨hx, hx'⟩) h
  rw [P.isYes_iff k hinj, P.safe_iff]
  have hinj_iff : ∀ xs : Fin (k + 1) → A,
      Function.Injective xs ↔ ∀ i j, i = j ∨ xs i ≠ xs j := by
    intro xs
    constructor
    · intro h i j
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr fun he => hij (h he)
    · intro h i j he
      rcases h i j with h | h
      · exact h
      · exact absurd he h
  constructor
  · rintro ⟨hsafe, hN, hall⟩
    have hN' : ∀ x y : A, Spec.IsNeg x → Spec.IsNeg y → x = y :=
      fun x y hx hy => hninj x y hx hy (hN x y hx hy)
    -- the negated atom, if any
    let nb₀ : A := if h : ∃ nb, Spec.IsNeg nb then Classical.choose h else Classical.arbitrary A
    have hnb₀ : ∀ nb, Spec.IsNeg nb → nb = nb₀ := by
      intro nb hnb
      have h : ∃ nb, Spec.IsNeg nb := ⟨nb, hnb⟩
      simp only [nb₀, dif_pos h]
      exact hN' _ _ hnb (Classical.choose_spec h)
    let cc : (Fin k → A) → CC k A := fun s =>
      if h : ∃ E O H, P.CertCrit s nb₀ E O H then
        (Classical.choose h, Classical.choose (Classical.choose_spec h),
          Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      else (fun _ _ => False, fun _ _ => False, fun _ _ _ => False)
    have hcc : ∀ s, (∃ E O H, P.CertCrit s nb₀ E O H) →
        P.CertCrit s nb₀ (cc s).1 (cc s).2.1 (cc s).2.2 := by
      intro s h
      simp only [cc, dif_pos h]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    let cu : A → CU A := fun x =>
      if h : ∃ E O, P.CertU x nb₀ E O then
        (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else (fun _ _ => False, fun _ _ => False)
    have hcu : ∀ x, (∃ E O, P.CertU x nb₀ E O) → P.CertU x nb₀ (cu x).1 (cu x).2 := by
      intro x h
      simp only [cu, dif_pos h]
      exact Classical.choose_spec (Classical.choose_spec h)
    refine ⟨mkρ cc cu, ?_, hN', fun nb hnb => ?_⟩
    · intro x p hx hp hv
      obtain ⟨y, j', hy, hj', he⟩ := hsafe x p hx hp hv
      exact ⟨y, j', hy, hj', he⟩
    · obtain rfl := hnb₀ nb hnb
      obtain ⟨hu, hc⟩ := hall _ hnb
      refine ⟨fun xs hxs hd => ?_, fun s hs => ?_⟩
      · obtain ⟨i, hi⟩ := hu xs ((hinj_iff xs).mpr hd) hxs
        refine ⟨i, ?_⟩
        rw [E1rel_mk, O1rel_mk]
        exact hcu _ ((P.certU_iff (xs i) _).mpr hi)
      · rw [Erel_mk, Orel_mk, Hrel_mk]
        exact hcc s (Pres.certCrit_complete (hc s hs))
  · rintro ⟨ρ, hsafe, hN', hall⟩
    refine ⟨hsafe, fun x y hx hy => by rw [hN' x y hx hy], fun nb hnb => ?_⟩
    obtain ⟨hu, hc⟩ := hall nb hnb
    refine ⟨fun xs hxs hp => ?_, fun s hs hcons => ?_⟩
    · obtain ⟨i, hi⟩ := hu xs hp ((hinj_iff xs).mp hxs)
      exact ⟨i, (P.certU_iff (xs i) nb).mp ⟨_, _, hi⟩⟩
    · rcases Pres.certCrit_sound (hc s hs) with h | h
      · exact absurd hcons h
      · exact h

end Skolem

/-- **Membership in NP**, for every bound `k`. -/
theorem problem_mem_NP (k : ℕ) : (Spec.wellFormed k ⊓ Spec.problem k) ∈ NP := by
  show SigmaSODefinable 1 _
  refine ⟨[blk k], rfl, kernel k, ?_⟩
  intro A _ _ _
  letI inst : Fintype A := Fintype.ofFinite A
  rw [DecisionProblem.min_holds]
  change (A ⊨ Spec.wfSent ∧ ∃ _ : Fintype A, IsYes k (Spec.readQuery (Spec.structTable A))) ↔
    ∃ ρ : (blk k).Assignment A, @Sentence.Realize (L' k) A (kStr ρ) (kernel k)
  simp only [realize_kernel]
  rw [Spec.realize_wfSentence]
  constructor
  · rintro ⟨hwf, h, hy⟩
    have hy' : IsYes k (@Spec.readQuery A inst (Spec.structTable A)) := by
      rw [@Spec.readQuery_map A A (Equiv.refl A) h inst (Spec.structTable A)
        (Spec.structTable A) (fun R x => rfl)]
      exact hy
    clear hy h
    rw [← Spec.pres_query hwf] at hy'
    obtain ⟨ρ, hρ⟩ := (pres_isYes_iff hwf).mp hy'
    exact ⟨ρ, hwf, hρ⟩
  · rintro ⟨ρ, hwf, hρ⟩
    refine ⟨hwf, inst, ?_⟩
    rw [← Spec.pres_query hwf]
    exact (pres_isYes_iff hwf).mpr ⟨ρ, hρ⟩

end Kr

end Problem
