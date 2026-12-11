import Spec

/-!
# Reading an instance back from a well-formed structure

Every finite nonempty structure satisfying the well-formedness condition is isomorphic to the
encoding of some instance (through the decoder of `Spec`), and the facts of that instance can
be read from the structure through the isomorphism.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

attribute [local instance] Spec.encStr

variable (P : Problem.Param)

section General

variable {M : Type} [(Spec.L P).Structure M]

theorem wf_of_equiv {N : Type} [(Spec.L P).Structure N] (e : M ≃[Spec.L P] N)
    (h : Spec.WF P M) : Spec.WF P N :=
  (Spec.realize_wfSentence P).mp
    ((StrongHomClass.realize_sentence e _).mp ((Spec.realize_wfSentence P).mpr h))

theorem decode [Finite M] [Nonempty M] (hW : Spec.WF P M) :
    ∃ D : Problem.Instance, Nonempty (M ≃[Spec.L P] Fin (Spec.card P D)) ∧
      (Spec.problem P M ↔ Problem.IsYes P D) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  let S := FinPresentation.ofStructure (L := Spec.L P) M
  let g := FinPresentation.equivOfStructure (L := Spec.L P) M
  have hpos : 0 < S.card := Fintype.card_pos
  have hW' : Spec.wellFormed P (Fin S.card) :=
    (Spec.realize_wfSentence P).mpr (wf_of_equiv P g hW)
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (Spec.dec_total P S hpos hW')
  obtain ⟨φ⟩ := Spec.dec_equiv P hD
  refine ⟨D, ⟨φ.comp g⟩, ?_⟩
  rw [Spec.dec_sound P S D hD]
  exact (Spec.problem P).iso_invariant g

end General

section Enc

variable {P} {D : Problem.Instance}

theorem shaped_of_wf (h : Spec.WF P (Fin (Spec.card P D))) : Spec.Shaped P D := by
  by_contra hs
  obtain ⟨y, _⟩ := h.somePos
  exact Spec.enc_relMap_unshaped P hs _ _ (h.refl y)

theorem wellFormed_of_wf (h : Spec.WF P (Fin (Spec.card P D))) : D.WellFormed P.q := by
  have hs := shaped_of_wf h
  have hcard := Spec.card_of_shaped P hs
  refine ⟨hs, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map, Prod.mk.injEq] at hab
    by_contra hne
    have hne' : a ≠ b := fun h => hne (Fin.ext h)
    let xa : Fin (Spec.card P D) := (⟨a, by rw [hcard]; omega⟩ : Fin (Spec.card P D))
    let xb : Fin (Spec.card P D) := (⟨b, by rw [hcard]; omega⟩ : Fin (Spec.card P D))
    have hfa : Spec.IsFact (q := P) xa := by
      rw [Spec.IsFact, Spec.enc_relMap P hs, Spec.shapedRel_fact_iff]; exact ha
    have hfb : Spec.IsFact (q := P) xb := by
      rw [Spec.IsFact, Spec.enc_relMap P hs, Spec.shapedRel_fact_iff]; exact hb
    have hxab : xa ≠ xb := by
      intro h; apply hne'; have := congrArg Fin.val h; exact this
    have hat : ∀ j, Spec.IsAtom (q := P) j xa ↔ Spec.IsAtom (q := P) j xb := by
      intro j
      rw [Spec.IsAtom, Spec.IsAtom, Spec.enc_relMap P hs, Spec.enc_relMap P hs,
        Spec.shapedRel_atom_iff, Spec.shapedRel_atom_iff]
      simp only [Matrix.cons_val_fin_one]
      exact ⟨fun ⟨_, h⟩ => ⟨hb, hab.1 ▸ h⟩, fun ⟨_, h⟩ => ⟨ha, hab.1.symm ▸ h⟩⟩
    obtain ⟨y, jt, hy⟩ := h.noDup xa xb hfa hfb hxab hat
    apply hy
    rw [Spec.Arg, Spec.Arg, Spec.enc_relMap P hs, Spec.enc_relMap P hs,
      Spec.shapedRel_arg_iff, Spec.shapedRel_arg_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨h1, h2, _, h3, h4⟩
      exact ⟨h1, h2, hb, hab.1 ▸ h3, hab.2 ▸ h4⟩
    · rintro ⟨h1, h2, _, h3, h4⟩
      exact ⟨h1, h2, ha, hab.1.symm ▸ h3, hab.2.symm ▸ h4⟩
  · obtain ⟨x, y, hxy⟩ := h.someAnn
    rw [Spec.Ann, Spec.enc_relMap P hs, Spec.shapedRel_ann_iff] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    obtain ⟨_, _, hx, hbit⟩ := hxy
    refine ⟨_, List.getElem_mem hx, fun h0 => ?_⟩
    rw [h0, Nat.zero_testBit] at hbit
    exact absurd hbit (by simp)

end Enc

section Read

variable {P} {M : Type} [(Spec.L P).Structure M] {D : Problem.Instance}
  (hs : Spec.Shaped P D) (e : M ≃[Spec.L P] Fin (Spec.card P D))

include hs in
theorem isFact_iff (x : M) : Spec.IsFact (q := P) x ↔ (e x : ℕ) < D.length := by
  rw [Spec.IsFact, relMap_equiv₁ e]
  exact (Spec.enc_relMap P hs _ _).trans (Spec.shapedRel_fact_iff P _)

include hs in
theorem isAtom_iff (j : Fin P.q.length) (x : M) :
    Spec.IsAtom j x ↔ ∃ h : (e x : ℕ) < D.length, D[(e x : ℕ)].rel = (P.q.atom j).rel := by
  rw [Spec.IsAtom, relMap_equiv₁ e]
  exact (Spec.enc_relMap P hs _ _).trans (Spec.shapedRel_atom_iff P _ j)

include hs in
theorem arg_iff (j : Fin P.q.length) (t : Fin (P.q.atom j).arity) (x y : M) :
    Spec.Arg j t x y ↔ D.length ≤ (e y : ℕ) ∧ ∃ h : (e x : ℕ) < D.length,
      D[(e x : ℕ)].rel = (P.q.atom j).rel ∧
        ((D[(e x : ℕ)].args[t.val]?).getD 0).testBit ((e y : ℕ) - D.length) = true := by
  rw [Spec.Arg, relMap_equiv₂ e]
  refine (Spec.enc_relMap P hs _ _).trans ?_
  rw [Spec.shapedRel_arg_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have := (e y).isLt
  have hc := Spec.card_of_shaped P hs
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, ?_, h3⟩
    change (e y : ℕ) < Spec.card P D at this
    omega

include hs in
theorem ann_iff (x y : M) :
    Spec.Ann (q := P) x y ↔ D.length ≤ (e y : ℕ) ∧ ∃ h : (e x : ℕ) < D.length,
        D[(e x : ℕ)].ann.testBit ((e y : ℕ) - D.length) = true := by
  rw [Spec.Ann, relMap_equiv₂ e]
  refine (Spec.enc_relMap P hs _ _).trans ?_
  rw [Spec.shapedRel_ann_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have := (e y).isLt
  have hc := Spec.card_of_shaped P hs
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, ?_, h3⟩
    change (e y : ℕ) < Spec.card P D at this
    omega

include hs in
theorem lt_card (y : M) : (e y : ℕ) < D.length + Spec.width D := by
  have := (e y).isLt
  have hc := Spec.card_of_shaped P hs
  omega

/-- The element of `M` at the bit position `b`. -/
noncomputable def posAt (b : ℕ) (hb : b < Spec.width D) : M :=
  e.symm (⟨D.length + b, by rw [Spec.card_of_shaped P hs]; omega⟩ : Fin (Spec.card P D))

theorem e_posAt (b : ℕ) (hb : b < Spec.width D) :
    (e (posAt hs e b hb) : ℕ) = D.length + b := by
  simp [posAt]

/-- The number with the bits of `n` at positions below `W` is determined by those bits. -/
theorem eq_two_pow_of_bits {n W b0 : ℕ} (hn : n < 2 ^ W) (hb0 : b0 < W)
    (h : ∀ b < W, n.testBit b = true ↔ b = b0) : n = 2 ^ b0 := by
  apply Spec.eq_of_testBit_lt hn (Nat.pow_lt_pow_right (by norm_num) hb0)
  intro b hb
  rw [Nat.testBit_two_pow]
  by_cases hbb : b = b0
  · subst hbb; simp [(h b hb).mpr rfl]
  · have : n.testBit b ≠ true := fun h' => hbb ((h b hb).mp h')
    simp only [Bool.not_eq_true] at this
    rw [this]; simp [Ne.symm hbb]

theorem eq_zero_of_bits {n W : ℕ} (hn : n < 2 ^ W) (h : ∀ b < W, n.testBit b = false) :
    n = 0 := by
  apply Spec.eq_of_testBit_lt hn (Nat.two_pow_pos W)
  intro b hb
  rw [h b hb, Nat.zero_testBit]

theorem eq_all_of_bits {n W : ℕ} (hn : n < 2 ^ W) (h : ∀ b < W, n.testBit b = true) :
    n = 2 ^ W - 1 := by
  apply Spec.eq_of_testBit_lt hn (by have := Nat.one_le_two_pow (n := W); omega)
  intro b hb
  rw [h b hb, Nat.testBit_two_pow_sub_one]
  simp [hb]

include hs in
/-- **Reading a fact.** If the fact element `x` of `M` (with atom `j`) has, for each
attribute, at most one bit `vals t`, and every bit position in its annotation, then the fact
of `D` at the position of `x` is the one these bits describe. -/
theorem read_fact (x : M) (j : Fin P.q.length) (hj : Spec.IsAtom j x)
    (vals : Fin (P.q.atom j).arity → Option M)
    (hvals : ∀ t y, Spec.Arg j t x y ↔ vals t = some y)
    (hvf : ∀ t y, vals t = some y → ¬ Spec.IsFact (q := P) y)
    (hann : ∀ y, ¬ Spec.IsFact (q := P) y → Spec.Ann (q := P) x y) :
    ∃ h : (e x : ℕ) < D.length, D[(e x : ℕ)] =
      { rel := (P.q.atom j).rel,
        args := List.ofFn fun t => match vals t with
          | none => 0
          | some y => 2 ^ ((e y : ℕ) - D.length),
        ann := 2 ^ Spec.width D - 1 } := by
  obtain ⟨hx, hrel⟩ := (isAtom_iff hs e j x).mp hj
  refine ⟨hx, ?_⟩
  have hmem : D[(e x : ℕ)] ∈ D := List.getElem_mem hx
  have hlen : D[(e x : ℕ)].args.length = (P.q.atom j).arity := Spec.shaped_arity P hs hx hrel
  have h2 : D[(e x : ℕ)].args = List.ofFn fun t => match vals t with
      | none => 0
      | some y => 2 ^ ((e y : ℕ) - D.length) := by
    apply List.ext_getElem (by simp [hlen])
    intro t ht _
    simp only [List.getElem_ofFn]
    have ht' : t < (P.q.atom j).arity := by omega
    have hlt : D[(e x : ℕ)].args[t] < 2 ^ Spec.width D :=
      Spec.lt_two_pow_width (Spec.mem_nums_flatMap hmem (by simp [Spec.nums]))
    have hbits : ∀ b (hb : b < Spec.width D), D[(e x : ℕ)].args[t].testBit b = true ↔
        Spec.Arg j ⟨t, ht'⟩ x (posAt hs e b hb) := by
      intro b hb
      rw [arg_iff hs e, e_posAt, Nat.add_sub_cancel_left]
      simp only [List.getElem?_eq_getElem ht, Option.getD_some]
      constructor
      · intro h; exact ⟨by omega, hx, hrel, h⟩
      · rintro ⟨_, _, _, h⟩; exact h
    cases hv : vals ⟨t, ht'⟩ with
    | none =>
      apply eq_zero_of_bits hlt
      intro b hb
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      have := (hvals _ _).mp ((hbits b hb).mp hc)
      rw [hv] at this
      cases this
    | some y =>
      have hyf := hvf _ _ hv
      have hy1 : D.length ≤ (e y : ℕ) := by
        rw [isFact_iff hs e] at hyf; omega
      have hy2 := lt_card hs e y
      apply eq_two_pow_of_bits hlt (by omega)
      intro b hb
      rw [hbits b hb, hvals, hv, Option.some.injEq]
      constructor
      · intro h; rw [h, e_posAt]; omega
      · intro h
        apply e.injective
        apply Fin.ext
        rw [e_posAt]
        omega
  have h3 : D[(e x : ℕ)].ann = 2 ^ Spec.width D - 1 := by
    have hlt : D[(e x : ℕ)].ann < 2 ^ Spec.width D :=
      Spec.lt_two_pow_width (Spec.mem_nums_flatMap hmem (by simp [Spec.nums]))
    apply eq_all_of_bits hlt
    intro b hb
    have h := hann (posAt hs e b hb) (by rw [isFact_iff hs e, e_posAt]; omega)
    rw [ann_iff hs e, e_posAt, Nat.add_sub_cancel_left] at h
    obtain ⟨_, _, h⟩ := h
    exact h
  calc D[(e x : ℕ)] = ⟨D[(e x : ℕ)].rel, D[(e x : ℕ)].args, D[(e x : ℕ)].ann⟩ := rfl
    _ = _ := by rw [hrel, h2, h3]

end Read

end Proof
