import Proof.HardInterp

/-!
# Reading the target structure of the reduction

The target structure is well formed, and every instance read off it has the gadget's
queries (up to the namings) and the bound `|Δ|`.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace EDHard

/-- Any well-formed finite structure reads some instance. -/
theorem exists_reads (B : Type) [Language.editDist.Structure B] [Finite B] (hW : WFProp B) :
    ∃ x, Reads B x := by
  have : Fintype B := Fintype.ofFinite B
  let S := FinPresentation.ofStructure (L := Language.editDist) B
  let g := FinPresentation.equivOfStructure (L := Language.editDist) B
  have hW' : WFProp (Fin S.card) :=
    (wellFormed_iff _).mp ((wellFormed.iso_invariant g).mp ((wellFormed_iff B).mpr hW))
  have hd : decode S = some (⟨⟨dList S EDAns1, dBody S EDAtom1⟩, ⟨dList S EDAns2, dBody S EDAtom2⟩,
      (Finset.univ.filter fun b : Fin S.card => EDBnd b).card⟩) := by
    simp only [decode, hW', ite_true]
  obtain ⟨-, hr⟩ := reads_decode (S := S) (by rw [hd]; rfl)
  exact ⟨_, reads_equiv g.symm hr⟩

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem posE_injective : Function.Injective (posE A) := by
  intro i j h
  simp only [posE, Prod.mk.injEq, Tg.pos.injEq] at h
  exact h.1

theorem posE_ne : posE A false ≠ posE A true := fun h => by
  have := posE_injective h
  simp at this

theorem argsOf_length_le (F : AF A) : (argsOf F).length ≤ 2 := by
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp [argsOf, argSpec]

theorem argsOf_length_of_symOf {F G : AF A} (h : symOf F = symOf G) :
    (argsOf F).length = (argsOf G).length := by
  obtain ⟨k, a, b⟩ := F
  obtain ⟨k', a', b'⟩ := G
  cases k <;> cases k' <;> simp [symOf, symK, argsOf, argSpec] at h ⊢

/-- The target structure is well formed. -/
theorem wf_M : WFProp (M A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ h
    obtain ⟨h1, h2⟩ := (relMap_lt p p).mp h
    exact posE_ne (h1.symm.trans h2)
  · intro p q r _ _ _ hpq hqr
    obtain ⟨-, h1⟩ := (relMap_lt p q).mp hpq
    obtain ⟨h2, -⟩ := (relMap_lt q r).mp hqr
    exact absurd (h2.symm.trans h1) posE_ne
  · intro p q hp hq
    obtain ⟨i, rfl⟩ := (relMap_pos p).mp hp
    obtain ⟨j, rfl⟩ := (relMap_pos q).mp hq
    cases i <;> cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ((relMap_lt _ _).mpr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ((relMap_lt _ _).mpr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl rfl)
  · intro p x y hx; exact absurd hx (relMap_ans1 _ _)
  · intro p x y hx; exact absurd hx (relMap_ans2 _ _)
  · intro a p x y hx hy
    obtain ⟨F, i, w, rfl, rfl, hw, rfl⟩ := (relMap_arg _ _ _).mp hx
    obtain ⟨F', i', w', hF, hi, hw', rfl⟩ := (relMap_arg _ _ _).mp hy
    obtain rfl := atomE_injective hF
    obtain rfl := posE_injective hi
    rw [hw] at hw'
    cases hw'
    rfl
  · intro p q x _ _ _ hx; exact absurd hx (relMap_ans1 _ _)
  · intro p q x _ _ _ hx; exact absurd hx (relMap_ans2 _ _)
  · intro a p q x _ _ hqp hx
    obtain ⟨rfl, rfl⟩ := (relMap_lt q p).mp hqp
    obtain ⟨F, i, w, rfl, hi, hw, rfl⟩ := (relMap_arg _ _ _).mp hx
    obtain rfl := posE_injective hi
    have hlen : 0 < (argsOf F).length := by
      have := (List.getElem?_eq_some_iff.mp hw).1
      simp at this
      omega
    refine ⟨varE ((argsOf F)[0]'hlen), (relMap_arg _ _ _).mpr ⟨F, false, _, rfl, rfl, ?_, rfl⟩⟩
    simp [List.getElem?_eq_getElem hlen]
  · rintro a (ha | ha)
    · obtain ⟨F, rfl, -⟩ := (relMap_atom1 a).mp ha
      exact ⟨_, (relMap_sym _ _).mpr ⟨F, rfl, rfl⟩⟩
    · obtain ⟨F, rfl, -⟩ := (relMap_atom2 a).mp ha
      exact ⟨_, (relMap_sym _ _).mpr ⟨F, rfl, rfl⟩⟩
  · intro a s s' hs hs'
    obtain ⟨F, rfl, rfl⟩ := (relMap_sym _ _).mp hs
    obtain ⟨F', hF, rfl⟩ := (relMap_sym _ _).mp hs'
    rw [atomE_injective hF]

theorem posIdx_false : posIdx (posE A false : M A) = 0 := by
  unfold posIdx
  refine card_eq_of_range (U := M A) (fun a : Fin 0 => a.elim0) (fun a => a.elim0) _ ?_
  intro u
  simp only [IsEmpty.exists_iff, iff_false, not_and]
  intro _ h
  exact posE_ne ((relMap_lt _ _).mp h).2

theorem posIdx_true : posIdx (posE A true : M A) = 1 := by
  unfold posIdx
  refine card_eq_of_range (U := M A) (fun _ : Fin 1 => posE A false) (fun a b _ => Subsingleton.elim a b) _ ?_
  intro u
  constructor
  · rintro ⟨-, h⟩
    exact ⟨0, ((relMap_lt _ _).mp h).1.symm⟩
  · rintro ⟨-, rfl⟩
    exact ⟨(relMap_pos _).mpr ⟨false, rfl⟩, (relMap_lt _ _).mpr ⟨rfl, rfl⟩⟩

theorem posIdx_posE (i : Bool) : posIdx (posE A i : M A) = i.toNat := by
  cases i
  · exact posIdx_false
  · exact posIdx_true

theorem listRead_args (ν : M A → ℕ) (F : AF A) :
    ListRead (EDArg (atomE F : M A)) ν ((argsOf F).map (ν ∘ varE)) := by
  intro k m
  constructor
  · intro h
    rw [List.getElem?_map] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    have hk : k < 2 := ((List.getElem?_eq_some_iff.mp hw).1).trans_le (argsOf_length_le F)
    refine ⟨posE A (decide (k = 1)), varE w, (relMap_pos _).mpr ⟨_, rfl⟩, ?_, ?_, rfl⟩
    · rw [posIdx_posE]
      interval_cases k <;> rfl
    · refine (relMap_arg _ _ _).mpr ⟨F, decide (k = 1), w, rfl, rfl, ?_, rfl⟩
      interval_cases k <;> simpa using hw
  · rintro ⟨p, y, -, hk, hR, rfl⟩
    obtain ⟨F', i, w, hF, rfl, hw, rfl⟩ := (relMap_arg _ _ _).mp hR
    obtain rfl := atomE_injective hF
    rw [posIdx_posE] at hk
    subst hk
    simp [hw]

theorem factRead_atomE (ν τ : M A → ℕ) (F : AF A) (f : Fact) :
    FactRead ν τ (atomE F : M A) f ↔ f = enc (ν ∘ varE) (τ ∘ symE) F := by
  constructor
  · rintro ⟨⟨s, hs, hsf⟩, hl⟩
    obtain ⟨F', hF, rfl⟩ := (relMap_sym _ _).mp hs
    obtain rfl := atomE_injective hF
    have := listRead_unique hl (listRead_args ν F)
    exact Prod.ext hsf.symm this
  · rintro rfl
    exact ⟨⟨_, (relMap_sym _ _).mpr ⟨F, rfl, rfl⟩, rfl⟩, listRead_args ν F⟩

theorem ans_nil {R : M A → M A → Prop} (hR : ∀ p v, ¬R p v) {ν : M A → ℕ} {l : List ℕ}
    (h : ListRead R ν l) : l = [] := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_nil]
  by_contra hk
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hk
  obtain ⟨p, v, -, -, hpv, -⟩ := (h k m).mp hm
  exact hR p v hpv

theorem body_iff {Atom : M A → Prop} {P : AK → Prop}
    (hAtom : ∀ z, Atom z ↔ ∃ F, z = atomE F ∧ Valid F ∧ P F.1) {ν τ : M A → ℕ} {q : CQ}
    (h : ∀ f, f ∈ q.body ↔ ∃ a, Atom a ∧ FactRead ν τ a f) (f : Fact) :
    f ∈ q.body ↔ ∃ F, (Valid F ∧ P F.1) ∧ f = enc (ν ∘ varE) (τ ∘ symE) F := by
  rw [h]
  constructor
  · rintro ⟨a, ha, hf⟩
    obtain ⟨F, rfl, hv, hp⟩ := (hAtom a).mp ha
    exact ⟨F, ⟨hv, hp⟩, (factRead_atomE ν τ F f).mp hf⟩
  · rintro ⟨F, ⟨hv, hp⟩, hf⟩
    exact ⟨atomE F, (hAtom _).mpr ⟨F, rfl, hv, hp⟩, (factRead_atomE ν τ F f).mpr hf⟩

theorem card_bnd : Nat.card {b : M A // EDBnd b} = (Fd A).card := by
  classical
  rw [← Finset.card_image_of_injective _ atomE_injective, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)
  change RelMap edBnd ![b] ↔ _
  rw [relMap_bnd, Finset.mem_image]
  constructor
  · rintro ⟨F, rfl, hv, hd⟩
    exact ⟨F, mem_Fd.mpr ⟨hv, hd⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, rfl, mem_Fd.mp hF⟩

/-- **The instances read off the target structure** are the gadget's. -/
theorem isYes_iff_of_reads {x : Instance} (hx : Reads (M A) x) :
    IsYes x ↔ SatSide A true ∧ ¬SatSide A false := by
  obtain ⟨ν₁, ν₂, τ, h1, h2, h3, hq1, hq2, hn⟩ := hx
  have ha1 : x.q1.answerVars = [] := ans_nil (fun p v => relMap_ans1 p v) hq1.1
  have ha2 : x.q2.answerVars = [] := ans_nil (fun p v => relMap_ans2 p v) hq2.1
  have hb1 := body_iff relMap_atom1 hq1.2
  have hb2 := body_iff relMap_atom2 hq2.2
  set e₁ : GV A → ℕ := ν₁ ∘ varE
  set e₂ : GV A → ℕ := ν₂ ∘ varE
  set t : GS A → ℕ := τ ∘ symE
  have he₁ : Function.Injective e₁ := h1.comp varE_injective
  have he₂ : Function.Injective e₂ := h2.comp varE_injective
  have ht : Function.Injective t := h3.comp symE_injective
  have hc1 : canonInst x.q1 = (F1 A).image (enc e₁ t) := by
    ext f
    rw [canonInst, List.mem_toFinset, hb1, Finset.mem_image]
    simp only [mem_F1, eq_comm]
  have hc2 : canonInst x.q2 = (F2 A).image (enc e₂ t) := by
    ext f
    rw [canonInst, List.mem_toFinset, hb2, Finset.mem_image]
    simp only [mem_F2, eq_comm]
  have hbound : x.bound = (Fd A).card := hn.trans card_bnd
  have hwf : WellFormed x := by
    refine ⟨⟨fun v hv => by simp [ha1] at hv, by simp [ha1]⟩,
      ⟨fun v hv => by simp [ha2] at hv, by simp [ha2]⟩, ?_, by simp [ha1, ha2]⟩
    have key : ∀ f ∈ x.q1.body ++ x.q2.body, ∃ F, f.1 = t (symOf F) ∧
        f.2.length = (argsOf F).length := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨F, -, rfl⟩ := (hb1 f).mp hf
        exact ⟨F, rfl, by simp [enc]⟩
      · obtain ⟨F, -, rfl⟩ := (hb2 f).mp hf
        exact ⟨F, rfl, by simp [enc]⟩
    intro f hf g hg hfg
    obtain ⟨F, hF1, hF2⟩ := key f hf
    obtain ⟨G, hG1, hG2⟩ := key g hg
    rw [hF2, hG2]
    exact argsOf_length_of_symOf (ht (hF1.symm.trans (hfg.trans hG1)))
  constructor
  · rintro ⟨-, C₁, C₂, ρ, hC1, hC2, -, hcard⟩
    rw [hc1, ha1] at hC1
    rw [hc2, ha2] at hC2
    rw [hbound] at hcard
    exact no_dir he₁ he₂ ht hC1 hC2 hcard
  · rintro ⟨hφ, hψ⟩
    obtain ⟨C₁, C₂, ρ, hC1, hC2, -, hcard⟩ := yes_dir he₁ he₂ ht hφ hψ
    refine ⟨hwf, C₁, C₂, ρ, ?_, ?_, by simp [ha1, ha2], ?_⟩
    · rw [hc1, ha1]; exact hC1
    · rw [hc2, ha2]; exact hC2
    · rw [hbound]; exact hcard

end EDHard
