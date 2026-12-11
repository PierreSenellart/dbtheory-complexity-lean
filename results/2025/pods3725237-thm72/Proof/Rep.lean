import Proof.Minimize

/-!
# Reading an instance off a structure

A finite `crpqVM`-structure with a single disjunct, no output entries, two bound elements and
atoms with unique endpoints represents an explicit instance `inst n (gammaOf …)`, whose atoms
are read off the atom elements, and whose languages are those of the automata whose states
are the elements of the structure (`EN`).
-/

namespace VM

open FirstOrder Language Structure Spec Classical

variable {M : Type} [Fintype M] [Nonempty M] [Language.crpqVM.Structure M]

/-- A numbering of the elements. -/
noncomputable def encE (x : M) : ℕ := (Fintype.equivFin M x).val

/-- Its inverse. -/
noncomputable def decE (k : ℕ) : M :=
  if h : k < Fintype.card M then (Fintype.equivFin M).symm ⟨k, h⟩ else Classical.arbitrary M

omit [Language.crpqVM.Structure M] in
@[simp]
theorem decE_encE (x : M) : decE (encE x) = x := by
  simp [decE, encE]

omit [Language.crpqVM.Structure M] in
theorem encE_inj : Function.Injective (encE (M := M)) := fun x y h => by
  rw [← decE_encE x, ← decE_encE y, h]

variable (M) in
/-- The number of letters. -/
noncomputable def nL : ℕ := Nat.card {x : M // CVLetter x}

/-- The automaton of an atom element, on letters numbered by `letterVal`. -/
noncomputable def EN (α : M) : NFA ℕ M where
  step s c := {s' | ∃ z, CVTrans α s z s' ∧ letterVal (nL M) z = c}
  start := {s | CVInit α s}
  accept := {s | CVFinal α s}

/-- The NFA data of an atom element. -/
noncomputable def nfaOf (α : M) : Problem.NFAData where
  transitions := ((Finset.univ : Finset (M × M × M)).filter
    (fun t => CVTrans α t.1 t.2.1 t.2.2)).toList.map
      (fun t => (encE t.1, letterVal (nL M) t.2.1, encE t.2.2))
  initial := ((Finset.univ : Finset M).filter (CVInit α)).toList.map encE
  final := ((Finset.univ : Finset M).filter (CVFinal α)).toList.map encE

/-- The source of an atom element. -/
noncomputable def srcOf (α : M) : M := Classical.epsilon (CVSrc α)

/-- The target of an atom element. -/
noncomputable def tgtOf (α : M) : M := Classical.epsilon (CVTgt α)

/-- The atom of an atom element. -/
noncomputable def atomOfE (α : M) : Problem.Atom := ⟨encE (srcOf α), nfaOf α, encE (tgtOf α)⟩

/-- The CRPQ read off the atoms of the disjunct `d0`. -/
noncomputable def gammaOf (d0 : M) : Problem.CRPQ :=
  ⟨[], ((Finset.univ : Finset M).filter (fun α => CVAtomOf α d0)).toList.map atomOfE⟩

theorem mem_gammaOf {d0 : M} {a : Problem.Atom} :
    a ∈ (gammaOf d0).atoms ↔ ∃ α, CVAtomOf α d0 ∧ a = atomOfE α := by
  simp [gammaOf, eq_comm]

theorem letterVal_le (z : M) : letterVal (nL M) z ≤ nL M := by
  unfold letterVal
  split_ifs
  · unfold nL
    exact Nat.card_le_card_of_injective (fun y : {y : M // CVLetter y ∧ CVBefore y z} => ⟨y.1, y.2.1⟩)
      fun a b h => Subtype.ext (congrArg Subtype.val h :)
  · exact le_rfl

theorem nfaStates_nfaOf (α : M) : ∀ p ∈ Spec.nfaStates (nfaOf α), ∃ x : M, p = encE x := by
  intro p hp
  simp only [Spec.nfaStates, nfaOf, Finset.mem_union, List.mem_toFinset, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases hp with ((⟨t, ⟨u, -, rfl⟩, rfl⟩ | ⟨t, ⟨u, -, rfl⟩, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem language_atomOfE (α : M) : (atomOfE α).lang.language = (EN α).accepts := by
  symm
  refine Spec.accepts_eq_language_of_image (nfaOf α) decE ?_ (EN α) ?_ ?_ ?_
  · intro p hp q hq h
    obtain ⟨x, rfl⟩ := nfaStates_nfaOf α p hp
    obtain ⟨y, rfl⟩ := nfaStates_nfaOf α q hq
    simp only [decE_encE] at h
    rw [h]
  · intro s c s'
    simp only [EN, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨(s, z, s'), hz, rfl⟩, by simp, rfl, by simp⟩
    · rintro ⟨t, ⟨u, hu, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨u.2.1, by simpa using hu, rfl⟩
  · intro s
    simp only [EN, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, ⟨s, h, rfl⟩, by simp⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
  · intro s
    simp only [EN, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, ⟨s, h, rfl⟩, by simp⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx

/-- The shape of the structures produced by the interpretation. -/
structure GoodShape (d0 : M) : Prop where
  disj : ∀ x, CVDisj x ↔ x = d0
  noPos : ∀ p, ¬CVPosOf p d0
  bnd : Nat.card {x : M // CVBnd x} = 2
  ar : Nat.card {x : M // CVAr x} = 0
  src : ∀ α, CVAtomOf α d0 → ∃ x, CVSrc α x ∧ ∀ y, CVSrc α y → y = x
  tgt : ∀ α, CVAtomOf α d0 → ∃ x, CVTgt α x ∧ ∀ y, CVTgt α y → y = x

theorem srcOf_spec {α : M} (h : ∃ x, CVSrc α x ∧ ∀ y, CVSrc α y → y = x) :
    ∀ y, CVSrc α y ↔ y = srcOf α := by
  obtain ⟨x, hx, hu⟩ := h
  have hs : CVSrc α (srcOf α) := Classical.epsilon_spec ⟨x, hx⟩
  intro y
  exact ⟨fun hy => (hu y hy).trans (hu _ hs).symm, fun hy => hy ▸ hs⟩

theorem tgtOf_spec {α : M} (h : ∃ x, CVTgt α x ∧ ∀ y, CVTgt α y → y = x) :
    ∀ y, CVTgt α y ↔ y = tgtOf α := by
  obtain ⟨x, hx, hu⟩ := h
  have hs : CVTgt α (tgtOf α) := Classical.epsilon_spec ⟨x, hx⟩
  intro y
  exact ⟨fun hy => (hu y hy).trans (hu _ hs).symm, fun hy => hy ▸ hs⟩

theorem atomRep_atomOfE {d0 : M} (hg : GoodShape d0) {α : M} (hα : CVAtomOf α d0) :
    AtomRep (nL M) decE decE α (atomOfE α) where
  src x := by rw [srcOf_spec (hg.src α hα) x]; simp [atomOfE]
  tgt y := by rw [tgtOf_spec (hg.tgt α hα) y]; simp [atomOfE]
  init s := by
    simp only [atomOfE, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨_, ⟨s, h, rfl⟩, by simp⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
  final s := by
    simp only [atomOfE, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨_, ⟨s, h, rfl⟩, by simp⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
  trans_of s z s' h := by
    refine ⟨(encE s, letterVal (nL M) z, encE s'), ?_, by simp, ?_, by simp⟩
    · simp only [atomOfE, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨(s, z, s'), h, rfl⟩
    · exact (min_eq_left (letterVal_le z)).symm
  of_trans t ht := by
    simp only [atomOfE, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact ⟨u.2.1, by simpa using hu, (min_eq_left (letterVal_le _)).symm⟩

theorem mem_allVars_enc {d0 : M} {k : ℕ} (hk : k ∈ allVars (inst (nL M) (gammaOf d0)).query) :
    ∃ x : M, k = encE x := by
  rw [mem_allVars] at hk
  obtain ⟨γ, hγ, hk⟩ := hk
  simp only [inst, List.mem_singleton] at hγ
  subst hγ
  rw [mem_vars_of_output_nil rfl] at hk
  obtain ⟨a, ha, hk⟩ := hk
  obtain ⟨α, -, rfl⟩ := mem_gammaOf.mp ha
  rcases hk with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem mem_allStates_enc {d0 : M} {k : ℕ}
    (hk : k ∈ allStates (inst (nL M) (gammaOf d0)).query) : ∃ x : M, k = encE x := by
  rw [mem_allStates] at hk
  obtain ⟨γ, hγ, a, ha, hk⟩ := hk
  simp only [inst, List.mem_singleton] at hγ
  subst hγ
  obtain ⟨α, -, rfl⟩ := mem_gammaOf.mp ha
  exact nfaStates_nfaOf α k hk

/-- **The structure represents the instance read off it.** -/
theorem represents_gammaOf {d0 : M} (hg : GoodShape d0) :
    Represents M (inst (nL M) (gammaOf d0)) where
  letters := rfl
  bound := hg.bnd
  arity := hg.ar
  rep := by
    refine ⟨fun _ => d0, decE, decE, fun a b _ => Fin.ext (by
      have ha := a.2; have hb := b.2; simp [inst] at ha hb; omega),
      fun x => by rw [hg.disj x]; exact ⟨fun h => ⟨⟨0, by simp [inst]⟩, h.symm⟩,
        fun ⟨_, h⟩ => h.symm⟩, ?_, ?_, ?_⟩
    · intro k hk k' hk' h
      obtain ⟨x, rfl⟩ := mem_allVars_enc hk
      obtain ⟨y, rfl⟩ := mem_allVars_enc hk'
      simp only [decE_encE] at h
      rw [h]
    · intro k hk k' hk' h
      obtain ⟨x, rfl⟩ := mem_allStates_enc hk
      obtain ⟨y, rfl⟩ := mem_allStates_enc hk'
      simp only [decE_encE] at h
      rw [h]
    · intro j
      have : (inst (nL M) (gammaOf d0)).query.disjuncts[j] = gammaOf d0 := by
        obtain ⟨jv, hjv⟩ := j
        simp only [inst, List.length_singleton] at hjv
        have : jv = 0 := by omega
        subst this; rfl
      rw [this]
      refine ⟨⟨Fin.elim0, fun a => a.elim0, fun p => ⟨fun h => absurd h (hg.noPos p),
        fun ⟨t, _⟩ => t.elim0⟩, fun t => t.elim0, fun t => t.elim0⟩, fun a ha => ?_,
        fun α hα => ⟨atomOfE α, mem_gammaOf.mpr ⟨α, hα, rfl⟩, atomRep_atomOfE hg hα⟩⟩
      obtain ⟨α, hα, rfl⟩ := mem_gammaOf.mp ha
      exact ⟨α, hα, atomRep_atomOfE hg hα⟩

/-! ## Letter numbering -/

section Letters

variable (hirr : ∀ x : M, ¬CVBefore x x)
  (htr : ∀ x y z : M, CVBefore x y → CVBefore y z → CVBefore x z)
  (htot : ∀ x y : M, CVLetter x → CVLetter y → x = y ∨ CVBefore x y ∨ CVBefore y x)
include hirr htr

theorem letterVal_lt_of_before {z1 z2 : M} (h1 : CVLetter z1) (h2 : CVLetter z2)
    (hb : CVBefore z1 z2) : letterVal (nL M) z1 < letterVal (nL M) z2 := by
  unfold letterVal
  simp only [h1, h2, ite_true]
  have hsub : {y : M | CVLetter y ∧ CVBefore y z1} ⊂ {y : M | CVLetter y ∧ CVBefore y z2} := by
    refine ⟨fun y hy => ⟨hy.1, htr _ _ _ hy.2 hb⟩, fun h => hirr z1 (h ⟨h1, hb⟩).2⟩
  have := Set.ncard_lt_ncard hsub (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
  exact this

theorem letterVal_lt_nL {z : M} (h : CVLetter z) : letterVal (nL M) z < nL M := by
  unfold letterVal nL
  simp only [h, ite_true]
  have hsub : {y : M | CVLetter y ∧ CVBefore y z} ⊂ {y : M | CVLetter y} :=
    ⟨fun y hy => hy.1, fun hs => hirr z (hs h).2⟩
  have := Set.ncard_lt_ncard hsub (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
  exact this

include htot in
theorem letterVal_inj {z1 z2 : M} (h1 : CVLetter z1) (h2 : CVLetter z2)
    (h : letterVal (nL M) z1 = letterVal (nL M) z2) : z1 = z2 := by
  rcases htot z1 z2 h1 h2 with he | hb | hb
  · exact he
  · have := letterVal_lt_of_before hirr htr h1 h2 hb; omega
  · have := letterVal_lt_of_before hirr htr h2 h1 hb; omega

end Letters

end VM
