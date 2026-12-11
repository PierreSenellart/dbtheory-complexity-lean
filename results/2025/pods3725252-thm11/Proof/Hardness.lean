import Proof.OutRep

/-!
# NP-hardness of Another MCS (with `|Z| ≤ n`)

The output of `outInterp` on a nice input `A` represents the concrete instance
`MCS(A)` of `Proof.Concrete`, whence (Lemmas 1–3 of the paper,
`Concrete.isYes_inst_iff`) it is a yes-instance iff `A` is satisfiable. On inputs
that are not nice the output is not well-formed. Together with the normalization
`SAT ≤ NiceSAT`, this proves NP-hardness.
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity Spec

section Rep

variable {A : Type} [LinearOrder A] [Fintype A] [Language.sat.Structure A] {m : A}

/-- The string `S₀`. -/
def sS0 (m : A) : XT A := (.s0, ![m, m, m, m])

/-- The string of the clause `c`. -/
def sCl (m c : A) : XT A := (.cl, ![c, m, m, m])

/-- The string `Z_i`. -/
def sZ (m i : A) : XT A := (.z, ![i, m, m, m])

theorem sS0_val (hm : IsMin m) : DomSem (sS0 m).1 (sS0 m).2 := by simp [sS0, DomSem, hm]

theorem sCl_val (hm : IsMin m) {c : A} (hc : RelMap satIsClause ![c]) :
    DomSem (sCl m c).1 (sCl m c).2 := by simp [sCl, DomSem, hm, hc]

theorem sZ_val (hm : IsMin m) (i : A) : DomSem (sZ m i).1 (sZ m i).2 := by simp [sZ, DomSem, hm]

theorem canon_of_s0 {x : XT A} (h : x.1 = .s0) : canon m x = sS0 m := by
  obtain ⟨t, w⟩ := x; simp only at h; subst h; rfl

theorem canon_of_cl {x : XT A} (h : x.1 = .cl) : canon m x = sCl m (x.2 0) := by
  obtain ⟨t, w⟩ := x; simp only at h; subst h; rfl

theorem canon_of_z {x : XT A} (h : x.1 = .z) : canon m x = sZ m (x.2 0) := by
  obtain ⟨t, w⟩ := x; simp only at h; subst h; rfl

/-- The number of variables. -/
abbrev nv (A : Type) [Fintype A] : ℕ := Fintype.card A

theorem spells_S0 (hm : IsMin m) :
    Spells (mkOut (sS0 m) (sS0_val hm)) (Concrete.word sym (Concrete.L0 (nv A))) := by
  rw [← rsS0_word m]
  exact spells_out hm _ rfl (rsS0 m) (rsS0_val hm) rsS0_pos (rsS0_pw m) (rsS0_cover hm)

theorem spells_Cl (hm : IsMin m) (hnice : IsNice A) {c : A} (hc : RelMap satIsClause ![c]) :
    Spells (mkOut (sCl m c) (sCl_val hm hc))
      (Concrete.word sym (Concrete.LC (nv A) (litfun c))) := by
  rw [← rsC_word hm c]
  exact spells_out hm _ rfl (rsC m c) (rsC_val hm hc) (rsC_pos c) (rsC_pw m c)
    (rsC_cover hm hnice c)

theorem spells_Z (hm : IsMin m) (i : A) :
    Spells (mkOut (sZ m i) (sZ_val hm i)) (Concrete.word sym (Concrete.LZ (nv A) (rk i))) := by
  rw [← rsZ_word m i]
  exact spells_out hm _ rfl (rsZ m i) (rsZ_val hm i) (rsZ_pos i) (rsZ_pw m i) (rsZ_cover hm i)

open Classical in
/-- The concrete clauses of `A`. -/
noncomputable def clauses (A : Type) [LinearOrder A] [Fintype A] [Language.sat.Structure A] :
    Finset Concrete.Clause :=
  (Finset.univ.filter fun c : A => RelMap satIsClause ![c]).image litfun

/-- The concrete instance `MCS(A)`. -/
noncomputable def instOf (A : Type) [LinearOrder A] [Fintype A] [Language.sat.Structure A] :
    Problem.Instance :=
  Concrete.inst (nv A) sym (clauses A)

theorem mem_clauses {cl : Concrete.Clause} :
    cl ∈ clauses A ↔ ∃ c : A, RelMap satIsClause ![c] ∧ litfun c = cl := by
  classical
  simp [clauses]

/-- **The output represents `MCS(A)`.** -/
theorem represents_out (hm : IsMin m) (hnice : IsNice A) : Represents (Out A) (instOf A) := by
  constructor
  · intro w
    rw [instOf, Concrete.mem_S_iff]
    constructor
    · rintro (rfl | ⟨cl, hcl, rfl⟩)
      · exact ⟨mkOut _ (sS0_val hm), (out_sStr _).mpr (Or.inl rfl), spells_S0 hm⟩
      · obtain ⟨c, hc, rfl⟩ := mem_clauses.mp hcl
        exact ⟨mkOut _ (sCl_val hm hc), (out_sStr _).mpr (Or.inr rfl), spells_Cl hm hnice hc⟩
    · rintro ⟨s, hs, hsp⟩
      rw [IsSStr, out_sStr] at hs
      have hcan := canon_eq hm (out_dom s)
      rcases hs with h | h
      · have hs : s = mkOut _ (sS0_val hm) :=
          out_ext (hcan.symm.trans (canon_of_s0 h))
        subst hs
        exact Or.inl (hsp.unique (spells_S0 hm))
      · have hc : RelMap satIsClause ![s.1.2 0] := by
          have := out_dom s
          rw [h] at this
          exact this.1
        have hs : s = mkOut _ (sCl_val hm hc) :=
          out_ext (hcan.symm.trans (canon_of_cl h))
        rw [hs] at hsp
        exact Or.inr ⟨_, mem_clauses.mpr ⟨_, hc, rfl⟩, hsp.unique (spells_Cl hm hnice hc)⟩
  · intro w
    simp only [instOf, Concrete.inst, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hrk : rk (oiso A ⟨k, hk⟩) = k := rk_oiso _
      refine ⟨mkOut _ (sZ_val hm (oiso A ⟨k, hk⟩)), (out_zStr _).mpr rfl, ?_⟩
      have := spells_Z hm (oiso A ⟨k, hk⟩)
      rwa [hrk] at this
    · rintro ⟨s, hs, hsp⟩
      rw [IsZStr, out_zStr] at hs
      have hcan := canon_eq hm (out_dom s)
      have hs' : s = mkOut _ (sZ_val hm (s.1.2 0)) :=
        out_ext (hcan.symm.trans (canon_of_z hs))
      rw [hs'] at hsp
      exact ⟨_, rk_lt _, (hsp.unique (spells_Z hm _)).symm⟩

/-- No literal occurs in every concrete clause. -/
theorem avoid_of_nice (hnice : IsNice A) :
    ∀ k < nv A, ∀ p, ∃ cl ∈ clauses A, cl k ≠ some p := by
  intro k hk p
  set a := oiso A ⟨k, hk⟩
  have hka : k = rk a := (rk_oiso (A := A) ⟨k, hk⟩).symm
  cases p
  · obtain ⟨c, hc, hnp⟩ := (hnice.2 a).1
    refine ⟨litfun c, mem_clauses.mpr ⟨c, hc, rfl⟩, ?_⟩
    rw [hka, litfun_rk, litOf]
    simp [hnp]
  · obtain ⟨c, hc, hnn⟩ := (hnice.2 a).2
    refine ⟨litfun c, mem_clauses.mpr ⟨c, hc, rfl⟩, ?_⟩
    rw [hka, litfun_rk, litOf]
    split_ifs <;> simp_all

theorem litOf_eq_some_false {c a : A} : litOf c a = some false ↔ RelMap satPosIn ![c, a] := by
  unfold litOf; split_ifs <;> simp_all

theorem litOf_eq_some_true (hnice : IsNice A) {c a : A} (hc : RelMap satIsClause ![c]) :
    litOf c a = some true ↔ RelMap satNegIn ![c, a] := by
  unfold litOf
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff]
    exact fun hn => hnice.1 _ hc _ ⟨h1, hn⟩
  · simp [h2]
  · simp [h2]

/-- The concrete satisfiability is satisfiability. -/
theorem sat_iff (hnice : IsNice A) :
    (∃ f : ℕ → Bool, ∀ cl ∈ clauses A, ∃ k < nv A, cl k = some (f k)) ↔ Satisfiable A := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => f (rk x) = false, fun c hc => ?_⟩
    obtain ⟨k, hk, hck⟩ := hf _ (mem_clauses.mpr ⟨c, hc, rfl⟩)
    set x := oiso A ⟨k, hk⟩
    have hkx : k = rk x := (rk_oiso (A := A) ⟨k, hk⟩).symm
    rw [hkx, litfun_rk] at hck
    refine ⟨x, ?_⟩
    cases hfk : f (rk x)
    · rw [hfk] at hck
      exact Or.inl ⟨litOf_eq_some_false.mp hck, hfk⟩
    · rw [hfk] at hck
      exact Or.inr ⟨(litOf_eq_some_true hnice hc).mp hck, by simp [hfk]⟩
  · rintro ⟨ν, hν⟩
    classical
    refine ⟨fun k => if h : k < nv A then (if ν (oiso A ⟨k, h⟩) then false else true) else false,
      fun cl hcl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_clauses.mp hcl
    obtain ⟨x, hx⟩ := hν c hc
    refine ⟨rk x, rk_lt x, ?_⟩
    rw [litfun_rk]
    simp only [rk_lt x, dif_pos, oiso_rk]
    rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
    · rw [if_pos hx]
      exact litOf_eq_some_false.mpr hp
    · rw [if_neg hx]
      exact (litOf_eq_some_true hnice hc).mpr hn

theorem nv_pos [Nonempty A] : 1 ≤ nv A := Fintype.card_pos

/-- **Correctness on nice inputs.** -/
theorem correct_nice [Nonempty A] (hm : IsMin m) (hnice : IsNice A) :
    ((Out A ⊨ wfSentence) ∧ Spec.Holds (Out A)) ↔ Satisfiable A := by
  rw [holds_iff_of_represents (represents_out hm hnice), instOf,
    Concrete.isYes_inst_iff sym_injective nv_pos (avoid_of_nice hnice), sat_iff hnice]
  exact ⟨fun h => h.2, fun h => ⟨out_wf hm hnice, h⟩⟩

end Rep

/-- **The reduction of Section 3**, from normalized SAT. -/
noncomputable def niceSat_rel_reduction : NiceSAT ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := OTag
  dim := 4
  toRelInterpretation := outInterp
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    exact ⟨.s0, ![m, m, m, m], (realize_domFm (A := A) OTag.s0 ![m, m, m, m]).mpr
      (by simp only [DomSem, IsMin]; exact ⟨hm, hm, hm, hm⟩)⟩
  correct := fun A _ _ _ _ => by
    let _ := Fintype.ofFinite A
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    have hm' : IsMin m := hm
    change ((A ⊨ niceSentence) ∧ Satisfiable A) ↔ (Out A ⊨ wfSentence) ∧ Spec.Holds (Out A)
    rw [realize_niceSentence]
    by_cases hnice : IsNice A
    · rw [correct_nice hm' hnice]
      exact ⟨fun h => h.2, fun h => ⟨hnice, h⟩⟩
    · exact ⟨fun h => absurd h.1 hnice, fun h => absurd h.1 (out_not_wf hm' hnice)⟩

/-- **Another MCS with `|Z| ≤ n` is NP-hard** (on well-formed structures). -/
theorem anotherMcs_NP_hard : NP.Hard (Spec.wellFormed ⊓ Spec.problem) :=
  NP.hard_of_relOrderedReduction niceSat_rel_reduction niceSat_NP_hard

end AMProof
