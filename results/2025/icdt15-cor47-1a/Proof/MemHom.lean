import Proof.MemFinal

/-!
# Membership: the guessed relation is a homomorphism of the product
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

open Classical

attribute [local instance] xStr

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] [Nonempty A] [Fintype A]

/-- A product element that matters. -/
def Used (f : XM A) : Prop :=
  (∃ c s, RelMap rArgOf ![f, c, s]) ∨ (∃ s, RelMap rTupOf ![f, s])

theorem used_v {f : XM A} (h : Used f) : f.1.1 = .v := by
  rcases h with ⟨c, s, h⟩ | ⟨s, h⟩
  · exact ((argOf_iff f c s).mp h).1.1
  · exact ((tupOf_iff f s).mp h).1.1

section HomOfK

variable (hw : WF A) (hm : WFMs A) {qb : A} (hqb : Qry qb) (ρH : xBlock.Assignment (XM A))
include hw hm hqb

theorem prodHom_of_homK (h : HomK ρH) :
    ∃ b : A, Nex b ∧ ProdHom (GF (M := A)) (exS qb).tuple.length (exS b) := by
  obtain ⟨sb, hnb, hfunc, hcons, hfacts, htup⟩ := h
  obtain ⟨hsb, hnex⟩ := (nb_iff sb).mp hnb
  let b₀ : FB A := ⟨qb, Or.inl hqb⟩
  -- the homomorphism
  let hh : (FB A → ℕ) → ℕ := fun g =>
    if hg : ∃ f so, Used f ∧ Rr ρH f so ∧ vals f = g then valOf (elemOf hg.choose_spec.choose)
    else 0
  have hval : ∀ f so, Used f → Rr ρH f so → hh (vals f) = valOf (elemOf so) ∧ so.1.1 = .s := by
    intro f so hu hr
    have hg : ∃ f' so', Used f' ∧ Rr ρH f' so' ∧ vals f' = vals f := ⟨f, so, hu, hr, rfl⟩
    have hspec := hg.choose_spec.choose_spec
    have he : RelMap rEqv ![hg.choose, f] :=
      eqv_of_vals hw (used_v hspec.1) (used_v hu) hspec.2.2
    have hs := (samev_iff _ _).mp (hcons _ _ _ _ ⟨hspec.2.1, hr, he⟩)
    refine ⟨?_, hs.1.2⟩
    simp only [hh, dif_pos hg]
    exact (sameV_iff hw).mp hs.2
  refine ⟨elemOf sb, hnex, hh, fun R m c' hch => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := choice_back hw hch
    obtain ⟨sa, hfact, hinner⟩ := hfacts c ((rm_isC c).mpr hc)
    obtain ⟨-, hinb, hsame⟩ := (fact_iff ⟨b₀⟩ c sb sa).mp hfact
    have hR : R = valOf (elemOf sa) := ((hch b₀).2.1).symm.trans ((sameV_iff hw).mp (hsame b₀).1)
    have hm' : m = (listOf cgArg (elemOf sa)).length :=
      ((hch b₀).2.2).symm.trans ((sameL_iff hw hw.2.2.2.2.1).mp (hsame b₀).2)
    refine exS_facts.mpr ⟨elemOf sa, hinb, ?_⟩
    refine Prod.ext hR ?_
    show _ = listOf cgArg (elemOf sa)
    apply List.ext_getElem (by simp [hm'])
    intro p hp hp'
    simp only [List.getElem_ofFn]
    have hpm : p < (listOf cgArg (fnOf c b₀)).length := by
      have e : (listOf cgArg (fnOf c b₀)).length = m := (hch b₀).2.2
      rw [e]; simpa using hp
    obtain ⟨f, s, ha, hrk⟩ := vpoint_arg hw hc b₀ hpm
    obtain ⟨so, hso⟩ := hfunc f (Or.inl ⟨c, s, ha⟩)
    obtain ⟨hv, -⟩ := hval f so (Or.inl ⟨c, s, ha⟩) hso
    obtain ⟨so', hat, hsv⟩ := hinner f s so ⟨ha, hso⟩
    obtain ⟨-, harg, hidx, hpt⟩ := (argAt_iff _ _ _).mp hat
    have h1 := entry_get hw hw.2.2.2.2.1 harg hidx hpt
    rw [hrk] at h1
    have h2 := ((samev_iff _ _).mp hsv).2
    rw [vals_argOf hw ha, hrk] at hv
    rw [List.getElem?_eq_getElem hp'] at h1
    rw [hv, Option.some.inj h1]
    exact (sameV_iff hw).mp h2
  · rw [exS_tuple]
    have hlen : (listOf cgTup qb).length = (listOf cgTup (elemOf sb)).length :=
      ((sameL_iff hw hw.2.2.2.2.2).mp (hm.2.2 qb _ hqb (Or.inr hnex))).symm
    apply List.ext_getElem (by simp [exS_tuple, hlen])
    intro p hp hp'
    simp only [List.getElem_ofFn]
    have hpk : p < (listOf cgTup qb).length := by simpa [exS_tuple] using hp
    obtain ⟨f, s, ht, hrk⟩ := vpoint_tup hw hm hqb hpk
    obtain ⟨so, hso⟩ := hfunc f (Or.inr ⟨s, ht⟩)
    obtain ⟨hv, -⟩ := hval f so (Or.inr ⟨s, ht⟩) hso
    obtain ⟨so', hat, hsv⟩ := htup f s so ⟨ht, hso⟩
    obtain ⟨-, htp, hidx, hpt⟩ := (tupAt_iff _ _ _).mp hat
    have h1 := entry_get hw hw.2.2.2.2.2 htp hidx hpt
    rw [hrk] at h1
    have h2 := ((samev_iff _ _).mp hsv).2
    rw [vals_tupOf hw ht, hrk] at hv
    have hp'' : p < (listOf cgTup (elemOf sb)).length := hp'
    rw [List.getElem?_eq_getElem hp''] at h1
    show _ = (listOf cgTup (elemOf sb))[p]
    rw [hv, Option.some.inj h1]
    exact (sameV_iff hw).mp h2

end HomOfK

section KOfHom

variable (hw : WF A) {qb : A} (hqb : Qry qb)
include hw hqb

/-- The guess given by a homomorphism. -/
def hA (h : (FB A → ℕ) → ℕ) : xBlock.Assignment (XM A) :=
  fun _ w => ((show Fin 2 → XM A from w) 0).1.1 = .v ∧ ((show Fin 2 → XM A from w) 1).1.1 = .s ∧
    valOf (elemOf ((show Fin 2 → XM A from w) 1)) = h (vals ((show Fin 2 → XM A from w) 0))

omit hw hqb in
theorem rr_hA (h : (FB A → ℕ) → ℕ) (f so : XM A) :
    Rr (hA h) f so ↔ f.1.1 = .v ∧ so.1.1 = .s ∧ valOf (elemOf so) = h (vals f) := Iff.rfl

theorem homK_of_prodHom {b : A} (hnex : Nex b)
    (hph : ProdHom (GF (M := A)) (exS qb).tuple.length (exS b)) :
    ∃ ρH : xBlock.Assignment (XM A), HomK ρH := by
  obtain ⟨h, hfacts, htup⟩ := hph
  let b₀ : FB A := ⟨qb, Or.inl hqb⟩
  have hfact_of : ∀ c : XM A, c.1.1 = .c → ∃ a, Inb a b ∧ valOf (fnOf c b₀) = valOf a ∧
      listOf cgArg a = List.ofFn (fun p : Fin (listOf cgArg (fnOf c b₀)).length =>
        h (argOf (choiceOf c) p)) := by
    intro c hc
    obtain ⟨a, ha, heq⟩ := exS_facts.mp (hfacts _ _ _ (choice_ok hw hc b₀))
    exact ⟨a, ha, congrArg Prod.fst heq, (congrArg Prod.snd heq).symm⟩
  have htup' : listOf cgTup b = List.ofFn (fun p : Fin (exS qb).tuple.length => h (tupOf GF p)) :=
    htup.symm
  refine ⟨hA h, mkS b, (nb_iff _).mpr ⟨rfl, by simpa using hnex⟩, ?_, ?_, ?_, ?_⟩
  · intro f hu
    rcases hu with ⟨c, s, ha⟩ | ⟨s, ht⟩
    · obtain ⟨⟨hf, hc, -⟩, hpt, hb⟩ := (argOf_iff f c s).mp ha
      obtain ⟨a, -, -, hl⟩ := hfact_of c hc
      have hlt := entry_lt hw (hb b₀).1 (hb b₀).2 hpt
      have hget : (listOf cgArg a)[rank (elemOf s)]? = some (h (vals f)) := by
        rw [hl, List.getElem?_ofFn, vals_argOf hw ha]; simp [hlt]
      obtain ⟨o, -, -, hv⟩ := (getElem?_listOf hw hw.2.2.2.2.1 a _ _).mp hget
      exact ⟨mkS o, (rr_hA h f (mkS o)).mpr ⟨hf, rfl, by simpa using hv⟩⟩
    · obtain ⟨⟨hf, -⟩, hpt, hb⟩ := (tupOf_iff f s).mp ht
      have hlt : rank (elemOf s) < (exS qb).tuple.length := by
        rw [exS_tuple]; exact entry_lt hw (hb b₀).1 (hb b₀).2 hpt
      have hget : (listOf cgTup b)[rank (elemOf s)]? = some (h (vals f)) := by
        rw [htup', List.getElem?_ofFn, vals_tupOf hw ht]; simp [hlt]
      obtain ⟨o, -, -, hv⟩ := (getElem?_listOf hw hw.2.2.2.2.2 b _ _).mp hget
      exact ⟨mkS o, (rr_hA h f (mkS o)).mpr ⟨hf, rfl, by simpa using hv⟩⟩
  · rintro f f' so so' ⟨h1, h2, he⟩
    rw [rr_hA] at h1 h2
    exact (samev_iff _ _).mpr ⟨⟨h1.2.1, h2.2.1⟩, (sameV_iff hw).mpr
      (h1.2.2.trans ((congrArg h (vals_of_eqv hw he)).trans h2.2.2.symm))⟩
  · intro c hc'
    have hc := (rm_isC c).mp hc'
    obtain ⟨a, hinb, hR, hl⟩ := hfact_of c hc
    refine ⟨mkS a, (fact_iff ⟨b₀⟩ c (mkS b) (mkS a)).mpr ⟨⟨hc, rfl, rfl⟩, by simpa using hinb,
      fun bb => ?_⟩, ?_⟩
    · rw [elemOf_mkS]
      obtain ⟨h1, h2⟩ := c_same hc bb b₀
      refine ⟨(sameV_iff hw).mpr (((sameV_iff hw).mp h1).trans hR), (sameL_iff hw hw.2.2.2.2.1).mpr ?_⟩
      rw [hl, List.length_ofFn]; exact (sameL_iff hw hw.2.2.2.2.1).mp h2
    · rintro f sp so ⟨ha, hso⟩
      obtain ⟨⟨-, -, hsp⟩, hpt, hb⟩ := (argOf_iff f c sp).mp ha
      rw [rr_hA] at hso
      have hlt := entry_lt hw (hb b₀).1 (hb b₀).2 hpt
      have hget : (listOf cgArg a)[rank (elemOf sp)]? = some (valOf (elemOf so)) := by
        rw [hl, List.getElem?_ofFn, hso.2.2, vals_argOf hw ha]; simp [hlt]
      obtain ⟨o, ho, ⟨pt, hpt', hidx, hrk⟩, hv⟩ := (getElem?_listOf hw hw.2.2.2.2.1 a _ _).mp hget
      rw [rank_inj hw hpt' hpt hrk] at hidx
      refine ⟨mkS o, (argAt_iff _ _ _).mpr ⟨⟨rfl, rfl, hsp⟩, by simpa using ho,
        by simpa using hidx, hpt⟩, (samev_iff _ _).mpr ⟨⟨hso.2.1, rfl⟩, (sameV_iff hw).mpr ?_⟩⟩
      simpa using hv.symm
  · rintro f sp so ⟨ht, hso⟩
    obtain ⟨⟨-, hsp⟩, hpt, hb⟩ := (tupOf_iff f sp).mp ht
    rw [rr_hA] at hso
    have hlt : rank (elemOf sp) < (exS qb).tuple.length := by
      rw [exS_tuple]; exact entry_lt hw (hb b₀).1 (hb b₀).2 hpt
    have hget : (listOf cgTup b)[rank (elemOf sp)]? = some (valOf (elemOf so)) := by
      rw [htup', List.getElem?_ofFn, hso.2.2, vals_tupOf hw ht]; simp [hlt]
    obtain ⟨o, ho, ⟨pt, hpt', hidx, hrk⟩, hv⟩ := (getElem?_listOf hw hw.2.2.2.2.2 b _ _).mp hget
    rw [rank_inj hw hpt' hpt hrk] at hidx
    refine ⟨mkS o, (tupAt_iff _ _ _).mpr ⟨⟨rfl, rfl, hsp⟩, by simpa using ho,
      by simpa using hidx, hpt⟩, (samev_iff _ _).mpr ⟨⟨hso.2.1, rfl⟩, (sameV_iff hw).mpr ?_⟩⟩
    simpa using hv.symm

end KOfHom

/-- **The kernel holds over the expansion exactly on the complement.** -/
theorem compl_iff (A : Type) [Spec.L.Structure A] [LinearOrder A] [Nonempty A] [Fintype A] :
    (Spec.wellFormed ⊓ Spec.problem)ᶜ A ↔ memQ (XM A) := by
  have hQ : memQ (XM A) ↔ ∃ ρH, KernelP ρH :=
    exists_congr fun ρ => realize_kernel ρ
  rw [hQ]
  show ¬((Spec.wellFormed ⊓ Spec.problem) A) ↔ _
  rw [DecisionProblem.min_holds, wellFormed_iff]
  by_cases hw : WF A
  · obtain ⟨qb, hqb, -⟩ := hw.1
    rw [problem_iff hw hqb]
    by_cases hm : WFMs A
    · have hW := (wfms_iff hw hqb).mp hm
      simp only [kernelP_iff]
      constructor
      · intro h
        by_cases hs : ProdSafe (GF (M := A)) (exS qb).tuple.length
        · obtain ⟨b, hb, hph⟩ : ∃ b : A, Nex b ∧
              ProdHom (GF (M := A)) (exS qb).tuple.length (exS b) := by
            by_contra hc
            push_neg at hc
            exact h ⟨hw, hW, hs, fun b hb => hc b hb⟩
          obtain ⟨ρH, hK⟩ := homK_of_prodHom hw hqb hb hph
          exact ⟨ρH, Or.inr (Or.inr hK)⟩
        · exact ⟨fun _ _ => False, Or.inr (Or.inl fun hsafe =>
            hs ((safe_iff hw hm hqb).mp hsafe))⟩
      · rintro ⟨ρH, hK⟩ ⟨-, -, hs, hneg⟩
        rcases hK with hbad | hns | hhom
        · rcases bad_iff.mp hbad with h | h
          · exact h hw
          · exact h hm
        · exact hns ((safe_iff hw hm hqb).mpr hs)
        · obtain ⟨b, hb, hph⟩ := prodHom_of_homK hw hm hqb ρH hhom
          exact hneg b hb hph
    · constructor
      · intro _; exact ⟨fun _ _ => False, Or.inl (bad_iff.mpr (Or.inr hm))⟩
      · rintro _ ⟨-, hW, -⟩
        exact hm ((wfms_iff hw hqb).mpr hW)
  · constructor
    · intro _; exact ⟨fun _ _ => False, Or.inl (bad_iff.mpr (Or.inl hw))⟩
    · rintro _ ⟨hw', -⟩; exact hw hw'

/-- **Membership in coNEXPTIME.** -/
theorem mem : (Spec.wellFormed ⊓ Spec.problem) ∈ coNEXPTIME := by
  show NEXPTIME.Mem (Spec.wellFormed ⊓ Spec.problem)ᶜ
  refine ⟨xExp, memQ, ⟨[xBlock], rfl, kernel, fun M _ _ _ => Iff.rfl⟩, fun A _ _ _ _ => ?_⟩
  letI := Fintype.ofFinite A
  exact compl_iff A

end Proof
