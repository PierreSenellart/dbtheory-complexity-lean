import Proof.Hard.Facts
import Proof.Char

/-!
# The reduction from `QBF 2` is correct
-/

set_option linter.unusedSimpArgs false

namespace EDF.Hard
open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### The source problem -/

/-- The truth value of `x`. -/
def Val (ν₀ ν₁ : A → Prop) (x : A) : Prop := (Blk 0 x ∧ ν₀ x) ∨ (Blk 1 x ∧ ν₁ x)

/-- `Ψ`, the negated matrix, is satisfied. -/
def Psat (ν₀ ν₁ : A → Prop) : Prop :=
  ∀ c, IsCl c → ∃ x, (PosIn c x ∧ ¬ Val ν₀ ν₁ x) ∨ (NegIn c x ∧ Val ν₀ ν₁ x)

omit [LinearOrder A] [Finite A] [Nonempty A] in
theorem qbf2_iff : QBF 2 A ↔ ∃ ν₀ : A → Prop, ∀ ν₁ : A → Prop, ¬ Psat ν₀ ν₁ := by
  show altQuant A 2 _ true ↔ _
  simp only [altQuant]
  refine exists_congr fun ν₀ => forall_congr' fun ν₁ => ?_
  have hv : ∀ x, qbfVal (Fin.cons ν₀ (Fin.cons ν₁ Fin.elim0) : Fin 2 → A → Prop) x ↔
      Val ν₀ ν₁ x := by
    intro x
    simp only [qbfVal, Fin.exists_fin_two, Val, Blk]
    simp
  show DnfSat _ ↔ _
  unfold DnfSat Psat
  simp only [hv]
  constructor
  · rintro ⟨c, hc, h⟩ hps
    obtain ⟨x, hx⟩ := hps c hc
    rcases hx with ⟨hp, hn⟩ | ⟨hn, hv'⟩
    · exact hn ((h x).1 hp)
    · exact (h x).2 hn hv'
  · intro hn
    by_contra hd
    apply hn
    intro c hc
    by_contra hc'
    apply hd
    refine ⟨c, hc, fun x => ⟨fun hp => ?_, fun hng hv' => ?_⟩⟩
    · by_contra hv'
      exact hc' ⟨x, Or.inl ⟨hp, hv'⟩⟩
    · exact hc' ⟨x, Or.inr ⟨hng, hv'⟩⟩

/-! ### Auxiliary facts -/

instance : Finite (Cl A) :=
  Finite.of_injective (fun κ : Cl A => match κ with
    | .cl c => (Sum.inl c : A ⊕ (A × A) ⊕ A)
    | .occ c x => Sum.inr (Sum.inl (c, x))
    | .lab x => Sum.inr (Sum.inr x)) (by intro a b h; cases a <;> cases b <;> simp_all)

theorem vN_inj {b b' : Bool} (h : (vN b : U A) = vN b') : b = b' := by
  have := congrArg (fun y : U A => y.1.1) h; simpa [vN] using this

theorem vS_inj {c x c' x' : A} {h : Occ c x} {h' : Occ c' x'} (he : vS c x h = vS c' x' h') :
    c = c' ∧ x = x' := by
  have h0 := congrArg (fun y : U A => y.1.2 0) he
  have h1 := congrArg (fun y : U A => y.1.2 1) he
  simp [vS] at h0 h1; exact ⟨h0, h1⟩

theorem card_cls : Nat.card {κ : Cl A // κ.OK} = boundB (U A) := boundB_eq.symm

/-- The class of an atom. -/
abbrev AtCls (g : GAtom (U A)) (κ : Cl A) : Prop :=
  ∃ (R : Sy A) (hR : R.OK), R.cls = κ ∧ g.1 = rk (R.elt hR)

theorem atCls_unique {g : GAtom (U A)} {κ κ' : Cl A} (h : AtCls g κ) (h' : AtCls g κ') :
    κ = κ' := by
  obtain ⟨R, hR, rfl, h1⟩ := h
  obtain ⟨R', hR', rfl, h1'⟩ := h'
  rw [rk_elt_inj (h1.symm.trans h1')]

theorem atCls_of_mem {g : GAtom (U A)} (hg : g ∈ FactsB (exPE A)) : ∃ κ, AtCls g κ := by
  rcases mem_factsP.1 hg with ⟨c, hc, rfl⟩ | ⟨b, c, x, h, rfl⟩ | ⟨b, x, rfl⟩
  · exact ⟨Cl.cl c, Sy.cl c, hc, rfl, rfl⟩
  · exact ⟨Cl.occ c x, Sy.occ c x, h, rfl, rfl⟩
  · exact ⟨Cl.lab x, Sy.lab b x, trivial, rfl, rfl⟩

/-! ### From a small fitting set of facts to the QBF -/

theorem qbf_of_S (S : Finset (GAtom (U A))) (hSP : ↑S ⊆ FactsB (exPE A))
    (hcard : S.card ≤ boundB (U A))
    (hneg : ∀ e : U A, IsNegB e → ¬ GHomTo (↑S : Set (GAtom (U A))) [] (FactsB e) []) :
    QBF 2 A := by
  classical
  -- every class has an atom
  have claimA : ∀ (κ : Cl A) (hκ : κ.OK), ∃ g ∈ S, AtCls g κ := by
    intro κ hκ
    by_contra hno'
    have hno : ∀ g ∈ S, ¬ AtCls g κ := fun g hg h => hno' ⟨g, hg, h⟩
    refine hneg (κ.ex hκ) ((isNegB_iff _).2 (Or.inr ⟨κ, hκ, rfl⟩))
      ⟨fun _ => κ.ex hκ, fun g hg => ?_, rfl⟩
    have hgc := hno g hg
    rcases mem_factsP.1 (hSP hg) with ⟨c, hc, rfl⟩ | ⟨b, c, x, h, rfl⟩ | ⟨b, x, rfl⟩
    · exact mem_factsE.2 ⟨.cl c, hc, fun he => hgc ⟨Sy.cl c, hc, he, rfl⟩, rfl⟩
    · exact mem_factsE.2 ⟨.occ c x, h, fun he => hgc ⟨Sy.occ c x, h, he, rfl⟩, rfl⟩
    · exact mem_factsE.2 ⟨.lab b x, trivial, fun he => hgc ⟨Sy.lab b x, trivial, he, rfl⟩, rfl⟩
  -- the class map is injective on `S`
  let clsOf : GAtom (U A) → Cl A := fun g =>
    if h : ∃ κ, AtCls g κ then Classical.choose h else .lab (bot A)
  have hclsOf : ∀ g ∈ S, AtCls g (clsOf g) := by
    intro g hg
    have h := atCls_of_mem (hSP hg)
    simp only [clsOf, dite_eq_left h]
    exact Classical.choose_spec h
  have : Fintype {κ : Cl A // κ.OK} := Fintype.ofFinite _
  let K : Finset (Cl A) := (Finset.univ : Finset {κ : Cl A // κ.OK}).map
    (Function.Embedding.subtype _)
  have hK : K ⊆ S.image clsOf := by
    intro κ hκ
    obtain ⟨⟨κ, hκ'⟩, -, rfl⟩ := Finset.mem_map.1 hκ
    obtain ⟨g, hg, hgκ⟩ := claimA κ hκ'
    exact Finset.mem_image.2 ⟨g, hg, atCls_unique (hclsOf g hg) hgκ⟩
  have hKcard : K.card = boundB (U A) := by
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, card_cls]
  have hinj : Set.InjOn clsOf ↑S := by
    rw [← Finset.card_image_iff]
    have := Finset.card_le_card hK
    have := Finset.card_image_le (s := S) (f := clsOf)
    omega
  -- the labels
  let ν₀ : A → Prop := fun x => (rk ((Sy.lab true x).elt trivial), [vZ true x]) ∈ S
  have hlabF : ∀ x, (rk ((Sy.lab false x).elt trivial), [vZ false x]) ∈ S → ¬ ν₀ x := by
    intro x hF hT
    have e := hinj hF hT ((atCls_unique (hclsOf _ hF) ⟨Sy.lab false x, trivial, rfl, rfl⟩).trans
      (atCls_unique ⟨Sy.lab true x, trivial, rfl, rfl⟩ (hclsOf _ hT)))
    have := rk_elt_inj (congrArg Prod.fst e)
    simp at this
  rw [qbf2_iff]
  refine ⟨ν₀, fun ν₁ hps => ?_⟩
  -- a satisfying assignment gives a homomorphism into `N`
  let vsel : A → A := fun c =>
    if h : ∃ x, (PosIn c x ∧ ¬ Val ν₀ ν₁ x) ∨ (NegIn c x ∧ Val ν₀ ν₁ x) then Classical.choose h
    else c
  have hsel : ∀ c, IsCl c → (PosIn c (vsel c) ∧ ¬ Val ν₀ ν₁ (vsel c)) ∨
      (NegIn c (vsel c) ∧ Val ν₀ ν₁ (vsel c)) := by
    intro c hc
    have h := hps c hc
    simp only [vsel, dite_eq_left h]
    exact Classical.choose_spec h
  have hselO : ∀ c, IsCl c → Occ c (vsel c) := fun c hc =>
    ⟨hc, (hsel c hc).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  let hmap : U A → U A := fun y =>
    if y.1.1 = .val .w then
      (if hc : IsCl (y.1.2 0) then vS (y.1.2 0) (vsel (y.1.2 0)) (hselO _ hc) else y)
    else if ∃ b, y.1.1 = .val (.z b) then vN (decide (Val ν₀ ν₁ (y.1.2 1))) else y
  have hmW : ∀ c (hc : IsCl c), hmap (vW c hc) = vS c (vsel c) (hselO c hc) := by
    intro c hc; simp [hmap, vW, hc]
  have hmZ : ∀ b x, hmap (vZ b x) = vN (decide (Val ν₀ ν₁ x)) := by
    intro b x
    have h1 : ¬ (vZ b x : U A).1.1 = .val .w := by simp [vZ]
    have h2 : ∃ b', (vZ b x : U A).1.1 = .val (.z b') := ⟨b, rfl⟩
    simp only [hmap, h1, h2, ite_false, ite_true]
    rfl
  refine hneg (exNE A) ((isNegB_iff _).2 (Or.inl rfl)) ⟨hmap, fun g hg => ?_, rfl⟩
  rcases mem_factsP.1 (hSP hg) with ⟨c, hc, rfl⟩ | ⟨b, c, x, h, rfl⟩ | ⟨b, x, rfl⟩
  · refine mem_factsN.2 (Or.inl ⟨c, vsel c, hselO c hc, ?_⟩)
    simp [gmap, hmW]
  · refine mem_factsN.2 (Or.inr (Or.inl ⟨decide (Val ν₀ ν₁ x), c, vsel c, x, hselO c h.1, h,
      ?_, by simp [gmap, hmW, hmZ]⟩))
    by_cases hx : vsel c = x
    · right
      rcases hsel c h.1 with ⟨hp, hv⟩ | ⟨hn, hv⟩
      · rw [hx] at hp hv; simp [SatV, hv, hp, hx]
      · rw [hx] at hn hv; simp [SatV, hv, hn, hx]
    · exact Or.inl hx
  · refine mem_factsN.2 (Or.inr (Or.inr ⟨b, decide (Val ν₀ ν₁ x), x, ?_, by simp [gmap, hmZ]⟩))
    have hb : ν₀ x ↔ b = true := by
      cases b
      · exact ⟨fun h => absurd h (hlabF x hg), fun h => by simp at h⟩
      · exact ⟨fun _ => rfl, fun _ => hg⟩
    unfold Allowed
    by_cases hv : Val ν₀ ν₁ x
    · refine ⟨fun _ => ?_, fun h' => by simp [hv] at h'⟩
      unfold Val at hv
      rcases hv with ⟨h0, h1⟩ | ⟨h1, -⟩
      · exact Or.inl ⟨h0, hb.1 h1⟩
      · exact Or.inr h1
    · refine ⟨fun h' => by simp [hv] at h', fun _ ⟨h0, h1⟩ => hv (Or.inl ⟨h0, hb.2 h1⟩)⟩

/-! ### From the QBF to a small fitting set of facts -/

theorem pair_inj {α β : Type} {a a' : α} {b b' : β} (h : (a, b) = (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj h

theorem S_of_qbf (hq : QBF 2 A) : ∃ S : Finset (GAtom (U A)), ↑S ⊆ FactsB (exPE A) ∧
    S.card ≤ boundB (U A) ∧
    ∀ e : U A, IsNegB e → ¬ GHomTo (↑S : Set (GAtom (U A))) [] (FactsB e) [] := by
  classical
  obtain ⟨ν₀, hν⟩ := qbf2_iff.1 hq
  have : Fintype {κ : Cl A // κ.OK} := Fintype.ofFinite _
  let atomOf : {κ : Cl A // κ.OK} → GAtom (U A) := fun κ => match κ with
    | ⟨.cl c, hc⟩ => (rk ((Sy.cl c).elt hc), [vW c hc])
    | ⟨.occ c x, h⟩ => (rk ((Sy.occ c x).elt h), [vW c h.1, vZ (decide (ν₀ x)) x])
    | ⟨.lab x, _⟩ => (rk ((Sy.lab (decide (ν₀ x)) x).elt trivial), [vZ (decide (ν₀ x)) x])
  have hcl : ∀ c hc, atomOf ⟨.cl c, hc⟩ = (rk ((Sy.cl c).elt hc), [vW c hc]) := fun _ _ => rfl
  have hoc : ∀ c x h, atomOf ⟨.occ c x, h⟩ =
      (rk ((Sy.occ c x).elt h), [vW c h.1, vZ (decide (ν₀ x)) x]) := fun _ _ _ => rfl
  have hla : ∀ x h, atomOf ⟨.lab x, h⟩ =
      (rk ((Sy.lab (decide (ν₀ x)) x).elt trivial), [vZ (decide (ν₀ x)) x]) := fun _ _ => rfl
  refine ⟨Finset.univ.image atomOf, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨κ, hκ⟩, -, rfl⟩ := Finset.mem_image.1 hg
    cases κ with
    | cl c => exact mem_factsP.2 (Or.inl ⟨c, hκ, rfl⟩)
    | occ c x => exact mem_factsP.2 (Or.inr (Or.inl ⟨_, c, x, hκ, rfl⟩))
    | lab x => exact mem_factsP.2 (Or.inr (Or.inr ⟨_, x, rfl⟩))
  · refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_cls]
  have hmem : ∀ κ, atomOf κ ∈ Finset.univ.image atomOf := fun κ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rintro e he ⟨h, hh, -⟩
  rcases (isNegB_iff e).1 he with rfl | ⟨κ, hκ, rfl⟩
  · -- the negative example `N`: a homomorphism gives a satisfying assignment
    let ν₁ : A → Prop := fun x => h (vZ (decide (ν₀ x)) x) = vN true
    have hlab : ∀ x, ∃ b', h (vZ (decide (ν₀ x)) x) = vN b' ∧ Allowed (decide (ν₀ x)) b' x := by
      intro x
      have := hh _ (hmem ⟨.lab x, trivial⟩)
      rw [hla x trivial] at this
      rcases mem_factsN.1 this with ⟨c, y, hy, he⟩ | ⟨b, c, y, u, hy, hu, -, he⟩ |
          ⟨t, b, y, hal, he⟩
      · have := rk_elt_inj (pair_inj he).1; simp at this
      · have := (pair_inj he).2; simp [gmap] at this
      · obtain ⟨h1, h2⟩ := pair_inj he
        have := rk_elt_inj h1
        simp only [Sy.lab.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        simp only [gmap, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
        exact ⟨b, h2, hal⟩
    have hval : ∀ x b', h (vZ (decide (ν₀ x)) x) = vN b' → (Val ν₀ ν₁ x ↔ b' = true) := by
      intro x b' hb'
      obtain ⟨b'', hb'', hal⟩ := hlab x
      rw [hb''] at hb'
      obtain rfl := vN_inj hb'
      have hν₁ : ν₁ x ↔ b'' = true := by
        show h _ = _ ↔ _
        rw [hb'']
        exact ⟨vN_inj, fun h => h ▸ rfl⟩
      unfold Val
      rw [hν₁]
      obtain ⟨ha1, ha2⟩ := hal
      cases b''
      · simp only [Bool.false_eq_true, and_false, or_false, iff_false]
        intro ⟨h0, h1⟩; exact ha2 rfl ⟨h0, by simp [h1]⟩
      · simp only [and_true, iff_true]
        rcases ha1 rfl with ⟨h0, h1⟩ | h1
        · exact Or.inl ⟨h0, by simpa using h1⟩
        · exact Or.inr h1
    refine hν ν₁ (fun c hc => ?_)
    have := hh _ (hmem ⟨.cl c, hc⟩)
    rw [hcl c hc] at this
    rcases mem_factsN.1 this with ⟨c', v, hv, he⟩ | ⟨b, c', y, u, hy, hu, -, he⟩ |
        ⟨t, b, y, hal, he⟩
    · obtain ⟨h1, h2⟩ := pair_inj he
      have := rk_elt_inj h1
      simp only [Sy.cl.injEq] at this
      subst this
      simp only [gmap, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
      -- the occurrence `(c, v)`
      have := hh _ (hmem ⟨.occ c v, hv⟩)
      rw [hoc c v hv] at this
      rcases mem_factsN.1 this with ⟨c'', w, hw, he'⟩ | ⟨b, c'', y, u, hy, hu, hs, he'⟩ |
          ⟨t, b, y, hal, he'⟩
      · have := rk_elt_inj (pair_inj he').1; simp at this
      · obtain ⟨h3, h4⟩ := pair_inj he'
        have := rk_elt_inj h3
        simp only [Sy.occ.injEq] at this
        obtain ⟨hcc, hvu⟩ := this
        subst hcc; subst hvu
        simp only [gmap, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h4
        obtain ⟨h5, h6⟩ := h4
        rw [h2] at h5
        obtain ⟨-, hvy⟩ := vS_inj h5
        subst hvy
        have hs' : SatV b c v := hs.resolve_left (fun h => h rfl)
        have hv' := hval v b h6
        refine ⟨v, ?_⟩
        cases b
        · exact Or.inl ⟨hs', fun h => by simpa using hv'.1 h⟩
        · exact Or.inr ⟨hs', hv'.2 rfl⟩
      · have := rk_elt_inj (pair_inj he').1; simp at this
    · have := (pair_inj he).2; simp [gmap] at this
    · have := rk_elt_inj (pair_inj he).1; simp at this
  · -- the escape example of the class `κ`
    have := hh _ (hmem ⟨κ, hκ⟩)
    obtain ⟨R, hR, hne, he⟩ := mem_factsE.1 this
    have h1 := (pair_inj he).1
    cases κ with
    | cl c => rw [hcl c hκ] at h1; have := rk_elt_inj h1; subst this; exact hne rfl
    | occ c x => rw [hoc c x hκ] at h1; have := rk_elt_inj h1; subst this; exact hne rfl
    | lab x => rw [hla x hκ] at h1; have := rk_elt_inj h1; subst this; exact hne rfl

/-! ### The reduction -/

theorem correct : QBF 2 A ↔ (wellFormed ⊓ problem) (U A) := by
  rw [DecisionProblem.min_holds]
  have hW : wellFormed (U A) := (wellFormed_iff _).2 (Or.inr wfCore)
  rw [and_iff_right hW, problem_iff_absYes (U A) wfCore not_bad,
    absYes_boolean (exQE A) (exPE A) ⟨(ex_iff _).2 ⟨_, rfl⟩, (query_iff _).2 rfl⟩
      query_unique not_tup factsQ ((isPosB_iff _).2 rfl) (fun e he => (isPosB_iff e).1 he)]
  exact ⟨S_of_qbf, fun ⟨S, h1, h2, h3⟩ => qbf_of_S S h1 h2 h3⟩

end EDF.Hard

namespace EDF
open FirstOrder Language DescriptiveComplexity Spec

/-- **The reduction** from `QBF 2` to edit-dist-bounded fitting existence. -/
noncomputable def qbf_reduction : QBF 2 ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := Hard.Tag
  dim := 4
  toRelInterpretation := Hard.interp
  dom_nonempty := fun A _ _ _ _ => ⟨.idx .pos0, (Hard.pos0E A).1.2, (Hard.pos0E A).2⟩
  correct := fun A _ _ _ _ => Hard.correct

/-- **Hardness**: edit-dist-bounded fitting existence is `Σᵖ₂`-hard. -/
theorem sigmaP2_hard : (SigmaP 2).Hard (wellFormed ⊓ problem) :=
  (SigmaP 2).hard_of_relOrderedReduction qbf_reduction (QBF_complete 1).2

end EDF
