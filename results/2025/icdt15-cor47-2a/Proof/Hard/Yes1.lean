import Proof.Hard.WF5

/-!
# Hardness, part 12: the conditions of `SYes` other than the product

The produced instance is well-formed in the sense of `Problem.WellFormed`, its candidate is
in the language, contains `q`, and fits every example.
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The symbol of an atom or fact. -/
theorem atm_relSpec (a : Out A) (ha : Read.Atm a) : ∃ σ o, relSpec a.1.1 = some (σ, o) := by
  unfold Read.Atm at ha
  rw [qatom_iff, catom_iff, fct_iff] at ha
  revert ha; generalize a.1.1 = τ; intro ha
  cases τ <;> simp [OT.isQA, OT.isCA, OT.isFct] at ha <;> simp [relSpec]

theorem argSpec_some_iff {τ : OT} {σ : SK} {o : ℕ} (hs : relSpec τ = some (σ, o)) (p : Fin 2) :
    (∃ x, argSpec τ p = some x) ↔ p.1 < σ.ar := by
  cases τ <;> simp [relSpec] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> simp only [argSpec] <;>
    split_ifs <;> simp_all

/-- The arity of an atom, read on the positions. -/
theorem hasArg_iff (a i : Out A) {σ : SK} {o : ℕ} (hs : relSpec a.1.1 = some (σ, o)) :
    HasArg a i ↔ ∃ p : Fin 2, p.1 < σ.ar ∧ i.1.1 = .idx (posK p) := by
  constructor
  · rintro ⟨n, hn⟩
    rw [arg_iff] at hn
    obtain ⟨k, hk⟩ := argS_not_idx hn
    rw [hk] at hn
    obtain ⟨p, ν, o', hp, has, -, -⟩ := argS_iff.mp hn
    exact ⟨p, (argSpec_some_iff hs p).mp ⟨_, has⟩, by rw [hk, posK_of_posOf hp]⟩
  · rintro ⟨p, hp, hi⟩
    obtain ⟨⟨ν, o'⟩, has⟩ := (argSpec_some_iff hs p).mpr hp
    obtain ⟨n, hn⟩ := arg_exists a p has
    refine ⟨n, ?_⟩
    rw [arg_iff] at hn ⊢
    rw [hi]
    exact hn

/-- Atoms with the same relation symbol have the same symbol kind. -/
theorem sym_of_sameRel (a b : Out A) {σ σ' : SK} {o o' : ℕ} (ha : relSpec a.1.1 = some (σ, o))
    (hb : relSpec b.1.1 = some (σ', o')) (h : SameRel a b) : σ = σ' := by
  have hatm : Read.Atm a := by
    unfold Read.Atm; rw [qatom_iff, catom_iff, fct_iff]
    revert ha; generalize a.1.1 = τ; intro ha
    cases τ <;> simp [relSpec] at ha <;> simp [OT.isQA, OT.isCA, OT.isFct]
  obtain ⟨n, hn⟩ := rel_exists a hatm
  have hn' := (h n).mp hn
  rw [rel_iff] at hn hn'
  simp only [RelS, ha, hb] at hn hn'
  have := hn.1.symm.trans hn'.1
  cases this; rfl

theorem sameAr_of (a b : Out A) {σ : SK} {o o' : ℕ} (ha : relSpec a.1.1 = some (σ, o))
    (hb : relSpec b.1.1 = some (σ, o')) : SameAr a b := fun i =>
  (hasArg_iff a i ha).trans (hasArg_iff b i hb).symm

theorem swf_out : SWF (A := Out A) := by
  refine ⟨fun i n h => absurd h (qhead_iff i n), fun i n h => absurd h (chead_iff i n),
    fun i => ⟨fun ⟨n, h⟩ => absurd h (chead_iff i n), fun ⟨n, h⟩ => absurd h (qhead_iff i n)⟩,
    fun e _ i => ⟨fun ⟨n, h⟩ => absurd h (tup_iff e i n), fun ⟨n, h⟩ => absurd h (qhead_iff i n)⟩,
    fun a b ha hb hab => ?_⟩
  obtain ⟨σ, o, hσ⟩ := atm_relSpec a ha
  obtain ⟨σ', o', hσ'⟩ := atm_relSpec b hb
  have := sym_of_sameRel a b hσ hσ' hab
  subst this
  exact sameAr_of a b hσ hσ'

/-! ### The atoms of `q` -/

theorem symCond_tupN (σ : SK) (w : Fin 4 → A) :
    symCond σ (tupN σ.np w 0) (tupN σ.np w 1) ↔ symCond σ (w 0) (w 1) := by
  cases σ <;> simp [symCond, tupN, SK.np]

/-- The atom of `q` for a symbol and parameters. -/
noncomputable def qaE (σ : SK) (w : Fin 4 → A) (h : symCond σ (w 0) (w 1)) : Out A :=
  mkE (.qa σ) (tupN σ.np w) ⟨tupN_nrm _ _, (symCond_tupN σ w).mpr h⟩

theorem qaE_qatom (σ : SK) (w : Fin 4 → A) (h : symCond σ (w 0) (w 1)) : QAtom (qaE σ w h) :=
  (qatom_iff _).mpr trivial

theorem relS_congr {τ τ' : OT} {w w' : Fin 4 → A} {σ : SK} {o o' : ℕ}
    (hs : relSpec τ = some (σ, o)) (hs' : relSpec τ' = some (σ, o'))
    (hw : ∀ k : Fin 4, k.1 < σ.np → w (ix (o + k.1)) = w' (ix (o' + k.1))) (τn : OT)
    (wn : Fin 4 → A) : RelS τ w τn wn ↔ RelS τ' w' τn wn := by
  simp only [RelS, hs, hs']
  refine and_congr Iff.rfl ⟨fun h k hk => (h k hk).trans (hw k hk), fun h k hk =>
    (h k hk).trans (hw k hk).symm⟩

/-- The atom of `q` with the symbol of an atom of `q'`. -/
theorem qa_of_catom (c : Out A) (hc : CAtom c) : ∃ σ, relSpec c.1.1 = some (σ, 0) ∧
    ∃ h, SameRel c (qaE σ c.1.2 h) ∧ SameAr c (qaE σ c.1.2 h) := by
  rw [catom_iff] at hc
  obtain ⟨σ, f1, f2, hT⟩ : ∃ σ f1 f2, c.1.1 = .ca σ f1 f2 := by
    revert hc; generalize c.1.1 = τ; intro hc; cases τ <;> simp [OT.isCA] at hc
    exact ⟨_, _, _, rfl⟩
  have hcond := (condD_of c).2
  rw [hT] at hcond
  have hsym : symCond σ (c.1.2 0) (c.1.2 1) := hcond.1
  have hs : relSpec c.1.1 = some (σ, 0) := by rw [hT]; rfl
  have hs' : relSpec (qaE σ c.1.2 hsym).1.1 = some (σ, 0) := rfl
  refine ⟨σ, hs, hsym, fun n => ?_, sameAr_of _ _ hs hs'⟩
  rw [rel_iff, rel_iff]
  refine relS_congr hs hs' (fun k hk => ?_) _ _
  show c.1.2 (ix (0 + k.1)) = tupN σ.np c.1.2 (ix (0 + k.1))
  rw [ix_val, tupN_lt hk]

/-- The variable of `q`. -/
noncomputable def xvE : Out A := mkE (.num .xv) (tupN 0 ![m0 A, m0 A, m0 A, m0 A]) ⟨tupN_nrm _ _, trivial⟩

/-- The arguments of the atoms of `q` are the variable. -/
theorem arg_qa (a i n : Out A) {σ : SK} (ha : a.1.1 = .qa σ) :
    Arg a i n ↔ (∃ p : Fin 2, p.1 < σ.ar ∧ i.1.1 = .idx (posK p)) ∧ n = xvE := by
  rw [arg_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := argS_not_idx h
    rw [hk] at h
    obtain ⟨p, ν, o, hp, has, hn, -⟩ := argS_iff.mp h
    rw [ha] at has
    simp only [argSpec] at has
    split_ifs at has with h1
    simp only [Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    refine ⟨⟨p, h1, by rw [hk, posK_of_posOf hp]⟩, out_ext (by rw [hn]; rfl) ?_⟩
    intro c hc; rw [hn] at hc; simp [OT.np, NK.np] at hc
  · rintro ⟨⟨p, hp, hi⟩, rfl⟩
    rw [hi]
    exact argS_iff.mpr ⟨p, .xv, none, posOf_posK p, by rw [ha]; simp [argSpec, hp], rfl,
      by simp⟩

theorem scont_out : SCont (A := Out A) := by
  refine ⟨fun _ => xvE, fun c hc => ?_, fun i n h => absurd h (chead_iff i n)⟩
  obtain ⟨σ, hs, hsym, hr, har⟩ := qa_of_catom c hc
  refine ⟨qaE σ c.1.2 hsym, qaE_qatom _ _ _, hr, har, fun i n hin => ?_⟩
  rw [arg_qa _ _ _ (σ := σ) rfl]
  refine ⟨?_, rfl⟩
  have := (hasArg_iff c i hs).mp ⟨n, hin⟩
  exact this

theorem slang_out : SLang (A := Out A) := by
  intro c hc
  obtain ⟨σ, hs, hsym, hr, har⟩ := qa_of_catom c hc
  exact ⟨qaE σ c.1.2 hsym, Or.inl (qaE_qatom _ _ _), fun n => (hr n).symm,
    fun i => (har i).symm⟩

end HYes
