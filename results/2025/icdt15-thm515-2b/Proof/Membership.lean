import Proof.FOCrit
import Proof.PosMain

/-!
# Membership in coNP

The complement of the problem is defined by an existential second-order sentence: either the
structure is not a word structure, or the guessed relations `V`, `Z`, `I` satisfy their
defining conditions and the word describes a no-instance, the homomorphism of the criterion
being one of the guessed relations `H m`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

section Sentences

variable (b : ℕ)

/-- The no-instances, read with the guessed relations. -/
noncomputable def notYesA : (KL b).Sentence :=
  ∼wfA ⊔ (numExA b ⊔ (wfA ⊓ Formula.iSup fun mm : Fin (b + 1) =>
    exF mm ((Formula.iInf fun i => letA .pos (Sum.inr i)) ⊓
      (unsafeA Sum.inr ⊔ ex1 (letA .neg nv ⊓ homA mm (fun i => up (Sum.inr i)) nv)))))

/-- The kernel on word structures. -/
noncomputable def psiA : (KL b).Sentence := constrZ ⊓ constrV ⊓ constrI ⊓ notYesA b

end Sentences

/-- The no-instances, with the homomorphisms given by an assignment. -/
def NotYesPosH (b : ℕ) (w : List Sym) (ρ : (blk b).Assignment (Fin (wordPres w).card)) : Prop :=
  ¬ WFPos w ∨ NumExPos w b ∨ (WFPos w ∧ ∃ mm : Fin (b + 1), ∃ ps : Fin mm → ℕ,
    (∀ i, w[ps i]? = some .pos) ∧
      (UnsafePos w ps ∨ ∃ n, w[n]? = some .neg ∧ HomPos w ps n (Hn ρ mm)))

section Realize

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)}

theorem realize_notYesA (hg : Good ρ) :
    Sentence.Realize (WS b w ρ) (notYesA b) ↔ NotYesPosH b w ρ := by
  have hwf := realize_wfA (b := b) (ρ := ρ) hg
  have hne := realize_numExA (b := b) (ρ := ρ) hg b
  unfold Sentence.Realize at hwf hne ⊢
  simp only [notYesA, Formula.realize_sup, Formula.realize_not, Formula.realize_inf, hwf, hne,
    Formula.realize_iSup, realize_exF, Formula.realize_iInf, realize_letA, realize_ex1,
    exists_fin1, Formula.realize_iExs, realize_unsafeA hg, realize_homA hg, Sum.elim_inl, Sum.elim_inr]
  unfold NotYesPosH
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun mm => ?_)))
  constructor
  · rintro ⟨f, h1, h2⟩
    refine ⟨fun i => (f i).pos, h1, ?_⟩
    rcases h2 with h2 | ⟨a, ha, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨a.pos, ha, h2⟩
  · rintro ⟨ps, h1, h2⟩
    refine ⟨fun i => WS.mk (ps i) (letter_lt w (h1 i)), h1, ?_⟩
    rcases h2 with h2 | ⟨n, hn, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨WS.mk n (letter_lt w hn), hn, h2⟩

theorem realize_psiA :
    Sentence.Realize (WS b w ρ) (psiA b) ↔
      ZOK w (Zn ρ) ∧ VOK w (Zn ρ) (Vn ρ) ∧ IOK w (In ρ) ∧ NotYesPosH b w ρ := by
  have hZ := realize_constrZ (b := b) (ρ := ρ)
  have hV := realize_constrV (b := b) (ρ := ρ)
  have hI := realize_constrI (b := b) (ρ := ρ)
  unfold Sentence.Realize at hZ hV hI
  unfold Sentence.Realize
  simp only [psiA, Formula.realize_inf, hZ, hV, hI]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hg := good_of_constr h1 h2 h3
    have := (realize_notYesA hg).mp h4
    exact ⟨h1, h2, h3, this⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hg := good_of_constr h1 h2 h3
    exact ⟨⟨⟨h1, h2⟩, h3⟩, (realize_notYesA hg).mpr h4⟩

/-- The intended assignment of the block, with the homomorphisms `Hf`. -/
def rho0 (b : ℕ) (w : List Sym) (Hf : ∀ mm : Fin (b + 1), (Fin mm → ℕ) → ℕ → ℕ → Prop) :
    (blk b).Assignment (Fin (wordPres w).card)
  | Sum.inl k => fun f =>
    if hk : k = 0 then
      valFrom w (f ⟨0, by subst hk; simp [blk]⟩) = valFrom w (f ⟨1, by subst hk; simp [blk]⟩)
    else if hk1 : k = 1 then valFrom w (f ⟨0, by subst hk1; simp [blk]⟩) = 0
    else ixRun w (f ⟨0, by fin_cases k <;> simp_all [blk]⟩) =
      ixRun w (f ⟨1, by fin_cases k <;> simp_all [blk]⟩)
  | Sum.inr mm => fun f => Hf mm (fun i => f (Fin.castAdd 2 i)) (f (Fin.natAdd mm 0))
      (f (Fin.natAdd mm 1))

theorem zn_rho0 (Hf) (p : ℕ) : Zn (rho0 b w Hf) p ↔ p < w.length ∧ valFrom w p = 0 :=
  ⟨fun ⟨hp, h⟩ => ⟨hp, h⟩, fun ⟨hp, h⟩ => ⟨hp, h⟩⟩

theorem vn_rho0 (Hf) (p q : ℕ) :
    Vn (rho0 b w Hf) p q ↔ p < w.length ∧ q < w.length ∧ valFrom w p = valFrom w q :=
  ⟨fun ⟨hp, hq, h⟩ => ⟨hp, hq, h⟩, fun ⟨hp, hq, h⟩ => ⟨hp, hq, h⟩⟩

theorem in_rho0 (Hf) (p q : ℕ) :
    In (rho0 b w Hf) p q ↔ p < w.length ∧ q < w.length ∧ ixRun w p = ixRun w q :=
  ⟨fun ⟨hp, hq, h⟩ => ⟨hp, hq, h⟩, fun ⟨hp, hq, h⟩ => ⟨hp, hq, h⟩⟩

theorem hn_rho0 (Hf) (mm : Fin (b + 1)) (us : Fin mm → ℕ) (l y : ℕ) :
    Hn (rho0 b w Hf) mm us l y ↔
      ((∀ i, us i < w.length) ∧ l < w.length ∧ y < w.length) ∧ Hf mm us l y := by
  have key : ∀ hb : ∀ j, (Fin.addCases (motive := fun _ => ℕ) us ![l, y] j) < w.length,
      rho0 b w Hf (Sum.inr mm) (fun j => (⟨Fin.addCases (motive := fun _ => ℕ) us ![l, y] j,
        hb j⟩ : Fin (wordPres w).card)) ↔ Hf mm us l y := by
    intro hb
    show Hf mm (fun i => Fin.addCases (motive := fun _ => ℕ) us ![l, y] (Fin.castAdd 2 i))
      (Fin.addCases (motive := fun _ => ℕ) us ![l, y] (Fin.natAdd mm 0))
      (Fin.addCases (motive := fun _ => ℕ) us ![l, y] (Fin.natAdd mm 1)) ↔ _
    simp only [Fin.addCases_left, Fin.addCases_right]
    rfl
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hn_bounds ⟨hb, h⟩, (key hb).mp h⟩
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    have hb : ∀ j, (Fin.addCases (motive := fun _ => ℕ) us ![l, y] j) < w.length := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using h1 i
      · fin_cases i
        · simpa using h2
        · simpa using h3
    exact ⟨hb, (key hb).mpr h⟩

theorem exists_psiA_iff (b : ℕ) (w : List Sym) :
    (∃ ρ, Sentence.Realize (WS b w ρ) (psiA b)) ↔ NotYesPos b w := by
  simp only [realize_psiA]
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    unfold NotYesPosH at h4
    unfold NotYesPos
    rcases h4 with h | h | ⟨hwf, mm, ps, hps, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨hwf, mm, Nat.lt_succ_iff.mp mm.isLt, ps, hps, ?_⟩)
      rcases h with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, hn, Hn ρ mm, h⟩
  · intro h
    have hZ : ∀ Hf, ZOK w (Zn (rho0 b w Hf)) := by
      intro Hf p hp
      have := zOK_true w p hp
      simp only at this
      rw [zn_rho0, this]
      simp only [zn_rho0, hp, true_and]
      constructor
      · rintro (h | ⟨h1, h | ⟨h2, h3⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inl h⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, h2, h3⟩⟩
      · rintro (h | ⟨h1, h | ⟨h2, _, h3⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inl h⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩
    have hV : ∀ Hf, VOK w (Zn (rho0 b w Hf)) (Vn (rho0 b w Hf)) := by
      intro Hf p hp q hq
      have := vOK_true w p hp q hq
      unfold NX at this ⊢
      have e : ∀ A B C : Prop, (A ∧ B ∧ A ∧ B ∧ C) ↔ (A ∧ B ∧ C) := by tauto
      simp only [vn_rho0, zn_rho0, hp, hq, true_and, and_self_left, e] at this ⊢
      exact this
    have hI : ∀ Hf, IOK w (In (rho0 b w Hf)) := by
      intro Hf u hu u' hu'
      have := iOK_true w u hu u' hu'
      simp only at this
      rw [in_rho0, this]
      simp only [hu, hu', true_and]
      refine or_congr Iff.rfl ⟨fun ⟨x, x', h1, h2, h3⟩ => ⟨x, x', h1, h2, ?_⟩,
        fun ⟨x, x', h1, h2, h3⟩ => ⟨x, x', h1, h2, ?_⟩⟩
      · exact (in_rho0 Hf x x').mpr ⟨prevNum_lt w h1, prevNum_lt w h2, h3⟩
      · exact ((in_rho0 Hf x x').mp h3).2.2
    unfold NotYesPos at h
    rcases h with h | h | ⟨hwf, m, hm, ps, hps, h⟩
    · exact ⟨rho0 b w fun _ _ _ _ => False, hZ _, hV _, hI _, Or.inl h⟩
    · exact ⟨rho0 b w fun _ _ _ _ => False, hZ _, hV _, hI _, Or.inr (Or.inl h)⟩
    · rcases h with h | ⟨n, hn, H, hH⟩
      · exact ⟨rho0 b w fun _ _ _ _ => False, hZ _, hV _, hI _,
          Or.inr (Or.inr ⟨hwf, ⟨m, Nat.lt_succ_iff.mpr hm⟩, ps, hps, Or.inl h⟩)⟩
      · let Hf : ∀ mm : Fin (b + 1), (Fin mm → ℕ) → ℕ → ℕ → Prop := fun mm us l y =>
          ∃ e : (mm : ℕ) = m, H (fun i => us (Fin.cast e.symm i)) l y
        have hHn : Hn (rho0 b w Hf) ⟨m, Nat.lt_succ_iff.mpr hm⟩ = H := by
          funext us l y
          apply propext
          rw [hn_rho0]
          constructor
          · rintro ⟨_, e, h⟩
            exact h
          · intro h
            exact ⟨hH.1 us l y h, rfl, h⟩
        refine ⟨rho0 b w Hf, hZ _, hV _, hI _, Or.inr (Or.inr ⟨hwf, ⟨m, Nat.lt_succ_iff.mpr hm⟩,
          ps, hps, Or.inr ⟨n, hn, ?_⟩⟩)⟩
        rw [hHn]
        exact hH

end Realize

end Spec

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

theorem realize_lift_word {A : Type} [inst : Lang.Structure A] (b : ℕ)
    (ρ : (blk b).Assignment A) :
    (@Sentence.Realize (KL b) A (@sumStructure Lang (blk b).lang A inst ((blk b).structure ρ))
      ((LHom.sumInl : Lang →ᴸ Lang.sum (blk b).lang).onSentence wordSentence)) ↔
      A ⊨ wordSentence := by
  let _ := (blk b).structure ρ
  have : (LHom.sumInl : Lang →ᴸ Lang.sum (blk b).lang).IsExpansionOn A :=
    LHom.sumInl_isExpansionOn A
  exact LHom.realize_onSentence (M := A) _ wordSentence

theorem mem_coNP (b : Param) : (wellFormed b ⊓ problem b) ∈ coNP := by
  rw [mem_piP_iff]
  change SigmaSODefinable 1 (wellFormed b ⊓ problem b)ᶜ
  refine ⟨[blk b], rfl, ∼((LHom.sumInl : Lang →ᴸ Lang.sum (blk b).lang).onSentence wordSentence) ⊔
    psiA b, ?_⟩
  intro A instA _ _
  have hφ : ∀ (M : Type) [instM : Lang.Structure M] (ρ : (blk b).Assignment M),
      (@Sentence.Realize (KL b) M (@sumStructure Lang (blk b).lang M instM ((blk b).structure ρ))
        (∼((LHom.sumInl : Lang →ᴸ Lang.sum (blk b).lang).onSentence wordSentence) ⊔ psiA b)) ↔
      (¬ M ⊨ wordSentence ∨ @Sentence.Realize (KL b) M
        (@sumStructure Lang (blk b).lang M instM ((blk b).structure ρ)) (psiA b)) := by
    intro M instM ρ
    rw [← realize_lift_word b ρ]
    unfold Sentence.Realize
    simp only [Formula.realize_sup, Formula.realize_not]
  by_cases hW : A ⊨ wordSentence
  · classical
    let _ := Fintype.ofFinite A
    let e1 := FinPresentation.equivOfStructure (L := Lang) A
    have hW' : Fin (FinPresentation.ofStructure (L := Lang) A).card ⊨ wordSentence :=
      (StrongHomClass.realize_sentence e1 wordSentence).mp hW
    have hS := isWordPres_of_wellFormed hW'
    let e := (wordEquiv hS).comp e1
    rw [sorealize_iso e]
    rw [show (wellFormed b ⊓ problem b)ᶜ A ↔ ¬ (wellFormed b ⊓ problem b) A from Iff.rfl]
    rw [DecisionProblem.min_holds, (wellFormed b).iso_invariant e, (problem b).iso_invariant e,
      problem_wordPres_iff]
    have hwf := wordPres_wellFormed b (readWord (FinPresentation.ofStructure (L := Lang) A))
    have hws : Fin (wordPres (readWord (FinPresentation.ofStructure (L := Lang) A))).card ⊨
        wordSentence := hwf
    have key : SORealize Lang (Fin (wordPres (readWord (FinPresentation.ofStructure (L := Lang)
        A))).card) [blk b] (∼((LHom.sumInl : Lang →ᴸ Lang.sum (blk b).lang).onSentence
          wordSentence) ⊔ psiA b) true ↔
        NotYesPos b (readWord (FinPresentation.ofStructure (L := Lang) A)) := by
      refine Iff.trans ?_ (exists_psiA_iff (b : ℕ) _)
      refine exists_congr fun ρ => ?_
      refine (hφ _ ρ).trans ?_
      simp only [hws, not_true_eq_false, false_or]
      rfl
    rw [key]
    refine Iff.trans ?_ (not_isYes_parse_iff (b : ℕ) _)
    exact ⟨fun h h' => h ⟨hwf, h'⟩, fun h h' => h h'.2⟩
  · refine ⟨fun _ => ⟨fun _ _ => False, ?_⟩, fun _ h => hW h.1⟩
    exact (hφ A (fun _ _ => False)).mpr (Or.inl hW)

end Spec
