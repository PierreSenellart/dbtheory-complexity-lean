import Proof.MemFO
import DescriptiveComplexity.SecondOrderLift

/-!
# Membership in `Σ₃ᵖ`
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace PF

namespace MEM

open MFO MK

/-- The quantifier prefix. -/
abbrev Bs : List SOBlock := repBlocks B 3

/-- The second-order sentence, without the well-formedness conjunct. -/
noncomputable def φK : (soLang Spec.L Bs).Sentence := (unmergeHom Bs Spec.L).onSentence KF

/-- **The second-order sentence.** -/
noncomputable def φ : (soLang Spec.L Bs).Sentence :=
  (soLangEmbed Bs Spec.L).onSentence Spec.wfSentence ⊓ φK

section Enc

variable {w : List Spec.Tok}

/-- Encoding the relations of a round as an assignment. -/
def e1 (r : R₁ w) : B.Assignment (Fin w.length) := fun x v =>
  match x.val, List.ofFn v with
  | 0, [i, k] => r.off i k
  | 1, [p, k] => r.ix p k
  | 2, [d] => r.rc d
  | 3, [a, b, c, d] => r.hc (a, b) (c, d)
  | 4, [d] => r.del d
  | 5, [s] => r.sl s
  | 6, [s, a] => r.src s a
  | 7, [s, j, a, b] => r.arg s j (a, b)
  | 8, [a, b, c, d] => r.mqc (a, b) (c, d)
  | 9, [a, b, c, d] => r.mcq (a, b) (c, d)
  | 10, [e, a, b, c, d] => r.fp e (a, b) (c, d)
  | _, _ => False

def e2 (r : R₂ w) : B.Assignment (Fin w.length) := fun x v =>
  match x.val, List.ofFn v with
  | 11, [a, b, c, d] => r.ec (a, b) (c, d)
  | 12, [a, b, c, d] => r.eq' (a, b) (c, d)
  | 13, [e, a, b, c, d] => r.fn e (a, b) (c, d)
  | 14, [d] => r.del d
  | 15, [s] => r.sl s
  | 16, [s, a] => r.src s a
  | 17, [s, j, a, b] => r.arg s j (a, b)
  | 18, [p, q] => r.inj (false, p) (false, q)
  | 19, [p, q] => r.inj (false, p) (true, q)
  | 20, [p, q] => r.inj (true, p) (false, q)
  | 21, [p, q] => r.inj (true, p) (true, q)
  | 22, [e, a, b, c, d] => r.hp e (a, b) (c, d)
  | _, _ => False

def e3 (r : R₃ w) : B.Assignment (Fin w.length) := fun x v =>
  match x.val, List.ofFn v with
  | 23, [e, a, b, c, d] => r.hn e (a, b) (c, d)
  | 24, [a, b, c, d] => r.em (a, b) (c, d)
  | _, _ => False

theorem d1_e1 (r : R₁ w) (ρs : Fin 3 → B.Assignment (Fin w.length)) (h : ρs 0 = e1 r) : d1 ρs = r := by
  simp only [d1, h]; rfl

theorem d2_e2 (r : R₂ w) (ρs : Fin 3 → B.Assignment (Fin w.length)) (h : ρs 1 = e2 r) : d2 ρs = r := by
  simp only [d2, h]
  cases r with
  | mk ec eq' fn del sl src arg inj hp =>
    simp only [R₂.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    funext x y
    rcases x with ⟨b, p⟩; rcases y with ⟨b', q⟩
    cases b <;> cases b' <;> rfl

theorem d3_e3 (r : R₃ w) (ρs : Fin 3 → B.Assignment (Fin w.length)) (h : ρs 2 = e3 r) : d3 ρs = r := by
  simp only [d3, h]; rfl

end Enc

/-! ### Canonical words -/

theorem sorealize_word {w : List Spec.Tok} (hw : 0 < w.length) :
    @SORealize Spec.L (Fin w.length) (wordStr w) Bs φK true ↔ Problem.IsYes (Spec.parse w) := by
  rw [φK, sorealize_repBlocks B Spec.L (Fin w.length) (wordStr w) 3 KF true]
  have key : ∀ ρs : Fin 3 → B.Assignment (Fin w.length),
      @Sentence.Realize K (Fin w.length) (inferInstanceAs (K.Structure (KW w ρs))) KF ↔
        KS (d1 ρs) (d2 ρs) (d3 ρs) := fun ρs => realize_KF (ρs := ρs) hw
  simp only [altBlockQuant]
  rw [MD.isYes_iff_KS hw]
  constructor
  · rintro ⟨ρ₀, h⟩
    refine ⟨d1 (fun _ => ρ₀), fun r₂ => ?_⟩
    obtain ⟨ρ₂, h₂⟩ := h (e2 r₂)
    have := (key _).mp h₂
    refine ⟨d3 (Fin.cons ρ₀ (Fin.cons (e2 r₂) (Fin.cons ρ₂ Fin.elim0))), ?_⟩
    rwa [d2_e2 r₂ _ rfl] at this
  · rintro ⟨r₁, h⟩
    refine ⟨e1 r₁, fun ρ₁ => ?_⟩
    obtain ⟨r₃, h₃⟩ := h (d2 (fun _ => ρ₁))
    refine ⟨e3 r₃, (key _).mpr ?_⟩
    rw [d1_e1 r₁ _ rfl, d3_e3 r₃ _ rfl]
    exact h₃

/-! ### Transport to canonical words -/

section Transport

variable {A : Type} [Spec.L.Structure A] [Fintype A]

open Classical in
/-- The rank of an element in the order of a word. -/
noncomputable def rank (a : A) : ℕ := (Finset.univ.filter fun b => Spec.Lt b a).card

theorem rank_lt_card (hW : Spec.IsWord A) (a : A) : rank a < Fintype.card A := by
  classical
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun h => ?_⟩
  have := h (Finset.mem_univ a)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hW.1 a this

theorem rank_strict (hW : Spec.IsWord A) {a b : A} (h : Spec.Lt a b) : rank a < rank b := by
  classical
  apply Finset.card_lt_card
  refine ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hW.2.1 c a b hc h
  · have := hsub (by simp [h] : a ∈ Finset.univ.filter fun c => Spec.Lt c b)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hW.1 a this

theorem lt_iff_rank (hW : Spec.IsWord A) (a b : A) : Spec.Lt a b ↔ rank a < rank b := by
  constructor
  · exact rank_strict hW
  · intro h
    rcases hW.2.2.1 a b with rfl | hab | hba
    · omega
    · exact hab
    · have := rank_strict hW hba; omega

theorem rank_injective (hW : Spec.IsWord A) : Function.Injective (rank (A := A)) := by
  intro a b h
  rcases hW.2.2.1 a b with rfl | hab | hba
  · rfl
  · have := rank_strict hW hab; omega
  · have := rank_strict hW hba; omega

omit [Fintype A] in
theorem tokAt_iff (hW : Spec.IsWord A) (a : A) (t : Spec.Tok) : Spec.HasTok a t ↔ Spec.tokAt a = t := by
  classical
  obtain ⟨t₀, h₀, huniq⟩ := hW.2.2.2 a
  have ht : Spec.tokAt a = t₀ := by
    unfold Spec.tokAt
    conv_rhs => rw [← Spec.chooseTok_eq t₀]
    congr 1
    funext t'
    apply decide_eq_decide.mpr
    constructor
    · intro h; by_contra hne; exact huniq t' (Ne.symm hne) h
    · rintro rfl; exact h₀
  rw [ht]
  constructor
  · intro h; by_contra hne; exact huniq t (Ne.symm hne) h
  · rintro rfl; exact h₀

/-- **Every word structure is a canonical word.** -/
theorem exists_word (hW : Spec.IsWord A) :
    ∃ w : List Spec.Tok, w.length = Fintype.card A ∧
      Nonempty (@Language.Equiv Spec.L A (Fin w.length) _ (wordStr w)) ∧
      (Spec.Accepts A ↔ Problem.IsYes (Spec.parse w)) := by
  classical
  let f : A → Fin (Fintype.card A) := fun a => ⟨rank a, rank_lt_card hW a⟩
  have hfinj : Function.Injective f := fun a b h => rank_injective hW (Fin.ext_iff.mp h)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩
  let e : A ≃ Fin (Fintype.card A) := Equiv.ofBijective f hfbij
  let w : List Spec.Tok := List.ofFn fun i => Spec.tokAt (e.symm i)
  have hlen : w.length = Fintype.card A := by simp [w]
  refine ⟨w, hlen, ?_, ?_⟩
  · let _ : Spec.L.Structure (Fin w.length) := wordStr w
    let g : A ≃ Fin w.length := e.trans (finCongr hlen.symm)
    have hg : ∀ a, (g a : ℕ) = rank a := fun a => rfl
    have hget : ∀ a, w.get (g a) = Spec.tokAt a := by
      intro a
      simp only [w, List.get_ofFn]
      congr 1
      simp [g, e]
    refine ⟨{ toEquiv := g, map_fun' := fun f => isEmptyElim f, map_rel' := ?_ }⟩
    intro n R x
    show Spec.relOf w R (g ∘ x) = true ↔ RelMap R x
    cases R with
    | lt =>
      have h := lt_iff_rank hW (x 0) (x 1)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, Fin.lt_def, hg]
      rw [← h]
      exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
    | digit0 =>
      have := (tokAt_iff hW (x 0) .digit0)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, hget]
      rw [← this]
      exact (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))).symm
    | digit1 =>
      have := (tokAt_iff hW (x 0) .digit1)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, hget]
      rw [← this]
      exact (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))).symm
    | endNum =>
      have := (tokAt_iff hW (x 0) .endNum)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, hget]
      rw [← this]
      exact (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))).symm
    | endList =>
      have := (tokAt_iff hW (x 0) .endList)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, hget]
      rw [← this]
      exact (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))).symm
    | endItem =>
      have := (tokAt_iff hW (x 0) .endItem)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, hget]
      rw [← this]
      exact (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))).symm
    | endGroup =>
      have := (tokAt_iff hW (x 0) .endGroup)
      simp only [Spec.relOf, decide_eq_true_eq, Function.comp, hget]
      rw [← this]
      exact (iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))).symm
  · let l₀ : List A := List.ofFn e.symm
    have hall : ∀ a, a ∈ l₀ := fun a => by
      simp only [l₀, List.mem_ofFn]; exact ⟨e a, by simp⟩
    have hpw : l₀.Pairwise Spec.Lt := by
      rw [List.pairwise_ofFn]
      intro i j hij
      rw [lt_iff_rank hW]
      have hi : f (e.symm i) = i := e.apply_symm_apply i
      have hj : f (e.symm j) = j := e.apply_symm_apply j
      have h1 : rank (e.symm i) = i := congrArg Fin.val hi
      have h2 : rank (e.symm j) = j := congrArg Fin.val hj
      rw [h1, h2]; exact hij
    rw [Spec.accepts_iff hW.1 hW.2.1 l₀ hall hpw]
    have : l₀.map Spec.tokAt = w := by simp [l₀, w, List.map_ofFn]; rfl
    rw [this]

end Transport

/-- **Membership in `Σ₃ᵖ`.** -/
theorem mem : (Spec.wellFormed ⊓ Spec.problem) ∈ SigmaP 3 := by
  show SigmaSODefinable 3 (Spec.wellFormed ⊓ Spec.problem)
  refine ⟨Bs, by simp, φ, fun A _ _ _ => ?_⟩
  rw [DecisionProblem.min_holds, φ, sorealize_inf_embed]
  have := Fintype.ofFinite A
  refine and_congr_right fun hwf => ?_
  have hW := Spec.realize_wfSentence.mp hwf
  obtain ⟨w, hlen, ⟨iso⟩, hacc⟩ := exists_word hW
  have hw : 0 < w.length := by rw [hlen]; exact Fintype.card_pos
  refine hacc.trans ((sorealize_word hw).symm.trans ?_)
  exact (@sorealize_iso Spec.L A (Fin w.length) _ (wordStr w) iso Bs φK true).symm

end MEM

end PF
