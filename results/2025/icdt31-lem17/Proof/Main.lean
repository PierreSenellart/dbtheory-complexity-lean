import Proof.Formulas4
import Proof.Semantic

/-! # The reduction from deterministic space-bounded acceptance, and Lemma 17 -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Conc Fo

/-- **The interpretation**: the word of the program `inst (tmData A)`. -/
noncomputable def interp : RelFOInterpretation Lin Spec.L Tg 11 where
  relFormula {n} R ts := match n, R with
    | _, .le => lexF (keyDesc (ts 0)) (keyDesc (ts 1))
    | _, .letter c => letF c (ts 0) (fun i => ((0 : Fin 1), i))
  domFormula T := domF T

theorem interp_dom (T : Tg) : interp.domFormula T = domF T := rfl

section Correct

variable (A : Type) [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The marker of the goal token, present in every output. -/
def goalE : E A := (((4, ![0, 0, 0, 0]), (0, 0, 0), (0, 0)), fun _ => m A)

theorem goalE_dom : (domF (goalE A).1 : Lin.Formula (Fin 11)).Realize (goalE A).2 := by
  simp [domF, rDomF, tDomF, dDomF, goalE, realize_isMinF, isMin_iff, Formula.realize_iInf, rco,
    realize_cF]

theorem le_iff (x y : interp.MapRel A) :
    Spec.Le x y ↔ KLt (key x.1) (key y.1) ∨ x = y := by
  change (lexF (keyDesc x.1.1) (keyDesc y.1.1)).Realize _ ↔ _
  rw [realize_lexF]
  have e1 : ((keyDesc x.1.1).map (Sum.map id fun i => (![x, y] (0 : Fin 2)).1.2 i)) = key x.1 :=
    keyDesc_map _ _
  have e2 : ((keyDesc y.1.1).map (Sum.map id fun i => (![x, y] (1 : Fin 2)).1.2 i)) = key y.1 :=
    keyDesc_map _ _
  simp only [Fin.isValue] at e1 e2 ⊢
  rw [e1, e2, KLe_iff _ _ (key_shape _ _)]
  refine or_congr Iff.rfl ⟨fun h => Subtype.ext (key_injective h), fun h => by rw [h]⟩

theorem has_iff (c : Letter) (x : interp.MapRel A) :
    Spec.Has c x ↔ (letF c x.1.1 (fun i => ((0 : Fin 1), i))).Realize
      (fun p : Fin 1 × Fin 11 => x.1.2 p.2) := by
  change (letF c x.1.1 _).Realize _ ↔ _
  have : (fun p : Fin 1 × Fin 11 => ((![x] p.1 : interp.MapRel A)).1.2 p.2) =
      fun p => x.1.2 p.2 := by
    funext p; rw [Fin.fin_one_eq_zero p.1]; rfl
  rw [this]

/-- In the bad case, the goal marker carries two letters. -/
theorem not_wellFormed (h : ¬ GoodM (tmData A)) : ¬ Spec.wellFormed (interp.MapRel A) := by
  intro hw
  have hw' := (realize_wfSentence (A := interp.MapRel A)).mp hw
  let x : interp.MapRel A := ⟨goalE A, goalE_dom A⟩
  have h1 : Spec.Has .goal x := by
    rw [has_iff]
    simp [letF, goalE, markerRaw, x]
  have h2 : Spec.Has .zero x := by
    rw [has_iff]
    exact realize_letF_zero_bad h _ _
  exact hw'.1.2 x |>.2 ⟨(.goal, .zero), by decide⟩ ⟨h1, h2⟩

variable {A}

def uv (x : interp.MapRel A) : E A := x.1

def mkU (x : E A) (hx : (interp.domFormula x.1).Realize x.2) : interp.MapRel A := ⟨x, hx⟩

/-- In the good case, the output is the structure of the word of the instance. -/
theorem iso_good (h : GoodM (tmData A)) : ∃ w : List Letter, w = word (inst (tmData A)) ∧
    Nonempty (interp.MapRel A ≃[Spec.L] Fin (wordPres w).card) := by
  have hdom : ∀ e : E A, (interp.domFormula e.1).Realize e.2 ↔ e ∈ (enumS (tmData A)).map enc := by
    intro e; rw [interp_dom]; exact (realize_domF h e.1 e.2).trans (dom_iff (tmData A) e)
  -- the enumeration, inside the output
  let l : List (interp.MapRel A) :=
    ((enumS (tmData A)).map enc).pmap mkU (fun e he => (hdom e).mpr he)
  have hl : l.map uv = (enumS (tmData A)).map enc := by
    simp only [l, List.map_pmap, mkU, uv]
    exact List.pmap_eq_self.mpr fun _ _ => rfl
  have hsorted : l.Pairwise fun a b => KLt (key (uv a)) (key (uv b)) := by
    have := enum_sorted (tmData A)
    rw [← hl, List.pairwise_map] at this
    exact this
  have hnd : l.Nodup := by
    refine hsorted.imp fun {a b} hk hab => ?_
    subst hab; exact KLt_irrefl _ hk
  have hall : ∀ x, x ∈ l := by
    intro x
    have hx := (hdom x.1).mp x.2
    simp only [l, List.mem_pmap]
    exact ⟨x.1, hx, rfl⟩
  -- the letters
  have hex : ∀ x : interp.MapRel A, ∃ s ∈ enumS (tmData A), enc s = x.1 := fun x => by
    have := (hdom x.1).mp x.2
    simpa using this
  let sOf : interp.MapRel A → RD A × TD A × DD A := fun x => (hex x).choose
  have hsOf : ∀ x, sOf x ∈ enumS (tmData A) ∧ enc (sOf x) = x.1 := fun x => (hex x).choose_spec
  let f : interp.MapRel A → Letter := fun x => letterSem (tmData A) (sOf x)
  have hlet : ∀ c x, Spec.Has c x ↔ f x = c := by
    intro c x
    rw [has_iff, realize_letF_good h]
    have := letRaw_enc (tmData A) h.1.1 (sOf x) (hsOf x).1 c
    rw [(hsOf x).2] at this
    exact this
  have hf : l.map f = (enumS (tmData A)).map (letterSem (tmData A)) := by
    simp only [l, List.map_pmap, List.pmap_map]
    refine (List.pmap_congr_left (q := fun _ => True)
      (g := fun s _ => letterSem (tmData A) s) (H₂ := fun _ _ => trivial) _ ?_).trans
      (List.pmap_eq_map _)
    intro s hs h1 _
    -- the letter of `enc s` is the letter of `s`
    let x : interp.MapRel A := mkU (enc s) h1
    have e1 := letRaw_enc (tmData A) h.1.1 (sOf x) (hsOf x).1 (letterSem (tmData A) (sOf x))
    have e2 := letRaw_enc (tmData A) h.1.1 s hs (letterSem (tmData A) (sOf x))
    rw [(hsOf x).2] at e1
    exact (e2.mp (e1.mpr rfl)).symm
  have hle := hle_of_sorted l (fun x => key (uv x)) KLt KLt_irrefl KLt_asymm (le_iff A) hsorted
  exact ⟨_, by rw [hf, word_inst], iso_of_enum l hnd hall f hle hlet⟩

end Correct

theorem dom_nonempty' (A : Type) [Language.turing.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : ∃ (t : Tg) (w : Fin 11 → A), (interp.domFormula t).Realize w := by
  haveI := Fintype.ofFinite A
  exact ⟨_, _, goalE_dom A⟩

theorem correct' (A : Type) [Language.turing.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : DTMAcceptSpace A ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.MapRel A) := by
  haveI := Fintype.ofFinite A
  rw [DecisionProblem.min_holds]
  by_cases h : GoodM (tmData A)
  · obtain ⟨w, hw, ⟨e⟩⟩ := iso_good h
    rw [Spec.wellFormed.iso_invariant e, Spec.problem.iso_invariant e, problem_wordPres, hw,
      parse_word]
    have hy := isYes_iff h
    constructor
    · intro hd
      exact ⟨wellFormed_word _, hy.mpr hd.2.2⟩
    · rintro ⟨-, hp⟩
      exact ⟨h.1, h.2.1, hy.mp hp⟩
  · constructor
    · rintro ⟨hwf, hdet, hacc⟩
      obtain ⟨c0, -, hi, -, -⟩ := hacc
      exact absurd ⟨hwf, hdet, ⟨_, hi.1⟩⟩ h
    · rintro ⟨hw, -⟩
      exact absurd hw (not_wellFormed A h)

/-- **The reduction.** -/
noncomputable def reduction : DTMAcceptSpace ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 11
  toRelInterpretation := interp
  dom_nonempty := dom_nonempty'
  correct := correct'

end Proof
