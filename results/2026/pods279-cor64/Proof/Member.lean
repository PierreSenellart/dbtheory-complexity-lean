import Proof.Query

/-!
# Membership in NL
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Problem

theorem DecR.sentence {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (φ : L.Sentence) :
    DecR (L := L) Empty (fun A _ _ _ => A ⊨ φ) := by
  refine (DecR.ofFam (ι := Empty) (β := Empty) (fun e => e.elim) (fun e => e.elim)
    (LHom.sumInl.onFormula (LHom.sumInl.onFormula φ : (L.sum Language.order).Formula Empty))).congr ?_
  intro A _ _ _ _ v
  let := (DecR.famBlock Empty Empty).structure₁ (L := L.sum Language.order)
    (DecR.famAssign (L := L) (fun e : Empty => e.elim) A)
  change (LHom.sumInl.onFormula (LHom.sumInl.onFormula φ :
    (L.sum Language.order).Formula Empty)).Realize v ↔ _
  rw [LHom.realize_onFormula, LHom.realize_onFormula]
  rw [Sentence.Realize]
  exact iff_of_eq (congrArg _ (funext fun e => e.elim))

theorem DecW.monoF {L : FirstOrder.Language.{0, 0}} {W W' : SPred L} {β : Type} {P : SRel L β}
    (h : DecW W β P) (hW : ∀ (A : Type) [L.Structure A] [Finite A], W' A → W A) :
    DecW W' β P := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨Q, hQ, fun A _ _ _ _ hA v => hPQ A (hW A hA) v⟩

theorem Dec.confEl (S : List ℕ) : DecW WF Empty (fun A _ _ _ => ConfEl S A) := by
  have h1 : DecW WF Empty (fun A _ _ _ => ∀ r ∈ List.range S.length, ∃ p : Unit → A,
      IsRel (p ()) ∧ RankIs r (p ())) :=
    DecW.listAll _ fun r _ => DecW.ex ((Dec.isRel (Sum.inr ())).and' (Dec.rankIs r (Sum.inr ())))
  have h2 : DecW WF Empty (fun A _ _ _ => ∃ p : Unit → A, IsRel (p ()) ∧ RankIs S.length (p ())) :=
    DecW.ex ((Dec.isRel (Sum.inr ())).and' (Dec.rankIs _ (Sum.inr ())))
  have h3 : ∀ r : Fin S.length, DecW WF Empty (fun A _ _ _ => ∀ u : Fin 2 → A,
      InRel (u 0) (u 1) → RankIs r (u 1) →
        (∀ j ∈ List.range S[r], ∃ w : Fin 2 → A, RankIs j (w 0) ∧ Entry (u 0) (w 0) (w 1)) ∧
          ¬ ∃ w : Fin 2 → A, RankIs S[r] (w 0) ∧ Entry (u 0) (w 0) (w 1)) := by
    intro r
    have e1 : DecW WF (Empty ⊕ Fin 2) (fun A _ _ v => ∀ j ∈ List.range S[r],
        ∃ w : Fin 2 → A, RankIs j (w 0) ∧ Entry (v (Sum.inr 0)) (w 0) (w 1)) :=
      DecW.listAll _ fun j _ => DecW.ex (κ := Fin 2)
        ((Dec.rankIs j (Sum.inr 0)).and' (Dec.entry (Sum.inl (Sum.inr 0)) (Sum.inr 0) (Sum.inr 1)))
    have e2 : DecW WF (Empty ⊕ Fin 2) (fun A _ _ v =>
        ∃ w : Fin 2 → A, RankIs S[r] (w 0) ∧ Entry (v (Sum.inr 0)) (w 0) (w 1)) :=
      DecW.ex (κ := Fin 2)
        ((Dec.rankIs _ (Sum.inr 0)).and' (Dec.entry (Sum.inl (Sum.inr 0)) (Sum.inr 0) (Sum.inr 1)))
    exact DecW.all (κ := Fin 2) ((Dec.inRel (Sum.inr 0) (Sum.inr 1)).imp'
      ((Dec.rankIs r (Sum.inr 1)).imp' (e1.and' e2.not')))
  refine ((h1.and' h2.not').and' (DecW.fintypeAll h3)).congr ?_
  intro A _ _ _ _ _ _
  simp only [ConfEl, List.mem_range]
  refine and_congr (and_congr (forall₂_congr fun r _ =>
    ⟨fun ⟨p, h⟩ => ⟨p (), h⟩, fun ⟨p, h⟩ => ⟨fun _ => p, h⟩⟩)
    (not_congr ⟨fun ⟨p, h⟩ => ⟨p (), h⟩, fun ⟨p, h⟩ => ⟨fun _ => p, h⟩⟩))
    (forall_congr' fun r => ⟨fun h t p ht hp => ?_, fun h u ht hp => ?_⟩)
  · have := h ![t, p] (by simpa using ht) (by simpa using hp)
    refine ⟨fun j hj => ?_, fun ⟨q, v, hq⟩ => this.2 ⟨![q, v], by simpa using hq⟩⟩
    obtain ⟨w, hw⟩ := this.1 j hj
    exact ⟨w 0, w 1, by simpa using hw⟩
  · have := h (u 0) (u 1) ht hp
    refine ⟨fun j hj => ?_, fun ⟨w, hw⟩ => this.2 ⟨w 0, w 1, hw⟩⟩
    obtain ⟨q, v, hq⟩ := this.1 j hj
    exact ⟨![q, v], by simpa using hq⟩

variable (p : Problem.Param)

/-- The structures satisfying the well-formedness sentence. -/
def WSent : SPred L0 := fun A _ => A ⊨ Spec.wfSentence p

/-- The candidate tuple is in the denotation of the query. -/
def YesRel : SRel L0 Empty := fun A _ _ _ => ∃ R, p.1.query.Denotes (decA A).db R ∧
  (decA A).tuple ∈ R

theorem yes_dec (n : ℕ) (hn : p.1.query.HasArity p.1.schema n) :
    DecW (WS p.1.schema) Empty (YesRel p) := by
  obtain ⟨-, hm⟩ := query_dec p.1.query n hn
  refine (DecW.ex (κ := Fin n) (((Dec.candChar Sum.inr).mono ws_wf).and'
    (hm.relabel Sum.inr))).congr ?_
  intro A _ _ _ _ hW _
  let _ := Fintype.ofFinite A
  change (∃ u : Fin n → A, ListCharA Cand u ∧ InSet (QSet p.1.query A) u) ↔
    ∃ R, p.1.query.Denotes (decA A).db R ∧ (decA A).tuple ∈ R
  constructor
  · rintro ⟨u, hc, hv, R, h, hm⟩
    rw [(tuple_eq_iff hW.1 u hv).mpr hc]
    exact ⟨R, h, hm⟩
  · rintro ⟨R, h, hm⟩
    obtain ⟨u, hu, he⟩ := qset_rep hW hn ⟨R, h, hm⟩
    exact ⟨u, (tuple_eq_iff hW.1 u hu).mp he, hu, he ▸ ⟨R, h, hm⟩⟩

/-- **Membership**: the evaluation problem of a fixed query is in NL. -/
theorem mem_NL : (Spec.wellFormed p ⊓ Spec.problem p) ∈ NL := by
  obtain ⟨n, hn⟩ := p.2.2
  have hC : DecW (WSent p) Empty (fun A _ _ _ => ConfEl p.1.schema A) :=
    (Dec.confEl p.1.schema).mono fun A _ h => wfFacts_of_realize p h
  have hY : DecW (fun A _ => WSent p A ∧ ConfEl p.1.schema A) Empty (YesRel p) :=
    (yes_dec p n hn).monoF fun A _ _ h => by
      let _ := Fintype.ofFinite A
      have hF := wfFacts_of_realize p h.1
      exact ⟨hF, (conforms_iff_el hF _).mpr h.2⟩
  obtain ⟨Q, hQ, hPQ⟩ := DecW.guard (C := fun A _ => ConfEl p.1.schema A) hC hY
  refine mem_NL_of_decR _ ((DecR.sentence (Spec.wfSentence p)).and' hQ) ?_
  intro A _ _ _ _
  let _ := Fintype.ofFinite A
  rw [DecisionProblem.min_holds]
  change (A ⊨ Spec.wfSentence p) ∧ (∃ _ : Fintype A, IsYes p (Spec.decodeStr A)) ↔ _
  constructor
  · rintro ⟨hw, inst, hy⟩
    have : inst = Fintype.ofFinite A := Subsingleton.elim _ _
    subst this
    rw [← decA_eq] at hy
    have hF := wfFacts_of_realize p hw
    refine ⟨hw, (hPQ A hw _).mp ⟨(conforms_iff_el hF _).mp hy.1, hy.2⟩⟩
  · rintro ⟨hw, hq⟩
    have hF := wfFacts_of_realize p hw
    obtain ⟨h1, h2⟩ := (hPQ A hw _).mpr hq
    refine ⟨hw, Fintype.ofFinite A, ?_⟩
    rw [← decA_eq]
    exact ⟨(conforms_iff_el hF _).mpr h1, h2⟩

end PGQ
