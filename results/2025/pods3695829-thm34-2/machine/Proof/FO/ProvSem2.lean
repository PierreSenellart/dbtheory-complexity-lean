import Proof.FO.ProvSem1

/-!
# Semantics of the derivability formula: rule bodies
-/

namespace WM.FO
open Problem Turing.MultiTapeTM

variable (q : Param) (i : Instance)

local notation "MI" => WS (Spec.enc i) (two_le_length_enc i)

/-- The hypotheses on the candidate set `X` and the formula `inX` selecting its facts. -/
structure XSpec (X : Set Fact) (inX : F (Fin 2)) (pa : MI) : Prop where
  hD : DatabaseOver i.database (edb q.program)
  hXD : X ⊆ i.database
  x1 : ∀ p : MI, Sat (MI) inX ![p, pa] → ∃ f ∈ X, FrameAt (Spec.enc i) p.val 1 (Spec.encFact f)
  x2 : ∀ f ∈ X, ∃ p : MI, Sat (MI) inX ![p, pa] ∧ FrameAt (Spec.enc i) p.val 1 (Spec.encFact f)

variable {q i}

theorem subst_eq (h : Var → Const) (a : Atom Var) : a.subst h = ⟨a.pred, a.args.map h⟩ := rfl

theorem ruleBody_sound {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {σ : Rule} (hσ : σ ∈ q.program) (v : RC q σ → MI) (hpa : v (Sum.inl (Sum.inl 0)) = pa)
    (h : Sat (MI) (ruleBodyF q inX σ) v)
    (hgood : ∀ j < σ.head.pred.arity, DC q i (v (Sum.inl (Sum.inr (uArg q j))))) :
    Hot q i (fun j => v (Sum.inl (Sum.inr j))) (idx q σ.head.pred) ∧
    σ.head.subst (fun x => valOf i (v (Sum.inr (fv σ x)))) =
      factOf q i (fun j => v (Sum.inl (Sum.inr j))) (idx q σ.head.pred) ∧
    (∀ x ∈ vars σ, DC q i (v (Sum.inr (fv σ x))) ∧
      valOf i (v (Sum.inr (fv σ x))) ∈ dom i.database) ∧
    ∀ a ∈ edbAtoms q σ, a.subst (fun x => valOf i (v (Sum.inr (fv σ x)))) ∈ X := by
  obtain ⟨-, hhwf, hbwf, -⟩ := q.wellFormed σ hσ
  simp only [ruleBodyF, sat_andF, sat_oneHotF, sat_conjL, sat_ap, comp_vec1, comp_vec2,
    List.mem_range, sat_exsF, Function.comp_apply, Sum.elim_inl, Sum.elim_inr] at h
  obtain ⟨hhot, hvars, hhead, hedb⟩ := h
  have hdc : ∀ x ∈ vars σ, DC q i (v (Sum.inr (fv σ x))) := hvars
  refine ⟨hhot, ?_, fun x hx => ⟨hdc x hx, (dc_spec q i (hdc x hx)).2⟩, fun a ha => ?_⟩
  · -- the head
    unfold factOf
    rw [predOf_idx q (head_mem_idbL q hσ), subst_eq]
    congr 1
    apply List.ext_getElem (by simp [hhwf.symm])
    intro j h1 h2
    simp only [List.length_map] at h1
    simp only [List.getElem_map, List.getElem_range]
    have hx : σ.head.args[j] ∈ vars σ := head_var_mem (List.getElem_mem h1)
    have := hhead j h1
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
    simp only [Option.getD_some] at this
    rw [eq44 q i (hgood j (by rw [← hhwf]; exact h1)) (hdc _ hx)] at this
    exact this.symm
  · -- an extensional atom
    obtain ⟨haσ, hai⟩ := (mem_edbAtoms q).mp ha
    have hawf := hbwf a haσ
    obtain ⟨ps, hin, zs, hfi, hzs⟩ := hedb a ha
    simp only [comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hpa] at hin
    obtain ⟨f, hfX, hfr⟩ := C.x1 _ hin
    rw [sat_FactIsF i hfr (by omega) a.pred _ (by simp)] at hfi
    obtain ⟨hpred, hlen, hpos⟩ := hfi
    simp only [Function.comp_apply, Sum.elim_inr] at hpos
    convert hfX using 1
    rw [subst_eq]
    cases f with
    | mk fp fa =>
    simp only at hpred hlen
    subst hpred
    congr 1
    apply List.ext_getElem (by simp only [List.length_map]; rw [hlen]; exact hawf)
    intro j h1' h2
    have h1 : j < a.args.length := by simpa using h1'
    simp only [List.getElem_map]
    have hx : a.args[j] ∈ vars σ := body_var_mem haσ (List.getElem_mem h1)
    have hj : j < a.pred.arity := by rw [← hawf]; exact h1
    have := hzs ⟨j, hj⟩
    simp only [List.mem_finRange, comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      forall_const] at this
    have hframe := argFrame i hfr (j := j) (by simpa using h2)
    have hzj : (zs ⟨j, hj⟩).val = off ((ps 0).val + 1) (2 * 1)
        (factFrames ⟨a.pred, fa⟩) (j + 2) := hpos ⟨j, hj⟩
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
    simp only [Option.getD_some] at this
    rw [eq24 q i (by rw [hzj]; exact hframe) (hdc _ hx)] at this
    exact this.symm


theorem ruleBody_complete {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {σ : Rule} (hσ : σ ∈ q.program) (h : Var → Const) (us : Fin (W q) → MI)
    (hhot : Hot q i us (idx q σ.head.pred))
    (hus : ∀ j (hj : j < σ.head.args.length), DC q i (us (uArg q j)) ∧
      valOf i (us (uArg q j)) = h σ.head.args[j])
    (hdom : ∀ x ∈ vars σ, h x ∈ dom i.database)
    (hedb : ∀ a ∈ edbAtoms q σ, a.subst h ∈ X) :
    Sat (MI) (ruleBodyF q inX σ)
      (Sum.elim (Sum.elim ![pa] us) fun k => cpos q i (h k.val)) := by
  have hsz := size_MI i
  obtain ⟨-, hhwf, hbwf, -⟩ := q.wellFormed σ hσ
  have hcp : ∀ x ∈ vars σ, DC q i (cpos q i (h (fv σ x).val)) ∧
      valOf i (cpos q i (h (fv σ x).val)) = h x := by
    intro x hx
    rw [fv_val hx]
    exact cpos_spec q i C.hD (hdom x hx)
  simp only [ruleBodyF, sat_andF, sat_oneHotF, sat_conjL, sat_ap, comp_vec1, comp_vec2,
    List.mem_range, sat_exsF, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine ⟨hhot, fun x hx => (hcp x hx).1, fun j hj => ?_, fun a ha => ?_⟩
  · have hx : σ.head.args[j] ∈ vars σ := head_var_mem (List.getElem_mem hj)
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rw [eq44 q i (hus j hj).1 (hcp _ hx).1, (hus j hj).2, (hcp _ hx).2]
  · obtain ⟨haσ, -⟩ := (mem_edbAtoms q).mp ha
    have hawf := hbwf a haσ
    obtain ⟨p, hin, hfr⟩ := C.x2 _ (hedb a ha)
    have hlen : (a.subst h).args.length = a.pred.arity := by
      simp only [subst_eq, List.length_map]; exact hawf
    refine ⟨![p], by simpa using hin, fun j => ⟨off (p.val + 1) (2 * 1)
      (factFrames (a.subst h)) (j + 2), ?_⟩, ?_, fun j _ => ?_⟩
    · have := (argFrame i hfr (j := j) (by omega)).lt_length; omega
    · rw [sat_FactIsF i hfr (by omega) a.pred _ (by simp)]
      exact ⟨rfl, hlen, fun j => rfl⟩
    · have hj : (j : ℕ) < a.args.length := by rw [hawf]; exact j.isLt
      have hx : a.args[(j : ℕ)] ∈ vars σ := body_var_mem haσ (List.getElem_mem hj)
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simp only [Option.getD_some]
      rw [eq24 q i (argFrame i hfr (j := j) (by omega)) (hcp _ hx).1, (hcp _ hx).2]
      simp [subst_eq]

end WM.FO
