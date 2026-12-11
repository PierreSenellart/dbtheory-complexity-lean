import Proof.FO.ProvSem3

/-!
# The input conditions as a formula
-/

namespace WM.FO
open Problem Turing.MultiTapeTM Cslib.Logic.FO

variable (q : Param) {i : Instance}

local notation "MI" => WS (Spec.enc i) (two_le_length_enc i)

/-- Every fact of the database is a well-formed fact over an extensional predicate. -/
noncomputable def synDF : F Empty :=
  allF (impF (ap DFactF ![none]) (disjL (edbL q) fun P =>
    exsF P.arity (ap (FactIsF 2 P) (Sum.elim (fun _ => Sum.inl none) Sum.inr))))

/-- The tuple has the arity of the answer predicate, and its constants occur in the database. -/
noncomputable def synTF : F Empty :=
  exsF q.answer.arity (andF (ap (TupleF q.answer.arity) Sum.inr)
    (conjL (List.finRange q.answer.arity) fun j =>
      exF (andF (ap (DConstF (edbL q)) ![none]) (ap (eqF 2 4) ![some (Sum.inr j), none]))))

/-- Every fact of the candidate set is in the database. -/
noncomputable def synCF : F Empty :=
  allF (impF (ap CFactF ![none]) (exF (andF (ap DFactF ![none])
    (ap (eqF 1 2) ![some none, none]))))

theorem sat_synDF : Sat (MI) (synDF q) Empty.elim ↔ DatabaseOver i.database (edb q.program) := by
  simp only [synDF, sat_allF, sat_impF, sat_ap, sat_disjL, sat_exsF, comp_vec1, Option.elim]
  constructor
  · intro h f hf
    obtain ⟨p, hp, hfr⟩ := dfact_of_mem i hf
    obtain ⟨P, hP, ys, hys⟩ := h p hp
    rw [sat_FactIsF i hfr (by omega) P _ (by simp)] at hys
    obtain ⟨hpred, hlen, -⟩ := hys
    refine ⟨(mem_edbL q).mp (hpred ▸ hP), ?_⟩
    show f.args.length = f.pred.arity
    rw [hpred]; exact hlen
  · intro h p hp
    obtain ⟨f, hf, hfr⟩ := dfact_frame i hp
    obtain ⟨hpred, hwf⟩ := h f hf
    have hsz := size_MI i
    refine ⟨f.pred, (mem_edbL q).mpr hpred, fun j => ⟨off (p.val + 2) (2 * 2) (factFrames f)
      (j + 2), ?_⟩, ?_⟩
    · have := (argFrame i hfr (j := j) (by rw [hwf]; exact j.isLt)).lt_length; omega
    · rw [sat_FactIsF i hfr (by omega) _ _ (by simp)]
      exact ⟨rfl, hwf, fun _ => rfl⟩

theorem sat_synTF (hD : DatabaseOver i.database (edb q.program)) :
    Sat (MI) (synTF q) Empty.elim ↔
      i.tuple.length = q.answer.arity ∧ ∀ c ∈ i.tuple, c ∈ dom i.database := by
  have hsz := size_MI i
  have hT : FramesAt (Spec.enc i) (T0 i + 1) 2 (i.tuple.map encNat) := (layoutT i).inner
  simp only [synTF, sat_exsF, sat_andF, sat_ap, sat_conjL, List.mem_finRange, true_implies,
    sat_exF, comp_vec1, comp_vec2, Function.comp_apply, Option.elim, Sum.elim_inr]
  constructor
  · rintro ⟨ts, htup, hc⟩
    have htup' := (sat_TupleF i _ ts).mp (by convert htup using 1; funext j; rfl)
    obtain ⟨hlen, hpos⟩ := htup'
    refine ⟨hlen, fun c hc' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    obtain ⟨x, hx, heq⟩ := hc ⟨j, by omega⟩
    have hfr := hT.get (j := j) (by simpa using hj)
    simp only [List.getElem_map] at hfr
    rw [eq24 q i (by rw [hpos]; exact hfr) hx] at heq
    rw [heq]; exact (dc_spec q i hx).2
  · rintro ⟨hlen, hdom⟩
    have hlt : ∀ j : Fin q.answer.arity, off (T0 i + 1) 2 (i.tuple.map encNat) j < (MI).size := by
      intro j
      have := (hT.get (j := j.val) (by simp; omega)).lt_length; omega
    refine ⟨fun j => ⟨_, hlt j⟩, ?_, fun j => ?_⟩
    · rw [show (fun j => (⟨_, hlt j⟩ : MI)) = (fun j => (⟨_, hlt j⟩ : MI)) from rfl, sat_TupleF]
      exact ⟨hlen, fun j => rfl⟩
    · have hj : j.val < i.tuple.length := by omega
      obtain ⟨x, hx, hv⟩ := dc_exists q i hD (hdom _ (List.getElem_mem hj))
      refine ⟨x, hx, ?_⟩
      have hfr := hT.get (j := j.val) (by simpa using hj)
      simp only [List.getElem_map] at hfr
      rw [eq24 q i hfr hx, hv]

theorem sat_synCF : Sat (MI) synCF Empty.elim ↔ i.candidate ⊆ i.database := by
  simp only [synCF, sat_allF, sat_impF, sat_ap, sat_exF, sat_andF, comp_vec1, comp_vec2,
    Option.elim]
  constructor
  · intro h f hf
    obtain ⟨p, hp, hfr⟩ := cfact_of_mem i hf
    obtain ⟨p', hp', heq⟩ := h p hp
    obtain ⟨g, hg, hgr⟩ := dfact_frame i hp'
    rw [sat_eqF hfr hgr (by omega) (by omega) _ rfl rfl] at heq
    rw [Spec.encFact.injective heq]; exact hg
  · intro h p hp
    obtain ⟨f, hf, hfr⟩ := cfact_frame i hp
    obtain ⟨p', hp', hgr⟩ := dfact_of_mem i (h hf)
    refine ⟨p', hp', ?_⟩
    rw [sat_eqF hfr hgr (by omega) (by omega) _ rfl rfl]

end WM.FO
