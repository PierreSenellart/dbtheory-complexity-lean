import Proof.Check

/-! # Reading the Boolean check as propositions -/

namespace Proof
open Problem

variable {prog : Program}

theorem mem_schAr {P n : ℕ} : (P, n) ∈ schAr prog ↔ P ∈ prog.sch ∧ n = prog.arity P := by
  simp only [schAr, List.mem_map, Prod.mk.injEq, Program.sch, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩

theorem idbB_iff {P : ℕ} : idbB prog P = true ↔ P ∈ prog.idb := by
  simp [idbB, Program.idb]

theorem mem_edbAr {P n : ℕ} : (P, n) ∈ edbAr prog ↔ P ∈ prog.edb ∧ n = prog.arity P := by
  simp only [edbAr, List.mem_filter, mem_schAr, Bool.not_eq_true', Program.edb, Set.mem_ofPred_eq]
  have : idbB prog P = false ↔ P ∉ prog.idb := by rw [← idbB_iff]; simp
  rw [this]; tauto

theorem factOverSch_iff (f : RFact) :
    prog.FactOverSch (ofRaw f) ↔ (f.1, f.2.length) ∈ schAr prog := by
  rw [mem_schAr]; simp [Program.FactOverSch, ofRaw]

theorem factOverEdb_iff (f : RFact) :
    prog.FactOverEdb (ofRaw f) ↔ (f.1, f.2.length) ∈ edbAr prog := by
  rw [mem_edbAr]; simp [Program.FactOverEdb, ofRaw]

theorem inDom_iff {s : Finset Fact} {c : ℕ} : inDom (dbView s) c = true ↔ c ∈ dom s := by
  simp only [inDom, List.any_eq_true, decide_eq_true_eq, dom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, hc⟩; exact ⟨_, mem_dbView.1 hg, hc⟩
  · rintro ⟨f, hf, hc⟩; exact ⟨raw f, mem_dbView.2 (by simpa using hf), hc⟩

theorem validB_iff (q : Param) (i : Instance) :
    validB q.query.program q.query.answerPred (view i) = true ↔ ValidInput q.query i := by
  simp only [validB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, ValidInput]
  simp only [view, inDom_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨fun f hf => ?_, h2, h3, fun p hp => ?_, fun p hp p' hp' he => ?_⟩
    · rw [← ofRaw_raw f, factOverEdb_iff]; exact h1 _ (mem_dbView.2 (by simpa using hf))
    · have := h4 (rawPair p) (mem_bagView.2 (by simpa [rawPair] using hp))
      exact ⟨by simpa [rawPair] using mem_dbView.1 this.1, Nat.pos_of_ne_zero this.2⟩
    · have := h5 (rawPair p) (mem_bagView.2 (by simpa [rawPair] using hp)) (rawPair p')
        (mem_bagView.2 (by simpa [rawPair] using hp'))
      simp only [rawPair] at this
      rcases this with h | h
      · exact absurd (by rw [he]) h
      · exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨fun f hf => ?_, h2⟩, h3⟩, fun p hp => ?_⟩, fun p hp p' hp' => ?_⟩
    · rw [← factOverEdb_iff]; exact h1 _ (mem_dbView.1 hf)
    · have := h4 _ (mem_bagView.1 hp)
      exact ⟨mem_dbView.2 this.1, Nat.pos_iff_ne_zero.1 this.2⟩
    · have hp1 := mem_bagView.1 hp
      have hp2 := mem_bagView.1 hp'
      by_cases he : p.1 = p'.1
      · right; simpa using h5 _ hp1 _ hp2 (by rw [he])
      · left; simpa using he

end Proof
