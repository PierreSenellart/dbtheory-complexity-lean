import Proof.Red.Decode

/-!
# The interpreted relations, in terms of the ground hypergraph
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A] [Finite A] [Nonempty A]
variable (ν : A → ℕ)

/-- The point of the port `j` of a hyperedge. -/
noncomputable def portPt (ε : Edge q.query.prog) (j : Fin (bodyBound q)) :
    Tg q × (Fin (dimq q) → A) := (.port ε.1 j, tupOf ν ε.2)

variable (A) in
/-- The root port. -/
noncomputable def rootPt : Tg q × (Fin (dimq q) → A) := (.root, fun _ => bot A)

/-- The root fact `R(t̄)`. -/
noncomputable def rootFact : Fact := ⟨q.query.ans, (instOf (q := q) (A := A) ν).tuple⟩

/-- The atom at position `j` of the rule of a hyperedge. -/
def atJ (ε : Edge q.query.prog) (j : Fin (bodyBound q)) (hj : j.val < (ruleOf ε.1).body.length) :
    RAtom := (ruleOf ε.1).body.get ⟨j, hj⟩

theorem head_mem_idbL (i : Fin q.query.prog.length) : (ruleOf i).head.pred ∈ idbL q :=
  mem_idbL.mpr ⟨ruleOf i, List.get_mem _ i, rfl⟩

theorem nodePt_struct {φ : Fact} (h : φ.pred ∈ idbL q) :
    ∃ k y, nodePt (q := q) ν φ = ((.node k, y) : Tg q × (Fin (dimq q) → A)) :=
  ⟨_, _, nodePt_of_mem ν h⟩

theorem factPt_struct {φ : Fact} (h : φ.pred ∈ edbL q) :
    ∃ k y, factPt (q := q) ν φ = ((.fact k, y) : Tg q × (Fin (dimq q) → A)) :=
  ⟨_, _, factPt_of_mem ν h⟩

variable (hν : Function.Injective ν)

include hν

theorem src_iff (e v : MA q A) :
    Proof.HFSrc e v ↔ ∃ ε, EOk q.query.prog (instOf (q := q) ν).db ε ∧ e = edgePt ν ε ∧
      v = nodePt ν (esrc q.query.prog ε) := by
  rw [hfSrc_iff]
  constructor
  · rintro ⟨i, k, h0, h1, hk, hv, hc, hm⟩
    obtain ⟨t0, x⟩ := e
    obtain ⟨t1, y⟩ := v
    simp only at h0 h1
    subst h0 h1
    refine ⟨edgeOf ν i x, edgeOf_ok ν hν hv, (edgePt_edgeOf ν hν hv).symm, ?_⟩
    exact (node_match ν hν (Or.inl rfl) (head_mem_idbL i) k y).mp ⟨hk, hc, hm⟩
  · rintro ⟨ε, hε, rfl, rfl⟩
    have hv := edgePt_valid ν hν hε
    have he := edgeOf_edgePt ν hν hε
    have hs : esrc q.query.prog ε = (ruleOf ε.1).head.inst (edgeOf ν ε.1 (tupOf ν ε.2)).h := by
      conv_lhs => rw [← he]
      rfl
    obtain ⟨k, y, hky⟩ := nodePt_struct (q := q) ν (head_mem_idbL ε.1)
      (φ := (ruleOf ε.1).head.inst (edgeOf ν ε.1 (tupOf ν ε.2)).h)
    rw [hs, hky]
    obtain ⟨hk, hc, hm⟩ := (node_match ν hν (Or.inl rfl) (head_mem_idbL ε.1) k y).mpr hky.symm
    exact ⟨ε.1, k, rfl, rfl, hk, hv, hc, hm⟩

theorem pe_iff (p e : MA q A) :
    Proof.HFPe p e ↔ ∃ ε j, EOk q.query.prog (instOf (q := q) ν).db ε ∧
      j.val < (ruleOf ε.1).body.length ∧ p = portPt ν ε j ∧ e = edgePt ν ε := by
  rw [hfPe_iff]
  constructor
  · rintro ⟨i, j, h0, h1, hj, hv, h2⟩
    obtain ⟨t0, x⟩ := p
    obtain ⟨t1, y⟩ := e
    simp only at h0 h1 h2
    subst h0 h1 h2
    refine ⟨edgeOf ν i x, j, edgeOf_ok ν hν hv, hj, ?_, (edgePt_edgeOf ν hν hv).symm⟩
    exact Prod.ext rfl (tupOf_ofFn ν hν (nvar_lt i).le hv.1).symm
  · rintro ⟨ε, j, hε, hj, rfl, rfl⟩
    exact ⟨ε.1, j, rfl, rfl, hj, edgePt_valid ν hν hε, rfl⟩

theorem lf_iff (p f : MA q A) :
    Proof.HFLf p f ↔ ∃ ε j, ∃ hj : j.val < (ruleOf ε.1).body.length,
      EOk q.query.prog (instOf (q := q) ν).db ε ∧ ¬ idb q.query.prog (atJ ε j hj).pred ∧
      p = portPt ν ε j ∧ f = factPt ν ((atJ ε j hj).inst ε.h) := by
  rw [hfLf_iff]
  constructor
  · rintro ⟨i, j, k, hj, h0, h1, hn, hk, hv, hc, hm⟩
    obtain ⟨t0, x⟩ := p
    obtain ⟨t1, y⟩ := f
    simp only at h0 h1
    subst h0 h1
    have hae : ((ruleOf i).body.get ⟨j, hj⟩).pred ∈ edbL q := by
      rw [← hk]; exact List.get_mem _ k
    refine ⟨edgeOf ν i x, j, hj, edgeOf_ok ν hν hv, hn, ?_, ?_⟩
    · exact Prod.ext rfl (tupOf_ofFn ν hν (nvar_lt i).le hv.1).symm
    · exact (fact_match ν hν (List.get_mem _ _) hae k y).mp ⟨hk, hc, hm⟩
  · rintro ⟨ε, j, hj, hε, hn, rfl, rfl⟩
    have hv := edgePt_valid ν hν hε
    have he := edgeOf_edgePt ν hν hε
    have hσ : ruleOf ε.1 ∈ q.query.prog := List.get_mem _ ε.1
    have hae : (atJ ε j hj).pred ∈ edbL q :=
      mem_edbL.mpr ⟨⟨ruleOf ε.1, hσ, Or.inr ⟨_, List.get_mem _ _, rfl⟩⟩, hn⟩
    have hs : (atJ ε j hj).inst ε.h = (atJ ε j hj).inst (edgeOf ν ε.1 (tupOf ν ε.2)).h := by
      have : ε.h = (edgeOf ν ε.1 (tupOf ν ε.2)).h := by rw [he]
      rw [this]
    obtain ⟨k, y, hky⟩ := factPt_struct (q := q) ν hae (φ := (atJ ε j hj).inst (edgeOf ν ε.1 (tupOf ν ε.2)).h)
    rw [hs, hky]
    obtain ⟨hk, hc, hm⟩ := (fact_match ν hν (List.get_mem _ _) hae k y).mpr hky.symm
    exact ⟨ε.1, j, k, hj, rfl, rfl, hn, hk, hv, hc, hm⟩

theorem one_iff (hG : GuardA q A) (p : MA q A) : Proof.HFOne p ↔ p = rootPt A := by
  rw [hfOne_iff, canon_iff]
  obtain ⟨t, x⟩ := p
  simp only [rootPt, hG, and_true]
  constructor
  · rintro ⟨rfl, h⟩; exact Prod.ext rfl (funext fun c => h c (Nat.zero_le _))
  · intro h
    exact ⟨congrArg Prod.fst h, fun c _ => congrFun (congrArg Prod.snd h) c⟩

theorem pt_iff (hG : GuardA q A) (p v : MA q A) :
    Proof.HFPt p v ↔
      (∃ ε j, ∃ hj : j.val < (ruleOf ε.1).body.length,
        EOk q.query.prog (instOf (q := q) ν).db ε ∧ idb q.query.prog (atJ ε j hj).pred ∧
        p = portPt ν ε j ∧ v = nodePt ν ((atJ ε j hj).inst ε.h)) ∨
      (p = rootPt A ∧ v = nodePt ν (rootFact (q := q) ν)) := by
  rw [hfPt_iff]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨i, j, k, hj, h0, h1, hi, hk, hv, hc, hm⟩
      obtain ⟨t0, x⟩ := p
      obtain ⟨t1, y⟩ := v
      simp only at h0 h1
      subst h0 h1
      have hai : ((ruleOf i).body.get ⟨j, hj⟩).pred ∈ idbL q := mem_idbL.mpr hi
      refine ⟨edgeOf ν i x, j, hj, edgeOf_ok ν hν hv, hi, ?_, ?_⟩
      · exact Prod.ext rfl (tupOf_ofFn ν hν (nvar_lt i).le hv.1).symm
      · exact (node_match ν hν (Or.inr (List.get_mem _ _)) hai k y).mp ⟨hk, hc, hm⟩
    · rintro ⟨ε, j, hj, hε, hi, rfl, rfl⟩
      have hv := edgePt_valid ν hν hε
      have he := edgeOf_edgePt ν hν hε
      have hai : (atJ ε j hj).pred ∈ idbL q := mem_idbL.mpr hi
      have hs : (atJ ε j hj).inst ε.h = (atJ ε j hj).inst (edgeOf ν ε.1 (tupOf ν ε.2)).h := by
        have : ε.h = (edgeOf ν ε.1 (tupOf ν ε.2)).h := by rw [he]
        rw [this]
      obtain ⟨k, y, hky⟩ := nodePt_struct (q := q) ν hai (φ := (atJ ε j hj).inst (edgeOf ν ε.1 (tupOf ν ε.2)).h)
      rw [hs, hky]
      obtain ⟨hk, hc, hm⟩ :=
        (node_match ν hν (Or.inr (List.get_mem _ _)) hai k y).mpr hky.symm
      exact ⟨ε.1, j, k, hj, rfl, rfl, hi, hk, hv, hc, hm⟩
  · have hRi : q.query.ans ∈ idbL q := mem_idbL.mpr q.wf.2
    have hans := (ansTup_spec (q := q) (A := A) hG.2.2.1)
    have hrf : nodePt (q := q) ν (rootFact (q := q) ν) =
        ((.node ⟨(idbL q).idxOf q.query.ans, List.idxOf_lt_length_of_mem hRi⟩,
          tupOf ν (List.ofFn (ν ∘ ansTup (q := q) (A := A)))) : Tg q × (Fin (dimq q) → A)) :=
      nodePt_of_mem ν hRi
    constructor
    · rintro ⟨k, h0, h1, hk, hx, -, hy, ha⟩
      obtain ⟨t0, x⟩ := p
      obtain ⟨t1, y⟩ := v
      simp only at h0 h1
      subst h0 h1
      refine ⟨Prod.ext rfl (funext fun c => (canon_iff.mp hx) c (Nat.zero_le _)), ?_⟩
      rw [hrf]
      refine Prod.ext ?_ ?_
      · simp only
        congr 1
        apply Fin.ext
        simp only
        rw [← hk]
        exact (idxOf_get idbL_nodup k).symm
      · have h2 := hans.2 _ ha
        rw [← h2]
        exact (tupOf_ofFn ν hν ans_arity_lt.le hy).symm
    · rintro ⟨h0, h1⟩
      rw [hrf] at h1
      subst h0 h1
      refine ⟨_, rfl, rfl, get_idxOf_idbL hRi, ?_, hG, ?_, ?_⟩
      · intro c _ y; exact bot_le y
      · have := tupOf_canon (q := q) ν (List.ofFn (ν ∘ ansTup (q := q) (A := A)))
        simpa using this
      · have : (fun s : Fin q.query.ans.arity =>
            tupOf (q := q) ν (List.ofFn (ν ∘ ansTup (q := q) (A := A))) (ix s)) = ansTup := by
          funext s
          rw [tupOf_ix ν (by simp) (by simpa using ans_arity_lt.le)]
          simp [νi_ν ν hν]
        simp only
        rw [this]
        exact hans.1

end Proof.Red
