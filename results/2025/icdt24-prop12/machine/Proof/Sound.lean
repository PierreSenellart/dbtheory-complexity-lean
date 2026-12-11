import Proof.Syntax

/-!
# Soundness of the verifier
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

theorem entriesValid_iff (E : List Entry) : entriesValid E = true ↔ EValid E := by
  simp only [entriesValid, List.all_eq_true, EValid, validA_iff]

theorem matchesWithRoot_of (θ : Valuation) (σ : Pattern) (hwf : σ.WellFormed) (t : OTree ℕ)
    (v : List ℕ) (s : OTree ℕ) (hs : t.subtreeAt v = some s) (hinst : instF θ σ = [s])
    (hroot : IsIntRoot σ → v ≠ []) : MatchesWithRoot θ σ t v := by
  refine ⟨s, hs, ?_⟩
  obtain ⟨l, cs⟩ := σ
  cases l with
  | intVar Z =>
    have h0 := ((wf_node _ _).1 hwf).1 trivial
    exact ⟨h0, hroot trivial, by simpa [instF] using hinst⟩
  | sym a => exact (matches_iff θ _ hwf (fun h => h) s).2 hinst
  | nodeVar x => exact (matches_iff θ _ hwf (fun h => h) s).2 hinst
  | treeVar X => exact (matches_iff θ _ hwf (fun h => h) s).2 hinst

theorem sound (x : X) (w : W) (h : checkF (x, w) = true) : ∃ i, toX i = x ∧ IsYes i := by
  obtain ⟨S, S', T, T'⟩ := x
  obtain ⟨p, E⟩ := w
  simp only [checkF, syntaxB, matchB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvS, hvS'⟩, hvT⟩, hvT'⟩, hcS⟩, hcS'⟩, hwS⟩, hwS'⟩, hhv⟩, hE⟩,
    ⟨⟨⟨⟨⟨hR, hR'⟩, hr⟩, hr'⟩, hT⟩, hT'⟩⟩ := h
  obtain ⟨σ, rfl⟩ := exists_pattern S hvS hcS
  obtain ⟨σ', rfl⟩ := exists_pattern S' hvS' hcS'
  obtain ⟨t, rfl⟩ := (validA_iff T).1 hvT
  obtain ⟨t', rfl⟩ := (validA_iff T').1 hvT'
  have hwf := (wfB_iff σ).1 hwS
  have hwf' := (wfB_iff σ').1 hwS'
  have hEv := (entriesValid_iff E).1 hE
  refine ⟨⟨σ, σ', t, t'⟩, rfl, hwf, hwf', (headVarsB_iff σ σ').1 hhv, ?_⟩
  rw [inst_eq E hEv σ hwf] at hR hT hT'
  rw [inst_eq E hEv σ' hwf'] at hR' hT'
  simp only [theTree, List.headD_cons] at hR hR' hT hT'
  simp only [List.cons.injEq, and_true] at hR hR'
  obtain ⟨s, hsσ, hss⟩ := List.map_eq_singleton_iff.1 hR
  obtain ⟨s', hsσ', hss'⟩ := List.map_eq_singleton_iff.1 hR'
  rw [← hss] at hT hT'
  rw [← hss'] at hT'
  set P := (ser t).take p
  set Q := (ser t).drop (p + (ser s).length)
  obtain ⟨v, hv, hvP, hrep⟩ := decompose t P Q s hT
  have ht' : t' = t.replaceAt v s' := ser_injective (by rw [hT', hrep s'])
  have hvne : 0 < p → v ≠ [] := by
    intro hp hv0
    have hP : P = [] := hvP.1 hv0
    rw [List.take_eq_nil_iff] at hP
    rcases hP with hp0 | hnil
    · omega
    · exact ser_ne_nil t hnil
  refine ⟨thetaE E, v, matchesWithRoot_of _ σ hwf t v s hv hsσ ?_,
    matchesWithRoot_of _ σ' hwf' t' v s' ?_ hsσ' ?_, s', ?_, ht'⟩
  · intro hroot
    exact hvne (hr.resolve_left (by simpa using (rootIntB_iff σ).2 hroot))
  · rw [ht']; exact subtreeAt_replaceAt s' v t s hv
  · intro hroot
    exact hvne (hr'.resolve_left (by simpa using (rootIntB_iff σ').2 hroot))
  · rw [ht']; exact subtreeAt_replaceAt s' v t s hv

end Proof
