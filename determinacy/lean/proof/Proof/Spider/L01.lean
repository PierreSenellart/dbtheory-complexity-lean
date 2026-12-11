import Proof.Spider.Compile
import Proof.Spider.Decompile

/-!
# L01: yes-instances of `inst s R` are exactly the sets of level-1 rules that finitely lead to
the red spider (Lemma 12(1) of the paper, together with Observation 13)
-/

set_option linter.unusedSectionVars false

namespace Spider

open CQ3 ColoredStructure

/-- `R` finitely leads to the red spider: every finite swarm satisfying `R` that contains a full
green spider also contains a full red spider. -/
def FinLeads (R : List Rule) : Prop :=
  ∀ (V : Type) [Finite V] (E : Sp → V → V → Prop), (∀ ρ ∈ R, Rule.Sat E ρ) →
    (∃ x y, E (full .green) x y) → ∃ x y, E (full .red) x y

theorem legAtoms_wf {s i : ℕ} (hi : i < s) (nm : Names) (oU oL : Option ℕ) :
    ∀ a ∈ legAtoms nm oU oL i, a.WellFormed (sig s) := by
  have hlen : (sig s).arities.length = 4 * s + 1 := by simp [sig]
  have hT : ∀ (r : ℕ) (x y : ℕ), r < 4 * s → (⟨r + 1, [.var x, .var y]⟩ : Atom).WellFormed (sig s) :=
    fun r x y hr => ⟨by show r + 1 < _; rw [hlen]; omega, by rw [sig_get]; rfl,
      fun t ht => by simp at ht; rcases ht with rfl | rfl <;> trivial⟩
  have hC : ∀ (r : ℕ) (x c : ℕ), r < 4 * s → c < 2 * s →
      (⟨r + 1, [.var x, .const c]⟩ : Atom).WellFormed (sig s) :=
    fun r x c hr hc => ⟨by show r + 1 < _; rw [hlen]; omega, by rw [sig_get]; rfl,
      fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp [Term.WellFormed, sig, hc]⟩
  intro a ha
  simp only [legAtoms, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with (rfl | rfl) | ha | ha
  · have := hT (4 * i) nm.head (nm.kl i) (by omega)
    rwa [show 4 * i + 1 = rTL i by simp [rTL]; omega] at this
  · have := hT (4 * i + 1) nm.head (nm.ku i) (by omega)
    rwa [show 4 * i + 1 + 1 = rTU i by simp [rTU]; omega] at this
  · split_ifs at ha
    · simp at ha
    · simp only [List.mem_singleton] at ha; subst ha
      have := hC (4 * i + 2) (nm.kl i) (cL i) (by omega) (by simp [cL]; omega)
      rwa [show 4 * i + 2 + 1 = rCL i by simp [rCL]; omega] at this
  · split_ifs at ha
    · simp at ha
    · simp only [List.mem_singleton] at ha; subst ha
      have := hC (4 * i + 3) (nm.ku i) (cU i) (by omega) (by simp [cU]; omega)
      rwa [show 4 * i + 3 + 1 = rCU i by simp [rCU]; omega] at this

theorem spBody_wf (s : ℕ) (nm : Names) (oU oL : Option ℕ) :
    ∀ a ∈ spBody s nm oU oL, a.WellFormed (sig s) := by
  intro a ha
  simp only [spBody, List.mem_cons, List.mem_flatMap, List.mem_range] at ha
  rcases ha with rfl | ⟨i, hi, ha⟩
  · refine ⟨by simp [sig, rH], by simp [sig, rH], fun t ht => ?_⟩
    simp at ht; rcases ht with rfl | rfl | rfl <;> trivial
  · exact legAtoms_wf hi nm oU oL a ha

theorem query_wf {s : ℕ} (ρ : Rule) (hρ : ρ.Bnd s) : (query s ρ).WellFormed (sig s) := by
  refine ⟨?_, fun a ha => ?_⟩
  · obtain ⟨amp, ⟨I1, J1⟩, ⟨I2, J2⟩⟩ := ρ
    simp only [query, kneeFree, nmC, nm1]
    cases amp <;> cases I1 <;> cases J1 <;> cases I2 <;> cases J2 <;>
      simp [List.nodup_cons] <;> omega
  · simp only [query, List.mem_append] at ha
    rcases ha with ha | ha
    · exact spBody_wf s _ _ _ a ha
    · exact spBody_wf s _ _ _ a ha

theorem inst_wf (s : ℕ) (R : List Rule) (hR : ∀ ρ ∈ R, ρ.Bnd s) :
    (∀ q ∈ (inst s R).views, q.WellFormed (inst s R).sig) ∧
      (inst s R).query.WellFormed (inst s R).sig := by
  refine ⟨fun q hq => ?_, List.nodup_nil, spBody_wf s _ _ _⟩
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hq
  exact query_wf ρ (hR ρ hρ)

/-- **L01**. -/
theorem isYes_inst_iff (s : ℕ) (R : List Rule) (hR : ∀ ρ ∈ R, ρ.Bnd s) :
    IsYes (inst s R) ↔ FinLeads R := by
  constructor
  · intro hY V _ E hsat hg
    by_contra hr
    exact not_isYes_of_swarm s R hR hsat hg hr hY
  · intro h
    refine ⟨(inst_wf s R hR).1, (inst_wf s R hR).2, fun D a ha hT hG => ?_⟩
    have ha' : a = [] := List.eq_nil_of_length_eq_zero ha
    subst ha'
    have := D.finite
    exact (dEdge_full .red).1 (h D.Dom (dEdge D)
      (fun ρ hρ => dEdge_sat ρ (hR ρ hρ) (hT _ (List.mem_map_of_mem hρ)))
      ((dEdge_full .green).2 hG))

end Spider
