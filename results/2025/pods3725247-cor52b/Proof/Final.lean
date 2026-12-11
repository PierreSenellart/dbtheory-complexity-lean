import Proof.Instance

/-!
# Correctness of the reduction from SAT
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc
open DescriptiveComplexity (RelFOInterpretation FinPresentation)

variable {P : Param} {A : Type} [Language.sat.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

theorem mF_le_NN : mF P A ≤ NN P A := by
  unfold mF NN
  exact (Finset.card_le_univ _).trans (by simp)

theorem nodup_keys :
    ((Spec.readNat P (pres P A)).facts.map fun f => (f.1, f.2.1)).Nodup := by
  rw [readNat_facts, List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj j' hj' he
  simp only [List.mem_range] at hj hj'
  have hjN : j < NN P A := lt_of_lt_of_le hj mF_le_NN
  have hjN' : j' < NN P A := lt_of_lt_of_le hj' mF_le_NN
  simp only [Function.comp, hjN, hjN', ↓reduceDIte, Prod.mk.injEq] at he
  have := content_inj ((isFact_eo_iff ⟨j, hjN⟩).mpr hj) ((isFact_eo_iff ⟨j', hjN'⟩).mpr hj')
    he.1 he.2
  have := (eo P A).injective this
  exact congrArg Fin.val this

theorem annB_pos : 1 ≤ annB P A := by
  have h1 : 1 ≤ NN P A := le_trans (by unfold NC; omega) (NC_le_NN (P := P) (A := A))
  unfold annB
  have : 2 ≤ 2 ^ NN P A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ NN P A := Nat.pow_le_pow_right (by norm_num) h1
  omega

theorem eps_lt_annB : P.ε < annB P A := by
  have h1 : NN P A < 2 ^ NN P A := Nat.lt_two_pow_self
  have h2 : NC P ≤ annB P A := by
    have := NC_le_NN (P := P) (A := A)
    unfold annB
    omega
  have := eps_lt_NC P
  have : ((NC P : ℕ) : ℝ) ≤ annB P A := by exact_mod_cast h2
  linarith

theorem toDB_eq (hne : (cnfOf A).NoEmpty) (R : ℕ) (t : List ℕ) :
    (Spec.readNat P (pres P A)).toDB R t = bagOf (annB P A) (FSP P A) R t := by
  have hnd : ((((Spec.readNat P (pres P A)).facts.map fun f => ((f.1, f.2.1), f.2.2))).map
      Prod.fst).Nodup := by
    rw [List.map_map]; exact nodup_keys
  unfold Instance.toDB bagOf
  split_ifs with hin
  · obtain ⟨h, τ, hτ, he⟩ := hin
    have hmem : (R, t, annB P A) ∈ (Spec.readNat P (pres P A)).facts := by
      rw [mem_facts]
      refine ⟨realElem h τ hτ hne, trivial, ?_⟩
      rw [content_realElem]
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      simp only at e1 e2
      rw [← e1, ← e2]
    rw [lookup_of_mem _ hnd (R, t) (annB P A) (List.mem_map.mpr ⟨_, hmem, rfl⟩)]
    rfl
  · cases hl : ((Spec.readNat P (pres P A)).facts.map fun f => ((f.1, f.2.1), f.2.2)).lookup
        (R, t) with
    | none => rfl
    | some v =>
      have := lookup_mem _ _ _ hl
      obtain ⟨f, hf, hfe⟩ := List.mem_map.mp this
      obtain ⟨x, hx, rfl⟩ := (mem_facts f).mp hf
      simp only [Prod.mk.injEq] at hfe
      obtain ⟨⟨h1, h2⟩, h3⟩ := hfe
      simp only [Option.getD_some]
      rcases hxt : x.1.1 with i | ⟨h, k⟩ | k
      · rw [cnt_content hxt] at h3
        exact h3.symm
      · exfalso
        obtain ⟨τ, hτ, hc⟩ := fct_content hxt
        rw [hc] at h1 h2
        apply hin
        refine ⟨h, τ, hτ, ?_⟩
        rw [← h1, ← h2]
      · rw [hxt] at hx; exact absurd hx id

theorem typed_FSP : ∀ f ∈ FSP P A, Typed P.q f := by
  rintro f ⟨h, τ, -, rfl⟩
  exact ⟨P.q[h], List.getElem_mem _, rfl, by simp [gfact]⟩

theorem valid_iff : Valid P.q (Spec.readNat P (pres P A)) ↔ (cnfOf A).NoEmpty := by
  constructor
  · rintro ⟨-, -, f, hf, hf0⟩
    obtain ⟨x, hx, rfl⟩ := (mem_facts f).mp hf
    rcases hxt : x.1.1 with i | ⟨h, k⟩ | k
    · rw [cnt_content hxt] at hf0; exact absurd rfl hf0
    · exact fct_noEmpty hxt
    · rw [hxt] at hx; exact absurd hx id
  · intro hne
    refine ⟨?_, nodup_keys, ?_⟩
    · intro f hf
      obtain ⟨x, hx, rfl⟩ := (mem_facts f).mp hf
      rcases hxt : x.1.1 with i | ⟨h, k⟩ | k
      · rw [cnt_content hxt]
        exact ⟨P.q[cF P], List.getElem_mem _, rfl, by simp⟩
      · obtain ⟨τ, -, hc⟩ := fct_content hxt
        rw [hc]
        exact ⟨P.q[h], List.getElem_mem _, rfl, by simp [gfact]⟩
      · rw [hxt] at hx; exact absurd hx id
    · obtain ⟨a⟩ := (inferInstance : Nonempty A)
      have hτ : Emb (cnfOf A) (Node.var a, (a, true), Node.taut a) := ⟨rfl, Or.inr rfl⟩
      refine ⟨content P A (realElem (cF P) _ hτ hne), (mem_facts _).mpr ⟨realElem (cF P) _ hτ hne, trivial, rfl⟩, ?_⟩
      rw [content_realElem]
      have := annB_pos (P := P) (A := A)
      simp only
      omega

theorem noEmpty_of_sat (h : (cnfOf A).Sat) : (cnfOf A).NoEmpty := by
  obtain ⟨σ, hσ⟩ := h
  intro c hc
  obtain ⟨x, hx⟩ := hσ c hc
  rcases hx with ⟨hp, -⟩ | ⟨hn, -⟩
  · exact ⟨x, Or.inl hp⟩
  · exact ⟨x, Or.inr hn⟩

theorem q_ne_nil : P.q ≠ [] := by
  intro h
  have := (cF P).isLt
  simp [h] at this

theorem isYes_iff : IsYes P (Spec.readNat P (pres P A)) ↔ DescriptiveComplexity.SAT A := by
  rw [sat_iff_cnf]
  unfold IsYes
  by_cases hne : (cnfOf A).NoEmpty
  · have hV := (valid_iff (P := P) (A := A)).mpr hne
    rw [and_iff_right hV]
    rw [solve_eq_zero_iff P _ hV (annB P A) annB_pos eps_lt_annB (FSP P A) typed_FSP
      (toDB_eq hne) q_ne_nil]
    constructor
    · rintro ⟨r, hr, hno⟩
      exact sat_of_falsifying (cnfOf A) (cyc P) (enc_injective P A) hne hr hno
    · intro hs
      exact falsifying_of_sat (cnfOf A) (cyc P) (enc_injective P A) hs
  · constructor
    · rintro ⟨hV, -⟩
      exact absurd (valid_iff.mp hV) hne
    · intro hs
      exact absurd (noEmpty_of_sat hs) hne

/-! ### The problem holds exactly on the satisfiable formulas -/

theorem problem_iff : Spec.problem P (XM P A) ↔ DescriptiveComplexity.SAT A := by
  rw [← isYes_iff]
  constructor
  · rintro ⟨S, hS, ⟨f⟩, hy⟩
    rwa [Spec.readNat_eq_of_equiv P (sorted_pres P A) hS (f.comp (isoPres P A).symm)]
  · intro h
    exact ⟨pres P A, sorted_pres P A, ⟨isoPres P A⟩, h⟩

end Proof
