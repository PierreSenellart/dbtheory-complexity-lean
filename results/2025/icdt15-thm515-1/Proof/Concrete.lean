import Spec
import Proof.Generic

/-!
# A concrete characterization of the yes-instances

`IsYes x` holds iff there are a core `C₁` of the canonical example of `q` and a core `Q`, with
the same answer tuple as `q`, which fits `E`, is safe and over the schema, and with
`|C₁ ⊕ Q| ≤ d`. This is the algorithm of the paper's upper bound (Theorem 5.16), with the
renaming `ρ` already applied to `q'`.
-/

namespace EDF
open Problem Spec

/-! ### Problem's notions are the generic ones -/

theorem isHom_iff (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) (h : ℕ → ℕ) :
    IsHom I a J b h ↔ GIsHom (I : Set Atom) a (J : Set Atom) b h := Iff.rfl

theorem homTo_iff (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) :
    HomTo I a J b ↔ GHomTo (I : Set Atom) a (J : Set Atom) b := Iff.rfl

theorem mem_adom_iff (I : Finset Atom) (v : ℕ) : v ∈ adom I ↔ v ∈ gadom (I : Set Atom) := by
  simp [adom, gadom]

theorem isCore_iff (I : Finset Atom) (a : List ℕ) : IsCore I a ↔ GIsCore (I : Set Atom) a := by
  unfold IsCore GIsCore
  simp only [mem_adom_iff, isHom_iff]

theorem isCoreOf_iff (C I : Finset Atom) (a : List ℕ) :
    IsCoreOf C I a ↔ GIsCoreOf (C : Set Atom) (I : Set Atom) a := by
  unfold IsCoreOf GIsCoreOf
  rw [isCore_iff, homTo_iff, homTo_iff, Finset.coe_subset]

theorem coe_mapFacts (h : ℕ → ℕ) (I : Finset Atom) :
    ((mapFacts h I : Finset Atom) : Set Atom) = gmap h '' (I : Set Atom) := by
  simp [mapFacts]; rfl

theorem map_eq_self_of {g : ℕ → ℕ} : ∀ {l : List ℕ}, l.map g = l → ∀ x ∈ l, g x = x
  | [], _, x, hx => by simp at hx
  | y :: l, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact map_eq_self_of h.2 x hx

/-- Two repetition-free lists of the same length differ by a permutation of `ℕ`. -/
theorem exists_perm_map {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hlen : l₁.length = l₂.length) : ∃ ρ : Equiv.Perm ℕ, l₁.map ρ = l₂ := by
  let σ : ℕ → ℕ := fun v => l₂.getD (l₁.idxOf v) 0
  have hσ : ∀ i (hi : i < l₁.length), σ l₁[i] = l₂[i]'(hlen ▸ hi) := by
    intro i hi
    simp only [σ, List.Nodup.idxOf_getElem h₁ i hi]
    rw [List.getD_eq_getElem]
  obtain ⟨ρ, hρ⟩ := exists_perm_extend l₁.toFinset σ (by
    intro v hv w hw hvw
    have hv' := List.mem_toFinset.1 hv
    have hw' := List.mem_toFinset.1 hw
    have hiv := List.idxOf_lt_length_of_mem hv'
    have hiw := List.idxOf_lt_length_of_mem hw'
    have e1 := hσ _ hiv
    have e2 := hσ _ hiw
    rw [List.getElem_idxOf] at e1 e2
    rw [e1, e2] at hvw
    have := (List.Nodup.getElem_inj_iff h₂).1 hvw
    rw [← List.getElem_idxOf hiv, ← List.getElem_idxOf hiw]
    simp only [this])
  refine ⟨ρ, List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_⟩
  rw [List.getElem_map, hρ _ (List.mem_toFinset.2 (List.getElem_mem _)), hσ]

/-! ### The characterization -/

/-- `Q` fits `E` with answer tuple `a`. -/
def FitsQ (Q : Finset Atom) (a : List ℕ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, HomTo Q a e.facts.toFinset e.tuple) ∧
  (∀ e ∈ neg, ¬ HomTo Q a e.facts.toFinset e.tuple)

/-- The concrete characterization of the yes-instances. -/
def IsYes' (x : Instance) : Prop :=
  x.WellFormed ∧ ∃ C₁ Q : Finset Atom,
    IsCoreOf C₁ x.query.canon x.query.answer ∧ IsCore Q x.query.answer ∧
    (∀ v ∈ x.query.answer, v ∈ adom Q) ∧ (∀ f ∈ Q, AtomOver x.schema f ∧ f.1 ∈ x.symbols) ∧
    (symmDiff C₁ Q).card ≤ x.bound ∧ FitsQ Q x.query.answer x.pos x.neg

theorem exists_isCoreOf (I : Finset Atom) (a : List ℕ) : ∃ C, IsCoreOf C I a := by
  obtain ⟨C, hC⟩ := exists_core I a
  exact ⟨C, (isCoreOf_iff _ _ _).2 hC⟩

theorem isYes_iff_isYes' (x : Instance) : IsYes x ↔ IsYes' x := by
  constructor
  · rintro ⟨hwf, q', hq'wf, hlen, hsym, ⟨hpos, hneg⟩, hd⟩
    refine ⟨hwf, ?_⟩
    obtain ⟨C₁, hC₁⟩ := exists_isCoreOf x.query.canon x.query.answer
    obtain ⟨C₂, hC₂⟩ := exists_isCoreOf q'.canon q'.answer
    obtain ⟨ρ, hρ⟩ := exists_perm_map hq'wf.2.2 hwf.1.2.2 hlen
    have hne : Set.Nonempty {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
        IsCoreOf C₁ x.query.canon x.query.answer ∧ IsCoreOf C₂ q'.canon q'.answer ∧
        q'.answer.map ρ = x.query.answer ∧ (symmDiff C₁ (mapFacts ρ C₂)).card = n} :=
      ⟨_, C₁, C₂, ρ, hC₁, hC₂, hρ, rfl⟩
    obtain ⟨C₁, C₂, ρ, hC₁, hC₂, hρ, hcard⟩ := Nat.sInf_mem hne
    have hd' : (symmDiff C₁ (mapFacts ρ C₂)).card ≤ x.bound := by
      rw [hcard]; exact hd
    have hC₂' := (isCoreOf_iff _ _ _).1 hC₂
    have hρinj : Set.InjOn ρ (gvals (C₂ : Set Atom) q'.answer) := fun a _ b _ h => ρ.injective h
    -- homomorphisms out of `Q` are those out of `q'`
    have hQ : ∀ J b, HomTo (mapFacts ρ C₂) x.query.answer J b ↔ HomTo q'.canon q'.answer J b := by
      intro J b
      rw [homTo_iff, coe_mapFacts, ← hρ, ghomTo_rename_left hρinj]
      exact ⟨fun h => ghomTo_trans hC₂'.2.2.1 h, fun h => ghomTo_trans hC₂'.2.2.2 h⟩
    refine ⟨C₁, mapFacts ρ C₂, hC₁, ?_, ?_, ?_, hd', ?_, ?_⟩
    · have := (isCoreOf_perm ρ hC₂).2.1
      rwa [hρ] at this
    · intro v hv
      rw [← hρ] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨f, hf, huf⟩ := hq'wf.2.1 u hu
      obtain ⟨g, hg⟩ := hC₂'.2.2.1
      have hgu : g u = u := map_eq_self_of hg.2 u hu
      have hmem := hg.1 f (by simp [CQ.canon, hf])
      rw [mem_adom_iff, coe_mapFacts, gadom_image]
      exact ⟨u, ⟨_, hmem, by rw [← hgu]; exact List.mem_map_of_mem huf⟩, rfl⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := mem_mapFacts.1 hf
      have hg' : g ∈ q'.body := by
        have := hC₂.1 hg
        simpa [CQ.canon] using this
      obtain ⟨h1, h2⟩ := hq'wf.1 g hg'
      exact ⟨⟨h1, by simpa using h2⟩, hsym g hg'⟩
    · exact fun e he => (hQ _ _).2 (hpos e he)
    · exact fun e he h => hneg e he ((hQ _ _).1 h)
  · rintro ⟨hwf, C₁, Q, hC₁, hQc, hsafe, hatoms, hcard, hpos, hneg⟩
    refine ⟨hwf, ⟨x.query.answer, Q.toList⟩, ⟨fun f hf => (hatoms f (by simpa using hf)).1,
      fun v hv => ?_, hwf.1.2.2⟩, rfl, fun f hf => (hatoms f (by simpa using hf)).2, ?_, ?_⟩
    · obtain ⟨f, hf, hvf⟩ := (mem_adom_iff _ _).1 (hsafe v hv)
      exact ⟨f, by simpa using hf, hvf⟩
    · have hcanon : (⟨x.query.answer, Q.toList⟩ : CQ).canon = Q := by
        simp [CQ.canon]
      exact ⟨fun e he => by rw [hcanon]; exact hpos e he,
        fun e he => by rw [hcanon]; exact hneg e he⟩
    · refine le_trans (Nat.sInf_le ⟨C₁, Q, 1, hC₁, ?_, by simp, rfl⟩) ?_
      · have hcanon : (⟨x.query.answer, Q.toList⟩ : CQ).canon = Q := by
          simp [CQ.canon]
        rw [hcanon, isCoreOf_iff]
        exact ((isCore_iff _ _).1 hQc).isCoreOf_self
      · have : mapFacts (⇑(1 : Equiv.Perm ℕ)) Q = Q := by
          simp [mapFacts]
        rw [this]; exact hcard

end EDF
