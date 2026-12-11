import Proof.Basic

/-!
# A witness characterization of the yes-instances

`IsYes x` holds iff `x` is well formed, the candidate `c` fits, contains `q`, and there are
cores `C₁` of `q`, `C₂` of `c` and a renaming (given as a finite map) with value `v`, such that
every pair `(C₁', D)` — a core `C₁'` of `q` and a core CQ `D` with the answer variables of `q`
which is a generalization candidate — has `|C₁' ⊕ D| ≥ v`.
-/

namespace Upper

open Problem

/-- Look up a value in a finite map given as a list of pairs (default `0`). -/
def lookupD (σ : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((σ.find? (fun p => p.1 == v)).map (·.2)).getD 0

theorem lookupD_map {l : List ℕ} (f : ℕ → ℕ) {v : ℕ} (hv : v ∈ l) :
    lookupD (l.map fun w => (w, f w)) v = f v := by
  induction l with
  | nil => simp at hv
  | cons w l ih =>
    by_cases hw : w = v
    · subst hw; simp [lookupD]
    · have hv' : v ∈ l := (List.mem_cons.mp hv).resolve_left (Ne.symm hw)
      have := ih hv'
      have hne : (w == v) = false := by simp [hw]
      simp only [lookupD, List.map_cons, List.find?_cons, hne] at this ⊢
      exact this

/-- The variables of a list of atoms. -/
def vars (C : List Atom) : List ℕ := C.flatMap (·.2)

theorem mem_vars {C : List Atom} {v : ℕ} : v ∈ vars C ↔ ∃ α ∈ C, v ∈ α.2 := by
  simp [vars]

/-- Witnesses of the existential block: cores `C₁`, `C₂` and a renaming. -/
abbrev W1 := List Atom × List Atom × List (ℕ × ℕ)

/-- The domain of the renaming. -/
def dom1 (x : Instance) (w : W1) : List ℕ := vars w.2.1 ++ x.candidate.answer

def Good1 (x : Instance) (w : W1) : Prop :=
  IsCoreOf x.query w.1.toFinset ∧ IsCoreOf x.candidate w.2.1.toFinset ∧
    Set.InjOn (lookupD w.2.2) {v | v ∈ dom1 x w} ∧
    x.candidate.answer.map (lookupD w.2.2) = x.query.answer

/-- The value `|C₁ ⊕ ρ(C₂)|` of a witness. -/
def val (w : W1) : ℕ :=
  (symmDiff w.1.toFinset (w.2.1.toFinset.image (renameAtom (lookupD w.2.2)))).card

/-- The CQ with body `D` and the answer variables of `q`. -/
def dCQ (x : Instance) (D : List Atom) : CQ := ⟨x.query.answer, D⟩

def Hyp (x : Instance) (C1 D : List Atom) : Prop :=
  InLanguage x (dCQ x D) ∧ GenCandidate x (dCQ x D) ∧ IsCoreOf x.query C1.toFinset ∧
    IsCoreExample D.toFinset x.query.answer

def Inner (x : Instance) (v : ℕ) (C1 D : List Atom) : Prop :=
  Hyp x C1 D → v ≤ (symmDiff C1.toFinset D.toFinset).card

def Cand (x : Instance) : Prop :=
  WellFormed x ∧ InLanguage x x.candidate ∧ GenCandidate x x.candidate

/-! ## Auxiliary facts -/

theorem exists_perm_answers {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hlen : l₁.length = l₂.length) : ∃ ρ : Equiv.Perm ℕ, l₂.map ρ = l₁ := by
  let f : ℕ → ℕ := fun w => l₁.getD (l₂.idxOf w) 0
  have hf : ∀ w (hw : w ∈ l₂), f w = l₁[l₂.idxOf w]'(hlen ▸ List.idxOf_lt_length_iff.mpr hw) :=
    fun w hw => List.getD_eq_getElem _ _ _
  obtain ⟨ρ, hρ⟩ := exists_perm_eqOn l₂.toFinset f (by
    intro w₁ hw₁ w₂ hw₂ he
    have hw₁' : w₁ ∈ l₂ := List.mem_toFinset.mp (Finset.mem_coe.mp hw₁)
    have hw₂' : w₂ ∈ l₂ := List.mem_toFinset.mp (Finset.mem_coe.mp hw₂)
    rw [hf w₁ hw₁', hf w₂ hw₂'] at he
    have hi := (List.Nodup.getElem_inj_iff h₁).mp he
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw₁'),
      ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw₂')]
    simp only [hi])
  refine ⟨ρ, List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_⟩
  simp only [List.getElem_map]
  rw [hρ _ (List.mem_toFinset.mpr (List.getElem_mem _)), hf _ (List.getElem_mem _)]
  simp only [List.Nodup.idxOf_getElem h₂]

theorem InLanguage.safe {x : Instance} {p : CQ} (hp : InLanguage x p) : Safe p := hp.2.2.1

theorem editDistValues_nonempty {x : Instance} {p : CQ} (hq : InLanguage x x.query)
    (hp : InLanguage x p) : (editDistValues x.query p).Nonempty := by
  obtain ⟨C₁, hC₁⟩ := exists_isCoreOf x.query
  obtain ⟨C₂, hC₂⟩ := exists_isCoreOf p
  obtain ⟨ρ, hρ⟩ := exists_perm_answers hq.2.1 hp.2.1 (hq.1.trans hp.1.symm)
  exact ⟨_, C₁, C₂, ρ, hC₁, hC₂, hρ, rfl⟩

theorem editDist_mem {x : Instance} {p : CQ} (hq : InLanguage x x.query) (hp : InLanguage x p) :
    editDist x.query p ∈ editDistValues x.query p :=
  Nat.sInf_mem (editDistValues_nonempty hq hp)

theorem editDist_le {q p : CQ} {n : ℕ} (h : n ∈ editDistValues q p) : editDist q p ≤ n :=
  Nat.sInf_le h

theorem proxLt_iff {q p₁ p₂ : CQ} : ProxLt q p₁ p₂ ↔ editDist q p₁ < editDist q p₂ := by
  simp only [ProxLt, ProxLe]; omega

/-- A CQ `D` is its own core when it is a core example. -/
theorem isCoreOf_self {p : CQ} (h : IsCoreExample p.body.toFinset p.answer) :
    IsCoreOf p p.body.toFinset :=
  ⟨subset_rfl, h, ⟨id, IsHom.id_of_subset subset_rfl⟩, ⟨id, IsHom.id_of_subset subset_rfl⟩⟩

/-- The renamed core of a CQ, as a CQ with given answer variables, is equivalent to it. -/
theorem homEquiv_renamed_core {p : CQ} {C : Finset Atom} (hC : IsCoreOf p C)
    (ρ : Equiv.Perm ℕ) {ans : List ℕ} (hans : p.answer.map ρ = ans) :
    HomEquiv p ⟨ans, (C.image (renameAtom ρ)).toList⟩ := by
  obtain ⟨h₁, hh₁⟩ := hC.2.2.1
  have hcanon : canonicalFacts ⟨ans, (C.image (renameAtom ρ)).toList⟩ =
      C.image (renameAtom ρ) := by simp [canonicalFacts]
  refine ⟨⟨ρ ∘ h₁, ?_⟩, ⟨ρ.symm, ?_⟩⟩
  · rw [hcanon]
    refine ⟨fun α hα => ?_, ?_⟩
    · rw [← renameAtom_renameAtom]
      exact Finset.mem_image_of_mem _ (hh₁.1 α hα)
    · simp only
      rw [← List.map_map, hh₁.2, hans]
  · rw [hcanon]
    refine ⟨fun β hβ => ?_, ?_⟩
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
      rw [renameAtom_perm_symm]
      exact hC.1 hα
    · simp only
      rw [← hans, List.map_map]
      simp

/-! ## The characterization -/

theorem isYes_iff (x : Instance) :
    IsYes x ↔ Cand x ∧ ∃ w : W1, Good1 x w ∧ ∀ C1 D, Inner x (val w) C1 D := by
  constructor
  · rintro ⟨hwf, hc, hgen, hno⟩
    refine ⟨⟨hwf, hc, hgen⟩, ?_⟩
    obtain ⟨C₁, C₂, ρ, hC₁, hC₂, hρ, hval⟩ := editDist_mem hwf.1 hc
    let R : List (ℕ × ℕ) := (vars C₂.toList ++ x.candidate.answer).map fun w => (w, ρ w)
    have hR : ∀ w ∈ vars C₂.toList ++ x.candidate.answer, lookupD R w = ρ w :=
      fun w hw => lookupD_map ρ hw
    refine ⟨(C₁.toList, C₂.toList, R), ⟨by simpa using hC₁, by simpa using hC₂, ?_, ?_⟩, ?_⟩
    · intro a ha b hb he
      simp only [Set.mem_setOf_eq, dom1] at ha hb
      rw [hR a ha, hR b hb] at he
      exact ρ.injective he
    · rw [← hρ]
      exact List.map_congr_left fun w hw => hR w (List.mem_append_right _ hw)
    · intro C1 D hyp
      have hval' : val (C₁.toList, C₂.toList, R) = editDist x.query x.candidate := by
        rw [← hval, val]
        simp only [Finset.toList_toFinset]
        congr 2
        refine Finset.image_congr fun α hα => renameAtom_congr fun w hw => hR w ?_
        exact List.mem_append_left _ (mem_vars.mpr ⟨α, Finset.mem_toList.mpr hα, hw⟩)
      rw [hval']
      obtain ⟨hlang, hgen', hC1, hD⟩ := hyp
      have h1 : editDist x.query x.candidate ≤ editDist x.query (dCQ x D) := by
        by_contra hlt
        exact hno ⟨dCQ x D, hlang, hgen', proxLt_iff.mpr (by omega)⟩
      refine h1.trans (editDist_le ⟨C1.toFinset, D.toFinset, 1, hC1, isCoreOf_self hD, ?_, ?_⟩)
      · simp [dCQ]
      · simp only [Equiv.Perm.coe_one]
        have : renameAtom id = id := funext renameAtom_id
        rw [this, Finset.image_id]
  · rintro ⟨⟨hwf, hc, hgen⟩, w, ⟨hC₁, hC₂, hinj, hans⟩, hinner⟩
    refine ⟨hwf, hc, hgen, ?_⟩
    rintro ⟨p, hp, hpgen, hlt⟩
    rw [proxLt_iff] at hlt
    -- the value of the witness bounds the distance of the candidate
    obtain ⟨ρ, hρ⟩ := exists_perm_eqOn (dom1 x w).toFinset (lookupD w.2.2)
      (by intro a ha b hb he; exact hinj (List.mem_toFinset.mp (Finset.mem_coe.mp ha)) (List.mem_toFinset.mp (Finset.mem_coe.mp hb)) he)
    have hc_le : editDist x.query x.candidate ≤ val w := by
      refine editDist_le ⟨w.1.toFinset, w.2.1.toFinset, ρ, hC₁, hC₂, ?_, ?_⟩
      · rw [← hans]
        exact List.map_congr_left fun v hv =>
          hρ v (List.mem_toFinset.mpr (List.mem_append_right _ hv))
      · rw [val]
        congr 2
        refine Finset.image_congr fun α hα => renameAtom_congr fun v hv => hρ v ?_
        refine List.mem_toFinset.mpr (List.mem_append_left _ (mem_vars.mpr ⟨α, ?_, hv⟩))
        exact List.mem_toFinset.mp hα
    -- an optimal triple for `p`
    obtain ⟨C₁', C₂', ρ', hC₁', hC₂', hρ', hval'⟩ := editDist_mem hwf.1 hp
    let D : List Atom := (C₂'.image (renameAtom ρ')).toList
    have heq : HomEquiv p (dCQ x D) := homEquiv_renamed_core hC₂' ρ' hρ'
    have hlangD : InLanguage x (dCQ x D) := by
      refine ⟨rfl, hwf.1.2.1, fun v hv => ?_, fun β hβ => ?_⟩
      · simp only [dCQ] at hv
        rw [← hρ'] at hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        obtain ⟨α, hα, huα⟩ := hC₂'.answer_mem_adom (InLanguage.safe hp) u hu
        refine ⟨renameAtom ρ' α, by simp [dCQ, D, Finset.mem_image_of_mem _ hα], ?_⟩
        simp only [renameAtom_snd, List.mem_map]
        exact ⟨u, huα, rfl⟩
      · simp only [dCQ, D, Finset.mem_toList, Finset.mem_image] at hβ
        obtain ⟨α, hα, rfl⟩ := hβ
        have := hp.2.2.2 α (List.mem_toFinset.mp (hC₂'.1 hα))
        simpa using this
    have hgenD : GenCandidate x (dCQ x D) :=
      ⟨(heq.fits_iff _ _).mp hpgen.1, (heq.contained_left_iff _).mp hpgen.2⟩
    have hcoreD : IsCoreExample D.toFinset x.query.answer := by
      have := isCoreExample_image_perm ρ' hC₂'.2.1
      rw [hρ'] at this
      simpa [D] using this
    have := hinner C₁'.toList D ⟨hlangD, hgenD, by simpa using hC₁', hcoreD⟩
    simp only [Finset.toList_toFinset, D] at this
    rw [hval'] at this
    omega

end Upper
