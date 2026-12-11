import Proof.CQ

/-!
# A reformulation of repairs for the membership proof

With a fixed core `C` of `q`, `q'` is a repair iff it fits, belongs to the
language, and some core `Q'` homomorphically equivalent to `q'` (with the
answer variables of `q`) is such that no CQ `Q` (with the answer variables of
`q`) at symmetric difference from `C` strictly smaller than that of `Q'` is a
fitting core of the language.
-/

open Problem

namespace PF

/-- The CQ with the answer variables of `q` and the atoms `Q`. -/
noncomputable def cqOf (head : List ℕ) (Q : Finset Atom) : CQ := ⟨head, Q.toList⟩

theorem cqOf_canonical (head : List ℕ) (Q : Finset Atom) : (cqOf head Q).canonical = (Q, head) := by
  simp [cqOf, CQ.canonical]

/-- `Q` is a competitor: a fitting core of the language. -/
def Good (x : Instance) (Q : Finset Atom) : Prop :=
  x.InLanguage (cqOf x.query.head Q) ∧ Fits (cqOf x.query.head Q) x.pos x.neg ∧
    IsCoreEx (Q, x.query.head)

theorem answers_of_homTo {p p' : CQ} (h : HomTo p'.canonical p.canonical) {I : Finset Atom}
    {a : List ℕ} (ha : Answers p I a) : Answers p' I a := by
  rw [answers_iff_homTo] at ha ⊢
  exact h.trans ha

theorem fits_of_equiv {p p' : CQ} (h₁ : HomTo p.canonical p'.canonical)
    (h₂ : HomTo p'.canonical p.canonical) {pos neg : List DataExample} (h : Fits p pos neg) :
    Fits p' pos neg :=
  ⟨fun e he => answers_of_homTo h₂ (h.1 e he), fun e he ha => h.2 e he (answers_of_homTo h₁ ha)⟩

/-- A core is a core of the CQ with its atoms. -/
theorem isCoreOf_self {head : List ℕ} {Q : Finset Atom} (hQ : IsCoreEx (Q, head)) :
    IsCoreOf Q (cqOf head Q) := by
  refine ⟨by simp [cqOf], hQ, ?_, ?_⟩ <;> rw [cqOf_canonical] <;> exact HomTo.refl _

theorem mem_adom_of_head {p : CQ} {C : Finset Atom} (hC : IsCoreOf C p) (hs : ∀ v ∈ p.head, ∃ α ∈ p.body, v ∈ α.args)
    {v : ℕ} (hv : v ∈ p.head) : v ∈ adom C := by
  obtain ⟨g, hg1, hg2⟩ := hC.2.2.1
  obtain ⟨α, hα, hvα⟩ := hs v hv
  have h1 : α.rename g ∈ C := hg2 α (by simpa [CQ.canonical] using hα)
  have hgv : g v = v := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := congrArg (fun l => l[i]?) hg1
    simpa [CQ.canonical, List.getElem?_map, hi] using this
  exact mem_adom.mpr ⟨_, h1, by rw [← hgv]; simp only [Atom.rename_args]; exact List.mem_map_of_mem hvα⟩

/-- **The reformulation.** -/
theorem isRepair_iff {x : Instance} (hwf : x.WellFormed) {p : CQ} (hL : x.InLanguage p)
    (hF : Fits p x.pos x.neg) {C : Finset Atom} (hC : IsCoreOf C x.query) :
    x.IsRepair p ↔ ∃ Q' : Finset Atom, IsCoreEx (Q', x.query.head) ∧
      HomTo (Q', x.query.head) p.canonical ∧ HomTo p.canonical (Q', x.query.head) ∧
      ∀ Q : Finset Atom, (sd C Q).card < (sd C Q').card → ¬ Good x Q := by
  have hqn : x.query.head.Nodup := hwf.1.2.1
  have hpn : p.head.Nodup := hL.1.2.1
  have hpl : p.head.length = x.query.head.length := hL.1.1
  -- the distance from `q` to a fitting core of the language is at most `|C ⊕ Q|`
  have hdist_le : ∀ Q, IsCoreEx (Q, x.query.head) →
      editDist x.query (cqOf x.query.head Q) ≤ (sd C Q).card := by
    intro Q hQ
    refine editDist_le ((mem_editDistValues_iff hC).mpr ⟨Q, 1, isCoreOf_self hQ, by simp [cqOf], ?_⟩)
    simp
  constructor
  · rintro ⟨-, -, hno⟩
    have hne := editDistValues_nonempty hqn hpn hpl
    obtain ⟨C₂, ρ, h₂, hρ, he⟩ := (mem_editDistValues_iff hC).mp (editDist_mem hne)
    refine ⟨C₂.image (Atom.rename ρ), ?_, ?_, ?_, ?_⟩
    · have := h₂.2.1.perm ρ; rwa [hρ] at this
    · obtain ⟨g, hg⟩ := h₂.2.2.2
      refine ⟨g ∘ ρ.symm, ?_, ?_⟩
      · have : x.query.head.map ρ.symm = p.head := by rw [← hρ, List.map_map]; simp
        simp only [CQ.canonical]
        rw [← List.map_map, this]; exact hg.1
      · intro α hα
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
        have : (β.rename ρ).rename (g ∘ ρ.symm) = β.rename g := by
          rw [Atom.rename_rename]; congr 1; funext v; simp
        rw [this]; exact hg.2 β hβ
    · obtain ⟨g, hg⟩ := h₂.2.2.1
      refine ⟨ρ ∘ g, ?_, ?_⟩
      · simp only [CQ.canonical] at hg ⊢
        rw [← List.map_map, hg.1, hρ]
      · intro α hα
        rw [← Atom.rename_rename]
        exact Finset.mem_image_of_mem _ (hg.2 α hα)
    · intro Q hQ hgood
      apply hno
      refine ⟨cqOf x.query.head Q, hgood.1, hgood.2.1, ?_⟩
      have := hdist_le Q hgood.2.2
      simp only [ProxLT, ProxLE]
      omega
  · rintro ⟨Q', hQ', h₁, h₂, hall⟩
    refine ⟨hL, hF, ?_⟩
    rintro ⟨p'', hL'', hF'', hlt⟩
    simp only [ProxLT, ProxLE] at hlt
    -- a value for `q'` bounded by `|C ⊕ Q'|`
    obtain ⟨C₂, hC₂⟩ := exists_core p
    have hle' : editDist x.query p ≤ (sd C Q').card := by
      obtain ⟨f₁, hf₁⟩ := hC₂.2.2.2.trans h₂
      obtain ⟨f₂, hf₂⟩ := h₁.trans hC₂.2.2.1
      obtain ⟨σ, hσh, hσC⟩ := core_iso_perm hC₂.2.1 hQ' hf₁ hf₂
      refine editDist_le ((mem_editDistValues_iff hC).mpr ⟨C₂, σ, hC₂, hσh, ?_⟩)
      rw [hσC]
    -- the competitor
    have hn'' : p''.head.Nodup := hL''.1.2.1
    have hl'' : p''.head.length = x.query.head.length := hL''.1.1
    obtain ⟨C₃, ρ, h₃, hρ, he⟩ := (mem_editDistValues_iff hC).mp
      (editDist_mem (editDistValues_nonempty hqn hn'' hl''))
    let Q := C₃.image (Atom.rename ρ)
    have hQcore : IsCoreEx (Q, x.query.head) := by
      have := h₃.2.1.perm ρ; rwa [hρ] at this
    have hhom₁ : HomTo p''.canonical (Q, x.query.head) := by
      obtain ⟨g, hg⟩ := h₃.2.2.1
      refine ⟨ρ ∘ g, ?_, ?_⟩
      · simp only [CQ.canonical] at hg ⊢
        rw [← List.map_map, hg.1, hρ]
      · intro α hα
        rw [← Atom.rename_rename]
        exact Finset.mem_image_of_mem _ (hg.2 α hα)
    have hhom₂ : HomTo (Q, x.query.head) p''.canonical := by
      obtain ⟨g, hg⟩ := h₃.2.2.2
      refine ⟨g ∘ ρ.symm, ?_, ?_⟩
      · have : x.query.head.map ρ.symm = p''.head := by rw [← hρ, List.map_map]; simp
        simp only [CQ.canonical]
        rw [← List.map_map, this]; exact hg.1
      · intro α hα
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
        have : (β.rename ρ).rename (g ∘ ρ.symm) = β.rename g := by
          rw [Atom.rename_rename]; congr 1; funext v; simp
        rw [this]; exact hg.2 β hβ
    have hlt' : (sd C Q).card < (sd C Q').card := by
      show (sd C (C₃.image (Atom.rename ρ))).card < _
      omega
    refine hall Q hlt' ⟨⟨⟨by simp [cqOf], hqn, ?_⟩, ?_⟩, ?_, hQcore⟩
    · -- safety
      intro v hv
      have hv' : v ∈ adom Q := by
        -- `v = ρ y` for an answer variable `y` of `p''`, which lies in the core `C₃`
        rw [← hρ] at hv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
        have := mem_adom_of_head h₃ hL''.1.2.2 hy
        rw [adom_image]; exact Finset.mem_image_of_mem _ this
      obtain ⟨α, hα, hvα⟩ := mem_adom.mp hv'
      exact ⟨α, by simpa [cqOf] using hα, hvα⟩
    · intro α hα
      have hα' : α ∈ Q := by simpa [cqOf] using hα
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα'
      have := hL''.2 β (by simpa [CQ.canonical] using h₃.1 hβ)
      simpa using this
    · refine fits_of_equiv (p := p'') ?_ ?_ hF'' <;> rw [cqOf_canonical]
      · exact hhom₁
      · exact hhom₂

end PF
