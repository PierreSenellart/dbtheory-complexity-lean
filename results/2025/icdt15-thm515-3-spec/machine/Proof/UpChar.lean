import Proof.UpBound

/-!
# The `∃∀` characterization of the yes-instances
-/

namespace Up

open Problem Turing.MultiTapeTM Spec

def CoreOfL (C I : List Atom) (a : List ℕ) : Prop :=
  (∀ f ∈ C, f ∈ I) ∧ IsCore C.toFinset a ∧ ∃ h, IsHom h I.toFinset a C.toFinset a

lemma coreOfL_iff {C I : List Atom} {a : List ℕ} :
    CoreOfL C I a ↔ IsCoreOf C.toFinset I.toFinset a := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsub : C.toFinset ⊆ I.toFinset := fun f hf => by
      simp only [List.mem_toFinset] at hf ⊢; exact h1 f hf
    exact ⟨hsub, h2, h3, ⟨id, IsHom.id_of_subset hsub⟩⟩
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨fun f hf => by simpa using h1 (by simpa using hf), h2, h3⟩

abbrev W1 := List Atom × List Atom × List (ℕ × ℕ)
abbrev encW1 : W1 ↪ List Bool :=
  encPair (encList encAtom) (encPair (encList encAtom) (encList (encPair encNat encNat)))
abbrev W2 := List Atom × List Atom
abbrev encW2 : W2 ↪ List Bool := encPair (encList encAtom) (encList encAtom)

def N1 (x : Instance) : ℕ := 1000 * ((enc x).length + 1) ^ 5
def N2 (x : Instance) : ℕ := 1000 * ((enc x).length + 1) ^ 5

def Good1 (x : Instance) (w : W1) : Prop :=
  w.1.Nodup ∧ w.2.1.Nodup ∧ CoreOfL w.1 x.query.body x.query.head ∧
    CoreOfL w.2.1 x.candidate.body x.candidate.head ∧
    validRen w.2.2 w.2.1 x.candidate.head x.query.head = true

def Good2 (x : Instance) (w : W1) (u : W2) : Prop :=
  u.1.Nodup → u.2.Nodup → SpecCandidate x.query x.pos x.neg ⟨x.query.head, u.2⟩ →
    CoreOfL u.1 x.query.body x.query.head → IsCore u.2.toFinset x.query.head →
    valL w.1 w.2.1 w.2.2 ≤ sdCard u.1 u.2

/-! ### Realizing edit distances by normalized renamings -/

/-- The fixed variables of the query. -/
def Fq (q : CQ) : Finset ℕ := fvars q.canonFacts ∪ q.head.toFinset

theorem realize (q r : CQ) {n : ℕ} (hn : n ∈ editDistValues q r) :
    ∃ (C₁ C₂ : Finset Atom) (σ : Equiv.Perm ℕ), IsCoreOf C₁ q.canonFacts q.head ∧
      IsCoreOf C₂ r.canonFacts r.head ∧ r.head.map σ = q.head ∧
      n = (symmDiffAtoms C₁ (C₂.image (Atom.map σ))).card ∧
      ∀ v ∈ fvars C₂ ∪ r.head.toFinset, σ v ∈ Fq q ∨
        ((Fq q).sup id < σ v ∧ σ v ≤ (Fq q).sup id + (fvars C₂ ∪ r.head.toFinset).card) := by
  classical
  obtain ⟨C₁, C₂, ρ, h₁, h₂, hρ, rfl⟩ := hn
  obtain ⟨τ, hτF, hτS⟩ := normalize (Fq q) ((fvars C₂ ∪ r.head.toFinset).image ρ)
  refine ⟨C₁, C₂, ρ.trans τ, h₁, h₂, ?_, ?_, ?_⟩
  · rw [← hρ]
    refine List.map_congr_left fun v hv => ?_
    simp only [Equiv.trans_apply]
    have : ρ v ∈ q.head := by rw [← hρ]; exact List.mem_map_of_mem hv
    exact hτF _ (Finset.mem_union_right _ (by simpa using this))
  · have hC₁ : C₁.image (Atom.map τ) = C₁ := by
      apply image_map_eq_self
      intro f hf v hv
      exact hτF v (Finset.mem_union_left _ (mem_fvars.2 ⟨f, h₁.1 hf, hv⟩))
    rw [← card_symmDiffAtoms_image τ, hC₁, image_image_map]
    rfl
  · intro v hv
    have := hτS (ρ v) (Finset.mem_image_of_mem _ hv)
    simp only [Equiv.trans_apply]
    rcases this with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, h2.trans (by
        have := Finset.card_image_le (s := fvars C₂ ∪ r.head.toFinset) (f := ρ)
        omega)⟩

/-! ### Transfer of a competitor to its renamed core -/

lemma head_mem_adom_of_safe {r : CQ} (hs : r.Safe) {y : ℕ} (hy : y ∈ r.head) :
    y ∈ adom r.canonFacts := by
  obtain ⟨f, hf, hyf⟩ := hs y hy
  exact ⟨f, by simpa [CQ.canonFacts] using hf, hyf⟩

theorem spec_transfer {q r : CQ} {pos neg : List DataExample} (hq : q.HeadNodup)
    (hr : SpecCandidate q pos neg r) {C : Finset Atom} (hC : IsCoreOf C r.canonFacts r.head)
    {σ : Equiv.Perm ℕ} (hσ : r.head.map σ = q.head) :
    SpecCandidate q pos neg ⟨q.head, (C.image (Atom.map σ)).toList⟩ := by
  classical
  obtain ⟨⟨hlen, hnd, hsafe, hsig⟩, ⟨hpos, hneg⟩, hcont⟩ := hr
  set r' : CQ := ⟨q.head, (C.image (Atom.map σ)).toList⟩
  have hcanon : r'.canonFacts = C.image (Atom.map σ) := by simp [r', CQ.canonFacts]
  -- homomorphisms both ways
  obtain ⟨g, hg⟩ := hC.2.2.1
  have h1 : IsHom (σ ∘ g) r.canonFacts r.head r'.canonFacts r'.head := by
    rw [hcanon]
    have hσC : IsHom σ C r.head (C.image (Atom.map σ)) q.head :=
      ⟨fun f hf => Finset.mem_image_of_mem _ hf, hσ⟩
    exact hσC.comp hg
  have h2 : IsHom σ.symm r'.canonFacts r'.head r.canonFacts r.head := by
    rw [hcanon]
    refine ⟨fun f hf => ?_, ?_⟩
    · obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hf
      rw [map_symm_map]; exact hC.1 hf'
    · show q.head.map σ.symm = r.head
      rw [← hσ, List.map_map]
      simp
  have hans : ∀ I a, r'.Answers I a ↔ r.Answers I a :=
    fun I a => ⟨fun h => CQ.answers_of_hom h1 h, fun h => CQ.answers_of_hom h2 h⟩
  refine ⟨⟨by simpa [r'] using hlen.symm ▸ rfl, hq, ?_, ?_⟩, ⟨fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · intro x hx
    rw [← hσ] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨f, hf, hyf⟩ := hC.mem_adom hy (head_mem_adom_of_safe hsafe hy)
    exact ⟨f.map σ, by simpa [r'] using Finset.mem_image_of_mem _ hf,
      by simp only [Atom.map_args]; exact List.mem_map_of_mem hyf⟩
  · intro f hf
    simp only [r', Finset.mem_toList, Finset.mem_image] at hf
    obtain ⟨f', hf', rfl⟩ := hf
    rw [Atom.sig_map]
    exact hsig f' (by simpa [CQ.canonFacts] using hC.1 hf')
  · exact (hans _ _).2 (hpos e he)
  · exact fun h => hneg e he ((hans _ _).1 h)
  · intro I a h
    exact hcont I a ((hans I a).1 h)

/-! ### Edit distance values from list certificates -/

lemma mapL_injOn {π : List (ℕ × ℕ)} {C : List Atom}
    (hinj : Set.InjOn (lk π) {v | v ∈ varsL C}) : Set.InjOn (mapL π) {f | f ∈ C} := by
  intro f hf g hg e
  obtain ⟨fr, fa⟩ := f
  obtain ⟨gr, ga⟩ := g
  simp only [mapL, Atom.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  simp only [Atom.mk.injEq, true_and]
  exact List.ext_getElem (by simpa using congrArg List.length e) fun i hi hi' => by
    have := congrArg (fun l => l[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some, Option.some.injEq] at this
    exact hinj (mem_varsL.2 ⟨_, hf, List.getElem_mem hi⟩) (mem_varsL.2 ⟨_, hg, List.getElem_mem hi'⟩)
      this

end Up
