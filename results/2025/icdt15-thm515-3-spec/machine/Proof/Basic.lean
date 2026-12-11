import Problem

/-!
# Basic facts on homomorphisms, cores, containment and edit distance
-/

namespace Problem

open Finset

/-! ### Atoms and renamings -/

@[simp] lemma Atom.map_rel (h : ℕ → ℕ) (f : Atom) : (f.map h).rel = f.rel := rfl
@[simp] lemma Atom.map_args (h : ℕ → ℕ) (f : Atom) : (f.map h).args = f.args.map h := rfl

@[simp] lemma Atom.sig_map (h : ℕ → ℕ) (f : Atom) : (f.map h).sig = f.sig := by
  simp [Atom.sig, Atom.map]

lemma Atom.map_map (g h : ℕ → ℕ) (f : Atom) : (f.map h).map g = f.map (g ∘ h) := by
  simp [Atom.map, List.map_map]

@[simp] lemma Atom.map_id' (f : Atom) : f.map (fun x => x) = f := by
  cases f; simp [Atom.map]

lemma Atom.map_id (f : Atom) : f.map id = f := by
  cases f; simp [Atom.map]

lemma Atom.map_congr {g h : ℕ → ℕ} {f : Atom} (H : ∀ x ∈ f.args, g x = h x) :
    f.map g = f.map h := by
  cases f
  simp only [Atom.map, Atom.mk.injEq, true_and]
  exact List.map_congr_left H

lemma Atom.map_injective {h : ℕ → ℕ} (hh : Function.Injective h) :
    Function.Injective (Atom.map h) := by
  intro f g e
  cases f; cases g
  simp only [Atom.map, Atom.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  simp only [Atom.mk.injEq, true_and]
  exact List.map_injective_iff.mpr hh e

/-! ### Homomorphisms -/

lemma IsHom.comp {g h : ℕ → ℕ} {I J K : Finset Atom} {a b c : List ℕ}
    (hg : IsHom g J b K c) (hh : IsHom h I a J b) : IsHom (g ∘ h) I a K c := by
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [← Atom.map_map]; exact hg.1 _ (hh.1 f hf)
  · rw [← List.map_map, hh.2, hg.2]

lemma IsHom.id_of_subset {I J : Finset Atom} {a : List ℕ} (h : I ⊆ J) :
    IsHom id I a J a :=
  ⟨fun f hf => by rw [Atom.map_id]; exact h hf, by simp⟩

lemma IsHom.mono {h : ℕ → ℕ} {I I' J : Finset Atom} {a b : List ℕ}
    (hh : IsHom h I a J b) (hI : I' ⊆ I) : IsHom h I' a J b :=
  ⟨fun f hf => hh.1 f (hI hf), hh.2⟩

lemma IsHom.mono_right {h : ℕ → ℕ} {I J J' : Finset Atom} {a b : List ℕ}
    (hh : IsHom h I a J b) (hJ : J ⊆ J') : IsHom h I a J' b :=
  ⟨fun f hf => hJ (hh.1 f hf), hh.2⟩

lemma CQ.answers_iff (q : CQ) (I : Finset Atom) (a : List ℕ) :
    q.Answers I a ↔ ∃ h, IsHom h q.canonFacts q.head I a := by
  simp [CQ.Answers, IsHom, CQ.canonFacts]

lemma CQ.accepts_iff (q : CQ) (e : DataExample) :
    q.Accepts e ↔ ∃ h, IsHom h q.canonFacts q.head e.facts.toFinset e.tuple :=
  q.answers_iff _ _

/-- If there is a homomorphism from `q₂`'s canonical example to `q₁`'s, every answer of `q₁`
is an answer of `q₂`. -/
lemma CQ.answers_of_hom {q₁ q₂ : CQ} {g : ℕ → ℕ}
    (hg : IsHom g q₂.canonFacts q₂.head q₁.canonFacts q₁.head) {I : Finset Atom} {a : List ℕ}
    (h : q₁.Answers I a) : q₂.Answers I a := by
  rw [CQ.answers_iff] at h ⊢
  obtain ⟨h, hh⟩ := h
  exact ⟨h ∘ g, hh.comp hg⟩

/-- Chandra–Merlin. -/
lemma CQ.containedIn_iff (q₁ q₂ : CQ) :
    q₁.ContainedIn q₂ ↔ ∃ h, IsHom h q₂.canonFacts q₂.head q₁.canonFacts q₁.head := by
  constructor
  · intro H
    have := H q₁.canonFacts q₁.head ((q₁.answers_iff _ _).2 ⟨id, IsHom.id_of_subset le_rfl⟩)
    exact (q₂.answers_iff _ _).1 this
  · rintro ⟨g, hg⟩ I a h
    exact CQ.answers_of_hom hg h

/-! ### Active domain -/

lemma mem_adom {I : Finset Atom} {v : ℕ} : v ∈ adom I ↔ ∃ f ∈ I, v ∈ f.args := Iff.rfl

lemma adom_mono {I J : Finset Atom} (h : I ⊆ J) : adom I ⊆ adom J := by
  rintro v ⟨f, hf, hv⟩; exact ⟨f, h hf, hv⟩

lemma adom_image (h : ℕ → ℕ) (I : Finset Atom) : adom (I.image (Atom.map h)) = h '' adom I := by
  ext v
  simp only [adom, Set.mem_ofPred_eq, Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩
    simp only [Atom.map_args, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
  · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, by simp only [Atom.map_args, List.mem_map]; exact ⟨u, hu, rfl⟩⟩

/-! ### Cores -/

/-- Every finite instance has a core. -/
theorem exists_isCoreOf (I : Finset Atom) (a : List ℕ) : ∃ C, IsCoreOf C I a := by
  classical
  let S : Finset (Finset Atom) := I.powerset.filter (fun C => ∃ h, IsHom h I a C a)
  have hS : S.Nonempty := ⟨I, by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨le_rfl, id, IsHom.id_of_subset le_rfl⟩⟩
  obtain ⟨C, hC, hmin⟩ := S.exists_min_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCI, g, hg⟩ := hC
  refine ⟨C, hCI, ?_, ⟨g, hg⟩, ⟨id, IsHom.id_of_subset hCI⟩⟩
  intro h hh v hv
  by_contra hns
  push Not at hns
  -- the image of `C` under `h` is a strictly smaller retract
  let C' := C.image (Atom.map h)
  have hC'C : C' ⊆ C := by
    intro f hf
    simp only [C', Finset.mem_image] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact hh.1 f hf
  have hne : C' ≠ C := by
    intro e
    have : v ∈ adom C' := by rw [e]; exact hv
    rw [adom_image] at this
    obtain ⟨u, hu, huv⟩ := this
    exact hns u hu huv
  have hlt : C'.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hC'C, hne⟩)
  have hmem : C' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hC'C.trans hCI, h ∘ g, ?_⟩
    have hh' : IsHom h C a C' a :=
      ⟨fun f hf => Finset.mem_image_of_mem _ hf, hh.2⟩
    exact hh'.comp hg
  exact absurd (hmin C' hmem) (not_le.2 hlt)

/-- The safe answer variables occur in every core. -/
lemma IsCoreOf.mem_adom {C I : Finset Atom} {a : List ℕ} (hC : IsCoreOf C I a) {x : ℕ}
    (hx : x ∈ a) (hxI : x ∈ adom I) : x ∈ adom C := by
  obtain ⟨g, hg⟩ := hC.2.2.1
  obtain ⟨f, hf, hxf⟩ := hxI
  refine ⟨f.map g, hg.1 f hf, ?_⟩
  have hgx : g x = x := by
    have h2 := hg.2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := congrArg (fun l => l[i]?) h2
    simpa [hi] using this
  simp only [Atom.map_args, List.mem_map]
  exact ⟨x, hxf, hgx⟩

/-! ### Permutations extending finite injections -/

theorem exists_perm_extending (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) :
    ∃ ρ : Equiv.Perm ℕ, ∀ s ∈ S, ρ s = f s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a S haS ih =>
    obtain ⟨ρ, hρ⟩ := ih (hf.mono (by simp))
    refine ⟨Equiv.swap (f a) (ρ a) * ρ, ?_⟩
    intro s hs
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rcases Finset.mem_insert.1 hs with rfl | hs
    · simp
    · rw [hρ s hs]
      have h1 : f s ≠ f a := fun e =>
        (ne_of_mem_of_not_mem hs haS) (hf (by simp [hs]) (by simp) e)
      have h2 : f s ≠ ρ a := by
        rw [← hρ s hs]
        exact fun e => (ne_of_mem_of_not_mem hs haS) (ρ.injective e)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Two repetition-free lists of the same length are related by a permutation. -/
theorem exists_perm_map_eq {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hlen : l₂.length = l₁.length) : ∃ ρ : Equiv.Perm ℕ, l₂.map ρ = l₁ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact ⟨1, rfl⟩
    | cons _ _ => simp at hlen
  | cons y t₂ ih =>
    cases l₁ with
    | nil => simp at hlen
    | cons x t₁ =>
      simp only [List.nodup_cons] at h₁ h₂
      obtain ⟨σ, hσ⟩ := ih h₁.2 h₂.2 (by simpa using hlen)
      refine ⟨Equiv.swap x (σ y) * σ, ?_⟩
      simp only [List.map_cons, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
        List.cons.injEq, true_and]
      rw [← hσ]
      refine List.map_congr_left fun y' hy' => ?_
      simp only [Function.comp_apply]
      have h1 : σ y' ≠ x := by
        intro e; apply h₁.1; rw [← e, ← hσ]; exact List.mem_map_of_mem hy'
      have h2 : σ y' ≠ σ y := fun e => h₂.1 (σ.injective e ▸ hy')
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### Edit distance -/

lemma card_image_map_perm (ρ : Equiv.Perm ℕ) (C : Finset Atom) :
    (C.image (Atom.map ρ)).card = C.card :=
  Finset.card_image_of_injective _ (Atom.map_injective ρ.injective)

theorem editDistValues_nonempty {q₁ q₂ : CQ} (h₁ : q₁.head.Nodup) (h₂ : q₂.head.Nodup)
    (hlen : q₂.head.length = q₁.head.length) : (editDistValues q₁ q₂).Nonempty := by
  obtain ⟨C₁, hC₁⟩ := exists_isCoreOf q₁.canonFacts q₁.head
  obtain ⟨C₂, hC₂⟩ := exists_isCoreOf q₂.canonFacts q₂.head
  obtain ⟨ρ, hρ⟩ := exists_perm_map_eq h₁ h₂ hlen
  exact ⟨_, C₁, C₂, ρ, hC₁, hC₂, hρ, rfl⟩

theorem editDist_mem {q₁ q₂ : CQ} (h₁ : q₁.head.Nodup) (h₂ : q₂.head.Nodup)
    (hlen : q₂.head.length = q₁.head.length) : editDist q₁ q₂ ∈ editDistValues q₁ q₂ :=
  Nat.sInf_mem (editDistValues_nonempty h₁ h₂ hlen)

theorem editDist_le {q₁ q₂ : CQ} {n : ℕ} (h : n ∈ editDistValues q₁ q₂) : editDist q₁ q₂ ≤ n :=
  Nat.sInf_le h

end Problem
