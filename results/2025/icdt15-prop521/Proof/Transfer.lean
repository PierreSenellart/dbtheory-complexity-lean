import Proof.Concrete

/-!
# Transfer of the condition `C1`

`C1` is invariant under injective renamings of the variables and of the relation symbols,
and under a change of the domain of values, as long as both domains have room for the
variables.
-/

namespace Proof

section Transfer

variable {X R D : Type}

/-- The variables occurring in a body. -/
def bvars (body : Set (R × List X)) : Set X := {x | ∃ β ∈ body, x ∈ β.2}

/-- The variables whose values matter on the right side. -/
def rvars (body : Set (R × List X)) (head : List X) : Set X := bvars body ∪ {x | x ∈ head}

theorem map_congr_of {l : List X} {f g : X → D} {V : Set X} (hl : ∀ x ∈ l, x ∈ V)
    (h : ∀ x ∈ V, f x = g x) : l.map f = l.map g :=
  List.map_congr_left fun x hx => h x (hl x hx)

/-- `P1` only depends on the values of `h` on the right variables. -/
theorem p1_congr {bodyL bodyR : Set (R × List X)} {headL headR : List X} {k : ℕ}
    {h₁ h₂ : X → D} (h : ∀ x ∈ rvars bodyR headR, h₁ x = h₂ x) :
    P1 bodyL bodyR headL headR k h₁ ↔ P1 bodyL bodyR headL headR k h₂ := by
  have hb : ∀ β ∈ bodyR, β.2.map h₁ = β.2.map h₂ := fun β hβ =>
    map_congr_of (fun x hx => Or.inl ⟨β, hβ, hx⟩) h
  have hh : headR.map h₁ = headR.map h₂ := map_congr_of (fun x hx => Or.inr hx) h
  have himg : (fun β : R × List X => (β.1, β.2.map h₁)) '' bodyR =
      (fun β : R × List X => (β.1, β.2.map h₂)) '' bodyR :=
    Set.image_congr fun β hβ => by rw [hb β hβ]
  unfold P1
  rw [himg, hh]
  refine imp_congr Iff.rfl (exists_congr fun g => and_congr ?_ Iff.rfl)
  refine forall₂_congr fun α _ => ?_
  constructor
  · rintro ⟨β, hβ, h1, h2⟩
    exact ⟨β, hβ, h1, h2.trans (hb β hβ)⟩
  · rintro ⟨β, hβ, h1, h2⟩
    exact ⟨β, hβ, h1, h2.trans (hb β hβ).symm⟩

section Rename

variable {X' R' : Type} (ν : X → X') (μ : R → R')

/-- Renaming a body. -/
def renBody (body : Set (R × List X)) : Set (R' × List X') :=
  (fun α => (μ α.1, α.2.map ν)) '' body

/-- The relation symbols of a body. -/
def brels (body : Set (R × List X)) : Set R := Prod.fst '' body

theorem p1_rename [Nonempty D] {bodyL bodyR : Set (R × List X)} {headL headR : List X}
    {k : ℕ} (hν : Set.InjOn ν (rvars bodyL headL ∪ rvars bodyR headR))
    (hμ : Set.InjOn μ (brels bodyL ∪ brels bodyR)) (h' : X' → D) :
    P1 (renBody ν μ bodyL) (renBody ν μ bodyR) (headL.map ν) (headR.map ν) k h' ↔
      P1 bodyL bodyR headL headR k (h' ∘ ν) := by
  classical
  have himg : (fun β : R' × List X' => (β.1, β.2.map h')) '' renBody ν μ bodyR =
      (fun p : R × List D => (μ p.1, p.2)) ''
        ((fun β : R × List X => (β.1, β.2.map (h' ∘ ν))) '' bodyR) := by
    simp only [renBody, Set.image_image, List.map_map]
  have hcard : ((fun β : R' × List X' => (β.1, β.2.map h')) '' renBody ν μ bodyR).ncard =
      ((fun β : R × List X => (β.1, β.2.map (h' ∘ ν))) '' bodyR).ncard := by
    rw [himg]
    refine Set.InjOn.ncard_image ?_
    rintro ⟨r₁, l₁⟩ ⟨β₁, hβ₁, e₁⟩ ⟨r₂, l₂⟩ ⟨β₂, hβ₂, e₂⟩ heq
    simp only [Prod.mk.injEq] at e₁ e₂ heq ⊢
    refine ⟨?_, heq.2⟩
    rw [← e₁.1, ← e₂.1]
    rw [← e₁.1, ← e₂.1] at heq
    exact hμ (Or.inr ⟨β₁, hβ₁, rfl⟩) (Or.inr ⟨β₂, hβ₂, rfl⟩) heq.1
  unfold P1
  rw [hcard]
  refine imp_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨g', hg', hhead⟩
    refine ⟨g' ∘ ν, fun α hα => ?_, by simpa [List.map_map] using hhead⟩
    obtain ⟨_, ⟨β, hβ, rfl⟩, h1, h2⟩ := hg' _ ⟨α, hα, rfl⟩
    refine ⟨β, hβ, hμ (Or.inl ⟨α, hα, rfl⟩) (Or.inr ⟨β, hβ, rfl⟩) h1, ?_⟩
    simpa [List.map_map] using h2
  · rintro ⟨g, hg, hhead⟩
    let g' : X' → D := fun x' =>
      if hx : ∃ x ∈ rvars bodyL headL, ν x = x' then g (Classical.choose hx)
      else Classical.arbitrary D
    have hg'ν : ∀ x ∈ rvars bodyL headL, g' (ν x) = g x := by
      intro x hx
      have hex : ∃ y ∈ rvars bodyL headL, ν y = ν x := ⟨x, hx, rfl⟩
      simp only [g', dite_eq_left hex]
      have hs := Classical.choose_spec hex
      rw [hν (Or.inl hs.1) (Or.inl hx) hs.2]
    refine ⟨g', ?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      obtain ⟨β, hβ, h1, h2⟩ := hg α hα
      refine ⟨_, ⟨β, hβ, rfl⟩, by simp [h1], ?_⟩
      simp only [List.map_map]
      rw [← h2]
      exact map_congr_of (V := rvars bodyL headL) (fun x hx => Or.inl ⟨α, hα, hx⟩)
        (fun x hx => hg'ν x hx)
    · simp only [List.map_map]
      rw [← hhead]
      exact map_congr_of (V := rvars bodyL headL) (fun x hx => Or.inr hx)
        (fun x hx => hg'ν x hx)

theorem c1_rename [Nonempty D] {bodyL bodyR : Set (R × List X)} {headL headR : List X}
    {k : ℕ} (hν : Set.InjOn ν (rvars bodyL headL ∪ rvars bodyR headR))
    (hμ : Set.InjOn μ (brels bodyL ∪ brels bodyR)) :
    C1 D (renBody ν μ bodyL) (renBody ν μ bodyR) (headL.map ν) (headR.map ν) k ↔
      C1 D bodyL bodyR headL headR k := by
  classical
  constructor
  · intro H h
    let h' : X' → D := fun x' =>
      if hx : ∃ x ∈ rvars bodyR headR, ν x = x' then h (Classical.choose hx)
      else Classical.arbitrary D
    have hh' : ∀ x ∈ rvars bodyR headR, (h' ∘ ν) x = h x := by
      intro x hx
      have hex : ∃ y ∈ rvars bodyR headR, ν y = ν x := ⟨x, hx, rfl⟩
      simp only [Function.comp, h', dite_eq_left hex]
      have hs := Classical.choose_spec hex
      rw [hν (Or.inr hs.1) (Or.inr hx) hs.2]
    exact (p1_congr hh').1 ((p1_rename ν μ hν hμ h').1 (H h'))
  · intro H h'
    exact (p1_rename ν μ hν hμ h').2 (H (h' ∘ ν))

end Rename

section Values

variable {D' : Type}

theorem map_injOn_eq {e : D → D'} {T : Set D} (he : Set.InjOn e T) :
    ∀ {l₁ l₂ : List D}, (∀ x ∈ l₁, x ∈ T) → (∀ x ∈ l₂, x ∈ T) → l₁.map e = l₂.map e →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [he (h₁ a (by simp)) (h₂ b (by simp)) h.1,
      map_injOn_eq he (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) h.2]

/-- Safety of a query: its head variables occur in its body. -/
def SafeA (body : Set (R × List X)) (head : List X) : Prop := ∀ x ∈ head, x ∈ bvars body

theorem p1_values [Nonempty D] {bodyL bodyR : Set (R × List X)} {headL headR : List X}
    {k : ℕ} (hsafe : SafeA bodyL headL) {e : D → D'} {h : X → D}
    (he : Set.InjOn e (h '' rvars bodyR headR)) :
    P1 bodyL bodyR headL headR k h ↔ P1 bodyL bodyR headL headR k (e ∘ h) := by
  classical
  let T := h '' rvars bodyR headR
  have himg : (fun β : R × List X => (β.1, β.2.map (e ∘ h))) '' bodyR =
      (fun p : R × List D => (p.1, p.2.map e)) ''
        ((fun β : R × List X => (β.1, β.2.map h)) '' bodyR) := by
    simp only [Set.image_image, List.map_map]
  have hcard : ((fun β : R × List X => (β.1, β.2.map (e ∘ h))) '' bodyR).ncard =
      ((fun β : R × List X => (β.1, β.2.map h)) '' bodyR).ncard := by
    rw [himg]
    refine Set.InjOn.ncard_image ?_
    rintro ⟨r₁, l₁⟩ ⟨β₁, hβ₁, e₁⟩ ⟨r₂, l₂⟩ ⟨β₂, hβ₂, e₂⟩ heq
    simp only [Prod.mk.injEq] at e₁ e₂ heq ⊢
    refine ⟨heq.1, ?_⟩
    rw [← e₁.2, ← e₂.2] at heq ⊢
    refine map_injOn_eq he ?_ ?_ heq.2
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, Or.inl ⟨β₁, hβ₁, hy⟩, rfl⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, Or.inl ⟨β₂, hβ₂, hy⟩, rfl⟩
  unfold P1
  rw [hcard]
  refine imp_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨g, hg, hhead⟩
    refine ⟨e ∘ g, fun α hα => ?_, ?_⟩
    · obtain ⟨β, hβ, h1, h2⟩ := hg α hα
      refine ⟨β, hβ, h1, ?_⟩
      rw [← List.map_map, h2, List.map_map]
    · rw [← List.map_map, hhead, List.map_map]
  · rintro ⟨g', hg', hhead⟩
    -- the values of `g'` on the left body variables lie in `e '' T`
    have hval : ∀ x ∈ bvars bodyL, ∃ y ∈ T, e y = g' x := by
      rintro x ⟨α, hα, hx⟩
      obtain ⟨β, hβ, -, h2⟩ := hg' α hα
      have : g' x ∈ β.2.map (e ∘ h) := h2 ▸ List.mem_map_of_mem hx
      obtain ⟨z, hz, hzx⟩ := List.mem_map.1 this
      exact ⟨h z, ⟨z, Or.inl ⟨β, hβ, hz⟩, rfl⟩, hzx⟩
    let g : X → D := fun x =>
      if hx : ∃ y ∈ T, e y = g' x then Classical.choose hx else Classical.arbitrary D
    have hgT : ∀ x ∈ bvars bodyL, g x ∈ T ∧ e (g x) = g' x := by
      intro x hx
      have hex := hval x hx
      simp only [g, dite_eq_left hex]
      exact Classical.choose_spec hex
    have hlist : ∀ (l : List X) (l' : List X), (∀ x ∈ l, x ∈ bvars bodyL) →
        (∀ x ∈ l', x ∈ rvars bodyR headR) → l.map g' = l'.map (e ∘ h) →
        l.map g = l'.map h := by
      intro l l' hl hl' heq
      refine map_injOn_eq he ?_ ?_ ?_
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hgT y (hl y hy)).1
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨y, hl' y hy, rfl⟩
      · rw [List.map_map, List.map_map, ← heq]
        exact List.map_congr_left fun x hx => (hgT x (hl x hx)).2
    refine ⟨g, fun α hα => ?_, ?_⟩
    · obtain ⟨β, hβ, h1, h2⟩ := hg' α hα
      exact ⟨β, hβ, h1, hlist _ _ (fun x hx => ⟨α, hα, hx⟩)
        (fun x hx => Or.inl ⟨β, hβ, hx⟩) h2⟩
    · exact hlist _ _ hsafe (fun x hx => Or.inr hx) hhead

/-- `C1` for values in `D` implies `C1` for values in `D'`, provided the right variables
inject into `D`. -/
theorem c1_values [Nonempty D] [Nonempty D'] {bodyL bodyR : Set (R × List X)}
    {headL headR : List X} {k : ℕ} (hsafe : SafeA bodyL headL) (φ : X → D)
    (hφ : Set.InjOn φ (rvars bodyR headR)) (H : C1 D bodyL bodyR headL headR k) :
    C1 D' bodyL bodyR headL headR k := by
  classical
  intro h'
  let V := rvars bodyR headR
  let rep : X → X := fun x => if hx : ∃ y ∈ V, h' y = h' x then Classical.choose hx else x
  have hrep : ∀ x ∈ V, rep x ∈ V ∧ h' (rep x) = h' x := by
    intro x hx
    have hex : ∃ y ∈ V, h' y = h' x := ⟨x, hx, rfl⟩
    simp only [rep, dite_eq_left hex]
    exact Classical.choose_spec hex
  have hrep_eq : ∀ x ∈ V, ∀ x' ∈ V, h' x = h' x' → rep x = rep x' := by
    intro x _ x' hx' heq
    have hex : ∃ y ∈ V, h' y = h' x' := ⟨x', hx', rfl⟩
    simp only [rep, heq, dite_eq_left hex]
  let h : X → D := fun x => φ (rep x)
  let e : D → D' := fun d =>
    if hd : ∃ y ∈ V, φ y = d then h' (Classical.choose hd) else Classical.arbitrary D'
  have he : ∀ x ∈ V, e (h x) = h' x := by
    intro x hx
    have hex : ∃ y ∈ V, φ y = φ (rep x) := ⟨rep x, (hrep x hx).1, rfl⟩
    simp only [e, h, dite_eq_left hex]
    have hs := Classical.choose_spec hex
    rw [hφ hs.1 (hrep x hx).1 hs.2]
    exact (hrep x hx).2
  have hinj : Set.InjOn e (h '' V) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [he x₁ hx₁, he x₂ hx₂] at heq
    simp only [h]
    rw [hrep_eq x₁ hx₁ x₂ hx₂ heq]
  have := (p1_values hsafe hinj).1 (H h)
  exact (p1_congr fun x hx => he x hx).1 this

end Values

end Transfer

end Proof
