import Problem

/-!
# Basic semantic facts about queries with negation

Freezing, soundness of the homomorphism test, a reformulation of `InCQ1HT`, and the
"one chase step suffices" closure property `Closed1`, which implies membership in `CQ¹¬_HT`
(the soundness half of Corollary 24 of the paper).
-/

namespace Problem

/-- Freezing: a variable `v` becomes the labelled null `v`. -/
def frz : ℕ → GroundTerm := GroundTerm.null

/-- Unfreezing a ground term back into a query term. -/
def unfrz : GroundTerm → Term
  | .const c => .const c
  | .null n => .var n

theorem Term.ground_subst (h : ℕ → Term) (σ : ℕ → GroundTerm) (t : Term) :
    (t.subst h).ground σ = t.ground (fun v => (h v).ground σ) := by
  cases t <;> rfl

theorem Atom.ground_subst (h : ℕ → Term) (σ : ℕ → GroundTerm) (a : Atom) :
    (a.subst h).ground σ = a.ground (fun v => (h v).ground σ) := by
  simp only [Atom.subst, Atom.ground, List.map_map, GroundAtom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  simp [Term.ground_subst]

theorem Term.ground_frz_injective : Function.Injective (Term.ground frz) := by
  intro s t h
  cases s <;> cases t <;> simp_all [Term.ground, frz]

theorem Atom.ground_frz_injective : Function.Injective (Atom.ground frz) := by
  intro a b h
  simp only [Atom.ground, GroundAtom.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases a; cases b
  simp only [Atom.mk.injEq]
  exact ⟨h1, List.map_injective_iff.mpr Term.ground_frz_injective h2⟩

theorem ground_unfrz (g : GroundTerm) : (unfrz g).ground frz = g := by
  cases g <;> rfl

theorem Atom.subst_unfrz_ground (σ : ℕ → GroundTerm) (a : Atom) :
    (a.subst (fun v => unfrz (σ v))).ground frz = a.ground σ := by
  rw [Atom.ground_subst]
  simp [ground_unfrz]

theorem Atom.subst_pred (σ : ℕ → Term) (a : Atom) : (a.subst σ).pred = a.pred := rfl

theorem Atom.subst_length (σ : ℕ → Term) (a : Atom) :
    (a.subst σ).args.length = a.args.length := by simp [Atom.subst]

theorem Atom.ground_pred (σ : ℕ → GroundTerm) (a : Atom) : (a.ground σ).pred = a.pred := rfl

theorem Atom.ground_length (σ : ℕ → GroundTerm) (a : Atom) :
    (a.ground σ).args.length = a.args.length := by simp [Atom.ground]

/-- A query is contradictory if some atom occurs both positively and negatively. -/
def Query.Contra (q : Query) : Prop := ∃ a ∈ q.pos, a ∈ q.neg

theorem hom_contradiction_iff (q₁ : Query) :
    (∃ p n : ℕ, Hom (contradictionQuery p n) q₁) ↔ q₁.Contra := by
  constructor
  · rintro ⟨p, n, σ, hp, hn⟩
    exact ⟨_, hp _ (Finset.mem_singleton_self _), hn _ (Finset.mem_singleton_self _)⟩
  · rintro ⟨c, hcp, hcn⟩
    refine ⟨c.pred, c.args.length, fun i => c.args.getD i (.var 0), ?_, ?_⟩ <;>
    · have hc : (⟨c.pred, (List.range c.args.length).map Term.var⟩ : Atom).subst
          (fun i => c.args.getD i (.var 0)) = c := by
        obtain ⟨p, args⟩ := c
        simp only [Atom.subst, List.map_map, Atom.mk.injEq, true_and]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [Term.subst, List.getElem?_eq_getElem h2]
      intro a ha
      simp only [contradictionQuery, Finset.mem_singleton] at ha
      subst ha
      rw [hc]
      assumption

theorem contained_of_hom {q₁ q₂ : Query} (h : Hom q₂ q₁) : Contained q₁ q₂ := by
  obtain ⟨h, hp, hn⟩ := h
  rintro D ⟨σ, hσp, hσn⟩
  refine ⟨fun v => (h v).ground σ, fun a ha => ?_, fun b hb => ?_⟩
  · rw [← Atom.ground_subst]; exact hσp _ (hp a ha)
  · rw [← Atom.ground_subst]; exact hσn _ (hn b hb)

theorem contained_of_contra {q₁ q₂ : Query} (h : q₁.Contra) : Contained q₁ q₂ := by
  obtain ⟨a, hp, hn⟩ := h
  rintro D ⟨σ, hσp, hσn⟩
  exact absurd (hσp a hp) (hσn a hn)

/-- `CQ¹¬_HT` membership, with the always-true direction removed. -/
theorem inCQ1HT_iff (q₂ : Query) :
    q₂.InCQ1HT ↔ q₂.InCQ1 ∧ ∀ q₁ : Query, q₁.InCQ1 → Contained q₁ q₂ → q₁.Contra ∨ Hom q₂ q₁ := by
  unfold Query.InCQ1HT
  refine and_congr_right fun _ => forall_congr' fun q₁ => imp_congr_right fun _ => ?_
  rw [hom_contradiction_iff]
  constructor
  · intro h hc
    rcases h.mp hc with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro h
    refine ⟨fun hc => (h hc).symm, fun h' => ?_⟩
    rcases h' with h' | h'
    · exact contained_of_hom h'
    · exact contained_of_contra h'

/-! ### Freezing a query -/

/-- The frozen positive part of a query. -/
def Query.freeze (q : Query) : Database := q.pos.image (Atom.ground frz)

theorem Query.trueIn_freeze {q : Query} (hq : ¬q.Contra) : q.TrueIn q.freeze := by
  refine ⟨frz, fun a ha => Finset.mem_image_of_mem _ ha, fun b hb hmem => hq ?_⟩
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hmem
  exact ⟨b, Atom.ground_frz_injective he ▸ ha, hb⟩

theorem mem_freeze_of_ground {q : Query} {σ : ℕ → GroundTerm} {a : Atom}
    (h : a.ground σ ∈ q.freeze) : a.subst (fun v => unfrz (σ v)) ∈ q.pos := by
  obtain ⟨a', ha', he⟩ := Finset.mem_image.mp h
  rw [← Atom.subst_unfrz_ground σ a] at he
  have := Atom.ground_frz_injective he
  rw [← this]; exact ha'

/-- A query without negated atoms is in `CQ¹¬_HT` (the classical homomorphism theorem). -/
theorem inCQ1HT_of_neg_empty {q : Query} (hq : q.InCQ1) (hn : q.neg = ∅) : q.InCQ1HT := by
  rw [inCQ1HT_iff]
  refine ⟨hq, fun q₁ _ hc => ?_⟩
  by_cases hcon : q₁.Contra
  · exact Or.inl hcon
  right
  obtain ⟨σ, hp, -⟩ := hc _ (Query.trueIn_freeze hcon)
  refine ⟨fun v => unfrz (σ v), fun a ha => mem_freeze_of_ground (hp a ha), ?_⟩
  simp [hn]

/-! ### One chase step -/

/-- `g` is in the result of one chase step of the tgd `pos → b` applied to `F`. -/
def Derived (q : Query) (b : Atom) (F : Database) (g : GroundAtom) : Prop :=
  g ∈ F ∨ ∃ σ : ℕ → GroundTerm, (∀ a ∈ q.pos, a.ground σ ∈ F) ∧ b.ground σ = g

/-- The tgd `pos → b` is closed after one chase step, on every database. -/
def Closed1 (q : Query) (b : Atom) : Prop :=
  ∀ (F : Database) (τ : ℕ → GroundTerm),
    (∀ a ∈ q.pos, Derived q b F (a.ground τ)) → Derived q b F (b.ground τ)

/-- The ground terms of a database. -/
def Database.terms (F : Database) : Set GroundTerm := {g | ∃ a ∈ F, g ∈ a.args}

theorem Database.terms_finite (F : Database) : F.terms.Finite := by
  have : F.terms = ⋃ a ∈ F, {g | g ∈ a.args} := by
    ext g; simp [Database.terms]
  rw [this]
  exact Set.Finite.biUnion F.finite_toSet fun a _ => (a.args.finite_toSet)

theorem lists_finite (S : Set GroundTerm) (hS : S.Finite) (n : ℕ) :
    {l : List GroundTerm | l.length = n ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  have : Finite S := hS.to_subtype
  refine (Set.finite_range (fun f : Fin n → S => List.ofFn fun i => (f i).1)).subset ?_
  rintro l ⟨hl, hS⟩
  refine ⟨fun i => ⟨l[i.1], hS _ (List.getElem_mem _)⟩, ?_⟩
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp

theorem derived_finite {q : Query} (hs : q.Safe) {b : Atom} (hb : b ∈ q.neg) (F : Database) :
    {g | Derived q b F g}.Finite := by
  let S : Set GroundTerm := F.terms ∪ {g | ∃ c, Term.const c ∈ b.args ∧ g = .const c}
  have hS : S.Finite := by
    refine (Database.terms_finite F).union ?_
    refine (b.args.finite_toSet.image (Term.ground frz)).subset ?_
    rintro g ⟨c, hc, rfl⟩
    exact ⟨_, hc, rfl⟩
  have hT : {g : GroundAtom | ∃ σ : ℕ → GroundTerm, (∀ a ∈ q.pos, a.ground σ ∈ F) ∧
      b.ground σ = g}.Finite := by
    refine ((lists_finite S hS b.args.length).image (fun l => (⟨b.pred, l⟩ : GroundAtom))).subset ?_
    rintro g ⟨σ, hσ, rfl⟩
    refine ⟨(b.ground σ).args, ⟨by simp [Atom.ground], ?_⟩, rfl⟩
    intro x hx
    simp only [Atom.ground, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    cases t with
    | const c => exact Or.inr ⟨c, ht, rfl⟩
    | var v =>
      left
      obtain ⟨a, ha, hva⟩ := hs b hb v ht
      exact ⟨a.ground σ, hσ a ha, by simp only [Atom.ground]; exact List.mem_map_of_mem hva⟩
  refine (F.finite_toSet.union hT).subset ?_
  rintro g (hg | hg)
  · exact Or.inl hg
  · exact Or.inr hg

/-- Closure after one chase step implies membership in `CQ¹¬_HT` (soundness half of
Corollary 24, via the chase of the freeze of `q₁`). -/
theorem inCQ1HT_of_closed1 {q : Query} (hq : q.InCQ1) {b : Atom} (hb : q.neg = {b})
    (hc : Closed1 q b) : q.InCQ1HT := by
  rw [inCQ1HT_iff]
  refine ⟨hq, fun q₁ hq₁ hcont => ?_⟩
  by_cases hcon : q₁.Contra
  · exact Or.inl hcon
  right
  by_contra hhom
  have hbm : b ∈ q.neg := by rw [hb]; exact Finset.mem_singleton_self b
  let F := q₁.freeze
  let D : Database := (derived_finite hq.1 hbm F).toFinset
  have hD : ∀ g, g ∈ D ↔ Derived q b F g := fun g => Set.Finite.mem_toFinset _
  have hq₁D : q₁.TrueIn D := by
    refine ⟨frz, fun a ha => (hD _).mpr (Or.inl (Finset.mem_image_of_mem _ ha)),
      fun b₁ hb₁ hmem => ?_⟩
    rcases (hD _).mp hmem with h | ⟨σ, hσ, he⟩
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
      exact hcon ⟨b₁, Atom.ground_frz_injective he ▸ ha, hb₁⟩
    · apply hhom
      refine ⟨fun v => unfrz (σ v), fun a ha => mem_freeze_of_ground (hσ a ha), ?_⟩
      intro b' hb'
      rw [hb, Finset.mem_singleton] at hb'
      rw [hb']
      rw [Atom.ground_frz_injective ((Atom.subst_unfrz_ground σ b).trans he)]
      exact hb₁
  obtain ⟨τ, hτp, hτn⟩ := hcont D hq₁D
  exact hτn b hbm ((hD _).mpr (hc F τ fun a ha => (hD _).mp (hτp a ha)))

end Problem
