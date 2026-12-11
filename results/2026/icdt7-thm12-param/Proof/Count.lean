import Proof.Interp

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {n : ℕ}

/-- A singleton row (`zero j` or `target`) at the minimum `a`. -/
def sing (t : Tg n) (ht : t ≠ .edge ∧ t ≠ .col) (a : A) (ha : ∀ z, a ≤ z) : B n A :=
  ⟨(t, ![a, a]), by
    cases t with
    | zero j => exact realize_minDomF.mpr ⟨rfl, ha⟩
    | target => exact realize_minDomF.mpr ⟨rfl, ha⟩
    | edge => exact absurd rfl ht.1
    | col => exact absurd rfl ht.2⟩

/-- The column of a vertex. -/
def colOf (x : A) : B n A := ⟨(.col, ![x, x]), by simp [interp]⟩

theorem colOf_col (x : A) : RMCol (colOf (n := n) x) := (rmCol_iff _).mpr rfl

theorem eq_colOf {c : B n A} (h : c.1.1 = .col) : c = colOf (c.1.2 0) :=
  B_ext h rfl (dom_col h).symm

theorem isTarget_unique {t t' : B n A} (h : IsTarget t) (h' : IsTarget t') : t = t' := by
  rcases h.2 t' h'.1 with e | e
  · exact e.symm
  rcases h'.2 t h.1 with e' | e'
  · exact e'
  rw [rmRowLt_iff_key] at e e'
  exact absurd (e.2.2.trans e'.2.2) (lt_irrefl _)

theorem isTarget_sing (a : A) (ha : ∀ z, a ≤ z) :
    IsTarget (sing (n := n) .target (by simp) a ha) := by
  refine ⟨(rmUpto_iff _).mpr rfl, fun p hp => ?_⟩
  rw [rmUpto_iff] at hp
  by_cases h : p.1.1 = .target
  · left
    apply key_inj hp rfl
    have := dom_min hp (by rw [h]; simp)
    simp only [key, sing, h, toLex_inj, Prod.mk.injEq, true_and]
    refine ⟨le_antisymm (this.2 a) (ha _), ?_⟩
    rw [← this.1]
    exact le_antisymm (this.2 a) (ha _)
  · right
    rw [rmRowLt_iff_key]
    refine ⟨hp, rfl, ?_⟩
    simp only [key, sing, Prod.Lex.toLex_lt_toLex]
    left
    cases hp' : p.1.1 <;> simp_all [Tg.rank, Tg.isRow]


theorem finite_B [Finite A] : Finite (B n A) := (interp n).mapRel_finite A

theorem not_wOne_of_not_edge (u : Weights (B n A)) {p : B n A} (h : p.1.1 ≠ .edge)
    (c : Cols (B n A)) : ¬WOne u p c := fun hw => h ((rmOne_iff _ _).mp hw.1).1

/-- A minimal column carrying a `1` of a row. -/
theorem exists_min_col [Finite A] (u : Weights (B n A)) (p : B n A) (h : ∃ c, WOne u p c) :
    ∃ c, WOne u p c ∧ ∀ c' : Cols (B n A), RMColLt c'.1 c.1 → ¬WOne u p c' := by
  classical
  have := finite_B (n := n) (A := A)
  have : Fintype (Cols (B n A)) := Fintype.ofFinite _
  obtain ⟨c0, hc0⟩ := h
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun c => WOne u p c)
    (fun c : Cols (B n A) => c.1.1.2 0) ⟨c0, by simpa using hc0⟩
  refine ⟨c, by simpa using hc, fun c' hlt hw => ?_⟩
  have := hmin c' (by simpa using hw)
  rw [rmColLt_iff] at hlt
  exact absurd (lt_of_lt_of_le hlt.2.2 this) (lt_irrefl _)

theorem precedes_zero [Finite A] (r : Problem.RankingFunction) (u : Weights (B n A))
    (p t : B n A) (ht : ∀ c, ¬WOne u t c) :
    Precedes r u p t ↔ (∀ c, ¬WOne u p c) ∧ RMRowLt p t := by
  have hnot : ∀ a, (∀ c, ¬WOne u a c) → ∀ b, ¬StrictlyBefore r u b a := by
    intro a ha b
    cases r with
    | maxAsc => exact fun h => (h.2.elim fun c hc => ha c hc)
    | sum =>
      intro h
      simp only [StrictlyBefore] at h
      have : Nat.card {c // WOne u a c} = 0 := by
        rw [Nat.card_eq_zero]; left; exact ⟨fun c => ha c.1 c.2⟩
      omega
    | lex => exact fun ⟨c, _, hc, _⟩ => ha c hc
  by_cases hp : ∀ c, ¬WOne u p c
  · rw [and_iff_right hp, Precedes]
    constructor
    · rintro (h | ⟨-, -, h⟩)
      · exact absurd h (hnot t ht p)
      · exact h
    · intro h
      exact Or.inr ⟨hnot t ht p, hnot p hp t, h⟩
  · simp only [hp, false_and, iff_false]
    push Not at hp
    have hsb : StrictlyBefore r u t p := by
      cases r with
      | maxAsc => exact ⟨fun ⟨c, hc⟩ => ht c hc, hp⟩
      | sum =>
        simp only [StrictlyBefore]
        have := finite_B (n := n) (A := A)
        have h0 : Nat.card {c // WOne u t c} = 0 := by
          rw [Nat.card_eq_zero]; left; exact ⟨fun c => ht c.1 c.2⟩
        obtain ⟨c, hc⟩ := hp
        have : Nonempty {c // WOne u p c} := ⟨⟨c, hc⟩⟩
        have : 0 < Nat.card {c // WOne u p c} := Nat.card_pos
        omega
      | lex =>
        obtain ⟨c, hc, hmin⟩ := exists_min_col u p hp
        exact ⟨c, ht c, hc, fun c' hlt => ⟨fun h => absurd h (ht c'),
          fun h => absurd h (hmin c' hlt)⟩⟩
    rintro (h | ⟨-, h, -⟩)
    · exact hnot t ht p h
    · exact h hsb


theorem eq_sing {p : B n A} {t : Tg n} (ht : t ≠ .edge ∧ t ≠ .col) (h : p.1.1 = t) (a : A)
    (ha : ∀ z, a ≤ z) : p = sing t ht a ha := by
  have hr : p.1.1.isRow = true := by rw [h]; cases t <;> simp_all [Tg.isRow]
  have := dom_min hr (by rw [h]; exact ht.1)
  have h0 : p.1.2 0 = a := le_antisymm (this.2 a) (ha _)
  exact B_ext h h0 (this.1.symm.trans h0)

theorem tg_zero_inj : Function.Injective (Tg.zero (n := n)) := fun _ _ h => by
  cases h; rfl

theorem card_precedes_lt [Finite A] (r : Problem.RankingFunction) (u : Weights (B n A)) (a : A)
    (ha : ∀ z, a ≤ z) :
    Nat.card {p : B n A // RMRow p ∧ Precedes r u p (sing .target (by simp) a ha)} < n + 1 ↔
      ∀ e : B n A, e.1.1 = .edge → ∃ c, WOne u e c := by
  have := finite_B (n := n) (A := A)
  set t : B n A := sing .target (by simp) a ha with ht_def
  have ht : ∀ c, ¬WOne u t c := not_wOne_of_not_edge u (by simp [t, sing])
  have hS : ∀ p, (RMRow p ∧ Precedes r u p t) ↔
      (p.1.1.isRow = true ∧ (∀ c, ¬WOne u p c) ∧ key p < key t) := by
    intro p
    rw [precedes_zero r u p t ht, rmRow_iff, rmRowLt_iff_key]
    constructor
    · rintro ⟨h1, h2, -, -, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h1, rfl, h3⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hS)]
  constructor
  · intro hlt e he
    by_contra hne
    push Not at hne
    let f : Option (Fin n) → {p : B n A // p.1.1.isRow = true ∧ (∀ c, ¬WOne u p c) ∧ key p < key t} :=
      fun o => match o with
        | none => ⟨e, by rw [he]; rfl, hne, by
            simp only [key, he, t, sing, Prod.Lex.toLex_lt_toLex]; left; simp [Tg.rank]⟩
        | some j => ⟨sing (.zero j) (by simp) a ha, rfl,
            not_wOne_of_not_edge u (by simp [sing]), by
            simp only [key, t, sing, Prod.Lex.toLex_lt_toLex]; left; simp [Tg.rank]⟩
    have hf : Function.Injective f := by
      intro o o' h
      have h' := congrArg (fun s => s.1.1.1) h
      cases o <;> cases o' <;> simp_all [f, sing]
    have := Nat.card_le_card_of_injective f hf
    rw [Finite.card_option, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at this
    omega
  · intro hall
    let g : {p : B n A // p.1.1.isRow = true ∧ (∀ c, ¬WOne u p c) ∧ key p < key t} →
        Set.range (Tg.zero (n := n)) := fun p => ⟨p.1.1.1, by
      obtain ⟨p, hr, hz, hk⟩ := p
      cases hp : p.1.1 with
      | zero j => exact ⟨j, rfl⟩
      | edge => obtain ⟨c, hc⟩ := hall p hp; exact absurd hc (hz c)
      | target =>
        rw [eq_sing (t := .target) (by simp) hp a ha] at hk
        exact absurd hk (lt_irrefl _)
      | col => rw [hp] at hr; simp [Tg.isRow] at hr⟩
    have hg : Function.Injective g := by
      rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
      have h' : p.1.1 = p'.1.1 := congrArg Subtype.val h
      apply Subtype.ext
      apply key_inj hp.1 hp'.1
      have hne : p.1.1 ≠ .edge := fun he => by
        obtain ⟨c, hc⟩ := hall p he; exact hp.2.1 c hc
      have hnc : p.1.1 ≠ .col := fun hc => by rw [hc] at hp; simp [Tg.isRow] at hp
      rw [eq_sing ⟨hne, hnc⟩ rfl a ha, eq_sing ⟨hne, hnc⟩ h'.symm a ha]
    have := Nat.card_le_card_of_injective g hg
    rw [Nat.card_congr (Equiv.ofInjective _ tg_zero_inj).symm,
      Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at this
    omega


/-- The edge row of an edge. -/
def edgeOf (x y : A) (h : x ≠ y ∧ RelMap Language.adj ![x, y]) : B n A :=
  ⟨(.edge, ![x, y]), by simpa [interp, edgeDomF, Formula.realize_rel₂] using h⟩

theorem exists_wOne_iff (u : Weights (B n A)) {e : B n A} (he : e.1.1 = .edge) :
    (∃ c, WOne u e c) ↔ u ⟨colOf (e.1.2 0), colOf_col _⟩ = true ∨
      u ⟨colOf (e.1.2 1), colOf_col _⟩ = true := by
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [rmOne_iff] at h1
    have hc : c = ⟨colOf (c.1.1.2 0), colOf_col _⟩ := Subtype.ext (eq_colOf h1.2.1)
    rcases h1.2.2 with h | h
    · left; rw [← h, ← hc]; exact h2
    · right; rw [← h, ← hc]; exact h2
  · rintro (h | h)
    · exact ⟨_, (rmOne_iff _ _).mpr ⟨he, rfl, Or.inl rfl⟩, h⟩
    · exact ⟨_, (rmOne_iff _ _).mpr ⟨he, rfl, Or.inr rfl⟩, h⟩

theorem inTop_iff [Finite A] (r : Problem.RankingFunction) (u : Weights (B n A)) (a : A)
    (ha : ∀ z, a ≤ z) :
    InTop r (n + 1) u ↔ ∀ e : B n A, e.1.1 = .edge → ∃ c, WOne u e c := by
  rw [← card_precedes_lt r u a ha]
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [isTarget_unique ht (isTarget_sing a ha)] at h
  · intro h
    exact ⟨_, isTarget_sing a ha, h⟩

/-- The columns are the vertices. -/
def colsEquiv : Cols (B n A) ≃ A where
  toFun c := c.1.1.2 0
  invFun x := ⟨colOf x, colOf_col x⟩
  left_inv c := Subtype.ext (eq_colOf ((rmCol_iff _).mp c.2)).symm
  right_inv _ := rfl

/-- The weight vectors are the sets of vertices. -/
noncomputable def weightsEquiv : Weights (B n A) ≃ (A → Prop) :=
  (colsEquiv (n := n)).arrowCongr Equiv.propEquivBool.symm

theorem weightsEquiv_apply (u : Weights (B n A)) (x : A) :
    weightsEquiv u x ↔ u ⟨colOf x, colOf_col x⟩ = true := Iff.rfl

theorem inTop_iff_cover [Finite A] (r : Problem.RankingFunction) (u : Weights (B n A)) (a : A)
    (ha : ∀ z, a ≤ z) :
    InTop r (n + 1) u ↔ GVertexCover A (weightsEquiv u) := by
  rw [inTop_iff r u a ha]
  simp only [GVertexCover, weightsEquiv_apply]
  constructor
  · intro h x y hxy hadj
    have := (exists_wOne_iff u (e := edgeOf (n := n) x y ⟨hxy, hadj⟩) rfl).mp (h _ rfl)
    exact this
  · intro h e he
    rw [exists_wOne_iff u he]
    exact h _ _ (dom_edge he).1 (dom_edge he).2

theorem count_B [Finite A] [Nonempty A] (r : Problem.RankingFunction) :
    Spec.count (B n A) r (n + 1) = SharpAllVertexCovers A := by
  have hmin : ∃ a : A, ∀ z, a ≤ z := by
    have := Fintype.ofFinite A
    exact ⟨Finset.univ.min' Finset.univ_nonempty, fun z => Finset.min'_le _ _ (Finset.mem_univ _)⟩
  obtain ⟨a, ha⟩ := hmin
  have htrue : InTop r (n + 1) (fun _ : Cols (B n A) => true) := by
    rw [inTop_iff r _ a ha]
    intro e he
    exact (exists_wOne_iff _ he).mpr (Or.inl rfl)
  unfold Spec.count
  simp only [htrue, ↓reduceIte, add_zero]
  exact Nat.card_congr (weightsEquiv.subtypeEquiv fun u => inTop_iff_cover r u a ha)

end Proof
