import Proof.Sem

/-!
# The interpreted structure is well formed
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {P : Problem.Param} {tc : Problem.TwoCycle P.q} {c : ℕ}
  {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-! ### Elements -/

section Elements

variable (P tc c)

/-- The bit position `⟨node k, (y, y)⟩`. -/
def posN (k : Kind) (y : A) : (interp P tc c).MapRel A :=
  ⟨(.node k, ![y, y]), by
    change (domF P tc c (.node k)).Realize _; exact dom_pos rfl _⟩

/-- The bit position `⟨pair k₁ k₂, (y₁, y₂)⟩`. -/
def posP (k₁ k₂ : Kind) (y₁ y₂ : A) : (interp P tc c).MapRel A :=
  ⟨(.pair k₁ k₂, ![y₁, y₂]), by
    change (domF P tc c (.pair k₁ k₂)).Realize _; exact dom_pos rfl _⟩

/-- The bit position `⟨pad i, (y, y)⟩`. -/
def posPad (i : Fin c) (y : A) : (interp P tc c).MapRel A :=
  ⟨(.pad i, ![y, y]), by
    change (domF P tc c (.pad i)).Realize _; exact dom_pos rfl _⟩

end Elements

theorem eq_iff_coords (x y : (interp P tc c).MapRel A) :
    x = y ↔ x.1.1 = y.1.1 ∧ x.1.2 0 = y.1.2 0 ∧ x.1.2 1 = y.1.2 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    apply Subtype.ext
    apply Prod.ext h1
    funext i
    fin_cases i
    · exact h2
    · exact h3

theorem eq_posN (y : (interp P tc c).MapRel A) (k : Kind) (a : A) :
    y = posN P tc c k a ↔ y.1.1 = .node k ∧ y.1.2 0 = a ∧ y.1.2 1 = a := by
  rw [eq_iff_coords]; simp [posN]

theorem eq_posP (y : (interp P tc c).MapRel A) (k₁ k₂ : Kind) (a b : A) :
    y = posP P tc c k₁ k₂ a b ↔ y.1.1 = .pair k₁ k₂ ∧ y.1.2 0 = a ∧ y.1.2 1 = b := by
  rw [eq_iff_coords]; simp [posP]

/-! ### The order -/

/-- The key ordering the elements. -/
noncomputable def key (x : (interp P tc c).MapRel A) : ℕ ×ₗ (A ×ₗ A) :=
  toLex (x.1.1.rk, toLex (x.1.2 0, x.1.2 1))

theorem le_iff_key (x y : (interp P tc c).MapRel A) :
    Spec.Le (q := P) x y ↔ key x ≤ key y := by
  rw [le_iff, key, key, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨by rw [h1], h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨OTag.rk_inj h1, h2⟩

theorem key_inj {x y : (interp P tc c).MapRel A} (h : key x = key y) : x = y := by
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  rw [eq_iff_coords]
  exact ⟨OTag.rk_inj h.1, h.2.1, h.2.2⟩

theorem isPos_cases (t : Tag P c) : t.isPos = 0 ∨ t.isPos = 1 := by
  cases t <;> simp [OTag.isPos]

theorem isPos_zero {t : Tag P c} (h : t.isPos = 0) : ∃ j ka kb, t = .fact j ka kb := by
  cases t with
  | fact j ka kb => exact ⟨j, ka, kb, rfl⟩
  | _ => simp [OTag.isPos] at h

/-! ### Canonical representation of the gadget nodes -/

theorem toNode_inj {k k' : Kind} {a a' : A} (hc : k = .top → ∀ y, a ≤ y)
    (hc' : k' = .top → ∀ y, a' ≤ y) (h : k.toNode a = k'.toNode a') : k = k' ∧ a = a' := by
  cases k <;> cases k' <;> simp only [Kind.toNode, reduceCtorEq] at h
  · injection h with h; exact ⟨rfl, h⟩
  · injection h with h; exact ⟨rfl, h⟩
  · exact ⟨rfl, le_antisymm (hc rfl a') (hc' rfl a)⟩

/-! ### Well-formedness -/

variable [Nonempty A] [Finite A]

theorem exists_min_A : ∃ m : A, ∀ a, m ≤ a := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- A fact element: the fact of `F` for the `R`-edge `(top, top)`. -/
theorem exists_fact_elem : ∃ x : (interp P tc c).MapRel A, x.1.1.isPos = 0 := by
  obtain ⟨m, hm⟩ := exists_min_A (A := A)
  refine ⟨⟨(.fact tc.F .top .top, ![m, m]), ?_⟩, rfl⟩
  change (domF P tc c (.fact tc.F .top .top)).Realize (![m, m] : Fin 2 → A)
  rw [dom_fact]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Kind.toNode]
  refine ⟨fun _ => hm, fun _ => hm, ?_, fun _ => Gadget.R0.top, fun h => absurd rfl h⟩
  simp

theorem wf_interp : Spec.WF P ((interp P tc c).MapRel A) := by
  obtain ⟨x0, hx0⟩ := exists_fact_elem (P := P) (tc := tc) (c := c) (A := A)
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hnf : ∀ y : (interp P tc c).MapRel A, ¬ Spec.IsFact (q := P) y → y.1.1.isPos = 1 := by
    intro y hy
    rw [isFact_iff'] at hy
    rcases isPos_cases y.1.1 with h | h
    · exact absurd h hy
    · exact h
  refine
    { refl := fun x => (le_iff_key x x).mpr le_rfl
      trans := fun x y z h1 h2 =>
        (le_iff_key x z).mpr (((le_iff_key x y).mp h1).trans ((le_iff_key y z).mp h2))
      antisymm := fun x y h1 h2 =>
        key_inj (le_antisymm ((le_iff_key x y).mp h1) ((le_iff_key y x).mp h2))
      total := fun x y => (le_total (key x) (key y)).imp (le_iff_key x y).mpr (le_iff_key y x).mpr
      factDown := ?_
      atomFact := ?_
      factAtom := ?_
      atomUniq := ?_
      argDom := ?_
      annDom := ?_
      somePos := ⟨posN P tc c .vtx a0, by rw [isFact_iff']; simp [posN, OTag.isPos]⟩
      topUsed := ?_
      someAnn := ⟨x0, posN P tc c .vtx a0, by rw [ann_iff']; exact ⟨hx0, rfl⟩⟩
      noDup := ?_ }
  · intro x y hy hxy
    rw [isFact_iff'] at hy ⊢
    rcases isPos_cases x.1.1 with h | h
    · exact h
    · exfalso
      rw [le_iff] at hxy
      rcases hxy with h1 | ⟨h1, _⟩
      · exact absurd h1 (not_lt.mpr (OTag.rk_lt hy h).le)
      · rw [h1, hy] at h; exact absurd h (by decide)
  · intro j x hx
    rw [isAtom_iff'] at hx
    rw [isFact_iff']
    revert hx
    cases x.1.1 <;> simp [OTag.atomIdx, OTag.isPos]
  · intro x hx
    rw [isFact_iff'] at hx
    obtain ⟨j, ka, kb, h⟩ := isPos_zero hx
    exact ⟨j, by rw [isAtom_iff', h]; rfl⟩
  · rintro ⟨⟨j, j'⟩, hne⟩ x ⟨h1, h2⟩
    rw [isAtom_iff'] at h1 h2
    rw [h1] at h2
    exact hne (Option.some_injective _ h2)
  · rintro ⟨j, t⟩ x y h
    rcases isPos_cases x.1.1 with hx | hx
    · obtain ⟨j', ka, kb, hxt⟩ := isPos_zero hx
      rw [arg_fact x y t hxt] at h
      obtain ⟨rfl, h⟩ := h
      refine ⟨by rw [isAtom_iff', hxt]; rfl, ?_⟩
      rw [isFact_iff']
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> rw [h] <;> simp [OTag.isPos]
    · exact absurd h (arg_pos x y t hx)
  · intro x y h
    rw [ann_iff'] at h
    rw [isFact_iff', isFact_iff']
    exact ⟨h.1, by rw [h.2]; decide⟩
  · intro y hy _ _
    exact ⟨x0, .inl (by rw [ann_iff']; exact ⟨hx0, hnf y hy⟩)⟩
  · intro x x' hx hx' hne hat
    rw [isFact_iff'] at hx hx'
    obtain ⟨j, ka, kb, hxt⟩ := isPos_zero hx
    obtain ⟨j', ka', kb', hxt'⟩ := isPos_zero hx'
    have hjj : j' = j := by
      have := (hat j).mp (by rw [isAtom_iff', hxt]; rfl)
      rw [isAtom_iff', hxt'] at this
      exact Option.some_injective _ this
    subst hjj
    have hd := x.2
    have hd' := x'.2
    change (domF P tc c x.1.1).Realize x.1.2 at hd
    change (domF P tc c x'.1.1).Realize x'.1.2 at hd'
    rw [hxt, dom_fact] at hd
    rw [hxt', dom_fact] at hd'
    obtain ⟨hca, hcb, ⟨hdA, hdB⟩, _, _⟩ := hd
    obtain ⟨hca', hcb', ⟨hdA', hdB'⟩, _, _⟩ := hd'
    -- the two elements differ on the first or on the second node
    by_cases hA : ka.toNode (x.1.2 0) = ka'.toNode (x'.1.2 0)
    · have hB : kb.toNode (x.1.2 1) ≠ kb'.toNode (x'.1.2 1) := by
        intro hB
        obtain ⟨h1, h2⟩ := toNode_inj hca hca' hA
        obtain ⟨h3, h4⟩ := toNode_inj hcb hcb' hB
        subst h1 h3
        exact hne ((eq_iff_coords x x').mpr ⟨by rw [hxt, hxt'], h2, h4⟩)
      have hdep : depB P tc j' := by
        rcases hdB with h | h
        · exact h
        · rcases hdB' with h' | h'
          · exact h'
          · exfalso; apply hB; rw [h, h']; rfl
      obtain ⟨z, hz, hzF⟩ := hdep
      obtain ⟨⟨t, ht⟩, rfl⟩ := List.get_of_mem hz
      have ht' : t < (P.q.atom j').arity := by rw [← length_vars]; exact ht
      have hzF' : ¬ tc.Fp (varAt P j' ⟨t, ht'⟩) := hzF
      by_cases hG : tc.Gp (varAt P j' ⟨t, ht'⟩)
      · refine ⟨posN P tc c kb (x.1.2 1), ⟨j', ⟨t, ht'⟩⟩, fun hiff => hB ?_⟩
        have h1 : Spec.Arg j' ⟨t, ht'⟩ x (posN P tc c kb (x.1.2 1)) := by
          rw [arg_fact x _ _ hxt]
          exact ⟨rfl, .inr (.inl ⟨hzF', hG, rfl, rfl, rfl⟩)⟩
        obtain ⟨_, h2⟩ := (arg_fact x' _ _ hxt').mp (hiff.mp h1)
        rcases h2 with ⟨h, _⟩ | ⟨_, _, htag, h0, _⟩ | ⟨_, h, _⟩
        · exact absurd h hzF'
        · have hk : kb = kb' := by
            have : OTag.node (n := P.q.length) (c := c) kb = .node kb' := htag
            injection this
          subst hk
          have h0' : x.1.2 1 = x'.1.2 1 := h0
          rw [h0']
        · exact absurd hG h
      · refine ⟨posP P tc c ka kb (x.1.2 0) (x.1.2 1), ⟨j', ⟨t, ht'⟩⟩, fun hiff => hB ?_⟩
        have h1 : Spec.Arg j' ⟨t, ht'⟩ x (posP P tc c ka kb (x.1.2 0) (x.1.2 1)) := by
          rw [arg_fact x _ _ hxt]
          exact ⟨rfl, .inr (.inr ⟨hzF', hG, rfl, rfl, rfl⟩)⟩
        obtain ⟨_, h2⟩ := (arg_fact x' _ _ hxt').mp (hiff.mp h1)
        rcases h2 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, htag, _, h0⟩
        · exact absurd h hzF'
        · exact absurd h hG
        · have hk : kb = kb' := by
            have : OTag.pair (n := P.q.length) (c := c) ka kb = .pair ka' kb' := htag
            injection this
          subst hk
          have h0' : x.1.2 1 = x'.1.2 1 := h0
          rw [h0']
    · have hdep : depA P tc j' := by
        rcases hdA with h | h
        · exact h
        · rcases hdA' with h' | h'
          · exact h'
          · exfalso; apply hA; rw [h, h']; rfl
      obtain ⟨z, hz, hzG⟩ := hdep
      obtain ⟨⟨t, ht⟩, rfl⟩ := List.get_of_mem hz
      have ht' : t < (P.q.atom j').arity := by rw [← length_vars]; exact ht
      have hzG' : ¬ tc.Gp (varAt P j' ⟨t, ht'⟩) := hzG
      by_cases hF : tc.Fp (varAt P j' ⟨t, ht'⟩)
      · refine ⟨posN P tc c ka (x.1.2 0), ⟨j', ⟨t, ht'⟩⟩, fun hiff => hA ?_⟩
        have h1 : Spec.Arg j' ⟨t, ht'⟩ x (posN P tc c ka (x.1.2 0)) := by
          rw [arg_fact x _ _ hxt]
          exact ⟨rfl, .inl ⟨hF, hzG', rfl, rfl, rfl⟩⟩
        obtain ⟨_, h2⟩ := (arg_fact x' _ _ hxt').mp (hiff.mp h1)
        rcases h2 with ⟨_, _, htag, h0, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · have hk : ka = ka' := by
            have : OTag.node (n := P.q.length) (c := c) ka = .node ka' := htag
            injection this
          subst hk
          have h0' : x.1.2 0 = x'.1.2 0 := h0
          rw [h0']
        · exact absurd hF h
        · exact absurd hF h
      · refine ⟨posP P tc c ka kb (x.1.2 0) (x.1.2 1), ⟨j', ⟨t, ht'⟩⟩, fun hiff => hA ?_⟩
        have h1 : Spec.Arg j' ⟨t, ht'⟩ x (posP P tc c ka kb (x.1.2 0) (x.1.2 1)) := by
          rw [arg_fact x _ _ hxt]
          exact ⟨rfl, .inr (.inr ⟨hF, hzG', rfl, rfl, rfl⟩)⟩
        obtain ⟨_, h2⟩ := (arg_fact x' _ _ hxt').mp (hiff.mp h1)
        rcases h2 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, htag, h0, _⟩
        · exact absurd h hF
        · exact absurd h hzG'
        · have hk : ka = ka' := by
            have : OTag.pair (n := P.q.length) (c := c) ka kb = .pair ka' kb' := htag
            injection this
          subst hk
          have h0' : x.1.2 0 = x'.1.2 0 := h0
          rw [h0']

end Proof
