import Proof.Count

/-!
# Embedding the query `R(x), S(x, y), T(y)` into a non-all-hierarchical CQ

A CQ that is not all-hierarchical has variables `x`, `y` and atoms `R ∋ x, y ∉ R`,
`T ∋ y, x ∉ T` and `S ∋ x, y`. Facts are built from atoms by mapping `x ↦ a`, `y ↦ b`, and all
other variables to `0`.
-/

set_option linter.deprecated false

namespace Proof

open Problem

/-- The data extracted from a self-join-free CQ that is not all-hierarchical. -/
structure Wit (Q : CQ) where
  x : Var
  y : Var
  R : Atom
  T : Atom
  S : Atom
  hR : R ∈ Q.body
  hT : T ∈ Q.body
  hS : S ∈ Q.body
  hRx : (Sum.inl x : Term) ∈ R.args
  hRy : (Sum.inl y : Term) ∉ R.args
  hTy : (Sum.inl y : Term) ∈ T.args
  hTx : (Sum.inl x : Term) ∉ T.args
  hSx : (Sum.inl x : Term) ∈ S.args
  hSy : (Sum.inl y : Term) ∈ S.args
  uniq : ∀ a ∈ Q.body, ∀ a' ∈ Q.body, a.rel = a'.rel → a = a'

theorem uniq_of_noSelfJoins {Q : CQ} (h : Q.NoSelfJoins) :
    ∀ a ∈ Q.body, ∀ a' ∈ Q.body, a.rel = a'.rel → a = a' := by
  intro a ha a' ha' he
  exact List.inj_on_of_nodup_map h ha ha' he

theorem exists_wit {Q : CQ} (hsj : Q.NoSelfJoins) (hnh : ¬ Q.AllHierarchical) :
    Nonempty (Wit Q) := by
  unfold CQ.AllHierarchical CQ.HierarchicalWrt at hnh
  push_neg at hnh
  obtain ⟨x, -, y, -, h1, h2, h3⟩ := hnh
  obtain ⟨i, hix, hiy⟩ := Set.not_subset.1 h1
  obtain ⟨j, hjy, hjx⟩ := Set.not_subset.1 h2
  obtain ⟨k, hkx, hky⟩ := Set.not_disjoint_iff.1 h3
  exact ⟨{ x := x, y := y, R := Q.body.get i, T := Q.body.get j, S := Q.body.get k
           hR := List.get_mem _ _, hT := List.get_mem _ _, hS := List.get_mem _ _
           hRx := hix, hRy := hiy, hTy := hjy, hTx := hjx, hSx := hkx, hSy := hky
           uniq := uniq_of_noSelfJoins hsj }⟩

variable {Q : CQ} (w : Wit Q)

theorem Wit.x_ne_y : w.x ≠ w.y := fun h => w.hRy (h ▸ w.hRx)

theorem Wit.R_ne_T : w.R ≠ w.T := fun h => w.hTx (h ▸ w.hRx)
theorem Wit.R_ne_S : w.R ≠ w.S := fun h => w.hRy (h ▸ w.hSy)
theorem Wit.T_ne_S : w.T ≠ w.S := fun h => w.hTx (h ▸ w.hSx)

theorem Wit.relR_ne_relT : w.R.rel ≠ w.T.rel := fun h => w.R_ne_T (w.uniq _ w.hR _ w.hT h)
theorem Wit.relR_ne_relS : w.R.rel ≠ w.S.rel := fun h => w.R_ne_S (w.uniq _ w.hR _ w.hS h)
theorem Wit.relT_ne_relS : w.T.rel ≠ w.S.rel := fun h => w.T_ne_S (w.uniq _ w.hT _ w.hS h)

/-- The assignment `x ↦ a`, `y ↦ b`, other variables `↦ 0`. -/
def Wit.hv (a b : ℕ) : Var → Const := fun z => if z = w.x then a else if z = w.y then b else 0

/-- The fact of the atom `atm` under `x ↦ a`, `y ↦ b`. -/
def Wit.F (atm : Atom) (a b : ℕ) : Fact := (atm.rel, atm.args.map (evalTerm (w.hv a b)))

@[simp] theorem Wit.F_fst (atm : Atom) (a b : ℕ) : (w.F atm a b).1 = atm.rel := rfl

theorem Wit.F_length (atm : Atom) (a b : ℕ) : (w.F atm a b).2.length = atm.args.length := by
  simp [Wit.F]

theorem Wit.eq_x_of_eq {atm : Atom} {g : Var → Const} {r : ℕ} {a b : ℕ}
    (hx : (Sum.inl w.x : Term) ∈ atm.args)
    (h : ((r, atm.args.map (evalTerm g)) : Fact) = w.F atm a b) : g w.x = a := by
  have h2 := congrArg Prod.snd h
  simp only [Wit.F] at h2
  have := (List.map_inj_left.1 h2) _ hx
  simpa [evalTerm, Wit.hv] using this

theorem Wit.eq_y_of_eq {atm : Atom} {g : Var → Const} {r : ℕ} {a b : ℕ}
    (hy : (Sum.inl w.y : Term) ∈ atm.args)
    (h : ((r, atm.args.map (evalTerm g)) : Fact) = w.F atm a b) : g w.y = b := by
  have h2 := congrArg Prod.snd h
  simp only [Wit.F] at h2
  have := (List.map_inj_left.1 h2) _ hy
  have hne : w.y ≠ w.x := fun e => w.x_ne_y e.symm
  simpa [evalTerm, Wit.hv, hne] using this

theorem Wit.FR_indep (a b b' : ℕ) : w.F w.R a b = w.F w.R a b' := by
  simp only [Wit.F, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun t ht => ?_
  rcases t with z | c
  · have hz : z ≠ w.y := fun e => w.hRy (e ▸ ht)
    simp [evalTerm, Wit.hv, hz]
  · rfl

theorem Wit.FT_indep (a a' b : ℕ) : w.F w.T a b = w.F w.T a' b := by
  simp only [Wit.F, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun t ht => ?_
  rcases t with z | c
  · have hz : z ≠ w.x := fun e => w.hTx (e ▸ ht)
    simp [evalTerm, Wit.hv, hz]
  · rfl

theorem Wit.FR_inj {a a' b b' : ℕ} (h : w.F w.R a b = w.F w.R a' b') : a = a' := by
  have := w.eq_x_of_eq (g := w.hv a b) (r := w.R.rel) w.hRx h
  simpa [Wit.hv] using this

theorem Wit.FT_inj {a a' b b' : ℕ} (h : w.F w.T a b = w.F w.T a' b') : b = b' := by
  have := w.eq_y_of_eq (g := w.hv a b) (r := w.T.rel) w.hTy h
  have hne : w.y ≠ w.x := fun e => w.x_ne_y e.symm
  simpa [Wit.hv, hne] using this

/-- **Satisfaction of the constructed databases.** -/
theorem Wit.sat_iff (E : Finset (ℕ × ℕ)) (D : Finset Fact)
    (H1 : ∀ e ∈ E, ∀ atm ∈ Q.body, atm.rel ≠ w.R.rel → atm.rel ≠ w.T.rel → w.F atm e.1 e.2 ∈ D)
    (H2 : ∀ g ∈ D, g.1 = w.S.rel → ∃ e ∈ E, g = w.F w.S e.1 e.2)
    (H3 : ∀ g ∈ D, g.1 = w.R.rel → ∃ a b, g = w.F w.R a b)
    (H4 : ∀ g ∈ D, g.1 = w.T.rel → ∃ a b, g = w.F w.T a b) :
    SatD Q D ↔ ∃ e ∈ E, w.F w.R e.1 0 ∈ D ∧ w.F w.T 0 e.2 ∈ D := by
  constructor
  · rintro ⟨g, hg⟩
    have hRf := hg _ w.hR
    have hTf := hg _ w.hT
    have hSf := hg _ w.hS
    obtain ⟨a, b, hab⟩ := H3 _ hRf rfl
    obtain ⟨a', b', hab'⟩ := H4 _ hTf rfl
    obtain ⟨e, he, hee⟩ := H2 _ hSf rfl
    have h1 : g w.x = a := w.eq_x_of_eq w.hRx hab
    have h2 : g w.y = b' := w.eq_y_of_eq w.hTy hab'
    have h3 : g w.x = e.1 := w.eq_x_of_eq w.hSx hee
    have h4 : g w.y = e.2 := w.eq_y_of_eq w.hSy hee
    refine ⟨e, he, ?_, ?_⟩
    · rw [w.FR_indep e.1 0 b, ← h3, h1, ← hab]; exact hRf
    · rw [w.FT_indep 0 a' e.2, ← h4, h2, ← hab']; exact hTf
  · rintro ⟨e, he, hR, hT⟩
    refine ⟨w.hv e.1 e.2, fun atm hat => ?_⟩
    by_cases h1 : atm = w.R
    · subst h1
      have : w.F w.R e.1 e.2 = w.F w.R e.1 0 := w.FR_indep _ _ _
      change w.F w.R e.1 e.2 ∈ D
      rw [this]; exact hR
    by_cases h2 : atm = w.T
    · subst h2
      have : w.F w.T e.1 e.2 = w.F w.T 0 e.2 := w.FT_indep _ _ _
      change w.F w.T e.1 e.2 ∈ D
      rw [this]; exact hT
    exact H1 e he atm hat (fun h => h1 (w.uniq _ hat _ w.hR h))
      (fun h => h2 (w.uniq _ hat _ w.hT h))

end Proof
