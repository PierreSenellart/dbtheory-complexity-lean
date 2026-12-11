import Problem

/-!
# Generic facts on conjunctive queries

Homomorphisms compose; a simple directed path is rigid and has exactly one
segment; the core of a query that retracts onto a simple path is (isomorphic to)
that path.
-/

namespace Proof

open Problem

/-- Homomorphisms compose. -/
theorem _root_.Problem.IsHom.comp {f g : ℕ → ℕ} {c d e : CQ} (hf : IsHom f c d) (hg : IsHom g d e) :
    IsHom (g ∘ f) c e := by
  refine ⟨fun a ha => hg.1 _ (hf.1 a ha), ?_⟩
  rw [← List.map_map, hf.2, hg.2]

theorem _root_.Problem.HomTo.trans {c d e : CQ} (h1 : HomTo c d) (h2 : HomTo d e) : HomTo c e := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  exact ⟨g ∘ f, hf.comp hg⟩

theorem _root_.Problem.HomTo.refl (c : CQ) : HomTo c c := ⟨id, fun a ha => by simpa using ha, by simp⟩

/-- A subquery with the same output maps into the query. -/
theorem _root_.Problem.HomTo.of_subset {c d : CQ} (hout : c.out = d.out) (hsub : c.atoms ⊆ d.atoms) :
    HomTo c d := ⟨id, fun a ha => by simpa using hsub ha, by simp [hout]⟩

/-- The equivalence closure of an empty relation is equality. -/
theorem eqvGen_empty {α : Type*} {r : α → α → Prop} (h : ∀ a b, ¬ r a b) {a b : α}
    (hab : Relation.EqvGen r a b) : a = b := by
  induction hab with
  | rel x y hxy => exact absurd hxy (h x y)
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Simple paths -/

/-- `c` is a simple path of length `L ≥ 1`: vertices `z 0, …, z L` pairwise distinct,
atoms `(z i, a i, z (i+1))`, Boolean. -/
structure IsSimplePath (c : CQ) (z a : ℕ → ℕ) (L : ℕ) : Prop where
  out : c.out = []
  pos : 0 < L
  inj : ∀ i j, i ≤ L → j ≤ L → z i = z j → i = j
  atoms : ∀ e, e ∈ c.atoms ↔ ∃ i < L, e = (z i, a i, z (i + 1))

namespace IsSimplePath

variable {c : CQ} {z a : ℕ → ℕ} {L : ℕ} (hc : IsSimplePath c z a L)
include hc

theorem mem (i : ℕ) (hi : i < L) : (z i, a i, z (i + 1)) ∈ c.atoms :=
  (hc.atoms _).2 ⟨i, hi, rfl⟩

/-- Reading an atom of a simple path from a known vertex. -/
theorem step {k : ℕ} (hk : k ≤ L) {ℓ y : ℕ} (h : (z k, ℓ, y) ∈ c.atoms) :
    k < L ∧ ℓ = a k ∧ y = z (k + 1) := by
  obtain ⟨i, hi, he⟩ := (hc.atoms _).1 h
  simp only [Prod.mk.injEq] at he
  have := hc.inj k i hk hi.le he.1
  subst this
  exact ⟨hi, he.2.1, he.2.2⟩

/-- A walk in a simple path goes forward along it. -/
theorem walk {u : ℕ → ℕ} {w : ℕ → ℕ} {n : ℕ} {i0 : ℕ} (h0 : u 0 = z i0) (hi0 : i0 ≤ L)
    (hw : ∀ k < n, (u k, w k, u (k + 1)) ∈ c.atoms) :
    ∀ k ≤ n, u k = z (i0 + k) ∧ i0 + k ≤ L ∧ ∀ m < k, w m = a (i0 + m) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨by simpa using h0, by simpa using hi0, fun m hm => absurd hm (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨huk, hle, hw'⟩ := ih (by omega)
    have := hw k (by omega)
    rw [huk] at this
    obtain ⟨hlt, hl, hy⟩ := hc.step hle this
    refine ⟨by rw [hy]; ring_nf, by omega, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
    · exact hw' m hm
    · subst hm; exact hl

/-- **Rigidity**: an endomorphism of a simple path fixes its vertices. -/
theorem rigid {h : ℕ → ℕ} (hh : IsHom h c c) : ∀ k ≤ L, h (z k) = z k := by
  have h0 := hh.1 _ (hc.mem 0 hc.pos)
  obtain ⟨i0, hi0, he⟩ := (hc.atoms _).1 h0
  simp only [Prod.mk.injEq] at he
  have hw := hc.walk (u := fun k => h (z k)) (w := a) (n := L) (i0 := i0) he.1 hi0.le
    (fun k hk => hh.1 _ (hc.mem k hk))
  have := (hw L le_rfl).2.1
  have hi0' : i0 = 0 := by omega
  intro k hk
  have := (hw k hk).1
  simpa [hi0'] using this

/-- In-degree of an inner vertex. -/
theorem atoms_filter_tgt (k : ℕ) (hk : 0 < k) (hkL : k ≤ L) :
    c.atoms.filter (fun e => e.2.2 = z k) = {(z (k - 1), a (k - 1), z k)} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, ht⟩
    obtain ⟨i, hi, rfl⟩ := (hc.atoms _).1 he
    have := hc.inj (i + 1) k (by omega) hkL ht
    subst this
    simp
  · rintro rfl
    refine ⟨?_, rfl⟩
    have := hc.mem (k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this

theorem atoms_filter_src (k : ℕ) (hkL : k < L) :
    c.atoms.filter (fun e => e.1 = z k) = {(z k, a k, z (k + 1))} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, ht⟩
    obtain ⟨i, hi, rfl⟩ := (hc.atoms _).1 he
    have := hc.inj i k (by omega) hkL.le ht
    subst this
    simp
  · rintro rfl
    exact ⟨hc.mem k hkL, rfl⟩

theorem internal (k : ℕ) (hk : 0 < k) (hkL : k < L) : c.Internal (z k) := by
  refine ⟨by simp [hc.out], ?_, ?_⟩
  · unfold CQ.inDeg; rw [hc.atoms_filter_tgt k hk hkL.le]; rfl
  · unfold CQ.outDeg; rw [hc.atoms_filter_src k hkL]; rfl

theorem eqvGen_first (i : ℕ) (hi : i < L) :
    Relation.EqvGen c.Consecutive (z 0, a 0, z 1) (z i, a i, z (i + 1)) := by
  induction i with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih =>
    refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ?_)
    exact ⟨hc.mem i (by omega), hc.mem (i + 1) hi, rfl, hc.internal (i + 1) (by omega) hi⟩

/-- **A simple path has one segment.** -/
theorem numSegments_eq_one : c.numSegments = 1 := by
  unfold CQ.numSegments
  have : {S : Set (ℕ × ℕ × ℕ) | ∃ e ∈ c.atoms, S = c.segmentOf e} =
      {c.segmentOf (z 0, a 0, z 1)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (hc.atoms _).1 he
      ext e'
      simp only [CQ.segmentOf, Set.mem_ofPred_eq]
      have h1 := hc.eqvGen_first i hi
      exact and_congr_right fun _ =>
        ⟨fun h => h1.trans _ _ _ h, fun h => (Relation.EqvGen.symm _ _ h1).trans _ _ _ h⟩
    · rintro rfl
      exact ⟨_, hc.mem 0 hc.pos, rfl⟩
  rw [this, Set.ncard_singleton]

theorem card_atoms : c.atoms.card = L := by
  have : c.atoms = (Finset.range L).image (fun i => (z i, a i, z (i + 1))) := by
    ext e; simp [hc.atoms e, eq_comm]
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio, Prod.mk.injEq] at hi hj hij
  exact hc.inj i j hi.le hj.le hij.1

end IsSimplePath

/-- **The core of a query that retracts onto a simple subpath is a simple path**,
hence has exactly one segment. -/
theorem numSegments_core_of_path {ξ P c : CQ} {z a : ℕ → ℕ} {L : ℕ}
    (hP : IsSimplePath P z a L) (hsub : P.atoms ⊆ ξ.atoms) (hξout : ξ.out = [])
    (hret : HomTo ξ P) (hcore : IsCoreOf ξ c) : c.numSegments = 1 := by
  obtain ⟨hcout, hcsub, ⟨hcξ, hξc⟩, hmin⟩ := hcore
  have hPξ : HomTo P ξ := HomTo.of_subset (by rw [hP.out, hξout]) hsub
  have hle : c.atoms.card ≤ P.atoms.card :=
    hmin P (by rw [hP.out, hξout]) hsub ⟨hPξ, hret⟩
  obtain ⟨h1, hh1⟩ := hPξ.trans hξc
  obtain ⟨h2, hh2⟩ := hcξ.trans hret
  have hrig := hP.rigid (hh1.comp hh2)
  -- the image of the path in `c`
  have hinj : ∀ i j, i ≤ L → j ≤ L → h1 (z i) = h1 (z j) → i = j := by
    intro i j hi hj he
    have := congrArg h2 he
    have e1 := hrig i hi
    have e2 := hrig j hj
    simp only [Function.comp] at e1 e2
    rw [e1, e2] at this
    exact hP.inj i j hi hj this
  let img : Finset (ℕ × ℕ × ℕ) := (Finset.range L).image fun i => (h1 (z i), a i, h1 (z (i + 1)))
  have himg : img ⊆ c.atoms := by
    intro e he
    simp only [img, Finset.mem_image, Finset.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hh1.1 _ (hP.mem i hi)
  have hcard : img.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio, Prod.mk.injEq] at hi hj hij
    exact hinj i j hi.le hj.le hij.1
  have heq : img = c.atoms :=
    Finset.eq_of_subset_of_card_le himg (by rw [hcard, ← hP.card_atoms]; exact hle)
  have hcpath : IsSimplePath c (fun i => h1 (z i)) a L :=
    { out := by rw [hcout, hξout]
      pos := hP.pos
      inj := hinj
      atoms := fun e => by
        rw [← heq]
        simp only [img, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩ }
  exact hcpath.numSegments_eq_one

end Proof
