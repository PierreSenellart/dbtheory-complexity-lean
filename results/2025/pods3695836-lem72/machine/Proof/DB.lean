import Problem

/-!
# The database of a bipartite graph (Appendix J of the paper)

Given a bipartite graph `Ev ⊆ ℕ × ℕ` and an injective naming `c` of its vertices by non-zero
constants, `dbOf c Ev sv tv` is the database instance of the proof of Lemma 7.2:
`R(c u, c v, tv)`, `S₁(c v, c u)`, `S₂(c v, c u)` for every edge `(u, v)`, plus
`R(⊥, ⊥, sv)`, `S₁(⊥, ⊥)`, `S₂(⊥, ⊥)` with `⊥ = 0`.
-/

namespace Lem72

open Problem

/-- Key consistency of a finite relation whose key is the first component. -/
def KC {α β : Type} (s : Finset (α × β)) : Prop := ∀ f ∈ s, ∀ f' ∈ s, f.1 = f'.1 → f = f'

theorem KC.insert {α β : Type} [DecidableEq α] [DecidableEq β] {s : Finset (α × β)} {x : α × β}
    (hs : KC s) (hx : ∀ f ∈ s, f.1 = x.1 → f = x) : KC (insert x s) := by
  intro f hf f' hf' h
  rw [Finset.mem_insert] at hf hf'
  rcases hf with rfl | hf <;> rcases hf' with rfl | hf'
  · rfl
  · exact (hx f' hf' h.symm).symm
  · exact hx f hf h
  · exact hs f hf f' hf' h

theorem KC.mono {α β : Type} {s t : Finset (α × β)} (ht : KC t) (h : s ⊆ t) : KC s :=
  fun f hf f' hf' e => ht f (h hf) f' (h hf') e

theorem DB.consistent_iff (d : DB) : d.Consistent ↔ KC d.R ∧ KC d.S1 ∧ KC d.S2 := Iff.rfl

theorem DB.ext' {d e : DB} (h1 : d.R = e.R) (h2 : d.S1 = e.S1) (h3 : d.S2 = e.S2) : d = e := by
  cases d; cases e; simp_all

theorem DB.Sub.trans {d e f : DB} (h : d.Sub e) (h' : e.Sub f) : d.Sub f :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem DB.Sub.refl (d : DB) : d.Sub d := ⟨subset_rfl, subset_rfl, subset_rfl⟩

/-- Every consistent subset of a database instance extends to a repair. -/
theorem exists_repair {r0 db : DB} (h0 : r0.Sub db) (hc : r0.Consistent) :
    ∃ r, IsRepair r db ∧ r0.Sub r := by
  classical
  let cand : Finset ((Finset (ℕ × ℕ × ℚ≥0) × Finset (ℕ × ℕ)) × Finset (ℕ × ℕ)) :=
    ((db.R.powerset ×ˢ db.S1.powerset) ×ˢ db.S2.powerset).filter fun x =>
      (DB.mk x.1.1 x.1.2 x.2).Consistent ∧ r0.Sub (DB.mk x.1.1 x.1.2 x.2)
  have hne : cand.Nonempty := ⟨((r0.R, r0.S1), r0.S2), by
    simp only [cand, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨⟨h0.1, h0.2.1⟩, h0.2.2⟩, hc, DB.Sub.refl _⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image cand
    (fun x => x.1.1.card + x.1.2.card + x.2.card) hne
  simp only [cand, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
  refine ⟨DB.mk x.1.1 x.1.2 x.2, ⟨⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩, hx.2.1, ?_⟩, hx.2.2⟩
  intro r' hsub hsub' hcons
  have hr' : ((r'.R, r'.S1), r'.S2) ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨⟨hsub'.1, hsub'.2.1⟩, hsub'.2.2⟩, hcons, DB.Sub.trans hx.2.2 hsub⟩
  have hle := hmax _ hr'
  simp only at hle
  have c1 := Finset.card_le_card hsub.1
  have c2 := Finset.card_le_card hsub.2.1
  have c3 := Finset.card_le_card hsub.2.2
  simp only at c1 c2 c3
  exact DB.ext' (Finset.eq_of_subset_of_card_le hsub.1 (by dsimp only at *; omega)).symm
    (Finset.eq_of_subset_of_card_le hsub.2.1 (by dsimp only at *; omega)).symm
    (Finset.eq_of_subset_of_card_le hsub.2.2 (by dsimp only at *; omega)).symm

/-- A matching: no two edges share an endpoint. -/
def IsMatching (M : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M : Set (ℕ × ℕ))

section

variable (c : ℕ → ℕ) (Ev : Finset (ℕ × ℕ)) (sv tv : ℚ≥0)

/-- The database instance `db_M` of the proof of Lemma 7.2. -/
def dbOf : DB where
  R := insert (0, 0, sv) (Ev.image fun p => (c p.1, c p.2, tv))
  S1 := insert (0, 0) (Ev.image fun p => (c p.2, c p.1))
  S2 := insert (0, 0) (Ev.image fun p => (c p.2, c p.1))

/-- The edges whose three facts are all in `r`. -/
def matchOf (r : DB) : Finset (ℕ × ℕ) :=
  Ev.filter fun p => (c p.1, c p.2, tv) ∈ r.R ∧ (c p.2, c p.1) ∈ r.S1 ∧ (c p.2, c p.1) ∈ r.S2

variable {c Ev sv tv}
variable (hc : Function.Injective c) (hc0 : ∀ x, c x ≠ 0)

/-- The `R`-fact of an edge. -/
def embR (hc : Function.Injective c) (tv : ℚ≥0) : ℕ × ℕ ↪ ℕ × ℕ × ℚ≥0 :=
  ⟨fun p => (c p.1, c p.2, tv), fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (hc h.1) (hc h.2.1)⟩
include hc hc0

omit hc in
theorem bot_mem_of_repair {r : DB} (hr : IsRepair r (dbOf c Ev sv tv)) :
    (0, 0, sv) ∈ r.R ∧ (0, 0) ∈ r.S1 ∧ (0, 0) ∈ r.S2 := by
  obtain ⟨hsub, ⟨h1, h2, h3⟩, hmax⟩ := hr
  refine ⟨?_, ?_, ?_⟩
  · have := hmax ⟨insert (0, 0, sv) r.R, r.S1, r.S2⟩
      ⟨Finset.subset_insert _ _, subset_rfl, subset_rfl⟩
      ⟨Finset.insert_subset (Finset.mem_insert_self _ _) hsub.1, hsub.2.1, hsub.2.2⟩
      ⟨KC.insert h1 fun f hf hk => by
        have := hsub.1 hf
        simp only [dbOf, Finset.mem_insert, Finset.mem_image] at this
        rcases this with h | ⟨p, -, rfl⟩
        · exact h
        · exact absurd hk (hc0 _), h2, h3⟩
    rw [← this]; exact Finset.mem_insert_self _ _
  · have := hmax ⟨r.R, insert (0, 0) r.S1, r.S2⟩
      ⟨subset_rfl, Finset.subset_insert _ _, subset_rfl⟩
      ⟨hsub.1, Finset.insert_subset (Finset.mem_insert_self _ _) hsub.2.1, hsub.2.2⟩
      ⟨h1, KC.insert h2 fun f hf hk => by
        have := hsub.2.1 hf
        simp only [dbOf, Finset.mem_insert, Finset.mem_image] at this
        rcases this with h | ⟨p, -, rfl⟩
        · exact h
        · exact absurd hk (hc0 _), h3⟩
    rw [← this]; exact Finset.mem_insert_self _ _
  · have := hmax ⟨r.R, r.S1, insert (0, 0) r.S2⟩
      ⟨subset_rfl, subset_rfl, Finset.subset_insert _ _⟩
      ⟨hsub.1, hsub.2.1, Finset.insert_subset (Finset.mem_insert_self _ _) hsub.2.2⟩
      ⟨h1, h2, KC.insert h3 fun f hf hk => by
        have := hsub.2.2 hf
        simp only [dbOf, Finset.mem_insert, Finset.mem_image] at this
        rcases this with h | ⟨p, -, rfl⟩
        · exact h
        · exact absurd hk (hc0 _)⟩
    rw [← this]; exact Finset.mem_insert_self _ _

omit hc0 in
theorem isMatching_matchOf {r : DB} (hr : r.Consistent) : IsMatching (matchOf c Ev tv r) := by
  constructor
  · intro p hp p' hp' h
    simp only [matchOf, Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
    have := hr.1 _ hp.2.1 _ hp'.2.1 (by simp [h])
    simp only [Prod.mk.injEq] at this
    exact Prod.ext h (hc this.2.1)
  · intro p hp p' hp' h
    simp only [matchOf, Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
    have := hr.2.1 _ hp.2.2.1 _ hp'.2.2.1 (by simp [h])
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (hc this.2) h

omit hc0 in
theorem embR_apply (x : ℕ × ℕ) : embR hc tv x = (c x.1, c x.2, tv) := rfl

/-- The embeddings of a repair: the `⊥` one, and one per edge of `matchOf`. -/
theorem queryValue_eq (p : Param) {r : DB} (hr : IsRepair r (dbOf c Ev sv tv)) :
    queryValue p r = p.F (sv ::ₘ Multiset.replicate (matchOf c Ev tv r).card tv) := by
  classical
  obtain ⟨hR, hS1, hS2⟩ := bot_mem_of_repair hc0 hr
  have hnot : (0, 0, sv) ∉ (matchOf c Ev tv r).map (embR hc tv) := by
    simp only [Finset.mem_map, embR_apply, Prod.mk.injEq, not_exists, not_and]
    intro x _ h
    exact absurd h (hc0 _)
  have he : embeddings r = Finset.cons (0, 0, sv) ((matchOf c Ev tv r).map (embR hc tv)) hnot := by
    ext ⟨a, b, q⟩
    simp only [embeddings, Finset.mem_filter, Finset.cons_eq_insert, Finset.mem_insert,
      Finset.mem_map, matchOf, embR_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, h1, h2⟩
      have := hr.1.1 hm
      simp only [dbOf, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, hm, h1, h2⟩, rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨x, ⟨hx, hm, h1, h2⟩, rfl, rfl, rfl⟩)
      · exact ⟨hR, hS1, hS2⟩
      · exact ⟨hm, h1, h2⟩
  unfold queryValue
  rw [he, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
  congr 2
  have : ((fun e : ℕ × ℕ × ℚ≥0 => e.2.2) ∘ embR hc tv) = fun _ => tv := rfl
  rw [this, Multiset.map_const', Finset.card_val]

omit hc in
theorem embeddings_nonempty {r : DB} (hr : IsRepair r (dbOf c Ev sv tv)) :
    (embeddings r).Nonempty := by
  obtain ⟨hR, hS1, hS2⟩ := bot_mem_of_repair hc0 hr
  exact ⟨(0, 0, sv), by simp [embeddings, hR, hS1, hS2]⟩

omit hc hc0 in
theorem matchOf_subset (r : DB) : matchOf c Ev tv r ⊆ Ev := Finset.filter_subset _ _

/-- A matching is contained in `matchOf` of some repair. -/
theorem exists_repair_of_matching {M : Finset (ℕ × ℕ)} (hM : M ⊆ Ev) (hmat : IsMatching M) :
    ∃ r, IsRepair r (dbOf c Ev sv tv) ∧ M ⊆ matchOf c Ev tv r := by
  classical
  let r0 : DB :=
    { R := insert (0, 0, sv) (M.image fun p => (c p.1, c p.2, tv))
      S1 := insert (0, 0) (M.image fun p => (c p.2, c p.1))
      S2 := insert (0, 0) (M.image fun p => (c p.2, c p.1)) }
  have hsub : r0.Sub (dbOf c Ev sv tv) :=
    ⟨Finset.insert_subset_insert _ (Finset.image_subset_image hM),
      Finset.insert_subset_insert _ (Finset.image_subset_image hM),
      Finset.insert_subset_insert _ (Finset.image_subset_image hM)⟩
  have hKS : KC (insert ((0 : ℕ), (0 : ℕ)) (M.image fun p => (c p.2, c p.1))) := by
    refine KC.insert ?_ ?_
    · intro f hf f' hf' h
      simp only [Finset.mem_image] at hf hf'
      obtain ⟨x, hx, rfl⟩ := hf
      obtain ⟨y, hy, rfl⟩ := hf'
      rw [hmat.2 hx hy (hc h)]
    · intro f hf h
      simp only [Finset.mem_image] at hf
      obtain ⟨x, -, rfl⟩ := hf
      exact absurd h (hc0 _)
  have hcons : r0.Consistent := by
    refine ⟨KC.insert ?_ ?_, hKS, hKS⟩
    · intro f hf f' hf' h
      simp only [Finset.mem_image] at hf hf'
      obtain ⟨x, hx, rfl⟩ := hf
      obtain ⟨y, hy, rfl⟩ := hf'
      rw [hmat.1 hx hy (hc h)]
    · intro f hf h
      simp only [Finset.mem_image] at hf
      obtain ⟨x, -, rfl⟩ := hf
      exact absurd h (hc0 _)
  obtain ⟨r, hr, h0r⟩ := exists_repair hsub hcons
  refine ⟨r, hr, fun p hp => ?_⟩
  simp only [matchOf, Finset.mem_filter]
  refine ⟨hM hp, h0r.1 ?_, h0r.2.1 ?_, h0r.2.2 ?_⟩ <;>
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)

/-- **The core of the proof of Lemma 7.2**: if `F` strictly decreases along the chain
`{{sv, i#tv}}` and every matching of `Ev` has at most `k` edges, then `GLB-CQA(g())` returns
`F {{sv, k#tv}}` on `dbOf c Ev sv tv` exactly when `Ev` has a matching with `k` edges. -/
theorem glbCqaEq_iff (p : Param)
    (hchain : ∀ i : ℕ, p.F (sv ::ₘ Multiset.replicate (i + 1) tv) <
      p.F (sv ::ₘ Multiset.replicate i tv))
    (k : ℕ) (hk : ∀ M ⊆ Ev, IsMatching M → M.card ≤ k) :
    GlbCqaEq p (dbOf c Ev sv tv) (p.F (sv ::ₘ Multiset.replicate k tv)) ↔
      ∃ M ⊆ Ev, IsMatching M ∧ M.card = k := by
  have hanti : StrictAnti fun i : ℕ => p.F (sv ::ₘ Multiset.replicate i tv) :=
    strictAnti_nat_of_succ_lt hchain
  constructor
  · rintro ⟨-, ⟨r, hr, hval⟩, -⟩
    refine ⟨matchOf c Ev tv r, matchOf_subset r, isMatching_matchOf (tv := tv) hc hr.2.1, ?_⟩
    rw [queryValue_eq hc hc0 p hr] at hval
    have hle := hk _ (matchOf_subset r) (isMatching_matchOf (tv := tv) hc hr.2.1)
    exact hanti.injective hval
  · rintro ⟨M, hM, hmat, hcard⟩
    refine ⟨fun r hr => embeddings_nonempty hc0 hr, ?_, ?_⟩
    · obtain ⟨r, hr, hMr⟩ := exists_repair_of_matching (sv := sv) (tv := tv) hc hc0 hM hmat
      refine ⟨r, hr, ?_⟩
      rw [queryValue_eq hc hc0 p hr]
      have h1 := Finset.card_le_card hMr
      have h2 := hk _ (matchOf_subset r) (isMatching_matchOf (tv := tv) hc hr.2.1)
      congr 3
      omega
    · rintro w ⟨r, hr, rfl⟩
      rw [queryValue_eq hc hc0 p hr]
      exact hanti.antitone (hk _ (matchOf_subset r) (isMatching_matchOf (tv := tv) hc hr.2.1))

end

end Lem72
