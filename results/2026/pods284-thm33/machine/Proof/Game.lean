import Proof.Embed

/-!
# The databases of the reduction and their pivotal sets
-/

set_option linter.deprecated false

namespace Proof

open Problem

variable {Q : CQ} (w : Wit Q)

/-- `R(a)`. -/
def Wit.Fi (a : ℕ) : Fact := w.F w.R a 0
/-- `T(b)`. -/
def Wit.Fj (b : ℕ) : Fact := w.F w.T 0 b

theorem Wit.Fi_inj {a a' : ℕ} (h : w.Fi a = w.Fi a') : a = a' := w.FR_inj h
theorem Wit.Fj_inj {b b' : ℕ} (h : w.Fj b = w.Fj b') : b = b' := w.FT_inj h
theorem Wit.Fi_ne_Fj (a b : ℕ) : w.Fi a ≠ w.Fj b := fun h =>
  w.relR_ne_relT (congrArg Prod.fst h)
@[simp] theorem Wit.Fi_fst (a : ℕ) : (w.Fi a).1 = w.R.rel := rfl
@[simp] theorem Wit.Fj_fst (b : ℕ) : (w.Fj b).1 = w.T.rel := rfl

/-- The graph part of an instance: literal vertices (`R`-values), twin vertices (`T`-values),
the edges between them, and the number `M` of killers. -/
structure GData where
  lits : List ℕ
  twins : List ℕ
  edges : List (ℕ × ℕ)
  M : ℕ

/-- Well-formedness: literal values are `0 mod 3`, twin values `0 mod 4`, and edges join them. -/
structure GData.WF (g : GData) : Prop where
  lits3 : ∀ a ∈ g.lits, a % 3 = 0
  twins4 : ∀ b ∈ g.twins, b % 4 = 0
  edges_mem : ∀ e ∈ g.edges, e.1 ∈ g.lits ∧ e.2 ∈ g.twins

/-- The killer values `3m + 2`. -/
def killers (M : ℕ) : List ℕ := (List.range M).map fun m => 3 * m + 2

/-- All edges: the graph, `(1, 1)` (the fact `f = R(1)` and its partner `T(1)`), and the killers
joined to the exogenous `T(2)`. -/
def GData.E (g : GData) : List (ℕ × ℕ) :=
  g.edges ++ (1, 1) :: (killers g.M).map fun k => (k, 2)

/-- The atoms other than `R` and `T`. -/
def Wit.others : List Atom := Q.body.filter fun a => a.rel ≠ w.R.rel ∧ a.rel ≠ w.T.rel

/-- The instance of the reduction. -/
def Wit.inst (g : GData) : Instance where
  endo := (1 :: (killers g.M ++ g.lits)).map w.Fi ++ (1 :: g.twins).map w.Fj
  exo := w.Fj 2 :: g.E.flatMap fun e => w.others.map fun atm => w.F atm e.1 e.2
  fact := w.Fi 1

theorem mem_killers {M k : ℕ} : k ∈ killers M ↔ ∃ m < M, k = 3 * m + 2 := by
  simp [killers, eq_comm]

theorem killers_mod {M k : ℕ} (h : k ∈ killers M) : k % 3 = 2 := by
  obtain ⟨m, -, rfl⟩ := mem_killers.1 h; omega

theorem Wit.mem_endo (g : GData) (x : Fact) :
    x ∈ (w.inst g).endo ↔ (∃ a, (a = 1 ∨ a ∈ killers g.M ∨ a ∈ g.lits) ∧ x = w.Fi a) ∨
      (∃ b, (b = 1 ∨ b ∈ g.twins) ∧ x = w.Fj b) := by
  simp only [Wit.inst, List.mem_append, List.mem_map, List.mem_cons]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, by simpa using ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, by simpa using ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

theorem Wit.mem_exo (g : GData) (x : Fact) :
    x ∈ (w.inst g).exo ↔ x = w.Fj 2 ∨ ∃ e ∈ g.E, ∃ atm ∈ w.others, x = w.F atm e.1 e.2 := by
  simp only [Wit.inst, List.mem_cons, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | ⟨e, he, atm, hatm, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, atm, hatm, rfl⟩
  · rintro (h | ⟨e, he, atm, hatm, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, atm, hatm, rfl⟩

theorem Wit.mem_others {atm : Atom} :
    atm ∈ w.others ↔ atm ∈ Q.body ∧ atm.rel ≠ w.R.rel ∧ atm.rel ≠ w.T.rel := by
  simp [Wit.others]

theorem Wit.exo_rel_R (g : GData) {x : Fact} (hx : x ∈ (w.inst g).exo) : x.1 ≠ w.R.rel := by
  rcases (w.mem_exo g x).1 hx with rfl | ⟨e, -, atm, hatm, rfl⟩
  · exact fun h => w.relR_ne_relT h.symm
  · exact ((w.mem_others).1 hatm).2.1

theorem Wit.Fj_mem_exo_iff (g : GData) (b : ℕ) : w.Fj b ∈ (w.inst g).exo ↔ b = 2 := by
  constructor
  · intro h
    rcases (w.mem_exo g _).1 h with h | ⟨e, -, atm, hatm, he⟩
    · exact w.Fj_inj h
    · exact absurd (congrArg Prod.fst he).symm ((w.mem_others).1 hatm).2.2
  · rintro rfl
    exact (w.mem_exo g _).2 (Or.inl rfl)

theorem Wit.Fi_not_mem_exo (g : GData) (a : ℕ) : w.Fi a ∉ (w.inst g).exo := fun h =>
  w.exo_rel_R g h rfl

/-- Satisfaction of `C ∪ Dˣ` for a set `C` of endogenous facts. -/
theorem Wit.sat_inst (g : GData) (C : Finset Fact) (hC : C ⊆ (w.inst g).endo.toFinset) :
    SatD Q (C ∪ (w.inst g).exo.toFinset) ↔
      ∃ e ∈ g.E, w.Fi e.1 ∈ C ∧ (w.Fj e.2 ∈ C ∨ e.2 = 2) := by
  have hCm : ∀ x ∈ C, (∃ a, x = w.Fi a) ∨ (∃ b, x = w.Fj b) := by
    intro x hx
    rcases (w.mem_endo g x).1 (List.mem_toFinset.1 (hC hx)) with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  rw [w.sat_iff g.E.toFinset]
  · simp only [List.mem_toFinset, Finset.mem_union]
    refine exists_congr fun e => and_congr_right fun _ => and_congr ?_ ?_
    · exact or_iff_left (w.Fi_not_mem_exo g _)
    · rw [show w.F w.T 0 e.2 = w.Fj e.2 from rfl, w.Fj_mem_exo_iff]
  · intro e he atm hatm h1 h2
    refine Finset.mem_union_right _ (List.mem_toFinset.2 ((w.mem_exo g _).2 (Or.inr
      ⟨e, List.mem_toFinset.1 he, atm, (w.mem_others).2 ⟨hatm, h1, h2⟩, rfl⟩)))
  · intro x hx hrel
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases hCm x hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact absurd hrel w.relR_ne_relS
      · exact absurd hrel w.relT_ne_relS
    · rcases (w.mem_exo g x).1 (List.mem_toFinset.1 hx) with rfl | ⟨e, he, atm, hatm, rfl⟩
      · exact absurd hrel w.relT_ne_relS
      · have := w.uniq _ ((w.mem_others).1 hatm).1 _ w.hS hrel
        subst this
        exact ⟨e, List.mem_toFinset.2 he, rfl⟩
  · intro x hx hrel
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases hCm x hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨a, 0, rfl⟩
      · exact absurd hrel.symm w.relR_ne_relT
    · exact absurd hrel (w.exo_rel_R g (List.mem_toFinset.1 hx))
  · intro x hx hrel
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases hCm x hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact absurd hrel w.relR_ne_relT
      · exact ⟨0, b, rfl⟩
    · rcases (w.mem_exo g x).1 (List.mem_toFinset.1 hx) with rfl | ⟨e, he, atm, hatm, rfl⟩
      · exact ⟨0, 2, rfl⟩
      · exact absurd hrel ((w.mem_others).1 hatm).2.2

theorem mem_E {g : GData} {e : ℕ × ℕ} :
    e ∈ g.E ↔ e ∈ g.edges ∨ e = (1, 1) ∨ ∃ k ∈ killers g.M, e = (k, 2) := by
  simp only [GData.E, List.mem_append, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | h | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  · rintro (h | h | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

theorem Wit.fact_mem_endo (g : GData) : w.Fi 1 ∈ (w.inst g).endo.toFinset :=
  List.mem_toFinset.2 ((w.mem_endo g _).2 (Or.inl ⟨1, Or.inl rfl, rfl⟩))

/-- **Pivotal sets.** -/
theorem Wit.piv_iff (g : GData) (hg : g.WF) (C : Finset Fact)
    (hC : C ⊆ (w.inst g).endo.toFinset.erase (w.Fi 1)) :
    (¬ SatD Q (C ∪ (w.inst g).exo.toFinset) ∧
        SatD Q (insert (w.Fi 1) C ∪ (w.inst g).exo.toFinset)) ↔
      (∀ k ∈ killers g.M, w.Fi k ∉ C) ∧ (∀ e ∈ g.edges, ¬ (w.Fi e.1 ∈ C ∧ w.Fj e.2 ∈ C)) ∧
        w.Fj 1 ∈ C := by
  have hC' : C ⊆ (w.inst g).endo.toFinset := hC.trans (Finset.erase_subset _ _)
  have hfC : w.Fi 1 ∉ C := fun h => by simpa using hC h
  have hins : insert (w.Fi 1) C ⊆ (w.inst g).endo.toFinset :=
    Finset.insert_subset (w.fact_mem_endo g) hC'
  rw [w.sat_inst g C hC', w.sat_inst g _ hins]
  have hFj : ∀ b, w.Fj b ∈ insert (w.Fi 1) C ↔ w.Fj b ∈ C := fun b => by
    rw [Finset.mem_insert]
    exact or_iff_right (fun h => w.Fi_ne_Fj 1 b h.symm)
  have hFi : ∀ a, w.Fi a ∈ insert (w.Fi 1) C ↔ a = 1 ∨ w.Fi a ∈ C := fun a => by
    rw [Finset.mem_insert]
    exact or_congr_left ⟨fun h => w.Fi_inj h, fun h => h ▸ rfl⟩
  simp only [hFj, hFi]
  constructor
  · rintro ⟨h1, e, he, ha, hb⟩
    refine ⟨fun k hk hkC => h1 ⟨(k, 2), mem_E.2 (Or.inr (Or.inr ⟨k, hk, rfl⟩)), hkC,
      Or.inr rfl⟩, fun e he' hh => h1 ⟨e, mem_E.2 (Or.inl he'), hh.1, Or.inl hh.2⟩, ?_⟩
    rcases ha with ha | ha
    · rcases mem_E.1 he with he | rfl | ⟨k, hk, rfl⟩
      · have := hg.lits3 _ (hg.edges_mem e he).1; omega
      · simpa using hb
      · have := killers_mod hk; simp at ha; omega
    · exact absurd ⟨e, he, ha, hb⟩ h1
  · rintro ⟨hk, hed, h1⟩
    refine ⟨?_, ⟨(1, 1), mem_E.2 (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl h1⟩⟩
    rintro ⟨e, he, ha, hb⟩
    rcases mem_E.1 he with he | rfl | ⟨k, hk', rfl⟩
    · rcases hb with hb | hb
      · exact hed e he ⟨ha, hb⟩
      · have := hg.twins4 _ (hg.edges_mem e he).2; omega
    · exact hfC ha
    · exact hk k hk' ha

theorem Wit.Fi_injective : Function.Injective w.Fi := fun _ _ h => w.Fi_inj h
theorem Wit.Fj_injective : Function.Injective w.Fj := fun _ _ h => w.Fj_inj h

theorem killers_nodup (M : ℕ) : (killers M).Nodup :=
  (List.nodup_range).map (fun a b h => by omega)

theorem length_killers (M : ℕ) : (killers M).length = M := by simp [killers]

theorem Wit.card_endo (g : GData) (hg : g.WF) :
    (w.inst g).endo.toFinset.card = g.lits.toFinset.card + g.twins.toFinset.card + g.M + 2 := by
  classical
  have h1 : (w.inst g).endo.toFinset =
      (insert 1 ((killers g.M).toFinset ∪ g.lits.toFinset)).image w.Fi ∪
        (insert 1 g.twins.toFinset).image w.Fj := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      w.mem_endo]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨a, by tauto, rfl⟩
      · exact Or.inr ⟨b, hb, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨a, by tauto, rfl⟩
      · exact Or.inr ⟨b, hb, rfl⟩
  rw [h1, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ w.Fi_injective,
    Finset.card_image_of_injective _ w.Fj_injective, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
    List.toFinset_card_of_nodup (killers_nodup _), length_killers]
  · ring
  · rw [Finset.disjoint_left]
    intro a h1 h2
    have := killers_mod (List.mem_toFinset.1 h1)
    have := hg.lits3 _ (List.mem_toFinset.1 h2)
    omega
  · intro h
    have := hg.twins4 _ (List.mem_toFinset.1 h); omega
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · have := killers_mod (List.mem_toFinset.1 h); omega
    · have := hg.lits3 _ (List.mem_toFinset.1 h); omega
  · rw [Finset.disjoint_left]
    rintro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    exact w.Fi_ne_Fj a b hb.symm

/-- **The pivotal count of the instance** as a sum over independent pairs. -/
theorem Wit.pivCount_inst (g : GData) (hg : g.WF) :
    pivCount Q (w.inst g).endo.toFinset (w.inst g).exo.toFinset (w.inst g).fact =
      ∑ X ∈ g.lits.toFinset.powerset, ∑ Y ∈ g.twins.toFinset.powerset,
        if (∀ a ∈ X, ∀ b ∈ Y, (a, b) ∉ g.edges) then
          (X.card + Y.card + 1).factorial *
            (g.lits.toFinset.card + g.twins.toFinset.card + g.M - X.card - Y.card).factorial
        else 0 := by
  classical
  unfold pivCount
  refine Eq.trans ?_ (Finset.sum_product' (s := g.lits.toFinset.powerset)
    (t := g.twins.toFinset.powerset) (f := fun X Y => if (∀ a ∈ X, ∀ b ∈ Y, (a, b) ∉ g.edges) then
          (X.card + Y.card + 1).factorial *
            (g.lits.toFinset.card + g.twins.toFinset.card + g.M - X.card - Y.card).factorial
        else 0))
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  set LA := g.lits.toFinset
  set TB := g.twins.toFinset
  set Dn := (w.inst g).endo.toFinset
  have hf : (w.inst g).fact = w.Fi 1 := rfl
  rw [hf]
  have hLA : ∀ a ∈ LA, a % 3 = 0 := fun a ha => hg.lits3 a (List.mem_toFinset.1 ha)
  have hTB : ∀ b ∈ TB, b % 4 = 0 := fun b hb => hg.twins4 b (List.mem_toFinset.1 hb)
  let i : Finset ℕ × Finset ℕ → Finset Fact := fun p =>
    insert (w.Fj 1) (p.1.image w.Fi ∪ p.2.image w.Fj)
  let j : Finset Fact → Finset ℕ × Finset ℕ := fun C =>
    (LA.filter fun a => w.Fi a ∈ C, TB.filter fun b => w.Fj b ∈ C)
  have hmem_i : ∀ p : Finset ℕ × Finset ℕ, ∀ x, x ∈ i p ↔
      x = w.Fj 1 ∨ (∃ a ∈ p.1, x = w.Fi a) ∨ (∃ b ∈ p.2, x = w.Fj b) := by
    intro p x
    simp only [i, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    · rintro (h | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
  have hFi_i : ∀ p : Finset ℕ × Finset ℕ, ∀ a, w.Fi a ∈ i p ↔ a ∈ p.1 := by
    intro p a
    rw [hmem_i]
    constructor
    · rintro (h | ⟨a', ha', h⟩ | ⟨b, -, h⟩)
      · exact absurd h (w.Fi_ne_Fj _ _)
      · exact (w.Fi_inj h) ▸ ha'
      · exact absurd h (w.Fi_ne_Fj _ _)
    · intro h; exact Or.inr (Or.inl ⟨a, h, rfl⟩)
  have hFj_i : ∀ p : Finset ℕ × Finset ℕ, ∀ b, w.Fj b ∈ i p ↔ b = 1 ∨ b ∈ p.2 := by
    intro p b
    rw [hmem_i]
    constructor
    · rintro (h | ⟨a, -, h⟩ | ⟨b', hb', h⟩)
      · exact Or.inl (w.Fj_inj h)
      · exact absurd h.symm (w.Fi_ne_Fj _ _)
      · exact Or.inr ((w.Fj_inj h) ▸ hb')
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨b, h, rfl⟩)
  have hsub_i : ∀ p ∈ LA.powerset ×ˢ TB.powerset, i p ⊆ Dn.erase (w.Fi 1) := by
    intro p hp x hx
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_erase]
    rcases (hmem_i p x).1 hx with rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨(w.Fi_ne_Fj _ _).symm, List.mem_toFinset.2 ((w.mem_endo g _).2
        (Or.inr ⟨1, Or.inl rfl, rfl⟩))⟩
    · refine ⟨fun h => ?_, List.mem_toFinset.2 ((w.mem_endo g _).2
        (Or.inl ⟨a, Or.inr (Or.inr (List.mem_toFinset.1 (hp.1 ha))), rfl⟩))⟩
      have := w.Fi_inj h; have := hLA a (hp.1 ha); omega
    · exact ⟨(w.Fi_ne_Fj _ _).symm, List.mem_toFinset.2 ((w.mem_endo g _).2
        (Or.inr ⟨b, Or.inr (List.mem_toFinset.1 (hp.2 hb)), rfl⟩))⟩
  refine Finset.sum_nbij' i j ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have hp1 := hp.1
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp1
    refine ⟨Finset.mem_powerset.2 (hsub_i p hp.1), (w.piv_iff g hg _ (hsub_i p hp.1)).2
      ⟨fun k hk h => ?_, fun e he h => ?_, (hFj_i p 1).2 (Or.inl rfl)⟩⟩
    · rw [hFi_i] at h
      have := killers_mod hk; have := hLA k (hp1.1 h); omega
    · rw [hFi_i, hFj_i] at h
      rcases h.2 with h2 | h2
      · have := hg.twins4 _ (hg.edges_mem e he).2; omega
      · exact hp.2 e.1 h.1 e.2 h2 he
  · intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    have hpiv := (w.piv_iff g hg C hC.1).1 hC.2
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, ?_⟩
    intro a ha b hb he
    rw [Finset.mem_filter] at ha hb
    exact hpiv.2.1 (a, b) he ⟨ha.2, hb.2⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    refine Prod.ext ?_ ?_
    · ext a
      simp only [j, Finset.mem_filter, hFi_i]
      exact ⟨fun h => h.2, fun h => ⟨hp.1.1 h, h⟩⟩
    · ext b
      simp only [j, Finset.mem_filter, hFj_i]
      constructor
      · rintro ⟨hb, rfl | h⟩
        · have := hTB 1 hb; omega
        · exact h
      · intro h; exact ⟨hp.1.2 h, Or.inr h⟩
  · intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    have hpiv := (w.piv_iff g hg C hC.1).1 hC.2
    ext x
    rw [hmem_i]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact hpiv.2.2
      · exact (Finset.mem_filter.1 ha).2
      · exact (Finset.mem_filter.1 hb).2
    · intro hx
      have hx' := hC.1 hx
      rw [Finset.mem_erase] at hx'
      rcases (w.mem_endo g x).1 (List.mem_toFinset.1 hx'.2) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · rcases ha with rfl | ha | ha
        · exact absurd rfl hx'.1
        · exact absurd hx (hpiv.1 a ha)
        · exact Or.inr (Or.inl ⟨a, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, hx⟩, rfl⟩)
      · rcases hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨b, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hb, hx⟩, rfl⟩)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    have hcard : (i p).card = p.1.card + p.2.card + 1 := by
      simp only [i]
      rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ w.Fi_injective,
        Finset.card_image_of_injective _ w.Fj_injective]
      · rw [Finset.disjoint_left]
        rintro x hx hx'
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
        exact w.Fi_ne_Fj a b hb.symm
      · intro h
        rcases Finset.mem_union.1 h with h | h
        · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
          exact w.Fi_ne_Fj _ _ ha
        · obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 h
          have := w.Fj_inj hb'; subst this
          have := hTB 1 (hp.1.2 hb); omega
    rw [hcard, w.card_endo g hg]
    have e1 : LA.card = g.lits.toFinset.card := rfl
    have e2 : TB.card = g.twins.toFinset.card := rfl
    congr 2
    omega

end Proof
