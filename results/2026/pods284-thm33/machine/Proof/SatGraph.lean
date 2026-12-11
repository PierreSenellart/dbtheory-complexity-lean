import Proof.Game
import CslibFrontier.Computability.Complexity.Problems.SharpSAT

/-!
# The graph of a CNF formula

Literal vertices `litVal u p` (one per variable `u` of `φ` and polarity `p`); base vertices
`2u` (one per variable) and `2c + 1` (one per clause index `c`), each with `K = 2v + 1` twins
`twinVal b k`. A literal is adjacent to the base vertex of its variable and to the base vertices
of the clauses containing it.
-/

set_option linter.deprecated false

namespace Proof

open Cslib.Logic.PL Cslib.Complexity

def litVal (u : ℕ) (p : Bool) : ℕ := 6 * u + if p then 3 else 0
def twinVal (b k : ℕ) : ℕ := 4 * Nat.pair b k

/-- The number of twins of each base vertex. -/
def Kc (φ : CNF ℕ) : ℕ := 2 * φ.numVars + 1

def litsL (φ : CNF ℕ) : List ℕ :=
  φ.distinctVars.flatMap fun u => [litVal u false, litVal u true]

def basesL (φ : CNF ℕ) : List ℕ :=
  φ.distinctVars.map (fun u => 2 * u) ++ (List.range φ.length).map fun c => 2 * c + 1

def twinsL (φ : CNF ℕ) : List ℕ :=
  (basesL φ).flatMap fun b => (List.range (Kc φ)).map (twinVal b)

def baseEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (φ.distinctVars.flatMap fun u => [(litVal u false, 2 * u), (litVal u true, 2 * u)]) ++
    (List.range φ.length).flatMap fun c => (φ.getD c []).map fun l => (litVal l.1 l.2, 2 * c + 1)

def edgesL (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (baseEdges φ).flatMap fun e => (List.range (Kc φ)).map fun k => (e.1, twinVal e.2 k)

def gdata (φ : CNF ℕ) (M : ℕ) : GData := ⟨litsL φ, twinsL φ, edgesL φ, M⟩

theorem litVal_inj {u u' : ℕ} {p p' : Bool} (h : litVal u p = litVal u' p') : u = u' ∧ p = p' := by
  unfold litVal at h
  cases p <;> cases p'
  · exact ⟨by simp at h; omega, rfl⟩
  · exfalso; simp at h; omega
  · exfalso; simp at h; omega
  · exact ⟨by simp at h; omega, rfl⟩

theorem litVal_mod (u : ℕ) (p : Bool) : litVal u p % 3 = 0 := by
  unfold litVal; cases p <;> simp <;> omega

theorem twinVal_inj {b b' k k' : ℕ} (h : twinVal b k = twinVal b' k') : b = b' ∧ k = k' := by
  unfold twinVal at h
  exact Nat.pair_eq_pair.1 (by omega)

theorem mem_litsL {φ : CNF ℕ} {a : ℕ} :
    a ∈ litsL φ ↔ ∃ u ∈ φ.distinctVars, ∃ p, a = litVal u p := by
  simp only [litsL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact ⟨u, hu, false, rfl⟩
    · exact ⟨u, hu, true, rfl⟩
  · rintro ⟨u, hu, p, rfl⟩
    cases p
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩

theorem mem_basesL {φ : CNF ℕ} {b : ℕ} :
    b ∈ basesL φ ↔ (∃ u ∈ φ.distinctVars, b = 2 * u) ∨ (∃ c < φ.length, b = 2 * c + 1) := by
  simp only [basesL, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩

theorem mem_twinsL {φ : CNF ℕ} {t : ℕ} :
    t ∈ twinsL φ ↔ ∃ b ∈ basesL φ, ∃ k < Kc φ, t = twinVal b k := by
  simp only [twinsL, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, hb, k, hk, rfl⟩; exact ⟨b, hb, k, hk, rfl⟩
  · rintro ⟨b, hb, k, hk, rfl⟩; exact ⟨b, hb, k, hk, rfl⟩

theorem mem_baseEdges {φ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ baseEdges φ ↔ (∃ u ∈ φ.distinctVars, ∃ p, e = (litVal u p, 2 * u)) ∨
      (∃ c < φ.length, ∃ l ∈ φ.getD c [], e = (litVal l.1 l.2, 2 * c + 1)) := by
  simp only [baseEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨u, hu, rfl | rfl⟩ | ⟨c, hc, l, hl, rfl⟩)
    · exact Or.inl ⟨u, hu, false, rfl⟩
    · exact Or.inl ⟨u, hu, true, rfl⟩
    · exact Or.inr ⟨c, hc, l, hl, rfl⟩
  · rintro (⟨u, hu, p, rfl⟩ | ⟨c, hc, l, hl, rfl⟩)
    · cases p
      · exact Or.inl ⟨u, hu, Or.inl rfl⟩
      · exact Or.inl ⟨u, hu, Or.inr rfl⟩
    · exact Or.inr ⟨c, hc, l, hl, rfl⟩

theorem mem_edgesL {φ : CNF ℕ} {a t : ℕ} :
    (a, t) ∈ edgesL φ ↔ ∃ b k, k < Kc φ ∧ t = twinVal b k ∧ (a, b) ∈ baseEdges φ := by
  simp only [edgesL, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, k, hk, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e.2, k, hk, rfl, he⟩
  · rintro ⟨b, k, hk, rfl, he⟩
    exact ⟨(a, b), he, k, hk, rfl⟩

theorem var_mem_distinctVars {φ : CNF ℕ} {c : ℕ} {l : Literal ℕ} (hc : c < φ.length)
    (hl : l ∈ φ.getD c []) : l.1 ∈ φ.distinctVars := by
  rw [CNF.mem_distinctVars, CNF.mem_vars]
  refine ⟨φ.getD c [], ?_, l.2, hl⟩
  rw [List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

theorem baseEdges_mem {φ : CNF ℕ} {e : ℕ × ℕ} (he : e ∈ baseEdges φ) :
    e.1 ∈ litsL φ ∧ e.2 ∈ basesL φ := by
  rcases mem_baseEdges.1 he with ⟨u, hu, p, rfl⟩ | ⟨c, hc, l, hl, rfl⟩
  · exact ⟨mem_litsL.2 ⟨u, hu, p, rfl⟩, mem_basesL.2 (Or.inl ⟨u, hu, rfl⟩)⟩
  · exact ⟨mem_litsL.2 ⟨l.1, var_mem_distinctVars hc hl, l.2, rfl⟩,
      mem_basesL.2 (Or.inr ⟨c, hc, rfl⟩)⟩

theorem gdata_wf (φ : CNF ℕ) (M : ℕ) : (gdata φ M).WF where
  lits3 a ha := by
    obtain ⟨u, -, p, rfl⟩ := mem_litsL.1 ha
    exact litVal_mod u p
  twins4 t ht := by
    obtain ⟨b, -, k, -, rfl⟩ := mem_twinsL.1 ht
    unfold twinVal; omega
  edges_mem e he := by
    obtain ⟨a, t⟩ := e
    obtain ⟨b, k, hk, rfl, hab⟩ := mem_edgesL.1 he
    exact ⟨(baseEdges_mem hab).1, mem_twinsL.2 ⟨b, (baseEdges_mem hab).2, k, hk, rfl⟩⟩

theorem card_litsL (φ : CNF ℕ) : (litsL φ).toFinset.card = 2 * φ.numVars := by
  classical
  have : (litsL φ).toFinset = (φ.distinctVars.toFinset ×ˢ (Finset.univ : Finset Bool)).image
      fun q => litVal q.1 q.2 := by
    ext a
    simp only [List.mem_toFinset, mem_litsL, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨u, hu, p, rfl⟩; exact ⟨u, p, hu, rfl⟩
    · rintro ⟨u, p, hu, rfl⟩; exact ⟨u, hu, p, rfl⟩
  rw [this, Finset.card_image_of_injective, Finset.card_product,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ), CNF.length_distinctVars]
  · simp; ring
  · rintro ⟨u, p⟩ ⟨u', p'⟩ h
    obtain ⟨rfl, rfl⟩ := litVal_inj h
    rfl

theorem card_basesL (φ : CNF ℕ) : (basesL φ).toFinset.card = φ.numVars + φ.length := by
  rw [List.toFinset_card_of_nodup, basesL, List.length_append, List.length_map,
    List.length_map, List.length_range, CNF.length_distinctVars]
  rw [basesL, List.nodup_append]
  refine ⟨(CNF.nodup_distinctVars φ).map (fun a b h => by omega),
    List.nodup_range.map (fun a b h => by omega), ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_range] at ha hb
  obtain ⟨u, -, rfl⟩ := ha
  obtain ⟨c, -, rfl⟩ := hb
  omega

theorem twinsL_toFinset (φ : CNF ℕ) : (twinsL φ).toFinset =
    ((basesL φ).toFinset ×ˢ Finset.range (Kc φ)).image fun q => twinVal q.1 q.2 := by
  ext t
  simp only [List.mem_toFinset, mem_twinsL, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨b, hb, k, hk, rfl⟩; exact ⟨b, k, ⟨hb, hk⟩, rfl⟩
  · rintro ⟨b, k, ⟨hb, hk⟩, rfl⟩; exact ⟨b, hb, k, hk, rfl⟩

theorem twinVal_injective : Function.Injective fun q : ℕ × ℕ => twinVal q.1 q.2 := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  obtain ⟨rfl, rfl⟩ := twinVal_inj h
  rfl

theorem card_twinsL (φ : CNF ℕ) :
    (twinsL φ).toFinset.card = Kc φ * (φ.numVars + φ.length) := by
  rw [twinsL_toFinset, Finset.card_image_of_injective _ twinVal_injective, Finset.card_product,
    card_basesL, Finset.card_range]
  ring

/-- Base vertices not adjacent to `X`. -/
def freeB (φ : CNF ℕ) (X : Finset ℕ) : Finset ℕ :=
  (basesL φ).toFinset.filter fun b => ∀ a ∈ X, (a, b) ∉ baseEdges φ

/-- Twin vertices not adjacent to `X`. -/
def freeT (φ : CNF ℕ) (X : Finset ℕ) : Finset ℕ :=
  (twinsL φ).toFinset.filter fun t => ∀ a ∈ X, (a, t) ∉ edgesL φ

theorem card_freeT (φ : CNF ℕ) (X : Finset ℕ) :
    (freeT φ X).card = Kc φ * (freeB φ X).card := by
  have : freeT φ X = (freeB φ X ×ˢ Finset.range (Kc φ)).image fun q => twinVal q.1 q.2 := by
    ext t
    simp only [freeT, freeB, Finset.mem_filter, twinsL_toFinset, Finset.mem_image,
      Finset.mem_product, Finset.mem_range, Prod.exists, List.mem_toFinset]
    constructor
    · rintro ⟨⟨b, k, ⟨hb, hk⟩, rfl⟩, h⟩
      refine ⟨b, k, ⟨⟨hb, fun a ha hab => h a ha (mem_edgesL.2 ⟨b, k, hk, rfl, hab⟩)⟩, hk⟩, rfl⟩
    · rintro ⟨b, k, ⟨⟨hb, h⟩, hk⟩, rfl⟩
      refine ⟨⟨b, k, ⟨hb, hk⟩, rfl⟩, fun a ha hat => ?_⟩
      obtain ⟨b', k', -, heq, hab⟩ := mem_edgesL.1 hat
      obtain ⟨rfl, rfl⟩ := twinVal_inj heq
      exact h a ha hab
  rw [this, Finset.card_image_of_injective _ twinVal_injective, Finset.card_product,
    Finset.card_range]
  ring

/-- The set of true literals of `σ`. -/
def Xs (φ : CNF ℕ) (σ : ℕ → Bool) : Finset ℕ :=
  (φ.distinctVars.map fun u => litVal u (σ u)).toFinset

theorem mem_Xs {φ : CNF ℕ} {σ : ℕ → Bool} {a : ℕ} :
    a ∈ Xs φ σ ↔ ∃ u ∈ φ.distinctVars, a = litVal u (σ u) := by
  simp [Xs, eq_comm]

theorem litVal_mem_Xs {φ : CNF ℕ} {σ : ℕ → Bool} {u : ℕ} {p : Bool} :
    litVal u p ∈ Xs φ σ ↔ u ∈ φ.distinctVars ∧ σ u = p := by
  rw [mem_Xs]
  constructor
  · rintro ⟨u', hu', h⟩
    obtain ⟨rfl, rfl⟩ := litVal_inj h
    exact ⟨hu', rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, rfl⟩

theorem card_Xs (φ : CNF ℕ) (σ : ℕ → Bool) : (Xs φ σ).card = φ.numVars := by
  rw [Xs, List.toFinset_card_of_nodup, List.length_map, CNF.length_distinctVars]
  exact (CNF.nodup_distinctVars φ).map_on fun u _ u' _ h => (litVal_inj h).1

theorem Xs_subset (φ : CNF ℕ) (σ : ℕ → Bool) : Xs φ σ ⊆ (litsL φ).toFinset := by
  intro a ha
  obtain ⟨u, hu, rfl⟩ := mem_Xs.1 ha
  exact List.mem_toFinset.2 (mem_litsL.2 ⟨u, hu, σ u, rfl⟩)

theorem Xs_congr {φ : CNF ℕ} {σ τ : ℕ → Bool} (h : ∀ u ∈ φ.distinctVars, σ u = τ u) :
    Xs φ σ = Xs φ τ := by
  unfold Xs
  congr 1
  exact List.map_congr_left fun u hu => by rw [h u hu]

theorem freeB_eq_empty_iff {φ : CNF ℕ} {X : Finset ℕ} :
    freeB φ X = ∅ ↔ ∀ b ∈ basesL φ, ∃ a ∈ X, (a, b) ∈ baseEdges φ := by
  rw [freeB, Finset.filter_eq_empty_iff]
  simp only [List.mem_toFinset]
  constructor
  · intro h b hb
    by_contra hc
    push_neg at hc
    exact h hb hc
  · intro h b hb hc
    obtain ⟨a, ha, hab⟩ := h b hb
    exact hc a ha hab

theorem freeB_Xs {φ : CNF ℕ} {σ : ℕ → Bool} : freeB φ (Xs φ σ) = ∅ ↔ φ.eval σ = true := by
  rw [freeB_eq_empty_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨a, ha, hab⟩ := h (2 * i + 1) (mem_basesL.2 (Or.inr ⟨i, hi, rfl⟩))
    rcases mem_baseEdges.1 hab with ⟨u, -, p, he⟩ | ⟨c', hc', l, hl, he⟩
    · simp only [Prod.mk.injEq] at he; omega
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hcc⟩ := he
      have : c' = i := by omega
      subst this
      rw [Clause.eval_eq_true_iff]
      rw [litVal_mem_Xs] at ha
      refine ⟨l, ?_, ha.2⟩
      rwa [List.getD_eq_getElem _ _ hc'] at hl
  · intro h b hb
    rcases mem_basesL.1 hb with ⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨litVal u (σ u), mem_Xs.2 ⟨u, hu, rfl⟩,
        mem_baseEdges.2 (Or.inl ⟨u, hu, σ u, rfl⟩)⟩
    · have := h (φ[c]) (List.getElem_mem hc)
      rw [Clause.eval_eq_true_iff] at this
      obtain ⟨l, hl, hσ⟩ := this
      have hl' : l ∈ φ.getD c [] := by rwa [List.getD_eq_getElem _ _ hc]
      refine ⟨litVal l.1 l.2, litVal_mem_Xs.2 ⟨var_mem_distinctVars hc hl', hσ⟩,
        mem_baseEdges.2 (Or.inr ⟨c, hc, l, hl', rfl⟩)⟩

/-- A dominating set of `v` literals is the set of true literals of an assignment. -/
theorem exists_Xs {φ : CNF ℕ} {X : Finset ℕ} (hX : X ⊆ (litsL φ).toFinset)
    (hcard : X.card = φ.numVars) (hfree : freeB φ X = ∅) : ∃ σ, X = Xs φ σ := by
  classical
  rw [freeB_eq_empty_iff] at hfree
  have hvar : ∀ a ∈ X, ∃ u ∈ φ.distinctVars, ∃ p, a = litVal u p := fun a ha =>
    mem_litsL.1 (List.mem_toFinset.1 (hX ha))
  have hone : ∀ u ∈ φ.distinctVars, ∃ p, litVal u p ∈ X := by
    intro u hu
    obtain ⟨a, ha, hab⟩ := hfree (2 * u) (mem_basesL.2 (Or.inl ⟨u, hu, rfl⟩))
    rcases mem_baseEdges.1 hab with ⟨u', -, p, he⟩ | ⟨c, -, l, -, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, h⟩ := he
      have : u' = u := by omega
      subst this
      exact ⟨p, ha⟩
    · simp only [Prod.mk.injEq] at he; omega
  -- the variable of a literal value
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := X) (t := φ.distinctVars.toFinset)
    (fun a _ => a / 6) (fun a ha => by
      obtain ⟨u, hu, p, rfl⟩ := hvar a ha
      rw [List.mem_toFinset]
      convert hu using 1
      unfold litVal; cases p <;> simp <;> omega)
    (fun u hu => by
      obtain ⟨p, hp⟩ := hone u (List.mem_toFinset.1 hu)
      exact ⟨_, hp, by unfold litVal; cases p <;> simp <;> omega⟩)
    (by rw [hcard, List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ),
      CNF.length_distinctVars])
  have hatmost : ∀ u, litVal u false ∈ X → litVal u true ∈ X → False := by
    intro u h1 h2
    have := hinj h1 h2 (by unfold litVal; simp; omega)
    have := (litVal_inj this).2
    simp at this
  refine ⟨fun u => decide (litVal u true ∈ X), ?_⟩
  ext a
  rw [mem_Xs]
  constructor
  · intro ha
    obtain ⟨u, hu, p, rfl⟩ := hvar a ha
    refine ⟨u, hu, ?_⟩
    cases p
    · have : litVal u true ∉ X := fun h => hatmost u ha h
      simp [this]
    · simp [ha]
  · rintro ⟨u, hu, rfl⟩
    by_cases h : litVal u true ∈ X
    · simp [h]
    · obtain ⟨p, hp⟩ := hone u hu
      cases p
      · simpa [h] using hp
      · exact absurd hp h

/-- **Satisfying assignments are the dominating sets of `v` literals.** -/
theorem card_dominating (φ : CNF ℕ) :
    ((litsL φ).toFinset.powerset.filter fun X => X.card = φ.numVars ∧ freeB φ X = ∅).card =
      SharpSAT φ := by
  classical
  symm
  unfold SharpSAT CNF.modelCount
  refine Finset.card_bij (fun τ _ => Xs φ (φ.extendAssignment τ)) ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_powerset.2 (Xs_subset _ _), card_Xs _ _, freeB_Xs.2 hτ.2⟩
  · intro τ₁ _ τ₂ _ h
    funext ⟨u, hu⟩
    have hu' : u ∈ φ.distinctVars := CNF.mem_distinctVars.2 (List.mem_toFinset.1 hu)
    have h1 : litVal u (φ.extendAssignment τ₁ u) ∈ Xs φ (φ.extendAssignment τ₂) := by
      rw [← h]; exact mem_Xs.2 ⟨u, hu', rfl⟩
    rw [litVal_mem_Xs] at h1
    have := h1.2
    rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.1 hu),
      CNF.extendAssignment_of_mem _ (List.mem_toFinset.1 hu)] at this
    exact this.symm
  · intro X hX
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    obtain ⟨σ, rfl⟩ := exists_Xs hX.1 hX.2.1 hX.2.2
    have hagree : ∀ u ∈ φ.distinctVars, φ.extendAssignment (fun v => σ v) u = σ u := by
      intro u hu
      exact CNF.extendAssignment_of_mem _ (CNF.mem_distinctVars.1 hu)
    refine ⟨fun v => σ v, ?_, Xs_congr hagree⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [CNF.eval_extendAssignment_restrict]
    exact freeB_Xs.1 hX.2.2

end Proof
