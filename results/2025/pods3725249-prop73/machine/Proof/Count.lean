import Proof.Models
import Proof.Construction
import Mathlib

/-! # The value of `count` on the instances `inst (φ, i)` -/

namespace Proof

open Problem Cslib.Logic.PL Finset

/-- The pattern `C(x₁,p₁,x₂,p₂,x₃,p₃) ∧ L(x₁,p₁) ∧ L(x₂,p₂) ∧ L(x₃,p₃)` is matched in `S`. -/
def Bad (S : Finset Fact) : Prop :=
  ∃ x₁ p₁ x₂ p₂ x₃ p₃ : ℕ, (⟨0, [x₁, p₁, x₂, p₂, x₃, p₃]⟩ : Fact) ∈ S ∧ lfact x₁ p₁ ∈ S ∧
    lfact x₂ p₂ ∈ S ∧ lfact x₃ p₃ ∈ S

theorem models_q0 (S : Finset Fact) : Models S q0 ↔ (∃ z, (⟨2, [z]⟩ : Fact) ∈ S) ∧ Bad S := by
  rw [models_iff]
  simp only [q0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.apply, List.map_cons, List.map_nil, Term.apply, Bad, lfact]
  constructor
  · rintro ⟨g, h0, h1, h2, h3, h4⟩
    exact ⟨⟨g 6, h4⟩, g 0, g 1, g 2, g 3, g 4, g 5, h0, h1, h2, h3⟩
  · rintro ⟨⟨z, hz⟩, x₁, p₁, x₂, p₂, x₃, p₃, h0, h1, h2, h3⟩
    refine ⟨fun k => [x₁, p₁, x₂, p₂, x₃, p₃, z].getD k 0, ?_⟩
    simpa using ⟨h0, h1, h2, h3, hz⟩

@[simp] theorem lfact_inj {v p v' p' : ℕ} : lfact v p = lfact v' p' ↔ v = v' ∧ p = p' := by
  simp [lfact]

@[simp] theorem lfact_rel (v p : ℕ) : (lfact v p).rel = 1 := rfl
@[simp] theorem mu_rel : mu.rel = 2 := rfl
@[simp] theorem clauseFact_rel (c : Clause ℕ) : (clauseFact c).rel = 0 := rfl
@[simp] theorem pairFact_rel (v : ℕ) : (pairFact v).rel = 0 := rfl
@[simp] theorem dummyClause_rel (k : ℕ) : (dummyClause k).rel = 0 := rfl

variable (φ : CNF ℕ) (i : ℕ)

/-- The `L`-facts of the variables. -/
def Aset : Finset Fact := (varFacts φ).toFinset
/-- The dummy facts. -/
def Dset : Finset Fact := (dummyFacts i).toFinset
/-- The endogenous facts other than `μ`. -/
def Eset : Finset Fact := Aset φ ∪ Dset i

theorem mem_Aset {f : Fact} : f ∈ Aset φ ↔ ∃ v ∈ φ.vars, ∃ p, (p = 0 ∨ p = 1) ∧ f = lfact v p := by
  simp only [Aset, varFacts, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, hv, h | h⟩
    · exact ⟨v, hv, 0, Or.inl rfl, h⟩
    · exact ⟨v, hv, 1, Or.inr rfl, h⟩
  · rintro ⟨v, hv, p, hp | hp, rfl⟩ <;> subst hp
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩

theorem mem_Dset {f : Fact} : f ∈ Dset i ↔ ∃ k < i, f = lfact k 2 := by
  simp only [Dset, dummyFacts, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem rel_of_mem_Eset {f : Fact} (hf : f ∈ Eset φ i) : f.rel = 1 := by
  rcases Finset.mem_union.mp hf with h | h
  · obtain ⟨v, -, p, -, rfl⟩ := (mem_Aset φ).mp h; rfl
  · obtain ⟨k, -, rfl⟩ := (mem_Dset i).mp h; rfl

theorem endo_eq : (inst (φ, i)).endo = insert mu (Eset φ i) := by
  ext f
  simp only [inst, endoList, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.mem_singleton, Finset.mem_insert, Eset, Aset, Dset]
  tauto

theorem mu_not_mem_Eset : mu ∉ Eset φ i := fun h => by
  have := rel_of_mem_Eset φ i h; simp at this

theorem mem_exo {f : Fact} : f ∈ (inst (φ, i)).exo ↔
    (∃ c ∈ nonemptyClauses φ, f = clauseFact c) ∨ (∃ v ∈ φ.vars, f = pairFact v) ∨
      (∃ k < i, f = dummyClause k) := by
  simp only [inst, exoList, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  · rintro (⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · exact Or.inr ⟨k, hk, rfl⟩

theorem rel_of_mem_exo {f : Fact} (hf : f ∈ (inst (φ, i)).exo) : f.rel = 0 := by
  rcases (mem_exo φ i).mp hf with ⟨c, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨k, -, rfl⟩ <;> rfl

theorem valid_inst : Valid q0 (inst (φ, i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro f hf hf'
    have h0 := rel_of_mem_exo φ i hf'
    rw [endo_eq, Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · simp at h0
    · have := rel_of_mem_Eset φ i hf; omega
  · rw [endo_eq]; exact Finset.mem_insert_self _ _
  · rw [models_q0]
    rintro ⟨⟨z, hz⟩, -⟩
    have := rel_of_mem_exo φ i hz
    simp at this

theorem bad_insert_mu (S : Finset Fact) : Bad (insert mu S) ↔ Bad S := by
  unfold Bad
  constructor
  · rintro ⟨x₁, p₁, x₂, p₂, x₃, p₃, h0, h1, h2, h3⟩
    simp only [Finset.mem_insert] at h0 h1 h2 h3
    refine ⟨x₁, p₁, x₂, p₂, x₃, p₃, ?_, ?_, ?_, ?_⟩
    · rcases h0 with h | h
      · exact absurd (congrArg Fact.rel h) (by simp [mu])
      · exact h
    · rcases h1 with h | h
      · exact absurd (congrArg Fact.rel h) (by simp [mu])
      · exact h
    · rcases h2 with h | h
      · exact absurd (congrArg Fact.rel h) (by simp [mu])
      · exact h
    · rcases h3 with h | h
      · exact absurd (congrArg Fact.rel h) (by simp [mu])
      · exact h
  · rintro ⟨x₁, p₁, x₂, p₂, x₃, p₃, h0, h1, h2, h3⟩
    exact ⟨x₁, p₁, x₂, p₂, x₃, p₃, Finset.mem_insert_of_mem h0, Finset.mem_insert_of_mem h1,
      Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3⟩

theorem not_hasP {X : Finset Fact} (hX : X ⊆ Eset φ i) :
    ¬ ∃ z, (⟨2, [z]⟩ : Fact) ∈ X ∪ (inst (φ, i)).exo := by
  rintro ⟨z, hz⟩
  rcases Finset.mem_union.mp hz with h | h
  · have := rel_of_mem_Eset φ i (hX h); simp at this
  · have := rel_of_mem_exo φ i h; simp at this

theorem xiR_of_subset {X : Finset Fact} (hX : X ⊆ Eset φ i) :
    xiR q0 (inst (φ, i)).exo X = 0 :=
  xiR_eq_zero fun h => not_hasP φ i hX ((models_q0 _).mp h).1

open Classical in
theorem xiR_insert_mu {X : Finset Fact} (hX : X ⊆ Eset φ i) :
    xiR q0 (inst (φ, i)).exo (insert mu X) =
      if Bad (X ∪ (inst (φ, i)).exo) then 1 else 0 := by
  have hmu : mu ∉ X := fun h => mu_not_mem_Eset φ i (hX h)
  have heq : insert mu X ∪ (inst (φ, i)).exo = insert mu (X ∪ (inst (φ, i)).exo) :=
    Finset.insert_union _ _ _
  split_ifs with hb
  · refine xiR_eq_one ?_ (Finset.mem_insert_self mu X) ?_
    · rw [models_q0, heq, bad_insert_mu]
      exact ⟨⟨0, Finset.mem_insert_self _ _⟩, hb⟩
    · rw [Finset.erase_insert hmu]
      exact fun h => not_hasP φ i hX ((models_q0 _).mp h).1
  · refine xiR_eq_zero ?_
    rw [models_q0, heq, bad_insert_mu]
    exact fun h => hb h.2

/-- The weight of a coalition of size `k` among `m` other players. -/
def wt (m k : ℕ) : ℕ := k.factorial * (m - k).factorial

open Classical in
theorem count_inst :
    count param (inst (φ, i)) = ∑ X ∈ (Eset φ i).powerset,
      wt (Eset φ i).card X.card * (if Bad (X ∪ (inst (φ, i)).exo) then 1 else 0) := by
  have hv := valid_inst φ i
  have herase : (inst (φ, i)).endo.erase mu = Eset φ i := by
    rw [endo_eq, Finset.erase_insert (mu_not_mem_Eset φ i)]
  have hcard : (inst (φ, i)).endo.card = (Eset φ i).card + 1 := by
    rw [endo_eq, Finset.card_insert_of_notMem (mu_not_mem_Eset φ i)]
  simp only [count, param, hv, ite_true, scaledShapley]
  have halpha : (inst (φ, i)).alpha = mu := rfl
  rw [halpha, herase, hcard]
  have hterm : ∀ X ∈ (Eset φ i).powerset,
      ((X.card.factorial * ((Eset φ i).card + 1 - X.card - 1).factorial : ℕ) : ℤ) *
        ((xiR q0 (inst (φ, i)).exo (insert mu X) : ℤ) - (xiR q0 (inst (φ, i)).exo X : ℤ)) =
      ((wt (Eset φ i).card X.card * (if Bad (X ∪ (inst (φ, i)).exo) then 1 else 0) : ℕ) : ℤ) := by
    intro X hX
    have hX := Finset.mem_powerset.mp hX
    rw [xiR_insert_mu φ i hX, xiR_of_subset φ i hX, wt,
      show (Eset φ i).card + 1 - X.card - 1 = (Eset φ i).card - X.card by omega]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, Int.toNat_natCast]

theorem sum_wt_powerset (E : Finset Fact) :
    ∑ X ∈ E.powerset, wt E.card X.card = (E.card + 1).factorial := by
  rw [Finset.sum_powerset_apply_card (f := wt E.card)]
  have : ∀ k ∈ range (E.card + 1), E.card.choose k • wt E.card k = E.card.factorial := by
    intro k hk
    have hk : k ≤ E.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_eq_mul, wt, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.factorial_succ]

open Classical in
theorem count_add_good :
    count param (inst (φ, i)) + ∑ X ∈ (Eset φ i).powerset.filter
      (fun X => ¬ Bad (X ∪ (inst (φ, i)).exo)), wt (Eset φ i).card X.card =
      ((Eset φ i).card + 1).factorial := by
  have h := Finset.sum_filter_add_sum_filter_not (Eset φ i).powerset
    (fun X => Bad (X ∪ (inst (φ, i)).exo)) (fun X => wt (Eset φ i).card X.card)
  rw [count_inst, ← sum_wt_powerset, ← h]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs <;> simp

/-- The fact falsifying a literal. -/
def lf (l : Literal ℕ) : Fact := lfact l.1 (!l.2).toNat

/-- A set of `L`-facts is inconsistent (contains `L(v,0)` and `L(v,1)`), or falsifies a
nonempty clause of `φ`. -/
def Falsif (X : Finset Fact) : Prop :=
  (∃ v, lfact v 0 ∈ X ∧ lfact v 1 ∈ X) ∨
    ∃ c ∈ nonemptyClauses φ, lf (lit1 c) ∈ X ∧ lf (lit2 c) ∈ X ∧ lf (lit3 c) ∈ X

theorem clauseFact_eq (c : Clause ℕ) : clauseFact c =
    ⟨0, [(lit1 c).1, (!(lit1 c).2).toNat, (lit2 c).1, (!(lit2 c).2).toNat, (lit3 c).1,
      (!(lit3 c).2).toNat]⟩ := rfl

theorem bad_iff {X : Finset Fact} (hX : X ⊆ Eset φ i) :
    Bad (X ∪ (inst (φ, i)).exo) ↔ (∃ k, lfact k 2 ∈ X) ∨ Falsif φ X := by
  have hL : ∀ {v p}, lfact v p ∈ X ∪ (inst (φ, i)).exo ↔ lfact v p ∈ X := by
    intro v p
    refine ⟨fun h => ?_, fun h => Finset.mem_union_left _ h⟩
    rcases Finset.mem_union.mp h with h | h
    · exact h
    · have := rel_of_mem_exo φ i h; simp at this
  have hC : ∀ {a : List ℕ}, (⟨0, a⟩ : Fact) ∈ X ∪ (inst (φ, i)).exo ↔
      (⟨0, a⟩ : Fact) ∈ (inst (φ, i)).exo := by
    intro a
    refine ⟨fun h => ?_, fun h => Finset.mem_union_right _ h⟩
    rcases Finset.mem_union.mp h with h | h
    · have := rel_of_mem_Eset φ i (hX h); simp at this
    · exact h
  unfold Bad
  simp only [hL, hC]
  constructor
  · rintro ⟨x₁, p₁, x₂, p₂, x₃, p₃, h0, h1, h2, h3⟩
    rcases (mem_exo φ i).mp h0 with ⟨c, hc, he⟩ | ⟨v, -, he⟩ | ⟨k, -, he⟩
    · rw [clauseFact_eq] at he
      simp only [Fact.mk.injEq, List.cons.injEq, true_and, and_true] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact Or.inr (Or.inr ⟨c, hc, h1, h2, h3⟩)
    · simp only [pairFact, Fact.mk.injEq, List.cons.injEq, true_and, and_true] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact Or.inr (Or.inl ⟨_, h2, h1⟩)
    · simp only [dummyClause, Fact.mk.injEq, List.cons.injEq, true_and, and_true] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact Or.inl ⟨_, h1⟩
  · rintro (⟨k, hk⟩ | ⟨v, h0, h1⟩ | ⟨c, hc, h1, h2, h3⟩)
    · obtain ⟨k', hk', he⟩ := (mem_Dset i).mp (by
        rcases Finset.mem_union.mp (hX hk) with h | h
        · obtain ⟨v, -, p, hp, he⟩ := (mem_Aset φ).mp h
          simp only [lfact_inj] at he; omega
        · exact h)
      simp only [lfact_inj] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨k, 2, k, 2, k, 2, (mem_exo φ i).mpr (Or.inr (Or.inr ⟨k, hk', rfl⟩)), hk, hk, hk⟩
    · obtain ⟨v', hv', p, -, he⟩ := (mem_Aset φ).mp (by
        rcases Finset.mem_union.mp (hX h0) with h | h
        · exact h
        · obtain ⟨k, -, he⟩ := (mem_Dset i).mp h
          simp only [lfact_inj] at he; omega)
      simp only [lfact_inj] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨v, 1, v, 0, v, 0, (mem_exo φ i).mpr (Or.inr (Or.inl ⟨v, hv', rfl⟩)), h1, h0, h0⟩
    · exact ⟨_, _, _, _, _, _, (mem_exo φ i).mpr (Or.inl ⟨c, hc, clauseFact_eq c⟩), h1, h2, h3⟩

open Classical in
/-- The consistent sets of `L`-facts that falsify no clause. -/
noncomputable def Good : Finset (Finset Fact) := (Aset φ).powerset.filter fun X => ¬ Falsif φ X

theorem not_dummy_of_subset_A {X : Finset Fact} (hX : X ⊆ Aset φ) (k : ℕ) : lfact k 2 ∉ X := by
  intro h
  obtain ⟨v, -, p, hp, he⟩ := (mem_Aset φ).mp (hX h)
  simp only [lfact_inj] at he; omega

open Classical in
theorem filter_good :
    (Eset φ i).powerset.filter (fun X => ¬ Bad (X ∪ (inst (φ, i)).exo)) = Good φ := by
  ext X
  simp only [Good, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hX, hb⟩
    rw [bad_iff φ i hX, not_or, not_exists] at hb
    refine ⟨fun f hf => ?_, hb.2⟩
    rcases Finset.mem_union.mp (hX hf) with h | h
    · exact h
    · obtain ⟨k, -, rfl⟩ := (mem_Dset i).mp h
      exact absurd hf (hb.1 k)
  · rintro ⟨hX, hf⟩
    have hXE : X ⊆ Eset φ i := hX.trans Finset.subset_union_left
    refine ⟨hXE, ?_⟩
    rw [bad_iff φ i hXE]
    rintro (⟨k, hk⟩ | h)
    · exact not_dummy_of_subset_A φ hX k hk
    · exact hf h

theorem Aset_eq : Aset φ = (φ.vars.toFinset ×ˢ ({0, 1} : Finset ℕ)).image
    (fun p => lfact p.1 p.2) := by
  ext f
  rw [mem_Aset, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, p, hp, rfl⟩
    exact ⟨(v, p), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv, by simpa using hp⟩, rfl⟩
  · rintro ⟨⟨v, p⟩, hvp, rfl⟩
    obtain ⟨hv, hp⟩ := Finset.mem_product.mp hvp
    exact ⟨v, List.mem_toFinset.mp hv, p, by simpa using hp, rfl⟩

theorem card_Aset : (Aset φ).card = 2 * φ.numVars := by
  rw [Aset_eq, Finset.card_image_of_injective _ (fun a b h => by
    simp only [lfact_inj] at h; exact Prod.ext h.1 h.2), Finset.card_product]
  simp [CNF.numVars, mul_comm]

theorem card_Dset : (Dset i).card = i := by
  have : Dset i = (range i).image (fun k => lfact k 2) := by
    ext f; rw [mem_Dset, Finset.mem_image]; simp only [Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  rw [this, Finset.card_image_of_injective _ (fun a b h => by
    simp only [lfact_inj] at h; exact h.1), Finset.card_range]

theorem card_Eset : (Eset φ i).card = 2 * φ.numVars + i := by
  rw [Eset, Finset.card_union_of_disjoint, card_Aset, card_Dset]
  rw [Finset.disjoint_left]
  intro f hA hD
  obtain ⟨k, -, rfl⟩ := (mem_Dset i).mp hD
  exact not_dummy_of_subset_A φ (subset_refl _) k hA

/-- The variable of an `L`-fact. -/
def varOf (f : Fact) : ℕ := f.args.headD 0

theorem card_le_of_good {X : Finset Fact} (hX : X ∈ Good φ) : X.card ≤ φ.numVars := by
  classical
  simp only [Good, Finset.mem_filter, Finset.mem_powerset] at hX
  obtain ⟨hXA, hF⟩ := hX
  refine Finset.card_le_card_of_injOn varOf (fun f hf => ?_) (fun f hf g hg he => ?_)
  · obtain ⟨v, hv, p, -, rfl⟩ := (mem_Aset φ).mp (hXA hf)
    exact List.mem_toFinset.mpr hv
  · obtain ⟨v, -, p, hp, rfl⟩ := (mem_Aset φ).mp (hXA hf)
    obtain ⟨w, -, p', hp', rfl⟩ := (mem_Aset φ).mp (hXA hg)
    simp only [varOf, lfact, List.headD_cons] at he
    subst he
    by_contra hne
    have hpp : p ≠ p' := fun h => hne (by rw [h])
    apply hF
    left
    refine ⟨v, ?_, ?_⟩ <;> rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
      simp_all

open Classical in
/-- The number of good sets of size `a`. -/
noncomputable def hcnt (a : ℕ) : ℕ := ((Good φ).filter fun X => X.card = a).card

theorem sum_good (m : ℕ) : ∑ X ∈ Good φ, wt m X.card =
    ∑ a ∈ range (φ.numVars + 1), hcnt φ a * wt m a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (φ.numVars + 1))
    (fun X hX => Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_of_good φ hX)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcnt, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr ?_ fun X hX => by rw [(Finset.mem_filter.mp hX).2]
  ext X; simp

theorem lits_mem {c : Clause ℕ} (hc : c ≠ []) :
    lit1 c ∈ c ∧ lit2 c ∈ c ∧ lit3 c ∈ c := by
  match c, hc with
  | [a], _ => simp [lit1, lit2, lit3]
  | [a, b], _ => simp [lit1, lit2, lit3]
  | a :: b :: d :: e, _ => simp [lit1, lit2, lit3]

theorem mem_lits {c : Clause ℕ} (hc : c.length ≤ 3) {l : Literal ℕ} (hl : l ∈ c) :
    l = lit1 c ∨ l = lit2 c ∨ l = lit3 c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, c⟩⟩⟩⟩
  · simp at hl
  · simp_all [lit1, lit2, lit3]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [lit1, lit2, lit3]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [lit1, lit2, lit3]
  · simp at hc; omega

/-- The set of facts of an assignment of the variables of `φ`. -/
def assignSet (τ : φ.vars.toFinset → Bool) : Finset Fact :=
  Finset.univ.image fun v : φ.vars.toFinset => lfact v (τ v).toNat

theorem mem_assignSet {τ : φ.vars.toFinset → Bool} {w p : ℕ} :
    lfact w p ∈ assignSet φ τ ↔ ∃ h : w ∈ φ.vars.toFinset, p = (τ ⟨w, h⟩).toNat := by
  simp only [assignSet, Finset.mem_image, Finset.mem_univ, true_and, lfact_inj]
  constructor
  · rintro ⟨⟨v, hv⟩, rfl, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩; exact ⟨⟨w, hv⟩, rfl, rfl⟩

theorem assignSet_subset (τ : φ.vars.toFinset → Bool) : assignSet φ τ ⊆ Aset φ := by
  intro f hf
  simp only [assignSet, Finset.mem_image, Finset.mem_univ, true_and] at hf
  obtain ⟨⟨v, hv⟩, rfl⟩ := hf
  exact (mem_Aset φ).mpr ⟨v, List.mem_toFinset.mp hv, _, by cases τ ⟨v, hv⟩ <;> simp, rfl⟩

theorem card_assignSet (τ : φ.vars.toFinset → Bool) : (assignSet φ τ).card = φ.numVars := by
  rw [assignSet, Finset.card_image_of_injective _ (fun a b h => by
    simp only [lfact_inj] at h; exact Subtype.ext h.1), Finset.card_univ, Fintype.card_coe]
  rfl

theorem falsif_assignSet_iff (hw : ∀ c ∈ φ, c.length ≤ 3 ∧ c ≠ []) (τ : φ.vars.toFinset → Bool) :
    Falsif φ (assignSet φ τ) ↔ φ.eval (φ.extendAssignment τ) = false := by
  have hlf : ∀ l : Literal ℕ, l.1 ∈ φ.vars →
      (lf l ∈ assignSet φ τ ↔ Literal.eval (φ.extendAssignment τ) l = false) := by
    intro l hl
    rw [lf, mem_assignSet, Literal.eval, CNF.extendAssignment]
    simp only [List.mem_toFinset.mpr hl, dite_true, exists_true_left]
    cases h1 : τ ⟨l.1, List.mem_toFinset.mpr hl⟩ <;> cases l.2 <;> simp
  constructor
  · rintro (⟨v, h0, h1⟩ | ⟨c, hc, h1, h2, h3⟩)
    · obtain ⟨_, e0⟩ := (mem_assignSet φ).mp h0
      obtain ⟨_, e1⟩ := (mem_assignSet φ).mp h1
      rw [← e1] at e0; exact absurd e0 (by norm_num)
    · have hc' : c ∈ φ := (List.mem_filter.mp hc).1
      have hvar : ∀ l ∈ c, l.1 ∈ φ.vars := fun l hl => by
        unfold CNF.vars; exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc', hl⟩, rfl⟩
      have hm := lits_mem (hw c hc').2
      have hclause : Clause.eval (φ.extendAssignment τ) c = false := by
        rw [Clause.eval, List.any_eq_false]
        intro l hl
        rcases mem_lits (hw c hc').1 hl with rfl | rfl | rfl
        · simpa [Literal.eval] using (hlf _ (hvar _ hm.1)).mp h1
        · simpa [Literal.eval] using (hlf _ (hvar _ hm.2.1)).mp h2
        · simpa [Literal.eval] using (hlf _ (hvar _ hm.2.2)).mp h3
      rw [CNF.eval, List.all_eq_false]
      exact ⟨c, hc', by simp [hclause]⟩
  · intro h
    rw [CNF.eval, List.all_eq_false] at h
    obtain ⟨c, hc', hcf⟩ := h
    have hcf : Clause.eval (φ.extendAssignment τ) c = false := by simpa using hcf
    rw [Clause.eval, List.any_eq_false] at hcf
    have hvar : ∀ l ∈ c, l.1 ∈ φ.vars := fun l hl => by
      unfold CNF.vars; exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc', hl⟩, rfl⟩
    have hm := lits_mem (hw c hc').2
    right
    refine ⟨c, List.mem_filter.mpr ⟨hc', by simpa using (hw c hc').2⟩, ?_, ?_, ?_⟩
    · exact (hlf _ (hvar _ hm.1)).mpr (by simpa [Literal.eval] using hcf _ hm.1)
    · exact (hlf _ (hvar _ hm.2.1)).mpr (by simpa [Literal.eval] using hcf _ hm.2.1)
    · exact (hlf _ (hvar _ hm.2.2)).mpr (by simpa [Literal.eval] using hcf _ hm.2.2)

theorem varOf_lfact (v p : ℕ) : varOf (lfact v p) = v := rfl

/-- **The good sets of size `n` are the satisfying assignments.** -/
theorem hcnt_numVars (hw : ∀ c ∈ φ, c.length ≤ 3 ∧ c ≠ []) :
    hcnt φ φ.numVars = φ.modelCount := by
  classical
  rw [hcnt, CNF.modelCount]
  symm
  refine Finset.card_bij (fun τ _ => assignSet φ τ) (fun τ hτ => ?_) (fun τ _ τ' _ h => ?_)
    (fun X hX => ?_)
  · have hτ := (Finset.mem_filter.mp hτ).2
    simp only [Good, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨assignSet_subset φ τ, ?_⟩, card_assignSet φ τ⟩
    rw [falsif_assignSet_iff φ hw, hτ]; simp
  · funext ⟨v, hv⟩
    have h1 : lfact v (τ ⟨v, hv⟩).toNat ∈ assignSet φ τ := (mem_assignSet φ).mpr ⟨hv, rfl⟩
    rw [h] at h1
    obtain ⟨_, e⟩ := (mem_assignSet φ).mp h1
    cases h2 : τ ⟨v, hv⟩ <;> cases h3 : τ' ⟨v, hv⟩ <;> simp_all
  · simp only [Finset.mem_filter, Good, Finset.mem_powerset] at hX
    obtain ⟨⟨hXA, hF⟩, hcard⟩ := hX
    let τ : φ.vars.toFinset → Bool := fun v => decide (lfact v 1 ∈ X)
    -- every variable is covered
    have hinj : Set.InjOn varOf X := by
      intro f hf g hg he
      obtain ⟨v, -, p, hp, rfl⟩ := (mem_Aset φ).mp (hXA hf)
      obtain ⟨w, -, p', hp', rfl⟩ := (mem_Aset φ).mp (hXA hg)
      simp only [varOf_lfact] at he
      subst he
      by_contra hne
      have hpp : p ≠ p' := fun h => hne (by rw [h])
      apply hF
      left
      refine ⟨v, ?_, ?_⟩ <;> rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
        simp_all
    have himg : X.image varOf = φ.vars.toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨w, hw, p, -, rfl⟩ := (mem_Aset φ).mp (hXA hf)
        exact List.mem_toFinset.mpr hw
      · rw [Finset.card_image_of_injOn hinj, hcard]; rfl
    have hsub : assignSet φ τ ⊆ X := by
      intro f hf
      simp only [assignSet, Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨⟨v, hv⟩, rfl⟩ := hf
      by_cases h1 : lfact v 1 ∈ X
      · simp [τ, h1]
      · have : (τ ⟨v, hv⟩).toNat = 0 := by simp [τ, h1]
        rw [this]
        rw [← himg] at hv
        obtain ⟨f, hf, hfv⟩ := Finset.mem_image.mp hv
        obtain ⟨w, -, p, hp, rfl⟩ := (mem_Aset φ).mp (hXA hf)
        simp only [varOf_lfact] at hfv
        subst hfv
        rcases hp with rfl | rfl
        · exact hf
        · exact absurd hf h1
    have heq : assignSet φ τ = X :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_assignSet])
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    have := (falsif_assignSet_iff φ hw τ).not
    rw [heq] at this
    simpa using this.mp hF

end Proof
