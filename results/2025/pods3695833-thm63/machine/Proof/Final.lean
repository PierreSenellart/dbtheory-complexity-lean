import Proof.Param
import Proof.Diversity
import Proof.RedPoly

/-! # Correctness of the reduction and the main theorem -/

namespace ProofFinal
open ProofSyms ProofBall ProofDist ProofDiv ProofParam ProofRed Problem
open Cslib.Logic.PL Cslib.Complexity

/-! ### `δ_sum-min` as a sum over the reversed words -/

theorem deltaSumMin_eq_D (S : Finset (List Bool)) (hS : 2 ≤ S.card) :
    deltaSumMin u S = D (S.image List.reverse) := by
  unfold deltaSumMin
  rw [if_neg (by omega)]
  unfold D
  rw [Finset.sum_image (fun x _ y _ h => List.reverse_injective h)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hne : (S.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  unfold distToSet
  rw [dif_pos hne, ← Finset.image_erase (fun x y h => List.reverse_injective h), Finset.sup_image]
  have hu : ∀ b ∈ S.erase a, u a b = ((4 : ℚ≥0) ^ lcpLen a.reverse b.reverse)⁻¹ := by
    intro b hb
    simp [u, Ne.symm (Finset.ne_of_mem_erase hb)]
  apply le_antisymm
  · obtain ⟨b, hb, hbmax⟩ := Finset.exists_mem_eq_sup (S.erase a) hne
      (lcpLen a.reverse ∘ List.reverse)
    rw [hbmax]
    exact (Finset.inf'_le _ hb).trans_eq (hu b hb)
  · refine Finset.le_inf' hne _ fun b hb => ?_
    rw [hu b hb, inv_pow_le_iff]
    exact Finset.le_sup (f := lcpLen a.reverse ∘ List.reverse) hb

theorem Mk_eq (n : ℕ) :
    ((Mk n : ℚ≥0) : ℚ) = (((4 ^ (n + 1) + 2 : ℕ) : ℤ) : ℚ) / ((3 * 4 ^ n : ℕ) : ℚ) := by
  induction n with
  | zero => simp [Mk]; norm_num
  | succ n ih =>
    simp only [Mk, NNRat.cast_add, NNRat.cast_one, NNRat.cast_div, ih]
    push_cast
    field_simp
    ring

/-! ### The schema side: models ↔ diverse subsets -/

theorem diverse_iff (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) :
    (∃ γ : List Bool, γ.length = n ∧ IsModel (encF cls n) γ) ↔
      ∃ S' ⊆ sem (encF cls n), S'.card = n + 2 ∧ Mk n ≤ deltaSumMin u S' := by
  constructor
  · rintro ⟨γ, hγ, hm⟩
    refine ⟨(Cat γ).image List.reverse, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      rcases mem_Cat γ x hx with rfl | ⟨γ', hγ', rfl⟩
      · exact (mem_sem _ _).2 ⟨γ, true, by rw [nOf_encF, hγ], Or.inr hm, rfl⟩
      · exact E_mem_sem_false cls n hv (by omega)
    · rw [Finset.card_image_of_injective _ List.reverse_injective, card_Cat, hγ]
    · have h2 : 2 ≤ ((Cat γ).image List.reverse).card := by
        rw [Finset.card_image_of_injective _ List.reverse_injective, card_Cat]; omega
      rw [deltaSumMin_eq_D _ h2, Finset.image_image]
      simp only [Function.comp_def, List.reverse_reverse, Finset.image_id']
      rw [D_Cat, hγ]
  · rintro ⟨S', hS', hcard, hδ⟩
    by_contra hno
    push_neg at hno
    rw [deltaSumMin_eq_D _ (by omega)] at hδ
    have hV : ∀ x ∈ S'.image List.reverse, ∃ γ : List Bool, γ.length = n ∧ x = γ ++ [false] := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨γ, b, hγ, hb, rfl⟩ := (mem_sem _ _).1 (hS' he)
      rw [nOf_encF] at hγ
      rcases hb with rfl | hb
      · exact ⟨γ, hγ, by simp [E]⟩
      · exact absurd hb (hno γ hγ)
    have hc : (S'.image List.reverse).card = n + 2 := by
      rw [Finset.card_image_of_injective _ List.reverse_injective, hcard]
    have := D_lt n _ hV hc.ge
    rw [hc, show n + 2 - 2 = n by omega] at this
    exact absurd hδ (not_le.2 this)

/-! ### The formula side -/

def entOf (c : Clause ℕ) (v : ℕ) : Ent :=
  match decide ((v, true) ∈ c), decide ((v, false) ∈ c) with
  | true, true => .T
  | true, false => .P
  | false, true => .N
  | false, false => .Z

theorem scode_entOf (c : Clause ℕ) (v : ℕ) : scode (.ent (entOf c v)) = entBits c v := by
  unfold entOf entBits
  cases decide ((v, true) ∈ c) <;> cases decide ((v, false) ∈ c) <;> rfl

theorem entSat_entOf (c : Clause ℕ) (v : ℕ) (b : Bool) :
    entSat (entOf c v) b = decide ((v, b) ∈ c) := by
  unfold entOf
  rcases h1 : decide ((v, true) ∈ c) <;> rcases h2 : decide ((v, false) ∈ c) <;>
    cases b <;> simp_all [entSat]

def clsOf (φ : CNF ℕ) : List (List Ent) := φ.map fun c => φ.distinctVars.map (entOf c)

theorem valid_clsOf (φ : CNF ℕ) : Valid (clsOf φ) φ.distinctVars.length := by
  intro c hc
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
  simp

theorem encSyms_flatMap {α : Type} (l : List α) (f : α → List Sym) :
    encSyms (l.flatMap f) = l.flatMap (fun a => encSyms (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem encSyms_map {α : Type} (l : List α) (f : α → Sym) :
    encSyms (l.map f) = l.flatMap (fun a => scode (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Ibits_eq (φ : CNF ℕ) : Ibits φ = encF (clsOf φ) φ.distinctVars.length := by
  have hcr : clauseRows (clsOf φ) [] = (clsOf φ).map (fun c => ⟨c, [], false⟩) := by
    simp [clauseRows, satPre, List.filterMap_eq_map]
  rw [encF, symsOfRows_rowsOf, clauseSyms, hcr]
  simp only [List.length_nil, Nat.sub_zero, List.map_nil, List.append_nil, encSyms_append,
    encSyms_cons, symsOfRows, List.flatMap_map, encSyms_flatMap, rowSyms, termOf,
    Bool.false_eq_true, if_false, encSyms_map, clsOf]
  rw [← List.map_const', List.flatMap_map]
  simp only [Ibits, scode_entOf, List.append_assoc]
  rfl

theorem satPre_iff (cl : List Ent) (γ : List Bool) :
    satPre cl γ = true ↔ ∃ i, ∃ (h1 : i < cl.length) (h2 : i < γ.length), entSat cl[i] γ[i] = true := by
  induction cl generalizing γ with
  | nil => simp [satPre]
  | cons e es ih =>
    cases γ with
    | nil => simp [satPre]
    | cons x xs =>
      simp only [satPre, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨i, h1, h2, h⟩)
        · exact ⟨0, by simp, by simp, h⟩
        · exact ⟨i + 1, by simpa using h1, by simpa using h2, h⟩
      · rintro ⟨i, h1, h2, h⟩
        cases i with
        | zero => exact Or.inl h
        | succ i => exact Or.inr ⟨i, by simpa using h1, by simpa using h2, h⟩

theorem sat_iff (φ : CNF ℕ) : φ.Satisfiable ↔
    ∃ γ : List Bool, γ.length = φ.distinctVars.length ∧ ∀ c ∈ clsOf φ, satPre c γ = true := by
  set vars := φ.distinctVars with hvars
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨vars.map σ, by simp, ?_⟩
    intro cl hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨⟨l1, l2⟩, hl, hσl⟩ :=
      (Clause.eval_eq_true_iff σ c).1 ((CNF.eval_eq_true_iff σ φ).1 hσ c hc)
    have hv : l1 ∈ vars := CNF.mem_distinctVars.2 (List.mem_map.2 ⟨(l1, l2), List.mem_flatten.2
      ⟨c, hc, hl⟩, rfl⟩)
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hv
    rw [satPre_iff]
    refine ⟨i, by simpa using hi, by simpa using hi, ?_⟩
    simp only [List.getElem_map, entSat_entOf, decide_eq_true_eq]
    rw [hvi, hσl]
    exact hl
  · rintro ⟨γ, hγ, h⟩
    refine ⟨fun v => γ.getD (vars.idxOf v) false, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    have := h _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    rw [satPre_iff] at this
    obtain ⟨i, h1, h2, hi⟩ := this
    simp only [List.getElem_map, entSat_entOf, decide_eq_true_eq, List.length_map] at hi h1
    rw [Clause.eval_eq_true_iff]
    refine ⟨_, hi, ?_⟩
    simp only
    rw [List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ### The reduction -/

theorem red_correct (φ : CNF ℕ) : φ ∈ SAT ↔ red φ ∈ {i | IsYes param i} := by
  set n := φ.distinctVars.length with hn
  have hv := valid_clsOf φ
  simp only [Set.mem_setOf_eq, IsYes, red, redFields, mem_SAT]
  rw [Ibits_eq, sat_iff]
  change _ ↔ encF (clsOf φ) n ∈ reprs ∧ _ ∧ _ ∧ ∃ S' ⊆ sem (encF (clsOf φ) n), _
  rw [← hn]
  have hrep : encF (clsOf φ) n ∈ reprs := ⟨_, _, hv, rfl⟩
  simp only [hrep, true_and, show 1 < n + 2 by omega, show 3 * 4 ^ n ≠ 0 by positivity,
    ne_eq, not_false_eq_true]
  have key := diverse_iff (clsOf φ) n hv
  have hm : (∃ γ : List Bool, γ.length = n ∧ ∀ c ∈ clsOf φ, satPre c γ = true) ↔
      ∃ γ : List Bool, γ.length = n ∧ IsModel (encF (clsOf φ) n) γ := by
    constructor
    · rintro ⟨γ, hγ, h⟩; exact ⟨γ, hγ, (isModel_iff _ n hv γ hγ).2 h⟩
    · rintro ⟨γ, hγ, h⟩; exact ⟨γ, hγ, (isModel_iff _ n hv γ hγ).1 h⟩
  rw [hm, key]
  refine exists_congr fun S' => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← Mk_eq]
  exact_mod_cast Iff.rfl

end ProofFinal
