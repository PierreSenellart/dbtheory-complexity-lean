import Proof.Interp

/-!
# The reduction from 3-dimensional matching: the produced structure

Characterizations of the symbols of `interp.Map A`, and of the numbers it carries: the
distance is `0`, `1` (adjacent) or `2`, the threshold is `1`, and `Γ = {0, 3}`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

/-- An element of the produced structure. -/
def mk (t : RT) (x : Fin 3 → A) : interp.Map A := (t, x)

omit [Language.tripleSys.Structure A] [LinearOrder A] in
theorem mk_cases (p : interp.Map A) : ∃ t x, p = mk t x := ⟨p.1, p.2, rfl⟩

omit [Language.tripleSys.Structure A] [LinearOrder A] in
@[simp] theorem mk_fst (t : RT) (x : Fin 3 → A) : (mk t x).1 = t := rfl

omit [Language.tripleSys.Structure A] [LinearOrder A] in
@[simp] theorem mk_snd (t : RT) (x : Fin 3 → A) : (mk t x).2 = x := rfl

section Symbols

@[simp] theorem pt_iff (t : RT) (x : Fin 3 → A) :
    Pt (mk t x) ↔ PtL t x := by
  change RelMap (M := interp.Map A) rpPt ![mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp, realize_ptF]
  rfl

@[simp] theorem cell_iff (t : RT) (x : Fin 3 → A) :
    Cell (mk t x) ↔ CellL t x := by
  change RelMap (M := interp.Map A) rpCell ![mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp, realize_cellF]
  rfl

@[simp] theorem val_iff (t t' : RT) (x y : Fin 3 → A) :
    Val (mk t x) (mk t' y) ↔ ValL t t' x y := by
  change RelMap (M := interp.Map A) rpVal ![mk t x, mk t' y] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp, realize_valF]
  rfl

@[simp] theorem pos_iff (t : RT) (x : Fin 3 → A) :
    Pos (mk t x) ↔ PosL t x := by
  change RelMap (M := interp.Map A) rpPos ![mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp, realize_posF]
  rfl

@[simp] theorem le_iff (t t' : RT) (x y : Fin 3 → A) :
    Spec.Le (mk t x) (mk t' y) ↔ leT t t' := by
  change RelMap (M := interp.Map A) rpLe ![mk t x, mk t' y] ↔ _
  rw [FOInterpretation.relMap_map]
  change (if leT t t' then (⊤ : (Language.tripleSys.sum Language.order).Formula _) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

@[simp] theorem entry_iff (p q : interp.Map A) : Entry p q := by
  change RelMap (M := interp.Map A) rpEntry ![p, q]
  rw [FOInterpretation.relMap_map]
  simp [interp]

@[simp] theorem dneg_iff (p q : interp.Map A) : ¬ DNeg p q := by
  change ¬ RelMap (M := interp.Map A) rpDneg ![p, q]
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem dnum_iff (p q : interp.Map A) (t : RT) (x : Fin 3 → A) :
    DNum p q (mk t x) ↔ (t = .p0 ∧ AdjL p.1 q.1 p.2 q.2) ∨
      (t = .p1 ∧ p ≠ q ∧ ¬ AdjL p.1 q.1 p.2 q.2) := by
  obtain ⟨tp, xp, rfl⟩ := mk_cases p
  obtain ⟨tq, xq, rfl⟩ := mk_cases q
  change RelMap (M := interp.Map A) rpDnum ![mk tp xp, mk tq xq, mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  generalize hv : (fun p : Fin 3 × Fin 3 =>
    ((![mk tp xp, mk tq xq, mk t x] : Fin 3 → interp.Map A) p.1).2 p.2) = v
  have hc0 : v ∘ arg 0 = xp := by subst hv; rfl
  have hc1 : v ∘ arg 1 = xq := by subst hv; rfl
  change (if t = .p0 then adjF tp tq (arg 0) (arg 1)
      else if t = .p1 then
        (if tp = tq then ∼(tupEqF (arg 0) (arg 1)) else ⊤) ⊓ ∼(adjF tp tq (arg 0) (arg 1))
      else ⊥).Realize v ↔ _
  by_cases h0 : t = .p0
  · subst h0
    simp [realize_adjF, hc0, hc1]
  · by_cases h1 : t = .p1
    · subst h1
      by_cases ht : tp = tq
      · subst ht
        simp [realize_adjF, realize_tupEqF, hc0, hc1, h0]
        intro _
        exact ⟨fun h e => h (congrArg Prod.snd e), fun h e => h (by rw [e])⟩
      · simp [realize_adjF, hc0, hc1, ht, h0]
        intro _ e
        exact ht (congrArg Prod.fst e)
    · simp [h0, h1]

theorem dden_iff (p q : interp.Map A) (t : RT) (x : Fin 3 → A) :
    DDen p q (mk t x) ↔ t = .p0 := by
  change RelMap (M := interp.Map A) rpDden ![p, q, mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  change (if t = .p0 then (⊤ : (Language.tripleSys.sum Language.order).Formula _) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem tneg_iff : ¬ TNeg (interp.Map A) := by
  change ¬ RelMap (M := interp.Map A) rpTneg ![]
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem tnum_iff (t : RT) (x : Fin 3 → A) : TNum (mk t x) ↔ t = .p0 := by
  change RelMap (M := interp.Map A) rpTnum ![mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  change (if t = .p0 then (⊤ : (Language.tripleSys.sum Language.order).Formula _) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem tden_iff (t : RT) (x : Fin 3 → A) : TDen (mk t x) ↔ t = .p0 := by
  change RelMap (M := interp.Map A) rpTden ![mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  change (if t = .p0 then (⊤ : (Language.tripleSys.sum Language.order).Formula _) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem gam_iff (t : RT) (x : Fin 3 → A) : Gam (mk t x) ↔ t = .g0 ∨ t = .g3 := by
  change RelMap (M := interp.Map A) rpGam ![mk t x] ↔ _
  rw [FOInterpretation.relMap_map]
  change (if t = .g0 ∨ t = .g3 then (⊤ : (Language.tripleSys.sum Language.order).Formula _)
    else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem gunit_iff (t t' : RT) (x y : Fin 3 → A) :
    GUnit (mk t x) (mk t' y) ↔
      (t = .g3 ∧ (t' = .u1 ∨ t' = .u2 ∨ t' = .u3)) ∧ x = y := by
  change RelMap (M := interp.Map A) rpGunit ![mk t x, mk t' y] ↔ _
  rw [FOInterpretation.relMap_map]
  generalize hv : (fun p : Fin 2 × Fin 3 =>
    ((![mk t x, mk t' y] : Fin 2 → interp.Map A) p.1).2 p.2) = v
  have hc0 : v ∘ arg 0 = x := by subst hv; rfl
  have hc1 : v ∘ arg 1 = y := by subst hv; rfl
  change (if t = .g3 ∧ (t' = .u1 ∨ t' = .u2 ∨ t' = .u3) then tupEqF (arg 0) (arg 1)
    else ⊥).Realize v ↔ _
  split_ifs with h
  · simp [realize_tupEqF, h, hc0, hc1]
  · simp [h]

end Symbols

omit [Language.tripleSys.Structure A] [LinearOrder A] in
@[simp] theorem mk_eq_mk (t t' : RT) (x y : Fin 3 → A) :
    mk t x = mk t' y ↔ t = t' ∧ x = y :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

omit [Language.tripleSys.Structure A] [LinearOrder A] in
theorem adjL_irrefl (t : RT) (x y : Fin 3 → A) : ¬ AdjL t t x y := by
  cases t <;> simp [AdjL]

omit [Language.tripleSys.Structure A] [LinearOrder A] in
theorem adjL_symm (t t' : RT) (x y : Fin 3 → A) : AdjL t t' x y ↔ AdjL t' t y x := by
  cases t <;> cases t' <;> simp [AdjL, eq_comm]

section Numbers

/-- The low bit position. -/
def P0 (m : A) : interp.Map A := mk .p0 fun _ => m
/-- The high bit position. -/
def P1 (m : A) : interp.Map A := mk .p1 fun _ => m

variable {m : A} (hm : ∀ a, m ≤ a)
include hm

omit [Language.tripleSys.Structure A] in
theorem min_tuple (x : Fin 3 → A) : (∀ j, ∀ a : A, x j ≤ a) ↔ x = fun _ => m := by
  constructor
  · intro h
    funext j
    exact le_antisymm (h j m) (hm _)
  · rintro rfl j a
    exact hm a

theorem pos_iff' (p : interp.Map A) : Pos p ↔ p = P0 m ∨ p = P1 m := by
  obtain ⟨t, x, rfl⟩ := mk_cases p
  rw [pos_iff]
  cases t <;> simp [PosL, P0, P1, min_tuple hm]

omit hm [Language.tripleSys.Structure A] [LinearOrder A] in
theorem P0_ne_P1 : (P0 m : interp.Map A) ≠ P1 m := by
  simp [P0, P1]

theorem bitRank_P0 : bitRank (Spec.Le (A := interp.Map A)) Pos (P0 m) = 0 := by
  have : {q | Pos q ∧ Spec.Le q (P0 m) ∧ q ≠ P0 m} = (∅ : Set (interp.Map A)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hq hle hne
    rcases (pos_iff' hm q).mp hq with rfl | rfl
    · exact hne rfl
    · simp [P0, P1, leT] at hle
  rw [bitRank, this, Set.ncard_empty]

theorem bitRank_P1 : bitRank (Spec.Le (A := interp.Map A)) Pos (P1 m) = 1 := by
  have : {q | Pos q ∧ Spec.Le q (P1 m) ∧ q ≠ P1 m} = ({P0 m} : Set (interp.Map A)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hle, hne⟩
      rcases (pos_iff' hm q).mp hq with rfl | rfl
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      refine ⟨(pos_iff' hm _).mpr (Or.inl rfl), ?_, P0_ne_P1⟩
      simp [P0, P1, leT]
  rw [bitRank, this, Set.ncard_singleton]

open Classical in
theorem binNum_eq (b : interp.Map A → Prop) :
    binNum (Spec.Le (A := interp.Map A)) Pos b =
      (if b (P0 m) then 1 else 0) + (if b (P1 m) then 2 else 0) := by
  have hne : (P0 m : interp.Map A) ≠ P1 m := P0_ne_P1
  rw [binNum]
  by_cases h0 : b (P0 m) <;> by_cases h1 : b (P1 m)
  · have : {p | Pos p ∧ b p} = ({P0 m, P1 m} : Set (interp.Map A)) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [pos_iff' hm]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl) <;> simp_all
    rw [this, finsum_mem_pair hne, bitRank_P0 hm, bitRank_P1 hm]
    simp [h0, h1]
  · have : {p | Pos p ∧ b p} = ({P0 m} : Set (interp.Map A)) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [pos_iff' hm]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd h h1
      · rintro rfl; simp_all
    rw [this, finsum_mem_singleton, bitRank_P0 hm]
    simp [h0, h1]
  · have : {p | Pos p ∧ b p} = ({P1 m} : Set (interp.Map A)) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [pos_iff' hm]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd h h0
        · rfl
      · rintro rfl; simp_all
    rw [this, finsum_mem_singleton, bitRank_P1 hm]
    simp [h0, h1]
  · have : {p | Pos p ∧ b p} = (∅ : Set (interp.Map A)) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rw [pos_iff' hm]
      rintro (rfl | rfl) h
      · exact h0 h
      · exact h1 h
    rw [this, finsum_mem_empty]
    simp [h0, h1]

open Classical in
/-- The distance of the produced metric: `0`, `1` between adjacent points, `2` otherwise. -/
theorem distA_eq (p q : interp.Map A) :
    distA p q = if p = q then 0 else if AdjL p.1 q.1 p.2 q.2 then 1 else 2 := by
  classical
  unfold distA ratVal
  rw [if_neg (dneg_iff p q), binNum_eq hm, binNum_eq hm]
  simp only [P0, P1, dnum_iff, dden_iff]
  by_cases hpq : p = q
  · subst hpq
    simp [adjL_irrefl]
  · by_cases ha : AdjL p.1 q.1 p.2 q.2 <;> simp [hpq, ha]

theorem tauA_eq : tauA (interp.Map A) = 1 := by
  classical
  unfold tauA ratVal
  rw [if_neg tneg_iff, binNum_eq hm, binNum_eq hm]
  simp [P0, P1, tnum_iff, tden_iff]

omit hm in
theorem units_g3 (x : Fin 3 → A) :
    {u : interp.Map A | GUnit (mk .g3 x) u}.ncard = 3 := by
  have : {u : interp.Map A | GUnit (mk .g3 x) u} =
      ({mk .u1 x, mk .u2 x, mk .u3 x} : Set (interp.Map A)) := by
    ext u
    obtain ⟨t, y, rfl⟩ := mk_cases u
    simp only [Set.mem_ofPred_eq, gunit_iff, Set.mem_insert_iff, Set.mem_singleton_iff, mk_eq_mk,
      true_and]
    constructor
    · rintro ⟨h, rfl⟩; tauto
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]
  rw [this, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

omit hm in
theorem gammaA_eq [Nonempty A] : gammaA (interp.Map A) = {0, 3} := by
  obtain ⟨a⟩ := ‹Nonempty A›
  ext k
  simp only [gammaA, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨t, x, rfl⟩ := mk_cases g
    rcases (gam_iff t x).mp hg with rfl | rfl
    · left
      rw [show {u : interp.Map A | GUnit (mk .g0 x) u} = ∅ by
        ext u
        obtain ⟨t', y, rfl⟩ := mk_cases u
        simp [gunit_iff], Set.ncard_empty]
    · right; exact units_g3 x
  · rintro (rfl | rfl)
    · refine ⟨mk .g0 fun _ => a, (gam_iff _ _).mpr (Or.inl rfl), ?_⟩
      rw [show {u : interp.Map A | GUnit (mk .g0 fun _ => a) u} = ∅ by
        ext u
        obtain ⟨t', y, rfl⟩ := mk_cases u
        simp [gunit_iff], Set.ncard_empty]
    · exact ⟨mk .g3 fun _ => a, (gam_iff _ _).mpr (Or.inr rfl), units_g3 _⟩

end Numbers

end Proof
