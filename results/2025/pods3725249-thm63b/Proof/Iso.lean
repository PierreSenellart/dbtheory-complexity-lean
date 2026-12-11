import Proof.Width
import Proof.Interp

set_option linter.unusedSectionVars false

namespace ProofHam
open FirstOrder Language Structure DescriptiveComplexity Problem Spec

section
variable {A : Type} [Language.digraph.Structure A] [LinearOrder A]

/-- Which tagged pairs are elements. -/
def Dom : T → (Fin 2 → A) → Prop
  | .i0, w => w 0 = w 1 ∧ ∀ a, w 0 ≤ a
  | .fc, w => DGArc (w 0) (w 1)
  | _, w => w 0 = w 1

@[simp] theorem realize_eqF {α : Type} {v : α → A} (x y : α) :
    (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_arcF {α : Type} {v : α → A} (x y : α) :
    (arcF x y).Realize v ↔ DGArc (v x) (v y) := by
  rw [arcF, Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact Iff.rfl

theorem realize_domF (t : T) (w : Fin 2 → A) : (domF t).Realize w ↔ Dom t w := by
  cases t <;> simp [domF, Dom]

end

section
variable (A : Type) [Language.digraph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

abbrev M := interp.MapRel A

open Classical in
theorem fct_mem {a b : A} (h : DGArc a b) : fct (cst A) a b ∈ (inst A).db :=
  Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- The map to the encoding. -/
noncomputable def g : M A → Spec.Univ (inst A)
  | ⟨(.i0, _), _⟩ => .inl ⟨0, by rw [width_inst]; omega⟩
  | ⟨(.iv, w), _⟩ => .inl ⟨rk (w 0) + 1, by rw [width_inst]; have := rk_lt (w 0); omega⟩
  | ⟨(.at, w), _⟩ => .inr (.inl ⟨rk (w 0), by rw [length_inst]; exact rk_lt _⟩)
  | ⟨(.fc, w), h⟩ => .inr (.inr (.inl ⟨fct (cst A) (w 0) (w 1),
      fct_mem A ((realize_domF .fc w).1 h)⟩))
  | ⟨(.un, w), _⟩ => .inr (.inr (.inr ⟨rk (w 0), by rw [kCap_inst]; exact rk_lt _⟩))

theorem fin2_ext {w w' : Fin 2 → A} (h0 : w 0 = w' 0) (h1 : w 1 = w' 1) : w = w' := by
  funext i; fin_cases i <;> assumption

theorem g_injective : Function.Injective (g A) := by
  rintro ⟨⟨t, w⟩, h⟩ ⟨⟨t', w'⟩, h'⟩ he
  have hd := (realize_domF t w).1 h
  have hd' := (realize_domF t' w').1 h'
  suffices t = t' ∧ w = w' by obtain ⟨rfl, rfl⟩ := this; rfl
  cases t <;> cases t' <;> simp [g, Dom] at he hd hd' ⊢
  · exact fin2_ext A (le_antisymm (hd.2 _) (hd'.2 _))
      (by rw [← hd.1, ← hd'.1]; exact le_antisymm (hd.2 _) (hd'.2 _))
  · have := rk_eq_rk.1 he
    exact fin2_ext A this (by rw [← hd, ← hd', this])
  · have := rk_eq_rk.1 he
    exact fin2_ext A this (by rw [← hd, ← hd', this])
  · obtain ⟨h1, h2⟩ := fct_inj (cst_injective A) he
    exact fin2_ext A h1 h2
  · have := rk_eq_rk.1 he
    exact fin2_ext A this (by rw [← hd, ← hd', this])

theorem g_surjective : Function.Surjective (g A) := by
  have mk : ∀ (t : T) (w : Fin 2 → A), Dom t w → ∃ p : M A, p.1 = (t, w) := fun t w h =>
    ⟨⟨(t, w), (realize_domF t w).2 h⟩, rfl⟩
  rintro (⟨j, hj⟩ | ⟨r, hr⟩ | ⟨f, hf⟩ | ⟨r, hr⟩)
  · rw [width_inst] at hj
    rcases j with _ | r
    · obtain ⟨a, ha⟩ := exists_rk (A := A) (i := 0) Fintype.card_pos
      obtain ⟨p, hp⟩ := mk .i0 ![a, a] ⟨rfl, fun b => rk_eq_zero.2 ha b⟩
      refine ⟨p, ?_⟩
      obtain ⟨⟨t, w⟩, h⟩ := p
      cases hp
      rfl
    · obtain ⟨a, ha⟩ := exists_rk (A := A) (i := r) (by omega)
      obtain ⟨p, hp⟩ := mk .iv ![a, a] rfl
      refine ⟨p, ?_⟩
      obtain ⟨⟨t, w⟩, h⟩ := p
      cases hp
      simp [g, ha]
  · rw [length_inst] at hr
    obtain ⟨a, ha⟩ := exists_rk (A := A) hr
    obtain ⟨p, hp⟩ := mk .at ![a, a] rfl
    refine ⟨p, ?_⟩
    obtain ⟨⟨t, w⟩, h⟩ := p
    cases hp
    simp [g, ha]
  · have hf' := hf
    simp only [inst, dbOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hf'
    obtain ⟨p, hp⟩ := mk .fc ![a, b] hab
    refine ⟨p, ?_⟩
    obtain ⟨⟨t, w⟩, h⟩ := p
    cases hp
    simp [g]
  · rw [kCap_inst] at hr
    obtain ⟨a, ha⟩ := exists_rk (A := A) hr
    obtain ⟨p, hp⟩ := mk .un ![a, a] rfl
    refine ⟨p, ?_⟩
    obtain ⟨⟨t, w⟩, h⟩ := p
    cases hp
    simp [g, ha]


theorem g_i0 (p : M A) (h : p.1.1 = .i0) :
    g A p = .inl ⟨0, by rw [width_inst]; omega⟩ := by
  obtain ⟨⟨t, w⟩, hp⟩ := p; cases h; rfl
theorem g_iv (p : M A) (h : p.1.1 = .iv) :
    g A p = .inl ⟨rk (p.1.2 0) + 1, by rw [width_inst]; have := rk_lt (p.1.2 0); omega⟩ := by
  obtain ⟨⟨t, w⟩, hp⟩ := p; cases h; rfl
theorem g_at (p : M A) (h : p.1.1 = .at) :
    g A p = .inr (.inl ⟨rk (p.1.2 0), by rw [length_inst]; exact rk_lt _⟩) := by
  obtain ⟨⟨t, w⟩, hp⟩ := p; cases h; rfl
theorem g_fc (p : M A) (h : p.1.1 = .fc) :
    g A p = .inr (.inr (.inl ⟨fct (cst A) (p.1.2 0) (p.1.2 1),
      fct_mem A ((realize_domF .fc p.1.2).1 (h ▸ p.2))⟩)) := by
  obtain ⟨⟨t, w⟩, hp⟩ := p; cases h; rfl
theorem g_un (p : M A) (h : p.1.1 = .un) :
    g A p = .inr (.inr (.inr ⟨rk (p.1.2 0), by rw [kCap_inst]; exact rk_lt _⟩)) := by
  obtain ⟨⟨t, w⟩, hp⟩ := p; cases h; rfl

section
variable {A}
variable {i : Instance}
theorem entry_inl (j) : entry i (.inl j) = none := rfl
theorem entry_at (a) : entry i (.inr (.inl a)) =
    some ((i.query.get a).rel, (i.query.get a).args.map fun t => (termIsVar t, termName t)) := rfl
theorem entry_fc (f) : entry i (.inr (.inr (.inl f))) =
    some (f.1.rel, f.1.args.map fun c => (false, c)) := rfl
theorem entry_un (u) : entry i (.inr (.inr (.inr u))) = none := rfl
end

theorem query_getElem (j : ℕ) (h : j < (inst A).query.length) : (inst A).query[j] = atm j := by
  simp only [inst, qry, List.getElem_map, List.getElem_range]

theorem any_single {α : Type} (f : α → Bool) (a : α) (k : ℕ) :
    Option.any f [a][k]? = (decide (k = 0) && f a) := by cases k <;> simp

@[simp] theorem testBit_two_pow_zero (r : ℕ) : (2 ^ r).testBit 0 = decide (r = 0) := by
  rw [Nat.testBit_two_pow]

attribute [local simp] any_single  g_i0 g_iv g_at g_fc g_un entry_inl entry_at entry_fc entry_un query_getElem


@[simp] theorem fct_args {B : Type} (c : B → ℕ) (a b : B) : (fct c a b).args = [c a, c b] := rfl
@[simp] theorem fct_rel {B : Type} (c : B → ℕ) (a b : B) : (fct c a b).rel = 0 := rfl
theorem cst_testBit (a : A) (j : ℕ) : (cst A a).testBit j = decide (rk a + 1 = j) :=
  Nat.testBit_two_pow
theorem cst_mod_two (a : A) : cst A a % 2 = 0 := by
  simp [cst, Nat.pow_succ]

set_option maxHeartbeats 2000000 in
/-- The relations of the interpreted structure are those of the encoding. -/
theorem key {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → M A) :
    encRel (inst A) R (g A ∘ x) = true ↔ RelMap R x := by
  rw [RelFOInterpretation.relMap_mapRel]
  cases R
  · rcases h0 : (x 0).1.1 <;> simp [encRel, h0, interp, isIdx, boolF]
  · rcases h0 : (x 0).1.1 <;> simp [encRel, h0, interp, boolF]
  · rcases h0 : (x 0).1.1 <;> simp [encRel, h0, interp, boolF]
  · rcases h0 : (x 0).1.1 <;> simp [encRel, h0, interp, boolF]
  · rcases h0 : (x 0).1.1 <;> rcases h1 : (x 1).1.1 <;>
      simp [encRel, h0, h1, interp, ltRel, rk_lt_rk]
  · rcases h0 : (x 0).1.1 <;> rcases h1 : (x 1).1.1 <;> simp [encRel, h0, h1, interp, atm, fct]
  · rcases h0 : (x 0).1.1 <;> rcases h1 : (x 1).1.1 <;>
      simp [encRel, h0, h1, interp, atm, fct, argRel, rk_eq_zero]
  · rcases h0 : (x 0).1.1 <;> rcases h1 : (x 1).1.1 <;>
      simp [encRel, h0, h1, interp, atm, fct, varRel, rk_eq_zero, termIsVar]
  · rcases h0 : (x 0).1.1 <;> rcases h1 : (x 1).1.1 <;> rcases h2 : (x 2).1.1
    all_goals simp [encRel, h0, h1, h2, interp, argBitRel, atm, termIsVar, termName,
      Nat.testBit_two_pow, cst_testBit, cst_mod_two, rk_eq_zero, rk_succ', rk_eq_rk]

/-- **The interpreted structure is the encoding of the instance.** -/
noncomputable def isoEnc : M A ≃[Spec.L] Spec.encoding.Univ (inst A) where
  toEquiv := Equiv.ofBijective (g A) ⟨g_injective A, g_surjective A⟩
  map_fun' := fun f => isEmptyElim f
  map_rel' := fun R x => (Encoding.relMap_iff _ _ R _).trans (key A R x)

end

end ProofHam
