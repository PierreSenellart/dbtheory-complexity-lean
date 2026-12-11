import Proof.Generic
import DescriptiveComplexity.Problems.ThreeSat
import DescriptiveComplexity.OrderWalk

/-!
# The graph of the reduction, on clean node types

For a CNF structure `A` (vocabulary `Language.sat`) with a linear order, the weighted bipartite
graph `(cE, cnum)` on the node types `W1 A` (side `V₁`) and `W2 A` (side `V₂`).

For every variable `x` and every element `c` (a *slot*), there are two copies of `x`:
copy `A` with positive literal node `posA x c ∈ V₁` and negative literal node `negA x c ∈ V₂`,
and copy `B` with `posB x c ∈ V₂` and `negB x c ∈ V₁`; each copy is a heavy edge (weight 1),
as the edges `e_{z,k}` of the paper. Copies are chained into a cycle
`(x, c, A) → (x, c, B) → (x, succ c, A) → …` by implication nodes (`impAB`, `impBA`), as the
clauses `D_{k,j}` of the proof of Lemma 3.15 of the paper chain the copies of a variable. A
clause `c` is one node `cl c ∈ V₂` joined to `posA x c` for its positive literals `x` and to
`negB x c` for its negative literals `¬x`; the heavy edge `d1 c — d2 c` with the pendant `t c`
plays the role of the fallback nodes. All edges at the "special" nodes `S` (implication,
clause, pendant nodes) are light (weight `1/2`), and the stars `starC`, `starL1`, `starL2`
balance the counts so that `|S| = 2 · (number of heavy edges)`, which makes the threshold the
constant `q = 2/3` instead of the paper's `(n + 2m)/(n + 3m)`.
-/

open FirstOrder Language Structure DescriptiveComplexity SatOcc Spec

namespace GM

/-- The nodes of `V₁`. -/
inductive W1 (A : Type) where
  | posA (x c : A)
  | negB (x c : A)
  | impAB (x c : A)
  | starC (x c : A)
  | d1 (c : A)
  deriving DecidableEq, Fintype

/-- The nodes of `V₂`. -/
inductive W2 (A : Type) where
  | negA (x c : A)
  | posB (x c : A)
  | impBA (x c : A)
  | starL1 (x c : A)
  | starL2 (x c : A)
  | d2 (c : A)
  | t (c : A)
  | cl (c : A)
  deriving DecidableEq, Fintype

section Defs

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- `d` follows `c` cyclically: the immediate successor, or the minimum after the maximum. -/
def Cyc (c d : A) : Prop :=
  (c < d ∧ ∀ a : A, ¬ (c < a ∧ a < d)) ∨ ((∀ a : A, a ≤ c) ∧ ∀ a : A, d ≤ a)

/-- The edges. -/
def CE : W1 A → W2 A → Prop
  | .posA x c, .negA x' c' => x = x' ∧ c = c'
  | .negB x c, .posB x' c' => x = x' ∧ c = c'
  | .impAB x c, .negA x' c' => x = x' ∧ c = c'
  | .impAB x c, .posB x' c' => x = x' ∧ c = c'
  | .negB x c, .impBA x' c' => x = x' ∧ c = c'
  | .posA x c, .impBA x' c' => x = x' ∧ Cyc c' c
  | .starC x c, .starL1 x' c' => x = x' ∧ c = c'
  | .starC x c, .starL2 x' c' => x = x' ∧ c = c'
  | .d1 c, .d2 c' => c = c'
  | .d1 c, .t c' => c = c'
  | .d1 c, .cl c' => c = c' ∧ ¬ IsCl c
  | .posA x c, .cl c' => c = c' ∧ IsCl c ∧ PosIn c x
  | .negB x c, .cl c' => c = c' ∧ IsCl c ∧ NegIn c x
  | _, _ => False

/-- The weight numerators (denominator `2`): `2` on the heavy pairs, `1` elsewhere. -/
def cnum : W1 A × W2 A → ℕ
  | (.posA _ _, .negA _ _) => 2
  | (.negB _ _, .posB _ _) => 2
  | (.d1 _, .d2 _) => 2
  | _ => 1

/-- The special nodes. -/
def IsS : W1 A ⊕ W2 A → Prop
  | .inl (.impAB _ _) => True
  | .inr (.impBA _ _) => True
  | .inr (.starL1 _ _) => True
  | .inr (.starL2 _ _) => True
  | .inr (.t _) => True
  | .inr (.cl _) => True
  | _ => False

variable [Fintype A]

open Classical in
/-- The edge set. -/
noncomputable def cE : Finset (W1 A × W2 A) := Finset.univ.filter fun p => CE p.1 p.2

open Classical in
/-- The special nodes, as a finset. -/
noncomputable def cS : Finset (W1 A ⊕ W2 A) := Finset.univ.filter IsS

theorem mem_cE {i : W1 A} {j : W2 A} : (i, j) ∈ cE ↔ CE i j := by
  classical
  simp [cE]

theorem mem_cE' {p : W1 A × W2 A} : p ∈ cE ↔ CE p.1 p.2 := by
  classical
  simp [cE]

theorem mem_cS {a : W1 A ⊕ W2 A} : a ∈ cS ↔ IsS a := by
  classical
  simp [cS]

end Defs

/-! ### The cyclic successor -/

section Cyc

variable {A : Type} [LinearOrder A]

theorem cyc_functional {c d d' : A} (h : Cyc c d) (h' : Cyc c d') : d = d' := by
  rcases h with ⟨hcd, hb⟩ | ⟨hmax, hmin⟩ <;> rcases h' with ⟨hcd', hb'⟩ | ⟨hmax', hmin'⟩
  · rcases lt_trichotomy d d' with hlt | heq | hgt
    · exact absurd ⟨hcd, hlt⟩ (hb' d)
    · exact heq
    · exact absurd ⟨hcd', hgt⟩ (hb d')
  · exact absurd (hmax' d) (not_le.mpr hcd)
  · exact absurd (hmax d') (not_le.mpr hcd')
  · exact le_antisymm (hmin d') (hmin' d)

theorem cyc_injective {c c' d : A} (h : Cyc c d) (h' : Cyc c' d) : c = c' := by
  rcases h with ⟨hcd, hb⟩ | ⟨hmax, hmin⟩ <;> rcases h' with ⟨hcd', hb'⟩ | ⟨hmax', hmin'⟩
  · rcases lt_trichotomy c c' with hlt | heq | hgt
    · exact absurd ⟨hlt, hcd'⟩ (hb c')
    · exact heq
    · exact absurd ⟨hgt, hcd⟩ (hb' c)
  · exact absurd (hmin' c) (not_le.mpr hcd)
  · exact absurd (hmin c') (not_le.mpr hcd')
  · exact le_antisymm (hmax' c) (hmax c')

variable [Finite A]

theorem exists_cyc (c : A) : ∃ d, Cyc c d := by
  classical
  have := Fintype.ofFinite A
  have : Nonempty A := ⟨c⟩
  by_cases hmax : ∀ a : A, a ≤ c
  · obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    exact ⟨m, Or.inr ⟨hmax, hm⟩⟩
  · push Not at hmax
    have hne : (Finset.univ.filter fun a : A => c < a).Nonempty := by
      obtain ⟨a, ha⟩ := hmax
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    refine ⟨(Finset.univ.filter fun a : A => c < a).min' hne, Or.inl ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp ((Finset.univ.filter fun a : A => c < a).min'_mem hne)).2
    · rintro a ⟨hca, haw⟩
      exact absurd ((Finset.univ.filter fun a : A => c < a).min'_le
        a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩)) (not_le.mpr haw)

/-- The cyclic successor. -/
noncomputable def succC (c : A) : A := Classical.choose (exists_cyc c)

theorem cyc_succC (c : A) : Cyc c (succC c) := Classical.choose_spec (exists_cyc c)

/-- A property preserved by the cyclic successor holds everywhere once it holds somewhere. -/
theorem cyc_all {P : A → Prop} (hstep : ∀ c d, Cyc c d → P c → P d) {c₀ : A} (h₀ : P c₀) :
    ∀ d, P d := by
  have up : ∀ c, P c → ∀ d, c ≤ d → P d := by
    intro c hc
    refine order_induction (P := fun d => c ≤ d → P d) ?_ ?_
    · intro z hz hcz
      rw [le_antisymm (hz c) hcz]
      exact hc
    · intro w z hwz hnb ih hcz
      by_cases hcw : c ≤ w
      · exact hstep w z (Or.inl ⟨hwz, hnb⟩) (ih hcw)
      · push Not at hcw
        rcases lt_or_eq_of_le hcz with hlt | heq
        · exact absurd ⟨hcw, hlt⟩ (hnb c)
        · exact heq ▸ hc
  have : Nonempty A := ⟨c₀⟩
  obtain ⟨M, hM⟩ := Finite.exists_max (id : A → A)
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hPM : P M := up c₀ h₀ M (hM c₀)
  have hPm : P m := hstep M m (Or.inr ⟨hM, hm⟩) hPM
  exact fun d => up m hPm d (hm d)

end Cyc

/-! ### The counting hypotheses -/

section Good

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]

/-- The heavy edges, enumerated. -/
def hvMap : (Bool × A × A) ⊕ A → W1 A × W2 A
  | .inl (true, x, c) => (.posA x c, .negA x c)
  | .inl (false, x, c) => (.negB x c, .posB x c)
  | .inr c => (.d1 c, .d2 c)

/-- The special nodes, enumerated. -/
def sMap : (Bool × Bool × A × A) ⊕ (Bool × A) → W1 A ⊕ W2 A
  | .inl (true, true, x, c) => .inl (.impAB x c)
  | .inl (true, false, x, c) => .inr (.impBA x c)
  | .inl (false, true, x, c) => .inr (.starL1 x c)
  | .inl (false, false, x, c) => .inr (.starL2 x c)
  | .inr (true, c) => .inr (.t c)
  | .inr (false, c) => .inr (.cl c)

omit [Language.sat.Structure A] [LinearOrder A] [Fintype A] in
theorem hvMap_injective : Function.Injective (hvMap (A := A)) := by
  rintro (⟨⟨⟩ | ⟨⟩, x, c⟩ | c) (⟨⟨⟩ | ⟨⟩, x', c'⟩ | c') h <;> simp_all [hvMap]

omit [Language.sat.Structure A] [LinearOrder A] [Fintype A] in
theorem sMap_injective : Function.Injective (sMap (A := A)) := by
  rintro (⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩, x, c⟩ | ⟨⟨⟩ | ⟨⟩, c⟩) (⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩, x', c'⟩ | ⟨⟨⟩ | ⟨⟩, c'⟩) h <;>
    simp_all [sMap]

theorem heavy_eq : (cE.filter fun p => cnum p = 2) = Finset.univ.image (hvMap (A := A)) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, mem_cE, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hCE, h2⟩
    cases i <;> cases j <;> simp only [CE, cnum] at hCE h2 <;> (try omega)
    · obtain ⟨rfl, rfl⟩ := hCE; exact ⟨.inl (true, _, _), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hCE; exact ⟨.inl (false, _, _), rfl⟩
    · obtain rfl := hCE; exact ⟨.inr _, rfl⟩
  · rintro ⟨k, hk⟩
    rcases k with ⟨⟨⟩ | ⟨⟩, x, c⟩ | c <;> simp only [hvMap, Prod.mk.injEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk <;> simp [CE, cnum]

theorem special_eq : (cS : Finset (W1 A ⊕ W2 A)) = Finset.univ.image (sMap (A := A)) := by
  ext a
  simp only [mem_cS, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases a with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _) <;>
      simp only [IsS] at h
    · exact ⟨.inl (true, true, _, _), rfl⟩
    · exact ⟨.inl (true, false, _, _), rfl⟩
    · exact ⟨.inl (false, true, _, _), rfl⟩
    · exact ⟨.inl (false, false, _, _), rfl⟩
    · exact ⟨.inr (true, _), rfl⟩
    · exact ⟨.inr (false, _), rfl⟩
  · rintro ⟨k, rfl⟩
    rcases k with ⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩, x, c⟩ | ⟨⟨⟩ | ⟨⟩, c⟩ <;> simp [sMap, IsS]

theorem good [Nonempty A] : Good (cE (A := A)) cnum cS := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ -
    cases i <;> cases j <;> simp [cnum]
  · rintro ⟨i, j⟩ hp hS
    rw [mem_cE] at hp
    simp only [mem_cS] at hS
    cases i <;> cases j <;> simp_all [CE, cnum, IsS]
  · rintro ⟨i, j⟩ hp hS
    rw [mem_cE] at hp
    simp only [mem_cS] at hS
    cases i <;> cases j <;> simp_all [CE, IsS]
  · rintro ⟨i, j⟩ hp h1
    rw [mem_cE] at hp
    simp only [mem_cS]
    cases i <;> cases j <;> simp_all [CE, cnum, IsS]
  · rw [heavy_eq, special_eq, Finset.card_image_of_injective _ hvMap_injective,
      Finset.card_image_of_injective _ sMap_injective]
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  · obtain ⟨c⟩ := ‹Nonempty A›
    rw [heavy_eq]
    exact ⟨hvMap (.inr c), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

end Good

/-! ### Degrees -/

section Degrees

variable {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]

theorem deg1_le {E : Finset (V₁ × V₂)} (i : V₁) (T : Finset V₂) (h : ∀ j, (i, j) ∈ E → j ∈ T) :
    (E.filter fun p => p.1 = i).card ≤ T.card := by
  refine le_trans (Finset.card_le_card (t := T.image fun j => (i, j)) ?_) Finset.card_image_le
  rintro ⟨i', j⟩ hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, rfl⟩ := hp
  exact Finset.mem_image_of_mem _ (h j hp)

theorem deg2_le {E : Finset (V₁ × V₂)} (j : V₂) (T : Finset V₁) (h : ∀ i, (i, j) ∈ E → i ∈ T) :
    (E.filter fun p => p.2 = j).card ≤ T.card := by
  refine le_trans (Finset.card_le_card (t := T.image fun i => (i, j)) ?_) Finset.card_image_le
  rintro ⟨i, j'⟩ hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, rfl⟩ := hp
  exact Finset.mem_image_of_mem _ (h i hp)

end Degrees

section Valid

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]

open Classical in
/-- The literal occurrences of `c`. -/
noncomputable def occs (c : A) : Finset (A × Bool) :=
  Finset.univ.filter fun xs => OccIn c xs.1 xs.2

/-- The literal node of an occurrence in the clause `c`. -/
def occ (c : A) : A × Bool → W1 A
  | (x, true) => .posA x c
  | (x, false) => .negB x c

omit [Language.sat.Structure A] [LinearOrder A] [Fintype A] in
theorem occ_injective (c : A) : Function.Injective (occ c) := by
  rintro ⟨x, ⟨⟩ | ⟨⟩⟩ ⟨x', ⟨⟩ | ⟨⟩⟩ h <;> simp_all [occ]

theorem mem_occs {c x : A} {s : Bool} : (x, s) ∈ occs c ↔ OccIn c x s := by
  classical
  simp [occs]

theorem nbr_cl {c : A} (hc : IsCl c) (i : W1 A) (h : CE i (.cl c)) :
    i ∈ (occs c).image (occ c) := by
  rw [Finset.mem_image]
  cases i with
  | posA x c' =>
    obtain ⟨rfl, _, hp⟩ := h
    exact ⟨(x, true), mem_occs.mpr ⟨hc, hp⟩, rfl⟩
  | negB x c' =>
    obtain ⟨rfl, _, hp⟩ := h
    exact ⟨(x, false), mem_occs.mpr ⟨hc, hp⟩, rfl⟩
  | d1 c' =>
    obtain ⟨rfl, h⟩ := h
    exact absurd hc h
  | impAB _ _ => exact absurd h id
  | starC _ _ => exact absurd h id

theorem occs_card_le_of_width (hW : WidthAtMostThree A) (c : A) : (occs c).card ≤ 3 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (s := occs c) (n := 4) hlt
  let g : Fin 4 → A × Bool := fun i => (T.equivFin.symm (Fin.cast hcard.symm i)).1
  have hg : ∀ i, OccIn c (g i).1 (g i).2 := fun i =>
    mem_occs.mp (hT (T.equivFin.symm (Fin.cast hcard.symm i)).2)
  obtain ⟨i, j, hij, hx, hs⟩ := hW c (fun i => (g i).1) (fun i => (g i).2) hg
  apply hij
  have : g i = g j := Prod.ext hx hs
  have := Subtype.ext this
  have := T.equivFin.symm.injective this
  exact Fin.cast_injective _ this

theorem width_of_occs_card (h : ∀ c : A, (occs c).card ≤ 3) : WidthAtMostThree A := by
  classical
  intro c x s hocc
  obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin 4))) (t := occs c) (f := fun i => (x i, s i))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.lt_succ_of_le (h c))
    (fun i _ => mem_occs.mpr (hocc i))
  exact ⟨i, j, hij, (Prod.ext_iff.mp he).1, (Prod.ext_iff.mp he).2⟩

theorem occs_card_le_deg (c : A) :
    (occs c).card ≤ ((cE (A := A)).filter fun p => p.2 = W2.cl c).card := by
  classical
  rw [← Finset.card_image_of_injective _ (f := fun xs => (occ c xs, W2.cl c))
    (fun a b h => occ_injective c (Prod.ext_iff.mp h).1)]
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_image] at hp
  obtain ⟨⟨x, s⟩, hxs, rfl⟩ := hp
  rw [mem_occs] at hxs
  rw [Finset.mem_filter, mem_cE]
  refine ⟨?_, rfl⟩
  cases s
  · exact ⟨rfl, hxs.1, hxs.2⟩
  · exact ⟨rfl, hxs.1, hxs.2⟩

theorem card_le_three {α : Type} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α).card ≤ 3 :=
  Finset.card_le_three

theorem valid_of (hW : WidthAtMostThree A) (hocc : ∀ c : A, IsCl c → ∃ x s, OccIn c x s) :
    gValid (cE (A := A)) (cnum (A := A)) 2 2 3 := by
  classical
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rintro ⟨i, j⟩ -
    cases i <;> cases j <;> simp [cnum]
  · intro i
    cases i with
    | posA x c => exact ⟨.negA x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | negB x c => exact ⟨.posB x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | impAB x c => exact ⟨.negA x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | starC x c => exact ⟨.starL1 x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | d1 c => exact ⟨.d2 c, mem_cE.mpr rfl⟩
  · intro j
    cases j with
    | negA x c => exact ⟨.posA x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | posB x c => exact ⟨.negB x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | impBA x c => exact ⟨.negB x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | starL1 x c => exact ⟨.starC x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | starL2 x c => exact ⟨.starC x c, mem_cE.mpr ⟨rfl, rfl⟩⟩
    | d2 c => exact ⟨.d1 c, mem_cE.mpr rfl⟩
    | t c => exact ⟨.d1 c, mem_cE.mpr rfl⟩
    | cl c =>
      by_cases hc : IsCl c
      · obtain ⟨x, s, hs⟩ := hocc c hc
        cases s
        · exact ⟨.negB x c, mem_cE.mpr ⟨rfl, hs.1, hs.2⟩⟩
        · exact ⟨.posA x c, mem_cE.mpr ⟨rfl, hs.1, hs.2⟩⟩
      · exact ⟨.d1 c, mem_cE.mpr ⟨rfl, hc⟩⟩
  · intro i
    cases i with
    | posA x c =>
      by_cases hp : ∃ c', Cyc c' c
      · obtain ⟨c', hc'⟩ := hp
        refine le_trans (deg1_le _ {.negA x c, .impBA x c', .cl c} ?_) (card_le_three _ _ _)
        intro j hj
        rw [mem_cE] at hj
        cases j <;> simp only [CE] at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, false_or, or_false, W2.negA.injEq, W2.impBA.injEq, W2.cl.injEq]
        · exact ⟨hj.1.symm, hj.2.symm⟩
        · exact ⟨hj.1.symm, cyc_injective hj.2 hc'⟩
        · exact hj.1.symm
        all_goals exact absurd hj id
      · refine le_trans (deg1_le _ {.negA x c, .cl c, .cl c} ?_) (card_le_three _ _ _)
        intro j hj
        rw [mem_cE] at hj
        cases j <;> simp only [CE] at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, false_or, or_false, W2.negA.injEq, W2.cl.injEq, or_self]
        · exact ⟨hj.1.symm, hj.2.symm⟩
        · exact absurd ⟨_, hj.2⟩ hp
        · exact hj.1.symm
        all_goals exact absurd hj id
    | negB x c =>
      refine le_trans (deg1_le _ {.posB x c, .impBA x c, .cl c} ?_) (card_le_three _ _ _)
      intro j hj
      rw [mem_cE] at hj
      cases j <;> simp only [CE] at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W2.posB.injEq, W2.impBA.injEq, W2.cl.injEq]
      · exact ⟨hj.1.symm, hj.2.symm⟩
      · exact ⟨hj.1.symm, hj.2.symm⟩
      · exact hj.1.symm
      all_goals exact absurd hj id
    | impAB x c =>
      refine le_trans (deg1_le _ {.negA x c, .posB x c, .posB x c} ?_) (card_le_three _ _ _)
      intro j hj
      rw [mem_cE] at hj
      cases j <;> simp only [CE] at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W2.posB.injEq, W2.negA.injEq, or_self]
      · exact ⟨hj.1.symm, hj.2.symm⟩
      · exact ⟨hj.1.symm, hj.2.symm⟩
      all_goals exact absurd hj id
    | starC x c =>
      refine le_trans (deg1_le _ {.starL1 x c, .starL2 x c, .starL2 x c} ?_) (card_le_three _ _ _)
      intro j hj
      rw [mem_cE] at hj
      cases j <;> simp only [CE] at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W2.starL1.injEq, W2.starL2.injEq, or_self]
      · exact ⟨hj.1.symm, hj.2.symm⟩
      · exact ⟨hj.1.symm, hj.2.symm⟩
      all_goals exact absurd hj id
    | d1 c =>
      refine le_trans (deg1_le _ {.d2 c, .t c, .cl c} ?_) (card_le_three _ _ _)
      intro j hj
      rw [mem_cE] at hj
      cases j <;> simp only [CE] at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W2.d2.injEq, W2.t.injEq, W2.cl.injEq]
      · exact hj.symm
      · exact hj.symm
      · exact hj.1.symm
      all_goals exact absurd hj id
  · intro j
    cases j with
    | negA x c =>
      refine le_trans (deg2_le _ {.posA x c, .impAB x c, .impAB x c} ?_) (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W1.posA.injEq, W1.impAB.injEq, or_self]
      · exact ⟨hi.1, hi.2⟩
      · exact ⟨hi.1, hi.2⟩
      all_goals exact absurd hi id
    | posB x c =>
      refine le_trans (deg2_le _ {.negB x c, .impAB x c, .impAB x c} ?_) (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W1.negB.injEq, W1.impAB.injEq, or_self]
      · exact ⟨hi.1, hi.2⟩
      · exact ⟨hi.1, hi.2⟩
      all_goals exact absurd hi id
    | impBA x c =>
      refine le_trans (deg2_le _ {.negB x c, .posA x (succC c), .posA x (succC c)} ?_)
        (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, W1.negB.injEq, W1.posA.injEq, or_self]
      · exact ⟨hi.1, (cyc_functional (cyc_succC c) hi.2).symm⟩
      · exact ⟨hi.1, hi.2⟩
      all_goals exact absurd hi id
    | starL1 x c =>
      refine le_trans (deg2_le _ {.starC x c, .starC x c, .starC x c} ?_) (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        W1.starC.injEq, or_self]
      · exact ⟨hi.1, hi.2⟩
      all_goals exact absurd hi id
    | starL2 x c =>
      refine le_trans (deg2_le _ {.starC x c, .starC x c, .starC x c} ?_) (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        W1.starC.injEq, or_self]
      · exact ⟨hi.1, hi.2⟩
      all_goals exact absurd hi id
    | d2 c =>
      refine le_trans (deg2_le _ {.d1 c, .d1 c, .d1 c} ?_) (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        W1.d1.injEq, or_self]
      · exact hi
      all_goals exact absurd hi id
    | t c =>
      refine le_trans (deg2_le _ {.d1 c, .d1 c, .d1 c} ?_) (card_le_three _ _ _)
      intro i hi
      rw [mem_cE] at hi
      cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
        W1.d1.injEq, or_self]
      · exact hi
      all_goals exact absurd hi id
    | cl c =>
      by_cases hc : IsCl c
      · refine le_trans (deg2_le _ ((occs c).image (occ c)) ?_)
          (le_trans Finset.card_image_le (occs_card_le_of_width hW c))
        intro i hi
        exact nbr_cl hc i (mem_cE.mp hi)
      · refine le_trans (deg2_le _ {.d1 c, .d1 c, .d1 c} ?_) (card_le_three _ _ _)
        intro i hi
        rw [mem_cE] at hi
        cases i <;> simp only [CE] at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton,
          W1.d1.injEq, or_self]
        · exact absurd (hi.1 ▸ hi.2.1) hc
        · exact absurd (hi.1 ▸ hi.2.1) hc
        · exact hi.1
        all_goals exact absurd hi id

end Valid

/-! ### From a satisfying assignment to a partition (Claim 3.19 of the paper) -/

section Forward

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]

open Classical in
/-- The centre of the block of every node, for the assignment `ν` and a choice `ch` of a true
literal in every clause. -/
noncomputable def kappa (ν : A → Prop) (ch : A → A × Bool) : W1 A ⊕ W2 A → W1 A ⊕ W2 A
  | .inl (.posA x c) => if ν x then .inl (.posA x c) else .inr (.negA x c)
  | .inr (.negA x c) => if ν x then .inl (.posA x c) else .inr (.negA x c)
  | .inr (.posB x c) => if ν x then .inr (.posB x c) else .inl (.negB x c)
  | .inl (.negB x c) => if ν x then .inr (.posB x c) else .inl (.negB x c)
  | .inl (.impAB x c) => if ν x then .inr (.posB x c) else .inr (.negA x c)
  | .inr (.impBA x c) => if ν x then .inl (.posA x (succC c)) else .inl (.negB x c)
  | .inl (.starC x c) => .inl (.starC x c)
  | .inr (.starL1 x c) => .inl (.starC x c)
  | .inr (.starL2 x c) => .inl (.starC x c)
  | .inl (.d1 c) => .inl (.d1 c)
  | .inr (.d2 c) => .inl (.d1 c)
  | .inr (.t c) => .inl (.d1 c)
  | .inr (.cl c) =>
    if IsCl c then (if (ch c).2 then .inl (.posA (ch c).1 c) else .inl (.negB (ch c).1 c))
    else .inl (.d1 c)

theorem forward [Nonempty A] (hW : WidthAtMostThree A) (hS : Satisfiable A) :
    gYes (cE (A := A)) (cnum (A := A)) 2 2 3 := by
  classical
  obtain ⟨ν, hν⟩ := hS
  have hch : ∀ c : A, ∃ xs : A × Bool, IsCl c → (OccIn c xs.1 xs.2 ∧ (ν xs.1 ↔ xs.2 = true)) := by
    intro c
    by_cases hc : IsCl c
    · obtain ⟨x, hx⟩ := hν c hc
      rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
      · exact ⟨(x, true), fun _ => ⟨⟨hc, hp⟩, by simp [hx]⟩⟩
      · exact ⟨(x, false), fun _ => ⟨⟨hc, hn⟩, by simp [hx]⟩⟩
    · exact ⟨(c, true), fun h => absurd h hc⟩
  choose ch hch using hch
  have hocc : ∀ c : A, IsCl c → ∃ x s, OccIn c x s := fun c hc =>
    ⟨(ch c).1, (ch c).2, (hch c hc).1⟩
  refine ⟨valid_of hW hocc, ?_⟩
  have hadj : ∀ i j, Adj (cE (A := A)) (.inl i) (.inr j) ↔ CE i j := fun i j => mem_cE
  have hadj' : ∀ i j, Adj (cE (A := A)) (.inr j) (.inl i) ↔ CE i j := fun i j => mem_cE
  have k1 : ∀ a, kappa ν ch (kappa ν ch a) = kappa ν ch a := by
    rintro ((⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c) |
      (⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c | c | c))
    all_goals try (by_cases hx : ν x <;> simp [kappa, hx])
    all_goals try simp [kappa]
    by_cases hc : IsCl c
    · obtain ⟨-, hs⟩ := hch c hc
      cases h2 : (ch c).2 <;> simp_all [kappa]
    · simp [kappa, hc]
  have k2 : ∀ a, kappa ν ch a ≠ a → Adj cE a (kappa ν ch a) := by
    rintro ((⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c) |
      (⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c | c | c)) hne
    all_goals try (by_cases hx : ν x <;> simp [kappa, hx, hadj, hadj', CE, cyc_succC] at hne ⊢)
    all_goals try simp [kappa, hadj, hadj', CE] at hne ⊢
    by_cases hc : IsCl c
    · obtain ⟨hocc, -⟩ := hch c hc
      cases h2 : (ch c).2
      · simp only [kappa, hc, h2, if_true, Bool.false_eq_true, if_false, hadj']
        rw [h2] at hocc
        exact ⟨rfl, hocc.1, hocc.2⟩
      · simp only [kappa, hc, h2, if_true, hadj']
        rw [h2] at hocc
        exact ⟨rfl, hocc.1, hocc.2⟩
    · simp only [kappa, hc, if_false, hadj']
      exact ⟨rfl, hc⟩
  have k3 : ∀ a, kappa ν ch a = a → ∃ b, b ≠ a ∧ kappa ν ch b = a := by
    rintro ((⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c) |
      (⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c | c | c)) h
    · by_cases hx : ν x
      · exact ⟨.inr (.negA x c), by simp, by simp [kappa, hx]⟩
      · simp [kappa, hx] at h
    · by_cases hx : ν x
      · simp [kappa, hx] at h
      · exact ⟨.inr (.posB x c), by simp, by simp [kappa, hx]⟩
    · by_cases hx : ν x <;> simp [kappa, hx] at h
    · exact ⟨.inr (.starL1 x c), by simp, by simp [kappa]⟩
    · exact ⟨.inr (.d2 c), by simp, by simp [kappa]⟩
    · by_cases hx : ν x
      · simp [kappa, hx] at h
      · exact ⟨.inl (.posA x c), by simp, by simp [kappa, hx]⟩
    · by_cases hx : ν x
      · exact ⟨.inl (.negB x c), by simp, by simp [kappa, hx]⟩
      · simp [kappa, hx] at h
    · by_cases hx : ν x <;> simp [kappa, hx] at h
    · simp [kappa] at h
    · simp [kappa] at h
    · simp [kappa] at h
    · simp [kappa] at h
    · by_cases hc : IsCl c
      · cases h2 : (ch c).2 <;> simp [kappa, hc, h2] at h
      · simp [kappa, hc] at h
  have k4 : ∀ s ∈ cS, kappa ν ch s ≠ s := by
    rintro ((⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c) |
      (⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c | c | c)) hs <;>
      simp only [mem_cS, IsS] at hs
    · by_cases hx : ν x <;> simp [kappa, hx]
    · by_cases hx : ν x <;> simp [kappa, hx]
    · simp [kappa]
    · simp [kappa]
    · simp [kappa]
    · by_cases hc : IsCl c
      · cases h2 : (ch c).2 <;> simp [kappa, hc, h2]
      · simp [kappa, hc]
  have k5 : ∀ p ∈ cE, cnum p = 2 → kappa ν ch (Sum.inl p.1) = kappa ν ch (Sum.inr p.2) := by
    rintro ⟨i, j⟩ hp h2
    rw [mem_cE] at hp
    rcases i with ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, c⟩ | c <;>
      rcases j with ⟨x', c'⟩ | ⟨x', c'⟩ | ⟨x', c'⟩ | ⟨x', c'⟩ | ⟨x', c'⟩ | c' | c' | c' <;>
      simp only [CE, cnum] at hp h2 <;> (try omega) <;> (try exact absurd hp id)
    · obtain ⟨rfl, rfl⟩ := hp
      by_cases hx : ν x <;> simp [kappa, hx]
    · obtain ⟨rfl, rfl⟩ := hp
      by_cases hx : ν x <;> simp [kappa, hx]
    · obtain rfl := hp
      simp [kappa]
  exact exists_sol_of_center good (kappa ν ch) k1 k2 k3 k4 k5

end Forward

/-! ### From a partition to a satisfying assignment (Claims 3.17 and 3.18 of the paper) -/

section Backward

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A]

theorem backward [Nonempty A] (h : gYes (cE (A := A)) (cnum (A := A)) 2 2 3) :
    ThreeSatisfiable A := by
  classical
  obtain ⟨hv, P, hsol, hq⟩ := h
  refine ⟨?_, ?_⟩
  · apply width_of_occs_card
    intro c
    exact le_trans (occs_card_le_deg c) (hv.2.2.2.2.2.1 (.cl c))
  have hblock : ∀ X ∈ P.parts, gBlock cE X := fun X hX => (hsol X hX).1
  have hheavy := heavy_subset_of_ge good P hblock hq
  have hpm : ∀ a, P.part a ∈ P.parts := fun a => P.part_mem.mpr (Finset.mem_univ a)
  have hself : ∀ a, a ∈ P.part a := fun a => P.mem_part (Finset.mem_univ a)
  have hcomp : ∀ i j, P.part (Sum.inl i) = P.part (Sum.inr j) → CE i j := by
    intro i j h
    have := (hblock _ (hpm (Sum.inl i))).1 i j (hself _) (h ▸ hself _)
    exact mem_cE.mp this
  have hnb1 : ∀ i, ∃ j, P.part (Sum.inl i) = P.part (Sum.inr j) ∧ CE i j := by
    intro i
    obtain ⟨-, -, ⟨j, hj⟩⟩ := hblock _ (hpm (Sum.inl i))
    have heq : P.part (Sum.inr j) = P.part (Sum.inl i) := P.part_eq_of_mem (hpm _) hj
    exact ⟨j, heq.symm, hcomp i j heq.symm⟩
  have hnb2 : ∀ j, ∃ i, P.part (Sum.inl i) = P.part (Sum.inr j) ∧ CE i j := by
    intro j
    obtain ⟨-, ⟨i, hi⟩, -⟩ := hblock _ (hpm (Sum.inr j))
    have heq : P.part (Sum.inl i) = P.part (Sum.inr j) := P.part_eq_of_mem (hpm _) hi
    exact ⟨i, heq, hcomp i j heq⟩
  have hhv : ∀ i j, CE i j → cnum (i, j) = 2 → P.part (Sum.inl i) = P.part (Sum.inr j) := by
    intro i j hij h2
    have hp : (i, j) ∈ gInduced cE P.parts :=
      hheavy (Finset.mem_filter.mpr ⟨mem_cE.mpr hij, h2⟩)
    obtain ⟨-, Y, hY, h1, h2⟩ := Finset.mem_filter.mp hp
    exact (P.part_eq_of_mem hY h1).trans (P.part_eq_of_mem hY h2).symm
  have hA : ∀ x c : A, P.part (Sum.inl (W1.posA x c)) = P.part (Sum.inr (W2.negA x c)) :=
    fun x c => hhv _ _ ⟨rfl, rfl⟩ rfl
  have hB : ∀ x c : A, P.part (Sum.inl (W1.negB x c)) = P.part (Sum.inr (W2.posB x c)) :=
    fun x c => hhv _ _ ⟨rfl, rfl⟩ rfl
  -- the negative literal node of copy `A` is with its implication node
  let NegA : A → A → Prop := fun x c =>
    P.part (Sum.inr (W2.negA x c)) = P.part (Sum.inl (W1.impAB x c))
  -- the positive literal node of copy `B` is with its implication node
  let PosB : A → A → Prop := fun x c =>
    P.part (Sum.inr (W2.posB x c)) = P.part (Sum.inl (W1.impAB x c))
  have excl1 : ∀ (x c : A) j, P.part (Sum.inl (W1.posA x c)) = P.part (Sum.inr j) →
      ¬ CE (W1.impAB x c) j → ¬ NegA x c := by
    intro x c j h hn hneg
    apply hn
    apply hcomp
    rw [← h, hA]
    exact hneg.symm
  have excl2 : ∀ (x c : A) j, P.part (Sum.inl (W1.negB x c)) = P.part (Sum.inr j) →
      ¬ CE (W1.impAB x c) j → ¬ PosB x c := by
    intro x c j h hn hpos
    apply hn
    apply hcomp
    rw [← h, hB]
    exact hpos.symm
  have imp1 : ∀ x c : A, NegA x c ∨ PosB x c := by
    intro x c
    obtain ⟨j, hj, hce⟩ := hnb1 (W1.impAB x c)
    cases j with
    | negA x' c' =>
      obtain ⟨rfl, rfl⟩ := hce
      exact Or.inl hj.symm
    | posB x' c' =>
      obtain ⟨rfl, rfl⟩ := hce
      exact Or.inr hj.symm
    | _ => exact absurd hce id
  have prop : ∀ x c d : A, Cyc c d → ¬ NegA x c → ¬ NegA x d := by
    intro x c d hcd hn
    have hpos : PosB x c := (imp1 x c).resolve_left hn
    obtain ⟨i, hi, hce⟩ := hnb2 (W2.impBA x c)
    cases i with
    | negB x' c' =>
      obtain ⟨rfl, rfl⟩ := hce
      exact absurd hpos (excl2 x' c' _ hi id)
    | posA x' d' =>
      obtain ⟨rfl, hcd'⟩ := hce
      obtain rfl := cyc_functional hcd hcd'
      exact excl1 x' d _ hi id
    | _ => exact absurd hce id
  let ν : A → Prop := fun x => ∃ c, ¬ NegA x c
  have hall : ∀ x, ν x → ∀ d, ¬ NegA x d := by
    rintro x ⟨c, hc⟩
    exact cyc_all (prop x) hc
  refine ⟨ν, fun c hc => ?_⟩
  obtain ⟨i, hi, hce⟩ := hnb2 (W2.cl c)
  cases i with
  | posA x c' =>
    obtain ⟨rfl, -, hp⟩ := hce
    exact ⟨x, Or.inl ⟨hp, c', excl1 x c' _ hi id⟩⟩
  | negB x c' =>
    obtain ⟨rfl, -, hn⟩ := hce
    refine ⟨x, Or.inr ⟨hn, fun hx => ?_⟩⟩
    have hpos : PosB x c' := (imp1 x c').resolve_left (hall x hx c')
    exact excl2 x c' _ hi id hpos
  | d1 c' =>
    obtain ⟨rfl, hn⟩ := hce
    exact absurd hc hn
  | _ => exact absurd hce id

/-- **The clean graph is a yes-instance of D-3GMOP exactly for the yes-instances of 3SAT.** -/
theorem threeSat_iff_gYes [Nonempty A] :
    ThreeSatisfiable A ↔ gYes (cE (A := A)) (cnum (A := A)) 2 2 3 :=
  ⟨fun h => forward h.1 h.2, backward⟩

end Backward

end GM
