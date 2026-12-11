import Proof.Interp

/-!
# Reading the output structure back

The output structure `MAProof.MM c A` of the interpretation is read by `Spec.instOf` as
the input `⟨S, Q, ∅, ()⟩`, `Q` being the template with its holes filled by the constant
tables, whose constants are the ranks of the marker elements.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MAProof

open FirstOrder Language Structure Problem DescriptiveComplexity Spec

variable {L : FirstOrder.Language.{0, 0}} (c : Cfg L) (A : Type) [L.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev MM : Type := c.interp.Map A

noncomputable instance MM.instLinearOrder : LinearOrder (MM c A) := tagTupleOrder

instance MM.instFintype [Fintype A] : Fintype (MM c A) :=
  inferInstanceAs (Fintype (c.Tg × (Fin c.dim → A)))

variable {c A}

/-- The valuation of the two arguments of a binary atom. -/
def vv (x y : MM c A) : Fin 2 × Fin c.dim → A := fun q => (![x, y] q.1).2 q.2

/-- The valuation of the argument of a unary atom. -/
def vv1 (x : MM c A) : Fin 1 × Fin c.dim → A := fun q => (![x] q.1).2 q.2

@[simp] theorem vv_zero (x y : MM c A) (j : Fin c.dim) : vv x y (0, j) = x.2 j := rfl
@[simp] theorem vv_one (x y : MM c A) (j : Fin c.dim) : vv x y (1, j) = y.2 j := rfl
@[simp] theorem vv1_zero (x : MM c A) (j : Fin c.dim) : vv1 x (0, j) = x.2 j := rfl

theorem relMap₂ (R : Language.maRARel 2) (x y : MM c A) :
    RelMap (L := Spec.L) R ![x, y] ↔ (c.relF R ![x.1, y.1]).Realize (vv x y) := by
  change (c.relF R _).Realize _ ↔ _
  have : (fun i => (![x, y] i).1) = ![x.1, y.1] := by
    funext i; fin_cases i <;> rfl
  rw [this]
  rfl

theorem relMap₁ (R : Language.maRARel 1) (x : MM c A) :
    RelMap (L := Spec.L) R ![x] ↔ (c.relF R ![x.1]).Realize (vv1 x) := by
  change (c.relF R _).Realize _ ↔ _
  have : (fun i => (![x] i).1) = ![x.1] := by
    funext i; fin_cases i; rfl
  rw [this]
  rfl

/-! ### The order -/

theorem hlt (x y : MM c A) : RelMap (L := Spec.L) maLt ![x, y] ↔ x < y := by
  rw [relMap₂]
  simp only [Cfg.relF, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel]
  rw [realize_lexLeF, realize_lexLeF]
  have h1 : (x.1, fun i => vv x y (0, i)) = x := rfl
  have h2 : (y.1, fun i => vv x y (1, i)) = y := rfl
  have h3 : ((![x.1, y.1] 1 : c.Tg), fun i => (vv x y ∘ c.swapArgs) (0, i)) = y := rfl
  have h4 : ((![x.1, y.1] 0 : c.Tg), fun i => (vv x y ∘ c.swapArgs) (1, i)) = x := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  exact (and_congr (tagTupleLe_iff_le (Tag := c.Tg) x y)
    (not_congr (tagTupleLe_iff_le (Tag := c.Tg) y x))).trans
      (lt_iff_le_not_ge (α := MM c A) (a := x) (b := y)).symm

/-! ### The least tuple -/

section Canon

variable [Fintype A] [Nonempty A]

/-- The least element of the instance. -/
noncomputable def a₀ (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finset.univ : Finset A).min' Finset.univ_nonempty

/-- The least tuple. -/
noncomputable def canonT (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] (d : ℕ) :
    Fin d → A := fun _ => a₀ A

theorem a₀_le (z : A) : a₀ A ≤ z := Finset.min'_le _ _ (Finset.mem_univ z)

theorem canon_iff {d : ℕ} (b : Fin d → A) : (∀ j z, b j ≤ z) ↔ b = canonT A d := by
  constructor
  · intro h
    funext j
    exact le_antisymm (h j _) (a₀_le _)
  · rintro rfl j z
    exact a₀_le z

end Canon

/-! ### Realization of the coordinate formulas -/

section Realize

variable [Fintype A] [Nonempty A] (x y : MM c A)

theorem realize_canonF1 : (c.canonF 1).Realize (vv x y) ↔ y.2 = canonT A c.dim := by
  simp only [Cfg.canonF, Formula.realize_iInf, realize_minF, vv_one]
  exact canon_iff _

theorem realize_canonF0 : (c.canonF 0).Realize (vv x y) ↔ x.2 = canonT A c.dim := by
  simp only [Cfg.canonF, Formula.realize_iInf, realize_minF, vv_zero]
  exact canon_iff _

theorem realize_canonF0' : (c.canonF 0).Realize (vv1 x) ↔ x.2 = canonT A c.dim := by
  simp only [Cfg.canonF, Formula.realize_iInf, realize_minF, vv1_zero]
  exact canon_iff _

theorem realize_eqTF : c.eqTF.Realize (vv x y) ↔ y.2 = x.2 := by
  simp only [Cfg.eqTF, Formula.realize_iInf, realize_eqF', vv_zero, vv_one]
  exact ⟨fun h => funext fun j => (h j).symm, fun h j => by rw [h]⟩

theorem realize_diagF (j : Fin c.dim) : (c.diagF j).Realize (vv x y) ↔ y.2 = fun _ => x.2 j := by
  simp only [Cfg.diagF, Formula.realize_iInf, realize_eqF', vv_zero, vv_one]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

theorem realize_psiF (h : HD L) : (c.psiF h).Realize (vv x y) ↔ psi h x.2 := by
  obtain ⟨k, R | o⟩ := h
  · simp only [Cfg.psiF, psi]
    by_cases hk : k ≤ c.dim
    · simp only [hk, dite_true, exists_true_left]
      exact Iff.rfl
    · simp [hk]
  · simp [Cfg.psiF, psi]

theorem realize_maxF : c.maxF.Realize (vv x y) ↔ ∀ z : Fin c.dim → A, ¬ toLex x.2 < toLex z := by
  simp only [Cfg.maxF, Formula.realize_iAlls, Formula.realize_not, realize_lexLtF,
    Sum.elim_inl, Sum.elim_inr, vv_zero]

theorem realize_succF : c.succF.Realize (vv x y) ↔
    toLex x.2 < toLex y.2 ∧ ∀ z : Fin c.dim → A, ¬ (toLex x.2 < toLex z ∧ toLex z < toLex y.2) := by
  simp only [Cfg.succF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not,
    realize_lexLtF, Sum.elim_inl, Sum.elim_inr, vv_zero, vv_one]

end Realize

/-! ### Elements -/

section Elements

/-- An element of the output universe. -/
def el (t : TgR) (h : t ∈ c.tagSet) (a : Fin c.dim → A) : MM c A := (⟨t, h⟩, a)

theorem eq_el_iff {t : TgR} {h : t ∈ c.tagSet} {a : Fin c.dim → A} (y : MM c A) :
    y = el t h a ↔ y.1.1 = t ∧ y.2 = a := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) h2

@[simp] theorem el_fst (t : TgR) (h : t ∈ c.tagSet) (a : Fin c.dim → A) :
    (el t h a).1.1 = t := rfl
@[simp] theorem el_snd (t : TgR) (h : t ∈ c.tagSet) (a : Fin c.dim → A) :
    (el t h a).2 = a := rfl

theorem el_lt_el_of_key {t t' : TgR} {h : t ∈ c.tagSet} {h' : t' ∈ c.tagSet}
    {a a' : Fin c.dim → A} (hk : TgR.key t < TgR.key t') : el t h a < el t' h' a' := by
  have hle : (el t h a : MM c A) ≤ el t' h' a' :=
    (tagTupleLe_iff_le (Tag := c.Tg) (el t h a) (el t' h' a')).mp (Or.inl hk)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have := congrArg (fun z : MM c A => z.1.1) heq
  simp only [el_fst] at this
  subst this
  exact lt_irrefl _ hk

theorem el_lt_el_of_lex {t : TgR} {h : t ∈ c.tagSet} {a a' : Fin c.dim → A}
    (hk : toLex a < toLex a') : el t h a < el t h a' := by
  have hle : (el t h a : MM c A) ≤ el t h a' := by
    refine (tagTupleLe_iff_le (Tag := c.Tg) (el t h a) (el t h a')).mp (Or.inr ⟨rfl, ?_⟩)
    obtain ⟨j, hj1, hj2⟩ := hk
    exact Or.inr ⟨j, fun i hi => hj1 i hi, hj2⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have := congrArg (fun z : MM c A => z.2) heq
  simp only [el_snd] at this
  subst this
  exact lt_irrefl _ hk

theorem pairwise_ofFn_el {n : ℕ} (f : Fin n → TgR) (hf : ∀ i, f i ∈ c.tagSet)
    (hmono : ∀ i j, i < j → TgR.key (f i) < TgR.key (f j)) (a : Fin c.dim → A) :
    (List.ofFn fun i => el (f i) (hf i) a).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun i j hij => el_lt_el_of_key (hmono i j hij)

end Elements

/-! ### The table of the output structure -/

section Table

variable [Fintype A] [Nonempty A]

local notation "NN" => Nat.card (MM c A)
local notation "tab" => tableOf (MM c A)
local notation "rk" => rankOf (MM c A)

theorem hlt' : ∀ x y : MM c A, RelMap (L := Spec.L) maLt ![x, y] ↔ x < y := hlt

theorem relMap_bit (y : MM c A) :
    RelMap (L := Spec.L) maBit ![y] ↔ (∃ j, y.1.1 = .bit j) ∧ y.2 = canonT A c.dim := by
  rw [relMap₁]
  simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, realize_canonF0']

theorem relMap_sym (y : MM c A) :
    RelMap (L := Spec.L) maSym ![y] ↔ (∃ j, y.1.1 = .sym j) ∧ y.2 = canonT A c.dim := by
  rw [relMap₁]
  simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, realize_canonF0']

theorem relMap_root (y : MM c A) :
    RelMap (L := Spec.L) maRoot ![y] ↔ y.1.1 = .node [] ∧ y.2 = canonT A c.dim := by
  rw [relMap₁]
  simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, realize_canonF0']

theorem not_relMap_fact (y : MM c A) : ¬ RelMap (L := Spec.L) maFact ![y] := by
  rw [relMap₁]
  simp [Cfg.relF]

theorem not_relMap_ans (y : MM c A) : ¬ RelMap (L := Spec.L) maAns ![y] := by
  rw [relMap₁]
  simp [Cfg.relF]

theorem relMap_numA (x y : MM c A) :
    RelMap (L := Spec.L) maNumA ![x, y] ↔
      (∃ l, y.1.1 = .bit l ∧ (c.numAOf x.1.1).testBit l) ∧ y.2 = canonT A c.dim := by
  rw [relMap₂]
  simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, Matrix.cons_val_one, realize_canonF1]

theorem relMap_numB (x y : MM c A) :
    RelMap (L := Spec.L) maNumB ![x, y] ↔
      (∃ l, y.1.1 = .bit l ∧ (c.numBOf x.1.1).testBit l) ∧ y.2 = canonT A c.dim := by
  rw [relMap₂]
  simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, Matrix.cons_val_one, realize_canonF1]

theorem relMap_symBelow (x y : MM c A) :
    RelMap (L := Spec.L) maSymBelow ![x, y] ↔
      (∃ l, y.1.1 = .sym l ∧ l < c.relOf x.1.1) ∧ y.2 = canonT A c.dim := by
  rw [relMap₂]
  simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, Matrix.cons_val_one, realize_canonF1]

theorem relMap_val (x y : MM c A) :
    RelMap (L := Spec.L) maVal ![x, y] ↔ (c.valF x.1.1 y.1.1).Realize (vv x y) := by
  rw [relMap₂]
  rfl

theorem relMap_child₁ (x y : MM c A) :
    RelMap (L := Spec.L) maChild₁ ![x, y] ↔ (c.ch1F x.1.1 y.1.1).Realize (vv x y) := by
  rw [relMap₂]
  rfl

theorem relMap_child₂ (x y : MM c A) :
    RelMap (L := Spec.L) maChild₂ ![x, y] ↔ (c.ch2F x.1.1 y.1.1).Realize (vv x y) := by
  rw [relMap₂]
  rfl

theorem relMap_entry (x y : MM c A) :
    RelMap (L := Spec.L) maEntry ![x, y] ↔ (c.entF x.1.1 y.1.1).Realize (vv x y) := by
  rw [relMap₂]
  rfl

theorem kindIs (x : MM c A) : KindIs tab (rk x) (c.kindOf x.1.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [r1_rank_eq hlt', relMap₁]
    simp only [Cfg.relF, realize_gd, Matrix.cons_val_zero, Formula.realize_top, and_true]

/-- The `j`-th bit position. -/
noncomputable def bitE (j : Fin c.nb) : MM c A := el (.bit j) ((c.mem_bit _).mpr j.2) (canonT A c.dim)

/-- The `j`-th schema symbol. -/
noncomputable def symE (j : Fin c.S.length) : MM c A := el (.sym j) ((c.mem_sym _).mpr j.2) (canonT A c.dim)

theorem bits_eq : bits NN tab = (List.ofFn (bitE (c := c) (A := A))).map rk := by
  unfold bits
  apply sel_eq hlt' _ (fun y => RelMap (L := Spec.L) maBit ![y]) (fun m => r1_iff _ _)
  · exact pairwise_ofFn_el _ _ (fun i j hij => by simpa [TgR.key, Prod.Lex.toLex_lt_toLex]) _
  · intro y
    rw [relMap_bit, List.mem_ofFn]
    constructor
    · rintro ⟨⟨j, hj⟩, h2⟩
      have hjn : j < c.nb := by
        have := y.1.2
        rw [hj] at this
        simpa using this
      exact ⟨⟨j, hjn⟩, ((eq_el_iff _).mpr ⟨hj, h2⟩).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j, rfl⟩, rfl⟩

theorem syms_eq : syms NN tab = (List.ofFn (symE (c := c) (A := A))).map rk := by
  unfold syms
  apply sel_eq hlt' _ (fun y => RelMap (L := Spec.L) maSym ![y]) (fun m => r1_iff _ _)
  · exact pairwise_ofFn_el _ _ (fun i j hij => by simpa [TgR.key, Prod.Lex.toLex_lt_toLex]) _
  · intro y
    rw [relMap_sym, List.mem_ofFn]
    constructor
    · rintro ⟨⟨j, hj⟩, h2⟩
      have hjn : j < c.S.length := by
        have := y.1.2
        rw [hj] at this
        simpa using this
      exact ⟨⟨j, hjn⟩, ((eq_el_iff _).mpr ⟨hj, h2⟩).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j, rfl⟩, rfl⟩

theorem numOf_eq (R : Spec.L.Relations 2) (x : MM c A) (ν : ℕ)
    (hR : ∀ j : Fin c.nb, RelMap (L := Spec.L) R ![x, bitE j] ↔ ν.testBit j)
    (hν : ν < 2 ^ c.nb) : numOf NN tab R (rk x) = ν := by
  unfold numOf
  rw [bits_eq, List.map_map]
  have : List.map (r2 tab R (rk x) ∘ rk) (List.ofFn (bitE (c := c) (A := A))) =
      (List.range c.nb).map ν.testBit := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, List.getElem_range]
    rw [r2_rank_rank hlt']
    have := hR ⟨j, by simpa using h₁⟩
    by_cases hb : ν.testBit j <;> simp_all
  rw [this, binRead_testBit, Nat.mod_eq_of_lt hν]

theorem numA_eq (x : MM c A) (h : c.numAOf x.1.1 < 2 ^ c.nb) :
    numOf NN tab maNumA (rk x) = c.numAOf x.1.1 := by
  refine numOf_eq _ x _ (fun j => ?_) h
  rw [relMap_numA]
  simp [bitE]

theorem numB_eq (x : MM c A) (h : c.numBOf x.1.1 < 2 ^ c.nb) :
    numOf NN tab maNumB (rk x) = c.numBOf x.1.1 := by
  refine numOf_eq _ x _ (fun j => ?_) h
  rw [relMap_numB]
  simp [bitE]

theorem symOf_eq (x : MM c A) (h : c.relOf x.1.1 ≤ c.S.length) :
    symOf NN tab (rk x) = c.relOf x.1.1 := by
  unfold symOf
  rw [syms_eq, List.filter_map, List.length_map, List.ofFn_eq_map]
  have hf : ∀ j : Fin c.S.length, (r2 tab maSymBelow (rk x) ∘ rk) (symE j) =
      decide ((j : ℕ) < c.relOf x.1.1) := by
    intro j
    simp only [Function.comp_apply]
    rw [r2_rank_rank hlt']
    congr 1
    rw [relMap_symBelow]
    simp [symE]
  rw [List.filter_map, List.length_map]
  have : List.filter ((r2 tab maSymBelow (rk x) ∘ rk) ∘ symE) (List.finRange c.S.length) =
      List.filter (fun j : Fin c.S.length => decide ((j : ℕ) < c.relOf x.1.1))
        (List.finRange c.S.length) := by
    congr 1
    funext j
    exact hf j
  rw [this]
  have h2 := length_filter_range_lt (c.relOf x.1.1) c.S.length
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map] at h2
  rw [show (fun j : Fin c.S.length => decide ((j : ℕ) < c.relOf x.1.1)) =
    (fun k => decide (k < c.relOf x.1.1)) ∘ (fun j : Fin c.S.length => (j : ℕ)) from rfl, h2]
  omega

theorem pick_r2 (R : Spec.L.Relations 2) (x y₀ : MM c A)
    (h : ∀ y, RelMap (L := Spec.L) R ![x, y] ↔ y = y₀) : pick NN (r2 tab R (rk x)) = rk y₀ :=
  pick_eq hlt' _ y₀ fun m => (r2_rank hlt' R x m).trans (by simp only [h])

theorem child_eq (R : Spec.L.Relations 2) (x y₀ : MM c A)
    (h : ∀ y, RelMap (L := Spec.L) R ![x, y] ↔ y = y₀) :
    child NN tab R (rk x) = ⟨rk y₀, Nat.lt_succ_of_lt (rank_lt_card hlt' y₀)⟩ :=
  Fin.ext (pick_r2 R x y₀ h)

theorem cstOf_eq' (x y₀ : MM c A) (h : ∀ y, RelMap (L := Spec.L) maVal ![x, y] ↔ y = y₀) :
    cstOf NN tab (rk x) = rk y₀ :=
  pick_r2 _ x y₀ h

theorem entries_eq (x : MM c A) (l : List (MM c A)) (hl : l.Pairwise (· < ·))
    (h : ∀ e, RelMap (L := Spec.L) maEntry ![e, x] ↔ e ∈ l) : entries NN tab (rk x) = l.map rk :=
  sel_eq hlt' _ (fun e => RelMap (L := Spec.L) maEntry ![e, x]) (fun m => r2_rank' hlt' maEntry m x)
    l hl h

end Table

/-! ### The tuples in lexicographic order -/

section LexList

variable (c A) [Fintype A] [Nonempty A]

/-- The order isomorphism numbering the tuples lexicographically. -/
noncomputable def lexIso : Fin (Fintype.card (Lex (Fin c.dim → A))) ≃o Lex (Fin c.dim → A) :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- The tuples, in lexicographic order. -/
noncomputable def lexList : List (Fin c.dim → A) := List.ofFn fun i => ofLex (lexIso c A i)

variable {c A}

theorem iso_lt (i j : Fin (Fintype.card (Lex (Fin c.dim → A)))) :
    (lexIso c A i : Lex (Fin c.dim → A)) < lexIso c A j ↔ i < j :=
  (lexIso c A).lt_iff_lt

theorem iso_symm (x : Lex (Fin c.dim → A)) : lexIso c A ((lexIso c A).symm x) = x :=
  (lexIso c A).apply_symm_apply x

theorem mem_lexList (a : Fin c.dim → A) : a ∈ lexList c A := by
  rw [lexList, List.mem_ofFn]
  exact ⟨(lexIso c A).symm (toLex a), by rw [iso_symm]; rfl⟩

theorem length_lexList : (lexList c A).length = Fintype.card (Lex (Fin c.dim → A)) := by
  simp [lexList]

theorem toLex_getElem_lexList (i : ℕ) (h : i < (lexList c A).length) :
    toLex (lexList c A)[i] = lexIso c A ⟨i, by simpa [length_lexList] using h⟩ := by
  simp [lexList]

theorem canonT_le (z : Fin c.dim → A) : toLex (canonT A c.dim) ≤ toLex z := by
  by_contra h
  rw [not_le] at h
  obtain ⟨j, -, hj⟩ := h
  exact absurd (a₀_le (z j)) (not_le.mpr hj)

theorem lexList_zero (h : 0 < (lexList c A).length) : (lexList c A)[0] = canonT A c.dim := by
  apply toLex.injective
  apply le_antisymm _ (canonT_le _)
  rw [toLex_getElem_lexList]
  have : (⟨0, by simpa [length_lexList] using h⟩ : Fin _) ≤
      (lexIso c A).symm (toLex (canonT A c.dim)) := by
    rw [Fin.le_def]; exact Nat.zero_le _
  have h2 := (lexIso c A).monotone this
  rw [iso_symm] at h2
  exact h2

theorem lexList_pos : 0 < (lexList c A).length :=
  List.length_pos_of_mem (mem_lexList (canonT A c.dim))

theorem toLex_eq_iso (b : Fin c.dim → A) : toLex b = lexIso c A ((lexIso c A).symm (toLex b)) :=
  (iso_symm _).symm

theorem lexList_succ_iff (i : ℕ) (hi : i + 1 < (lexList c A).length) (b : Fin c.dim → A) :
    (toLex (lexList c A)[i] < toLex b ∧
      ∀ z : Fin c.dim → A, ¬ (toLex (lexList c A)[i] < toLex z ∧ toLex z < toLex b)) ↔
      b = (lexList c A)[i + 1] := by
  have hn : i + 1 < Fintype.card (Lex (Fin c.dim → A)) := by simpa [length_lexList] using hi
  rw [toLex_getElem_lexList]
  constructor
  · rintro ⟨h1, h2⟩
    rw [toLex_eq_iso b, iso_lt] at h1
    have hji : (lexIso c A).symm (toLex b) = ⟨i + 1, hn⟩ := by
      by_contra hne
      have hlt : (⟨i + 1, hn⟩ : Fin _) < (lexIso c A).symm (toLex b) := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd h (by simp only [Fin.lt_def] at h1 ⊢; omega)
        · exact h
      apply h2 (ofLex (lexIso c A ⟨i + 1, hn⟩))
      rw [toLex_ofLex, iso_lt, toLex_eq_iso b, iso_lt]
      exact ⟨Fin.mk_lt_mk.mpr (Nat.lt_succ_self i), hlt⟩
    apply toLex.injective
    rw [toLex_eq_iso b, hji, toLex_getElem_lexList]
  · rintro rfl
    rw [toLex_getElem_lexList, iso_lt]
    refine ⟨Fin.mk_lt_mk.mpr (Nat.lt_succ_self i), fun z hz => ?_⟩
    rw [toLex_eq_iso z, iso_lt, iso_lt] at hz
    obtain ⟨h1, h2⟩ := hz
    simp only [Fin.lt_def] at h1 h2
    omega

theorem lexList_max_iff (i : ℕ) (hi : i < (lexList c A).length) :
    (∀ z : Fin c.dim → A, ¬ toLex (lexList c A)[i] < toLex z) ↔ i + 1 = (lexList c A).length := by
  rw [toLex_getElem_lexList]
  constructor
  · intro h
    by_contra hne
    have hn : i + 1 < Fintype.card (Lex (Fin c.dim → A)) := by
      rw [length_lexList] at hi hne; omega
    apply h (ofLex (lexIso c A ⟨i + 1, hn⟩))
    rw [toLex_ofLex, iso_lt]
    exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
  · intro h z hz
    rw [toLex_eq_iso z, iso_lt] at hz
    have := ((lexIso c A).symm (toLex z)).2
    simp only [Fin.lt_def] at hz
    rw [length_lexList] at h
    omega

end LexList

/-! ### Valid templates -/

namespace Tm

/-- Validity of a template: relation symbols in the schema, numbers within the bits,
projection lists within the bound, holes within the dimension. -/
def Ok (ns nb W dim : ℕ) : Tm (HD L) → Prop
  | .rel R => R < ns
  | .cst => True
  | .selEq i j t => i < 2 ^ nb ∧ j < 2 ^ nb ∧ Ok ns nb W dim t
  | .selC i t => i < 2 ^ nb ∧ Ok ns nb W dim t
  | .proj is t => is.length ≤ W ∧ (∀ i ∈ is, i < 2 ^ nb) ∧ Ok ns nb W dim t
  | .prod t₁ t₂ => Ok ns nb W dim t₁ ∧ Ok ns nb W dim t₂
  | .union t₁ t₂ => Ok ns nb W dim t₁ ∧ Ok ns nb W dim t₂
  | .diff t₁ t₂ => Ok ns nb W dim t₁ ∧ Ok ns nb W dim t₂
  | .hole h => h.1 ≤ dim

variable {ns nb W dim : ℕ}

theorem Ok.childAt {t r : Tm (HD L)} {b : Bool} (h : Ok ns nb W dim t)
    (hc : t.childAt b = some r) : Ok ns nb W dim r := by
  cases t <;> cases b <;> simp_all [Tm.childAt, Ok]

theorem Ok.sub {t : Tm (HD L)} (h : Ok ns nb W dim t) :
    ∀ (p : List Bool) {s : Tm (HD L)}, t.sub p = some s → Ok ns nb W dim s
  | [], s, hs => by simp [Tm.sub] at hs; exact hs ▸ h
  | b :: p, s, hs => by
    simp only [Tm.sub, Option.bind_eq_some_iff] at hs
    obtain ⟨r, hr, hc⟩ := hs
    exact (Ok.sub h p hr).childAt hc

end Tm

/-! ### Reading the template -/

section Template

variable [Fintype A] [Nonempty A]

local notation "NN" => Nat.card (MM c A)
local notation "tab" => tableOf (MM c A)
local notation "rk" => rankOf (MM c A)

variable (c A) in
/-- The marker `yes`. -/
noncomputable def yesE : MM c A := el .yes c.mem_yes (canonT A c.dim)

variable (c A) in
/-- The marker `no`. -/
noncomputable def noE : MM c A := el .no c.mem_no (canonT A c.dim)

variable (c) in
/-- The element of the constant of `a`. -/
def cstE (a : A) : MM c A := el .cst c.mem_cst (fun _ => a)

/-- The element `(node p, a)`. -/
def nodeE (p : List Bool) (hp : p ∈ c.T.paths) (a : Fin c.dim → A) : MM c A :=
  el (.node p) ((c.mem_node p).mpr hp) a

variable (c A) in
/-- The constant `yes` of the query read. -/
noncomputable def yesV : ℕ := rk (yesE c A)

variable (c A) in
/-- The constant `no` of the query read. -/
noncomputable def noV : ℕ := rk (noE c A)

variable (c A) in
/-- The constants of the elements of the instance. -/
noncomputable def kap : A → ℕ := fun a => rk (cstE c a)

variable (c A) in
/-- The holes, filled. -/
noncomputable def hqA : HD L → RAExpr := hqT (yesV c A) (noV c A) (kap c A) (lexList c A)

theorem yesV_ne_noV : yesV c A ≠ noV c A := by
  intro h
  have := rank_inj hlt' h
  have := congrArg (fun z : MM c A => z.1.1) this
  simp [yesE, noE] at this

theorem kap_injective (hd : 0 < c.dim) : Function.Injective (kap c A) := by
  intro a b h
  have := congrArg (fun z : MM c A => z.2 ⟨0, hd⟩) (rank_inj hlt' h)
  simpa [cstE] using this

/-- The node `x` as an argument of `Spec.readNode`. -/
noncomputable def fx (x : MM c A) : Fin (NN + 1) := ⟨rk x, Nat.lt_succ_of_lt (rank_lt_card hlt' x)⟩

theorem good_const_of (x y₀ : MM c A) (hk : c.kindOf x.1.1 = 1)
    (hv : ∀ y, RelMap (L := Spec.L) maVal ![x, y] ↔ y = y₀) :
    Good NN tab (fx x) (.const (rk y₀)) := by
  have h := good_const (fx x) (by have := kindIs x; rwa [hk] at this)
  have hc : cstOf NN tab (fx x : ℕ) = rk y₀ := cstOf_eq' x y₀ hv
  rwa [hc] at h

theorem good_bin_of (x y₁ y₂ : MM c A) (k : ℕ) (hk5 : k = 5 ∨ k = 6 ∨ k = 7)
    (hk : c.kindOf x.1.1 = k)
    (h1 : ∀ y, RelMap (L := Spec.L) maChild₁ ![x, y] ↔ y = y₁)
    (h2 : ∀ y, RelMap (L := Spec.L) maChild₂ ![x, y] ↔ y = y₂) {q₁ q₂ : RAExpr}
    (hq₁ : Good NN tab (fx y₁) q₁) (hq₂ : Good NN tab (fx y₂) q₂) :
    Good NN tab (fx x)
      (if k = 5 then .prod q₁ q₂ else if k = 6 then .union q₁ q₂ else .diff q₁ q₂) := by
  have hK := kindIs x
  rw [hk] at hK
  refine good_bin (fx x) k hk5 hK ?_ ?_
  · rw [show child NN tab maChild₁ (fx x : ℕ) = fx y₁ from child_eq _ x y₁ h1]
    exact hq₁
  · rw [show child NN tab maChild₂ (fx x : ℕ) = fx y₂ from child_eq _ x y₂ h2]
    exact hq₂

/-! #### The rows of the tables -/

/-- The tag of the `j`-th node of the row of a hole of arity `k` at `p`. -/
def rowT (p : List Bool) (k j : ℕ) : TgR := if j < k then .pr p j else .cn p k

theorem rowT_mem {p : List Bool} (hp : p ∈ c.T.paths) {k : ℕ} (hk : k ≤ c.dim) (j : ℕ) :
    rowT p k j ∈ c.tagSet := by
  unfold rowT
  split_ifs with h
  · exact (c.mem_pr _ _).mpr ⟨hp, by omega⟩
  · exact (c.mem_cn _ _).mpr ⟨hp, by omega⟩

/-- The columns of the row of a tuple. -/
noncomputable def colf (h : HD L) (a : Fin c.dim → A) (hk : h.1 ≤ c.dim) : Fin (h.1 + 1) → ℕ :=
  fun j => by
    classical
    exact if hj : (j : ℕ) = 0 then (if psi h a then yesV c A else noV c A)
      else kap c A (a ⟨j - 1, by omega⟩)

theorem vals_eq (h : HD L) (a : Fin c.dim → A) (hk : h.1 ≤ c.dim) :
    vals (yesV c A) (noV c A) (kap c A) h a = List.ofFn (colf h a hk) := by
  rw [List.ofFn_succ, vals, take_ofFn a hk, List.map_ofFn]
  congr 1

variable {p : List Bool} {h : HD L}

theorem holeAt_eq (hs : c.T.sub p = some (.hole h)) : c.holeAt p = some h := by
  simp [Cfg.holeAt, hs]

theorem good_cn (hs : c.T.sub p = some (.hole h)) (hk : h.1 ≤ c.dim) (a : Fin c.dim → A)
    (j : ℕ) (hj : j ≤ h.1) :
    Good NN tab (fx (el (.cn p j) ((c.mem_cn _ _).mpr ⟨Tm.mem_paths_of_sub hs, by omega⟩) a))
      (.const (colf h a hk ⟨j, by omega⟩)) := by
  classical
  have hhole := holeAt_eq hs
  cases j with
  | zero =>
    by_cases hψ : psi h a
    · have := good_const_of (el (.cn p 0) ((c.mem_cn _ _).mpr ⟨Tm.mem_paths_of_sub hs, by omega⟩) a)
        (yesE c A) (by simp [Cfg.kindOf]) (fun y => by
          rw [relMap_val, yesE, eq_el_iff]
          simp only [el_fst, Cfg.valF, hhole, Formula.realize_sup, realize_gd, Formula.realize_inf,
            Formula.realize_not, realize_canonF1, realize_psiF, el_snd, hψ]
          tauto)
      simpa [colf, hψ, yesV] using this
    · have := good_const_of (el (.cn p 0) ((c.mem_cn _ _).mpr ⟨Tm.mem_paths_of_sub hs, by omega⟩) a)
        (noE c A) (by simp [Cfg.kindOf]) (fun y => by
          rw [relMap_val, noE, eq_el_iff]
          simp only [el_fst, Cfg.valF, hhole, Formula.realize_sup, realize_gd, Formula.realize_inf,
            Formula.realize_not, realize_canonF1, realize_psiF, el_snd, hψ]
          tauto)
      simpa [colf, hψ, noV] using this
  | succ j =>
    have hjd : j < c.dim := by omega
    have := good_const_of (el (.cn p (j + 1)) ((c.mem_cn _ _).mpr
        ⟨Tm.mem_paths_of_sub hs, by omega⟩) a)
      (cstE c (a ⟨j, hjd⟩)) (by simp [Cfg.kindOf]) (fun y => by
        rw [relMap_val, cstE, eq_el_iff]
        simp only [el_fst, Cfg.valF, hjd, dite_true, realize_gd, realize_diagF, el_snd])
    simpa [colf, kap] using this

theorem el_congr {t t' : TgR} (ht : t = t') (h : t ∈ c.tagSet) (h' : t' ∈ c.tagSet)
    (a : Fin c.dim → A) : el t h a = el t' h' a := by
  subst ht; rfl

theorem chainQ_cons (q : RAExpr) {qs : List RAExpr} (h : qs ≠ []) :
    chainQ (q :: qs) = .union q (chainQ qs) := by
  match qs, h with
  | r :: qs, _ => rfl

theorem itemQ_cons_cons (x y : ℕ) (l : List ℕ) :
    itemQ (x :: y :: l) = .prod (.const x) (itemQ (y :: l)) := rfl

theorem good_row (hs : c.T.sub p = some (.hole h)) (hk : h.1 ≤ c.dim) (a : Fin c.dim → A) :
    ∀ d j, j + d = h.1 →
      Good NN tab (fx (el (rowT p h.1 j) (rowT_mem (Tm.mem_paths_of_sub hs) hk j) a))
        (itemQ ((List.ofFn (colf h a hk)).drop j)) := by
  have hhole := holeAt_eq hs
  have hp := Tm.mem_paths_of_sub hs
  intro d
  induction d with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    subst hj
    rw [el_congr (show rowT p h.1 h.1 = .cn p h.1 by simp [rowT]) _
      ((c.mem_cn _ _).mpr ⟨hp, by omega⟩)]
    rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_nil_of_le (by simp), List.getElem_ofFn]
    exact good_cn hs hk a h.1 le_rfl
  | succ d ih =>
    intro j hj
    have hjk : j < h.1 := by omega
    have e1 : el (rowT p h.1 j) (rowT_mem hp hk j) a =
        el (.pr p j) ((c.mem_pr _ _).mpr ⟨hp, by omega⟩) a :=
      el_congr (by simp [rowT, hjk]) _ _ a
    rw [e1, List.drop_eq_getElem_cons (by simp; omega),
      List.drop_eq_getElem_cons (by simp; omega), itemQ_cons_cons,
      ← List.drop_eq_getElem_cons (by simp; omega)]
    have := good_bin_of (el (.pr p j) ((c.mem_pr _ _).mpr ⟨hp, by omega⟩) a)
      (el (.cn p j) ((c.mem_cn _ _).mpr ⟨hp, by omega⟩) a)
      (el (rowT p h.1 (j + 1)) (rowT_mem hp hk (j + 1)) a) 5 (Or.inl rfl)
      (by simp [Cfg.kindOf])
      (fun y => by
        rw [relMap_child₁, eq_el_iff]
        simp only [el_fst, Cfg.ch1F, realize_gd, realize_eqTF, el_snd])
      (fun y => by
        rw [relMap_child₂, eq_el_iff]
        simp only [el_fst, Cfg.ch2F, hhole, realize_gd, realize_eqTF, el_snd]
        rfl)
      (good_cn hs hk a j hjk.le) (ih (j + 1) (by omega))
    rw [List.getElem_ofFn]
    simpa using this

theorem n0_eq_rowT (k : ℕ) : Cfg.n0 p k = rowT p k 0 := by
  cases k <;> simp [Cfg.n0, rowT]

theorem good_chain (hs : c.T.sub p = some (.hole h)) (hk : h.1 ≤ c.dim) :
    ∀ d i (hi : i < (lexList c A).length), i + d + 1 = (lexList c A).length →
      Good NN tab (fx (nodeE p (Tm.mem_paths_of_sub hs) (lexList c A)[i]))
        (chainQ (((lexList c A).drop i).map fun a =>
          itemQ (vals (yesV c A) (noV c A) (kap c A) h a))) := by
  have hhole := holeAt_eq hs
  have hp := Tm.mem_paths_of_sub hs
  have hkind : c.kindOf (.node p) = 6 := by simp [Cfg.kindOf, hs]
  have hrow : ∀ a : Fin c.dim → A, Good NN tab (fx (el (rowT p h.1 0) (rowT_mem hp hk 0) a))
      (itemQ (vals (yesV c A) (noV c A) (kap c A) h a)) := fun a => by
    rw [vals_eq h a hk]
    simpa using good_row hs hk a h.1 0 (by omega)
  have hc1 : ∀ a : Fin c.dim → A, ∀ y, RelMap (L := Spec.L) maChild₁ ![nodeE p hp a, y] ↔
      y = el (rowT p h.1 0) (rowT_mem hp hk 0) a := fun a y => by
    rw [relMap_child₁, nodeE, eq_el_iff]
    simp only [el_fst, Cfg.ch1F, hs, realize_gd, realize_eqTF, el_snd, n0_eq_rowT]
  intro d
  induction d with
  | zero =>
    intro i hi hn
    have hmax : ∀ z : Fin c.dim → A, ¬ toLex (lexList c A)[i] < toLex z :=
      (lexList_max_iff i hi).mpr (by omega)
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
    have := good_bin_of (nodeE p hp (lexList c A)[i])
      (el (rowT p h.1 0) (rowT_mem hp hk 0) (lexList c A)[i])
      (el (rowT p h.1 0) (rowT_mem hp hk 0) (lexList c A)[i]) 6 (Or.inr (Or.inl rfl))
      hkind (hc1 _)
      (fun y => by
        rw [relMap_child₂, nodeE, eq_el_iff]
        simp only [el_fst, Cfg.ch2F, hs, Formula.realize_sup, realize_gd, Formula.realize_inf,
          realize_eqTF, realize_maxF, realize_succF, el_snd, n0_eq_rowT]
        constructor
        · rintro (⟨h1, h2, -⟩ | ⟨-, h3, -⟩)
          · exact ⟨h1, h2⟩
          · exact absurd h3 (hmax _)
        · rintro ⟨h1, h2⟩
          exact Or.inl ⟨h1, h2, hmax⟩)
      (hrow _) (hrow _)
    simpa [chainQ] using this
  | succ d ih =>
    intro i hi hn
    have hi1 : i + 1 < (lexList c A).length := by omega
    have hnmax : ¬ ∀ z : Fin c.dim → A, ¬ toLex (lexList c A)[i] < toLex z := by
      rw [lexList_max_iff i hi]; omega
    rw [List.drop_eq_getElem_cons hi, List.map_cons, chainQ_cons _ (by simp; omega)]
    have := good_bin_of (nodeE p hp (lexList c A)[i])
      (el (rowT p h.1 0) (rowT_mem hp hk 0) (lexList c A)[i])
      (nodeE p hp (lexList c A)[i + 1]) 6 (Or.inr (Or.inl rfl))
      hkind (hc1 _)
      (fun y => by
        rw [relMap_child₂, nodeE, nodeE, eq_el_iff]
        simp only [el_fst, Cfg.ch2F, hs, Formula.realize_sup, realize_gd, Formula.realize_inf,
          realize_eqTF, realize_maxF, realize_succF, el_snd, lexList_succ_iff i hi1]
        constructor
        · rintro (⟨-, -, h3⟩ | ⟨h1, h2⟩)
          · exact absurd h3 hnmax
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact Or.inr ⟨h1, h2⟩)
      (hrow _) (ih (i + 1) hi1 (by omega))
    simpa using this

theorem nodeE_mem_child {s r : Tm (HD L)} {b : Bool} (hs : c.T.sub p = some s)
    (hc : s.childAt b = some r) : c.T.sub (b :: p) = some r :=
  Tm.sub_cons hs hc

theorem good_skel (hOk : c.T.Ok c.S.length c.nb c.W c.dim) :
    ∀ (s : Tm (HD L)) (p : List Bool) (hs : c.T.sub p = some s),
      Good NN tab (fx (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)))
        (s.toRA (yesV c A) (hqA c A)) := by
  intro s
  induction s with
  | rel R =>
    intro p hs
    have hok := hOk.sub p hs
    simp only [Tm.Ok] at hok
    have hK := kindIs (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))
    have hk0 : c.kindOf (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)).1.1 = 0 := by
      simp [nodeE, Cfg.kindOf, hs]
    rw [hk0] at hK
    have := good_rel (fx (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))) hK
    have hR : c.relOf (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)).1.1 = R := by
      simp [nodeE, Cfg.relOf, hs]
    have hsym := symOf_eq (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)) (by omega)
    rw [hR] at hsym
    simp only [fx] at this ⊢
    rw [hsym] at this
    exact this
  | cst =>
    intro p hs
    have := good_const_of (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)) (yesE c A)
      (by simp [nodeE, Cfg.kindOf, hs]) (fun y => by
        rw [relMap_val, nodeE, yesE, eq_el_iff]
        simp [Cfg.valF, Cfg.kindOf, hs, realize_canonF1])
    exact this
  | selEq i j t ih =>
    intro p hs
    have hok := hOk.sub p hs
    simp only [Tm.Ok] at hok
    have hs' := nodeE_mem_child (b := false) hs rfl
    have hK := kindIs (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))
    rw [show c.kindOf (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)).1.1 = 2 from (by simp [nodeE, Cfg.kindOf, hs])] at hK
    have hch : child NN tab maChild₁ (fx (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)))
        = fx (nodeE (false :: p) (Tm.mem_paths_of_sub hs') (canonT A c.dim)) :=
      child_eq _ _ _ fun y => by
        rw [relMap_child₁, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch1F, hs, Tm.childAt, realize_canonF1]
    have := good_selEq _ hK (q := t.toRA (yesV c A) (hqA c A)) (by rw [hch]; exact ih _ hs')
    simp only [fx] at this
    rw [numA_eq _ (by simpa [nodeE, Cfg.numAOf, hs] using hok.1),
      numB_eq _ (by simpa [nodeE, Cfg.numBOf, hs] using hok.2.1)] at this
    simpa [fx, nodeE, Cfg.numAOf, Cfg.numBOf, hs, Tm.toRA] using this
  | selC i t ih =>
    intro p hs
    have hok := hOk.sub p hs
    simp only [Tm.Ok] at hok
    have hs' := nodeE_mem_child (b := false) hs rfl
    have hK := kindIs (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))
    rw [show c.kindOf (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)).1.1 = 3 from (by simp [nodeE, Cfg.kindOf, hs])] at hK
    have hch : child NN tab maChild₁ (fx (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim)))
        = fx (nodeE (false :: p) (Tm.mem_paths_of_sub hs') (canonT A c.dim)) :=
      child_eq _ _ _ fun y => by
        rw [relMap_child₁, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch1F, hs, Tm.childAt, realize_canonF1]
    have := good_selConst _ hK (q := t.toRA (yesV c A) (hqA c A)) (by rw [hch]; exact ih _ hs')
    simp only [fx] at this
    rw [numA_eq _ (by simpa [nodeE, Cfg.numAOf, hs] using hok.1),
      cstOf_eq' _ (yesE c A) (fun y => by
        rw [relMap_val, nodeE, yesE, eq_el_iff]
        simp [Cfg.valF, Cfg.kindOf, hs, realize_canonF1])] at this
    simpa [fx, nodeE, Cfg.numAOf, hs, Tm.toRA, yesV] using this
  | proj is t ih =>
    intro p hs
    have hok := hOk.sub p hs
    simp only [Tm.Ok] at hok
    have hp := Tm.mem_paths_of_sub hs
    have hs' := nodeE_mem_child (b := false) hs rfl
    have hK := kindIs (nodeE p hp (canonT A c.dim))
    rw [show c.kindOf (nodeE p hp (canonT A c.dim)).1.1 = 4 from (by simp [nodeE, Cfg.kindOf, hs])] at hK
    have hch : child NN tab maChild₁ (fx (nodeE p hp (canonT A c.dim)))
        = fx (nodeE (false :: p) (Tm.mem_paths_of_sub hs') (canonT A c.dim)) :=
      child_eq _ _ _ fun y => by
        rw [relMap_child₁, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch1F, hs, Tm.childAt, realize_canonF1]
    have := good_proj _ hK (q := t.toRA (yesV c A) (hqA c A)) (by rw [hch]; exact ih _ hs')
    let entE : Fin is.length → MM c A := fun j =>
      el (.ent p j) ((c.mem_ent _ _).mpr ⟨hp, by have := j.2; omega⟩) (canonT A c.dim)
    have hent : entries NN tab (fx (nodeE p hp (canonT A c.dim)) : ℕ) =
        (List.ofFn entE).map rk := by
      refine entries_eq _ _ (pairwise_ofFn_el _ _ (fun i j hij => by
        simpa [TgR.key, Prod.Lex.toLex_lt_toLex] using hij) _) fun e => ?_
      rw [relMap_entry, List.mem_ofFn]
      simp only [nodeE, el_fst, Cfg.entF, hs, realize_gd, realize_canonF0]
      constructor
      · rintro ⟨⟨j, hj, hjl⟩, he⟩
        exact ⟨⟨j, hjl⟩, ((eq_el_iff _).mpr ⟨hj, he⟩).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨j, rfl, j.2⟩, rfl⟩
    have hnum : ((entries NN tab (fx (nodeE p hp (canonT A c.dim)) : ℕ)).map
        (numOf NN tab maNumA)) = is := by
      rw [hent, List.map_map]
      refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
      have hj : j < is.length := by simpa using h₁
      rw [numA_eq]
      · simp [entE, Cfg.numAOf, hs, List.getElem?_eq_getElem hj]
      · simpa [entE, Cfg.numAOf, hs, List.getElem?_eq_getElem hj] using
          hok.2.1 _ (List.getElem_mem hj)
    rw [hnum] at this
    exact this
  | prod t₁ t₂ ih₁ ih₂ =>
    intro p hs
    have hs₁ := nodeE_mem_child (b := false) hs rfl
    have hs₂ := nodeE_mem_child (b := true) hs rfl
    have := good_bin_of (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))
      (nodeE (false :: p) (Tm.mem_paths_of_sub hs₁) (canonT A c.dim))
      (nodeE (true :: p) (Tm.mem_paths_of_sub hs₂) (canonT A c.dim)) 5 (Or.inl rfl)
      (by simp [nodeE, Cfg.kindOf, hs])
      (fun y => by
        rw [relMap_child₁, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch1F, hs, Tm.childAt, realize_canonF1])
      (fun y => by
        rw [relMap_child₂, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch2F, hs, Tm.childAt, realize_canonF1])
      (ih₁ _ hs₁) (ih₂ _ hs₂)
    simpa [Tm.toRA] using this
  | union t₁ t₂ ih₁ ih₂ =>
    intro p hs
    have hs₁ := nodeE_mem_child (b := false) hs rfl
    have hs₂ := nodeE_mem_child (b := true) hs rfl
    have := good_bin_of (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))
      (nodeE (false :: p) (Tm.mem_paths_of_sub hs₁) (canonT A c.dim))
      (nodeE (true :: p) (Tm.mem_paths_of_sub hs₂) (canonT A c.dim)) 6 (Or.inr (Or.inl rfl))
      (by simp [nodeE, Cfg.kindOf, hs])
      (fun y => by
        rw [relMap_child₁, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch1F, hs, Tm.childAt, realize_canonF1])
      (fun y => by
        rw [relMap_child₂, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch2F, hs, Tm.childAt, realize_canonF1])
      (ih₁ _ hs₁) (ih₂ _ hs₂)
    simpa [Tm.toRA] using this
  | diff t₁ t₂ ih₁ ih₂ =>
    intro p hs
    have hs₁ := nodeE_mem_child (b := false) hs rfl
    have hs₂ := nodeE_mem_child (b := true) hs rfl
    have := good_bin_of (nodeE p (Tm.mem_paths_of_sub hs) (canonT A c.dim))
      (nodeE (false :: p) (Tm.mem_paths_of_sub hs₁) (canonT A c.dim))
      (nodeE (true :: p) (Tm.mem_paths_of_sub hs₂) (canonT A c.dim)) 7 (Or.inr (Or.inr rfl))
      (by simp [nodeE, Cfg.kindOf, hs])
      (fun y => by
        rw [relMap_child₁, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch1F, hs, Tm.childAt, realize_canonF1])
      (fun y => by
        rw [relMap_child₂, nodeE, nodeE, eq_el_iff]
        simp [Cfg.ch2F, hs, Tm.childAt, realize_canonF1])
      (ih₁ _ hs₁) (ih₂ _ hs₂)
    simpa [Tm.toRA] using this
  | hole h =>
    intro p hs
    have hok := hOk.sub p hs
    simp only [Tm.Ok] at hok
    have hpos := lexList_pos (c := c) (A := A)
    have := good_chain hs hok ((lexList c A).length - 1) 0 hpos (by omega)
    rw [lexList_zero hpos, List.drop_zero] at this
    exact this

end Template

/-! ### The budget -/

/-- A bound on the number of nodes of a filled template, per tuple. -/
def Tm.tb (dim : ℕ) : Tm (HD L) → ℕ
  | .rel _ => 1
  | .cst => 1
  | .selEq _ _ t => Tm.tb dim t + 1
  | .selC _ t => Tm.tb dim t + 1
  | .proj _ t => Tm.tb dim t + 1
  | .prod t₁ t₂ => Tm.tb dim t₁ + Tm.tb dim t₂ + 1
  | .union t₁ t₂ => Tm.tb dim t₁ + Tm.tb dim t₂ + 1
  | .diff t₁ t₂ => Tm.tb dim t₁ + Tm.tb dim t₂ + 1
  | .hole _ => 4 * dim + 4

theorem ncount_itemQ : ∀ (vs : List ℕ), vs ≠ [] → Spec.ncount (itemQ vs) + 1 = 2 * vs.length
  | [], h => absurd rfl h
  | [c], _ => by simp [itemQ, Spec.ncount]
  | c :: d :: cs, _ => by
    have := ncount_itemQ (d :: cs) (by simp)
    simp only [itemQ, Spec.ncount, List.length_cons] at this ⊢
    omega

theorem ncount_chainQ (m : ℕ) : ∀ (qs : List RAExpr), qs ≠ [] → (∀ q ∈ qs, Spec.ncount q ≤ m) →
    Spec.ncount (chainQ qs) ≤ (qs.length + 1) * (m + 1)
  | [], h, _ => absurd rfl h
  | [q], _, h => by
    have := h q (by simp)
    simp only [chainQ, Spec.ncount, List.length_singleton]
    nlinarith
  | q :: r :: qs, _, h => by
    have hq := h q (by simp)
    have ih := ncount_chainQ m (r :: qs) (by simp) (fun q' hq' => h q' (by simp [hq']))
    simp only [chainQ, Spec.ncount, List.length_cons] at ih ⊢
    nlinarith

section Budget

variable [Fintype A] [Nonempty A]

theorem ncount_hqA {k : ℕ} (rr : L.Relations k ⊕ Language.oldMark.Relations k) (hk : k ≤ c.dim) :
    Spec.ncount (hqA c A ⟨k, rr⟩) ≤ (4 * c.dim + 4) * (lexList c A).length := by
  have hpos := lexList_pos (c := c) (A := A)
  have := ncount_chainQ (2 * c.dim + 1)
    ((lexList c A).map fun a => itemQ (vals (yesV c A) (noV c A) (kap c A) ⟨k, rr⟩ a))
    (by
      intro h
      rw [List.map_eq_nil_iff] at h
      exact List.ne_nil_of_length_pos hpos h)
    (fun q hq => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hq
      have := ncount_itemQ (vals (yesV c A) (noV c A) (kap c A) ⟨k, rr⟩ a) (by simp [vals])
      rw [length_vals _ _ _ rr hk] at this
      omega)
  rw [List.length_map] at this
  change Spec.ncount (chainQ _) ≤ _
  nlinarith

theorem ncount_toRA : ∀ (t : Tm (HD L)), t.Ok c.S.length c.nb c.W c.dim →
    Spec.ncount (t.toRA (yesV c A) (hqA c A)) ≤ Tm.tb c.dim t * (lexList c A).length := by
  have hpos := lexList_pos (c := c) (A := A)
  intro t
  induction t with
  | rel R => intro _; simp [Tm.toRA, Spec.ncount, Tm.tb]; omega
  | cst => intro _; simp [Tm.toRA, Spec.ncount, Tm.tb]; omega
  | selEq i j t ih =>
    intro h; have := ih h.2.2; simp only [Tm.toRA, Spec.ncount, Tm.tb]; nlinarith
  | selC i t ih =>
    intro h; have := ih h.2; simp only [Tm.toRA, Spec.ncount, Tm.tb]; nlinarith
  | proj is t ih =>
    intro h; have := ih h.2.2; simp only [Tm.toRA, Spec.ncount, Tm.tb]; nlinarith
  | prod t₁ t₂ ih₁ ih₂ =>
    intro h; have := ih₁ h.1; have := ih₂ h.2
    simp only [Tm.toRA, Spec.ncount, Tm.tb]; nlinarith
  | union t₁ t₂ ih₁ ih₂ =>
    intro h; have := ih₁ h.1; have := ih₂ h.2
    simp only [Tm.toRA, Spec.ncount, Tm.tb]; nlinarith
  | diff t₁ t₂ ih₁ ih₂ =>
    intro h; have := ih₁ h.1; have := ih₂ h.2
    simp only [Tm.toRA, Spec.ncount, Tm.tb]; nlinarith
  | hole h =>
    intro hk
    obtain ⟨k, rr⟩ := h
    exact ncount_hqA rr hk

theorem card_MM : Nat.card (MM c A) = c.tagSet.card * (lexList c A).length := by
  rw [Nat.card_eq_fintype_card, length_lexList]
  change Fintype.card (c.Tg × (Fin c.dim → A)) = _
  rw [Fintype.card_prod, Fintype.card_coe]
  simp

end Budget

/-! ### The input read -/

section InstOf

variable [Fintype A] [Nonempty A]

local notation "NN" => Nat.card (MM c A)
local notation "tab" => tableOf (MM c A)
local notation "rk" => rankOf (MM c A)

theorem instOf_eq (hOk : c.T.Ok c.S.length c.nb c.W c.dim) (hS : ∀ x ∈ c.S, x < 2 ^ c.nb)
    (hK : Tm.tb c.dim c.T ≤ c.K) :
    instOf (MM c A) = ⟨c.S, c.T.toRA (yesV c A) (hqA c A), ∅, []⟩ := by
  have hroot : (⟨pick NN (r1 tab maRoot), pick_lt_succ NN _⟩ : Fin (NN + 1)) =
      fx (nodeE [] (Tm.mem_paths_of_sub (rfl : c.T.sub [] = some c.T)) (canonT A c.dim)) := by
    apply Fin.ext
    refine pick_eq hlt' _ _ fun m => (r1_iff _ m).trans ?_
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [relMap_root, nodeE, eq_el_iff]
  have h1 : (Spec.read NN tab).schema = c.S := by
    simp only [Spec.read]
    rw [syms_eq, List.map_map]
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    have hj : j < c.S.length := by simpa using h₁
    have hnum : c.numAOf (symE (c := c) (A := A) ⟨j, hj⟩).1.1 = c.S[j] := by
      simp [symE, Cfg.numAOf, List.getElem?_eq_getElem hj]
    have hlt2 := hS _ (List.getElem_mem hj)
    rw [← hnum] at hlt2 ⊢
    exact numA_eq _ hlt2
  have h2 : (Spec.read NN tab).query = c.T.toRA (yesV c A) (hqA c A) := by
    refine read_query ?_ ?_
    · rw [hroot]
      exact good_skel hOk c.T [] rfl
    · have := ncount_toRA (A := A) c.T hOk
      have hc := c.K_le_card
      rw [card_MM]
      calc Spec.ncount (c.T.toRA (yesV c A) (hqA c A))
          ≤ Tm.tb c.dim c.T * (lexList c A).length := this
        _ ≤ c.tagSet.card * (lexList c A).length := Nat.mul_le_mul_right _ (hK.trans hc)
  have hfact : sel NN (r1 tab maFact) = [] := sel_nil hlt' _ fun m => by
    by_contra hm
    obtain ⟨x, -, hx⟩ := (r1_iff _ m).mp (by simpa using hm)
    exact not_relMap_fact x hx
  have hans : sel NN (r1 tab maAns) = [] := sel_nil hlt' _ fun m => by
    by_contra hm
    obtain ⟨x, -, hx⟩ := (r1_iff _ m).mp (by simpa using hm)
    exact not_relMap_ans x hx
  have h3 : (Spec.read NN tab).db = ∅ := by
    simp only [Spec.read, hfact, List.map_nil, List.toFinset_nil]
  have h4 : (Spec.read NN tab).tuple = [] := by
    simp only [Spec.read, hans, List.map_nil]
  change Spec.read NN tab = _
  rw [← h1, ← h2, ← h3, ← h4]

end InstOf

end MAProof
