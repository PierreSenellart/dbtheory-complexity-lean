import Spec
import DescriptiveComplexity.Block
import DescriptiveComplexity.SecondOrder

/-!
# Membership of `p`-BMCF (on well-formed structures) in NP

An existential second-order definition: guess the set `T` of flipped columns, the set of
light rows, an injection of the `budget` elements into the columns (`ℓ ≤ n`), an injection of
`T` into the `budget` elements (`|T| ≤ ℓ`), and, for every light row `r`, an injection of the
columns where the flipped row has a `1` into `T` missing some element of `T`
(`weight + 1 ≤ |T|`). That at most `p` rows are not light is first order, `p` being fixed.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity SOBlock

fo_block bmGuessBlock over Language.bmcf bm into bmSOLang with k where
  /-- The set `T` of flipped columns. -/
  tset : 1
  /-- The light rows. -/
  lt : 1
  /-- An injection of the budget elements into the columns. -/
  bc : 2
  /-- An injection of `T` into the budget elements. -/
  tb : 2
  /-- For each light row, an injection of its flipped ones into `T`. -/
  w : 3

end Spec

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity SOBlock

/-- Well-formedness, in the kernel language. -/
noncomputable def wfK : bmSOLang.Sentence :=
  fo% (∀ x, ¬(kRowSym(x) ∧ kColSym(x))) ∧
    (∀ x y, kCellSym(x, y) → kRowSym(x) ∧ kColSym(y)) ∧
    (∀ x y, kOneSym(x, y) → kRowSym(x) ∧ kColSym(y)) ∧
    (∀ x, kInRangeSym(x) → kColSym(x)) ∧
    (∀ x, kBudgetSym(x) → ¬kRowSym(x) ∧ ¬kColSym(x)) ∧
    (∀ x, kNegSym(x) → ¬kRowSym(x) ∧ ¬kColSym(x)) ∧
    (∀ x y, kRowSym(x) → kColSym(y) → kCellSym(x, y)) ∧
    (∀ x, kColSym(x) → kInRangeSym(x)) ∧
    (∀ x y, ¬(kBudgetSym(x) ∧ kNegSym(y))) ∧
    (∀ x y, kNegSym(x) → kNegSym(y) → x ≐ y)

theorem realize_wfK {A : Type} [Language.bmcf.Structure A] (ρ : bmGuessBlock.Assignment A) :
    (@Sentence.Realize bmSOLang A
        (@sumStructure _ _ A _ (bmGuessBlock.structure ρ)) wfK) ↔ WF A := by
  let := bmGuessBlock.structure ρ
  simp only [wfK, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, WF, BMRow, BMCol, BMCell, BMOne, BMInRange,
    BMBudget, BMNeg, Language.relMap_sumInl]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨fun x => h1 fun _ => x, fun x y => h2 ![x, y], fun x y => h3 ![x, y],
      fun x => h4 fun _ => x, fun x => h5 fun _ => x, fun x => h6 fun _ => x,
      fun x y => h7 ![x, y], fun x => h8 fun _ => x, fun x y => h9 ![x, y],
      fun x y => h10 ![x, y]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1), fun i => h3 (i 0) (i 1),
      fun i => h4 (i 0), fun i => h5 (i 0), fun i => h6 (i 0), fun i => h7 (i 0) (i 1),
      fun i => h8 (i 0), fun i => h9 (i 0) (i 1), fun i => h10 (i 0) (i 1)⟩

/-- The guessed relations, in the kernel language. -/
noncomputable def guessK : bmSOLang.Sentence :=
  fo% (∀ x, ¬kNegSym(x)) ∧
    (∀ x, kBudgetSym(x) → ∃ y, kBcSym(x, y) ∧ kColSym(y)) ∧
    (∀ x x' y, kBcSym(x, y) ∧ kBcSym(x', y) → x ≐ x') ∧
    (∀ x, kTsetSym(x) → kColSym(x)) ∧
    (∀ x, kTsetSym(x) → ∃ y, kTbSym(x, y) ∧ kBudgetSym(y)) ∧
    (∀ x x' y, kTbSym(x, y) ∧ kTbSym(x', y) → x ≐ x') ∧
    (∀ r c, kLtSym(r) ∧ kColSym(c) ∧ ¬(kOneSym(r, c) ↔ kTsetSym(c)) →
      ∃ d, kWSym(r, c, d) ∧ kTsetSym(d)) ∧
    (∀ r c c' d, kWSym(r, c, d) ∧ kWSym(r, c', d) → c ≐ c') ∧
    (∀ r, kLtSym(r) → ∃ d, kTsetSym(d) ∧ ∀ c, ¬kWSym(r, c, d))

section Realize

variable {A : Type} [Language.bmcf.Structure A]

/-- The meaning of `guessK` under an assignment. -/
def GuessHolds (ρ : bmGuessBlock.Assignment A) : Prop :=
  (∀ x : A, ¬BMNeg x) ∧
  (∀ x : A, BMBudget x → ∃ y, ρ .bc ![x, y] ∧ BMCol y) ∧
  (∀ x x' y : A, ρ .bc ![x, y] → ρ .bc ![x', y] → x = x') ∧
  (∀ x : A, ρ .tset ![x] → BMCol x) ∧
  (∀ x : A, ρ .tset ![x] → ∃ y, ρ .tb ![x, y] ∧ BMBudget y) ∧
  (∀ x x' y : A, ρ .tb ![x, y] → ρ .tb ![x', y] → x = x') ∧
  (∀ r c : A, ρ .lt ![r] → BMCol c → ¬(BMOne r c ↔ ρ .tset ![c]) →
    ∃ d, ρ .w ![r, c, d] ∧ ρ .tset ![d]) ∧
  (∀ r c c' d : A, ρ .w ![r, c, d] → ρ .w ![r, c', d] → c = c') ∧
  (∀ r : A, ρ .lt ![r] → ∃ d, ρ .tset ![d] ∧ ∀ c, ¬ρ .w ![r, c, d])

theorem realize_guessK (ρ : bmGuessBlock.Assignment A) :
    (@Sentence.Realize bmSOLang A
        (@sumStructure _ _ A _ (bmGuessBlock.structure ρ)) guessK) ↔ GuessHolds ρ := by
  let := bmGuessBlock.structure ρ
  have hT : ∀ (w : Fin 1 → A), RelMap (L := bmSOLang) (M := A) kTsetSym w ↔ ρ .tset w :=
    fun _ => Iff.rfl
  have hL : ∀ (w : Fin 1 → A), RelMap (L := bmSOLang) (M := A) kLtSym w ↔ ρ .lt w :=
    fun _ => Iff.rfl
  have hB : ∀ (w : Fin 2 → A), RelMap (L := bmSOLang) (M := A) kBcSym w ↔ ρ .bc w :=
    fun _ => Iff.rfl
  have hTb : ∀ (w : Fin 2 → A), RelMap (L := bmSOLang) (M := A) kTbSym w ↔ ρ .tb w :=
    fun _ => Iff.rfl
  have hW : ∀ (w : Fin 3 → A), RelMap (L := bmSOLang) (M := A) kWSym w ↔ ρ .w w :=
    fun _ => Iff.rfl
  simp only [guessK, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iExs, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, Formula.realize_not, Formula.realize_equal, Formula.realize_iff,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, GuessHolds, BMCol, BMOne,
    BMBudget, BMNeg, Language.relMap_sumInl, hT, hL, hB, hTb, hW]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun x => h1 fun _ => x, fun x hx => ?_, fun x x' y a b => h3 ![x, x', y] ⟨a, b⟩,
      fun x => h4 fun _ => x, fun x hx => ?_, fun x x' y a b => h6 ![x, x', y] ⟨a, b⟩,
      fun r c hr hc hx => ?_, fun r c c' d a b => h8 ![r, c, c', d] ⟨a, b⟩, fun r hr => ?_⟩
    · obtain ⟨y, hy⟩ := h2 (fun _ => x) hx
      exact ⟨y 0, hy⟩
    · obtain ⟨y, hy⟩ := h5 (fun _ => x) hx
      exact ⟨y 0, hy⟩
    · obtain ⟨y, hy⟩ := h7 ![r, c] ⟨hr, hc, hx⟩
      exact ⟨y 0, hy⟩
    · obtain ⟨y, hy, hy'⟩ := h9 (fun _ => r) hr
      exact ⟨y 0, hy, fun c => hy' fun _ => c⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun i => h1 (i 0), fun i hi => ?_, fun i hi => h3 (i 0) (i 1) (i 2) hi.1 hi.2,
      fun i => h4 (i 0), fun i hi => ?_, fun i hi => h6 (i 0) (i 1) (i 2) hi.1 hi.2,
      fun i hi => ?_, fun i hi => h8 (i 0) (i 1) (i 2) (i 3) hi.1 hi.2, fun i hi => ?_⟩
    · obtain ⟨y, hy⟩ := h2 (i 0) hi
      exact ⟨fun _ => y, hy⟩
    · obtain ⟨y, hy⟩ := h5 (i 0) hi
      exact ⟨fun _ => y, hy⟩
    · obtain ⟨y, hy⟩ := h7 (i 0) (i 1) hi.1 hi.2.1 hi.2.2
      exact ⟨fun _ => y, hy⟩
    · obtain ⟨y, hy, hy'⟩ := h9 (i 0) hi
      exact ⟨fun _ => y, hy, fun c => hy' (c 0)⟩

end Realize

/-- At most `p` rows are not light: among any `p + 1` non-light rows, two coincide. -/
noncomputable def atMostK (p : ℕ) : bmSOLang.Sentence :=
  Formula.iAlls (Fin (p + 1))
    ((Formula.iInf fun i : Fin (p + 1) =>
        Relations.formula₁ kRowSym (Term.var (Sum.inr i)) ⊓
          ∼(Relations.formula₁ kLtSym (Term.var (Sum.inr i)))).imp
      (Formula.iSup fun ij : {ij : Fin (p + 1) × Fin (p + 1) // ij.1 ≠ ij.2} =>
        Term.equal (Term.var (Sum.inr ij.1.1)) (Term.var (Sum.inr ij.1.2))))

theorem realize_atMostK {A : Type} [Language.bmcf.Structure A]
    (ρ : bmGuessBlock.Assignment A) (p : ℕ) :
    (@Sentence.Realize bmSOLang A
        (@sumStructure _ _ A _ (bmGuessBlock.structure ρ)) (atMostK p)) ↔
      ∀ x : Fin (p + 1) → A, (∀ i, BMRow (x i) ∧ ¬ρ .lt ![x i]) →
        ∃ i j, i ≠ j ∧ x i = x j := by
  let := bmGuessBlock.structure ρ
  have hL : ∀ (w : Fin 1 → A), RelMap (L := bmSOLang) (M := A) kLtSym w ↔ ρ .lt w :=
    fun _ => Iff.rfl
  simp only [atMostK, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iInf, Formula.realize_iSup, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr, BMRow,
    Language.relMap_sumInl, hL]
  constructor
  · intro h x hx
    obtain ⟨⟨⟨i, j⟩, hij⟩, he⟩ := h x hx
    exact ⟨i, j, hij, he⟩
  · intro h x hx
    obtain ⟨i, j, hij, he⟩ := h x hx
    exact ⟨⟨⟨i, j⟩, hij⟩, he⟩

section Math

variable {A : Type} [Language.bmcf.Structure A]

omit [Language.bmcf.Structure A] in
theorem ncard_le_iff_noInj [Finite A] (S : Set A) (p : ℕ) :
    (∀ x : Fin (p + 1) → A, (∀ i, x i ∈ S) → ∃ i j, i ≠ j ∧ x i = x j) ↔ S.ncard ≤ p := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hc : {_x : Fin (p + 1) | True}.ncard ≤ {y : A | y ∈ S}.ncard := by
      rw [Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
        Set.ofPred_mem_eq]
      omega
    obtain ⟨e⟩ := (nonempty_embedding_iff_ncard_le' (fun _ : Fin (p + 1) => True)
      (fun y : A => y ∈ S)).mpr hc
    obtain ⟨i, j, hij, he⟩ := h (fun i => (e ⟨i, trivial⟩).1) (fun i => (e ⟨i, trivial⟩).2)
    exact hij (congrArg Subtype.val (e.injective (Subtype.ext he)))
  · intro h x hx
    by_contra hne
    push Not at hne
    have hinj : Function.Injective x := fun i j hij => by
      by_contra h'
      exact hne i j h' hij
    have h1 : (Set.range x).ncard = p + 1 := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 : (Set.range x).ncard ≤ S.ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite S)
      rintro _ ⟨i, rfl⟩
      exact hx i
    omega

theorem xor_iff_not_iff_bm (a b : Prop) : Xor a b ↔ ¬(a ↔ b) :=
  xor_iff_not_iff a b

theorem holds_iff_guess (q : ℕ) [Finite A] (hwf : WF A) :
    Holds q A ↔ ∃ ρ : bmGuessBlock.Assignment A, GuessHolds ρ ∧
      ∀ x : Fin (q + 1) → A, (∀ i, BMRow (x i) ∧ ¬ρ .lt ![x i]) →
        ∃ i j, i ≠ j ∧ x i = x j := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hbn, -⟩ := hwf
  constructor
  · rintro ⟨-, hle, T, hTC, hTl, hcnt⟩
    have hneg : ∀ x : A, ¬BMNeg x := by
      intro x hx
      have hb : {y : A | BMBudget y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hbn y x ⟨hy, hx⟩
      have hn : 0 < {y : A | BMNeg y}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
      unfold ellVal at hTl
      rw [hb, Set.ncard_empty] at hTl
      omega
    have hell : ellVal A = ({y : A | BMBudget y}.ncard : ℤ) := by
      unfold ellVal
      rw [show {y : A | BMNeg y} = ∅ from Set.eq_empty_of_forall_notMem fun y hy => hneg y hy,
        Set.ncard_empty]
      simp
    rw [hell] at hle hTl
    obtain ⟨e1⟩ := (nonempty_embedding_iff_ncard_le (fun x : A => BMBudget x)
      (fun x : A => BMCol x)).mpr (by exact_mod_cast hle)
    obtain ⟨e2⟩ := (nonempty_embedding_iff_ncard_le (fun x : A => x ∈ T)
      (fun x : A => BMBudget x)).mpr (by rw [Set.ofPred_mem_eq]; exact_mod_cast hTl)
    have hrow : ∀ r, r ∈ lightRows T → ∃ d0 ∈ T,
        Nonempty ({c // BMCol c ∧ FlippedOne T r c} ↪ {d // d ∈ T ∧ d ≠ d0}) := by
      rintro r ⟨-, hr⟩
      have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨d0, hd0⟩ := hTne
      refine ⟨d0, hd0, (nonempty_embedding_iff_ncard_le _ _).mpr ?_⟩
      have : {d | d ∈ T ∧ d ≠ d0} = T \ {d0} := by ext; simp
      rw [this, Set.ncard_sdiff_singleton_of_mem hd0]
      unfold weight at hr
      omega
    choose d0 hd0 e3 using hrow
    let ρ : bmGuessBlock.Assignment A := fun i => match i with
      | .tset => fun v : Fin 1 → A => v 0 ∈ T
      | .lt => fun v : Fin 1 → A => v 0 ∈ lightRows T
      | .bc => fun v : Fin 2 → A => ∃ h : BMBudget (v 0), (e1 ⟨v 0, h⟩).1 = v 1
      | .tb => fun v : Fin 2 → A => ∃ h : v 0 ∈ T, (e2 ⟨v 0, h⟩).1 = v 1
      | .w => fun v : Fin 3 → A => ∃ (hr : v 0 ∈ lightRows T) (hc : BMCol (v 1) ∧ FlippedOne T (v 0) (v 1)),
          ((Classical.choice (e3 (v 0) hr)) ⟨v 1, hc⟩).1 = v 2
    have hρT : ∀ x, ρ .tset ![x] ↔ x ∈ T := fun _ => Iff.rfl
    have hρL : ∀ x, ρ .lt ![x] ↔ x ∈ lightRows T := fun _ => Iff.rfl
    have hρB : ∀ x y, ρ .bc ![x, y] ↔ ∃ h : BMBudget x, (e1 ⟨x, h⟩).1 = y := fun _ _ => Iff.rfl
    have hρTb : ∀ x y, ρ .tb ![x, y] ↔ ∃ h : x ∈ T, (e2 ⟨x, h⟩).1 = y := fun _ _ => Iff.rfl
    have hρW : ∀ r c d, ρ .w ![r, c, d] ↔ ∃ (hr : r ∈ lightRows T)
        (hc : BMCol c ∧ FlippedOne T r c), ((Classical.choice (e3 r hr)) ⟨c, hc⟩).1 = d :=
      fun _ _ _ => Iff.rfl
    refine ⟨ρ, ⟨hneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact ⟨_, (hρB _ _).mpr ⟨hx, rfl⟩, (e1 ⟨x, hx⟩).2⟩
    · intro x x' y hx hx'
      obtain ⟨h, hy⟩ := (hρB _ _).mp hx
      obtain ⟨h', hy'⟩ := (hρB _ _).mp hx'
      exact congrArg Subtype.val (e1.injective (Subtype.ext (hy.trans hy'.symm)))
    · intro x hx
      exact hTC ((hρT x).mp hx)
    · intro x hx
      have hx' := (hρT x).mp hx
      exact ⟨_, (hρTb _ _).mpr ⟨hx', rfl⟩, (e2 ⟨x, hx'⟩).2⟩
    · intro x x' y hx hx'
      obtain ⟨h, hy⟩ := (hρTb _ _).mp hx
      obtain ⟨h', hy'⟩ := (hρTb _ _).mp hx'
      exact congrArg Subtype.val (e2.injective (Subtype.ext (hy.trans hy'.symm)))
    · intro r c hr hc hx
      have hr' := (hρL r).mp hr
      have hc' : BMCol c ∧ FlippedOne T r c := ⟨hc, (xor_iff_not_iff_bm _ _).mpr hx⟩
      exact ⟨_, (hρW _ _ _).mpr ⟨hr', hc', rfl⟩, ((Classical.choice (e3 r hr')) ⟨c, hc'⟩).2.1⟩
    · intro r c c' d hc hc'
      obtain ⟨hr, h, hy⟩ := (hρW _ _ _).mp hc
      obtain ⟨hr', h', hy'⟩ := (hρW _ _ _).mp hc'
      exact congrArg Subtype.val
        ((Classical.choice (e3 r hr)).injective (Subtype.ext (hy.trans hy'.symm)))
    · intro r hr
      have hr' := (hρL r).mp hr
      refine ⟨d0 r hr', hd0 r hr', fun c hc => ?_⟩
      obtain ⟨hr'', h, hy⟩ := (hρW _ _ _).mp hc
      exact ((Classical.choice (e3 r hr'')) ⟨c, h⟩).2.2 hy
    · have hsub : lightRows T ⊆ Rows A := fun r hr => hr.1
      have hd := Set.ncard_sdiff hsub (Set.toFinite _)
      have hS : (Rows A \ lightRows T).ncard ≤ q := by omega
      intro x hx
      exact (ncard_le_iff_noInj _ q).mpr hS x fun i => ⟨(hx i).1, (hρL _).not.mp (hx i).2⟩
  · rintro ⟨ρ, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hat⟩
    have hell : ellVal A = ({y : A | BMBudget y}.ncard : ℤ) := by
      unfold ellVal
      rw [show {y : A | BMNeg y} = ∅ from Set.eq_empty_of_forall_notMem fun y hy => h1 y hy,
        Set.ncard_empty]
      simp
    let T : Set A := {x | ρ .tset ![x]}
    have hle1 : {y : A | BMBudget y}.ncard ≤ (Cols A).ncard := by
      choose f hf1 hf2 using fun (m : {x : A // BMBudget x}) => h2 m.1 m.2
      refine (nonempty_embedding_iff_ncard_le (fun x : A => BMBudget x)
        (fun x : A => BMCol x)).mp ⟨⟨fun m => ⟨f m, hf2 m⟩, fun m m' hmm => ?_⟩⟩
      have hv : f m = f m' := congrArg Subtype.val hmm
      exact Subtype.ext (h3 m.1 m'.1 (f m) (hf1 m) (hv ▸ hf1 m'))
    have hle2 : T.ncard ≤ {y : A | BMBudget y}.ncard := by
      choose f hf1 hf2 using fun (m : {x : A // ρ .tset ![x]}) => h5 m.1 m.2
      refine (nonempty_embedding_iff_ncard_le (fun x : A => ρ .tset ![x])
        (fun x : A => BMBudget x)).mp ⟨⟨fun m => ⟨f m, hf2 m⟩, fun m m' hmm => ?_⟩⟩
      have hv : f m = f m' := congrArg Subtype.val hmm
      exact Subtype.ext (h6 m.1 m'.1 (f m) (hf1 m) (hv ▸ hf1 m'))
    have hlight : ∀ r, BMRow r → ρ .lt ![r] → r ∈ lightRows T := by
      intro r hrow hlt
      refine ⟨hrow, ?_⟩
      obtain ⟨d0, hd0, hnot⟩ := h9 r hlt
      choose g hg1 hg2 using fun (m : {c : A // BMCol c ∧ FlippedOne T r c}) =>
        h7 r m.1 hlt m.2.1 ((xor_iff_not_iff_bm _ _).mp m.2.2)
      have hemb : Nonempty ({c : A // BMCol c ∧ FlippedOne T r c} ↪ {d : A // d ∈ T ∧ d ≠ d0}) :=
        ⟨⟨fun m => ⟨g m, hg2 m, fun h => hnot m.1 (h ▸ hg1 m)⟩, fun m m' hmm => by
          have hv : g m = g m' := congrArg Subtype.val hmm
          exact Subtype.ext (h8 r m.1 m'.1 (g m) (hg1 m) (hv ▸ hg1 m'))⟩⟩
      have hc := (nonempty_embedding_iff_ncard_le _ _).mp hemb
      have : {d | d ∈ T ∧ d ≠ d0} = T \ {d0} := by ext; simp
      rw [this, Set.ncard_sdiff_singleton_of_mem hd0] at hc
      have hpos : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨d0, hd0⟩
      unfold weight
      omega
    refine ⟨‹Finite A›, ?_, T, fun x hx => h4 x hx, ?_, ?_⟩
    · rw [hell]
      exact_mod_cast hle1
    · rw [hell]
      exact_mod_cast hle2
    · let S : Set A := {r | ρ .lt ![r]}
      have hS : (Rows A \ S).ncard ≤ q :=
        (ncard_le_iff_noInj _ q).mp fun x hx => hat x fun i => hx i
      have hI : (Rows A ∩ S).ncard ≤ (lightRows T).ncard :=
        Set.ncard_le_ncard (fun r hr => hlight r hr.1 hr.2) (Set.toFinite _)
      have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Rows A) S (Set.toFinite _)
      omega

end Math

/-- The well-formedness sentence means `Spec.WF`. -/
theorem realize_wfSentence' (q : Problem.Param) (A : Type)
    [Language.bmcf.Structure A] : A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, WF, BMRow, BMCol, BMCell, BMOne, BMInRange,
    BMBudget, BMNeg]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨fun x => h1 fun _ => x, fun x y => h2 ![x, y], fun x y => h3 ![x, y],
      fun x => h4 fun _ => x, fun x => h5 fun _ => x, fun x => h6 fun _ => x,
      fun x y => h7 ![x, y], fun x => h8 fun _ => x, fun x y => h9 ![x, y],
      fun x y => h10 ![x, y]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1), fun i => h3 (i 0) (i 1),
      fun i => h4 (i 0), fun i => h5 (i 0), fun i => h6 (i 0), fun i => h7 (i 0) (i 1),
      fun i => h8 (i 0), fun i => h9 (i 0) (i 1), fun i => h10 (i 0) (i 1)⟩

/-- **`p`-BMCF on well-formed structures is in NP.** -/
theorem mem_NP (q : Problem.Param) : DescriptiveComplexity.NP.Mem (wellFormed q ⊓ problem q) := by
  refine ⟨[bmGuessBlock], rfl, wfK ⊓ guessK ⊓ atMostK q, ?_⟩
  intro A _ _ _
  change (A ⊨ wfSentence q ∧ Holds q A) ↔ ∃ ρ : bmGuessBlock.Assignment A, _
  rw [realize_wfSentence']
  constructor
  · rintro ⟨hwf, hh⟩
    obtain ⟨ρ, hg, hat⟩ := (holds_iff_guess q hwf).mp hh
    refine ⟨ρ, ?_⟩
    let := bmGuessBlock.structure ρ
    exact Formula.realize_inf.mpr ⟨Formula.realize_inf.mpr ⟨(realize_wfK ρ).mpr hwf,
      (realize_guessK ρ).mpr hg⟩, (realize_atMostK ρ q).mpr hat⟩
  · rintro ⟨ρ, hρ⟩
    let := bmGuessBlock.structure ρ
    obtain ⟨hwg, hat⟩ := Formula.realize_inf.mp hρ
    obtain ⟨hw, hg⟩ := Formula.realize_inf.mp hwg
    have hwf := (realize_wfK ρ).mp hw
    exact ⟨hwf, (holds_iff_guess q hwf).mpr ⟨ρ, (realize_guessK ρ).mp hg,
      (realize_atMostK ρ q).mp hat⟩⟩

end Spec
