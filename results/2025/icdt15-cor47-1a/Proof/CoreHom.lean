import Proof.Core

/-!
# From a homomorphism of the product to a tiling
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.wtile.Structure A] [Nonempty A] (E : Enc A)

/-- The tile and flag a homomorphism gives a cell. -/
noncomputable def tf (h : (Option (Dg A) → ℕ) → ℕ) (X Y : Dg A → Prop) : A × Bool :=
  Function.invFun E.W (h (pos E X Y))

theorem tf_eq {h : (Option (Dg A) → ℕ) → ℕ} {X Y : Dg A → Prop} {t : A} {f : Bool}
    (he : E.W (t, f) = h (pos E X Y)) : tf E h X Y = (t, f) := by
  rw [tf, ← he]; exact Function.leftInverse_invFun E.W_inj (t, f)

/-- The empty set of digits. -/
def emp : Dg A → Prop := fun _ => False

/-- The full set of digits. -/
def ful : Dg A → Prop := fun _ => True

theorem decF {i : Decidable False} : @decide False i = false := decide_eq_false id
theorem decT {i : Decidable True} : @decide True i = true := decide_eq_true trivial

section Cells
open Classical

/-- The bits of a cell, digit by digit. -/
noncomputable def cellE (X Y : Dg A → Prop) : Dg A → Bool × Bool :=
  fun j => (decide (X j), decide (Y j))

theorem pos_eq (X Y : Dg A → Prop) : pos E X Y = posB E (cellE X Y) := rfl

theorem cellE_fst {X Y : Dg A → Prop} {j : Dg A} : (cellE X Y j).1 = true ↔ X j :=
  decide_eq_true_iff
theorem cellE_snd {X Y : Dg A → Prop} {j : Dg A} : (cellE X Y j).2 = true ↔ Y j :=
  decide_eq_true_iff
@[simp] theorem cellE_emp_fst {Y : Dg A → Prop} {j : Dg A} : (cellE emp Y j).1 = false :=
  decide_eq_false id
@[simp] theorem cellE_emp_snd {X : Dg A → Prop} {j : Dg A} : (cellE X emp j).2 = false :=
  decide_eq_false id
@[simp] theorem cellE_ful_fst {Y : Dg A → Prop} {j : Dg A} : (cellE ful Y j).1 = true :=
  decide_eq_true trivial
@[simp] theorem cellE_ful_snd {X : Dg A → Prop} {j : Dg A} : (cellE X ful j).2 = true :=
  decide_eq_true trivial


theorem incrB_iff {j i : A} {P P' : Prop} :
    IncrB j i (decide P) (decide P') ↔ IncrP j i P P' := by
  simp [IncrB]

end Cells

section Hom

open Classical

variable (h : (Option (Dg A) → ℕ) → ℕ)
  (hf : ∀ R m c, IsChoice (Fam E) R m c →
    (R, List.ofFn fun p : Fin m => h (argOf c p)) ∈ (Bex E).facts)

include hf

theorem fact_of_hom {σ : Sym A} (hv : Valid σ) {L : Dg A → List (Bool × Bool)}
    (hL : ∀ j, PAllowed j.1 σ (L j)) :
    ∃ l, NAllowed σ l ∧ ∀ p < σ.arity, (l.map E.W)[p]? = some (h (argOf (cOf E σ L) p)) := by
  obtain ⟨-, σ', l, -, hn, heq⟩ := hf _ _ _ (isChoice_cOf E hv hL)
  have h1 : E.nm σ = E.nm σ' := congrArg Prod.fst heq
  have := E.nm_inj h1
  subst this
  have h2 := congrArg Prod.snd heq
  refine ⟨l, hn, fun p hp => ?_⟩
  simp only at h2
  rw [← h2]
  simp [hp]

theorem unary_fact {σ : Sym A} (hv : Valid σ) (h1 : σ.arity = 1) (e : Dg A → Bool × Bool)
    (hL : ∀ j, PAllowed j.1 σ [e j]) :
    ∃ l, NAllowed σ l ∧ (l.map E.W)[0]? = some (h (posB E e)) := by
  obtain ⟨l, hn, hp⟩ := fact_of_hom E h hf hv hL
  refine ⟨l, hn, ?_⟩
  rw [hp 0 (by omega), argOf_cOf E (fun j => rfl)]

theorem binary_fact {σ : Sym A} (hv : Valid σ) (h2 : σ.arity = 2) (e₀ e₁ : Dg A → Bool × Bool)
    (hL : ∀ j, PAllowed j.1 σ [e₀ j, e₁ j]) :
    ∃ l, NAllowed σ l ∧ (l.map E.W)[0]? = some (h (posB E e₀)) ∧
      (l.map E.W)[1]? = some (h (posB E e₁)) := by
  obtain ⟨l, hn, hp⟩ := fact_of_hom E h hf hv hL
  refine ⟨l, hn, ?_, ?_⟩
  · rw [hp 0 (by omega), argOf_cOf E (fun j => rfl)]
  · rw [hp 1 (by omega), argOf_cOf E (fun j => rfl)]

theorem F_cell (X Y : Dg A → Prop) : WTTile (tf E h X Y).1 := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .cell) trivial rfl (cellE X Y)
    (fun j => ⟨_, rfl⟩)
  obtain ⟨t, f, rfl, ht⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact ht

theorem F_st : WTStart (tf E h emp emp).1 ∧ ((tf E h emp emp).2 = true ↔ WTAcc (tf E h emp emp).1) := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .st) trivial rfl (cellE emp emp)
    (fun j => by simp [PAllowed, Prod.ext_iff])
  obtain ⟨t, f, rfl, -, hs, hacc⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact ⟨hs, hacc⟩

theorem F_tr : (tf E h ful ful).2 = true := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .tr) trivial rfl (cellE ful ful)
    (fun j => by simp [PAllowed, Prod.ext_iff])
  obtain ⟨t, rfl, -⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]

theorem F_el (Y : Dg A → Prop) : WTEdgeL (tf E h emp Y).1 := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .el) trivial rfl (cellE emp Y)
    (fun j => by simp [PAllowed, Prod.ext_iff])
  obtain ⟨t, f, rfl, -, he⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact he

theorem F_er (Y : Dg A → Prop) : WTEdgeR (tf E h ful Y).1 := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .er) trivial rfl (cellE ful Y)
    (fun j => by simp [PAllowed, Prod.ext_iff])
  obtain ⟨t, f, rfl, -, he⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact he

theorem F_h (i : Dg A) {X X' : Dg A → Prop} (Y : Dg A → Prop) (hi : IncrAt i X X') :
    WTHoriz (tf E h X Y).1 (tf E h X' Y).1 ∧
      ((tf E h X' Y).2 = true ↔ ((tf E h X Y).2 = true ∨ WTAcc (tf E h X' Y).1)) := by
  obtain ⟨l, hn, h0, h1⟩ := binary_fact E h hf (σ := .h i.1) i.2 rfl (cellE X Y) (cellE X' Y)
    (fun j => ⟨_, _, _, rfl, incrB_iff.mpr (hi j)⟩)
  obtain ⟨t, f, t', f', rfl, -, -, hh, hfl⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at h0 h1
  rw [← pos_eq] at h0 h1
  rw [tf_eq E h0, tf_eq E h1]; exact ⟨hh, hfl⟩

theorem F_v (i : Dg A) (X : Dg A → Prop) {Y Y' : Dg A → Prop} (hi : IncrAt i Y Y') :
    WTVert (tf E h X Y).1 (tf E h X Y').1 := by
  obtain ⟨l, hn, h0, h1⟩ := binary_fact E h hf (σ := .v i.1) i.2 rfl (cellE X Y) (cellE X Y')
    (fun j => ⟨_, _, _, rfl, incrB_iff.mpr (hi j)⟩)
  obtain ⟨t, f, t', f', rfl, -, -, hv⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at h0 h1
  rw [← pos_eq] at h0 h1
  rw [tf_eq E h0, tf_eq E h1]; exact hv

theorem F_w (i : Dg A) {Y Y' : Dg A → Prop} (hi : IncrAt i Y Y') :
    (tf E h emp Y').2 = true ↔ ((tf E h ful Y).2 = true ∨ WTAcc (tf E h emp Y').1) := by
  obtain ⟨l, hn, h0, h1⟩ := binary_fact E h hf (σ := .w i.1) i.2 rfl (cellE ful Y) (cellE emp Y')
    (fun j => ⟨(cellE ful Y j).2, (cellE emp Y' j).2, by simp [Prod.ext_iff], incrB_iff.mpr (hi j)⟩)
  obtain ⟨t, f, t', f', rfl, -, -, hfl⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq] at h0 h1
  rw [← pos_eq] at h0 h1
  rw [tf_eq E h0, tf_eq E h1]; exact hfl

theorem F_s (d : A) (hv : Valid (Sym.s d)) :
    WTFirst d (tf E h (fun j => WTLe j.1 d ∧ WTHasFirst j.1) emp).1 := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .s d) hv rfl
    (cellE (fun j => WTLe j.1 d ∧ WTHasFirst j.1) emp)
    (fun j => ⟨(cellE (fun j => WTLe j.1 d ∧ WTHasFirst j.1) emp j).1, by simp [Prod.ext_iff], cellE_fst⟩)
  obtain ⟨t, f, rfl, -, hs⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact hs

theorem F_nz (z : A) (hv : Valid (Sym.nz z)) (X : Dg A → Prop) (hX : X ⟨z, hv.1⟩) :
    WTBase (tf E h X emp).1 := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .nz z) hv rfl (cellE X emp)
    (fun j => ⟨(cellE X emp j).1, by simp [Prod.ext_iff], fun hj => by
      have : j = ⟨z, hv.1⟩ := Subtype.ext hj
      subst this; exact cellE_fst.mpr hX⟩)
  obtain ⟨t, f, rfl, -, hs⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact hs

theorem F_nyy (y y' : A) (hv : Valid (Sym.nyy y y')) (X : Dg A → Prop) (hX : X ⟨y', hv.2.1⟩)
    (hy : ∀ hy : WTDig y, ¬X ⟨y, hy⟩) : WTBase (tf E h X emp).1 := by
  obtain ⟨l, hn, h0⟩ := unary_fact E h hf (σ := .nyy y y') hv rfl (cellE X emp)
    (fun j => ⟨(cellE X emp j).1, by simp [Prod.ext_iff], fun hj => by
      have : j = ⟨y', hv.2.1⟩ := Subtype.ext hj
      subst this; exact cellE_fst.mpr hX, fun hj => by
      have : j = ⟨y, hj ▸ j.2⟩ := Subtype.ext hj
      rw [this]; exact decide_eq_false (hy _)⟩)
  obtain ⟨t, f, rfl, -, hs⟩ := hn
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at h0
  rw [← pos_eq] at h0
  rw [tf_eq E h0]; exact hs

end Hom

section Assemble

open Classical

theorem restrict_addr (X : Dg A → Prop) : (fun j : Dg A => addr X j.1) = X :=
  funext fun j => propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩

/-- The tiling a homomorphism gives. -/
noncomputable def tilingOf (h : (Option (Dg A) → ℕ) → ℕ) : WPoint A → WPoint A → WPoint A
  | Sum.inl s, Sum.inl t => Sum.inr (tf E h (fun j => s j.1) (fun j => t j.1)).1
  | p, _ => p

theorem tilingOf_addr (h : (Option (Dg A) → ℕ) → ℕ) (X Y : Dg A → Prop) :
    tilingOf E h (Sum.inl (addr X)) (Sum.inl (addr Y)) = Sum.inr (tf E h X Y).1 := by
  simp only [tilingOf, restrict_addr]

theorem eq_emp_of {X : Dg A → Prop} (hX : ∀ j, ¬X j) : X = emp :=
  funext fun j => propext ⟨hX j, False.elim⟩

theorem eq_ful_of {X : Dg A → Prop} (hX : ∀ j, X j) : X = ful :=
  funext fun j => propext ⟨fun _ => trivial, fun _ => hX j⟩

variable [Finite A]

theorem notSeg (hl : IsLinOrd (WTLe (A := A))) {X : Dg A → Prop} (hne : ∃ j, X j)
    (hseg : ¬∃ d, WTHasFirst d ∧ WMFileSeg WTLe WTHasFirst (addr X) d) :
    (∃ z : Dg A, X z ∧ ¬WTHasFirst z.1) ∨
      (∃ (y : A) (y' : Dg A), WTHasFirst y ∧ X y' ∧ WMLt WTLe y y'.1 ∧ ¬addr X y) := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨d, hd, hmax⟩ := exists_greatest (isLinOrd_leD hl) hne
  refine hseg ⟨d.1, h1 d hd, fun a => ⟨fun ⟨ha, hXa⟩ => ⟨hmax ⟨a, ha⟩ hXa, h1 _ hXa⟩,
    fun ⟨hle, hhf⟩ => ?_⟩⟩
  rcases trich hl a d.1 with hlt | heq | hlt
  · exact h2 a d hhf hd hlt
  · subst heq; exact ⟨d.2, hd⟩
  · exact absurd hle hlt.2

theorem tileable_of_hom (hl : IsLinOrd (WTLe (A := A))) (h : (Option (Dg A) → ℕ) → ℕ)
    (hf : ∀ R m c, IsChoice (Fam E) R m c →
      (R, List.ofFn fun p : Fin m => h (argOf c p)) ∈ (Bex E).facts) :
    (wideTileData A).Tileable := by
  refine ⟨tilingOf E h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨X, rfl⟩ := (posn_iff x).mp hx
    obtain ⟨Y, rfl⟩ := (posn_iff y).mp hy
    rw [tilingOf_addr]
    exact F_cell E h hf X Y
  · intro x y hx hy
    obtain ⟨X, rfl⟩ := (posn_iff x).mp hx
    obtain ⟨Y, rfl⟩ := (posn_iff y).mp hy.1
    have hY := eq_emp_of ((minPos_iff hl Y).mp hy)
    subst hY
    rw [tilingOf_addr]
    refine ⟨fun hx' => ?_, fun hx' => ?_⟩
    · have hX := eq_emp_of ((minPos_iff hl X).mp hx')
      subst hX
      exact (F_st E h hf).1
    · have hne : ∃ j, X j := by
        by_contra hc
        push_neg at hc
        exact hx' ((minPos_iff hl X).mpr hc)
      by_cases hseg : ∃ d, WTHasFirst d ∧ WMFileSeg WTLe WTHasFirst (addr X) d
      · obtain ⟨d, hd, hs⟩ := hseg
        have hv : Valid (Sym.s d) := ⟨hd, fun y hy hle => ((hs y).mpr ⟨hle, hy⟩).1⟩
        have hX : X = fun j => WTLe j.1 d ∧ WTHasFirst j.1 := funext fun j => propext (by
          have := hs j.1
          exact ⟨fun hj => this.mp ⟨j.2, hj⟩, fun hj => (this.mpr hj).2⟩)
        refine Or.inl ⟨d, hs, ?_⟩
        have := F_s E h hf d hv
        rw [← hX] at this
        exact this
      · refine Or.inr ⟨fun u hu => ?_, ?_⟩
        · rcases u with u | u
          · exact hu
          · obtain ⟨x, hx1, hx2⟩ := hu
            exact hseg ⟨x, ⟨u, hx2⟩, hx1⟩
        · rcases notSeg hl hne hseg with ⟨z, hz, hnz⟩ | ⟨y, y', hy, hy', hlt, hn⟩
          · exact F_nz E h hf z.1 ⟨z.2, hnz⟩ X hz
          · exact F_nyy E h hf y y'.1 ⟨hy, y'.2, hlt⟩ X hy' (fun hd hc => hn ⟨hd, hc⟩)
  · intro x y hy hx
    obtain ⟨X, rfl⟩ := (posn_iff x).mp hx.1
    obtain ⟨Y, rfl⟩ := (posn_iff y).mp hy
    have hX := eq_emp_of ((minPos_iff hl X).mp hx)
    subst hX
    rw [tilingOf_addr]
    exact F_el E h hf Y
  · intro x y hy hx
    obtain ⟨X, rfl⟩ := (posn_iff x).mp hx.1
    obtain ⟨Y, rfl⟩ := (posn_iff y).mp hy
    have hX := eq_ful_of ((maxPos_iff hl X).mp hx)
    subst hX
    rw [tilingOf_addr]
    exact F_er E h hf Y
  · intro x x' y hs hy
    obtain ⟨X, rfl⟩ := (posn_iff x).mp hs.1
    obtain ⟨X', rfl⟩ := (posn_iff x').mp hs.2.1
    obtain ⟨Y, rfl⟩ := (posn_iff y).mp hy
    obtain ⟨i, hi⟩ := (succPos_iff hl X X').mp hs
    rw [tilingOf_addr, tilingOf_addr]
    exact (F_h E h hf i Y hi).1
  · intro x y y' hx hs
    obtain ⟨X, rfl⟩ := (posn_iff x).mp hx
    obtain ⟨Y, rfl⟩ := (posn_iff y).mp hs.1
    obtain ⟨Y', rfl⟩ := (posn_iff y').mp hs.2.1
    obtain ⟨i, hi⟩ := (succPos_iff hl Y Y').mp hs
    rw [tilingOf_addr, tilingOf_addr]
    exact F_v E h hf i X hi
  · by_contra hno
    have hA : ∀ X Y, ¬WTAcc (tf E h X Y).1 := fun X Y hc => hno ⟨_, _,
      (posn_iff _).mpr ⟨X, rfl⟩, (posn_iff _).mpr ⟨Y, rfl⟩, by rw [tilingOf_addr]; exact hc⟩
    have hlD := isLinOrd_leD hl
    have hS := isLinOrd_setD hl
    obtain ⟨Y₀, ⟨X₁, hX₁⟩, hY₀min⟩ := exists_least hS
      (P := fun Y => ∃ X, (tf E h X Y).2 = true) ⟨ful, ful, F_tr E h hf⟩
    obtain ⟨X₀, hX₀, hX₀min⟩ := exists_least hS
      (P := fun X => (tf E h X Y₀).2 = true) ⟨X₁, hX₁⟩
    by_cases hXne : ∃ j, X₀ j
    · obtain ⟨Xm, hinc⟩ := exists_wmPred hlD hXne
      obtain ⟨i, hi⟩ := (incrAt_iff hl Xm X₀).mp hinc
      have hm : (tf E h Xm Y₀).2 = true :=
        ((F_h E h hf i Y₀ hi).2.mp hX₀).resolve_right (hA _ _)
      have h1 := hX₀min Xm hm
      have h2 := wmSetLe_of_incr hl hinc
      have := hS.2.2.1 _ _ h1 (Or.inr h2)
      subst this
      exact wmSetLt_self _ h2
    · have hX0 : X₀ = emp := eq_emp_of (by push_neg at hXne; exact hXne)
      subst hX0
      by_cases hYne : ∃ j, Y₀ j
      · obtain ⟨Ym, hinc⟩ := exists_wmPred hlD hYne
        obtain ⟨i, hi⟩ := (incrAt_iff hl Ym Y₀).mp hinc
        have hm := ((F_w E h hf i hi).mp hX₀).resolve_right (hA _ _)
        have h1 := hY₀min Ym ⟨ful, hm⟩
        have h2 := wmSetLe_of_incr hl hinc
        have := hS.2.2.1 _ _ h1 (Or.inr h2)
        subst this
        exact wmSetLt_self _ h2
      · have hY0 : Y₀ = emp := eq_emp_of (by push_neg at hYne; exact hYne)
        subst hY0
        exact hA _ _ ((F_st E h hf).2.mp hX₀)

end Assemble

end Proof
