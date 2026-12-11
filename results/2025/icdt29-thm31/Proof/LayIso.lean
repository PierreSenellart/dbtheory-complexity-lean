import Proof.Lay

/-!
# The interpretation drawn by a layout

The positions of a well-formed layout, tagged by their paths, ordered by their keys and
lettered by their leaves, form a structure isomorphic to the word structure of the letters of
the enumeration.
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {LB : FirstOrder.Language.{0, 0}} {D : ℕ}

/-- The formula saying that a position carries the letter `c`. -/
noncomputable def symF (c : Sym) : Option (LSpec LB D) → (LB.sum Language.order).Formula (Fin D)
  | none => ⊥
  | some (.const c') => if c = c' then ⊤ else ⊥
  | some (.bitF K φ) =>
      if c = .bit K true then φ.formula else if c = .bit K false then ∼ φ.formula else ⊥
  | some (.zo K φ) =>
      if c = .one K then φ.formula else if c = .zero K then ∼ φ.formula else ⊥

theorem realize_symF {A : Type} [LB.Structure A] [LinearOrder A] (c : Sym)
    (sp : Option (LSpec LB D)) (y : Fin D → A) :
    (symF c sp).Realize y ↔ ∃ s, sp = some s ∧ s.eval y = c := by
  rcases sp with _ | ⟨c' | ⟨K, φ⟩ | ⟨K, φ⟩⟩
  · simp [symF]
  · by_cases h : c = c' <;> simp [symF, h, LSpec.eval, eq_comm]
  · simp only [symF, Option.some.injEq, exists_eq_left']
    by_cases hφ : φ.eval y
    · have he : (LSpec.bitF K φ).eval y = .bit K true := by simp [LSpec.eval, hφ]
      rw [he]
      have hφ' : φ.formula.Realize y := hφ
      by_cases h1 : c = .bit K true
      · subst h1; simp [hφ']
      · rw [if_neg h1]
        by_cases h2 : c = .bit K false
        · subst h2; simp [hφ']
        · rw [if_neg h2]; simp only [Formula.realize_bot, false_iff]; exact fun h => h1 h.symm
    · have he : (LSpec.bitF K φ).eval y = .bit K false := by simp [LSpec.eval, hφ]
      rw [he]
      have hφ' : ¬ φ.formula.Realize y := hφ
      by_cases h1 : c = .bit K true
      · subst h1; simp [hφ']
      · rw [if_neg h1]
        by_cases h2 : c = .bit K false
        · subst h2; simp [hφ']
        · rw [if_neg h2]; simp only [Formula.realize_bot, false_iff]; exact fun h => h2 h.symm
  · simp only [symF, Option.some.injEq, exists_eq_left']
    by_cases hφ : φ.eval y
    · have he : (LSpec.zo K φ).eval y = .one K := by simp [LSpec.eval, hφ]
      rw [he]
      have hφ' : φ.formula.Realize y := hφ
      by_cases h1 : c = .one K
      · subst h1; simp [hφ']
      · rw [if_neg h1]
        by_cases h2 : c = .zero K
        · subst h2; simp [hφ']
        · rw [if_neg h2]; simp only [Formula.realize_bot, false_iff]; exact fun h => h1 h.symm
    · have he : (LSpec.zo K φ).eval y = .zero K := by simp [LSpec.eval, hφ]
      rw [he]
      have hφ' : ¬ φ.formula.Realize y := hφ
      by_cases h1 : c = .one K
      · subst h1; simp [hφ']
      · rw [if_neg h1]
        by_cases h2 : c = .zero K
        · subst h2; simp [hφ']
        · rw [if_neg h2]; simp only [Formula.realize_bot, false_iff]; exact fun h => h2 h.symm

/-- The interpretation drawn by a layout. -/
noncomputable def layInterp (Ly : Lay LB D) :
    RelFOInterpretation (LB.sum Language.order) Spec.L {P // P ∈ leafPaths Ly} D where
  relFormula {n} r ts :=
    match n, r with
    | _, .lt => keyLtF (ts 0).1 (ts 1).1
    | _, .sym c => (symF c (leafSpec Ly (ts 0).1)).relabel fun j => (0, j)
  domFormula t := domF Ly t.1 ∅

section Iso

variable {A : Type} [LB.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The least element. -/
noncomputable def mn (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem mn_le (a : A) : mn A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

/-- The starting coordinates. -/
noncomputable def x0 (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] (D : ℕ) : Fin D → A :=
  fun _ => mn A

/-- The word laid out. -/
noncomputable def layWord (Ly : Lay LB D) (A : Type) [LB.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : List Sym := (enum Ly (x0 A D)).map Prod.fst

theorem key_lt_iff (Ly : Lay LB D) (hW : Ly.WF ∅) (i i' : Fin (enum Ly (x0 A D)).length) :
    key (enum Ly (x0 A D))[i].2.1 (enum Ly (x0 A D))[i].2.2 <
      key (enum Ly (x0 A D))[i'].2.1 (enum Ly (x0 A D))[i'].2.2 ↔ i < i' := by
  have hp := List.pairwise_iff_getElem.mp (enum_sorted Ly ∅ hW (x0 A D))
  constructor
  · intro h
    by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with hlt | heq
    · exact absurd (hp i' i i'.2 i.2 hlt) (not_lt.mpr h.le)
    · rw [heq] at h; exact lt_irrefl _ h
  · intro h; exact hp i i' i.2 i'.2 h

/-- The position of an index, as an element of the interpreted structure. -/
noncomputable def layPt (Ly : Lay LB D) (hW : Ly.WF ∅) (i : Fin (enum Ly (x0 A D)).length) :
    (layInterp Ly).MapRel A :=
  ⟨(⟨(enum Ly (x0 A D))[i].2.1, enum_leafPath Ly _ _ _ _ (by
      have := List.getElem_mem (l := enum Ly (x0 A D)) i.2
      exact this)⟩, (enum Ly (x0 A D))[i].2.2), by
    have hm := (mem_enum_iff Ly ∅ hW (mn A) mn_le (x0 A D) (fun _ _ => rfl)
      (enum Ly (x0 A D))[i].2.1 (enum Ly (x0 A D))[i].2.2).mp
      ⟨(enum Ly (x0 A D))[i].1, List.getElem_mem i.2⟩
    exact hm.1⟩

theorem layPt_injective (Ly : Lay LB D) (hW : Ly.WF ∅) : Function.Injective (layPt (A := A) Ly hW) := by
  intro i i' h
  have h1 := congrArg (fun p => p.1.1.1) h
  have h2 := congrArg (fun p => p.1.2) h
  simp only [layPt] at h1 h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
  · have := (key_lt_iff Ly hW i i').mpr hlt
    rw [h1, h2] at this; exact lt_irrefl _ this
  · have := (key_lt_iff Ly hW i' i).mpr hlt
    rw [h1, h2] at this; exact lt_irrefl _ this

theorem layPt_surjective (Ly : Lay LB D) (hW : Ly.WF ∅) :
    Function.Surjective (layPt (A := A) Ly hW) := by
  rintro ⟨⟨⟨P, hP⟩, y⟩, hd⟩
  obtain ⟨c, hc⟩ := (mem_enum_iff Ly ∅ hW (mn A) mn_le (x0 A D) (fun _ _ => rfl) P y).mpr
    ⟨hd, fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hc
  refine ⟨⟨i, hi⟩, ?_⟩
  apply Subtype.ext
  have h1 : (enum Ly (x0 A D))[(⟨i, hi⟩ : Fin _)] = (c, P, y) := hie
  simp only [layPt]
  congr 1
  · apply Subtype.ext; simp only [h1]
  · simp only [h1]

theorem layWord_card (Ly : Lay LB D) :
    (wordPres (layWord Ly A)).card = (enum Ly (x0 A D)).length := by
  simp [layWord, wordPres]

/-- The index cast. -/
def layIdx (Ly : Lay LB D) (k : Fin (wordPres (layWord Ly A)).card) :
    Fin (enum Ly (x0 A D)).length := ⟨k.1, (layWord_card (A := A) Ly) ▸ k.2⟩

/-- The map from positions of the word to positions of the structure. -/
noncomputable def layFun (Ly : Lay LB D) (hW : Ly.WF ∅) (k : Fin (wordPres (layWord Ly A)).card) :
    (layInterp Ly).MapRel A := layPt Ly hW (layIdx Ly k)

theorem layFun_bijective (Ly : Lay LB D) (hW : Ly.WF ∅) : Function.Bijective (layFun (A := A) Ly hW) := by
  constructor
  · intro k k' h
    have := congrArg Fin.val (layPt_injective Ly hW h)
    exact Fin.ext this
  · intro p
    obtain ⟨i, rfl⟩ := layPt_surjective Ly hW p
    exact ⟨⟨i.1, (layWord_card (A := A) Ly).symm ▸ i.2⟩, rfl⟩

/-- **The structure drawn by a layout is the word structure of its letters.** -/
noncomputable def layEquiv (Ly : Lay LB D) (hW : Ly.WF ∅) :
    Fin (wordPres (layWord Ly A)).card ≃[Spec.L] (layInterp Ly).MapRel A where
  toEquiv := Equiv.ofBijective (layFun Ly hW) (layFun_bijective Ly hW)
  map_fun' := fun {n} f => isEmptyElim f
  map_rel' := fun {n} R v => by
    cases R with
    | lt =>
      have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
      rw [hv, word_lt]
      change (keyLtF (layFun Ly hW (v 0)).1.1.1 (layFun Ly hW (v 1)).1.1.1).Realize
        (fun p => (layFun Ly hW (![v 0, v 1] p.1)).1.2 p.2) ↔ _
      rw [realize_keyLtF]
      exact (key_lt_iff Ly hW (layIdx Ly (v 0)) (layIdx Ly (v 1))).trans
        (by rw [Fin.lt_def, Fin.lt_def]; rfl)
    | sym c =>
      have hv : v = ![v 0] := by funext k; fin_cases k; rfl
      rw [hv, word_sym]
      change ((symF c (leafSpec Ly (layFun Ly hW (v 0)).1.1.1)).relabel fun j => ((0 : Fin 1), j)).Realize
        (fun p => (layFun Ly hW (![v 0] p.1)).1.2 p.2) ↔ _
      rw [Formula.realize_relabel, realize_symF]
      set k := layIdx Ly (v 0)
      have hmem := List.getElem_mem (l := enum Ly (x0 A D)) k.2
      obtain ⟨sp, hsp, hc⟩ := enum_letter Ly (x0 A D) _ _ _ hmem
      change leafSpec Ly (enum Ly (x0 A D))[k].2.1 = some sp at hsp
      change (enum Ly (x0 A D))[k].1 = sp.eval (enum Ly (x0 A D))[k].2.2 at hc
      have e1 : (layFun Ly hW (v 0)).1.1.1 = (enum Ly (x0 A D))[k].2.1 := rfl
      have e2 : ((fun p => (layFun Ly hW (![v 0] p.1)).1.2 p.2) ∘ fun j => ((0 : Fin 1), j)) =
          (enum Ly (x0 A D))[k].2.2 := rfl
      rw [e1, e2, hsp]
      simp only [Option.some.injEq, exists_eq_left']
      have hw : (layWord Ly A).get (v 0) = (enum Ly (x0 A D))[k].1 := by
        show (layWord Ly A)[(v 0).1]'((v 0).2) = ((enum Ly (x0 A D))[(v 0).1]'(k.2)).1
        simp only [layWord, List.getElem_map]
        rfl
      rw [hw, hc]

end Iso

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

variable {LB : FirstOrder.Language.{0, 0}} [LB.IsRelational] {D : ℕ}

theorem ser_ne_nil (j : Instance) : ser j ≠ [] := by
  unfold ser toks
  simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
  intro h; exact absurd h (syms_ne_nil _)

/-- **A layout laying out the serializations of instances gives a reduction.** -/
noncomputable def layReduction (P : DecisionProblem LB) (Ly : Lay LB D) (hW : Ly.WF ∅)
    (inst : ∀ (A : Type) [LB.Structure A] [LinearOrder A] [Fintype A] [Nonempty A], Instance)
    (hser : ∀ (A : Type) [LB.Structure A] [LinearOrder A] [Fintype A] [Nonempty A],
      layWord Ly A = ser (inst A))
    (hcor : ∀ (A : Type) [LB.Structure A] [LinearOrder A] [Fintype A] [Nonempty A],
      P A ↔ IsYes (inst A)) :
    P ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := {P // P ∈ leafPaths Ly}
  dim := D
  toRelInterpretation := layInterp Ly
  dom_nonempty := by
    intro A _ _ _ _
    letI : Fintype A := Fintype.ofFinite A
    have hne : enum Ly (x0 A D) ≠ [] := by
      intro h
      have := hser A
      rw [layWord, h] at this
      exact ser_ne_nil _ this.symm
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    have := (mem_enum_iff Ly ∅ hW (mn A) mn_le (x0 A D) (fun _ _ => rfl) t.2.1 t.2.2).mp
      ⟨t.1, ht⟩
    exact ⟨⟨t.2.1, enum_leafPath Ly _ t.1 _ _ ht⟩, t.2.2, this.1⟩
  correct := by
    intro A _ _ _ _
    letI : Fintype A := Fintype.ofFinite A
    have e := layEquiv (A := A) Ly hW
    rw [DecisionProblem.min_holds, ← wellFormed.iso_invariant e, ← problem.iso_invariant e,
      hser A, problem_word, parse_ser, hcor A]
    exact ⟨fun h => ⟨realize_wf_of_localOK _ (localOK_ser _), h⟩, And.right⟩

end FCD
