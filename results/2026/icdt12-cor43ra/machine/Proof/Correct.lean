import Proof.WellTyped

/-!
# Correctness of the reduction: `φ` is finitely satisfiable iff `instOf φ` is a yes-instance
-/

namespace Proof

open Problem Problem.RAExpr
open Cslib.Logic.FO

theorem queryOf_typed (φ : RawFormula) :
    WellTyped (schemaOf φ.atoms) (queryOf φ) ∧ arity (schemaOf φ.atoms) (queryOf φ) = 0 := by
  refine ⟨(wt_proj _ _).2 ⟨(wt_prod _ _).2 ⟨(T_typed φ le_rfl fun _ h => h).1, ?_⟩, by simp⟩,
    rfl⟩
  show 0 < (schemaOf φ.atoms).length
  simp [schemaOf_length]

theorem mem_eval_queryOf {φ : RawFormula} {J : Database} :
    [] ∈ eval J (queryOf φ) ↔
      ∃ a ∈ eval J (T φ.atoms φ.varBound φ), ∃ b, (0, b) ∈ J := by
  simp only [queryOf, mem_eval_proj, mem_eval_prod, mem_eval_rel, List.map_nil]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, -⟩; exact ⟨a, ha, b, hb⟩
  · rintro ⟨a, ha, b, hb⟩; exact ⟨_, ⟨a, ha, b, hb, rfl⟩, trivial⟩

/-! ### The database of a finite structure -/

section Facts

variable (A : List (ℕ × ℕ)) (n : ℕ) (I0 : ℕ → List (Fin (n + 1)) → Prop)

open Classical in
/-- The database of a structure on `Fin (n + 1)`: the domain facts and the facts of the atoms. -/
noncomputable def factsOf : Database :=
  (Finset.univ.image fun i : Fin (n + 1) => ((0 : ℕ), [i.val])) ∪
    A.toFinset.biUnion fun p =>
      ((Finset.univ : Finset (Fin p.2 → Fin (n + 1))).filter fun w => I0 p.1 (List.ofFn w)).image
        fun w => (symOf A p.1 p.2, (List.ofFn w).map Fin.val)

variable {A n I0}

theorem mem_factsOf {f : Fact} : f ∈ factsOf A n I0 ↔
    (∃ i : Fin (n + 1), f = (0, [i.val])) ∨
      ∃ p ∈ A, ∃ w : Fin p.2 → Fin (n + 1), I0 p.1 (List.ofFn w) ∧
        f = (symOf A p.1 p.2, (List.ofFn w).map Fin.val) := by
  classical
  simp only [factsOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨p, hp, w, hw, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨p, hp, w, hw, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨p, hp, w, hw, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨p, hp, w, hw, rfl⟩

theorem factsOf_isDatabase : IsDatabase (schemaOf A) (factsOf A n I0) := by
  intro f hf
  rcases mem_factsOf.1 hf with ⟨i, rfl⟩ | ⟨p, hp, w, -, rfl⟩
  · exact ⟨by simp [schemaOf_length], rfl⟩
  · refine ⟨sym_lt_iff.2 hp, ?_⟩
    simp only [List.length_map, List.length_ofFn]
    exact (schemaOf_getD_sym hp).symm

theorem dom_factsOf (c : ℕ) : (0, [c]) ∈ factsOf A n I0 ↔ ∃ m : Fin (n + 1), m.val = c := by
  rw [mem_factsOf]
  constructor
  · rintro (⟨i, hi⟩ | ⟨p, -, w, -, hf⟩)
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at hi
      exact ⟨i, hi.symm⟩
    · exact absurd (congrArg Prod.fst hf).symm (symOf_ne_zero _ _ _)
  · rintro ⟨m, rfl⟩
    exact Or.inl ⟨m, rfl⟩

theorem rel_factsOf {r : ℕ} {as : List (Fin (n + 1))} (h : (r, as.length) ∈ A) :
    interpOf Fin.val A (factsOf A n I0) r as ↔ I0 r as := by
  simp only [interpOf]
  rw [mem_factsOf]
  constructor
  · rintro (⟨i, hi⟩ | ⟨⟨p1, p2⟩, hp, w, hw, hf⟩)
    · exact absurd (congrArg Prod.fst hi) (symOf_ne_zero _ _ _)
    · simp only [Prod.mk.injEq] at hf
      obtain ⟨hs, hl⟩ := hf
      have := symOf_inj h hs
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have : List.ofFn w = as := List.map_injective_iff.2 Fin.val_injective hl.symm
      rw [← this]; exact hw
  · intro hI
    refine Or.inr ⟨(r, as.length), h, fun i => as[i], ?_, ?_⟩
    · simpa using hI
    · simp

end Facts

/-! ### The reduction -/

theorem isYes_of_finSat {φ : RawFormula} (h : φ.FinSat) : IsYes (instOf φ) := by
  obtain ⟨n, I0, v0, hφ⟩ := (RawFormula.finSat_iff_exists_satOnFin φ).1 h
  set A := φ.atoms
  set J := factsOf A n I0
  have hJ : IsDatabase (schemaOf A) J := factsOf_isDatabase
  have hrange : ∀ c, (0, [c]) ∈ J ↔ ∃ m : Fin (n + 1), m.val = c := dom_factsOf
  refine ⟨(queryOf_typed φ).1, fun f hf => by simp [instOf] at hf, (queryOf_typed φ).2.symm,
    ⟨J, ∅⟩, ⟨fun f hf => ⟨hJ f hf, by simp [instOf]⟩, by simp [instOf]⟩, ?_⟩
  have happ : Update.apply ⟨J, ∅⟩ ∅ = J := by simp [Update.apply]
  show [] ∈ eval (Update.apply ⟨J, ∅⟩ ∅) (queryOf φ)
  rw [happ, mem_eval_queryOf]
  refine ⟨tup Fin.val φ.varBound v0, ?_, [0], (hrange 0).2 ⟨0, rfl⟩⟩
  rw [(T_spec Fin.val_injective hJ hrange φ le_rfl).2]
  exact (RawFormula.realize_congr_rel φ v0 fun r as hr => rel_factsOf hr).2 hφ

theorem finSat_of_isYes {φ : RawFormula} (h : IsYes (instOf φ)) : φ.FinSat := by
  obtain ⟨-, -, -, U, ⟨hins, -⟩, hmem⟩ := h
  set A := φ.atoms
  set J := U.apply ∅
  have hJ : IsDatabase (schemaOf A) J := by
    intro f hf
    simp only [J, Update.apply, Finset.empty_union, Finset.mem_sdiff] at hf
    exact (hins f hf.1).1
  obtain ⟨a, ha, b, hb⟩ := mem_eval_queryOf.1 hmem
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (hJ _ hb).2
  let M := {c : ℕ // (0, [c]) ∈ J}
  have hfin : Finite M :=
    Finite.of_injective (fun m : M => (⟨(0, [m.1]), m.2⟩ : {f // f ∈ J})) fun x y hxy => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at hxy
      exact Subtype.ext hxy
  have hne : Nonempty M := ⟨⟨c, hb⟩⟩
  have hrange : ∀ c, (0, [c]) ∈ J ↔ ∃ m : M, m.val = c :=
    fun c => ⟨fun h => ⟨⟨c, h⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩
  have hspec := T_spec Subtype.val_injective hJ hrange φ le_rfl
  obtain ⟨v, rfl⟩ := exists_tup_of_inDom hrange (hspec.1 a ha)
  exact ⟨M, hfin, hne, interpOf Subtype.val A J, v, (hspec.2 v).1 ha⟩

theorem finSat_iff_isYes (φ : RawFormula) : φ.FinSat ↔ IsYes (instOf φ) :=
  ⟨isYes_of_finSat, finSat_of_isYes⟩

end Proof
