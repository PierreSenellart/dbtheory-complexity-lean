import Proof.Red.Char

/-!
# Reading a structure as a concrete instance

For a finite structure satisfying the guard, an injective naming `ν` of its elements by
natural numbers gives a concrete instance `Proof.Red.instOf ν` read from the structure
(`Spec.Reads`), so that the semantics of the structure is `Problem.IsYes` of that instance.
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [Finite A] [Nonempty A] (ν : A → ℕ)

/-- The facts of the database, read through `ν`. -/
def dbSet : Set Fact :=
  {f | ∃ (P : Pred) (h : Spec.IsEdb q P) (c : Fin P.arity → A),
    RelMap (L := Spec.L q) (Spec.Sym.db P h) c ∧ f = ⟨P, List.ofFn (ν ∘ c)⟩}

/-- The pairs of the bag, read through `ν`. -/
def bagSet : Set (Fact × ℕ) :=
  {p | ∃ (P : Pred) (h : Spec.IsEdb q P) (e : A) (c : Fin P.arity → A),
    RelMap (L := Spec.L q) (Spec.Sym.bag P h) (Fin.cons e c : Fin _ → A) ∧
      p.1 = ⟨P, List.ofFn (ν ∘ c)⟩ ∧ p.2 = Spec.mult q e}

theorem dbSet_sub : dbSet (q := q) ν ⊆
    ⋃ P ∈ (edbL q).toFinset, Set.range (fun c : Fin P.arity → A => (⟨P, List.ofFn (ν ∘ c)⟩ : Fact)) := by
  rintro f ⟨P, h, c, -, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_range, List.mem_toFinset]
  exact ⟨P, mem_edbL.mpr h, c, rfl⟩

theorem dbSet_finite : (dbSet (q := q) ν).Finite := by
  refine Set.Finite.subset ?_ (dbSet_sub ν)
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun P _ => Set.finite_range _

theorem bagSet_finite : (bagSet (q := q) ν).Finite := by
  have hsub : bagSet (q := q) ν ⊆ ⋃ P ∈ (edbL q).toFinset,
      Set.range (fun ec : A × (Fin P.arity → A) =>
        ((⟨P, List.ofFn (ν ∘ ec.2)⟩ : Fact), Spec.mult q ec.1)) := by
    rintro ⟨β, k⟩ ⟨P, h, e, c, -, h1, h2⟩
    simp only at h1 h2
    simp only [Set.mem_iUnion, Set.mem_range, List.mem_toFinset]
    exact ⟨P, mem_edbL.mpr h, (e, c), by rw [h1, h2]⟩
  exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun P _ =>
    Set.finite_range _) hsub

open Classical in
/-- The ans tuple, if there is a unique one. -/
noncomputable def ansTup : Fin q.query.ans.arity → A :=
  fun s => if h : ∃ t : Fin q.query.ans.arity → A, RelMap (L := Spec.L q) Spec.Sym.ans t ∧
      ∀ t', RelMap (L := Spec.L q) Spec.Sym.ans t' → t' = t then h.choose s
    else Classical.arbitrary _

/-- The concrete instance read from the structure. -/
noncomputable def instOf : Instance where
  db := (dbSet_finite (q := q) ν).toFinset.toList
  tuple := List.ofFn (ν ∘ ansTup (q := q) (A := A))
  bag := (bagSet_finite (q := q) ν).toFinset.toList

theorem mem_instOf_db {f : Fact} : f ∈ (instOf (q := q) ν).db ↔ f ∈ dbSet (q := q) ν := by
  simp [instOf]

theorem mem_instOf_bag {p : Fact × ℕ} : p ∈ (instOf (q := q) ν).bag ↔ p ∈ bagSet (q := q) ν := by
  simp [instOf]

theorem ofFn_inj_of_inj (hν : Function.Injective ν) {n : ℕ} {x y : Fin n → A}
    (h : List.ofFn (ν ∘ x) = List.ofFn (ν ∘ y)) : x = y := by
  have := List.ofFn_injective h
  funext i
  exact hν (congrFun this i)

theorem ansTup_spec (hg : ∃ t : Fin q.query.ans.arity → A, RelMap (L := Spec.L q) Spec.Sym.ans t ∧
      ∀ t', RelMap (L := Spec.L q) Spec.Sym.ans t' → t' = t) :
    RelMap (L := Spec.L q) Spec.Sym.ans (ansTup (q := q) (A := A)) ∧
      ∀ t', RelMap (L := Spec.L q) Spec.Sym.ans t' → t' = ansTup (q := q) (A := A) := by
  have : ansTup (q := q) (A := A) = hg.choose := by
    funext s; simp [ansTup, hg]
  rw [this]
  exact hg.choose_spec

theorem reads_instOf (hν : Function.Injective ν)
    (hg : ∃ t : Fin q.query.ans.arity → A, RelMap (L := Spec.L q) Spec.Sym.ans t ∧
      ∀ t', RelMap (L := Spec.L q) Spec.Sym.ans t' → t' = t) :
    Spec.Reads q A ν (instOf (q := q) ν) := by
  obtain ⟨hans, huniq⟩ := ansTup_spec hg
  refine ⟨fun f => ?_, fun x => ?_, fun β k => ?_⟩
  · rw [mem_instOf_db]; rfl
  · constructor
    · intro hx
      rw [huniq x hx]; rfl
    · intro hx
      have : x = ansTup := (ofFn_inj_of_inj ν hν hx).symm
      rw [this]; exact hans
  · rw [mem_instOf_bag]
    constructor
    · rintro ⟨P, h, e, c, hb, h1, h2⟩
      exact ⟨P, h, e, c, hb, h1, h2⟩
    · rintro ⟨P, h, e, c, hb, h1, h2⟩
      exact ⟨P, h, e, c, hb, h1, h2⟩

end Proof.Red
