import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Encoding

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of positive CNF games: variables (the players), a marked
player, clauses, and the occurrences of variables in clauses. -/
fo_language L with cg where
  /-- `var x`: the element `x` is a variable `X_j`, i.e. a player. -/
  var : 1
  /-- `player x`: the element `x` is the player whose Shapley value is asked for. -/
  player : 1
  /-- `clause c`: the element `c` is a clause of the formula. -/
  clause : 1
  /-- `occ c x`: the variable `x` occurs (positively) in the clause `c`. -/
  occ : 2

section Predicates

variable {A : Type} [Spec.L.Structure A]

/-- `x` is a variable. -/
def IsVar (x : A) : Prop := RelMap cgVar ![x]

/-- `x` is the marked player. -/
def IsPlayer (x : A) : Prop := RelMap cgPlayer ![x]

/-- `c` is a clause. -/
def IsClause (c : A) : Prop := RelMap cgClause ![c]

/-- The variable `x` occurs in the clause `c`. -/
def Occ (c x : A) : Prop := RelMap cgOcc ![c, x]

end Predicates

/-! ### The scaled Shapley sum of a game -/

/-- The scaled Shapley sum of a game whose players are `V`, for the player set
`P` (a singleton `{p}` in a well-formed game), with valuation `ν`:
`∑_{C ⊆ V \ P} |C|! (|V| - |C| - 1)! · (ν(C ∪ P) - ν(C))`. -/
def shapleySum {α : Type*} [DecidableEq α] (V P : Finset α) (ν : Finset α → ℤ) : ℤ :=
  ∑ C ∈ (V \ P).powerset,
    ((C.card).factorial * (V.card - C.card - 1).factorial : ℕ) * (ν (C ∪ P) - ν C)

/-- The scaled Shapley sum is invariant under renaming the players along a map
that is injective on them. -/
theorem shapleySum_image {α β : Type*} [DecidableEq α] [DecidableEq β] (V P : Finset α)
    (ν : Finset α → ℤ) (ν' : Finset β → ℤ) (f : α → β) (hf : Set.InjOn f ↑(V ∪ P))
    (hν : ∀ C ⊆ V ∪ P, ν' (C.image f) = ν C) :
    shapleySum (V.image f) (P.image f) ν' = shapleySum V P ν := by
  unfold shapleySum
  symm
  have hsub : ∀ C ∈ (V \ P).powerset, C ⊆ V ∪ P := fun C hC =>
    (Finset.mem_powerset.mp hC).trans (Finset.sdiff_subset.trans Finset.subset_union_left)
  refine Finset.sum_bij (fun C _ => C.image f) ?_ ?_ ?_ ?_
  · intro C hC
    have hC' := Finset.mem_powerset.mp hC
    rw [Finset.mem_powerset]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' := Finset.mem_sdiff.mp (hC' hx)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f hx'.1, ?_⟩
    intro hmem
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
    have : z = x := hf (by simp [hz]) (by simp [hx'.1]) hzx
    exact hx'.2 (this ▸ hz)
  · intro C₁ h₁ C₂ h₂ h
    have h₁' := hsub C₁ h₁
    have h₂' := hsub C₂ h₂
    ext x
    constructor
    · intro hx
      have : f x ∈ C₂.image f := h ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      have : y = x := hf (by simpa using h₂' hy) (by simpa using h₁' hx) hyx
      exact this ▸ hy
    · intro hx
      have : f x ∈ C₁.image f := h ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      have : y = x := hf (by simpa using h₁' hy) (by simpa using h₂' hx) hyx
      exact this ▸ hy
  · intro D hD
    refine ⟨(V \ P).filter (fun x => f x ∈ D),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      have hy' := Finset.mem_sdiff.mp (Finset.mem_powerset.mp hD hy)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'.1
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hx, fun hxP => hy'.2 (Finset.mem_image_of_mem f hxP)⟩, hy⟩, rfl⟩
  · intro C hC
    have hCU := hsub C hC
    have hCV : C ⊆ V := (Finset.mem_powerset.mp hC).trans Finset.sdiff_subset
    rw [Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr hCU)),
      Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr Finset.subset_union_left)),
      ← Finset.image_union,
      hν C hCU, hν (C ∪ P) (Finset.union_subset_union hCV le_rfl)]

/-! ### The counting problem on structures -/

open Classical in
/-- The valuation `ν_CNF` read off a structure: a set `C` of elements gets `1` when
every clause has an occurring variable in `C`, and `0` otherwise. -/
noncomputable def structNu {A : Type} [Spec.L.Structure A] (C : Finset A) : ℤ :=
  if ∀ c : A, IsClause c → ∃ x ∈ C, Occ c x then 1 else 0

/-- The variables of a finite structure, as a finite set. -/
noncomputable def varSet {A : Type} [Spec.L.Structure A] (h : Finite A) : Finset A :=
  (@Set.toFinite A {x | IsVar x} (@Subtype.finite A h _)).toFinset

/-- The marked players of a finite structure, as a finite set. -/
noncomputable def playerSet {A : Type} [Spec.L.Structure A] (h : Finite A) : Finset A :=
  (@Set.toFinite A {x | IsPlayer x} (@Subtype.finite A h _)).toFinset

/-- Membership in `varSet`. -/
@[simp]
theorem mem_varSet {A : Type} [Spec.L.Structure A] (h : Finite A) (x : A) :
    x ∈ varSet h ↔ IsVar x := by
  simp [varSet]

/-- Membership in `playerSet`. -/
@[simp]
theorem mem_playerSet {A : Type} [Spec.L.Structure A] (h : Finite A) (x : A) :
    x ∈ playerSet h ↔ IsPlayer x := by
  simp [playerSet]

/-- The count of a structure: on a finite structure, the scaled Shapley sum of the
game whose players are its variables, for its marked players, with valuation
`structNu` (as a natural number); `0` on an infinite structure. -/
noncomputable def count (A : Type) [Spec.L.Structure A] : ℕ :=
  open Classical in
  if h : Finite A then (shapleySum (varSet h) (playerSet h) structNu).toNat else 0

/-- `count` does not distinguish isomorphic structures. -/
theorem count_iso {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (e : A ≃[Spec.L] B) :
    count A = count B := by
  have hrel : ∀ {n} (R : Spec.L.Relations n) (x : Fin n → A),
      RelMap R (e ∘ x) ↔ RelMap R x := fun R x => e.map_rel R x
  have h1 : ∀ x : A, (e ∘ ![x]) = ![e x] := fun x => by
    ext i; fin_cases i; rfl
  have h2 : ∀ x y : A, (e ∘ ![x, y]) = ![e x, e y] := fun x y => by
    ext i; fin_cases i <;> rfl
  have hV : ∀ x, IsVar (e x) ↔ IsVar x := fun x => by
    unfold IsVar; rw [← h1]; exact hrel _ _
  have hP : ∀ x, IsPlayer (e x) ↔ IsPlayer x := fun x => by
    unfold IsPlayer; rw [← h1]; exact hrel _ _
  have hC : ∀ x, IsClause (e x) ↔ IsClause x := fun x => by
    unfold IsClause; rw [← h1]; exact hrel _ _
  have hO : ∀ x y, Occ (e x) (e y) ↔ Occ x y := fun x y => by
    unfold Occ; rw [← h2]; exact hrel _ _
  unfold count
  by_cases hA : Finite A
  · have hB : Finite B := Finite.of_equiv A e.toEquiv
    rw [dite_eq_left hA, dite_eq_left hB]
    classical
    have eV : varSet hB = (varSet hA).image e := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      simp [hV, e.injective.eq_iff]
    have eP : playerSet hB = (playerSet hA).image e := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      simp [hP, e.injective.eq_iff]
    have hν : ∀ C : Finset A, structNu (C.image e) = structNu C := by
      intro C
      unfold structNu
      congr 1
      apply propext
      constructor
      · intro h c hc
        obtain ⟨y, hy, hcy⟩ := h (e c) ((hC c).mpr hc)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, hx, (hO c x).mp hcy⟩
      · intro h c' hc'
        obtain ⟨c, rfl⟩ := e.surjective c'
        obtain ⟨x, hx, hcx⟩ := h c ((hC c).mp hc')
        exact ⟨e x, Finset.mem_image_of_mem e hx, (hO c x).mpr hcx⟩
    rw [eV, eP, shapleySum_image (varSet hA) (playerSet hA) structNu structNu e
      e.injective.injOn (fun C _ => hν C)]
  · have hB : ¬Finite B := fun hB => hA (Finite.of_equiv B e.symm.toEquiv)
    rw [dite_eq_right hA, dite_eq_right hB]

/-- **The problem on structures**: `count`, the scaled Shapley value of the marked
player in the positive CNF game of a structure. -/
noncomputable def problem : CountingProblem Spec.L where
  Count A _ := count A
  iso_invariant e := count_iso e


/-- **The count of a structure is the concrete count of an instance** whose
players `[m]` are the images of the variables of the structure under a map `f`
that is injective on them, whose player is the image of the unique marked
player (a variable), and whose valuation agrees with the one of the structure
on every set of variables. -/
theorem count_eq_of_transfer {A : Type} [Spec.L.Structure A] [Finite A] (I : Problem.Instance)
    (hI : Problem.WellFormed I) (f : A → ℕ) (p : A)
    (hPl : ∀ x, IsPlayer x ↔ x = p) (hp : IsVar p)
    (hf : ∀ x y, IsVar x → IsVar y → f x = f y → x = y)
    (himg : ∀ n, n ∈ Problem.players I ↔ ∃ x, IsVar x ∧ f x = n) (hfp : f p = I.player)
    (hν : ∀ C : Finset A, (∀ x ∈ C, IsVar x) →
      (Problem.Models I (C.image f) ↔ ∀ c, IsClause c → ∃ x ∈ C, Occ c x)) :
    count A = Problem.count I := by
  classical
  have hA : Finite A := inferInstance
  unfold count Problem.count
  rw [dite_eq_left hA, ite_eq_left hI]
  congr 1
  have hVP : varSet hA ∪ playerSet hA = varSet hA := by
    apply Finset.union_eq_left.mpr
    intro x hx
    rw [mem_playerSet, hPl] at hx
    rw [mem_varSet, hx]
    exact hp
  have eV : (varSet hA).image f = Problem.players I := by
    ext n; rw [himg]; simp
  have eP : (playerSet hA).image f = {I.player} := by
    ext n; simp [hPl, hfp, eq_comm]
  have key := shapleySum_image (varSet hA) (playerSet hA) structNu (Problem.nu I) f ?_ ?_
  · rw [eV, eP] at key
    rw [← key]
    unfold shapleySum Problem.scaledShapley
    have hcard : (Problem.players I).card = I.numVars := by simp [Problem.players]
    rw [hcard, Finset.sdiff_singleton_eq_erase]
    simp only [Finset.union_singleton]
  · rw [hVP]
    intro x hx y hy hxy
    exact hf x y (by simpa using hx) (by simpa using hy) hxy
  · intro C hC
    rw [hVP] at hC
    unfold Problem.nu structNu
    have h' := hν C (fun x hx => by simpa using hC hx)
    by_cases h : ∀ c, IsClause c → ∃ x ∈ C, Occ c x
    · rw [ite_eq_left (h'.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt h'.mp h), ite_eq_right h]

/-! ### Well-formedness -/

/-- **Well-formedness**: no element is both a variable and a clause; occurrences
relate a clause to a variable; and exactly one element is marked as the player,
and it is a variable. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ x, ¬ (cgVar(x) ∧ cgClause(x))) ∧ (∀ c x, cgOcc(c, x) → cgClause(c) ∧ cgVar(x)) ∧
    (∃ p, (cgPlayer(p) ∧ cgVar(p)) ∧ ∀ y, cgPlayer(y) → y ≐ p)

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-- The meaning of `wfSentence`. -/
theorem realize_wfSentence {A : Type} [Spec.L.Structure A] :
    A ⊨ wfSentence ↔ (∀ x : A, ¬(IsVar x ∧ IsClause x)) ∧
      (∀ c x : A, Occ c x → IsClause c ∧ IsVar x) ∧
      ∃ p : A, (IsPlayer p ∧ IsVar p) ∧ ∀ y : A, IsPlayer y → y = p := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_not, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    IsVar, IsPlayer, IsClause, Occ]
  exact ⟨fun ⟨h1, h2, i, hi, h3⟩ => ⟨fun x => h1 (fun _ => x), fun c x => h2 ![c, x],
      i 0, hi, fun y hy => h3 (fun _ => y) hy⟩,
    fun ⟨h1, h2, p, hp, h3⟩ => ⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1),
      fun _ => p, hp, fun j hj => h3 (j 0) hj⟩⟩


/-! ### The encoding -/

/-- The number of padding elements of an encoded instance: one per bit of the
player index, and, for each occurrence of a variable in a clause, one per bit of
its index plus one. -/
def padCount (I : Problem.Instance) : ℕ :=
  Nat.size I.player + (I.clauses.map (fun D => (D.map (fun j => Nat.size j + 1)).sum)).sum

/-- The universe of an encoded instance: the variables `X₁, …, X_m` (`Sum.inl v` is
`X_{v+1}`), the clauses (`Sum.inr (Sum.inl k)` is the clause of position `k` in the
list), and the padding elements. -/
abbrev Univ (I : Problem.Instance) : Type :=
  Fin I.numVars ⊕ Fin I.clauses.length ⊕ Fin (padCount I)

/-- The relations of an encoded instance: the variables, the variable `X_p` of the
player `p` (when `1 ≤ p ≤ m`), the clauses; `occ` relates the clause `D` to the
variable `X_j` when `j ∈ D`, and to every padding element when `D` contains an
index outside `[m]`. -/
def encRel (I : Problem.Instance) : ∀ {n}, Spec.L.Relations n → (Fin n → Univ I) → Bool
  | _, .var, x => match x 0 with
      | .inl _ => true
      | .inr _ => false
  | _, .player, x => match x 0 with
      | .inl v => decide (v.val + 1 = I.player)
      | .inr _ => false
  | _, .clause, x => match x 0 with
      | .inr (.inl _) => true
      | _ => false
  | _, .occ, x => match x 0, x 1 with
      | .inr (.inl k), .inl v => decide (v.val + 1 ∈ I.clauses[k.val])
      | .inr (.inl k), .inr (.inr _) =>
          decide (∃ j ∈ I.clauses[k.val], ¬(1 ≤ j ∧ j ≤ I.numVars))
      | _, _ => false

private theorem sum_map_one_add {α : Type} (l : List α) (g : α → ℕ) :
    (l.map (fun D => 1 + g D)).sum = l.length + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- The size of an instance splits into its variables, its clauses, and the
padding elements. -/
theorem size_eq (I : Problem.Instance) :
    Problem.size I = I.numVars + I.clauses.length + padCount I := by
  unfold Problem.size padCount
  rw [sum_map_one_add]
  omega

/-- An encoded instance has exactly `Problem.size I` elements. -/
theorem card_univ (I : Problem.Instance) : Nat.card (Univ I) = Problem.size I := by
  rw [size_eq, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- **The encoding of a positive CNF game instance.** The universe has exactly
`Problem.size I` elements. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := encRel
  card_le := Encoding.linear_bound (c := 1) fun I => by rw [card_univ]; omega
  le_card := Encoding.linear_bound (c := 1) fun I => by rw [card_univ]; omega

/-- The size of the encoding is the size of `Problem`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

section Encoded

variable {I : Problem.Instance}

/-- The variables of an encoded instance are the elements `Sum.inl v`. -/
theorem enc_var (x : encoding.Univ I) : IsVar x ↔ ∃ v, x = Sum.inl v := by
  rcases x with v | k | z <;> simp only [IsVar, Encoding.relMap_iff] <;> simp [encoding, encRel]

/-- The marked player of an encoded instance is the variable `X_p`. -/
theorem enc_player (x : encoding.Univ I) :
    IsPlayer x ↔ ∃ v : Fin I.numVars, x = Sum.inl v ∧ v.val + 1 = I.player := by
  rcases x with v | k | z <;> simp only [IsPlayer, Encoding.relMap_iff] <;> simp [encoding, encRel]

/-- The clauses of an encoded instance are the elements `Sum.inr (Sum.inl k)`. -/
theorem enc_clause (x : encoding.Univ I) : IsClause x ↔ ∃ k, x = Sum.inr (Sum.inl k) := by
  rcases x with v | k | z <;> simp only [IsClause, Encoding.relMap_iff] <;> simp [encoding, encRel]

/-- `occ` between a clause and a variable of an encoded instance. -/
theorem enc_occ_var (k : Fin I.clauses.length) (v : Fin I.numVars) :
    Occ (A := encoding.Univ I) (Sum.inr (Sum.inl k)) (Sum.inl v) ↔ v.val + 1 ∈ I.clauses[k.val] := by
  simp only [Occ, Encoding.relMap_iff]
  simp [encoding, encRel]

/-- `occ` between a clause and a padding element of an encoded instance. -/
theorem enc_occ_pad (k : Fin I.clauses.length) (z : Fin (padCount I)) :
    Occ (A := encoding.Univ I) (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr z)) ↔
      ∃ j ∈ I.clauses[k.val], ¬(1 ≤ j ∧ j ≤ I.numVars) := by
  simp only [Occ, Encoding.relMap_iff]
  simp [encoding, encRel]

/-- `occ` relates a clause to a variable or to a padding element. -/
theorem enc_occ_typed (c x : encoding.Univ I) (h : Occ c x) :
    ∃ k, c = Sum.inr (Sum.inl k) ∧
      ((∃ v, x = Sum.inl v) ∨ ∃ z, x = Sum.inr (Sum.inr z)) := by
  rcases c with v | k | z
  · simp only [Occ, Encoding.relMap_iff] at h
    simp [encoding, encRel] at h
  · rcases x with v | k' | z
    · exact ⟨k, rfl, Or.inl ⟨v, rfl⟩⟩
    · simp only [Occ, Encoding.relMap_iff] at h
      simp [encoding, encRel] at h
    · exact ⟨k, rfl, Or.inr ⟨z, rfl⟩⟩
  · simp only [Occ, Encoding.relMap_iff] at h
    simp [encoding, encRel] at h

/-- The index of the variable an element of an encoded instance stands for (`0` for
the other elements). -/
def encIndex (x : Univ I) : ℕ := Sum.elim (fun v => v.val + 1) (fun _ => 0) x

private theorem padCount_pos {D : List ℕ} {j : ℕ} (hD : D ∈ I.clauses) (hj : j ∈ D) :
    0 < padCount I := by
  unfold padCount
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun j => Nat.size j + 1) hj)
  have h2 := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun D : List ℕ => (D.map (fun j => Nat.size j + 1)).sum) hD)
  omega

end Encoded

/-- **Faithfulness**: on every instance, the restricted problem on the encoded
structure returns the concrete count. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) := by
  intro I
  by_cases hI : Problem.WellFormed I
  · obtain ⟨hpl, hcl⟩ := hI
    have hpl' := Finset.mem_Icc.mp hpl
    let p : encoding.Univ I := Sum.inl ⟨I.player - 1, by unfold Problem.players at hpl; omega⟩
    have hPl : ∀ x : encoding.Univ I, IsPlayer x ↔ x = p := by
      intro x
      rw [enc_player]
      constructor
      · rintro ⟨v, rfl, hv⟩
        apply congrArg Sum.inl
        ext
        simp only
        omega
      · rintro rfl
        exact ⟨_, rfl, by simp only; omega⟩
    have hwf : encoding.Univ I ⊨ wfSentence := by
      rw [realize_wfSentence]
      refine ⟨?_, ?_, p, ⟨(hPl p).mpr rfl, (enc_var p).mpr ⟨_, rfl⟩⟩, fun y hy => (hPl y).mp hy⟩
      · rintro x ⟨hv, hc⟩
        obtain ⟨v, rfl⟩ := (enc_var _).mp hv
        obtain ⟨k, hk⟩ := (enc_clause _).mp hc
        cases hk
      · intro c x hcx
        obtain ⟨k, rfl, hx | ⟨z, rfl⟩⟩ := enc_occ_typed c x hcx
        · exact ⟨(enc_clause _).mpr ⟨k, rfl⟩, (enc_var _).mpr hx⟩
        · exfalso
          obtain ⟨j, hj, hjn⟩ := (enc_occ_pad k z).mp hcx
          have := Finset.mem_Icc.mp (hcl _ (List.getElem_mem _) j hj)
          exact hjn this
    rw [CountingProblem.restrict_of_realize _ _ _ hwf]
    symm
    refine count_eq_of_transfer I ⟨hpl, hcl⟩ encIndex p hPl ((enc_var p).mpr ⟨_, rfl⟩) ?_ ?_ ?_ ?_
    · intro x y hx hy hxy
      obtain ⟨v, rfl⟩ := (enc_var x).mp hx
      obtain ⟨w, rfl⟩ := (enc_var y).mp hy
      simp only [encIndex, Sum.elim_inl, Nat.add_right_cancel_iff] at hxy
      rw [Fin.ext hxy]
    · intro n
      rw [Problem.players, Finset.mem_Icc]
      constructor
      · intro hn
        refine ⟨Sum.inl ⟨n - 1, by omega⟩, (enc_var _).mpr ⟨_, rfl⟩, ?_⟩
        simp only [encIndex, Sum.elim_inl]
        omega
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨v, rfl⟩ := (enc_var x).mp hx
        simp only [encIndex, Sum.elim_inl]
        omega
    · simp only [p, encIndex, Sum.elim_inl]
      omega
    · intro C hC
      unfold Problem.Models
      constructor
      · intro h c hc
        obtain ⟨k, rfl⟩ := (enc_clause c).mp hc
        obtain ⟨j, hj, hjC⟩ := h _ (List.getElem_mem k.isLt)
        obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hjC
        obtain ⟨v, rfl⟩ := (enc_var x).mp (hC x hxC)
        exact ⟨_, hxC, (enc_occ_var k v).mpr hj⟩
      · intro h D hD
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
        obtain ⟨x, hxC, hocc⟩ := h (Sum.inr (Sum.inl ⟨k, hk⟩)) ((enc_clause _).mpr ⟨_, rfl⟩)
        obtain ⟨v, rfl⟩ := (enc_var x).mp (hC x hxC)
        exact ⟨_, (enc_occ_var ⟨k, hk⟩ v).mp hocc, Finset.mem_image_of_mem _ hxC⟩
  · have hwf : ¬ encoding.Univ I ⊨ wfSentence := by
      intro hw
      obtain ⟨-, htyp, p, ⟨hpP, -⟩, -⟩ := realize_wfSentence.mp hw
      obtain ⟨v, rfl, hv⟩ := (enc_player p).mp hpP
      refine hI ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun D hD j hj => ?_⟩
      by_contra hjn
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
      let z : Fin (padCount I) := ⟨0, padCount_pos hD hj⟩
      have hocc : Occ (A := encoding.Univ I) (Sum.inr (Sum.inl ⟨k, hk⟩)) (Sum.inr (Sum.inr z)) :=
        (enc_occ_pad ⟨k, hk⟩ z).mpr ⟨j, hj, fun h => hjn (Finset.mem_Icc.mpr h)⟩
      obtain ⟨w, hw⟩ := (enc_var _).mp (htyp _ _ hocc).2
      cases hw
    rw [CountingProblem.restrict_of_not_realize _ _ _ hwf]
    unfold Problem.count
    rw [ite_eq_right hI]


/-! ### The decoding -/

section Decoding

variable (S : FinPresentation Spec.L)

/-- The variables of a presented structure, in increasing order. -/
def decVars : List (Fin S.card) :=
  (List.finRange S.card).filter (fun a => S.relBool cgVar ![a])

/-- The index of the variable an element stands for: its position among the
variables, plus one. -/
def decIndex (a : Fin S.card) : ℕ := (decVars S).idxOf a + 1

/-- The instance read off a presented structure with player element `p`: one
variable per variable element, one clause per clause element (in increasing
order), listing the indices of the variables occurring in it, and the index of
`p` as the player. -/
def decInstance (p : Fin S.card) : Problem.Instance where
  numVars := (decVars S).length
  clauses := ((List.finRange S.card).filter (fun c => S.relBool cgClause ![c])).map
    (fun c => ((decVars S).filter (fun x => S.relBool cgOcc ![c, x])).map (decIndex S))
  player := decIndex S p

/-- **The decoder**: when exactly one element is marked as the player and it is a
variable, the instance `decInstance`; `none` otherwise. -/
def decode : Option Problem.Instance :=
  match (List.finRange S.card).find? (fun a => S.relBool cgPlayer ![a]) with
  | none => none
  | some p =>
    if S.relBool cgVar ![p] &&
        (List.finRange S.card).all (fun y => !S.relBool cgPlayer ![y] || y == p) then
      some (decInstance S p)
    else none

variable {S}

/-- Membership in `decVars`. -/
theorem mem_decVars (a : Fin S.card) : a ∈ decVars S ↔ IsVar a := by
  simp [decVars, IsVar, FinPresentation.relMap_iff]

/-- `decVars` has no duplicates. -/
theorem decVars_nodup : (decVars S).Nodup :=
  (List.nodup_finRange _).filter _

/-- What the decoder returns, when it returns an instance. -/
theorem decode_eq_some {i : Problem.Instance} (h : i ∈ decode S) :
    ∃ p, IsPlayer p ∧ IsVar p ∧ (∀ y, IsPlayer y → y = p) ∧ i = decInstance S p := by
  unfold decode at h
  rcases hfind : (List.finRange S.card).find? (fun a => S.relBool cgPlayer ![a]) with _ | p
  · rw [hfind] at h
    cases h
  · rw [hfind] at h
    simp only at h
    split_ifs at h with hc
    · obtain ⟨hv, hall⟩ := Bool.and_eq_true_iff.mp hc
      refine ⟨p, List.find?_some (p := fun a => S.relBool cgPlayer ![a]) hfind, hv, fun y hy => ?_, (Option.mem_some_iff.mp h).symm⟩
      have := List.all_eq_true.mp hall y (List.mem_finRange y)
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      rcases this with h' | h'
      · exact absurd hy (by simp [IsPlayer, FinPresentation.relMap_iff, h'])
      · exact h'
    · cases h

/-- A decoded instance has the count of the presented structure. -/
theorem decode_sound (i : Problem.Instance) (h : i ∈ decode S) :
    Problem.count i = problem (Fin S.card) := by
  obtain ⟨p, hpP, hpV, huniq, rfl⟩ := decode_eq_some h
  have hlt : ∀ x, IsVar x → (decVars S).idxOf x < (decVars S).length := fun x hx =>
    List.idxOf_lt_length_iff.mpr ((mem_decVars x).mpr hx)
  have hrange : ∀ x, IsVar x → decIndex S x ∈ Problem.players (decInstance S p) := by
    intro x hx
    have := hlt x hx
    simp only [Problem.players, decInstance, decIndex, Finset.mem_Icc]
    omega
  have hf : ∀ x y, IsVar x → IsVar y → decIndex S x = decIndex S y → x = y := by
    intro x y hx _ hxy
    simp only [decIndex, Nat.add_right_cancel_iff] at hxy
    exact (List.idxOf_inj ((mem_decVars x).mpr hx)).mp hxy
  have hcl : ∀ D ∈ (decInstance S p).clauses, ∀ j ∈ D,
      j ∈ Problem.players (decInstance S p) := by
    intro D hD j hj
    simp only [decInstance, List.mem_map] at hD
    obtain ⟨c, -, rfl⟩ := hD
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    exact hrange x ((mem_decVars x).mp (List.mem_filter.mp hx).1)
  refine (count_eq_of_transfer (decInstance S p) ⟨hrange p hpV, hcl⟩ (decIndex S) p
    (fun x => ⟨huniq x, fun hx => hx ▸ hpP⟩) hpV hf ?_ rfl ?_).symm
  · intro n
    constructor
    · intro hn
      simp only [Problem.players, decInstance, Finset.mem_Icc] at hn
      have hk : n - 1 < (decVars S).length := by omega
      refine ⟨(decVars S)[n - 1], (mem_decVars _).mp (List.getElem_mem hk), ?_⟩
      simp only [decIndex, decVars_nodup.idxOf_getElem]
      omega
    · rintro ⟨x, hx, rfl⟩
      exact hrange x hx
  · intro C hC
    unfold Problem.Models
    simp only [decInstance, List.forall_mem_map, List.mem_filter, List.mem_finRange,
      true_and]
    constructor
    · intro h c hc
      obtain ⟨j, hj, hjC⟩ := h c (by simpa [IsClause, FinPresentation.relMap_iff] using hc)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      obtain ⟨hxv, hocc⟩ := List.mem_filter.mp hx
      obtain ⟨y, hyC, hyx⟩ := Finset.mem_image.mp hjC
      have := hf y x (hC y hyC) ((mem_decVars x).mp hxv) hyx
      subst this
      exact ⟨y, hyC, by simpa [Occ, FinPresentation.relMap_iff] using hocc⟩
    · intro h c hc
      obtain ⟨x, hxC, hocc⟩ := h c (by simpa [IsClause, FinPresentation.relMap_iff] using hc)
      refine ⟨decIndex S x, List.mem_map.mpr ⟨x, List.mem_filter.mpr
        ⟨(mem_decVars x).mpr (hC x hxC), ?_⟩, rfl⟩, Finset.mem_image_of_mem _ hxC⟩
      simpa [Occ, FinPresentation.relMap_iff] using hocc

/-- The decoder returns an instance on every well-formed presentation. -/
theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  obtain ⟨-, -, p, ⟨hpP, hpV⟩, huniq⟩ := realize_wfSentence.mp hW
  unfold decode
  rcases hfind : (List.finRange S.card).find? (fun a => S.relBool cgPlayer ![a]) with _ | q
  · exact absurd hpP (by
      simpa [IsPlayer, FinPresentation.relMap_iff] using
        List.find?_eq_none.mp hfind p (List.mem_finRange p))
  · have hq : q = p := huniq q (List.find?_some (p := fun a => S.relBool cgPlayer ![a]) hfind)
    subst hq
    have hc : (S.relBool cgVar ![q] &&
        (List.finRange S.card).all (fun y => !S.relBool cgPlayer ![y] || y == q)) = true := by
      refine Bool.and_eq_true_iff.mpr ⟨hpV, List.all_eq_true.mpr fun y _ => ?_⟩
      by_cases hy : S.relBool cgPlayer ![y] = true
      · simp [huniq y hy]
      · simp [hy]
    simp only [hc, ite_true, Option.isSome_some]

end Decoding

/-- **The decoding of well-formed structures** into instances. -/
def decoding : CountDecoding Spec.L wellFormed Problem.count problem where
  dec := decode
  sound := fun _ => decode_sound
  total := fun _ => decode_total

end Spec

/-- **Lemma 21** (Shapley value computation is `FP^#P`-hard for the positive CNF
game): every `#P` problem reduces, by a one-call reduction, to the computation of
`m! · Shapley(p, ν_CNF)` on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
