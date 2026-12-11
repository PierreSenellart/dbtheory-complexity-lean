import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.Unary

/-!
# `RES_set(L)` for a four-legged language `L`, on finite structures

Statement of Theorem 5.5 of Amarilli, Gatterbauer, Makhija, Monet, "Resilience for Regular
Path Queries: Towards a Complexity Classification" (PODS 2025): if `L` is four-legged then
`RES_set(L)` is NP-hard.

For each value `q : Problem.Param` of the fixed part (an alphabet `Fin n` and a four-legged
language over it), this file gives

* the vocabulary `Spec.L q` of graph databases over `Fin n` with a threshold: one binary
  relation `edge a` per letter `a`, one binary relation `other` for facts whose label is not a
  letter of the alphabet, and one unary relation `marked` whose cardinality is the threshold;
* the decision problem `Spec.problem q` on finite structures of that vocabulary;
* the well-formedness sentence `Spec.wfSentence q` (every structure represents an instance, so
  it is the sentence `⊤`) and the problem `Spec.wellFormed q` it defines;
* the encoding `Spec.encoding q` of concrete instances `Problem.Instance`, its faithfulness
  `Spec.faithful q`, and the computable decoding `Spec.decoding q`;
* the statement `MainStatement`.

See `Spec.NOTES.md` for the encoding and the choices made in it.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## The vocabulary -/

/-- The relation symbols of graph databases over the alphabet `Fin n`, with a threshold. -/
inductive Rel (n : ℕ) : ℕ → Type
  /-- `edge a u v`: the fact `u →a→ v`, for a letter `a` of the alphabet. -/
  | edge (a : Fin n) : Rel n 2
  /-- `other u v`: some fact `u →b→ v` whose label `b` is not a letter of the alphabet. -/
  | other : Rel n 2
  /-- `marked x`: the element `x` belongs to the marked set, whose cardinality is the
  threshold `k`. -/
  | marked : Rel n 1

/-- The relational vocabulary of the instances of `RES_set(L)`, for `L` over the alphabet
`Fin q.alphabetSize`. -/
def L (q : Problem.Param) : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, Rel q.alphabetSize⟩

instance instIsRelational (q : Problem.Param) : (L q).IsRelational :=
  fun _ => (inferInstance : IsEmpty Empty)

/-! ## Walks, the RPQ, and resilience on an abstract edge predicate

A graph database over the alphabet `Fin n` on a type `A` of nodes is given by the predicate
`E u a v`, "the fact `u →a→ v` is present". -/

section Abstract

variable {n : ℕ} {A : Type}

/-- `WalkIn E u w`: there is a walk starting at `u` labeled by the word `w`, made of facts
of `E`. -/
def WalkIn (E : A → Fin n → A → Prop) : A → List (Fin n) → Prop
  | _, [] => True
  | u, a :: w => ∃ v, E u a v ∧ WalkIn E v w

/-- `E` contains a `w`-walk. The empty word labels the empty walk, which always exists (also
on an empty set of nodes). -/
def HasWalkIn (E : A → Fin n → A → Prop) (w : List (Fin n)) : Prop :=
  w = [] ∨ ∃ u, WalkIn E u w

/-- The Boolean RPQ `Q_L` holds on `E`: `E` contains an `L`-walk. -/
def SatisfiesIn (lang : Set (List (Fin n))) (E : A → Fin n → A → Prop) : Prop :=
  ∃ w ∈ lang, HasWalkIn E w

/-- `RES_set(Q_L, E) ≤ k`: some set `C` of facts of `E`, of cardinality at most `k`, is a
contingency set, i.e. the facts of `E` outside `C` contain no `L`-walk. -/
def ResAtMostIn (lang : Set (List (Fin n))) (E : A → Fin n → A → Prop) (k : ℕ) : Prop :=
  ∃ C : Set (A × Fin n × A), (∀ t ∈ C, E t.1 t.2.1 t.2.2) ∧ C.ncard ≤ k ∧
    ¬ SatisfiesIn lang (fun u a v => E u a v ∧ (u, a, v) ∉ C)

end Abstract

/-! ## The decision problem -/

section Problem

variable (q : Problem.Param) {A : Type} [(L q).Structure A]

/-- The fact `u →a→ v`, for a letter `a`. -/
def Edge (u : A) (a : Fin q.alphabetSize) (v : A) : Prop :=
  RelMap (L := L q) (Rel.edge a) ![u, v]

/-- Some fact `u →b→ v` has a label `b` outside the alphabet. -/
def Other (u v : A) : Prop :=
  RelMap (L := L q) Rel.other ![u, v]

/-- Membership in the marked set, whose cardinality is the threshold. -/
def Marked (x : A) : Prop :=
  RelMap (L := L q) Rel.marked ![x]

variable (A)

/-- The yes-instances of `RES_set(L)` on structures: the structure is finite, every fact
has a label in the alphabet (no `other` fact), and `RES_set(Q_L, D) ≤ k`, where `D` is the
set of `edge` facts and `k` the cardinality of the marked set. -/
def Holds : Prop :=
  Finite A ∧ (∀ u v : A, ¬ Other q u v) ∧
    ResAtMostIn q.lang (Edge q (A := A)) {x : A | Marked q x}.ncard

end Problem

/-! ## Isomorphism invariance -/

section Transport

variable {n : ℕ} {A B : Type}

private theorem walkIn_map {E : A → Fin n → A → Prop} {E' : B → Fin n → B → Prop}
    (f : A → B) (h : ∀ u a v, E u a v → E' (f u) a (f v)) :
    ∀ (w : List (Fin n)) (u : A), WalkIn E u w → WalkIn E' (f u) w
  | [], _, _ => trivial
  | a :: w, u, ⟨v, he, hw⟩ => ⟨f v, h u a v he, walkIn_map f h w v hw⟩

private theorem satisfiesIn_map {lang : Set (List (Fin n))} {E : A → Fin n → A → Prop}
    {E' : B → Fin n → B → Prop} (f : A → B) (h : ∀ u a v, E u a v → E' (f u) a (f v))
    (hs : SatisfiesIn lang E) : SatisfiesIn lang E' := by
  obtain ⟨w, hw, hw' | ⟨u, hu⟩⟩ := hs
  · exact ⟨w, hw, Or.inl hw'⟩
  · exact ⟨w, hw, Or.inr ⟨f u, walkIn_map f h w u hu⟩⟩

private theorem resAtMostIn_of_equiv {lang : Set (List (Fin n))} {E : A → Fin n → A → Prop}
    {E' : B → Fin n → B → Prop} (e : A ≃ B) (hE : ∀ u a v, E u a v ↔ E' (e u) a (e v))
    {k : ℕ} (h : ResAtMostIn lang E k) : ResAtMostIn lang E' k := by
  obtain ⟨C, hCE, hCk, hC⟩ := h
  let σ : A × Fin n × A → B × Fin n × B := fun t => (e t.1, t.2.1, e t.2.2)
  have hσ : Function.Injective σ := by
    rintro ⟨u, a, v⟩ ⟨u', a', v'⟩ h
    simp only [σ, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  refine ⟨σ '' C, ?_, (Set.ncard_image_of_injective C hσ).le.trans hCk, fun hs => hC ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hE _ _ _).mp (hCE t ht)
  · refine satisfiesIn_map e.symm (fun x a y hxy => ⟨?_, fun hc => hxy.2 ⟨_, hc, ?_⟩⟩) hs
    · exact (hE _ _ _).mpr (by simpa using hxy.1)
    · simp [σ]

end Transport

private theorem holds_of_equiv (q : Problem.Param) {A B : Type} [(L q).Structure A]
    [(L q).Structure B] (e : A ≃[L q] B) (h : Holds q A) : Holds q B := by
  obtain ⟨hfin, hoth, hres⟩ := h
  refine ⟨e.toEquiv.finite_iff.mp hfin, fun u v huv => hoth (e.symm u) (e.symm v) ?_, ?_⟩
  · refine (relMap_equiv₂ e (Rel.other : (L q).Relations 2) _ _).mpr ?_
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact huv
  · have hk : {x : A | Marked q x}.ncard = {x : B | Marked q x}.ncard :=
      ncard_setOf_equiv e.toEquiv fun x => relMap_equiv₁ e _ x
    rw [← hk]
    exact resAtMostIn_of_equiv e.toEquiv (fun u a v => relMap_equiv₂ e _ u v) hres

/-- `RES_set(L)` as a decision problem on finite structures of the vocabulary `L q`: see
`Spec.Holds`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_of_equiv q e, holds_of_equiv q e.symm⟩

/-! ## Concrete databases and abstract edge predicates -/

section Bridge

variable {n : ℕ} {A : Type}

/-- `x` occurs in some fact of `E`. -/
def Active (E : A → Fin n → A → Prop) (x : A) : Prop :=
  ∃ a y, E x a y ∨ E y a x

private theorem walkFrom_of_walkIn {E : A → Fin n → A → Prop} {φ : A → ℕ}
    {D : Finset Problem.Fact} (h : ∀ u a v, E u a v → (φ u, a.val, φ v) ∈ D) :
    ∀ (w : List (Fin n)) (u : A), WalkIn E u w → Problem.WalkFrom D (φ u) (w.map Fin.val)
  | [], _, _ => trivial
  | a :: w, u, ⟨v, he, hw⟩ => ⟨φ v, h u a v he, walkFrom_of_walkIn h w v hw⟩

private theorem walkIn_of_walkFrom {E : A → Fin n → A → Prop} {φ : A → ℕ}
    {D : Finset Problem.Fact} (h2 : ∀ f ∈ D, ∃ u a v, E u a v ∧ f = (φ u, a.val, φ v))
    (h3 : ∀ x y, Active E x → Active E y → φ x = φ y → x = y) :
    ∀ (w : List (Fin n)) (x : ℕ), w ≠ [] → Problem.WalkFrom D x (w.map Fin.val) →
      ∃ u, φ u = x ∧ Active E u ∧ WalkIn E u w
  | [], _, hne, _ => absurd rfl hne
  | a :: w, x, _, hw => by
    obtain ⟨y, hxy, hw⟩ := hw
    obtain ⟨u, b, v, he, hf⟩ := h2 _ hxy
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, hab, rfl⟩ := hf
    obtain rfl : a = b := Fin.ext hab
    refine ⟨u, rfl, ⟨a, v, Or.inl he⟩, ?_⟩
    cases w with
    | nil => exact ⟨v, he, trivial⟩
    | cons b w' =>
      obtain ⟨v', hv', hact, hw'⟩ :=
        walkIn_of_walkFrom h2 h3 (b :: w') (φ v) (List.cons_ne_nil _ _) hw
      obtain rfl := h3 v' v hact ⟨a, u, Or.inr he⟩ hv'
      exact ⟨v', he, hw'⟩

/-- `RES_set(Q_L, D) ≤ k` for a concrete database `D` agrees with its abstract counterpart
on an edge predicate `E` whose facts are exactly those of `D` through a naming `φ` of nodes
that is injective on the nodes occurring in facts. -/
theorem resilienceAtMost_iff [Finite A] (lang : Set (List (Fin n)))
    (E : A → Fin n → A → Prop) (φ : A → ℕ) (D : Finset Problem.Fact) (k : ℕ)
    (h1 : ∀ u a v, E u a v → (φ u, a.val, φ v) ∈ D)
    (h2 : ∀ f ∈ D, ∃ u a v, E u a v ∧ f = (φ u, a.val, φ v))
    (h3 : ∀ x y, Active E x → Active E y → φ x = φ y → x = y) :
    Problem.ResilienceAtMost lang D k ↔ ResAtMostIn lang E k := by
  classical
  let g : A × Fin n × A → Problem.Fact := fun t => (φ t.1, t.2.1.val, φ t.2.2)
  constructor
  · rintro ⟨D', hD'D, hcard, hsat⟩
    refine ⟨{t | E t.1 t.2.1 t.2.2 ∧ g t ∈ D'}, fun t ht => ht.1, ?_, ?_⟩
    · have hinj : Set.InjOn g {t | E t.1 t.2.1 t.2.2 ∧ g t ∈ D'} := by
        rintro ⟨u, a, v⟩ hu ⟨u', a', v'⟩ hu' heq
        simp only [g, Prod.mk.injEq] at heq
        obtain ⟨e1, e2, e3⟩ := heq
        have hu1 := h3 u u' ⟨a, v, Or.inl hu.1⟩ ⟨a', v', Or.inl hu'.1⟩ e1
        have hv1 := h3 v v' ⟨a, u, Or.inr hu.1⟩ ⟨a', u', Or.inr hu'.1⟩ e3
        have ha1 : a = a' := Fin.ext e2
        subst hu1 hv1 ha1
        rfl
      calc _ ≤ (D' : Set Problem.Fact).ncard :=
            Set.ncard_le_ncard_of_injOn g (fun t (ht : E t.1 t.2.1 t.2.2 ∧ g t ∈ D') => ht.2) hinj
              D'.finite_toSet
        _ = D'.card := Set.ncard_coe_finset D'
        _ ≤ k := hcard
    · rintro ⟨w, hw, hw' | ⟨u, hu⟩⟩
      · subst hw'
        exact hsat ⟨[], hw, 0, trivial⟩
      · refine hsat ⟨w, hw, φ u, walkFrom_of_walkIn ?_ w u hu⟩
        intro x a y hxy
        exact Finset.mem_sdiff.mpr ⟨h1 x a y hxy.1, fun hd => hxy.2 ⟨hxy.1, hd⟩⟩
  · rintro ⟨C, hCE, hCk, hC⟩
    have hCfin : C.Finite := Set.toFinite C
    let D' : Finset Problem.Fact := (hCfin.image g).toFinset
    refine ⟨D', ?_, ?_, ?_⟩
    · intro f hf
      rw [Set.Finite.mem_toFinset] at hf
      obtain ⟨t, ht, rfl⟩ := hf
      exact h1 _ _ _ (hCE t ht)
    · rw [← Set.ncard_eq_toFinset_card _ (hCfin.image g)]
      exact (Set.ncard_image_le hCfin).trans hCk
    · rintro ⟨w, hw, x, hx⟩
      apply hC
      by_cases hnil : w = []
      · exact ⟨w, hw, Or.inl hnil⟩
      · refine ⟨w, hw, Or.inr ?_⟩
        have h2' : ∀ f ∈ D \ D', ∃ u a v, (E u a v ∧ (u, a, v) ∉ C) ∧ f = (φ u, a.val, φ v) := by
          intro f hf
          rw [Finset.mem_sdiff] at hf
          obtain ⟨u, a, v, he, rfl⟩ := h2 f hf.1
          refine ⟨u, a, v, ⟨he, fun hc => hf.2 ?_⟩, rfl⟩
          rw [Set.Finite.mem_toFinset]
          exact ⟨_, hc, rfl⟩
        have hmono : ∀ z, Active (fun u a v => E u a v ∧ (u, a, v) ∉ C) z → Active E z := by
          rintro z ⟨a, y, h | h⟩
          · exact ⟨a, y, Or.inl h.1⟩
          · exact ⟨a, y, Or.inr h.1⟩
        obtain ⟨u, -, -, hu⟩ := walkIn_of_walkFrom h2'
          (fun x y hx hy => h3 x y (hmono x hx) (hmono y hy)) w x hnil hx
        exact ⟨u, hu⟩

end Bridge

/-! ## Well-formedness -/

/-- The well-formedness sentence. Every finite structure of the vocabulary represents an
instance (see `Spec.decoding`), so the condition is the true sentence `⊤`. -/
def wfSentence (q : Problem.Param) : (L q).Sentence := ⊤

/-- The well-formed structures: those satisfying `Spec.wfSentence`, i.e. all of them. -/
def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

private theorem wellFormed_holds (q : Problem.Param) (A : Type) [(L q).Structure A] :
    wellFormed q A := by
  change A ⊨ (⊤ : (L q).Sentence)
  simp [Sentence.Realize]

/-! ## The encoding -/

section Encoding

/-- The active domain of an instance: the nodes occurring in some fact. -/
def adom (I : Problem.Instance) : Finset ℕ :=
  I.facts.image Prod.fst ∪ I.facts.image fun f => f.2.2

/-- The threshold capped at the number of facts, the largest size of a contingency set. -/
def cappedK (I : Problem.Instance) : ℕ :=
  min I.k I.facts.card

/-- The universe of the encoded structure: the nodes of the active domain, and
`Problem.size I` padding elements, which occur in no fact; the first `cappedK I` padding
elements form the marked set. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {x : ℕ // x ∈ adom I} ⊕ Fin (Problem.size I)

/-- The encoder: `edge a` holds of `(u, v)` iff `u →a→ v` is a fact, `other` holds of
`(u, v)` iff some fact `u →b→ v` has a label `b` outside the alphabet, and `marked` holds
of the first `cappedK I` padding elements. -/
def encRel (q : Problem.Param) (I : Problem.Instance) :
    ∀ {m : ℕ}, Rel q.alphabetSize m → (Fin m → Univ I) → Bool
  | _, .edge a, x =>
    match x 0, x 1 with
    | .inl u, .inl v => decide ((u.1, a.1, v.1) ∈ I.facts)
    | _, _ => false
  | _, .other, x =>
    match x 0, x 1 with
    | .inl u, .inl v =>
      decide (∃ f ∈ I.facts, f.1 = u.1 ∧ f.2.2 = v.1 ∧ q.alphabetSize ≤ f.2.1)
    | _, _ => false
  | _, .marked, x =>
    match x 0 with
    | .inl _ => false
    | .inr j => decide (j.1 < cappedK I)

private theorem card_facts_le_size (I : Problem.Instance) : I.facts.card ≤ Problem.size I := by
  unfold Problem.size
  have : I.facts.card ≤ I.facts.sum fun f =>
      Problem.binLength f.1 + Problem.binLength f.2.1 + Problem.binLength f.2.2 := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun f _ => ?_
    have := le_max_left 1 (Nat.size f.1)
    unfold Problem.binLength
    omega
  omega

private theorem card_adom_le (I : Problem.Instance) : (adom I).card ≤ 2 * I.facts.card := by
  unfold adom
  have h1 := Finset.card_union_le (I.facts.image Prod.fst) (I.facts.image fun f => f.2.2)
  have h2 := Finset.card_image_le (s := I.facts) (f := Prod.fst)
  have h3 := Finset.card_image_le (s := I.facts) (f := fun f : Problem.Fact => f.2.2)
  omega

private theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (adom I).card + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]

/-- The encoding of instances of `RES_set(L)`: see `Spec.Univ` and `Spec.encRel`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel q I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have := card_facts_le_size I
    have := card_adom_le I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

end Encoding

/-! ## Faithfulness -/

section Faithful

variable (q : Problem.Param) (I : Problem.Instance)

private theorem enc_edge (x y : Univ I) (a : Fin q.alphabetSize) :
    Edge q (A := (encoding q).Univ I) x a y ↔
      ∃ u v, x = .inl u ∧ y = .inl v ∧ (u.1, a.1, v.1) ∈ I.facts := by
  change encRel q I (Rel.edge a) ![x, y] = true ↔ _
  rcases x with u | j <;> rcases y with v | j' <;> simp [encRel]

private theorem enc_other (x y : Univ I) :
    Other q (A := (encoding q).Univ I) x y ↔
      ∃ u v, x = .inl u ∧ y = .inl v ∧
        ∃ f ∈ I.facts, f.1 = u.1 ∧ f.2.2 = v.1 ∧ q.alphabetSize ≤ f.2.1 := by
  change encRel q I Rel.other ![x, y] = true ↔ _
  rcases x with u | j <;> rcases y with v | j' <;> simp [encRel]

private theorem enc_marked (x : Univ I) :
    Marked q (A := (encoding q).Univ I) x ↔ ∃ j : Fin (Problem.size I), x = .inr j ∧
      j.1 < cappedK I := by
  change encRel q I Rel.marked ![x] = true ↔ _
  rcases x with u | j <;> simp [encRel]

private theorem ncard_marked :
    {x : (encoding q).Univ I | Marked q x}.ncard = cappedK I := by
  have hset : {x : (encoding q).Univ I | Marked q x} =
      (Sum.inr '' initSeg (Problem.size I) (cappedK I) : Set ((encoding q).Univ I)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, rfl, hj⟩ := (enc_marked q I x).mp hx
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (enc_marked q I _).mpr ⟨j, rfl, hj⟩
  rw [hset]
  exact (Set.ncard_image_of_injective _ Sum.inr_injective).trans
    (ncard_initSeg _ _ ((min_le_right _ _).trans (card_facts_le_size I)))

private theorem resilienceAtMost_capped {n : ℕ} (lang : Set (List (Fin n)))
    (D : Finset Problem.Fact) (k : ℕ) :
    Problem.ResilienceAtMost lang D (min k D.card) ↔ Problem.ResilienceAtMost lang D k :=
  ⟨fun ⟨D', h, hc, hs⟩ => ⟨D', h, hc.trans (min_le_left _ _), hs⟩,
    fun ⟨D', h, hc, hs⟩ => ⟨D', h, le_min hc (Finset.card_le_card h), hs⟩⟩

private theorem mem_adom_fst {I : Problem.Instance} {f : Problem.Fact} (hf : f ∈ I.facts) :
    f.1 ∈ adom I :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)

private theorem mem_adom_snd {I : Problem.Instance} {f : Problem.Fact} (hf : f ∈ I.facts) :
    f.2.2 ∈ adom I :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun f : Problem.Fact => f.2.2) hf)

private theorem enc_onAlphabet_iff :
    Problem.OnAlphabet q.alphabetSize I.facts ↔
      ∀ x y : (encoding q).Univ I, ¬ Other q x y := by
  constructor
  · intro hon x y hxy
    obtain ⟨u, v, -, -, f, hf, -, -, hle⟩ := (enc_other q I x y).mp hxy
    exact absurd (hon f hf) (not_lt.mpr hle)
  · intro h f hf
    by_contra hlt
    refine h (.inl ⟨f.1, mem_adom_fst hf⟩) (.inl ⟨f.2.2, mem_adom_snd hf⟩) ?_
    exact (enc_other q I _ _).mpr ⟨_, _, rfl, rfl, f, hf, rfl, rfl, not_lt.mp hlt⟩

/-- The encoding is faithful: an instance is a yes-instance of `RES_set(L)` iff its encoded
structure is a well-formed yes-instance of `Spec.problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  rw [DecisionProblem.min_holds, and_iff_right (wellFormed_holds q _)]
  change Problem.OnAlphabet q.alphabetSize I.facts ∧
      Problem.ResilienceAtMost q.lang I.facts I.k ↔ Holds q ((encoding q).Univ I)
  unfold Holds
  rw [ncard_marked, enc_onAlphabet_iff]
  let φ : (encoding q).Univ I → ℕ := Sum.elim (fun u => u.1) fun _ => 0
  have h1 : ∀ x a y, Edge q (A := (encoding q).Univ I) x a y →
      (φ x, a.val, φ y) ∈ I.facts := by
    intro x a y hxy
    obtain ⟨u, v, rfl, rfl, h⟩ := (enc_edge q I x y a).mp hxy
    exact h
  have h3 : ∀ x y, Active (Edge q (A := (encoding q).Univ I)) x →
      Active (Edge q (A := (encoding q).Univ I)) y → φ x = φ y → x = y := by
    have hact : ∀ x, Active (Edge q (A := (encoding q).Univ I)) x → ∃ u, x = .inl u := by
      rintro x ⟨a, z, h | h⟩
      · obtain ⟨u, v, rfl, -, -⟩ := (enc_edge q I _ _ a).mp h
        exact ⟨u, rfl⟩
      · obtain ⟨u, v, -, rfl, -⟩ := (enc_edge q I _ _ a).mp h
        exact ⟨v, rfl⟩
    intro x y hx hy hxy
    obtain ⟨u, rfl⟩ := hact x hx
    obtain ⟨v, rfl⟩ := hact y hy
    exact congrArg Sum.inl (Subtype.ext hxy)
  have h2 : (∀ x y : (encoding q).Univ I, ¬ Other q x y) → ∀ f ∈ I.facts,
      ∃ x a y, Edge q (A := (encoding q).Univ I) x a y ∧ f = (φ x, a.val, φ y) := by
    intro hno f hf
    have hlt := (enc_onAlphabet_iff q I).mpr hno f hf
    refine ⟨.inl ⟨f.1, mem_adom_fst hf⟩, ⟨f.2.1, hlt⟩, .inl ⟨f.2.2, mem_adom_snd hf⟩,
      (enc_edge q I _ _ _).mpr ⟨_, _, rfl, rfl, hf⟩, rfl⟩
  constructor
  · rintro ⟨hno, hres⟩
    refine ⟨inferInstance, hno, ?_⟩
    rw [← resilienceAtMost_iff q.lang _ φ I.facts _ h1 (h2 hno) h3, cappedK,
      resilienceAtMost_capped]
    exact hres
  · rintro ⟨-, hno, hres⟩
    refine ⟨hno, ?_⟩
    rw [← resilienceAtMost_iff q.lang _ φ I.facts _ h1 (h2 hno) h3, cappedK,
      resilienceAtMost_capped] at hres
    exact hres

end Faithful

/-! ## The decoding -/

section Decoding

variable (q : Problem.Param) (S : FinPresentation (L q))

/-- The facts of a presented structure: `(u, a, v)` for each `edge a` fact on `(u, v)`, and
`(u, n, v)`, with the label `n = q.alphabetSize` outside the alphabet, for each `other` fact
on `(u, v)`. Nodes are the indices of the elements. -/
def decFacts : Finset Problem.Fact :=
  ((Finset.univ.filter fun t : Fin S.card × Fin q.alphabetSize × Fin S.card =>
      S.relBool (Rel.edge t.2.1 : (L q).Relations 2) ![t.1, t.2.2]).image
    fun t => (t.1.val, t.2.1.val, t.2.2.val)) ∪
  ((Finset.univ.filter fun t : Fin S.card × Fin S.card =>
      S.relBool (Rel.other : (L q).Relations 2) ![t.1, t.2]).image
    fun t => (t.1.val, q.alphabetSize, t.2.val))

/-- The threshold of a presented structure: the cardinality of its marked set. -/
def decK : ℕ :=
  (Finset.univ.filter fun x : Fin S.card => S.relBool (Rel.marked : (L q).Relations 1) ![x]).card

/-- The decoder: every presented structure decodes to the instance with facts `decFacts` and
threshold `decK`. -/
def decode : Option Problem.Instance :=
  some ⟨decFacts q S, decK q S⟩

private theorem mem_decFacts (f : Problem.Fact) :
    f ∈ decFacts q S ↔
      (∃ u a v, Edge q (A := Fin S.card) u a v ∧ f = (u.val, a.val, v.val)) ∨
      (∃ u v, Other q (A := Fin S.card) u v ∧ f = (u.val, q.alphabetSize, v.val)) := by
  unfold decFacts
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro (⟨u, a, v, h, rfl⟩ | ⟨u, v, h, rfl⟩)
    · exact Or.inl ⟨u, a, v, h, rfl⟩
    · exact Or.inr ⟨u, v, h, rfl⟩
  · rintro (⟨u, a, v, h, rfl⟩ | ⟨u, v, h, rfl⟩)
    · exact Or.inl ⟨u, a, v, h, rfl⟩
    · exact Or.inr ⟨u, v, h, rfl⟩

private theorem ncard_marked_dec :
    {x : Fin S.card | Marked q x}.ncard = decK q S := by
  have hset : {x : Fin S.card | Marked q x} = ((Finset.univ.filter fun x : Fin S.card =>
      S.relBool (Rel.marked : (L q).Relations 1) ![x]) : Set (Fin S.card)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rfl
  rw [hset, Set.ncard_coe_finset]
  rfl

private theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode q S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  rw [decode, Option.mem_def, Option.some.injEq] at hi
  subst hi
  change Problem.OnAlphabet q.alphabetSize (decFacts q S) ∧
      Problem.ResilienceAtMost q.lang (decFacts q S) (decK q S) ↔ Holds q (Fin S.card)
  unfold Holds
  rw [ncard_marked_dec]
  have hon : Problem.OnAlphabet q.alphabetSize (decFacts q S) ↔
      ∀ u v : Fin S.card, ¬ Other q u v := by
    constructor
    · intro h u v huv
      have := h _ ((mem_decFacts q S _).mpr (Or.inr ⟨u, v, huv, rfl⟩))
      exact lt_irrefl _ this
    · intro h f hf
      rcases (mem_decFacts q S f).mp hf with ⟨u, a, v, -, rfl⟩ | ⟨u, v, huv, -⟩
      · exact a.isLt
      · exact absurd huv (h u v)
  rw [hon]
  have h1 : ∀ u a v, Edge q (A := Fin S.card) u a v →
      ((u : ℕ), a.val, (v : ℕ)) ∈ decFacts q S :=
    fun u a v h => (mem_decFacts q S _).mpr (Or.inl ⟨u, a, v, h, rfl⟩)
  have h3 : ∀ x y : Fin S.card, Active (Edge q (A := Fin S.card)) x →
      Active (Edge q (A := Fin S.card)) y → (x : ℕ) = y → x = y :=
    fun _ _ _ _ h => Fin.ext h
  have h2 : (∀ u v : Fin S.card, ¬ Other q u v) → ∀ f ∈ decFacts q S,
      ∃ u a v, Edge q (A := Fin S.card) u a v ∧ f = ((u : ℕ), a.val, (v : ℕ)) := by
    intro hno f hf
    rcases (mem_decFacts q S f).mp hf with h | ⟨u, v, huv, -⟩
    · exact h
    · exact absurd huv (hno u v)
  constructor
  · rintro ⟨hno, hres⟩
    exact ⟨inferInstance, hno,
      (resilienceAtMost_iff q.lang _ Fin.val _ _ h1 (h2 hno) h3).mp hres⟩
  · rintro ⟨-, hno, hres⟩
    exact ⟨hno, (resilienceAtMost_iff q.lang _ Fin.val _ _ h1 (h2 hno) h3).mpr hres⟩

/-- The decoding of structures into instances of `RES_set(L)`: see `Spec.decode`. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := fun _ _ _ => rfl

end Decoding

end Spec

/-- Theorem 5.5: for every four-legged language `L`, `RES_set(L)` is NP-hard, on the
well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
