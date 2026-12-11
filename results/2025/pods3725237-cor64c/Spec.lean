import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Hierarchy

/-!
# CRPQ and UCRPQ minimization over simple regular expressions, on finite structures

The statement of Corollary 6.4, item 3, of Figueira, Morvan, Romero,
*Minimizing Conjunctive Regular Path Queries*, for the problems of
`Problem.lean`: the minimization problems for CRPQs and for UCRPQs, restricted
to input queries over simple regular expressions, are Π^p_2-hard.

This file gives
* the vocabulary `Spec.L q` of encoded instances (one vocabulary, for both
  values of the fixed part);
* the encoding `Spec.encoding q` of concrete instances by finite structures,
  with its size bounds and its faithfulness `Spec.faithful q`;
* the well-formedness sentence `Spec.wfSentence q`;
* the problem on finite structures `Spec.problem q`;
* the computable decoding `Spec.decoding q`;
* the statement `MainStatement`.

See `Spec.NOTES.md` for the encoding and the choices made.
-/

namespace Spec

open Problem

/-! ## Regularity of the languages of simple regular expressions -/

section Regular

variable {α : Type}

/-- A language whose left quotients all lie in a finite set is regular. -/
theorem isRegular_of_quotients {M : Language α} (S : Set (Language α)) (hS : S.Finite)
    (h : ∀ w, M.leftQuotient w ∈ S) : M.IsRegular :=
  Language.IsRegular.of_finite_range_leftQuotient (hS.subset (by rintro _ ⟨w, rfl⟩; exact h w))

theorem isRegular_one : (1 : Language α).IsRegular := by
  refine isRegular_of_quotients {1, 0} (by simp) fun w => ?_
  cases w with
  | nil => left; rfl
  | cons a w =>
    right
    ext y
    simp [Language.mem_leftQuotient, Language.mem_one]

/-- Regular languages are closed under concatenation. -/
theorem isRegular_mul {M₁ M₂ : Language α} (h₁ : M₁.IsRegular) (h₂ : M₂.IsRegular) :
    (M₁ * M₂).IsRegular := by
  have f₁ := h₁.finite_range_leftQuotient
  have f₂ := h₂.finite_range_leftQuotient
  let G : Language α × Set (Language α) → Language α := fun p =>
    ({y | y ∈ p.1 * M₂ ∨ ∃ N ∈ p.2, y ∈ N} : Set (List α))
  refine isRegular_of_quotients (G '' (Set.range M₁.leftQuotient ×ˢ
    (Set.range M₂.leftQuotient).powerset)) ((f₁.prod f₂.powerset).image G) fun w => ?_
  refine ⟨(M₁.leftQuotient w, {N | ∃ u v, w = u ++ v ∧ u ∈ M₁ ∧ N = M₂.leftQuotient v}),
    ⟨⟨w, rfl⟩, ?_⟩, ?_⟩
  · rintro N ⟨u, v, -, -, rfl⟩
    exact ⟨v, rfl⟩
  · ext y
    change (y ∈ M₁.leftQuotient w * M₂ ∨ ∃ N, (∃ u v, w = u ++ v ∧ u ∈ M₁ ∧
      N = M₂.leftQuotient v) ∧ y ∈ N) ↔ w ++ y ∈ M₁ * M₂
    simp only [Language.mem_mul, Language.mem_leftQuotient]
    constructor
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨N, ⟨u, v, rfl, hu, rfl⟩, hy⟩)
      · exact ⟨w ++ a, ha, b, hb, by simp⟩
      · exact ⟨u, hu, v ++ y, hy, by simp⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases List.append_eq_append_iff.mp hab with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
      · exact Or.inr ⟨_, ⟨a, a', rfl, ha, rfl⟩, hb⟩
      · exact Or.inl ⟨c', ha, b, hb, rfl⟩

theorem isRegular_plus (n a : ℕ) : (SREFactor.lang n (.plus a)).IsRegular := by
  refine isRegular_of_quotients {SREFactor.lang n (.plus a),
    ({y | ∀ c ∈ y, c.val = a} : Set (List (Fin n))), 0}
    (((Set.finite_singleton _).insert _).insert _) fun w => ?_
  by_cases hw : w = []
  · subst hw; left; rfl
  by_cases ha : ∀ c ∈ w, c.val = a
  · right; left
    ext y
    change (w ++ y ≠ [] ∧ ∀ c ∈ w ++ y, c.val = a) ↔ ∀ c ∈ y, c.val = a
    constructor
    · rintro ⟨-, h⟩ c hc; exact h c (List.mem_append_right _ hc)
    · intro h
      refine ⟨by simp [hw], fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact ha c hc
      · exact h c hc
  · right; right
    ext y
    change (w ++ y ≠ [] ∧ ∀ c ∈ w ++ y, c.val = a) ↔ y ∈ (0 : Language (Fin n))
    constructor
    · rintro ⟨-, h⟩; exact absurd (fun c hc => h c (List.mem_append_left _ hc)) ha
    · intro h; exact absurd h (Language.notMem_zero _)

theorem isRegular_alt (n : ℕ) (as : List ℕ) : (SREFactor.lang n (.alt as)).IsRegular := by
  refine isRegular_of_quotients {SREFactor.lang n (.alt as), 1, 0} (Set.toFinite _) fun w => ?_
  match w with
  | [] => left; rfl
  | [c] =>
    by_cases hc : c.val ∈ as
    · right; left
      ext y
      change (∃ c' : Fin n, c'.val ∈ as ∧ [c] ++ y = [c']) ↔ y ∈ (1 : Language (Fin n))
      rw [Language.mem_one]
      constructor
      · rintro ⟨c', -, h⟩
        simp only [List.singleton_append, List.cons.injEq] at h
        exact h.2
      · rintro rfl; exact ⟨c, hc, rfl⟩
    · right; right
      ext y
      change (∃ c' : Fin n, c'.val ∈ as ∧ [c] ++ y = [c']) ↔ y ∈ (0 : Language (Fin n))
      constructor
      · rintro ⟨c', hc', h⟩
        simp only [List.singleton_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') hc
      · intro h; exact absurd h (Language.notMem_zero _)
  | c :: d :: w =>
    right; right
    ext y
    change (∃ c' : Fin n, c'.val ∈ as ∧ c :: d :: w ++ y = [c']) ↔ y ∈ (0 : Language (Fin n))
    constructor
    · rintro ⟨c', -, h⟩
      simp at h
    · intro h; exact absurd h (Language.notMem_zero _)

theorem isRegular_factor (n : ℕ) : ∀ f : SREFactor, (SREFactor.lang n f).IsRegular
  | .plus a => isRegular_plus n a
  | .alt as => isRegular_alt n as

/-- The language of a simple regular expression is regular. -/
theorem isRegular_sreLang (n : ℕ) (e : SRE) : (sreLang n e).IsRegular := by
  induction e with
  | nil => exact isRegular_one
  | cons f e ih =>
    simp only [sreLang, List.map_cons, List.prod_cons] at ih ⊢
    exact isRegular_mul (isRegular_factor n f) ih

end Regular

/-! ## Invariance of the concrete problem under renamings -/

section Semantics

/-- Renaming of the variables of a CRPQ along `ρ`. -/
def renameCRPQ {n : ℕ} (ρ : ℕ → ℕ) (q : CRPQ n) : CRPQ n :=
  ⟨q.outputs.map ρ, q.atoms.map fun α => (ρ α.1, α.2.1, ρ α.2.2)⟩

/-- The variables of a CRPQ: those of its output tuple and of its atoms. -/
def CRPQVars {n : ℕ} (q : CRPQ n) : Set ℕ :=
  {x | x ∈ q.outputs ∨ ∃ α ∈ q.atoms, x = α.1 ∨ x = α.2.2}

theorem sat_renameCRPQ {n : ℕ} (q : CRPQ n) (ρ : ℕ → ℕ) (hρ : Set.InjOn ρ (CRPQVars q))
    (G : Database n) (t : List (Fin G.N)) : (renameCRPQ ρ q).Sat G t ↔ q.Sat G t := by
  classical
  constructor
  · rintro ⟨f, hout, hat⟩
    refine ⟨f ∘ ρ, by simpa [renameCRPQ, List.map_map] using hout, fun α hα => ?_⟩
    exact hat _ (List.mem_map.mpr ⟨α, hα, rfl⟩)
  · rintro ⟨f, hout, hat⟩
    let f' : ℕ → Option (Fin G.N) := fun y =>
      if h : ∃ x ∈ CRPQVars q, ρ x = y then f h.choose else none
    have hf' : ∀ x ∈ CRPQVars q, f' (ρ x) = f x := by
      intro x hx
      have h : ∃ x' ∈ CRPQVars q, ρ x' = ρ x := ⟨x, hx, rfl⟩
      simp only [f', dite_eq_left h]
      rw [hρ h.choose_spec.1 hx h.choose_spec.2]
    refine ⟨f', ?_, ?_⟩
    · rw [← hout]
      simp only [renameCRPQ, List.map_map]
      exact List.map_congr_left fun x hx => hf' x (Or.inl hx)
    · intro β hβ
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
      obtain ⟨u, v, hu, hv, hw⟩ := hat α hα
      refine ⟨u, v, ?_, ?_, hw⟩
      · rw [hf' _ (Or.inr ⟨α, hα, Or.inl rfl⟩), hu]
      · rw [hf' _ (Or.inr ⟨α, hα, Or.inr rfl⟩), hv]

/-- Letters outside the alphabet `{0, …, n-1}` are all identified with `n`. -/
def normLetter (n a : ℕ) : ℕ := if a < n then a else n

/-- A factor with its out-of-alphabet letters identified with `n`. -/
def normFactor (n : ℕ) : SREFactor → SREFactor
  | .plus a => .plus (normLetter n a)
  | .alt as => .alt (as.map (normLetter n))

theorem normLetter_lt_iff {n a : ℕ} : normLetter n a < n ↔ a < n := by
  unfold normLetter; split_ifs with h <;> simp [h]

theorem lang_normFactor (n : ℕ) (f : SREFactor) :
    SREFactor.lang n (normFactor n f) = SREFactor.lang n f := by
  cases f with
  | plus a =>
    ext w
    change (w ≠ [] ∧ ∀ c ∈ w, c.val = normLetter n a) ↔ (w ≠ [] ∧ ∀ c ∈ w, c.val = a)
    by_cases ha : a < n
    · simp [normLetter, ha]
    · simp only [normLetter, ite_eq_right ha]
      constructor
      · rintro ⟨hw, h⟩
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil w hw
        have := c.isLt; have := h c hc; omega
      · rintro ⟨hw, h⟩
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil w hw
        have := c.isLt; have := h c hc; omega
  | alt as =>
    ext w
    change (∃ c : Fin n, c.val ∈ as.map (normLetter n) ∧ w = [c]) ↔
      (∃ c : Fin n, c.val ∈ as ∧ w = [c])
    have key : ∀ c : Fin n, c.val ∈ as.map (normLetter n) ↔ c.val ∈ as := by
      intro c
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, he⟩
        by_cases h : a < n
        · simp only [normLetter, ite_eq_left h] at he; exact he ▸ ha
        · simp only [normLetter, ite_eq_right h] at he; have := c.isLt; omega
      · intro h; exact ⟨c.val, h, by simp [normLetter, c.isLt]⟩
    simp only [key]

theorem wellFormed_normFactor (n : ℕ) (f : SREFactor) :
    (normFactor n f).WellFormed n ↔ f.WellFormed n := by
  cases f with
  | plus a => exact normLetter_lt_iff
  | alt as =>
    change (as.map (normLetter n) ≠ [] ∧ ∀ a ∈ as.map (normLetter n), a < n) ↔
      (as ≠ [] ∧ ∀ a ∈ as, a < n)
    simp [normLetter_lt_iff]

/-- A CRPQ over SREs with its variables renamed along `ρ` and its
out-of-alphabet letters identified with `n`. -/
def renameQuery (n : ℕ) (ρ : ℕ → ℕ) (γ : SRECRPQ) : SRECRPQ :=
  ⟨γ.outputs.map ρ, γ.atoms.map fun α => ⟨ρ α.src, α.label.map (normFactor n), ρ α.tgt⟩⟩

/-- Two input CRPQs that are interchangeable in the concrete problem: same
arity, same well-formedness, same answers. -/
def QRel (n : ℕ) (γ γ' : SRECRPQ) : Prop :=
  γ'.outputs.length = γ.outputs.length ∧ (γ'.WellFormed n ↔ γ.WellFormed n) ∧
    ∀ (G : Database n) (t : List (Fin G.N)), (γ'.toCRPQ n).Sat G t ↔ (γ.toCRPQ n).Sat G t

theorem qrel_renameQuery (n : ℕ) (ρ : ℕ → ℕ) (γ : SRECRPQ)
    (hρ : Set.InjOn ρ (CRPQVars (γ.toCRPQ n))) : QRel n γ (renameQuery n ρ γ) := by
  refine ⟨by simp [renameQuery], ?_, fun G t => ?_⟩
  · simp only [SRECRPQ.WellFormed, renameQuery, List.mem_map]
    constructor
    · intro h α hα
      have := h _ ⟨α, hα, rfl⟩
      simpa [SREWellFormed, wellFormed_normFactor] using this
    · rintro h _ ⟨α, hα, rfl⟩
      simpa [SREWellFormed, wellFormed_normFactor] using h α hα
  · have : (renameQuery n ρ γ).toCRPQ n = renameCRPQ ρ (γ.toCRPQ n) := by
      simp only [renameQuery, SRECRPQ.toCRPQ, renameCRPQ, List.map_map]
      congr 1
      refine List.map_congr_left fun α _ => ?_
      simp [sreLang, List.map_map, Function.comp_def, lang_normFactor]
    rw [this]
    exact sat_renameCRPQ _ ρ hρ G t

theorem forall₂_forall {β γ : Type} {R : β → γ → Prop} {P : β → Prop} {P' : γ → Prop}
    (hP : ∀ a b, R a b → (P a ↔ P' b)) {l : List β} {l' : List γ} (h : List.Forall₂ R l l') :
    (∀ a ∈ l, P a) ↔ (∀ b ∈ l', P' b) := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp [hP _ _ hab, ih]

theorem forall₂_exists {β γ : Type} {R : β → γ → Prop} {P : β → Prop} {P' : γ → Prop}
    (hP : ∀ a b, R a b → (P a ↔ P' b)) {l : List β} {l' : List γ} (h : List.Forall₂ R l l') :
    (∃ a ∈ l, P a) ↔ (∃ b ∈ l', P' b) := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp [hP _ _ hab, ih]

theorem ucrpq_sat_congr {n : ℕ} {Q Q' : List SRECRPQ} (h : List.Forall₂ (QRel n) Q Q')
    (G : Database n) (t : List (Fin G.N)) :
    UCRPQ.Sat (Q.map (SRECRPQ.toCRPQ n)) G t ↔ UCRPQ.Sat (Q'.map (SRECRPQ.toCRPQ n)) G t := by
  induction h with
  | nil => simp [UCRPQ.Sat]
  | cons hab _ ih =>
    simp only [UCRPQ.Sat, List.map_cons, List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [hab.2.2 G t, ih]

theorem instance_wellFormed_congr {n : ℕ} {Q Q' : List SRECRPQ} (h : List.Forall₂ (QRel n) Q Q')
    (k k' r : ℕ) :
    Instance.WellFormed ⟨n, Q, k⟩ r ↔ Instance.WellFormed ⟨n, Q', k'⟩ r := by
  simp only [Instance.WellFormed]
  exact and_congr (forall₂_forall (fun a b hab => hab.2.1.symm) h)
    (forall₂_forall (fun a b hab => by rw [hab.1]) h)

/-- The concrete problem only depends on the input query up to `QRel`. -/
theorem isYes_congr (q : Param) {n k : ℕ} {Q Q' : List SRECRPQ}
    (h : List.Forall₂ (QRel n) Q Q') : IsYes q ⟨n, Q, k⟩ ↔ IsYes q ⟨n, Q', k⟩ := by
  have hU : ∀ Δ : UCRPQ n, UCRPQ.Equiv (Instance.ucrpq ⟨n, Q, k⟩) Δ ↔
      UCRPQ.Equiv (Instance.ucrpq ⟨n, Q', k⟩) Δ := fun Δ =>
    forall_congr' fun G => forall_congr' fun t => by
      rw [show Instance.ucrpq ⟨n, Q, k⟩ = Q.map (SRECRPQ.toCRPQ n) from rfl,
        show Instance.ucrpq ⟨n, Q', k⟩ = Q'.map (SRECRPQ.toCRPQ n) from rfl,
        ucrpq_sat_congr h G t]
  cases q with
  | crpq =>
    simp only [IsYes]
    constructor
    · rintro ⟨γ, hQ, hwf, δ, hreg, har, hk, heq⟩
      subst hQ
      obtain ⟨γ', hγ, rfl⟩ : ∃ γ', QRel n γ γ' ∧ Q' = [γ'] := by
        cases h with
        | cons hab hnil => cases hnil; exact ⟨_, hab, rfl⟩
      refine ⟨γ', rfl, ?_, δ, hreg, by rw [har, hγ.1], hk, (hU _).mp heq⟩
      rw [hγ.1]
      exact (instance_wellFormed_congr h _ _ _).mp hwf
    · rintro ⟨γ', hQ, hwf, δ, hreg, har, hk, heq⟩
      subst hQ
      obtain ⟨γ, hγ, rfl⟩ : ∃ γ, QRel n γ γ' ∧ Q = [γ] := by
        cases h with
        | cons hab hnil => cases hnil; exact ⟨_, hab, rfl⟩
      refine ⟨γ, rfl, ?_, δ, hreg, by rw [har, hγ.1], hk, (hU _).mpr heq⟩
      rw [← hγ.1]
      exact (instance_wellFormed_congr h _ _ _).mpr hwf
  | ucrpq =>
    simp only [IsYes]
    exact exists_congr fun r => and_congr (instance_wellFormed_congr h _ _ r)
      (exists_congr fun Δ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hU Δ))))

/-- The input CRPQ as a target query: it is a CRPQ with regular languages. -/
theorem toCRPQ_isRegular (n : ℕ) (γ : SRECRPQ) : (γ.toCRPQ n).IsRegular := by
  intro α hα
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  exact isRegular_sreLang n β.label

/-- Capping the bound `k` by any bound on the number of atoms of the
disjuncts does not change the answer. -/
theorem isYes_cap (q : Param) (I : Instance) (B : ℕ)
    (hB : ∀ γ ∈ I.query, γ.atoms.length ≤ B) :
    IsYes q { I with k := min I.k B } ↔ IsYes q I := by
  by_cases hkB : I.k ≤ B
  · rw [min_eq_left hkB]
  have hmin : min I.k B = B := min_eq_right (by omega)
  rw [hmin]
  cases q with
  | crpq =>
    simp only [IsYes]
    constructor
    · rintro ⟨γ, hQ, hwf, δ, hreg, har, hk, heq⟩
      exact ⟨γ, hQ, hwf, δ, hreg, har, by omega, heq⟩
    · rintro ⟨γ, hQ, hwf, -, -, -, -, -⟩
      refine ⟨γ, hQ, hwf, γ.toCRPQ I.alphabetSize, toCRPQ_isRegular _ γ,
        by simp [CRPQ.arity, SRECRPQ.toCRPQ], ?_, ?_⟩
      · simpa [CRPQ.numAtoms, SRECRPQ.toCRPQ] using hB γ (by rw [hQ]; simp)
      · intro G t
        change UCRPQ.Sat (I.query.map _) G t ↔ _
        rw [hQ]
        rfl
  | ucrpq =>
    simp only [IsYes]
    constructor
    · rintro ⟨r, hwf, Δ, har, hreg, hk, heq⟩
      exact ⟨r, hwf, Δ, har, hreg, fun δ hδ => (hk δ hδ).trans (by omega), heq⟩
    · rintro ⟨r, hwf, -⟩
      refine ⟨r, hwf, I.ucrpq, ?_, ?_, ?_, fun G t => Iff.rfl⟩
      · intro δ hδ
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
        simpa [CRPQ.arity, SRECRPQ.toCRPQ] using hwf.2 γ hγ
      · intro δ hδ
        obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hδ
        exact toCRPQ_isRegular _ γ
      · intro δ hδ
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
        simpa [CRPQ.numAtoms, SRECRPQ.toCRPQ] using hB γ hγ

end Semantics

end Spec

/-! ## The vocabulary -/

namespace FirstOrder.Language

/-- The relational vocabulary of encoded minimization instances. A structure
is read in the order of its linear order `lt`; its elements are sorted by the
nine unary predicates `letter`, `kunit`, `disj`, `var`, `out`, `atom`, `fac`,
`occ` and `digit`. -/
fo_language crpqMin with cm where
  /-- `lt x y`: `x` comes strictly before `y` in the linear order of the
  structure. -/
  lt : 2
  /-- `letter x`: `x` is a letter of the alphabet (the `i`-th letter in the
  order is the letter `i`). -/
  letter : 1
  /-- `kunit x`: `x` is one unit of the bound `k` (written in unary). -/
  kunit : 1
  /-- `disj x`: `x` is a disjunct (a CRPQ) of the input query. -/
  disj : 1
  /-- `var x`: `x` is a variable of a disjunct. -/
  var : 1
  /-- `out x`: `x` is a position of the output tuple of a disjunct. -/
  out : 1
  /-- `atom x`: `x` is an atom of a disjunct. -/
  atom : 1
  /-- `fac x`: `x` is a factor of the SRE labelling an atom. -/
  fac : 1
  /-- `occ x`: `x` is an occurrence of a letter in a factor. -/
  occ : 1
  /-- `digit x`: `x` is a binary digit of the name of a variable or of the
  index of the letter of an occurrence. -/
  digit : 1
  /-- `plus x`: the factor `x` is of the form `a⁺` (otherwise it is a
  disjunction `a₁ + ⋯ + aₘ`). -/
  plus : 1
  /-- `one x`: the binary digit `x` is `1`. -/
  one : 1
  /-- `own x y`: `x` belongs to `y` (a variable, output position or atom to
  its disjunct, a factor to its atom, an occurrence to its factor, a digit to
  its variable or occurrence). -/
  own : 2
  /-- `ptr x y`: the output position `x` holds the variable `y`. -/
  ptr : 2
  /-- `src x y`: the atom `x` has source variable `y`. -/
  src : 2
  /-- `tgt x y`: the atom `x` has target variable `y`. -/
  tgt : 2
  /-- `lab x y`: the occurrence `x` is an occurrence of the letter `y` (an
  occurrence of a letter outside the alphabet has no `lab`). -/
  lab : 2

end FirstOrder.Language

namespace Spec

open Problem FirstOrder Language Structure DescriptiveComplexity

fo_predicates Language.crpqMin cm

/-- The vocabulary of encoded instances, the same for both minimization
problems. -/
abbrev L (_ : Param) : FirstOrder.Language := Language.crpqMin

instance instIsRelationalL (q : Param) : (L q).IsRelational :=
  inferInstanceAs Language.crpqMin.IsRelational

/-- The nine sort predicates. -/
def sortSym : Fin 9 → Language.crpqMin.Relations 1 :=
  ![cmLetter, cmKunit, cmDisj, cmVar, cmOut, cmAtom, cmFac, cmOcc, cmDigit]

/-! ## Reading a presented structure as a concrete instance

A presented structure is read in the order of its elements `0, 1, …`: the
`i`-th element of a sort (among those owned by a given element) is the `i`-th
element of the corresponding list. -/

section Parse

variable (S : FinPresentation Language.crpqMin)

/-- A unary relation of a presented structure. -/
def U (R : Language.crpqMin.Relations 1) (x : Fin S.card) : Bool := S.relBool R ![x]

/-- A binary relation of a presented structure. -/
def B (R : Language.crpqMin.Relations 2) (x y : Fin S.card) : Bool := S.relBool R ![x, y]

/-- The elements satisfying `p`, in increasing order. -/
def elems (p : Fin S.card → Bool) : List (Fin S.card) := (List.finRange S.card).filter p

/-- The name of the first `y` with `R x y` (its position), or the fresh name
`S.card` if there is none. -/
def target (R : Language.crpqMin.Relations 2) (x : Fin S.card) : ℕ :=
  (((List.finRange S.card).find? (B S R x)).map Fin.val).getD S.card

/-- The number of letters. -/
def numLetters : ℕ := (elems S (U S cmLetter)).length

/-- The letter of an occurrence: the rank of its first `lab`-letter among the
letters, or the out-of-alphabet letter `numLetters` if it has none. -/
def letterOf (o : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (B S cmLab o) with
  | some ℓ => (elems S fun z => U S cmLetter z && decide (z < ℓ)).length
  | none => numLetters S

/-- The occurrences of a factor. -/
def occsOf (F : Fin S.card) : List (Fin S.card) := elems S fun z => U S cmOcc z && B S cmOwn z F

/-- The factor read at an element. -/
def parseFactor (F : Fin S.card) : SREFactor :=
  if U S cmPlus F then .plus (((occsOf S F).head?.map (letterOf S)).getD (numLetters S))
  else .alt ((occsOf S F).map (letterOf S))

/-- The atom read at an element. -/
def parseAtom (T : Fin S.card) : SREAtom :=
  ⟨target S cmSrc T, (elems S fun z => U S cmFac z && B S cmOwn z T).map (parseFactor S),
    target S cmTgt T⟩

/-- The disjunct read at an element. -/
def parseQuery (D : Fin S.card) : SRECRPQ :=
  ⟨(elems S fun z => U S cmOut z && B S cmOwn z D).map (target S cmPtr),
    (elems S fun z => U S cmAtom z && B S cmOwn z D).map (parseAtom S)⟩

/-- The concrete instance read from a presented structure. -/
def parse : Instance :=
  ⟨numLetters S, (elems S (U S cmDisj)).map (parseQuery S), (elems S (U S cmKunit)).length⟩

end Parse

/-! ## The problem on finite structures -/

/-- The presentation of a structure along a bijection with `Fin m`. -/
noncomputable def presOf {A : Type} [Language.crpqMin.Structure A] {m : ℕ} (ord : A ≃ Fin m) :
    FinPresentation Language.crpqMin :=
  ⟨m, fun R x => by classical exact decide (RelMap R fun i => ord.symm (x i))⟩

/-- `ord` numbers the elements in the order of the relation `lt`. -/
def IsOrd {A : Type} [Language.crpqMin.Structure A] {m : ℕ} (ord : A ≃ Fin m) : Prop :=
  ∀ x y : A, CMLt x y ↔ ord x < ord y

/-- A structure is a yes-instance when `lt` is a linear order on it, and the
structure read in this order is a yes-instance of the concrete problem. -/
def Holds (q : Param) (A : Type) [Language.crpqMin.Structure A] : Prop :=
  ∃ (m : ℕ) (ord : A ≃ Fin m), IsOrd ord ∧ IsYes q (parse (presOf ord))

theorem holds_of_equiv {A B : Type} [Language.crpqMin.Structure A]
    [Language.crpqMin.Structure B] (e : A ≃[Language.crpqMin] B) (q : Param) :
    Holds q A → Holds q B := by
  rintro ⟨m, ord, hord, hyes⟩
  refine ⟨m, e.toEquiv.symm.trans ord, fun x y => ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← hord]
    simp only [CMLt]
    rw [show ![x, y] = e ∘ ![e.symm x, e.symm y] by funext i; fin_cases i <;> simp]
    exact e.map_rel _ _
  · convert hyes using 3
    simp only [presOf]
    congr
    funext k R x
    apply decide_eq_decide.mpr
    have := e.map_rel R fun i => ord.symm (x i)
    rw [← this]
    rfl

theorem holds_iff_of_isOrd {A : Type} [Language.crpqMin.Structure A] {m : ℕ} (ord : A ≃ Fin m)
    (h : IsOrd ord) (q : Param) : Holds q A ↔ IsYes q (parse (presOf ord)) := by
  constructor
  · rintro ⟨m', ord', h', hy⟩
    have hm : m' = m := by simpa using Fintype.card_congr (ord'.symm.trans ord)
    subst hm
    have hmono : ∀ a b : Fin m', ord (ord'.symm a) < ord (ord'.symm b) ↔ a < b := by
      intro a b
      rw [← h, h', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have : ord' = ord := by
      ext x
      let f : Fin m' ≃o Fin m' :=
        { toEquiv := ord'.symm.trans ord
          map_rel_iff' := fun {a b} => by
            simp only [Equiv.trans_apply]
            rw [← not_lt, ← not_lt, hmono] }
      have := Fin.coe_orderIso_apply f (ord' x)
      simp only [f, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    rw [← this]
    exact hy
  · exact fun hy => ⟨m, ord, h, hy⟩

/-- The minimization problem on finite structures. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := Holds q A
  iso_invariant e := ⟨holds_of_equiv e q, holds_of_equiv e.symm q⟩


/-! ## The encoding -/

/-- The elements of an encoded instance:
* `letter a`: the letter `a` of the alphabet;
* `kunit i`: the `i`-th unit of the (capped) bound `k`;
* `disj d`: the `d`-th disjunct;
* `var d x`: the variable `x` of the `d`-th disjunct, and `vdigit d x i` the
  `i`-th binary digit of its name;
* `out d p`: the `p`-th output position of the `d`-th disjunct;
* `atom d j`: its `j`-th atom, `fac d j f` the `f`-th factor of the label of
  this atom, `occ d j f o` the `o`-th letter occurrence of this factor and
  `odigit d j f o i` the `i`-th binary digit of the index of this letter. -/
inductive Node where
  | letter (a : ℕ)
  | kunit (i : ℕ)
  | disj (d : ℕ)
  | var (d x : ℕ)
  | vdigit (d x i : ℕ)
  | out (d p : ℕ)
  | atom (d j : ℕ)
  | fac (d j f : ℕ)
  | occ (d j f o : ℕ)
  | odigit (d j f o i : ℕ)
  deriving DecidableEq

/-- The letters of a factor: `[a]` for `a⁺`, `[a₁, …, aₘ]` for `a₁ + ⋯ + aₘ`. -/
def factorLetters : SREFactor → List ℕ
  | .plus a => [a]
  | .alt as => as

/-- Whether a factor is of the form `a⁺`. -/
def isPlus : SREFactor → Bool
  | .plus _ => true
  | .alt _ => false

section Lookup

variable (I : Instance)

/-- The `d`-th disjunct. -/
def queryAt (d : ℕ) : SRECRPQ := I.query.getD d ⟨[], []⟩

/-- The `j`-th atom of the `d`-th disjunct. -/
def atomAt (d j : ℕ) : SREAtom := (queryAt I d).atoms.getD j ⟨0, [], 0⟩

/-- The `f`-th factor of the label of an atom. -/
def factorAt (d j f : ℕ) : SREFactor := (atomAt I d j).label.getD f (.alt [])

/-- The `o`-th letter of a factor. -/
def letterAt (d j f o : ℕ) : ℕ := (factorLetters (factorAt I d j f)).getD o 0

/-- The capped bound: `min k (size I)`, written in unary. -/
def kcap : ℕ := min I.k (size I)

end Lookup

/-- The variables of an input CRPQ, without repetition. -/
def varsOf (γ : SRECRPQ) : List ℕ :=
  (γ.outputs ++ γ.atoms.flatMap fun α => [α.src, α.tgt]).dedup

/-- A variable and the binary digits of its name. -/
def varBlock (d x : ℕ) : List Node :=
  Node.var d x :: (List.range (bitLen x)).map (Node.vdigit d x)

/-- A letter occurrence and the binary digits of the index of its letter. -/
def occBlock (I : Instance) (d j f o : ℕ) : List Node :=
  Node.occ d j f o :: (List.range (bitLen (letterAt I d j f o))).map (Node.odigit d j f o)

/-- A factor and its occurrences. -/
def facBlock (I : Instance) (d j f : ℕ) : List Node :=
  Node.fac d j f ::
    (List.range (factorLetters (factorAt I d j f)).length).flatMap (occBlock I d j f)

/-- An atom and its factors. -/
def atomBlock (I : Instance) (d j : ℕ) : List Node :=
  Node.atom d j :: (List.range (atomAt I d j).label.length).flatMap (facBlock I d j)

/-- A disjunct, its variables, its output positions and its atoms. -/
def disjBlock (I : Instance) (d : ℕ) : List Node :=
  Node.disj d :: ((varsOf (queryAt I d)).flatMap (varBlock d) ++
    (List.range (queryAt I d).outputs.length).map (Node.out d) ++
    (List.range (queryAt I d).atoms.length).flatMap (atomBlock I d))

/-- The elements of the encoding of an instance, in the order of the
structure. -/
def nodes (I : Instance) : List Node :=
  (List.range I.alphabetSize).map Node.letter ++ (List.range (kcap I)).map Node.kunit ++
    (List.range I.query.length).flatMap (disjBlock I)

/-- The sort of an element. -/
def sortOf : Node → Fin 9
  | .letter _ => 0
  | .kunit _ => 1
  | .disj _ => 2
  | .var _ _ => 3
  | .out _ _ => 4
  | .atom _ _ => 5
  | .fac _ _ _ => 6
  | .occ _ _ _ _ => 7
  | .vdigit _ _ _ => 8
  | .odigit _ _ _ _ _ => 8

/-- `plus` on elements. -/
def nodePlus (I : Instance) : Node → Bool
  | .fac d j f => isPlus (factorAt I d j f)
  | _ => false

/-- `one` on elements: the binary digits of the names. -/
def nodeOne (I : Instance) : Node → Bool
  | .vdigit _ x i => x.testBit i
  | .odigit d j f o i => (letterAt I d j f o).testBit i
  | _ => false

/-- `own` on elements. -/
def nodeOwn : Node → Node → Bool
  | .var d _, .disj d' => d == d'
  | .out d _, .disj d' => d == d'
  | .atom d _, .disj d' => d == d'
  | .fac d j _, .atom d' j' => d == d' && j == j'
  | .occ d j f _, .fac d' j' f' => d == d' && j == j' && f == f'
  | .vdigit d x _, .var d' x' => d == d' && x == x'
  | .odigit d j f o _, .occ d' j' f' o' => d == d' && j == j' && f == f' && o == o'
  | _, _ => false

/-- `ptr` on elements. -/
def nodePtr (I : Instance) : Node → Node → Bool
  | .out d p, .var d' x => d == d' && (queryAt I d).outputs.getD p 0 == x
  | _, _ => false

/-- `src` on elements. -/
def nodeSrc (I : Instance) : Node → Node → Bool
  | .atom d j, .var d' x => d == d' && (atomAt I d j).src == x
  | _, _ => false

/-- `tgt` on elements. -/
def nodeTgt (I : Instance) : Node → Node → Bool
  | .atom d j, .var d' x => d == d' && (atomAt I d j).tgt == x
  | _, _ => false

/-- `lab` on elements: only letters of the alphabet are pointed to. -/
def nodeLab (I : Instance) : Node → Node → Bool
  | .occ d j f o, .letter a => letterAt I d j f o == a && decide (a < I.alphabetSize)
  | _, _ => false

/-- The encoder: the relations of the encoded instance, on the positions of
`nodes I`; `lt` is the order of the positions. -/
def encRel (I : Instance) {m : ℕ} (R : Language.crpqMin.Relations m) :
    (Fin m → Fin (nodes I).length) → Bool :=
  match m, R with
  | _, .lt => fun x => decide (x 0 < x 1)
  | _, .letter => fun x => sortOf (nodes I)[x 0] == 0
  | _, .kunit => fun x => sortOf (nodes I)[x 0] == 1
  | _, .disj => fun x => sortOf (nodes I)[x 0] == 2
  | _, .var => fun x => sortOf (nodes I)[x 0] == 3
  | _, .out => fun x => sortOf (nodes I)[x 0] == 4
  | _, .atom => fun x => sortOf (nodes I)[x 0] == 5
  | _, .fac => fun x => sortOf (nodes I)[x 0] == 6
  | _, .occ => fun x => sortOf (nodes I)[x 0] == 7
  | _, .digit => fun x => sortOf (nodes I)[x 0] == 8
  | _, .plus => fun x => nodePlus I (nodes I)[x 0]
  | _, .one => fun x => nodeOne I (nodes I)[x 0]
  | _, .own => fun x => nodeOwn (nodes I)[x 0] (nodes I)[x 1]
  | _, .ptr => fun x => nodePtr I (nodes I)[x 0] (nodes I)[x 1]
  | _, .src => fun x => nodeSrc I (nodes I)[x 0] (nodes I)[x 1]
  | _, .tgt => fun x => nodeTgt I (nodes I)[x 0] (nodes I)[x 1]
  | _, .lab => fun x => nodeLab I (nodes I)[x 0] (nodes I)[x 1]

/-- The elements present in the encoding of `I`. -/
def Valid (I : Instance) : Node → Prop
  | .letter a => a < I.alphabetSize
  | .kunit i => i < kcap I
  | .disj d => d < I.query.length
  | .var d x => d < I.query.length ∧ x ∈ varsOf (queryAt I d)
  | .vdigit d x i => d < I.query.length ∧ x ∈ varsOf (queryAt I d) ∧ i < bitLen x
  | .out d p => d < I.query.length ∧ p < (queryAt I d).outputs.length
  | .atom d j => d < I.query.length ∧ j < (queryAt I d).atoms.length
  | .fac d j f => d < I.query.length ∧ j < (queryAt I d).atoms.length ∧
      f < (atomAt I d j).label.length
  | .occ d j f o => d < I.query.length ∧ j < (queryAt I d).atoms.length ∧
      f < (atomAt I d j).label.length ∧ o < (factorLetters (factorAt I d j f)).length
  | .odigit d j f o i => d < I.query.length ∧ j < (queryAt I d).atoms.length ∧
      f < (atomAt I d j).label.length ∧ o < (factorLetters (factorAt I d j f)).length ∧
      i < bitLen (letterAt I d j f o)

theorem mem_nodes (I : Instance) (u : Node) : u ∈ nodes I ↔ Valid I u := by
  cases u <;> simp [nodes, disjBlock, atomBlock, facBlock, occBlock, varBlock, Valid]


/-! ### The elements of an encoding are pairwise distinct -/

/-- The kind of an element (finer than its sort). -/
def kindOf : Node → ℕ
  | .letter _ => 0
  | .kunit _ => 1
  | .disj _ => 2
  | .var _ _ => 3
  | .out _ _ => 4
  | .atom _ _ => 5
  | .fac _ _ _ => 6
  | .occ _ _ _ _ => 7
  | .odigit _ _ _ _ _ => 8
  | .vdigit _ _ _ => 9

/-- The disjunct of an element. -/
def dOf : Node → ℕ
  | .letter _ => 0
  | .kunit _ => 0
  | .disj d => d
  | .var d _ => d
  | .vdigit d _ _ => d
  | .out d _ => d
  | .atom d _ => d
  | .fac d _ _ => d
  | .occ d _ _ _ => d
  | .odigit d _ _ _ _ => d

/-- The variable of an element. -/
def xOf : Node → ℕ
  | .var _ x => x
  | .vdigit _ x _ => x
  | _ => 0

/-- The atom of an element. -/
def jOf : Node → ℕ
  | .atom _ j => j
  | .fac _ j _ => j
  | .occ _ j _ _ => j
  | .odigit _ j _ _ _ => j
  | _ => 0

/-- The factor of an element. -/
def fOf : Node → ℕ
  | .fac _ _ f => f
  | .occ _ _ f _ => f
  | .odigit _ _ f _ _ => f
  | _ => 0

/-- The occurrence of an element. -/
def oOf : Node → ℕ
  | .occ _ _ _ o => o
  | .odigit _ _ _ o _ => o
  | _ => 0

theorem nodup_flatMap_tag {α : Type} {l : List α} (hl : l.Nodup) {f : α → List Node}
    (g : Node → α) (hg : ∀ a ∈ l, ∀ u ∈ f a, g u = a) (hf : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨hf, hl.imp_of_mem fun ha hb hab u hu1 hu2 =>
    hab ((hg _ ha u hu1).symm.trans (hg _ hb u hu2))⟩

theorem disjoint_of_pred {l₁ l₂ : List Node} (P : Node → Prop) (h₁ : ∀ u ∈ l₁, P u)
    (h₂ : ∀ u ∈ l₂, ¬P u) : l₁.Disjoint l₂ :=
  fun u hu₁ hu₂ => h₂ u hu₂ (h₁ u hu₁)

variable (I : Instance)

theorem occBlock_nodup (d j f o : ℕ) : (occBlock I d j f o).Nodup := by
  simp only [occBlock, List.nodup_cons, List.mem_map, List.mem_range, reduceCtorEq, and_false,
    exists_false, not_false_eq_true, true_and]
  exact List.nodup_range.map fun a b h => by simpa using h

theorem facBlock_nodup (d j f : ℕ) : (facBlock I d j f).Nodup := by
  rw [facBlock, List.nodup_cons]
  refine ⟨by simp [occBlock], nodup_flatMap_tag List.nodup_range oOf ?_ fun o _ => occBlock_nodup I d j f o⟩
  intro o _ u hu
  simp only [occBlock, List.mem_cons, List.mem_map] at hu
  rcases hu with rfl | ⟨i, -, rfl⟩ <;> rfl

theorem atomBlock_nodup (d j : ℕ) : (atomBlock I d j).Nodup := by
  rw [atomBlock, List.nodup_cons]
  refine ⟨by simp [facBlock, occBlock], nodup_flatMap_tag List.nodup_range fOf ?_
    fun f _ => facBlock_nodup I d j f⟩
  intro f _ u hu
  simp only [facBlock, occBlock, List.mem_cons, List.mem_flatMap, List.mem_map] at hu
  rcases hu with rfl | ⟨o, -, rfl | ⟨i, -, rfl⟩⟩ <;> rfl

theorem disjBlock_nodup (d : ℕ) : (disjBlock I d).Nodup := by
  rw [disjBlock, List.nodup_cons]
  refine ⟨by simp [varBlock, atomBlock, facBlock, occBlock], ?_⟩
  have hv : ((varsOf (queryAt I d)).flatMap (varBlock d)).Nodup := by
    refine nodup_flatMap_tag (List.nodup_dedup _) xOf ?_ fun x _ => ?_
    · intro x _ u hu
      simp only [varBlock, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨i, -, rfl⟩ <;> rfl
    · simp only [varBlock, List.nodup_cons, List.mem_map, reduceCtorEq, and_false,
        exists_false, not_false_eq_true, true_and]
      exact List.nodup_range.map fun a b h => by simpa using h
  have ho : ((List.range (queryAt I d).outputs.length).map (Node.out d)).Nodup :=
    List.nodup_range.map fun a b h => by simpa using h
  have ha : ((List.range (queryAt I d).atoms.length).flatMap (atomBlock I d)).Nodup := by
    refine nodup_flatMap_tag List.nodup_range jOf ?_ fun j _ => atomBlock_nodup I d j
    intro j _ u hu
    simp only [atomBlock, facBlock, occBlock, List.mem_cons, List.mem_flatMap,
      List.mem_map] at hu
    rcases hu with rfl | ⟨f, -, rfl | ⟨o, -, rfl | ⟨i, -, rfl⟩⟩⟩ <;> rfl
  have hvk : ∀ u ∈ (varsOf (queryAt I d)).flatMap (varBlock d), kindOf u = 3 ∨ kindOf u = 9 := by
    intro u hu
    simp only [varBlock, List.mem_flatMap, List.mem_cons, List.mem_map] at hu
    obtain ⟨x, -, rfl | ⟨i, -, rfl⟩⟩ := hu <;> simp [kindOf]
  have hok : ∀ u ∈ (List.range (queryAt I d).outputs.length).map (Node.out d), kindOf u = 4 := by
    intro u hu
    simp only [List.mem_map] at hu
    obtain ⟨p, -, rfl⟩ := hu; rfl
  have hak : ∀ u ∈ (List.range (queryAt I d).atoms.length).flatMap (atomBlock I d),
      5 ≤ kindOf u ∧ kindOf u ≤ 8 := by
    intro u hu
    simp only [atomBlock, facBlock, occBlock, List.mem_cons, List.mem_flatMap,
      List.mem_map] at hu
    obtain ⟨j, -, rfl | ⟨f, -, rfl | ⟨o, -, rfl | ⟨i, -, rfl⟩⟩⟩⟩ := hu <;> simp [kindOf]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hv, ho, fun a ha b hb hab => ?_⟩, ha, fun a ha b hb hab => ?_⟩
  · subst hab; have := hvk a ha; have := hok a hb; omega
  · subst hab
    have := hak a hb
    rcases List.mem_append.mp ha with h | h
    · have := hvk a h; omega
    · have := hok a h; omega

theorem nodes_nodup : (nodes I).Nodup := by
  have hb : ((List.range I.query.length).flatMap (disjBlock I)).Nodup := by
    refine nodup_flatMap_tag List.nodup_range dOf ?_ fun d _ => disjBlock_nodup I d
    intro d _ u hu
    simp only [disjBlock, varBlock, atomBlock, facBlock, occBlock, List.mem_cons,
      List.mem_append, List.mem_flatMap, List.mem_map] at hu
    rcases hu with rfl | ((⟨x, -, rfl | ⟨i, -, rfl⟩⟩ | ⟨p, -, rfl⟩) |
      ⟨j, -, rfl | ⟨f, -, rfl | ⟨o, -, rfl | ⟨i, -, rfl⟩⟩⟩⟩) <;> rfl
  have hbk : ∀ u ∈ (List.range I.query.length).flatMap (disjBlock I), 2 ≤ kindOf u := by
    intro u hu
    simp only [disjBlock, varBlock, atomBlock, facBlock, occBlock, List.mem_cons,
      List.mem_append, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨d, -, rfl | ((⟨x, -, rfl | ⟨i, -, rfl⟩⟩ | ⟨p, -, rfl⟩) |
      ⟨j, -, rfl | ⟨f, -, rfl | ⟨o, -, rfl | ⟨i, -, rfl⟩⟩⟩⟩)⟩ <;> simp [kindOf]
  rw [nodes, List.nodup_append, List.nodup_append]
  refine ⟨⟨List.nodup_range.map fun a b h => by simpa using h,
    List.nodup_range.map fun a b h => by simpa using h, ?_⟩, hb, ?_⟩
  · intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨a, -, rfl⟩ := ha
    obtain ⟨b, -, rfl⟩ := hb
    exact absurd hab (by simp)
  · intro a ha b hb hab
    subst hab
    have := hbk a hb
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp [kindOf] at this


theorem map_range_getD {β γ : Type} (l : List β) (b : β) (f : β → γ) :
    (List.range l.length).map (fun i => f (l.getD i b)) = l.map f := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h₁)]

theorem sum_range_getD {β : Type} (l : List β) (b : β) (f : β → ℕ) :
    ((List.range l.length).map (fun i => f (l.getD i b))).sum = (l.map f).sum := by
  rw [map_range_getD]

/-! ### Size bounds -/

section Size

/-- The number of elements encoding a factor. -/
def facLen (fct : SREFactor) : ℕ := 1 + ((factorLetters fct).map fun a => 1 + bitLen a).sum

/-- The number of elements encoding an atom. -/
def atomLen (α : SREAtom) : ℕ := 1 + (α.label.map facLen).sum

/-- The number of elements encoding the variables of a disjunct. -/
def varsLen (γ : SRECRPQ) : ℕ := ((varsOf γ).map fun x => 1 + bitLen x).sum

/-- The number of elements encoding a disjunct. -/
def blockLen (γ : SRECRPQ) : ℕ := 1 + varsLen γ + γ.outputs.length + (γ.atoms.map atomLen).sum

variable (I : Instance)

theorem length_occBlock (d j f o : ℕ) :
    (occBlock I d j f o).length = 1 + bitLen (letterAt I d j f o) := by
  simp [occBlock]; omega

theorem length_facBlock (d j f : ℕ) : (facBlock I d j f).length = facLen (factorAt I d j f) := by
  rw [facBlock, List.length_cons, List.length_flatMap, facLen,
    ← sum_range_getD (factorLetters (factorAt I d j f)) 0 (fun a => 1 + bitLen a)]
  simp only [length_occBlock]
  rw [Nat.add_comm]; rfl

theorem length_atomBlock (d j : ℕ) : (atomBlock I d j).length = atomLen (atomAt I d j) := by
  rw [atomBlock, List.length_cons, List.length_flatMap, atomLen,
    ← sum_range_getD (atomAt I d j).label (.alt []) facLen]
  simp only [length_facBlock]
  rw [Nat.add_comm]; rfl

theorem length_varBlock (d x : ℕ) : (varBlock d x).length = 1 + bitLen x := by
  simp [varBlock]; omega

theorem length_disjBlock (d : ℕ) : (disjBlock I d).length = blockLen (queryAt I d) := by
  rw [disjBlock, List.length_cons, List.length_append, List.length_append, List.length_flatMap,
    List.length_map, List.length_range, List.length_flatMap, blockLen, varsLen,
    ← sum_range_getD (queryAt I d).atoms ⟨0, [], 0⟩ atomLen]
  simp only [length_atomBlock, length_varBlock]
  have : (List.map (fun j => atomLen (atomAt I d j)) (List.range (queryAt I d).atoms.length)) =
      (List.map (fun i => atomLen ((queryAt I d).atoms.getD i ⟨0, [], 0⟩))
        (List.range (queryAt I d).atoms.length)) := rfl
  rw [this]; omega

theorem length_nodes :
    (nodes I).length = I.alphabetSize + kcap I + (I.query.map blockLen).sum := by
  rw [nodes, List.length_append, List.length_append, List.length_map, List.length_map,
    List.length_range, List.length_range, List.length_flatMap,
    ← sum_range_getD I.query ⟨[], []⟩ blockLen]
  simp only [length_disjBlock]
  rfl

theorem one_le_bitLen (x : ℕ) : 1 ≤ bitLen x := by simp [bitLen]

theorem sum_one_add_bitLen (l : List ℕ) :
    (l.map fun a => 1 + bitLen a).sum ≤ 2 * (l.map bitLen).sum := by
  rw [List.sum_map_add]
  have h := List.length_le_sum_of_one_le (l.map bitLen) (by
    intro i hi; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hi; exact one_le_bitLen a)
  simp only [List.length_map] at h
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  omega

theorem facLen_le (fct : SREFactor) : facLen fct ≤ 2 * fct.size := by
  cases fct with
  | plus a => simp [facLen, factorLetters, SREFactor.size]; omega
  | alt as =>
    have := sum_one_add_bitLen as
    simp only [facLen, factorLetters, SREFactor.size]; omega

theorem size_le_facLen (fct : SREFactor) : fct.size ≤ facLen fct := by
  cases fct with
  | plus a => simp [facLen, factorLetters, SREFactor.size]
  | alt as =>
    simp only [facLen, factorLetters, SREFactor.size]
    have := List.sum_le_sum (l := as) (f := bitLen) (g := fun a => 1 + bitLen a) (by intros; omega)
    omega

theorem atomLen_le (α : SREAtom) : atomLen α ≤ 2 * sreSize α.label := by
  have := List.sum_le_sum (l := α.label) (f := facLen) (g := fun f => 2 * f.size)
    (fun f _ => facLen_le f)
  rw [List.sum_map_mul_left] at this
  simp only [atomLen, sreSize]; omega

theorem sreSize_le (α : SREAtom) : sreSize α.label ≤ atomLen α := by
  have := List.sum_le_sum (l := α.label) (f := SREFactor.size) (g := facLen)
    (fun f _ => size_le_facLen f)
  simp only [atomLen, sreSize]; omega

theorem varsLen_le (γ : SRECRPQ) : varsLen γ ≤ (γ.outputs.map fun x => 1 + bitLen x).sum +
    (γ.atoms.map fun α => (1 + bitLen α.src) + (1 + bitLen α.tgt)).sum := by
  have h := ((List.dedup_sublist (γ.outputs ++ γ.atoms.flatMap fun α => [α.src, α.tgt])).map
    (fun x => 1 + bitLen x)).sum_le_sum (fun _ _ => Nat.zero_le _)
  refine h.trans (le_of_eq ?_)
  rw [List.map_append, List.sum_append]
  congr 1
  clear h
  induction γ.atoms with
  | nil => rfl
  | cons α l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp

theorem bitLen_le_varsLen {γ : SRECRPQ} {x : ℕ} (hx : x ∈ varsOf γ) : bitLen x ≤ varsLen γ := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => 1 + bitLen x) hx)
  simp only [varsLen]; omega

theorem blockLen_le (γ : SRECRPQ) : blockLen γ ≤ 3 * γ.size := by
  have hv := varsLen_le γ
  have ho : γ.outputs.length ≤ (γ.outputs.map bitLen).sum := by
    have := List.length_le_sum_of_one_le (γ.outputs.map bitLen) (by
      intro i hi; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hi; exact one_le_bitLen a)
    simpa using this
  have h1 := sum_one_add_bitLen γ.outputs
  have h2 := List.sum_le_sum (l := γ.atoms)
    (f := fun α => ((1 + bitLen α.src) + (1 + bitLen α.tgt)) + atomLen α)
    (g := fun α => 2 * α.size) (fun α _ => by
      have := atomLen_le α; simp only [SREAtom.size]; omega)
  rw [List.sum_map_add, List.sum_map_mul_left] at h2
  simp only [blockLen, SRECRPQ.size]; omega

theorem kcap_le : kcap I ≤ size I := min_le_right _ _

theorem sum_size_le : (I.query.map SRECRPQ.size).sum ≤ size I := by
  simp only [size]; omega

theorem length_nodes_le : (nodes I).length ≤ 5 * (size I + 1) := by
  rw [length_nodes]
  have h := List.sum_le_sum (l := I.query) (f := blockLen) (g := fun γ => 3 * γ.size)
    (fun γ _ => blockLen_le γ)
  rw [List.sum_map_mul_left] at h
  have := kcap_le I
  have := sum_size_le I
  have : I.alphabetSize ≤ size I := by simp only [size]; omega
  omega

theorem size_le_blockLen (γ : SRECRPQ) : γ.size ≤ 3 * blockLen γ * (blockLen γ + 1) := by
  set B := blockLen γ with hB
  have hvB : varsLen γ ≤ B := by simp only [hB, blockLen]; omega
  have hoB : γ.outputs.length ≤ B := by simp only [hB, blockLen]; omega
  have haB : (γ.atoms.map atomLen).sum ≤ B := by simp only [hB, blockLen]; omega
  have hA : γ.atoms.length ≤ (γ.atoms.map atomLen).sum := by
    have := List.length_le_sum_of_one_le (γ.atoms.map atomLen) (by
      intro i hi; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hi; simp [atomLen])
    simpa using this
  have hO : (γ.outputs.map bitLen).sum ≤ γ.outputs.length * B := by
    have := List.sum_le_length_nsmul (γ.outputs.map bitLen) B (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact (bitLen_le_varsLen (by simp [varsOf, hx])).trans hvB)
    simpa using this
  have hS : (γ.atoms.map SREAtom.size).sum ≤ 2 * (γ.atoms.map atomLen).sum +
      γ.atoms.length * (2 * B) := by
    have h := List.sum_le_sum (l := γ.atoms) (f := SREAtom.size)
      (g := fun α => 2 * atomLen α + 2 * B) (fun α hα => by
        have h1 := sreSize_le α
        have hs : bitLen α.src ≤ B := (bitLen_le_varsLen (γ := γ) (by
          simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨α, hα, by simp⟩)).trans hvB
        have ht : bitLen α.tgt ≤ B := (bitLen_le_varsLen (γ := γ) (by
          simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨α, hα, by simp⟩)).trans hvB
        have : 1 ≤ atomLen α := by simp [atomLen]
        simp only [SREAtom.size]; omega)
    rw [List.sum_map_add, List.sum_map_mul_left] at h
    simpa using h
  have hB1 : 1 ≤ B := by simp only [hB, blockLen]; omega
  have e1 : γ.outputs.length * B ≤ B * B := Nat.mul_le_mul_right _ hoB
  have e2 : γ.atoms.length * (2 * B) ≤ B * (2 * B) := Nat.mul_le_mul_right _ (hA.trans haB)
  simp only [SRECRPQ.size]
  nlinarith

theorem bitLen_k_le : bitLen I.k ≤ kcap I + 1 := by
  unfold kcap
  by_cases hk : I.k ≤ size I
  · rw [min_eq_left hk]
    simp only [bitLen]
    have := Nat.log_le_self 2 I.k
    omega
  · rw [min_eq_right (by omega)]
    simp only [size]; omega

theorem size_le_length_nodes : size I ≤ 5 * ((nodes I).length + 1) ^ 2 := by
  set M := (nodes I).length with hM
  have hlen := length_nodes I
  have hsum : (I.query.map SRECRPQ.size).sum ≤ 3 * (M + 1) * (I.query.map blockLen).sum := by
    have h := List.sum_le_sum (l := I.query) (f := SRECRPQ.size)
      (g := fun γ => 3 * (M + 1) * blockLen γ) (fun γ hγ => by
        have h1 := size_le_blockLen γ
        have h2 : blockLen γ ≤ M := by
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := blockLen) hγ); omega
        calc γ.size ≤ 3 * blockLen γ * (blockLen γ + 1) := h1
          _ ≤ 3 * blockLen γ * (M + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * (M + 1) * blockLen γ := by ring)
    rwa [List.sum_map_mul_left] at h
  have hk := bitLen_k_le I
  have hBM : (I.query.map blockLen).sum ≤ M := by omega
  have : 3 * (M + 1) * (I.query.map blockLen).sum ≤ 3 * (M + 1) * M :=
    Nat.mul_le_mul_left _ hBM
  simp only [size]
  nlinarith

end Size

/-- The encoding of concrete instances. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ I := Fin (nodes I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R := encRel I R
  card_le := Encoding.linear_bound (c := 5) fun I => by
    simpa [Nat.card_eq_fintype_card] using length_nodes_le I
  le_card := ⟨5, 2, fun I => by
    simpa [Nat.card_eq_fintype_card] using size_le_length_nodes I⟩

theorem encoding_size (q : Param) : (encoding q).size = size := rfl

/-! ## Well-formedness -/

section WF

variable (A : Type) [Language.crpqMin.Structure A]

/-- `x` has the `i`-th sort. -/
def Srt {A : Type} [Language.crpqMin.Structure A] (i : Fin 9) (x : A) : Prop :=
  RelMap (sortSym i) ![x]

/-- `lt` is a strict linear order. -/
def WFOrder : Prop :=
  (∀ x : A, ¬CMLt x x) ∧ (∀ x y z : A, CMLt x y → CMLt y z → CMLt x z) ∧
    ∀ x y : A, CMLt x y ∨ x = y ∨ CMLt y x

/-- Every element has exactly one sort. -/
def WFSorts : Prop :=
  ∀ x : A, (∃ i, Srt i x) ∧ ∀ i j, Srt i x → Srt j x → i = j

/-- The relations are well-typed. -/
def WFTyping : Prop :=
  (∀ x : A, CMPlus x → CMFac x) ∧ (∀ x : A, CMOne x → CMDigit x) ∧
  (∀ x y : A, CMOwn x y → ((CMVar x ∨ CMOut x ∨ CMAtom x) ∧ CMDisj y) ∨ (CMFac x ∧ CMAtom y) ∨
    (CMOcc x ∧ CMFac y) ∨ (CMDigit x ∧ (CMVar y ∨ CMOcc y))) ∧
  (∀ x y : A, CMPtr x y → CMOut x ∧ CMVar y ∧ ∃ d, CMOwn x d ∧ CMOwn y d) ∧
  (∀ x y : A, CMSrc x y → CMAtom x ∧ CMVar y ∧ ∃ d, CMOwn x d ∧ CMOwn y d) ∧
  (∀ x y : A, CMTgt x y → CMAtom x ∧ CMVar y ∧ ∃ d, CMOwn x d ∧ CMOwn y d) ∧
  (∀ x y : A, CMLab x y → CMOcc x ∧ CMLetter y)

/-- Owners, output variables, sources and targets are unique and exist,
letters of occurrences are unique, and a factor `a⁺` has exactly one
occurrence. -/
def WFFunctional : Prop :=
  (∀ x : A, (CMVar x ∨ CMOut x ∨ CMAtom x ∨ CMFac x ∨ CMOcc x ∨ CMDigit x) →
    ∃ y, CMOwn x y ∧ ∀ z, CMOwn x z → z = y) ∧
  (∀ x : A, CMOut x → ∃ y, CMPtr x y ∧ ∀ z, CMPtr x z → z = y) ∧
  (∀ x : A, CMAtom x → ∃ y, CMSrc x y ∧ ∀ z, CMSrc x z → z = y) ∧
  (∀ x : A, CMAtom x → ∃ y, CMTgt x y ∧ ∀ z, CMTgt x z → z = y) ∧
  (∀ x y z : A, CMLab x y → CMLab x z → y = z) ∧
  (∀ x : A, CMPlus x → ∃ o, (CMOcc o ∧ CMOwn o x) ∧ ∀ o', CMOcc o' → CMOwn o' x → o' = o)

/-- The first-order sentence of `WFOrder`. -/
noncomputable def wfOrderSentence : Language.crpqMin.Sentence :=
  fo% (∀ x, ¬ cmLt(x, x)) ∧ (∀ x, ∀ y, ∀ z, cmLt(x, y) → cmLt(y, z) → cmLt(x, z)) ∧
    ∀ x y, cmLt(x, y) ∨ x ≐ y ∨ cmLt(y, x)

/-- The first-order sentence of `WFSorts`. -/
noncomputable def wfSortsSentence : Language.crpqMin.Sentence :=
  fo% ∀ x, (⋁ i : Fin 9, (sortSym i)(x)) ∧
    ⋀ i : Fin 9, ⋀ j : Fin 9, (sortSym i)(x) → (sortSym j)(x) → (if i = j then ⊤ᶠ else ⊥ᶠ)

/-- The first-order sentence of `WFTyping`. -/
noncomputable def wfTypingSentence : Language.crpqMin.Sentence :=
  fo% (∀ x, cmPlus(x) → cmFac(x)) ∧ (∀ x, cmOne(x) → cmDigit(x)) ∧
    (∀ x y, cmOwn(x, y) → ((cmVar(x) ∨ cmOut(x) ∨ cmAtom(x)) ∧ cmDisj(y)) ∨
      (cmFac(x) ∧ cmAtom(y)) ∨ (cmOcc(x) ∧ cmFac(y)) ∨ (cmDigit(x) ∧ (cmVar(y) ∨ cmOcc(y)))) ∧
    (∀ x y, cmPtr(x, y) → cmOut(x) ∧ cmVar(y) ∧ ∃ d, cmOwn(x, d) ∧ cmOwn(y, d)) ∧
    (∀ x y, cmSrc(x, y) → cmAtom(x) ∧ cmVar(y) ∧ ∃ d, cmOwn(x, d) ∧ cmOwn(y, d)) ∧
    (∀ x y, cmTgt(x, y) → cmAtom(x) ∧ cmVar(y) ∧ ∃ d, cmOwn(x, d) ∧ cmOwn(y, d)) ∧
    ∀ x y, cmLab(x, y) → cmOcc(x) ∧ cmLetter(y)

/-- The first-order sentence of `WFFunctional`. -/
noncomputable def wfFunctionalSentence : Language.crpqMin.Sentence :=
  fo% (∀ x, (cmVar(x) ∨ cmOut(x) ∨ cmAtom(x) ∨ cmFac(x) ∨ cmOcc(x) ∨ cmDigit(x)) →
      ∃ y, cmOwn(x, y) ∧ ∀ z, cmOwn(x, z) → z ≐ y) ∧
    (∀ x, cmOut(x) → ∃ y, cmPtr(x, y) ∧ ∀ z, cmPtr(x, z) → z ≐ y) ∧
    (∀ x, cmAtom(x) → ∃ y, cmSrc(x, y) ∧ ∀ z, cmSrc(x, z) → z ≐ y) ∧
    (∀ x, cmAtom(x) → ∃ y, cmTgt(x, y) ∧ ∀ z, cmTgt(x, z) → z ≐ y) ∧
    (∀ x, ∀ y, ∀ z, cmLab(x, y) → cmLab(x, z) → y ≐ z) ∧
    ∀ x, cmPlus(x) → ∃ o, (cmOcc(o) ∧ cmOwn(o, x)) ∧ ∀ p, cmOcc(p) → cmOwn(p, x) → p ≐ o

variable {A}

omit [Language.crpqMin.Structure A] in
@[simp] theorem forall_fin1 {P : (Fin 1 → A) → Prop} : (∀ i, P i) ↔ ∀ a, P (fun _ => a) :=
  ⟨fun h _ => h _, fun h i => by
    have e : i = fun _ => i 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [e]; exact h _⟩

omit [Language.crpqMin.Structure A] in
@[simp] theorem exists_fin1 {P : (Fin 1 → A) → Prop} : (∃ i, P i) ↔ ∃ a, P (fun _ => a) :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by
    have e : i = fun _ => i 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [e] at h; exact h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem realize_wfOrder : A ⊨ wfOrderSentence ↔ WFOrder A := by
  simp [wfOrderSentence, WFOrder, Sentence.Realize, Formula.realize_iAlls,
    Fin.forall_fin_succ_pi, CMLt]

omit [Language.crpqMin.Structure A] in
theorem realize_ite_formula {α : Type} [Language.crpqMin.Structure A] (c : Prop) [Decidable c]
    (φ ψ : Language.crpqMin.Formula α) (v : α → A) :
    (if c then φ else ψ).Realize v ↔ if c then φ.Realize v else ψ.Realize v := by
  split_ifs <;> rfl

theorem realize_wfSorts : A ⊨ wfSortsSentence ↔ WFSorts A := by
  simp [wfSortsSentence, WFSorts, Sentence.Realize, Formula.realize_iAlls, Srt,
    realize_ite_formula]

theorem realize_wfTyping : A ⊨ wfTypingSentence ↔ WFTyping A := by
  simp [wfTypingSentence, WFTyping, Sentence.Realize, Formula.realize_iAlls,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, CMPlus, CMFac, CMOne, CMDigit, CMOwn, CMVar,
    CMOut, CMAtom, CMDisj, CMOcc, CMPtr, CMSrc, CMTgt, CMLab, CMLetter]

theorem realize_wfFunctional : A ⊨ wfFunctionalSentence ↔ WFFunctional A := by
  simp [wfFunctionalSentence, WFFunctional, Sentence.Realize, Formula.realize_iAlls,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, CMPlus, CMFac, CMDigit, CMOwn, CMVar,
    CMOut, CMAtom, CMOcc, CMPtr, CMSrc, CMTgt, CMLab]

end WF


/-- The well-formedness sentence: `lt` is a strict linear order, every element
has exactly one sort, the relations are well-typed, and the relations that
are functions in the encoding of an instance are functions. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  wfOrderSentence ⊓ wfSortsSentence ⊓ wfTypingSentence ⊓ wfFunctionalSentence

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem wellFormed_iff (q : Param) (A : Type) [Language.crpqMin.Structure A] :
    wellFormed q A ↔ WFOrder A ∧ WFSorts A ∧ WFTyping A ∧ WFFunctional A := by
  change A ⊨ wfSentence q ↔ _
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  rw [← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize,
    realize_wfOrder, realize_wfSorts, realize_wfTyping, realize_wfFunctional]
  tauto

/-! ### Encoded instances are well formed -/

section EncWF

variable (I : Instance)

/-- The element at a position of the encoding. -/
def nd (x : Fin (nodes I).length) : Node := (nodes I)[x]

theorem valid_nd (x : Fin (nodes I).length) : Valid I (nd I x) :=
  (mem_nodes I _).mp (List.getElem_mem _)

theorem exists_nd {u : Node} (hu : Valid I u) : ∃ y : Fin (nodes I).length, nd I y = u := by
  obtain ⟨i, h, e⟩ := List.mem_iff_getElem.mp ((mem_nodes I u).mpr hu)
  exact ⟨⟨i, h⟩, e⟩

theorem nd_inj {y z : Fin (nodes I).length} (h : nd I y = nd I z) : y = z :=
  Fin.ext ((nodes_nodup I).getElem_inj_iff.mp h)

/-- The owner of an element. -/
def parentOf : Node → Node
  | .var d _ => .disj d
  | .out d _ => .disj d
  | .atom d _ => .disj d
  | .fac d j _ => .atom d j
  | .occ d j f _ => .fac d j f
  | .vdigit d x _ => .var d x
  | .odigit d j f o _ => .occ d j f o
  | u => u

theorem nodeOwn_iff {u w : Node} (hu : 3 ≤ (sortOf u).val) :
    nodeOwn u w = true ↔ w = parentOf u := by
  cases u <;> cases w <;> simp_all [nodeOwn, parentOf, sortOf] <;> omega

theorem valid_parentOf {u : Node} (hu : Valid I u) : Valid I (parentOf u) := by
  cases u <;> simp_all [Valid, parentOf]

theorem nodeOwn_typing (u w : Node) (h : nodeOwn u w = true) :
    ((sortOf u = 3 ∨ sortOf u = 4 ∨ sortOf u = 5) ∧ sortOf w = 2) ∨
      (sortOf u = 6 ∧ sortOf w = 5) ∨ (sortOf u = 7 ∧ sortOf w = 6) ∨
      (sortOf u = 8 ∧ (sortOf w = 3 ∨ sortOf w = 7)) := by
  cases u <;> cases w <;> simp_all [nodeOwn, sortOf]

theorem output_mem_varsOf (γ : SRECRPQ) {p : ℕ} (hp : p < γ.outputs.length) :
    γ.outputs.getD p 0 ∈ varsOf γ := by
  rw [List.getD_eq_getElem _ _ hp]
  simp only [varsOf, List.mem_dedup, List.mem_append]
  exact Or.inl (List.getElem_mem _)

theorem src_mem_varsOf (γ : SRECRPQ) {j : ℕ} (hj : j < γ.atoms.length) :
    (γ.atoms.getD j ⟨0, [], 0⟩).src ∈ varsOf γ := by
  rw [List.getD_eq_getElem _ _ hj]
  simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨γ.atoms[j], List.getElem_mem _, by simp⟩

theorem tgt_mem_varsOf (γ : SRECRPQ) {j : ℕ} (hj : j < γ.atoms.length) :
    (γ.atoms.getD j ⟨0, [], 0⟩).tgt ∈ varsOf γ := by
  rw [List.getD_eq_getElem _ _ hj]
  simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨γ.atoms[j], List.getElem_mem _, by simp⟩

variable (q : Param)

section
variable {I}
variable (x y : Fin (nodes I).length)

theorem enc_lt : CMLt (A := (encoding q).Univ I) x y ↔ x < y := decide_eq_true_iff
theorem enc_srt (i : Fin 9) : Srt (A := (encoding q).Univ I) i x ↔ sortOf (nd I x) = i := by
  fin_cases i <;> (change (_ == _) = true ↔ _; simp [nd])
theorem enc_letter : CMLetter (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 0 :=
  enc_srt q x 0
theorem enc_kunit : CMKunit (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 1 :=
  enc_srt q x 1
theorem enc_disj : CMDisj (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 2 :=
  enc_srt q x 2
theorem enc_var : CMVar (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 3 := enc_srt q x 3
theorem enc_out : CMOut (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 4 := enc_srt q x 4
theorem enc_atom : CMAtom (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 5 := enc_srt q x 5
theorem enc_fac : CMFac (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 6 := enc_srt q x 6
theorem enc_occ : CMOcc (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 7 := enc_srt q x 7
theorem enc_digit : CMDigit (A := (encoding q).Univ I) x ↔ sortOf (nd I x) = 8 :=
  enc_srt q x 8
theorem enc_plus : CMPlus (A := (encoding q).Univ I) x ↔ nodePlus I (nd I x) = true := Iff.rfl
theorem enc_one : CMOne (A := (encoding q).Univ I) x ↔ nodeOne I (nd I x) = true := Iff.rfl
theorem enc_own : CMOwn (A := (encoding q).Univ I) x y ↔ nodeOwn (nd I x) (nd I y) = true :=
  Iff.rfl
theorem enc_ptr : CMPtr (A := (encoding q).Univ I) x y ↔ nodePtr I (nd I x) (nd I y) = true :=
  Iff.rfl
theorem enc_src : CMSrc (A := (encoding q).Univ I) x y ↔ nodeSrc I (nd I x) (nd I y) = true :=
  Iff.rfl
theorem enc_tgt : CMTgt (A := (encoding q).Univ I) x y ↔ nodeTgt I (nd I x) (nd I y) = true :=
  Iff.rfl
theorem enc_lab : CMLab (A := (encoding q).Univ I) x y ↔ nodeLab I (nd I x) (nd I y) = true :=
  Iff.rfl
end

theorem wfOrder_enc : WFOrder ((encoding q).Univ I) := by
  refine ⟨fun x h => lt_irrefl _ ((enc_lt q x x).mp h), fun x y z hxy hyz =>
    (enc_lt q x z).mpr (lt_trans ((enc_lt q x y).mp hxy) ((enc_lt q y z).mp hyz)),
    fun x y => ?_⟩
  rcases lt_trichotomy (show Fin (nodes I).length from x) y with h | h | h
  · exact Or.inl ((enc_lt q x y).mpr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((enc_lt q y x).mpr h))

theorem wfSorts_enc : WFSorts ((encoding q).Univ I) := fun x =>
  ⟨⟨sortOf (nd I x), (enc_srt q x _).mpr rfl⟩, fun i j hi hj =>
    ((enc_srt q x i).mp hi).symm.trans ((enc_srt q x j).mp hj)⟩

theorem enc_own_parent {x : Fin (nodes I).length} (hx : 3 ≤ (sortOf (nd I x)).val) :
    ∃ y : Fin (nodes I).length, CMOwn (A := (encoding q).Univ I) x y ∧
      ∀ z : Fin (nodes I).length, CMOwn (A := (encoding q).Univ I) x z → z = y := by
  obtain ⟨y, hy⟩ := exists_nd I (valid_parentOf I (valid_nd I x))
  refine ⟨y, (enc_own q x y).mpr ((nodeOwn_iff hx).mpr hy), fun z hz => ?_⟩
  exact nd_inj I (((nodeOwn_iff hx).mp ((enc_own q x z).mp hz)).trans hy.symm)

theorem nodePtr_shape {u w : Node} (h : nodePtr I u w = true) :
    ∃ d p x, u = .out d p ∧ w = .var d x := by
  cases u <;> cases w <;> simp_all [nodePtr]

theorem nodeSrc_shape {u w : Node} (h : nodeSrc I u w = true) :
    ∃ d j x, u = .atom d j ∧ w = .var d x := by
  cases u <;> cases w <;> simp_all [nodeSrc]

theorem nodeTgt_shape {u w : Node} (h : nodeTgt I u w = true) :
    ∃ d j x, u = .atom d j ∧ w = .var d x := by
  cases u <;> cases w <;> simp_all [nodeTgt]

theorem enc_common_owner {x y : Fin (nodes I).length} {d : ℕ} (hd : d < I.query.length)
    (hx : parentOf (nd I x) = .disj d) (hy : parentOf (nd I y) = .disj d)
    (hx3 : 3 ≤ (sortOf (nd I x)).val) (hy3 : 3 ≤ (sortOf (nd I y)).val) :
    ∃ z : Fin (nodes I).length, CMOwn (A := (encoding q).Univ I) x z ∧
      CMOwn (A := (encoding q).Univ I) y z := by
  obtain ⟨z, hz⟩ := exists_nd I (u := .disj d) hd
  exact ⟨z, (enc_own q x z).mpr ((nodeOwn_iff hx3).mpr (hz.trans hx.symm)),
    (enc_own q y z).mpr ((nodeOwn_iff hy3).mpr (hz.trans hy.symm))⟩

theorem wfTyping_enc : WFTyping ((encoding q).Univ I) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun x y h => ?_, fun x y h => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_⟩
  · have h' := (enc_plus q x).mp h
    apply (enc_fac q x).mpr
    revert h'; cases nd I x <;> simp [nodePlus, sortOf]
  · have h' := (enc_one q x).mp h
    apply (enc_digit q x).mpr
    revert h'; cases nd I x <;> simp [nodeOne, sortOf]
  · rcases nodeOwn_typing _ _ ((enc_own q x y).mp h) with
      ⟨h1 | h1 | h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨Or.inl ((enc_var q x).mpr h1), (enc_disj q y).mpr h2⟩
    · exact Or.inl ⟨Or.inr (Or.inl ((enc_out q x).mpr h1)), (enc_disj q y).mpr h2⟩
    · exact Or.inl ⟨Or.inr (Or.inr ((enc_atom q x).mpr h1)), (enc_disj q y).mpr h2⟩
    · exact Or.inr (Or.inl ⟨(enc_fac q x).mpr h1, (enc_atom q y).mpr h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(enc_occ q x).mpr h1, (enc_fac q y).mpr h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(enc_digit q x).mpr h1, Or.inl ((enc_var q y).mpr h2)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(enc_digit q x).mpr h1, Or.inr ((enc_occ q y).mpr h2)⟩))
  · obtain ⟨d, p, x', hnx, hny⟩ := nodePtr_shape I ((enc_ptr q x y).mp h)
    have hv := valid_nd I x
    rw [hnx] at hv
    refine ⟨(enc_out q x).mpr (by rw [hnx]; rfl), (enc_var q y).mpr (by rw [hny]; rfl),
      enc_common_owner I q hv.1 (by rw [hnx]; rfl) (by rw [hny]; rfl) (by rw [hnx]; simp [sortOf])
        (by rw [hny]; simp [sortOf])⟩
  · obtain ⟨d, j, x', hnx, hny⟩ := nodeSrc_shape I ((enc_src q x y).mp h)
    have hv := valid_nd I x
    rw [hnx] at hv
    refine ⟨(enc_atom q x).mpr (by rw [hnx]; rfl), (enc_var q y).mpr (by rw [hny]; rfl),
      enc_common_owner I q hv.1 (by rw [hnx]; rfl) (by rw [hny]; rfl) (by rw [hnx]; simp [sortOf])
        (by rw [hny]; simp [sortOf])⟩
  · obtain ⟨d, j, x', hnx, hny⟩ := nodeTgt_shape I ((enc_tgt q x y).mp h)
    have hv := valid_nd I x
    rw [hnx] at hv
    refine ⟨(enc_atom q x).mpr (by rw [hnx]; rfl), (enc_var q y).mpr (by rw [hny]; rfl),
      enc_common_owner I q hv.1 (by rw [hnx]; rfl) (by rw [hny]; rfl) (by rw [hnx]; simp [sortOf])
        (by rw [hny]; simp [sortOf])⟩
  · have h' := (enc_lab q x y).mp h
    refine ⟨(enc_occ q x).mpr ?_, (enc_letter q y).mpr ?_⟩ <;>
    · revert h'; cases nd I x <;> cases nd I y <;> simp [nodeLab, sortOf]

theorem nodeLab_shape {u w : Node} (h : nodeLab I u w = true) :
    ∃ d j f o, u = .occ d j f o ∧ w = .letter (letterAt I d j f o) := by
  cases u <;> cases w <;> simp_all [nodeLab]

theorem wfFunctional_enc : WFFunctional ((encoding q).Univ I) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x y z h₁ h₂ => ?_, fun x hx => ?_⟩
  · apply enc_own_parent I q
    rcases hx with h | h | h | h | h | h
    · rw [(enc_var q x).mp h]; simp
    · rw [(enc_out q x).mp h]; simp
    · rw [(enc_atom q x).mp h]; simp
    · rw [(enc_fac q x).mp h]; simp
    · rw [(enc_occ q x).mp h]; simp
    · rw [(enc_digit q x).mp h]; simp
  · have h4 := (enc_out q x).mp hx
    have hv := valid_nd I x
    obtain ⟨d, p, hnx⟩ : ∃ d p, nd I x = .out d p := by
      revert h4; cases nd I x <;> simp [sortOf]
    rw [hnx] at hv
    obtain ⟨y, hy⟩ := exists_nd I (u := .var d ((queryAt I d).outputs.getD p 0))
      ⟨hv.1, output_mem_varsOf _ hv.2⟩
    refine ⟨y, (enc_ptr q x y).mpr (by rw [hnx, hy]; simp [nodePtr]), fun z hz => nd_inj I ?_⟩
    have := (enc_ptr q x z).mp hz
    rw [hnx] at this
    rw [hy]
    revert this; cases nd I z <;> simp [nodePtr]
    rintro rfl rfl; exact ⟨rfl, rfl⟩
  · have h4 := (enc_atom q x).mp hx
    have hv := valid_nd I x
    obtain ⟨d, j, hnx⟩ : ∃ d j, nd I x = .atom d j := by
      revert h4; cases nd I x <;> simp [sortOf]
    rw [hnx] at hv
    obtain ⟨y, hy⟩ := exists_nd I (u := .var d (atomAt I d j).src)
      ⟨hv.1, src_mem_varsOf _ hv.2⟩
    refine ⟨y, (enc_src q x y).mpr (by rw [hnx, hy]; simp [nodeSrc]), fun z hz => nd_inj I ?_⟩
    have := (enc_src q x z).mp hz
    rw [hnx] at this
    rw [hy]
    revert this; cases nd I z <;> simp [nodeSrc]
    rintro rfl rfl; exact ⟨rfl, rfl⟩
  · have h4 := (enc_atom q x).mp hx
    have hv := valid_nd I x
    obtain ⟨d, j, hnx⟩ : ∃ d j, nd I x = .atom d j := by
      revert h4; cases nd I x <;> simp [sortOf]
    rw [hnx] at hv
    obtain ⟨y, hy⟩ := exists_nd I (u := .var d (atomAt I d j).tgt)
      ⟨hv.1, tgt_mem_varsOf _ hv.2⟩
    refine ⟨y, (enc_tgt q x y).mpr (by rw [hnx, hy]; simp [nodeTgt]), fun z hz => nd_inj I ?_⟩
    have := (enc_tgt q x z).mp hz
    rw [hnx] at this
    rw [hy]
    revert this; cases nd I z <;> simp [nodeTgt]
    rintro rfl rfl; exact ⟨rfl, rfl⟩
  · obtain ⟨d, j, f, o, hx, hy⟩ := nodeLab_shape I ((enc_lab q x y).mp h₁)
    obtain ⟨d', j', f', o', hx', hz⟩ := nodeLab_shape I ((enc_lab q x z).mp h₂)
    rw [hx] at hx'
    simp only [Node.occ.injEq] at hx'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx'
    exact nd_inj I (hy.trans hz.symm)
  · have hp := (enc_plus q x).mp hx
    have hv := valid_nd I x
    obtain ⟨d, j, f, a, hnx, hfa⟩ : ∃ d j f a, nd I x = .fac d j f ∧
        factorAt I d j f = .plus a := by
      revert hp
      cases nd I x <;> simp [nodePlus]
      rename_i d j f
      cases h : factorAt I d j f <;> simp [isPlus]
    rw [hnx] at hv
    obtain ⟨o, ho⟩ := exists_nd I (u := .occ d j f 0)
      ⟨hv.1, hv.2.1, hv.2.2, by simp [hfa, factorLetters]⟩
    refine ⟨o, ⟨(enc_occ q o).mpr (by rw [ho]; rfl),
      (enc_own q o x).mpr (by rw [ho, hnx]; simp [nodeOwn])⟩, fun o' h₁ h₂ => nd_inj I ?_⟩
    have h7 := (enc_occ q o').mp h₁
    have hown := (enc_own q o' x).mp h₂
    have hv' := valid_nd I o'
    rw [ho]
    rw [hnx] at hown
    revert h7 hown hv'
    cases nd I o' <;> simp [sortOf, nodeOwn, Valid, factorLetters]
    rintro rfl rfl rfl - - - h
    rw [hfa] at h
    simp at h
    simp [h]

theorem wellFormed_encoding (I : Instance) : wellFormed q ((encoding q).Univ I) :=
  (wellFormed_iff q _).mpr ⟨wfOrder_enc I q, wfSorts_enc I q, wfTyping_enc I q,
    wfFunctional_enc I q⟩

end EncWF


/-! ## Reading back an encoded instance -/

section RoundTrip

variable (I : Instance)

theorem flatMap_range_single {β : Type} {m d : ℕ} (hd : d < m) (F : ℕ → List β)
    (hF : ∀ i < m, i ≠ d → F i = []) : (List.range m).flatMap F = F d := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hdm : d = m
    · subst hdm
      rw [List.flatMap_eq_nil_iff.mpr fun i hi => hF i (by simp at hi; omega)
        (by simp at hi; omega), List.nil_append]
    · rw [ih (by omega) fun i hi hid => hF i (by omega) hid, hF m (by omega) (Ne.symm hdm),
        List.append_nil]

theorem tags_occBlock {d j f o : ℕ} {u : Node} (h : u ∈ occBlock I d j f o) :
    dOf u = d ∧ jOf u = j ∧ fOf u = f ∧ oOf u = o ∧ (kindOf u = 7 ∨ kindOf u = 8) := by
  simp only [occBlock, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨i, -, rfl⟩ <;> simp [dOf, jOf, fOf, oOf, kindOf]

theorem tags_facBlock {d j f : ℕ} {u : Node} (h : u ∈ facBlock I d j f) :
    dOf u = d ∧ jOf u = j ∧ fOf u = f ∧ 6 ≤ kindOf u ∧ kindOf u ≤ 8 := by
  simp only [facBlock, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨o, -, h⟩
  · simp [dOf, jOf, fOf, kindOf]
  · have := tags_occBlock I h; omega

theorem tags_atomBlock {d j : ℕ} {u : Node} (h : u ∈ atomBlock I d j) :
    dOf u = d ∧ jOf u = j ∧ 5 ≤ kindOf u ∧ kindOf u ≤ 8 := by
  simp only [atomBlock, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨f, -, h⟩
  · simp [dOf, jOf, kindOf]
  · have := tags_facBlock I h; omega

theorem tags_varBlock {d x : ℕ} {u : Node} (h : u ∈ varBlock d x) :
    dOf u = d ∧ (kindOf u = 3 ∨ kindOf u = 9) := by
  simp only [varBlock, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨i, -, rfl⟩ <;> simp [dOf, kindOf]

theorem tags_disjBlock {d : ℕ} {u : Node} (h : u ∈ disjBlock I d) : dOf u = d ∧ 2 ≤ kindOf u := by
  simp only [disjBlock, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with rfl | ((⟨x, -, h⟩ | ⟨p, -, rfl⟩) | ⟨j, -, h⟩)
  · simp [dOf, kindOf]
  · have := tags_varBlock h; omega
  · simp [dOf, kindOf]
  · have := tags_atomBlock I h; omega

theorem own_disj_tag {u : Node} {d : ℕ} (h : nodeOwn u (.disj d) = true) : dOf u = d := by
  cases u <;> simp_all [nodeOwn, dOf]

theorem own_atom_tag {u : Node} {d j : ℕ} (h : nodeOwn u (.atom d j) = true) :
    dOf u = d ∧ jOf u = j := by
  cases u <;> simp_all [nodeOwn, dOf, jOf]

theorem own_fac_tag {u : Node} {d j f : ℕ} (h : nodeOwn u (.fac d j f) = true) :
    dOf u = d ∧ jOf u = j ∧ fOf u = f := by
  cases u <;> simp_all [nodeOwn, dOf, jOf, fOf]

theorem sortOf_eq_iff_kind (u : Node) (i : Fin 8) :
    sortOf u = i.castSucc ↔ kindOf u = i.val := by
  cases u <;> fin_cases i <;> simp [sortOf, kindOf]

/-- Filtering the elements of an encoding by a predicate that only holds in
the block of the `d`-th disjunct. -/
theorem filter_nodes_block (p : Node → Bool) {d : ℕ} (hd : d < I.query.length)
    (hp : ∀ u, p u = true → dOf u = d ∧ 2 ≤ kindOf u) :
    (nodes I).filter p = (disjBlock I d).filter p := by
  rw [nodes, List.filter_append, List.filter_append, List.filter_flatMap,
    flatMap_range_single hd _ fun i _ hid => List.filter_eq_nil_iff.mpr fun u hu hpu =>
      hid ((tags_disjBlock I hu).1.symm.trans (hp u hpu).1)]
  have h1 : ((List.range I.alphabetSize).map Node.letter).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun u hu hpu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; have := (hp _ hpu).2; simp [kindOf] at this
  have h2 : ((List.range (kcap I)).map Node.kunit).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun u hu hpu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; have := (hp _ hpu).2; simp [kindOf] at this
  rw [h1, h2]; rfl

theorem filter_outs {d : ℕ} (hd : d < I.query.length) :
    (nodes I).filter (fun u => sortOf u == 4 && nodeOwn u (.disj d)) =
      (List.range (queryAt I d).outputs.length).map (Node.out d) := by
  rw [filter_nodes_block I _ hd fun u hu => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    refine ⟨own_disj_tag hu.2, ?_⟩
    have := (sortOf_eq_iff_kind u 4).mp hu.1; simp at this; omega]
  rw [disjBlock, List.filter_cons_of_neg (by simp [sortOf]), List.filter_append,
    List.filter_append]
  have hV : ((varsOf (queryAt I d)).flatMap (varBlock d)).filter
      (fun u => sortOf u == 4 && nodeOwn u (.disj d)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    simp only [List.mem_flatMap] at hu
    obtain ⟨x, -, hu⟩ := hu
    have := (tags_varBlock hu).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpu
    have := (sortOf_eq_iff_kind u 4).mp hpu.1; simp at this; omega
  have hA : ((List.range (queryAt I d).atoms.length).flatMap (atomBlock I d)).filter
      (fun u => sortOf u == 4 && nodeOwn u (.disj d)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    simp only [List.mem_flatMap] at hu
    obtain ⟨j, -, hu⟩ := hu
    have := (tags_atomBlock I hu).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpu
    have := (sortOf_eq_iff_kind u 4).mp hpu.1; simp at this; omega
  have hO : ((List.range (queryAt I d).outputs.length).map (Node.out d)).filter
      (fun u => sortOf u == 4 && nodeOwn u (.disj d)) =
      (List.range (queryAt I d).outputs.length).map (Node.out d) := by
    refine List.filter_eq_self.mpr fun u hu => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hu
    simp [sortOf, nodeOwn]
  rw [hV, hA, hO]
  simp

theorem filter_atoms {d : ℕ} (hd : d < I.query.length) :
    (nodes I).filter (fun u => sortOf u == 5 && nodeOwn u (.disj d)) =
      (List.range (queryAt I d).atoms.length).map (Node.atom d) := by
  rw [filter_nodes_block I _ hd fun u hu => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    refine ⟨own_disj_tag hu.2, ?_⟩
    have := (sortOf_eq_iff_kind u 5).mp hu.1; simp at this; omega]
  rw [disjBlock, List.filter_cons_of_neg (by simp [sortOf]), List.filter_append,
    List.filter_append]
  have hV : ((varsOf (queryAt I d)).flatMap (varBlock d)).filter
      (fun u => sortOf u == 5 && nodeOwn u (.disj d)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    simp only [List.mem_flatMap] at hu
    obtain ⟨x, -, hu⟩ := hu
    have := (tags_varBlock hu).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpu
    have := (sortOf_eq_iff_kind u 5).mp hpu.1; simp at this; omega
  have hO : ((List.range (queryAt I d).outputs.length).map (Node.out d)).filter
      (fun u => sortOf u == 5 && nodeOwn u (.disj d)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hu
    simp [sortOf] at hpu
  rw [hV, hO, List.filter_flatMap]
  simp only [List.nil_append, List.map_eq_flatMap]
  congr 1
  funext j
  rw [atomBlock, List.filter_cons_of_pos (by simp [sortOf, nodeOwn]),
    List.filter_eq_nil_iff.mpr]
  intro u hu hpu
  simp only [List.mem_flatMap] at hu
  obtain ⟨f, -, hu⟩ := hu
  have := (tags_facBlock I hu).2.2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpu
  have := (sortOf_eq_iff_kind u 5).mp hpu.1; simp at this; omega

theorem filter_heads (p : Node → Bool) (m : ℕ) (head : ℕ → Node) (rest : ℕ → List Node)
    (hh : ∀ i, p (head i) = true) (hr : ∀ i, ∀ u ∈ rest i, p u = false) :
    ((List.range m).flatMap fun i => head i :: rest i).filter p = (List.range m).map head := by
  rw [List.filter_flatMap, List.map_eq_flatMap]
  congr 1
  funext i
  rw [List.filter_cons_of_pos (hh i), List.filter_eq_nil_iff.mpr fun u hu h => by
    rw [hr i u hu] at h; exact Bool.false_ne_true h]

theorem filter_facs {d j : ℕ} (hd : d < I.query.length) (hj : j < (queryAt I d).atoms.length) :
    (nodes I).filter (fun u => sortOf u == 6 && nodeOwn u (.atom d j)) =
      (List.range (atomAt I d j).label.length).map (Node.fac d j) := by
  rw [filter_nodes_block I _ hd fun u hu => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    refine ⟨(own_atom_tag hu.2).1, ?_⟩
    have := (sortOf_eq_iff_kind u 6).mp hu.1; simp at this; omega]
  rw [disjBlock, List.filter_cons_of_neg (by simp [sortOf]), List.filter_append,
    List.filter_append]
  have hV : ((varsOf (queryAt I d)).flatMap (varBlock d)).filter
      (fun u => sortOf u == 6 && nodeOwn u (.atom d j)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    simp only [List.mem_flatMap] at hu
    obtain ⟨x, -, hu⟩ := hu
    have := (tags_varBlock hu).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpu
    have := (sortOf_eq_iff_kind u 6).mp hpu.1; simp at this; omega
  have hO : ((List.range (queryAt I d).outputs.length).map (Node.out d)).filter
      (fun u => sortOf u == 6 && nodeOwn u (.atom d j)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hu
    simp [sortOf] at hpu
  rw [hV, hO, List.filter_flatMap, flatMap_range_single hj _ fun j' _ hj' =>
    List.filter_eq_nil_iff.mpr fun u hu hpu => hj' ((tags_atomBlock I hu).2.1.symm.trans
      (own_atom_tag (by simp only [Bool.and_eq_true] at hpu; exact hpu.2)).2)]
  simp only [List.nil_append]
  rw [atomBlock, List.filter_cons_of_neg (by simp [sortOf])]
  refine filter_heads _ _ _ _ (fun f => by simp [sortOf, nodeOwn]) fun f u hu => ?_
  simp only [List.mem_flatMap] at hu
  obtain ⟨o, -, hu⟩ := hu
  have := (tags_occBlock I hu).2.2.2.2
  by_contra h
  simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
  have := (sortOf_eq_iff_kind u 6).mp h.1; simp at this; omega

theorem filter_occs {d j f : ℕ} (hd : d < I.query.length) (hj : j < (queryAt I d).atoms.length)
    (hf : f < (atomAt I d j).label.length) :
    (nodes I).filter (fun u => sortOf u == 7 && nodeOwn u (.fac d j f)) =
      (List.range (factorLetters (factorAt I d j f)).length).map (Node.occ d j f) := by
  rw [filter_nodes_block I _ hd fun u hu => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    refine ⟨(own_fac_tag hu.2).1, ?_⟩
    have := (sortOf_eq_iff_kind u 7).mp hu.1; simp at this; omega]
  rw [disjBlock, List.filter_cons_of_neg (by simp [sortOf]), List.filter_append,
    List.filter_append]
  have hV : ((varsOf (queryAt I d)).flatMap (varBlock d)).filter
      (fun u => sortOf u == 7 && nodeOwn u (.fac d j f)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    simp only [List.mem_flatMap] at hu
    obtain ⟨x, -, hu⟩ := hu
    have := (tags_varBlock hu).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpu
    have := (sortOf_eq_iff_kind u 7).mp hpu.1; simp at this; omega
  have hO : ((List.range (queryAt I d).outputs.length).map (Node.out d)).filter
      (fun u => sortOf u == 7 && nodeOwn u (.fac d j f)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu hpu => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hu
    simp [sortOf] at hpu
  rw [hV, hO, List.filter_flatMap, flatMap_range_single hj _ fun j' _ hj' =>
    List.filter_eq_nil_iff.mpr fun u hu hpu => hj' ((tags_atomBlock I hu).2.1.symm.trans
      (own_fac_tag (by simp only [Bool.and_eq_true] at hpu; exact hpu.2)).2.1)]
  simp only [List.nil_append]
  rw [atomBlock, List.filter_cons_of_neg (by simp [sortOf]), List.filter_flatMap,
    flatMap_range_single hf _ fun f' _ hf' =>
    List.filter_eq_nil_iff.mpr fun u hu hpu => hf' ((tags_facBlock I hu).2.2.1.symm.trans
      (own_fac_tag (by simp only [Bool.and_eq_true] at hpu; exact hpu.2)).2.2)]
  rw [facBlock, List.filter_cons_of_neg (by simp [sortOf])]
  refine filter_heads _ _ _ _ (fun o => by simp [sortOf, nodeOwn]) fun o u hu => ?_
  simp only [List.mem_map] at hu
  obtain ⟨i, -, rfl⟩ := hu
  simp [sortOf]

theorem filter_letters :
    (nodes I).filter (fun u => sortOf u == 0) = (List.range I.alphabetSize).map Node.letter := by
  rw [nodes, List.filter_append, List.filter_append,
    List.filter_eq_self.mpr (fun u hu => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; rfl),
    List.filter_eq_nil_iff.mpr (fun u hu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; simp [sortOf]),
    List.filter_eq_nil_iff.mpr (fun u hu h => by
      have := (tags_disjBlock I (List.mem_flatMap.mp hu).choose_spec.2).2
      simp only [beq_iff_eq] at h
      have := (sortOf_eq_iff_kind u 0).mp h; simp at this; omega)]
  simp

theorem filter_kunits :
    (nodes I).filter (fun u => sortOf u == 1) = (List.range (kcap I)).map Node.kunit := by
  rw [nodes, List.filter_append, List.filter_append,
    List.filter_eq_nil_iff.mpr (fun u hu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; simp [sortOf]),
    List.filter_eq_self.mpr (fun u hu => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; rfl),
    List.filter_eq_nil_iff.mpr (fun u hu h => by
      have := (tags_disjBlock I (List.mem_flatMap.mp hu).choose_spec.2).2
      simp only [beq_iff_eq] at h
      have := (sortOf_eq_iff_kind u 1).mp h; simp at this; omega)]
  simp

theorem filter_disjs :
    (nodes I).filter (fun u => sortOf u == 2) = (List.range I.query.length).map Node.disj := by
  rw [nodes, List.filter_append, List.filter_append,
    List.filter_eq_nil_iff.mpr (fun u hu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; simp [sortOf]),
    List.filter_eq_nil_iff.mpr (fun u hu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu; simp [sortOf])]
  simp only [List.nil_append]
  refine filter_heads _ _ _ _ (fun d => rfl) fun d u hu => ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hu
  rcases hu with (⟨x, -, hu⟩ | ⟨p, -, rfl⟩) | ⟨j, -, hu⟩
  · have := (tags_varBlock hu).2
    by_contra h; simp only [Bool.not_eq_false, beq_iff_eq] at h
    have := (sortOf_eq_iff_kind u 2).mp h; simp at this; omega
  · simp [sortOf]
  · have := (tags_atomBlock I hu).2.2
    by_contra h; simp only [Bool.not_eq_false, beq_iff_eq] at h
    have := (sortOf_eq_iff_kind u 2).mp h; simp at this; omega

end RoundTrip


/-- The encoding of an instance, as a presented structure. -/
abbrev encPres (I : Instance) : FinPresentation Language.crpqMin :=
  ⟨(nodes I).length, fun R x => encRel I R x⟩

/-- The name given by the reader to the variable `x` of the `d`-th disjunct:
the position of its element. -/
def readVar (I : Instance) (d x : ℕ) : ℕ := (nodes I).idxOf (Node.var d x)

/-- The `d`-th disjunct, as read back from the encoding. -/
def readQuery (I : Instance) (d : ℕ) : SRECRPQ :=
  renameQuery I.alphabetSize (readVar I d) (queryAt I d)

/-- The instance read back from the encoding. -/
def readInstance (I : Instance) : Instance :=
  ⟨I.alphabetSize, (List.range I.query.length).map (readQuery I), kcap I⟩

section Read

variable (I : Instance)

theorem elems_map_nd (p : Fin (nodes I).length → Bool) (r : Node → Bool)
    (hp : ∀ i, p i = r (nd I i)) :
    (elems (encPres I) p).map (nd I) = (nodes I).filter r := by
  have := List.map_getElem_finRange (nodes I)
  conv_rhs => rw [← this]
  rw [List.filter_map]
  have hp' : p = r ∘ fun x : Fin (nodes I).length => (nodes I)[x] := funext hp
  rw [hp']
  rfl

theorem elems_map_eq {β : Type} (p : Fin (nodes I).length → Bool) (r : Node → Bool)
    (hp : ∀ i, p i = r (nd I i)) (E : List Node) (hE : (nodes I).filter r = E)
    (f : Fin (nodes I).length → β) (g : Node → β) (hfg : ∀ i, nd I i ∈ E → f i = g (nd I i)) :
    (elems (encPres I) p).map f = E.map g := by
  rw [← hE, ← elems_map_nd I p r hp]
  simp only [List.map_map]
  refine List.map_congr_left fun i hi => hfg i ?_
  rw [← hE, ← elems_map_nd I p r hp]
  exact List.mem_map_of_mem hi

theorem find_nd (r : Node → Bool) {w : Node} (hw : Valid I w) (hr : ∀ u, r u = true ↔ u = w) :
    ∃ y, (List.finRange (nodes I).length).find? (fun y => r (nd I y)) = some y ∧
      nd I y = w ∧ y.val = (nodes I).idxOf w := by
  obtain ⟨y₀, hy₀⟩ := exists_nd I hw
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun y => r (nd I y)).mpr ⟨y₀, List.mem_finRange _, (hr _).mpr hy₀⟩)
  have h1 : r (nd I y) = true := List.find?_some (p := fun y => r (nd I y)) hy
  have hyw : nd I y = w := (hr _).mp h1
  refine ⟨y, hy, hyw, ?_⟩
  rw [← hyw]
  exact ((nodes_nodup I).idxOf_getElem y y.isLt).symm

theorem target_eq (R : Language.crpqMin.Relations 2) (r : Node → Node → Bool)
    (hR : ∀ x y : Fin (nodes I).length, B (encPres I) R x y = r (nd I x) (nd I y))
    (x : Fin (nodes I).length) {w : Node} (hw : Valid I w)
    (hr : ∀ u, r (nd I x) u = true ↔ u = w) :
    target (encPres I) R x = (nodes I).idxOf w := by
  obtain ⟨y, hy, -, hv⟩ := find_nd I (r (nd I x)) hw hr
  unfold target
  have : B (encPres I) R x = fun y => r (nd I x) (nd I y) := funext (hR x)
  change ((((List.finRange (nodes I).length).find? (B (encPres I) R x)).map Fin.val).getD _) = _
  rw [this, hy]
  simpa using hv

theorem nodes_getElem_letter {a : ℕ} (ha : a < I.alphabetSize) (h : a < (nodes I).length) :
    (nodes I)[a] = .letter a := by
  simp only [nodes]
  rw [List.getElem_append_left (by simpa using Nat.lt_of_lt_of_le ha (by simp)),
    List.getElem_append_left (by simpa using ha)]
  simp

theorem length_filter_lt {m : ℕ} (y : Fin m) :
    ((List.finRange m).filter (fun z => decide (z < y))).length = y.val := by
  have h : ((List.finRange m).filter (fun z => decide (z < y))).map Fin.val =
      (List.range m).filter (fun z => decide (z < y.val)) := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  rw [← List.length_map (f := Fin.val), h]
  have key : ∀ k, ((List.range k).filter (fun z => decide (z < y.val))).length = min y.val k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases hk : k < y.val
      · simp [hk]; omega
      · simp [hk]; omega
  rw [key]; exact min_eq_left (by omega)

theorem numLetters_enc : numLetters (encPres I) = I.alphabetSize := by
  unfold numLetters
  rw [← List.length_map (f := nd I), elems_map_nd I (U (encPres I) cmLetter) (fun u => sortOf u == 0) (fun i => rfl),
    filter_letters]
  simp

theorem letterOf_enc (o : Fin (nodes I).length) {d j f o' : ℕ} (ho : nd I o = .occ d j f o') :
    letterOf (encPres I) o = normLetter I.alphabetSize (letterAt I d j f o') := by
  have hB : B (encPres I) cmLab o = fun y => nodeLab I (nd I o) (nd I y) := rfl
  unfold letterOf
  rw [hB]
  by_cases ha : letterAt I d j f o' < I.alphabetSize
  · obtain ⟨y, hy, hyw, hv⟩ := find_nd I (nodeLab I (nd I o)) (w := .letter (letterAt I d j f o'))
      ha (fun u => by
        rw [ho]
        cases u with
        | letter a =>
          simp only [nodeLab, Node.letter.injEq, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq]
          constructor
          · rintro ⟨rfl, -⟩; rfl
          · rintro rfl; exact ⟨rfl, ha⟩
        | _ => simp [nodeLab])
    rw [hy]
    simp only [normLetter, ite_eq_left ha]
    have hlt : letterAt I d j f o' < (nodes I).length := by
      simp only [nodes, List.length_append, List.length_map, List.length_range]; omega
    have hyv : y.val = letterAt I d j f o' := by
      rw [hv]
      have := (nodes_nodup I).idxOf_getElem (letterAt I d j f o') hlt
      rwa [nodes_getElem_letter I ha] at this
    rw [← hyv]
    rw [← length_filter_lt y]
    congr 1
    refine List.filter_congr fun z _ => ?_
    by_cases hz : z < y
    · have hzn : (z : ℕ) < I.alphabetSize := by
        have : (z : ℕ) < y := hz
        omega
      have : nd I z = .letter z := nodes_getElem_letter I hzn z.isLt
      change ((sortOf (nd I z) == 0) && decide (z < y)) = decide (z < y)
      rw [this]; rfl
    · simp [hz]
  · have hnone : (List.finRange (nodes I).length).find?
        (fun y => nodeLab I (nd I o) (nd I y)) = none := by
      refine List.find?_eq_none.mpr fun y _ h => ?_
      rw [ho] at h
      revert h
      cases nd I y <;> simp [nodeLab]
      intro h; omega
    rw [hnone]
    simp only [normLetter, ite_eq_right ha]
    exact numLetters_enc I

theorem parseFactor_enc (w : Fin (nodes I).length) {d j f : ℕ} (hw : nd I w = .fac d j f)
    (hd : d < I.query.length) (hj : j < (queryAt I d).atoms.length)
    (hf : f < (atomAt I d j).label.length) :
    parseFactor (encPres I) w = normFactor I.alphabetSize (factorAt I d j f) := by
  have hp : ∀ i : Fin (nodes I).length, (U (encPres I) cmOcc i && B (encPres I) cmOwn i w) =
      (fun u => sortOf u == 7 && nodeOwn u (.fac d j f)) (nd I i) := by
    intro i
    change (sortOf (nd I i) == 7 && nodeOwn (nd I i) (nd I w)) = _
    rw [hw]
  have hocc : (occsOf (encPres I) w).map (nd I) =
      (List.range (factorLetters (factorAt I d j f)).length).map (Node.occ d j f) := by
    rw [occsOf, elems_map_nd I _ (fun u => sortOf u == 7 && nodeOwn u (.fac d j f)) hp,
      filter_occs I hd hj hf]
  have hU : U (encPres I) cmPlus w = isPlus (factorAt I d j f) := by
    change nodePlus I (nd I w) = _
    rw [hw]; rfl
  unfold parseFactor
  rw [hU]
  cases hfa : factorAt I d j f with
  | plus a =>
    rw [hfa] at hocc
    simp only [factorLetters, List.length_singleton, List.range_one, List.map_cons,
      List.map_nil] at hocc
    obtain ⟨o, hos, ho⟩ := List.map_eq_singleton_iff.mp hocc
    simp only [isPlus, ite_true, hos, List.head?_cons, Option.map_some, Option.getD_some,
      normFactor]
    rw [letterOf_enc I o ho]
    simp [letterAt, hfa, factorLetters]
  | alt as =>
    simp only [isPlus, Bool.false_eq_true, ite_false, normFactor]
    congr 1
    rw [occsOf, elems_map_eq I _ (fun u => sortOf u == 7 && nodeOwn u (.fac d j f)) hp _
      (filter_occs I hd hj hf) (letterOf (encPres I))
      (fun u => match u with
        | .occ _ _ _ o => normLetter I.alphabetSize (letterAt I d j f o)
        | _ => 0) (fun i hi => ?_)]
    · rw [List.map_map]
      have hl : (factorLetters (factorAt I d j f)).length = as.length := by rw [hfa]; rfl
      rw [hl, ← map_range_getD as 0 (normLetter I.alphabetSize)]
      refine List.map_congr_left fun o _ => ?_
      simp only [Function.comp, letterAt, hfa, factorLetters]
    · obtain ⟨o, -, ho⟩ := List.mem_map.mp hi
      rw [← ho, letterOf_enc I i ho.symm]

theorem parseAtom_enc (z : Fin (nodes I).length) {d j : ℕ} (hz : nd I z = .atom d j)
    (hd : d < I.query.length) (hj : j < (queryAt I d).atoms.length) :
    parseAtom (encPres I) z = ⟨readVar I d (atomAt I d j).src,
      (atomAt I d j).label.map (normFactor I.alphabetSize), readVar I d (atomAt I d j).tgt⟩ := by
  unfold parseAtom
  congr 1
  · refine target_eq I cmSrc (nodeSrc I) (fun _ _ => rfl) z (w := .var d (atomAt I d j).src)
      ⟨hd, src_mem_varsOf _ hj⟩ fun u => ?_
    rw [hz]
    cases u with
    | var d' x =>
      simp only [nodeSrc, Bool.and_eq_true, beq_iff_eq, Node.var.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | _ => simp [nodeSrc]
  · have hp : ∀ i : Fin (nodes I).length, (U (encPres I) cmFac i && B (encPres I) cmOwn i z) =
        (fun u => sortOf u == 6 && nodeOwn u (.atom d j)) (nd I i) := by
      intro i
      change (sortOf (nd I i) == 6 && nodeOwn (nd I i) (nd I z)) = _
      rw [hz]
    rw [elems_map_eq I _ _ hp _ (filter_facs I hd hj) (parseFactor (encPres I))
      (fun u => match u with
        | .fac _ _ f => normFactor I.alphabetSize (factorAt I d j f)
        | _ => .alt []) (fun i hi => ?_)]
    · rw [List.map_map]
      exact map_range_getD (atomAt I d j).label (.alt []) (normFactor I.alphabetSize)
    · obtain ⟨f, hf, ho⟩ := List.mem_map.mp hi
      rw [← ho, parseFactor_enc I i ho.symm hd hj (by simpa using hf)]
  · refine target_eq I cmTgt (nodeTgt I) (fun _ _ => rfl) z (w := .var d (atomAt I d j).tgt)
      ⟨hd, tgt_mem_varsOf _ hj⟩ fun u => ?_
    rw [hz]
    cases u with
    | var d' x =>
      simp only [nodeTgt, Bool.and_eq_true, beq_iff_eq, Node.var.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | _ => simp [nodeTgt]

theorem parseQuery_enc (D : Fin (nodes I).length) {d : ℕ} (hD : nd I D = .disj d)
    (hd : d < I.query.length) : parseQuery (encPres I) D = readQuery I d := by
  unfold parseQuery readQuery renameQuery
  congr 1
  · have hp : ∀ i : Fin (nodes I).length, (U (encPres I) cmOut i && B (encPres I) cmOwn i D) =
        (fun u => sortOf u == 4 && nodeOwn u (.disj d)) (nd I i) := by
      intro i
      change (sortOf (nd I i) == 4 && nodeOwn (nd I i) (nd I D)) = _
      rw [hD]
    rw [elems_map_eq I _ _ hp _ (filter_outs I hd) (target (encPres I) cmPtr)
      (fun u => match u with
        | .out _ p => readVar I d ((queryAt I d).outputs.getD p 0)
        | _ => 0) (fun i hi => ?_)]
    · rw [List.map_map]
      exact map_range_getD (queryAt I d).outputs 0 (readVar I d)
    · obtain ⟨p, hp, ho⟩ := List.mem_map.mp hi
      rw [← ho]
      refine target_eq I cmPtr (nodePtr I) (fun _ _ => rfl) i
        (w := .var d ((queryAt I d).outputs.getD p 0))
        ⟨hd, output_mem_varsOf _ (by simpa using hp)⟩ fun u => ?_
      rw [← ho]
      cases u with
      | var d' x =>
        simp only [nodePtr, Bool.and_eq_true, beq_iff_eq, Node.var.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      | _ => simp [nodePtr]
  · have hp : ∀ i : Fin (nodes I).length, (U (encPres I) cmAtom i && B (encPres I) cmOwn i D) =
        (fun u => sortOf u == 5 && nodeOwn u (.disj d)) (nd I i) := by
      intro i
      change (sortOf (nd I i) == 5 && nodeOwn (nd I i) (nd I D)) = _
      rw [hD]
    rw [elems_map_eq I _ _ hp _ (filter_atoms I hd) (parseAtom (encPres I))
      (fun u => match u with
        | .atom _ j => (⟨readVar I d (atomAt I d j).src,
            (atomAt I d j).label.map (normFactor I.alphabetSize),
            readVar I d (atomAt I d j).tgt⟩ : SREAtom)
        | _ => ⟨0, [], 0⟩) (fun i hi => ?_)]
    · rw [List.map_map]
      exact map_range_getD (queryAt I d).atoms ⟨0, [], 0⟩ (fun α : SREAtom => (⟨readVar I d α.src,
        α.label.map (normFactor I.alphabetSize), readVar I d α.tgt⟩ : SREAtom))
    · obtain ⟨j, hj, ho⟩ := List.mem_map.mp hi
      rw [← ho, parseAtom_enc I i ho.symm hd (by simpa using hj)]

theorem parse_enc : parse (encPres I) = readInstance I := by
  unfold parse readInstance
  congr 1
  · exact numLetters_enc I
  · rw [elems_map_eq I (U (encPres I) cmDisj) (fun u => sortOf u == 2) (fun i => rfl) _
      (filter_disjs I)
      (parseQuery (encPres I)) (fun u => match u with
        | .disj d => readQuery I d
        | _ => ⟨[], []⟩) (fun i hi => ?_)]
    · rw [List.map_map]; rfl
    · obtain ⟨d, hd, ho⟩ := List.mem_map.mp hi
      rw [← ho, parseQuery_enc I i ho.symm (by simpa using hd)]
  · rw [← List.length_map (f := nd I),
      elems_map_nd I (U (encPres I) cmKunit) (fun u => sortOf u == 1) (fun i => rfl),
      filter_kunits]
    simp

theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length)
    (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) :
    List.Forall₂ R l₁ l₂ :=
  List.forall₂_iff_get.mpr ⟨hl, fun i h₁ h₂ => h i h₁ h₂⟩

theorem readVar_injOn {d : ℕ} (hd : d < I.query.length) :
    Set.InjOn (readVar I d) (CRPQVars ((queryAt I d).toCRPQ I.alphabetSize)) := by
  have hmem : ∀ x ∈ CRPQVars ((queryAt I d).toCRPQ I.alphabetSize),
      Node.var d x ∈ nodes I := by
    intro x hx
    refine (mem_nodes I _).mpr ⟨hd, ?_⟩
    simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
    rcases hx with hx | ⟨α, hα, hx⟩
    · exact Or.inl hx
    · simp only [SRECRPQ.toCRPQ, List.mem_map] at hα
      obtain ⟨β, hβ, rfl⟩ := hα
      exact Or.inr ⟨β, hβ, by rcases hx with rfl | rfl <;> simp⟩
  intro x hx y hy hxy
  have := (List.idxOf_inj (hmem x hx)).mp hxy
  simpa using this

theorem atoms_length_le_size {γ : SRECRPQ} (hγ : γ ∈ I.query) : γ.atoms.length ≤ size I := by
  have h1 : γ.atoms.length ≤ (γ.atoms.map SREAtom.size).sum := by
    have := List.length_le_sum_of_one_le (γ.atoms.map SREAtom.size) (by
      intro i hi
      obtain ⟨α, -, rfl⟩ := List.mem_map.mp hi
      simp only [SREAtom.size]; omega)
    simpa using this
  have h2 : γ.size ≤ (I.query.map SRECRPQ.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hγ)
  simp only [SRECRPQ.size] at h2
  simp only [size]
  omega

theorem isYes_readInstance (q : Param) : IsYes q (readInstance I) ↔ IsYes q I := by
  have hF : List.Forall₂ (QRel I.alphabetSize) I.query
      ((List.range I.query.length).map (readQuery I)) := by
    refine forall₂_of_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, readQuery]
    have hq : queryAt I i = I.query[i] := List.getD_eq_getElem _ _ h₁
    have := qrel_renameQuery I.alphabetSize (readVar I i) (queryAt I i) (readVar_injOn I h₁)
    rw [hq] at this ⊢
    exact this
  rw [readInstance, ← isYes_congr q hF]
  exact isYes_cap q I (size I) fun γ hγ => atoms_length_le_size I hγ

theorem presOf_refl_enc (q : Param) :
    presOf (A := (encoding q).Univ I) (Equiv.refl (Fin (nodes I).length)) = encPres I := by
  simp only [presOf, encPres]
  congr
  funext m R x
  have : (RelMap (M := (encoding q).Univ I) R fun i => (Equiv.refl (Fin (nodes I).length)).symm (x i))
      ↔ encRel I R x = true := Iff.rfl
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact this

theorem holds_enc (q : Param) : Holds q ((encoding q).Univ I) ↔ IsYes q I := by
  rw [holds_iff_of_isOrd (A := (encoding q).Univ I) (Equiv.refl (Fin (nodes I).length))
    (fun x y => enc_lt q x y) q, presOf_refl_enc, parse_enc, isYes_readInstance]

end Read

/-- The encoding is faithful for the well-formed problem. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := fun I => by
  change IsYes q I ↔ wellFormed q _ ∧ Holds q _
  rw [holds_enc]
  exact ⟨fun h => ⟨wellFormed_encoding q I, h⟩, And.right⟩

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation Language.crpqMin)

/-- The relation `lt` of a presented structure. -/
def ltB (x y : Fin S.card) : Bool := S.relBool cmLt ![x, y]

/-- Whether `lt` is a strict linear order. -/
def orderOK : Bool :=
  decide (∀ x, ltB S x x = false) &&
    decide (∀ x y z, ltB S x y = true → ltB S y z = true → ltB S x z = true) &&
    decide (∀ x y, ltB S x y = true ∨ x = y ∨ ltB S y x = true)

/-- The number of elements before `x` in the order `lt`. -/
def rank (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => ltB S y x = true).card

/-- The element of rank `j` (or `j` itself if there is none). -/
def unrank (j : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun x => rank S x == j.val).getD j

/-- The presented structure renumbered in the order `lt`. -/
def canon : FinPresentation Language.crpqMin :=
  ⟨S.card, fun R x => S.relBool R fun i => unrank S (x i)⟩

/-- The decoder: when `lt` is a strict linear order, read the structure in
this order. -/
def decode : Option Instance :=
  if orderOK S then some (parse (canon S)) else none

variable {S}

section
variable (hS : orderOK S = true)
include hS

theorem ltB_irrefl (x : Fin S.card) : ltB S x x = false := by
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  exact hS.1.1 x

theorem ltB_trans {x y z : Fin S.card} (h₁ : ltB S x y = true) (h₂ : ltB S y z = true) :
    ltB S x z = true := by
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  exact hS.1.2 x y z h₁ h₂

theorem ltB_total (x y : Fin S.card) : ltB S x y = true ∨ x = y ∨ ltB S y x = true := by
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  exact hS.2 x y

theorem rank_lt_card (x : Fin S.card) : rank S x < S.card := by
  unfold rank
  have : (Finset.univ.filter fun y => ltB S y x = true) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨x, Finset.mem_univ _, ?_⟩
    simp [ltB_irrefl hS x]
  simpa using Finset.card_lt_card this

theorem rank_lt_rank {x y : Fin S.card} (h : ltB S x y = true) : rank S x < rank S y := by
  unfold rank
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, ?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ltB_trans hS hz h
  · simpa using h
  · simp [ltB_irrefl hS x]

theorem lt_iff_rank_lt (x y : Fin S.card) : ltB S x y = true ↔ rank S x < rank S y := by
  refine ⟨rank_lt_rank hS, fun h => ?_⟩
  rcases ltB_total hS x y with h' | rfl | h'
  · exact h'
  · omega
  · have := rank_lt_rank hS h'; omega

/-- The numbering of the elements in the order `lt`. -/
noncomputable def ordOf : Fin S.card ≃ Fin S.card :=
  Equiv.ofBijective (fun x => ⟨rank S x, rank_lt_card hS x⟩) (by
    have hinj : Function.Injective fun x => (⟨rank S x, rank_lt_card hS x⟩ : Fin S.card) := by
      intro x y hxy
      simp only [Fin.mk.injEq] at hxy
      rcases ltB_total hS x y with h | h | h
      · have := rank_lt_rank hS h; omega
      · exact h
      · have := rank_lt_rank hS h; omega
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

theorem isOrd_ordOf : IsOrd (A := Fin S.card) (ordOf hS) := fun x y =>
  (lt_iff_rank_lt hS x y).trans Iff.rfl

theorem unrank_eq (j : Fin S.card) : unrank S j = (ordOf hS).symm j := by
  have hx : rank S ((ordOf hS).symm j) = j.val := by
    exact congrArg Fin.val ((ordOf hS).apply_symm_apply j)
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome
    (p := fun x => rank S x == j.val) |>.mpr
      ⟨(ordOf hS).symm j, List.mem_finRange _, by simp [hx]⟩)
  have hr : rank S x = j.val := by simpa using List.find?_some (p := fun x => rank S x == j.val) hx'
  unfold unrank
  rw [hx']
  simp only [Option.getD_some]
  apply (ordOf hS).injective
  rw [Equiv.apply_symm_apply]
  ext
  exact hr

theorem canon_eq : canon S = presOf (A := Fin S.card) (ordOf hS) := by
  simp only [canon, presOf]
  congr
  funext m R x
  have : (RelMap (M := Fin S.card) R fun i => (ordOf hS).symm (x i)) ↔
      S.relBool R (fun i => (ordOf hS).symm (x i)) = true := Iff.rfl
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [this]
  simp only [unrank_eq hS]

end

theorem orderOK_of_wf (q : Param) (h : wellFormed q (Fin S.card)) : orderOK S = true := by
  obtain ⟨⟨h₁, h₂, h₃⟩, -⟩ := (wellFormed_iff q _).mp h
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun x => ?_, fun x y z => h₂ x y z⟩, fun x y => h₃ x y⟩
  have := h₁ x
  simpa [CMLt, ltB] using this

theorem decode_sound (q : Param) (I : Instance) (hI : I ∈ decode S) :
    IsYes q I ↔ problem q (Fin S.card) := by
  unfold decode at hI
  split at hI
  · next hS =>
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    change _ ↔ Holds q (Fin S.card)
    rw [holds_iff_of_isOrd (A := Fin S.card) (ordOf hS) (isOrd_ordOf hS) q, canon_eq hS]
  · exact absurd hI (by simp)

theorem decode_total (q : Param) (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode S).isSome := by
  unfold decode
  simp [orderOK_of_wf q hW]

end Decoder

/-! ## Examples -/

/-- The CRPQ `γ(x, y) = x —a⁺(a + b)→ y ∧ y —(b + c)→ z` over the alphabet
`{a, b}` (`c` is the out-of-alphabet letter `9`), with the bound `k = 1000`. -/
def exampleInstance : Instance :=
  ⟨2, [⟨[5, 7], [⟨5, [.plus 0, .alt [0, 1] ], 7⟩, ⟨7, [.alt [1, 9] ], 12⟩]⟩], 1000⟩

#guard (nodes exampleInstance).length = 84
#guard kcap exampleInstance = 48
#guard decode (encPres exampleInstance) = some (readInstance exampleInstance)
#guard (readInstance exampleInstance).query.map (·.atoms.map (·.label)) =
  [ [ [.plus 0, .alt [0, 1] ], [.alt [1, 2] ] ] ]

/-- The computable decoding of well-formed structures. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode
  sound _ I hI := decode_sound q I hI
  total _ hpos hW := decode_total q hpos hW

end Spec

/-- Corollary 6.4, item 3: the minimization problems for CRPQs and for
UCRPQs, restricted to input queries over simple regular expressions, are
Π^p_2-hard. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.ComplexityClass.Hard (DescriptiveComplexity.PiP 2) (Spec.wellFormed q ⊓ Spec.problem q)
