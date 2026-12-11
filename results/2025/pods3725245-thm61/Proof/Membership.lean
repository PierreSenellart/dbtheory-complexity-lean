import Spec
import Proof.Basic
import DescriptiveComplexity.Numbers.Unary

/-!
# `RES_set(L)` is in NP

The existential second-order definition guesses, for each letter `a ∈ Σ`, a binary relation
`R_a` (the removed `a`-facts) and a ternary relation `J_a` (an injection of the removed facts
into the marked set). The first-order kernel checks that `other` is empty, that removed facts
are facts, that `J` is an injection of the removed facts into the marked set, and that no word
of `L` labels a walk avoiding the removed facts (a first-order condition, `L` being finite).
-/

namespace Res

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable (q : Param)

/-- The second-order block. -/
def blk : SOBlock where
  ι := {a // a ∈ q.alphabet} × Bool
  arity i := if i.2 then 3 else 2

/-- The language of the kernel. -/
abbrev KL : Language := (Spec.L q).sum (blk q).lang

variable {q}

def eR (a : {a // a ∈ q.alphabet}) : (KL q).Relations 2 := Sum.inl (Spec.Rel.edge a)
def oR : (KL q).Relations 2 := Sum.inl Spec.Rel.other
def bR : (KL q).Relations 1 := Sum.inl Spec.Rel.budget
def rR (a : {a // a ∈ q.alphabet}) : (KL q).Relations 2 := Sum.inr ⟨(a, false), rfl⟩
def jR (a : {a // a ∈ q.alphabet}) : (KL q).Relations 3 := Sum.inr ⟨(a, true), rfl⟩

section Formulas

variable {α : Type}

def fo2 (R : (KL q).Relations 2) (x y : α) : (KL q).Formula α :=
  Relations.formula₂ R (Term.var x) (Term.var y)

def fo3 (R : (KL q).Relations 3) (x y z : α) : (KL q).Formula α :=
  Relations.formula R ![Term.var x, Term.var y, Term.var z]

def fo1 (R : (KL q).Relations 1) (x : α) : (KL q).Formula α :=
  Relations.formula₁ R (Term.var x)

def eqv (x y : α) : (KL q).Formula α := Term.equal (Term.var x) (Term.var y)

/-- A step of a walk labeled `ℓ` along a non-removed fact. -/
def stepF (ℓ : ℕ) (x y : α) : (KL q).Formula α :=
  if h : ℓ ∈ q.alphabet then fo2 (eR ⟨ℓ, h⟩) x y ⊓ ∼(fo2 (rR ⟨ℓ, h⟩) x y) else ⊥

end Formulas

/-- No walk labeled `w` avoids the removed facts. -/
noncomputable def noWalkF (w : List ℕ) : (KL q).Sentence :=
  ∼(Formula.iExs (Fin (w.length + 1))
    (BoundedFormula.iInf fun i : Fin w.length =>
      stepF (q := q) (w.get i) (Sum.inr i.castSucc) (Sum.inr i.succ)))

/-- The kernel. -/
noncomputable def kernel : (KL q).Sentence :=
  Formula.iAlls (Fin 2) (∼(fo2 oR (Sum.inr 0) (Sum.inr 1))) ⊓
  BoundedFormula.iInf (fun a : {a // a ∈ q.alphabet} =>
    Formula.iAlls (Fin 2) (fo2 (rR a) (Sum.inr 0) (Sum.inr 1) ⟹
      fo2 (eR a) (Sum.inr 0) (Sum.inr 1))) ⊓
  BoundedFormula.iInf (fun a : {a // a ∈ q.alphabet} =>
    Formula.iAlls (Fin 2) (fo2 (rR a) (Sum.inr 0) (Sum.inr 1) ⟹
      Formula.iExs Unit (fo1 bR (Sum.inr ()) ⊓
        fo3 (jR a) (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 1)) (Sum.inr ())))) ⊓
  BoundedFormula.iInf (fun ab : {a // a ∈ q.alphabet} × {a // a ∈ q.alphabet} =>
    Formula.iAlls (Fin 5) (fo3 (jR ab.1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 4) ⊓
        fo3 (jR ab.2) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4) ⟹
      (if ab.1 = ab.2 then eqv (Sum.inr 0) (Sum.inr 2) ⊓ eqv (Sum.inr 1) (Sum.inr 3) else ⊥))) ⊓
  BoundedFormula.iInf (fun w : {w // w ∈ q.lang} => noWalkF (q := q) w.1)

/-! ### Semantics of the kernel -/

section Semantics

variable {A : Type} [(Spec.L q).Structure A] (ρ : (blk q).Assignment A)

/-- The removed `a`-facts. -/
def Rm (a : {a // a ∈ q.alphabet}) (x y : A) : Prop := ρ (a, false) ![x, y]

/-- The guessed injection. -/
def Jm (a : {a // a ∈ q.alphabet}) (x y z : A) : Prop := ρ (a, true) ![x, y, z]

/-- The `ℓ`-facts. -/
def Ed (a : {a // a ∈ q.alphabet}) (x y : A) : Prop := RelMap (edgeRel (q := q) a) ![x, y]

end Semantics

/-! ### Generic realization lemmas -/

section Realize

variable {M : Type} [(KL q).Structure M] {α : Type} {v : α → M}

@[simp] theorem realize_fo2 {R : (KL q).Relations 2} {x y : α} :
    (fo2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  simp [fo2, Formula.realize_rel₂]

@[simp] theorem realize_fo1 {R : (KL q).Relations 1} {x : α} :
    (fo1 R x).Realize v ↔ RelMap R ![v x] := by
  simp [fo1, Formula.realize_rel₁]

@[simp] theorem realize_fo3 {R : (KL q).Relations 3} {x y z : α} :
    (fo3 R x y z).Realize v ↔ RelMap R ![v x, v y, v z] := by
  rw [fo3, Formula.realize_rel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

@[simp] theorem realize_eqv {x y : α} : (eqv (q := q) x y).Realize v ↔ v x = v y := by
  simp [eqv]

theorem realize_iInf' {β : Type} [Finite β] {f : β → (KL q).Formula α} :
    Formula.Realize (BoundedFormula.iInf f) v ↔ ∀ b, (f b).Realize v :=
  BoundedFormula.realize_iInf

theorem realize_stepF {ℓ : ℕ} {x y : α} :
    (stepF (q := q) ℓ x y).Realize v ↔
      ∃ h : ℓ ∈ q.alphabet, RelMap (eR ⟨ℓ, h⟩) ![v x, v y] ∧ ¬ RelMap (rR ⟨ℓ, h⟩) ![v x, v y] := by
  unfold stepF
  split_ifs with h
  · simp [h]
  · simp [h]

theorem realize_noWalkF {w : List ℕ} :
    M ⊨ noWalkF (q := q) w ↔ ¬ ∃ xs : Fin (w.length + 1) → M, ∀ i : Fin w.length,
      ∃ h : w.get i ∈ q.alphabet, RelMap (eR ⟨w.get i, h⟩) ![xs i.castSucc, xs i.succ] ∧
        ¬ RelMap (rR ⟨w.get i, h⟩) ![xs i.castSucc, xs i.succ] := by
  unfold noWalkF
  simp only [Sentence.Realize, Formula.realize_not, Formula.realize_iExs, realize_iInf',
    realize_stepF, Sum.elim_inr]

end Realize

/-! ### The kernel, in terms of an assignment -/

section Semantics2

variable {A : Type} [(Spec.L q).Structure A]

/-- The semantic content of the kernel under an assignment. -/
def KSem (ρ : (blk q).Assignment A) : Prop :=
  ¬ HasOther q A ∧
  (∀ a x y, Rm ρ a x y → Ed a x y) ∧
  (∀ a x y, Rm ρ a x y → ∃ z, z ∈ Budget q A ∧ Jm ρ a x y z) ∧
  (∀ a b x y x' y' z, Jm ρ a x y z → Jm ρ b x' y' z → a = b ∧ x = x' ∧ y = y') ∧
  (∀ w ∈ q.lang, ¬ ∃ xs : Fin (w.length + 1) → A, ∀ i : Fin w.length,
      ∃ h : w.get i ∈ q.alphabet, Ed ⟨w.get i, h⟩ (xs i.castSucc) (xs i.succ) ∧
        ¬ Rm ρ ⟨w.get i, h⟩ (xs i.castSucc) (xs i.succ))

theorem realize_kernel (ρ : (blk q).Assignment A) :
    (@Sentence.Realize (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) kernel) ↔
      KSem ρ := by
  let := (blk q).structure ρ
  have hE : ∀ a (u : Fin 2 → A), RelMap (L := KL q) (M := A) (eR a) u ↔
      RelMap (edgeRel (q := q) a) u := fun _ _ => Iff.rfl
  have hO : ∀ (u : Fin 2 → A), RelMap (L := KL q) (M := A) oR u ↔
      RelMap (otherRel (q := q)) u := fun _ => Iff.rfl
  have hB : ∀ (u : Fin 1 → A), RelMap (L := KL q) (M := A) bR u ↔
      RelMap (budgetRel (q := q)) u := fun _ => Iff.rfl
  have hR : ∀ a (u : Fin 2 → A), RelMap (L := KL q) (M := A) (rR a) u ↔ ρ (a, false) u :=
    fun _ _ => Iff.rfl
  have hJ : ∀ a (u : Fin 3 → A), RelMap (L := KL q) (M := A) (jR a) u ↔ ρ (a, true) u :=
    fun _ _ => Iff.rfl
  unfold kernel KSem
  simp only [Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not,
    realize_iInf', Formula.realize_imp, Formula.realize_iExs, realize_fo1, realize_fo2,
    realize_fo3, Sum.elim_inr, Sum.elim_inl, hE, hO, hB, hR, hJ, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · constructor
    · rintro h ⟨x, y, hxy⟩
      exact h ![x, y] (by simpa using hxy)
    · intro h i hi
      exact h ⟨i 0, i 1, hi⟩
  · constructor
    · intro h a x y hr
      exact h a ![x, y] hr
    · intro h a i hr
      exact h a (i 0) (i 1) hr
  · constructor
    · intro h a x y hr
      obtain ⟨j, hj1, hj2⟩ := h a ![x, y] hr
      exact ⟨j (), hj1, hj2⟩
    · intro h a i hr
      obtain ⟨z, hz1, hz2⟩ := h a (i 0) (i 1) hr
      exact ⟨fun _ => z, hz1, hz2⟩
  · constructor
    · intro h a b x y x' y' z h1 h2
      have := h (a, b) ![x, y, x', y', z] ⟨h1, h2⟩
      split_ifs at this with hab
      · simp only [Formula.realize_inf, realize_eqv, Sum.elim_inr] at this
        exact ⟨hab, by simpa using this⟩
      · exact this.elim
    · intro h ab i hi
      obtain ⟨hab, h1, h2⟩ := h ab.1 ab.2 (i 0) (i 1) (i 2) (i 3) (i 4) hi.1 hi.2
      rw [ite_eq_left hab]
      simp only [Formula.realize_inf, realize_eqv, Sum.elim_inr]
      exact ⟨h1, h2⟩
  · constructor
    · intro h w hw
      have := (realize_noWalkF (M := A) (q := q)).mp (h ⟨w, hw⟩)
      exact this
    · intro h w
      exact (realize_noWalkF (M := A) (q := q)).mpr (h w.1 w.2)

end Semantics2

/-! ### Walks as sequences -/

theorem swalk_iff {A : Type} {F : Set (ℕ × A × A)} : ∀ (w : List ℕ) (x : A),
    SWalkFrom F x w ↔ ∃ xs : Fin (w.length + 1) → A, xs 0 = x ∧
      ∀ i : Fin w.length, (w.get i, xs i.castSucc, xs i.succ) ∈ F
  | [], x => by
    simp only [SWalkFrom, List.length_nil, true_iff]
    exact ⟨fun _ => x, rfl, fun i => i.elim0⟩
  | a :: w, x => by
    simp only [SWalkFrom]
    constructor
    · rintro ⟨y, hy, hw⟩
      obtain ⟨ys, hys0, hys⟩ := (swalk_iff w y).mp hw
      refine ⟨Fin.cons x ys, rfl, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · show (a, x, ys 0) ∈ F
        rw [hys0]
        exact hy
      · exact hys j
    · rintro ⟨xs, hx0, hxs⟩
      refine ⟨xs 1, ?_, (swalk_iff w (xs 1)).mpr ⟨fun j => xs j.succ, rfl, fun j => ?_⟩⟩
      · have := hxs 0
        rw [← hx0]
        exact this
      · exact hxs j.succ

/-! ### The definability theorem -/

section Def

variable {A : Type} [(Spec.L q).Structure A]

theorem resHolds_iff [Finite A] [Nonempty A] :
    ResHolds q A ↔ ∃ ρ : (blk q).Assignment A, KSem ρ := by
  classical
  constructor
  · rintro ⟨-, hoth, R, hRsub, hnsat, hcard⟩
    let P : {a // a ∈ q.alphabet} × A × A → Prop := fun p => (p.1.1, p.2.1, p.2.2) ∈ R
    let Q : A → Prop := fun z => z ∈ Budget q A
    have hPR : {p | P p}.ncard = R.ncard := by
      let f : {a // a ∈ q.alphabet} × A × A → ℕ × A × A := fun p => (p.1.1, p.2)
      have hf : Function.Injective f := by
        rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ h
        simp only [f, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      rw [← Set.ncard_image_of_injective _ hf]
      congr 1
      ext ⟨ℓ, x, y⟩
      constructor
      · rintro ⟨⟨⟨b, hb⟩, x', y'⟩, hp, he⟩
        simp only [f, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact hp
      · intro hp
        obtain ⟨h, -⟩ := hRsub hp
        exact ⟨(⟨ℓ, h⟩, x, y), hp, rfl⟩
    have hQ : {z | Q z}.ncard = (Budget q A).ncard := rfl
    obtain ⟨e⟩ := (nonempty_embedding_iff_ncard_le' P Q).mpr (by rw [hPR, hQ]; exact hcard)
    let ρ : (blk q).Assignment A := fun i =>
      match i with
      | (a, false) => fun u : Fin 2 → A => (a.1, u 0, u 1) ∈ R
      | (a, true) => fun u : Fin 3 → A => ∃ h : (a.1, u 0, u 1) ∈ R,
          (e ⟨(a, u 0, u 1), h⟩).1 = u 2
    have hRm : ∀ a x y, Rm ρ a x y ↔ (a.1, x, y) ∈ R := fun _ _ _ => Iff.rfl
    have hJm : ∀ a x y z, Jm ρ a x y z ↔
        ∃ h : (a.1, x, y) ∈ R, (e ⟨(a, x, y), h⟩).1 = z := fun _ _ _ _ => Iff.rfl
    refine ⟨ρ, hoth, ?_, ?_, ?_, ?_⟩
    · intro a x y hr
      rw [hRm] at hr
      obtain ⟨h, hrel⟩ := hRsub hr
      exact hrel
    · intro a x y hr
      rw [hRm] at hr
      exact ⟨(e ⟨(a, x, y), hr⟩).1, (e ⟨(a, x, y), hr⟩).2, (hJm _ _ _ _).mpr ⟨hr, rfl⟩⟩
    · intro a b x y x' y' z h1 h2
      obtain ⟨hr1, he1⟩ := (hJm _ _ _ _).mp h1
      obtain ⟨hr2, he2⟩ := (hJm _ _ _ _).mp h2
      have := e.injective (Subtype.ext (he1.trans he2.symm))
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
      exact this
    · intro w hw ⟨xs, hxs⟩
      refine hnsat ⟨w, hw, xs 0, (swalk_iff w (xs 0)).mpr ⟨xs, rfl, fun i => ?_⟩⟩
      obtain ⟨h, hed, hnr⟩ := hxs i
      exact ⟨⟨h, hed⟩, fun hr => hnr ((hRm _ _ _).mpr hr)⟩
  · rintro ⟨ρ, hoth, hsub, hinj1, hinj2, hnw⟩
    refine ⟨‹Finite A›, hoth, {p | ∃ h : p.1 ∈ q.alphabet, Rm ρ ⟨p.1, h⟩ p.2.1 p.2.2}, ?_, ?_, ?_⟩
    · rintro ⟨ℓ, x, y⟩ ⟨h, hr⟩
      exact ⟨h, hsub _ _ _ hr⟩
    · rintro ⟨w, hw, x, hwalk⟩
      obtain ⟨xs, -, hxs⟩ := (swalk_iff w x).mp hwalk
      refine hnw w hw ⟨xs, fun i => ?_⟩
      obtain ⟨⟨h, hed⟩, hnr⟩ := hxs i
      exact ⟨h, hed, fun hr => hnr ⟨h, hr⟩⟩
    · have hz : ∀ p : ℕ × A × A, ∃ z : A, (∃ h : p.1 ∈ q.alphabet, Rm ρ ⟨p.1, h⟩ p.2.1 p.2.2) →
          z ∈ Budget q A ∧ ∃ h : p.1 ∈ q.alphabet, Jm ρ ⟨p.1, h⟩ p.2.1 p.2.2 z := by
        intro p
        by_cases hp : ∃ h : p.1 ∈ q.alphabet, Rm ρ ⟨p.1, h⟩ p.2.1 p.2.2
        · obtain ⟨h, hr⟩ := hp
          obtain ⟨z, hz1, hz2⟩ := hinj1 _ _ _ hr
          exact ⟨z, fun _ => ⟨hz1, h, hz2⟩⟩
        · exact ⟨Classical.arbitrary A, fun h => absurd h hp⟩
      choose f hf using hz
      refine Set.ncard_le_ncard_of_injOn f (fun p hp => (hf p hp).1) ?_ (Set.toFinite _)
      intro p hp p' hp' hpp
      obtain ⟨-, h, hj⟩ := hf p hp
      obtain ⟨-, h', hj'⟩ := hf p' hp'
      rw [hpp] at hj
      obtain ⟨hab, hx, hy⟩ := hinj2 _ _ _ _ _ _ _ hj hj'
      obtain ⟨ℓ, x, y⟩ := p
      obtain ⟨ℓ', x', y'⟩ := p'
      simp only [Subtype.mk.injEq] at hab
      simp only at hx hy
      rw [hab, hx, hy]

end Def

/-- **Membership**: `RES_set(L)` is `Σ₁`-definable. -/
theorem problem_sigma : SigmaSODefinable 1 (Spec.problem q) := by
  refine ⟨[blk q], rfl, kernel, fun A _ _ _ => ?_⟩
  change ResHolds q A ↔ ∃ ρ : (blk q).Assignment A, _
  exact (resHolds_iff).trans (exists_congr fun ρ => (realize_kernel ρ).symm)

/-- **`RES_set(L)` is in NP** (on well-formed instances, which are all instances). -/
theorem mem_NP : Spec.wellFormed q ⊓ Spec.problem q ∈ NP :=
  problem_sigma.inf_ofSentence (Spec.wfSentence q)

end Res
