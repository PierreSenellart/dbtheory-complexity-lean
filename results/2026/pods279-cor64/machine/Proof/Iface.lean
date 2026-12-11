import Proof.Defin
import Proof.Sem

/-!
# An abstract interface between ordered structures and databases

An `Iface` describes how the structures `M i` represent the databases `D i`: some elements
(`num`) stand for domain values (`val`), and equality of values, the constants, and the database
relations are definable on them.
-/

set_option linter.unusedVariables false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Problem

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type}

structure Iface (M : ι → Ordered.Structure L) (C : ι → Prop) (S : List ℕ) where
  D : ι → Database
  num : ∀ i, Fin (M i).size → Prop
  val : ∀ i, Fin (M i).size → ℕ
  conf : ∀ i, C i → Conforms S (D i)
  val_adom : ∀ i, C i → ∀ p, num i p → val i p ∈ (D i).adom
  adom_rep : ∀ i, C i → ∀ c ∈ (D i).adom, ∃ p, num i p ∧ val i p = c
  defNum : Def M C (fun i (v : Fin 1 → Fin (M i).size) => num i (v 0))
  defEq : Def M C (fun i (v : Fin 2 → Fin (M i).size) =>
    num i (v 0) ∧ num i (v 1) ∧ val i (v 0) = val i (v 1))
  defConst : ∀ c : ℕ, Def M C (fun i (v : Fin 1 → Fin (M i).size) => num i (v 0) ∧ val i (v 0) = c)
  defRel : ∀ r k : ℕ, Def M C (fun i (v : Fin k → Fin (M i).size) =>
    (∀ j, num i (v j)) ∧ List.ofFn (fun j => val i (v j)) ∈ (D i).getD r ∅)

variable {M : ι → Ordered.Structure L} {C : ι → Prop} {S : List ℕ} (I : Iface M C S)

namespace Iface

/-- The values of a tuple of elements. -/
def tv (i : ι) {n : ℕ} (x : Fin n → Fin (M i).size) : List ℕ := List.ofFn fun j => I.val i (x j)

theorem length_tv (i : ι) {n : ℕ} (x : Fin n → Fin (M i).size) : (I.tv i x).length = n := by
  simp [tv]

theorem getElem_tv (i : ι) {n : ℕ} (x : Fin n → Fin (M i).size) (j : ℕ) (hj : j < n) :
    (I.tv i x)[j]'(by simp [tv, hj]) = I.val i (x ⟨j, hj⟩) := by
  simp [tv]

theorem tv_eq_iff (i : ι) {n : ℕ} (x y : Fin n → Fin (M i).size) :
    I.tv i x = I.tv i y ↔ ∀ j, I.val i (x j) = I.val i (y j) := by
  simp only [tv]
  constructor
  · intro h j
    have := congrArg (fun l => l[j.1]?) h
    simpa using this
  · intro h; exact List.ofFn_inj.mpr (funext h)

/-- Every list of active-domain values is represented by elements. -/
theorem exists_rep {i : ι} (hi : C i) {t : List ℕ} (ht : ∀ c ∈ t, c ∈ (I.D i).adom) :
    ∃ x : Fin t.length → Fin (M i).size, (∀ j, I.num i (x j)) ∧ I.tv i x = t := by
  have h : ∀ j : Fin t.length, ∃ p, I.num i p ∧ I.val i p = t[j] :=
    fun j => I.adom_rep i hi _ (ht _ (List.getElem_mem _))
  choose x hx using h
  refine ⟨x, fun j => (hx j).1, ?_⟩
  apply List.ext_getElem (by simp [tv])
  intro j h1 h2
  simp [tv, (hx ⟨j, h2⟩).2]

theorem exists_rep' {i : ι} (hi : C i) {t : List ℕ} {n : ℕ} (hn : t.length = n)
    (ht : ∀ c ∈ t, c ∈ (I.D i).adom) :
    ∃ x : Fin n → Fin (M i).size, (∀ j, I.num i (x j)) ∧ I.tv i x = t := by
  subst hn; exact I.exists_rep hi ht

theorem tv_adom {i : ι} (hi : C i) {n : ℕ} {x : Fin n → Fin (M i).size}
    (hx : ∀ j, I.num i (x j)) : ∀ c ∈ I.tv i x, c ∈ (I.D i).adom := by
  intro c hc
  simp only [tv, List.mem_ofFn] at hc
  obtain ⟨j, rfl⟩ := hc
  exact I.val_adom i hi _ (hx j)

/-! ### Instantiating the interface at variables -/

theorem defNumAt {α : Type} (x : α) : Def M C (fun i (v : α → Fin (M i).size) => I.num i (v x)) :=
  I.defNum.relabel (fun _ => x)

theorem defEqAt {α : Type} (x y : α) : Def M C (fun i (v : α → Fin (M i).size) =>
    I.num i (v x) ∧ I.num i (v y) ∧ I.val i (v x) = I.val i (v y)) :=
  (I.defEq.relabel (![x, y])).congr fun i _ v => by simp

theorem defConstAt {α : Type} (c : ℕ) (x : α) :
    Def M C (fun i (v : α → Fin (M i).size) => I.num i (v x) ∧ I.val i (v x) = c) :=
  (I.defConst c).relabel (fun _ => x)

theorem defRelAt {α : Type} (r : ℕ) {k : ℕ} (xs : Fin k → α) :
    Def M C (fun i (v : α → Fin (M i).size) =>
      (∀ j, I.num i (v (xs j))) ∧ I.tv i (v ∘ xs) ∈ (I.D i).getD r ∅) :=
  (I.defRel r k).relabel xs

theorem defAllNum {α : Type} {k : ℕ} (xs : Fin k → α) :
    Def M C (fun i (v : α → Fin (M i).size) => ∀ j, I.num i (v (xs j))) :=
  Def.finAll fun j => I.defNumAt (xs j)

/-- Guarded equality of the values of two tuples. -/
theorem defTvEq {α : Type} {k : ℕ} (xs ys : Fin k → α) :
    Def M C (fun i (v : α → Fin (M i).size) =>
      (∀ j, I.num i (v (xs j))) ∧ (∀ j, I.num i (v (ys j))) ∧ I.tv i (v ∘ xs) = I.tv i (v ∘ ys)) :=
  (Def.finAll fun j => I.defEqAt (xs j) (ys j)).congr fun i _ v => by
    rw [tv_eq_iff]
    constructor
    · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2⟩
    · rintro ⟨h1, h2, h3⟩ j; exact ⟨h1 j, h2 j, h3 j⟩

end Iface

end PGQ
