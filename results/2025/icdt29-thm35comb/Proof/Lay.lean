import Spec
import DescriptiveComplexity.OrderWalk

/-!
# Layouts: token strings written by first-order interpretations

A layout describes a token string by nested loops over the elements of an ordered input
structure. Its interpretation (a relativized first-order interpretation into word structures)
spells exactly the string the layout generates.
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

attribute [local instance low] Classical.propDecidable

/-- The bit of a token: constant, or the equality of two coordinates. -/
inductive BitS (D : ℕ) where
  | ff
  | tt
  | eq (i j : Fin D)

/-- A layout over `D` coordinates. -/
inductive Lay (L : FirstOrder.Language.{0, 0}) (D : ℕ) : Type where
  | nil
  | tok (κ : Kind) (b : BitS D)
  | app (x y : Lay L D)
  | each (c : (L.sum Language.order).Formula (Fin D)) (body : Lay L D)

namespace Lay

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}

/-- The leaves of a layout, as paths of choices at the `app` nodes. -/
def leaves : Lay L D → List (List Bool)
  | nil => []
  | tok _ _ => [([] : List Bool)]
  | app x y => (leaves x).map (false :: ·) ++ (leaves y).map (true :: ·)
  | each _ body => leaves body

def leafKind : Lay L D → List Bool → Kind
  | tok κ _, [] => κ
  | app x _, false :: p => leafKind x p
  | app _ y, true :: p => leafKind y p
  | each _ body, p => leafKind body p
  | _, _ => .univ

def leafBit : Lay L D → List Bool → BitS D
  | tok _ b, [] => b
  | app x _, false :: p => leafBit x p
  | app _ y, true :: p => leafBit y p
  | each _ body, p => leafBit body p
  | _, _ => .ff

section Sem

variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

/-- The elements in increasing order. -/
noncomputable def es (A : Type) [LinearOrder A] [Fintype A] : List A :=
  (Finset.univ : Finset A).sort (· ≤ ·)

noncomputable def bitE (b : BitS D) (v : Fin D → A) : Bool :=
  match b with
  | .ff => false
  | .tt => true
  | .eq i j => decide (v i = v j)

/-- The token string generated at depth `d` with coordinates `v`. -/
noncomputable def run : Lay L D → ℕ → (Fin D → A) → List Token
  | nil, _, _ => []
  | tok κ b, _, v => [(κ, bitE b v)]
  | app x y, d, v => run x d v ++ run y d v
  | each c body, d, v =>
    if h : d < D then
      ((es A).filter fun e => decide (c.Realize (Function.update v ⟨d, h⟩ e))).flatMap
        fun e => run body (d + 1) (Function.update v ⟨d, h⟩ e)
    else []

/-- The addresses (leaf, coordinates) of the generated tokens, in order. -/
noncomputable def addrs : Lay L D → ℕ → (Fin D → A) → List (List Bool × (Fin D → A))
  | nil, _, _ => []
  | tok _ _, _, v => [([], v)]
  | app x y, d, v =>
    (addrs x d v).map (fun a => (false :: a.1, a.2)) ++ (addrs y d v).map (fun a => (true :: a.1, a.2))
  | each c body, d, v =>
    if h : d < D then
      ((es A).filter fun e => decide (c.Realize (Function.update v ⟨d, h⟩ e))).flatMap
        fun e => addrs body (d + 1) (Function.update v ⟨d, h⟩ e)
    else []

noncomputable def tokAt (lay : Lay L D) (p : List Bool) (v : Fin D → A) : Token :=
  (leafKind lay p, bitE (leafBit lay p) v)

theorem run_eq : ∀ (lay : Lay L D) (d : ℕ) (v : Fin D → A),
    (addrs lay d v).map (fun a => tokAt lay a.1 a.2) = run lay d v
  | nil, _, _ => rfl
  | tok κ b, _, v => rfl
  | app x y, d, v => by
    simp only [addrs, run, List.map_append, List.map_map]
    rw [← run_eq x d v, ← run_eq y d v]
    rfl
  | each c body, d, v => by
    simp only [addrs, run]
    split
    · rw [List.map_flatMap]
      congr 1
      funext e
      rw [← run_eq body]
      rfl
    · rfl

theorem mem_leaves : ∀ (lay : Lay L D) (d : ℕ) (v : Fin D → A), ∀ a ∈ addrs lay d v, a.1 ∈ leaves lay
  | nil, _, _, a, h => by simp [addrs] at h
  | tok κ b, _, v, a, h => by simp [addrs] at h; subst h; simp [leaves]
  | app x y, d, v, a, h => by
    simp only [addrs, List.mem_append, List.mem_map] at h
    simp only [leaves, List.mem_append, List.mem_map]
    rcases h with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨b.1, mem_leaves x d v b hb, rfl⟩
    · exact Or.inr ⟨b.1, mem_leaves y d v b hb, rfl⟩
  | each c body, d, v, a, h => by
    simp only [addrs] at h
    split at h
    · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp h
      exact mem_leaves body _ _ a he
    · simp at h

/-- Coordinates below the current depth are not changed. -/
theorem addrs_low : ∀ (lay : Lay L D) (d : ℕ) (v : Fin D → A), ∀ a ∈ addrs lay d v,
    ∀ i : Fin D, i.val < d → a.2 i = v i
  | nil, _, _, a, h => by simp [addrs] at h
  | tok κ b, _, v, a, h => by simp [addrs] at h; subst h; intros; rfl
  | app x y, d, v, a, h => by
    simp only [addrs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact addrs_low x d v b hb
    · exact addrs_low y d v b hb
  | each c body, d, v, a, h => by
    simp only [addrs] at h
    split at h
    · rename_i hd
      obtain ⟨e, -, he⟩ := List.mem_flatMap.mp h
      intro i hi
      rw [addrs_low body _ _ a he i (by omega), Function.update_of_ne]
      intro h'; rw [h'] at hi; simp at hi
    · simp at h

/-- The coordinate set at a loop. -/
theorem addrs_coord {body : Lay L D} {d : ℕ}
    (h : d < D) {v : Fin D → A} {e : A} :
    ∀ a ∈ addrs body (d + 1) (Function.update v ⟨d, h⟩ e), a.2 ⟨d, h⟩ = e := fun a ha => by
  rw [addrs_low body _ _ a ha ⟨d, h⟩ (by simp)]
  simp

variable (A) in
/-- The loop conditions only read the coordinates already set. -/
def Scoped : Lay L D → ℕ → Prop
  | nil, _ => True
  | tok _ _, _ => True
  | app x y, d => Scoped x d ∧ Scoped y d
  | each c body, d => (∀ v v' : Fin D → A, (∀ i : Fin D, i.val ≤ d → v i = v' i) →
      (c.Realize v ↔ c.Realize v')) ∧ Scoped body (d + 1)

/-- Membership of a tagged tuple in the domain of a leaf. -/
def domSem : Lay L D → List Bool → ℕ → (Fin D → A) → Prop
  | tok _ _, [], d, v => ∀ i : Fin D, d ≤ i.val → ∀ a, v i ≤ a
  | app x _, false :: p, d, v => domSem x p d v
  | app _ y, true :: p, d, v => domSem y p d v
  | each c body, p, d, v => ∃ _ : d < D, c.Realize v ∧ domSem body p (d + 1) v
  | _, _, _, _ => False

/-- The order of the addresses. -/
def ltS : Lay L D → List Bool → List Bool → ℕ → (Fin D → A) → (Fin D → A) → Prop
  | app x _, false :: p, false :: q, d, v, w => ltS x p q d v w
  | app _ _, false :: _, true :: _, _, _, _ => True
  | app _ y, true :: p, true :: q, d, v, w => ltS y p q d v w
  | each _ body, p, q, d, v, w => ∃ h : d < D, v ⟨d, h⟩ < w ⟨d, h⟩ ∨
      (v ⟨d, h⟩ = w ⟨d, h⟩ ∧ ltS body p q (d + 1) v w)
  | _, _, _, _, _, _ => False

theorem mem_es (a : A) : a ∈ es A := by simp [es]

theorem es_sorted : (es A).Pairwise (· < ·) := by
  unfold es
  exact (Finset.sortedLT_sort (Finset.univ : Finset A)).pairwise

theorem mem_addrs : ∀ (lay : Lay L D) (d : ℕ) (v : Fin D → A), Scoped A lay d →
    (∀ i : Fin D, d ≤ i.val → ∀ a, v i ≤ a) → ∀ (p : List Bool) (w : Fin D → A),
    (p, w) ∈ addrs lay d v ↔ (∀ i : Fin D, i.val < d → w i = v i) ∧ domSem lay p d w
  | nil, d, v, _, _, p, w => by simp [addrs, domSem]
  | tok κ b, d, v, _, hv, p, w => by
    simp only [addrs, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun _ _ => rfl, hv⟩
    · rintro ⟨h1, h2⟩
      cases p with
      | cons b p => simp [domSem] at h2
      | nil =>
        refine ⟨rfl, funext fun i => ?_⟩
        rcases Nat.lt_or_ge i.val d with h | h
        · exact h1 i h
        · exact le_antisymm (h2 i h _) (hv i h _)
  | app x y, d, v, hs, hv, p, w => by
    simp only [addrs, List.mem_append, List.mem_map]
    cases p with
    | nil => simp [domSem]
    | cons b p =>
      cases b with
      | false =>
        simp only [domSem]
        rw [← mem_addrs x d v hs.1 hv p w]
        constructor
        · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
          · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at he
            obtain ⟨rfl, rfl⟩ := he; exact ha
          · simp at he
        · intro h; exact Or.inl ⟨(p, w), h, rfl⟩
      | true =>
        simp only [domSem]
        rw [← mem_addrs y d v hs.2 hv p w]
        constructor
        · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
          · simp at he
          · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at he
            obtain ⟨rfl, rfl⟩ := he; exact ha
        · intro h; exact Or.inr ⟨(p, w), h, rfl⟩
  | each c body, d, v, hs, hv, p, w => by
    simp only [addrs, domSem]
    by_cases hd : d < D
    · rw [dif_pos hd]
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      have hv' : ∀ e, ∀ i : Fin D, d + 1 ≤ i.val → ∀ a, Function.update v ⟨d, hd⟩ e i ≤ a := by
        intro e i hi a
        rw [Function.update_of_ne (by intro h; rw [h] at hi; simp at hi)]
        exact hv i (by omega) a
      constructor
      · rintro ⟨e, ⟨-, hc⟩, hm⟩
        rw [mem_addrs body (d + 1) _ hs.2 (hv' e) p w] at hm
        obtain ⟨h1, h2⟩ := hm
        refine ⟨fun i hi => ?_, hd, ?_, h2⟩
        · rw [h1 i (by omega), Function.update_of_ne]
          intro h; rw [h] at hi; simp at hi
        · refine (hs.1 _ _ fun i hi => ?_).mp hc
          exact (h1 i (by omega)).symm
      · rintro ⟨h1, -, hc, h2⟩
        refine ⟨w ⟨d, hd⟩, ⟨mem_es _, ?_⟩, ?_⟩
        · refine (hs.1 _ _ fun i hi => ?_).mpr hc
          rcases Nat.lt_or_ge i.val d with h | h
          · rw [Function.update_of_ne (by intro h'; rw [h'] at h; simp at h)]; exact (h1 i h).symm
          · have : i = ⟨d, hd⟩ := Fin.ext (by simp; omega)
            subst this; simp
        · rw [mem_addrs body (d + 1) _ hs.2 (hv' _) p w]
          refine ⟨fun i hi => ?_, h2⟩
          rcases Nat.lt_or_ge i.val d with h | h
          · rw [Function.update_of_ne (by intro h'; rw [h'] at h; simp at h)]; exact h1 i h
          · have : i = ⟨d, hd⟩ := Fin.ext (by simp; omega)
            subst this; simp
    · rw [dif_neg hd]
      simp only [List.not_mem_nil, false_iff, not_and, not_exists]
      intro _ h; exact absurd h hd

theorem addrs_sorted : ∀ (lay : Lay L D) (d : ℕ) (v : Fin D → A),
    (addrs lay d v).Pairwise fun a b => ltS lay a.1 b.1 d a.2 b.2
  | nil, _, _ => by simp [addrs]
  | tok κ b, _, v => by simp [addrs]
  | app x y, d, v => by
    simp only [addrs]
    rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(addrs_sorted x d v).imp fun h => ?_, (addrs_sorted y d v).imp fun h => ?_, ?_⟩
    · simpa [ltS] using h
    · simpa [ltS] using h
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨a', -, rfl⟩ := ha
      obtain ⟨b', -, rfl⟩ := hb
      simp [ltS]
  | each c body, d, v => by
    simp only [addrs]
    split
    · rename_i hd
      rw [List.pairwise_flatMap]
      refine ⟨fun e _ => (addrs_sorted body (d + 1) _).imp_of_mem fun ha hb h => ?_, ?_⟩
      · exact ⟨hd, Or.inr ⟨by rw [addrs_coord hd _ ha, addrs_coord hd _ hb], h⟩⟩
      · refine (List.Pairwise.filter _ es_sorted).imp fun {e e'} hlt => ?_
        intro a ha b hb
        exact ⟨hd, Or.inl (by rw [addrs_coord hd _ ha, addrs_coord hd _ hb]; exact hlt)⟩
    · simp

end Sem


end Lay

end FCD
