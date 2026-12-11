import Spec
import DescriptiveComplexity.Relativized

/-!
# String programs: first-order interpretations producing token strings

A *string program* is a tree of token emissions, sequences, conditionals and loops over the
elements of an ordered input structure (in increasing order), with first-order filters. Its
output on a finite linearly ordered structure is a list of tokens (`StrProg.Prog.eval`). Every
string program defines a relativized first-order interpretation whose output structure is
isomorphic to the string structure of its output.

Emission positions are numbered `0, 1, …` from left to right in the program text.
-/

namespace StrProg

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}}

/-- String programs at level `n` (with `n` loop variables in scope). -/
inductive Prog (L : FirstOrder.Language.{0, 0}) : ℕ → Type
  | emit {n : ℕ} (t : Spec.Tok) : Prog L n
  | nil {n : ℕ} : Prog L n
  | seq {n : ℕ} (p q : Prog L n) : Prog L n
  | cond {n : ℕ} (φ : (L.sum Language.order).Formula (Fin n)) (p : Prog L n) : Prog L n
  | loop {n : ℕ} (φ : (L.sum Language.order).Formula (Fin (n + 1))) (p : Prog L (n + 1)) :
      Prog L n

namespace Prog

/-- Number of emission positions. -/
def size : {n : ℕ} → Prog L n → ℕ
  | _, .emit _ => 1
  | _, .nil => 0
  | _, .seq p q => size p + size q
  | _, .cond _ p => size p
  | _, .loop _ p => size p

/-- The token emitted at a position. -/
def tokOf : {n : ℕ} → Prog L n → ℕ → Spec.Tok
  | _, .emit t, _ => t
  | _, .nil, _ => .head .query
  | _, .seq p q, k => if k < size p then tokOf p k else tokOf q (k - size p)
  | _, .cond _ p, k => tokOf p k
  | _, .loop _ p, k => tokOf p k

/-- The number of loops enclosing a position. -/
def depth : {n : ℕ} → Prog L n → ℕ → ℕ
  | _, .emit _, _ => 0
  | _, .nil, _ => 0
  | _, .seq p q, k => if k < size p then depth p k else depth q (k - size p)
  | _, .cond _ p, k => depth p k
  | _, .loop _ p, k => depth p k + 1

/-- All levels of the program are at most `D`. -/
def LvlOK (D : ℕ) : {n : ℕ} → Prog L n → Prop
  | n, .emit _ => n ≤ D
  | n, .nil => n ≤ D
  | _, .seq p q => LvlOK D p ∧ LvlOK D q
  | n, .cond _ p => n ≤ D ∧ LvlOK D p
  | n, .loop _ p => n + 1 ≤ D ∧ LvlOK D p

theorem depth_le {D : ℕ} : {n : ℕ} → (p : Prog L n) → LvlOK D p → (k : ℕ) →
    n + depth p k ≤ D
  | _, .emit _, h, _ => by simp only [depth, add_zero]; exact h
  | _, .nil, h, _ => by simp only [depth, add_zero]; exact h
  | _, .seq p q, h, k => by
      simp only [depth]; split
      · exact depth_le p h.1 k
      · exact depth_le q h.2 _
  | _, .cond _ p, h, k => depth_le p h.2 k
  | _, .loop _ p, h, k => by have := depth_le p h.2 k; simp only [depth]; omega

/-! ### Semantics -/

section Semantics

variable {A : Type} [L.Structure A] [LinearOrder A] (us : List A)

open Classical in
/-- The emitted positions with the values of their own loop variables, in order. -/
noncomputable def elems : {n : ℕ} → Prog L n → (Fin n → A) → List (ℕ × List A)
  | _, .emit _, _ => [(0, [])]
  | _, .nil, _ => []
  | _, .seq p q, v =>
      elems p v ++ (elems q v).map (fun x => (x.1 + size p, x.2))
  | _, .cond φ p, v => if φ.Realize v then elems p v else []
  | _, .loop φ p, v => us.flatMap fun a =>
      if φ.Realize (Fin.snoc v a) then (elems p (Fin.snoc v a)).map (fun x => (x.1, a :: x.2))
      else []

open Classical in
/-- The output of a program. -/
noncomputable def eval : {n : ℕ} → Prog L n → (Fin n → A) → List Spec.Tok
  | _, .emit t, _ => [t]
  | _, .nil, _ => []
  | _, .seq p q, v => eval p v ++ eval q v
  | _, .cond φ p, v => if φ.Realize v then eval p v else []
  | _, .loop φ p, v => us.flatMap fun a =>
      if φ.Realize (Fin.snoc v a) then eval p (Fin.snoc v a) else []

variable {us}

theorem mem_elems_seq {n : ℕ} {p q : Prog L n} {v : Fin n → A} {x : ℕ × List A} :
    x ∈ elems us (.seq p q) v ↔
      x ∈ elems us p v ∨ (∃ y ∈ elems us q v, x = (y.1 + size p, y.2)) := by
  simp only [elems, List.mem_append, List.mem_map]
  simp only [eq_comm]

theorem mem_elems_cond {n : ℕ} {φ : (L.sum Language.order).Formula (Fin n)} {p : Prog L n}
    {v : Fin n → A} {x : ℕ × List A} :
    x ∈ elems us (.cond φ p) v ↔ φ.Realize v ∧ x ∈ elems us p v := by
  simp only [elems]
  by_cases h : φ.Realize v <;> simp [h]

theorem mem_elems_loop {n : ℕ} {φ : (L.sum Language.order).Formula (Fin (n + 1))}
    {p : Prog L (n + 1)} {v : Fin n → A} {x : ℕ × List A} :
    x ∈ elems us (.loop φ p) v ↔
      ∃ a ∈ us, φ.Realize (Fin.snoc v a) ∧
        ∃ y ∈ elems us p (Fin.snoc v a), x = (y.1, a :: y.2) := by
  simp only [elems, List.mem_flatMap]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  by_cases h : φ.Realize (Fin.snoc v a) <;> simp [h, eq_comm]

theorem lt_size_of_mem : {n : ℕ} → (p : Prog L n) → (v : Fin n → A) →
    ∀ x ∈ elems us p v, x.1 < size p
  | _, .emit _, _, x, hx => by simp [elems] at hx; subst hx; simp [size]
  | _, .nil, _, x, hx => by simp [elems] at hx
  | _, .seq p q, v, x, hx => by
      rcases mem_elems_seq.mp hx with hx | ⟨y, hy, rfl⟩
      · have := lt_size_of_mem p v x hx; simp only [size]; omega
      · have := lt_size_of_mem q v y hy; simp only [size]; omega
  | _, .cond φ p, v, x, hx => lt_size_of_mem p v x (mem_elems_cond.mp hx).2
  | _, .loop φ p, v, x, hx => by
      obtain ⟨a, -, -, y, hy, rfl⟩ := mem_elems_loop.mp hx
      exact lt_size_of_mem p _ y hy

variable (us) in
theorem eval_eq : {n : ℕ} → (p : Prog L n) → (v : Fin n → A) →
    eval us p v = (elems us p v).map (fun x => tokOf p x.1)
  | _, .emit _, _ => rfl
  | _, .nil, _ => rfl
  | _, .seq p q, v => by
      simp only [eval, elems, List.map_append, List.map_map]
      rw [eval_eq p, eval_eq q]
      congr 1
      · apply List.map_congr_left
        intro x hx
        simp [tokOf, lt_size_of_mem p v x hx]
      · apply List.map_congr_left
        intro x _
        simp [tokOf]
  | _, .cond φ p, v => by
      by_cases h : φ.Realize v
      · simp only [eval, elems, h, if_true, eval_eq p]; rfl
      · simp only [eval, elems, h, if_false, List.map_nil]
  | _, .loop φ p, v => by
      simp only [eval, elems, List.map_flatMap]
      congr 1; funext a
      by_cases h : φ.Realize (Fin.snoc v a)
      · simp only [h, if_true, eval_eq p, List.map_map]; rfl
      · simp only [h, if_false, List.map_nil]

/-- The semantic order on emitted elements: lexicographic along the program. -/
def slt : {n : ℕ} → Prog L n → ℕ → List A → ℕ → List A → Prop
  | _, .emit _, _, _, _, _ => False
  | _, .nil, _, _, _, _ => False
  | _, .seq p q, a, la, b, lb =>
      if a < size p then (if b < size p then slt p a la b lb else True)
      else (if b < size p then False else slt q (a - size p) la (b - size p) lb)
  | _, .cond _ p, a, la, b, lb => slt p a la b lb
  | _, .loop _ p, a, la, b, lb =>
      match la, lb with
      | x :: la', y :: lb' => x < y ∨ (x = y ∧ slt p a la' b lb')
      | _, _ => False

theorem length_of_mem_elems : {n : ℕ} → (p : Prog L n) → (v : Fin n → A) →
    ∀ x ∈ elems us p v, x.2.length = depth p x.1
  | _, .emit _, _, x, hx => by simp [elems] at hx; subst hx; rfl
  | _, .nil, _, x, hx => by simp [elems] at hx
  | _, .seq p q, v, x, hx => by
      rcases mem_elems_seq.mp hx with hx | ⟨y, hy, rfl⟩
      · have := lt_size_of_mem p v x hx
        simp only [depth, this, if_true]; exact length_of_mem_elems p v x hx
      · simp only [depth, show ¬ y.1 + size p < size p by omega, if_false,
          Nat.add_sub_cancel]
        exact length_of_mem_elems q v y hy
  | _, .cond φ p, v, x, hx => length_of_mem_elems p v x (mem_elems_cond.mp hx).2
  | _, .loop φ p, v, x, hx => by
      obtain ⟨a, -, -, y, hy, rfl⟩ := mem_elems_loop.mp hx
      simp [depth, length_of_mem_elems p _ y hy]

theorem pairwise_elems (hus : us.Pairwise (· < ·)) : {n : ℕ} → (p : Prog L n) → (v : Fin n → A) →
    (elems us p v).Pairwise (fun x y => slt p x.1 x.2 y.1 y.2)
  | _, .emit _, _ => by simp [elems]
  | _, .nil, _ => by simp [elems]
  | _, .seq p q, v => by
      simp only [elems]
      rw [List.pairwise_append, List.pairwise_map]
      refine ⟨?_, ?_, ?_⟩
      · refine List.Pairwise.imp_of_mem ?_ (pairwise_elems hus p v)
        intro x y hx hy hxy
        simp only [slt, lt_size_of_mem p v x hx, lt_size_of_mem p v y hy, if_true]; exact hxy
      · refine (pairwise_elems hus q v).imp ?_
        intro x y hxy
        simp only [slt, show ¬ x.1 + size p < size p by omega,
          show ¬ y.1 + size p < size p by omega, if_false, Nat.add_sub_cancel]
        exact hxy
      · intro x hx y hy
        rw [List.mem_map] at hy
        obtain ⟨y', -, rfl⟩ := hy
        simp [slt, lt_size_of_mem p v x hx]
  | _, .cond φ p, v => by
      by_cases h : φ.Realize v
      · simp only [elems, h, if_true]; exact pairwise_elems hus p v
      · simp only [elems, h, if_false]; exact List.Pairwise.nil
  | _, .loop φ p, v => by
      simp only [elems]
      rw [List.pairwise_flatMap]
      refine ⟨fun a _ => ?_, ?_⟩
      · by_cases h : φ.Realize (Fin.snoc v a)
        · simp only [h, if_true]
          rw [List.pairwise_map]
          refine (pairwise_elems hus p _).imp ?_
          intro x y hxy
          show a < a ∨ (a = a ∧ slt p x.1 x.2 y.1 y.2)
          exact Or.inr ⟨rfl, hxy⟩
        · simp only [h, if_false]; exact List.Pairwise.nil
      · refine hus.imp ?_
        intro a b hab x hx y hy
        by_cases ha : φ.Realize (Fin.snoc v a)
        · by_cases hb : φ.Realize (Fin.snoc v b)
          · simp only [ha, hb, if_true, List.mem_map] at hx hy
            obtain ⟨x', -, rfl⟩ := hx
            obtain ⟨y', -, rfl⟩ := hy
            simp only [slt]
            exact Or.inl hab
          · simp [hb] at hy
        · simp [ha] at hx

theorem irrefl_elems : {n : ℕ} → (p : Prog L n) → (v : Fin n → A) →
    ∀ x ∈ elems us p v, ¬ slt p x.1 x.2 x.1 x.2
  | _, .emit _, _, x, _ => by simp [slt]
  | _, .nil, _, x, hx => by simp [elems] at hx
  | _, .seq p q, v, x, hx => by
      rcases mem_elems_seq.mp hx with hx | ⟨y, hy, rfl⟩
      · simp only [slt, lt_size_of_mem p v x hx, if_true]; exact irrefl_elems p v x hx
      · simp only [slt, show ¬ y.1 + size p < size p by omega, if_false, Nat.add_sub_cancel]
        exact irrefl_elems q v y hy
  | _, .cond φ p, v, x, hx => irrefl_elems p v x (mem_elems_cond.mp hx).2
  | _, .loop φ p, v, x, hx => by
      obtain ⟨a, -, -, y, hy, rfl⟩ := mem_elems_loop.mp hx
      simp only [slt]
      rintro (h | ⟨-, h⟩)
      · exact lt_irrefl _ h
      · exact irrefl_elems p _ y hy h

theorem asymm_elems : {n : ℕ} → (p : Prog L n) → (v : Fin n → A) →
    ∀ x ∈ elems us p v, ∀ y ∈ elems us p v, slt p x.1 x.2 y.1 y.2 → ¬ slt p y.1 y.2 x.1 x.2
  | _, .emit _, _, x, _, y, _ => by simp [slt]
  | _, .nil, _, x, hx, _, _ => by simp [elems] at hx
  | _, .seq p q, v, x, hx, y, hy => by
      rcases mem_elems_seq.mp hx with hx | ⟨x', hx', rfl⟩ <;>
        rcases mem_elems_seq.mp hy with hy | ⟨y', hy', rfl⟩
      · simp only [slt, lt_size_of_mem p v x hx, lt_size_of_mem p v y hy, if_true]
        exact asymm_elems p v x hx y hy
      · simp [slt, lt_size_of_mem p v x hx]
      · simp [slt, lt_size_of_mem p v y hy]
      · simp only [slt, show ¬ x'.1 + size p < size p by omega,
          show ¬ y'.1 + size p < size p by omega, if_false, Nat.add_sub_cancel]
        exact asymm_elems q v x' hx' y' hy'
  | _, .cond φ p, v, x, hx, y, hy =>
      asymm_elems p v x (mem_elems_cond.mp hx).2 y (mem_elems_cond.mp hy).2
  | _, .loop φ p, v, x, hx, y, hy => by
      obtain ⟨a, -, -, x', hx', rfl⟩ := mem_elems_loop.mp hx
      obtain ⟨b, -, -, y', hy', rfl⟩ := mem_elems_loop.mp hy
      simp only [slt]
      rintro (h | ⟨rfl, h⟩) (h' | ⟨h'', h'⟩)
      · exact lt_asymm h h'
      · exact absurd h (h'' ▸ lt_irrefl _)
      · exact lt_irrefl _ h'
      · exact asymm_elems p _ x' hx' y' hy' h h'

end Semantics

end Prog

end StrProg
