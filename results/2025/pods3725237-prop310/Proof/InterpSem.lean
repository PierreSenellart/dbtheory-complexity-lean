import Proof.Interp
import Proof.Read

/-!
# The interpretation, read semantically
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

/-! ### The order on keys -/

section KeyOrder

variable {A : Type} [LinearOrder A]

theorem eltLt_irrefl (a : ℕ ⊕ A) : ¬ EltLt a a := by
  rcases a with a | a <;> simp [EltLt]

theorem eltLt_trans {a b c : ℕ ⊕ A} (h1 : EltLt a b) (h2 : EltLt b c) : EltLt a c := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp_all [EltLt] <;> first | omega | exact lt_trans h1 h2

theorem eltLt_trich (a b : ℕ ⊕ A) : EltLt a b ∨ a = b ∨ EltLt b a := by
  rcases a with a | a <;> rcases b with b | b <;> simp [EltLt]
  · omega
  · exact lt_trichotomy a b

theorem keyLt_irrefl : ∀ (k : List (ℕ ⊕ A)), ¬ KeyLt k k
  | [] => by simp [KeyLt]
  | a :: k => by
    simp only [KeyLt, true_and, not_or]
    exact ⟨eltLt_irrefl a, keyLt_irrefl k⟩

theorem keyLt_trans : ∀ {k₁ k₂ k₃ : List (ℕ ⊕ A)}, KeyLt k₁ k₂ → KeyLt k₂ k₃ → KeyLt k₁ k₃
  | [], [], _, h, _ => absurd h (by simp [KeyLt])
  | [], _ :: _, [], _, h => absurd h (by simp [KeyLt])
  | [], _ :: _, _ :: _, _, _ => by simp [KeyLt]
  | _ :: _, [], _, h, _ => absurd h (by simp [KeyLt])
  | _ :: _, _ :: _, [], _, h => absurd h (by simp [KeyLt])
  | a :: s, b :: s', c :: s'', h1, h2 => by
    simp only [KeyLt] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (eltLt_trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, keyLt_trans h1 h2⟩

theorem keyLt_trich : ∀ (k₁ k₂ : List (ℕ ⊕ A)), KeyLt k₁ k₂ ∨ k₁ = k₂ ∨ KeyLt k₂ k₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl (by simp [KeyLt])
  | _ :: _, [] => Or.inr (Or.inr (by simp [KeyLt]))
  | a :: s, b :: s' => by
    simp only [KeyLt, List.cons.injEq]
    rcases eltLt_trich a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases keyLt_trich s s' with h' | h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inl ⟨rfl, h'⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem keyLt_cons_lt {a b : ℕ ⊕ A} (h : EltLt a b) (s s' : List (ℕ ⊕ A)) :
    KeyLt (a :: s) (b :: s') := Or.inl h

theorem keyLt_append {P s s' : List (ℕ ⊕ A)} (h : KeyLt s s') : KeyLt (P ++ s) (P ++ s') := by
  induction P with
  | nil => exact h
  | cons a P ih => exact Or.inr ⟨rfl, ih⟩

/-- Keys of the same shape compare at the first differing entry of a common-length
prefix. -/
theorem keyLt_append_prefix {P P' s s' : List (ℕ ⊕ A)} (hlen : P.length = P'.length)
    (h : KeyLt P P') : KeyLt (P ++ s) (P' ++ s') := by
  induction P generalizing P' with
  | nil => cases P' <;> simp_all [KeyLt]
  | cons a P ih =>
    rcases P' with _ | ⟨b, P'⟩
    · simp at hlen
    · simp only [KeyLt, List.cons_append] at h ⊢
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih (by simpa using hlen) h⟩

end KeyOrder

/-! ### The meaning of the formulas -/

section Realize

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem realize_eltLtF (a b : ℕ ⊕ Fin 4) (w : Fin 2 × Fin 4 → A) :
    (eltLtF a b).Realize w ↔
      EltLt (Sum.map id (fun i => w (0, i)) a) (Sum.map id (fun i => w (1, i)) b) := by
  rcases a with a | a <;> rcases b with b | b <;> simp [eltLtF, EltLt]

theorem realize_eltEqF (a b : ℕ ⊕ Fin 4) (w : Fin 2 × Fin 4 → A) :
    (eltEqF a b).Realize w ↔
      Sum.map id (fun i => w (0, i)) a = Sum.map id (fun i => w (1, i)) b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [eltEqF]

theorem realize_lexF : ∀ (s s' : List (ℕ ⊕ Fin 4)) (w : Fin 2 × Fin 4 → A),
    (lexF s s').Realize w ↔
      KeyLt (s.map (Sum.map id (fun i => w (0, i)))) (s'.map (Sum.map id (fun i => w (1, i))))
  | [], [], _ => by simp [lexF, KeyLt]
  | [], _ :: _, _ => by simp [lexF, KeyLt]
  | _ :: _, [], _ => by simp [lexF, KeyLt]
  | a :: s, b :: s', w => by
    simp only [lexF, Formula.realize_sup, Formula.realize_inf, realize_eltLtF, realize_eltEqF,
      realize_lexF s s' w, List.map_cons, KeyLt]

theorem realize_linF {α : Type} {v : α → A} : (linF (α := α)).Realize v ↔ IsLinOrd (WTLe (A := A)) := by
  simp only [linF, Formula.realize_inf]
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual, BoundedFormula.realize_sup,
    Term.realize_var, Sum.elim_inr]
  simp only [Fin.snoc, IsLinOrd]
  simp
  change ((((∀ a : A, WTLe a a) ∧ ∀ a b c : A, WTLe a b → WTLe b c → WTLe a c) ∧
    ∀ a b : A, WTLe a b → WTLe b a → a = b) ∧ ∀ a b : A, WTLe a b ∨ WTLe b a) ↔ _
  tauto

theorem realize_allMinF : ∀ (l : List (Fin 4)) (v : Fin 4 → A),
    (allMinF l).Realize v ↔ ∀ i ∈ l, v i = amin A
  | [], _ => by simp [allMinF]
  | i :: l, v => by
    simp only [allMinF, Formula.realize_inf, realize_isMinF, realize_allMinF l v,
      List.mem_cons, forall_eq_or_imp]

/-- The meaning of the domain formulas. -/
def AtomJ (κ : Kind) (j : A) : Prop :=
  match κ with
  | .K => j = amin A
  | .Ls => j = amin A
  | .Ld => WTDig j

/-- The meaning of the domain formulas. -/
def PartDom (κ : Kind) (pt : Part) (x : Fin 4 → A) : Prop :=
  match pt with
  | .trans n _ => n.applies κ = true ∧ OkS (n.tags.1, x 1) ∧ OkL (n.tags.2.1, x 2) ∧
      OkS (n.tags.2.2, x 3) ∧ n.sem (x 0) (x 1) (x 2) (x 3)
  | .init s => s ∈ inits κ ∧ x 1 = amin A ∧ x 2 = amin A ∧ x 3 = amin A
  | .final s => s ∈ finals κ ∧ x 1 = amin A ∧ x 2 = amin A ∧ x 3 = amin A
  | _ => x 1 = amin A ∧ x 2 = amin A ∧ x 3 = amin A

/-- The meaning of the domain formulas. -/
def DomSem (t : Tag) (x : Fin 4 → A) : Prop :=
  match t with
  | .atom κ pt => AtomJ κ (x 0) ∧ PartDom κ pt x
  | .posS s => OkS (s, x 0) ∧ x 1 = amin A ∧ x 2 = amin A ∧ x 3 = amin A
  | .posL l => OkL (l, x 0) ∧ x 1 = amin A ∧ x 2 = amin A ∧ x 3 = amin A
  | _ => x 0 = amin A ∧ x 1 = amin A ∧ x 2 = amin A ∧ x 3 = amin A

theorem realize_domF (t : Tag) (x : Fin 4 → A) : (domF t).Realize x ↔ DomSem t x := by
  rcases t with _ | ⟨κ, pt⟩ | _ | _ | s | l | v
  all_goals simp only [domF, DomSem, Formula.realize_inf, realize_allMinF, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, and_true]
  · rcases κ <;> rcases pt <;> simp [atomJF, partDomF, AtomJ, PartDom, realize_isMinF,
      realize_allMinF, okSF, okLF, OkS, OkL, realize_ruleF, and_assoc]
  · simp [okSF, OkS, realize_isMinF]
  · simp [okLF, OkL, realize_isMinF]

/-- The meaning of the bit relation. -/
def BitSem (t₁ : Tag) (x₁ : Fin 4 → A) (t₂ : Tag) (x₂ : Fin 4 → A) : Prop :=
  match identOf t₁ with
  | some (t, c) => t = t₂ ∧ x₁ c = x₂ 0
  | none => False

theorem realize_bitTF (t₁ t₂ : Tag) (w : Fin 2 × Fin 4 → A) :
    (bitTF t₁ t₂).Realize w ↔ BitSem t₁ (fun i => w (0, i)) t₂ (fun i => w (1, i)) := by
  unfold bitTF BitSem
  rcases identOf t₁ with _ | ⟨t, c⟩ <;> simp

end Realize

end Proof
