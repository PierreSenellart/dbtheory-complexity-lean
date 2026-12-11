import Proof.Formulas3

/-! # The letter and order formulas -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Conc

namespace Fo

section Builders

variable {α : Type}

noncomputable def pminPF (st : Fin 11) (x : α) : Lin.Formula α :=
  (cF (st = 8) ⊓ minPosF x) ⊔ (cF (st = 9) ⊓ ∼exMinPosF)

noncomputable def succPF (p : α) (st : Fin 11) (x : α) : Lin.Formula α :=
  (cF (st = 8) ⊓ succPosF p x) ⊔ (cF (st = 9) ⊓ ∼(exSuccF p))

noncomputable def nameEqF : ND → Tg → (Fin 11 → α) → Lin.Formula α
  | .cst k, T, _ => cF (T.2.2.2 = k)
  | .lab k, T, vr => cF (T.2.2.2 = labSlotT (T.1.2 k)) ⊓ eqF (vr 9) (vr (c2k k)) ⊓
      eqF (vr 10) (vr (c2k1 k))
  | .ivar, T, vr => cF (T.2.2.2 = T.1.2 0) ⊓ eqF (vr 9) (vr 0) ⊓ eqF (vr 10) (vr 1)
  | .src, T, vr => cF (T.2.2.2 = T.2.1.2.1) ⊓ eqF (vr 9) (vr 8)
  | .succSrc, T, vr => cF (T.2.1.2.1 = 6 ∧ T.2.2.2 = 7) ⊔
      (cF (T.2.1.2.1 = 7) ⊓ pminPF T.2.2.2 (vr 9)) ⊔
      (cF (T.2.1.2.1 = 8) ⊓ succPF (vr 8) T.2.2.2 (vr 9)) ⊔ cF (T.2.1.2.1 = 9 ∧ T.2.2.2 = 10)
  | .pmn, T, vr => pminPF T.2.2.2 (vr 9)

/-- **The letter formulas.** The letter `zero` marks every position when the machine is not
good, which makes the output fail the well-formedness sentence. -/
noncomputable def letF (c : Spec.Letter) (T : Tg) (vr : Fin 11 → α) : Lin.Formula α :=
  if c = .zero then ∼guardF else
    cF (T.2.2.1 = 0 ∧ c = markerRaw T.1.1 T.2.1) ⊔ cF (T.2.2.1 = 1 ∧ c = .bit1) ⊔
      (cF (T.2.2.1 = 2) ⊓ ((cF (c = .bit1) ⊓ nameEqF (ndOf T.1 T.2.1) T vr) ⊔
        (cF (c = .bit0) ⊓ ∼(nameEqF (ndOf T.1 T.2.1) T vr))))

/-- Lexicographic comparison of two layouts of tags and coordinates. -/
noncomputable def lexF : List (ℕ ⊕ Fin 11) → List (ℕ ⊕ Fin 11) → Lin.Formula (Fin 2 × Fin 11)
  | [], [] => ⊤
  | .inl a :: r, .inl b :: s => if a < b then ⊤ else if a = b then lexF r s else ⊥
  | .inr i :: r, .inr j :: s =>
      (ordF (0, i) (1, j) ⊓ ∼(eqF (0, i) (1, j))) ⊔ (eqF (0, i) (1, j) ⊓ lexF r s)
  | _, _ => ⊥

def keyDesc (T : Tg) : List (ℕ ⊕ Fin 11) :=
  [.inl T.1.1, .inl (T.1.2 0), .inr 0, .inr 1, .inl (T.1.2 1), .inr 2, .inr 3, .inl (T.1.2 2),
    .inr 4, .inr 5, .inl (T.1.2 3), .inr 6, .inr 7, .inl T.2.1.1, .inl T.2.1.2.1, .inr 8,
    .inl T.2.1.2.2, .inl T.2.2.1, .inl T.2.2.2, .inr 9, .inr 10]

end Builders

/-- Lexicographic order (non-strict). -/
def KLe {A : Type} [LinearOrder A] : List (ℕ ⊕ A) → List (ℕ ⊕ A) → Prop
  | [], [] => True
  | .inl a :: r, .inl b :: s => a < b ∨ (a = b ∧ KLe r s)
  | .inr a :: r, .inr b :: s => a < b ∨ (a = b ∧ KLe r s)
  | _, _ => False

section Realize

variable {α A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : α → A}

theorem realize_pminPF {st : Fin 11} {x : α} :
    (pminPF st x).Realize v ↔ PminP (tmData A) st (v x) := by
  simp [pminPF, PminP]

theorem realize_succPF {p : α} {st : Fin 11} {x : α} :
    (succPF p st x).Realize v ↔ SuccP (tmData A) (v p) st (v x) := by
  simp [succPF, SuccP]

theorem realize_nameEqF (nd : ND) (T : Tg) (vr : Fin 11 → α) :
    (nameEqF nd T vr).Realize v ↔ NameEqD (tmData A) nd (T, v ∘ vr) := by
  cases nd <;> simp [nameEqF, NameEqD, realize_pminPF, realize_succPF, or_assoc, and_assoc]

theorem markerRaw_ne_zero (f : Fin 5) (tt : Fin 3 × Fin 11 × Fin 3) :
    markerRaw f tt ≠ .zero := by
  unfold markerRaw; split_ifs <;> simp

theorem realize_letF_good (h : GoodM (tmData A)) (c : Spec.Letter) (T : Tg) (vr : Fin 11 → α) :
    (letF c T vr).Realize v ↔ LetRaw (tmData A) c (T, v ∘ vr) := by
  unfold letF
  split_ifs with hc
  · subst hc
    rw [Formula.realize_not, realize_guardF]
    simp only [LetRaw]
    constructor
    · intro hn; exact absurd h hn
    · rintro (⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩)
      · exact absurd h'.symm (markerRaw_ne_zero _ _)
      all_goals exact absurd h' (by simp)
  · simp only [Formula.realize_sup, Formula.realize_inf, realize_cF, Formula.realize_not,
      realize_nameEqF, LetRaw, or_assoc]

theorem realize_letF_zero_bad (h : ¬ GoodM (tmData A)) (T : Tg) (vr : Fin 11 → α) :
    (letF .zero T vr).Realize v := by
  unfold letF
  rw [if_pos rfl, Formula.realize_not, realize_guardF]
  exact h

theorem realize_lexF (w : Fin 2 × Fin 11 → A) :
    ∀ k1 k2 : List (ℕ ⊕ Fin 11), (lexF k1 k2).Realize w ↔
      KLe (k1.map (Sum.map id fun i => w (0, i))) (k2.map (Sum.map id fun i => w (1, i)))
  | [], [] => by simp [lexF, KLe]
  | [], _ :: _ => by simp [lexF, KLe]
  | _ :: _, [] => by
    rename_i a _
    cases a <;> simp [lexF, KLe]
  | .inl a :: r, .inl b :: s => by
    simp only [lexF, List.map_cons, Sum.map_inl, id, KLe]
    rw [← realize_lexF w r s]
    split_ifs with h1 h2
    · simp only [Formula.realize_top, true_iff]; exact Or.inl h1
    · simp only [h2, true_and, lt_irrefl, false_or]
    · simp only [Formula.realize_bot, false_iff, not_or, not_and]; omega
  | .inr i :: r, .inr j :: s => by
    simp only [lexF, List.map_cons, Sum.map_inr, KLe, Formula.realize_sup, Formula.realize_inf,
      realize_ordF, Formula.realize_not, realize_eqF]
    rw [← realize_lexF w r s]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (lt_of_le_of_ne h1 h2)
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.le, h1.ne⟩
      · exact Or.inr ⟨h1, h2⟩
  | .inl a :: r, .inr j :: s => by simp [lexF, KLe]
  | .inr i :: r, .inl b :: s => by simp [lexF, KLe]

theorem keyDesc_map (T : Tg) (w : Fin 11 → A) :
    (keyDesc T).map (Sum.map id w) = key (T, w) := by
  simp [keyDesc, key]

/-- On lists of the same shape, `KLe` is `KLt` or equality. -/
theorem KLe_iff : ∀ (k k' : List (ℕ ⊕ A)), k.map Sum.isLeft = k'.map Sum.isLeft →
    (KLe k k' ↔ KLt k k' ∨ k = k')
  | [], [], _ => by simp [KLe, KLt]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | .inl a :: r, .inl b :: s, h => by
    simp only [List.map_cons, Sum.isLeft_inl, List.cons.injEq, true_and] at h
    simp only [KLe, KLt, KLe_iff r s h, List.cons.injEq, Sum.inl.injEq]
    constructor
    · rintro (h1 | ⟨rfl, h2 | rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro ((h1 | ⟨rfl, h2⟩) | ⟨rfl, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, Or.inl h2⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
  | .inr a :: r, .inr b :: s, h => by
    simp only [List.map_cons, Sum.isLeft_inr, List.cons.injEq, true_and] at h
    simp only [KLe, KLt, KLe_iff r s h, List.cons.injEq, Sum.inr.injEq]
    constructor
    · rintro (h1 | ⟨rfl, h2 | rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro ((h1 | ⟨rfl, h2⟩) | ⟨rfl, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, Or.inl h2⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
  | .inl a :: r, .inr b :: s, h => by simp at h
  | .inr a :: r, .inl b :: s, h => by simp at h

theorem key_shape (e e' : E A) : (key e).map Sum.isLeft = (key e').map Sum.isLeft := by
  simp [key]

end Realize

end Fo

end Proof
