import Proof.Comb

/-!
# Order keys for the positions of the output strings

The variables of the reduction are three copies `Fin 3 × A` of the input universe, ordered
lexicographically (`vlt`). Every position of an output string carries a `Key`: the variable of
its block, whether it is a literal letter (literal letters come after the copy of `R` of their
block), the variable of the letter inside the copy of `R` (in decreasing order), and the
polarity (`xⱼ` before `x̄ⱼ`). Positions are ordered by `klt`, the lexicographic order of keys.
-/

namespace MCSProof

variable {A : Type} [LinearOrder A]

set_option linter.unusedSectionVars false

/-- The order of the variables `Fin 3 × A`: lexicographic. -/
def vlt (x y : Fin 3 × A) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

theorem vlt_iff (x y : Fin 3 × A) : vlt x y ↔ toLex x < toLex y := by
  rw [Prod.Lex.toLex_lt_toLex]
  rfl

theorem vlt_irrefl (x : Fin 3 × A) : ¬vlt x x := by
  rw [vlt_iff]
  exact lt_irrefl _

theorem vlt_asymm {x y : Fin 3 × A} (h : vlt x y) : ¬vlt y x := by
  rw [vlt_iff] at *
  exact lt_asymm h

theorem vlt_trans {x y z : Fin 3 × A} (h : vlt x y) (h' : vlt y z) : vlt x z := by
  rw [vlt_iff] at *
  exact h.trans h'

theorem vlt_trichotomy (x y : Fin 3 × A) : vlt x y ∨ x = y ∨ vlt y x := by
  rw [vlt_iff, vlt_iff]
  rcases lt_trichotomy (toLex x) (toLex y) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (toLex.injective h))
  · exact Or.inr (Or.inr h)

/-- The key of a position. -/
structure Key (A : Type) where
  /-- The variable of the block. -/
  b : Fin 3 × A
  /-- Whether the position is a literal letter. -/
  l : Bool
  /-- The variable of the letter inside the copy of `R`. -/
  i : Fin 3 × A
  /-- The polarity of the letter. -/
  p : Bool

/-- The lexicographic order of keys. -/
def klt (k k' : Key A) : Prop :=
  vlt k.b k'.b ∨ (k.b = k'.b ∧ ((k.l = false ∧ k'.l = true) ∨
    (k.l = k'.l ∧ (vlt k'.i k.i ∨ (k.i = k'.i ∧ k.p = true ∧ k'.p = false)))))

/-- Keys as elements of a lexicographic product. -/
def Key.lex (k : Key A) :
    Lex (Lex (Fin 3 × A) × Lex (Bool × Lex ((Lex (Fin 3 × A))ᵒᵈ × Boolᵒᵈ))) :=
  _root_.toLex (_root_.toLex k.b, _root_.toLex (k.l,
    _root_.toLex (OrderDual.toDual (_root_.toLex k.i), OrderDual.toDual k.p)))

theorem Key.lex_injective : Function.Injective (Key.lex (A := A)) := by
  rintro ⟨b, l, i, p⟩ ⟨b', l', i', p'⟩ h
  simp only [Key.lex, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [toLex_inj, OrderDual.toDual_inj] at h1 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem klt_iff (k k' : Key A) : klt k k' ↔ k.lex < k'.lex := by
  simp only [Key.lex, Prod.Lex.toLex_lt_toLex, toLex_inj, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, klt, vlt_iff]
  have hb : ∀ x y : Bool, x < y ↔ x = false ∧ y = true := by decide
  rw [hb, hb]
  constructor
  · rintro (h | ⟨h1, h2 | ⟨h3, h4 | ⟨h5, h6, h7⟩⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h1], Or.inl h2⟩
    · exact Or.inr ⟨by rw [h1], Or.inr ⟨h3, Or.inl h4⟩⟩
    · exact Or.inr ⟨by rw [h1], Or.inr ⟨h3, Or.inr ⟨by rw [h5], h7, h6⟩⟩⟩
  · rintro (h | ⟨h1, h2 | ⟨h3, h4 | ⟨h5, h6, h7⟩⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨toLex.injective h1, Or.inl h2⟩
    · exact Or.inr ⟨toLex.injective h1, Or.inr ⟨h3, Or.inl h4⟩⟩
    · exact Or.inr ⟨toLex.injective h1, Or.inr ⟨h3, Or.inr ⟨toLex.injective h5, h7, h6⟩⟩⟩

theorem klt_irrefl (k : Key A) : ¬klt k k := by
  rw [klt_iff]
  exact lt_irrefl _

theorem klt_trans {k k' k'' : Key A} (h : klt k k') (h' : klt k' k'') : klt k k'' := by
  rw [klt_iff] at *
  exact h.trans h'

theorem klt_asymm {k k' : Key A} (h : klt k k') : ¬klt k' k := by
  rw [klt_iff] at *
  exact lt_asymm h

theorem klt_trichotomy (k k' : Key A) : klt k k' ∨ k = k' ∨ klt k' k := by
  rw [klt_iff, klt_iff]
  rcases lt_trichotomy k.lex k'.lex with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Key.lex_injective h))
  · exact Or.inr (Or.inr h)

end MCSProof
