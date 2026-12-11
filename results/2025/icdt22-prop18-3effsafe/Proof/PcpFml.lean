import Proof.Codd

/-!
# The sentence `Ψ`: a database encodes a match of a Post correspondence system

Database relations: `R₀ = C` (the instance, as a literal relation with a tag
column), `R₁ = Dm` (occurrence ↦ domino), `R₂ = OLt` (order of occurrences),
`R₃ = Mt` (the matching of top positions to bottom positions), `R₄ = AD` (the
domain). Tags of `C`: `1` dominoes, `2` top letters, `3` bottom letters, `4` the
order of positions, `5` the elements.
-/

open Problem

namespace Proof

namespace Fml

/-- Universal quantifier. -/
def all (i : ℕ) (φ : Fml) : Fml := neg (ex i (neg φ))
/-- Implication. -/
def imp (φ ψ : Fml) : Fml := or (neg φ) ψ
/-- A block of universal quantifiers. -/
def alls : List ℕ → Fml → Fml
  | [], φ => φ
  | i :: l, φ => all i (alls l φ)

@[simp] theorem eval_all (D : ℕ → Set (List ℕ)) (AD : Set ℕ) (ρ : ℕ → ℕ) (i : ℕ) (φ : Fml) :
    eval D AD ρ (all i φ) ↔ ∀ a ∈ AD, eval D AD (Function.update ρ i a) φ := by
  simp [all, eval]

@[simp] theorem eval_imp (D : ℕ → Set (List ℕ)) (AD : Set ℕ) (ρ : ℕ → ℕ) (φ ψ : Fml) :
    eval D AD ρ (imp φ ψ) ↔ (eval D AD ρ φ → eval D AD ρ ψ) := by
  simp only [imp, eval]; tauto

@[simp] theorem eval_alls_nil (D : ℕ → Set (List ℕ)) (AD : Set ℕ) (ρ : ℕ → ℕ) (φ : Fml) :
    eval D AD ρ (alls [] φ) ↔ eval D AD ρ φ := Iff.rfl

@[simp] theorem eval_alls_cons (D : ℕ → Set (List ℕ)) (AD : Set ℕ) (ρ : ℕ → ℕ) (i : ℕ)
    (l : List ℕ) (φ : Fml) :
    eval D AD ρ (alls (i :: l) φ) ↔ ∀ a ∈ AD, eval D AD (Function.update ρ i a) (alls l φ) :=
  eval_all D AD ρ i _

end Fml

open Fml Tm

/-! ### Atoms -/

def domA (d : ℕ) : Fml := atom 0 [cst 1, var d, cst 0, cst 0]
def uA (d p c : ℕ) : Fml := atom 0 [cst 2, var d, var p, var c]
def vA (d p c : ℕ) : Fml := atom 0 [cst 3, var d, var p, var c]
def leA (a b : ℕ) : Fml := atom 0 [cst 4, var a, var b, cst 0]
def elA (a : ℕ) : Fml := atom 0 [cst 5, var a, cst 0, cst 0]
def dmA (o d : ℕ) : Fml := atom 1 [var o, var d]
def oltA (o o' : ℕ) : Fml := atom 2 [var o, var o']
def mtA (a b c d : ℕ) : Fml := atom 3 [var a, var b, var c, var d]

/-- `o` is an occurrence (with the auxiliary variable `w`). -/
def occA (o w : ℕ) : Fml := ex w (dmA o w)
/-- `(o, p)` is a top position (auxiliary variables `w₁`, `w₂`). -/
def tpA (o p w₁ w₂ : ℕ) : Fml := ex w₁ (ex w₂ (and (dmA o w₁) (uA w₁ p w₂)))
/-- `(o, p)` is a bottom position. -/
def bpA (o p w₁ w₂ : ℕ) : Fml := ex w₁ (ex w₂ (and (dmA o w₁) (vA w₁ p w₂)))
/-- The lexicographic order of positions. -/
def lexA (o p q r : ℕ) : Fml := or (oltA o q) (and (eq o q) (and (leA p r) (neg (eq p r))))

/-! ### The conjuncts -/

def W1 : Fml := alls [0] (imp (elA 0) (leA 0 0))
def W2 : Fml := alls [0, 1, 2] (imp (and (leA 0 1) (leA 1 2)) (leA 0 2))
def W3 : Fml := alls [0, 1] (imp (and (leA 0 1) (leA 1 0)) (eq 0 1))
def W4 : Fml := alls [0, 1] (imp (and (elA 0) (elA 1)) (or (leA 0 1) (leA 1 0)))
def W5 : Fml := alls [0, 1, 2, 3] (imp (and (uA 0 1 2) (uA 0 1 3)) (eq 2 3))
def W6 : Fml := alls [0, 1, 2, 3] (imp (and (vA 0 1 2) (vA 0 1 3)) (eq 2 3))
def S1 : Fml := ex 0 (ex 1 (dmA 0 1))
def S2 : Fml := alls [0, 1] (imp (dmA 0 1) (domA 1))
def S3 : Fml := alls [0, 1, 2] (imp (and (dmA 0 1) (dmA 0 2)) (eq 1 2))
def S4 : Fml := alls [0, 1] (imp (oltA 0 1) (and (occA 0 2) (occA 1 2)))
def S5 : Fml := alls [0] (neg (oltA 0 0))
def S6 : Fml := alls [0, 1, 2] (imp (and (oltA 0 1) (oltA 1 2)) (oltA 0 2))
def S7 : Fml := alls [0, 1] (imp (and (occA 0 2) (occA 1 2)) (or (eq 0 1) (or (oltA 0 1) (oltA 1 0))))
def M1 : Fml := alls [0, 1, 2, 3] (imp (mtA 0 1 2 3) (and (tpA 0 1 4 5) (bpA 2 3 4 5)))
def M2 : Fml := alls [0, 1] (imp (tpA 0 1 4 5) (ex 2 (ex 3 (mtA 0 1 2 3))))
def M3 : Fml := alls [2, 3] (imp (bpA 2 3 4 5) (ex 0 (ex 1 (mtA 0 1 2 3))))
def M4 : Fml := alls [0, 1, 2, 3, 4, 5, 6, 7]
  (imp (and (mtA 0 1 2 3) (and (mtA 4 5 6 7) (lexA 0 1 4 5))) (lexA 2 3 6 7))
def M5 : Fml := alls [0, 1, 2, 3, 4, 5]
  (imp (and (mtA 0 1 2 3) (mtA 0 1 4 5)) (and (eq 2 4) (eq 3 5)))
def M6 : Fml := alls [0, 1, 2, 3] (imp (mtA 0 1 2 3)
  (ex 4 (ex 5 (ex 6 (and (dmA 0 4) (and (dmA 2 5) (and (uA 4 1 6) (vA 5 3 6))))))))

/-- The sentence `Ψ`. -/
def Psi : Fml :=
  and W1 (and W2 (and W3 (and W4 (and W5 (and W6 (and S1 (and S2 (and S3 (and S4 (and S5
    (and S6 (and S7 (and M1 (and M2 (and M3 (and M4 (and M5 M6)))))))))))))))))

section Eval

variable (D : ℕ → Set (List ℕ)) (AD : Set ℕ)

/-- A top position `(o, p)`. -/
def TPv (o p : ℕ) : Prop := ∃ d ∈ AD, ∃ c ∈ AD, [o, d] ∈ D 1 ∧ [2, d, p, c] ∈ D 0
/-- A bottom position `(o, p)`. -/
def BPv (o p : ℕ) : Prop := ∃ d ∈ AD, ∃ c ∈ AD, [o, d] ∈ D 1 ∧ [3, d, p, c] ∈ D 0
/-- The lexicographic order of positions. -/
def LexV (o p q r : ℕ) : Prop := [o, q] ∈ D 2 ∨ o = q ∧ [4, p, r, 0] ∈ D 0 ∧ ¬p = r

/-- The meaning of `Ψ`. -/
structure Good : Prop where
  w1 : ∀ a ∈ AD, [5, a, 0, 0] ∈ D 0 → [4, a, a, 0] ∈ D 0
  w2 : ∀ a ∈ AD, ∀ b ∈ AD, ∀ c ∈ AD, [4, a, b, 0] ∈ D 0 → [4, b, c, 0] ∈ D 0 → [4, a, c, 0] ∈ D 0
  w3 : ∀ a ∈ AD, ∀ b ∈ AD, [4, a, b, 0] ∈ D 0 → [4, b, a, 0] ∈ D 0 → a = b
  w4 : ∀ a ∈ AD, ∀ b ∈ AD, [5, a, 0, 0] ∈ D 0 → [5, b, 0, 0] ∈ D 0 →
    [4, a, b, 0] ∈ D 0 ∨ [4, b, a, 0] ∈ D 0
  w5 : ∀ d ∈ AD, ∀ p ∈ AD, ∀ c ∈ AD, ∀ c' ∈ AD, [2, d, p, c] ∈ D 0 → [2, d, p, c'] ∈ D 0 → c = c'
  w6 : ∀ d ∈ AD, ∀ p ∈ AD, ∀ c ∈ AD, ∀ c' ∈ AD, [3, d, p, c] ∈ D 0 → [3, d, p, c'] ∈ D 0 → c = c'
  s1 : ∃ o ∈ AD, ∃ d ∈ AD, [o, d] ∈ D 1
  s2 : ∀ o ∈ AD, ∀ d ∈ AD, [o, d] ∈ D 1 → [1, d, 0, 0] ∈ D 0
  s3 : ∀ o ∈ AD, ∀ d ∈ AD, ∀ d' ∈ AD, [o, d] ∈ D 1 → [o, d'] ∈ D 1 → d = d'
  s4 : ∀ o ∈ AD, ∀ o' ∈ AD, [o, o'] ∈ D 2 → (∃ d ∈ AD, [o, d] ∈ D 1) ∧ (∃ d ∈ AD, [o', d] ∈ D 1)
  s5 : ∀ o ∈ AD, [o, o] ∉ D 2
  s6 : ∀ o ∈ AD, ∀ o' ∈ AD, ∀ o'' ∈ AD, [o, o'] ∈ D 2 → [o', o''] ∈ D 2 → [o, o''] ∈ D 2
  s7 : ∀ o ∈ AD, ∀ o' ∈ AD, (∃ d ∈ AD, [o, d] ∈ D 1) → (∃ d ∈ AD, [o', d] ∈ D 1) →
    o = o' ∨ [o, o'] ∈ D 2 ∨ [o', o] ∈ D 2
  m1 : ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD, [o, p, o', p'] ∈ D 3 →
    TPv D AD o p ∧ BPv D AD o' p'
  m2 : ∀ o ∈ AD, ∀ p ∈ AD, TPv D AD o p → ∃ o' ∈ AD, ∃ p' ∈ AD, [o, p, o', p'] ∈ D 3
  m3 : ∀ o' ∈ AD, ∀ p' ∈ AD, BPv D AD o' p' → ∃ o ∈ AD, ∃ p ∈ AD, [o, p, o', p'] ∈ D 3
  m4 : ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD, ∀ q ∈ AD, ∀ r ∈ AD, ∀ q' ∈ AD, ∀ r' ∈ AD,
    [o, p, o', p'] ∈ D 3 → [q, r, q', r'] ∈ D 3 → LexV D o p q r → LexV D o' p' q' r'
  m5 : ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD, ∀ q' ∈ AD, ∀ r' ∈ AD,
    [o, p, o', p'] ∈ D 3 → [o, p, q', r'] ∈ D 3 → o' = q' ∧ p' = r'
  m6 : ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD, [o, p, o', p'] ∈ D 3 →
    ∃ d ∈ AD, ∃ d' ∈ AD, ∃ c ∈ AD, [o, d] ∈ D 1 ∧ [o', d'] ∈ D 1 ∧ [2, d, p, c] ∈ D 0 ∧
      [3, d', p', c] ∈ D 0

theorem eval_Psi (ρ : ℕ → ℕ) : Fml.eval D AD ρ Psi ↔ Good D AD := by
  have e1 : Fml.eval D AD ρ W1 ↔ ∀ a ∈ AD, [5, a, 0, 0] ∈ D 0 → [4, a, a, 0] ∈ D 0 := by
    simp [W1, elA, leA, Fml.eval, Tm.eval]
  have e2 : Fml.eval D AD ρ W2 ↔ ∀ a ∈ AD, ∀ b ∈ AD, ∀ c ∈ AD, [4, a, b, 0] ∈ D 0 →
      [4, b, c, 0] ∈ D 0 → [4, a, c, 0] ∈ D 0 := by
    simp [W2, leA, Fml.eval, Tm.eval]
  have e3 : Fml.eval D AD ρ W3 ↔ ∀ a ∈ AD, ∀ b ∈ AD, [4, a, b, 0] ∈ D 0 →
      [4, b, a, 0] ∈ D 0 → a = b := by
    simp [W3, leA, Fml.eval, Tm.eval]
  have e4 : Fml.eval D AD ρ W4 ↔ ∀ a ∈ AD, ∀ b ∈ AD, [5, a, 0, 0] ∈ D 0 → [5, b, 0, 0] ∈ D 0 →
      [4, a, b, 0] ∈ D 0 ∨ [4, b, a, 0] ∈ D 0 := by
    simp [W4, elA, leA, Fml.eval, Tm.eval]
  have e5 : Fml.eval D AD ρ W5 ↔ ∀ d ∈ AD, ∀ p ∈ AD, ∀ c ∈ AD, ∀ c' ∈ AD,
      [2, d, p, c] ∈ D 0 → [2, d, p, c'] ∈ D 0 → c = c' := by
    simp [W5, uA, Fml.eval, Tm.eval]
  have e6 : Fml.eval D AD ρ W6 ↔ ∀ d ∈ AD, ∀ p ∈ AD, ∀ c ∈ AD, ∀ c' ∈ AD,
      [3, d, p, c] ∈ D 0 → [3, d, p, c'] ∈ D 0 → c = c' := by
    simp [W6, vA, Fml.eval, Tm.eval]
  have e7 : Fml.eval D AD ρ S1 ↔ ∃ o ∈ AD, ∃ d ∈ AD, [o, d] ∈ D 1 := by
    simp [S1, dmA, Fml.eval, Tm.eval]
  have e8 : Fml.eval D AD ρ S2 ↔ ∀ o ∈ AD, ∀ d ∈ AD, [o, d] ∈ D 1 → [1, d, 0, 0] ∈ D 0 := by
    simp [S2, dmA, domA, Fml.eval, Tm.eval]
  have e9 : Fml.eval D AD ρ S3 ↔ ∀ o ∈ AD, ∀ d ∈ AD, ∀ d' ∈ AD, [o, d] ∈ D 1 →
      [o, d'] ∈ D 1 → d = d' := by
    simp [S3, dmA, Fml.eval, Tm.eval]
  have e10 : Fml.eval D AD ρ S4 ↔ ∀ o ∈ AD, ∀ o' ∈ AD, [o, o'] ∈ D 2 →
      (∃ d ∈ AD, [o, d] ∈ D 1) ∧ (∃ d ∈ AD, [o', d] ∈ D 1) := by
    simp [S4, oltA, occA, dmA, Fml.eval, Tm.eval]
  have e11 : Fml.eval D AD ρ S5 ↔ ∀ o ∈ AD, [o, o] ∉ D 2 := by
    simp [S5, oltA, Fml.eval, Tm.eval]
  have e12 : Fml.eval D AD ρ S6 ↔ ∀ o ∈ AD, ∀ o' ∈ AD, ∀ o'' ∈ AD, [o, o'] ∈ D 2 →
      [o', o''] ∈ D 2 → [o, o''] ∈ D 2 := by
    simp [S6, oltA, Fml.eval, Tm.eval]
  have e13 : Fml.eval D AD ρ S7 ↔ ∀ o ∈ AD, ∀ o' ∈ AD, (∃ d ∈ AD, [o, d] ∈ D 1) →
      (∃ d ∈ AD, [o', d] ∈ D 1) → o = o' ∨ [o, o'] ∈ D 2 ∨ [o', o] ∈ D 2 := by
    simp [S7, oltA, occA, dmA, Fml.eval, Tm.eval]
  have e14 : Fml.eval D AD ρ M1 ↔ ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD,
      [o, p, o', p'] ∈ D 3 → TPv D AD o p ∧ BPv D AD o' p' := by
    simp [M1, mtA, tpA, bpA, dmA, uA, vA, Fml.eval, Tm.eval, TPv, BPv]
  have e15 : Fml.eval D AD ρ M2 ↔ ∀ o ∈ AD, ∀ p ∈ AD, TPv D AD o p →
      ∃ o' ∈ AD, ∃ p' ∈ AD, [o, p, o', p'] ∈ D 3 := by
    simp [M2, mtA, tpA, dmA, uA, Fml.eval, Tm.eval, TPv]
  have e16 : Fml.eval D AD ρ M3 ↔ ∀ o' ∈ AD, ∀ p' ∈ AD, BPv D AD o' p' →
      ∃ o ∈ AD, ∃ p ∈ AD, [o, p, o', p'] ∈ D 3 := by
    simp [M3, mtA, bpA, dmA, vA, Fml.eval, Tm.eval, BPv]
  have e17 : Fml.eval D AD ρ M4 ↔ ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD, ∀ q ∈ AD,
      ∀ r ∈ AD, ∀ q' ∈ AD, ∀ r' ∈ AD, [o, p, o', p'] ∈ D 3 → [q, r, q', r'] ∈ D 3 →
      LexV D o p q r → LexV D o' p' q' r' := by
    simp [M4, mtA, lexA, oltA, leA, Fml.eval, Tm.eval, LexV]
  have e18 : Fml.eval D AD ρ M5 ↔ ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD, ∀ q' ∈ AD,
      ∀ r' ∈ AD, [o, p, o', p'] ∈ D 3 → [o, p, q', r'] ∈ D 3 → o' = q' ∧ p' = r' := by
    simp [M5, mtA, Fml.eval, Tm.eval]
  have e19 : Fml.eval D AD ρ M6 ↔ ∀ o ∈ AD, ∀ p ∈ AD, ∀ o' ∈ AD, ∀ p' ∈ AD,
      [o, p, o', p'] ∈ D 3 → ∃ d ∈ AD, ∃ d' ∈ AD, ∃ c ∈ AD, [o, d] ∈ D 1 ∧ [o', d'] ∈ D 1 ∧
        [2, d, p, c] ∈ D 0 ∧ [3, d', p', c] ∈ D 0 := by
    simp [M6, mtA, dmA, uA, vA, Fml.eval, Tm.eval]
  simp only [Psi, Fml.eval, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
    e16, e17, e18, e19]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

theorem scoped_Psi : Psi.Scoped 8 := by
  simp [Psi, W1, W2, W3, W4, W5, W6, S1, S2, S3, S4, S5, S6, S7, M1, M2, M3, M4, M5, M6,
    Fml.Scoped, Fml.alls, Fml.all, Fml.imp, domA, uA, vA, leA, elA, dmA, oltA, mtA, occA, tpA,
    bpA, lexA]

/-- The database schema: `C` (4), `Dm` (2), `OLt` (2), `Mt` (4), `AD` (1). -/
def S0 : List ℕ := [4, 2, 2, 4, 1]

theorem ar_Psi : Psi.Ar S0 := by
  simp [Psi, W1, W2, W3, W4, W5, W6, S1, S2, S3, S4, S5, S6, S7, M1, M2, M3, M4, M5, M6,
    Fml.Ar, Fml.alls, Fml.all, Fml.imp, domA, uA, vA, leA, elA, dmA, oltA, mtA, occA, tpA,
    bpA, lexA, S0]

end Eval

end Proof
