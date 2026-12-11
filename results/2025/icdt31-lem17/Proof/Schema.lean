import Proof.Stage

/-!
# The sliding-window program schema

The programs built by the reduction all have the following shape, with two IDB
predicates `G` (the goal) and `F` (the finger), a binary EDB `N` (`Next`) and unary EDB
`Q ℓ`, one per label `ℓ`. Every rule has the head variable `x 0` and contains the
*path* `N(x 0, x 1), …, N(x (W-1), x W)` in its body:

* `G(x0) ← path ∧ F(x0)`;
* `F(x0) ← path ∧ Q ℓ(x0) ∧ F(x1)` for every label `ℓ` (the finger slides);
* `G(x0) ← path ∧ Q ℓ(x k)` whenever `InitErr k ℓ` (the initial segment is wrong);
* `F(x0) ← path ∧ Q a(x0) ∧ Q b(x1) ∧ Q c(x2) ∧ Q d(xW)` whenever `Err a b c d`
  (a wrong window).
-/

namespace Proof

open Problem

structure Sch (Λ : Type) where
  nG : ℕ
  nF : ℕ
  nN : ℕ
  q : Λ → ℕ
  x : ℕ → ℕ
  W : ℕ
  path : List Atom
  InitErr : ℕ → Λ → Prop
  Err : Λ → Λ → Λ → Λ → Prop

namespace Sch

variable {Λ : Type} (S : Sch Λ)

def gfR : Rule := ⟨⟨S.nG, [S.x 0]⟩, S.path ++ [⟨S.nF, [S.x 0]⟩]⟩
def chR (ℓ : Λ) : Rule := ⟨⟨S.nF, [S.x 0]⟩, S.path ++ [⟨S.q ℓ, [S.x 0]⟩, ⟨S.nF, [S.x 1]⟩]⟩
def inR (k : ℕ) (ℓ : Λ) : Rule := ⟨⟨S.nG, [S.x 0]⟩, S.path ++ [⟨S.q ℓ, [S.x k]⟩]⟩
def wiR (a b c d : Λ) : Rule :=
  ⟨⟨S.nF, [S.x 0]⟩, S.path ++ [⟨S.q a, [S.x 0]⟩, ⟨S.q b, [S.x 1]⟩, ⟨S.q c, [S.x 2]⟩,
    ⟨S.q d, [S.x S.W]⟩]⟩

/-- The hypotheses making a list of rules an instance of the schema. -/
structure Good (P : List Rule) : Prop where
  hW : 3 ≤ S.W
  hx : ∀ i j, i ≤ S.W → j ≤ S.W → S.x i = S.x j → i = j
  hq : Function.Injective S.q
  hGF : S.nG ≠ S.nF
  hNG : S.nN ≠ S.nG
  hNF : S.nN ≠ S.nF
  hqG : ∀ ℓ, S.q ℓ ≠ S.nG
  hqF : ∀ ℓ, S.q ℓ ≠ S.nF
  hqN : ∀ ℓ, S.q ℓ ≠ S.nN
  hpath : ∀ a, a ∈ S.path ↔ ∃ i < S.W, a = ⟨S.nN, [S.x i, S.x (i + 1)]⟩
  hP : ∀ r, r ∈ P ↔ r = S.gfR ∨ (∃ ℓ, r = S.chR ℓ) ∨
    (∃ k ℓ, k < S.W ∧ S.InitErr k ℓ ∧ r = S.inR k ℓ) ∨
    (∃ a b c d, S.Err a b c d ∧ r = S.wiR a b c d)
  hne : Nonempty Λ

/-- Valid label sequences of length `n`. -/
def Valid (s : ℕ → Λ) (n : ℕ) : Prop :=
  (∀ k < n, k < S.W → ¬ S.InitErr k (s k)) ∧
  (∀ j, j + S.W < n → ¬ S.Err (s j) (s (j + 1)) (s (j + 2)) (s (j + S.W)))

end Sch

end Proof
