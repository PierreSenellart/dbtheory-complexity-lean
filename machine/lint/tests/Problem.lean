import Mathlib
/-! Problem file of the tests of the linters of the machine setting (bin/lint-test-machine). -/
namespace Problem
inductive Tm | var (n : ℕ) | app (f : ℕ) (a b : Tm)
structure Instance where
  n : ℕ
  edges : Finset ℕ
  word : List ℕ
  t : Tm
  f : Fin 3 → ℕ
end Problem
