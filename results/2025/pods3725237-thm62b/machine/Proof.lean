import Spec
import Proof.Poly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Proof of Theorem 6.2, second sentence

For the alphabet `Fin 8`, every problem `A ∈ EXPSPACE` reduces in polynomial time to the
problem of deciding whether a Boolean CRPQ with four variables is equivalent to a Boolean CRPQ
with at most one atom.

Following the paper, the reduction goes through the containment `γ₁ ⊆ γ₂` of Proposition 6.1:
for automata `K` and `L₀, …, L_{N-1}` (`Red.KN`, `Red.LsN`), the query `δ` of the proof of
Theorem 6.2 (`Red.delta`) is equivalent to a query with at most one atom iff every word of `K`
has a factor in `⋂ Lⱼ` (Claims E.1 and E.2, `Red.isYes_delta_iff`). The automata encode the
runs of a space-bounded decider of `A` (`Red.isYes_redM_iff`): the words of `K` are candidate
encodings of rejecting computations, rows of `2 ^ N` cells with `N`-bit counters, and the
languages `Lⱼ` describe their errors, the vertical errors through bit `j` of the counters.
-/

open Cslib.Complexity Turing Turing.MultiTapeTM Red

theorem two_pow_ge (m : ℕ) : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self

theorem main : MainStatement := by
  refine ⟨8, ?_⟩
  intro α enc A hA
  obtain ⟨K, hK⟩ := mem_EXPSPACE_iff.1 hA
  obtain ⟨c₁, c₂, t, hdec⟩ := hK
  obtain ⟨kk, St, hfin, tm, htm⟩ := hdec
  have : Fintype St := Fintype.ofFinite St
  classical
  let D := c₁ + c₂ + 7
  let Nf : ℕ → ℕ := fun n => n ^ K + n + D
  refine ⟨fun a => redM tm (Nf (enc a).length) (enc a), ?_, fun a => ?_⟩
  · have h1 := redM_poly tm
    have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
    have h2 : ComputableInPolyTime (fun a => (Nf (enc a).length, enc a)) enc
        (encPair encUnary encBits) := by
      simp only [Nf, D]
      polytime
    have h3 := h1.comp h2
    have hfg : ((fun p : ℕ × List Bool => redM tm p.1 p.2) ∘ fun a => (Nf (enc a).length, enc a)) =
        fun a => redM tm (Nf (enc a).length) (enc a) := by
      funext a; rfl
    rw [hfg] at h3
    exact h3
  · have hcomp := htm a
    have bounds : ∀ n : ℕ, 2 ≤ Nf n ∧ n + 3 ≤ 2 ^ (Nf n - 1) ∧
        c₁ * 2 ^ (n ^ K) + c₂ + 2 ≤ 2 ^ (Nf n - 1) := by
      intro n
      have hP : 2 ^ (Nf n - 1) = 2 ^ (n ^ K) * 2 ^ n * 2 ^ (c₁ + c₂ + 6) := by
        rw [← pow_add, ← pow_add]
        congr 1
      have e1 := two_pow_ge n
      have e2 := two_pow_ge (c₁ + c₂ + 6)
      have e3 : 1 ≤ 2 ^ (n ^ K) := Nat.one_le_two_pow
      refine ⟨by simp only [Nf, D]; omega, ?_, ?_⟩
      · rw [hP]
        calc n + 3 ≤ 1 * (n + 1) * 3 := by omega
          _ ≤ 2 ^ (n ^ K) * 2 ^ n * 2 ^ (c₁ + c₂ + 6) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul e3 e1) (by omega)
      · rw [hP]
        calc c₁ * 2 ^ (n ^ K) + c₂ + 2 ≤ 2 ^ (n ^ K) * 1 * (c₁ + c₂ + 2) := by
              have : c₂ + 2 ≤ 2 ^ (n ^ K) * (c₂ + 2) := Nat.le_mul_of_pos_left _ (by omega)
              nlinarith
          _ ≤ 2 ^ (n ^ K) * 2 ^ n * 2 ^ (c₁ + c₂ + 6) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_two_pow)) (by omega)
    obtain ⟨hN, hx, hS⟩ := bounds (enc a).length
    have key := isYes_redM_iff hcomp hN hx hS
    show a ∈ A ↔ Problem.IsYes 8 (redM tm (Nf (enc a).length) (enc a))
    rw [key]
    exact indicator_eq_iff.1 rfl a
