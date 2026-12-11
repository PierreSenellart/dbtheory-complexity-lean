import Spec
import Proof.PolySort
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure

/-!
# Theorem 5.6 (#P-hard case) of Bienvenu, Figueira, Lafourcade (PODS 2025)

Every function in `#P` reduces to the 0/1 permanent by a metric reduction (Valiant's theorem,
`Cslib.Complexity.zeroOnePermanent_sharpPMetricComplete`). The permanent of a table `A` is a
digit of the number of minimal supports of the query in a database computed from `A` in polynomial
time (`Proof.perm_eq_digit`, `Proof.polytime_db`, `Proof.polytime_digit`): the database realizes a
directed graph whose simple paths, weighted by the multiplicities of the gadgets, encode the
Hamiltonian paths of a diamond graph, and these encode the permutations supported by `A`. By the
hypothesis, the number of minimal supports is computable in polynomial time with an oracle for the
bits of `SVC_q^w`, so every function in `#P` is.
-/

open Problem Turing.MultiTapeTM Cslib.Complexity

theorem main : MainStatement := by
  intro q hq α enc f hf
  obtain ⟨a, b, g, ha, hb, hg, hpump⟩ := Proof.exists_pump q
  obtain ⟨r, post, hr, hpost, hfr⟩ := zeroOnePermanent_sharpPMetricComplete.2 enc f hf
  have hms : ComputableInPolyTimeWithOracle (bitGraph Spec.enc (Problem.count q))
      (fun T => msCount q
        (Proof.dbList q.c q.d (a.map Fin.val) (b.map Fin.val) (g.map Fin.val) T).toFinset)
      encBoolTable encNat :=
    hq.preprocess (Proof.polytime_db _ _ _ _ _)
  have hperm : ComputableInPolyTimeWithOracle (bitGraph Spec.enc (Problem.count q))
      (fun T => Proof.digitOf T (msCount q
        (Proof.dbList q.c q.d (a.map Fin.val) (b.map Fin.val) (g.map Fin.val) T).toFinset))
      encBoolTable encNat :=
    hms.map_with Proof.polytime_digit
  have h2 := (hperm.preprocess hr).map_with (g := fun x z => post (x, z)) hpost
  convert h2 using 1
  funext x
  rw [hfr x, Proof.perm_eq_digit q a b g ha hb hg hpump]
