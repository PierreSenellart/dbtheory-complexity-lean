import Spec
import Proof.Membership
import Proof.HardFwd3

/-!
# Theorem 3.6 (4) of Calautti, Livshits, Pieris, Schneider (PODS 2024)

For each `C ∈ {Dat, LDat}`, `WhyMultiplicity_UN[C]` is NP-complete in data complexity.

* Membership (`Proof.mem_NP`, Section 5.4 "Upper Bound"): an unambiguous proof tree is
  represented compactly by its distinct labels, each with the rule (and assignment) deriving it,
  listed in topological order, together with the number of leaves below it labelled by each fact of
  the bag. A polynomial-time check of these local conditions recovers an unambiguous proof tree with
  the required bag support (`Proof.sound`), and every witness tree yields such a certificate of
  polynomial length (`Proof.complete`).
* Hardness (Section 5.3 "Lower Bound", Lemmas 5.4 and 5.5, and Section 5.4): the linear query of
  Lemma 5.4 and its reduction from directed Hamiltonian cycle (`Proof.Hard.reduce`). A Hamiltonian
  cycle gives an unambiguous proof tree with the bag `B_G` (`Proof.Hard.yes_of_ham`); conversely the
  `Path` spine of an unambiguous proof tree with bag `B_G` traverses each vertex exactly once and
  closes into a Hamiltonian cycle (`Proof.Hard.ham_of_yes`). The same linear query serves for `Dat`.
-/

open Cslib.Complexity

theorem main : MainStatement := by
  refine ⟨fun q => Proof.mem_NP q, fun c => ⟨Proof.Hard.param c, rfl, ?_⟩⟩
  exact DirHamCycle_npHard.trans ⟨Proof.Hard.reduce, Proof.Hard.reduce_polyTime,
    fun G => ⟨fun h => Proof.Hard.yes_of_ham G c h, fun h => Proof.Hard.ham_of_yes G c h⟩⟩
