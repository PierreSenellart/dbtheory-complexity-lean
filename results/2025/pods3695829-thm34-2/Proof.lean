import Proof.Member
import Proof.Hard

/-!
# Theorem 3.4, item 2: `WhyMinimal_PT[LDat]` is NL-complete in data complexity

* Membership (`WhyMin.mem_NL`): by Proposition 4.1 and Lemma 4.3 of the paper
  (`WhyMin.holds_iff`), a well-formed structure is a yes-instance iff `D' ⊆ D`, `R(t̄)` is
  derivable from `D'`, and for no `β ∈ D'` it is derivable from `D' \ {β}`. Non-derivability for
  a linear program is SO-Krom definable (`WhyMin.program_iff`); derivability then is too, by
  Immerman–Szelepcsényi.
* Hardness (`WhyMin.Hard.hard`): an ordered first-order reduction from REACH, in the spirit of
  Lemma 4.4 of the paper: the database is built so that every proof tree uses all of its facts.
-/

theorem main : MainStatement :=
  ⟨fun _ => WhyMin.mem_NL, fun c => ⟨WhyMin.Hard.qh c, rfl, WhyMin.Hard.hard c⟩⟩
