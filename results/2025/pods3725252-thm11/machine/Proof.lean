import Proof.Reduction

/-!
# Proof of Theorem 1.1: Another MCS, restricted to `|Z| ≤ n`, is NP-complete

* Membership in NP (`AMCS.mem_NP`): the witness is an MCS `X ∉ Z`; the verifier checks the
  promise on `Z`, the bound `|Z| ≤ n` and that `X` is an MCS not in `Z`, maximality being tested
  by single-symbol insertions.
* NP-hardness: the paper's reduction from 3-SAT (Section 3), here from EU3SAT (exactly three
  distinct variables per clause), with variables renamed by first occurrence and two padding unit
  clauses on fresh variables so that no variable occurs in every clause (`AMCS.fred`). Its
  correctness is Lemmas 1–3 of the paper (`AMCS.isMax_Zstr`, `AMCS.not_Xs_sublist_SC`,
  `AMCS.Xs_sublist_SC`, `AMCS.exists_isMax_not_mem_iff`), combined in `AMCS.fred_correct`.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  ⟨AMCS.mem_NP, EUThreeSAT_npHard.trans
    ⟨AMCS.fred, AMCS.fred_polyTime AMCS.gred_sorted, AMCS.fred_correct⟩⟩
