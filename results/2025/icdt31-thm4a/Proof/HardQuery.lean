import Spec

/-!
# The hard query

A fixed datalog^○◇ query that simulates a deterministic space-bounded Turing
machine given in the database (the machine, its input and its transition
table are rigid facts asserted at the first time point). This is the lower
bound of Theorem 4, following the proof for temporal deductive databases.
-/

namespace Hard

open Problem

/-! Relation symbols. EDB: `0` init `(p, a)`, `1` start `(q)`, `2` min `(p)`,
`3` step `(q, a, q', b, p, p')`, `4` acc `(q)`, `5` neq `(x, y)`, `6` dom `(x)`.
IDB: `10` tape `(p, a)`, `11` state `(q)`, `12` head `(p)`, `13` win `()`,
`14` goal `()`. Variables: `p = 0, a = 1, q = 2, q' = 3, b = 4, p' = 5, x = 6,
c = 7`. -/

/-- The body shared by the transition rules. -/
def stepBody : List Literal :=
  [⟨[.prev], ⟨11, [2]⟩⟩, ⟨[.prev], ⟨12, [0]⟩⟩, ⟨[.prev], ⟨10, [0, 1]⟩⟩,
    ⟨[.past], ⟨3, [2, 1, 3, 4, 0, 5]⟩⟩]

/-- The rules of the hard program. -/
def rules : List Rule :=
  [⟨⟨10, [0, 1]⟩, [⟨[.prev], ⟨0, [0, 1]⟩⟩, ⟨[.prev], ⟨6, [0]⟩⟩]⟩,
   ⟨⟨11, [2]⟩, [⟨[.prev], ⟨1, [2]⟩⟩]⟩,
   ⟨⟨12, [0]⟩, [⟨[.prev], ⟨2, [0]⟩⟩]⟩,
   ⟨⟨11, [3]⟩, stepBody⟩,
   ⟨⟨12, [5]⟩, stepBody⟩,
   ⟨⟨10, [0, 4]⟩, stepBody⟩,
   ⟨⟨10, [6, 7]⟩, stepBody ++ [⟨[.prev], ⟨10, [6, 7]⟩⟩, ⟨[.past], ⟨5, [6, 0]⟩⟩]⟩,
   ⟨⟨13, []⟩, [⟨[], ⟨11, [2]⟩⟩, ⟨[.past], ⟨4, [2]⟩⟩]⟩,
   ⟨⟨14, []⟩, [⟨[.future], ⟨13, []⟩⟩]⟩]

/-- The hard query. -/
def query : Query := ⟨rules, 14⟩

instance : DecidablePred (fun q : Query => q.WellFormed) := fun q => by
  unfold Query.WellFormed; infer_instance

theorem query_wf : query.WellFormed := by decide

/-- The hard query as a parameter. -/
def qp : Param := ⟨query, query_wf⟩

theorem goalArity_qp : Spec.goalArity qp.1 = 0 := by decide

theorem idb_eq : query.idb = [10, 11, 12, 11, 12, 10, 10, 13, 14] := by decide

theorem edbSyms_eq : Spec.edbSyms qp.1 =
    [(0, 2), (6, 1), (1, 1), (2, 1), (3, 6), (3, 6), (3, 6), (3, 6), (5, 2), (4, 1)] := by
  decide

end Hard
