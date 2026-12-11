import Proof.FO.Prog

/-!
# The FO(TC) formula for derivability from a candidate set

A state is a tuple of `W` positions: `NI` one-hot slots (`max` for the current intensional
predicate, `0` elsewhere) followed by argument slots, each the position of a constant of the
database. A step applies a rule with an intensional body atom; an exit applies a rule without
one. Extensional body atoms are matched against facts of the candidate set satisfying `inX`.
-/

namespace WM.FO
open Problem

variable (q : Param)

/-- The one-hot encoding of the predicate index `k` in the slots `u`. -/
noncomputable def oneHotF {α : Type} (k : ℕ) (u : Fin (W q) → α) : F α :=
  conjL (List.finRange (NI q)) fun i =>
    if i.val = k then ap maxA ![u (uHot q i)] else ap zeroA ![u (uHot q i)]

abbrev RC (σ : Rule) := (Fin 1 ⊕ Fin (W q)) ⊕ Fin (V σ)

/-- The body of a rule: the head matches the state `inl (inr ·)` under the bindings `inr ·`,
the bindings are constants of the database, and the extensional atoms are matched against
facts satisfying `inX` (whose second variable is `inl (inl 0)`). -/
noncomputable def ruleBodyF (inX : F (Fin 2)) (σ : Rule) : F (RC q σ) :=
  andF (oneHotF q (idx q σ.head.pred) fun j => Sum.inl (Sum.inr j))
  (andF (conjL (vars σ) fun v => ap (DConstF (edbL q)) ![Sum.inr (fv σ v)])
  (andF (conjL (List.range σ.head.args.length) fun j =>
      ap (eqF 4 4) ![Sum.inl (Sum.inr (uArg q j)), Sum.inr (fv σ σ.head.args[j]!)])
  (conjL (edbAtoms q σ) fun a =>
      exsF 1 (andF (ap inX ![Sum.inr 0, Sum.inl (Sum.inl (Sum.inl 0))])
        (exsF a.pred.arity (andF
          (ap (FactIsF 1 a.pred) (Sum.elim (fun _ => Sum.inl (Sum.inr 0)) Sum.inr))
          (conjL (List.finRange a.pred.arity) fun j =>
            ap (eqF 2 4) ![Sum.inr j, Sum.inl (Sum.inl (Sum.inr (fv σ a.args[j.val]!)))])))))))

/-- One step: a rule with an intensional body atom. Variables: `inl 0` the excluded position,
`inr` the pair of states. -/
noncomputable def stepF (inX : F (Fin 2)) : F (Fin 1 ⊕ Fin (2 * W q)) :=
  disjL (rules q) fun σ =>
    match idbAtom q σ with
    | none => falseF
    | some b => exsF (V σ) (andF
        (ap (ruleBodyF q inX σ)
          (Sum.elim (Sum.elim (fun _ => Sum.inl (Sum.inl 0)) fun j => Sum.inl (lft j)) Sum.inr))
        (andF (oneHotF q (idx q b.pred) fun j => Sum.inl (rgt j))
          (conjL (List.range b.args.length) fun j =>
            andF (ap (eqF 4 4) ![Sum.inl (rgt (uArg q j)), Sum.inr (fv σ b.args[j]!)])
              (ap (DConstF (edbL q)) ![Sum.inl (rgt (uArg q j))]))))

/-- The end: a rule without an intensional body atom. -/
noncomputable def exitF (inX : F (Fin 2)) : F (Fin 1 ⊕ Fin (W q)) :=
  disjL (rules q) fun σ =>
    match idbAtom q σ with
    | none => exsF (V σ) (ruleBodyF q inX σ)
    | some _ => falseF

/-- The start: the answer predicate with the tuple. -/
noncomputable def startF : F (Fin 1 ⊕ Fin (W q)) :=
  andF (oneHotF q (idx q q.answer) Sum.inr)
    (exsF q.answer.arity (andF (ap (TupleF q.answer.arity) Sum.inr)
      (conjL (List.finRange q.answer.arity) fun j =>
        andF (ap (eqF 4 2) ![Sum.inl (Sum.inr (uArg q j)), Sum.inr j])
          (ap (DConstF (edbL q)) ![Sum.inl (Sum.inr (uArg q j))]))))

/-- Derivability of the answer from the facts satisfying `inX`. -/
noncomputable def provF (inX : F (Fin 2)) : F (Fin 1) :=
  exsF (2 * W q) (andF (ap (startF q) (Sum.elim (fun _ => Sum.inl 0) fun j => lft j))
    (andF (tcK (k := W q) (ap (stepF q inX) (Sum.elim (fun _ => Sum.inl (Sum.inl 0)) Sum.inr))
        (fun j => lft j) (fun j => rgt j))
      (ap (exitF q inX) (Sum.elim (fun _ => Sum.inl 0) fun j => rgt j))))

end WM.FO
