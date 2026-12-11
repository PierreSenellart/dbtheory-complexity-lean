import Problem

/-! The constant value function `τ ≡ 1` is computable in polynomial time. -/

open Turing

namespace Proof

/-- The program: pop the input stack until it is empty, then write the three items
`0`, `1`, `1` (sign, numerator, denominator) on the output stack. -/
def constProg : Unit → TM2.Stmt (fun _ : Bool => Option Bool) Unit (Option (Option Bool)) :=
  fun _ => TM2.Stmt.pop false (fun _ o => o)
    (TM2.Stmt.branch (fun s => s.isSome) (TM2.Stmt.goto fun _ => ())
      (TM2.Stmt.push true (fun _ => none)
        (TM2.Stmt.push true (fun _ => some true)
          (TM2.Stmt.push true (fun _ => none)
            (TM2.Stmt.push true (fun _ => some true)
              (TM2.Stmt.push true (fun _ => none) TM2.Stmt.halt))))))

def constTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Option Bool
  Λ := Unit
  main := ()
  σ := Option (Option Bool)
  initialState := none
  m := constProg

def constAux : TM2ComputableAux (Option Bool) (Option Bool) where
  tm := constTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

def outWord : List (Option Bool) := [none, some true, none, some true, none]

abbrev Cfg' := TM2.Cfg (fun _ : Bool => Option Bool) Unit (Option (Option Bool))

def cfgOf (l : List (Option Bool)) (v : Option (Option Bool)) : Cfg' :=
  ⟨some (), v, fun k => bif k then [] else l⟩

def haltCfg : Cfg' := ⟨none, none, fun k => bif k then outWord else []⟩

theorem step_cons (a : Option Bool) (l : List (Option Bool)) (v : Option (Option Bool)) :
    TM2.step constProg (cfgOf (a :: l) v) = some (cfgOf l (some a)) := by
  simp only [cfgOf, constProg, TM2.step, TM2.stepAux]
  simp only [Bool.cond_false, List.head?_cons, Option.isSome_some, Bool.cond_true,
    Option.some.injEq, TM2.Cfg.mk.injEq, true_and, List.tail_cons]
  funext k
  cases k <;> simp [Function.update]

theorem step_nil (v : Option (Option Bool)) :
    TM2.step constProg (cfgOf [] v) = some haltCfg := by
  simp only [cfgOf, constProg, TM2.step, TM2.stepAux, haltCfg]
  simp only [Bool.cond_false, List.head?_nil, Option.isSome_none, Option.some.injEq,
    TM2.Cfg.mk.injEq, true_and]
  funext k
  cases k <;> simp [Function.update, outWord]

theorem iter_cfg (l : List (Option Bool)) (v : Option (Option Bool)) :
    (flip bind (TM2.step constProg))^[l.length + 1] (some (cfgOf l v)) = some haltCfg := by
  induction l generalizing v with
  | nil =>
    show (some (cfgOf [] v)).bind (TM2.step constProg) = _
    simp [step_nil]
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (TM2.step constProg) (some (cfgOf (a :: l) v)) = some (cfgOf l (some a)) := by
      show (some (cfgOf (a :: l) v)).bind (TM2.step constProg) = _
      simp [step_cons]
    rw [this]
    exact ih _

theorem constTM_run (l : List (Option Bool)) (n : ℕ) (hn : l.length = n) :
    (flip bind constTM.step)^[n + 1] (some (initList constTM l)) =
      some (haltList constTM outWord) := by
  have h1 : initList constTM l = cfgOf l none := by
    simp only [initList, cfgOf, constTM]
    congr 1
    funext k
    cases k <;> rfl
  have h2 : haltList constTM outWord = haltCfg := by
    simp only [haltList, haltCfg, constTM]
    congr 1
    funext k
    cases k <;> rfl
  rw [h1, h2, ← hn]
  exact iter_cfg l none

theorem const_efficient (k : ℕ) :
    Problem.IsEfficientlyComputable (fun _ : Fin k → ℕ => (1 : ℚ)) := by
  refine ⟨constAux, Polynomial.X + 1, fun t => ⟨outWord, ⟨?_⟩, [], [true], [true], ?_, ?_, ?_⟩⟩
  · refine ⟨⟨((Problem.tupleWord t).length + 1), ?_⟩, ?_⟩
    · exact constTM_run ((Problem.tupleWord t).map constAux.inputAlphabet.symm) _
        (List.length_map _)
    · simp
  · decide
  · decide
  · simp [Problem.natOfBits]

end Proof
