import Proof.HardEnc
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness

/-!
# The circuit of the lower bound: the tableau of a polynomial-time decider

For a machine `tm`, a time bound `timeBound C d n` and an input `w`, the wires of the circuit are
the inputs `0, …, n - 1` (true or false constants according to the bits of `w`) and the gates of
the tableau circuit of the library (`Cslib.Circuits.Boolean.Tableau`).
-/

namespace Problem.Hard

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity CircuitValue

/-- The type code of a gate operation. -/
def tyOf : Op → ℕ
  | .const true => 0
  | .const false => 1
  | .and => 2
  | .or => 3
  | .not => 4

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : Turing.MultiTapeTM k Bool State) (Cc d : ℕ)

variable (k State) in
/-- The number of wires. -/
noncomputable def totalW (n : ℕ) : ℕ := n + Tableau.numGates k State (timeBound Cc d n)

variable (k State) in
/-- The width of the identifiers. -/
noncomputable def width (n : ℕ) : ℕ := Nat.size (totalW k State Cc d n)

/-- The type of wire `v` when the bit read is `bit`. -/
noncomputable def wireTy (n v : ℕ) (bit : Bool) : ℕ :=
  if v < n then (if bit then 0 else 1) else tyOf (Tableau.gateCode tm n (timeBound Cc d n) (v - n)).1

/-- The first argument of wire `v`. -/
noncomputable def wireA (n v : ℕ) : ℕ :=
  if v < n then v else (Tableau.gateCode tm n (timeBound Cc d n) (v - n)).2.headD 0

/-- The second argument of wire `v`. -/
noncomputable def wireB (n v : ℕ) : ℕ :=
  if v < n then v else (Tableau.gateCode tm n (timeBound Cc d n) (v - n)).2.tail.headD 0

/-- The circuit of the input `w`. -/
noncomputable def tabCirc (w : List Bool) : Circ where
  total := totalW k State Cc d w.length
  out := Tableau.outWire k State w.length (timeBound Cc d w.length)
  ty v := wireTy tm Cc d w.length v (w.getD v false)
  a v := wireA tm Cc d w.length v
  b v := wireB tm Cc d w.length v
  id := idOf (width k State Cc d w.length)

omit [DecidableEq State] in
theorem total_lt_two_pow (n : ℕ) : totalW k State Cc d n < 2 ^ width k State Cc d n :=
  Nat.lt_size_self _

theorem good_tabCirc (w : List Bool) :
    Good (tabCirc tm Cc d w) (Tableau.val tm (timeBound Cc d w.length) w) := by
  set T := timeBound Cc d w.length
  have hL := total_lt_two_pow (k := k) (State := State) Cc d w.length
  refine ⟨?_, ?_, ?_⟩
  · exact Tableau.outWire_lt w.length T
  · intro u v hu hv h
    exact idOf_inj (by simp only [tabCirc] at hu; omega) (by simp only [tabCirc] at hv; omega) h
  · intro v hv
    simp only [tabCirc, totalW] at hv ⊢
    change v < w.length + Tableau.numGates k State T at hv
    by_cases hn : v < w.length
    · have hval := Tableau.val_input tm (T := T) hn
      have hgd : w.getD v false = w[v] := by simp [List.getD_eq_getElem?_getD, hn]
      simp only [wireTy, wireA, wireB, hn, if_true, hgd]
      cases hw : w[v] <;> simp [hval, hw]
    · set g := v - w.length with hg
      have hv' : v = w.length + g := by omega
      have hgN : g < Tableau.numGates k State T := by omega
      obtain ⟨hlen, hlt⟩ := Tableau.gateCode_wf tm (n := w.length) (T := T) hgN
      have hval := Tableau.val_add tm (x := w) hgN
      rw [Op.interpretation_eq_value _ (fun i => (Tableau.gateCode tm w.length T g).2[i]?.elim false
        (Tableau.val tm T w))] at hval
      rw [← hv'] at hval hlt
      simp only [wireTy, wireA, wireB, hn, if_false]
      rw [← hg]
      generalize Tableau.gateCode tm w.length T g = gc at hlen hlt hval
      obtain ⟨op, args⟩ := gc
      cases op with
      | const c =>
        cases c <;> simp [tyOf, hval, Op.value]
      | not =>
        match args, hlen with
        | [x], _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hlt
          simp [tyOf, hval, Op.value, hlt]
      | and =>
        match args, hlen with
        | [x, y], _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
          simp [tyOf, hval, Op.value, hlt]
      | or =>
        match args, hlen with
        | [x, y], _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
          simp [tyOf, hval, Op.value, hlt]

/-- The output wire of the tableau circuit. -/
theorem toNat_outputs_circuit (n T : ℕ) :
    ((Tableau.circuit tm n T).outputs 0).toNat = Tableau.outWire k State n T := by
  have h := congrArg Prod.snd (Tableau.code_circuit tm n T)
  simp only [Circuit.code] at h
  simpa using congrArg (fun l => l.headD 0) h

/-- The value of the output wire is the value of the tableau circuit. -/
theorem val_out_eq (w : List Bool) :
    Tableau.val tm (timeBound Cc d w.length) w (tabCirc tm Cc d w).out =
      (Tableau.circuit tm w.length (timeBound Cc d w.length)).eval interpretation
        (fun i => w[i]) 0 := by
  rw [Circuit.eval_eq_evalOutput, Tableau.code_circuit, toNat_outputs_circuit]
  have hw : List.ofFn (fun i : Fin w.length => w[i]) = w := List.ofFn_getElem
  rw [hw]
  rfl

end Problem.Hard
