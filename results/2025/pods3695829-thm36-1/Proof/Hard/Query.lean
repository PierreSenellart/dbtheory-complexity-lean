import Proof.Datalog

/-!
# The linear query of the lower bound

The query walks through the sets of an Exact Cover instance, in any order, each set being
entered (`In(s)`) and left (`Out(s)`) once. A set is either taken (`T`), and then each of its
elements is consumed with its membership fact (`Mem(s, x)`, `Elem(x)`), or skipped (`K`), and
then only its membership facts are consumed:

* `G() :– End()`
* `G() :– In(s), T(s)` and `G() :– In(s), K(s)`
* `T(s) :– Mem(s, x), Elem(x), T(s)` and `K(s) :– Mem(s, x), K(s)`
* `T(s) :– Out(s), G()` and `K(s) :– Out(s), G()`

With every fact of the database of multiplicity `1`, a proof tree of `G()` exists exactly when
the instance has an exact cover. The program is linear.
-/

set_option linter.unusedSectionVars false

namespace Proof.Hard

open Problem

/-- `In/1`. -/
abbrev pIn : Pred := ⟨0, 1⟩
/-- `Out/1`. -/
abbrev pOut : Pred := ⟨1, 1⟩
/-- `Mem/2`. -/
abbrev pMem : Pred := ⟨2, 2⟩
/-- `Elem/1`. -/
abbrev pElem : Pred := ⟨3, 1⟩
/-- `End/0`. -/
abbrev pEnd : Pred := ⟨4, 0⟩
/-- `G/0`. -/
abbrev pG : Pred := ⟨5, 0⟩
/-- `T/1`. -/
abbrev pT : Pred := ⟨6, 1⟩
/-- `K/1`. -/
abbrev pK : Pred := ⟨7, 1⟩

/-- `G() :– End()`. -/
def r0 : Rule := ⟨⟨pG, []⟩, [⟨pEnd, []⟩]⟩
/-- `G() :– In(s), T(s)`. -/
def r1 : Rule := ⟨⟨pG, []⟩, [⟨pIn, [0]⟩, ⟨pT, [0]⟩]⟩
/-- `G() :– In(s), K(s)`. -/
def r2 : Rule := ⟨⟨pG, []⟩, [⟨pIn, [0]⟩, ⟨pK, [0]⟩]⟩
/-- `T(s) :– Mem(s, x), Elem(x), T(s)`. -/
def r3 : Rule := ⟨⟨pT, [0]⟩, [⟨pMem, [0, 1]⟩, ⟨pElem, [1]⟩, ⟨pT, [0]⟩]⟩
/-- `K(s) :– Mem(s, x), K(s)`. -/
def r4 : Rule := ⟨⟨pK, [0]⟩, [⟨pMem, [0, 1]⟩, ⟨pK, [0]⟩]⟩
/-- `T(s) :– Out(s), G()`. -/
def r5 : Rule := ⟨⟨pT, [0]⟩, [⟨pOut, [0]⟩, ⟨pG, []⟩]⟩
/-- `K(s) :– Out(s), G()`. -/
def r6 : Rule := ⟨⟨pK, [0]⟩, [⟨pOut, [0]⟩, ⟨pG, []⟩]⟩

/-- The rules (variables: `s = 0`, `x = 1`). -/
def rules : List Rule := [r0, r1, r2, r3, r4, r5, r6]

/-- The query `(Σ, G)`. -/
def query0 : Query := ⟨rules, pG⟩

instance (σ : Rule) : Decidable σ.WellFormed := by
  unfold Rule.WellFormed RAtom.WellFormed; infer_instance

theorem query0_wf : query0.WellFormed := by
  unfold Query.WellFormed
  decide

theorem query0_linear : query0.prog.Linear := by
  unfold Program.Linear
  decide

/-! ### The ground hyperedges of the rules -/

/-- The hyperedges of the query. -/
abbrev E0 := Edge query0.prog

/-- The facts. -/
def fIn (v : ℕ) : Fact := ⟨pIn, [v]⟩
def fOut (v : ℕ) : Fact := ⟨pOut, [v]⟩
def fMem (v w : ℕ) : Fact := ⟨pMem, [v, w]⟩
def fElem (w : ℕ) : Fact := ⟨pElem, [w]⟩
def fEnd : Fact := ⟨pEnd, []⟩
def fG : Fact := ⟨pG, []⟩
def fT (v : ℕ) : Fact := ⟨pT, [v]⟩
def fK (v : ℕ) : Fact := ⟨pK, [v]⟩

/-- The hyperedges, by rule. -/
def e0 : E0 := (⟨0, by decide⟩, [])
def e1 (v : ℕ) : E0 := (⟨1, by decide⟩, [v])
def e2 (v : ℕ) : E0 := (⟨2, by decide⟩, [v])
def e3 (v w : ℕ) : E0 := (⟨3, by decide⟩, [w, v])
def e4 (v w : ℕ) : E0 := (⟨4, by decide⟩, [w, v])
def e5 (v : ℕ) : E0 := (⟨5, by decide⟩, [v])
def e6 (v : ℕ) : E0 := (⟨6, by decide⟩, [v])

theorem i_pG : idb query0.prog pG := by decide
theorem i_pT : idb query0.prog pT := by decide
theorem i_pK : idb query0.prog pK := by decide
theorem n_pIn : ¬ idb query0.prog pIn := by decide
theorem n_pOut : ¬ idb query0.prog pOut := by decide
theorem n_pMem : ¬ idb query0.prog pMem := by decide
theorem n_pElem : ¬ idb query0.prog pElem := by decide
theorem n_pEnd : ¬ idb query0.prog pEnd := by decide

theorem vars1 : varsOf r1 = [0] := by decide
theorem vars2 : varsOf r2 = [0] := by decide
theorem vars3 : varsOf r3 = [1, 0] := by decide
theorem vars4 : varsOf r4 = [1, 0] := by decide
theorem vars5 : varsOf r5 = [0] := by decide
theorem vars6 : varsOf r6 = [0] := by decide

theorem hOf1 (v : ℕ) : hOf r1 [v] 0 = v := by simp [hOf, vars1]
theorem hOf2 (v : ℕ) : hOf r2 [v] 0 = v := by simp [hOf, vars2]
theorem hOf3a (v w : ℕ) : hOf r3 [w, v] 0 = v := by simp [hOf, vars3]
theorem hOf3b (v w : ℕ) : hOf r3 [w, v] 1 = w := by simp [hOf, vars3]
theorem hOf4a (v w : ℕ) : hOf r4 [w, v] 0 = v := by simp [hOf, vars4]
theorem hOf4b (v w : ℕ) : hOf r4 [w, v] 1 = w := by simp [hOf, vars4]
theorem hOf5 (v : ℕ) : hOf r5 [v] 0 = v := by simp [hOf, vars5]
theorem hOf6 (v : ℕ) : hOf r6 [v] 0 = v := by simp [hOf, vars6]

section Tables

local macro "tbl" : tactic => `(tactic| (
  simp only [esrc, etg, elv, Edge.rule, Edge.h, e0, e1, e2, e3, e4, e5, e6,
    show query0.prog.get ⟨0, by decide⟩ = r0 from rfl, show query0.prog.get ⟨1, by decide⟩ = r1 from rfl,
    show query0.prog.get ⟨2, by decide⟩ = r2 from rfl, show query0.prog.get ⟨3, by decide⟩ = r3 from rfl,
    show query0.prog.get ⟨4, by decide⟩ = r4 from rfl, show query0.prog.get ⟨5, by decide⟩ = r5 from rfl,
    show query0.prog.get ⟨6, by decide⟩ = r6 from rfl,
    show r0.body = [⟨pEnd, []⟩] from rfl, show r1.body = [⟨pIn, [0]⟩, ⟨pT, [0]⟩] from rfl,
    show r2.body = [⟨pIn, [0]⟩, ⟨pK, [0]⟩] from rfl,
    show r3.body = [⟨pMem, [0, 1]⟩, ⟨pElem, [1]⟩, ⟨pT, [0]⟩] from rfl,
    show r4.body = [⟨pMem, [0, 1]⟩, ⟨pK, [0]⟩] from rfl,
    show r5.body = [⟨pOut, [0]⟩, ⟨pG, []⟩] from rfl, show r6.body = [⟨pOut, [0]⟩, ⟨pG, []⟩] from rfl,
    show r0.head = ⟨pG, []⟩ from rfl, show r1.head = ⟨pG, []⟩ from rfl,
    show r2.head = ⟨pG, []⟩ from rfl, show r3.head = ⟨pT, [0]⟩ from rfl,
    show r4.head = ⟨pK, [0]⟩ from rfl, show r5.head = ⟨pT, [0]⟩ from rfl,
    show r6.head = ⟨pK, [0]⟩ from rfl]
  simp [RAtom.inst, i_pG, i_pT, i_pK, n_pIn, n_pOut, n_pMem, n_pElem, n_pEnd, hOf1, hOf2,
    hOf3a, hOf3b, hOf4a, hOf4b, hOf5, hOf6, fIn, fOut, fMem, fElem, fEnd, fG, fT, fK]))

theorem src0 : esrc query0.prog e0 = fG := by tbl
theorem tg0 : etg query0.prog e0 = [] := by tbl
theorem lv0 : elv query0.prog e0 = [fEnd] := by tbl
theorem src1 (v : ℕ) : esrc query0.prog (e1 v) = fG := by tbl
theorem tg1 (v : ℕ) : etg query0.prog (e1 v) = [fT v] := by tbl
theorem lv1 (v : ℕ) : elv query0.prog (e1 v) = [fIn v] := by tbl
theorem src2 (v : ℕ) : esrc query0.prog (e2 v) = fG := by tbl
theorem tg2 (v : ℕ) : etg query0.prog (e2 v) = [fK v] := by tbl
theorem lv2 (v : ℕ) : elv query0.prog (e2 v) = [fIn v] := by tbl
theorem src3 (v w : ℕ) : esrc query0.prog (e3 v w) = fT v := by tbl
theorem tg3 (v w : ℕ) : etg query0.prog (e3 v w) = [fT v] := by tbl
theorem lv3 (v w : ℕ) : elv query0.prog (e3 v w) = [fMem v w, fElem w] := by tbl
theorem src4 (v w : ℕ) : esrc query0.prog (e4 v w) = fK v := by tbl
theorem tg4 (v w : ℕ) : etg query0.prog (e4 v w) = [fK v] := by tbl
theorem lv4 (v w : ℕ) : elv query0.prog (e4 v w) = [fMem v w] := by tbl
theorem src5 (v : ℕ) : esrc query0.prog (e5 v) = fT v := by tbl
theorem tg5 (v : ℕ) : etg query0.prog (e5 v) = [fG] := by tbl
theorem lv5 (v : ℕ) : elv query0.prog (e5 v) = [fOut v] := by tbl
theorem src6 (v : ℕ) : esrc query0.prog (e6 v) = fK v := by tbl
theorem tg6 (v : ℕ) : etg query0.prog (e6 v) = [fG] := by tbl
theorem lv6 (v : ℕ) : elv query0.prog (e6 v) = [fOut v] := by tbl

end Tables

/-- Every hyperedge with the right number of values is one of the seven shapes. -/
theorem edge_cases (ε : E0) (h : ε.2.length = (varsOf ε.rule).length) :
    ε = e0 ∨ (∃ v, ε = e1 v) ∨ (∃ v, ε = e2 v) ∨ (∃ v w, ε = e3 v w) ∨ (∃ v w, ε = e4 v w) ∨
      (∃ v, ε = e5 v) ∨ (∃ v, ε = e6 v) := by
  obtain ⟨i, l⟩ := ε
  fin_cases i
  · left
    have : l = [] := by
      have h' : l.length = 0 := by rw [h]; simp only [Edge.rule]; decide
      exact List.eq_nil_of_length_eq_zero h'
    subst this; rfl
  · obtain ⟨v, rfl⟩ : ∃ v, l = [v] := List.length_eq_one_iff.mp (by rw [h]; simp only [Edge.rule]; decide)
    exact Or.inr (Or.inl ⟨v, rfl⟩)
  · obtain ⟨v, rfl⟩ : ∃ v, l = [v] := List.length_eq_one_iff.mp (by rw [h]; simp only [Edge.rule]; decide)
    exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
  · obtain ⟨w, v, rfl⟩ : ∃ w v, l = [w, v] := List.length_eq_two.mp (by rw [h]; simp only [Edge.rule]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, w, rfl⟩)))
  · obtain ⟨w, v, rfl⟩ : ∃ w v, l = [w, v] := List.length_eq_two.mp (by rw [h]; simp only [Edge.rule]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, w, rfl⟩))))
  · obtain ⟨v, rfl⟩ : ∃ v, l = [v] := List.length_eq_one_iff.mp (by rw [h]; simp only [Edge.rule]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))))
  · obtain ⟨v, rfl⟩ : ∃ v, l = [v] := List.length_eq_one_iff.mp (by rw [h]; simp only [Edge.rule]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩)))))

end Proof.Hard
