import Spec
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction from positive exact-three one-in-three SAT

For a formula `φ` whose clauses are `c₀, …, c_{m-1}`, each with three positive literals:

* the body `σ` has an `a`-labelled root (`a = lab 0`) with one child per clause `c_j`,
  labelled `a`, whose children are `Z_{2j+2}, x_{v₁}, x_{v₂}, x_{v₃}, Z_{2j+3}` (interval
  variables `Z`, node variables `x_v` for the variables `v` of the clause);
* the source `t` has a `0`-labelled root with `m` children, each `0(0, 0, 1, 0, 0)`;
* the head `σ⋆` and the target `t⋆` are single nodes labelled `a` and `0`.

Each interval variable occurs once in `σ` and never in `σ⋆`. A match of the clause pattern
in `0(0, 0, 1, 0, 0)` places the three node variables on a window of three consecutive
children, i.e. exactly one of them is mapped to `1`, and the others to `0`.
-/

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL Problem

namespace Thm14

/-- A pattern leaf. -/
def leafP (l : PLabel) : Pattern := .node l []

/-- A tree leaf. -/
def leafT (a : ℕ) : OTree ℕ := .node a []

/-- The pattern of the clause `c` with index `j`. -/
def clausePat (c : Clause ℕ) (j : ℕ) : Pattern :=
  .node (.lab 0)
    (leafP (.ivar (2 * j + 2)) :: ((c.map fun l => leafP (.nvar l.1)) ++ [leafP (.ivar (2 * j + 3))]))

/-- The tree of a clause: `0(0, 0, 1, 0, 0)`. -/
def gadget : OTree ℕ := .node 0 [leafT 0, leafT 0, leafT 1, leafT 0, leafT 0]

def body (φ : CNF ℕ) : Pattern := .node (.lab 0) (φ.zipIdx.map fun p => clausePat p.1 p.2)

def head : Pattern := .node (.lab 0) []

def source (φ : CNF ℕ) : OTree ℕ := .node 0 (φ.map fun _ => gadget)

def target : OTree ℕ := .node 0 []

def good (φ : CNF ℕ) : Instance := ⟨body φ, head, source φ, target⟩

/-- A fixed no-instance, for formulas of the wrong syntax. -/
def bad : Instance := ⟨head, head, .node 1 [], .node 1 []⟩

/-- The reduction. -/
def reduce (φ : CNF ℕ) : Instance :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then good φ else bad

/-! ### The encoding of the reduction, as a bit-list program -/

/-- `Spec.bitsCode`. -/
def bc (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

/-- The code of a pattern leaf with label code `code`. -/
def leafCode (code : List Bool) : List Bool := true :: (code ++ [false])

def clauseCode (c : Clause ℕ) (j : ℕ) : List Bool :=
  true :: (Spec.plabelCode (.lab 0) ++
    ((leafCode (true :: true :: (bc (false :: (j + 1).bits) ++ [false, false])) ++
      ((c.flatMap fun l => leafCode (false :: true :: (bc l.1.bits ++ [false, false]))) ++
        (leafCode (true :: true :: (bc (true :: (j + 1).bits) ++ [false, false])) ++ []))) ++
      [false]))

def goodCode (φ : CNF ℕ) : List Bool :=
  (true :: (Spec.plabelCode (.lab 0) ++
      ((φ.zipIdx.flatMap fun p => clauseCode p.1 p.2) ++ [false]))) ++
    (Spec.encTree Spec.plabelCode head ++
      ((true :: (Spec.natCode 0 ++
          ((φ.flatMap fun _ => Spec.encTree Spec.natCode gadget) ++ [false]))) ++
        Spec.encTree Spec.natCode target))

def reduceCode (φ : CNF ℕ) : List Bool :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then goodCode φ else Spec.encode bad

theorem encTree_node {α : Type} (lc : α → List Bool) (a : α) (cs : List (OTree α)) :
    Spec.encTree lc (.node a cs) = true :: (lc a ++ (Spec.encForest lc cs ++ [false])) := by
  simp [Spec.encTree]

theorem encForest_nil {α : Type} (lc : α → List Bool) : Spec.encForest lc [] = [] := by
  simp [Spec.encForest]

theorem encForest_cons {α : Type} (lc : α → List Bool) (c : OTree α) (cs : List (OTree α)) :
    Spec.encForest lc (c :: cs) = Spec.encTree lc c ++ Spec.encForest lc cs := by
  simp [Spec.encForest]

theorem encForest_append {α : Type} (lc : α → List Bool) (l₁ l₂ : List (OTree α)) :
    Spec.encForest lc (l₁ ++ l₂) = Spec.encForest lc l₁ ++ Spec.encForest lc l₂ := by
  induction l₁ with
  | nil => simp [encForest_nil]
  | cons c l ih => simp [encForest_cons, ih]

theorem encForest_map {α β : Type} (lc : α → List Bool) (f : β → OTree α) (l : List β) :
    Spec.encForest lc (l.map f) = l.flatMap fun x => Spec.encTree lc (f x) := by
  induction l with
  | nil => simp [encForest_nil]
  | cons c l ih => simp [encForest_cons, ih]

theorem natCode_eq (n : ℕ) : Spec.natCode n = bc n.bits ++ [false, false] := rfl

theorem bits_left (j : ℕ) : (2 * j + 2).bits = false :: (j + 1).bits := by
  rw [show 2 * j + 2 = 2 * (j + 1) by ring]
  exact Nat.bit0_bits _ (by omega)

theorem bits_right (j : ℕ) : (2 * j + 3).bits = true :: (j + 1).bits := by
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring]
  exact Nat.bit1_bits _

theorem encTree_clausePat (c : Clause ℕ) (j : ℕ) :
    Spec.encTree Spec.plabelCode (clausePat c j) = clauseCode c j := by
  simp only [clausePat, clauseCode, encTree_node, encForest_cons, encForest_append,
    encForest_map, encForest_nil, leafP, leafCode, Spec.plabelCode, natCode_eq, bits_left,
    bits_right, List.nil_append]

theorem encode_good (φ : CNF ℕ) : Spec.encode (good φ) = goodCode φ := by
  simp only [Spec.encode, good, goodCode, body, source, encTree_node, encForest_map,
    encTree_clausePat]

theorem encode_reduce (φ : CNF ℕ) : Spec.enc (reduce φ) = reduceCode φ := by
  simp only [Spec.enc, Function.Embedding.coeFn_mk, reduce, reduceCode]
  split <;> simp [encode_good]

/-! ### Polynomial time -/

theorem natBits_poly : ComputableInPolyTime (fun n : ℕ => n.bits) encNat (encList encBool) :=
  (bits_encList_polyTime encBool).1.comp
    (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl)

@[fun_prop]
theorem natBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => (f x).bits) encIn (encList encBool) :=
  natBits_poly.comp hf

abbrev encLit : Literal ℕ ↪ List Bool := encPair encNat encBool
abbrev encCl : Clause ℕ ↪ List Bool := encList encLit
abbrev encF : CNF ℕ ↪ List Bool := encList encCl

theorem bc_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableInPolyTime f encIn (encList encBool)) :
    ComputableInPolyTime (fun x => bc (f x)) encIn (encList encBool) := by
  unfold bc
  fun_prop

theorem leafCode_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableInPolyTime f encIn (encList encBool)) :
    ComputableInPolyTime (fun x => leafCode (f x)) encIn (encList encBool) := by
  unfold leafCode
  fun_prop

theorem litCode_poly :
    ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ =>
      leafCode (false :: true :: (bc p.2.1.bits ++ [false, false])))
      (encPair encF encLit) (encList encBool) := by
  apply leafCode_poly
  have : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => bc p.2.1.bits)
      (encPair encF encLit) (encList encBool) := bc_poly (by fun_prop)
  fun_prop

theorem ivCode_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) =>
      leafCode (true :: true :: (bc (b :: (p.2.2 + 1).bits) ++ [false, false])))
      (encPair encF (encPair encCl encUnary)) (encList encBool) := by
  apply leafCode_poly
  have h1 : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) => b :: (p.2.2 + 1).bits)
      (encPair encF (encPair encCl encUnary)) (encList encBool) := by
    have : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) => (p.2.2 + 1 : ℕ))
        (encPair encF (encPair encCl encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    fun_prop
  have := bc_poly h1
  fun_prop

theorem litsCode_poly :
    ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) =>
      p.2.1.flatMap fun l => leafCode (false :: true :: (bc l.1.bits ++ [false, false])))
      (encPair encF (encPair encCl encUnary)) (encList encBool) := by
  exact ComputableInPolyTime.flatMapWith (par := fun p : CNF ℕ × (Clause ℕ × ℕ) => p.1)
    (encIn := encPair encF (encPair encCl encUnary)) (encP := encF) (encA := encLit)
    (list := fun p => p.2.1) litCode_poly (by fun_prop) (by fun_prop)

theorem clauseCode_poly :
    ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) => clauseCode p.2.1 p.2.2)
      (encPair encF (encPair encCl encUnary)) (encList encBool) := by
  have h1 := ivCode_poly false
  have h2 := ivCode_poly true
  have h3 := litsCode_poly
  unfold clauseCode
  fun_prop

theorem goodCode_poly : ComputableInPolyTime goodCode encF (encList encBool) := by
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx.flatMap fun p => clauseCode p.1 p.2)
      encF (encList encBool) :=
    ComputableInPolyTime.flatMapWith (par := fun φ : CNF ℕ => φ) (list := fun φ => φ.zipIdx)
      (encIn := encF) (encP := encF) (encA := encPair encCl encUnary)
      clauseCode_poly (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.flatMap fun _ => Spec.encTree Spec.natCode gadget)
      encF (encList encBool) := by fun_prop
  unfold goodCode
  fun_prop

theorem reduceCode_poly : ComputableInPolyTime reduceCode encF (encList encBool) := by
  have hsyn : ComputableInPolyTime PositiveOneInExactThreeSAT.syntaxCheck encF encBool :=
    PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck
  have h := goodCode_poly
  unfold reduceCode
  fun_prop

theorem reduce_poly : ComputableInPolyTime reduce encCNF Spec.enc := by
  have h := (bits_encList_polyTime encBool).2.comp reduceCode_poly
  exact h.of_enc_eq fun φ => by simp [encode_reduce]

end Thm14
