import Proof.Basic
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness

/-!
# The reduction from `∀∃`-quantified Boolean formulas

Given a block of universal variables of length `n1`, the list `L` of all quantified variables
(universal block followed by existential block) and the reversed prefix tokens `toks` of a
quantifier-free matrix, we build two Boolean CRPQs over simple regular expressions:

* `D1 n1` (the "database" side): a table with the eight Boolean triples, and for each universal
  variable a gadget with one atom labelled `t + f` (the universal choice);
* `D2 n1 L toks` (the "query" side): a Boolean constraint satisfaction problem simulating the
  stack evaluation of the matrix, every constraint being three atoms into the table, plus
  gadgets reading the universal choices.
-/

namespace Proof
open Problem Cslib.Logic.PL

/-! ## The database side `D1` -/

def tbit (t r : ℕ) : Bool := t.testBit r

def vnode (b : Bool) : ℕ := if b then 0 else 2

def tableTri (j : ℕ) : Tri := (6 + 2 * (j / 3), [1 + j], vnode (tbit (j / 3) (j % 3)))

def readerTri (k : ℕ) : Tri :=
  if k % 7 = 0 then (22 + 6 * (k / 7), [25 + 8 * (k / 7), 26 + 8 * (k / 7)], 4)
  else if k % 7 = 1 then (22 + 6 * (k / 7), [27 + 8 * (k / 7)], 0)
  else if k % 7 = 2 then (22 + 6 * (k / 7), [28 + 8 * (k / 7)], 2)
  else if k % 7 = 3 then (24 + 6 * (k / 7), [29 + 8 * (k / 7)], 4)
  else if k % 7 = 4 then (24 + 6 * (k / 7), [30 + 8 * (k / 7)], 2)
  else if k % 7 = 5 then (26 + 6 * (k / 7), [31 + 8 * (k / 7)], 4)
  else (26 + 6 * (k / 7), [32 + 8 * (k / 7)], 0)

def atom1 (j : ℕ) : Tri := if j < 24 then tableTri j else readerTri (j - 24)

def D1 (n1 : ℕ) : List Tri := (List.range (24 + 7 * n1)).map atom1

def alpha (n1 : ℕ) : ℕ := 25 + 8 * n1

/-- The owner of a letter: the index of the unique atom of `D1` carrying it. -/
def own (c : ℕ) : ℕ := if c ≤ 24 then c - 1 else 24 + 7 * ((c - 25) / 8) + ((c - 25) % 8 - 1)

theorem atom1_lt {j : ℕ} (hj : j < 24) : atom1 j = tableTri j := by
  simp [atom1, hj]

theorem atom1_ge {j : ℕ} (hj : ¬ j < 24) : atom1 j = readerTri (j - 24) := by
  simp [atom1, hj]

theorem atom1_spec {n1 j : ℕ} (hj : j < 24 + 7 * n1) :
    (atom1 j).2.1 ≠ [] ∧ (∀ c ∈ (atom1 j).2.1, 0 < c ∧ c < alpha n1 ∧ own c = j) ∧
      (atom1 j).1 % 2 = 0 ∧ (atom1 j).2.2 % 2 = 0 ∧ 6 ≤ (atom1 j).1 ∧ (atom1 j).2.2 ≤ 4 := by
  unfold alpha
  by_cases h24 : j < 24
  · rw [atom1_lt h24]
    simp only [tableTri, ne_eq, reduceCtorEq, not_false_eq_true, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, true_and]
    refine ⟨⟨by omega, by omega, by simp [own]; omega⟩, by omega, ?_, by omega, ?_⟩ <;>
    · unfold vnode; split <;> omega
  · rw [atom1_ge h24]
    unfold readerTri
    split_ifs <;>
    · dsimp only
      refine ⟨by simp, fun c hc => ?_, by omega, by omega, by omega, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      first | (rcases hc with rfl | rfl) | (rcases hc with rfl)
      all_goals (unfold own; split_ifs <;> omega)

/-! ## Constraints -/

/-- A binary Boolean operation, by its truth table. -/
abbrev Op := Bool × Bool × Bool × Bool

def Op.eval (o : Op) (a b : Bool) : Bool :=
  match a, b with
  | false, false => o.1
  | false, true => o.2.1
  | true, false => o.2.2.1
  | true, true => o.2.2.2

def opCopy : Op := (false, false, true, true)
def opNot : Op := (true, true, false, false)
def opAnd : Op := (false, false, false, true)
def opOr : Op := (false, true, true, true)
def opT : Op := (true, true, true, true)
def opF : Op := (false, false, false, false)

/-- A constraint `out = op(in₁, in₂)` on Boolean variables. -/
abbrev Con := Op × ℕ × ℕ × ℕ

def opLetters (o : Op) : List ℕ :=
  ((List.range 8).filter fun t => tbit t 2 == o.eval (tbit t 0) (tbit t 1)).map fun t => 1 + 3 * t

def role1 : List ℕ := (List.range 8).map fun t => 2 + 3 * t

def role2 : List ℕ := (List.range 8).map fun t => 3 + 3 * t

def vid (tag a b : ℕ) : ℕ := 2 * Nat.pair tag (Nat.pair a b) + 1

def tvar (x y z : ℕ) : ℕ := vid 3 x (Nat.pair y z)

def conTris (c : Con) : List Tri :=
  [(tvar c.2.1 c.2.2.1 c.2.2.2, 0 :: opLetters c.1, c.2.1),
   (tvar c.2.1 c.2.2.1 c.2.2.2, 0 :: role1, c.2.2.1),
   (tvar c.2.1 c.2.2.1 c.2.2.2, 0 :: role2, c.2.2.2)]

/-- The variable holding the value of the `i`-th quantified variable. -/
def bv (i : ℕ) : ℕ := vid 0 i 0
/-- After `i` steps of the update chain for token `j`. -/
def cv (j i : ℕ) : ℕ := vid 1 j i
/-- Position `p` of the stack after `j` tokens. -/
def gv (j p : ℕ) : ℕ := vid 2 j p

def chainStep (j v : ℕ) (q : ℕ × ℕ) : Con :=
  (opCopy, if q.1 = v then bv q.2 else cv j q.2, if q.1 = v then bv q.2 else cv j q.2,
    cv j (q.2 + 1))

def chainCons (L : List ℕ) (j v : ℕ) : List Con :=
  (opF, cv j 0, cv j 0, cv j 0) :: L.zipIdx.map (chainStep j v)

/-- The constraint at stack position `p` after token `j`, for a token of kind `k`. -/
def gridCon (nL j p : ℕ) : QBF.Kind → Con
  | .var => if p = 0 then (opCopy, cv j nL, cv j nL, gv (j + 1) p)
      else (opCopy, gv j (p - 1), gv j (p - 1), gv (j + 1) p)
  | .top => if p = 0 then (opT, gv j p, gv j p, gv (j + 1) p)
      else (opCopy, gv j (p - 1), gv j (p - 1), gv (j + 1) p)
  | .bot => if p = 0 then (opF, gv j p, gv j p, gv (j + 1) p)
      else (opCopy, gv j (p - 1), gv j (p - 1), gv (j + 1) p)
  | .not => if p = 0 then (opNot, gv j p, gv j p, gv (j + 1) p)
      else (opCopy, gv j p, gv j p, gv (j + 1) p)
  | .and => if p = 0 then (opAnd, gv j p, gv j (p + 1), gv (j + 1) p)
      else (opCopy, gv j (p + 1), gv j (p + 1), gv (j + 1) p)
  | .or => if p = 0 then (opOr, gv j p, gv j (p + 1), gv (j + 1) p)
      else (opCopy, gv j (p + 1), gv j (p + 1), gv (j + 1) p)
  | .ex => (opCopy, gv j p, gv j p, gv (j + 1) p)
  | .all => (opCopy, gv j p, gv j p, gv (j + 1) p)

def allCons (L : List ℕ) (toks : List (QBF.Kind × ℕ)) : List Con :=
  (toks.zipIdx.flatMap fun q => chainCons L q.2 q.1.2) ++
  (toks.zipIdx.flatMap fun q => (List.range (toks.length + 1)).map fun p =>
    gridCon L.length q.2 p q.1.1) ++
  [(opF, gv toks.length 0, gv toks.length 0, gv toks.length 0)]

def readerTris2 (i : ℕ) : List Tri :=
  [(vid 4 i 0, [0, 25 + 8 * i, 29 + 8 * i], vid 5 i 0),
   (vid 4 i 0, [0, 27 + 8 * i, 30 + 8 * i], bv i),
   (vid 6 i 0, [0, 26 + 8 * i, 31 + 8 * i], vid 7 i 0),
   (vid 6 i 0, [0, 28 + 8 * i, 32 + 8 * i], bv i)]

def D2 (n1 : ℕ) (L : List ℕ) (toks : List (QBF.Kind × ℕ)) : List Tri :=
  (allCons L toks).flatMap conTris ++ (List.range n1).flatMap readerTris2

/-! ## Well-formedness -/

/-- The value variables: those of tag `0`, `1` or `2`. -/
def IsVal (v : ℕ) : Prop := ∃ tag < 3, ∃ a b, v = vid tag a b

theorem isVal_bv (i : ℕ) : IsVal (bv i) := ⟨0, by omega, i, 0, rfl⟩
theorem isVal_cv (j i : ℕ) : IsVal (cv j i) := ⟨1, by omega, j, i, rfl⟩
theorem isVal_gv (j p : ℕ) : IsVal (gv j p) := ⟨2, by omega, j, p, rfl⟩

theorem gridCon_isVal (nL j p : ℕ) (k : QBF.Kind) :
    IsVal (gridCon nL j p k).2.1 ∧ IsVal (gridCon nL j p k).2.2.1 ∧
      IsVal (gridCon nL j p k).2.2.2 := by
  cases k <;> simp only [gridCon] <;> (try split_ifs) <;>
    exact ⟨by first | exact isVal_cv _ _ | exact isVal_gv _ _,
      by first | exact isVal_cv _ _ | exact isVal_gv _ _, isVal_gv _ _⟩

theorem allCons_isVal {L : List ℕ} {toks : List (QBF.Kind × ℕ)} {c : Con}
    (hc : c ∈ allCons L toks) : IsVal c.2.1 ∧ IsVal c.2.2.1 ∧ IsVal c.2.2.2 := by
  simp only [allCons, List.mem_append, List.mem_flatMap, List.mem_singleton] at hc
  rcases hc with (⟨q, _, hc⟩ | ⟨q, _, hc⟩) | rfl
  · simp only [chainCons, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨r, _, rfl⟩
    · exact ⟨isVal_cv _ _, isVal_cv _ _, isVal_cv _ _⟩
    · simp only [chainStep]
      split_ifs
      · exact ⟨isVal_bv _, isVal_bv _, isVal_cv _ _⟩
      · exact ⟨isVal_cv _ _, isVal_cv _ _, isVal_cv _ _⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hc
    exact gridCon_isVal _ _ _ _
  · exact ⟨isVal_gv _ _, isVal_gv _ _, isVal_gv _ _⟩

theorem IsVal.odd {v : ℕ} (h : IsVal v) : v % 2 = 1 := by
  obtain ⟨tag, _, a, b, rfl⟩ := h
  unfold vid; omega

theorem vid_odd (tag a b : ℕ) : vid tag a b % 2 = 1 := by
  unfold vid; omega

theorem mem_opLetters {o : Op} {c : ℕ} (h : c ∈ opLetters o) :
    ∃ t < 8, c = 1 + 3 * t ∧ tbit t 2 = o.eval (tbit t 0) (tbit t 1) := by
  simp only [opLetters, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at h
  obtain ⟨t, ⟨ht, he⟩, rfl⟩ := h
  exact ⟨t, ht, rfl, he⟩

theorem good (n1 : ℕ) (L : List ℕ) (toks : List (QBF.Kind × ℕ)) :
    Good (alpha n1) (D1 n1) (D2 n1 L toks) where
  ne1 a ha := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact (atom1_spec (List.mem_range.1 hj)).1
  lt1 a ha c hc := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have := (atom1_spec (List.mem_range.1 hj)).2.1 c hc
    exact ⟨this.2.1, by omega⟩
  hash2 a ha := by
    simp only [D2, List.mem_append, List.mem_flatMap] at ha
    rcases ha with ⟨c, _, ha⟩ | ⟨i, _, ha⟩
    · simp only [conTris, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    · simp only [readerTris2, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp
  lt2 a ha c hc := by
    unfold alpha
    simp only [D2, List.mem_append, List.mem_flatMap] at ha
    rcases ha with ⟨d, _, ha⟩ | ⟨i, hi, ha⟩
    · simp only [conTris, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp only [List.mem_cons] at hc <;>
        rcases hc with rfl | hc <;> (try omega)
      · obtain ⟨t, ht, rfl, _⟩ := mem_opLetters hc
        omega
      · simp only [role1, List.mem_map, List.mem_range] at hc
        obtain ⟨t, ht, rfl⟩ := hc
        omega
      · simp only [role2, List.mem_map, List.mem_range] at hc
        obtain ⟨t, ht, rfl⟩ := hc
        omega
    · simp only [List.mem_range] at hi
      simp only [readerTris2, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> omega
  disj := by
    unfold D1
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range).imp_of_mem fun {i j} hi hj hij c hc hc' => ?_
    have h1 := ((atom1_spec (List.mem_range.1 hi)).2.1 c hc).2.2
    have h2 := ((atom1_spec (List.mem_range.1 hj)).2.1 c hc').2.2
    omega
  par1 a ha := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have := atom1_spec (List.mem_range.1 hj)
    exact ⟨this.2.2.1, this.2.2.2.1⟩
  par2 a ha := by
    simp only [D2, List.mem_append, List.mem_flatMap] at ha
    rcases ha with ⟨c, hc, ha⟩ | ⟨i, _, ha⟩
    · have hv := allCons_isVal hc
      simp only [conTris, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨vid_odd _ _ _, hv.1.odd⟩
      · exact ⟨vid_odd _ _ _, hv.2.1.odd⟩
      · exact ⟨vid_odd _ _ _, hv.2.2.odd⟩
    · simp only [readerTris2, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [vid_odd, bv]
  bip a ha b hb := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hb
    have h1 := atom1_spec (List.mem_range.1 hj)
    have h2 := atom1_spec (List.mem_range.1 hj')
    omega

end Proof
