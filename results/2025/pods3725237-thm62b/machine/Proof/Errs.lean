import Proof.Auto

/-!
# Local rules, runs, and the automata of errors
-/

namespace Red

open Problem

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- Local rules on cell contents. -/
structure Rules (Γ : Type) where
  /-- condition on single cells -/
  U : Γ → Prop
  /-- condition on horizontally adjacent cells -/
  H : Γ → Γ → Prop
  /-- condition on the first and last cells of a row -/
  D : Γ → Prop
  /-- vertical condition: left, middle and right cell, and the cell below the middle one -/
  V : Γ → Γ → Γ → Γ → Prop
  /-- condition on the last cell of the last row -/
  Fn : Γ → Prop

/-- Content of the initial row. -/
def initCell (N : ℕ) (ex : List Γ) (γb γh : Γ) (c : ℕ) : Γ :=
  if h : c < ex.length then ex[c] else if c = 2 ^ (N - 1) then γh else γb

/-- A run: rows `0, …, T` of `2 ^ N` cells satisfying the rules. -/
structure IsRun (rl : Rules Γ) (N : ℕ) (ex : List Γ) (γb γh : Γ) (T : ℕ) (R : ℕ → ℕ → Γ) :
    Prop where
  hT : 1 ≤ T
  init : ∀ c < 2 ^ N, R 0 c = initCell N ex γb γh c
  U : ∀ t ≤ T, ∀ c < 2 ^ N, rl.U (R t c)
  H : ∀ t ≤ T, ∀ c, c + 1 < 2 ^ N → rl.H (R t c) (R t (c + 1))
  D0 : ∀ t ≤ T, rl.D (R t 0)
  D1 : ∀ t ≤ T, rl.D (R t (2 ^ N - 1))
  V : ∀ t < T, ∀ c, 1 ≤ c → c + 1 < 2 ^ N →
    rl.V (R t (c - 1)) (R t c) (R t (c + 1)) (R (t + 1) c)
  Fn : rl.Fn (R T (2 ^ N - 1))

section Lists

open Classical

/-- Contents violating `U`. -/
noncomputable def notUL (rl : Rules Γ) : List Γ := (allL Γ).filter fun γ => ¬ rl.U γ
/-- Contents violating `D`. -/
noncomputable def notDL (rl : Rules Γ) : List Γ := (allL Γ).filter fun γ => ¬ rl.D γ
/-- Pairs violating `H`. -/
noncomputable def badHL (rl : Rules Γ) : List (Γ × Γ) :=
  (allL (Γ × Γ)).filter fun q => ¬ rl.H q.1 q.2
/-- Quadruples violating `V`. -/
noncomputable def badVL (rl : Rules Γ) : List (Γ × Γ × Γ × Γ) :=
  (allL (Γ × Γ × Γ × Γ)).filter fun q => ¬ rl.V q.1 q.2.1 q.2.2.1 q.2.2.2
/-- Final contents. -/
noncomputable def finL (rl : Rules Γ) : List Γ := (allL Γ).filter fun γ => rl.Fn γ

theorem mem_notUL {rl : Rules Γ} {γ : Γ} : γ ∈ notUL rl ↔ ¬ rl.U γ := by
  simp [notUL, mem_allL]
theorem mem_notDL {rl : Rules Γ} {γ : Γ} : γ ∈ notDL rl ↔ ¬ rl.D γ := by
  simp [notDL, mem_allL]
theorem mem_badHL {rl : Rules Γ} {q : Γ × Γ} : q ∈ badHL rl ↔ ¬ rl.H q.1 q.2 := by
  simp [badHL, mem_allL]
theorem mem_badVL {rl : Rules Γ} {q : Γ × Γ × Γ × Γ} :
    q ∈ badVL rl ↔ ¬ rl.V q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp [badVL, mem_allL]
theorem mem_finL {rl : Rules Γ} {γ : Γ} : γ ∈ finL rl ↔ rl.Fn γ := by
  simp [finL, mem_allL]

end Lists

/-! ### Patterns of errors -/

/-- The counter of the next cell is not the successor: overflow. -/
def overflowP (N : ℕ) (Γ : Type) [Fintype Γ] : List (List ℕ) :=
  [4] :: oneP N ++ anyCodeP Γ ++ [[4]]

/-- All bits below `j` are set, and bit `j` does not flip. -/
def carryP (N : ℕ) (Γ : Type) [Fintype Γ] (j : ℕ) (x : Bool) : List (List ℕ) :=
  [4] :: (List.replicate j [1] ++ [(bitL x).val] :: List.replicate (N - 1 - j) bitS) ++
    anyCodeP Γ ++ [4] :: (List.replicate j bitS ++ [[(bitL x).val]])

/-- Bit `i < j` is not set, and bit `j` flips. -/
def nocarryP (N : ℕ) (Γ : Type) [Fintype Γ] (j i : ℕ) (x : Bool) : List (List ℕ) :=
  [4] :: (List.replicate i bitS ++ [0] :: List.replicate (j - 1 - i) bitS ++
    [(bitL x).val] :: List.replicate (N - 1 - j) bitS) ++
    anyCodeP Γ ++ [4] :: (List.replicate j bitS ++ [[(bitL (!x)).val]])

/-- Errors of successors of counters. -/
def succPats (N : ℕ) (Γ : Type) [Fintype Γ] : List (List (List ℕ)) :=
  overflowP N Γ :: (List.range N).flatMap fun j => [false, true].flatMap fun x =>
    carryP N Γ j x :: (List.range j).map fun i => nocarryP N Γ j i x

/-- First cell of a row whose counter is not `0`. -/
def firstP (N i : ℕ) : List (List ℕ) := [5] :: [4] :: (List.replicate i bitS ++ [[1]])

/-- Last cell of a row whose counter is not `2 ^ N - 1`. -/
def lastP (N : ℕ) (Γ : Type) [Fintype Γ] (i : ℕ) : List (List ℕ) :=
  [4] :: (List.replicate i bitS ++ [0] :: List.replicate (N - 1 - i) bitS) ++ anyCodeP Γ ++ [[5]]

/-- All patterns of local errors. -/
noncomputable def fPats (rl : Rules Γ) (N : ℕ) : List (List (List ℕ)) :=
  (notUL rl).map (fun γ => cellP (bitsP N) γ) ++
  (badHL rl).map (fun q => cellP (bitsP N) q.1 ++ cellP (bitsP N) q.2) ++
  (notDL rl).map (fun γ => cellP (zeroP N) γ) ++
  (notDL rl).map (fun γ => cellP (oneP N) γ) ++
  (List.range N).map (firstP N) ++
  (List.range N).map (lastP N Γ) ++
  succPats N Γ ++ [[[6]]]

/-- The automaton of local errors. -/
noncomputable def FN (rl : Rules Γ) (N : ℕ) : NFAData := unionList ((fPats rl N).map chain)

theorem mem_FN {rl : Rules Γ} {N : ℕ} {v : List Ltr} :
    v ∈ (FN rl N).lang 8 ↔ ∃ P ∈ fPats rl N, Mt v P := by
  rw [FN, mem_unionList]
  simp only [List.mem_map]
  constructor
  · rintro ⟨M, ⟨P, hP, rfl⟩, hv⟩; exact ⟨P, hP, mem_chain_iff_mt.1 hv⟩
  · rintro ⟨P, hP, hv⟩; exact ⟨_, ⟨P, hP, rfl⟩, mem_chain_iff_mt.2 hv⟩

/-- The automaton of vertical errors, for bit `j` of the counters. -/
noncomputable def GN (rl : Rules Γ) (N j : ℕ) : NFAData :=
  unionList ((badVL rl).flatMap fun q => [false, true].map fun x =>
    concat (chain (cellP (bitsP N) q.1 ++ cellP (bitjP N j x) q.2.1 ++ cellP (bitsP N) q.2.2.1))
      (concat noDlN (concat (chain [[5]]) (concat noDlN (chain (cellP (bitjP N j x) q.2.2.2))))))

theorem mem_GN {rl : Rules Γ} {N j : ℕ} {v : List Ltr} :
    v ∈ (GN rl N j).lang 8 ↔ ∃ q ∈ badVL rl, ∃ x : Bool, ∃ cl cm cr cn z1 z2,
      IsBits N cl ∧ Mt cm (bitjP N j x) ∧ IsBits N cr ∧ Mt cn (bitjP N j x) ∧
      dl ∉ z1 ∧ dl ∉ z2 ∧
      v = cellW cl q.1 ++ cellW cm q.2.1 ++ cellW cr q.2.2.1 ++ z1 ++ dl :: z2 ++
        cellW cn q.2.2.2 := by
  rw [GN, mem_unionList]
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨M, ⟨q, hq, x, -, rfl⟩, hv⟩
    simp only [mem_concat, mem_chain_iff_mt, mem_noDlN] at hv
    obtain ⟨w1, w2, h1, ⟨z1, w3, hz1, ⟨w4, w5, h4, ⟨z2, w6, hz2, h6, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
    obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 h4
    rw [mt_nil] at hw'
    subst hw'
    obtain ⟨cn, hcn, rfl⟩ := mt_cellP_iff.1 h6
    obtain ⟨u12, u3, rfl, h12, h3⟩ := mt_append.1 h1
    obtain ⟨u1, u2, rfl, h1', h2'⟩ := mt_append.1 h12
    obtain ⟨cl, hcl, rfl⟩ := mt_cellP_iff.1 h1'
    obtain ⟨cm, hcm, rfl⟩ := mt_cellP_iff.1 h2'
    obtain ⟨cr, hcr, rfl⟩ := mt_cellP_iff.1 h3
    refine ⟨q, hq, x, cl, cm, cr, cn, z1, z2, hcl, hcm, hcr, hcn, hz1, hz2, ?_⟩
    rw [show a = dl from Fin.ext (List.mem_singleton.1 ha)]
    simp
  · rintro ⟨q, hq, x, cl, cm, cr, cn, z1, z2, hcl, hcm, hcr, hcn, hz1, hz2, rfl⟩
    refine ⟨_, ⟨q, hq, x, by cases x <;> simp, rfl⟩, ?_⟩
    simp only [mem_concat, mem_chain_iff_mt, mem_noDlN]
    refine ⟨cellW cl q.1 ++ cellW cm q.2.1 ++ cellW cr q.2.2.1, z1 ++ dl :: z2 ++ cellW cn q.2.2.2,
      ?_, ⟨z1, dl :: z2 ++ cellW cn q.2.2.2, hz1, ⟨[dl], z2 ++ cellW cn q.2.2.2,
        mt_cons.2 ⟨dl, [], rfl, by simp [dl], mt_nil.2 rfl⟩, ⟨z2, cellW cn q.2.2.2, hz2,
        mt_cellP_iff.2 ⟨cn, hcn, rfl⟩, rfl⟩, rfl⟩, by simp⟩, by simp⟩
    exact mt_append_of (mt_append_of (mt_cellP_iff.2 ⟨cl, hcl, rfl⟩)
      (mt_cellP_iff.2 ⟨cm, hcm, rfl⟩)) (mt_cellP_iff.2 ⟨cr, hcr, rfl⟩)

/-! ### The final family of automata -/

/-- The `j`-th language `Lⱼ`: vertical errors for bit `j`, local errors, and the word `!^(j+1)`. -/
noncomputable def LN (rl : Rules Γ) (N j : ℕ) : NFAData :=
  unionList [GN rl N j, FN rl N, chain (List.replicate (j + 1) [7])]

/-- The automaton `K`: `K₀` and the word `?`. -/
noncomputable def KN (rl : Rules Γ) (N : ℕ) (ex : List Γ) (γb γh : Γ) : NFAData :=
  union (K0N N ex γb γh (finL rl)) (chain [[6]])

/-- The family `L₀, …, L_{N-1}`. -/
noncomputable def LsN (rl : Rules Γ) (N : ℕ) : List NFAData := (List.range N).map (LN rl N)

end Red
