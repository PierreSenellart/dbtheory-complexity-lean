import Proof.Enc
import CslibFrontier.Computability.Complexity.Problems.STCON.Header

/-!
# The reduction is computable in logarithmic space

A counter program (`prog`) reads the header `n, s, t` of the encoded connectivity instance and
writes `outWord`, the code of the reduced instance (`enc_red`), with two nested loops over the
pairs of vertices for each relation and a loop for the target multiset. Its registers stay below
`n + 1`, so it runs in logarithmic space.
-/

namespace Lem72

open Cslib.Complexity Turing Turing.CounterProgram Turing.CounterProgram.Instr
  Turing.CounterProgram.Expr

/-! ### Blocks of code -/

/-- Emit the word `ws`, then go to `exit`. -/
def emitsCode : ℕ → List Bool → ℕ → List Instr
  | _, [], exit => [lt (const 0) (const 0) exit exit]
  | b, x :: xs, exit => emit x (b + 1) :: emitsCode (b + 1) xs exit

theorem length_emitsCode (b : ℕ) (ws : List Bool) (exit : ℕ) :
    (emitsCode b ws exit).length = ws.length + 1 := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih => simp [emitsCode, ih]

theorem length_forCode (b u : ℕ) (bound : Expr) (body exit : ℕ) :
    (forCode b u bound body exit).length = 3 := rfl

variable {P : CounterProgram} {w : List Bool} {B : ℕ}

theorem codeAt_split {b b' : ℕ} {l₁ l₂ : List Instr} (h : P.CodeAt b (l₁ ++ l₂))
    (hb : b + l₁.length = b') : P.CodeAt b l₁ ∧ P.CodeAt b' l₂ := by
  rw [codeAt_append] at h
  exact ⟨h.1, hb ▸ h.2⟩

theorem reachesOut_emitsCode {exit : ℕ} {regs : List ℕ} (hB : ∀ r ∈ regs, r ≤ B) :
    ∀ (ws : List Bool) (b : ℕ), P.CodeAt b (emitsCode b ws exit) →
      P.ReachesOut w (P.Active B) (b, regs) (exit, regs) ws
  | [], b, hP => by
    have h := (codeAt_cons.mp hP).1
    refine ReachesOut.lt h hB ?_
    simp only [eval_const, lt_irrefl, ↓reduceIte]
    exact ReachesOut.refl _
  | x :: xs, b, hP => by
    have h := codeAt_cons.mp hP
    exact ReachesOut.emit h.1 hB (reachesOut_emitsCode hB xs (b + 1) h.2)

theorem mem_set_le {regs : List ℕ} {u k : ℕ} (hB : ∀ r ∈ regs, r ≤ B) (hk : k ≤ B) :
    ∀ r ∈ regs.set u k, r ≤ B := by
  intro r hr
  rcases List.mem_or_eq_of_mem_set hr with h | rfl
  · exact hB r h
  · exact hk

/-- A counting loop whose body emits a fixed word. -/
theorem reachesOut_forConst {b u body exit N : ℕ} {bound : Expr} (W : List Bool)
    (hP : P.CodeAt b (forCode b u bound body exit))
    (hbody : P.CodeAt body (emitsCode body W (b + 2)))
    (regs : List ℕ) (hu : u < regs.length) (hbound : ∀ k, bound.eval (regs.set u k) = N)
    (hB : ∀ r ∈ regs, r ≤ B) (hNB : N ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs.set u N) (runs N W) := by
  obtain ⟨regs', h, hinv⟩ := reachesOut_forCode (w := w) hP
    (fun k r => r = regs.set u k ∧ k ≤ N) (fun _ => W) hNB
    (by
      rintro k r ⟨rfl, hk⟩
      refine ⟨?_, hbound k, by simpa using hu, mem_set_le hB (hk.trans hNB)⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hu])
    (by
      rintro k hk r ⟨rfl, -⟩
      refine ⟨regs.set u k, reachesOut_emitsCode (mem_set_le hB (hk.le.trans hNB)) W body hbody,
        ?_, mem_set_le hB (hk.le.trans hNB), ?_, by omega⟩
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hu]
      · rw [List.set_set])
    regs hB ⟨rfl, Nat.zero_le _⟩
  rw [hinv.1] at h
  exact h

/-- Two inequality tests: go to `eqL` if the values are equal, to `c + 2` otherwise. -/
theorem reachesOut_neq {c eqL : ℕ} {x y : Expr} {regs : List ℕ}
    (h0 : P.instr c = lt x y (c + 2) (c + 1)) (h1 : P.instr (c + 1) = lt y x (c + 2) eqL)
    (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut w (P.Active B) (c, regs)
      (if x.eval regs = y.eval regs then eqL else c + 2, regs) [] := by
  refine ReachesOut.lt h0 hB ?_
  by_cases hlt : x.eval regs < y.eval regs
  · simp only [hlt, ↓reduceIte, (Nat.ne_of_lt hlt)]
    exact ReachesOut.refl _
  · simp only [hlt, ↓reduceIte]
    refine ReachesOut.lt h1 hB ?_
    by_cases hlt' : y.eval regs < x.eval regs
    · simp only [hlt', ↓reduceIte, (Nat.ne_of_lt hlt').symm]
      exact ReachesOut.refl _
    · have : x.eval regs = y.eval regs := by omega
      simp only [this, lt_irrefl, ↓reduceIte]
      exact ReachesOut.refl _

/-- The test of an edge `(u, v)`, with `u` in register `ρ` and `v` in register `κ`. -/
def condCode (b ρ κ yes no : ℕ) : List Instr :=
  [lt (reg ρ) (reg 2) (b + 2) (b + 1),
   lt (reg 2) (reg ρ) (b + 2) no,
   lt (reg κ) (reg 1) (b + 4) (b + 3),
   lt (reg 1) (reg κ) (b + 4) no,
   lt (reg ρ) (reg κ) (b + 6) (b + 5),
   lt (reg κ) (reg ρ) (b + 6) yes,
   read (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (add (mul (reg ρ) (reg 0))
     (reg κ))) yes no no]

theorem reachesOut_condCode (I : STCONInstance) {b ρ κ yes no : ℕ}
    (hP : P.CodeAt b (condCode b ρ κ yes no)) {regs : List ℕ} {u v : ℕ}
    (h0 : regs.getD 0 0 = I.n) (h1 : regs.getD 1 0 = I.s) (h2 : regs.getD 2 0 = I.t)
    (hu : regs.getD ρ 0 = u) (hv : regs.getD κ 0 = v) (hun : u < I.n) (hvn : v < I.n)
    (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut I.encode (P.Active B) (b, regs) (if edge I u v then yes else no, regs) [] := by
  have hi (i : ℕ) (h : i < 7) := hP i (by simpa [condCode] using h)
  have e0 := reachesOut_neq (w := I.encode) (hi 0 (by omega)) (hi 1 (by omega)) hB
  simp only [eval_reg, hu, h2, Nat.add_zero] at e0
  by_cases hut : u = I.t
  · simp only [hut, ↓reduceIte] at e0
    simpa [edge, hut] using e0
  simp only [hut, ↓reduceIte] at e0
  have e1 := reachesOut_neq (w := I.encode) (c := b + 2) (hi 2 (by omega)) (hi 3 (by omega)) hB
  simp only [eval_reg, hv, h1] at e1
  by_cases hvs : v = I.s
  · simp only [hvs, ↓reduceIte] at e1
    simpa [edge, hvs] using e0.trans e1
  simp only [hvs, ↓reduceIte] at e1
  have e2 := reachesOut_neq (w := I.encode) (c := b + 4) (hi 4 (by omega)) (hi 5 (by omega)) hB
  simp only [eval_reg, hu, hv] at e2
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte] at e2
    subst huv
    simpa [edge, hut, hvs] using e0.trans (e1.trans e2)
  simp only [huv, ↓reduceIte] at e2
  have e3 : P.ReachesOut I.encode (P.Active B) (b + 4 + 2, regs)
      (if edge I u v then yes else no, regs) [] := by
    refine ReachesOut.read (hi 6 (by omega)) hB ?_
    simp only [eval_add, eval_mul, eval_reg, eval_const, h0, h1, h2, hu, hv,
      I.getElem?_encode_matrix hun hvn]
    have he : edge I u v = I.adj ⟨u, hun⟩ ⟨v, hvn⟩ := by
      simp [edge, hut, hvs, huv, adjN, hun, hvn]
    rw [he]
    cases I.adj ⟨u, hun⟩ ⟨v, hvn⟩ <;> exact ReachesOut.refl _
  simpa using e0.trans (e1.trans (e2.trans e3))

/-- The facts of an edge: `i + 1` copies of `W1`, `W2`, `j + 1` copies of `W3`, `W4`, where `i`
and `j` are the loop counters in the registers `3` and `4`. -/
def edgeCode (e : ℕ) (W1 W2 W3 W4 : List Bool) (exit : ℕ) : List Instr :=
  forCode e 5 (add (reg 3) (const 1)) (e + 3) (e + 3 + (W1.length + 1)) ++
  (emitsCode (e + 3) W1 (e + 2) ++
  (emitsCode (e + 3 + (W1.length + 1)) W2 (e + 3 + (W1.length + 1) + (W2.length + 1)) ++
  (forCode (e + 3 + (W1.length + 1) + (W2.length + 1)) 5 (add (reg 4) (const 1))
      (e + 3 + (W1.length + 1) + (W2.length + 1) + 3)
      (e + 3 + (W1.length + 1) + (W2.length + 1) + 3 + (W3.length + 1)) ++
  (emitsCode (e + 3 + (W1.length + 1) + (W2.length + 1) + 3) W3
      (e + 3 + (W1.length + 1) + (W2.length + 1) + 2) ++
  emitsCode (e + 3 + (W1.length + 1) + (W2.length + 1) + 3 + (W3.length + 1)) W4 exit))))

/-- The length of `edgeCode`. -/
def edgeLen (W1 W2 W3 W4 : List Bool) : ℕ :=
  3 + (W1.length + 1) + (W2.length + 1) + 3 + (W3.length + 1) + (W4.length + 1)

theorem length_edgeCode (e : ℕ) (W1 W2 W3 W4 : List Bool) (exit : ℕ) :
    (edgeCode e W1 W2 W3 W4 exit).length = edgeLen W1 W2 W3 W4 := by
  simp only [edgeCode, edgeLen, List.length_append, length_emitsCode, length_forCode]
  omega

theorem reachesOut_edgeCode {e exit : ℕ} {W1 W2 W3 W4 : List Bool}
    (hP : P.CodeAt e (edgeCode e W1 W2 W3 W4 exit)) {a b c i j x : ℕ}
    (hi : i + 1 ≤ B) (hj : j + 1 ≤ B) (hB : ∀ r ∈ [a, b, c, i, j, x], r ≤ B) :
    P.ReachesOut w (P.Active B) (e, [a, b, c, i, j, x]) (exit, [a, b, c, i, j, j + 1])
      (runs (i + 1) W1 ++ W2 ++ runs (j + 1) W3 ++ W4) := by
  obtain ⟨c1, hP⟩ := codeAt_split (b' := e + 3) hP rfl
  obtain ⟨c2, hP⟩ := codeAt_split (b' := e + 3 + (W1.length + 1)) hP
    (by rw [length_emitsCode])
  obtain ⟨c3, hP⟩ := codeAt_split (b' := e + 3 + (W1.length + 1) + (W2.length + 1)) hP
    (by rw [length_emitsCode])
  obtain ⟨c4, c6⟩ := codeAt_split (b' := e + 3 + (W1.length + 1) + (W2.length + 1) + 3) hP rfl
  obtain ⟨c5, c6⟩ := codeAt_split
    (b' := e + 3 + (W1.length + 1) + (W2.length + 1) + 3 + (W3.length + 1)) c6
    (by rw [length_emitsCode])
  have ha := hB a (by simp)
  have hb := hB b (by simp)
  have hc := hB c (by simp)
  have hB1 : ∀ r ∈ [a, b, c, i, j, i + 1], r ≤ B := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hB2 : ∀ r ∈ [a, b, c, i, j, j + 1], r ≤ B := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have r1 := reachesOut_forConst (w := w) W1 c1 c2 [a, b, c, i, j, x] (by simp)
    (fun k => by simp) hB hi
  have r2 := reachesOut_emitsCode (w := w) (P := P) hB1 W2 _ c3
  have r3 := reachesOut_forConst (w := w) W3 c4 c5 [a, b, c, i, j, i + 1] (by simp)
    (fun k => by simp) hB1 hj
  have r4 := reachesOut_emitsCode (w := w) (P := P) hB2 W4 _ c6
  simp only [List.set_cons_succ, List.set_cons_zero] at r1 r3
  simpa [List.append_assoc] using r1.trans (r2.trans (r3.trans r4))

/-- Two nested loops over the pairs `(i, j)` of vertices, writing the facts of the edges. -/
def loopCode (b : ℕ) (swap : Bool) (W1 W2 W3 W4 : List Bool) (exit : ℕ) : List Instr :=
  forCode b 3 (reg 0) (b + 3) exit ++
  (forCode (b + 3) 4 (reg 0) (b + 6) (b + 2) ++
  (condCode (b + 6) (if swap then 4 else 3) (if swap then 3 else 4) (b + 13) (b + 5) ++
  edgeCode (b + 13) W1 W2 W3 W4 (b + 5)))

/-- The length of `loopCode`. -/
def loopLen (W1 W2 W3 W4 : List Bool) : ℕ := 13 + edgeLen W1 W2 W3 W4

theorem length_loopCode (b : ℕ) (swap : Bool) (W1 W2 W3 W4 : List Bool) (exit : ℕ) :
    (loopCode b swap W1 W2 W3 W4 exit).length = loopLen W1 W2 W3 W4 := by
  simp only [loopCode, loopLen, List.length_append, length_forCode, length_edgeCode]
  simp [condCode]
  omega

theorem reachesOut_loopCode (I : STCONInstance) {b exit : ℕ} {swap : Bool}
    {W1 W2 W3 W4 : List Bool} (hP : P.CodeAt b (loopCode b swap W1 W2 W3 W4 exit))
    (hNB : I.n + 1 ≤ B) {x₀ y₀ z₀ : ℕ} (hx₀ : x₀ ≤ I.n) (hy₀ : y₀ ≤ I.n) (hz₀ : z₀ ≤ I.n) :
    ∃ y z, P.ReachesOut I.encode (P.Active B) (b, [I.n, I.s, I.t, x₀, y₀, z₀])
      (exit, [I.n, I.s, I.t, I.n, y, z]) (loopOut I swap W1 W2 W3 W4) ∧ y ≤ I.n ∧ z ≤ I.n := by
  obtain ⟨c1, hP⟩ := codeAt_split (b' := b + 3) hP rfl
  obtain ⟨c2, hP⟩ := codeAt_split (b' := b + 6) hP rfl
  obtain ⟨c3, c4⟩ := codeAt_split (b' := b + 13) hP (by simp [condCode])
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hle : ∀ {i j z : ℕ}, i ≤ I.n → j ≤ I.n → z ≤ I.n →
      ∀ r ∈ [I.n, (I.s : ℕ), (I.t : ℕ), i, j, z], r ≤ B := by
    intro i j z hi hj hz r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  obtain ⟨regs, hreach, y, z, rfl, -, hy, hz⟩ := reachesOut_forCode (w := I.encode) (N := I.n)
    (o := fun i => (List.range I.n).flatMap fun j =>
      if edgeSw I swap i j then runs (i + 1) W1 ++ W2 ++ runs (j + 1) W3 ++ W4 else []) c1
    (fun i r => ∃ y z, r = [I.n, I.s, I.t, i, y, z] ∧ i ≤ I.n ∧ y ≤ I.n ∧ z ≤ I.n)
    (by omega)
    (by
      rintro i r ⟨y, z, rfl, hi, hy, hz⟩
      exact ⟨rfl, rfl, by simp, hle hi hy hz⟩)
    (by
      rintro i hi r ⟨y, z, rfl, -, hy, hz⟩
      obtain ⟨regs', hreach, z', rfl, -, hz'⟩ := reachesOut_forCode (w := I.encode) (N := I.n)
        (o := fun j =>
          if edgeSw I swap i j then runs (i + 1) W1 ++ W2 ++ runs (j + 1) W3 ++ W4 else []) c2
        (fun j r => ∃ z, r = [I.n, I.s, I.t, i, j, z] ∧ j ≤ I.n ∧ z ≤ I.n)
        (by omega)
        (by
          rintro j r ⟨z, rfl, hj, hz⟩
          exact ⟨rfl, rfl, by simp, hle hi.le hj hz⟩)
        (by
          rintro j hj r ⟨z, rfl, -, hz⟩
          have hcond := reachesOut_condCode I c3 (regs := [I.n, I.s, I.t, i, j, z])
            (u := if swap then j else i) (v := if swap then i else j) rfl rfl rfl
            (by cases swap <;> rfl) (by cases swap <;> rfl)
            (by cases swap <;> simp [hi, hj]) (by cases swap <;> simp [hi, hj])
            (hle hi.le hj.le hz) (B := B)
          have hsw : edge I (if swap then j else i) (if swap then i else j) =
              edgeSw I swap i j := by cases swap <;> rfl
          rw [hsw] at hcond
          by_cases he : edgeSw I swap i j
          · simp only [he, ↓reduceIte] at hcond ⊢
            have hedge := reachesOut_edgeCode (w := I.encode) c4 (a := I.n) (b := I.s) (c := I.t)
              (i := i) (j := j) (x := z) (by omega) (by omega) (hle hi.le hj.le hz)
            refine ⟨_, (hcond.trans hedge).of_eq (by simp), by simp, hle hi.le hj.le hj, ?_⟩
            exact ⟨j + 1, by simp, hj, hj⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
            exact ⟨_, hcond, by simp, hle hi.le hj.le hz, z, by simp, hj, hz⟩)
        [I.n, I.s, I.t, i, y, z] (hle hi.le hy hz) ⟨z, by simp, by omega, hz⟩
      refine ⟨_, hreach, by simp, hle hi.le le_rfl hz', I.n, z', by simp, hi, le_rfl, hz'⟩)
    [I.n, I.s, I.t, x₀, y₀, z₀] (hle hx₀ hy₀ hz₀) ⟨y₀, z₀, by simp, by omega, hy₀, hz₀⟩
  exact ⟨y, z, hreach, hy, hz⟩

/-! ### The program -/

section Program

variable (sn sd tn td : ℕ)

/-- The length of the loops writing the `R`-facts. -/
def lenR : ℕ :=
  loopLen (List.replicate 8 true) [true, true, true, false] (List.replicate 8 true) (W4R tn td)

/-- The length of the loops writing the `S`-facts. -/
def lenS : ℕ :=
  loopLen (List.replicate 8 true) [true, true, true, false] (List.replicate 4 true) [true, false]

def L2 : ℕ := 6 + ((WR0 sn sd).length + 1)
def L3 : ℕ := L2 sn sd + lenR tn td
def L4 : ℕ := L3 sn sd tn td + (([false] ++ WS0).length + 1)
def L5 : ℕ := L4 sn sd tn td + lenS
def L6 : ℕ := L5 sn sd tn td + (([false] ++ WS0).length + 1)
def L7 : ℕ := L6 sn sd tn td + lenS
def L8 : ℕ := L7 sn sd tn td + (([false] ++ Wp sn sd).length + 1)
def L9 : ℕ := L8 sn sd tn td + 3 + ((Wp tn td).length + 1)

/-- The code of the writer. -/
def progCode : List Instr :=
  STCONInstance.headerCode 0 ++
  (emitsCode 6 (WR0 sn sd) (L2 sn sd) ++
  (loopCode (L2 sn sd) false (List.replicate 8 true) [true, true, true, false]
    (List.replicate 8 true) (W4R tn td) (L3 sn sd tn td) ++
  (emitsCode (L3 sn sd tn td) ([false] ++ WS0) (L4 sn sd tn td) ++
  (loopCode (L4 sn sd tn td) true (List.replicate 8 true) [true, true, true, false]
    (List.replicate 4 true) [true, false] (L5 sn sd tn td) ++
  (emitsCode (L5 sn sd tn td) ([false] ++ WS0) (L6 sn sd tn td) ++
  (loopCode (L6 sn sd tn td) true (List.replicate 8 true) [true, true, true, false]
    (List.replicate 4 true) [true, false] (L7 sn sd tn td) ++
  (emitsCode (L7 sn sd tn td) ([false] ++ Wp sn sd) (L8 sn sd tn td) ++
  (forCode (L8 sn sd tn td) 5 (sub (reg 0) (const 1)) (L8 sn sd tn td + 3) (L9 sn sd tn td) ++
  (emitsCode (L8 sn sd tn td + 3) (Wp tn td) (L8 sn sd tn td + 2) ++
  [halt []])))))))))

/-- **The writer** of the reduced instance: registers `0`, `1`, `2` hold `n`, `s`, `t`, registers
`3` and `4` are the loop counters over the vertices, register `5` counts repetitions. -/
def prog : CounterProgram where
  code := progCode sn sd tn td
  registers := 6

theorem codeAt_code (P : CounterProgram) : P.CodeAt 0 P.code := fun i hi => by
  rw [instr, Nat.zero_add, List.getD_eq_getElem _ _ hi]

/-- **The reduction is computable in logarithmic space.** -/
theorem computableInLogSpace_red :
    MultiTapeTM.ComputableInLogSpace (red sn sd tn td) encSTCON Spec.enc := by
  refine (prog sn sd tn td).computableInLogSpace_of_reachesOut 1 fun I => ?_
  simp only [encSTCON_apply, pow_one]
  have h : (prog sn sd tn td).CodeAt 0 (progCode sn sd tn td) := codeAt_code _
  unfold progCode at h
  obtain ⟨c0, h⟩ := codeAt_split (b' := 6) h rfl
  obtain ⟨c1, h⟩ := codeAt_split (b' := L2 sn sd) h (by rw [length_emitsCode]; rfl)
  obtain ⟨c2, h⟩ := codeAt_split (b' := L3 sn sd tn td) h (by rw [length_loopCode]; rfl)
  obtain ⟨c3, h⟩ := codeAt_split (b' := L4 sn sd tn td) h (by rw [length_emitsCode]; rfl)
  obtain ⟨c4, h⟩ := codeAt_split (b' := L5 sn sd tn td) h (by rw [length_loopCode]; rfl)
  obtain ⟨c5, h⟩ := codeAt_split (b' := L6 sn sd tn td) h (by rw [length_emitsCode]; rfl)
  obtain ⟨c6, h⟩ := codeAt_split (b' := L7 sn sd tn td) h (by rw [length_loopCode]; rfl)
  obtain ⟨c7, h⟩ := codeAt_split (b' := L8 sn sd tn td) h (by rw [length_emitsCode]; rfl)
  obtain ⟨c8, h⟩ := codeAt_split (b' := L8 sn sd tn td + 3) h rfl
  obtain ⟨c9, c10⟩ := codeAt_split (b' := L9 sn sd tn td) h (by rw [length_emitsCode]; rfl)
  have hhalt : (prog sn sd tn td).instr (L9 sn sd tn td) = halt [] := (codeAt_cons.mp c10).1
  have hlen := I.length_encode
  have hNB : I.n + 1 ≤ I.encode.length + 1 := by omega
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hle : ∀ {i j z : ℕ}, i ≤ I.n → j ≤ I.n → z ≤ I.n →
      ∀ r ∈ [I.n, (I.s : ℕ), (I.t : ℕ), i, j, z], r ≤ I.encode.length + 1 := by
    intro i j z hi hj hz r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have r0 := I.reachesOut_headerCode (P := prog sn sd tn td) c0 (B := I.encode.length + 1)
    (by omega) (rest := [0, 0, 0]) (by simp)
  have r1 := reachesOut_emitsCode (w := I.encode) (P := prog sn sd tn td)
    (hle (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) (WR0 sn sd) 6 c1
  obtain ⟨y2, z2, r2, hy2, hz2⟩ := reachesOut_loopCode I c2 hNB (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _)
  have r3 := reachesOut_emitsCode (w := I.encode) (P := prog sn sd tn td)
    (hle le_rfl hy2 hz2) _ _ c3
  obtain ⟨y4, z4, r4, hy4, hz4⟩ := reachesOut_loopCode I c4 hNB le_rfl hy2 hz2
  have r5 := reachesOut_emitsCode (w := I.encode) (P := prog sn sd tn td)
    (hle le_rfl hy4 hz4) _ _ c5
  obtain ⟨y6, z6, r6, hy6, hz6⟩ := reachesOut_loopCode I c6 hNB le_rfl hy4 hz4
  have r7 := reachesOut_emitsCode (w := I.encode) (P := prog sn sd tn td)
    (hle le_rfl hy6 hz6) _ _ c7
  have r8 := reachesOut_forConst (w := I.encode) (N := I.n - 1) (Wp tn td) c8 c9
    [I.n, I.s, I.t, I.n, y6, z6] (by simp) (fun k => by simp) (hle le_rfl hy6 hz6) (by omega)
  simp only [List.set_cons_succ, List.set_cons_zero] at r8
  refine ⟨(L9 sn sd tn td, [I.n, I.s, I.t, I.n, y6, I.n - 1]), _, [],
    r0.trans (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans r8))))))),
    hhalt, ?_, hle le_rfl hy6 (by omega)⟩
  rw [enc_red]
  simp [outWord]

end Program

end Lem72
