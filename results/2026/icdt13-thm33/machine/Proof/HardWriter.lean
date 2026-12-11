import Proof.Writer
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Writing the instance of the evaluation problem of a reachability query, in logarithmic space
-/

namespace Proof

open Turing Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr
  Turing.MultiTapeTM Cslib.Complexity

/-- An unconditional jump. -/
def jmp (l : ℕ) : Instr := lt (const 0) (const 0) l l

/-- Straight-line emission of a word. -/
def emitsCode : ℕ → List Bool → List Instr
  | _, [] => []
  | b, c :: cs => emit c (b + 1) :: emitsCode (b + 1) cs

@[simp] theorem length_emitsCode (b : ℕ) (cs : List Bool) : (emitsCode b cs).length = cs.length := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => simp [emitsCode, ih]

/-- A loop emitting `pat`, `N` times, where `N` is the value of `bound`. -/
def runCode (b u : ℕ) (bound : Expr) (pat : List Bool) : List Instr :=
  forCode b u bound (b + 3) (b + 4 + pat.length) ++ emitsCode (b + 3) pat ++ [jmp (b + 2)]

variable {P : CounterProgram} {w : List Bool} {B : ℕ}

theorem reachesOut_emits : ∀ (cs : List Bool) {b : ℕ} (_ : P.CodeAt b (emitsCode b cs))
    (regs : List ℕ) (_ : ∀ r ∈ regs, r ≤ B),
    P.ReachesOut w (P.Active B) (b, regs) (b + cs.length, regs) cs
  | [], b, _, regs, _ => by simpa using ReachesOut.refl _
  | c :: cs, b, hP, regs, hB => by
    rw [emitsCode, codeAt_cons] at hP
    have := reachesOut_emits cs hP.2 regs hB
    refine ReachesOut.emit hP.1 hB ?_
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem reachesOut_jmp {b l : ℕ} (hP : P.instr b = jmp l) {regs : List ℕ}
    (hB : ∀ r ∈ regs, r ≤ B) : P.ReachesOut w (P.Active B) (b, regs) (l, regs) [] :=
  ReachesOut.lt hP hB (by simpa using ReachesOut.refl _)

theorem reachesOut_run {b u : ℕ} {bound : Expr} {pat : List Bool}
    (hP : P.CodeAt b (runCode b u bound pat)) (regs : List ℕ) (N : ℕ)
    (hN : ∀ k, bound.eval (regs.set u k) = N) (hu : u < regs.length)
    (hB : ∀ r ∈ regs, r ≤ B) (hNB : N ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (b + 4 + pat.length, regs.set u N)
      (List.replicate N pat).flatten := by
  simp only [runCode, codeAt_append] at hP
  obtain ⟨⟨hfor, hem⟩, hj⟩ := hP
  simp only [forCode, List.length_cons, List.length_nil, length_emitsCode] at hem hj
  have hjmp : P.instr (b + 3 + pat.length) = jmp (b + 2) := by
    have := hj 0 (by simp)
    simp only [List.length_append, length_emitsCode, forCode, List.length_cons, List.length_nil,
      Nat.add_zero, List.getElem_cons_zero] at this
    rw [show b + 3 + pat.length = b + (0 + 1 + 1 + 1 + pat.length) by omega]; exact this
  have hset : ∀ k, ∀ r ∈ regs.set u k, r ≤ max B k := by
    intro k r hr
    rcases List.mem_or_eq_of_mem_set hr with h | h
    · exact le_max_of_le_left (hB r h)
    · rw [h]; exact le_max_right _ _
  obtain ⟨regs', hr, hinv⟩ := reachesOut_forCode (P := P) (w := w) (B := B) hfor
    (fun k r => r = regs.set u k ∧ k ≤ N) (fun _ => pat) hNB
    (fun k r h => by
      obtain ⟨rfl, hk⟩ := h
      refine ⟨by simp [hu], hN k, by simp [hu], fun r hr => ?_⟩
      have := hset k r hr; omega)
    (fun k hk r h => by
      obtain ⟨rfl, -⟩ := h
      have hb : ∀ r ∈ regs.set u k, r ≤ B := fun r hr => by have := hset k r hr; omega
      refine ⟨regs.set u k, ?_, by simp [hu], hb, by simp, by omega⟩
      have h1 := reachesOut_emits (w := w) (B := B) pat hem (regs.set u k) hb
      exact (h1.trans (reachesOut_jmp hjmp hb)).of_eq (by simp))
    regs hB ⟨rfl, Nat.zero_le _⟩
  obtain ⟨rfl, -⟩ := hinv
  refine hr.of_eq ?_
  exact flatMap_range_const pat N

/-! ### The reduced instance -/

theorem bits_pow_sub_one (k : ℕ) : (2 ^ k - 1).bits = List.replicate k true := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 2 ^ (k + 1) - 1 = Nat.bit true (2 ^ k - 1) := by
      simp [Nat.bit, pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    rw [this, Nat.bits_append_bit _ _ (by simp), ih, List.replicate_succ]

/-- Node identifiers. -/
def nid (a : ℕ) : ℕ := 2 ^ (a + 1) - 1

/-- Edge identifiers. -/
def eid (n a b : ℕ) : ℕ := 2 ^ (a * n + b + 1) - 1

/-- The adjacency matrix on natural numbers. -/
def adjN (I : STCONInstance) (a b : ℕ) : Bool :=
  if h : a < I.n ∧ b < I.n then I.adj ⟨a, h.1⟩ ⟨b, h.2⟩ else false

/-- The nodes of the reduced graph. -/
def nodesOf (I : STCONInstance) : List ℕ := (List.range I.n).map nid

/-- The edges of the reduced graph. -/
def edgesOf (I : STCONInstance) : List (ℕ × ℕ × ℕ) :=
  (List.range I.n).flatMap fun a => (List.range I.n).flatMap fun b =>
    if adjN I a b then [(eid I.n a b, nid a, nid b)] else []

/-- The candidate tuple. -/
def tupOf (I : STCONInstance) : List Problem.Value := [.node (nid I.s), .node (nid I.t)]

/-! ### The writer of the nodes -/

/-- The writer of the nodes. -/
def progN : CounterProgram where
  code := List.flatten [STCONInstance.headerCode 0, forCode 6 3 (reg 0) 9 17,
    runCode 9 4 (add (reg 3) (const 1)) [true, true], emitsCode 15 [false], [jmp 8],
    [Instr.halt ([] : List Bool)]
    ]
  registers := 5

theorem frame_replicate_true (k : ℕ) :
    frame (List.replicate k true) = (List.replicate k [true, true]).flatten ++ [false] := by
  simp [frame, flatMap_replicate]

theorem progN_run (I : STCONInstance) :
    ∃ regs, progN.ReachesOut I.encode (progN.Active ((I.encode.length + 1) ^ 1)) progN.init
      (17, regs) (encList encNat (nodesOf I)) ∧
      ∀ r ∈ regs, r ≤ (I.encode.length + 1) ^ 1 := by
  set B := (I.encode.length + 1) ^ 1
  have hn : I.n + 1 ≤ B := by have := I.n_le_length_encode; simp only [B, pow_one]; omega
  have hs := I.s.isLt
  have ht := I.t.isLt
  have bnd : ∀ {a j : ℕ}, a ≤ I.n → j ≤ I.n + 1 → ∀ r ∈ [I.n, (I.s : ℕ), (I.t : ℕ), a, j], r ≤ B := by
    intro a j ha hj r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hhead := STCONInstance.reachesOut_headerCode I (P := progN) (b := 0) (B := B)
    (codeAt_of_prefix ⟨_, rfl⟩) (rest := [0, 0]) (by omega) (by simp)
  obtain ⟨regs, hloop, hinv⟩ := reachesOut_forCode (P := progN) (w := I.encode) (B := B)
    (b := 6) (u := 3) (bound := reg 0) (body := 9) (exit := 17) (N := I.n)
    (codeAt_of_prefix ⟨_, rfl⟩)
    (fun a r => ∃ j, r = [I.n, I.s, I.t, a, j] ∧ a ≤ I.n ∧ j ≤ I.n + 1)
    (fun a => (List.replicate (a + 1) [true, true]).flatten ++ [false]) (by omega)
    (fun a r h => by
      obtain ⟨j, rfl, ha, hj⟩ := h
      exact ⟨rfl, rfl, by simp, bnd ha hj⟩)
    (fun a ha r h => by
      obtain ⟨j, rfl, -, hj⟩ := h
      refine ⟨[I.n, I.s, I.t, a, a + 1], ?_, rfl, bnd ha.le (by omega), ⟨a + 1, rfl, by omega,
        by omega⟩⟩
      have h1 := reachesOut_run (P := progN) (w := I.encode) (B := B) (b := 9) (u := 4)
        (bound := add (reg 3) (const 1)) (pat := [true, true]) (codeAt_of_prefix ⟨_, rfl⟩)
        [I.n, I.s, I.t, a, j] (a + 1) (fun k => by simp) (by simp) (bnd ha.le hj) (by omega)
      have h2 := reachesOut_emits (P := progN) (w := I.encode) (B := B) [false] (b := 15)
        (codeAt_of_prefix ⟨_, rfl⟩) [I.n, I.s, I.t, a, a + 1] (bnd ha.le (by omega))
      have h3 := reachesOut_jmp (P := progN) (w := I.encode) (B := B) (b := 16) (l := 8)
        (regs := [I.n, I.s, I.t, a, a + 1]) rfl (bnd ha.le (by omega))
      exact ((h1.trans h2).trans h3).of_eq (by simp))
    [I.n, I.s, I.t, 0, 0] (bnd (by omega) (by omega)) ⟨0, rfl, by omega, by omega⟩
  obtain ⟨j, rfl, -, hj⟩ := hinv
  refine ⟨[I.n, I.s, I.t, I.n, j], ?_, bnd le_rfl hj⟩
  refine (hhead.trans hloop).of_eq ?_
  change _ = List.flatMap (frame ∘ ⇑encNat) (List.map nid (List.range I.n))
  simp only [List.nil_append, List.flatMap_map, Function.comp_apply, encNat_apply, nid,
    bits_pow_sub_one, frame_replicate_true]

theorem computableInLogSpace_nodesOf :
    ComputableInLogSpace nodesOf encSTCON (encList encNat) := by
  refine progN.computableInLogSpace_of_reachesOut 1 fun I => ?_
  obtain ⟨regs, h, hregs⟩ := progN_run I
  exact ⟨(17, regs), _, [], h, rfl, by simp, hregs⟩

/-! ### The writer of the edges -/

/-- The position of the matrix entry `(reg 3, reg 4)`. -/
def posE : Expr :=
  add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (add (mul (reg 3) (reg 0)) (reg 4))

/-- The writer of the edges. -/
def progE : CounterProgram where
  code := List.flatten [STCONInstance.headerCode 0, forCode 6 3 (reg 0) 9 42,
    forCode 9 4 (reg 0) 12 41, [read posE 13 40 40],
    runCode 13 5 (add (add (mul (reg 3) (reg 0)) (reg 4)) (const 1)) [true, true, true, true],
    emitsCode 21 [true, false], runCode 23 5 (add (reg 3) (const 1)) [true, true, true, true],
    emitsCode 31 [true, false], runCode 33 5 (add (reg 4) (const 1)) [true, true],
    emitsCode 39 [false], [jmp 11, jmp 8], [Instr.halt ([] : List Bool)]
    ]
  registers := 6

/-- The encoding of an edge entry. -/
def edgeBits (p q r : ℕ) : List Bool :=
  (List.replicate p [true, true, true, true]).flatten ++ [true, false] ++
    (List.replicate q [true, true, true, true]).flatten ++ [true, false] ++
    (List.replicate r [true, true]).flatten ++ [false]

theorem dbl_replicate (p : ℕ) :
    ((List.replicate p [true, true]).flatten).flatMap (fun b => [true, b]) =
      (List.replicate p [true, true, true, true]).flatten := by
  induction p with
  | zero => rfl
  | succ p ih => simp [List.replicate_succ, ih]

theorem frame_edge (p q r : ℕ) :
    frame (frame (List.replicate p true) ++ frame (List.replicate q true) ++
      List.replicate r true) = edgeBits p q r := by
  simp [edgeBits, frame, flatMap_replicate, List.flatMap_append, dbl_replicate]

theorem encList_edgesOf (I : STCONInstance) :
    encList Spec.encEdge (edgesOf I) = (List.range I.n).flatMap fun a =>
      (List.range I.n).flatMap fun b =>
        if adjN I a b then edgeBits (a * I.n + b + 1) (a + 1) (b + 1) else [] := by
  change List.flatMap (frame ∘ ⇑Spec.encEdge) (edgesOf I) = _
  simp only [edgesOf, List.flatMap_assoc]
  refine List.flatMap_congr fun a _ => List.flatMap_congr fun b _ => ?_
  split
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Function.comp_apply]
    rw [← frame_edge]
    simp only [Spec.encEdge, encPair, Function.Embedding.coeFn_mk, encNat_apply, eid, nid,
      bits_pow_sub_one, List.append_assoc]
  · rfl

theorem progE_run (I : STCONInstance) :
    ∃ regs, progE.ReachesOut I.encode (progE.Active ((I.encode.length + 1) ^ 1)) progE.init
      (42, regs) (encList Spec.encEdge (edgesOf I)) ∧
      ∀ r ∈ regs, r ≤ (I.encode.length + 1) ^ 1 := by
  set B := (I.encode.length + 1) ^ 1
  have hlen := I.length_encode
  have hB : I.n * I.n + I.n + 1 ≤ B := by simp only [B, pow_one]; omega
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hsq : ∀ {a b : ℕ}, a < I.n → b < I.n → a * I.n + b + 1 ≤ I.n * I.n := by
    intro a b ha hb
    have : a * I.n + I.n ≤ I.n * I.n := by
      have := Nat.mul_le_mul_right I.n (show a + 1 ≤ I.n by omega); rw [Nat.add_mul] at this
      simpa using this
    omega
  have bnd : ∀ {a b j : ℕ}, a ≤ I.n → b ≤ I.n → j ≤ I.n * I.n + I.n →
      ∀ r ∈ [I.n, (I.s : ℕ), (I.t : ℕ), a, b, j], r ≤ B := by
    intro a b j ha hb hj r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have : a ≤ I.n * I.n + I.n := by nlinarith
    omega
  have hhead := STCONInstance.reachesOut_headerCode I (P := progE) (b := 0) (B := B)
    (codeAt_of_prefix ⟨_, rfl⟩) (rest := [0, 0, 0]) (by omega) (by simp)
  -- the inner loop for a row `a`
  have inner : ∀ a < I.n, ∀ b₀ j, b₀ ≤ I.n → j ≤ I.n * I.n + I.n → ∃ regs,
      progE.ReachesOut I.encode (progE.Active B) (9, [I.n, I.s, I.t, a, b₀, j]) (8, regs)
        ((List.range I.n).flatMap fun b =>
          if adjN I a b then edgeBits (a * I.n + b + 1) (a + 1) (b + 1) else []) ∧
      regs.getD 3 0 = a ∧ (∀ r ∈ regs, r ≤ B) ∧
        (∃ j, regs.set 3 (a + 1) = [I.n, I.s, I.t, a + 1, I.n, j] ∧ j ≤ I.n * I.n + I.n) := by
    intro a ha b₀ j hb₀ hj
    obtain ⟨regs, hloop, hinv⟩ := reachesOut_forCode (P := progE) (w := I.encode) (B := B)
      (b := 9) (u := 4) (bound := reg 0) (body := 12) (exit := 41) (N := I.n)
      (codeAt_of_prefix ⟨_, rfl⟩)
      (fun b r => ∃ j, r = [I.n, I.s, I.t, a, b, j] ∧ b ≤ I.n ∧ j ≤ I.n * I.n + I.n)
      (fun b => if adjN I a b then edgeBits (a * I.n + b + 1) (a + 1) (b + 1) else [])
      (by omega)
      (fun b r h => by
        obtain ⟨j, rfl, hb, hj⟩ := h
        exact ⟨rfl, rfl, by simp, bnd ha.le hb hj⟩)
      (fun b hb r h => by
        obtain ⟨j, rfl, -, hj⟩ := h
        have hread : I.encode[posE.eval [I.n, I.s, I.t, a, b, j]]? = some (adjN I a b) := by
          simp only [posE, eval_add, eval_reg, eval_mul, eval_const, List.getD_cons_zero,
            List.getD_cons_succ]
          rw [I.getElem?_encode_matrix ha hb]
          simp [adjN, ha, hb]
        by_cases hadj : adjN I a b
        · let regs₁ := [I.n, (I.s : ℕ), (I.t : ℕ), a, b, a * I.n + b + 1]
          let regs₂ := [I.n, (I.s : ℕ), (I.t : ℕ), a, b, a + 1]
          let regs₃ := [I.n, (I.s : ℕ), (I.t : ℕ), a, b, b + 1]
          have hsq' := hsq ha hb
          have b1 : ∀ r ∈ regs₁, r ≤ B := bnd ha.le hb.le (by omega)
          have b2 : ∀ r ∈ regs₂, r ≤ B := bnd ha.le hb.le (by nlinarith)
          have b3 : ∀ r ∈ regs₃, r ≤ B := bnd ha.le hb.le (by nlinarith)
          refine ⟨regs₃, ?_, rfl, b3, ⟨b + 1, rfl, by omega, by nlinarith⟩⟩
          have h0 : progE.ReachesOut I.encode (progE.Active B) (12, [I.n, I.s, I.t, a, b, j])
              (13, [I.n, I.s, I.t, a, b, j]) [] := by
            refine ReachesOut.read (show progE.instr 12 = _ from rfl) (bnd ha.le hb.le hj) ?_
            rw [hread, hadj]; exact ReachesOut.refl _
          have h1 := reachesOut_run (P := progE) (w := I.encode) (B := B) (b := 13) (u := 5)
            (bound := add (add (mul (reg 3) (reg 0)) (reg 4)) (const 1))
            (pat := [true, true, true, true]) (codeAt_of_prefix ⟨_, rfl⟩)
            [I.n, I.s, I.t, a, b, j] (a * I.n + b + 1)
            (fun k => by simp [Nat.mul_comm]) (by simp) (bnd ha.le hb.le hj) (by omega)
          have h2 := reachesOut_emits (P := progE) (w := I.encode) (B := B) [true, false] (b := 21)
            (codeAt_of_prefix ⟨_, rfl⟩) regs₁ b1
          have h3 := reachesOut_run (P := progE) (w := I.encode) (B := B) (b := 23) (u := 5)
            (bound := add (reg 3) (const 1)) (pat := [true, true, true, true])
            (codeAt_of_prefix ⟨_, rfl⟩) regs₁ (a + 1) (fun k => by simp [regs₁]) (by simp [regs₁])
            b1 (by omega)
          have h4 := reachesOut_emits (P := progE) (w := I.encode) (B := B) [true, false] (b := 31)
            (codeAt_of_prefix ⟨_, rfl⟩) regs₂ b2
          have h5 := reachesOut_run (P := progE) (w := I.encode) (B := B) (b := 33) (u := 5)
            (bound := add (reg 4) (const 1)) (pat := [true, true])
            (codeAt_of_prefix ⟨_, rfl⟩) regs₂ (b + 1) (fun k => by simp [regs₂]) (by simp [regs₂])
            b2 (by omega)
          have h6 := reachesOut_emits (P := progE) (w := I.encode) (B := B) [false] (b := 39)
            (codeAt_of_prefix ⟨_, rfl⟩) regs₃ b3
          have h7 := reachesOut_jmp (P := progE) (w := I.encode) (B := B) (b := 40) (l := 11)
            (regs := regs₃) rfl b3
          refine ((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6 |>.trans
            h7).of_eq ?_
          simp [hadj, edgeBits]
        · refine ⟨[I.n, I.s, I.t, a, b, j], ?_, rfl, bnd ha.le hb.le hj, ⟨j, rfl, by omega, hj⟩⟩
          refine ReachesOut.read (show progE.instr 12 = _ from rfl) (bnd ha.le hb.le hj) ?_
          rw [hread]
          have : adjN I a b = false := by simpa using hadj
          rw [this]
          simp only [readLabel, this, Bool.false_eq_true, ↓reduceIte]
          exact reachesOut_jmp (P := progE) (b := 40) (l := 11) rfl (bnd ha.le hb.le hj))
      [I.n, I.s, I.t, a, b₀, j] (bnd ha.le hb₀ hj) ⟨j, rfl, by omega, hj⟩
    obtain ⟨j', rfl, -, hj'⟩ := hinv
    refine ⟨[I.n, I.s, I.t, a, I.n, j'], ?_, rfl, bnd ha.le le_rfl hj', ⟨j', rfl, hj'⟩⟩
    exact hloop.trans (reachesOut_jmp (P := progE) (b := 41) (l := 8) rfl (bnd ha.le le_rfl hj'))
      |>.of_eq (by simp)
  obtain ⟨regs, hloop, hinv⟩ := reachesOut_forCode (P := progE) (w := I.encode) (B := B)
    (b := 6) (u := 3) (bound := reg 0) (body := 9) (exit := 42) (N := I.n)
    (codeAt_of_prefix ⟨_, rfl⟩)
    (fun a r => ∃ b j, r = [I.n, I.s, I.t, a, b, j] ∧ a ≤ I.n ∧ b ≤ I.n ∧
      j ≤ I.n * I.n + I.n)
    (fun a => (List.range I.n).flatMap fun b =>
          if adjN I a b then edgeBits (a * I.n + b + 1) (a + 1) (b + 1) else []) (by omega)
    (fun a r h => by
      obtain ⟨b, j, rfl, ha, hb, hj⟩ := h
      exact ⟨rfl, rfl, by simp, bnd ha hb hj⟩)
    (fun a ha r h => by
      obtain ⟨b, j, rfl, -, hb, hj⟩ := h
      obtain ⟨regs, hr, h3, hbd, j', hset, hj'⟩ := inner a ha b j hb hj
      exact ⟨regs, hr, h3, hbd, ⟨I.n, j', hset, by omega, le_rfl, hj'⟩⟩)
    [I.n, I.s, I.t, 0, 0, 0] (bnd (by omega) (by omega) (by omega))
    ⟨0, 0, rfl, by omega, by omega, by omega⟩
  obtain ⟨b, j, rfl, -, hb, hj⟩ := hinv
  refine ⟨[I.n, I.s, I.t, I.n, b, j], ?_, bnd le_rfl hb hj⟩
  refine (hhead.trans hloop).of_eq ?_
  rw [encList_edgesOf]; simp

theorem computableInLogSpace_edgesOf :
    ComputableInLogSpace edgesOf encSTCON (encList Spec.encEdge) := by
  refine progE.computableInLogSpace_of_reachesOut 1 fun I => ?_
  obtain ⟨regs, h, hregs⟩ := progE_run I
  exact ⟨(42, regs), _, [], h, rfl, by simp, hregs⟩

/-! ### The writer of the tuple -/

/-- The writer of the candidate tuple. -/
def progT : CounterProgram where
  code := List.flatten [STCONInstance.headerCode 0, emitsCode 6 [true, false],
    runCode 8 3 (add (reg 1) (const 1)) [true, true], emitsCode 14 [false, true, false],
    runCode 17 3 (add (reg 2) (const 1)) [true, true], emitsCode 23 [false],
    [Instr.halt ([] : List Bool)]
    ]
  registers := 4

theorem progT_run (I : STCONInstance) :
    ∃ regs, progT.ReachesOut I.encode (progT.Active ((I.encode.length + 1) ^ 1)) progT.init
      (24, regs) (encList Spec.encValue (tupOf I)) ∧
      ∀ r ∈ regs, r ≤ (I.encode.length + 1) ^ 1 := by
  set B := (I.encode.length + 1) ^ 1
  have hn : I.n + 1 ≤ B := by have := I.n_le_length_encode; simp only [B, pow_one]; omega
  have hs := I.s.isLt
  have ht := I.t.isLt
  have bnd : ∀ {j : ℕ}, j ≤ I.n → ∀ r ∈ [I.n, (I.s : ℕ), (I.t : ℕ), j], r ≤ B := by
    intro j hj r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hhead := STCONInstance.reachesOut_headerCode I (P := progT) (b := 0) (B := B)
    (codeAt_of_prefix ⟨_, rfl⟩) (rest := [0]) (by omega) (by simp)
  have h1 := reachesOut_emits (P := progT) (w := I.encode) (B := B) [true, false] (b := 6)
    (codeAt_of_prefix ⟨_, rfl⟩) [I.n, I.s, I.t, 0] (bnd (by omega))
  have h2 := reachesOut_run (P := progT) (w := I.encode) (B := B) (b := 8) (u := 3)
    (bound := add (reg 1) (const 1)) (pat := [true, true]) (codeAt_of_prefix ⟨_, rfl⟩)
    [I.n, I.s, I.t, 0] (I.s + 1) (fun k => by simp) (by simp) (bnd (by omega)) (by omega)
  have h3 := reachesOut_emits (P := progT) (w := I.encode) (B := B) [false, true, false]
    (b := 14) (codeAt_of_prefix ⟨_, rfl⟩) [I.n, I.s, I.t, I.s + 1] (bnd (by omega))
  have h4 := reachesOut_run (P := progT) (w := I.encode) (B := B) (b := 17) (u := 3)
    (bound := add (reg 2) (const 1)) (pat := [true, true]) (codeAt_of_prefix ⟨_, rfl⟩)
    [I.n, I.s, I.t, I.s + 1] (I.t + 1) (fun k => by simp) (by simp) (bnd (by omega)) (by omega)
  have h5 := reachesOut_emits (P := progT) (w := I.encode) (B := B) [false]
    (b := 23) (codeAt_of_prefix ⟨_, rfl⟩) [I.n, I.s, I.t, I.t + 1] (bnd (by omega))
  refine ⟨[I.n, I.s, I.t, I.t + 1], ?_, bnd (by omega)⟩
  refine (((((hhead.trans h1).trans h2).trans h3).trans h4).trans h5).of_eq ?_
  change _ = List.flatMap (frame ∘ ⇑Spec.encValue) (tupOf I)
  simp [tupOf, Spec.encValue_node, nid, bits_pow_sub_one, frame, flatMap_replicate]

theorem computableInLogSpace_tupOf :
    ComputableInLogSpace tupOf encSTCON (encList Spec.encValue) := by
  refine progT.computableInLogSpace_of_reachesOut 1 fun I => ?_
  obtain ⟨regs, h, hregs⟩ := progT_run I
  exact ⟨(24, regs), _, [], h, rfl, by simp, hregs⟩

/-! ### The reduced instance -/

/-- **The instance of the evaluation problem** built from a reachability instance. -/
def redInst (I : STCONInstance) : Problem.Instance :=
  ⟨⟨nodesOf I, edgesOf I, [], []⟩, tupOf I⟩

theorem computableInLogSpace_redInst : ComputableInLogSpace redInst encSTCON Spec.enc := by
  have hG : ComputableInLogSpace (fun I => (nodesOf I, edgesOf I,
      ([] : List (Problem.Obj × ℕ × ℕ)), ([] : List (Problem.Obj × ℕ)))) encSTCON
      (encPair (encList encNat) (encPair (encList Spec.encEdge)
        (encPair (encList Spec.encProp) (encList Spec.encLabel)))) :=
    ComputableInLogSpace.pair computableInLogSpace_nodesOf
      (ComputableInLogSpace.pair computableInLogSpace_edgesOf
        (ComputableInLogSpace.pair (ComputableInLogSpace.const _)
          (ComputableInLogSpace.const _)))
  have hP := ComputableInLogSpace.pair hG computableInLogSpace_tupOf
  have hconv : ComputableInLogSpace
      (fun p : (List ℕ × List (ℕ × ℕ × ℕ) × List (Problem.Obj × ℕ × ℕ) ×
        List (Problem.Obj × ℕ)) × List Problem.Value =>
        (⟨⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2⟩, p.2⟩ : Problem.Instance))
      (encPair (encPair (encList encNat) (encPair (encList Spec.encEdge)
        (encPair (encList Spec.encProp) (encList Spec.encLabel)))) (encList Spec.encValue))
      Spec.enc :=
    ComputableInLogSpace.of_eq (fun p => by rcases p with ⟨⟨a, b, c, d⟩, t⟩; rfl)
  exact (hconv.comp hP).congr_fun (fun I => rfl)

end Proof
