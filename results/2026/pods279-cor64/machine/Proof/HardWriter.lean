import CslibFrontier.Computability.Complexity.Problems.STCON.Header

/-!
# A logspace writer for the hardness reduction

The writer reads a directed connectivity instance and writes, as unary runs, the encoding of the
database of its arcs and loops, followed by the candidate tuple.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open Turing Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr
open Cslib.Complexity

namespace PGQ.Hard

/-- A loop at `b` emitting `true` as many times as `e` says, with counter register `5`. -/
def onesCode (b : ℕ) (e : Expr) : List Instr := forCode b 5 e (b + 3) (b + 4) ++ [emit true (b + 2)]

/-- The test `r = c` on the registers `3` and `4`. -/
def eqT : Expr := sub (const 1) (add (sub (reg 3) (reg 4)) (sub (reg 4) (reg 3)))

/-- The position of the matrix entry `(r, c)` in the encoding. -/
def posE : Expr :=
  add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (add (mul (reg 3) (reg 0)) (reg 4))

/-- The writer. -/
def writer : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    forCode 6 3 (reg 0) 9 29,
    forCode 9 4 (reg 0) 12 8,
    [lt (const 0) eqT 14 13, read posE 14 11 11],
    onesCode 14 (add (mul (const 16) (reg 3)) (const 7)), [emit false 19],
    onesCode 19 (add (mul (const 16) (reg 4)) (const 7)), [emit false 24],
    onesCode 24 (const 3), [emit false 11],
    [emit true 30, emit false 31, emit false 32],
    onesCode 32 (mul (const 2) (reg 1)), [emit false 37],
    onesCode 37 (mul (const 2) (reg 1)), [emit false 42],
    onesCode 42 (mul (const 2) (reg 2)), [emit false 47],
    onesCode 47 (mul (const 2) (reg 2)), [emit false 52],
    [halt []]]
  registers := 6

local notation "Wr" => writer

variable {w : List Bool} {B : ℕ}

theorem reachesOut_ones {b : ℕ} {e : Expr} (hc : writer.CodeAt b (onesCode b e))
    {n s t r c u M : ℕ} (he : ∀ k, e.eval [n, s, t, r, c, k] = M)
    (hB : ∀ x ∈ [n, s, t, r, c], x ≤ B) (hu : u ≤ B) (hMB : M ≤ B) :
    writer.ReachesOut w (writer.Active B) (b, [n, s, t, r, c, u]) (b + 4, [n, s, t, r, c, M])
      (List.replicate M true) := by
  rw [onesCode, codeAt_append] at hc
  obtain ⟨hc₁, hc₂⟩ := hc
  have hemit : writer.instr (b + 3) = emit true (b + 2) := by
    have := hc₂ 0 (by simp); simpa [forCode] using this
  have hbd : ∀ k ≤ B, ∀ x ∈ [n, s, t, r, c, k], x ≤ B := by
    intro k hk x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hk | exact hB _ (by simp)
  obtain ⟨regs', hr, hinv⟩ := reachesOut_forCode (w := w) (B := B) (N := M) (o := fun _ => [true])
    hc₁ (fun k regs => regs = [n, s, t, r, c, k] ∧ k ≤ M) hMB
    (by
      rintro k regs ⟨rfl, hk⟩
      exact ⟨rfl, he k, by simp, hbd k (hk.trans hMB)⟩)
    (by
      rintro k hk regs ⟨rfl, -⟩
      exact ⟨_, ReachesOut.emit hemit (hbd k (by omega)) (ReachesOut.refl _), rfl,
        hbd k (by omega), by simp, by omega⟩)
    [n, s, t, r, c, u] (hbd u hu) ⟨by simp, by omega⟩
  obtain ⟨rfl, -⟩ := hinv
  simpa only [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_singleton] using hr

/-- The block written for an arc or loop `(r, c)`. -/
def blockE (r c : ℕ) : List Bool :=
  List.replicate (16 * r + 7) true ++ false :: (List.replicate (16 * c + 7) true ++ false ::
    (List.replicate 3 true ++ [false]))

/-- The arcs of the instance, with a loop at every vertex. -/
def edgeB (I : STCONInstance) (r c : ℕ) : Bool :=
  (if h : r < I.n ∧ c < I.n then I.adj ⟨r, h.1⟩ ⟨c, h.2⟩ else false) || decide (r = c)

/-- The bits the writer emits. -/
def outBits (I : STCONInstance) : List Bool :=
  ((List.range I.n).flatMap fun r => (List.range I.n).flatMap fun c =>
      if edgeB I r c then blockE r c else []) ++
    true :: false :: false :: (List.replicate (2 * I.s) true ++ false ::
      (List.replicate (2 * I.s) true ++ false :: (List.replicate (2 * I.t) true ++ false ::
        (List.replicate (2 * I.t) true ++ [false]))))

theorem eval_eqT (n s t r c u : ℕ) : eqT.eval [n, s, t, r, c, u] = if r = c then 1 else 0 := by
  simp only [eqT, eval_sub, eval_const, eval_add, eval_reg]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> omega

theorem eval_posE (n s t r c u : ℕ) :
    posE.eval [n, s, t, r, c, u] = n + s + t + 3 + (r * n + c) := by
  simp [posE]

/-- The block of an arc or loop. -/
theorem reachesOut_block (I : STCONInstance) {r c u : ℕ} (hr : r < I.n) (hc : c < I.n)
    (hB : ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c], x ≤ B) (hu : u ≤ B) (h16 : 16 * I.n + 7 ≤ B) :
    writer.ReachesOut I.encode (writer.Active B) (14, [I.n, I.s, I.t, r, c, u])
      (11, [I.n, I.s, I.t, r, c, 3]) (blockE r c) := by
  have hbd : ∀ k ≤ B, ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, k], x ≤ B := by
    intro k hk x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hk | exact hB _ (by simp)
  have h1 := reachesOut_ones (w := I.encode) (b := 14) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 16 * r + 7) (fun k => by simp) hB hu (by omega)
  have h2 := reachesOut_ones (w := I.encode) (b := 19) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 16 * c + 7) (fun k => by simp) hB (by omega : 16 * r + 7 ≤ B) (by omega)
  have h3 := reachesOut_ones (w := I.encode) (b := 24) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 3) (fun k => by simp) hB (by omega : 16 * c + 7 ≤ B) (by omega)
  have := h1.trans (ReachesOut.emit (show writer.instr 18 = _ from rfl) (hbd _ (by omega))
    (h2.trans (ReachesOut.emit (show writer.instr 23 = _ from rfl) (hbd _ (by omega))
    (h3.trans (ReachesOut.emit (show writer.instr 28 = _ from rfl) (hbd _ (by omega))
      (ReachesOut.refl _))))))
  exact this.of_eq (by simp [blockE])

/-- The entry `(r, c)`. -/
theorem reachesOut_entry (I : STCONInstance) {r c u : ℕ} (hr : r < I.n) (hc : c < I.n)
    (hB : ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c], x ≤ B) (hu : u ≤ B) (h16 : 16 * I.n + 7 ≤ B) :
    ∃ u', u' ≤ B ∧ writer.ReachesOut I.encode (writer.Active B) (12, [I.n, I.s, I.t, r, c, u])
      (11, [I.n, I.s, I.t, r, c, u']) (if edgeB I r c then blockE r c else []) := by
  have hbd : ∀ k ≤ B, ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, k], x ≤ B := by
    intro k hk x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hk | exact hB _ (by simp)
  have hblock := reachesOut_block (B := B) I hr hc hB hu h16
  by_cases hrc : r = c
  · refine ⟨3, by omega, ReachesOut.lt (show writer.instr 12 = _ from rfl) (hbd u hu) ?_⟩
    rw [eval_eqT, if_pos hrc, eval_const, if_pos (by omega)]
    have : edgeB I r c = true := by simp [edgeB, hrc]
    rw [this, if_pos rfl]; exact hblock
  · have hm := I.getElem?_encode_matrix hr hc
    refine ?_
    by_cases ha : I.adj ⟨r, hr⟩ ⟨c, hc⟩ = true
    · refine ⟨3, by omega, ReachesOut.lt (show writer.instr 12 = _ from rfl) (hbd u hu) ?_⟩
      rw [eval_eqT, if_neg hrc, eval_const, if_neg (by omega)]
      refine ReachesOut.read (show writer.instr 13 = _ from rfl) (hbd u hu) ?_
      rw [eval_posE, hm, ha]
      have : edgeB I r c = true := by simp [edgeB, hr, hc, ha]
      rw [this, if_pos rfl]; exact hblock
    · refine ⟨u, hu, ReachesOut.lt (show writer.instr 12 = _ from rfl) (hbd u hu) ?_⟩
      rw [eval_eqT, if_neg hrc, eval_const, if_neg (by omega)]
      refine ReachesOut.read (show writer.instr 13 = _ from rfl) (hbd u hu) ?_
      rw [eval_posE, hm]
      simp only [Bool.not_eq_true] at ha
      rw [ha]
      have : edgeB I r c = false := by simp [edgeB, hr, hc, ha, hrc]
      rw [this]
      exact ReachesOut.refl _

/-- The row `r`. -/
theorem reachesOut_row (I : STCONInstance) {r c u : ℕ} (hr : r < I.n) (hc : c ≤ I.n)
    (hn : I.n ≤ B) (hu : u ≤ B) (h16 : 16 * I.n + 7 ≤ B) :
    ∃ c' u', c' ≤ I.n ∧ u' ≤ B ∧
      writer.ReachesOut I.encode (writer.Active B) (9, [I.n, I.s, I.t, r, c, u])
        (8, [I.n, I.s, I.t, r, c', u'])
        ((List.range I.n).flatMap fun c => if edgeB I r c then blockE r c else []) := by
  have hreg : ∀ {c u : ℕ}, c ≤ I.n → u ≤ B → ∀ z ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, u], z ≤ B := by
    intro c u hc hu z hz
    have := I.s.isLt; have := I.t.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  obtain ⟨regs', hreach, u', rfl, hc', hu'⟩ := reachesOut_forCode (w := I.encode) (B := B)
    (N := I.n) (o := fun c => if edgeB I r c then blockE r c else [])
    (codeAt_of_prefix (P := writer) (b := 9) ⟨_, rfl⟩)
    (fun c regs => ∃ u, regs = [I.n, I.s, I.t, r, c, u] ∧ c ≤ I.n ∧ u ≤ B) hn
    (by
      rintro k regs ⟨u, rfl, hk, hu⟩
      exact ⟨rfl, rfl, by simp, hreg hk hu⟩)
    (by
      rintro k hk regs ⟨u, rfl, -, hu⟩
      obtain ⟨u', hu', he⟩ := reachesOut_entry (B := B) I hr hk
        (fun z hz => hreg hk.le hu z (by simp only [List.mem_cons] at hz ⊢; tauto)) hu h16
      exact ⟨_, he, rfl, hreg hk.le hu', u', by simp, by omega, hu'⟩)
    [I.n, I.s, I.t, r, c, u] (hreg hc hu) ⟨u, by simp, by omega, hu⟩
  exact ⟨I.n, u', le_rfl, hu', hreach⟩

/-- All rows. -/
theorem reachesOut_rows (I : STCONInstance) {c u : ℕ} (hc : c ≤ I.n) (hn : I.n ≤ B)
    (hu : u ≤ B) (h16 : 16 * I.n + 7 ≤ B) :
    ∃ c' u', c' ≤ I.n ∧ u' ≤ B ∧
      writer.ReachesOut I.encode (writer.Active B) (6, [I.n, I.s, I.t, 0, c, u])
        (29, [I.n, I.s, I.t, I.n, c', u'])
        ((List.range I.n).flatMap fun r => (List.range I.n).flatMap fun c =>
          if edgeB I r c then blockE r c else []) := by
  have hreg : ∀ {r c u : ℕ}, r ≤ I.n → c ≤ I.n → u ≤ B →
      ∀ z ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, u], z ≤ B := by
    intro r c u hr hc hu z hz
    have := I.s.isLt; have := I.t.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  obtain ⟨regs', hreach, c', u', rfl, -, hc', hu'⟩ := reachesOut_forCode (w := I.encode) (B := B)
    (N := I.n) (o := fun r => (List.range I.n).flatMap fun c =>
      if edgeB I r c then blockE r c else [])
    (codeAt_of_prefix (P := writer) (b := 6) ⟨_, rfl⟩)
    (fun r regs => ∃ c u, regs = [I.n, I.s, I.t, r, c, u] ∧ r ≤ I.n ∧ c ≤ I.n ∧ u ≤ B) hn
    (by
      rintro k regs ⟨c, u, rfl, hk, hc, hu⟩
      exact ⟨rfl, rfl, by simp, hreg hk hc hu⟩)
    (by
      rintro k hk regs ⟨c, u, rfl, -, hc, hu⟩
      obtain ⟨c', u', hc', hu', he⟩ := reachesOut_row (B := B) I hk hc hn hu h16
      exact ⟨_, he, rfl, hreg hk.le hc' hu', c', u', by simp, by omega, hc', hu'⟩)
    [I.n, I.s, I.t, 0, c, u] (hreg (Nat.zero_le _) hc hu) ⟨c, u, by simp, by omega, hc, hu⟩
  exact ⟨c', u', hc', hu', hreach⟩

/-- **The whole run of the writer.** -/
theorem reachesOut_writer (I : STCONInstance) (hn : I.n ≤ B) (h16 : 16 * I.n + 7 ≤ B) :
    ∃ regs, writer.ReachesOut I.encode (writer.Active B) writer.init (52, regs) (outBits I) ∧
      ∀ x ∈ regs, x ≤ B := by
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hheader := I.reachesOut_headerCode (P := writer) (b := 0) (codeAt_of_prefix ⟨_, rfl⟩) hn
    (rest := [0, 0, 0]) (by simp)
  obtain ⟨c', u', hc', hu', hrows⟩ := reachesOut_rows (B := B) I (c := 0) (u := 0) (by omega) hn
    (by omega) h16
  have hreg : ∀ {r c u : ℕ}, r ≤ I.n → c ≤ I.n → u ≤ B →
      ∀ z ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, u], z ≤ B := by
    intro r c u hr hc hu z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  have hB5 : ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), I.n, c'], x ≤ B := fun z hz =>
    hreg le_rfl hc' hu' z (by simp only [List.mem_cons] at hz ⊢; tauto)
  have h1 := reachesOut_ones (w := I.encode) (b := 32) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 2 * I.s) (fun k => by simp) hB5 hu' (by omega)
  have h2 := reachesOut_ones (w := I.encode) (b := 37) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 2 * I.s) (fun k => by simp) hB5 (by omega : 2 * (I.s : ℕ) ≤ B) (by omega)
  have h3 := reachesOut_ones (w := I.encode) (b := 42) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 2 * I.t) (fun k => by simp) hB5 (by omega : 2 * (I.s : ℕ) ≤ B) (by omega)
  have h4 := reachesOut_ones (w := I.encode) (b := 47) (codeAt_of_prefix ⟨_, rfl⟩)
    (M := 2 * I.t) (fun k => by simp) hB5 (by omega : 2 * (I.t : ℕ) ≤ B) (by omega)
  have hall := hheader.trans (hrows.trans
    (ReachesOut.emit (show writer.instr 29 = _ from rfl) (hreg le_rfl hc' hu')
    (ReachesOut.emit (show writer.instr 30 = _ from rfl) (hreg le_rfl hc' hu')
    (ReachesOut.emit (show writer.instr 31 = _ from rfl) (hreg le_rfl hc' hu')
    (h1.trans (ReachesOut.emit (show writer.instr 36 = _ from rfl) (hreg le_rfl hc' (by omega))
    (h2.trans (ReachesOut.emit (show writer.instr 41 = _ from rfl) (hreg le_rfl hc' (by omega))
    (h3.trans (ReachesOut.emit (show writer.instr 46 = _ from rfl) (hreg le_rfl hc' (by omega))
    (h4.trans (ReachesOut.emit (show writer.instr 51 = _ from rfl) (hreg le_rfl hc' (by omega))
      (ReachesOut.refl _)))))))))))))
  refine ⟨_, hall.of_eq (by simp [outBits]), hreg le_rfl hc' (by omega)⟩

end PGQ.Hard
