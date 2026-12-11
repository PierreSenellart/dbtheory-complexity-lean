import Problem

/-!
# Turing machines computing the value functions
-/

open Turing

namespace Problem

open Turing.TM2.Stmt

/-- The output word of the value `1`: sign `[]`, numerator `[true]`, denominator `[true]`. -/
def outOne : List (Option Bool) := [none, some true, none, some true, none]

/-- The output word of the value `0`: sign `[]`, numerator `[]`, denominator `[true]`. -/
def outZero : List (Option Bool) := [none, none, some true, none]

theorem outputItems_outOne : outputItems outOne = [[], [true], [true]] := by decide

theorem outputItems_outZero : outputItems outZero = [[], [], [true]] := by decide

theorem update_unit {α : Unit → Type} (f : ∀ k, α k) (a : α ()) :
    Function.update f () a = fun k => (by cases k; exact a) := by
  funext k; cases k; simp

/-- Push a word onto the stack, so that its first symbol ends on top. -/
def pushWord {Λ σ : Type} : List (Option Bool) → TM2.Stmt (fun _ : Unit => Option Bool) Λ σ →
    TM2.Stmt (fun _ : Unit => Option Bool) Λ σ
  | [], q => q
  | a :: w, q => pushWord w (push () (fun _ => a) q)

theorem stepAux_pushWord {Λ σ : Type} (w : List (Option Bool))
    (q : TM2.Stmt (fun _ : Unit => Option Bool) Λ σ) (v : σ) (S : ∀ _ : Unit, List (Option Bool)) :
    TM2.stepAux (pushWord w q) v S = TM2.stepAux q v (fun _ => w ++ S ()) := by
  induction w generalizing q S with
  | nil => rfl
  | cons a w ih =>
    simp only [pushWord]
    rw [ih]
    simp only [TM2.stepAux, update_unit]
    rfl

/-! ### The constant machine -/

/-- The stack alphabet. -/
abbrev Γ1 : Unit → Type := fun _ => Option Bool

/-- The program of the constant machine. -/
def constM : Unit → TM2.Stmt Γ1 Unit Bool := fun _ => pop () (fun _ o => o.isSome)
    (branch id (goto fun _ => ()) (load (fun _ => false) (pushWord outOne halt)))

/-- The machine of the constant value function `1`: pop the whole input, then write `1`. -/
def constTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := Γ1
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constM

theorem constM_loop (w : List (Option Bool)) (v : Bool) :
    (flip bind (TM2.step constM))^[w.length] (some (⟨some (), v, fun _ => w⟩ : TM2.Cfg Γ1 Unit Bool)) =
      some ⟨some (), (if w = [] then v else true), fun _ => []⟩ := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (TM2.step constM) (some (⟨some (), v, fun _ => a :: w⟩ : TM2.Cfg Γ1 Unit Bool)) =
        some ⟨some (), true, fun _ => w⟩ := by
      show TM2.step constM ⟨some (), v, fun _ => a :: w⟩ = _
      simp only [TM2.step, constM, TM2.stepAux, List.head?_cons, Option.isSome_some, id, cond_true,
        update_unit]
      rfl
    rw [this, ih]
    simp

theorem constTM_outputs (w : List (Option Bool)) :
    Nonempty (TM2OutputsInTime constTM w (some outOne) (w.length + 1)) := by
  refine ⟨⟨⟨w.length + 1, ?_⟩, le_refl _⟩⟩
  show (flip bind (TM2.step constM))^[w.length + 1]
    (some (⟨some (), false, fun _ => w⟩ : TM2.Cfg Γ1 Unit Bool)) =
    some (⟨none, false, fun _ => outOne⟩ : TM2.Cfg Γ1 Unit Bool)
  rw [Function.iterate_succ_apply', constM_loop]
  show TM2.step constM ⟨some (), if w = [] then false else true, fun _ => []⟩ = _
  simp only [TM2.step, constM, TM2.stepAux, List.head?_nil, Option.isSome_none, id, cond_false]
  rw [stepAux_pushWord]
  simp only [TM2.stepAux, update_unit]
  rfl

/-! ### The sign machine -/

/-- The internal state: the last popped symbol and the recorded sign. -/
abbrev SigSt := Option (Option Bool) × Bool

/-- The program of the machine reading the sign of entry `i`. Labels `j < i` skip an entry,
label `i` reads the sign, label `i + 1` drains the stack and writes the result. -/
def signM (i : ℕ) : Fin (i + 2) → TM2.Stmt Γ1 (Fin (i + 2)) SigSt := fun j =>
  if h : j.val < i then
    pop () (fun v o => (o, v.2))
      (branch (fun v => v.1 == some none) (goto fun _ => ⟨j.val + 1, by omega⟩) (goto fun _ => j))
  else if j.val = i then
    pop () (fun _ o => (o, o == some (some true))) (goto fun _ => ⟨i + 1, by omega⟩)
  else
    pop () (fun v o => (o, v.2)) (branch (fun v => v.1.isSome) (goto fun _ => j)
      (branch (fun v => v.2) (load (fun _ => (none, false)) (pushWord outOne halt))
        (load (fun _ => (none, false)) (pushWord outZero halt))))

/-- The machine reading the sign of entry `i`. -/
def signTM (i : ℕ) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := Γ1
  Λ := Fin (i + 2)
  main := 0
  σ := SigSt
  initialState := (none, false)
  m := signM i

abbrev SCfg (i : ℕ) := TM2.Cfg Γ1 (Fin (i + 2)) SigSt

theorem iter_add {α : Type*} (f : α → Option α) (m n : ℕ) (a : α) (b c : α)
    (h1 : (flip bind f)^[m] (some a) = some b) (h2 : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[n + m] (some a) = some c := by
  rw [Function.iterate_add_apply, h1, h2]

theorem skipOne (i j : ℕ) (hj : j < i) (b : List Bool) (rest : List (Option Bool)) (v : SigSt) :
    (flip bind (TM2.step (signM i)))^[b.length + 1]
      (some (⟨some ⟨j, by omega⟩, v, fun _ => (b.map some ++ [none]) ++ rest⟩ : SCfg i)) =
      some ⟨some ⟨j + 1, by omega⟩, (some none, v.2), fun _ => rest⟩ := by
  induction b generalizing v with
  | nil =>
    show TM2.step (signM i) ⟨some ⟨j, by omega⟩, v, fun _ => none :: rest⟩ = _
    simp only [TM2.step, signM, hj, dite_true, TM2.stepAux, List.head?_cons, update_unit]
    rfl
  | cons a b ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (TM2.step (signM i))
        (some (⟨some ⟨j, by omega⟩, v, fun _ => ((a :: b).map some ++ [none]) ++ rest⟩ : SCfg i)) =
        some ⟨some ⟨j, by omega⟩, (some (some a), v.2), fun _ => (b.map some ++ [none]) ++ rest⟩ := by
      show TM2.step (signM i) ⟨some ⟨j, by omega⟩, v, fun _ => some a :: ((b.map some ++ [none]) ++ rest)⟩ = _
      simp only [TM2.step, signM, hj, dite_true, TM2.stepAux, List.head?_cons, update_unit]
      rfl
    rw [this, ih]

/-- An entry of the input word, given its bits. -/
def itemOf (b : List Bool) : List (Option Bool) := b.map some ++ [none]

theorem skipMany (i : ℕ) (bs : List (List Bool)) (j : ℕ) (hj : j + bs.length = i)
    (rest : List (Option Bool)) (v : SigSt) :
    ∃ v', (flip bind (TM2.step (signM i)))^[(bs.map fun b => b.length + 1).sum]
      (some (⟨some ⟨j, by omega⟩, v, fun _ => (bs.map itemOf).flatten ++ rest⟩ : SCfg i)) =
      some ⟨some ⟨i, by omega⟩, v', fun _ => rest⟩ := by
  induction bs generalizing j v with
  | nil =>
    simp only [List.length_nil, add_zero] at hj
    subst hj
    exact ⟨v, rfl⟩
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    obtain ⟨v', hv'⟩ := ih (j + 1) (by omega) (some none, v.2)
    refine ⟨v', ?_⟩
    simp only [List.map_cons, List.sum_cons, List.flatten_cons]
    rw [Nat.add_comm (b.length + 1)]
    apply iter_add _ _ _ _ _ _ _ hv'
    have := skipOne i j (by omega) b ((bs.map itemOf).flatten ++ rest) v
    rw [List.append_assoc]
    exact this

theorem readStep (i : ℕ) (sg : Bool) (rest : List (Option Bool)) (v : SigSt) :
    (flip bind (TM2.step (signM i)))^[1]
      (some (⟨some ⟨i, by omega⟩, v, fun _ => some sg :: rest⟩ : SCfg i)) =
      some ⟨some ⟨i + 1, by omega⟩, (some (some sg), sg), fun _ => rest⟩ := by
  show TM2.step (signM i) ⟨some ⟨i, by omega⟩, v, fun _ => some sg :: rest⟩ = _
  simp only [TM2.step, signM, lt_irrefl, dite_false, ite_true, TM2.stepAux, List.head?_cons,
    update_unit]
  cases sg <;> rfl

theorem drainSteps (i : ℕ) (L : List (Option Bool)) (v : SigSt) :
    ∃ y, (flip bind (TM2.step (signM i)))^[L.length]
      (some (⟨some ⟨i + 1, by omega⟩, v, fun _ => L⟩ : SCfg i)) =
      some ⟨some ⟨i + 1, by omega⟩, (y, v.2), fun _ => []⟩ := by
  induction L generalizing v with
  | nil => exact ⟨v.1, rfl⟩
  | cons a L ih =>
    obtain ⟨y, hy⟩ := ih (some a, v.2)
    refine ⟨y, ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (TM2.step (signM i))
        (some (⟨some ⟨i + 1, by omega⟩, v, fun _ => a :: L⟩ : SCfg i)) =
        some ⟨some ⟨i + 1, by omega⟩, (some a, v.2), fun _ => L⟩ := by
      show TM2.step (signM i) ⟨some ⟨i + 1, by omega⟩, v, fun _ => a :: L⟩ = _
      have h1 : ¬ (i + 1 < i) := by omega
      have h2 : ¬ (i + 1 = i) := by omega
      simp only [TM2.step, signM, h1, h2, dite_false, ite_false, TM2.stepAux, List.head?_cons,
        update_unit, Option.isSome_some, cond_true]
      rfl
    rw [this, hy]

theorem finalStep (i : ℕ) (y : Option (Option Bool)) (sg : Bool) :
    (flip bind (TM2.step (signM i)))^[1]
      (some (⟨some ⟨i + 1, by omega⟩, (y, sg), fun _ => []⟩ : SCfg i)) =
      some ⟨none, (none, false), fun _ => if sg then outOne else outZero⟩ := by
  show TM2.step (signM i) ⟨some ⟨i + 1, by omega⟩, (y, sg), fun _ => []⟩ = _
  have h1 : ¬ (i + 1 < i) := by omega
  have h2 : ¬ (i + 1 = i) := by omega
  simp only [TM2.step, signM, h1, h2, dite_false, ite_false, TM2.stepAux, List.head?_nil,
    update_unit, Option.isSome_none, cond_false]
  cases sg
  · simp only [cond_false]; rw [stepAux_pushWord]; simp only [TM2.stepAux]; rfl
  · simp only [cond_true]; rw [stepAux_pushWord]; simp only [TM2.stepAux]; rfl

theorem tupleWord_eq {k : ℕ} (t : Fin k → ℤ) :
    tupleWord t = (((List.ofFn t).map fun e => decide (e < 0) :: Nat.bits e.natAbs).map itemOf).flatten := by
  unfold tupleWord itemOf
  rw [List.map_map]
  rfl

theorem length_itemOf (b : List Bool) : (itemOf b).length = b.length + 1 := by simp [itemOf]

theorem length_flatten_itemOf (bs : List (List Bool)) :
    ((bs.map itemOf).flatten).length = (bs.map fun b => b.length + 1).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [List.flatten_cons, ih, length_itemOf]

theorem signTM_outputs {k : ℕ} (i : ℕ) (t : Fin k → ℤ) (hi : i < k) :
    Nonempty (TM2OutputsInTime (signTM i) (tupleWord t)
      (some (if t ⟨i, hi⟩ < 0 then outOne else outZero)) ((tupleWord t).length + 1)) := by
  set items := (List.ofFn t).map fun e => decide (e < 0) :: Nat.bits e.natAbs with hitems
  have hlen : items.length = k := by simp [items]
  have hsplit : items = items.take i ++ items[i]'(by omega) :: items.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hget : items[i]'(by omega) = decide (t ⟨i, hi⟩ < 0) :: Nat.bits (t ⟨i, hi⟩).natAbs := by
    simp [items]
  set post := ((items.drop (i + 1)).map itemOf).flatten
  set L := (Nat.bits (t ⟨i, hi⟩).natAbs).map some ++ [none] ++ post
  have hw : tupleWord t = ((items.take i).map itemOf).flatten ++
      (some (decide (t ⟨i, hi⟩ < 0)) :: L) := by
    rw [tupleWord_eq, ← hitems]
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, hget]
    simp [itemOf, L, post]
  obtain ⟨v1, h1⟩ := skipMany i (items.take i) 0 (by simp [hlen]; omega)
    (some (decide (t ⟨i, hi⟩ < 0)) :: L) (none, false)
  have h2 := readStep i (decide (t ⟨i, hi⟩ < 0)) L v1
  obtain ⟨y, h3⟩ := drainSteps i L (some (some (decide (t ⟨i, hi⟩ < 0))), decide (t ⟨i, hi⟩ < 0))
  have h4 := finalStep i y (decide (t ⟨i, hi⟩ < 0))
  have htot := iter_add _ _ _ _ _ _ h1 (iter_add _ _ _ _ _ _ h2 (iter_add _ _ _ _ _ _ h3 h4))
  have hsteps : 1 + L.length + 1 + ((items.take i).map fun b => b.length + 1).sum =
      (tupleWord t).length + 1 := by
    have := congrArg List.length hw
    simp only [List.length_append, List.length_cons, length_flatten_itemOf] at this
    omega
  refine ⟨⟨⟨(tupleWord t).length + 1, ?_⟩, le_refl _⟩⟩
  rw [← hsteps]
  show (flip bind (TM2.step (signM i)))^[_]
    (some (⟨some ⟨0, by omega⟩, (none, false), fun _ => tupleWord t⟩ : SCfg i)) =
    some (⟨none, (none, false), fun _ => if t ⟨i, hi⟩ < 0 then outOne else outZero⟩ : SCfg i)
  rw [hw]
  rw [htot]
  simp

theorem outputs_map_id {tm : FinTM2} {w : List (tm.Γ tm.k₀)} {out : Option (List (tm.Γ tm.k₁))}
    {m : ℕ} (h : Nonempty (TM2OutputsInTime tm w out m)) (f : tm.Γ tm.k₀ → tm.Γ tm.k₀)
    (hf : ∀ x, f x = x) : Nonempty (TM2OutputsInTime tm (w.map f) out m) := by
  rw [List.map_id'' hf]; exact h

theorem map_id_eq {α : Type} (l : List α) (f : α → α) (hf : ∀ x, f x = x) : l.map f = l :=
  List.map_id'' hf l

theorem const_efficient (k : ℕ) : IsEfficientlyComputable (fun _ : Fin k → ℤ => (1 : ℚ)) := by
  refine ⟨⟨constTM, Equiv.refl (Option Bool), Equiv.refl (Option Bool)⟩, Polynomial.X + 1,
    fun t => ⟨outOne, ?_, [], [true], [true], ?_, by decide, by norm_num [natOfBits]⟩⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs_map_id (constTM_outputs (tupleWord t)) _ (fun _ => rfl)
  · exact outputItems_outOne

theorem sign_efficient {k : ℕ} (i0 : Fin k) :
    IsEfficientlyComputable (fun t : Fin k → ℤ => if t i0 < 0 then (1 : ℚ) else 0) := by
  refine ⟨⟨signTM i0.val, Equiv.refl (Option Bool), Equiv.refl (Option Bool)⟩, Polynomial.X + 1,
    fun t => ?_⟩
  have hout := signTM_outputs i0.val t i0.isLt
  simp only [Fin.eta] at hout
  by_cases h : t i0 < 0
  · simp only [h, ite_true] at hout
    refine ⟨outOne, ?_, [], [true], [true], outputItems_outOne, by decide, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact outputs_map_id hout _ (fun _ => rfl)
    · show (if t i0 < 0 then (1 : ℚ) else 0) = _
      rw [if_pos h]; norm_num [natOfBits]
  · simp only [h, ite_false] at hout
    refine ⟨outZero, ?_, [], [], [true], outputItems_outZero, by decide, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact outputs_map_id hout _ (fun _ => rfl)
    · show (if t i0 < 0 then (1 : ℚ) else 0) = _
      rw [if_neg h]; norm_num [natOfBits]

end Problem
