import Proof.HardComb
import DescriptiveComplexity.Problems.ExactCover
import DescriptiveComplexity.OrderWalk

/-!
# The reduction from Exact Cover

An ordered first-order interpretation of dimension 1, with two tags: `true` for the
constants (one per element of the set system) and `false` for the bit positions (one of
which, over the least element, carries the multiplicity `1` of every fact).
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

namespace ProofDC.Hard

/-- The ordered vocabulary of set systems. -/
abbrev LS : Language := Language.setSystem.sum Language.order

/-- A variable of a tuple of known length. -/
def vv {m k : ℕ} (h : m = k) (i : Fin k) : Fin m × Fin 1 := (Fin.cast h.symm i, 0)

/-- The symbol `fam`, in the ordered vocabulary. -/
def famR : LS.Relations 1 := Sum.inl ssFam

/-- The symbol `elem`, in the ordered vocabulary. -/
def elemR : LS.Relations 1 := Sum.inl ssElem

/-- The symbol `mem`, in the ordered vocabulary. -/
def memR : LS.Relations 2 := Sum.inl ssMem

/-- `s` is a set of the family containing the ground element `x`. -/
noncomputable def inF {α : Type} (s x : α) : LS.Formula α :=
  Relations.formula₁ famR (Term.var s) ⊓ Relations.formula₁ elemR (Term.var x) ⊓
    Relations.formula₂ memR (Term.var x) (Term.var s)

/-- `x` is a ground element. -/
noncomputable def elemF {α : Type} (x : α) : LS.Formula α :=
  Relations.formula₁ elemR (Term.var x)

/-- The defining formula of the database facts of predicate `P`, on tuples of length `m`. -/
noncomputable def factF (P m : ℕ) : LS.Formula (Fin m × Fin 1) :=
  match P with
  | 0 => if h : m = 2 then minF (vv h 0) ⊓ minF (vv h 1) else ⊥
  | 1 => if h : m = 2 then maxF (vv h 0) ⊓ maxF (vv h 1) else ⊥
  | 2 => if h : m = 3 then succF (vv h 1) (vv h 2) else ⊥
  | 3 => if h : m = 4 then succF (vv h 0) (vv h 2) ⊓ maxF (vv h 1) ⊓ minF (vv h 3) else ⊥
  | 4 => if h : m = 2 then inF (vv h 0) (vv h 1) else ⊥
  | 5 => if h : m = 2 then ∼(inF (vv h 0) (vv h 1)) else ⊥
  | 6 => if h : m = 1 then elemF (vv h 0) else ⊥
  | _ => ⊥

/-- The interpretation. -/
noncomputable def interp (c : Case) : FOInterpretation LS (L (param c)) Bool 1 where
  relFormula {n} R :=
    match n, R with
    | _, .invalid => fun _ => ⊥
    | _, .pos => fun t => if t 0 = false then ⊤ else ⊥
    | _, .le => fun _ => ⊥
    | _, .fact P _ => fun t => if ∀ j, t j = true then factF P _ else ⊥
    | _, .mult P _ => fun t =>
      if (∀ j : Fin _, t j.castSucc = true) ∧ t (Fin.last _) = false then
        (factF P _).relabel (fun p => (p.1.castSucc, p.2)) ⊓ minF (Fin.last _, 0)
      else ⊥
    | _, .tup _ => fun _ => ⊥

section Rel

variable {c : Case} {A : Type} [Language.setSystem.Structure A] [LinearOrder A]

theorem relMap_invalid (x : Fin 0 → (interp c).Map A) :
    ¬ RelMap (relInvalid (param c)) x := by
  rw [FOInterpretation.relMap_map]
  simp [interp, relInvalid]

theorem relMap_le (x : Fin 2 → (interp c).Map A) : ¬ RelMap (relLe (param c)) x := by
  rw [FOInterpretation.relMap_map]
  simp [interp, relLe]

theorem relMap_pos (y : (interp c).Map A) : RelMap (relPos (param c)) ![y] ↔ y.1 = false := by
  rw [FOInterpretation.relMap_map]
  by_cases h : y.1 = false <;> simp [interp, relPos, h]

theorem relMap_fact (P : ℕ) (hP : P ∈ edbF (param c).query.program)
    (x : Fin ((param c).query.program.arity P) → (interp c).Map A) :
    RelMap (relFact (param c) P hP) x ↔
      (∀ j, (x j).1 = true) ∧ (factF P _).Realize (fun p => (x p.1).2 p.2) := by
  rw [FOInterpretation.relMap_map]
  by_cases h : ∀ j, (x j).1 = true <;> simp [interp, relFact, h]

theorem relMap_mult (P : ℕ) (hP : P ∈ edbF (param c).query.program)
    (y : Fin ((param c).query.program.arity P + 1) → (interp c).Map A) :
    RelMap (relMult (param c) P hP) y ↔
      ((∀ j : Fin _, (y j.castSucc).1 = true) ∧ (y (Fin.last _)).1 = false) ∧
        (factF P _).Realize (fun p => (y p.1.castSucc).2 p.2) ∧
        ∀ a : A, (y (Fin.last _)).2 0 ≤ a := by
  rw [FOInterpretation.relMap_map]
  change (if (∀ j : Fin _, (y j.castSucc).1 = true) ∧ (y (Fin.last _)).1 = false then
    (factF P _).relabel (fun p => (p.1.castSucc, p.2)) ⊓ minF (Fin.last _, 0) else ⊥).Realize
      (fun p => (y p.1).2 p.2) ↔ _
  split_ifs with h
  · rw [Formula.realize_inf, Formula.realize_relabel, realize_minF]
    exact ⟨fun ⟨a, b⟩ => ⟨h, a, b⟩, fun ⟨_, a, b⟩ => ⟨a, b⟩⟩
  · simp only [Formula.realize_bot, false_iff]
    exact fun h' => h h'.1

end Rel

/-! ## Indices along the order -/

section Index

variable {A : Type} [Fintype A] [LinearOrder A]

variable (A) in
/-- The increasing enumeration of a finite linear order. -/
noncomputable def ord : Fin (Fintype.card A) ≃o A := monoEquivOfFin A rfl

/-- The index of an element in the order. -/
noncomputable def idx (a : A) : ℕ := ((ord A).symm a : ℕ)

theorem idx_lt (a : A) : idx a < Fintype.card A := ((ord A).symm a).2

theorem idx_ord (i : Fin (Fintype.card A)) : idx (ord A i) = i := by
  simp [idx]

theorem idx_inj {a b : A} (h : idx a = idx b) : a = b :=
  (ord A).symm.injective (Fin.ext h)

theorem idx_le_iff {a b : A} : idx a ≤ idx b ↔ a ≤ b := by
  unfold idx
  rw [← Fin.le_iff_val_le_val, OrderIso.le_iff_le]

theorem idx_lt_iff {a b : A} : idx a < idx b ↔ a < b := by
  rw [← not_le, idx_le_iff, not_le]

theorem exists_idx {i : ℕ} (hi : i < Fintype.card A) : ∃ a : A, idx a = i :=
  ⟨ord A ⟨i, hi⟩, by rw [idx_ord]⟩

theorem isMin_iff (a : A) : (∀ b, a ≤ b) ↔ idx a = 0 := by
  constructor
  · intro h
    have hpos : 0 < Fintype.card A := lt_of_le_of_lt (Nat.zero_le _) (idx_lt a)
    obtain ⟨b, hb⟩ := exists_idx (A := A) hpos
    have := idx_le_iff.mpr (h b)
    omega
  · intro h b
    rw [← idx_le_iff, h]
    exact Nat.zero_le _

theorem isMax_iff (a : A) : (∀ b, b ≤ a) ↔ idx a = Fintype.card A - 1 := by
  have hlt := idx_lt a
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_idx (A := A) (show Fintype.card A - 1 < Fintype.card A by omega)
    have := idx_le_iff.mpr (h b)
    omega
  · intro h b
    rw [← idx_le_iff, h]
    have := idx_lt b
    omega

theorem succ_iff (a b : A) : (a < b ∧ ∀ c, ¬(a < c ∧ c < b)) ↔ idx b = idx a + 1 := by
  constructor
  · rintro ⟨hab, h⟩
    have h1 := idx_lt_iff.mpr hab
    by_contra hne
    obtain ⟨c, hc⟩ := exists_idx (A := A) (show idx a + 1 < Fintype.card A by
      have := idx_lt b; omega)
    exact h c ⟨idx_lt_iff.mp (by omega), idx_lt_iff.mp (by omega)⟩
  · intro h
    refine ⟨idx_lt_iff.mp (by omega), fun c ⟨h1, h2⟩ => ?_⟩
    have := idx_lt_iff.mpr h1
    have := idx_lt_iff.mpr h2
    omega

end Index

/-! ## The database, on indices -/

section DBIff

variable {n : ℕ} {InI : ℕ → ℕ → Prop} {ElemI : ℕ → Prop}

theorem dbi0 {a b : ℕ} : DBI n InI ElemI ⟨0, [2 * a, 2 * b]⟩ ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h.init
    omega
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

theorem dbi1 {a b : ℕ} : DBI n InI ElemI ⟨1, [2 * a, 2 * b]⟩ ↔ a = n - 1 ∧ b = n - 1 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h.fin
    omega
  · rintro ⟨rfl, rfl⟩
    exact Or.inr (Or.inl rfl)

theorem dbi2 {a b c : ℕ} (ha : a < n) (hc : c < n) :
    DBI n InI ElemI ⟨2, [2 * a, 2 * b, 2 * c]⟩ ↔ c = b + 1 := by
  constructor
  · intro h
    obtain ⟨i, j, -, -, h1, h2, h3⟩ := h.stepIn
    omega
  · rintro rfl
    exact Or.inr (Or.inr (Or.inl ⟨a, b, ha, hc, rfl⟩))

theorem dbi3 {a b c d : ℕ} (hc : c < n) :
    DBI n InI ElemI ⟨3, [2 * a, 2 * b, 2 * c, 2 * d]⟩ ↔ c = a + 1 ∧ b = n - 1 ∧ d = 0 := by
  constructor
  · intro h
    obtain ⟨i, -, h1, h2, h3, h4⟩ := h.stepOut
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hc, rfl⟩)))

theorem dbi4 {a b : ℕ} (ha : a < n) (hb : b < n) :
    DBI n InI ElemI ⟨4, [2 * a, 2 * b]⟩ ↔ InI a b := by
  constructor
  · intro h
    obtain ⟨i, j, -, -, hij, h1, h2⟩ := h.inF
    have : i = a := by omega
    have : j = b := by omega
    subst_vars
    exact hij
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, ha, hb, h, rfl⟩))))

theorem dbi5 {a b : ℕ} (ha : a < n) (hb : b < n) :
    DBI n InI ElemI ⟨5, [2 * a, 2 * b]⟩ ↔ ¬ InI a b := by
  constructor
  · intro h
    obtain ⟨i, j, -, -, hij, h1, h2⟩ := h.notInF
    have : i = a := by omega
    have : j = b := by omega
    subst_vars
    exact hij
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, ha, hb, h, rfl⟩)))))

theorem dbi6 {a : ℕ} (ha : a < n) : DBI n InI ElemI ⟨6, [2 * a]⟩ ↔ ElemI a := by
  constructor
  · intro h
    rcases h with h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ | ⟨j, hj, hE, h⟩ <;> simp at h
    have : j = a := by omega
    subst this
    exact hE
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, h, rfl⟩)))))

theorem DBI.args_even (hn : 0 < n) {α : Fact} (h : DBI n InI ElemI α) :
    ∀ c ∈ α.args, ∃ i < n, c = 2 * i := by
  rcases h with rfl | rfl | ⟨i, j, hi, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, -, rfl⟩ |
    ⟨i, j, hi, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩ <;> intro c hc <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  · rcases hc with rfl | rfl <;> exact ⟨0, hn, rfl⟩
  · rcases hc with rfl | rfl <;> exact ⟨n - 1, by omega, rfl⟩
  · rcases hc with rfl | rfl | rfl
    · exact ⟨i, hi, rfl⟩
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨j + 1, hj, rfl⟩
  · rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨n - 1, by omega, rfl⟩
    · exact ⟨i + 1, hi, rfl⟩
    · exact ⟨0, hn, rfl⟩
  · rcases hc with rfl | rfl
    · exact ⟨i, hi, rfl⟩
    · exact ⟨j, hj, rfl⟩
  · rcases hc with rfl | rfl
    · exact ⟨i, hi, rfl⟩
    · exact ⟨j, hj, rfl⟩
  · subst hc
    exact ⟨j, hj, rfl⟩

end DBIff

/-! ## The set system on indices -/

section Sem

variable (A : Type) [Language.setSystem.Structure A] [Fintype A] [LinearOrder A]

/-- Membership of the element of index `j` in the set of index `i`. -/
def InA (i j : ℕ) : Prop :=
  ∃ s x : A, idx s = i ∧ idx x = j ∧ SSFam s ∧ SSElem x ∧ SSMem x s

/-- The element of index `j` is a ground element. -/
def ElemA (j : ℕ) : Prop := ∃ x : A, idx x = j ∧ SSElem x

variable {A}

theorem inA_idx (s x : A) : InA A (idx s) (idx x) ↔ SSFam s ∧ SSElem x ∧ SSMem x s := by
  constructor
  · rintro ⟨s', x', h1, h2, h⟩
    rwa [idx_inj h1, idx_inj h2] at h
  · intro h
    exact ⟨s, x, rfl, rfl, h⟩

theorem elemA_idx (x : A) : ElemA A (idx x) ↔ SSElem x := by
  constructor
  · rintro ⟨x', h1, h⟩
    rwa [idx_inj h1] at h
  · intro h
    exact ⟨x, rfl, h⟩

theorem inA_elem {i j : ℕ} (h : InA A i j) : ElemA A j := by
  obtain ⟨s, x, -, rfl, -, hx, -⟩ := h
  exact ⟨x, rfl, hx⟩

theorem realize_inF {α : Type} {v : α → A} {s x : α} :
    (inF s x).Realize v ↔ SSFam (v s) ∧ SSElem (v x) ∧ SSMem (v x) (v s) := by
  simp only [inF, Formula.realize_inf, and_assoc, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var]
  exact Iff.rfl

theorem realize_elemF {α : Type} {v : α → A} {x : α} :
    (elemF x).Realize v ↔ SSElem (v x) := by
  simp only [elemF, Formula.realize_rel₁, Term.realize_var]
  exact Iff.rfl

theorem ofFn_cast {m k : ℕ} (h : m = k) (f : Fin m → ℕ) :
    List.ofFn f = List.ofFn (fun i : Fin k => f (Fin.cast h.symm i)) := by
  subst h
  rfl

theorem realize_factF {P : ℕ} (hP : P ≤ 6) (w : Fin (prog.arity P) × Fin 1 → A) :
    (factF P (prog.arity P)).Realize w ↔
      DBI (Fintype.card A) (InA A) (ElemA A) ⟨P, List.ofFn fun j => 2 * idx (w (j, 0))⟩ := by
  interval_cases P
  · have hm : prog.arity 0 = 2 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, Formula.realize_inf, realize_minF, isMin_iff]
    exact dbi0.symm
  · have hm : prog.arity 1 = 2 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, Formula.realize_inf, realize_maxF, isMax_iff]
    exact dbi1.symm
  · have hm : prog.arity 2 = 3 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, realize_succF, succ_iff]
    exact (dbi2 (idx_lt _) (idx_lt _)).symm
  · have hm : prog.arity 3 = 4 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, Formula.realize_inf, realize_succF, succ_iff, realize_maxF,
      isMax_iff, realize_minF, isMin_iff]
    rw [show List.ofFn (fun i : Fin 4 => 2 * idx (w (Fin.cast hm.symm i, 0))) =
      [2 * idx (w (vv hm 0)), 2 * idx (w (vv hm 1)), 2 * idx (w (vv hm 2)),
        2 * idx (w (vv hm 3))] from rfl, dbi3 (idx_lt _)]
    tauto
  · have hm : prog.arity 4 = 2 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, realize_inF]
    rw [show List.ofFn (fun i : Fin 2 => 2 * idx (w (Fin.cast hm.symm i, 0))) =
      [2 * idx (w (vv hm 0)), 2 * idx (w (vv hm 1))] from rfl, dbi4 (idx_lt _) (idx_lt _),
      inA_idx]
  · have hm : prog.arity 5 = 2 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, Formula.realize_not, realize_inF]
    rw [show List.ofFn (fun i : Fin 2 => 2 * idx (w (Fin.cast hm.symm i, 0))) =
      [2 * idx (w (vv hm 0)), 2 * idx (w (vv hm 1))] from rfl, dbi5 (idx_lt _) (idx_lt _),
      inA_idx]
  · have hm : prog.arity 6 = 1 := rfl
    rw [ofFn_cast hm]
    simp only [factF, dif_pos hm, realize_elemF]
    rw [show List.ofFn (fun i : Fin 1 => 2 * idx (w (Fin.cast hm.symm i, 0))) =
      [2 * idx (w (vv hm 0))] from rfl, dbi6 (idx_lt _), elemA_idx]

end Sem

/-! ## Reading the image back -/

section Read

open Classical

variable {c : Case} {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A]
  [DecidableEq A]

instance : Fintype ((interp c).Map A) := inferInstanceAs (Fintype (Bool × (Fin 1 → A)))

instance : DecidableEq ((interp c).Map A) := inferInstanceAs (DecidableEq (Bool × (Fin 1 → A)))

variable (c A) in
/-- The naming of the elements of the image. -/
noncomputable def nu (p : (interp c).Map A) : ℕ := 2 * idx (p.2 0) + if p.1 then 0 else 1

variable (c A) in
/-- The relation table of the image. -/
noncomputable abbrev rbI : ∀ {n}, (L (param c)).Relations n → (Fin n → (interp c).Map A) → Bool :=
  rbOf (param c) ((interp c).Map A)

theorem nu_inj : Function.Injective (nu c A) := by
  rintro ⟨t, f⟩ ⟨t', f'⟩ h
  simp only [nu] at h
  have ht : t = t' := by
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, if_true, if_false] at h ⊢ <;> omega
  subst ht
  have : idx (f 0) = idx (f' 0) := by
    cases t
    · simp only [Bool.false_eq_true, if_false] at h
      omega
    · simp only [if_true] at h
      omega
  have h0 := idx_inj this
  have : f = f' := funext fun i => by rw [Subsingleton.elim i 0, h0]
  rw [this]

theorem isPosR_eq (y : (interp c).Map A) : isPosR (rbI c A) y = !y.1 := by
  unfold isPosR
  cases h : y.1
  · exact (rbOf_eq_true _ _).mpr ((relMap_pos y).mpr h)
  · simp only [Bool.not_true]
    rw [Bool.eq_false_iff]
    intro h'
    have := (relMap_pos y).mp ((rbOf_eq_true _ _).mp h')
    rw [h] at this
    exact Bool.noConfusion this

theorem constTuple_iff {m : ℕ} (x : Fin m → (interp c).Map A) :
    ConstTuple (rbI c A) x ↔ ∀ j, (x j).1 = true := by
  unfold ConstTuple
  simp only [isPosR_eq, Bool.not_eq_false']

theorem factR_const {P m : ℕ} (x : Fin m → (interp c).Map A) (hx : ∀ j, (x j).1 = true) :
    factR (nu c A) P x = ⟨P, List.ofFn fun j => 2 * idx ((x j).2 0)⟩ := by
  simp [factR, nu, hx]

theorem fact_iff (P : ℕ) (hP : P ∈ edbF (param c).query.program)
    (x : Fin ((param c).query.program.arity P) → (interp c).Map A) (hx : ∀ j, (x j).1 = true) :
    (rbI c A) (relFact (param c) P hP) x = true ↔
      DBI (Fintype.card A) (InA A) (ElemA A) (factR (nu c A) P x) := by
  rw [rbOf_eq_true, relMap_fact, factR_const x hx]
  have hP6 : P ≤ 6 := (mem_edbF_iff P).mp hP
  have key := realize_factF (A := A) hP6 (fun p => (x p.1).2 p.2)
  exact ⟨fun h => key.mp h.2, fun h => ⟨hx, key.mpr h⟩⟩

theorem mem_db_iff [Nonempty A] (α : Fact) :
    α ∈ dbR (rbI c A) (nu c A) ↔ DBI (Fintype.card A) (InA A) (ElemA A) α := by
  rw [mem_dbR]
  constructor
  · rintro ⟨P, hP, x, hc, hf, rfl⟩
    exact (fact_iff P hP x ((constTuple_iff x).mp hc)).mp hf
  · intro h
    have hn : 0 < Fintype.card A := Fintype.card_pos
    obtain ⟨P, args⟩ := α
    have hP : P ≤ 6 := h.pred_le
    have hlen : args.length = (param c).query.program.arity P := h.args_length
    have hev := h.args_even hn
    have hbound : ∀ j : Fin ((param c).query.program.arity P),
        args[(j : ℕ)]'(lt_of_lt_of_eq j.2 hlen.symm) / 2 < Fintype.card A := by
      intro j
      obtain ⟨i, hi, he⟩ := hev (args[(j : ℕ)]'(lt_of_lt_of_eq j.2 hlen.symm))
        (List.getElem_mem _)
      rw [he]
      omega
    let x : Fin ((param c).query.program.arity P) → (interp c).Map A :=
      fun j => (true, fun _ => ord A ⟨_, hbound j⟩)
    have hx : ∀ j, (x j).1 = true := fun _ => rfl
    have hfx : factR (nu c A) P x = ⟨P, args⟩ := by
      rw [factR_const x hx]
      simp only [Fact.mk.injEq, true_and]
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        rw [List.getElem_ofFn]
        change 2 * idx (ord A ⟨_, hbound _⟩) = _
        rw [idx_ord]
        obtain ⟨k, hk, he⟩ := hev _ (List.getElem_mem h2)
        simp only [Fin.val_mk]
        rw [he]
        omega
    have hP' : P ∈ edbF (param c).query.program := (mem_edbF_iff P).mpr hP
    refine ⟨P, hP', x, (constTuple_iff x).mpr hx, ?_, hfx⟩
    rw [fact_iff P hP' x hx, hfx]
    exact h

theorem multR_eq [Nonempty A] (P : ℕ) (hP : P ∈ edbF (param c).query.program)
    (x : Fin ((param c).query.program.arity P) → (interp c).Map A) (hx : ∀ j, (x j).1 = true) :
    multR (rbI c A) P hP x =
      if DBI (Fintype.card A) (InA A) (ElemA A) (factR (nu c A) P x) then 1 else 0 := by
  have hn : 0 < Fintype.card A := Fintype.card_pos
  have hrank : ∀ p, rankR (rbI c A) p = 0 := by
    intro p
    unfold rankR
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨-, h, -⟩
    exact relMap_le _ ((rbOf_eq_true _ _).mp h)
  unfold multR
  simp only [hrank, pow_zero, Finset.sum_const, smul_eq_mul, mul_one]
  let p0 : (interp c).Map A := (false, fun _ => ord A ⟨0, hn⟩)
  have hmem : ∀ p : (interp c).Map A, (isPosR (rbI c A) p = true ∧
      (rbI c A) (relMult (param c) P hP) (Fin.snoc (α := fun _ => (interp c).Map A) x p) = true) ↔
      p = p0 ∧ DBI (Fintype.card A) (InA A) (ElemA A) (factR (nu c A) P x) := by
    intro p
    rw [isPosR_eq, rbOf_eq_true, relMap_mult]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hx, implies_true, true_and,
      Bool.not_eq_true']
    rw [← fact_iff P hP x hx, rbOf_eq_true, relMap_fact]
    simp only [hx, implies_true, true_and]
    constructor
    · rintro ⟨h1, -, h2, h3⟩
      refine ⟨?_, h2⟩
      obtain ⟨t, f⟩ := p
      simp only at h1 h3
      subst h1
      have : f 0 = ord A ⟨0, hn⟩ := idx_inj (by rw [idx_ord]; exact (isMin_iff _).mp h3)
      show ((false, f) : Bool × (Fin 1 → A)) = (false, fun _ => ord A ⟨0, hn⟩)
      exact Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0]; exact this)
    · rintro ⟨rfl, h2⟩
      refine ⟨rfl, rfl, h2, ?_⟩
      rw [isMin_iff]
      exact idx_ord _
  have hfilter : (Finset.univ.filter fun p : (interp c).Map A => isPosR (rbI c A) p = true ∧
      (rbI c A) (relMult (param c) P hP) (Fin.snoc (α := fun _ => (interp c).Map A) x p) = true) =
      if DBI (Fintype.card A) (InA A) (ElemA A) (factR (nu c A) P x) then {p0} else ∅ := by
    ext p
    rw [Finset.mem_filter, hmem]
    split_ifs with h <;> simp [h]
  rw [hfilter]
  split_ifs <;> simp

theorem mem_bag_iff [Nonempty A] (α : Fact) (k : ℕ) :
    (α, k) ∈ bagR (rbI c A) (nu c A) ↔ DBI (Fintype.card A) (InA A) (ElemA A) α ∧ k = 1 := by
  rw [mem_bagR]
  constructor
  · rintro ⟨P, hP, x, hc, hne, rfl, rfl⟩
    have hx := (constTuple_iff x).mp hc
    rw [multR_eq P hP x hx] at hne ⊢
    split_ifs at hne ⊢ with h
    · exact ⟨h, rfl⟩
    · exact absurd rfl hne
  · rintro ⟨h, rfl⟩
    have hmem := (mem_db_iff (c := c) (A := A) α).mpr h
    rw [mem_dbR] at hmem
    obtain ⟨P, hP, x, hc, hf, hα⟩ := hmem
    have hx := (constTuple_iff x).mp hc
    have hd := (fact_iff P hP x hx).mp hf
    have h1 : multR (rbI c A) P hP x = 1 := by rw [multR_eq P hP x hx, if_pos hd]
    exact ⟨P, hP, x, hc, by rw [h1]; exact one_ne_zero, hα, h1⟩

theorem tuple_eq : (readG (rbI c A) (nu c A)).tuple = [] := by
  change (List.ofFn (tupR (rbI c A) (nu c A))).filterMap id = []
  have hm : (param c).query.program.arity (param c).query.answerPred = 0 := rfl
  rw [List.ofFn_eq_nil_iff.mpr hm]
  rfl

variable [Nonempty A]

theorem isYes_iff :
    IsYes (param c) (readG (rbI c A) (nu c A)) ↔
      ∃ st : ℕ → Bool, ∀ j < Fintype.card A, ElemA A j →
        ((Finset.range (Fintype.card A)).filter fun i => st i = true ∧ InA A i j).card = 1 := by
  have hD : ∀ α, α ∈ (readG (rbI c A) (nu c A)).db ↔
      DBI (Fintype.card A) (InA A) (ElemA A) α := mem_db_iff
  have hn : 0 < Fintype.card A := Fintype.card_pos
  have hvalid : ValidInput (param c).query (readG (rbI c A) (nu c A)) := by
    rw [validInput_readG_iff _ nu_inj]
    refine ⟨by rw [tuple_eq]; rfl, by rw [tuple_eq]; simp, ?_⟩
    rintro ⟨α, k⟩ hp
    exact (hD α).mpr ((mem_bag_iff α k).mp hp).1
  have hlabel : (⟨(param c).query.answerPred, (readG (rbI c A) (nu c A)).tuple⟩ : Fact) =
      ⟨9, []⟩ := by
    rw [tuple_eq]
    rfl
  constructor
  · rintro ⟨-, T, hT, hb1, -⟩
    rw [hlabel] at hT
    obtain ⟨⟨hl, hok⟩, -⟩ := hT
    exact cover_of_tree hD hn T hok hl
      (fun α hα => hb1 (α, 1) ((mem_bag_iff α 1).mpr ⟨(hD α).mp hα, rfl⟩))
  · rintro ⟨st, hcov⟩
    obtain ⟨hun, h1, h2⟩ := tree_of_cover hD hn (fun _ _ h => inA_elem h) st hcov
    refine ⟨hvalid, rootT _ (InA A) st, by rw [hlabel]; exact hun, ?_, ?_⟩
    · rintro ⟨α, k⟩ hp
      obtain ⟨hα, rfl⟩ := (mem_bag_iff α k).mp hp
      exact h1 α ((hD α).mpr hα)
    · intro α hα
      exact ⟨1, (mem_bag_iff α 1).mpr ⟨(hD α).mp (h2 α hα), rfl⟩⟩

omit [DecidableEq A] [Nonempty A] in
theorem exactCover_iff : HasExactCover A ↔
    ∃ st : ℕ → Bool, ∀ j < Fintype.card A, ElemA A j →
      ((Finset.range (Fintype.card A)).filter fun i => st i = true ∧ InA A i j).card = 1 := by
  constructor
  · rintro ⟨G, hGF, hcov, hex⟩
    refine ⟨fun i => decide (∃ s, idx s = i ∧ G s), fun j hj hE => ?_⟩
    obtain ⟨x, rfl, hx⟩ := hE
    obtain ⟨s, hGs, hMs⟩ := hcov x hx
    rw [Finset.card_eq_one]
    refine ⟨idx s, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro ⟨-, ⟨s', rfl, hGs'⟩, hin⟩
      rw [inA_idx] at hin
      by_contra hne
      exact hex s s' hGs hGs' (fun h => hne (by rw [h])) x hx ⟨hMs, hin.2.2⟩
    · rintro rfl
      exact ⟨idx_lt s, ⟨s, rfl, hGs⟩, (inA_idx s x).mpr ⟨hGF s hGs, hx, hMs⟩⟩
  · rintro ⟨st, hst⟩
    refine ⟨fun s => st (idx s) = true ∧ SSFam s, fun s h => h.2, fun x hx => ?_,
      fun s s' hs hs' hne x hx hm => ?_⟩
    · have h1 := hst (idx x) (idx_lt x) ((elemA_idx x).mpr hx)
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hmem : i ∈ (Finset.range (Fintype.card A)).filter
          (fun i => st i = true ∧ InA A i (idx x)) := by rw [hi]; exact Finset.mem_singleton_self i
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      obtain ⟨-, hsti, s, x', rfl, hx', hF, -, hM⟩ := hmem
      rw [idx_inj hx'] at hM
      exact ⟨s, ⟨hsti, hF⟩, hM⟩
    · have h1 := hst (idx x) (idx_lt x) ((elemA_idx x).mpr hx)
      have hle := (Finset.card_le_one.mp h1.le) (idx s) (by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨idx_lt s, hs.1, (inA_idx s x).mpr ⟨hs.2, hx, hm.1⟩⟩) (idx s') (by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨idx_lt s', hs'.1, (inA_idx s' x).mpr ⟨hs'.2, hx, hm.2⟩⟩)
      exact hne (idx_inj hle)

end Read

/-! ## The reduction -/

/-- **Exact Cover reduces to `WhyMultiplicity_UN[Q]`** for the linear query `Q` above, by an
ordered first-order reduction whose images are all well formed. -/
noncomputable def reduction (c : Case) :
    ExactCover ≤ᶠᵒ[≤] (wellFormed (param c) ⊓ problem (param c)) where
  Tag := Bool
  dim := 1
  toInterpretation := interp c
  correct A _ _ _ _ := by
    letI : Fintype A := Fintype.ofFinite A
    letI : DecidableEq A := Classical.decEq A
    rw [DecisionProblem.min_holds, wellFormed_iff, problem_iff_readG _ (nu c A) nu_inj,
      isYes_iff]
    change HasExactCover A ↔ _
    rw [exactCover_iff]
    exact ⟨fun h => ⟨relMap_invalid _, h⟩, fun h => h.2⟩

theorem hard (c : Case) : NP.Hard (wellFormed (param c) ⊓ problem (param c)) :=
  NP.hard_of_orderedReduction (reduction c) exactCover_NP_hard

end ProofDC.Hard
