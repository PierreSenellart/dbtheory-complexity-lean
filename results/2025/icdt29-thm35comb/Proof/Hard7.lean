import Proof.Hard6

/-!
# Hardness, part 7: building blocks of the layout of the instance
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

/-- The source vocabulary. -/
abbrev LT := Language.transSys

/-- The layouts used: 4 coordinates. -/
abbrev LayR := Lay LT 4

namespace LayR

/-- Sequential composition. -/
def seqL (xs : List LayR) : LayR := xs.foldr Lay.app Lay.nil

def mkL (κ : Kind) : LayR := Lay.tok κ .ff

def chunkL (κ : Kind) (body : LayR) : LayR := Lay.app (mkL κ) body

def bitTok (κ : Kind) (b : Bool) : LayR := Lay.tok κ (if b then .tt else .ff)

/-- The digits of a constant number. -/
def constD (κ : Kind) (n : ℕ) : LayR := seqL ((bitsOf (numSize n) n).map (bitTok κ))

noncomputable def fLe (i j : Fin 4) : (LT.sum Language.order).Formula (Fin 4) := leF i j

/-- The digits of the element-indexed name of role `ρ`, the element at coordinate `k`, the digit
loop at depth `d`. -/
noncomputable def elemD (κ : Kind) (ρ : ℕ) (k d : Fin 4) : LayR :=
  seqL [bitTok κ (ρ.testBit 0), bitTok κ (ρ.testBit 1), bitTok κ (ρ.testBit 2),
    Lay.each (fLe d k) (Lay.tok κ (.eq d k))]

/-- A source symbol in the ordered vocabulary. -/
abbrev inR {n : ℕ} (r : LT.Relations n) : (LT.sum Language.order).Relations n := Sum.inl r

noncomputable def fUn (R : LT.Relations 1) (i : Fin 4) : (LT.sum Language.order).Formula (Fin 4) :=
  Relations.formula₁ (inR R) (Term.var i)

noncomputable def fBin (R : LT.Relations 2) (i j : Fin 4) :
    (LT.sum Language.order).Formula (Fin 4) :=
  Relations.formula₂ (inR R) (Term.var i) (Term.var j)

section Sem

variable {A : Type} [LT.Structure A] [LinearOrder A] [Fintype A]

theorem run_seqL (xs : List LayR) (d : ℕ) (v : Fin 4 → A) :
    Lay.run (seqL xs) d v = xs.flatMap fun x => Lay.run x d v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [seqL, List.foldr_cons, Lay.run, List.flatMap_cons]; rw [← ih]; rfl

theorem run_chunkL (κ : Kind) (body : LayR) (d : ℕ) (v : Fin 4 → A) :
    Lay.run (chunkL κ body) d v = (κ, false) :: Lay.run body d v := by
  simp [chunkL, mkL, Lay.run, Lay.bitE]

theorem run_bitTok (κ : Kind) (b : Bool) (d : ℕ) (v : Fin 4 → A) :
    Lay.run (bitTok κ b) d v = [(κ, b)] := by
  cases b <;> simp [bitTok, Lay.run, Lay.bitE]

theorem run_constD (κ : Kind) (n : ℕ) (d : ℕ) (v : Fin 4 → A) :
    Lay.run (constD κ n) d v = numToks κ n := by
  simp only [constD, run_seqL, List.flatMap_map, run_bitTok, numToks]
  induction bitsOf (numSize n) n with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem run_each {c : (LT.sum Language.order).Formula (Fin 4)} {body : LayR} {d : ℕ} (h : d < 4)
    (v : Fin 4 → A) :
    Lay.run (Lay.each c body) d v =
      ((Lay.es A).filter fun e => decide (c.Realize (Function.update v ⟨d, h⟩ e))).flatMap
        fun e => Lay.run body (d + 1) (Function.update v ⟨d, h⟩ e) := by
  simp [Lay.run, h]

theorem realize_fLe (i j : Fin 4) (v : Fin 4 → A) : (fLe i j).Realize v ↔ v i ≤ v j :=
  realize_leF (L := LT) i j

theorem realize_fUn (R : LT.Relations 1) (i : Fin 4) (v : Fin 4 → A) :
    (fUn R i).Realize v ↔ RelMap R ![v i] := by
  unfold fUn
  rw [Formula.realize_rel₁, Term.realize_var]
  exact Iff.rfl

theorem realize_fBin (R : LT.Relations 2) (i j : Fin 4) (v : Fin 4 → A) :
    (fBin R i j).Realize v ↔ RelMap R ![v i, v j] := by
  unfold fBin
  rw [Formula.realize_rel₂, Term.realize_var, Term.realize_var]
  exact Iff.rfl

/-! ### Names as digit strings -/

theorem numSize_nm {ρ r : ℕ} (hρ : ρ < 8) : numSize (ρ + 8 * 2 ^ r) = r + 4 := by
  unfold numSize
  have h1 := Nat.one_le_two_pow (n := r)
  have : Nat.log 2 (ρ + 8 * 2 ^ r) = r + 3 := by
    rw [Nat.log_eq_iff (Or.inl (by omega))]
    constructor
    · rw [pow_add]; norm_num; omega
    · rw [show r + 3 + 1 = r + 4 by omega, pow_add]; norm_num; omega
  omega

theorem testBit_nm {ρ r : ℕ} (hρ : ρ < 8) (i : ℕ) :
    (ρ + 8 * 2 ^ r).testBit i = if i < 3 then ρ.testBit i else decide (i - 3 = r) := by
  rw [show ρ + 8 * 2 ^ r = 2 ^ 3 * 2 ^ r + ρ by ring,
    Nat.testBit_two_pow_mul_add _ (by norm_num; omega), Nat.testBit_two_pow]
  split <;> simp [eq_comm]

theorem es_lt_iff {i j : ℕ} (hi : i < (Lay.es A).length) (hj : j < (Lay.es A).length) :
    (Lay.es A)[i] < (Lay.es A)[j] ↔ i < j := by
  have hs := List.pairwise_iff_getElem.mp (Lay.es_sorted (A := A))
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge j i with h'' | h''
    · exact absurd (hs _ _ hj hi h'') (not_lt.mpr (le_of_lt h))
    · have : i = j := by omega
      subst this; exact lt_irrefl _ h
  · exact hs _ _ hi hj

theorem es_le_iff {i j : ℕ} (hi : i < (Lay.es A).length) (hj : j < (Lay.es A).length) :
    (Lay.es A)[i] ≤ (Lay.es A)[j] ↔ i ≤ j := by
  rw [← not_lt, es_lt_iff hj hi, not_lt]

theorem filter_le_take (e : A) :
    (Lay.es A).filter (fun f => decide (f ≤ e)) = (Lay.es A).take (rk e + 1) := by
  have hk := rk_lt e
  have he : (Lay.es A)[rk e] = e := List.getElem_idxOf hk
  conv_lhs => rw [← List.take_append_drop (rk e + 1) (Lay.es A)]
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro f hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    rw [List.getElem_drop]
    simp only [decide_eq_true_eq, not_le]
    have hj' : rk e + 1 + j < (Lay.es A).length := by simp at hj; omega
    have h := (es_lt_iff hk hj').mpr (by omega)
    rwa [he] at h
  · intro f hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    rw [List.getElem_take]
    simp only [decide_eq_true_eq]
    have hj' : j < (Lay.es A).length := by simp at hj; omega
    have h := (es_le_iff hj' hk).mpr (by simp at hj; omega)
    rwa [he] at h

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem run_elemD (κ : Kind) {ρ : ℕ} (hρ : ρ < 8) (k : Fin 4) {d : ℕ} (hd : d < 4)
    (hkd : k.val < d) (v : Fin 4 → A) :
    Lay.run (elemD κ ρ k ⟨d, hd⟩) d v = numToks κ (nm ρ (v k)) := by
  have hkne : k ≠ ⟨d, hd⟩ := fun h => by rw [h] at hkd; simp at hkd
  have hcond : ∀ f : A, (fLe ⟨d, hd⟩ k).Realize (Function.update v ⟨d, hd⟩ f) ↔ f ≤ v k := by
    intro f
    rw [realize_fLe, Function.update_self, Function.update_of_ne hkne]
  have hbit : ∀ f : A, Lay.bitE (BitS.eq ⟨d, hd⟩ k) (Function.update v ⟨d, hd⟩ f) =
      decide (f = v k) := by
    intro f
    simp [Lay.bitE, Function.update_of_ne hkne]
  have hloop : Lay.run (Lay.each (fLe ⟨d, hd⟩ k) (Lay.tok κ (.eq ⟨d, hd⟩ k))) d v =
      ((Lay.es A).take (rk (v k) + 1)).map fun f => (κ, decide (f = v k)) := by
    rw [run_each hd]
    simp only [Lay.run, hcond, hbit, filter_le_take]
    exact flatMap_single _ _
  simp only [elemD, run_seqL, List.flatMap_cons, run_bitTok, List.flatMap_nil, List.append_nil,
    hloop]
  unfold numToks nm bitsOf
  rw [numSize_nm hρ]
  set r := rk (v k)
  have hr : r < (Lay.es A).length := rk_lt (v k)
  have hvk : (Lay.es A)[r] = v k := List.getElem_idxOf hr
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, testBit_nm hρ]
    rcases Nat.lt_or_ge i 3 with hi | hi
    · rw [if_pos hi]
      interval_cases i <;> rfl
    · rw [if_neg (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map,
        List.getElem_take, Prod.mk.injEq, true_and]
      rw [show j + 3 - 3 = j by omega]
      have hjl : j < (Lay.es A).length := by simp at h1; omega
      have key := List.Nodup.getElem_inj_iff els_nodup (i := j) (j := r) (hi := hjl) (hj := hr)
      rw [hvk] at key
      simp only [decide_eq_decide]
      exact key

end Sem

end LayR

end FCD
