import Proof.Hard.Defs
import Proof.Tree

/-!
# The hardness reduction: basic lemmas

Decoding the database, inverting rule applications, and the semantics of quantifier prefixes.
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

variable (x : List (ℕ × ℕ) × CNF ℕ)

/-! ### Constants -/

theorem qc_inj {a b : ℕ} : qc a = qc b ↔ a = b := by unfold qc; omega
theorem cc_inj {a b : ℕ} : cc a = cc b ↔ a = b := by unfold cc; omega
theorem qc_ne_cc (a b : ℕ) : qc a ≠ cc b := by unfold qc cc; omega
theorem bitc_inj {a b : Bool} : bitc a = bitc b ↔ a = b := by cases a <;> cases b <;> simp [bitc]
@[simp] theorem bitc_false : bitc false = 0 := rfl
@[simp] theorem bitc_true : bitc true = 1 := rfl
theorem qc_ne_zero (a : ℕ) : qc a ≠ 0 := by unfold qc; omega
theorem qc_ne_one (a : ℕ) : qc a ≠ 1 := by unfold qc; omega
theorem cc_ne_zero (a : ℕ) : cc a ≠ 0 := by unfold cc; omega
theorem cc_ne_one (a : ℕ) : cc a ≠ 1 := by unfold cc; omega

/-! ### `lastIdx` -/

theorem lastIdx_lt : ∀ {L : List ℕ} {v k : ℕ}, lastIdx L v = some k → k < L.length
  | [], _, _, h => by simp [lastIdx] at h
  | w :: L, v, k, h => by
    simp only [lastIdx] at h
    split at h
    · rename_i k' hk'
      cases h; have := lastIdx_lt hk'; simp; omega
    · split at h <;> simp_all <;> omega

theorem lastIdx_isSome_iff : ∀ {L : List ℕ} {v : ℕ}, (lastIdx L v).isSome ↔ v ∈ L
  | [], _ => by simp [lastIdx]
  | w :: L, v => by
    simp only [lastIdx, List.mem_cons]
    have ih := @lastIdx_isSome_iff L v
    split
    · rename_i k hk; simp_all
    · rename_i hk
      rw [hk] at ih
      split <;> simp_all [eq_comm]

theorem lastIdx_append_singleton : ∀ (L : List ℕ) (w v : ℕ),
    lastIdx (L ++ [w]) v = if w = v then some L.length else lastIdx L v
  | [], w, v => by simp [lastIdx]
  | u :: L, w, v => by
    simp only [List.cons_append, lastIdx, lastIdx_append_singleton L w v]
    by_cases hw : w = v
    · simp [hw]
    · simp only [hw, if_false]

/-- The assignment of the variables after the quantifiers of `L`, the quantifier at position `k`
setting its variable to `α k`; unquantified variables are `false`. -/
def sig (L : List ℕ) (α : ℕ → Bool) (v : ℕ) : Bool := (lastIdx L v).elim false α

theorem sig_nil (α : ℕ → Bool) : sig [] α = fun _ => false := by
  funext v; simp [sig, lastIdx]

theorem sig_append_singleton (L : List ℕ) (w : ℕ) (α : ℕ → Bool) :
    sig (L ++ [w]) α = Function.update (sig L α) w (α L.length) := by
  funext v
  simp only [sig, lastIdx_append_singleton]
  by_cases hw : w = v
  · subst hw; simp
  · rw [if_neg hw, Function.update_of_ne (Ne.symm hw)]; rfl

theorem sig_congr {L : List ℕ} {α β : ℕ → Bool} (h : ∀ k < L.length, α k = β k) :
    sig L α = sig L β := by
  funext v
  simp only [sig]
  rcases hk : lastIdx L v with _ | k
  · rfl
  · exact h k (lastIdx_lt hk)

/-! ### The semantics of the check chain and of the quantifier prefix -/

/-- The value of a literal under the assignment of positions `α`, if its variable is
quantified. -/
def litVal (α : ℕ → Bool) (l : Literal ℕ) : Option Bool :=
  (lastIdx (qs x.1) l.1).map fun k => α k == l.2

/-- The semantics of a node `K(cc t, f)` of the check chain. -/
def chainSem (α : ℕ → Bool) : List (Option (Literal ℕ)) → Bool → Prop
  | [], f => f = false
  | some l :: rest, f => ∃ b, litVal x α l = some b ∧ chainSem α rest (f || b)
  | none :: rest, f => f = true ∧ chainSem α rest false

/-- The semantics of a node `Q(qc i)`, with `d` positions left before the dummy position. -/
def sv : ℕ → ℕ → (ℕ → Bool) → Prop
  | 0, i, α => ∃ b, chainSem x (Function.update α i b) (items x.2) false
  | d + 1, i, α => if i % 2 = 0 then ∃ b, sv d (i + 1) (Function.update α i b)
      else ∀ b, sv d (i + 1) (Function.update α i b)

/-- All literals are quantified. -/
def AllBound : Prop := ∀ c ∈ x.2, ∀ l ∈ c, l.1 ∈ qs x.1

theorem litVal_eq {α : ℕ → Bool} {l : Literal ℕ} (hl : l.1 ∈ qs x.1) :
    litVal x α l = some (Literal.eval (sig (qs x.1) α) l) := by
  have h := (lastIdx_isSome_iff (L := qs x.1) (v := l.1)).2 hl
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  simp [litVal, Literal.eval, sig, hk]

theorem chainSem_clause (α : ℕ → Bool) (rest : List (Option (Literal ℕ))) :
    ∀ (c : Clause ℕ) (f : Bool), chainSem x α (c.map some ++ [none] ++ rest) f ↔
      (∀ l ∈ c, l.1 ∈ qs x.1) ∧ (f = true ∨ Clause.eval (sig (qs x.1) α) c = true) ∧
        chainSem x α rest false
  | [], f => by simp [chainSem, Clause.eval]
  | l :: c, f => by
    simp only [List.map_cons, List.cons_append, chainSem, chainSem_clause α rest c]
    constructor
    · rintro ⟨b, hb, h1, h2, h3⟩
      have hl : l.1 ∈ qs x.1 := by
        by_contra hl
        rw [← lastIdx_isSome_iff] at hl
        simp [litVal, Option.not_isSome_iff_eq_none.1 hl] at hb
      rw [litVal_eq x hl] at hb
      simp only [Option.some.injEq] at hb
      subst hb
      refine ⟨?_, ?_, h3⟩
      · intro l' hl'
        rcases List.mem_cons.1 hl' with rfl | hl'
        · exact hl
        · exact h1 l' hl'
      · simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at h2 ⊢
        cases f <;> simp_all
    · rintro ⟨h1, h2, h3⟩
      have hl := h1 l (by simp)
      refine ⟨_, litVal_eq x hl, fun l' hl' => h1 l' (by simp [hl']), ?_, h3⟩
      simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at h2 ⊢
      cases f <;> simp_all

theorem chainSem_items (α : ℕ → Bool) : ∀ ψ : CNF ℕ,
    chainSem x α (items ψ) false ↔
      (∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ qs x.1) ∧ CNF.eval (sig (qs x.1) α) ψ = true
  | [] => by simp [items, chainSem, CNF.eval]
  | c :: ψ => by
    have : items (c :: ψ) = c.map some ++ [none] ++ items ψ := by simp [items]
    rw [this, chainSem_clause, chainSem_items α ψ]
    simp only [List.mem_cons, forall_eq_or_imp, CNF.eval, List.all_cons, Bool.and_eq_true,
      Bool.false_eq_true, false_or]
    tauto

theorem chainSem_update_n2 (α : ℕ → Bool) (b : Bool) :
    chainSem x (Function.update α (2 * x.1.length) b) (items x.2) false ↔
      chainSem x α (items x.2) false := by
  rw [chainSem_items, chainSem_items]
  have : sig (qs x.1) (Function.update α (2 * x.1.length) b) = sig (qs x.1) α := by
    apply sig_congr
    intro k hk
    have : (qs x.1).length = 2 * x.1.length := QBF.length_roundVars _
    rw [Function.update_of_ne (by omega)]
  rw [this]

theorem qs_take (m : ℕ) : (qs x.1).take (2 * m) = qs (x.1.take m, x.2).1 := by
  simp only [qs, QBF.roundVars]
  induction x.1 generalizing m with
  | nil => simp
  | cons p ps ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]
      simp [ih m]

/-- **The quantifier prefix**: the semantics of `Q(qc (2m))` is the truth of the remaining rounds
under the assignment of the first `m` rounds. -/
theorem sv_iff : ∀ (r m : ℕ), m + r = x.1.length → ∀ α : ℕ → Bool,
    (sv x (2 * r) (2 * m) α ↔ AllBound x ∧
      (QBF.rounds (x.1.drop m) (QBF.ofCNF x.2)).eval (sig ((qs x.1).take (2 * m)) α) = true)
  | 0, m, hm, α => by
    have hm' : m = x.1.length := by omega
    subst hm'
    have hlen : (qs x.1).length = 2 * x.1.length := QBF.length_roundVars _
    simp only [Nat.mul_zero, sv, chainSem_update_n2, exists_const]
    simp only [List.drop_length, QBF.rounds, List.foldr_nil, QBF.eval_ofCNF,
      List.take_of_length_le (le_of_eq hlen), AllBound, chainSem_items]
  | r + 1, m, hm, α => by
    have hlen : (qs x.1).length = 2 * x.1.length := QBF.length_roundVars _
    obtain ⟨p, hp⟩ : ∃ p, x.1[m]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hdrop : x.1.drop m = p :: x.1.drop (m + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr
      simp [List.getElem?_eq_getElem (show m < x.1.length by omega)] at hp
      exact hp
    have htake : (qs x.1).take (2 * (m + 1)) = (qs x.1).take (2 * m) ++ [p.1] ++ [p.2] := by
      rw [qs_take, qs_take]
      simp only [qs, QBF.roundVars, List.take_succ, hp, Option.toList_some, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      rfl
    have hlen2 : ((qs x.1).take (2 * m)).length = 2 * m := by
      rw [List.length_take]; omega
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring]
    simp only [sv, show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
      if_true, show ¬ (1 = 0) from by omega, if_false]
    rw [hdrop]
    simp only [QBF.rounds, List.foldr_cons, QBF.eval_ex_eq_true_iff, QBF.eval_all_eq_true_iff]
    have key : ∀ b1 b2, sv x (2 * r) (2 * m + 1 + 1)
        (Function.update (Function.update α (2 * m) b1) (2 * m + 1) b2) ↔
        AllBound x ∧ (List.foldr (fun p ψ => QBF.ex p.1 (QBF.all p.2 ψ)) (QBF.ofCNF x.2)
          (x.1.drop (m + 1))).eval
          (Function.update (Function.update (sig ((qs x.1).take (2 * m)) α) p.1 b1) p.2 b2)
          = true := by
      intro b1 b2
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sv_iff r (m + 1) (by omega)]
      congr! 3
      rw [htake, sig_append_singleton, sig_append_singleton, List.length_append, hlen2]
      simp only [List.length_singleton, Function.update_self]
      rw [Function.update_of_ne (show 2 * m ≠ 2 * m + 1 by omega), Function.update_self]
      congr 2
      apply sig_congr
      intro k hk
      rw [hlen2] at hk
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    simp only [key]
    constructor
    · rintro ⟨b1, h⟩
      exact ⟨(h false).1, b1, fun b2 => (h b2).2⟩
    · rintro ⟨hb, b1, h⟩
      exact ⟨b1, fun b2 => ⟨hb, h b2⟩⟩

theorem mem_TQBFCNF_iff_sv (α : ℕ → Bool) :
    x ∈ TQBFCNF ↔ sv x (2 * x.1.length) 0 α := by
  rw [show (0 : ℕ) = 2 * 0 from rfl, sv_iff x x.1.length 0 (by omega)]
  simp only [List.drop_zero, Nat.mul_zero, List.take_zero, sig_nil, TQBFCNF, TQBF,
    Set.mem_setOf_eq, QBF.closed_rounds_ofCNF_iff, AllBound, qs]

end Hard
