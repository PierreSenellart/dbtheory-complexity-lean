import Proof.Core
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Logics.Propositional.CNF.ModelCount

/-!
# From CNF formulas to monotone clauses given by triples

Every literal `(x, b)` of the formula becomes the monotone variable `pair (idx x) b`; each clause
`j` becomes a positive clause `pair 0 j`, and for each variable index `i` the positive clause
`pair 1 i` and the negative clause `pair 2 i` say that `pair i 1` and `pair i 0` are complementary.
-/

namespace Proof

open Cslib.Logic.PL Setup

/-- Replace a formula with an empty clause by a fixed unsatisfiable formula without one. -/
def pre (φ : CNF ℕ) : CNF ℕ :=
  if φ.any (fun c => c.isEmpty) then [[(0, true)], [(0, false)]] else φ

def gadget (i : ℕ) : List Trip :=
  [(Nat.pair 1 i, Nat.pair i 1, 1), (Nat.pair 1 i, Nat.pair i 0, 1),
   (Nat.pair 2 i, Nat.pair i 1, 0), (Nat.pair 2 i, Nat.pair i 0, 0)]

def triplesOf (ψ : CNF ℕ) : List Trip :=
  (ψ.zipIdx.flatMap fun p => p.1.map fun l =>
      (Nat.pair 0 p.2, Nat.pair (ψ.distinctVars.idxOf l.1) l.2.toNat, 1)) ++
    (List.range (ψ.distinctVars.length + 1)).flatMap gadget

theorem mem_zipIdx_iff' {α : Type*} {l : List α} {a : α} {i : ℕ} :
    (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]

theorem mem_triplesOf {ψ : CNF ℕ} {t : Trip} :
    t ∈ triplesOf ψ ↔
      (∃ j, ∃ hj : j < ψ.length, ∃ l ∈ ψ[j],
        t = (Nat.pair 0 j, Nat.pair (ψ.distinctVars.idxOf l.1) l.2.toNat, 1)) ∨
      ∃ i < ψ.distinctVars.length + 1, t ∈ gadget i := by
  unfold triplesOf
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  simp only [List.mem_range]
  apply or_congr_left
  constructor
  · rintro ⟨⟨c, j⟩, hp, ht⟩
    obtain ⟨hj, rfl⟩ := mem_zipIdx_iff'.1 hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
    exact ⟨j, hj, l, hl, rfl⟩
  · rintro ⟨j, hj, l, hl, rfl⟩
    exact ⟨(ψ[j], j), mem_zipIdx_iff'.2 ⟨hj, rfl⟩, List.mem_map.2 ⟨l, hl, rfl⟩⟩

theorem mem_gadget {i : ℕ} {t : Trip} :
    t ∈ gadget i ↔ t = (Nat.pair 1 i, Nat.pair i 1, 1) ∨ t = (Nat.pair 1 i, Nat.pair i 0, 1) ∨
      t = (Nat.pair 2 i, Nat.pair i 1, 0) ∨ t = (Nat.pair 2 i, Nat.pair i 0, 0) := by
  simp [gadget]

def sgn (c : ℕ) : ℕ := if c.unpair.1 = 2 then 0 else 1

theorem sign_eq {ψ : CNF ℕ} {t : Trip} (ht : t ∈ triplesOf ψ) : t.2.2 = sgn t.1 := by
  rcases mem_triplesOf.1 ht with ⟨j, hj, l, hl, rfl⟩ | ⟨i, hi, hg⟩
  · simp [sgn]
  · rcases mem_gadget.1 hg with rfl | rfl | rfl | rfl <;> simp [sgn]

theorem idx_lt {ψ : CNF ℕ} {j : ℕ} (hj : j < ψ.length) {l : Literal ℕ} (hl : l ∈ ψ[j]) :
    ψ.distinctVars.idxOf l.1 < ψ.distinctVars.length := by
  apply List.idxOf_lt_length_iff.2
  rw [CNF.mem_distinctVars]
  exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨ψ[j], List.getElem_mem hj, hl⟩, rfl⟩

theorem gadget_has {i : ℕ} {b s : ℕ} (hb : b = 0 ∨ b = 1) (hs : s = 0 ∨ s = 1) :
    ∃ t' ∈ gadget i, t'.2.1 = Nat.pair i b ∧ t'.2.2 = s := by
  rcases hb with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [gadget]

theorem tripsOK (ψ : CNF ℕ) : TripsOK (triplesOf ψ) where
  sign t ht := by
    rw [sign_eq ht]
    unfold sgn
    split_ifs <;> simp
  clause_sign t ht t' ht' h := by rw [sign_eq ht, sign_eq ht', h]
  both t ht s hs := by
    have key : ∃ i < ψ.distinctVars.length + 1, ∃ b, (b = 0 ∨ b = 1) ∧ t.2.1 = Nat.pair i b := by
      rcases mem_triplesOf.1 ht with ⟨j, hj, l, hl, rfl⟩ | ⟨i, hi, hg⟩
      · refine ⟨_, Nat.lt_succ_of_lt (idx_lt hj hl), l.2.toNat, ?_, rfl⟩
        cases l.2 <;> simp
      · refine ⟨i, hi, ?_⟩
        rcases mem_gadget.1 hg with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨i, hi, b, hb, hv⟩ := key
    obtain ⟨t', ht', h1, h2⟩ := gadget_has (i := i) hb hs
    exact ⟨t', mem_triplesOf.2 (.inr ⟨i, hi, ht'⟩), h1.trans hv.symm, h2⟩

theorem triplesOf_ne_nil (ψ : CNF ℕ) : triplesOf ψ ≠ [] := by
  intro h
  have : (Nat.pair 1 0, Nat.pair 0 1, 1) ∈ triplesOf ψ :=
    mem_triplesOf.2 (.inr ⟨0, by omega, by simp [gadget]⟩)
  rw [h] at this
  simp at this

theorem getD_idxOf {V : List ℕ} {x : ℕ} (hx : x ∈ V) : V.getD (V.idxOf x) 0 = x := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hx)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 hx)

theorem msat_iff {ψ : CNF ℕ} (hne : ∀ c ∈ ψ, c ≠ []) :
    ψ.Satisfiable ↔ ∃ α, MSat (triplesOf ψ) α := by
  set V := ψ.distinctVars with hV
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    let α : ℕ → Bool := fun w => σ (V.getD w.unpair.1 0) == (w.unpair.2 == 1)
    refine ⟨α, fun t ht => ?_⟩
    rcases mem_triplesOf.1 ht with ⟨j, hj, l0, hl0, rfl⟩ | ⟨i, hi, hg⟩
    · obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff σ _).1 (hσ _ (List.getElem_mem hj))
      refine ⟨_, mem_triplesOf.2 (.inl ⟨j, hj, l, hl, rfl⟩), rfl, ?_⟩
      unfold Lit
      simp only [iff_true, α, Nat.unpair_pair]
      have hmem : l.1 ∈ V := by
        rw [hV, CNF.mem_distinctVars]
        exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨ψ[j], List.getElem_mem hj, hl⟩, rfl⟩
      rw [getD_idxOf hmem, hlt]
      cases l.2 <;> simp
    · have hg' := fun t' (h : t' ∈ gadget i) => mem_triplesOf.2 (.inr ⟨i, hi, h⟩)
      have hα1 : α (Nat.pair i 1) = σ (V.getD i 0) := by simp [α]
      have hα0 : α (Nat.pair i 0) = !σ (V.getD i 0) := by simp [α]
      have pos : ∃ t' ∈ triplesOf ψ, t'.1 = Nat.pair 1 i ∧ Lit α t' := by
        cases hx : σ (V.getD i 0)
        · refine ⟨(Nat.pair 1 i, Nat.pair i 0, 1), hg' _ (by simp [gadget]), rfl, ?_⟩
          show (α (Nat.pair i 0) = true ↔ (1 : ℕ) = 1)
          rw [hα0, hx]
          decide
        · refine ⟨(Nat.pair 1 i, Nat.pair i 1, 1), hg' _ (by simp [gadget]), rfl, ?_⟩
          show (α (Nat.pair i 1) = true ↔ (1 : ℕ) = 1)
          rw [hα1, hx]
          decide
      have neg : ∃ t' ∈ triplesOf ψ, t'.1 = Nat.pair 2 i ∧ Lit α t' := by
        cases hx : σ (V.getD i 0)
        · refine ⟨(Nat.pair 2 i, Nat.pair i 1, 0), hg' _ (by simp [gadget]), rfl, ?_⟩
          show (α (Nat.pair i 1) = true ↔ (0 : ℕ) = 1)
          rw [hα1, hx]
          decide
        · refine ⟨(Nat.pair 2 i, Nat.pair i 0, 0), hg' _ (by simp [gadget]), rfl, ?_⟩
          show (α (Nat.pair i 0) = true ↔ (0 : ℕ) = 1)
          rw [hα0, hx]
          decide
      rcases mem_gadget.1 hg with rfl | rfl | rfl | rfl
      exacts [pos, pos, neg, neg]
  · rintro ⟨α, hα⟩
    refine ⟨fun x => α (Nat.pair (V.idxOf x) 1), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ (hne _ hc)
    obtain ⟨t', ht', hc', hlit⟩ := hα _ (mem_triplesOf.2 (.inl ⟨j, hj, l0, hl0, rfl⟩))
    rcases mem_triplesOf.1 ht' with ⟨j', hj', l, hl, rfl⟩ | ⟨i, hi, hg⟩
    · simp only [Nat.pair_eq_pair, true_and] at hc'
      subst hc'
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hl, ?_⟩
      unfold Lit at hlit
      simp only [iff_true] at hlit
      cases hb : l.2
      · -- the negative gadget of the variable
        rw [hb] at hlit
        simp only [Bool.toNat_false] at hlit
        set i := V.idxOf l.1
        have hi : i < V.length + 1 := Nat.lt_succ_of_lt (idx_lt hj' hl)
        obtain ⟨t'', ht'', hc'', hlit''⟩ := hα (Nat.pair 2 i, Nat.pair i 1, 0)
          (mem_triplesOf.2 (.inr ⟨i, hi, by simp [gadget]⟩))
        have hs'' : t''.2.2 = 0 := by rw [sign_eq ht'', hc'']; simp [sgn]
        unfold Lit at hlit''
        rw [hs''] at hlit''
        simp only [zero_ne_one, iff_false, Bool.not_eq_true] at hlit''
        rcases mem_triplesOf.1 ht'' with ⟨j'', _, _, _, rfl⟩ | ⟨i'', _, hg''⟩
        · simp [Nat.pair_eq_pair] at hc''
        · rcases mem_gadget.1 hg'' with rfl | rfl | rfl | rfl <;>
            simp only [Nat.pair_eq_pair] at hc'' <;> simp at hc''
          · rw [hc''] at hlit''
            simpa using hlit''
          · rw [hc''] at hlit''
            simp only at hlit''
            rw [hlit] at hlit''
            exact absurd hlit'' (by simp)
      · rw [hb] at hlit
        simpa using hlit
    · rcases mem_gadget.1 hg with rfl | rfl | rfl | rfl <;> simp [Nat.pair_eq_pair] at hc'

theorem pre_ne_nil (φ : CNF ℕ) : ∀ c ∈ pre φ, c ≠ [] := by
  unfold pre
  split_ifs with h
  · simp
  · intro c hc hcn
    apply h
    rw [List.any_eq_true]
    exact ⟨c, hc, by simp [hcn]⟩

theorem sat_pre (φ : CNF ℕ) : (pre φ).Satisfiable ↔ φ.Satisfiable := by
  unfold pre
  split_ifs with h
  · constructor
    · rintro ⟨σ, hσ⟩
      simp [CNF.eval, Clause.eval, Literal.eval] at hσ
    · rintro ⟨σ, hσ⟩
      rw [List.any_eq_true] at h
      obtain ⟨c, hc, hce⟩ := h
      rw [CNF.eval_eq_true_iff] at hσ
      have := hσ c hc
      simp only [List.isEmpty_iff] at hce
      subst hce
      simp at this
  · exact Iff.rfl

end Proof
