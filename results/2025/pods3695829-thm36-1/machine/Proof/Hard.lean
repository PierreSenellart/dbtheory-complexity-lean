import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SubsetSum

/-!
# NP-hardness: a reduction from subset sum to `WhyMultiplicity_ALL[Q]` for a fixed linear query
-/

open Turing.MultiTapeTM Cslib.Complexity
open Problem

namespace Proof.Hard

def pAns : Pred := ⟨0, 0⟩
def pS : Pred := ⟨1, 1⟩
def pIn : Pred := ⟨2, 1⟩
def pOut : Pred := ⟨3, 1⟩
def pStart : Pred := ⟨4, 1⟩
def pItem : Pred := ⟨5, 1⟩
def pTok : Pred := ⟨6, 0⟩
def pNext : Pred := ⟨7, 2⟩
def pLast : Pred := ⟨8, 1⟩

def r0 : Rule := ⟨⟨pAns, []⟩, [⟨pStart, [0]⟩, ⟨pS, [0]⟩]⟩
def r1 : Rule := ⟨⟨pS, [0]⟩, [⟨pIn, [0]⟩]⟩
def r2 : Rule := ⟨⟨pS, [0]⟩, [⟨pOut, [0]⟩]⟩
def r3 : Rule := ⟨⟨pIn, [0]⟩, [⟨pItem, [0]⟩, ⟨pTok, []⟩, ⟨pIn, [0]⟩]⟩
def r4 : Rule := ⟨⟨pOut, [0]⟩, [⟨pItem, [0]⟩, ⟨pOut, [0]⟩]⟩
def r5 : Rule := ⟨⟨pIn, [0]⟩, [⟨pItem, [0]⟩, ⟨pNext, [0, 1]⟩, ⟨pS, [1]⟩]⟩
def r6 : Rule := ⟨⟨pOut, [0]⟩, [⟨pItem, [0]⟩, ⟨pNext, [0, 1]⟩, ⟨pS, [1]⟩]⟩
def r7 : Rule := ⟨⟨pS, [0]⟩, [⟨pLast, [0]⟩, ⟨pTok, []⟩]⟩

def prog : Program := [r0, r1, r2, r3, r4, r5, r6, r7]

def query : Query := ⟨prog, pAns⟩

theorem query_wf : query.WellFormed := by
  refine ⟨?_, ⟨r0, by simp [query, prog], rfl⟩⟩
  simp only [query, prog, List.mem_cons, List.not_mem_nil, or_false]
  rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    refine ⟨by simp [r0, r1, r2, r3, r4, r5, r6, r7], ?_, ?_, ?_⟩ <;>
    simp [r0, r1, r2, r3, r4, r5, r6, r7, RAtom.WellFormed, pAns, pS, pIn, pOut, pStart, pItem,
      pTok, pNext, pLast]

theorem idb_prog (p : Pred) : idb prog p ↔ p = pAns ∨ p = pS ∨ p = pIn ∨ p = pOut := by
  simp only [idb, prog, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨σ, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp [r0, r1, r2, r3, r4, r5, r6, r7]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨r0, by simp, rfl⟩
    · exact ⟨r1, by simp, rfl⟩
    · exact ⟨r3, by simp, rfl⟩
    · exact ⟨r4, by simp, rfl⟩

theorem query_linear : query.prog.Linear := by
  intro σ hσ i j hi hj
  simp only [query, prog, List.mem_cons, List.not_mem_nil, or_false] at hσ
  change idb prog _ at hi hj
  rw [idb_prog] at hi hj
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    simp_all [r0, r1, r2, r3, r4, r5, r6, r7, pAns, pS, pIn, pOut, pStart, pItem, pTok, pNext, pLast]


/-! ### The reduction -/

def start0 : Fact := ⟨pStart, [0]⟩
def item (i : ℕ) : Fact := ⟨pItem, [i]⟩
def next (i : ℕ) : Fact := ⟨pNext, [i, i + 1]⟩
def last (n : ℕ) : Fact := ⟨pLast, [n]⟩
def tok : Fact := ⟨pTok, []⟩

def db (x : SubsetSumInstance) : List Fact :=
  start0 :: (List.range x.numbers.length).map item ++
    (List.range x.numbers.length).map next ++ [last x.numbers.length, tok]

def bag (x : SubsetSumInstance) : List (Fact × ℕ) :=
  (start0, 1) :: (last x.numbers.length, 1) :: (tok, x.target + 1) ::
    (x.numbers.zipIdx.map (fun p => (item p.2, p.1 + 1)) ++
      (List.range x.numbers.length).map (fun i => (next i, 1)))

def red (x : SubsetSumInstance) : Instance := ⟨db x, [], bag x⟩

theorem mem_db {x : SubsetSumInstance} {f : Fact} :
    f ∈ db x ↔ f = start0 ∨ (∃ i < x.numbers.length, f = item i) ∨
      (∃ i < x.numbers.length, f = next i) ∨ f = last x.numbers.length ∨ f = tok := by
  simp only [db, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false]
  constructor <;> intro h <;> aesop

theorem sch_prog (p : Pred) : sch prog p ↔ p = pAns ∨ p = pS ∨ p = pIn ∨ p = pOut ∨ p = pStart ∨
    p = pItem ∨ p = pTok ∨ p = pNext ∨ p = pLast := by
  simp only [sch, prog, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨σ, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl), h⟩ <;>
      simp [r0, r1, r2, r3, r4, r5, r6, r7] at h <;> aesop
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨r0, by simp, Or.inl rfl⟩
    · exact ⟨r1, by simp, Or.inl rfl⟩
    · exact ⟨r3, by simp, Or.inl rfl⟩
    · exact ⟨r4, by simp, Or.inl rfl⟩
    · exact ⟨r0, by simp, Or.inr ⟨⟨pStart, [0]⟩, by simp [r0], rfl⟩⟩
    · exact ⟨r3, by simp, Or.inr ⟨⟨pItem, [0]⟩, by simp [r3], rfl⟩⟩
    · exact ⟨r3, by simp, Or.inr ⟨⟨pTok, []⟩, by simp [r3], rfl⟩⟩
    · exact ⟨r5, by simp, Or.inr ⟨⟨pNext, [0, 1]⟩, by simp [r5], rfl⟩⟩
    · exact ⟨r7, by simp, Or.inr ⟨⟨pLast, [0]⟩, by simp [r7], rfl⟩⟩

theorem inDom_db {x : SubsetSumInstance} {i : ℕ} (hi : i ≤ x.numbers.length) :
    inDom (db x) i := by
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · exact ⟨item i, mem_db.2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)), by simp [item]⟩
  · exact ⟨last _, mem_db.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [last]⟩

/-! ### Forward direction: a subset gives a proof tree -/

def lf (f : Fact) : PTree := .node f []

@[simp] theorem label_node (α : Fact) (cs : List PTree) : (PTree.node α cs).label = α := rfl

def loopIn (i : ℕ) : ℕ → PTree → PTree
  | 0, sub => .node ⟨pIn, [i]⟩ [lf (item i), lf (next i), sub]
  | k + 1, sub => .node ⟨pIn, [i]⟩ [lf (item i), lf tok, loopIn i k sub]

def loopOut (i : ℕ) : ℕ → PTree → PTree
  | 0, sub => .node ⟨pOut, [i]⟩ [lf (item i), lf (next i), sub]
  | k + 1, sub => .node ⟨pOut, [i]⟩ [lf (item i), loopOut i k sub]

def build (a : ℕ → ℕ) (b : ℕ → Bool) (i : ℕ) : ℕ → PTree
  | 0 => .node ⟨pS, [i]⟩ [lf (last i), lf tok]
  | m + 1 => .node ⟨pS, [i]⟩
      [if b i then loopIn i (a i) (build a b (i + 1) m) else loopOut i (a i) (build a b (i + 1) m)]

def root (a : ℕ → ℕ) (b : ℕ → Bool) (n : ℕ) : PTree :=
  .node ⟨pAns, []⟩ [lf start0, build a b 0 n]

theorem isProofTree_lf {x : SubsetSumInstance} {f : Fact} (hf : f ∈ db x) :
    IsProofTree prog (db x) (lf f) := by
  refine .leaf f ⟨?_, ?_, fun c hc => ⟨f, hf, hc⟩⟩ hf
  · rw [mem_db] at hf
    rw [sch_prog]
    rcases hf with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | rfl | rfl <;>
      simp [start0, item, next, last, tok]
  · rw [mem_db] at hf
    rcases hf with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | rfl | rfl <;>
      simp [start0, item, next, last, tok, pStart, pItem, pNext, pLast, pTok]

theorem mem_prog {σ : Rule} : σ ∈ prog ↔ σ = r0 ∨ σ = r1 ∨ σ = r2 ∨ σ = r3 ∨ σ = r4 ∨ σ = r5 ∨
    σ = r6 ∨ σ = r7 := by
  simp [prog]

theorem inBase_unary {x : SubsetSumInstance} {p : Pred} (hp : sch prog p) (hp1 : p.arity = 1)
    {i : ℕ} (hi : i ≤ x.numbers.length) : inBase prog (db x) ⟨p, [i]⟩ :=
  ⟨hp, by simp [hp1], by simpa using inDom_db hi⟩

theorem isProofTree_loopIn {x : SubsetSumInstance} {i : ℕ} (hi : i < x.numbers.length)
    {sub : PTree} (hsub : IsProofTree prog (db x) sub) (hl : sub.label = ⟨pS, [i + 1]⟩) :
    ∀ k, IsProofTree prog (db x) (loopIn i k sub) := by
  have hb : inBase prog (db x) ⟨pIn, [i]⟩ :=
    inBase_unary ((sch_prog _).2 (by simp)) rfl hi.le
  have hitem : IsProofTree prog (db x) (lf (item i)) :=
    isProofTree_lf (mem_db.2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  intro k
  induction k with
  | zero =>
    refine .step _ _ r5 (i + ·) hb (by simp) (by simp [prog]) (by simp [r5, RAtom.inst]) ?_ ?_
    · simp [r5, RAtom.inst, lf, hl, item, next]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hitem
      · exact isProofTree_lf (mem_db.2 (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
      · exact hsub
  | succ k ih =>
    refine .step _ _ r3 (i + ·) hb (by simp) (by simp [prog]) (by simp [r3, RAtom.inst]) ?_ ?_
    · simp [r3, RAtom.inst, lf, item, tok]
      cases k <;> rfl
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hitem
      · exact isProofTree_lf (mem_db.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact ih

theorem isProofTree_loopOut {x : SubsetSumInstance} {i : ℕ} (hi : i < x.numbers.length)
    {sub : PTree} (hsub : IsProofTree prog (db x) sub) (hl : sub.label = ⟨pS, [i + 1]⟩) :
    ∀ k, IsProofTree prog (db x) (loopOut i k sub) := by
  have hb : inBase prog (db x) ⟨pOut, [i]⟩ :=
    inBase_unary ((sch_prog _).2 (by simp)) rfl hi.le
  have hitem : IsProofTree prog (db x) (lf (item i)) :=
    isProofTree_lf (mem_db.2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  intro k
  induction k with
  | zero =>
    refine .step _ _ r6 (i + ·) hb (by simp) (by simp [prog]) (by simp [r6, RAtom.inst]) ?_ ?_
    · simp [r6, RAtom.inst, lf, hl, item, next]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hitem
      · exact isProofTree_lf (mem_db.2 (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
      · exact hsub
  | succ k ih =>
    refine .step _ _ r4 (i + ·) hb (by simp) (by simp [prog]) (by simp [r4, RAtom.inst]) ?_ ?_
    · simp [r4, RAtom.inst, lf, item]
      cases k <;> rfl
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hitem
      · exact ih

theorem label_build (a : ℕ → ℕ) (b : ℕ → Bool) (i m : ℕ) :
    (build a b i m).label = ⟨pS, [i]⟩ := by
  cases m <;> rfl

theorem label_loopIn (i k : ℕ) (sub : PTree) : (loopIn i k sub).label = ⟨pIn, [i]⟩ := by
  cases k <;> rfl

theorem label_loopOut (i k : ℕ) (sub : PTree) : (loopOut i k sub).label = ⟨pOut, [i]⟩ := by
  cases k <;> rfl

theorem isProofTree_build {x : SubsetSumInstance} (a : ℕ → ℕ) (b : ℕ → Bool) :
    ∀ m i, i + m = x.numbers.length → IsProofTree prog (db x) (build a b i m) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp only [Nat.add_zero] at hi
    subst hi
    refine .step _ _ r7 (x.numbers.length + ·) (inBase_unary ((sch_prog _).2 (by simp)) rfl le_rfl)
      (by simp) (by simp [prog]) (by simp [r7, RAtom.inst]) ?_ ?_
    · simp [r7, RAtom.inst, lf, last, tok]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact isProofTree_lf (mem_db.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact isProofTree_lf (mem_db.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | succ m ih =>
    intro i hi
    have hi' : i < x.numbers.length := by omega
    have hsub := ih (i + 1) (by omega)
    have hb : inBase prog (db x) ⟨pS, [i]⟩ :=
      inBase_unary ((sch_prog _).2 (by simp)) rfl hi'.le
    simp only [build]
    cases hbi : b i
    · refine .step _ _ r2 (i + ·) hb (by simp) (by simp [prog]) (by simp [r2, RAtom.inst]) ?_ ?_
      · simp [r2, RAtom.inst, label_loopOut]
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true,
          ite_false] at hc
        subst hc
        exact isProofTree_loopOut hi' hsub (label_build ..) _
    · refine .step _ _ r1 (i + ·) hb (by simp) (by simp [prog]) (by simp [r1, RAtom.inst]) ?_ ?_
      · simp [r1, RAtom.inst, label_loopIn]
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, ite_true] at hc
        subst hc
        exact isProofTree_loopIn hi' hsub (label_build ..) _

theorem isProofTree_root {x : SubsetSumInstance} (a : ℕ → ℕ) (b : ℕ → Bool) :
    IsProofTree prog (db x) (root a b x.numbers.length) := by
  refine .step _ _ r0 (0 + ·) ⟨(sch_prog _).2 (by simp), by simp [pAns], by simp⟩
    (by simp) (by simp [prog]) (by simp [r0, RAtom.inst]) ?_ ?_
  · simp [r0, RAtom.inst, lf, label_build, start0]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact isProofTree_lf (mem_db.2 (Or.inl rfl))
    · exact isProofTree_build a b _ 0 (by simp)

/-! ### Leaf counts -/

@[simp] theorem leaves_nil (α : Fact) : (PTree.node α []).leaves = [α] := by
  simp [PTree.leaves]

@[simp] theorem leaves_cons (α : Fact) (c : PTree) (cs : List PTree) :
    (PTree.node α (c :: cs)).leaves = c.leaves ++ PTree.leavesList cs := by
  simp [PTree.leaves, PTree.leavesList]

@[simp] theorem leavesList_nil : PTree.leavesList [] = [] := by
  simp [PTree.leavesList]

@[simp] theorem leavesList_cons (c : PTree) (cs : List PTree) :
    PTree.leavesList (c :: cs) = c.leaves ++ PTree.leavesList cs := by
  simp [PTree.leavesList]

theorem count_loopIn (α : Fact) (i : ℕ) (sub : PTree) (k : ℕ) :
    (loopIn i k sub).leaves.count α =
      k * [item i, tok].count α + [item i, next i].count α + sub.leaves.count α := by
  induction k with
  | zero => simp [loopIn, lf, List.count_cons]; omega
  | succ k ih =>
    simp only [loopIn, lf, leaves_cons, leaves_nil, leavesList_cons, leavesList_nil,
      List.append_nil, List.count_append] at ih ⊢
    rw [ih]
    simp only [List.count_cons, List.count_nil]
    ring

theorem count_loopOut (α : Fact) (i : ℕ) (sub : PTree) (k : ℕ) :
    (loopOut i k sub).leaves.count α =
      k * [item i].count α + [item i, next i].count α + sub.leaves.count α := by
  induction k with
  | zero => simp [loopOut, lf, List.count_cons]; omega
  | succ k ih =>
    simp only [loopOut, lf, leaves_cons, leaves_nil, leavesList_cons, leavesList_nil,
      List.append_nil, List.count_append] at ih ⊢
    rw [ih]
    simp only [List.count_cons, List.count_nil]
    ring

def stepCnt (a : ℕ → ℕ) (b : ℕ → Bool) (α : Fact) (j : ℕ) : ℕ :=
  (if b j then a j * [item j, tok].count α else a j * [item j].count α) +
    [item j, next j].count α

theorem count_build (a : ℕ → ℕ) (b : ℕ → Bool) (α : Fact) :
    ∀ m i, (build a b i m).leaves.count α =
      (∑ j ∈ Finset.range m, stepCnt a b α (i + j)) + [last (i + m), tok].count α := by
  intro m
  induction m with
  | zero => intro i; simp [build, lf]
  | succ m ih =>
    intro i
    rw [Finset.sum_range_succ', build]
    cases hb : b i
    · simp only [Bool.false_eq_true, ite_false, leaves_cons, leavesList_nil, List.append_nil]
      rw [count_loopOut, ih]
      simp only [stepCnt, hb, Bool.false_eq_true, ite_false, Nat.add_zero]
      have : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
      simp only [this]
      ring
    · simp only [ite_true, leaves_cons, leavesList_nil, List.append_nil]
      rw [count_loopIn, ih]
      simp only [stepCnt, hb, ite_true, Nat.add_zero]
      have : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
      simp only [this]
      ring

theorem count_root (a : ℕ → ℕ) (b : ℕ → Bool) (n : ℕ) (α : Fact) :
    (root a b n).leaves.count α = [start0].count α +
      (∑ j ∈ Finset.range n, stepCnt a b α j) + [last n, tok].count α := by
  simp only [root, lf, leaves_cons, leaves_nil, leavesList_cons, leavesList_nil, List.append_nil,
    List.count_append, count_build, Nat.zero_add]
  ring

theorem stepCnt_item (a : ℕ → ℕ) (b : ℕ → Bool) (i j : ℕ) :
    stepCnt a b (item i) j = if j = i then a j + 1 else 0 := by
  by_cases h : j = i
  · subst h; cases b j <;> simp [stepCnt, item, tok, next, pItem, pTok, pNext]
  · cases b j <;> simp [stepCnt, item, tok, next, pItem, pTok, pNext, h, Ne.symm h]

theorem stepCnt_tok (a : ℕ → ℕ) (b : ℕ → Bool) (j : ℕ) :
    stepCnt a b tok j = if b j then a j else 0 := by
  cases h : b j <;> simp [stepCnt, h, item, tok, next, pItem, pTok, pNext]

theorem stepCnt_next (a : ℕ → ℕ) (b : ℕ → Bool) (i j : ℕ) :
    stepCnt a b (next i) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; cases b j <;> simp [stepCnt, item, tok, next, pItem, pTok, pNext]
  · cases b j <;> simp [stepCnt, item, tok, next, pItem, pTok, pNext, h, Ne.symm h]

theorem stepCnt_eq_zero (a : ℕ → ℕ) (b : ℕ → Bool) (α : Fact) (j : ℕ)
    (h1 : α ≠ item j) (h2 : α ≠ tok) (h3 : α ≠ next j) : stepCnt a b α j = 0 := by
  cases b j <;> simp [stepCnt, List.count_cons, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem count_root_pos {a : ℕ → ℕ} {b : ℕ → Bool} {n : ℕ} {α : Fact}
    (h : (root a b n).leaves.count α ≠ 0) :
    α = start0 ∨ α = last n ∨ α = tok ∨ ∃ j < n, α = item j ∨ α = next j := by
  rw [count_root] at h
  by_contra hne
  simp only [not_or, not_exists, not_and] at hne
  obtain ⟨h1, h2, h3, h4⟩ := hne
  apply h
  have hs : ∑ j ∈ Finset.range n, stepCnt a b α j = 0 :=
    Finset.sum_eq_zero fun j hj =>
      stepCnt_eq_zero a b α j (h4 j (Finset.mem_range.1 hj)).1 h3
        (h4 j (Finset.mem_range.1 hj)).2
  simp [hs, List.count_cons, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem forward (x : SubsetSumInstance) (b : ℕ → Bool)
    (hsum : ∑ j ∈ Finset.range x.numbers.length, (if b j then x.numbers.getD j 0 else 0) =
      x.target) :
    ∃ T, IsProofTree prog (db x) T ∧ T.label = ⟨pAns, []⟩ ∧
      (∀ α k, (α, k) ∈ bag x → T.leaves.count α = k) ∧
      (∀ α, (∀ k, (α, k) ∉ bag x) → T.leaves.count α = 0) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun j => x.numbers.getD j 0 := ⟨_, rfl⟩
  have hsum' : ∑ j ∈ Finset.range x.numbers.length, (if b j then a j else 0) = x.target := by
    rw [← hsum, ha]
  refine ⟨root a b x.numbers.length, isProofTree_root a b, rfl, ?_, ?_⟩
  · intro α k hk
    simp only [bag, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hk
    rw [count_root]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨c, i⟩, hci, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · have : ∑ j ∈ Finset.range x.numbers.length, stepCnt a b start0 j = 0 :=
        Finset.sum_eq_zero fun j _ => stepCnt_eq_zero a b _ j (by simp [start0, item, pStart, pItem])
          (by simp [start0, tok, pStart, pTok]) (by simp [start0, next, pStart, pNext])
      rw [this]
      simp [start0, last, tok, pStart, pLast, pTok]
    · have : ∑ j ∈ Finset.range x.numbers.length, stepCnt a b (last x.numbers.length) j = 0 :=
        Finset.sum_eq_zero fun j _ => stepCnt_eq_zero a b _ j (by simp [last, item, pLast, pItem])
          (by simp [last, tok, pLast, pTok]) (by simp [last, next, pLast, pNext])
      rw [this]
      simp [start0, last, tok, pStart, pLast, pTok]
    · simp only [stepCnt_tok, hsum']
      simp [start0, last, tok, pStart, pLast, pTok]
    · rw [List.mk_mem_zipIdx_iff_getElem?] at hci
      have hi : i < x.numbers.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hci; simp at hci
      simp only [stepCnt_item, Finset.sum_ite_eq', Finset.mem_range, hi, ite_true]
      have : a i = c := by simp [ha, List.getD_eq_getElem?_getD, hci]
      simp [this, start0, last, tok, item, pStart, pLast, pTok, pItem]
    · rw [List.mem_range] at hi
      simp only [stepCnt_next, Finset.sum_ite_eq', Finset.mem_range, hi, ite_true]
      simp [start0, last, tok, next, pStart, pLast, pTok, pNext]
  · intro α hα
    by_contra h
    rcases count_root_pos h with rfl | rfl | rfl | ⟨j, hj, rfl | rfl⟩
    · exact hα 1 (List.mem_cons_self ..)
    · exact hα 1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact hα _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · refine hα (a j + 1) ?_
      simp only [bag, List.mem_cons, List.mem_append, List.mem_map]
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(a j, j), ?_, rfl⟩)))
      rw [List.mk_mem_zipIdx_iff_getElem?]
      simp [ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · refine hα 1 ?_
      simp only [bag, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))

/-! ### Backward direction: a proof tree gives a subset -/

theorem map_label_eq1 {cs : List PTree} {l1 : Fact} (h : [l1] = cs.map PTree.label) :
    ∃ c1, cs = [c1] ∧ c1.label = l1 := by
  match cs, h with
  | [c1], h => exact ⟨c1, rfl, by simpa using h.symm⟩

theorem map_label_eq2 {cs : List PTree} {l1 l2 : Fact} (h : [l1, l2] = cs.map PTree.label) :
    ∃ c1 c2, cs = [c1, c2] ∧ c1.label = l1 ∧ c2.label = l2 := by
  match cs, h with
  | [c1, c2], h => simp at h; exact ⟨c1, c2, rfl, h.1.symm, h.2.symm⟩

theorem map_label_eq3 {cs : List PTree} {l1 l2 l3 : Fact}
    (h : [l1, l2, l3] = cs.map PTree.label) :
    ∃ c1 c2 c3, cs = [c1, c2, c3] ∧ c1.label = l1 ∧ c2.label = l2 ∧ c3.label = l3 := by
  match cs, h with
  | [c1, c2, c3], h => simp at h; exact ⟨c1, c2, c3, rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem edb_leaf {x : SubsetSumInstance} {T : PTree} (hT : IsProofTree prog (db x) T)
    (hp : T.label.pred ≠ pAns ∧ T.label.pred ≠ pS ∧ T.label.pred ≠ pIn ∧ T.label.pred ≠ pOut) :
    T = .node T.label [] ∧ T.label ∈ db x := by
  cases hT with
  | leaf α _ hα => exact ⟨rfl, hα⟩
  | step α cs σ h _ _ hσ hhead _ _ =>
    exfalso
    have := (idb_prog σ.head.pred).1 ⟨σ, hσ, rfl⟩
    rw [← hhead] at hp
    simp only [label_node, RAtom.inst] at hp
    tauto

theorem leaf_item {x : SubsetSumInstance} {c : PTree} (hc : IsProofTree prog (db x) c) {i : ℕ}
    (hl : c.label = item i) : c = .node (item i) [] ∧ i < x.numbers.length := by
  obtain ⟨h1, h2⟩ := edb_leaf hc (by rw [hl]; simp [item, pItem, pAns, pS, pIn, pOut])
  rw [hl] at h1 h2
  refine ⟨h1, ?_⟩
  rcases mem_db.1 h2 with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | h | h <;>
    simp [item, start0, next, last, tok, pItem, pStart, pNext, pLast, pTok] at h
  omega

theorem leaf_next {x : SubsetSumInstance} {c : PTree} (hc : IsProofTree prog (db x) c) {i j : ℕ}
    (hl : c.label = ⟨pNext, [i, j]⟩) :
    c = .node ⟨pNext, [i, j]⟩ [] ∧ i < x.numbers.length ∧ j = i + 1 := by
  obtain ⟨h1, h2⟩ := edb_leaf hc (by rw [hl]; simp [pNext, pAns, pS, pIn, pOut])
  rw [hl] at h1 h2
  refine ⟨h1, ?_⟩
  rcases mem_db.1 h2 with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h | h <;>
    simp [item, start0, next, last, tok, pItem, pStart, pNext, pLast, pTok] at h
  omega

theorem leaf_tok {x : SubsetSumInstance} {c : PTree} (hc : IsProofTree prog (db x) c)
    (hl : c.label = tok) : c = .node tok [] := by
  obtain ⟨h1, -⟩ := edb_leaf hc (by rw [hl]; simp [tok, pTok, pAns, pS, pIn, pOut])
  rwa [hl] at h1

theorem leaf_last {x : SubsetSumInstance} {c : PTree} (hc : IsProofTree prog (db x) c) {i : ℕ}
    (hl : c.label = ⟨pLast, [i]⟩) : c = .node ⟨pLast, [i]⟩ [] := by
  obtain ⟨h1, -⟩ := edb_leaf hc (by rw [hl]; simp [pLast, pAns, pS, pIn, pOut])
  rwa [hl] at h1

theorem leaf_start {x : SubsetSumInstance} {c : PTree} (hc : IsProofTree prog (db x) c) {i : ℕ}
    (hl : c.label = ⟨pStart, [i]⟩) : c = .node ⟨pStart, [i]⟩ [] ∧ i = 0 := by
  obtain ⟨h1, h2⟩ := edb_leaf hc (by rw [hl]; simp [pStart, pAns, pS, pIn, pOut])
  rw [hl] at h1 h2
  refine ⟨h1, ?_⟩
  rcases mem_db.1 h2 with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h | h <;>
    simp [item, start0, next, last, tok, pItem, pStart, pNext, pLast, pTok] at h
  omega

/-- The sum of the selected (multiplicity minus one) item counts. -/
def F (n : ℕ) (s : ℕ → Bool) (L : List Fact) : ℕ :=
  ∑ k ∈ Finset.range n, if s k then L.count (item k) - 1 else 0

def Key (n : ℕ) (T : PTree) : Prop :=
  (∀ i, T.label = ⟨pS, [i]⟩ → (∀ k < i, T.leaves.count (item k) = 0) ∧
      ∃ s, T.leaves.count tok = 1 + F n s T.leaves) ∧
  (∀ i, T.label = ⟨pIn, [i]⟩ → i < n ∧ (∀ k < i, T.leaves.count (item k) = 0) ∧
      1 ≤ T.leaves.count (item i) ∧ ∃ s, s i = true ∧ T.leaves.count tok = 1 + F n s T.leaves) ∧
  (∀ i, T.label = ⟨pOut, [i]⟩ → i < n ∧ (∀ k < i, T.leaves.count (item k) = 0) ∧
      1 ≤ T.leaves.count (item i) ∧ ∃ s, s i = false ∧ T.leaves.count tok = 1 + F n s T.leaves)

theorem count_cons_item (i k : ℕ) (L : List Fact) :
    (item i :: L).count (item k) = L.count (item k) + if k = i then 1 else 0 := by
  by_cases h : k = i
  · subst h; simp
  · rw [List.count_cons_of_ne (by simp [item, h, Ne.symm h])]; simp [h]

theorem F_cons_ne {n : ℕ} {s : ℕ → Bool} {f : Fact} (hf : f.pred ≠ pItem) (L : List Fact) :
    F n s (f :: L) = F n s L := by
  unfold F
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.count_cons_of_ne]
  rintro rfl; exact hf rfl

theorem F_cons_item_true {n : ℕ} {s : ℕ → Bool} {i : ℕ} (hs : s i = true) (hi : i < n)
    {L : List Fact} (h1 : 1 ≤ L.count (item i)) : F n s (item i :: L) = F n s L + 1 := by
  unfold F
  have : ∀ k ∈ Finset.range n, (if s k then (item i :: L).count (item k) - 1 else 0) =
      (if s k then L.count (item k) - 1 else 0) + if k = i then 1 else 0 := by
    intro k _
    rw [count_cons_item]
    by_cases hk : k = i
    · subst hk; simp [hs]; omega
    · simp [hk]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hi]

theorem F_cons_item_false {n : ℕ} {s : ℕ → Bool} {i : ℕ} (hs : s i = false) (L : List Fact) :
    F n s (item i :: L) = F n s L := by
  unfold F
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [count_cons_item]
  by_cases hk : k = i
  · subst hk; simp [hs]
  · simp [hk]

theorem F_cons_item_update {n : ℕ} (s : ℕ → Bool) (b : Bool) {i : ℕ} {L : List Fact}
    (h0 : L.count (item i) = 0) : F n (Function.update s i b) (item i :: L) = F n s L := by
  unfold F
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [count_cons_item]
  by_cases hk : k = i
  · subst hk; simp [h0]
  · simp [hk]

theorem count_tok_cons_item (i : ℕ) (L : List Fact) : (item i :: L).count tok = L.count tok :=
  List.count_cons_of_ne (by simp [item, tok, pItem, pTok])

theorem label_inj {α : Fact} {cs : List PTree} {β : Fact} (h : (PTree.node α cs).label = β) :
    α = β := h

theorem key {x : SubsetSumInstance} {T : PTree} (hT : IsProofTree prog (db x) T) :
    Key x.numbers.length T := by
  induction hT with
  | leaf α _ hα =>
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> exfalso <;>
      simp only [label_node] at hi <;> subst hi <;>
      rcases mem_db.1 hα with h | ⟨j, _, h⟩ | ⟨j, _, h⟩ | h | h <;>
      simp [item, start0, next, last, tok, pS, pIn, pOut, pItem, pStart, pNext, pLast, pTok] at h
  | step α cs σ h _ _ hσ hhead hbody hcs ih =>
    rw [mem_prog] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [r0, r1, r2, r3, r4, r5, r6, r7, RAtom.inst, List.map_cons, List.map_nil]
        at hhead hbody <;> subst hhead
    · -- r0
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> exfalso <;>
        simp [pAns, pS, pIn, pOut] at hi
    · -- r1 : S(x) :- In(x)
      obtain ⟨c1, rfl, hl1⟩ := map_label_eq1 hbody
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · simp only [label_node, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
        subst hi
        obtain ⟨-, hlt, -, s, -, heq⟩ := (ih c1 (by simp)).2.1 _ hl1
        simp only [leaves_cons, leavesList_nil, List.append_nil]
        exact ⟨hlt, s, heq⟩
      all_goals exfalso; simp [pS, pIn, pOut] at hi
    · -- r2 : S(x) :- Out(x)
      obtain ⟨c1, rfl, hl1⟩ := map_label_eq1 hbody
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · simp only [label_node, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
        subst hi
        obtain ⟨-, hlt, -, s, -, heq⟩ := (ih c1 (by simp)).2.2 _ hl1
        simp only [leaves_cons, leavesList_nil, List.append_nil]
        exact ⟨hlt, s, heq⟩
      all_goals exfalso; simp [pS, pIn, pOut] at hi
    · -- r3 : In(x) :- Item(x), Tok, In(x)
      obtain ⟨c1, c2, c3, rfl, hl1, hl2, hl3⟩ := map_label_eq3 hbody
      obtain ⟨rfl, -⟩ := leaf_item (hcs c1 (by simp)) hl1
      obtain rfl := leaf_tok (hcs c2 (by simp)) hl2
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      rotate_left
      · simp only [label_node, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
        subst hi
        obtain ⟨hn, hlt, h1, s, hs, heq⟩ := (ih c3 (by simp)).2.1 _ hl3
        simp only [leaves_cons, leaves_nil, leavesList_cons, leavesList_nil, List.append_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        refine ⟨hn, fun k hk => ?_, ?_, s, hs, ?_⟩
        · rw [count_cons_item, List.count_cons_of_ne (by simp [item, tok, pItem, pTok]),
            hlt k hk, if_neg (by omega)]
        · rw [count_cons_item]; simp
        · rw [count_tok_cons_item, List.count_cons_self, heq, F_cons_item_true hs hn,
            F_cons_ne (by simp [tok, pTok, pItem])]
          · omega
          · rw [List.count_cons_of_ne (by simp [item, tok, pItem, pTok])]; exact h1
      all_goals exfalso; simp [pS, pIn, pOut] at hi
    · -- r4 : Out(x) :- Item(x), Out(x)
      obtain ⟨c1, c2, rfl, hl1, hl2⟩ := map_label_eq2 hbody
      obtain ⟨rfl, -⟩ := leaf_item (hcs c1 (by simp)) hl1
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      rotate_left 2
      · simp only [label_node, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
        subst hi
        obtain ⟨hn, hlt, h1, s, hs, heq⟩ := (ih c2 (by simp)).2.2 _ hl2
        simp only [leaves_cons, leaves_nil, leavesList_cons, leavesList_nil, List.append_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        refine ⟨hn, fun k hk => ?_, ?_, s, hs, ?_⟩
        · rw [count_cons_item, hlt k hk, if_neg (by omega)]
        · rw [count_cons_item]; simp
        · rw [count_tok_cons_item, heq, F_cons_item_false hs]
      all_goals exfalso; simp [pS, pIn, pOut] at hi
    · -- r5 : In(x) :- Item(x), Next(x, y), S(y)
      obtain ⟨c1, c2, c3, rfl, hl1, hl2, hl3⟩ := map_label_eq3 hbody
      obtain ⟨rfl, hn⟩ := leaf_item (hcs c1 (by simp)) hl1
      obtain ⟨rfl, -, hj⟩ := leaf_next (hcs c2 (by simp)) hl2
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      rotate_left
      · simp only [label_node, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
        subst hi
        rw [hj] at hl3
        obtain ⟨hlt, s, heq⟩ := (ih c3 (by simp)).1 _ hl3
        simp only [leaves_cons, leaves_nil, leavesList_cons, leavesList_nil, List.append_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        have hne : ∀ k, (⟨pNext, [h 0, h 1]⟩ : Fact) ≠ item k := by simp [item, pNext, pItem]
        refine ⟨hn, fun k hk => ?_, ?_, Function.update s (h 0) true, by simp, ?_⟩
        · rw [count_cons_item, List.count_cons_of_ne (hne k), hlt k (by omega), if_neg (by omega)]
        · rw [count_cons_item]; simp
        · rw [count_tok_cons_item, List.count_cons_of_ne (by simp [tok, pNext, pTok]), heq,
            F_cons_item_update, F_cons_ne (by simp [pNext, pItem])]
          rw [List.count_cons_of_ne (hne _), hlt _ (by omega)]
      all_goals exfalso; simp [pS, pIn, pOut] at hi
    · -- r6 : Out(x) :- Item(x), Next(x, y), S(y)
      obtain ⟨c1, c2, c3, rfl, hl1, hl2, hl3⟩ := map_label_eq3 hbody
      obtain ⟨rfl, hn⟩ := leaf_item (hcs c1 (by simp)) hl1
      obtain ⟨rfl, -, hj⟩ := leaf_next (hcs c2 (by simp)) hl2
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      rotate_left 2
      · simp only [label_node, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hi
        subst hi
        rw [hj] at hl3
        obtain ⟨hlt, s, heq⟩ := (ih c3 (by simp)).1 _ hl3
        simp only [leaves_cons, leaves_nil, leavesList_cons, leavesList_nil, List.append_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        have hne : ∀ k, (⟨pNext, [h 0, h 1]⟩ : Fact) ≠ item k := by simp [item, pNext, pItem]
        refine ⟨hn, fun k hk => ?_, ?_, Function.update s (h 0) false, by simp, ?_⟩
        · rw [count_cons_item, List.count_cons_of_ne (hne k), hlt k (by omega), if_neg (by omega)]
        · rw [count_cons_item]; simp
        · rw [count_tok_cons_item, List.count_cons_of_ne (by simp [tok, pNext, pTok]), heq,
            F_cons_item_update, F_cons_ne (by simp [pNext, pItem])]
          rw [List.count_cons_of_ne (hne _), hlt _ (by omega)]
      all_goals exfalso; simp [pS, pIn, pOut] at hi
    · -- r7 : S(x) :- Last(x), Tok
      obtain ⟨c1, c2, rfl, hl1, hl2⟩ := map_label_eq2 hbody
      obtain rfl := leaf_last (hcs c1 (by simp)) hl1
      obtain rfl := leaf_tok (hcs c2 (by simp)) hl2
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · simp only [leaves_cons, leaves_nil, leavesList_cons, leavesList_nil, List.append_nil,
          List.singleton_append, List.cons_append, List.nil_append]
        refine ⟨fun k _ => by simp [item, tok, pLast, pItem, pTok], fun _ => false, ?_⟩
        simp [F, tok, pLast, pTok]
      all_goals exfalso; simp [pS, pIn, pOut] at hi

theorem backward {x : SubsetSumInstance} {T : PTree} (hT : IsProofTree prog (db x) T)
    (hl : T.label = ⟨pAns, []⟩) (hbag : ∀ α k, (α, k) ∈ bag x → T.leaves.count α = k) :
    ∃ b : ℕ → Bool, ∑ j ∈ Finset.range x.numbers.length,
      (if b j then x.numbers.getD j 0 else 0) = x.target := by
  cases hT with
  | leaf α _ hα =>
    simp only [label_node] at hl
    subst hl
    rcases mem_db.1 hα with h | ⟨j, _, h⟩ | ⟨j, _, h⟩ | h | h <;>
      simp [item, start0, next, last, tok, pAns, pItem, pStart, pNext, pLast, pTok] at h
  | step α cs σ h _ _ hσ hhead hbody hcs =>
    simp only [label_node] at hl
    subst hl
    rw [mem_prog] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [r0, r1, r2, r3, r4, r5, r6, r7, RAtom.inst, List.map_cons, List.map_nil]
        at hhead hbody <;>
      (try simp [pAns, pS, pIn, pOut] at hhead)
    obtain ⟨c1, c2, rfl, hl1, hl2⟩ := map_label_eq2 hbody
    obtain ⟨rfl, h0⟩ := leaf_start (hcs c1 (by simp)) hl1
    rw [h0] at hl2
    obtain ⟨-, s, heq⟩ := (key (hcs c2 (by simp))).1 0 hl2
    refine ⟨s, ?_⟩
    have hL : (PTree.node (⟨pAns, []⟩ : Fact) [PTree.node ⟨pStart, [h 0]⟩ [], c2]).leaves =
        ⟨pStart, [h 0]⟩ :: c2.leaves := by simp
    have htok := hbag tok (x.target + 1) (by simp [bag])
    rw [hL, List.count_cons_of_ne (by simp [tok, pStart, pTok]), heq] at htok
    have hF : F x.numbers.length s c2.leaves = ∑ j ∈ Finset.range x.numbers.length,
        (if s j then x.numbers.getD j 0 else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hi := hbag (item k) (x.numbers.getD k 0 + 1) (by
        simp only [bag, List.mem_cons, List.mem_append, List.mem_map]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(x.numbers.getD k 0, k), ?_, rfl⟩)))
        rw [List.mk_mem_zipIdx_iff_getElem?]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'])
      rw [hL, List.count_cons_of_ne (by simp [item, pStart, pItem])] at hi
      rw [hi]
      simp
    omega

theorem mask_of_sublist {s l : List ℕ} (h : List.Sublist s l) :
    ∃ b : ℕ → Bool, ∑ j ∈ Finset.range l.length, (if b j then l.getD j 0 else 0) = s.sum := by
  induction h with
  | slnil => exact ⟨fun _ => false, by simp⟩
  | cons a _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨fun j => if j = 0 then false else b (j - 1), ?_⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simpa using hb
  | cons_cons a _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨fun j => if j = 0 then true else b (j - 1), ?_⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getD_cons_succ, ite_true,
      List.getD_cons_zero, List.sum_cons]
    rw [hb]; ring

theorem sublist_of_mask (l : List ℕ) (b : ℕ → Bool) :
    ∃ s, List.Sublist s l ∧ s.sum = ∑ j ∈ Finset.range l.length, (if b j then l.getD j 0 else 0) := by
  induction l generalizing b with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons a l ih =>
    obtain ⟨s, hs, hsum⟩ := ih (fun j => b (j + 1))
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    cases hb : b 0
    · exact ⟨s, hs.cons a, by simp [hsum]⟩
    · exact ⟨a :: s, hs.cons_cons a, by simp [hsum]; ring⟩

/-! ### The reduction is correct -/

theorem red_valid (x : SubsetSumInstance) :
    (∀ f ∈ (red x).db, edb prog f.pred ∧ f.args.length = f.pred.arity) ∧
    (red x).tuple.length = pAns.arity ∧ (∀ c ∈ (red x).tuple, inDom (red x).db c) ∧
    (∀ q ∈ (red x).bag, q.1 ∈ (red x).db ∧ 0 < q.2) ∧
    (∀ α k k', (α, k) ∈ (red x).bag → (α, k') ∈ (red x).bag → k = k') := by
  refine ⟨fun f hf => ?_, rfl, by simp [red], fun q hq => ?_, fun α k k' hk hk' => ?_⟩
  · simp only [red] at hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [sch_prog]
      rcases mem_db.1 hf with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | rfl | rfl <;>
        simp [start0, item, next, last, tok]
    · rw [idb_prog]
      rcases mem_db.1 hf with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | rfl | rfl <;>
        simp [start0, item, next, last, tok, pAns, pS, pIn, pOut, pStart, pItem, pNext, pLast,
          pTok]
    · rcases mem_db.1 hf with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | rfl | rfl <;>
        simp [start0, item, next, last, tok, pStart, pItem, pNext, pLast, pTok]
  · simp only [red, bag, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | rfl | rfl | ⟨⟨c, i⟩, hci, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨mem_db.2 (Or.inl rfl), by simp⟩
    · exact ⟨mem_db.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
    · exact ⟨mem_db.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
    · rw [List.mk_mem_zipIdx_iff_getElem?] at hci
      have hi : i < x.numbers.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hci; simp at hci
      exact ⟨mem_db.2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)), by simp⟩
    · exact ⟨mem_db.2 (Or.inr (Or.inr (Or.inl ⟨i, List.mem_range.1 hi, rfl⟩))), by simp⟩
  · simp only [red, bag, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hk hk'
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨c, i⟩, hci, rfl, rfl⟩ |
        ⟨i, hi, rfl, rfl⟩ <;>
      rcases hk' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨⟨c', i'⟩, hci', h1, rfl⟩ |
        ⟨i', hi', h1, rfl⟩ <;>
      simp_all [start0, item, next, last, tok, pStart, pItem, pNext, pLast, pTok,
        List.mk_mem_zipIdx_iff_getElem?]

theorem red_correct (p : Param) (hp : p.query = query) (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ IsYes p (red x) := by
  rw [mem_SubsetSum_iff_sublist]
  obtain ⟨h1, h2, h3, h4, h5⟩ := red_valid x
  simp only [IsYes, hp]
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨b, hb⟩ := mask_of_sublist hs
    obtain ⟨T, hT, hl, hc1, hc2⟩ := forward x b (hb.trans hsum)
    exact ⟨h1, h2, h3, h4, h5, T, hT, by rw [hl]; rfl, hc1, hc2⟩
  · rintro ⟨-, -, -, -, -, T, hT, hl, hc1, -⟩
    obtain ⟨b, hb⟩ := backward hT hl hc1
    obtain ⟨s, hs, hsum⟩ := sublist_of_mask x.numbers b
    exact ⟨s, hs, hsum.trans hb⟩

/-! ### The reduction is polynomial-time -/

attribute [local fun_prop] Spec.encInstance_mk_polyTime Spec.encFact_mk_polyTime
  Spec.encPred_mk_polyTime

theorem db_polyTime : ComputableInPolyTime db encSubsetSum (encList Spec.encFact) := by
  unfold db start0 item next last tok
  fun_prop

theorem bag1_polyTime : ComputableInPolyTime
    (fun x : SubsetSumInstance => x.numbers.zipIdx.map (fun p => (item p.2, p.1 + 1)))
    encSubsetSum (encList (encPair Spec.encFact encNat)) := by
  unfold item
  fun_prop

theorem bag2_polyTime : ComputableInPolyTime
    (fun x : SubsetSumInstance => (List.range x.numbers.length).map (fun i => (next i, 1)))
    encSubsetSum (encList (encPair Spec.encFact encNat)) := by
  unfold next
  fun_prop

theorem bag_polyTime : ComputableInPolyTime bag encSubsetSum (encList Spec.encBagEntry) := by
  have h1 := bag1_polyTime
  have h2 := bag2_polyTime
  unfold bag start0 last tok Spec.encBagEntry
  fun_prop

theorem red_polyTime : ComputableInPolyTime red encSubsetSum Spec.enc :=
  Spec.encInstance_mk_polyTime db_polyTime (ComputableInPolyTime.const _) bag_polyTime

theorem npHard (p : Param) (hp : p.query = query) : NPHard Spec.enc {i | IsYes p i} :=
  SubsetSum_npHard.trans ⟨red, red_polyTime, fun x => red_correct p hp x⟩

def paramL : Param := ⟨.LDat, query, query_wf, query_linear⟩
def paramD : Param := ⟨.Dat, query, query_wf, trivial⟩

theorem hardness (c : Case) : ∃ q, caseOf q = c ∧ NPHard Spec.enc {i | IsYes q i} := by
  cases c
  · exact ⟨paramD, rfl, npHard paramD rfl⟩
  · exact ⟨paramL, rfl, npHard paramL rfl⟩

end Proof.Hard
