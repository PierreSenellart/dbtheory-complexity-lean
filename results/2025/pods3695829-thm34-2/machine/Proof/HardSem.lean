import Proof.WhyMin
import CslibFrontier.Computability.Complexity.Problems.STCON

/-!
# The query of the hardness reduction and its semantics

The linear program (predicates `Goal/0`, `Reach/1`, `Cur/2` intensional; `Mat/3`, `Nxt/4`,
`Info/5` extensional):

* `Goal() :- Info(s,t,f,l,o), Reach(t)`
* `Reach(x) :- Info(x,t,f,l,o), Cur(f,f)`
* `Reach(x) :- Reach(y), Mat(y,x,o), Info(s,t,f,l,o)`
* `Cur(x,y) :- Mat(x,y,b), Nxt(x,y,x',y'), Cur(x',y')`
* `Cur(x,x) :- Mat(x,x,b), Info(s,t,f,x,o)`

For a connectivity instance on `n` vertices, the database lists the adjacency matrix
`Mat(i,j,adj(i,j))`, the successor `Nxt` on pairs in row-major order, and
`Info(s,t,0,n-1,1)`; vertex `i` is the constant `2^i - 1`. Every proof tree of `Goal()` has the
whole database as its support (the `Cur` chain visits every pair), so the database is in the
whyminimal-provenance exactly when `t` is reachable from `s` (the variant of Lemma 4.4 of the
paper for the reachability query).
-/

namespace WM.Hard
open Problem Cslib.Complexity

def ones (i : ℕ) : ℕ := 2 ^ i - 1

theorem ones_injective : Function.Injective ones := by
  intro a b h
  unfold ones at h
  have := Nat.one_le_two_pow (n := a)
  have := Nat.one_le_two_pow (n := b)
  have h' : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective le_rfl h'

theorem ones_inj {a b : ℕ} : ones a = ones b ↔ a = b := ones_injective.eq_iff

def pMat : Pred := ⟨0, 3⟩
def pNxt : Pred := ⟨1, 4⟩
def pInfo : Pred := ⟨3, 5⟩
def pGoal : Pred := ⟨4, 0⟩
def pReach : Pred := ⟨5, 1⟩
def pCur : Pred := ⟨6, 2⟩

def r1 : Rule := ⟨⟨pGoal, []⟩, [⟨pInfo, [0, 1, 2, 3, 4]⟩, ⟨pReach, [1]⟩]⟩
def r2 : Rule := ⟨⟨pReach, [0]⟩, [⟨pInfo, [0, 1, 2, 3, 4]⟩, ⟨pCur, [2, 2]⟩]⟩
def r3 : Rule := ⟨⟨pReach, [0]⟩, [⟨pReach, [1]⟩, ⟨pMat, [1, 0, 2]⟩, ⟨pInfo, [3, 4, 5, 6, 2]⟩]⟩
def r4 : Rule := ⟨⟨pCur, [0, 1]⟩, [⟨pMat, [0, 1, 2]⟩, ⟨pNxt, [0, 1, 3, 4]⟩, ⟨pCur, [3, 4]⟩]⟩
def r5 : Rule := ⟨⟨pCur, [0, 0]⟩, [⟨pMat, [0, 0, 1]⟩, ⟨pInfo, [2, 3, 4, 0, 5]⟩]⟩

def prog : Program := {r1, r2, r3, r4, r5}

theorem mem_prog {σ : Rule} : σ ∈ prog ↔ σ = r1 ∨ σ = r2 ∨ σ = r3 ∨ σ = r4 ∨ σ = r5 := by
  simp [prog]

theorem mem_idb {P : Pred} : P ∈ idb prog ↔ P = pGoal ∨ P = pReach ∨ P = pCur := by
  simp only [idb, Set.mem_setOf_eq, mem_prog]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rcases hσ with rfl | rfl | rfl | rfl | rfl <;> simp [r1, r2, r3, r4, r5]
  · rintro (rfl | rfl | rfl)
    · exact ⟨r1, by simp, rfl⟩
    · exact ⟨r2, by simp, rfl⟩
    · exact ⟨r4, by simp, rfl⟩

theorem wellFormed : prog.WellFormed := by
  intro σ hσ
  rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl <;>
    simp [Rule.WellFormed, Atom.WellFormed, r1, r2, r3, r4, r5, pMat, pNxt, pInfo, pGoal, pReach,
      pCur]

theorem linear : prog.Linear := by
  intro σ hσ a ha b hb hai hbi
  rw [mem_idb] at hai hbi
  rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl <;>
    simp [r1, r2, r3, r4, r5] at ha hb <;>
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [pMat, pNxt, pInfo, pGoal, pReach, pCur]

theorem goal_idb : pGoal ∈ idb prog := mem_idb.mpr (Or.inl rfl)

/-- The fixed part of the hardness reduction, for each class of proof trees. -/
def param (c : Case) : Param := ⟨c, prog, pGoal, wellFormed, linear, goal_idb⟩

theorem mem_sch_of_edb {P : Pred} (h : P = pMat ∨ P = pNxt ∨ P = pInfo) : P ∈ sch prog := by
  rcases h with rfl | rfl | rfl
  · exact ⟨r3, mem_prog.mpr (by simp), Or.inr ⟨⟨pMat, [1, 0, 2]⟩, by simp [r3], rfl⟩⟩
  · exact ⟨r4, mem_prog.mpr (by simp), Or.inr ⟨⟨pNxt, [0, 1, 3, 4]⟩, by simp [r4], rfl⟩⟩
  · exact ⟨r1, mem_prog.mpr (by simp), Or.inr ⟨⟨pInfo, [0, 1, 2, 3, 4]⟩, by simp [r1], rfl⟩⟩

theorem mem_edb {P : Pred} (h : P = pMat ∨ P = pNxt ∨ P = pInfo) : P ∈ edb prog := by
  refine ⟨mem_sch_of_edb h, fun hi => ?_⟩
  rw [mem_idb] at hi
  rcases h with rfl | rfl | rfl <;> rcases hi with h | h | h <;>
    simp [pMat, pNxt, pInfo, pGoal, pReach, pCur] at h

/-! ### The database -/

variable (I : STCONInstance)

def adjB (a b : ℕ) : Bool := if h : a < I.n ∧ b < I.n then I.adj ⟨a, h.1⟩ ⟨b, h.2⟩ else false

def matF (k : ℕ) : Fact :=
  ⟨pMat, [ones (k / I.n), ones (k % I.n), ones (adjB I (k / I.n) (k % I.n)).toNat]⟩

def nxtF (p : ℕ) : Fact :=
  ⟨pNxt, [ones (p / I.n), ones (p % I.n), ones ((p + 1) / I.n), ones ((p + 1) % I.n)]⟩

def infoF : Fact := ⟨pInfo, [ones I.s, ones I.t, ones 0, ones (I.n - 1), ones 1]⟩

def factOf (k : ℕ) : Fact :=
  if k < I.n * I.n then matF I k
  else if k < 2 * (I.n * I.n) - 1 then nxtF I (k - I.n * I.n) else infoF I

def factList : List Fact := (List.range (2 * (I.n * I.n))).map (factOf I)

def DS : Finset Fact := (factList I).toFinset

theorem n_pos : 0 < I.n := I.n_pos

theorem nn_pos : 0 < I.n * I.n := Nat.mul_pos I.n_pos I.n_pos

theorem mem_DS {f : Fact} : f ∈ DS I ↔
    (∃ k < I.n * I.n, f = matF I k) ∨ (∃ p < I.n * I.n - 1, f = nxtF I p) ∨ f = infoF I := by
  have hnn := nn_pos I
  simp only [DS, factList, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    unfold factOf
    split_ifs with h1 h2
    · exact Or.inl ⟨k, h1, rfl⟩
    · exact Or.inr (Or.inl ⟨k - I.n * I.n, by omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨k, hk, rfl⟩ | ⟨p, hp, rfl⟩ | rfl)
    · exact ⟨k, by omega, by simp [factOf, hk]⟩
    · refine ⟨I.n * I.n + p, by omega, ?_⟩
      simp only [factOf]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · refine ⟨2 * (I.n * I.n) - 1, by omega, ?_⟩
      simp only [factOf]
      rw [if_neg (by omega), if_neg (by omega)]

theorem infoF_mem : infoF I ∈ DS I := (mem_DS I).mpr (Or.inr (Or.inr rfl))

theorem matF_mem {k : ℕ} (hk : k < I.n * I.n) : matF I k ∈ DS I :=
  (mem_DS I).mpr (Or.inl ⟨k, hk, rfl⟩)

theorem nxtF_mem {p : ℕ} (hp : p < I.n * I.n - 1) : nxtF I p ∈ DS I :=
  (mem_DS I).mpr (Or.inr (Or.inl ⟨p, hp, rfl⟩))

theorem pred_of_mem_DS {f : Fact} (h : f ∈ DS I) : f.pred = pMat ∨ f.pred = pNxt ∨ f.pred = pInfo := by
  rcases (mem_DS I).mp h with ⟨k, -, rfl⟩ | ⟨p, -, rfl⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem not_idb_of_mem_DS {f : Fact} (h : f ∈ DS I) : f.pred ∉ idb prog := by
  intro hi
  rw [mem_idb] at hi
  rcases pred_of_mem_DS I h with h' | h' | h' <;> rw [h'] at hi <;>
    rcases hi with h | h | h <;> simp [pMat, pNxt, pInfo, pGoal, pReach, pCur] at h

theorem ones_mem_dom {v : ℕ} (hv : v < I.n) : ones v ∈ dom (DS I) := by
  refine ⟨matF I (v * I.n), matF_mem I ?_, ?_⟩
  · have := I.n_pos; nlinarith
  · simp [matF, Nat.mul_div_cancel _ I.n_pos]

theorem ones_one_mem_dom : ones 1 ∈ dom (DS I) := ⟨infoF I, infoF_mem I, by simp [infoF]⟩

theorem databaseOver : DatabaseOver (DS I) (edb prog) := by
  intro f hf
  refine ⟨mem_edb (pred_of_mem_DS I hf), ?_⟩
  rcases (mem_DS I).mp hf with ⟨k, -, rfl⟩ | ⟨p, -, rfl⟩ | rfl <;> rfl

theorem DS_subset_base : (DS I : Set Fact) ⊆ base (DS I) prog := by
  intro f hf
  refine ⟨mem_sch_of_edb (pred_of_mem_DS I hf), ((databaseOver I) f hf).2, fun c hc => ⟨f, hf, hc⟩⟩

/-! ### Every derivation of `Goal()` uses the whole database -/

/-- All pairs from `k` on are covered by `X`. -/
def Tail (X : Set Fact) (k : ℕ) : Prop :=
  ∀ k' ≥ k, k' < I.n * I.n → matF I k' ∈ X ∧ (k' < I.n * I.n - 1 → nxtF I k' ∈ X)

theorem matF_eq {k : ℕ} {a b c : ℕ} (h : matF I k = ⟨pMat, [a, b, c]⟩) :
    a = ones (k / I.n) ∧ b = ones (k % I.n) ∧ c = ones (adjB I (k / I.n) (k % I.n)).toNat := by
  simp only [matF, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem divmod_eq {k p : ℕ} (h1 : k / I.n = p / I.n) (h2 : k % I.n = p % I.n) : k = p := by
  rw [← Nat.div_add_mod k I.n, ← Nat.div_add_mod p I.n, h1, h2]

/-- Facts of the form `Mat(a, b, c)` in the database. -/
theorem mat_mem {a b c : ℕ} (h : (⟨pMat, [a, b, c]⟩ : Fact) ∈ DS I) :
    ∃ k < I.n * I.n, a = ones (k / I.n) ∧ b = ones (k % I.n) ∧
      c = ones (adjB I (k / I.n) (k % I.n)).toNat := by
  rcases (mem_DS I).mp h with ⟨k, hk, he⟩ | ⟨p, -, he⟩ | he
  · exact ⟨k, hk, matF_eq I he.symm⟩
  · simp [nxtF, pMat, pNxt] at he
  · simp [infoF, pMat, pInfo] at he

theorem nxt_mem {a b c d : ℕ} (h : (⟨pNxt, [a, b, c, d]⟩ : Fact) ∈ DS I) :
    ∃ p < I.n * I.n - 1, a = ones (p / I.n) ∧ b = ones (p % I.n) ∧ c = ones ((p + 1) / I.n) ∧
      d = ones ((p + 1) % I.n) := by
  rcases (mem_DS I).mp h with ⟨k, -, he⟩ | ⟨p, hp, he⟩ | he
  · simp [matF, pMat, pNxt] at he
  · simp only [nxtF, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at he
    exact ⟨p, hp, he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  · simp [infoF, pNxt, pInfo] at he

theorem info_mem {a b c d e : ℕ} (h : (⟨pInfo, [a, b, c, d, e]⟩ : Fact) ∈ DS I) :
    a = ones I.s ∧ b = ones I.t ∧ c = ones 0 ∧ d = ones (I.n - 1) ∧ e = ones 1 := by
  rcases (mem_DS I).mp h with ⟨k, -, he⟩ | ⟨p, -, he⟩ | he
  · simp [matF, pMat, pInfo] at he
  · simp [nxtF, pNxt, pInfo] at he
  · simp only [infoF, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at he
    exact he

theorem lt_n_of_lt_nn {k : ℕ} (hk : k < I.n * I.n) : k / I.n < I.n :=
  Nat.div_lt_of_lt_mul hk

/-- Shorthand for computing substitutions. -/
theorem subst_mk (h : Var → Const) (P : Pred) (vs : List Var) :
    Atom.subst h ⟨P, vs⟩ = ⟨P, vs.map h⟩ := rfl

theorem cover {X : Set Fact} (hX : X ⊆ DS I) {f : Fact} (hd : Deriv prog (DS I) X f) :
    (f.pred = pCur → ∃ a < I.n, ∃ b < I.n, f.args = [ones a, ones b] ∧ Tail I X (a * I.n + b)) ∧
    (f.pred = pReach → Tail I X 0) ∧ (f.pred = pGoal → Tail I X 0 ∧ infoF I ∈ X) := by
  have hnn := nn_pos I
  have hn := I.n_pos
  induction hd with
  | leaf h1 _ _ =>
    have := pred_of_mem_DS I (hX h1)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at this <;>
      simp [pMat, pNxt, pInfo, pGoal, pReach, pCur] at this
  | @rule σ h hσ _ hbody ih =>
    have edb_mem : ∀ a ∈ σ.body, a.pred ∉ idb prog → a.subst h ∈ X := fun a ha hai =>
      (hbody a ha).mem_of_not_idb hai
    have hne : ∀ {P Q : Pred}, P ≠ Q → ∀ (x y : List ℕ), (⟨P, x⟩ : Fact) ≠ ⟨Q, y⟩ := by
      intro P Q hPQ x y he; exact hPQ (congrArg Atom.pred he)
    rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl
    · -- Goal() :- Info(s,t,f,l,o), Reach(t)
      have hinfo := edb_mem ⟨pInfo, [0, 1, 2, 3, 4]⟩ (by simp [r1])
        (by rw [mem_idb]; simp [pInfo, pGoal, pReach, pCur])
      have hreach := (ih ⟨pReach, [1]⟩ (by simp [r1])).2.1 rfl
      rw [subst_mk] at hinfo
      have := info_mem I (hX hinfo)
      refine ⟨fun h => by simp [r1, subst_mk, pGoal, pCur] at h,
        fun h => by simp [r1, subst_mk, pGoal, pReach] at h, fun _ => ⟨hreach, ?_⟩⟩
      convert hinfo using 1
      simp only [infoF, List.map_cons, List.map_nil, this]
    · -- Reach(x) :- Info(x,t,f,l,o), Cur(f,f)
      have hinfo := edb_mem ⟨pInfo, [0, 1, 2, 3, 4]⟩ (by simp [r2])
        (by rw [mem_idb]; simp [pInfo, pGoal, pReach, pCur])
      obtain ⟨a, ha, b, hb, hab, htail⟩ := (ih ⟨pCur, [2, 2]⟩ (by simp [r2])).1 rfl
      rw [subst_mk] at hinfo
      have hi := info_mem I (hX hinfo)
      simp only [subst_mk, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
      have h0 : a = 0 := by have := hi.2.2.1; rw [hab.1, ones_inj] at this; exact this
      have h0' : b = 0 := by have := hi.2.2.1; rw [hab.2, ones_inj] at this; exact this
      subst h0 h0'
      refine ⟨fun h => by simp [r2, subst_mk, pReach, pCur] at h, fun _ => by simpa using htail,
        fun h => by simp [r2, subst_mk, pGoal, pReach] at h⟩
    · -- Reach(x) :- Reach(y), Mat(y,x,o), Info(s,t,f,l,o)
      have hreach := (ih ⟨pReach, [1]⟩ (by simp [r3])).2.1 rfl
      exact ⟨fun h => by simp [r3, subst_mk, pReach, pCur] at h, fun _ => hreach,
        fun h => by simp [r3, subst_mk, pGoal, pReach] at h⟩
    · -- Cur(x,y) :- Mat(x,y,b), Nxt(x,y,x',y'), Cur(x',y')
      have hmat := edb_mem ⟨pMat, [0, 1, 2]⟩ (by simp [r4])
        (by rw [mem_idb]; simp [pMat, pGoal, pReach, pCur])
      have hnxt := edb_mem ⟨pNxt, [0, 1, 3, 4]⟩ (by simp [r4])
        (by rw [mem_idb]; simp [pNxt, pGoal, pReach, pCur])
      obtain ⟨a, ha, b, hb, hab, htail⟩ := (ih ⟨pCur, [3, 4]⟩ (by simp [r4])).1 rfl
      rw [subst_mk] at hmat hnxt
      simp only [List.map_cons, List.map_nil] at hmat hnxt
      simp only [subst_mk, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
      obtain ⟨k, hk, hk0, hk1, hk2⟩ := mat_mem I (hX hmat)
      obtain ⟨p, hp, hp0, hp1, hp2, hp3⟩ := nxt_mem I (hX hnxt)
      have hkp : k = p := by
        rw [hk0, ones_inj] at hp0; rw [hk1, ones_inj] at hp1
        exact divmod_eq I hp0 hp1
      subst hkp
      have hsucc : a * I.n + b = k + 1 := by
        rw [hab.1, ones_inj] at hp2; rw [hab.2, ones_inj] at hp3
        rw [hp2, hp3]; exact Nat.div_add_mod' (k + 1) I.n
      refine ⟨fun _ => ⟨k / I.n, lt_n_of_lt_nn I hk, k % I.n, Nat.mod_lt _ hn, ?_, ?_⟩,
        fun h => by simp [r4, subst_mk, pReach, pCur] at h,
        fun h => by simp [r4, subst_mk, pGoal, pCur] at h⟩
      · simp [r4, subst_mk, hk0, hk1]
      · rw [Nat.div_add_mod']
        intro k' hk' hk'n
        rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
        · refine ⟨?_, fun _ => ?_⟩
          · convert hmat using 1
            simp only [matF, hk0, hk1, hk2]
          · convert hnxt using 1
            simp only [nxtF, hk0, hk1, hp2, hp3]
        · exact htail k' (by omega) hk'n
    · -- Cur(x,x) :- Mat(x,x,b), Info(s,t,f,x,o)
      have hmat := edb_mem ⟨pMat, [0, 0, 1]⟩ (by simp [r5])
        (by rw [mem_idb]; simp [pMat, pGoal, pReach, pCur])
      have hinfo := edb_mem ⟨pInfo, [2, 3, 4, 0, 5]⟩ (by simp [r5])
        (by rw [mem_idb]; simp [pInfo, pGoal, pReach, pCur])
      rw [subst_mk] at hmat hinfo
      simp only [List.map_cons, List.map_nil] at hmat hinfo
      obtain ⟨k, hk, hk0, hk1, hk2⟩ := mat_mem I (hX hmat)
      have hi := info_mem I (hX hinfo)
      have hd := hi.2.2.2.1
      have hl0 : k / I.n = I.n - 1 := by rw [hk0, ones_inj] at hd; exact hd
      have hl1 : k % I.n = I.n - 1 := by rw [hk1, ones_inj] at hd; exact hd
      have hklast : k = I.n * I.n - 1 := by
        have := Nat.div_add_mod k I.n
        rw [hl0, hl1] at this
        have : I.n * (I.n - 1) + (I.n - 1) = I.n * I.n - 1 := by
          rcases I.n with _ | m
          · omega
          · simp [Nat.mul_succ, Nat.succ_mul]
        omega
      refine ⟨fun _ => ⟨k / I.n, lt_n_of_lt_nn I hk, k % I.n, Nat.mod_lt _ hn, ?_, ?_⟩,
        fun h => by simp [r5, subst_mk, pReach, pCur] at h,
        fun h => by simp [r5, subst_mk, pGoal, pCur] at h⟩
      · simp [r5, subst_mk, hl0, hl1, ← hd]
      · rw [Nat.div_add_mod']
        intro k' hk' hk'n
        have : k' = k := by omega
        subst this
        refine ⟨?_, fun h => by omega⟩
        convert hmat using 1
        simp only [matF, hk0, hk1, hk2, hl0, hl1]

theorem goal : (⟨pGoal, []⟩ : Fact) = ⟨pGoal, []⟩ := rfl

/-- **(H2)** Every derivation of `Goal()` uses the whole database. -/
theorem DS_subset {X : Set Fact} (hX : X ⊆ DS I) (hd : Deriv prog (DS I) X ⟨pGoal, []⟩) :
    (DS I : Set Fact) ⊆ X := by
  obtain ⟨htail, hinfo⟩ := (cover I hX hd).2.2 rfl
  intro f hf
  rcases (mem_DS I).mp hf with ⟨k, hk, rfl⟩ | ⟨p, hp, rfl⟩ | rfl
  · exact (htail k (Nat.zero_le _) hk).1
  · exact (htail p (Nat.zero_le _) (by omega)).2 hp
  · exact hinfo


/-- **(H3)** A derivation of `Goal()` from the database gives a path from `s` to `t`. -/
theorem reach_of_deriv {f : Fact} (hd : Deriv prog (DS I) (DS I) f) :
    (f.pred = pReach → ∃ v : Fin I.n, f.args = [ones v] ∧ Relation.ReflTransGen I.Adj I.s v) ∧
    (f.pred = pGoal → I ∈ STCON) := by
  induction hd with
  | leaf h1 _ _ =>
    have := pred_of_mem_DS I h1
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at this <;>
      simp [pMat, pNxt, pInfo, pGoal, pReach, pCur] at this
  | @rule σ h hσ _ hbody ih =>
    have edb_mem : ∀ a ∈ σ.body, a.pred ∉ idb prog → a.subst h ∈ DS I := fun a ha hai =>
      (hbody a ha).mem_of_not_idb hai
    rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl
    · have hinfo := edb_mem ⟨pInfo, [0, 1, 2, 3, 4]⟩ (by simp [r1])
        (by rw [mem_idb]; simp [pInfo, pGoal, pReach, pCur])
      obtain ⟨v, hv, hpath⟩ := (ih ⟨pReach, [1]⟩ (by simp [r1])).1 rfl
      rw [subst_mk] at hinfo
      have hi := info_mem I hinfo
      simp only [subst_mk, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
      have : v = I.t := Fin.ext (by have := hi.2.1; rw [hv, ones_inj] at this; exact this)
      subst this
      exact ⟨fun h => by simp [r1, subst_mk, pGoal, pReach] at h, fun _ => hpath⟩
    · have hinfo := edb_mem ⟨pInfo, [0, 1, 2, 3, 4]⟩ (by simp [r2])
        (by rw [mem_idb]; simp [pInfo, pGoal, pReach, pCur])
      rw [subst_mk] at hinfo
      have hi := info_mem I hinfo
      refine ⟨fun _ => ⟨I.s, ?_, Relation.ReflTransGen.refl⟩,
        fun h => by simp [r2, subst_mk, pGoal, pReach] at h⟩
      simp [r2, subst_mk, hi.1]
    · have hmat := edb_mem ⟨pMat, [1, 0, 2]⟩ (by simp [r3])
        (by rw [mem_idb]; simp [pMat, pGoal, pReach, pCur])
      have hinfo := edb_mem ⟨pInfo, [3, 4, 5, 6, 2]⟩ (by simp [r3])
        (by rw [mem_idb]; simp [pInfo, pGoal, pReach, pCur])
      obtain ⟨u, hu, hpath⟩ := (ih ⟨pReach, [1]⟩ (by simp [r3])).1 rfl
      rw [subst_mk] at hmat hinfo
      simp only [List.map_cons, List.map_nil] at hmat hinfo
      simp only [subst_mk, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hu
      obtain ⟨k, hk, hk0, hk1, hk2⟩ := mat_mem I hmat
      have hi := info_mem I hinfo
      have hku : k / I.n = u := by rw [hu, ones_inj] at hk0; exact hk0.symm
      have hadj : adjB I (k / I.n) (k % I.n) = true := by
        have := hi.2.2.2.2; rw [hk2, ones_inj] at this
        cases hb : adjB I (k / I.n) (k % I.n) <;> simp_all
      have hkn : k % I.n < I.n := Nat.mod_lt _ I.n_pos
      refine ⟨fun _ => ⟨⟨k % I.n, hkn⟩, by simp [r3, subst_mk, hk1], ?_⟩,
        fun h => by simp [r3, subst_mk, pGoal, pReach] at h⟩
      refine Relation.ReflTransGen.tail hpath ?_
      have hu' : (u : ℕ) < I.n := u.isLt
      simp only [adjB, hku, hu', hkn, and_self, dite_true] at hadj
      exact hadj
    · exact ⟨fun h => by simp [r4, subst_mk, pReach, pCur] at h,
        fun h => by simp [r4, subst_mk, pGoal, pCur] at h⟩
    · exact ⟨fun h => by simp [r5, subst_mk, pReach, pCur] at h,
        fun h => by simp [r5, subst_mk, pGoal, pCur] at h⟩

theorem cur_mem_sch : pCur ∈ sch prog := ⟨r4, mem_prog.mpr (by simp), Or.inl rfl⟩
theorem reach_mem_sch : pReach ∈ sch prog := ⟨r2, mem_prog.mpr (by simp), Or.inl rfl⟩
theorem goal_mem_sch : pGoal ∈ sch prog := ⟨r1, mem_prog.mpr (by simp), Or.inl rfl⟩

theorem leafD {f : Fact} (hf : f ∈ DS I) : Deriv prog (DS I) (DS I) f :=
  .leaf hf hf (DS_subset_base I hf)

/-- The `Cur` facts are all derivable. -/
theorem deriv_cur : ∀ m k, k + m = I.n * I.n - 1 →
    Deriv prog (DS I) (DS I) ⟨pCur, [ones (k / I.n), ones (k % I.n)]⟩ := by
  have hn := I.n_pos
  have hnn := nn_pos I
  have hbase : ∀ k, k < I.n * I.n →
      (⟨pCur, [ones (k / I.n), ones (k % I.n)]⟩ : Fact) ∈ base (DS I) prog := by
    intro k hk
    refine ⟨cur_mem_sch, rfl, fun c hc => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact ones_mem_dom I (lt_n_of_lt_nn I hk)
    · exact ones_mem_dom I (Nat.mod_lt _ hn)
  intro m
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.add_zero] at hk
    subst hk
    have hdm : (I.n * I.n - 1) / I.n = I.n - 1 ∧ (I.n * I.n - 1) % I.n = I.n - 1 := by
      rw [Nat.div_mod_unique hn]
      refine ⟨?_, by omega⟩
      rcases I.n with _ | m
      · omega
      · simp [Nat.mul_succ, Nat.succ_mul]; omega
    rw [hdm.1, hdm.2]
    refine Deriv.rule' (σ := r5)
      (h := fun v => [ones (I.n - 1), ones (adjB I (I.n - 1) (I.n - 1)).toNat, ones I.s, ones I.t,
        ones 0, ones 1].getD v 0) (mem_prog.mpr (by simp)) (by simp [r5, subst_mk])
      (by have := hbase (I.n * I.n - 1) (by omega); rwa [hdm.1, hdm.2] at this) ?_
    simp only [r5, List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl)
    · have := leafD I (matF_mem I (k := I.n * I.n - 1) (by omega))
      simpa [subst_mk, matF, hdm.1, hdm.2] using this
    · simpa [subst_mk, infoF] using leafD I (infoF_mem I)
  | succ m ih =>
    intro k hk
    have hk' : k < I.n * I.n - 1 := by omega
    refine Deriv.rule' (σ := r4)
      (h := fun v => [ones (k / I.n), ones (k % I.n),
        ones (adjB I (k / I.n) (k % I.n)).toNat, ones ((k + 1) / I.n),
        ones ((k + 1) % I.n)].getD v 0) (mem_prog.mpr (by simp)) (by simp [r4, subst_mk])
      (hbase k (by omega)) ?_
    simp only [r4, List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl | rfl)
    · simpa [subst_mk, matF] using leafD I (matF_mem I (k := k) (by omega))
    · simpa [subst_mk, nxtF] using leafD I (nxtF_mem I hk')
    · simpa [subst_mk] using ih (k + 1) (by omega)


theorem deriv_cur00 : Deriv prog (DS I) (DS I) ⟨pCur, [ones 0, ones 0]⟩ := by
  have := deriv_cur I (I.n * I.n - 1) 0 (by omega)
  simpa using this

theorem deriv_reach {v : Fin I.n} (hv : Relation.ReflTransGen I.Adj I.s v) :
    Deriv prog (DS I) (DS I) ⟨pReach, [ones v]⟩ := by
  have hbase : ∀ v : Fin I.n, (⟨pReach, [ones v]⟩ : Fact) ∈ base (DS I) prog := fun v =>
    ⟨reach_mem_sch, rfl, fun c hc => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      exact hc ▸ ones_mem_dom I v.isLt⟩
  induction hv with
  | refl =>
    refine Deriv.rule' (σ := r2)
      (h := fun x => [ones I.s, ones I.t, ones 0, ones (I.n - 1), ones 1].getD x 0)
      (mem_prog.mpr (by simp)) (by simp [r2, subst_mk]) (hbase _) ?_
    simp only [r2, List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl)
    · simpa [subst_mk, infoF] using leafD I (infoF_mem I)
    · simpa [subst_mk] using deriv_cur00 I
  | @tail u v _ huv ih =>
    refine Deriv.rule' (σ := r3)
      (h := fun x => [ones v, ones u, ones 1, ones I.s, ones I.t, ones 0, ones (I.n - 1)].getD x 0)
      (mem_prog.mpr (by simp)) (by simp [r3, subst_mk]) (hbase _) ?_
    simp only [r3, List.mem_cons, List.mem_nil_iff, or_false]
    have hk : (u : ℕ) * I.n + v < I.n * I.n := by
      have := u.isLt; have := v.isLt; nlinarith
    have hdiv : ((u : ℕ) * I.n + v) / I.n = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ I.n_pos, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
    have hmod : ((u : ℕ) * I.n + v) % I.n = v := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    have hadj : adjB I u v = true := by
      simp only [adjB, u.isLt, v.isLt, and_self, dite_true]; exact huv
    rintro a (rfl | rfl | rfl)
    · simpa [subst_mk] using ih
    · have := leafD I (matF_mem I hk)
      simp only [matF, hdiv, hmod, hadj] at this
      simpa [subst_mk] using this
    · simpa [subst_mk, infoF] using leafD I (infoF_mem I)

theorem deriv_goal (h : I ∈ STCON) : Deriv prog (DS I) (DS I) ⟨pGoal, []⟩ := by
  refine Deriv.rule' (σ := r1)
    (h := fun x => [ones I.s, ones I.t, ones 0, ones (I.n - 1), ones 1].getD x 0)
    (mem_prog.mpr (by simp)) (by simp [r1, subst_mk]) ⟨goal_mem_sch, rfl, by simp⟩ ?_
  simp only [r1, List.mem_cons, List.mem_nil_iff, or_false]
  rintro a (rfl | rfl)
  · simpa [subst_mk, infoF] using leafD I (infoF_mem I)
  · simpa [subst_mk] using deriv_reach I h

/-- The instance of `WhyMinimal` produced from a connectivity instance. -/
def red (I : STCONInstance) : Instance := ⟨DS I, [], DS I⟩

/-- **Correctness of the reduction.** -/
theorem isYes_red_iff (c : Case) : IsYes (param c) (red I) ↔ I ∈ STCON := by
  simp only [IsYes, red, param]
  rw [inWhyMin_iff wellFormed]
  constructor
  · rintro ⟨-, -, -, -, hd, -⟩
    exact (reach_of_deriv I hd).2 rfl
  · intro h
    refine ⟨databaseOver I, rfl, by simp, subset_rfl, deriv_goal I h, fun a ha hd => ?_⟩
    have := DS_subset I Set.diff_subset hd (Finset.mem_coe.mpr ha)
    simp at this

end WM.Hard
