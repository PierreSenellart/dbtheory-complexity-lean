import Proof.HardDefs

/-!
# The combinatorics of the hardness proof

Everything is stated on the facts themselves (natural-number constants): the constant
`2 * i` names the `i`-th element of the ordered universe, a pair `(s, x)` is visited at
the index `k = n * s + x`, and the database is described by `DBI`.
-/

open Problem

set_option linter.unusedSectionVars false

namespace ProofDC.Hard

open Classical

/-! ## Generic facts on proof trees -/

/-- All subtrees satisfy the local conditions of a proof tree. -/
def AllOK (D : Finset Fact) (S : PTree) : Prop :=
  ∀ S', PTree.IsSubtree S S' → PTree.LocalOK prog D S'

theorem AllOK.local {D : Finset Fact} {S : PTree} (h : AllOK D S) : PTree.LocalOK prog D S :=
  h S (.refl S)

theorem AllOK.child {D : Finset Fact} {a : Fact} {cs : List PTree} {c : PTree}
    (h : AllOK D (.node a cs)) (hc : c ∈ cs) : AllOK D c :=
  fun S' hS' => h S' (.child a cs c S' hc hS')

theorem leafCount_node_cons (a : Fact) (cs : List PTree) (hcs : cs ≠ []) (α : Fact) :
    (PTree.node a cs).leafCount α = (cs.map fun c => c.leafCount α).sum := by
  unfold PTree.leafCount
  rw [ProofDC.PTree.leaves_node, if_neg hcs, List.count_flatMap]
  rfl

theorem leafCount_leaf (a : Fact) (α : Fact) :
    (PTree.node a []).leafCount α = if a = α then 1 else 0 := by
  unfold PTree.leafCount
  rw [Spec.leaves_node_nil]
  by_cases h : a = α
  · subst h
    simp
  · simp [h]

/-- A subtree whose label has an extensional predicate is a leaf. -/
theorem AllOK.children_nil {D : Finset Fact} {S : PTree} (h : AllOK D S)
    (hp : S.label.pred ≤ 6) : S.children = [] := by
  by_contra hne
  obtain ⟨r, hr, g, hl, -⟩ := h.local.2.2 hne
  have : r.head.pred ∈ prog.idb := ⟨r, hr, rfl⟩
  rw [mem_idb_iff] at this
  have h2 : S.label.pred = r.head.pred := by rw [hl]; rfl
  omega

theorem sum_map_perm {l1 l2 : List PTree} (h : l1.Perm l2) (f : PTree → ℕ) :
    (l1.map f).sum = (l2.map f).sum := (h.map f).sum_eq

/-- Splitting the children of a node justified by a rule: those labelled by intensional
facts (`I`), and the leaves labelled by extensional facts (`E`). -/
theorem children_split {D : Finset Fact} {a : Fact} {cs : List PTree}
    (hS : AllOK D (.node a cs)) (hcs : cs ≠ []) {I E : List Fact}
    (hperm : (cs.map PTree.label).Perm (I ++ E)) (hI : ∀ e ∈ I, 7 ≤ e.pred)
    (hE : ∀ e ∈ E, e.pred ≤ 6) :
    (∀ e ∈ E, e ∈ D) ∧ ∃ cs0 : List PTree, (cs0.map PTree.label).Perm I ∧
      (∀ c ∈ cs0, AllOK D c) ∧
      ∀ α, (PTree.node a cs).leafCount α = (cs0.map fun c => c.leafCount α).sum + E.count α := by
  let p : Fact → Bool := fun f => decide (f.pred ≤ 6)
  let cs1 := cs.filter (p ∘ PTree.label)
  let cs0 := cs.filter (fun c => !(p c.label))
  have hsplit : (cs1 ++ cs0).Perm cs := List.filter_append_perm _ cs
  have hl1 : (cs1.map PTree.label).Perm E := by
    have := hperm.filter p
    rw [List.filter_map, List.filter_append] at this
    have hIf : I.filter p = [] := List.filter_eq_nil_iff.mpr fun e he => by
      have := hI e he
      simp [p]
      omega
    have hEf : E.filter p = E := List.filter_eq_self.mpr fun e he => by simp [p, hE e he]
    rwa [hIf, hEf, List.nil_append] at this
  have hl0 : (cs0.map PTree.label).Perm I := by
    have := hperm.filter (fun f => !(p f))
    rw [List.filter_map, List.filter_append] at this
    have hIf : I.filter (fun f => !(p f)) = I := List.filter_eq_self.mpr fun e he => by
      have := hI e he
      simp [p]
      omega
    have hEf : E.filter (fun f => !(p f)) = [] := List.filter_eq_nil_iff.mpr fun e he => by
      simp [p, hE e he]
    rw [hIf, hEf, List.append_nil] at this
    exact this
  have hleaf : ∀ c ∈ cs1, c.children = [] ∧ c.label ∈ D := by
    intro c hc
    have hc' := List.mem_of_mem_filter hc
    have hp : c.label.pred ≤ 6 := by
      have := (List.mem_filter.mp hc).2
      simpa [p] using this
    have hok := hS.child hc'
    have hnil := hok.children_nil hp
    exact ⟨hnil, hok.local.2.1 hnil⟩
  have hcount1 : ∀ α, (cs1.map fun c => c.leafCount α).sum = (cs1.map PTree.label).count α := by
    intro α
    have : ∀ l : List PTree, (∀ c ∈ l, c.children = []) →
        (l.map fun c => c.leafCount α).sum = (l.map PTree.label).count α := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        intro hl
        obtain ⟨b, ds⟩ := c
        have hds : ds = [] := hl _ List.mem_cons_self
        subst hds
        rw [List.map_cons, List.sum_cons, ih fun c hc => hl c (List.mem_cons_of_mem _ hc),
          List.map_cons, List.count_cons, leafCount_leaf]
        simp only [PTree.label, beq_iff_eq]
        split_ifs <;> omega
    exact this cs1 fun c hc => (hleaf c hc).1
  refine ⟨fun e he => ?_, cs0, hl0, fun c hc => hS.child (List.mem_of_mem_filter hc),
    fun α => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hl1.symm.subset he)
    exact (hleaf c hc).2
  · rw [leafCount_node_cons a cs hcs, ← sum_map_perm hsplit, List.map_append, List.sum_append,
      hcount1, hl1.count_eq]
    omega

theorem perm_singleton_map {cs0 : List PTree} {x : Fact} (h : (cs0.map PTree.label).Perm [x]) :
    ∃ c, cs0 = [c] ∧ c.label = x := by
  have := List.perm_singleton.mp h
  obtain ⟨c, rfl⟩ : ∃ c, cs0 = [c] := by
    rcases cs0 with _ | ⟨c, _ | ⟨d, l⟩⟩ <;> simp_all
  exact ⟨c, rfl, by simpa using this⟩

/-! ## The database, the pairs and the expected leaves -/

noncomputable section Comb

variable (n : ℕ) (InI : ℕ → ℕ → Prop) (ElemI : ℕ → Prop)

/-- The database, on constants: element `i` is named `2 * i`. -/
def DBI (α : Fact) : Prop :=
  α = ⟨0, [0, 0]⟩ ∨ α = ⟨1, [2 * (n - 1), 2 * (n - 1)]⟩ ∨
    (∃ i j, i < n ∧ j + 1 < n ∧ α = ⟨2, [2 * i, 2 * j, 2 * (j + 1)]⟩) ∨
    (∃ i, i + 1 < n ∧ α = ⟨3, [2 * i, 2 * (n - 1), 2 * (i + 1), 0]⟩) ∨
    (∃ i j, i < n ∧ j < n ∧ InI i j ∧ α = ⟨4, [2 * i, 2 * j]⟩) ∨
    (∃ i j, i < n ∧ j < n ∧ ¬InI i j ∧ α = ⟨5, [2 * i, 2 * j]⟩) ∨
    (∃ j, j < n ∧ ElemI j ∧ α = ⟨6, [2 * j]⟩)

/-- The label of the spine node at pair index `k`, in state `b`. -/
def lab (b : Bool) (k : ℕ) : Fact := ⟨stP b, [2 * (k / n), 2 * (k % n)]⟩

/-- The step fact consumed when arriving at pair index `k ≥ 1`. -/
def stepFact (k : ℕ) : Fact :=
  if k % n = 0 then ⟨3, [2 * ((k - 1) / n), 2 * ((k - 1) % n), 2 * (k / n), 2 * (k % n)]⟩
  else ⟨2, [2 * (k / n), 2 * ((k - 1) % n), 2 * (k % n)]⟩

/-- The first fact consumed at pair index `k`: `Init` or the step fact. -/
def headFact (k : ℕ) : Fact := if k = 0 then ⟨0, [0, 0]⟩ else stepFact n k

/-- The membership fact consumed at pair index `k`: `In` or `NotIn`. -/
def memMain (k : ℕ) : Fact :=
  if InI (k / n) (k % n) then ⟨4, [2 * (k / n), 2 * (k % n)]⟩
  else ⟨5, [2 * (k / n), 2 * (k % n)]⟩

/-- The facts consumed at pair index `k` besides the head fact, in state `b`. -/
def memFacts (b : Bool) (k : ℕ) : List Fact :=
  if InI (k / n) (k % n) then
    ⟨4, [2 * (k / n), 2 * (k % n)]⟩ :: (if b then [⟨6, [2 * (k % n)]⟩] else [])
  else [⟨5, [2 * (k / n), 2 * (k % n)]⟩]

/-- All the facts consumed at pair index `k`, the states of the blocks being `st`. -/
def contrib (st : ℕ → Bool) (k : ℕ) : List Fact :=
  headFact n k :: memFacts n InI (st (k / n)) k

theorem count_contrib (st : ℕ → Bool) (k : ℕ) (α : Fact) :
    (contrib n InI st k).count α =
      (if headFact n k = α then 1 else 0) + (if memMain n InI k = α then 1 else 0) +
        (if st (k / n) = true ∧ InI (k / n) (k % n) ∧ α = ⟨6, [2 * (k % n)]⟩ then 1 else 0) := by
  unfold contrib memFacts memMain
  by_cases hI : InI (k / n) (k % n)
  · cases hb : st (k / n)
    · simp only [hI, if_true, List.count_cons, List.count_nil, beq_iff_eq, Bool.false_eq_true,
        if_false, false_and]
      split_ifs <;> omega
    · simp only [hI, if_true, List.count_cons, List.count_nil, beq_iff_eq, true_and]
      split_ifs <;> simp_all
  · simp only [hI, if_false, List.count_cons, List.count_nil, beq_iff_eq, false_and, and_false]
    split_ifs <;> omega

end Comb

/-! ## Decoding database facts -/

section Decode

variable {n : ℕ} {InI : ℕ → ℕ → Prop} {ElemI : ℕ → Prop}

theorem DBI.pred_le {α : Fact} (h : DBI n InI ElemI α) : α.pred ≤ 6 := by
  rcases h with rfl | rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

theorem DBI.init {a b : ℕ} (h : DBI n InI ElemI ⟨0, [a, b]⟩) : a = 0 ∧ b = 0 := by
  rcases h with h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp_all

theorem DBI.fin {a b : ℕ} (h : DBI n InI ElemI ⟨1, [a, b]⟩) :
    a = 2 * (n - 1) ∧ b = 2 * (n - 1) := by
  rcases h with h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp_all

theorem DBI.stepIn {a b c : ℕ} (h : DBI n InI ElemI ⟨2, [a, b, c]⟩) :
    ∃ i j, i < n ∧ j + 1 < n ∧ a = 2 * i ∧ b = 2 * j ∧ c = 2 * (j + 1) := by
  rcases h with h | h | ⟨i, j, hi, hj, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp_all

theorem DBI.stepOut {a b c d : ℕ} (h : DBI n InI ElemI ⟨3, [a, b, c, d]⟩) :
    ∃ i, i + 1 < n ∧ a = 2 * i ∧ b = 2 * (n - 1) ∧ c = 2 * (i + 1) ∧ d = 0 := by
  rcases h with h | h | ⟨_, _, _, _, h⟩ | ⟨i, hi, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp_all

theorem DBI.inF {a b : ℕ} (h : DBI n InI ElemI ⟨4, [a, b]⟩) :
    ∃ i j, i < n ∧ j < n ∧ InI i j ∧ a = 2 * i ∧ b = 2 * j := by
  rcases h with h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨i, j, hi, hj, hij, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp_all

theorem DBI.notInF {a b : ℕ} (h : DBI n InI ElemI ⟨5, [a, b]⟩) :
    ∃ i j, i < n ∧ j < n ∧ ¬InI i j ∧ a = 2 * i ∧ b = 2 * j := by
  rcases h with h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨i, j, hi, hj, hij, h⟩ | ⟨_, _, _, h⟩ <;> simp_all

end Decode

theorem divmod_of {n : ℕ} (hn : 0 < n) {k q r : ℕ} (h : n * q + r = k) (hr : r < n) :
    k / n = q ∧ k % n = r :=
  (Nat.div_mod_unique hn).mpr ⟨by omega, hr⟩

theorem stP_inj {b b' : Bool} (h : stP b = stP b') : b = b' := by
  cases b <;> cases b' <;> simp_all [stP]

theorem stP_ge (b : Bool) : 7 ≤ stP b := by cases b <;> simp [stP]

theorem stP_le (b : Bool) : stP b ≤ 8 := by cases b <;> simp [stP]

/-! ## From a proof tree to an exact cover -/

section Back

variable {n : ℕ} {InI : ℕ → ℕ → Prop} {ElemI : ℕ → Prop} {D : Finset Fact}

/-- The consumed membership facts, once known to be in the database. -/
theorem memAlt_ground (hD : ∀ α, α ∈ D ↔ DBI n InI ElemI α) {b k' : Bool} {sv xv k : ℕ}
    {h : ℕ → ℕ} (hs : h sv = 2 * (k / n)) (hx : h xv = 2 * (k % n))
    (hin : ∀ e ∈ (memAlt b k' sv xv).map (Atom.ground h), e ∈ D) :
    (memAlt b k' sv xv).map (Atom.ground h) = memFacts n InI b k := by
  cases k'
  · have h5 := (hD _).mp (hin ⟨5, [h sv, h xv]⟩ (by simp [memAlt, Atom.ground]))
    obtain ⟨i, j, -, -, hij, hi, hj⟩ := h5.notInF
    have hi' : i = k / n := by omega
    have hj' : j = k % n := by omega
    subst hi' hj'
    simp [memAlt, memFacts, hij, Atom.ground, hs, hx]
  · have h4 := (hD _).mp (hin ⟨4, [h sv, h xv]⟩ (by simp [memAlt, Atom.ground]))
    obtain ⟨i, j, -, -, hij, hi, hj⟩ := h4.inF
    have hi' : i = k / n := by omega
    have hj' : j = k % n := by omega
    subst hi' hj'
    cases b <;> simp [memAlt, memFacts, hij, Atom.ground, hs, hx]

theorem memAlt_pred {b k' : Bool} {sv xv : ℕ} {h : ℕ → ℕ} :
    ∀ e ∈ (memAlt b k' sv xv).map (Atom.ground h), e.pred ≤ 6 := by
  intro e he
  cases k' <;> cases b <;> simp [memAlt, Atom.ground] at he <;> rcases he with rfl | rfl <;> simp

theorem spine (hD : ∀ α, α ∈ D ↔ DBI n InI ElemI α) (hn : 0 < n) :
    ∀ k, k < n * n → ∀ (b : Bool) (S : PTree), AllOK D S → S.label = lab n b k →
      ∃ st : ℕ → Bool, st (k / n) = b ∧
        ∀ α, S.leafCount α = ∑ j ∈ Finset.range (k + 1), (contrib n InI st j).count α := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk b S hS hlab
  obtain ⟨a, cs⟩ := S
  change a = lab n b k at hlab
  have hcs : cs ≠ [] := by
    intro hnil
    have := (hD _).mp (hS.local.2.1 hnil)
    have := this.pred_le
    change a.pred ≤ 6 at this
    rw [hlab] at this
    have := stP_ge b
    simp only [lab] at *
    omega
  obtain ⟨r, hr, h, hhead, hperm⟩ := hS.local.2.2 hcs
  change a = _ at hhead
  change (cs.map PTree.label).Perm _ at hperm
  have hkq := Nat.div_add_mod k n
  have hkr := Nat.mod_lt k hn
  rcases mem_rules.mp hr with ⟨b', k', rfl⟩ | ⟨b', k', rfl⟩ | ⟨b0, b', k', rfl⟩ | ⟨b', rfl⟩
  · -- start
    rw [hlab] at hhead
    simp only [lab, startRule, Atom.ground, List.map_cons, List.map_nil, Fact.mk.injEq,
      List.cons.injEq, and_true] at hhead
    obtain ⟨hb, h0, h1⟩ := hhead
    have hb' := stP_inj hb
    subst hb'
    obtain ⟨hE, cs0, hl0, -, hcount⟩ := children_split hS hcs (I := []) (hperm := hperm)
      (by simp) (by
        intro e he
        simp only [startRule, List.map_cons, List.mem_cons] at he
        rcases he with rfl | he
        · simp [Atom.ground]
        · exact memAlt_pred e he)
    have hinit := (hD _).mp (hE ⟨0, [h 0, h 1]⟩ (by simp [startRule, Atom.ground]))
    obtain ⟨hz0, hz1⟩ := hinit.init
    have hk0 : k = 0 := by
      have : k / n = 0 := by omega
      have : k % n = 0 := by omega
      rw [← hkq]
      simp [*]
    subst hk0
    have hmem := memAlt_ground hD (b := b) (k' := k') (sv := 0) (xv := 1) (k := 0) (h := h)
      (by omega) (by omega) (fun e he => hE e (by simp [startRule, he]))
    have hcs0 : cs0 = [] := by simpa using hl0
    subst hcs0
    refine ⟨fun _ => b, rfl, fun α => ?_⟩
    rw [hcount α, Finset.sum_range_one]
    simp only [List.map_nil, List.sum_nil, zero_add, startRule, List.map_cons, contrib,
      headFact, if_true, Atom.ground]
    rw [hmem, hz0, hz1]
  · -- inner
    rw [hlab] at hhead
    simp only [lab, innerRule, Atom.ground, List.map_cons, List.map_nil, Fact.mk.injEq,
      List.cons.injEq, and_true] at hhead
    obtain ⟨hb, h0, h2⟩ := hhead
    have hb' := stP_inj hb
    subst hb'
    obtain ⟨hE, cs0, hl0, hok0, hcount⟩ := children_split hS hcs
      (I := [⟨stP b, [h 0, h 1]⟩]) (hperm := hperm)
      (by simp [stP_ge]) (by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · simp [Atom.ground]
        · exact memAlt_pred e he)
    have hstep := (hD _).mp (hE ⟨2, [h 0, h 1, h 2]⟩ (by simp [Atom.ground]))
    obtain ⟨i, j, hi, hj, hi0, hj1, hj2⟩ := hstep.stepIn
    have hkn : k / n = i := by omega
    have hkm : k % n = j + 1 := by omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h' | h'
      · subst h'
        simp at hkm
      · exact h'
    have hkq' : n * i + (j + 1) = k := by rw [← hkn, ← hkm]; exact hkq
    obtain ⟨hq1, hr1⟩ := divmod_of hn (k := k - 1) (q := i) (r := j) (by omega) (by omega)
    obtain ⟨c0, rfl, hc0⟩ := perm_singleton_map hl0
    have hlab0 : c0.label = lab n b (k - 1) := by
      rw [hc0]
      simp only [lab, hq1, hr1]
      rw [hi0, hj1]
    obtain ⟨st, hst, hcnt⟩ := ih (k - 1) (by omega) (by omega) b c0
      (hok0 c0 List.mem_cons_self) hlab0
    have hmem := memAlt_ground hD (b := b) (k' := k') (sv := 0) (xv := 2) (k := k) (h := h)
      (by omega) (by omega) (fun e he => hE e (by simp [he]))
    refine ⟨st, by rw [hkn, ← hq1, hst], fun α => ?_⟩
    rw [hcount α, List.map_singleton, List.sum_singleton, hcnt α,
      show k - 1 + 1 = k by omega, Finset.sum_range_succ]
    congr 1
    have hhd : headFact n k = ⟨2, [h 0, h 1, h 2]⟩ := by
      simp only [headFact, stepFact, if_neg (show k ≠ 0 by omega), if_neg (show k % n ≠ 0 by omega)]
      rw [h0, h2, hr1, hj1]
    simp only [contrib, hhd]
    rw [show st (k / n) = b by rw [hkn, ← hq1, hst], ← hmem]
    rfl
  · -- outer
    rw [hlab] at hhead
    simp only [lab, outerRule, Atom.ground, List.map_cons, List.map_nil, Fact.mk.injEq,
      List.cons.injEq, and_true] at hhead
    obtain ⟨hb, h3, h2⟩ := hhead
    have hb' := stP_inj hb
    subst hb'
    obtain ⟨hE, cs0, hl0, hok0, hcount⟩ := children_split hS hcs
      (I := [⟨stP b0, [h 0, h 1]⟩]) (hperm := hperm)
      (by simp [stP_ge]) (by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · simp [Atom.ground]
        · exact memAlt_pred e he)
    have hstep := (hD _).mp (hE ⟨3, [h 0, h 1, h 3, h 2]⟩ (by simp [Atom.ground]))
    obtain ⟨i, hi, hi0, hi1, hi3, hi2⟩ := hstep.stepOut
    have hkn : k / n = i + 1 := by omega
    have hkm : k % n = 0 := by omega
    obtain ⟨hq1, hr1⟩ := divmod_of hn (k := k - 1) (q := i) (r := n - 1)
      (by rw [hkn, hkm] at hkq; rw [← hkq, Nat.mul_succ]; omega) (by omega)
    obtain ⟨c0, rfl, hc0⟩ := perm_singleton_map hl0
    have hlab0 : c0.label = lab n b0 (k - 1) := by
      rw [hc0]
      simp only [lab, hq1, hr1]
      rw [hi0, hi1]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h' | h'
      · subst h'
        simp at hkn
      · exact h'
    obtain ⟨st, hst, hcnt⟩ := ih (k - 1) (by omega) (by omega) b0 c0
      (hok0 c0 List.mem_cons_self) hlab0
    have hmem := memAlt_ground hD (b := b) (k' := k') (sv := 3) (xv := 2) (k := k) (h := h)
      (by omega) (by omega) (fun e he => hE e (by simp [he]))
    refine ⟨Function.update st (k / n) b, by simp, fun α => ?_⟩
    rw [hcount α, List.map_singleton, List.sum_singleton, hcnt α,
      show k - 1 + 1 = k by omega, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j / n < k / n := by
        have : j / n ≤ (k - 1) / n := Nat.div_le_div_right (by simp at hj; omega)
        omega
      simp only [contrib, Function.update_of_ne hjk.ne]
    · have hhd : headFact n k = ⟨3, [h 0, h 1, h 3, h 2]⟩ := by
        simp only [headFact, stepFact, if_neg (show k ≠ 0 by omega), if_pos hkm]
        rw [hq1, hr1, hkn, hkm, hi0, hi1, hi3, hi2]
      simp only [contrib, hhd, Function.update_self]
      rw [← hmem]
      rfl
  · -- done: impossible
    rw [hlab] at hhead
    have h9 := congrArg Fact.pred hhead
    simp only [lab, doneRule, Atom.ground] at h9
    have := stP_le b
    omega

theorem sum_range_mul (n : ℕ) (f : ℕ → ℕ) : ∀ m : ℕ,
    ∑ k ∈ Finset.range (n * m), f k = ∑ i ∈ Finset.range m, ∑ x ∈ Finset.range n, f (n * i + x)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul n f m, Finset.sum_range_succ]

theorem nn_sub_one (hn : 0 < n) : (n * n - 1) / n = n - 1 ∧ (n * n - 1) % n = n - 1 := by
  have : n * (n - 1) + n = n * n := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  exact divmod_of hn (by omega) (by omega)

/-- The number of `U(x)` leaves, for the expected leaves. -/
theorem sum_count_U (hn : 0 < n) (st : ℕ → Bool) {j : ℕ} (hj : j < n) :
    ∑ k ∈ Finset.range (n * n), (contrib n InI st k).count ⟨6, [2 * j]⟩ =
      ((Finset.range n).filter fun i => st i = true ∧ InI i j).card := by
  rw [sum_range_mul, Finset.card_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  rw [Finset.sum_eq_single j]
  · obtain ⟨hq, hr⟩ := divmod_of hn (k := n * i + j) (q := i) (r := j) rfl hj
    rw [count_contrib, hq, hr]
    have h1 : headFact n (n * i + j) ≠ ⟨6, [2 * j]⟩ := by
      unfold headFact stepFact
      split_ifs <;> simp
    have h2 : memMain n InI (n * i + j) ≠ ⟨6, [2 * j]⟩ := by
      unfold memMain
      split_ifs <;> simp
    simp only [h1, h2, if_false, true_and, zero_add, and_true]
  · intro x hx hxj
    have hx' : x < n := Finset.mem_range.mp hx
    obtain ⟨hq, hr⟩ := divmod_of hn (k := n * i + x) (q := i) (r := x) rfl hx'
    rw [count_contrib, hr]
    have h1 : headFact n (n * i + x) ≠ ⟨6, [2 * j]⟩ := by
      unfold headFact stepFact
      split_ifs <;> simp
    have h2 : memMain n InI (n * i + x) ≠ ⟨6, [2 * j]⟩ := by
      unfold memMain
      split_ifs <;> simp
    have h3 : ¬ (⟨6, [2 * j]⟩ : Fact) = ⟨6, [2 * x]⟩ := by
      simp only [Fact.mk.injEq, List.cons.injEq, and_true, true_and]
      omega
    simp [h1, h2, h3]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

theorem cover_of_tree (hD : ∀ α, α ∈ D ↔ DBI n InI ElemI α) (hn : 0 < n) (T : PTree)
    (hT : AllOK D T) (hroot : T.label = ⟨9, []⟩)
    (hbag : ∀ α, α ∈ D → T.leafCount α = 1) :
    ∃ st : ℕ → Bool, ∀ j < n, ElemI j →
      ((Finset.range n).filter fun i => st i = true ∧ InI i j).card = 1 := by
  obtain ⟨a, cs⟩ := T
  change a = _ at hroot
  subst hroot
  have hcs : cs ≠ [] := by
    intro hnil
    have := ((hD _).mp (hT.local.2.1 hnil)).pred_le
    simp [PTree.label] at this
  obtain ⟨r, hr, h, hhead, hperm⟩ := hT.local.2.2 hcs
  change _ = _ at hhead
  change (cs.map PTree.label).Perm _ at hperm
  rcases mem_rules.mp hr with ⟨b', k', rfl⟩ | ⟨b', k', rfl⟩ | ⟨b0, b', k', rfl⟩ | ⟨b, rfl⟩
  · have := congrArg Fact.pred hhead
    simp only [startRule, Atom.ground, PTree.label] at this
    have := stP_le b'
    omega
  · have := congrArg Fact.pred hhead
    simp only [innerRule, Atom.ground, PTree.label] at this
    have := stP_le b'
    omega
  · have := congrArg Fact.pred hhead
    simp only [outerRule, Atom.ground, PTree.label] at this
    have := stP_le b'
    omega
  obtain ⟨hE, cs0, hl0, hok0, hcount⟩ := children_split hT hcs
    (I := [⟨stP b, [h 0, h 1]⟩]) (E := [⟨1, [h 0, h 1]⟩]) (hperm := hperm)
    (by simp [stP_ge]) (by simp)
  obtain ⟨h0, h1⟩ := ((hD _).mp (hE _ List.mem_cons_self)).fin
  obtain ⟨c0, rfl, hc0⟩ := perm_singleton_map hl0
  obtain ⟨hq, hrr⟩ := nn_sub_one hn
  have hnn : n * n - 1 < n * n := by
    have : 0 < n * n := Nat.mul_pos hn hn
    omega
  obtain ⟨st, -, hcnt⟩ := spine hD hn (n * n - 1) hnn b c0 (hok0 c0 List.mem_cons_self)
    (by rw [hc0, h0, h1]; simp only [lab, hq, hrr])
  refine ⟨st, fun j hj hEj => ?_⟩
  have hU : (⟨6, [2 * j]⟩ : Fact) ∈ D := (hD _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr ⟨j, hj, hEj, rfl⟩))))))
  have h1' := hbag _ hU
  rw [hcount, List.map_singleton, List.sum_singleton, hcnt,
    show n * n - 1 + 1 = n * n by omega, sum_count_U hn st hj] at h1'
  simpa using h1'

end Back

/-! ## From an exact cover to an unambiguous proof tree -/

/-- A leaf. -/
def leafT (α : Fact) : PTree := .node α []

section Forward

variable {n : ℕ} {InI : ℕ → ℕ → Prop} {ElemI : ℕ → Prop}

variable (n InI) in
/-- The spine up to pair index `k`, the states of the blocks being `st`. -/
noncomputable def treeT (st : ℕ → Bool) : ℕ → PTree
  | 0 => .node (lab n (st (0 / n)) 0)
      (leafT (headFact n 0) :: (memFacts n InI (st (0 / n)) 0).map leafT)
  | k + 1 => .node (lab n (st ((k + 1) / n)) (k + 1))
      (treeT st k :: leafT (headFact n (k + 1)) ::
        (memFacts n InI (st ((k + 1) / n)) (k + 1)).map leafT)

variable (n InI) in
/-- The whole proof tree. -/
noncomputable def rootT (st : ℕ → Bool) : PTree :=
  .node ⟨9, []⟩ [treeT n InI st (n * n - 1), leafT ⟨1, [2 * (n - 1), 2 * (n - 1)]⟩]

theorem label_treeT (st : ℕ → Bool) (k : ℕ) :
    (treeT n InI st k).label = lab n (st (k / n)) k := by
  cases k <;> rfl

theorem sum_leafT (l : List Fact) (α : Fact) :
    ((l.map leafT).map fun c => c.leafCount α).sum = l.count α := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, leafT, leafCount_leaf, List.count_cons]
    simp only [beq_iff_eq]
    omega

theorem leafCount_treeT (st : ℕ → Bool) (α : Fact) : ∀ k,
    (treeT n InI st k).leafCount α = ∑ j ∈ Finset.range (k + 1), (contrib n InI st j).count α
  | 0 => by
    rw [treeT, leafCount_node_cons _ _ (by simp), List.map_cons, List.sum_cons, sum_leafT,
      Finset.sum_range_one, leafT, leafCount_leaf, contrib, List.count_cons]
    simp only [beq_iff_eq]
    omega
  | k + 1 => by
    rw [treeT, leafCount_node_cons _ _ (by simp), List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, sum_leafT, leafCount_treeT st α k, Finset.sum_range_succ (n := k + 1),
      leafT, leafCount_leaf, contrib, List.count_cons]
    simp only [beq_iff_eq]
    omega

theorem leafCount_rootT (st : ℕ → Bool) (hn : 0 < n) (α : Fact) :
    (rootT n InI st).leafCount α = ∑ j ∈ Finset.range (n * n), (contrib n InI st j).count α +
      (if (⟨1, [2 * (n - 1), 2 * (n - 1)]⟩ : Fact) = α then 1 else 0) := by
  have : 0 < n * n := Nat.mul_pos hn hn
  rw [rootT, leafCount_node_cons _ _ (by simp), List.map_cons, List.map_singleton,
    List.sum_cons, List.sum_singleton, leafCount_treeT, show n * n - 1 + 1 = n * n by omega,
    leafT, leafCount_leaf]

theorem succ_div_of_mod_ne (hn : 0 < n) {k : ℕ} (h : (k + 1) % n ≠ 0) :
    (k + 1) / n = k / n ∧ k % n + 1 = (k + 1) % n := by
  have h1 := Nat.div_add_mod (k + 1) n
  have h2 := Nat.mod_lt (k + 1) hn
  obtain ⟨hq, hr⟩ := divmod_of hn (k := k) (q := (k + 1) / n) (r := (k + 1) % n - 1)
    (by omega) (by omega)
  omega

theorem succ_div_of_mod_eq (hn : 0 < n) {k : ℕ} (h : (k + 1) % n = 0) :
    (k + 1) / n = k / n + 1 ∧ k % n = n - 1 := by
  have h1 := Nat.div_add_mod (k + 1) n
  rw [h, Nat.add_zero] at h1
  have hpos : 0 < (k + 1) / n := by
    rcases Nat.eq_zero_or_pos ((k + 1) / n) with h0 | h0
    · rw [h0] at h1
      simp at h1
    · exact h0
  have h3 : n * ((k + 1) / n - 1) + n = k + 1 := by
    rw [← Nat.mul_succ, show ((k + 1) / n - 1).succ = (k + 1) / n by omega, h1]
  obtain ⟨hq, hr⟩ := divmod_of hn (k := k) (q := (k + 1) / n - 1) (r := n - 1)
    (by omega) (by omega)
  omega

theorem dom_two_mul {D : Finset Fact} (hD : ∀ α, α ∈ D ↔ DBI n InI ElemI α) {i : ℕ}
    (hi : i < n) : 2 * i ∈ dom D := by
  by_cases hI : InI i i
  · exact ⟨⟨4, [2 * i, 2 * i]⟩, (hD _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, i, hi, hi, hI, rfl⟩))))), by simp⟩
  · exact ⟨⟨5, [2 * i, 2 * i]⟩, (hD _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, i, hi, hi, hI, rfl⟩)))))), by simp⟩

theorem headFact_mem (hn : 0 < n) {k : ℕ} (hk : k < n * n) : DBI n InI ElemI (headFact n k) := by
  rcases k with _ | k
  · exact Or.inl rfl
  · have hq := Nat.div_lt_iff_lt_mul hn |>.mpr (show k + 1 < n * n from hk)
    have hq' := Nat.div_lt_iff_lt_mul hn |>.mpr (show k < n * n by omega)
    simp only [headFact, Nat.add_one_ne_zero, if_false, stepFact, Nat.add_sub_cancel]
    by_cases hm : (k + 1) % n = 0
    · rw [if_pos hm]
      obtain ⟨h1, h2⟩ := succ_div_of_mod_eq hn hm
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k / n, by omega, ?_⟩)))
      rw [h1, h2, hm]
    · rw [if_neg hm]
      obtain ⟨h1, h2⟩ := succ_div_of_mod_ne hn hm
      have := Nat.mod_lt (k + 1) hn
      refine Or.inr (Or.inr (Or.inl ⟨(k + 1) / n, k % n, by omega, by omega, ?_⟩))
      rw [h2]

theorem memFacts_mem (hn : 0 < n) {k : ℕ} (hk : k < n * n) (b : Bool) (hb : b = true →
    InI (k / n) (k % n) → ElemI (k % n)) : ∀ e ∈ memFacts n InI b k, DBI n InI ElemI e := by
  have hq := Nat.div_lt_iff_lt_mul hn |>.mpr hk
  have hr := Nat.mod_lt k hn
  intro e he
  by_cases hI : InI (k / n) (k % n)
  · have hin : DBI n InI ElemI ⟨4, [2 * (k / n), 2 * (k % n)]⟩ :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hq, hr, hI, rfl⟩))))
    cases b
    · simp only [memFacts, if_pos hI, Bool.false_eq_true, if_false, List.mem_singleton] at he
      exact he ▸ hin
    · simp only [memFacts, if_pos hI, if_true, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hin
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hr, hb rfl hI, rfl⟩)))))
  · simp only [memFacts, if_neg hI, List.mem_singleton] at he
    subst he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hq, hr, hI, rfl⟩)))))

theorem eq_of_divmod {k k' : ℕ} (h1 : k / n = k' / n) (h2 : k % n = k' % n) : k = k' := by
  rw [← Nat.div_add_mod k n, ← Nat.div_add_mod k' n, h1, h2]

theorem lt_nn {i j : ℕ} (hi : i < n) (hj : j < n) : n * i + j < n * n := by
  have : n * (i + 1) ≤ n * n := Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at this
  omega

theorem headFact_inj (hn : 0 < n) {k k' : ℕ} (h : headFact n k = headFact n k') : k = k' := by
  rcases k with _ | k <;> rcases k' with _ | k'
  · rfl
  · exfalso
    revert h
    simp only [headFact, stepFact, Nat.add_one_ne_zero, if_true, if_false]
    split_ifs <;> simp
  · exfalso
    revert h
    simp only [headFact, stepFact, Nat.add_one_ne_zero, if_true, if_false]
    split_ifs <;> simp
  · simp only [headFact, stepFact, Nat.add_one_ne_zero, if_false] at h
    split_ifs at h with h1 h2 h2 <;>
      simp only [Fact.mk.injEq, List.cons.injEq, and_true, OfNat.ofNat_ne_one,
        reduceCtorEq, false_and, Nat.reduceEqDiff] at h
    · exact eq_of_divmod (n := n) (by omega) (by omega)
    · exact eq_of_divmod (n := n) (by omega) (by omega)

theorem memMain_inj {k k' : ℕ} (h : memMain n InI k = memMain n InI k') : k = k' := by
  unfold memMain at h
  split_ifs at h <;>
    simp only [Fact.mk.injEq, List.cons.injEq, and_true, reduceCtorEq, false_and,
      Nat.reduceEqDiff] at h <;>
    exact eq_of_divmod (n := n) (by omega) (by omega)

theorem headFact_pred (k : ℕ) :
    (headFact n k).pred = 0 ∨ (headFact n k).pred = 2 ∨ (headFact n k).pred = 3 := by
  unfold headFact stepFact
  split_ifs <;> simp

theorem memMain_pred (k : ℕ) :
    (memMain n InI k).pred = 4 ∨ (memMain n InI k).pred = 5 := by
  unfold memMain
  split_ifs <;> simp

theorem sum_ind_one {N : ℕ} {f : ℕ → Fact} (hinj : ∀ k k', f k = f k' → k = k') {α : Fact}
    {k0 : ℕ} (hk0 : k0 < N) (h0 : f k0 = α) :
    ∑ k ∈ Finset.range N, (if f k = α then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single k0]
  · simp [h0]
  · intro k _ hne
    rw [if_neg]
    intro h
    exact hne (hinj k k0 (h.trans h0.symm))
  · intro h
    exact absurd (Finset.mem_range.mpr hk0) h

theorem sum_ind_zero {N : ℕ} {f : ℕ → Fact} {α : Fact} (h : ∀ k, f k ≠ α) :
    ∑ k ∈ Finset.range N, (if f k = α then 1 else 0) = 0 :=
  Finset.sum_eq_zero fun k _ => if_neg (h k)

theorem leafCount_rootT_eq (hn : 0 < n) (st : ℕ → Bool) (α : Fact) :
    (rootT n InI st).leafCount α =
      ∑ k ∈ Finset.range (n * n), (if headFact n k = α then 1 else 0) +
      ∑ k ∈ Finset.range (n * n), (if memMain n InI k = α then 1 else 0) +
      ∑ k ∈ Finset.range (n * n), (contrib n InI st k).count α -
      ∑ k ∈ Finset.range (n * n), (if headFact n k = α then 1 else 0) -
      ∑ k ∈ Finset.range (n * n), (if memMain n InI k = α then 1 else 0) +
      (if (⟨1, [2 * (n - 1), 2 * (n - 1)]⟩ : Fact) = α then 1 else 0) := by
  rw [leafCount_rootT st hn α]
  have : ∀ k, (if headFact n k = α then 1 else 0) + (if memMain n InI k = α then 1 else 0) ≤
      (contrib n InI st k).count α := fun k => by rw [count_contrib]; omega
  have := Finset.sum_le_sum (s := Finset.range (n * n)) fun k _ => this k
  rw [Finset.sum_add_distrib] at this
  omega

/-- Every fact of the database labels exactly one leaf. -/
theorem leafCount_rootT_one (hn : 0 < n) (st : ℕ → Bool)
    (hcov : ∀ j < n, ElemI j → ((Finset.range n).filter fun i => st i = true ∧ InI i j).card = 1)
    {α : Fact} (hα : DBI n InI ElemI α) : (rootT n InI st).leafCount α = 1 := by
  rw [leafCount_rootT st hn α]
  have hsplit : ∑ k ∈ Finset.range (n * n), (contrib n InI st k).count α =
      ∑ k ∈ Finset.range (n * n), (if headFact n k = α then 1 else 0) +
      ∑ k ∈ Finset.range (n * n), (if memMain n InI k = α then 1 else 0) +
      ∑ k ∈ Finset.range (n * n), (if st (k / n) = true ∧ InI (k / n) (k % n) ∧
        α = ⟨6, [2 * (k % n)]⟩ then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => count_contrib n InI st k α
  have hU0 : α.pred ≠ 6 → ∑ k ∈ Finset.range (n * n), (if st (k / n) = true ∧
      InI (k / n) (k % n) ∧ α = ⟨6, [2 * (k % n)]⟩ then 1 else 0) = 0 := by
    intro hp
    refine Finset.sum_eq_zero fun k _ => if_neg ?_
    rintro ⟨-, -, rfl⟩
    exact hp rfl
  have hhinj : ∀ k k', headFact n k = headFact n k' → k = k' := fun _ _ h => headFact_inj hn h
  have hminj : ∀ k k', memMain n InI k = memMain n InI k' → k = k' := fun _ _ h => memMain_inj h
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  rcases hα with rfl | rfl | ⟨i, j, hi, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, hij, rfl⟩ |
    ⟨i, j, hi, hj, hij, rfl⟩ | ⟨j, hj, hEj, rfl⟩
  · rw [hsplit, hU0 (by simp), sum_ind_one hhinj hnn (k0 := 0) (by simp [headFact]),
      sum_ind_zero fun k h => by have := memMain_pred (n := n) (InI := InI) k; rw [h] at this; simp at this]
    simp
  · rw [hsplit, hU0 (by simp),
      sum_ind_zero fun k h => by have := headFact_pred (n := n) k; rw [h] at this; simp at this,
      sum_ind_zero fun k h => by have := memMain_pred (n := n) (InI := InI) k; rw [h] at this; simp at this]
    simp
  · obtain ⟨hq, hr⟩ := divmod_of hn (k := n * i + j) (q := i) (r := j) rfl (by omega)
    have hk : n * i + (j + 1) < n * n := lt_nn hi hj
    obtain ⟨hq', hr'⟩ := divmod_of hn (k := n * i + (j + 1)) (q := i) (r := j + 1) rfl hj
    rw [hsplit, hU0 (by simp), sum_ind_one hhinj hk (k0 := n * i + (j + 1)) (by
        simp only [headFact, stepFact, show n * i + (j + 1) ≠ 0 by omega, if_false,
          show n * i + (j + 1) - 1 = n * i + j by omega, hq', hr', hr, Nat.add_one_ne_zero]),
      sum_ind_zero fun k h => by have := memMain_pred (n := n) (InI := InI) k; rw [h] at this; simp at this]
    simp
  · have hmul : n * (i + 1) = n * i + n := Nat.mul_succ n i
    have hk : n * i + n < n * n := by have := lt_nn hi hn; omega
    obtain ⟨hq', hr'⟩ := divmod_of hn (k := n * i + n) (q := i + 1) (r := 0) (by omega) hn
    obtain ⟨hq, hr⟩ := divmod_of hn (k := n * i + n - 1) (q := i) (r := n - 1)
      (by omega) (by omega)
    rw [hsplit, hU0 (by simp), sum_ind_one hhinj hk (k0 := n * i + n) (by
        simp only [headFact, stepFact, show n * i + n ≠ 0 by omega, if_false, hr', if_true, hq,
          hr, hq']),
      sum_ind_zero fun k h => by have := memMain_pred (n := n) (InI := InI) k; rw [h] at this; simp at this]
    simp
  · have hk : n * i + j < n * n := lt_nn hi hj
    obtain ⟨hq, hr⟩ := divmod_of hn (k := n * i + j) (q := i) (r := j) rfl hj
    rw [hsplit, hU0 (by simp),
      sum_ind_zero fun k h => by have := headFact_pred (n := n) k; rw [h] at this; simp at this,
      sum_ind_one hminj hk (k0 := n * i + j) (by simp only [memMain, hq, hr, if_pos hij])]
    simp
  · have hk : n * i + j < n * n := lt_nn hi hj
    obtain ⟨hq, hr⟩ := divmod_of hn (k := n * i + j) (q := i) (r := j) rfl hj
    rw [hsplit, hU0 (by simp),
      sum_ind_zero fun k h => by have := headFact_pred (n := n) k; rw [h] at this; simp at this,
      sum_ind_one hminj hk (k0 := n * i + j) (by simp only [memMain, hq, hr, if_neg hij])]
    simp
  · have := sum_count_U hn st (InI := InI) hj
    rw [this, hcov j hj hEj]
    simp

theorem isSubtree_node_cases {a : Fact} {cs : List PTree} {S : PTree}
    (h : PTree.IsSubtree (.node a cs) S) : S = .node a cs ∨ ∃ c ∈ cs, PTree.IsSubtree c S := by
  cases h with
  | refl => exact Or.inl rfl
  | child _ _ c _ hc h' => exact Or.inr ⟨c, hc, h'⟩

theorem isSubtree_leafT {α : Fact} {S : PTree} (h : PTree.IsSubtree (leafT α) S) :
    S = leafT α := by
  rcases isSubtree_node_cases h with h | ⟨c, hc, -⟩
  · exact h
  · simp at hc

theorem isSubtree_treeT (st : ℕ → Bool) : ∀ k S, PTree.IsSubtree (treeT n InI st k) S →
    (∃ j ≤ k, S = treeT n InI st j) ∨ (∃ j ≤ k, ∃ α ∈ contrib n InI st j, S = leafT α)
  | 0, S, h => by
    rw [treeT] at h
    rcases isSubtree_node_cases h with h | ⟨c, hc, hS⟩
    · exact Or.inl ⟨0, le_rfl, by rw [h, treeT]⟩
    · right
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨α, hα, rfl⟩
      · exact ⟨0, le_rfl, _, List.mem_cons_self, isSubtree_leafT hS⟩
      · exact ⟨0, le_rfl, α, List.mem_cons_of_mem _ hα, isSubtree_leafT hS⟩
  | k + 1, S, h => by
    rw [treeT] at h
    rcases isSubtree_node_cases h with h | ⟨c, hc, hS⟩
    · exact Or.inl ⟨k + 1, le_rfl, by rw [h, treeT]⟩
    · simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | ⟨α, hα, rfl⟩
      · rcases isSubtree_treeT st k S hS with ⟨j, hj, rfl⟩ | ⟨j, hj, α, hα, rfl⟩
        · exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr ⟨j, by omega, α, hα, rfl⟩
      · exact Or.inr ⟨k + 1, le_rfl, _, List.mem_cons_self, isSubtree_leafT hS⟩
      · exact Or.inr ⟨k + 1, le_rfl, α, List.mem_cons_of_mem _ hα, isSubtree_leafT hS⟩

/-- Reading variables off a list. -/
def hfun (l : List ℕ) : ℕ → ℕ := fun v => l.getD v 0

theorem memAlt_ground_eq {b : Bool} {k sv xv : ℕ} {h : ℕ → ℕ} (hs : h sv = 2 * (k / n))
    (hx : h xv = 2 * (k % n)) :
    (memAlt b (decide (InI (k / n) (k % n))) sv xv).map (Atom.ground h) =
      memFacts n InI b k := by
  by_cases hI : InI (k / n) (k % n)
  · cases b <;> simp [memAlt, memFacts, hI, Atom.ground, hs, hx]
  · simp [memAlt, memFacts, hI, Atom.ground, hs, hx]

theorem map_label_leafT (l : List Fact) : (l.map leafT).map PTree.label = l := by
  simp [List.map_map, Function.comp_def, leafT, PTree.label]

theorem DBI.args_length {α : Fact} (h : DBI n InI ElemI α) :
    α.args.length = prog.arity α.pred := by
  rcases h with rfl | rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [arity_eq]

section OK

variable {D : Finset Fact} (hD : ∀ α, α ∈ D ↔ DBI n InI ElemI α) (hn : 0 < n)
include hD

theorem leafT_ok {α : Fact} (hα : DBI n InI ElemI α) : PTree.LocalOK prog D (leafT α) := by
  refine ⟨⟨⟨(mem_sch_iff _).mpr (by have := hα.pred_le; change α.pred ≤ 9; omega),
    hα.args_length⟩,
    fun c hc => ⟨α, (hD α).mpr hα, hc⟩⟩, fun _ => (hD α).mpr hα, fun h => absurd rfl h⟩

include hn

theorem lab_inBase (b : Bool) {k : ℕ} (hk : k < n * n) : InBase prog D (lab n b k) := by
  have hq := Nat.div_lt_iff_lt_mul hn |>.mpr hk
  have hr := Nat.mod_lt k hn
  refine ⟨⟨(mem_sch_iff _).mpr (by have := stP_le b; change stP b ≤ 9; omega), ?_⟩, ?_⟩
  · cases b <;> simp [lab, stP, arity_eq]
  · intro c hc
    simp only [lab, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact dom_two_mul hD hq
    · exact dom_two_mul hD hr

theorem treeT_ok (st : ℕ → Bool) : ∀ k, k < n * n → PTree.LocalOK prog D (treeT n InI st k)
  | 0, hk => by
    refine ⟨?_, fun h => absurd h (by simp [treeT, PTree.children]), fun _ => ?_⟩
    · rw [label_treeT]
      exact lab_inBase hD hn _ hk
    refine ⟨startRule (st (0 / n)) (decide (InI (0 / n) (0 % n))),
      mem_rules.mpr (Or.inl ⟨_, _, rfl⟩), hfun [0, 0], ?_, ?_⟩
    · simp [treeT, PTree.label, lab, startRule, Atom.ground, hfun]
    · refine List.Perm.of_eq ?_
      change (leafT (headFact n 0) :: (memFacts n InI (st (0 / n)) 0).map leafT).map
        PTree.label = _
      rw [List.map_cons, map_label_leafT]
      simp only [startRule, List.map_cons]
      rw [memAlt_ground_eq (k := 0) (by simp [hfun]) (by simp [hfun])]
      simp [headFact, Atom.ground, hfun, leafT, PTree.label]
  | k + 1, hk => by
    refine ⟨?_, fun h => absurd h (by simp [treeT, PTree.children]), fun _ => ?_⟩
    · rw [label_treeT]
      exact lab_inBase hD hn _ hk
    by_cases hm : (k + 1) % n = 0
    · obtain ⟨h1, h2⟩ := succ_div_of_mod_eq hn hm
      refine ⟨outerRule (st (k / n)) (st ((k + 1) / n)) (decide (InI ((k + 1) / n) ((k + 1) % n))),
        mem_rules.mpr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))),
        hfun [2 * (k / n), 2 * (k % n), 2 * ((k + 1) % n), 2 * ((k + 1) / n)], ?_, ?_⟩
      · simp [treeT, PTree.label, lab, outerRule, Atom.ground, hfun]
      · refine List.Perm.of_eq ?_
        change (treeT n InI st k :: leafT (headFact n (k + 1)) ::
          (memFacts n InI (st ((k + 1) / n)) (k + 1)).map leafT).map PTree.label = _
        rw [List.map_cons, List.map_cons, map_label_leafT, label_treeT]
        simp only [outerRule, List.map_cons]
        rw [memAlt_ground_eq (k := k + 1) (by simp [hfun]) (by simp [hfun])]
        simp [headFact, stepFact, hm, Atom.ground, hfun, leafT, PTree.label, lab]
    · obtain ⟨h1, h2⟩ := succ_div_of_mod_ne hn hm
      refine ⟨innerRule (st ((k + 1) / n)) (decide (InI ((k + 1) / n) ((k + 1) % n))),
        mem_rules.mpr (Or.inr (Or.inl ⟨_, _, rfl⟩)),
        hfun [2 * ((k + 1) / n), 2 * (k % n), 2 * ((k + 1) % n)], ?_, ?_⟩
      · simp [treeT, PTree.label, lab, innerRule, Atom.ground, hfun]
      · refine List.Perm.of_eq ?_
        change (treeT n InI st k :: leafT (headFact n (k + 1)) ::
          (memFacts n InI (st ((k + 1) / n)) (k + 1)).map leafT).map PTree.label = _
        rw [List.map_cons, List.map_cons, map_label_leafT, label_treeT]
        simp only [innerRule, List.map_cons]
        rw [memAlt_ground_eq (k := k + 1) (by simp [hfun]) (by simp [hfun])]
        simp [headFact, stepFact, hm, Atom.ground, hfun, leafT, PTree.label, lab, h1]

theorem rootT_ok (st : ℕ → Bool) : PTree.LocalOK prog D (rootT n InI st) := by
  obtain ⟨hq, hr⟩ := nn_sub_one hn
  refine ⟨⟨⟨(mem_sch_iff _).mpr (by simp [rootT, PTree.label]), by simp [rootT, PTree.label,
    arity_eq]⟩, fun c hc => by simp [rootT, PTree.label] at hc⟩,
    fun h => absurd h (by simp [rootT, PTree.children]), fun _ => ?_⟩
  refine ⟨doneRule (st (n - 1)), mem_rules.mpr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))),
    hfun [2 * (n - 1), 2 * (n - 1)], ?_, ?_⟩
  · simp [rootT, PTree.label, doneRule, Atom.ground]
  · refine List.Perm.of_eq ?_
    change [(treeT n InI st (n * n - 1)).label, (leafT ⟨1, [2 * (n - 1), 2 * (n - 1)]⟩).label] = _
    rw [label_treeT]
    simp [doneRule, Atom.ground, hfun, lab, hq, hr, leafT, PTree.label]

/-- The subtrees of the whole tree. -/
theorem isSubtree_rootT (st : ℕ → Bool)
    (hIE : ∀ i j, InI i j → ElemI j) {S : PTree} (h : PTree.IsSubtree (rootT n InI st) S) :
    S = rootT n InI st ∨ (∃ j < n * n, S = treeT n InI st j) ∨
      ∃ α, DBI n InI ElemI α ∧ S = leafT α := by
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  rcases isSubtree_node_cases h with h | ⟨c, hc, hS⟩
  · exact Or.inl h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rcases isSubtree_treeT st _ S hS with ⟨j, hj, rfl⟩ | ⟨j, hj, α, hα, rfl⟩
    · exact Or.inr (Or.inl ⟨j, by omega, rfl⟩)
    · refine Or.inr (Or.inr ⟨α, ?_, rfl⟩)
      have hjn : j < n * n := by omega
      simp only [contrib, List.mem_cons] at hα
      rcases hα with rfl | hα
      · exact headFact_mem hn hjn
      · exact memFacts_mem hn hjn _ (fun _ => hIE _ _) α hα
  · exact Or.inr (Or.inr ⟨_, Or.inr (Or.inl rfl), isSubtree_leafT hS⟩)

/-- **From an exact cover, an unambiguous proof tree** in which every fact of the database
labels exactly one leaf. -/
theorem tree_of_cover (hIE : ∀ i j, InI i j → ElemI j) (st : ℕ → Bool)
    (hcov : ∀ j < n, ElemI j → ((Finset.range n).filter fun i => st i = true ∧ InI i j).card = 1) :
    PTree.IsUnambiguousProofTree prog D ⟨9, []⟩ (rootT n InI st) ∧
      (∀ α ∈ D, (rootT n InI st).leafCount α = 1) ∧
      (∀ α, (rootT n InI st).leafCount α ≠ 0 → α ∈ D) := by
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  refine ⟨⟨⟨rfl, fun S hS => ?_⟩, fun S1 S2 h1 h2 hl => ?_⟩, fun α hα =>
    leafCount_rootT_one hn st hcov ((hD α).mp hα), fun α hα => ?_⟩
  · rcases isSubtree_rootT hD hn st hIE hS with rfl | ⟨j, hj, rfl⟩ | ⟨α, hα, rfl⟩
    · exact rootT_ok hD hn st
    · exact treeT_ok hD hn st j hj
    · exact leafT_ok hD hα
  · suffices S1 = S2 by
      subst this
      exact ProofDC.PTree.iso_refl _
    have hl9 : (rootT n InI st).label.pred = 9 := rfl
    have hlT : ∀ j, (treeT n InI st j).label.pred = stP (st (j / n)) := fun j => by
      rw [label_treeT]; rfl
    have hlL : ∀ α, (leafT α).label = α := fun _ => rfl
    rcases isSubtree_rootT hD hn st hIE h1 with rfl | ⟨j, hj, rfl⟩ | ⟨α, hα, rfl⟩ <;>
      rcases isSubtree_rootT hD hn st hIE h2 with rfl | ⟨j', hj', rfl⟩ | ⟨α', hα', rfl⟩
    · rfl
    · have := congrArg Fact.pred hl
      rw [hl9, hlT] at this
      have := stP_le (st (j' / n))
      omega
    · have := congrArg Fact.pred hl
      rw [hl9, hlL] at this
      have := hα'.pred_le
      omega
    · have := congrArg Fact.pred hl
      rw [hl9, hlT] at this
      have := stP_le (st (j / n))
      omega
    · rw [label_treeT, label_treeT] at hl
      simp only [lab, Fact.mk.injEq, List.cons.injEq, and_true] at hl
      rw [eq_of_divmod (n := n) (k := j) (k' := j') (by omega) (by omega)]
    · have := congrArg Fact.pred hl
      rw [hlT, hlL] at this
      have := hα'.pred_le
      have := stP_ge (st (j / n))
      omega
    · have := congrArg Fact.pred hl
      rw [hl9, hlL] at this
      have := hα.pred_le
      omega
    · have := congrArg Fact.pred hl
      rw [hlT, hlL] at this
      have := hα.pred_le
      have := stP_ge (st (j' / n))
      omega
    · rw [hlL, hlL] at hl
      rw [hl]
  · rw [leafCount_rootT st hn α] at hα
    by_cases hF : (⟨1, [2 * (n - 1), 2 * (n - 1)]⟩ : Fact) = α
    · exact (hD α).mpr (hF ▸ Or.inr (Or.inl rfl))
    rw [if_neg hF, Nat.add_zero] at hα
    obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    have hmem := List.count_pos_iff.mp (Nat.pos_of_ne_zero hk')
    have hkn : k < n * n := Finset.mem_range.mp hk
    simp only [contrib, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact (hD _).mpr (headFact_mem hn hkn)
    · exact (hD _).mpr (memFacts_mem hn hkn _ (fun _ => hIE _ _) α hmem)

end OK

end Forward

end ProofDC.Hard
