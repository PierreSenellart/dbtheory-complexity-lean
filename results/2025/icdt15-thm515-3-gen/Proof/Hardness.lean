import Proof.Core

/-!
# The mathematical core of the `Π^p_2`-hardness reduction

From a `∀∃` quantified Boolean formula with a CNF matrix (`QData`) we build an instance of
`⪯^edit-dist`-generalization-verification (`QData.inst`) and prove
`Problem.IsYes Q.inst ↔ Q.Holds` (`QData.isYes_iff`).

The construction follows the proof of Theorem 5.17(4) of the full version (the `qmax` and
`R`-path gadget), with the `Σ^p_2`-hard source problem (size-bounded fitting with a
reflexive-free positive example, credited to [GLS99] in the paper) replaced by a direct
reduction from `∃∀`-QBF:

* every symbol of `Σ` (`sig`) has its own negative example `negS S`, which forces a fitting
  query to use `S`; with the size bound `B = |Σ|` a fitting query has exactly one atom per
  symbol;
* the positive example offers, for each element `a`, the two choices `K_a(U_a, T)` and
  `K_a(U_a, F)` of a truth value of the universally quantified variable, and contains the
  clause gadget `D_{c,x}(W_c, U_x, Y_x)`;
* the negative example `negPhi` is the "Boolean template": a query of the intended shape
  maps into it iff the CNF is satisfiable after fixing the choices.
-/

namespace ProofHardness

open Problem ProofCore

/-- A `∀∃`-QBF instance with elements `0, …, n-1`: clauses, positive and negative
occurrences, and the two block marks (junk is allowed, as in the library's `QBFPi 2`). -/
structure QData where
  n : ℕ
  cl : ℕ → Bool
  pos : ℕ → ℕ → Bool
  neg : ℕ → ℕ → Bool
  b0 : ℕ → Bool
  b1 : ℕ → Bool

namespace QData

variable (Q : QData)

/-- The truth value of `x` when the first block assigns `p` and the second `r`. -/
def val (x : ℕ) (p r : Bool) : Bool := (Q.b0 x && p) || (Q.b1 x && r)

/-- The literal of `x` in clause `c` is made true by the value `v`. -/
def litOk (c x : ℕ) (v : Bool) : Bool := (Q.pos c x && v) || (Q.neg c x && !v)

/-- The CNF holds under the two block assignments. -/
def Sat (α ν : ℕ → Bool) : Prop :=
  ∀ c < Q.n, Q.cl c = true → ∃ x < Q.n, Q.litOk c x (Q.val x (α x) (ν x)) = true

/-- The `∀∃` formula is true. -/
def Holds : Prop := ∀ α : ℕ → Bool, ∃ ν : ℕ → Bool, Q.Sat α ν

/-! ## Relation symbols -/

def symR : ℕ := 0
def symT : ℕ := 1
def symK (a : ℕ) : ℕ := 2 + a
def symD (c x : ℕ) : ℕ := 2 + Q.n + (c * Q.n + x)

/-- The symbols other than `R`, with their arities. -/
def sig : List (ℕ × ℕ) :=
  ((symT, 2) :: (List.range Q.n).map fun a => (symK a, 2)) ++
    (List.range Q.n).flatMap fun c => (List.range Q.n).map fun x => (Q.symD c x, 3)

def sigR : List (ℕ × ℕ) := Q.sig ++ [(symR, 2)]

/-- The size bound: the number of symbols other than `R`. -/
def B : ℕ := (Q.sig.map Prod.fst).toFinset.card

def reflAtom (S : ℕ × ℕ) (v : ℕ) : Atom := (S.1, List.replicate S.2 v)

/-- The query: one reflexive atom on the variable `0` per symbol. -/
def qmax : CQ := ⟨[], Q.sigR.map (reflAtom · 0)⟩

/-- A directed `R`-path of length `L` on the values `f, …, f + L`. -/
def path (f L : ℕ) : List Atom := (List.range L).map fun i => (symR, [f + i, f + i + 1])

/-! ## The examples -/

def vU (a : ℕ) : ℕ := 2 + a
def vY (a : ℕ) : ℕ := 2 + Q.n + a
def vW (c : ℕ) : ℕ := 2 + 2 * Q.n + c
def pOff : ℕ := 2 + 3 * Q.n

def Dpart : List Atom :=
  (List.range Q.n).flatMap fun c => (List.range Q.n).map fun x =>
    (Q.symD c x, [Q.vW c, vU x, Q.vY x])

def Kpos : List Atom :=
  (List.range Q.n).flatMap fun a => [(symK a, [vU a, 0]), (symK a, [vU a, 1])]

def mainPos : List Atom := [(symT, [0, 1])] ++ Q.Kpos ++ Q.Dpart

def posEx : DataExample := ⟨Q.mainPos ++ path Q.pOff (Q.B + 1), []⟩

def cond (c x a : ℕ) (p r : Bool) : Bool := !Q.cl c || a != x || Q.litOk c x (Q.val x p r)

def Dneg : List Atom :=
  (List.range Q.n).flatMap fun c => (List.range Q.n).flatMap fun x =>
    (List.range Q.n).flatMap fun a => [false, true].flatMap fun p => [false, true].flatMap
      fun r => if Q.cond c x a p r then [(Q.symD c x, [2 + a, p.toNat, r.toNat])] else []

def Kneg : List Atom :=
  (List.range Q.n).flatMap fun a => [(symK a, [0, 0]), (symK a, [1, 1])]

def mainNeg : List Atom := [(symT, [1, 0])] ++ Q.Kneg ++ Q.Dneg

def negPhi : DataExample := ⟨Q.mainNeg ++ path (2 + Q.n) Q.B, []⟩

def negS (S : ℕ × ℕ) : DataExample :=
  ⟨(Q.sig.filter fun S' => S'.1 != S.1).map (reflAtom · 0) ++ path 1 Q.B, []⟩

def negs : List DataExample := Q.negPhi :: Q.sig.map Q.negS

/-- The candidate: an `R`-path of length `B + 1`. -/
def cand : CQ := ⟨[], path 0 (Q.B + 1)⟩

/-- The instance of `⪯^edit-dist`-generalization-verification. -/
def inst : Instance := ⟨Q.qmax, [Q.posEx], Q.negs, Q.cand⟩

/-- The intended fitting query for a choice `α` of the universal block. -/
def gAtoms (α : ℕ → Bool) : List Atom :=
  [(symT, [0, 1])] ++ ((List.range Q.n).map fun a => (symK a, [vU a, if α a then 0 else 1])) ++
    Q.Dpart

def gq (α : ℕ → Bool) : CQ := ⟨[], Q.gAtoms α⟩

/-! ## Membership lemmas -/

theorem mem_sig {S : ℕ × ℕ} : S ∈ Q.sig ↔ S = (symT, 2) ∨ (∃ a < Q.n, S = (symK a, 2)) ∨
    (∃ c < Q.n, ∃ x < Q.n, S = (Q.symD c x, 3)) := by
  simp only [sig, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_flatMap]
  constructor
  · rintro ((h | ⟨a, ha, rfl⟩) | ⟨c, hc, x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨c, hc, x, hx, rfl⟩)
  · rintro (h | ⟨a, ha, rfl⟩ | ⟨c, hc, x, hx, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr ⟨c, hc, x, hx, rfl⟩

theorem mem_sigR {S : ℕ × ℕ} : S ∈ Q.sigR ↔ S ∈ Q.sig ∨ S = (symR, 2) := by
  simp [sigR]

theorem pair_inj {n c x c' x' : ℕ} (hx : x < n) (hx' : x' < n)
    (h : c * n + x = c' * n + x') : c = c' ∧ x = x' := by
  have hn : 0 < n := by omega
  have h1 : (x + c * n) / n = (x' + c' * n) / n := by rw [Nat.add_comm x, Nat.add_comm x', h]
  have h2 : (x + c * n) % n = (x' + c' * n) % n := by rw [Nat.add_comm x, Nat.add_comm x', h]
  rw [Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hx'] at h1
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hx'] at h2
  omega

theorem symD_inj {c x c' x' : ℕ} (hx : x < Q.n) (hx' : x' < Q.n)
    (h : Q.symD c x = Q.symD c' x') : c = c' ∧ x = x' := by
  unfold symD at h
  exact pair_inj hx hx' (by omega)

theorem symD_ge (c x : ℕ) : 2 + Q.n ≤ Q.symD c x := by unfold symD; omega

/-- Symbols determine the entries of `sigR`. -/
theorem sigR_fst_inj {S S' : ℕ × ℕ} (hS : S ∈ Q.sigR) (hS' : S' ∈ Q.sigR) (h : S.1 = S'.1) :
    S = S' := by
  rw [mem_sigR, mem_sig] at hS hS'
  have hD := Q.symD_ge
  rcases hS with ((rfl | ⟨a, ha, rfl⟩ | ⟨c, hc, x, hx, rfl⟩) | rfl) <;>
  rcases hS' with ((rfl | ⟨a', ha', rfl⟩ | ⟨c', hc', x', hx', rfl⟩) | rfl) <;>
  simp only [symT, symK, symR] at h ⊢ <;>
  first
  | rfl
  | omega
  | (have := hD c x; omega)
  | (have := hD c' x'; omega)
  | (obtain ⟨rfl, rfl⟩ := Q.symD_inj hx hx' h; rfl)
  | (simp only [Prod.mk.injEq, and_true]; omega)

theorem symR_not_mem_sig {S : ℕ × ℕ} (hS : S ∈ Q.sig) : S.1 ≠ symR := by
  intro h
  have := Q.sigR_fst_inj (Q.mem_sigR.mpr (Or.inl hS)) (Q.mem_sigR.mpr (Or.inr rfl)) h
  rw [this] at hS
  rw [mem_sig] at hS
  have hD := Q.symD_ge
  rcases hS with h | ⟨a, ha, h⟩ | ⟨c, hc, x, hx, h⟩ <;>
    simp only [Prod.mk.injEq, symR, symT, symK] at h
  · omega
  · omega
  · have := hD c x; omega

theorem mem_path {f L : ℕ} {α : Atom} :
    α ∈ path f L ↔ ∃ i < L, α = (symR, [f + i, f + i + 1]) := by
  simp [path, eq_comm]

theorem mem_Kpos {α : Atom} : α ∈ Q.Kpos ↔
    ∃ a < Q.n, α = (symK a, [vU a, 0]) ∨ α = (symK a, [vU a, 1]) := by
  simp [Kpos]

theorem mem_Dpart {α : Atom} : α ∈ Q.Dpart ↔
    ∃ c < Q.n, ∃ x < Q.n, α = (Q.symD c x, [Q.vW c, vU x, Q.vY x]) := by
  simp [Dpart, eq_comm]

theorem mem_mainPos {α : Atom} : α ∈ Q.mainPos ↔ α = (symT, [0, 1]) ∨ α ∈ Q.Kpos ∨
    α ∈ Q.Dpart := by
  simp [mainPos, or_assoc]

theorem mem_Kneg {α : Atom} : α ∈ Q.Kneg ↔
    ∃ a < Q.n, α = (symK a, [0, 0]) ∨ α = (symK a, [1, 1]) := by
  simp [Kneg]

theorem mem_Dneg {α : Atom} : α ∈ Q.Dneg ↔
    ∃ c < Q.n, ∃ x < Q.n, ∃ a < Q.n, ∃ p r : Bool, Q.cond c x a p r = true ∧
      α = (Q.symD c x, [2 + a, p.toNat, r.toNat]) := by
  simp only [Dneg, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨c, hc, x, hx, a, ha, p, hp, r, hr, hmem⟩
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton] at hmem
      exact ⟨c, hc, x, hx, a, ha, p, r, hcond, hmem⟩
    · simp at hmem
  · rintro ⟨c, hc, x, hx, a, ha, p, r, hcond, rfl⟩
    refine ⟨c, hc, x, hx, a, ha, p, by cases p <;> simp, r, by cases r <;> simp, ?_⟩
    rw [if_pos hcond]
    simp

theorem mem_mainNeg {α : Atom} : α ∈ Q.mainNeg ↔ α = (symT, [1, 0]) ∨ α ∈ Q.Kneg ∨
    α ∈ Q.Dneg := by
  simp [mainNeg, or_assoc]

theorem mem_gAtoms {α : ℕ → Bool} {β : Atom} : β ∈ Q.gAtoms α ↔ β = (symT, [0, 1]) ∨
    (∃ a < Q.n, β = (symK a, [vU a, if α a then 0 else 1])) ∨ β ∈ Q.Dpart := by
  simp only [gAtoms, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
  constructor
  · rintro ((h | ⟨a, ha, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨a, ha, rfl⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr h

/-! ## Arities, schema, well-formedness -/

theorem two_le_of_mem_sigR {S : ℕ × ℕ} (hS : S ∈ Q.sigR) : 2 ≤ S.2 := by
  rw [mem_sigR, mem_sig] at hS
  rcases hS with ((rfl | ⟨a, -, rfl⟩ | ⟨c, -, x, -, rfl⟩) | rfl) <;> simp

theorem sig_sub_sigR {S : ℕ × ℕ} (hS : S ∈ Q.sig) : S ∈ Q.sigR := Q.mem_sigR.mpr (Or.inl hS)

theorem symR_mem_sigR : (symR, 2) ∈ Q.sigR := Q.mem_sigR.mpr (Or.inr rfl)

/-- The pair (symbol, arity) of an atom. -/
def sa (α : Atom) : ℕ × ℕ := (α.1, α.2.length)

theorem sa_path {f L : ℕ} {α : Atom} (h : α ∈ path f L) : sa α ∈ Q.sigR := by
  obtain ⟨i, -, rfl⟩ := mem_path.mp h
  exact Q.symR_mem_sigR

theorem sa_mainPos {α : Atom} (h : α ∈ Q.mainPos) : sa α ∈ Q.sigR := by
  apply Q.sig_sub_sigR
  rw [mem_sig]
  rcases Q.mem_mainPos.mp h with rfl | hK | hD
  · simp [sa]
  · obtain ⟨a, ha, rfl | rfl⟩ := Q.mem_Kpos.mp hK <;> exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  · obtain ⟨c, hc, x, hx, rfl⟩ := Q.mem_Dpart.mp hD
    exact Or.inr (Or.inr ⟨c, hc, x, hx, rfl⟩)

theorem sa_mainNeg {α : Atom} (h : α ∈ Q.mainNeg) : sa α ∈ Q.sigR := by
  apply Q.sig_sub_sigR
  rw [mem_sig]
  rcases Q.mem_mainNeg.mp h with rfl | hK | hD
  · simp [sa]
  · obtain ⟨a, ha, rfl | rfl⟩ := Q.mem_Kneg.mp hK <;> exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  · obtain ⟨c, hc, x, hx, a, -, p, r, -, rfl⟩ := Q.mem_Dneg.mp hD
    exact Or.inr (Or.inr ⟨c, hc, x, hx, rfl⟩)

theorem sa_reflAtom (S : ℕ × ℕ) (v : ℕ) : sa (reflAtom S v) = S := by
  simp [sa, reflAtom]

theorem sa_negS {S : ℕ × ℕ} {α : Atom} (h : α ∈ (Q.negS S).facts) : sa α ∈ Q.sigR := by
  simp only [negS, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨S', ⟨hS', -⟩, rfl⟩ | h
  · rw [sa_reflAtom]; exact Q.sig_sub_sigR hS'
  · exact Q.sa_path h

theorem sa_annotated {α : Atom} (h : α ∈ annotatedAtoms Q.inst) : sa α ∈ Q.sigR := by
  simp only [annotatedAtoms, inst, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_singleton] at h
  rcases h with (h | ⟨l, ⟨e, rfl, rfl⟩, h⟩) | ⟨l, ⟨e, he, rfl⟩, h⟩
  · simp only [qmax, List.mem_map] at h
    obtain ⟨S, hS, rfl⟩ := h
    rw [sa_reflAtom]; exact hS
  · simp only [posEx, List.mem_append] at h
    rcases h with h | h
    · exact Q.sa_mainPos h
    · exact Q.sa_path h
  · simp only [negs, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨S, -, rfl⟩
    · simp only [negPhi, List.mem_append] at h
      rcases h with h | h
      · exact Q.sa_mainNeg h
      · exact Q.sa_path h
    · exact Q.sa_negS h

theorem mem_schema {p : ℕ × ℕ} : p ∈ schema Q.inst ↔ p ∈ Q.sigR := by
  constructor
  · intro h
    simp only [schema, List.mem_map] at h
    obtain ⟨α, hα, rfl⟩ := h
    exact Q.sa_annotated hα
  · intro h
    simp only [schema, List.mem_map]
    refine ⟨reflAtom p 0, ?_, by simp [reflAtom]⟩
    simp only [annotatedAtoms, inst, qmax, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨p, h, rfl⟩)

theorem inLanguage_iff {p : CQ} : InLanguage Q.inst p ↔
    p.answer = [] ∧ ∀ α ∈ p.body, sa α ∈ Q.sigR := by
  simp only [InLanguage, IsCQ, inst, qmax, List.length_nil, List.length_eq_zero_iff]
  constructor
  · rintro ⟨h1, -, -, h4⟩
    exact ⟨h1, fun α hα => Q.mem_schema.mp (h4 α hα)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by simp [h1], by simp [h1], fun α hα => Q.mem_schema.mpr (h2 α hα)⟩

theorem wellFormed : WellFormed Q.inst := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inLanguage_iff]
    refine ⟨rfl, fun α hα => ?_⟩
    simp only [inst, qmax, List.mem_map] at hα
    obtain ⟨S, hS, rfl⟩ := hα
    rw [sa_reflAtom]; exact hS
  · intro α hα β hβ hab
    have := Q.sigR_fst_inj (Q.sa_annotated hα) (Q.sa_annotated hβ) hab
    simp only [sa, Prod.mk.injEq] at this
    exact this.2
  · intro e he
    simp only [inst, negs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at he
    rcases he with rfl | rfl | ⟨S, -, rfl⟩ <;> rfl

theorem contained_qmax {p : CQ} (hp : InLanguage Q.inst p) : Contained Q.qmax p := by
  rw [inLanguage_iff] at hp
  rintro I a ⟨h, hh, ha⟩
  simp only [qmax, List.map_nil] at ha
  subst ha
  refine ⟨fun _ => h 0, fun α hα => ?_, by simp [hp.1]⟩
  have hm : reflAtom (sa α) 0 ∈ Q.qmax.body := by
    simp only [qmax, List.mem_map]
    exact ⟨sa α, hp.2 α hα, rfl⟩
  have := hh _ hm
  simpa [renameAtom, reflAtom, sa, List.map_const'] using this

/-! ## Reflexivity -/

theorem not_refl_of_ne {α : Atom} {u v : ℕ} (hu : u ∈ α.2) (hv : v ∈ α.2) (h : u ≠ v) :
    ¬ Refl α := fun hr => h (hr u hu v hv)

theorem path_not_refl {f L : ℕ} {α : Atom} (h : α ∈ path f L) : ¬ Refl α := by
  obtain ⟨i, -, rfl⟩ := mem_path.mp h
  exact not_refl_of_ne (u := f + i) (v := f + i + 1) (by simp) (by simp) (by omega)

theorem posEx_not_refl {α : Atom} (h : α ∈ Q.posEx.facts) : ¬ Refl α := by
  simp only [posEx, List.mem_append] at h
  rcases h with h | h
  · rcases Q.mem_mainPos.mp h with rfl | hK | hD
    · exact not_refl_of_ne (u := 0) (v := 1) (by simp) (by simp) (by omega)
    · obtain ⟨a, ha, rfl | rfl⟩ := Q.mem_Kpos.mp hK
      · exact not_refl_of_ne (u := vU a) (v := 0) (by simp) (by simp) (by simp [vU])
      · exact not_refl_of_ne (u := vU a) (v := 1) (by simp) (by simp) (by simp [vU]; omega)
    · obtain ⟨c, hc, x, hx, rfl⟩ := Q.mem_Dpart.mp hD
      exact not_refl_of_ne (u := Q.vW c) (v := vU x) (by simp) (by simp)
        (by simp [vW, vU]; omega)
  · exact path_not_refl h

theorem qmax_core {C : Finset Atom} (hC : IsCoreOf Q.qmax C) : C = canonicalFacts Q.qmax := by
  apply Finset.Subset.antisymm hC.1
  obtain ⟨f, hf, -⟩ := hC.2.2.1
  intro α hα
  have hα' := hα
  simp only [canonicalFacts, qmax, List.mem_toFinset, List.mem_map] at hα'
  obtain ⟨S, hS, rfl⟩ := hα'
  have h1 := hf _ hα
  have h2 := hC.1 h1
  simp only [canonicalFacts, qmax, List.mem_toFinset, List.mem_map] at h2
  obtain ⟨S', hS', hSS'⟩ := h2
  simp only [renameAtom, reflAtom, List.map_replicate, Prod.mk.injEq] at hSS'
  have h0 : f 0 = 0 := by
    have h2S := Q.two_le_of_mem_sigR hS
    have := congrArg List.head? hSS'.2
    rw [List.head?_replicate, List.head?_replicate] at this
    have hS'2 : S'.2 ≠ 0 := by
      intro h0; rw [h0] at hSS'; simp at hSS'; omega
    simp [show S.2 ≠ 0 by omega, hS'2] at this
    exact this.symm
  have : renameAtom f (reflAtom S 0) = reflAtom S 0 := by
    simp [renameAtom, reflAtom, h0]
  rw [this] at h1
  exact h1

theorem qmax_core_refl {C : Finset Atom} (hC : IsCoreOf Q.qmax C) : ∀ α ∈ C, Refl α := by
  rw [Q.qmax_core hC]
  intro α hα
  simp only [canonicalFacts, qmax, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨S, -, rfl⟩ := hα
  intro u hu v hv
  simp only [reflAtom, List.mem_replicate] at hu hv
  rw [hu.2, hv.2]

/-! ## The candidate -/

theorem path_no_hom {M : List Atom} (hM : ∀ α ∈ M, α.1 ≠ symR) {f L : ℕ} :
    ¬ ∃ g : ℕ → ℕ, ∀ α ∈ path 0 (L + 1), renameAtom g α ∈ M ++ path f L := by
  rintro ⟨g, hg⟩
  have step : ∀ i < L + 1, ∃ k < L, g i = f + k ∧ g (i + 1) = f + k + 1 := by
    intro i hi
    have := hg (symR, [0 + i, 0 + i + 1]) (mem_path.mpr ⟨i, hi, rfl⟩)
    rw [List.mem_append] at this
    rcases this with h | h
    · exact absurd rfl (hM _ h)
    · obtain ⟨k, hk, he⟩ := mem_path.mp h
      simp only [renameAtom, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq,
        zero_add] at he
      exact ⟨k, hk, he.2.1, he.2.2.1⟩
  have ind : ∀ i ≤ L, f + i ≤ g i := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨k, -, h1, -⟩ := step 0 (by omega)
      omega
    | succ i ih =>
      obtain ⟨k, -, h1, h2⟩ := step i (by omega)
      have := ih (by omega)
      omega
  obtain ⟨k, hk, h1, -⟩ := step L (by omega)
  have := ind L le_rfl
  omega

theorem cand_fits : Fits Q.cand [Q.posEx] Q.negs := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨fun v => Q.pOff + v, fun α hα => ?_, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_path.mp hα
    simp only [posEx, List.mem_toFinset, List.mem_append]
    right
    refine mem_path.mpr ⟨i, hi, ?_⟩
    simp [renameAtom, Nat.add_assoc]
  · rintro e he ⟨g, hg, -⟩
    simp only [negs, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨S, -, rfl⟩
    · refine path_no_hom (M := Q.mainNeg) (f := 2 + Q.n) (L := Q.B) (fun α hα => ?_) ⟨g, fun α hα' => ?_⟩
      · have := Q.sa_mainNeg hα
        intro hR
        have h2 := Q.sigR_fst_inj this Q.symR_mem_sigR hR
        rw [mem_sigR] at this
        rcases this with h | h
        · exact Q.symR_not_mem_sig h hR
        · rcases Q.mem_mainNeg.mp hα with rfl | hK | hD
          · simp [symT, symR] at hR
          · obtain ⟨a, -, rfl | rfl⟩ := Q.mem_Kneg.mp hK <;> simp [symK, symR] at hR
          · obtain ⟨c, -, x, -, a, -, p, r, -, rfl⟩ := Q.mem_Dneg.mp hD
            have := Q.symD_ge c x; simp only [symR] at hR; omega
      · have := hg α hα'
        simpa [negPhi] using this
    · refine path_no_hom (M := (Q.sig.filter fun S' => S'.1 != S.1).map (reflAtom · 0))
        (f := 1) (L := Q.B) (fun α hα => ?_) ⟨g, fun α hα' => ?_⟩
      · simp only [List.mem_map, List.mem_filter] at hα
        obtain ⟨S', ⟨hS', -⟩, rfl⟩ := hα
        exact Q.symR_not_mem_sig hS'
      · have := hg α hα'
        simpa [negS] using this

theorem cand_inLanguage : InLanguage Q.inst Q.cand := by
  rw [inLanguage_iff]
  refine ⟨rfl, fun α hα => Q.sa_path hα⟩

theorem cand_core {C : Finset Atom} (hC : IsCoreOf Q.cand C) : C = canonicalFacts Q.cand := by
  apply Finset.Subset.antisymm hC.1
  obtain ⟨f, hf, -⟩ := hC.2.2.1
  have step : ∀ i < Q.B + 1, f (i + 1) = f i + 1 ∧ f i < Q.B + 1 := by
    intro i hi
    have h1 := hf (symR, [0 + i, 0 + i + 1])
      (by simp only [canonicalFacts, cand, List.mem_toFinset]; exact mem_path.mpr ⟨i, hi, rfl⟩)
    have h2 := hC.1 h1
    simp only [canonicalFacts, cand, List.mem_toFinset] at h2
    obtain ⟨k, hk, he⟩ := mem_path.mp h2
    simp only [renameAtom, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq,
      zero_add] at he
    omega
  have ind : ∀ i ≤ Q.B, f i = f 0 + i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [(step i (by omega)).1, ih (by omega)]
      omega
  have h0 : f 0 = 0 := by
    have := (step Q.B (by omega)).2
    have := ind Q.B le_rfl
    omega
  have hid : ∀ i ≤ Q.B + 1, f i = i := by
    intro i hi
    rcases Nat.lt_or_ge i (Q.B + 1) with h | h
    · rw [ind i (by omega), h0]; omega
    · have : i = Q.B + 1 := by omega
      subst this
      rw [(step Q.B (by omega)).1, ind Q.B le_rfl, h0]; omega
  intro α hα
  have hα' := hα
  simp only [canonicalFacts, cand, List.mem_toFinset] at hα'
  obtain ⟨i, hi, rfl⟩ := mem_path.mp hα'
  have := hf _ hα
  simpa [renameAtom, hid i (by omega), hid (i + 1) (by omega)] using this

theorem card_canon_cand : (canonicalFacts Q.cand).card = Q.B + 1 := by
  simp only [canonicalFacts, cand]
  rw [List.toFinset_card_of_nodup]
  · simp [path]
  · apply List.Nodup.map _ List.nodup_range
    intro i j h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    omega

/-! ## The bounded fitting lemma -/

theorem sa_mainPos_sig {α : Atom} (h : α ∈ Q.mainPos) : sa α ∈ Q.sig := by
  rw [mem_sig]
  rcases Q.mem_mainPos.mp h with rfl | hK | hD
  · simp [sa]
  · obtain ⟨a, ha, rfl | rfl⟩ := Q.mem_Kpos.mp hK <;> exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  · obtain ⟨c, hc, x, hx, rfl⟩ := Q.mem_Dpart.mp hD
    exact Or.inr (Or.inr ⟨c, hc, x, hx, rfl⟩)

theorem mainPos_vals {α : Atom} (h : α ∈ Q.mainPos) : ∀ v ∈ α.2, v < Q.pOff := by
  rcases Q.mem_mainPos.mp h with rfl | hK | hD
  · simp [pOff]; omega
  · obtain ⟨a, ha, rfl | rfl⟩ := Q.mem_Kpos.mp hK <;> simp [vU, pOff] <;> omega
  · obtain ⟨c, hc, x, hx, rfl⟩ := Q.mem_Dpart.mp hD
    simp [vU, vW, vY, pOff]; omega

theorem renameAtom_fst (h : ℕ → ℕ) (α : Atom) : (renameAtom h α).1 = α.1 := rfl

theorem two_args {h : ℕ → ℕ} {β : Atom} {S a b : ℕ} (hβ : renameAtom h β = (S, [a, b])) :
    ∃ u w, β = (S, [u, w]) ∧ h u = a ∧ h w = b := by
  obtain ⟨S', l⟩ := β
  simp only [renameAtom, Prod.mk.injEq] at hβ
  obtain ⟨rfl, hl⟩ := hβ
  match l, hl with
  | [u, w], hl =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    exact ⟨u, w, rfl, hl.1, hl.2⟩

theorem card_path_toFinset (f L : ℕ) : (path f L).toFinset.card = L := by
  rw [List.toFinset_card_of_nodup]
  · simp [path]
  · apply List.Nodup.map _ List.nodup_range
    intro i j h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    omega

theorem negS_mem {S : ℕ × ℕ} (hS : S ∈ Q.sig) : Q.negS S ∈ Q.negs :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hS)

theorem negPhi_mem : Q.negPhi ∈ Q.negs := List.mem_cons_self

/-- A fitting set of at most `B` atoms uses every symbol of `Σ`. -/
theorem uses_all (F : Finset Atom) (hF : F.card ≤ Q.B) (h : ℕ → ℕ)
    (hh : ∀ β ∈ F, renameAtom h β ∈ Q.posEx.facts)
    (hneg : ∀ e ∈ Q.negs, ¬ ∃ g : ℕ → ℕ, ∀ β ∈ F, renameAtom g β ∈ e.facts) :
    ∀ S ∈ Q.sig, ∃ β ∈ F, β.1 = S.1 := by
  classical
  intro S hS
  by_contra hno
  push Not at hno
  let FR := F.filter (fun β => β.1 = symR)
  let I := FR.image (renameAtom h)
  have hIsub : I ⊆ (path Q.pOff (Q.B + 1)).toFinset := by
    intro γ hγ
    simp only [I, FR, Finset.mem_image, Finset.mem_filter] at hγ
    obtain ⟨β, ⟨hβ, hR⟩, rfl⟩ := hγ
    have := hh β hβ
    simp only [posEx, List.mem_append] at this
    rcases this with h1 | h1
    · exact absurd hR (Q.symR_not_mem_sig (Q.sa_mainPos_sig h1))
    · exact List.mem_toFinset.mpr h1
  have hIcard : I.card ≤ Q.B :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hF)
  obtain ⟨j, hj, hjI⟩ : ∃ j < Q.B + 1, (symR, [Q.pOff + j, Q.pOff + j + 1]) ∉ I := by
    by_contra hall
    push Not at hall
    have : (path Q.pOff (Q.B + 1)).toFinset ⊆ I := by
      intro γ hγ
      obtain ⟨i, hi, rfl⟩ := mem_path.mp (List.mem_toFinset.mp hγ)
      exact hall i hi
    have := Finset.card_le_card this
    rw [card_path_toFinset] at this
    omega
  let sh : ℕ → ℕ := fun v => if Q.pOff ≤ h v then
    1 + (if h v - Q.pOff ≤ j then h v - Q.pOff else h v - Q.pOff - 1) else 0
  apply hneg (Q.negS S) (Q.negS_mem hS)
  refine ⟨sh, fun β hβ => ?_⟩
  have hβpos := hh β hβ
  simp only [posEx, List.mem_append] at hβpos
  simp only [negS, List.mem_append, List.mem_map, List.mem_filter]
  rcases hβpos with h1 | h1
  · -- a non-`R` atom: all its values go to `0`
    left
    have hsig : sa β ∈ Q.sig := by
      have := Q.sa_mainPos_sig h1
      simpa [sa, renameAtom] using this
    refine ⟨sa β, ⟨hsig, ?_⟩, ?_⟩
    · simpa [sa] using hno β hβ
    · have hv := Q.mainPos_vals h1
      simp only [renameAtom, List.mem_map] at hv
      simp only [reflAtom, renameAtom, sa]
      refine Prod.ext rfl (List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩).symm
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hb
      have := hv _ ⟨v, hv', rfl⟩
      simp only [sh, if_neg (show ¬ Q.pOff ≤ h v by omega)]
  · -- an `R` atom
    right
    obtain ⟨i, hi, he⟩ := mem_path.mp h1
    obtain ⟨u, w, rfl, hu, hw⟩ := two_args he
    have hij : i ≠ j := by
      rintro rfl
      apply hjI
      simp only [I, FR, Finset.mem_image, Finset.mem_filter]
      exact ⟨_, ⟨hβ, rfl⟩, he⟩
    refine mem_path.mpr ?_
    simp only [renameAtom, List.map_cons, List.map_nil, sh, hu, hw]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨i, by omega, ?_⟩
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      omega
    · refine ⟨i - 1, by omega, ?_⟩
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      omega

theorem bounded (F : Finset Atom) (hF : F.card ≤ Q.B)
    (hpos : ∃ h : ℕ → ℕ, ∀ β ∈ F, renameAtom h β ∈ Q.posEx.facts)
    (hneg : ∀ e ∈ Q.negs, ¬ ∃ g : ℕ → ℕ, ∀ β ∈ F, renameAtom g β ∈ e.facts) :
    ∃ α : ℕ → Bool, ∀ ν, ¬ Q.Sat α ν := by
  classical
  obtain ⟨h, hh⟩ := hpos
  have hall := Q.uses_all F hF h hh hneg
  -- counting: one atom per symbol, and no `R` atom
  let sigSyms := (Q.sig.map Prod.fst).toFinset
  have hsub : sigSyms ⊆ F.image Prod.fst := by
    intro s hs
    simp only [sigSyms, List.mem_toFinset, List.mem_map] at hs
    obtain ⟨S, hS, rfl⟩ := hs
    obtain ⟨β, hβ, hβS⟩ := hall S hS
    exact Finset.mem_image.mpr ⟨β, hβ, hβS⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 : (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
  have hB : Q.B = sigSyms.card := rfl
  have hinj : Set.InjOn Prod.fst (F : Set Atom) :=
    Finset.card_image_iff.mp (by omega)
  have heq : F.image Prod.fst = sigSyms :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnoR : ∀ β ∈ F, renameAtom h β ∈ Q.mainPos := by
    intro β hβ
    have := hh β hβ
    simp only [posEx, List.mem_append] at this
    rcases this with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨i, -, he⟩ := mem_path.mp h1
      have hfst : β.1 ∈ sigSyms := heq ▸ Finset.mem_image_of_mem _ hβ
      simp only [sigSyms, List.mem_toFinset, List.mem_map] at hfst
      obtain ⟨S, hS, hSβ⟩ := hfst
      apply Q.symR_not_mem_sig hS
      rw [hSβ, ← renameAtom_fst h, he]
  -- the choice read off the `K` atoms
  let α : ℕ → Bool := fun a => decide (∃ β ∈ F, renameAtom h β = (symK a, [vU a, 0]))
  have hG : ∀ β ∈ F, renameAtom h β ∈ Q.gAtoms α := by
    intro β hβ
    rw [mem_gAtoms]
    rcases Q.mem_mainPos.mp (hnoR β hβ) with h1 | hK | hD
    · exact Or.inl h1
    · obtain ⟨a, ha, h0 | h1⟩ := Q.mem_Kpos.mp hK
      · refine Or.inr (Or.inl ⟨a, ha, ?_⟩)
        have : α a = true := decide_eq_true ⟨β, hβ, h0⟩
        rw [this, h0]; rfl
      · refine Or.inr (Or.inl ⟨a, ha, ?_⟩)
        have : α a = false := by
          apply decide_eq_false
          rintro ⟨β', hβ', h0⟩
          have : β = β' := hinj hβ hβ' (by
            rw [← renameAtom_fst h β, ← renameAtom_fst h β', h1, h0])
          subst this
          rw [h1] at h0
          simp at h0
        rw [this, h1]; rfl
    · exact Or.inr (Or.inr hD)
  refine ⟨α, fun ν hsat => ?_⟩
  -- a satisfying assignment gives a homomorphism into `negPhi`
  have hwit : ∀ c, ∃ x, c < Q.n → x < Q.n ∧
      (Q.cl c = true → Q.litOk c x (Q.val x (α x) (ν x)) = true) := by
    intro c
    by_cases hc : c < Q.n ∧ Q.cl c = true
    · obtain ⟨x, hx, hl⟩ := hsat c hc.1 hc.2
      exact ⟨x, fun _ => ⟨hx, fun _ => hl⟩⟩
    · refine ⟨0, fun hcn => ⟨by omega, fun hcl => absurd ⟨hcn, hcl⟩ hc⟩⟩
  choose wit hwit using hwit
  let g : ℕ → ℕ := fun v => if v = 0 then 1 else if v = 1 then 0 else
    if v < 2 + Q.n then (α (v - 2)).toNat else
    if v < 2 + 2 * Q.n then (ν (v - 2 - Q.n)).toNat else 2 + wit (v - 2 - 2 * Q.n)
  have g0 : g 0 = 1 := by simp [g]
  have g1 : g 1 = 0 := by simp [g]
  have gU : ∀ a < Q.n, g (vU a) = (α a).toNat := by
    intro a ha
    simp only [g, vU]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp
  have gY : ∀ a < Q.n, g (Q.vY a) = (ν a).toNat := by
    intro a ha
    simp only [g, vY]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 3; omega
  have gW : ∀ c, g (Q.vW c) = 2 + wit c := by
    intro c
    simp only [g, vW]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 2; omega
  have hgN : ∀ γ ∈ Q.gAtoms α, renameAtom g γ ∈ Q.mainNeg := by
    intro γ hγ
    rw [mem_mainNeg]
    rcases Q.mem_gAtoms.mp hγ with rfl | ⟨a, ha, rfl⟩ | hD
    · left; simp [renameAtom, g0, g1]
    · right; left
      rw [mem_Kneg]
      refine ⟨a, ha, ?_⟩
      cases hα : α a
      · left; simp [renameAtom, gU a ha, hα, g1]
      · right; simp [renameAtom, gU a ha, hα, g0]
    · right; right
      obtain ⟨c, hc, x, hx, rfl⟩ := Q.mem_Dpart.mp hD
      rw [mem_Dneg]
      obtain ⟨hw, hl⟩ := hwit c hc
      refine ⟨c, hc, x, hx, wit c, hw, α x, ν x, ?_, ?_⟩
      · simp only [cond, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
        by_cases hcl : Q.cl c = true
        · by_cases hwx : wit c = x
          · right; subst hwx; exact hl hcl
          · left; right; exact hwx
        · left; left; simpa using hcl
      · simp [renameAtom, gW, gU x hx, gY x hx]
  apply hneg Q.negPhi Q.negPhi_mem
  refine ⟨g ∘ h, fun β hβ => ?_⟩
  rw [← renameAtom_comp]
  simp only [negPhi, List.mem_append]
  exact Or.inl (hgN _ (hG β hβ))

/-! ## The intended query fits when the choice falsifies the formula -/

theorem gAtoms_sub_mainPos (α : ℕ → Bool) {γ : Atom} (h : γ ∈ Q.gAtoms α) : γ ∈ Q.mainPos := by
  rw [mem_mainPos]
  rcases Q.mem_gAtoms.mp h with h1 | ⟨a, ha, rfl⟩ | hD
  · exact Or.inl h1
  · right; left
    rw [mem_Kpos]
    exact ⟨a, ha, by cases α a <;> simp⟩
  · exact Or.inr (Or.inr hD)

theorem gq_inLanguage (α : ℕ → Bool) : InLanguage Q.inst (Q.gq α) := by
  rw [inLanguage_iff]
  exact ⟨rfl, fun γ hγ => Q.sa_mainPos (Q.gAtoms_sub_mainPos α hγ)⟩

theorem gAtoms_has_sym (α : ℕ → Bool) {S : ℕ × ℕ} (hS : S ∈ Q.sig) :
    ∃ γ ∈ Q.gAtoms α, γ.1 = S.1 := by
  rw [mem_sig] at hS
  rcases hS with rfl | ⟨a, ha, rfl⟩ | ⟨c, hc, x, hx, rfl⟩
  · exact ⟨_, Q.mem_gAtoms.mpr (Or.inl rfl), rfl⟩
  · exact ⟨_, Q.mem_gAtoms.mpr (Or.inr (Or.inl ⟨a, ha, rfl⟩)), rfl⟩
  · exact ⟨_, Q.mem_gAtoms.mpr (Or.inr (Or.inr (Q.mem_Dpart.mpr ⟨c, hc, x, hx, rfl⟩))), rfl⟩

theorem mainNeg_not_R {α : Atom} (h : α ∈ Q.mainNeg) : α.1 ≠ symR := by
  have := Q.sa_mainNeg h
  intro hR
  rcases Q.mem_mainNeg.mp h with rfl | hK | hD
  · simp [symT, symR] at hR
  · obtain ⟨a, -, rfl | rfl⟩ := Q.mem_Kneg.mp hK <;> simp [symK, symR] at hR
  · obtain ⟨c, -, x, -, a, -, p, r, -, rfl⟩ := Q.mem_Dneg.mp hD
    have := Q.symD_ge c x; simp only [symR] at hR; omega

theorem gq_fits (α : ℕ → Bool) (hα : ∀ ν, ¬ Q.Sat α ν) : Fits (Q.gq α) [Q.posEx] Q.negs := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨id, fun γ hγ => ?_, rfl⟩
    rw [renameAtom_id]
    simp only [posEx, List.mem_toFinset, List.mem_append]
    exact Or.inl (Q.gAtoms_sub_mainPos α hγ)
  · rintro e he ⟨g, hg, -⟩
    simp only [negs, List.mem_cons, List.mem_map] at he
    have hg' : ∀ γ ∈ Q.gAtoms α, renameAtom g γ ∈ e.facts := fun γ hγ =>
      List.mem_toFinset.mp (hg γ hγ)
    rcases he with rfl | ⟨S, hS, rfl⟩
    · -- the images avoid the path, hence lie in `mainNeg`
      have hN : ∀ γ ∈ Q.gAtoms α, renameAtom g γ ∈ Q.mainNeg := by
        intro γ hγ
        have := hg' γ hγ
        simp only [negPhi, List.mem_append] at this
        rcases this with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨i, -, he⟩ := mem_path.mp h1
          have hs := Q.sa_mainPos_sig (Q.gAtoms_sub_mainPos α hγ)
          exact Q.symR_not_mem_sig hs (by
            show γ.1 = symR
            rw [← renameAtom_fst g, he])
      have hT := hN _ (Q.mem_gAtoms.mpr (Or.inl rfl))
      rw [mem_mainNeg] at hT
      have hg01 : g 0 = 1 ∧ g 1 = 0 := by
        rcases hT with h1 | hK | hD
        · simp only [renameAtom, List.map_cons, List.map_nil, Prod.mk.injEq,
            List.cons.injEq, and_true, true_and] at h1
          exact h1
        · obtain ⟨a, -, h1 | h1⟩ := Q.mem_Kneg.mp hK <;>
            exact absurd (congrArg Prod.fst h1) (by simp [renameAtom, symT, symK]; omega)
        · obtain ⟨c, -, x, -, a, -, p, r, -, h1⟩ := Q.mem_Dneg.mp hD
          simp only [renameAtom, Prod.mk.injEq] at h1
          have := Q.symD_ge c x; simp only [symT] at h1; omega
      have hU : ∀ a < Q.n, g (vU a) = (α a).toNat := by
        intro a ha
        have hK := hN _ (Q.mem_gAtoms.mpr (Or.inr (Or.inl ⟨a, ha, rfl⟩)))
        rw [mem_mainNeg] at hK
        rcases hK with h1 | hK | hD
        · exact absurd (congrArg Prod.fst h1) (by simp [renameAtom, symT, symK]; omega)
        · obtain ⟨a', -, h1 | h1⟩ := Q.mem_Kneg.mp hK <;>
          · simp only [renameAtom, List.map_cons, List.map_nil, Prod.mk.injEq,
              List.cons.injEq, and_true] at h1
            cases hαa : α a <;> simp [hαa, hg01.1, hg01.2] at h1 ⊢ <;> omega
        · obtain ⟨c, -, x, -, a', -, p, r, -, h1⟩ := Q.mem_Dneg.mp hD
          simp only [renameAtom, Prod.mk.injEq] at h1
          have := Q.symD_ge c x; simp only [symK] at h1; omega
      have hD : ∀ c < Q.n, ∀ x < Q.n, ∃ a < Q.n, ∃ p r : Bool, Q.cond c x a p r = true ∧
          g (Q.vW c) = 2 + a ∧ g (vU x) = p.toNat ∧ g (Q.vY x) = r.toNat := by
        intro c hc x hx
        have hDm := hN _ (Q.mem_gAtoms.mpr (Or.inr (Or.inr (Q.mem_Dpart.mpr ⟨c, hc, x, hx, rfl⟩))))
        rw [mem_mainNeg] at hDm
        rcases hDm with h1 | hK | hD
        · simp only [renameAtom, Prod.mk.injEq] at h1
          have := Q.symD_ge c x; simp only [symT] at h1; omega
        · obtain ⟨a', ha', h1 | h1⟩ := Q.mem_Kneg.mp hK <;>
          · simp only [renameAtom, Prod.mk.injEq] at h1
            have := Q.symD_ge c x; simp only [symK] at h1; omega
        · obtain ⟨c', -, x', hx', a, ha, p, r, hcond, h1⟩ := Q.mem_Dneg.mp hD
          simp only [renameAtom, List.map_cons, List.map_nil, Prod.mk.injEq,
            List.cons.injEq, and_true] at h1
          obtain ⟨rfl, rfl⟩ := Q.symD_inj hx' hx h1.1.symm
          exact ⟨a, ha, p, r, hcond, h1.2.1, h1.2.2.1, h1.2.2.2⟩
      apply hα (fun x => decide (g (Q.vY x) = 1))
      intro c hc hcl
      obtain ⟨a, ha, -, -, -, hWa, -, -⟩ := hD c hc 0 (by omega)
      obtain ⟨a', -, p, r, hcond, hWa', hp, hr⟩ := hD c hc a ha
      have haa : a' = a := by omega
      rw [haa] at hcond
      refine ⟨a, ha, ?_⟩
      have hbool : ∀ b d : Bool, b.toNat = d.toNat → b = d := by decide
      have hpα : p = α a := hbool _ _ (by rw [← hp, hU a ha])
      have hrν : r = decide (g (Q.vY a) = 1) := by
        rw [hr]; cases r <;> simp
      show Q.litOk c a (Q.val a (α a) (decide (g (Q.vY a) = 1))) = true
      rw [← hpα, ← hrν]
      simpa [cond, hcl] using hcond
    · obtain ⟨γ, hγ, hγS⟩ := Q.gAtoms_has_sym α hS
      have := hg' γ hγ
      simp only [negS, List.mem_append, List.mem_map, List.mem_filter] at this
      rcases this with ⟨S', ⟨-, hne⟩, he⟩ | h1
      · have : S'.1 = S.1 := by
          rw [← hγS, ← renameAtom_fst g γ, ← he]; rfl
        simp [this] at hne
      · obtain ⟨i, -, he⟩ := mem_path.mp h1
        apply Q.symR_not_mem_sig hS
        rw [← hγS, ← renameAtom_fst g γ, he]

theorem gq_card (α : ℕ → Bool) : (canonicalFacts (Q.gq α)).card ≤ Q.B := by
  classical
  have hinj : Set.InjOn Prod.fst ((canonicalFacts (Q.gq α) : Finset Atom) : Set Atom) := by
    intro β hβ β' hβ' h
    simp only [canonicalFacts, gq, Finset.coe_image, List.coe_toFinset, Set.mem_setOf_eq]
      at hβ hβ'
    rw [mem_gAtoms] at hβ hβ'
    have hD := Q.symD_ge
    rcases hβ with rfl | ⟨a, ha, rfl⟩ | hβ <;> rcases hβ' with rfl | ⟨a', ha', rfl⟩ | hβ'
    · rfl
    · exact absurd (show (1 : ℕ) = 2 + a' from h) (by omega)
    · obtain ⟨c, -, x, -, rfl⟩ := Q.mem_Dpart.mp hβ'
      have := hD c x; simp only [symT] at h; omega
    · exact absurd (show 2 + a = (1 : ℕ) from h) (by omega)
    · simp only [symK] at h
      have : a = a' := by omega
      subst this; rfl
    · obtain ⟨c, -, x, -, rfl⟩ := Q.mem_Dpart.mp hβ'
      have := hD c x; simp only [symK] at h; omega
    · obtain ⟨c, -, x, -, rfl⟩ := Q.mem_Dpart.mp hβ
      have := hD c x; simp only [symT] at h; omega
    · obtain ⟨c, -, x, -, rfl⟩ := Q.mem_Dpart.mp hβ
      have := hD c x; simp only [symK] at h; omega
    · obtain ⟨c, -, x, hx, rfl⟩ := Q.mem_Dpart.mp hβ
      obtain ⟨c', -, x', hx', rfl⟩ := Q.mem_Dpart.mp hβ'
      obtain ⟨rfl, rfl⟩ := Q.symD_inj hx hx' h
      rfl
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_image, canonicalFacts, gq, List.mem_toFinset] at hs
  obtain ⟨γ, hγ, rfl⟩ := hs
  simp only [B, List.mem_toFinset, List.mem_map]
  exact ⟨_, Q.sa_mainPos_sig (Q.gAtoms_sub_mainPos α hγ), rfl⟩

/-! ## Edit distances and the main equivalence -/

theorem fits_cores_not_refl {p : CQ} (hp : p.answer = []) (hfit : Fits p [Q.posEx] Q.negs)
    {C : Finset Atom} (hC : IsCoreOf p C) : ∀ β ∈ C, ¬ Refl β := by
  intro β hβ hr
  obtain ⟨h, hh⟩ := (answers_iff_of_nil p hp _).mp (hfit.1 Q.posEx (List.mem_singleton_self _))
  have hβ' : β ∈ p.body := by simpa [canonicalFacts] using hC.1 hβ
  exact Q.posEx_not_refl (List.mem_toFinset.mp (hh β hβ')) (refl_rename hr)

theorem editDist_vals {p : CQ} (hp : p.answer = []) (hfit : Fits p [Q.posEx] Q.negs) {m : ℕ}
    (hm : m ∈ editDistValues Q.qmax p) :
    ∃ C, IsCoreOf p C ∧ m = (canonicalFacts Q.qmax).card + C.card :=
  mem_editDistValues_refl (fun _ hC => ⟨by rw [Q.qmax_core hC], Q.qmax_core_refl hC⟩)
    (fun _ hC => Q.fits_cores_not_refl hp hfit hC) hm

theorem editDist_cand :
    editDist Q.qmax Q.cand = (canonicalFacts Q.qmax).card + (Q.B + 1) := by
  have hne := editDistValues_nonempty_of_nil Q.qmax Q.cand rfl rfl
  obtain ⟨C, hC, hm⟩ := Q.editDist_vals rfl Q.cand_fits (Nat.sInf_mem hne)
  rw [editDist, hm, Q.cand_core hC, card_canon_cand]

theorem editDist_le_of_fits {p : CQ} (hp : p.answer = []) {C : Finset Atom}
    (hC : IsCoreOf p C) : editDist Q.qmax p ≤ (canonicalFacts Q.qmax).card + C.card := by
  obtain ⟨C₁, hC₁⟩ := exists_core Q.qmax
  have hm := mem_editDistValues_of_nil Q.qmax p rfl hp C₁ C hC₁ hC
  refine (Nat.sInf_le hm).trans ?_
  rw [← Q.qmax_core hC₁]
  refine (Finset.card_le_card (symmDiff_le_sup (a := C₁) (b := C))).trans ?_
  exact Finset.card_union_le _ _

theorem isYes_iff : IsYes Q.inst ↔ Q.Holds := by
  constructor
  · rintro ⟨-, -, -, hmin⟩
    by_contra hH
    simp only [Holds, not_forall] at hH
    obtain ⟨α, hα⟩ := hH
    simp only [not_exists] at hα
    apply hmin
    refine ⟨Q.gq α, Q.gq_inLanguage α,
      ⟨Q.gq_fits α hα, Q.contained_qmax (Q.gq_inLanguage α)⟩, ?_⟩
    obtain ⟨C, hC⟩ := exists_core (Q.gq α)
    have h1 := Q.editDist_le_of_fits rfl hC
    have h2 : C.card ≤ Q.B := (Finset.card_le_card hC.1).trans (Q.gq_card α)
    have h3 := Q.editDist_cand
    simp only [ProxLt, ProxLe, inst]
    omega
  · intro hH
    refine ⟨Q.wellFormed, Q.cand_inLanguage, ⟨Q.cand_fits, Q.contained_qmax Q.cand_inLanguage⟩,
      ?_⟩
    rintro ⟨p, hpL, ⟨hfit, -⟩, hlt⟩
    have hp : p.answer = [] := (Q.inLanguage_iff.mp hpL).1
    have hfit' : Fits p [Q.posEx] Q.negs := hfit
    have hne := editDistValues_nonempty_of_nil Q.qmax p rfl hp
    obtain ⟨C, hC, hm⟩ := Q.editDist_vals hp hfit' (Nat.sInf_mem hne)
    have h3 := Q.editDist_cand
    have hlt' : editDist Q.qmax p < editDist Q.qmax Q.cand := by
      simp only [ProxLt, ProxLe, inst] at hlt
      omega
    have hCB : C.card ≤ Q.B := by
      have he : editDist Q.qmax p = (canonicalFacts Q.qmax).card + C.card := hm
      rw [he, h3] at hlt'
      omega
    have hpos : ∃ h : ℕ → ℕ, ∀ β ∈ C, renameAtom h β ∈ Q.posEx.facts := by
      obtain ⟨h, hh⟩ := (answers_iff_of_nil p hp _).mp
        (hfit'.1 Q.posEx (List.mem_singleton_self _))
      exact ⟨h, fun β hβ => List.mem_toFinset.mp
        (hh β (by simpa [canonicalFacts] using hC.1 hβ))⟩
    have hneg : ∀ e ∈ Q.negs, ¬ ∃ g : ℕ → ℕ, ∀ β ∈ C, renameAtom g β ∈ e.facts := by
      rintro e he ⟨g, hg⟩
      apply hfit'.2 e he
      have ht : e.tuple = [] := by
        simp only [negs, List.mem_cons, List.mem_map] at he
        rcases he with rfl | ⟨S, -, rfl⟩ <;> rfl
      rw [ht, ← answers_core_iff hp hC, answers_coreQuery]
      exact ⟨g, fun β hβ => List.mem_toFinset.mpr (hg β hβ)⟩
    obtain ⟨α, hα⟩ := Q.bounded C hCB hpos hneg
    obtain ⟨ν, hν⟩ := hH α
    exact hα ν hν

end QData

end ProofHardness
