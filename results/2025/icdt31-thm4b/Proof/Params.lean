import Proof.Window
import Proof.Fo

/-!
# The parameters of the walk

The constants of the NL walk deciding a fixed linear query `q`, its modes and its
coordinates, and the decoding of a node of its main phase into a node of the
derivation graph of `Proof.Sem`.
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

/-! ## Lexicographic counters -/

section Lex

variable {A : Type} [LinearOrder A] [Finite A] {m : ℕ}

/-- The value of a counter: its rank in the lexicographic order. -/
noncomputable def lexv (u : Fin m → A) : ℕ := orank (toLex u)

/-- The capacity of a counter. -/
noncomputable def cap (A : Type) (m : ℕ) : ℕ := Nat.card (Fin m → A)

theorem orank_lt_of_lt {B : Type} [LinearOrder B] [Finite B] {x y : B} (h : x < y) :
    orank x < orank y := by
  unfold orank
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun z (hz : z < x) => (lt_trans hz h : z < y), fun hsub => ?_⟩
  have : x < x := hsub (show x < y from h)
  exact lt_irrefl x this

theorem orank_inj' {B : Type} [LinearOrder B] [Finite B] {x y : B} (h : orank x = orank y) :
    x = y := by
  rcases lt_trichotomy x y with hl | he | hl
  · exact absurd (orank_lt_of_lt hl) (by omega)
  · exact he
  · exact absurd (orank_lt_of_lt hl) (by omega)

theorem orank_lt_card' {B : Type} [LinearOrder B] [Finite B] (x : B) : orank x < Nat.card B := by
  unfold orank
  rw [← Set.ncard_univ]
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  exact ⟨Set.subset_univ _, fun h => lt_irrefl x (h (Set.mem_univ x))⟩

theorem exists_orank' {B : Type} [LinearOrder B] [Finite B] {i : ℕ} (hi : i < Nat.card B) :
    ∃ x : B, orank x = i := by
  have := Fintype.ofFinite B
  let f : B → Fin (Nat.card B) := fun x => ⟨orank x, orank_lt_card' x⟩
  have hf : Function.Injective f := fun x y h => orank_inj' (congrArg Fin.val h)
  have hcard : Fintype.card B = Fintype.card (Fin (Nat.card B)) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).2 ⟨i, hi⟩
  exact ⟨x, congrArg Fin.val hx⟩

theorem orank_zero_iff' {B : Type} [LinearOrder B] [Finite B] {x : B} :
    orank x = 0 ↔ ∀ y, x ≤ y := by
  constructor
  · intro h y
    by_contra hlt
    push Not at hlt
    have := orank_lt_of_lt hlt
    omega
  · exact fun h => orank_eq_zero h

theorem covBy_of_orank {B : Type} [LinearOrder B] [Finite B] {x y : B}
    (h : orank y = orank x + 1) : x ⋖ y := by
  refine ⟨?_, fun z h1 h2 => ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with he | hl
    · rw [he] at h; omega
    · have := orank_lt_of_lt hl; omega
  · have := orank_lt_of_lt h1
    have := orank_lt_of_lt h2
    omega

theorem lexv_lt (u : Fin m → A) : lexv u < cap A m := by
  have := orank_lt_card' (toLex u)
  unfold lexv cap
  rwa [show Nat.card (Lex (Fin m → A)) = Nat.card (Fin m → A) from Nat.card_congr ofLex] at this

theorem exists_lexv {i : ℕ} (hi : i < cap A m) : ∃ u : Fin m → A, lexv u = i := by
  obtain ⟨x, hx⟩ := exists_orank' (B := Lex (Fin m → A)) (i := i)
    (by rwa [show Nat.card (Lex (Fin m → A)) = Nat.card (Fin m → A) from Nat.card_congr ofLex])
  exact ⟨ofLex x, hx⟩

theorem lexv_zero_iff (u : Fin m → A) : lexv u = 0 ↔ ∀ p a, u p ≤ a := by
  unfold lexv
  rw [orank_zero_iff']
  constructor
  · intro h p a
    by_contra hlt
    push Not at hlt
    have : toLex (Function.update u p a) < toLex u := Pi.toLex_update_lt_self_iff.mpr hlt
    exact absurd (h _) (not_le.mpr this)
  · intro h y
    exact Pi.toLex_monotone (fun p => h p (ofLex y p))

theorem lexv_succ_iff (u u' : Fin m → A) : TupSucc u u' ↔ lexv u' = lexv u + 1 := by
  rw [tupSucc_iff_covBy]
  constructor
  · exact orank_covBy
  · exact covBy_of_orank

theorem cap_eq : cap A m = Nat.card A ^ m := by
  unfold cap
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

end Lex

/-! ## The constants -/

variable (q : Param)

/-- The intensional symbols, without repetition. -/
def idbL : List RelSym := (q.1.prog.map fun r => r.head.rel).dedup

theorem mem_idbL {R : RelSym} : R ∈ idbL q ↔ IsIDB q.1.prog R := by
  simp [idbL, IsIDB]

/-- The number of intensional symbols. -/
def nI : ℕ := (idbL q).length

/-- A bound on the arities of the intensional symbols. -/
def aB : ℕ := arBound q.1.prog

/-- A bound on the number of operators in front of an atom. -/
def KK : ℕ := opsBound q.1.prog

/-- The bound on the offsets of pending requirements. -/
def K1 : ℕ := KK q + 1

/-- A bound on the variables of the rules. -/
def varB : ℕ :=
  1 + (q.1.prog.map fun r => r.head.args.sum + (r.body.map fun b => b.atom.args.sum).sum).sum

/-- The length of the counters. -/
def mB : ℕ := 2 * aB q + 2 * stConst q.1.prog ^ 2

theorem varB_pos : 0 < varB q := by unfold varB; omega

theorem var_lt_head {r : Rule} (hr : r ∈ q.1.prog) {x : ℕ} (hx : x ∈ r.head.args) : x < varB q := by
  unfold varB
  have h1 : x ≤ r.head.args.sum := List.le_sum_of_mem hx
  have h2 : r.head.args.sum + (r.body.map fun b => b.atom.args.sum).sum ≤
      (q.1.prog.map fun r => r.head.args.sum + (r.body.map fun b => b.atom.args.sum).sum).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
  omega

theorem var_lt_body {r : Rule} (hr : r ∈ q.1.prog) {b : TAtom} (hb : b ∈ r.body) {x : ℕ}
    (hx : x ∈ b.atom.args) : x < varB q := by
  unfold varB
  have h1 : x ≤ b.atom.args.sum := List.le_sum_of_mem hx
  have h0 : b.atom.args.sum ≤ (r.body.map fun b => b.atom.args.sum).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have h2 : r.head.args.sum + (r.body.map fun b => b.atom.args.sum).sum ≤
      (q.1.prog.map fun r => r.head.args.sum + (r.body.map fun b => b.atom.args.sum).sum).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
  omega

/-- A variable, as an index into the block of quantified objects. -/
def vix (x : ℕ) : Fin (varB q) := ⟨x % varB q, Nat.mod_lt _ (varB_pos q)⟩

theorem vix_val {x : ℕ} (h : x < varB q) : (vix q x : ℕ) = x := Nat.mod_eq_of_lt h

/-- The `c`-th intensional symbol. -/
def idbR (c : Fin (nI q)) : RelSym := (idbL q)[c]

/-- Its arity. -/
abbrev ar (c : Fin (nI q)) : ℕ := (idbR q c).arity

theorem idbR_isIDB (c : Fin (nI q)) : IsIDB q.1.prog (idbR q c) :=
  (mem_idbL q).mp (List.getElem_mem _)

theorem ar_le (c : Fin (nI q)) : ar q c ≤ aB q := arity_le (idbR_isIDB q c)

theorem idbR_inj {c c' : Fin (nI q)} (h : idbR q c = idbR q c') : c = c' :=
  Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp h)

theorem exists_idbR {R : RelSym} (h : IsIDB q.1.prog R) : ∃ c, idbR q c = R := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((mem_idbL q).mpr h)
  exact ⟨⟨i, hi⟩, he⟩

/-- The index of the goal predicate. -/
noncomputable def cG : Fin (nI q) := Classical.choose (exists_idbR q q.2.1.2)

theorem idbR_cG : idbR q (cG q) = q.1.goal := Classical.choose_spec (exists_idbR q q.2.1.2)

/-! ## Coordinates and modes -/

/-- The coordinates of the walk: the arguments of an intensional atom, a counter, and four
registers (a time point, a position, and two time points for doubling). -/
abbrev Slot : Type := Fin (aB q) ⊕ Fin (mB q) ⊕ Fin 4

variable {q}

/-- An argument slot. -/
def oS (i : Fin (aB q)) : Slot q := Sum.inl i
/-- A counter slot. -/
def cS (j : Fin (mB q)) : Slot q := Sum.inr (Sum.inl j)
/-- The time point register. -/
def tS : Slot q := Sum.inr (Sum.inr 0)
/-- The position register. -/
def pS : Slot q := Sum.inr (Sum.inr 1)
/-- The first doubling register. -/
def uS : Slot q := Sum.inr (Sum.inr 2)
/-- The second doubling register. -/
def yS : Slot q := Sum.inr (Sum.inr 3)

/-- The argument slot of the `i`-th argument of the `c`-th intensional symbol. -/
def oSl (c : Fin (nI q)) (i : Fin (ar q c)) : Slot q := oS ⟨i, lt_of_lt_of_le i.2 (ar_le q c)⟩

variable (q)

/-- The modes of the conversion phase. -/
inductive CM where
  | H (neg : Bool)
  | Dbl (δ : Fin 3)
  | Done
  deriving DecidableEq, Fintype

/-- The modes of the main phase: the shape of the state (goal, or pending with a kind
and an offset), the intensional symbol, and the zone of the timestamp (an offset from a
time point, or far right/left of `tem(D)`). -/
structure MM where
  sk : Option (Kd × Fin (2 * K1 q + 1))
  c : Fin (nI q)
  z : Fin (2 * KK q + 1) ⊕ Bool
  deriving DecidableEq, Fintype

variable {q}

/-! ## Decoding -/

section Decode

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

/-- The intensional ground atom held by the argument slots. -/
noncomputable def gAtom (c : Fin (nI q)) (X : Slot q → A) : GroundAtom :=
  ⟨idbR q c, List.ofFn fun i => name (q := q) (X (oSl c i))⟩

/-- The state of a skeleton. -/
def skSt (sk : Option (Kd × Fin (2 * K1 q + 1))) (g : GroundAtom) : St :=
  match sk with
  | none => .goal g
  | some (k, n) => .pend k ((n : ℤ) - K1 q) g

/-- The counter held by the counter slots. -/
def ctr (X : Slot q → A) : Fin (mB q) → A := fun j => X (cS j)

/-- The timestamp, relative to the first one. -/
noncomputable def relIdx (z : Fin (2 * KK q + 1) ⊕ Bool) (X : Slot q → A) : ℤ :=
  match z with
  | .inl δ => tix (q := q) (X tS) + ((δ : ℤ) - KK q)
  | .inr true => (tmCount q A : ℤ) + KK q + lexv (ctr X)
  | .inr false => -(KK q : ℤ) - 1 - lexv (ctr X)

/-- The node of the derivation graph a main node stands for. -/
noncomputable def dec (I : Instance) (μ : MM q) (X : Slot q → A) : Nd :=
  (skSt μ.sk (gAtom μ.c X), I.db.start + relIdx μ.z X)

/-- The well-formed main nodes. -/
def ValidM (I : Instance) (μ : MM q) (X : Slot q → A) : Prop :=
  (∀ i, Rel1 (q := q) .obj (X (oSl μ.c i)) ∧ I.db.InDomain (name (q := q) (X (oSl μ.c i)))) ∧
    ∀ δ, μ.z = .inl δ → Rel1 (q := q) .tm (X tS)

end Decode

end Proof
