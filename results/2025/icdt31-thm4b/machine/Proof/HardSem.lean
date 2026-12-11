import Proof.Semantics
import CslibFrontier.Computability.Complexity.Problems.STCON
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# NL-hardness: the query and the reduction from directed reachability

The query: `G(x) ← O E(x, y) ∧ G(y)` and `G(x) ← O T(x)` for `O` one of `◇`, `◇⁻` or nothing.
On an instance of `STCON` (a graph on `{0, …, n - 1}` with `s`, `t`), the database has
`T(t)` at time `0` and `E(a, b)` at time `1 + a n + b` for each arc; vertex `a` is the object
`2 ^ a - 1`, whose binary digits are `a` ones.
-/

namespace Proof

open Problem Cslib.Complexity

/-- `E`, `T`, `G`. -/
def Erel : RelSym := ⟨0, 2⟩
def Trel : RelSym := ⟨1, 1⟩
def Grel : RelSym := ⟨2, 1⟩

/-- `G(x) ← O E(x, y) ∧ G(y)`. -/
def ruleE (o : List TOp) : Rule := ⟨⟨Grel, [0]⟩, [⟨o, ⟨Erel, [0, 1]⟩⟩, ⟨[], ⟨Grel, [1]⟩⟩]⟩

/-- `G(x) ← O T(x)`. -/
def ruleT (o : List TOp) : Rule := ⟨⟨Grel, [0]⟩, [⟨o, ⟨Trel, [0]⟩⟩]⟩

/-- The program. -/
def prog0 : Program :=
  [ruleE [.future], ruleE [.past], ruleE [], ruleT [.future], ruleT [.past], ruleT []]

/-- The query. -/
def q0 : Query := ⟨prog0, Grel⟩

theorem isIDB_prog0 (R : RelSym) : IsIDB prog0 R ↔ R = Grel := by
  simp only [IsIDB, prog0, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rintro rfl; exact ⟨_, .inl rfl, rfl⟩

theorem q0_wellFormed : q0.WellFormed := by
  refine ⟨fun r hr => ?_, (isIDB_prog0 _).2 rfl⟩
  simp only [q0, prog0, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ruleE, ruleT, Erel, Trel, Grel]

theorem q0_linear : q0.IsLinear := by
  intro r hr
  simp only [q0, prog0, List.mem_cons, List.not_mem_nil, or_false] at hr
  intro i j hi hj
  simp only [q0, isIDB_prog0] at hi hj
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> fin_cases j <;> simp_all [ruleE, ruleT, Erel, Trel, Grel]

/-- The query, as a parameter. -/
def param0 : Param := ⟨q0, q0_wellFormed, q0_linear⟩

/-! ### The instance of a graph -/

/-- The object of a vertex. -/
def obj (a : ℕ) : ℕ := 2 ^ a - 1

theorem obj_bits (a : ℕ) : (obj a).bits = List.replicate a true := by
  induction a with
  | zero => simp [obj]
  | succ a ih =>
    have h : obj (a + 1) = Nat.bit true (obj a) := by
      simp only [obj, Nat.bit_val, Bool.toNat_true, pow_succ]
      have := Nat.one_le_two_pow (n := a); omega
    rw [h, Nat.bits_append_bit _ _ (fun _ => rfl), ih, List.replicate_succ]

theorem obj_injective : Function.Injective obj := by
  intro a b h
  have := congrArg Nat.bits h
  rw [obj_bits, obj_bits] at this
  simpa using congrArg List.length this

/-- The atom `T(t)`. -/
def tAtom (t : ℕ) : GroundAtom := ⟨Trel, [obj t]⟩

/-- The atom `E(a, b)`. -/
def eAtom (a b : ℕ) : GroundAtom := ⟨Erel, [obj a, obj b]⟩

/-- The arcs of an instance, on natural numbers. -/
def arcN (I : STCONInstance) (a b : ℕ) : Bool :=
  if h : a < I.n ∧ b < I.n then I.adj ⟨a, h.1⟩ ⟨b, h.2⟩ else false

/-- The slices of the arcs, row by row. -/
def arcSlices (I : STCONInstance) : List (Finset GroundAtom) :=
  (List.range I.n).flatMap fun a => (List.range I.n).map fun b =>
    if arcN I a b then {eAtom a b} else ∅

/-- The instance of a graph. -/
def hardInst (I : STCONInstance) : Instance :=
  ⟨⟨0, {tAtom I.t} :: arcSlices I⟩, [obj I.s], 0⟩

/-! ### The database -/

theorem length_arcSlices (I : STCONInstance) : (arcSlices I).length = I.n * I.n := by
  simp [arcSlices, List.length_flatMap, List.sum_replicate]

theorem arcSlices_getElem? (I : STCONInstance) {a b : ℕ} (ha : a < I.n) (hb : b < I.n) :
    (arcSlices I)[a * I.n + b]? = some (if arcN I a b then {eAtom a b} else ∅) := by
  rw [arcSlices, List.getElem?_flatMap_mul_add _ _ I.n (fun x _ => by simp) (by simpa using ha) hb]
  simp [hb]

theorem holds_hard (I : STCONInstance) (τ : ℤ) (g : GroundAtom) :
    (hardInst I).db.Holds τ g ↔ (τ = 0 ∧ g = tAtom I.t) ∨
      ∃ a b, a < I.n ∧ b < I.n ∧ arcN I a b = true ∧ τ = 1 + (a * I.n + b : ℕ) ∧
        g = eAtom a b := by
  simp only [TemporalDB.Holds, hardInst]
  constructor
  · rintro ⟨k, S, hS, rfl, hg⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hS
      subst hS
      left; simp at hg; exact ⟨by simp, hg⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hS
      have hk : k < I.n * I.n := by
        rw [← length_arcSlices]; by_contra hc; rw [List.getElem?_eq_none (by omega)] at hS; cases hS
      have hn : 0 < I.n := by
        rcases Nat.eq_zero_or_pos I.n with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hkab : k = k / I.n * I.n + k % I.n := (Nat.div_add_mod' k I.n).symm
      have ha : k / I.n < I.n := Nat.div_lt_of_lt_mul hk
      have hb : k % I.n < I.n := Nat.mod_lt _ hn
      rw [hkab, arcSlices_getElem? I ha hb, Option.some.injEq] at hS
      subst hS
      split_ifs at hg with harc
      · simp only [Finset.mem_singleton] at hg
        right
        refine ⟨_, _, ha, hb, harc, ?_, hg⟩
        have e : (k / I.n * I.n + k % I.n) = k := hkab.symm
        rw [e]; push_cast; ring
      · simp at hg
  · rintro (⟨rfl, rfl⟩ | ⟨a, b, ha, hb, harc, rfl, rfl⟩)
    · exact ⟨0, _, rfl, by simp, by simp⟩
    · refine ⟨a * I.n + b + 1, if arcN I a b then {eAtom a b} else ∅, ?_, by push_cast; ring, ?_⟩
      · rw [List.getElem?_cons_succ, arcSlices_getElem? I ha hb]
      · simp [harc]

theorem adj_of_arcN {I : STCONInstance} {a b : ℕ} (ha : a < I.n) (hb : b < I.n)
    (h : arcN I a b = true) : I.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simpa [arcN, ha, hb, STCONInstance.Adj] using h

theorem arcN_of_adj {I : STCONInstance} {a b : Fin I.n} (h : I.Adj a b) : arcN I a b = true := by
  simpa [arcN, STCONInstance.Adj] using h

theorem evalOps_hard_exists {I : STCONInstance} {o : List TOp} {ℓ : ℤ} {g : GroundAtom}
    (h : evalOps (dbI (hardInst I).db) o ℓ g) : ∃ τ, (hardInst I).db.Holds τ g := by
  obtain ⟨τ, -, hτ⟩ := (evalOps_iff _ _ _ _).1 h
  exact ⟨τ, hτ⟩

theorem der_hard_sound (I : STCONInstance) {τ : ℤ} {g : GroundAtom}
    (h : Der prog0 (hardInst I).db τ g) :
    ∃ v, ∃ hv : v < I.n, g = ⟨Grel, [obj v]⟩ ∧ Relation.ReflTransGen I.Adj ⟨v, hv⟩ I.t := by
  induction h with
  | mk r hr ℓ ν hh hb tw hrel hder hedb ih =>
    simp only [prog0, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hT : ∀ o, r = ruleT o → ∃ v, ∃ hv : v < I.n, r.head.ground ν = ⟨Grel, [obj v]⟩ ∧
        Relation.ReflTransGen I.Adj ⟨v, hv⟩ I.t := by
      rintro o rfl
      obtain ⟨τ', hτ'⟩ := evalOps_hard_exists (hedb ⟨o, ⟨Trel, [0]⟩⟩ (by simp [ruleT])
        (by rw [isIDB_prog0]; simp [Trel, Grel]))
      rcases (holds_hard I τ' _).1 hτ' with ⟨-, he⟩ | ⟨a, b, -, -, -, -, he⟩
      · simp only [Atom.ground, ruleT, tAtom, List.map_cons, List.map_nil,
          GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he
        exact ⟨I.t, I.t.isLt, by simp [Atom.ground, ruleT, he], .refl⟩
      · simp [Atom.ground, ruleT, eAtom, Trel, Erel] at he
    have hE : ∀ o, r = ruleE o → ∃ v, ∃ hv : v < I.n, r.head.ground ν = ⟨Grel, [obj v]⟩ ∧
        Relation.ReflTransGen I.Adj ⟨v, hv⟩ I.t := by
      rintro o rfl
      obtain ⟨τ', hτ'⟩ := evalOps_hard_exists (hedb ⟨o, ⟨Erel, [0, 1]⟩⟩ (by simp [ruleE])
        (by rw [isIDB_prog0]; simp [Erel, Grel]))
      rcases (holds_hard I τ' _).1 hτ' with ⟨-, he⟩ | ⟨a, b, ha, hb', harc, -, he⟩
      · simp [Atom.ground, ruleE, tAtom, Trel, Erel] at he
      · simp only [Atom.ground, ruleE, eAtom, List.map_cons, List.map_nil,
          GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨v, hv, hgv, hreach⟩ := ih ⟨[], ⟨Grel, [1]⟩⟩ (by simp [ruleE])
          (by rw [isIDB_prog0])
        simp only [Atom.ground, ruleE, List.map_cons, List.map_nil, GroundAtom.mk.injEq,
          List.cons.injEq, and_true, true_and] at hgv
        have hbv : b = v := obj_injective (he.2.symm.trans hgv)
        subst hbv
        exact ⟨a, ha, by simp [Atom.ground, ruleE, he.1],
          Relation.ReflTransGen.head (adj_of_arcN ha hb' harc) hreach⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hE _ rfl
    · exact hE _ rfl
    · exact hE _ rfl
    · exact hT _ rfl
    · exact hT _ rfl
    · exact hT _ rfl

theorem inDomain_t (I : STCONInstance) : (hardInst I).db.InDomain (obj I.t) :=
  ⟨{tAtom I.t}, by simp [hardInst], tAtom I.t, by simp, by simp [tAtom]⟩

theorem inDomain_arc (I : STCONInstance) {a b : Fin I.n} (h : I.Adj a b) :
    (hardInst I).db.InDomain (obj a) ∧ (hardInst I).db.InDomain (obj b) := by
  have hS : ({eAtom a b} : Finset GroundAtom) ∈ (hardInst I).db.slices := by
    have := arcSlices_getElem? I a.isLt b.isLt
    rw [arcN_of_adj h, if_pos rfl] at this
    simp only [hardInst, List.mem_cons]
    exact .inr (List.mem_of_getElem? this)
  exact ⟨⟨_, hS, eAtom a b, by simp, by simp [eAtom]⟩, ⟨_, hS, eAtom a b, by simp, by simp [eAtom]⟩⟩

theorem der_hard_complete (I : STCONInstance) {v : Fin I.n}
    (h : Relation.ReflTransGen I.Adj v I.t) : Der prog0 (hardInst I).db 0 ⟨Grel, [obj v]⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have := Der.mk (π := prog0) (D := (hardInst I).db) (ruleT []) (by simp [prog0]) 0
      (fun _ => obj I.t) (by simp [ruleT, inDomain_t]) (by simp [ruleT, inDomain_t]) (fun _ => 0)
      (fun b hb hI => by simp [ruleT] at hb; subst hb; simp [isIDB_prog0, Trel, Grel] at hI)
      (fun b hb hI => by simp [ruleT] at hb; subst hb; simp [isIDB_prog0, Trel, Grel] at hI)
      (fun b hb _ => by
        simp only [ruleT, List.mem_singleton] at hb; subst hb
        simp only [evalOps, dbI]
        exact (holds_hard I 0 _).2 (.inl ⟨rfl, by simp [Atom.ground, tAtom]⟩))
    simpa [Atom.ground, ruleT] using this
  | @head a c hac _ ih =>
    have hdom := inDomain_arc I hac
    let ν : ℕ → ℕ := fun z => if z = 0 then obj a else obj c
    have := Der.mk (π := prog0) (D := (hardInst I).db) (ruleE [.future]) (by simp [prog0]) 0 ν
      (by simp [ruleE, ν, hdom.1])
      (by
        intro b hb x hx
        simp only [ruleE, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> simp at hx <;> rcases hx with rfl | rfl <;>
          simp [ν, hdom.1, hdom.2])
      (fun _ => 0)
      (fun b hb hI => by
        simp only [ruleE, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · simp [isIDB_prog0, Erel, Grel] at hI
        · rfl)
      (fun b hb hI => by
        simp only [ruleE, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · simp [isIDB_prog0, Erel, Grel] at hI
        · simpa [Atom.ground, ν] using ih)
      (fun b hb hI => by
        simp only [ruleE, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · simp only [evalOps]
          refine ⟨1 + (a * I.n + c : ℕ), by omega, ?_⟩
          simp only [dbI]
          exact (holds_hard I _ _).2 (.inr ⟨a, c, a.isLt, c.isLt, arcN_of_adj hac, rfl,
            by simp [Atom.ground, eAtom, ν]⟩)
        · exact absurd ((isIDB_prog0 _).2 rfl) hI)
    simpa [Atom.ground, ruleE, ν] using this

theorem hardInst_overEDB (I : STCONInstance) : (hardInst I).db.OverEDB prog0 := by
  refine ⟨?_, fun S hS g hg => ?_⟩
  · simp only [hardInst, List.length_cons, length_arcSlices]
    have := I.n_pos; nlinarith
  · simp only [hardInst, List.mem_cons] at hS
    have hE : IsEDB prog0 Erel := ⟨⟨ruleE [], by simp [prog0], _, List.mem_cons_self, rfl⟩,
      by rw [isIDB_prog0]; simp [Erel, Grel]⟩
    have hT : IsEDB prog0 Trel := ⟨⟨ruleT [], by simp [prog0], _, List.mem_cons_self, rfl⟩,
      by rw [isIDB_prog0]; simp [Trel, Grel]⟩
    rcases hS with rfl | hS
    · simp only [Finset.mem_singleton] at hg; subst hg
      exact ⟨hT, rfl⟩
    · simp only [arcSlices, List.mem_flatMap, List.mem_map, List.mem_range] at hS
      obtain ⟨a, -, b, -, rfl⟩ := hS
      split_ifs at hg
      · simp only [Finset.mem_singleton] at hg; subst hg
        exact ⟨hE, rfl⟩
      · simp at hg

/-- **The reduction is correct.** -/
theorem hardInst_iff (I : STCONInstance) : hardInst I ∈ {i | IsYes param0 i} ↔ I ∈ STCON := by
  rw [mem_STCON]
  have hwf : ∀ r ∈ prog0, r.head.args.length = r.head.rel.arity := fun r hr =>
    (q0_wellFormed.1 r hr).1
  have hD : ∀ S ∈ (hardInst I).db.slices, ∀ a ∈ S, a.args.length = a.rel.arity :=
    fun S hS a ha => ((hardInst_overEDB I).2 S hS a ha).2
  have hent := entails_iff_der hwf hD 0 ⟨Grel, [obj I.s]⟩ ((isIDB_prog0 _).2 rfl)
  simp only [Set.mem_setOf_eq, IsYes, param0, q0]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨v, hv, he, hreach⟩ := der_hard_sound I (hent.1 h)
    simp only [hardInst, GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he
    have : (I.s : ℕ) = v := obj_injective he
    have hsv : I.s = ⟨v, hv⟩ := Fin.ext this
    rw [hsv]; exact hreach
  · intro h
    refine ⟨hardInst_overEDB I, by simp [hardInst, Grel], ?_, ⟨le_rfl, ?_⟩, hent.2 ?_⟩
    · intro d hd
      simp only [hardInst, List.mem_singleton] at hd
      subst hd
      rcases Relation.ReflTransGen.cases_head h with heq | ⟨c, hsc, -⟩
      · rw [heq]; exact inDomain_t I
      · exact (inDomain_arc I hsc).1
    · simp only [hardInst, List.length_cons, length_arcSlices]; push_cast
      have := I.n_pos; positivity
    · exact der_hard_complete I h

end Proof
