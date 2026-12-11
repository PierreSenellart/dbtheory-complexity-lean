import Proof.Basic
import Proof.Raw
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Schedulability is in NP

The paper: "if for `T` and `k` a schedule `s` exists with `span(s) ≤ k`, then `s` trivially
serves as polynomial-sized witness". The witness here is the schedule `s` (its times, in binary,
all below `k`), together with a ranking of the transactions witnessing conflict serializability:
the check verifies that `s` is a schedule of span at most `k` and that `s` orders every pair of
conflicting operations as the ranks of their transactions (`Problem.serializable_of_rank`).
Conversely, the ranks are read off the equivalent serial schedule (`Problem.serial_lt_iff`).
-/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Problem

/-- Witnesses: the times of the operations, transaction by transaction, and the ranks of the
transactions. -/
abbrev Wit := List (List ℕ) × List ℕ
abbrev encWit : Wit ↪ List Bool := encPair (encList (encList encNat)) (encList encNat)

def decWit : Decoder encWit := Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
  (Decoder.list Decoder.nat)

/-- An operation with its position `(transaction, index)`. -/
abbrev OpE := RawOp × ℕ × ℕ
abbrev encOpE : OpE ↪ List Bool := encPair encRawOp (encPair encUnary encUnary)

/-- All operations of a (raw) transaction list, with their positions. -/
def allOps (T : List (List RawOp)) : List OpE :=
  T.zipIdx.flatMap fun p => p.1.zipIdx.map fun q => (q.1, p.2, q.2)

/-- The time of an operation in the witness. -/
def time (S : List (List ℕ)) (e : OpE) : ℕ := (S.getD e.2.1 []).getD e.2.2 0

def conflictB (e e' : OpE) : Bool :=
  !(decide (e.2.1 = e'.2.1)) && decide (e.1.2 = e'.1.2) && (e.1.1 || e'.1.1)

def ordOK (S : List (List ℕ)) (e e' : OpE) : Bool :=
  !(decide (e.2.1 = e'.2.1) && decide (e.2.2 < e'.2.2)) || decide (time S e < time S e')

def confOK (w : Wit) (e e' : OpE) : Bool :=
  !(conflictB e e') || (!(decide (time w.1 e = time w.1 e')) &&
    decide (decide (time w.1 e < time w.1 e') = decide (w.2.getD e.2.1 0 < w.2.getD e'.2.1 0)))

/-- Well-formedness. -/
def c1 (x : RawInst × Wit) : Bool := x.1.1.all (fun t => t.all fun o => decide (t.count o ≤ 1))
/-- Span. -/
def c2 (x : RawInst × Wit) : Bool := (allOps x.1.1).all (fun e => decide (time x.2.1 e < x.1.2))
/-- Order within transactions. -/
def c3 (x : RawInst × Wit) : Bool :=
  (allOps x.1.1).all fun e => (allOps x.1.1).all fun e' => ordOK x.2.1 e e'
/-- Conflicting operations: separated, and ordered as the ranks. -/
def c4 (x : RawInst × Wit) : Bool :=
  (allOps x.1.1).all fun e => (allOps x.1.1).all fun e' => confOK x.2 e e'

def checkRaw (x : RawInst × Wit) : Bool := c1 x && c2 x && c3 x && c4 x

def check (x : Instance × Wit) : Bool := checkRaw (toRaw x.1, x.2)

/-! ### Polynomial time -/

section PolyTime

theorem allOps_polyTime :
    ComputableInPolyTime allOps (encList (encList encRawOp)) (encList encOpE) := by
  unfold allOps
  fun_prop

theorem time_polyTime : ComputableInPolyTime (fun p : List (List ℕ) × OpE => time p.1 p.2)
    (encPair (encList (encList encNat)) encOpE) encNat := by
  unfold time
  fun_prop

theorem conflictB_polyTime : ComputableInPolyTime (fun p : OpE × OpE => conflictB p.1 p.2)
    (encPair encOpE encOpE) encBool := by
  unfold conflictB
  fun_prop

attribute [local fun_prop] allOps_polyTime time_polyTime conflictB_polyTime

theorem ordOK_polyTime :
    ComputableInPolyTime (fun p : Wit × OpE × OpE => ordOK p.1.1 p.2.1 p.2.2)
      (encPair encWit (encPair encOpE encOpE)) encBool := by
  unfold ordOK
  fun_prop

theorem confOK_polyTime :
    ComputableInPolyTime (fun p : Wit × OpE × OpE => confOK p.1 p.2.1 p.2.2)
      (encPair encWit (encPair encOpE encOpE)) encBool := by
  unfold confOK
  fun_prop

theorem c1_polyTime : ComputableInPolyTime c1 (encPair encRaw encWit) encBool := by
  unfold c1
  fun_prop

theorem c2_polyTime : ComputableInPolyTime c2 (encPair encRaw encWit) encBool := by
  unfold c2
  fun_prop

attribute [local fun_prop] ordOK_polyTime confOK_polyTime

theorem c3_polyTime : ComputableInPolyTime c3 (encPair encRaw encWit) encBool := by
  have hinner : ComputableInPolyTime
      (fun p : (RawInst × Wit) × OpE => (allOps p.1.1.1).all fun e' => ordOK p.1.2.1 p.2 e')
      (encPair (encPair encRaw encWit) encOpE) encBool :=
    allWithInput (by fun_prop) (ordOK_polyTime.comp
      (g := fun p : ((RawInst × Wit) × OpE) × OpE => (p.1.1.2, p.1.2, p.2)) (by fun_prop))
  exact allWithInput (by fun_prop) hinner

theorem c4_polyTime : ComputableInPolyTime c4 (encPair encRaw encWit) encBool := by
  have hinner : ComputableInPolyTime
      (fun p : (RawInst × Wit) × OpE => (allOps p.1.1.1).all fun e' => confOK p.1.2 p.2 e')
      (encPair (encPair encRaw encWit) encOpE) encBool :=
    allWithInput (by fun_prop) (confOK_polyTime.comp
      (g := fun p : ((RawInst × Wit) × OpE) × OpE => (p.1.1.2, p.1.2, p.2)) (by fun_prop))
  exact allWithInput (by fun_prop) hinner

theorem checkRaw_polyTime : ComputableInPolyTime checkRaw (encPair encRaw encWit) encBool :=
  bool_and' (bool_and' (bool_and' c1_polyTime c2_polyTime) c3_polyTime) c4_polyTime

theorem check_polyTime : ComputableInPolyTime check (encPair Spec.enc encWit) encBool :=
  checkRaw_polyTime.comp (g := fun x : Instance × Wit => (toRaw x.1, x.2))
    ((toRaw_polyTime.comp (fst Spec.enc encWit)).prod (snd Spec.enc encWit))

end PolyTime

/-! ### Semantics of the check -/

theorem mem_allOps {L : List (List RawOp)} {r : RawOp} {i j : ℕ} :
    (r, i, j) ∈ allOps L ↔ (L[i]?).bind (·[j]?) = some r := by
  unfold allOps
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t, i'⟩, hp, ⟨r', j'⟩, hq, rfl, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hp hq
    simp only at hp hq
    rw [hp]
    exact hq
  · intro h
    rcases ht : L[i]? with _ | t
    · rw [ht] at h; simp at h
    · rw [ht] at h
      exact ⟨(t, i), List.mem_zipIdx_iff_getElem?.2 ht, (r, j),
        List.mem_zipIdx_iff_getElem?.2 h, rfl, rfl, rfl⟩

theorem mem_allOps_toRaw {T : List Transaction} {r : RawOp} {i j : ℕ} :
    (r, i, j) ∈ allOps (T.map (·.map Spec.opEquiv)) ↔
      ∃ o, opAt T (i, j) = some o ∧ Spec.opEquiv o = r := by
  rw [mem_allOps]
  unfold opAt
  simp only [List.getElem?_map]
  rcases T[i]? with _ | t
  · simp
  · simp only [Option.map_some, Option.bind_some, List.getElem?_map]
    rcases t[j]? with _ | o
    · simp
    · simp

theorem typeBit_eq_true {o : Operation} : Spec.typeBit o.type = true ↔ o.type = OpType.W := by
  rcases o with ⟨_ | _, _⟩ <;> simp [Spec.typeBit]

/-- The schedule given by the times of a witness. -/
def schedOf (S : List (List ℕ)) : Schedule := fun p => (S.getD p.1 []).getD p.2 0

theorem time_eq (S : List (List ℕ)) (r : RawOp) (i j : ℕ) : time S (r, i, j) = schedOf S (i, j) :=
  rfl

/-- **Soundness of the check.** -/
theorem isYes_of_check (I : Instance) (w : Wit) (h : check (I, w) = true) : IsYes I := by
  simp only [check, checkRaw, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [c1, c2, c3, c4, toRaw, List.all_eq_true, decide_eq_true_eq] at h1 h2 h3 h4
  set T := I.txns
  set s := schedOf w.1
  have hmem : ∀ p o, opAt T p = some o → (Spec.opEquiv o, p.1, p.2) ∈
      allOps (T.map (·.map Spec.opEquiv)) :=
    fun p o ho => mem_allOps_toRaw.2 ⟨o, ho, rfl⟩
  have hop : ∀ p, IsOp T p → ∃ o, opAt T p = some o := by
    intro p hp
    unfold IsOp at hp
    exact Option.isSome_iff_exists.1 hp
  have hconf : ∀ p q, Conflicting T p q →
      s p ≠ s q ∧ (s p < s q ↔ w.2.getD p.1 0 < w.2.getD q.1 0) := by
    intro p q hpq
    obtain ⟨hne, o, o', ho, ho', hobj, hW⟩ := hpq
    have := h4 _ (hmem p o ho) _ (hmem q o' ho')
    have hc : conflictB (Spec.opEquiv o, p.1, p.2) (Spec.opEquiv o', q.1, q.2) = true := by
      simp only [conflictB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨⟨hne, hobj⟩, ?_⟩
      simp only [Spec.opEquiv, Equiv.coe_fn_mk, typeBit_eq_true]
      exact hW
    simp only [confOK, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_decide] at this
    exact ⟨this.1, of_decide_eq_true this.2⟩
  refine ⟨?_, s, ⟨?_, fun p q hpq => ?_⟩, ?_, ?_⟩
  · intro t ht
    have := h1 (t.map Spec.opEquiv) (List.mem_map.2 ⟨t, ht, rfl⟩)
    exact List.Nodup.of_map _ (List.nodup_iff_count_le_one.2 fun a => by
      by_cases ha : a ∈ t.map Spec.opEquiv
      · exact this a ha
      · rw [List.count_eq_zero_of_not_mem ha]; omega)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hp hq he hlt
    simp only at he hlt
    subst he
    obtain ⟨o, ho⟩ := hop _ hp
    obtain ⟨o', ho'⟩ := hop _ hq
    have := h3 _ (hmem _ o ho) _ (hmem _ o' ho')
    simp only [ordOK, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
    exact of_decide_eq_true this
  · have := (hconf p q hpq).1
    omega
  · exact serializable_of_rank (fun i => w.2.getD i 0) (fun p q h => (hconf p q h).1)
      (fun p q h => (hconf p q h).2)
  · rw [span_le_iff]
    intro p hp
    obtain ⟨o, ho⟩ := hop p hp
    exact of_decide_eq_true (h2 _ (hmem p o ho))

/-! ### Completeness of the check -/

/-- Ranks counted below a value. -/
theorem rank_lt_iff (f : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (N : ℕ) {i i' : ℕ}
    (hi : i < N) (hP : P i) :
    f i < f i' ↔ ((Finset.range N).filter (fun y => P y ∧ f y < f i)).card <
      ((Finset.range N).filter (fun y => P y ∧ f y < f i')).card := by
  constructor
  · intro h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hi, hP, h], by simp⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.1, lt_trans hy.2.2 h⟩
  · intro h
    by_contra h'
    push Not at h'
    have : (Finset.range N).filter (fun y => P y ∧ f y < f i') ⊆
        (Finset.range N).filter (fun y => P y ∧ f y < f i) := by
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.1, lt_of_lt_of_le hy.2.2 h'⟩
    exact absurd (Finset.card_le_card this) (not_le.2 h)

theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  have := List.sum_le_length_nsmul (l.map fun a => 2 * (enc a).length + 1) (2 * B + 1)
    (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := h a ha
      omega)
  simpa using this

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

/-- Size facts on the encoding of an instance. -/
theorem enc_bounds (I : Instance) :
    I.txns.length ≤ (Spec.enc I).length ∧ I.k.size ≤ (Spec.enc I).length ∧
      ∀ t ∈ I.txns, t.length ≤ (Spec.enc I).length := by
  rw [Spec.length_enc]
  set g := fun t : Transaction => 2 * (t.map (fun o => 7 + 2 * o.obj.size)).sum + 1
  have hlen : ∀ t : Transaction, t.length ≤ g t := by
    intro t
    have : (t.map (fun _ => 1)).sum ≤ (t.map (fun o => 7 + 2 * o.obj.size)).sum :=
      Spec.sum_map_le t _ _ (fun _ => by omega)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    simp only [g]
    omega
  refine ⟨?_, by omega, ?_⟩
  · have : (I.txns.map (fun _ => 1)).sum ≤ (I.txns.map g).sum :=
      Spec.sum_map_le _ _ _ (fun t => by simp only [g]; omega)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  · intro t ht
    have := List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩ : g t ∈ I.txns.map g)
    have := hlen t
    omega

/-- **Completeness of the check**, with a witness of polynomial size. -/
theorem check_of_isYes (I : Instance) (hI : IsYes I) :
    ∃ w : Wit, check (I, w) = true ∧
      (encWit w).length ≤
        (2 * Polynomial.X * (2 * Polynomial.X * (2 * Polynomial.X + 1) + 1) + 1 +
          Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (Spec.enc I).length := by
  classical
  obtain ⟨hwf, s, hs, ⟨s₃, hser, heq⟩, hspan⟩ := hI
  rw [span_le_iff] at hspan
  set T := I.txns
  set N := T.length
  let P : ℕ → Prop := fun y => 0 < (T.getD y []).length
  let rank : ℕ → ℕ := fun i =>
    ((Finset.range N).filter (fun y => P y ∧ s₃ (y, 0) < s₃ (i, 0))).card
  let S : List (List ℕ) :=
    (List.range N).map fun i => (List.range (T.getD i []).length).map fun j => s (i, j)
  let R : List ℕ := (List.range N).map rank
  have hS : ∀ p, IsOp T p → schedOf S p = s p := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := isOp_iff.1 hp
    have hTi : (T.getD i []).length = T[i].length := by rw [List.getD_eq_getElem _ _ hi]
    have hSi : S.getD i [] = (List.range (T.getD i []).length).map fun j => s (i, j) := by
      rw [List.getD_eq_getElem _ _ (by simp [S, N, hi])]
      simp [S]
    show (S.getD i []).getD j 0 = s (i, j)
    rw [hSi, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, hTi]; exact hj)]
    simp
  have hR : ∀ i < N, R.getD i 0 = rank i := by
    intro i hi
    simp [R, List.getD_eq_getElem?_getD, hi]
  have hop : ∀ {r i j}, (r, i, j) ∈ allOps (T.map (·.map Spec.opEquiv)) →
      ∃ o, opAt T (i, j) = some o ∧ Spec.opEquiv o = r := mem_allOps_toRaw.1
  refine ⟨(S, R), ?_, ?_⟩
  · simp only [check, checkRaw, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [c1, toRaw, List.all_eq_true, decide_eq_true_eq]
      intro t ht a _
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      exact List.nodup_iff_count_le_one.1 ((hwf t0 ht0).map Spec.opEquiv.injective) a
    · simp only [c2, toRaw, List.all_eq_true]
      rintro ⟨r, i, j⟩ he
      obtain ⟨o, ho, -⟩ := hop he
      have hp := isOp_of_opAt ho
      apply decide_eq_true
      rw [time_eq, hS _ hp]
      have := hspan _ hp
      show s (i, j) < I.k
      omega
    · simp only [c3, toRaw, List.all_eq_true]
      rintro ⟨r, i, j⟩ he ⟨r', i', j'⟩ he'
      obtain ⟨o, ho, -⟩ := hop he
      obtain ⟨o', ho', -⟩ := hop he'
      have hp := isOp_of_opAt ho
      have hq := isOp_of_opAt ho'
      simp only [ordOK, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, time_eq, hS _ hp, hS _ hq]
      by_cases hii : i = i'
      · by_cases hjj : j < j'
        · right
          exact hs.1 (i, j) (i', j') hp hq hii hjj
        · exact Or.inl (Or.inr hjj)
      · exact Or.inl (Or.inl hii)
    · simp only [c4, toRaw, List.all_eq_true]
      rintro ⟨r, i, j⟩ he ⟨r', i', j'⟩ he'
      obtain ⟨o, ho, rfl⟩ := hop he
      obtain ⟨o', ho', rfl⟩ := hop he'
      have hp := isOp_of_opAt ho
      have hq := isOp_of_opAt ho'
      simp only [confOK, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hc : conflictB (Spec.opEquiv o, i, j) (Spec.opEquiv o', i', j') = true
      · right
        simp only [conflictB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, Bool.or_eq_true] at hc
        obtain ⟨⟨hne, hobj⟩, hW⟩ := hc
        simp only [Spec.opEquiv, Equiv.coe_fn_mk, typeBit_eq_true] at hobj hW
        have hpq : Conflicting T (i, j) (i', j') := ⟨hne, o, o', ho, ho', hobj, hW⟩
        obtain ⟨hi, -⟩ := isOp_iff.1 hp
        obtain ⟨hi', -⟩ := isOp_iff.1 hq
        simp only [time_eq, hS _ hp, hS _ hq, hR i hi, hR i' hi', Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, decide_eq_decide]
        refine ⟨hs.2 _ _ hpq |>.elim (fun h => by omega) (fun h => by omega), ?_⟩
        have h1 : s (i, j) < s (i', j') ↔ s₃ (i, j) < s₃ (i', j') := by
          have := heq _ _ hpq
          simp only [Problem.DependsOn] at this
          exact ⟨fun h => (this.1 ⟨hpq, h⟩).2, fun h => (this.2 ⟨hpq, h⟩).2⟩
        rw [h1, serial_lt_iff hser hp hq hne]
        have hPi : P i := by
          obtain ⟨hi, hj⟩ := isOp_iff.1 hp
          simp only [P, List.getD_eq_getElem _ _ hi]
          omega
        exact rank_lt_iff (fun y => s₃ (y, 0)) P N hi hPi
      · left
        simpa using hc
  · -- the size of the witness
    obtain ⟨hN, hk, hlen⟩ := enc_bounds I
    set n := (Spec.enc I).length
    have hS1 : ∀ x ∈ S, (encList encNat x).length ≤ n * (2 * n + 1) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hi
      have hti : T.getD i [] ∈ T := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      refine (length_encList_le _ _ n ?_).trans ?_
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range] at hj
        have hp : IsOp T (i, j) := isOp_iff.2 ⟨hi, by
          rw [List.getD_eq_getElem _ _ hi] at hj; exact hj⟩
        have := hspan _ hp
        rw [Spec.length_encNat]
        exact (Nat.size_le_size (show s (i, j) ≤ I.k by omega)).trans hk
      · simp only [List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ (hlen _ hti)
    have hS2 : (encList (encList encNat) S).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
      refine (length_encList_le _ _ _ hS1).trans ?_
      simp only [S, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ hN
    have hR1 : (encList encNat R).length ≤ n * (2 * n + 1) := by
      refine (length_encList_le _ _ n ?_).trans ?_
      · intro a ha
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        rw [Spec.length_encNat]
        refine (size_le_self _).trans ?_
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_range]
        exact hN
      · simp only [R, List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ hN
    rw [length_encPair]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    nlinarith

theorem schedulability_mem_NP : {I | IsYes I} ∈ NP Spec.enc :=
  mem_NP_of_check decWit check_polyTime (fun I w h => isYes_of_check I w h)
    (fun I hI => check_of_isYes I hI)

end Proof
