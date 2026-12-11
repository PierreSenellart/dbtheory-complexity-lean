import Problem
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax

/-!
# DiversityComputation[δ_W] for 5-tuples under the Hamming distance, on finite structures

The concrete problem of `Problem.lean` (a finite set `S` of 5-tuples of data values and a
threshold `th`; is `δ_W(S) ≥ th` for the Hamming distance?) as a decision problem on finite
structures of a relational vocabulary `Spec.L`, with a faithful, size-honest encoding of the
concrete instances and a computable decoding of the well-formed structures.

A structure has:

* *tuple elements* (`tup`), one per tuple of `S`;
* *value elements*, one per data value occurring in `S`; `val i (t, v)` states that the
  `i`-th component of the tuple element `t` is the value element `v` (`i : Fin 5`);
* a *marked set* (`thr`) whose cardinality is the threshold, capped at `5 · |S|`;
* *padding elements*, in no relation: one per bit of each component of each tuple and one
  per bit of the threshold, so that the universe has the cardinality of the binary size of
  the instance.

Two tuple elements are at Hamming distance `k` when they share the value element at exactly
`5 - k` positions, and `δ_W` is computed on the set of tuple elements by the recursion of
Equation (1) of the paper.

See `Spec.NOTES.md` for the choices made in the encoding.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relation symbols: tuple elements, the five component relations, and the marked
set carrying the threshold. -/
inductive Rel : ℕ → Type where
  /-- `tup t`: `t` is a tuple element. -/
  | tup : Rel 1
  /-- `val i (t, v)`: the `i`-th component of the tuple element `t` is the value `v`. -/
  | val (i : Fin 5) : Rel 2
  /-- `thr x`: `x` belongs to the marked set whose cardinality is the threshold. -/
  | thr : Rel 1
  deriving DecidableEq

/-- The relational vocabulary of sets of 5-tuples with a threshold. -/
protected def L : Language := ⟨fun _ => Empty, Rel⟩

instance : Spec.L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `tup`. -/
abbrev tupR : Spec.L.Relations 1 := Rel.tup

/-- The symbol `val i`. -/
abbrev valR (i : Fin 5) : Spec.L.Relations 2 := Rel.val i

/-- The symbol `thr`. -/
abbrev thrR : Spec.L.Relations 1 := Rel.thr

/-! ### The Weitzman diversity of a finite set, for an arbitrary distance function -/

section Weitzman

variable {α : Type*} [DecidableEq α]

/-- `d(a, T) = min_{b ∈ T} d(a, b)`, with the value `0` on the empty set as a convention. -/
def distTo (d : α → α → ℕ) (a : α) (T : Finset α) : ℕ :=
  if h : T.Nonempty then T.inf' h (d a) else 0

/-- The Weitzman diversity of a finite set `T` for the distance function `d`, by the
recursion of Equation (1): `δ_W(T) = max_{a ∈ T} (δ_W(T ∖ {a}) + d(a, T ∖ {a}))`, and
`0` on sets with at most one element. -/
def weitzmanOn (d : α → α → ℕ) (T : Finset α) : ℕ :=
  if T.card ≤ 1 then 0
  else T.attach.sup fun a => weitzmanOn d (T.erase a.1) + distTo d a.1 (T.erase a.1)
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem a.2

end Weitzman

/-! ### The problem on finite structures -/

section Semantics

variable {A : Type} [Spec.L.Structure A]

/-- The tuple elements `t` and `u` share a value element at position `i`. -/
def Agree (i : Fin 5) (t u : A) : Prop :=
  ∃ v, RelMap (valR i) ![t, v] ∧ RelMap (valR i) ![u, v]

open Classical in
/-- The Hamming distance between two tuple elements: the number of positions at which
they do not share a value element. -/
noncomputable def ham (t u : A) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => ¬ Agree i t u).card

variable (A) in
open Classical in
/-- The yes-instances: the set `T` of tuple elements is non-empty, and the Weitzman
diversity of `T` for the Hamming distance `ham` is at least the cardinality of the marked
set `M`. -/
def Holds : Prop :=
  ∃ T M : Finset A, (∀ x, x ∈ T ↔ RelMap tupR ![x]) ∧ (∀ x, x ∈ M ↔ RelMap thrR ![x]) ∧
    T.Nonempty ∧ M.card ≤ weitzmanOn ham T

end Semantics

section WeitzmanLemmas
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem weitzmanOn_eq (d : α → α → ℕ) (T : Finset α) :
    weitzmanOn d T = if T.card ≤ 1 then 0
      else T.sup fun a => weitzmanOn d (T.erase a) + distTo d a (T.erase a) := by
  rw [weitzmanOn]
  split_ifs
  · rfl
  · exact Finset.sup_attach T (fun a => weitzmanOn d (T.erase a) + distTo d a (T.erase a))

theorem image_erase_of_injOn (e : α → β) (T : Finset α) (hinj : Set.InjOn e T) {a : α}
    (ha : a ∈ T) : (T.image e).erase (e a) = (T.erase a).image e := by
  ext b
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, c, hc, rfl⟩
    exact ⟨c, ⟨fun h => hne (h ▸ rfl), hc⟩, rfl⟩
  · rintro ⟨c, ⟨hca, hc⟩, rfl⟩
    exact ⟨fun h => hca (hinj hc ha h), c, hc, rfl⟩

omit [DecidableEq α] in
theorem distTo_image (d : α → α → ℕ) (d' : β → β → ℕ) (e : α → β) (a : α) (T : Finset α)
    (hd : ∀ b ∈ T, d' (e a) (e b) = d a b) :
    distTo d' (e a) (T.image e) = distTo d a T := by
  unfold distTo
  split_ifs with h1 h2 h2
  · rw [Finset.inf'_image]
    exact Finset.inf'_congr _ rfl fun b hb => hd b hb
  · exact absurd (Finset.image_nonempty.mp h1) h2
  · exact absurd (h2.image e) h1
  · rfl

theorem weitzmanOn_image (d : α → α → ℕ) (d' : β → β → ℕ) (e : α → β) :
    ∀ (T : Finset α), Set.InjOn e T → (∀ a ∈ T, ∀ b ∈ T, d' (e a) (e b) = d a b) →
      weitzmanOn d' (T.image e) = weitzmanOn d T := by
  intro T
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  intro hinj hd
  have hcard : (T.image e).card = T.card := Finset.card_image_of_injOn hinj
  rw [weitzmanOn_eq, weitzmanOn_eq, hcard]
  split_ifs with h1
  · rfl
  · rw [Finset.sup_image]
    refine Finset.sup_congr rfl fun a ha => ?_
    simp only [Function.comp_apply]
    rw [image_erase_of_injOn e T hinj ha]
    have hsub : (T.erase a : Set α) ⊆ T := fun x hx => Finset.mem_of_mem_erase hx
    congr 1
    · exact ih _ (h ▸ Finset.card_erase_lt_of_mem ha) _ rfl (hinj.mono hsub)
        fun x hx y hy => hd x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    · exact distTo_image d d' e a _ fun b hb => hd a ha b (Finset.mem_of_mem_erase hb)

theorem weitzmanOn_le (d : α → α → ℕ) (k : ℕ) (hk : ∀ a b, d a b ≤ k) :
    ∀ T : Finset α, weitzmanOn d T ≤ k * (T.card - 1) := by
  intro T
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rw [weitzmanOn_eq]
  split_ifs with h1
  · exact Nat.zero_le _
  · refine Finset.sup_le fun a ha => ?_
    have hlt : (T.erase a).card < n := h ▸ Finset.card_erase_lt_of_mem ha
    have h2 := ih _ hlt (T.erase a) rfl
    have h3 : distTo d a (T.erase a) ≤ k := by
      unfold distTo
      split_ifs with hne
      · obtain ⟨b, hb⟩ := hne
        exact (Finset.inf'_le _ hb).trans (hk a b)
      · exact Nat.zero_le _
    rw [Finset.card_erase_of_mem ha, h] at h2
    have : k * (n - 1 - 1) + k = k * (n - 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

end WeitzmanLemmas

theorem weitzman_eq (S : Finset Problem.Tuple) :
    Problem.weitzman S = weitzmanOn Problem.dist S := by
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rw [Problem.weitzman, weitzmanOn]
  split_ifs
  · rfl
  · congr 1
    funext a
    rw [ih _ (h ▸ Finset.card_erase_lt_of_mem a.2) _ rfl]
    rfl

section Invariance
variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

theorem rel1_equiv (e : A ≃[Spec.L] B) (R : Spec.L.Relations 1) (x : A) :
    RelMap R ![e x] ↔ RelMap R ![x] := by
  have := e.map_rel R ![x]
  convert this using 2
  ext i; fin_cases i; rfl

theorem rel2_equiv (e : A ≃[Spec.L] B) (R : Spec.L.Relations 2) (x y : A) :
    RelMap R ![e x, e y] ↔ RelMap R ![x, y] := by
  have := e.map_rel R ![x, y]
  convert this using 2
  ext i; fin_cases i <;> rfl

theorem agree_equiv (e : A ≃[Spec.L] B) (i : Fin 5) (t u : A) :
    Agree i (e t) (e u) ↔ Agree i t u := by
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨e.symm v, ?_, ?_⟩
    · rw [← rel2_equiv e]; simpa using h1
    · rw [← rel2_equiv e]; simpa using h2
  · rintro ⟨v, h1, h2⟩
    exact ⟨e v, (rel2_equiv e _ _ _).mpr h1, (rel2_equiv e _ _ _).mpr h2⟩

theorem ham_equiv (e : A ≃[Spec.L] B) (t u : A) : ham (e t) (e u) = ham t u := by
  simp only [ham]
  congr 1
  ext i
  simp only [Finset.mem_filter, agree_equiv]

theorem holds_of_equiv (e : A ≃[Spec.L] B) : Holds A → Holds B := by
  classical
  rintro ⟨T, M, hT, hM, hne, hle⟩
  refine ⟨T.image e, M.image e, fun x => ?_, fun x => ?_, hne.image e, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (rel1_equiv e _ _).mpr ((hT y).mp hy)
    · intro hx
      exact ⟨e.symm x, (hT _).mpr ((rel1_equiv e _ _).mp (by simpa using hx)), by simp⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (rel1_equiv e _ _).mpr ((hM y).mp hy)
    · intro hx
      exact ⟨e.symm x, (hM _).mpr ((rel1_equiv e _ _).mp (by simpa using hx)), by simp⟩
  · rw [Finset.card_image_of_injective _ e.injective]
    convert hle using 1
    convert weitzmanOn_image ham ham e T e.injective.injOn fun a _ b _ => ham_equiv e a b

end Invariance

open Classical in
theorem holds_iff {A : Type} [Spec.L.Structure A] (T M : Finset A)
    (hT : ∀ x, x ∈ T ↔ RelMap tupR ![x]) (hM : ∀ x, x ∈ M ↔ RelMap thrR ![x]) :
    Holds A ↔ T.Nonempty ∧ M.card ≤ weitzmanOn ham T := by
  constructor
  · rintro ⟨T', M', hT', hM', hne, hle⟩
    have e1 : T' = T := Finset.ext fun x => (hT' x).trans (hT x).symm
    have e2 : M' = M := Finset.ext fun x => (hM' x).trans (hM x).symm
    subst e1 e2
    exact ⟨hne, by convert hle⟩
  · rintro ⟨hne, hle⟩
    exact ⟨T, M, hT, hM, hne, by convert hle⟩

/-- The problem on finite structures. -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-! ### Well-formedness -/

/-- The well-formedness sentence: every tuple element has exactly one value element at
each of the five positions, and two distinct tuple elements differ at some position (the
tuples form a set). -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (⋀ i : Fin 5, ∀ t, tupR(t) → ∃ v, (valR i)(t, v)) ∧
    (⋀ i : Fin 5, ∀ t v w, (valR i)(t, v) ∧ (valR i)(t, w) → v ≐ w) ∧
    (∀ t u, tupR(t) ∧ tupR(u) ∧ (⋀ i : Fin 5, ∃ v, (valR i)(t, v) ∧ (valR i)(u, v)) → t ≐ u)

/-- The structures satisfying the well-formedness sentence. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

section
variable (A : Type) [Spec.L.Structure A]

/-- The meaning of `wfSentence`, as a Lean proposition. -/
def WF : Prop :=
  (∀ i : Fin 5, ∀ t : A, RelMap tupR ![t] → ∃ v, RelMap (valR i) ![t, v]) ∧
  (∀ i : Fin 5, ∀ t v w : A, RelMap (valR i) ![t, v] → RelMap (valR i) ![t, w] → v = w) ∧
  (∀ t u : A, RelMap tupR ![t] → RelMap tupR ![u] → (∀ i, Agree i t u) → t = u)

theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Formula.realize_iInf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i t ht => ?_, fun i t v w hv hw => ?_, fun t u ht hu hag => ?_⟩
    · obtain ⟨v, hv⟩ := h1 i ![t] ht
      exact ⟨v 0, hv⟩
    · exact h2 i ![t, v, w] ⟨hv, hw⟩
    · refine h3 ![t, u] ⟨ht, hu, fun i => ?_⟩
      obtain ⟨v, hv1, hv2⟩ := hag i
      exact ⟨fun _ => v, hv1, hv2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i x hx => ?_, fun i x ⟨hv, hw⟩ => h2 i _ _ _ hv hw, fun x ⟨ht, hu, hag⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := h1 i _ hx
      exact ⟨fun _ => v, hv⟩
    · refine h3 _ _ ht hu fun i => ?_
      obtain ⟨v, hv1, hv2⟩ := hag i
      exact ⟨v 0, hv1, hv2⟩
end

/-! ### The encoding -/

/-- The data values occurring in the tuples of an instance. -/
def vals (I : Problem.Instance) : Finset ℕ := I.S.biUnion fun t => Finset.univ.image t

/-- The threshold capped at `5 · |S|`. -/
def cap (I : Problem.Instance) : ℕ := min I.th (5 * I.S.card)

/-- The total binary length of the components of the tuples. -/
def bitsS (I : Problem.Instance) : ℕ := ∑ t ∈ I.S, ∑ i : Fin 5, Problem.bitLength (t i)

/-- The padding elements of the components: one per bit of each component of each tuple. -/
abbrev CompBits (I : Problem.Instance) : Type :=
  Σ c : {t // t ∈ I.S} × Fin 5, Fin (Problem.bitLength (c.1.1 c.2))

/-- The universe of the encoded structure: the tuples of `S`, the data values occurring in
them, one padding element per bit of each component, the `cap I` marked elements, and one
padding element per bit of the threshold. -/
abbrev EncUniv (I : Problem.Instance) : Type :=
  {t // t ∈ I.S} ⊕
    ({v // v ∈ vals I} ⊕ (CompBits I ⊕ (Fin (cap I) ⊕ Fin (Problem.bitLength I.th))))

set_option synthInstance.maxSize 1000 in
instance (I : Problem.Instance) : DecidableEq (EncUniv I) := by
  unfold EncUniv; infer_instance

set_option synthInstance.maxSize 1000 in
instance (I : Problem.Instance) : Fintype (EncUniv I) := by
  unfold EncUniv; infer_instance

/-- The encoder: `tup` holds of the tuple elements, `val i (t, v)` holds when `v` is the
value element of the `i`-th component of the tuple `t`, and `thr` holds of the `cap I`
marked elements. The padding elements are in no relation. -/
def encRel (I : Problem.Instance) : ∀ {n : ℕ}, Spec.L.Relations n → (Fin n → EncUniv I) → Bool
  | _, .tup, x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .val i, x => match x 0, x 1 with
    | .inl t, .inr (.inl v) => decide (t.1 i = v.1)
    | _, _ => false
  | _, .thr, x => match x 0 with
    | .inr (.inr (.inr (.inl _))) => true
    | _ => false

theorem card_univ (I : Problem.Instance) :
    Nat.card (EncUniv I) =
      I.S.card + (vals I).card + bitsS I + cap I + Problem.bitLength I.th := by
  rw [Nat.card_eq_fintype_card]
  unfold EncUniv
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma,
    Fintype.card_fin, Fintype.sum_prod_type, bitsS]
  rw [Finset.sum_coe_sort I.S (fun t => ∑ i : Fin 5, Problem.bitLength (t i))]
  ring

theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n := le_max_left _ _

theorem five_card_le_bitsS (I : Problem.Instance) : 5 * I.S.card ≤ bitsS I := by
  have : ∑ t ∈ I.S, 5 ≤ bitsS I := Finset.sum_le_sum fun t _ => by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one_le_bitLength (t i)
  simpa [mul_comm] using this

theorem card_vals_le (I : Problem.Instance) : (vals I).card ≤ 5 * I.S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  have : ∑ t ∈ I.S, (Finset.univ.image t).card ≤ ∑ t ∈ I.S, 5 :=
    Finset.sum_le_sum fun t _ => (Finset.card_image_le).trans (by simp)
  simpa [mul_comm] using this

theorem size_eq (I : Problem.Instance) : Problem.size I = bitsS I + Problem.bitLength I.th := rfl

/-- The encoding of concrete instances, with size `Problem.size`. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun I => (inferInstance : DecidableEq (EncUniv I))
  fintype := fun I => (inferInstance : Fintype (EncUniv I))
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 4) fun I => by
    rw [card_univ, size_eq]
    have h1 := five_card_le_bitsS I
    have h2 := card_vals_le I
    have h3 : cap I ≤ 5 * I.S.card := min_le_right _ _
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ, size_eq]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl
section Encoded
variable {I : Problem.Instance}

/-- The encoded structure on `EncUniv I`. -/
instance encStr (I : Problem.Instance) : Spec.L.Structure (EncUniv I) := encoding.str I

/-- The tuple element of a tuple of `S`. -/
def tupE (a : {t // t ∈ I.S}) : EncUniv I := Sum.inl a

/-- The value element of a data value. -/
def valE (v : {v // v ∈ vals I}) : EncUniv I := Sum.inr (Sum.inl v)

/-- The marked elements. -/
def thrE (k : Fin (cap I)) : EncUniv I := Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))

theorem mem_vals (a : {t // t ∈ I.S}) (i : Fin 5) : a.1 i ∈ vals I :=
  Finset.mem_biUnion.mpr ⟨a.1, a.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

theorem enc_tup (x : EncUniv I) : RelMap tupR ![x] ↔ ∃ a, x = tupE a := by
  change encRel I tupR ![x] = true ↔ _
  rcases x with a | v | b | k | k <;> simp [encRel, tupE]

theorem enc_thr (x : EncUniv I) : RelMap thrR ![x] ↔ ∃ k, x = thrE k := by
  change encRel I thrR ![x] = true ↔ _
  rcases x with a | v | b | k | k <;> simp [encRel, thrE]

theorem enc_val (i : Fin 5) (x y : EncUniv I) :
    RelMap (valR i) ![x, y] ↔ ∃ a, x = tupE a ∧ y = valE ⟨a.1 i, mem_vals a i⟩ := by
  change encRel I (valR i) ![x, y] = true ↔ _
  rcases x with a | v | b | k | k <;> rcases y with a' | v | b' | k' | k' <;>
    simp [encRel, tupE, valE]
  rw [Subtype.ext_iff]
  exact eq_comm

theorem enc_agree (i : Fin 5) (a b : {t // t ∈ I.S}) :
    Agree i (tupE a) (tupE b) ↔ a.1 i = b.1 i := by
  simp only [Agree, enc_val]
  constructor
  · rintro ⟨v, ⟨a', ha, rfl⟩, ⟨b', hb, hv⟩⟩
    cases Sum.inl.inj ha
    cases Sum.inl.inj hb
    simpa [valE] using hv
  · intro h
    exact ⟨valE ⟨a.1 i, mem_vals a i⟩, ⟨a, rfl, rfl⟩, ⟨b, rfl, by simp [valE, h]⟩⟩

theorem enc_ham (a b : {t // t ∈ I.S}) : ham (tupE a) (tupE b) = Problem.dist a.1 b.1 := by
  simp only [ham, Problem.dist, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, enc_agree]

theorem enc_wf : WF (EncUniv I) := by
  refine ⟨fun i t ht => ?_, fun i t v w hv hw => ?_, fun t u ht hu hag => ?_⟩
  · obtain ⟨a, rfl⟩ := (enc_tup t).mp ht
    exact ⟨_, (enc_val i _ _).mpr ⟨a, rfl, rfl⟩⟩
  · obtain ⟨a, rfl, rfl⟩ := (enc_val i _ _).mp hv
    obtain ⟨a', ha, rfl⟩ := (enc_val i _ _).mp hw
    cases Sum.inl.inj ha
    rfl
  · obtain ⟨a, rfl⟩ := (enc_tup t).mp ht
    obtain ⟨b, rfl⟩ := (enc_tup u).mp hu
    have : a = b := Subtype.ext (funext fun i => (enc_agree i a b).mp (hag i))
    rw [this]

theorem weitzman_lt (S : Finset Problem.Tuple) (h : S.Nonempty) :
    Problem.weitzman S < 5 * S.card := by
  rw [weitzman_eq]
  have := weitzmanOn_le Problem.dist 5 (fun a b => by
    show hammingDist a b ≤ 5
    simpa using (hammingDist_le_card_fintype : hammingDist a b ≤ Fintype.card (Fin 5))) S
  have := h.card_pos
  have : 5 * (S.card - 1) < 5 * S.card := by omega
  omega

theorem enc_holds : Holds (EncUniv I) ↔ Problem.IsYes I := by
  rw [holds_iff (Finset.univ.image tupE) (Finset.univ.image thrE)
    (fun x => by simp [enc_tup, eq_comm]) (fun x => by simp [enc_thr, eq_comm])]
  have hinjT : Function.Injective (tupE (I := I)) := fun a b h => Sum.inl.inj h
  have hinjM : Function.Injective (thrE (I := I)) := fun a b h => by
    simpa [thrE] using h
  rw [Finset.card_image_of_injective _ hinjM, Finset.card_univ, Fintype.card_fin]
  have hW : weitzmanOn ham (Finset.univ.image (tupE (I := I))) = Problem.weitzman I.S := by
    rw [weitzmanOn_image (fun a b : {t // t ∈ I.S} => Problem.dist a.1 b.1) ham tupE
      Finset.univ hinjT.injOn (fun a _ b _ => enc_ham a b)]
    have hS : (Finset.univ : Finset {t // t ∈ I.S}).image Subtype.val = I.S := by
      rw [Finset.univ_eq_attach, Finset.attach_image_val]
    rw [weitzman_eq, ← hS,
      weitzmanOn_image (fun a b : {t // t ∈ I.S} => Problem.dist a.1 b.1) Problem.dist
      Subtype.val Finset.univ Subtype.val_injective.injOn (fun a _ b _ => rfl)]
    congr!
  rw [Finset.image_nonempty, Finset.univ_nonempty_iff, Problem.IsYes, cap]
  constructor
  · rintro ⟨⟨a⟩, h⟩
    have hne : I.S.Nonempty := ⟨a.1, a.2⟩
    refine ⟨hne, ?_⟩
    have h' : min I.th (5 * I.S.card) ≤ Problem.weitzman I.S := by
      rw [← hW]; convert h
    have := weitzman_lt I.S hne
    omega
  · rintro ⟨⟨t, ht⟩, h⟩
    refine ⟨⟨⟨t, ht⟩⟩, ?_⟩
    have h' :
        min I.th (5 * I.S.card) ≤ weitzmanOn ham (Finset.univ.image (tupE (I := I))) := by
      rw [hW]; exact (min_le_left _ _).trans h
    convert h'

end Encoded

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun _ =>
  ⟨fun h => ⟨(realize_wfSentence _).mpr enc_wf, enc_holds.mpr h⟩, fun h => enc_holds.mp h.2⟩

/-! ### The decoding -/

section Decoder

variable (P : FinPresentation Spec.L)

/-- The `i`-th component of the tuple element `t` of a presented structure, read as a
natural number: the index of the first value element `v` with `val i (t, v)` (`0` if
there is none). -/
def compOf (t : Fin P.card) (i : Fin 5) : ℕ :=
  match (List.finRange P.card).find? (fun v => P.relBool (valR i) ![t, v]) with
  | some v => v.1
  | none => 0

/-- The tuple elements of a presented structure. -/
def tuplesOf : Finset (Fin P.card) := Finset.univ.filter fun t => P.relBool tupR ![t]

/-- The marked elements of a presented structure. -/
def marksOf : Finset (Fin P.card) := Finset.univ.filter fun x => P.relBool thrR ![x]

/-- The concrete instance read off a presented structure: the tuples of components of its
tuple elements, and the number of its marked elements as the threshold. -/
def decodeInstance : Problem.Instance :=
  ⟨(tuplesOf P).image (compOf P), (marksOf P).card⟩

/-- The well-formedness condition `WF`, on the relation tables of a presented
structure. -/
def WFCheck : Prop :=
  (∀ i : Fin 5, ∀ t : Fin P.card, P.relBool tupR ![t] = true →
    ∃ v, P.relBool (valR i) ![t, v] = true) ∧
  (∀ i : Fin 5, ∀ t v w : Fin P.card, P.relBool (valR i) ![t, v] = true →
    P.relBool (valR i) ![t, w] = true → v = w) ∧
  (∀ t u : Fin P.card, P.relBool tupR ![t] = true → P.relBool tupR ![u] = true →
    (∀ i : Fin 5, ∃ v,
      P.relBool (valR i) ![t, v] = true ∧ P.relBool (valR i) ![u, v] = true) → t = u)

instance : Decidable (WFCheck P) := by unfold WFCheck; infer_instance

theorem wfCheck_iff : WFCheck P ↔ WF (Fin P.card) := Iff.rfl

/-- The decoder: `none` on the structures that are not well-formed. -/
def decode : Option Problem.Instance := if WFCheck P then some (decodeInstance P) else none

variable {P}

theorem compOf_spec (hwf : WF (Fin P.card)) {t : Fin P.card} (ht : RelMap tupR ![t])
    (i : Fin 5) (v : Fin P.card) : RelMap (valR i) ![t, v] ↔ compOf P t i = v.1 := by
  obtain ⟨w, hw⟩ := hwf.1 i t ht
  unfold compOf
  cases h : (List.finRange P.card).find? (fun v => P.relBool (valR i) ![t, v]) with
  | none => exact absurd hw (List.find?_eq_none.mp h w (List.mem_finRange w))
  | some u =>
    have hu : RelMap (valR i) ![t, u] :=
      List.find?_some (p := fun v => P.relBool (valR i) ![t, v]) h
    simp only
    constructor
    · intro hv; rw [hwf.2.1 i t u v hu hv]
    · intro huv; rwa [← Fin.ext huv]

theorem agree_iff_compOf (hwf : WF (Fin P.card)) {t u : Fin P.card} (ht : RelMap tupR ![t])
    (hu : RelMap tupR ![u]) (i : Fin 5) : Agree i t u ↔ compOf P t i = compOf P u i := by
  constructor
  · rintro ⟨v, h1, h2⟩
    rw [(compOf_spec hwf ht i v).mp h1, (compOf_spec hwf hu i v).mp h2]
  · intro h
    obtain ⟨w, hw⟩ := hwf.1 i t ht
    have h1 := (compOf_spec hwf ht i w).mp hw
    exact ⟨w, hw, (compOf_spec hwf hu i w).mpr (h ▸ h1)⟩

theorem mem_tuplesOf (x : Fin P.card) : x ∈ tuplesOf P ↔ RelMap tupR ![x] := by
  simp [tuplesOf]

theorem mem_marksOf (x : Fin P.card) : x ∈ marksOf P ↔ RelMap thrR ![x] := by
  simp [marksOf]

theorem decodeInstance_isYes (hwf : WF (Fin P.card)) :
    Problem.IsYes (decodeInstance P) ↔ problem (Fin P.card) := by
  change _ ↔ Holds (Fin P.card)
  rw [holds_iff (tuplesOf P) (marksOf P) mem_tuplesOf mem_marksOf]
  have hinj : Set.InjOn (compOf P) (tuplesOf P) := fun t ht u hu h =>
    hwf.2.2 t u ((mem_tuplesOf t).mp ht) ((mem_tuplesOf u).mp hu) fun i =>
      (agree_iff_compOf hwf ((mem_tuplesOf t).mp ht) ((mem_tuplesOf u).mp hu) i).mpr
        (congrFun h i)
  have hd : ∀ t ∈ tuplesOf P, ∀ u ∈ tuplesOf P,
      Problem.dist (compOf P t) (compOf P u) = ham t u := fun t ht u hu => by
    simp only [Problem.dist, hammingDist, ham]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      agree_iff_compOf hwf ((mem_tuplesOf t).mp ht) ((mem_tuplesOf u).mp hu)]
  have hW :
      Problem.weitzman ((tuplesOf P).image (compOf P)) = weitzmanOn ham (tuplesOf P) := by
    rw [weitzman_eq, weitzmanOn_image ham Problem.dist (compOf P) _ hinj hd]
  simp only [Problem.IsYes, decodeInstance, hW, Finset.image_nonempty]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by convert h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by convert h2⟩

theorem decode_sound (I : Problem.Instance) (h : I ∈ decode P) :
    Problem.IsYes I ↔ problem (Fin P.card) := by
  unfold decode at h
  split_ifs at h with hc
  · cases Option.some.inj h
    exact decodeInstance_isYes ((wfCheck_iff P).mp hc)
  · exact absurd h (by simp)

theorem decode_total (_ : 0 < P.card) (hW : wellFormed (Fin P.card)) : (decode P).isSome := by
  have hc : WFCheck P := (wfCheck_iff P).mpr ((realize_wfSentence _).mp hW)
  simp [decode, hc]

end Decoder

/-- The decoding of well-formed structures into concrete instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun _ I h => decode_sound I h
  total := fun _ h hW => decode_total h hW

end Spec

/-- Theorem 3.2, decision variant: deciding whether `δ_W(S) ≥ th`, for a set `S` of 5-tuples
under the Hamming distance, is NP-hard (on the well-formed structures). -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
