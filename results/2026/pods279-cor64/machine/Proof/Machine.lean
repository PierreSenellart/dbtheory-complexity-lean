import Spec
import Proof.Tokens

/-!
# Token machines

Finite-state machines that read the encoding of an instance and produce its token word.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open Turing.MultiTapeTM

namespace PGQ

/-! ### Running a machine with token outputs -/

section Run

variable {σ τ : Type*}

/-- Run a step function over a word, collecting the outputs. -/
def runF (f : σ → Bool → σ × List τ) : σ → List Bool → σ × List τ
  | s, [] => (s, [])
  | s, b :: w => ((runF f (f s b).1 w).1, (f s b).2 ++ (runF f (f s b).1 w).2)

theorem runF_append (f : σ → Bool → σ × List τ) (s : σ) (w₁ w₂ : List Bool) :
    runF f s (w₁ ++ w₂) = ((runF f (runF f s w₁).1 w₂).1,
      (runF f s w₁).2 ++ (runF f (runF f s w₁).1 w₂).2) := by
  induction w₁ generalizing s with
  | nil => simp [runF]
  | cons b w ih => simp [runF, ih]

/-- A level of framing: in state `false` a marker is expected, in state `true` a data bit, which
is passed to the level below. A `false` marker ends the frame. -/
def upOf (down : σ → Bool → σ × List τ) (endA : σ → σ × List τ) :
    Bool × σ → Bool → (Bool × σ) × List τ
  | (true, t), b => ((false, (down t b).1), (down t b).2)
  | (false, t), true => ((true, t), [])
  | (false, t), false => ((false, (endA t).1), (endA t).2)

theorem runF_upOf_frame (down : σ → Bool → σ × List τ) (endA : σ → σ × List τ) (t : σ)
    (w : List Bool) :
    runF (upOf down endA) (false, t) (frame w) =
      ((false, (endA (runF down t w).1).1), (runF down t w).2 ++ (endA (runF down t w).1).2) := by
  induction w generalizing t with
  | nil => simp [runF, upOf]
  | cons b w ih =>
    rw [frame_cons]
    simp only [runF, upOf, List.nil_append]
    rw [ih]
    simp

theorem runF_upOf_frame_append (down : σ → Bool → σ × List τ) (endA : σ → σ × List τ) (t : σ)
    (w rest : List Bool) :
    runF (upOf down endA) (false, t) (frame w ++ rest) =
      ((runF (upOf down endA) (false, (endA (runF down t w).1).1) rest).1,
        (runF down t w).2 ++ (endA (runF down t w).1).2 ++
          (runF (upOf down endA) (false, (endA (runF down t w).1).1) rest).2) := by
  rw [runF_append, runF_upOf_frame]

/-- The outputs of `upOf` steps have at most one token when those of the parts do. -/
theorem upOf_length_le (down : σ → Bool → σ × List τ) (endA : σ → σ × List τ)
    (hd : ∀ t b, (down t b).2.length ≤ 1) (he : ∀ t, (endA t).2.length ≤ 1) :
    ∀ s b, ((upOf down endA) s b).2.length ≤ 1
  | (true, t), b => hd t b
  | (false, t), true => by simp [upOf]
  | (false, t), false => he t

end Run

/-! ### The database machine -/

variable (S : List ℕ) (n : ℕ)

/-- The bound on tags. -/
def bound : ℕ := S.length + S.sum + n + 1

theorem length_lt_bound : S.length < bound S n := by unfold bound; omega
theorem n_lt_bound : n < bound S n := by unfold bound; omega
theorem getD_lt_bound (r : ℕ) : S.getD r 0 < bound S n := by
  unfold bound
  by_cases h : r < S.length
  · rw [List.getD_eq_getElem _ _ h]
    have := List.le_sum_of_mem (List.getElem_mem h)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]; omega

variable {S n}

/-- Saturating increment. -/
def sat {K : ℕ} (x : Fin (K + 1)) : Fin (K + 1) := ⟨min (x.1 + 1) K, by omega⟩

/-- The tag of a database occurrence. -/
def capTag {K : ℕ} (r j : ℕ) : Tag K := if h : r < K ∧ j < K then .db ⟨r, h.1⟩ ⟨j, h.2⟩ else .other

/-- The tag of a candidate occurrence. -/
def candTag {K : ℕ} (j : ℕ) : Tag K := if h : j < K then .cand ⟨j, h⟩ else .other

theorem capTag_min {K : ℕ} (r j : ℕ) : capTag (K := K) (min r K) (min j K) = capTag r j := by
  unfold capTag
  by_cases h : r < K ∧ j < K
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos h]
    congr 2 <;> simp <;> omega
  · rw [dif_neg (by omega), dif_neg h]

theorem candTag_min {K : ℕ} (j : ℕ) : candTag (K := K) (min j K) = candTag j := by
  unfold candTag
  by_cases h : j < K
  · rw [dif_pos (by omega), dif_pos h]; congr 2; simp; omega
  · rw [dif_neg (by omega), dif_neg h]

/-- The occurrences of a tuple, from column `j`. -/
def tupItems {K : ℕ} (r : ℕ) : ℕ → List ℕ → List (Item K)
  | _, [] => []
  | j, x :: xs => .num (capTag r j) x :: tupItems r (j + 1) xs

/-- The occurrences of a relation. -/
def relItems {K : ℕ} (r : ℕ) (R : Finset (List ℕ)) : List (Item K) :=
  (Spec.relList R).flatMap (tupItems r 0)

/-- The occurrences of a database, from relation `r`. -/
def dbItems {K : ℕ} : ℕ → List (Finset (List ℕ)) → List (Item K)
  | _, [] => []
  | r, R :: D => relItems r R ++ dbItems (r + 1) D

/-- The occurrences of the candidate tuple, from column `j`. -/
def candItems {K : ℕ} : ℕ → List ℕ → List (Item K)
  | _, [] => []
  | j, x :: xs => .num (candTag j) x :: candItems (j + 1) xs

/-- The state of the database machine below the relation level: relation, column, and whether
every tuple seen so far has the arity of its relation. -/
abbrev Ctx (K : ℕ) := Fin (K + 1) × Fin (K + 1) × Bool

variable (S) in
/-- The check at the end of a tuple. -/
def chk {K : ℕ} (r j : Fin (K + 1)) : Bool := decide (r.1 < S.length ∧ j.1 = S.getD r.1 0)

def down5 {K : ℕ} : Ctx K → Bool → Ctx K × List (Tok K) := fun c b => (c, [.bit b])

def endNum {K : ℕ} : Ctx K → Ctx K × List (Tok K) := fun c => ((c.1, sat c.2.1, c.2.2), [.ne (capTag c.1.1 c.2.1.1)])

def up4 {K : ℕ} := upOf (down5 (K := K)) endNum

variable (S) in
def endTup {K : ℕ} : Bool × Ctx K → (Bool × Ctx K) × List (Tok K) :=
  fun s => ((s.1, (s.2.1, 0, s.2.2.2 && chk S s.2.1 s.2.2.1)), [])

variable (S) in
def up3 {K : ℕ} := upOf (up4 (K := K)) (endTup S)

def endRel {K : ℕ} : Bool × (Bool × Ctx K) → (Bool × (Bool × Ctx K)) × List (Tok K) :=
  fun s => ((s.1, (s.2.1, (sat s.2.2.1, s.2.2.2))), [])

variable (S) in
/-- The step function of the database machine. -/
def up2 {K : ℕ} := upOf (up3 S (K := K)) endRel

/-- Iterated saturating increments. -/
theorem sat_val {K : ℕ} (x : Fin (K + 1)) : (sat x).1 = min (x.1 + 1) K := rfl

theorem runF_down5 {K : ℕ} (c : Ctx K) (w : List Bool) :
    runF down5 c w = (c, w.map Tok.bit) := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih => simp [runF, down5, ih]

/-- A number occurrence. -/
theorem runF_up4_num {K : ℕ} (c : Ctx K) (x : ℕ) (rest : List Bool) :
    runF up4 (false, c) (frame (encNat x) ++ rest) =
      ((runF up4 (false, (c.1, sat c.2.1, c.2.2)) rest).1,
        (Item.num (capTag c.1.1 c.2.1.1) x).block ++
          (runF up4 (false, (c.1, sat c.2.1, c.2.2)) rest).2) := by
  rw [up4, runF_upOf_frame_append, runF_down5]
  simp [endNum, Item.block]

/-- The occurrences of a tuple. -/
theorem runF_up4_tuple {K : ℕ} (r : Fin (K + 1)) (r₀ : ℕ) (hr : r.1 = min r₀ K) (ok : Bool) :
    ∀ (tup : List ℕ) (j : Fin (K + 1)) (j₀ : ℕ), j.1 = min j₀ K →
      runF up4 (false, (r, j, ok)) (Spec.encTuple tup) =
        ((false, (r, ⟨min (j₀ + tup.length) K, by omega⟩, ok)),
          ((tupItems r₀ j₀ tup).map Item.block).flatten)
  | [], j, j₀, hj => by
    simp only [Spec.encTuple, encList_nil, runF, tupItems, List.map_nil, List.flatten_nil,
      List.length_nil, Nat.add_zero, Prod.mk.injEq, true_and]
    exact ⟨⟨Fin.ext (by rw [hj]), trivial⟩, trivial⟩
  | x :: xs, j, j₀, hj => by
    have e : Spec.encTuple (x :: xs) = frame (encNat x) ++ Spec.encTuple xs := rfl
    rw [e, runF_up4_num]
    have ih := runF_up4_tuple r r₀ hr ok xs (sat j) (j₀ + 1) (by rw [sat_val, hj]; omega)
    simp only at ih ⊢
    rw [ih]
    simp only [tupItems, List.map_cons, List.flatten_cons, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · exact ⟨Fin.ext (by simp only [List.length_cons]; omega), trivial⟩
    · rw [hr, hj, capTag_min]

/-- The tuples of a relation. -/
theorem runF_up3_tuples {K : ℕ} (r : Fin (K + 1)) (r₀ : ℕ) (hr : r.1 = min r₀ K) :
    ∀ (tups : List (List ℕ)) (ok : Bool),
      runF (up3 S) (false, (false, (r, (0 : Fin (K + 1)), ok))) (encList Spec.encTuple tups) =
        ((false, (false, (r, 0, ok && tups.all fun tup => chk S r ⟨min tup.length K, by omega⟩))),
          ((tups.flatMap (tupItems r₀ 0)).map Item.block).flatten)
  | [], ok => by simp [runF]
  | tup :: tups, ok => by
    rw [encList_cons, up3, runF_upOf_frame_append,
      runF_up4_tuple r r₀ hr ok tup 0 0 (by simp)]
    simp only [endTup, Nat.zero_add]
    rw [← up3, runF_up3_tuples r r₀ hr tups]
    simp [List.flatMap_cons, Bool.and_assoc]

/-- The database check from relation `r₀` on. -/
def okD {K : ℕ} : ℕ → List (Finset (List ℕ)) → Bool
  | _, [] => true
  | r₀, R :: D => ((Spec.relList R).all fun tup =>
      chk S (⟨min r₀ K, by omega⟩ : Fin (K + 1)) ⟨min tup.length K, by omega⟩) && okD (K := K) (r₀ + 1) D

/-- The relations of a database. -/
theorem runF_up2_db {K : ℕ} :
    ∀ (D : List (Finset (List ℕ))) (r : Fin (K + 1)) (r₀ : ℕ), r.1 = min r₀ K → ∀ ok : Bool,
      ∃ r' : Fin (K + 1), r'.1 = min (r₀ + D.length) K ∧
      runF (up2 S) (false, (false, (false, (r, (0 : Fin (K + 1)), ok)))) (Spec.encDb D) =
        ((false, (false, (false, (r', 0, ok && okD (S := S) (K := K) r₀ D)))),
          ((dbItems r₀ D).map Item.block).flatten)
  | [], r, r₀, hr, ok => ⟨r, by simp [hr], by simp [Spec.encDb, runF, dbItems, okD]⟩
  | R :: D, r, r₀, hr, ok => by
    have e : Spec.encDb (R :: D) = frame (Spec.encRel R) ++ Spec.encDb D := rfl
    obtain ⟨r', hr', h⟩ := runF_up2_db D (sat r) (r₀ + 1) (by rw [sat_val, hr]; omega)
      (ok && (Spec.relList R).all fun tup => chk S r ⟨min tup.length K, by omega⟩)
    refine ⟨r', by rw [hr']; simp only [List.length_cons]; omega, ?_⟩
    rw [e, up2, runF_upOf_frame_append]
    have e2 : Spec.encRel R = encList Spec.encTuple (Spec.relList R) := rfl
    rw [e2, runF_up3_tuples r r₀ hr]
    simp only [endRel]
    rw [← up2, h]
    simp only [dbItems, relItems, List.map_append, List.flatten_append, okD, List.append_nil,
      Prod.mk.injEq, true_and, and_true]
    have : r = ⟨min r₀ K, by omega⟩ := Fin.ext hr
    rw [this, Bool.and_assoc]

/-- The initial state of the database machine. -/
def init2 {K : ℕ} : Bool × (Bool × (Bool × Ctx K)) := (false, (false, (false, (0, 0, true))))

variable (S) in
/-- The flag of the database machine at the end of its input. -/
def finDb {K : ℕ} (s : Bool × (Bool × (Bool × Ctx K))) : Tok K :=
  .okdb (s.2.2.2.2.2 && decide (s.2.2.2.1.1 = S.length))

theorem okD_iff (hK : S.length < K) (hK' : ∀ r, S.getD r 0 < K) :
    ∀ (D : List (Finset (List ℕ))) (r₀ : ℕ), r₀ + D.length = S.length →
      (okD (S := S) (K := K) r₀ D = true ↔
        ∀ m (hm : m < D.length), ∀ t ∈ D[m], t.length = S.getD (r₀ + m) 0)
  | [], r₀, _ => by simp [okD]
  | R :: D, r₀, h => by
    simp only [List.length_cons] at h
    rw [okD, Bool.and_eq_true, okD_iff hK hK' D (r₀ + 1) (by omega), List.all_eq_true]
    have hc : ∀ tup : List ℕ, chk S (⟨min r₀ K, by omega⟩ : Fin (K + 1))
        ⟨min tup.length K, by omega⟩ = true ↔ tup.length = S.getD r₀ 0 := by
      intro tup
      have := hK' r₀
      simp only [chk, decide_eq_true_eq]
      rw [Nat.min_eq_left (show r₀ ≤ K by omega)]
      constructor
      · rintro ⟨-, h2⟩
        rcases Nat.lt_or_ge tup.length K with h3 | h3
        · rwa [Nat.min_eq_left h3.le] at h2
        · rw [Nat.min_eq_right h3] at h2; omega
      · intro h2; refine ⟨by omega, ?_⟩; rw [h2, Nat.min_eq_left this.le]
    constructor
    · rintro ⟨h1, h2⟩ m hm t ht
      cases m with
      | zero => exact (hc t).mp (h1 t (Finset.mem_sort _ |>.mpr ht))
      | succ m =>
        have := h2 m (by simpa using hm) t (by simpa using ht)
        rw [show r₀ + 1 + m = r₀ + (m + 1) by omega] at this
        exact this
    · intro h
      refine ⟨fun t ht => (hc t).mpr ?_, fun m hm t ht => ?_⟩
      · simpa using h 0 (by simp) t ((Finset.mem_sort _).mp ht)
      · have := h (m + 1) (by simpa using hm) t (by simpa using ht)
        rw [show r₀ + (m + 1) = r₀ + 1 + m by omega] at this
        exact this

variable (S n) in
/-- Whether a database conforms to the schema, as computed by the machine. -/
def confB (D : List (Finset (List ℕ))) : Bool :=
  okD (S := S) (K := bound S n) 0 D && decide (min D.length (bound S n) = S.length)

theorem finDb_eq (D : List (Finset (List ℕ))) :
    finDb S (runF (up2 S) (init2 (K := bound S n)) (Spec.encDb D)).1 = .okdb (confB S n D) := by
  obtain ⟨r', hr', h⟩ := runF_up2_db (S := S) (K := bound S n) D 0 0 (by simp) true
  rw [init2, h]
  simp [finDb, confB, hr']

theorem runF_up2_out (D : List (Finset (List ℕ))) :
    (runF (up2 S) (init2 (K := bound S n)) (Spec.encDb D)).2 =
      ((dbItems 0 D).map Item.block).flatten := by
  obtain ⟨r', hr', h⟩ := runF_up2_db (S := S) (K := bound S n) D 0 0 (by simp) true
  rw [init2, h]

theorem confB_iff (D : List (Finset (List ℕ))) : confB S n D = true ↔ Problem.Conforms S D := by
  have hK := length_lt_bound S n
  have hK' := getD_lt_bound S n
  simp only [confB, Bool.and_eq_true, decide_eq_true_eq]
  unfold Problem.Conforms
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨h1, h2⟩
    have hl : D.length = S.length := by
      rcases Nat.lt_or_ge D.length (bound S n) with h | h
      · rwa [Nat.min_eq_left h.le] at h2
      · rw [Nat.min_eq_right h] at h2; omega
    refine ⟨hl, fun m h₁ h₂ t ht => ?_⟩
    have := (okD_iff hK hK' D 0 (by omega)).mp h1 m h₁ t ht
    rw [Nat.zero_add, List.getD_eq_getElem _ _ h₂] at this
    simpa using this
  · rintro ⟨hl, h⟩
    refine ⟨(okD_iff hK hK' D 0 (by omega)).mpr fun m hm t ht => ?_, ?_⟩
    · have := h m hm (by omega) t (by simpa using ht)
      rw [Nat.zero_add, List.getD_eq_getElem _ _ (by omega : m < S.length)]
      simpa using this
    · rw [hl, Nat.min_eq_left (by omega)]

/-! ### The candidate machine -/

def upc {K : ℕ} : Bool × Fin (K + 1) → Bool → (Bool × Fin (K + 1)) × List (Tok K) :=
  upOf (fun (j : Fin (K + 1)) b => (j, [Tok.bit b])) (fun j => (sat j, [Tok.ne (candTag j.1)]))

theorem runF_upc {K : ℕ} :
    ∀ (t : List ℕ) (j : Fin (K + 1)) (j₀ : ℕ), j.1 = min j₀ K →
      ∃ j' : Fin (K + 1), j'.1 = min (j₀ + t.length) K ∧
      runF upc (false, j) (Spec.encTuple t) = ((false, j'), ((candItems j₀ t).map Item.block).flatten)
  | [], j, j₀, hj => ⟨j, by simp [hj], by simp [Spec.encTuple, runF, candItems]⟩
  | x :: xs, j, j₀, hj => by
    have e : Spec.encTuple (x :: xs) = frame (encNat x) ++ Spec.encTuple xs := rfl
    have hd : ∀ (w : List Bool) (j : Fin (K + 1)),
        runF (fun (j : Fin (K + 1)) b => (j, [(Tok.bit b : Tok K)])) j w =
          (j, w.map (Tok.bit (K := K))) := by
      intro w; induction w with
      | nil => intro j; rfl
      | cons b w ih => intro j; simp [runF, ih]
    obtain ⟨j', hj', h⟩ := runF_upc xs (sat j) (j₀ + 1) (by rw [sat_val, hj]; omega)
    refine ⟨j', by rw [hj']; simp only [List.length_cons]; omega, ?_⟩
    rw [e, upc, runF_upOf_frame_append, hd]
    simp only
    rw [← upc, h]
    simp only [candItems, List.map_cons, List.flatten_cons, Item.block, encNat_apply,
      Prod.mk.injEq, true_and, List.append_assoc, List.singleton_append]
    rw [hj, candTag_min]

theorem runF_upc_out (t : List ℕ) :
    (runF upc (false, (0 : Fin (bound S n + 1))) (Spec.encTuple t)).2 =
      ((candItems 0 t).map Item.block).flatten := by
  obtain ⟨j', hj', h⟩ := runF_upc (K := bound S n) t 0 0 (by simp)
  rw [h]

variable (n) in
/-- The flag of the candidate machine at the end of its input. -/
def finC {K : ℕ} (s : Bool × Fin (K + 1)) : Tok K := .okc (decide (s.2.1 = n))

theorem finC_eq (t : List ℕ) :
    finC n (runF upc (false, (0 : Fin (bound S n + 1))) (Spec.encTuple t)).1 =
      .okc (decide (t.length = n)) := by
  have hK := n_lt_bound S n
  obtain ⟨j', hj', h⟩ := runF_upc (K := bound S n) t 0 0 (by simp)
  rw [h]
  simp only [finC, Tok.okc.injEq, decide_eq_decide, hj', Nat.zero_add]
  constructor
  · intro h
    rcases Nat.lt_or_ge t.length (bound S n) with h' | h'
    · rwa [Nat.min_eq_left h'.le] at h
    · rw [Nat.min_eq_right h'] at h; omega
  · intro h; rw [h, Nat.min_eq_left hK.le]

/-! ### The token word of an instance -/

variable (S n) in
/-- The items of an instance. -/
def allItems (i : Problem.Instance) : List (Item (bound S n)) :=
  dbItems 0 i.db ++ [.flag (.okdb (confB S n i.db))] ++
    candItems 0 i.tuple ++ [.flag (.okc (decide (i.tuple.length = n)))]

theorem tupItems_wf {K : ℕ} (r : ℕ) :
    ∀ (tup : List ℕ) (j : ℕ), ∀ it ∈ tupItems (K := K) r j tup, it.WF
  | [], _ => by simp [tupItems]
  | x :: xs, j => by
    intro it hit
    simp only [tupItems, List.mem_cons] at hit
    rcases hit with rfl | h
    · trivial
    · exact tupItems_wf r xs (j + 1) it h

theorem dbItems_wf {K : ℕ} :
    ∀ (D : List (Finset (List ℕ))) (r : ℕ), ∀ it ∈ dbItems (K := K) r D, it.WF
  | [], _ => by simp [dbItems]
  | R :: D, r => by
    intro it hit
    simp only [dbItems, List.mem_append] at hit
    rcases hit with h | h
    · simp only [relItems, List.mem_flatMap] at h
      obtain ⟨tup, -, h⟩ := h
      exact tupItems_wf r tup 0 it h
    · exact dbItems_wf D (r + 1) it h

theorem candItems_wf {K : ℕ} :
    ∀ (t : List ℕ) (j : ℕ), ∀ it ∈ candItems (K := K) j t, it.WF
  | [], _ => by simp [candItems]
  | x :: xs, j => by
    intro it hit
    simp only [candItems, List.mem_cons] at hit
    rcases hit with rfl | h
    · trivial
    · exact candItems_wf xs (j + 1) it h

theorem allItems_wf (i : Problem.Instance) : ∀ it ∈ allItems S n i, it.WF := by
  intro it hit
  simp only [allItems, List.mem_append, List.mem_singleton] at hit
  rcases hit with ((h | rfl) | h) | rfl
  · exact dbItems_wf _ 0 it h
  · simp [Item.WF]
  · exact candItems_wf _ 0 it h
  · simp [Item.WF]

end PGQ
