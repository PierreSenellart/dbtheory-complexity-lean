import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# Theorem 7.2 stated with the library: encoding instances as words

An instance `(D, Q, S, th)` of `CQNext[Σ, V]` is written as a word over the seven letters of
`Spec.Tok`, and the word is presented as a finite structure: its positions, linearly ordered by
`lt`, each carrying one letter (`sym t`). The vocabulary `Spec.L q` is the same for every fixed
part.

* **The word** (`Spec.ser`). Five sections, each ended by `e3`: the database (one list
  `rel :: vals` per tuple), the head of the query (one list), the body of the query (one list
  `rel :: vars` per atom), the set `S` (one list per tuple), and the threshold section. A list of
  numbers ends with `e2`, a number with `e1`, and numbers are written in binary, most significant
  digit first. The threshold depends on the kind of volume assignment (`Spec.countCase`):
  - for `V_elem` and `V_{Q,D}`, it is capped (`Spec.cap`: `min (max ⌈th⌉ 0) (|head| + |db| + 1)`)
    and written in unary, as the number of positions carrying `u`; the threshold section is
    empty, and `pad I` letters `p`, the bit length of the threshold, follow the `u`s;
  - for `V^w_elem`, it is written in binary in the threshold section, as `[sign, |num|, den]`.
* **Reading a word** (`Spec.decodeWord`) is total: every word describes an instance.
* **Well-formedness** (`Spec.wfSentence`): the structure is a word structure, that is, `lt` is a
  strict linear order and every element carries exactly one letter.
* **The problem** (`Spec.problem`): the structure is isomorphic to the structure of a word whose
  instance is a yes-instance.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## Words -/

/-- The letters of the words that encode instances: the binary digits `b0` and `b1`; three
terminators, `e1` (ends a number), `e2` (ends a list of numbers) and `e3` (ends a section); the
unary mark `u` (the threshold of `V_elem` and `V_{Q,D}` is the number of positions carrying it);
and the padding letter `p`, which carries no information. -/
inductive Tok
  | b0
  | b1
  | e1
  | e2
  | e3
  | u
  | p
  deriving DecidableEq, Repr

/-- All the letters, in a fixed order. -/
def allToks : List Tok := [Tok.b0, Tok.b1, Tok.e1, Tok.e2, Tok.e3, Tok.u, Tok.p]

theorem mem_allToks (t : Tok) : t ∈ allToks := by cases t <;> simp [allToks]

instance : Fintype Tok :=
  ⟨allToks.toFinset, fun t => List.mem_toFinset.mpr (mem_allToks t)⟩

/-- The binary digits of a number, most significant first, without leading zeros; `0` is
written `[false]`. Its length is `Problem.bits n`. -/
def binDigits (n : ℕ) : List Bool := if n = 0 then [false] else n.bits.reverse

/-- The value of a list of binary digits, most significant first. -/
def digitVal (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + b.toNat) 0

/-- A number written as letters: its binary digits. -/
def numToks (n : ℕ) : List Tok := (binDigits n).map fun b => if b then Tok.b1 else Tok.b0

/-- The number written by a list of letters: `b1` is the digit `1`, any other letter is `0`. -/
def tokVal (l : List Tok) : ℕ := digitVal (l.map fun t => t == Tok.b1)

/-- A list written as letters: each entry is written by `f` and followed by the terminator `t`. -/
def serList {α : Type} (t : Tok) (f : α → List Tok) (as : List α) : List Tok :=
  (as.map fun a => f a ++ [t]).flatten

/-- Read a list written by `serList t`: split at the terminator `t`, drop the (possibly empty)
piece after the last terminator, and read every piece with `g`. -/
def decList {α : Type} (t : Tok) (g : List Tok → α) (s : List Tok) : List α :=
  ((s.splitOn t).dropLast).map g

/-- A list of numbers, each number followed by `e1`. -/
def serNums (l : List ℕ) : List Tok := serList Tok.e1 numToks l

/-- Read a list of numbers. -/
def decNums (s : List Tok) : List ℕ := decList Tok.e1 tokVal s

/-- A section: a list of lists of numbers, each list followed by `e2`. -/
def serSec (ls : List (List ℕ)) : List Tok := serList Tok.e2 serNums ls

/-- Read a section. -/
def decSec (s : List Tok) : List (List ℕ) := decList Tok.e2 decNums s

/-- A word: a list of sections, each section followed by `e3`. -/
def serSecs (ss : List (List (List ℕ))) : List Tok := serList Tok.e3 serSec ss

/-- Read a word as a list of sections. Every word can be read. -/
def decSecs (s : List Tok) : List (List (List ℕ)) := decList Tok.e3 decSec s

/-! ## Instances as words -/

/-- The kinds of volume assignment whose diversity of a single answer is a count bounded by the
instance (`V_elem` and `V_{Q,D}`): for them the threshold is capped and written in unary. For
`V^w_elem` the threshold is compared with a sum of arbitrary real weights, so it is written in
binary. -/
def countCase (q : Problem.Param) : Bool :=
  match q.vol with
  | .elemW _ => false
  | _ => true

/-- The cap of the threshold for `V_elem` and `V_{Q,D}`: `min (max ⌈th⌉ 0) (|head| + |db| + 1)`.
The diversity of a single answer is at most `|head|` for `V_elem` and at most `|db|` for
`V_{Q,D}`, so replacing the threshold by its cap does not change the answer. -/
def cap (I : Problem.Instance) : ℕ :=
  min ⌈I.threshold⌉.toNat (I.query.head.length + I.db.length + 1)

/-- The number of padding letters for `V_elem` and `V_{Q,D}`: the bit length of the threshold,
which the word does not otherwise contain. -/
def pad (I : Problem.Instance) : ℕ :=
  Problem.bits I.threshold.num.natAbs + Problem.bits I.threshold.den

/-- The threshold section: for `V^w_elem`, the single list `[sign, |num|, den]` of the reduced
fraction of the threshold, where `sign` is `1` for a negative threshold and `0` otherwise; for
`V_elem` and `V_{Q,D}`, empty (the threshold is written in unary after the sections). -/
def thSec (q : Problem.Param) (th : ℚ) : List (List ℕ) :=
  if countCase q then [] else [ [if th.num < 0 then 1 else 0, th.num.natAbs, th.den] ]

/-- The five sections of an instance, in order:
1. the database, one list `rel :: vals` per tuple `rel(vals)`, in the order of the list `db`;
2. the head of the query, as a single list;
3. the body of the query, one list `rel :: vars` per atom `rel(vars)`, in order;
4. the set `S`, one list per answer tuple, in order;
5. the threshold section `thSec`. -/
def toSecs (q : Problem.Param) (I : Problem.Instance) : List (List (List ℕ)) :=
  [I.db.map (fun f => f.rel :: f.vals),
   [I.query.head],
   I.query.body.map (fun a => a.rel :: a.vars),
   I.S,
   thSec q I.threshold]

/-- The threshold `±num/den` read from `[sign, num, den]` (a missing entry reads as `0`, and a
zero denominator gives the threshold `0`, as division in `ℚ` does). -/
def thresholdOf (l : List ℕ) : ℚ :=
  (if l.getD 0 0 = 0 then (l.getD 1 0 : ℚ) else -(l.getD 1 0 : ℚ)) / (l.getD 2 0 : ℚ)

/-- The instance described by a list of sections, with threshold `th`. Total: a missing section
or entry reads as empty (or `0`), extra sections and entries are ignored. -/
def ofSecs (ss : List (List (List ℕ))) (th : ℚ) : Problem.Instance where
  db := (ss.getD 0 []).map fun l => ⟨l.headD 0, l.tail⟩
  query := ⟨(ss.getD 1 []).headD [], (ss.getD 2 []).map fun l => ⟨l.headD 0, l.tail⟩⟩
  S := ss.getD 3 []
  threshold := th

/-- The word encoding an instance: its five sections, followed, for `V_elem` and `V_{Q,D}`, by
`cap I` letters `u` (the capped threshold in unary) and `pad I` padding letters `p`. -/
def ser (q : Problem.Param) (I : Problem.Instance) : List Tok :=
  serSecs (toSecs q I) ++
    if countCase q then List.replicate (cap I) Tok.u ++ List.replicate (pad I) Tok.p else []

/-- The instance a word describes; every word describes one. The sections are read up to the
last `e3`. The threshold is, for `V_elem` and `V_{Q,D}`, the number of letters `u` of the word,
and for `V^w_elem`, read from the fifth section. -/
def decodeWord (q : Problem.Param) (w : List Tok) : Problem.Instance :=
  ofSecs (decSecs w)
    (if countCase q then (w.count Tok.u : ℚ) else thresholdOf (((decSecs w).getD 4 []).headD []))

/-! ### Round trip -/

theorem digitVal_append_one (l : List Bool) (b : Bool) :
    digitVal (l ++ [b]) = 2 * digitVal l + b.toNat := by
  simp [digitVal, List.foldl_append]

theorem digitVal_reverse_bits (n : ℕ) : digitVal n.bits.reverse = n := by
  induction n using Nat.binaryRec with
  | zero => simp [digitVal]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [digitVal]
    · rw [Nat.bits_append_bit n b (fun hn => by
        rcases b with _ | _ <;> simp_all), List.reverse_cons, digitVal_append_one, ih]
      cases b <;> simp [Nat.bit]

theorem digitVal_binDigits (n : ℕ) : digitVal (binDigits n) = n := by
  unfold binDigits
  split_ifs with h
  · subst h; rfl
  · exact digitVal_reverse_bits n

theorem tokVal_numToks (n : ℕ) : tokVal (numToks n) = n := by
  have : ((binDigits n).map fun b => if b then Tok.b1 else Tok.b0).map (fun t => t == Tok.b1)
      = binDigits n := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (binDigits n)]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  simp only [tokVal, numToks, this, digitVal_binDigits]

theorem decList_serList_append {α : Type} (t : Tok) (f : α → List Tok) (g : List Tok → α)
    (as : List α) (rest : List Tok) (h1 : ∀ a ∈ as, t ∉ f a) (h2 : ∀ a ∈ as, g (f a) = a)
    (hr : t ∉ rest) : decList t g (serList t f as ++ rest) = as := by
  induction as with
  | nil => simp [decList, serList, List.splitOn_eq_singleton hr]
  | cons a as ih =>
    have hs : serList t f (a :: as) ++ rest = f a ++ t :: (serList t f as ++ rest) := by
      simp [serList]
    rw [decList, hs, List.splitOn_append_cons_self_of_not_mem (h1 a (by simp)),
      List.dropLast_cons_of_ne_nil (List.splitOn_ne_nil _ _), List.map_cons]
    rw [h2 a (by simp)]
    congr 1
    exact ih (fun b hb => h1 b (by simp [hb])) (fun b hb => h2 b (by simp [hb]))

theorem decList_serList {α : Type} (t : Tok) (f : α → List Tok) (g : List Tok → α)
    (as : List α) (h1 : ∀ a ∈ as, t ∉ f a) (h2 : ∀ a ∈ as, g (f a) = a) :
    decList t g (serList t f as) = as := by
  simpa using decList_serList_append t f g as [] h1 h2 (by simp)

theorem not_mem_serList {α : Type} (t t' : Tok) (f : α → List Tok) (as : List α)
    (hne : t ≠ t') (h : ∀ a ∈ as, t ∉ f a) : t ∉ serList t' f as := by
  simp only [serList, List.mem_flatten, List.mem_map]
  rintro ⟨l, ⟨a, ha, rfl⟩, hm⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact h a ha hm
  · simp at hm; exact hne hm

theorem not_mem_numToks (t : Tok) (ht : t ≠ Tok.b0) (ht' : t ≠ Tok.b1) (n : ℕ) :
    t ∉ numToks n := by
  simp only [numToks, List.mem_map, not_exists, not_and]
  intro b _ hb
  cases b <;> simp_all

theorem decNums_serNums (l : List ℕ) : decNums (serNums l) = l :=
  decList_serList _ _ _ _ (fun _ _ => not_mem_numToks _ (by decide) (by decide) _)
    (fun _ _ => tokVal_numToks _)

theorem not_mem_serNums (t : Tok) (h0 : t ≠ Tok.b0) (h1 : t ≠ Tok.b1) (h2 : t ≠ Tok.e1)
    (l : List ℕ) : t ∉ serNums l :=
  not_mem_serList _ _ _ _ h2 (fun _ _ => not_mem_numToks _ h0 h1 _)

theorem decSec_serSec (ls : List (List ℕ)) : decSec (serSec ls) = ls :=
  decList_serList _ _ _ _ (fun _ _ => not_mem_serNums _ (by decide) (by decide) (by decide) _)
    (fun _ _ => decNums_serNums _)

theorem decSecs_serSecs_append (ss : List (List (List ℕ))) (rest : List Tok)
    (hr : Tok.e3 ∉ rest) : decSecs (serSecs ss ++ rest) = ss :=
  decList_serList_append _ _ _ _ _
    (fun _ _ => not_mem_serList _ _ _ _ (by decide)
      (fun _ _ => not_mem_serNums _ (by decide) (by decide) (by decide) _))
    (fun _ _ => decSec_serSec _) hr

theorem not_mem_serSecs (t : Tok) (h0 : t ≠ Tok.b0) (h1 : t ≠ Tok.b1) (h2 : t ≠ Tok.e1)
    (h3 : t ≠ Tok.e2) (h4 : t ≠ Tok.e3) (ss : List (List (List ℕ))) : t ∉ serSecs ss :=
  not_mem_serList _ _ _ _ h4 (fun _ _ => not_mem_serList _ _ _ _ h3
    (fun _ _ => not_mem_serNums _ h0 h1 h2 _))

theorem thresholdOf_eq (q : ℚ) :
    thresholdOf [if q.num < 0 then 1 else 0, q.num.natAbs, q.den] = q := by
  conv_rhs => rw [← Rat.num_div_den q]
  rcases lt_or_ge q.num 0 with h | h
  · have hs : (if q.num < 0 then 1 else 0) = 1 := ite_eq_left_iff.mpr (fun h' => absurd h h')
    have ha : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; exact abs_of_neg (by exact_mod_cast h)
    simp only [thresholdOf, hs, List.getD_cons_zero, List.getD_cons_succ, one_ne_zero,
      ite_false]
    rw [ha, neg_neg]
  · have hs : (if q.num < 0 then 1 else 0) = 0 := ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))
    have ha : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; exact abs_of_nonneg (by exact_mod_cast h)
    simp only [thresholdOf, hs, List.getD_cons_zero, List.getD_cons_succ, ite_true]
    rw [ha]

/-- The instance that the word of `I` describes: `I` itself for `V^w_elem`, and `I` with its
threshold replaced by its cap for `V_elem` and `V_{Q,D}`. -/
def capped (q : Problem.Param) (I : Problem.Instance) : Problem.Instance :=
  if countCase q then { I with threshold := (cap I : ℚ) } else I

theorem decodeWord_ser (q : Problem.Param) (I : Problem.Instance) :
    decodeWord q (ser q I) = capped q I := by
  obtain ⟨db, ⟨head, body⟩, S, th⟩ := I
  have hrest : Tok.e3 ∉ (if countCase q then List.replicate (cap ⟨db, ⟨head, body⟩, S, th⟩) Tok.u ++
      List.replicate (pad ⟨db, ⟨head, body⟩, S, th⟩) Tok.p else []) := by
    split_ifs <;> simp [List.mem_replicate]
  have hdb : (db.map fun f => f.rel :: f.vals).map (fun l => (⟨l.headD 0, l.tail⟩ : Problem.Fact))
      = db := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id db]
    apply List.map_congr_left; intro f _; rfl
  have hbody : (body.map fun a => a.rel :: a.vars).map
      (fun l => (⟨l.headD 0, l.tail⟩ : Problem.Atom)) = body := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id body]
    apply List.map_congr_left; intro f _; rfl
  unfold decodeWord ser capped
  rw [decSecs_serSecs_append _ _ hrest]
  cases hq : countCase q
  · simp only [toSecs, thSec, hq, ofSecs, List.getD_cons_zero, List.getD_cons_succ,
      List.headD_cons, hdb, hbody, thresholdOf_eq, Bool.false_eq_true, ite_false]
  · have hc : (serSecs (toSecs q ⟨db, ⟨head, body⟩, S, th⟩) ++
        (List.replicate (cap ⟨db, ⟨head, body⟩, S, th⟩) Tok.u ++
          List.replicate (pad ⟨db, ⟨head, body⟩, S, th⟩) Tok.p)).count Tok.u =
        cap ⟨db, ⟨head, body⟩, S, th⟩ := by
      rw [List.count_append, List.count_append, List.count_replicate_self,
        List.count_eq_zero_of_not_mem (not_mem_serSecs _ (by decide) (by decide) (by decide)
          (by decide) (by decide) _),
        List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])]
      simp
    simp only [ite_true]
    rw [hc]
    simp only [toSecs, ofSecs, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, hdb,
      hbody]

/-! ### Length of the word -/

theorem length_binDigits (n : ℕ) : (binDigits n).length = Problem.bits n := by
  unfold binDigits Problem.bits
  split_ifs with h
  · subst h; rfl
  · rw [List.length_reverse, Nat.size_eq_bits_len]
    have : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    omega

theorem length_serList {α : Type} (t : Tok) (f : α → List Tok) (as : List α) :
    (serList t f as).length = (as.map fun a => (f a).length + 1).sum := by
  simp [serList, List.length_flatten, List.map_map, Function.comp_def]

theorem length_serNums (l : List ℕ) :
    (serNums l).length = (l.map Problem.bits).sum + l.length := by
  rw [serNums, length_serList]
  simp only [numToks, List.length_map, length_binDigits]
  rw [List.sum_map_add]
  simp

theorem length_serSec (ls : List (List ℕ)) :
    (serSec ls).length = (ls.map fun l => (l.map Problem.bits).sum + l.length + 1).sum := by
  rw [serSec, length_serList]
  simp only [length_serNums]

theorem length_le_sum_bits (l : List ℕ) : l.length ≤ (l.map Problem.bits).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ Problem.bits a := le_max_left _ _
    omega

/-- The letters of the word that `Problem.size` does not count: one `e1` per entry of each
list (`Problem.size` counts one unit per list, tuple and atom, but none per entry). -/
def extra (I : Problem.Instance) : ℕ :=
  (I.db.map fun f => f.vals.length).sum + I.query.head.length +
    (I.query.body.map fun a => a.vars.length).sum + (I.S.map List.length).sum

theorem length_serSecs (q : Problem.Param) (I : Problem.Instance) :
    (serSecs (toSecs q I)).length + Problem.bits I.threshold.num.natAbs +
        Problem.bits I.threshold.den + 1 =
      Problem.size I + extra I + 5 + (serSec (thSec q I.threshold)).length := by
  obtain ⟨db, ⟨head, body⟩, S, th⟩ := I
  have hsign : ∀ (p : Prop) [Decidable p], Problem.bits (if p then 1 else 0) = 1 := by
    intro p _
    split_ifs <;> rfl
  have hdb : (serSec (db.map fun f => f.rel :: f.vals)).length =
      (db.map fun f => 1 + Problem.bits f.rel + Problem.listSize f.vals).sum +
        (db.map fun f => f.vals.length).sum := by
    rw [length_serSec, List.map_map, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro f _
    simp [Problem.listSize]
    ring
  have hbody : (serSec (body.map fun a => a.rel :: a.vars)).length =
      (body.map fun a => 1 + Problem.bits a.rel + Problem.listSize a.vars).sum +
        (body.map fun a => a.vars.length).sum := by
    rw [length_serSec, List.map_map, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro f _
    simp [Problem.listSize]
    ring
  have hS : (serSec S).length = (S.map Problem.listSize).sum + (S.map List.length).sum := by
    rw [length_serSec, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro f _
    simp [Problem.listSize]
    ring
  have hhead : (serSec [head]).length = Problem.listSize head + head.length := by
    rw [length_serSec]
    simp [Problem.listSize]
    ring
  simp only [serSecs, toSecs, length_serList, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rw [hdb, hbody, hS, hhead]
  simp only [Problem.size, extra]
  ring

theorem length_ser_bin {q : Problem.Param} (hq : countCase q = false) (I : Problem.Instance) :
    (ser q I).length = Problem.size I + extra I + 9 := by
  have hsign : ∀ (p : Prop) [Decidable p], Problem.bits (if p then 1 else 0) = 1 := by
    intro p _
    split_ifs <;> rfl
  have h := length_serSecs q I
  have hth : (serSec (thSec q I.threshold)).length =
      Problem.bits I.threshold.num.natAbs + Problem.bits I.threshold.den + 5 := by
    simp only [thSec, hq, Bool.false_eq_true, ite_false]
    rw [length_serSec]
    simp [hsign]
    ring
  simp only [ser, hq, Bool.false_eq_true, ite_false, List.append_nil]
  omega

theorem length_ser_count {q : Problem.Param} (hq : countCase q = true) (I : Problem.Instance) :
    (ser q I).length + 1 = Problem.size I + extra I + 5 + cap I := by
  have h := length_serSecs q I
  have hth : (serSec (thSec q I.threshold)).length = 0 := by
    simp [thSec, hq, serSec, serList]
  simp only [ser, hq, ite_true, List.length_append, List.length_replicate, pad]
  omega

theorem extra_le (I : Problem.Instance) : extra I ≤ Problem.size I := by
  obtain ⟨db, ⟨head, body⟩, S, th⟩ := I
  simp only [extra, Problem.size]
  have h1 : (db.map fun f => f.vals.length).sum ≤
      (db.map fun f => 1 + Problem.bits f.rel + Problem.listSize f.vals).sum := by
    apply List.sum_le_sum
    intro f _
    have := length_le_sum_bits f.vals
    simp only [Problem.listSize]
    omega
  have h2 : (body.map fun a => a.vars.length).sum ≤
      (body.map fun a => 1 + Problem.bits a.rel + Problem.listSize a.vars).sum := by
    apply List.sum_le_sum
    intro f _
    have := length_le_sum_bits f.vars
    simp only [Problem.listSize]
    omega
  have h3 : (S.map List.length).sum ≤ (S.map Problem.listSize).sum := by
    apply List.sum_le_sum
    intro l _
    have := length_le_sum_bits l
    simp only [Problem.listSize]
    omega
  have h4 : head.length ≤ Problem.listSize head := by
    have := length_le_sum_bits head
    simp only [Problem.listSize]
    omega
  omega

theorem cap_le (I : Problem.Instance) : cap I ≤ Problem.size I := by
  obtain ⟨db, ⟨head, body⟩, S, th⟩ := I
  have h1 : db.length ≤ (db.map fun f => 1 + Problem.bits f.rel + Problem.listSize f.vals).sum := by
    have : db.length = (db.map fun _ => 1).sum := by simp
    rw [this]
    apply List.sum_le_sum
    intro f _
    omega
  have h2 : head.length + 1 ≤ Problem.listSize head := by
    have := length_le_sum_bits head
    simp only [Problem.listSize]
    omega
  have h3 : cap ⟨db, ⟨head, body⟩, S, th⟩ ≤ head.length + db.length + 1 := min_le_right _ _
  simp only [Problem.size]
  omega

/-! ### Capping the threshold does not change the answer -/

theorem delta_singleton {q : Problem.Param} (hq : countCase q = true) (I : Problem.Instance)
    (t : List ℕ) (ht : t ∈ Problem.answers I.query I.db) :
    ∃ n : ℕ, Problem.delta q.vol I.query I.db {t} = n ∧
      n ≤ I.query.head.length + I.db.length := by
  obtain ⟨σ, vol⟩ := q
  obtain ⟨h, -, rfl⟩ := ht
  cases vol with
  | elem =>
    refine ⟨((I.query.head.map h).toFinset).card, ?_, ?_⟩
    · simp [Problem.delta, Problem.betaElem]
    · have := List.toFinset_card_le (I.query.head.map h)
      simp only [List.length_map] at this
      omega
  | elemW w => simp [countCase] at hq
  | qd =>
    refine ⟨(⋃ t' ∈ ({I.query.head.map h} : Finset (List ℕ)),
      Problem.betaQD I.query I.db t').ncard, rfl, ?_⟩
    have hsub : (⋃ t' ∈ ({I.query.head.map h} : Finset (List ℕ)),
        Problem.betaQD I.query I.db t') ⊆ (I.db.toFinset : Set Problem.Fact) := by
      intro f hf
      simp only [Set.mem_iUnion, Finset.mem_singleton] at hf
      obtain ⟨_, _, h', hh', _, a, ha, rfl⟩ := hf
      simpa using hh' a ha
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    have := List.toFinset_card_le I.db
    omega

theorem threshold_iff (th : ℚ) (n B : ℕ) (hn : n < B) :
    ((th : ℝ) ≤ n ↔ (((min ⌈th⌉.toNat B : ℕ) : ℚ) : ℝ) ≤ n) := by
  have e1 : ((th : ℝ) ≤ n) ↔ th ≤ (n : ℚ) := by
    rw [show ((n : ℝ)) = ((n : ℚ) : ℝ) by simp, Rat.cast_le]
  have e2 : ((((min ⌈th⌉.toNat B : ℕ) : ℚ) : ℝ) ≤ n) ↔ min ⌈th⌉.toNat B ≤ n := by
    rw [show ((((min ⌈th⌉.toNat B : ℕ) : ℚ) : ℝ)) = ((min ⌈th⌉.toNat B : ℕ) : ℝ) by simp]
    exact Nat.cast_le
  have e3 : th ≤ (n : ℚ) ↔ ⌈th⌉ ≤ (n : ℤ) := by
    rw [Int.ceil_le]; push_cast; rfl
  rw [e1, e2, min_le_iff, e3, Int.toNat_le]
  omega

theorem isYes_capped (q : Problem.Param) (I : Problem.Instance) :
    Problem.IsYes q (capped q I) ↔ Problem.IsYes q I := by
  unfold capped
  cases hq : countCase q
  · simp
  · simp only [ite_true]
    unfold Problem.IsYes
    simp only
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, t, ht, hd⟩
      refine ⟨h1, h2, h3, h4, h5, t, ht, ?_⟩
      rw [h5] at hd ⊢
      simp only [List.toFinset_nil, Finset.empty_union] at hd ⊢
      obtain ⟨n, hn, hle⟩ := delta_singleton hq I t ht
      rw [hn] at hd ⊢
      exact (threshold_iff I.threshold n _ (by omega)).mpr hd
    · rintro ⟨h1, h2, h3, h4, h5, t, ht, hd⟩
      refine ⟨h1, h2, h3, h4, h5, t, ht, ?_⟩
      rw [h5] at hd ⊢
      simp only [List.toFinset_nil, Finset.empty_union] at hd ⊢
      obtain ⟨n, hn, hle⟩ := delta_singleton hq I t ht
      rw [hn] at hd ⊢
      exact (threshold_iff I.threshold n _ (by omega)).mp hd

/-! ## The vocabulary: words as structures -/

/-- The relation symbols: a binary `lt` (the order of the positions) and, for every letter
`t`, a unary `sym t` (the positions carrying `t`). -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | sym : Tok → Rel 1

/-- The vocabulary of words over `Tok`: a binary relation `lt` and one unary relation per
letter. -/
def wordLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : wordLang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol. -/
def rLt : wordLang.Relations 2 := Rel.lt

/-- The symbol of the letter `t`. -/
def rSym (t : Tok) : wordLang.Relations 1 := Rel.sym t

/-- The relations of the structure of the word `w`, on its positions `Fin w.length`: `lt` is
the order of the positions and `sym t` holds at the positions carrying `t`. -/
def wordRel (w : List Tok) : ∀ {n}, Rel n → (Fin n → Fin w.length) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .sym t, x => decide (w.get (x 0) = t)

/-- The word `w` as a presented finite structure. -/
def wordPres (w : List Tok) : FinPresentation wordLang :=
  ⟨w.length, fun R x => wordRel w R x⟩

section Shorthands

variable {A : Type} [wordLang.Structure A]

/-- `x` comes strictly before `y`. -/
def Lt (x y : A) : Prop := RelMap rLt ![x, y]

/-- The position `x` carries the letter `t`. -/
def Sym (t : Tok) (x : A) : Prop := RelMap (rSym t) ![x]

variable (A) in
/-- `A` is a word structure: `lt` is a strict linear order, and each element carries exactly
one letter. -/
def WordLike : Prop :=
  (∀ x : A, ¬Lt x x) ∧ (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
    (∀ x y : A, Lt x y ∨ x = y ∨ Lt y x) ∧ (∀ x : A, ∃ t, Sym t x ∧ ∀ t', Sym t' x → t' = t)

end Shorthands

/-- The well-formedness sentence: the structure is a word, i.e., `lt` is a strict linear order
(irreflexive, transitive, total) and every element carries exactly one letter. -/
noncomputable def wordSentence : wordLang.Sentence :=
  fo% (∀ x, ¬ rLt(x, x)) ∧ (∀ x y z, (rLt(x, y) ∧ rLt(y, z)) → rLt(x, z)) ∧
    (∀ x y, rLt(x, y) ∨ x ≐ y ∨ rLt(y, x)) ∧
    (∀ x, ⋁ t : Tok, (rSym t)(x) ∧ ⋀ t' : Tok, if t' = t then ⊤ᶠ else ¬ (rSym t')(x))

theorem realize_wordSentence (A : Type) [wordLang.Structure A] :
    A ⊨ wordSentence ↔ WordLike A := by
  simp only [wordSentence, Sentence.Realize]
  simp
  have hite : ∀ (x : A) (t t' : Tok),
      (Formula.Realize (if t' = t then (⊤ : wordLang.Formula (Empty ⊕ Fin 1))
        else ∼((rSym t').formula₁ (Term.var (Sum.inr 0))))
        (fun a => Sum.elim (default : Empty → A) ![x] a) ↔ (t' = t ∨ ¬Sym t' x)) := by
    intro x t t'
    split_ifs with h
    · simp [h]
    · simp [h, Sym]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x => h1 ![x], fun x y z hxy hyz => h2 ![x, y, z] hxy hyz,
      fun x y => h3 ![x, y], fun x => ?_⟩
    obtain ⟨t, ht, hu⟩ := h4 ![x]
    refine ⟨t, ht, fun t' ht' => ?_⟩
    have := (hite x t t').mp (by
      convert hu t' using 2)
    tauto
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => h1 (i 0), fun i hxy hyz => h2 (i 0) (i 1) (i 2) hxy hyz,
      fun i => h3 (i 0) (i 1), fun i => ?_⟩
    obtain ⟨t, ht, hu⟩ := h4 (i 0)
    refine ⟨t, ht, fun t' => ?_⟩
    have := (hite (i 0) t t').mpr (by
      by_cases h : t' = t
      · exact Or.inl h
      · exact Or.inr fun h' => h (hu t' h'))
    convert this using 2
    rename_i a
    rcases a with a | a
    · exact a.elim
    · simp only [Sum.elim_inr]
      rw [Subsingleton.elim a 0]
      rfl

/-! ## The vocabulary, the encoding and the problem -/

/-- The vocabulary: words over `Tok`, the same for every fixed part. -/
abbrev L (_q : Problem.Param) : FirstOrder.Language.{0, 0} := wordLang

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

theorem length_ser_le (q : Problem.Param) (I : Problem.Instance) :
    (ser q I).length ≤ 9 * (Problem.size I + 1) := by
  have h1 := extra_le I
  have h2 := cap_le I
  cases hq : countCase q
  · rw [length_ser_bin hq]; omega
  · have := length_ser_count hq I; omega

theorem size_le_length (q : Problem.Param) (I : Problem.Instance) :
    Problem.size I ≤ 1 * ((ser q I).length + 1) := by
  cases hq : countCase q
  · rw [length_ser_bin hq]; omega
  · have := length_ser_count hq I; omega

/-- The encoding of an instance: the structure of the word `ser q I` (positions
`Fin (ser q I).length`, ordered by `lt`, each carrying its letter). -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ I := Fin (ser q I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I _ R x := wordRel (ser q I) R x
  card_le := Encoding.linear_bound (c := 9) fun I => by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using length_ser_le q I
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using size_le_length q I

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

section Word

variable (w : List Tok)

theorem lt_word (x y : Fin (wordPres w).card) : Lt x y ↔ x < y := by
  change wordRel w Rel.lt ![x, y] = true ↔ x < y
  exact decide_eq_true_iff

theorem sym_word (t : Tok) (x : Fin (wordPres w).card) : Sym t x ↔ w.get x = t := by
  change wordRel w (Rel.sym t) ![x] = true ↔ w.get x = t
  exact decide_eq_true_iff

theorem wordLike_word : WordLike (Fin (wordPres w).card) := by
  refine ⟨fun x => ?_, fun x y z => ?_, fun x y => ?_, fun x => ⟨w.get x, ?_, fun t' ht' => ?_⟩⟩
  · rw [lt_word]; exact lt_irrefl x
  · rw [lt_word, lt_word, lt_word]; exact lt_trans
  · rw [lt_word, lt_word]; exact lt_trichotomy x y
  · rw [sym_word]
  · rw [sym_word] at ht'; exact ht'.symm

end Word

/-- **Word structures are rigid**: isomorphic word structures are structures of the same
word. -/
theorem word_rigid {w w' : List Tok}
    (e : Fin (wordPres w).card ≃[wordLang] Fin (wordPres w').card) : w = w' := by
  have hlt : ∀ a b, a < b ↔ e a < e b := fun a b => by
    rw [← lt_word, ← lt_word]; exact relMap_equiv₂ e rLt a b
  let o : Fin (wordPres w).card ≃o Fin (wordPres w').card :=
    ⟨e.toEquiv, fun {a b} => by
      change e a ≤ e b ↔ a ≤ b
      rw [← not_lt, ← not_lt, ← hlt]⟩
  have hlen : w.length = w'.length := by
    exact Fin.equiv_iff_eq.mp ⟨e.toEquiv⟩
  have hval : ∀ a, (e a).val = a.val := fun a => by
    have := congrArg (fun f => (f a).val)
      (Subsingleton.elim (o.trans (Fin.castOrderIso hlen.symm)) (OrderIso.refl _))
    exact this
  have hget : ∀ a, w'.get (e a) = w.get a := fun a => by
    have := (relMap_equiv₁ e (rSym (w.get a)) a).mp ((sym_word w _ a).mpr rfl)
    exact (sym_word w' _ (e a)).mp this
  apply List.ext_get hlen
  intro k h1 h2
  refine (hget ⟨k, h1⟩).symm.trans ?_
  congr 1
  exact Fin.ext (hval _)

/-- The problem on structures: the structure is (isomorphic to) the structure of a word that
describes a yes-instance of `CQNext[Σ, V]`, restricted to ACQs and `S = ∅`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => ∃ w : List Tok, Nonempty (A ≃[wordLang] Fin (wordPres w).card) ∧
    Problem.IsYes q (decodeWord q w)
  iso_invariant {A B} _ _ e := by
    constructor
    · rintro ⟨w, ⟨f⟩, h⟩
      exact ⟨w, ⟨f.comp e.symm⟩, h⟩
    · rintro ⟨w, ⟨f⟩, h⟩
      exact ⟨w, ⟨f.comp e⟩, h⟩

theorem problem_word (q : Problem.Param) (w : List Tok) :
    problem q (Fin (wordPres w).card) ↔ Problem.IsYes q (decodeWord q w) := by
  constructor
  · rintro ⟨w', ⟨e⟩, h⟩
    rwa [word_rigid e]
  · intro h
    exact ⟨w, ⟨Language.Equiv.refl _ _⟩, h⟩

/-- An equivalence of word structures is an isomorphism as soon as it preserves the order and
the letters. -/
def mkWordEquiv {M N : Type} [wordLang.Structure M] [wordLang.Structure N] (f : M ≃ N)
    (hlt : ∀ a b, Lt a b ↔ Lt (f a) (f b)) (hsym : ∀ t a, Sym t a ↔ Sym t (f a)) :
    M ≃[wordLang] N where
  toEquiv := f
  map_fun' := fun {_} F => (F : Empty).elim
  map_rel' := fun {n} R x => by
    match n, R with
    | _, Rel.lt =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] :=
        ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
      have hc : (f ∘ ![a, b]) = ![f a, f b] := by funext i; fin_cases i <;> rfl
      change RelMap rLt (f ∘ ![a, b]) ↔ RelMap rLt ![a, b]
      rw [hc]
      exact (hlt a b).symm
    | _, Rel.sym t =>
      obtain ⟨a, rfl⟩ : ∃ a, x = ![a] := ⟨x 0, by funext i; fin_cases i; rfl⟩
      have hc : (f ∘ ![a]) = ![f a] := by funext i; fin_cases i; rfl
      change RelMap (rSym t) (f ∘ ![a]) ↔ RelMap (rSym t) ![a]
      rw [hc]
      exact (hsym t a).symm

/-! ## Well-formedness and faithfulness -/

/-- The well-formedness sentence: the structure is a word structure (`lt` is a strict linear
order and every element carries exactly one letter). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence := wordSentence

/-- The well-formed structures: the word structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The encoded structure of `I` is the structure of the word `ser q I`. -/
def encEquiv (q : Problem.Param) (I : Problem.Instance) :
    (encoding q).Univ I ≃[wordLang] Fin (wordPres (ser q I)).card :=
  mkWordEquiv (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  rw [DecisionProblem.min_holds]
  have hw : wellFormed q ((encoding q).Univ I) :=
    (realize_wordSentence _).mpr (wordLike_word (ser q I))
  rw [(problem q).iso_invariant (encEquiv q I), problem_word, decodeWord_ser, isYes_capped]
  exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

/-! ## The decoder -/

section Decoder

variable (S : FinPresentation wordLang)

/-- The order of a presented structure, as a computation. -/
def ltB (x y : Fin S.card) : Bool := S.relBool rLt ![x, y]

/-- The letters of a presented structure, as a computation. -/
def symB (t : Tok) (x : Fin S.card) : Bool := S.relBool (rSym t) ![x]

/-- `WordLike`, stated with the computations of the presentation. -/
def WordLikeB : Prop :=
  (∀ x, ¬ltB S x x = true) ∧ (∀ x y z, ltB S x y = true → ltB S y z = true → ltB S x z = true) ∧
    (∀ x y, ltB S x y = true ∨ x = y ∨ ltB S y x = true) ∧
    (∀ x, ∃ t, symB S t x = true ∧ ∀ t', symB S t' x = true → t' = t)

instance : Decidable (WordLikeB S) := by unfold WordLikeB; infer_instance

theorem wordLikeB_iff : WordLikeB S ↔ WordLike (Fin S.card) := Iff.rfl

/-- The rank of an element: the number of elements before it. -/
def rank (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => ltB S y x = true).card

/-- The letter an element carries (the first one in a fixed list of the letters). -/
def tokOf (x : Fin S.card) : Tok :=
  (allToks.find? fun t => symB S t x).getD Tok.b0

/-- The element of rank `k`, if any. -/
def atRank (k : ℕ) : Option (Fin S.card) := (List.finRange S.card).find? fun x => rank S x == k

/-- The word read off a presented structure: the letter of the element of rank `k`, for every
`k < card`. -/
def readWord : List Tok :=
  List.ofFn fun k : Fin S.card => ((atRank S k).map (tokOf S)).getD Tok.b0

/-- The decoder: on a word structure, the instance its word describes; `none` otherwise. -/
def decode (q : Problem.Param) : Option Problem.Instance :=
  if WordLikeB S then some (decodeWord q (readWord S)) else none

variable {S}

section Ranks

variable (h : WordLike (Fin S.card))
include h

theorem rank_lt_rank {x y : Fin S.card} (hxy : ltB S x y = true) : rank S x < rank S y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, by simpa using hxy, ?_⟩
    have := h.1 x
    change ¬ltB S x x = true at this
    simpa using this
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact h.2.1 z x y hz hxy

theorem rank_injective : Function.Injective (rank S) := by
  intro x y hxy
  rcases h.2.2.1 x y with h' | h' | h'
  · exact absurd hxy (rank_lt_rank h h').ne
  · exact h'
  · exact absurd hxy (rank_lt_rank h h').ne'

theorem rank_lt_card (x : Fin S.card) : rank S x < S.card := by
  have : (Finset.univ.filter fun y => ltB S y x = true) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    have := h.1 x
    change ¬ltB S x x = true at this
    exact ⟨x, Finset.mem_univ _, by simpa using this⟩
  simpa [rank] using Finset.card_lt_card this

theorem lt_iff_rank (x y : Fin S.card) : ltB S x y = true ↔ rank S x < rank S y := by
  refine ⟨rank_lt_rank h, fun hr => ?_⟩
  rcases h.2.2.1 x y with h' | h' | h'
  · exact h'
  · subst h'; exact absurd hr (lt_irrefl _)
  · exact absurd hr (rank_lt_rank h h').not_gt

theorem atRank_rank (x : Fin S.card) : atRank S (rank S x) = some x := by
  unfold atRank
  have hs : ((List.finRange S.card).find? fun y => rank S y == rank S x).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, List.mem_finRange x, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  rw [hy]
  have := List.find?_some hy
  simp only [beq_iff_eq] at this
  rw [rank_injective h this]

theorem tokOf_spec (x : Fin S.card) (t : Tok) : symB S t x = true ↔ tokOf S x = t := by
  obtain ⟨t₀, ht₀, hu⟩ := h.2.2.2 x
  have hs : (allToks.find? fun t => symB S t x).isSome := by
    rw [List.find?_isSome]
    exact ⟨t₀, mem_allToks t₀, ht₀⟩
  obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp hs
  have h1 : symB S t₁ x = true := by
    have := List.find?_some ht₁
    simpa using this
  have h2 : tokOf S x = t₀ := by
    unfold tokOf
    rw [ht₁]
    exact hu t₁ h1
  rw [h2]
  exact ⟨fun hs => (hu t hs).symm, fun e => e ▸ ht₀⟩

/-- The rank map, onto the positions of the word read off the structure. -/
def rankFin (x : Fin S.card) : Fin (wordPres (readWord S)).card :=
  ⟨rank S x, by simpa [wordPres, readWord] using rank_lt_card h x⟩

theorem rankFin_bijective : Function.Bijective (rankFin h) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy => rank_injective h (congrArg Fin.val hxy), ?_⟩
  simp [wordPres, readWord]

theorem readWord_get (x : Fin S.card) : (readWord S).get (rankFin h x) = tokOf S x := by
  change (readWord S)[rank S x]'(by simpa [readWord] using rank_lt_card h x) = tokOf S x
  simp [readWord, List.getElem_ofFn, atRank_rank h]

/-- A word structure is isomorphic to the structure of the word read off it. -/
noncomputable def readEquiv : Fin S.card ≃[wordLang] Fin (wordPres (readWord S)).card :=
  mkWordEquiv (Equiv.ofBijective _ (rankFin_bijective h))
    (fun a b => by
      rw [lt_word]
      exact lt_iff_rank h a b)
    (fun t a => by
      rw [sym_word]
      change symB S t a = true ↔ _
      rw [Equiv.ofBijective_apply, readWord_get h, tokOf_spec h])

end Ranks

theorem decode_sound (q : Problem.Param) (I : Problem.Instance) (hI : I ∈ decode S q) :
    (Problem.IsYes q I ↔ problem q (Fin S.card)) := by
  unfold decode at hI
  split_ifs at hI with h
  · cases hI
    rw [(problem q).iso_invariant (readEquiv h), problem_word]
  · cases hI

theorem decode_total (q : Problem.Param) (_hpos : 0 < S.card)
    (hw : wellFormed q (Fin S.card)) : (decode S q).isSome := by
  have : WordLikeB S := (realize_wordSentence _).mp hw
  simp [decode, this]

end Decoder

/-- The decoding of word structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec S := decode S q
  sound _ I hI := decode_sound q I hI
  total _ hpos hw := decode_total q hpos hw

end Spec

/-- **Theorem 7.2**, as NP-hardness: for each of the three kinds of volume assignment, there
are a schema and a volume assignment of that kind for which `CQNext[Σ, V]`, restricted to ACQs
and `S = ∅`, is NP-hard on well-formed instances. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
