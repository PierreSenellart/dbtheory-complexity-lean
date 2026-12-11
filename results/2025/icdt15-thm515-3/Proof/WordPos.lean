import Spec
import Proof.SplitPos

/-!
# The parse of a word, by positions

The instance read from a word (`Spec.parse`), with every segment of the word
described as the positions satisfying a simple predicate: a position `i` is in
the segment of level `k` closed at `d` iff `i < d` and every position of
`[i, d)` has level `< k`.
-/

open Problem

namespace PF

namespace WPos

variable (w : List Spec.Tok)

/-- The positions of the word. -/
abbrev Pos := Fin w.length

/-- The token at a position. -/
def τ (i : Pos w) : Spec.Tok := w.get i

/-- The level of a position. -/
def lv (i : Pos w) : ℕ := (τ w i).level

/-- The delimiter of a level. -/
def delim : ℕ → Spec.Tok
  | 1 => .endNum
  | 2 => .endList
  | 3 => .endItem
  | _ => .endGroup

/-- `i` lies in the segment of level `k` closed at `d`. -/
def In (k : ℕ) (i d : Pos w) : Prop := i < d ∧ ∀ j, i ≤ j → j < d → lv w j < k

/-- `d` carries the delimiter of level `k`. -/
def IsD (k : ℕ) (d : Pos w) : Prop := τ w d = delim k

open Classical in
/-- The segment of level `k` closed at `d`. -/
noncomputable def segP (k : ℕ) (d : Pos w) : List (Pos w) :=
  (List.finRange w.length).filter fun i => decide (In w k i d)

open Classical in
/-- The delimiters of level `k` in the segment of level `k + 1` closed at `e`. -/
noncomputable def kids (k : ℕ) (e : Pos w) : List (Pos w) :=
  (List.finRange w.length).filter fun d => decide (IsD w k d ∧ In w (k + 1) d e)

open Classical in
/-- The group delimiters. -/
noncomputable def groups : List (Pos w) := (List.finRange w.length).filter fun d => decide (IsD w 4 d)

theorem level_delim {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (t : Spec.Tok) :
    t.level = k ↔ t = delim k := by
  interval_cases k <;> cases t <;> simp [Spec.Tok.level, delim]

theorem pairwise_finRange : (List.finRange w.length).Pairwise (· < ·) :=
  List.pairwise_lt_finRange _

/-- The splitting of a segment. -/
theorem splitBy_seg_aux (k : ℕ) (S : List (Pos w)) (hS : S.Pairwise (· < ·)) :
    Spec.splitBy (delim k) (S.map (τ w)) =
      (S.filter fun d => τ w d == delim k).map fun d =>
        (SP.seg S (fun d => τ w d == delim k) d).map (τ w) := by
  rw [Spec.splitBy, List.splitOn, SP.splitOnP_map, ← List.map_dropLast,
    SP.dropLast_splitOnP _ _ hS, List.map_map]
  rfl

theorem seg_eq (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (e : Pos w) (d : Pos w)
    (hd : IsD w k d ∧ In w (k + 1) d e) :
    SP.seg (segP w (k + 1) e) (fun d => τ w d == delim k) d = segP w k d := by
  classical
  unfold segP SP.seg
  rw [List.filter_filter]
  refine List.filter_congr fun i _ => ?_
  have hlvk : ∀ j, lv w j = k ↔ τ w j = delim k := fun j => level_delim hk1 (by omega) _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_eq_false_iff_ne, ne_eq, beq_iff_eq,
    List.mem_filter, List.mem_finRange, true_and]
  simp only [In]
  constructor
  · rintro ⟨⟨hid, hpi, hj⟩, hie, hi⟩
    refine ⟨hid, fun j hij hjd => ?_⟩
    have h1 := hi j hij (lt_trans hjd hd.2.1)
    by_contra hc
    have hjk : τ w j = delim k := (hlvk j).mp (by omega)
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact hpi hjk
    · exact hj j ⟨lt_trans hjd hd.2.1, fun l hjl hle => hi l (le_trans hij hjl) hle⟩ hjk ⟨hij', hjd⟩
  · rintro ⟨hid, hj⟩
    refine ⟨⟨hid, ?_, ?_⟩, lt_trans hid hd.2.1, fun j hij hje => ?_⟩
    · intro h; have := hj i (le_refl _) hid; rw [(hlvk i).mpr h] at this; omega
    · intro j _ hjd hb
      have := hj j (le_of_lt hb.1) hb.2
      rw [(hlvk j).mpr hjd] at this; omega
    · by_cases hjd : j < d
      · have := hj j hij hjd; omega
      · exact hd.2.2 j (not_lt.mp hjd) hje

theorem pairwise_segP (k : ℕ) (e : Pos w) : (segP w k e).Pairwise (· < ·) :=
  (pairwise_finRange w).filter _

theorem filter_segP (k : ℕ) (e : Pos w) :
    (segP w (k + 1) e).filter (fun d => τ w d == delim k) = kids w k e := by
  classical
  unfold segP kids
  rw [List.filter_filter]
  refine List.filter_congr fun d _ => ?_
  by_cases h1 : τ w d = delim k <;> by_cases h2 : In w (k + 1) d e <;> simp [IsD, h1, h2]

/-- **Splitting a segment** of level `k + 1` by the delimiter of level `k`. -/
theorem splitBy_segP (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (e : Pos w) :
    Spec.splitBy (delim k) ((segP w (k + 1) e).map (τ w)) =
      (kids w k e).map fun d => (segP w k d).map (τ w) := by
  classical
  rw [splitBy_seg_aux w k _ (pairwise_segP w _ e), filter_segP]
  refine List.map_congr_left fun d hd => ?_
  have hd' : IsD w k d ∧ In w (k + 1) d e := by
    simpa [kids] using hd
  rw [seg_eq w k hk1 hk3 e d hd']

theorem word_eq : w = (List.finRange w.length).map (τ w) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [τ]

/-- **Splitting the word into groups.** -/
theorem splitBy_groups : Spec.splitBy .endGroup w = (groups w).map fun d => (segP w 4 d).map (τ w) := by
  classical
  conv_lhs => rw [word_eq w]
  rw [show (Spec.Tok.endGroup) = delim 4 from rfl,
    splitBy_seg_aux w 4 _ (pairwise_finRange w)]
  have hf : (List.finRange w.length).filter (fun d => τ w d == delim 4) = groups w := by
    unfold groups
    refine List.filter_congr fun d _ => ?_
    by_cases h1 : τ w d = delim 4 <;> simp [IsD, h1]
  rw [hf]
  refine List.map_congr_left fun d hd => ?_
  congr 1
  unfold SP.seg segP
  refine List.filter_congr fun i _ => ?_
  have hlv : ∀ j, lv w j = 4 ↔ τ w j = delim 4 := fun j => level_delim (by norm_num) le_rfl _
  have hlv4 : ∀ j, lv w j ≤ 4 := fun j => by unfold lv; cases τ w j <;> simp [Spec.Tok.level]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_eq_false_iff_ne, ne_eq, beq_iff_eq, List.mem_finRange,
    true_imp_iff]
  simp only [In]
  constructor
  · rintro ⟨hid, hpi, hj⟩
    refine ⟨hid, fun j hij hjd => ?_⟩
    by_contra hc
    have hj4 : τ w j = delim 4 := (hlv j).mp (by have := hlv4 j; omega)
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact hpi hj4
    · exact hj j hj4 ⟨hij', hjd⟩
  · rintro ⟨hid, hj⟩
    refine ⟨hid, fun h => ?_, fun j hjd hb => ?_⟩
    · have := hj i le_rfl hid; rw [(hlv i).mpr h] at this; omega
    · have := hj j (le_of_lt hb.1) hb.2; rw [(hlv j).mpr hjd] at this; omega

/-- The value of a number. -/
noncomputable def val (d : Pos w) : ℕ := Spec.parseNum ((segP w 1 d).map (τ w))

/-- The values of the numbers of a list. -/
noncomputable def numsV (d : Pos w) : List ℕ := (kids w 1 d).map (val w)

/-- The first list of an item. -/
noncomputable def itemHead (e : Pos w) : List ℕ := ((kids w 2 e).map (numsV w)).headD []

/-- The atoms of an item. -/
noncomputable def itemBody (e : Pos w) : List Atom := ((kids w 2 e).map (numsV w)).tail.map Spec.numsAtom

/-- The query of an optional item. -/
noncomputable def cqAt : Option (Pos w) → CQ
  | none => ⟨[], []⟩
  | some e => ⟨itemHead w e, itemBody w e⟩

/-- The data example of an item. -/
noncomputable def exAt (e : Pos w) : DataExample := ⟨itemBody w e, itemHead w e⟩

/-- The first item of the group of index `k`. -/
noncomputable def firstItem (k : ℕ) : Option (Pos w) :=
  (groups w)[k]?.bind fun g => (kids w 3 g)[0]?

/-- The items of the group of index `k`. -/
noncomputable def itemsOf (k : ℕ) : List (Pos w) := ((groups w)[k]?.map (kids w 3)).getD []

theorem parseNums_segP (d : Pos w) : Spec.parseNums ((segP w 2 d).map (τ w)) = numsV w d := by
  rw [Spec.parseNums, show (Spec.Tok.endNum) = delim 1 from rfl, splitBy_segP w 1 le_rfl (by norm_num),
    List.map_map]
  rfl

theorem parseItem_segP (e : Pos w) :
    Spec.parseItem ((segP w 3 e).map (τ w)) = (itemHead w e, itemBody w e) := by
  simp only [Spec.parseItem, show (Spec.Tok.endList) = delim 2 from rfl,
    splitBy_segP w 2 (by norm_num) (by norm_num), List.map_map]
  have : (Spec.parseNums ∘ fun d => (segP w 2 d).map (τ w)) = numsV w :=
    funext fun d => parseNums_segP w d
  rw [this]; rfl

theorem splitBy_nil (d : Spec.Tok) : Spec.splitBy d [] = [] := by
  simp [Spec.splitBy]

theorem parseCQ_nil : Spec.parseCQ [] = ⟨[], []⟩ := by
  simp [Spec.parseCQ, Spec.parseItem, splitBy_nil]

theorem group_items (k : ℕ) :
    Spec.splitBy .endItem (((groups w).map fun d => (segP w 4 d).map (τ w)).getD k []) =
      (itemsOf w k).map fun e => (segP w 3 e).map (τ w) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, itemsOf]
  rcases (groups w)[k]? with _ | g
  · simp [splitBy_nil]
  · simp only [Option.map_some, Option.getD_some]
    exact splitBy_segP w 3 (by norm_num) le_rfl g

/-- **The parse of a word, by positions.** -/
theorem parse_eq : Spec.parse w =
    { query := cqAt w (firstItem w 0), candidate := cqAt w (firstItem w 1),
      pos := (itemsOf w 2).map (exAt w), neg := (itemsOf w 3).map (exAt w) } := by
  have hcq : ∀ k, Spec.parseCQ ((Spec.splitBy .endItem
      (((groups w).map fun d => (segP w 4 d).map (τ w)).getD k [])).headD []) = cqAt w (firstItem w k) := by
    intro k
    rw [group_items, firstItem]
    unfold itemsOf
    rcases (groups w)[k]? with _ | g
    · simp [cqAt, parseCQ_nil]
    · simp only [Option.map_some, Option.getD_some, Option.bind_some]
      rcases kids w 3 g with _ | ⟨e, es⟩
      · simp [cqAt, parseCQ_nil]
      · simp [cqAt, Spec.parseCQ, parseItem_segP]
  have hex : ∀ k, (Spec.splitBy .endItem
      (((groups w).map fun d => (segP w 4 d).map (τ w)).getD k [])).map Spec.parseEx =
      (itemsOf w k).map (exAt w) := by
    intro k
    rw [group_items, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp [Spec.parseEx, parseItem_segP, exAt]
  simp only [Spec.parse, splitBy_groups]
  rw [hcq 0, hcq 1, hex 2, hex 3]

end WPos

end PF
