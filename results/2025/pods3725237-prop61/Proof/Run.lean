import Proof.Auto
import Mathlib

/-! # Runs of automata and the scan of a block -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Runs -/

section Runs

variable {α S : Type} (M : NFA α S)

/-- `t` is reachable from `s` reading `w`. -/
def Reach (s : S) (w : List α) (t : S) : Prop := t ∈ M.evalFrom {s} w

variable {M}

@[simp] theorem reach_nil {s t : S} : Reach M s [] t ↔ s = t := by
  simp [Reach, eq_comm]

theorem reach_cons {s t : S} {a : α} {w : List α} :
    Reach M s (a :: w) t ↔ ∃ s', s' ∈ M.step s a ∧ Reach M s' w t := by
  simp only [Reach, NFA.evalFrom_cons, NFA.stepSet_singleton]
  rw [NFA.mem_evalFrom_iff_exists]

theorem reach_append {s t : S} {w w' : List α} :
    Reach M s (w ++ w') t ↔ ∃ m, Reach M s w m ∧ Reach M m w' t := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    simp only [List.cons_append, reach_cons, ih]
    constructor
    · rintro ⟨s', h1, m, h2, h3⟩; exact ⟨m, ⟨s', h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨s', h1, h2⟩, h3⟩; exact ⟨s', h1, m, h2, h3⟩

theorem reach_single {s t : S} {a : α} : Reach M s [a] t ↔ t ∈ M.step s a := by
  simp [reach_cons]

theorem mem_accepts_iff {w : List α} :
    w ∈ M.accepts ↔ ∃ s ∈ M.start, ∃ t ∈ M.accept, Reach M s w t := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨s, hs, h'⟩ := NFA.mem_evalFrom_iff_exists.mp h
    exact ⟨s, hs, t, ht, h'⟩
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨s, hs, h⟩⟩

end Runs

/-! ### The scan order -/

section Scan

variable {B : Type} [Language.wtile.Structure B]

/-- A list of all elements, strictly decreasing in the instance's order. -/
structure IsScan (es : List B) : Prop where
  nodup : es.Nodup
  mem : ∀ x, x ∈ es
  sorted : es.Pairwise (fun a b => WTLe b a)

theorem exists_scan [Finite B] (hlin : IsLinOrd (WTLe (A := B))) : ∃ es : List B, IsScan es := by
  classical
  have := Fintype.ofFinite B
  let r : B → B → Prop := fun a b => WTLe b a
  have : IsTrans B r := ⟨fun a b c h1 h2 => hlin.2.1 _ _ _ h2 h1⟩
  have : Std.Antisymm r := ⟨fun a b h1 h2 => hlin.2.2.1 _ _ h2 h1⟩
  have : Std.Total r := ⟨fun a b => hlin.2.2.2 b a⟩
  exact ⟨Finset.univ.sort r, Finset.sort_nodup _ _, fun x => by simp,
    Finset.pairwise_sort _ _⟩

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
include hs hlin

theorem IsScan.lt_of_split {p r : List B} {x y : B} (h : es = p ++ x :: r) (hy : y ∈ r) :
    WTLe y x ∧ y ≠ x := by
  have hp := hs.sorted
  have hn := hs.nodup
  rw [h] at hp hn
  rw [List.pairwise_append] at hp
  have h1 := (List.pairwise_cons.mp hp.2.1).1 y hy
  rw [List.nodup_append] at hn
  have h2 := (List.pairwise_cons.mp (List.nodup_iff_pairwise_ne.mp hn.2.1)).1 y hy
  exact ⟨h1, fun h => h2 h.symm⟩

theorem IsScan.wsucc_split {p r : List B} {x y : B} (h : es = p ++ x :: y :: r) :
    Cond.WSucc y x := by
  have hxy := hs.lt_of_split hlin h (List.mem_cons_self)
  refine ⟨hxy.1, hxy.2, fun z h1 h2 => ?_⟩
  have hz := hs.mem z
  rw [h] at hz
  rcases List.mem_append.mp hz with hz | hz
  · -- `z` comes before `x`
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hz
    have := hs.lt_of_split hlin (p := p1) (x := z) (y := x) (r := p2 ++ x :: y :: r)
      (by rw [h]; simp) (by simp)
    exact Or.inr (hlin.2.2.1 _ _ h2 this.1)
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr rfl
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · have := hs.lt_of_split hlin (p := p ++ [x]) (x := y) (r := r) (by rw [h]; simp) hz
      exact Or.inl (hlin.2.2.1 _ _ this.1 h1)

theorem IsScan.wsucc_unique {p r : List B} {x y y' : B} (h : es = p ++ x :: y :: r)
    (hy' : Cond.WSucc y' x) : y' = y := by
  have hxy := hs.lt_of_split hlin h (List.mem_cons_self)
  obtain ⟨h1, h2, h3⟩ := hy'
  have hz := hs.mem y'
  rw [h] at hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hz
    have := hs.lt_of_split hlin (p := p1) (x := y') (y := x) (r := p2 ++ x :: y :: r)
      (by rw [h]; simp) (by simp)
    exact absurd (hlin.2.2.1 _ _ h1 this.1) h2
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact absurd rfl h2
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · have := hs.lt_of_split hlin (p := p ++ [x]) (x := y) (r := r) (by rw [h]; simp) hz
      rcases h3 y this.1 hxy.1 with h4 | h4
      · exact h4.symm
      · exact absurd h4 hxy.2

theorem IsScan.head_iff {y : B} {r : List B} (h : es = y :: r) (y' : B) :
    (∀ z, WTLe z y') ↔ y' = y := by
  constructor
  · intro hy'
    have hz := hs.mem y'
    rw [h] at hz
    rcases List.mem_cons.mp hz with hz | hz
    · exact hz
    · have := hs.lt_of_split hlin (p := []) h hz
      exact absurd (hlin.2.2.1 _ _ this.1 (hy' y)) this.2
  · rintro rfl z
    have hz := hs.mem z
    rw [h] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hlin.1 _
    · exact (hs.lt_of_split hlin (p := []) h hz).1

theorem IsScan.last_iff {p : List B} {y : B} (h : es = p ++ [y]) (y' : B) :
    (∀ z, WTLe y' z) ↔ y' = y := by
  constructor
  · intro hy'
    have hz := hs.mem y'
    rw [h] at hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hz
      have := hs.lt_of_split hlin (p := p1) (x := y') (y := y) (r := p2 ++ [y]) (by rw [h]; simp)
        (by simp)
      exact absurd (hlin.2.2.1 _ _ (hy' y) this.1).symm this.2
    · exact List.mem_singleton.mp hz
  · rintro rfl z
    have hz := hs.mem z
    rw [h] at hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hz
      exact (hs.lt_of_split hlin (p := p1) (x := z) (y := y') (r := p2 ++ [y']) (by rw [h]; simp)
        (by simp)).1
    · rw [List.mem_singleton.mp hz]; exact hlin.1 _

theorem IsScan.mem_prefix_iff {p q : List B} {r : B} (h : es = p ++ r :: q) (z : B) :
    z ∈ p ↔ WTLe r z ∧ z ≠ r := by
  constructor
  · intro hz
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hz
    have := hs.lt_of_split hlin (p := p1) (x := z) (y := r) (r := p2 ++ r :: q)
      (by rw [h]; simp) (by simp)
    exact ⟨this.1, fun h' => this.2 h'.symm⟩
  · rintro ⟨h1, h2⟩
    have hz := hs.mem z
    rw [h] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl h2
      · have := hs.lt_of_split hlin h hz
        exact absurd (hlin.2.2.1 _ _ this.1 h1) h2

theorem IsScan.mem_suffix_iff {p q : List B} {r : B} (h : es = p ++ r :: q) (z : B) :
    z ∈ q ↔ WTLe z r ∧ z ≠ r := by
  constructor
  · intro hz
    exact hs.lt_of_split hlin h hz
  · rintro ⟨h1, h2⟩
    have hz := hs.mem z
    rw [h] at hz
    rcases List.mem_append.mp hz with hz | hz
    · have := (hs.mem_prefix_iff hlin h z).mp hz
      exact absurd (hlin.2.2.1 _ _ h1 this.1) h2
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl h2
      · exact hz

omit hs hlin

/-- The cells of a block, in scan order. -/
def cellWord (es : List B) (c : B → Bool × Bool) : List (Fin 8) :=
  es.map fun y => cellL (c y).1 (c y).2

/-- A run of a block scanner along a list of positions. -/
def ChainR {κ : Type} (R : κ × B → B → Bool × Bool → κ × B → Prop) (c : B → Bool × Bool) :
    κ × B → List B → κ × B → Prop
  | x, [], x' => x = x'
  | x, y :: l, x' => ∃ x1, R x y (c y) x1 ∧ ChainR R c x1 l x'

@[simp] theorem chainR_nil {κ : Type} (R : κ × B → B → Bool × Bool → κ × B → Prop) c x x' :
    ChainR R c x [] x' ↔ x = x' := Iff.rfl

theorem chainR_cons {κ : Type} (R : κ × B → B → Bool × Bool → κ × B → Prop) c x y l x' :
    ChainR R c x (y :: l) x' ↔ ∃ x1, R x y (c y) x1 ∧ ChainR R c x1 l x' := Iff.rfl

theorem chainR_append {κ : Type} (R : κ × B → B → Bool × Bool → κ × B → Prop) c x l l' x' :
    ChainR R c x (l ++ l') x' ↔ ∃ m, ChainR R c x l m ∧ ChainR R c m l' x' := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    simp only [List.cons_append, chainR_cons, ih]
    constructor
    · rintro ⟨x1, h1, m, h2, h3⟩; exact ⟨m, ⟨x1, h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨x1, h1, h2⟩, h3⟩; exact ⟨x1, h1, m, h2, h3⟩

include hs hlin in
/-- **Scanning a block.** -/
theorem scan_block (M : NFA (Fin 8) (StTag × B × B)) {κ : Type} (T : κ → StTag)
    (R : κ × B → B → Bool × Bool → κ × B → Prop)
    (h1 : ∀ k sl cur b m t, t ∈ M.step (T k, sl, cur) (cellL b m) ↔
      ∃ x y, t = (T x.1, x.2, y) ∧ Cond.WSucc y cur ∧ R (k, sl) y (b, m) x)
    (s0 : StTag × B × B) (R0 : B → Bool × Bool → κ × B → Prop)
    (h0 : ∀ b m t, t ∈ M.step s0 (cellL b m) ↔
      ∃ x y, t = (T x.1, x.2, y) ∧ (∀ z, WTLe z y) ∧ R0 y (b, m) x)
    {y0 : B} {rest : List B} (hes : es = y0 :: rest) (c : B → Bool × Bool) (t : StTag × B × B) :
    Reach M s0 (cellWord es c) t ↔
      ∃ x0 x, R0 y0 (c y0) x0 ∧ ChainR R c x0 rest x ∧
        t = (T x.1, x.2, (y0 :: rest).getLast (List.cons_ne_nil _ _)) := by
  have inner : ∀ (r p : List B) (prev : B), es = p ++ prev :: r → ∀ k sl t,
      Reach M (T k, sl, prev) (r.map fun y => cellL (c y).1 (c y).2) t ↔
        ∃ x, ChainR R c (k, sl) r x ∧ t = (T x.1, x.2, (prev :: r).getLast (List.cons_ne_nil _ _)) := by
    intro r
    induction r with
    | nil =>
      intro p prev _ k sl t
      simp only [List.map_nil, reach_nil, chainR_nil, List.getLast_singleton]
      constructor
      · rintro rfl; exact ⟨(k, sl), rfl, rfl⟩
      · rintro ⟨x, rfl, rfl⟩; rfl
    | cons y r ih =>
      intro p prev hp k sl t
      simp only [List.map_cons, reach_cons, h1, chainR_cons]
      constructor
      · rintro ⟨s', ⟨x, y', rfl, hsucc, hR⟩, hrest⟩
        have := hs.wsucc_unique hlin hp hsucc
        subst this
        obtain ⟨x', hc, rfl⟩ := (ih (p ++ [prev]) y' (by rw [hp]; simp) x.1 x.2 t).mp hrest
        exact ⟨x', ⟨x, hR, hc⟩, by simp⟩
      · rintro ⟨x', ⟨x, hR, hc⟩, rfl⟩
        refine ⟨(T x.1, x.2, y), ⟨x, y, rfl, hs.wsucc_split hlin hp, hR⟩, ?_⟩
        rw [ih (p ++ [prev]) y (by rw [hp]; simp) x.1 x.2]
        exact ⟨x', hc, by simp⟩
  rw [cellWord, hes, List.map_cons, reach_cons]
  simp only [h0]
  constructor
  · rintro ⟨s', ⟨x0, y, rfl, hfirst, hR0⟩, hrest⟩
    rw [hs.head_iff hlin hes] at hfirst
    subst hfirst
    obtain ⟨x, hc, rfl⟩ := (inner rest [] y (by simpa using hes) x0.1 x0.2 t).mp hrest
    exact ⟨x0, x, hR0, hc, rfl⟩
  · rintro ⟨x0, x, hR0, hc, rfl⟩
    refine ⟨(T x0.1, x0.2, y0), ⟨x0, y0, rfl, (hs.head_iff hlin hes y0).mpr rfl, hR0⟩, ?_⟩
    exact (inner rest [] y0 (by simpa using hes) x0.1 x0.2 _).mpr ⟨x, hc, rfl⟩

theorem chainR_congr {κ : Type} (R : κ × B → B → Bool × Bool → κ × B → Prop)
    {c c' : B → Bool × Bool} : ∀ (l : List B), (∀ y ∈ l, c y = c' y) →
      ∀ x x', ChainR R c x l x' ↔ ChainR R c' x l x'
  | [], _, x, x' => Iff.rfl
  | y :: l, h, x, x' => by
    simp only [chainR_cons, h y List.mem_cons_self,
      chainR_congr R l (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem map_cell_congr {c c' : B → Bool × Bool} (l : List B) (h : ∀ y ∈ l, c y = c' y) :
    l.map (fun y => cellL (c y).1 (c y).2) = l.map (fun y => cellL (c' y).1 (c' y).2) :=
  List.map_congr_left fun y hy => by rw [h y hy]

include hs hlin in
/-- **Parsing a block**: a run from a block start that leaves the block, or ends at its last
position, reads exactly the cells of a block. -/
theorem parse_block (M : NFA (Fin 8) (StTag × B × B)) {κ : Type} (T : κ → StTag)
    (R : κ × B → B → Bool × Bool → κ × B → Prop)
    (h1 : ∀ k sl cur b m t, t ∈ M.step (T k, sl, cur) (cellL b m) ↔
      ∃ x y, t = (T x.1, x.2, y) ∧ Cond.WSucc y cur ∧ R (k, sl) y (b, m) x)
    (hnc : ∀ k sl cur ℓ t, isCell ℓ = false → t ∈ M.step (T k, sl, cur) ℓ → ∀ z, WTLe cur z)
    (s0 : StTag × B × B) (R0 : B → Bool × Bool → κ × B → Prop)
    (h0 : ∀ b m t, t ∈ M.step s0 (cellL b m) ↔
      ∃ x y, t = (T x.1, x.2, y) ∧ (∀ z, WTLe z y) ∧ R0 y (b, m) x)
    (hnc0 : ∀ ℓ t, isCell ℓ = false → t ∉ M.step s0 ℓ)
    {y0 : B} {rest : List B} (hes : es = y0 :: rest) {w : List (Fin 8)} {t : StTag × B × B}
    (hR : Reach M s0 w t) (hw : w ≠ []) (ht : (∀ k, t.1 ≠ T k) ∨ ∀ z, WTLe t.2.2 z) :
    ∃ c w' x0 x, w = cellWord es c ++ w' ∧ R0 y0 (c y0) x0 ∧ ChainR R c x0 rest x ∧
      Reach M (T x.1, x.2, (y0 :: rest).getLast (List.cons_ne_nil _ _)) w' t := by
  classical
  have hnd := hs.nodup
  have inner : ∀ (r p : List B) (prev : B), es = p ++ prev :: r → ∀ k sl w,
      Reach M (T k, sl, prev) w t →
      ∃ c w' x, w = r.map (fun y => cellL (c y).1 (c y).2) ++ w' ∧ ChainR R c (k, sl) r x ∧
        Reach M (T x.1, x.2, (prev :: r).getLast (List.cons_ne_nil _ _)) w' t := by
    intro r
    induction r with
    | nil =>
      intro p prev _ k sl w hR
      exact ⟨fun _ => (false, false), w, (k, sl), by simp, rfl, by simpa using hR⟩
    | cons y r ih =>
      intro p prev hp k sl w hR
      have hlt := hs.lt_of_split hlin hp (List.mem_cons_self)
      cases w with
      | nil =>
        rw [reach_nil] at hR
        subst hR
        rcases ht with ht | ht
        · exact absurd rfl (ht k)
        · exact absurd (hlin.2.2.1 _ _ hlt.1 (ht y)) hlt.2
      | cons ℓ w =>
        rw [reach_cons] at hR
        obtain ⟨s', hs', hR'⟩ := hR
        cases hc : isCell ℓ
        · exact absurd (hlin.2.2.1 _ _ hlt.1 (hnc k sl prev ℓ s' hc hs' y)) hlt.2
        · rw [eq_cellL hc, h1] at hs'
          obtain ⟨x1, y', rfl, hsucc, hR1⟩ := hs'
          have := hs.wsucc_unique hlin hp hsucc
          subst this
          obtain ⟨c', w', x, hw', hc', hR''⟩ :=
            ih (p ++ [prev]) y' (by rw [hp]; simp) x1.1 x1.2 w hR'
          have hy : y' ∉ r := by
            have := hnd
            rw [hp] at this
            simp only [List.nodup_append, List.nodup_cons] at this
            exact this.2.1.2.1
          refine ⟨Function.update c' y' (bitOf ℓ, markOf ℓ), w', x, ?_, ?_, ?_⟩
          · rw [hw', List.map_cons, Function.update_self,
              map_cell_congr (c := Function.update c' y' (bitOf ℓ, markOf ℓ)) (c' := c') r
                (fun z hz => Function.update_of_ne (fun (h : z = y') => hy (h ▸ hz)) _ _)]
            rw [← eq_cellL hc]; rfl
          · rw [chainR_cons]
            refine ⟨x1, by rw [Function.update_self]; exact hR1, ?_⟩
            exact (chainR_congr R r (fun z hz => Function.update_of_ne
              (fun (h : z = y') => hy (h ▸ hz)) _ _) _ _).mpr hc'
          · simpa using hR''
  cases w with
  | nil => exact absurd rfl hw
  | cons ℓ w =>
    rw [reach_cons] at hR
    obtain ⟨s', hs', hR'⟩ := hR
    cases hc : isCell ℓ
    · exact absurd hs' (hnc0 ℓ s' hc)
    · rw [eq_cellL hc, h0] at hs'
      obtain ⟨x0, y', rfl, hfirst, hR0⟩ := hs'
      rw [hs.head_iff hlin hes] at hfirst
      subst hfirst
      obtain ⟨c', w', x, hw', hc', hR''⟩ := inner rest [] y' (by simpa using hes) x0.1 x0.2 w hR'
      have hy : y' ∉ rest := by
        have := hnd; rw [hes] at this; exact (List.nodup_cons.mp this).1
      refine ⟨Function.update c' y' (bitOf ℓ, markOf ℓ), w', x0, x, ?_, ?_, ?_, hR''⟩
      · rw [cellWord, hes, hw', List.map_cons, Function.update_self,
          map_cell_congr (c := Function.update c' y' (bitOf ℓ, markOf ℓ)) (c' := c') rest
            (fun z hz => Function.update_of_ne (fun (h : z = y') => hy (h ▸ hz)) _ _)]
        rw [← eq_cellL hc]; rfl
      · rw [Function.update_self]; exact hR0
      · exact (chainR_congr R rest (fun z hz => Function.update_of_ne
          (fun (h : z = y') => hy (h ▸ hz)) _ _) _ _).mpr hc'

/-- A block: whether it starts a row, and its cells (address bit, tile mark). -/
abbrev Blk (B : Type) := Bool × (B → Bool × Bool)

/-- The start letter of a block. -/
def startL (h : Bool) : Fin 8 := if h then LH else LD

/-- The word of a block. -/
def blkWord (es : List B) (b : Blk B) : List (Fin 8) := startL b.1 :: cellWord es b.2

/-- The word of a list of blocks. -/
def blksWord (es : List B) (l : List (Blk B)) : List (Fin 8) := l.flatMap (blkWord es)

@[simp] theorem blksWord_nil (es : List B) : blksWord es [] = [] := rfl
@[simp] theorem blksWord_cons (es : List B) (b : Blk B) (l : List (Blk B)) :
    blksWord es (b :: l) = blkWord es b ++ blksWord es l := rfl
theorem blksWord_append (es : List B) (l l' : List (Blk B)) :
    blksWord es (l ++ l') = blksWord es l ++ blksWord es l' := by
  simp [blksWord]

@[simp] theorem startL_true : startL true = LH := rfl
@[simp] theorem startL_false : startL false = LD := rfl

end Scan

end Proof
