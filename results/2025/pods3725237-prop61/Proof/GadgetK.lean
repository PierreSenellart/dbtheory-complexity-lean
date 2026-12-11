import Proof.Steps
import Proof.Interp

/-! # The automaton `K`: one block -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B]

/-- The control of `K` inside a block: tile mark seen, all digits one so far, accepting tile seen
in the row. -/
abbrev KC := Bool × Bool × Bool

/-- Reading one cell in `K`. -/
def RK (r0 f : Bool) : KC × B → B → Bool × Bool → KC × B → Prop
  | ((km, on, a), sl), y, (b, m), ((km', on', a'), sl') =>
    (b = true → WTDig y) ∧ (f = false ∨ b = false) ∧
    (on' = true ↔ on = true ∧ (WTDig y → b = true)) ∧
    (if m = true then km = false ∧ km' = true ∧ WTTile y ∧
        (if f = true then WTEdgeL y else WTHoriz sl y) ∧ (r0 = true → f = true → WTStart y) ∧
        sl' = y ∧ (a' = true ↔ a = true ∨ WTAcc y)
      else km' = km ∧ a' = a ∧ sl' = sl)

theorem cellK_eval (r0 f mk on a b m mk' on' a' : Bool) (w : Fin 5 → B) :
    (cellK r0 f mk on a b m mk' on' a').eval w ↔
      RK r0 f ((mk, on, a), w 1) (w 4) (b, m) ((mk', on', a'), w 3) := by
  cases m <;> cases f <;> cases on' <;> cases a' <;> cases b <;> cases mk' <;> cases mk <;>
    cases a <;> cases on <;> simp [cellK, RK]

/-- The block behaviour of `K` along a list of positions. -/
def PhiK (r0 f : Bool) (c : B → Bool × Bool) (l : List B) (km on a : Bool) (sl : B)
    (km' on' a' : Bool) (sl' : B) : Prop :=
  (∀ y ∈ l, (c y).1 = true → WTDig y) ∧ (f = true → ∀ y ∈ l, (c y).1 = false) ∧
  (on' = true ↔ on = true ∧ ∀ y ∈ l, WTDig y → (c y).1 = true) ∧
  ((∀ y ∈ l, (c y).2 = false) ∧ km' = km ∧ a' = a ∧ sl' = sl ∨
    ∃ t ∈ l, (c t).2 = true ∧ (∀ y ∈ l, (c y).2 = true → y = t) ∧ km = false ∧ km' = true ∧
      WTTile t ∧ (if f = true then WTEdgeL t else WTHoriz sl t) ∧
      (r0 = true → f = true → WTStart t) ∧ sl' = t ∧ (a' = true ↔ a = true ∨ WTAcc t))

theorem chainK_iff (r0 f : Bool) (c : B → Bool × Bool) :
    ∀ (l : List B), l.Nodup → ∀ (km on a : Bool) (sl : B) (km' on' a' : Bool) (sl' : B),
      ChainR (RK r0 f) c ((km, on, a), sl) l ((km', on', a'), sl') ↔
        PhiK r0 f c l km on a sl km' on' a' sl' := by
  classical
  intro l
  induction l with
  | nil =>
    intro _ km on a sl km' on' a' sl'
    simp only [chainR_nil, PhiK, List.not_mem_nil, false_and, exists_false, or_false,
      IsEmpty.forall_iff, implies_true, and_true, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩; simp
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h2.symm, ?_, h3.symm⟩, h4.symm⟩
      cases on <;> cases on' <;> simp_all
  | cons y l ih =>
    intro hnd km on a sl km' on' a' sl'
    have hy : y ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨⟨km1, on1, a1⟩, sl1⟩, hR, hc⟩
      rw [ih hl] at hc
      obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hR
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro z hz hb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hr1 hb
        · exact hc1 z hz hb
      · intro hf z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · rcases hr2 with h | h
          · simp [h] at hf
          · exact h
        · exact hc2 hf z hz
      · rw [hc3, hr3]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun z hz hd => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h2 hd
          · exact h3 z hz hd
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 y List.mem_cons_self⟩, fun z hz => h2 z (List.mem_cons_of_mem _ hz)⟩
      · cases hm : (c y).2
        · rw [hm] at hr4
          simp only [Bool.false_eq_true, ↓reduceIte] at hr4
          obtain ⟨rfl, rfl, rfl⟩ := hr4
          rcases hc4 with ⟨h1, h2, h3, h4⟩ | ⟨t, ht, h1, h2, h3, h4⟩
          · left
            refine ⟨fun z hz => ?_, h2, h3, h4⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hm
            · exact h1 z hz
          · right
            refine ⟨t, List.mem_cons_of_mem _ ht, h1, fun z hz hz' => ?_, h3, h4⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · simp [hm] at hz'
            · exact h2 z hz hz'
        · rw [hm] at hr4
          simp only [↓reduceIte] at hr4
          obtain ⟨h1, rfl, h3, h4, h5, hsl, h7⟩ := hr4
          rcases hc4 with ⟨h1', rfl, rfl, rfl⟩ | ⟨t, ht, -, -, h, -⟩
          · right
            refine ⟨y, List.mem_cons_self, hm, fun z hz hz' => ?_, h1, rfl, h3, h4, h5, hsl, h7⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · rfl
            · simp [h1' z hz] at hz'
          · simp at h
    · rintro ⟨h1, h2, h3, h4⟩
      have hb1 : ∀ z ∈ l, (c z).1 = true → WTDig z := fun z hz => h1 z (List.mem_cons_of_mem _ hz)
      have hb2 : f = true → ∀ z ∈ l, (c z).1 = false :=
        fun hf z hz => h2 hf z (List.mem_cons_of_mem _ hz)
      have hr1 : (c y).1 = true → WTDig y := h1 y List.mem_cons_self
      have hr2 : f = false ∨ (c y).1 = false := by
        cases hf : f
        · exact Or.inl rfl
        · exact Or.inr (h2 hf y List.mem_cons_self)
      let on1 := on && decide (WTDig y → (c y).1 = true)
      have hon1 : on1 = true ↔ on = true ∧ (WTDig y → (c y).1 = true) := by
        simp only [on1, Bool.and_eq_true, decide_eq_true_eq]
      have hon : on' = true ↔ on1 = true ∧ ∀ z ∈ l, WTDig z → (c z).1 = true := by
        rw [h3, hon1]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 y List.mem_cons_self⟩, fun z hz => h2 z (List.mem_cons_of_mem _ hz)⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun z hz hd => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h2 hd
          · exact h3 z hz hd
      cases hm : (c y).2
      · -- no mark at `y`
        refine ⟨((km, on1, a), sl), ⟨hr1, hr2, hon1, by simp [hm]⟩, ?_⟩
        rw [ih hl]
        refine ⟨hb1, hb2, hon, ?_⟩
        rcases h4 with ⟨h5, h6, h7, h8⟩ | ⟨t, ht, h5, h6, h7, h8⟩
        · exact Or.inl ⟨fun z hz => h5 z (List.mem_cons_of_mem _ hz), h6, h7, h8⟩
        · right
          rcases List.mem_cons.mp ht with rfl | ht
          · simp [hm] at h5
          · exact ⟨t, ht, h5, fun z hz => h6 z (List.mem_cons_of_mem _ hz), h7, h8⟩
      · -- the mark is at `y`
        rcases h4 with ⟨h5, -⟩ | ⟨t, ht, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        · simp [h5 y List.mem_cons_self] at hm
        · have hty : t = y := (h6 y List.mem_cons_self hm).symm
          subst hty
          refine ⟨((true, on1, a'), t), ⟨hr1, hr2, hon1, ?_⟩, ?_⟩
          · rw [ite_cond_eq_true _ _ (eq_true hm)]
            exact ⟨h7, rfl, h9, h10, h11, rfl, h13⟩
          · rw [ih hl]
            refine ⟨hb1, hb2, hon, Or.inl ⟨fun z hz => ?_, h8, rfl, h12⟩⟩
            cases hz' : (c z).2
            · rfl
            · exact absurd (h6 z (List.mem_cons_of_mem _ hz) hz' ▸ hz) hy

/-! ### One step of `K` -/

section KStep

variable [Finite B] [Nonempty B] (yo : B)

/-- In-block tags of `K`. -/
def TK (r0 f : Bool) (k : KC) : StTag := .K (.blk r0 f k.1 k.2.1 k.2.2)

theorem kstep_cell (r0 f : Bool) (k : KC) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .K yo).step (TK r0 f k, sl, cur) (cellL b m) ↔
      ∃ x y, t = (TK r0 f x.1, x.2, y) ∧ Cond.WSucc y cur ∧ RK r0 f (k, sl) y (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [TK, step_K]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ
    subst hσ
    cases s' <;> simp [kStep] at hev
    rename_i r0' f' mk' on' a'
    obtain ⟨⟨⟨-, rfl⟩, rfl⟩, hsucc, hev⟩ := hev
    rw [cellK_eval] at hev
    exact ⟨((mk', on', a'), t1), t2, rfl, hsucc, hev⟩
  · rintro ⟨⟨⟨mk', on', a'⟩, sl'⟩, y, ht, hsucc, hR⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    refine ⟨.blk r0 f mk' on' a', rfl, ?_⟩
    simp only [kStep, Cond.eval_and, Cond.eval_bc, Cond.eval_nxt, cellK_eval]
    refine ⟨by simp, by simpa using hsucc, ?_⟩
    simpa using hR

theorem kstep_noncell (r0 f : Bool) (k : KC) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA .K yo).step (TK r0 f k, sl, cur) ℓ) :
    ∀ z, WTLe cur z := by
  rw [TK, step_K] at h
  obtain ⟨s', -, hev⟩ := h
  cases s' <;> simp [kStep, hc] at hev
  · exact hev.2.1
  · rcases hev with h | h
    · exact h.2.1
    · exact h.2.1

theorem kstep_start (r0 f a0 : Bool) (sl0 : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .K yo).step (.K (.bs r0 f a0), sl0, m0 B) (cellL b m) ↔
      ∃ x y, t = (TK r0 f x.1, x.2, y) ∧ (∀ z, WTLe z y) ∧
        RK r0 f ((false, true, a0), sl0) y (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_K]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ
    subst hσ
    cases s' <;> simp [kStep] at hev
    rename_i r0' f' mk' on' a'
    obtain ⟨⟨⟨-, rfl⟩, rfl⟩, ⟨-, hlast⟩, hev⟩ := hev
    rw [cellK_eval] at hev
    exact ⟨((mk', on', a'), t1), t2, rfl, hlast, hev⟩
  · rintro ⟨⟨⟨mk', on', a'⟩, sl'⟩, y, ht, hlast, hR⟩
    simp only [Prod.mk.injEq, TK] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    refine ⟨.blk r0 f mk' on' a', rfl, ?_⟩
    simp only [kStep, Cond.eval_and, Cond.eval_bc, Cond.eval_nxt, cellK_eval]
    refine ⟨by simp, ⟨fun z => m0_le z, by simpa using hlast⟩, ?_⟩
    simpa using hR

theorem kstep_start_noncell (r0 f a0 : Bool) (sl0 : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) : t ∉ (semNFA .K yo).step (.K (.bs r0 f a0), sl0, m0 B) ℓ := by
  rw [step_K]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [kStep, hc] at hev

end KStep

/-! ### One block of `K` -/

section KBlock

variable [Finite B] [Nonempty B] {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
  {y0 : B} {rest : List B} (hes : es = y0 :: rest) (yo : B)
include hs hlin hes

theorem kblock (r0 f a0 : Bool) (sl0 : B) (c : B → Bool × Bool) (t : StTag × B × B) :
    Reach (semNFA .K yo) (.K (.bs r0 f a0), sl0, m0 B) (cellWord es c) t ↔
      ∃ km on a sl, t = (.K (.blk r0 f km on a), sl, (y0 :: rest).getLast (List.cons_ne_nil _ _)) ∧
        PhiK r0 f c es false true a0 sl0 km on a sl := by
  rw [scan_block hs hlin (semNFA .K yo) (TK r0 f) (RK r0 f) (kstep_cell yo r0 f) _ _
    (kstep_start yo r0 f a0 sl0) hes]
  constructor
  · rintro ⟨x0, ⟨⟨km, on, a⟩, sl⟩, h0, hc, rfl⟩
    refine ⟨km, on, a, sl, rfl, ?_⟩
    rw [← chainK_iff r0 f c es hs.nodup, hes, chainR_cons]
    exact ⟨x0, h0, hc⟩
  · rintro ⟨km, on, a, sl, rfl, hphi⟩
    rw [← chainK_iff r0 f c es hs.nodup, hes, chainR_cons] at hphi
    obtain ⟨x0, h0, hc⟩ := hphi
    exact ⟨x0, ((km, on, a), sl), h0, hc, rfl⟩

theorem kblock_parse (r0 f a0 : Bool) (sl0 : B) {w : List (Fin 8)} {t : StTag × B × B}
    (hR : Reach (semNFA .K yo) (.K (.bs r0 f a0), sl0, m0 B) w t) (hw : w ≠ [])
    (ht : ∀ k, t.1 ≠ TK r0 f k) :
    ∃ c w' km on a sl, w = cellWord es c ++ w' ∧ PhiK r0 f c es false true a0 sl0 km on a sl ∧
      Reach (semNFA .K yo) (.K (.blk r0 f km on a), sl,
        (y0 :: rest).getLast (List.cons_ne_nil _ _)) w' t := by
  obtain ⟨c, w', x0, ⟨⟨km, on, a⟩, sl⟩, hw', h0, hc, hR'⟩ :=
    parse_block hs hlin (semNFA .K yo) (TK r0 f) (RK r0 f) (kstep_cell yo r0 f)
      (kstep_noncell yo r0 f) _ _ (kstep_start yo r0 f a0 sl0) (kstep_start_noncell yo r0 f a0 sl0)
      hes hR hw (Or.inl ht)
  refine ⟨c, w', km, on, a, sl, hw', ?_, hR'⟩
  rw [← chainK_iff r0 f c es hs.nodup, hes, chainR_cons]
  exact ⟨x0, h0, hc⟩

end KBlock

/-! ### Between blocks, and the language of `K` -/

section KWord

variable [Finite B] [Nonempty B] {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
  {y0 : B} {rest : List B} (hes : es = y0 :: rest) (yo : B)

omit [Finite B] [Nonempty B] in
include hlin in
theorem no_wsucc_last {last y : B} (hlast : ∀ z, WTLe last z) : ¬ Cond.WSucc y last := by
  rintro ⟨h1, h2, -⟩
  exact h2 (hlin.2.2.1 _ _ h1 (hlast y))

include hlin in
theorem kstep_end (r0 f km on a : Bool) (sl last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) :
    t ∈ (semNFA .K yo).step (.K (.blk r0 f km on a), sl, last) ℓ ↔
      (ℓ = LD ∧ km = true ∧ on = false ∧ t = (.K (.bs r0 false a), sl, m0 B)) ∨
      (ℓ = LH ∧ km = true ∧ on = true ∧ WTEdgeR sl ∧ t = (.K (.bs false true false), sl, m0 B)) ∨
      (ℓ = LBang ∧ km = true ∧ on = true ∧ a = true ∧ WTEdgeR sl ∧ t = (.K .fin, m0 B, m0 B)) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_K]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ
    subst hσ
    cases s' <;> simp [kStep, amin_iff] at hev ⊢
    · simp_all [LBang]
    · rename_i r0' f' a'
      rcases hev with ⟨h, -, rfl, rfl⟩ | ⟨h, -, h7, rfl, rfl⟩ <;> simp_all
    · rename_i r0' f' mk' on' a'
      exact absurd hev.2.1 (no_wsucc_last hlin hlast)
  · rintro (⟨rfl, rfl, rfl, ht⟩ | ⟨rfl, rfl, rfl, he, ht⟩ | ⟨rfl, rfl, rfl, rfl, he, ht⟩) <;>
      simp only [Prod.mk.injEq] at ht <;> obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.bs r0 false a, rfl, by simp [kStep, hlast, amin_iff, LD, LH]⟩
    · exact ⟨.bs false true false, rfl, by simp [kStep, hlast, amin_iff, LD, LH, he]⟩
    · exact ⟨.fin, rfl, by simp [kStep, hlast, amin_iff, LBang, he]⟩

theorem kstep_fin (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∉ (semNFA .K yo).step (.K .fin, s1, s2) ℓ := by
  rw [step_K]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [kStep] at hev

theorem reach_kfin {s1 s2 : B} {w : List (Fin 8)} {t : StTag × B × B}
    (h : Reach (semNFA .K yo) (.K .fin, s1, s2) w t) : w = [] := by
  cases w with
  | nil => rfl
  | cons ℓ w =>
    rw [reach_cons] at h
    obtain ⟨s', hs', -⟩ := h
    exact absurd hs' (kstep_fin yo s1 s2 ℓ s')

/-- The rest of a word of `K` after a block. -/
def KRest (es : List B) (r0 a on : Bool) (sl : B) : List (Blk B) → Prop
  | [] => on = true ∧ a = true ∧ WTEdgeR sl
  | (h, c) :: l => (if h = true then on = true ∧ WTEdgeR sl else on = false) ∧
      ∃ on' a' sl', PhiK (r0 && !h) h c es false true (if h = true then false else a) sl
        true on' a' sl' ∧ KRest es (r0 && !h) a' on' sl' l

include hs hlin hes in
theorem krest_sound : ∀ (n : ℕ) (w : List (Fin 8)), w.length < n →
    ∀ (r0 f km on a : Bool) (sl : B),
      Reach (semNFA .K yo) (.K (.blk r0 f km on a), sl, (y0 :: rest).getLast (List.cons_ne_nil _ _))
        w (.K .fin, m0 B, m0 B) →
      km = true ∧ ∃ l, w = blksWord es l ++ [LBang] ∧ KRest es r0 a on sl l := by
  have hlast : ∀ z, WTLe ((y0 :: rest).getLast (List.cons_ne_nil _ _)) z :=
    ((hs.last_iff hlin (p := (y0 :: rest).dropLast) (by rw [hes, List.dropLast_append_getLast]))
      _).mpr rfl
  intro n
  induction n with
  | zero => intro w hw; simp at hw
  | succ n ih =>
    intro w hw r0 f km on a sl hR
    cases w with
    | nil =>
      rw [reach_nil] at hR
      simp at hR
    | cons ℓ w =>
      rw [reach_cons] at hR
      obtain ⟨s', hs', hR'⟩ := hR
      rw [kstep_end hlin yo r0 f km on a sl _ hlast] at hs'
      rcases hs' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, he, rfl⟩ | ⟨rfl, rfl, rfl, rfl, he, rfl⟩
      · -- a block of the same row
        obtain ⟨c, w', km', on', a', sl', rfl, hphi, hR''⟩ :=
          kblock_parse hs hlin hes yo r0 false a sl hR' (by rintro rfl; simp at hR')
            (by intro k; simp [TK])
        obtain ⟨rfl, l, rfl, hl⟩ := ih w' (by simp at hw; omega) _ _ _ _ _ _ hR''
        refine ⟨rfl, (false, c) :: l, by simp [blkWord], ?_⟩
        exact ⟨by simp, on', a', sl', by simpa using hphi, by simpa using hl⟩
      · -- the first block of a new row
        obtain ⟨c, w', km', on', a', sl', rfl, hphi, hR''⟩ :=
          kblock_parse hs hlin hes yo false true false sl hR' (by rintro rfl; simp at hR')
            (by intro k; simp [TK])
        obtain ⟨rfl, l, rfl, hl⟩ := ih w' (by simp at hw; omega) _ _ _ _ _ _ hR''
        refine ⟨rfl, (true, c) :: l, by simp [blkWord], ?_⟩
        exact ⟨by simp [he], on', a', sl', by simpa using hphi, by simpa using hl⟩
      · rw [reach_kfin yo hR']
        exact ⟨rfl, [], by simp, by simp [KRest, he]⟩

include hs hlin hes in
theorem krest_complete : ∀ (l : List (Blk B)) (r0 f on a : Bool) (sl : B), KRest es r0 a on sl l →
    Reach (semNFA .K yo) (.K (.blk r0 f true on a), sl, (y0 :: rest).getLast (List.cons_ne_nil _ _))
      (blksWord es l ++ [LBang]) (.K .fin, m0 B, m0 B) := by
  have hlast : ∀ z, WTLe ((y0 :: rest).getLast (List.cons_ne_nil _ _)) z :=
    ((hs.last_iff hlin (p := (y0 :: rest).dropLast) (by rw [hes, List.dropLast_append_getLast]))
      _).mpr rfl
  intro l
  induction l with
  | nil =>
    rintro r0 f on a sl ⟨rfl, rfl, he⟩
    simp only [blksWord_nil, List.nil_append, reach_single]
    rw [kstep_end hlin yo _ _ _ _ _ _ _ hlast]
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, he, rfl⟩)
  | cons b l ih =>
    rintro r0 f on a sl ⟨hh, on', a', sl', hphi, hl⟩
    obtain ⟨h, c⟩ := b
    simp only [blksWord_cons, blkWord, List.cons_append, List.append_assoc, reach_cons]
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte] at hh
      refine ⟨(.K (.bs r0 false a), sl, m0 B), (kstep_end hlin yo _ _ _ _ _ _ _ hlast _ _).mpr
        (Or.inl ⟨rfl, rfl, hh, rfl⟩), ?_⟩
      rw [reach_append]
      refine ⟨_, (kblock hs hlin hes yo r0 false a sl c _).mpr ⟨true, on', a', sl', rfl, ?_⟩, ?_⟩
      · simpa using hphi
      · exact ih _ _ _ _ _ (by simpa using hl)
    · simp only [↓reduceIte] at hh
      refine ⟨(.K (.bs false true false), sl, m0 B), (kstep_end hlin yo _ _ _ _ _ _ _ hlast _ _).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, hh.1, hh.2, rfl⟩)), ?_⟩
      rw [reach_append]
      refine ⟨_, (kblock hs hlin hes yo false true false sl c _).mpr ⟨true, on', a', sl', rfl, ?_⟩, ?_⟩
      · simpa using hphi
      · exact ih _ _ _ _ _ (by simpa using hl)

end KWord

/-! ### The language of `K` -/

section KAcc

variable [Finite B] [Nonempty B] (yo : B)

theorem kstep_s0 (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .K yo).step (.K .start, s1, s2) ℓ ↔
      ℓ = LDol ∧ s1 = m0 B ∧ s2 = m0 B ∧ t = (.K .dollar, m0 B, m0 B) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_K]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ
    subst hσ
    cases s' <;> simp [kStep, amin_iff] at hev ⊢
    tauto
  · rintro ⟨rfl, rfl, rfl, ht⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨.dollar, rfl, by simp [kStep, amin_iff, m0_le]⟩

theorem kstep_dollar (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .K yo).step (.K .dollar, s1, s2) ℓ ↔
      s1 = m0 B ∧ s2 = m0 B ∧ (ℓ = LBang ∧ t = (.K .fin, m0 B, m0 B) ∨
        ℓ = LH ∧ IsLinOrd (WTLe (A := B)) ∧ t = (.K (.bs true true false), m0 B, m0 B)) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_K]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ
    subst hσ
    cases s' <;> simp [kStep, amin_iff] at hev ⊢
    · tauto
    · rename_i r0 f a
      obtain ⟨⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hev
      simp_all
  · rintro ⟨rfl, rfl, ⟨rfl, ht⟩ | ⟨rfl, hl, ht⟩⟩ <;> simp only [Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.fin, rfl, by simp [kStep, amin_iff, m0_le]⟩
    · exact ⟨.bs true true false, rfl, by simp [kStep, amin_iff, m0_le, hl]⟩

theorem k_start_iff (s : StTag × B × B) : s ∈ (semNFA .K yo).start ↔ s = (.K .start, m0 B, m0 B) := by
  rcases s with ⟨σ, s1, s2⟩
  rw [start_iff]
  cases σ with
  | K t => cases t <;> simp [initCond, pads3, amin_iff]
  | _ => simp [initCond]

theorem k_accept_iff (s : StTag × B × B) : s ∈ (semNFA .K yo).accept ↔ s = (.K .fin, m0 B, m0 B) := by
  rcases s with ⟨σ, s1, s2⟩
  rw [accept_iff]
  cases σ with
  | K t => cases t <;> simp [finalCond, pads3, amin_iff]
  | _ => simp [finalCond]

theorem k_dollar_bang : [LDol, LBang] ∈ (semNFA .K yo).accepts := by
  rw [mem_accepts_iff]
  refine ⟨_, (k_start_iff yo _).mpr rfl, _, (k_accept_iff yo _).mpr rfl, ?_⟩
  rw [reach_cons]
  refine ⟨_, (kstep_s0 yo _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [reach_single, kstep_dollar]
  exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem k_nil : [] ∉ (semNFA .K yo).accepts := by
  rw [mem_accepts_iff]
  rintro ⟨s, hs, t, ht, h⟩
  rw [k_start_iff] at hs
  rw [k_accept_iff] at ht
  rw [reach_nil, hs, ht] at h
  simp at h

theorem k_accepts_nolin (hlin : ¬ IsLinOrd (WTLe (A := B))) (w : List (Fin 8)) :
    w ∈ (semNFA .K yo).accepts ↔ w = [LDol, LBang] := by
  refine ⟨fun h => ?_, fun h => h ▸ k_dollar_bang yo⟩
  rw [mem_accepts_iff] at h
  obtain ⟨s, hs, t, ht, h⟩ := h
  rw [k_start_iff] at hs
  rw [k_accept_iff] at ht
  subst hs ht
  cases w with
  | nil => simp at h
  | cons ℓ w =>
    rw [reach_cons] at h
    obtain ⟨s', hs', h⟩ := h
    rw [kstep_s0] at hs'
    obtain ⟨rfl, -, -, rfl⟩ := hs'
    cases w with
    | nil => simp at h
    | cons ℓ' w =>
      rw [reach_cons] at h
      obtain ⟨s', hs', h⟩ := h
      rw [kstep_dollar] at hs'
      obtain ⟨-, -, ⟨rfl, rfl⟩ | ⟨-, hl, -⟩⟩ := hs'
      · rw [reach_kfin yo h]
      · exact absurd hl hlin

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
  {y0 : B} {rest : List B} (hes : es = y0 :: rest)
include hs hlin hes

/-- **The language of `K`**. -/
theorem k_accepts (w : List (Fin 8)) :
    w ∈ (semNFA .K yo).accepts ↔ w = [LDol, LBang] ∨
      ∃ c l on a sl, w = LDol :: (blkWord es (true, c) ++ blksWord es l ++ [LBang]) ∧
        PhiK true true c es false true false (m0 B) true on a sl ∧ KRest es true a on sl l := by
  constructor
  · intro h
    rw [mem_accepts_iff] at h
    obtain ⟨s, hs0, t, ht, h⟩ := h
    rw [k_start_iff] at hs0
    rw [k_accept_iff] at ht
    subst hs0 ht
    cases w with
    | nil => simp at h
    | cons ℓ w =>
      rw [reach_cons] at h
      obtain ⟨s', hs', h⟩ := h
      rw [kstep_s0] at hs'
      obtain ⟨rfl, -, -, rfl⟩ := hs'
      cases w with
      | nil => simp at h
      | cons ℓ' w =>
        rw [reach_cons] at h
        obtain ⟨s', hs', h⟩ := h
        rw [kstep_dollar] at hs'
        obtain ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := hs'
        · rw [reach_kfin yo h]; exact Or.inl rfl
        · right
          obtain ⟨c, w', km, on, a, sl, rfl, hphi, hR⟩ :=
            kblock_parse hs hlin hes yo true true false (m0 B) h (by rintro rfl; simp at h)
              (by intro k; simp [TK])
          obtain ⟨rfl, l, rfl, hl⟩ := krest_sound hs hlin hes yo (w'.length + 1) w' (by omega)
            _ _ _ _ _ _ hR
          exact ⟨c, l, on, a, sl, by simp [blkWord], hphi, hl⟩
  · rintro (rfl | ⟨c, l, on, a, sl, rfl, hphi, hl⟩)
    · exact k_dollar_bang yo
    · rw [mem_accepts_iff]
      refine ⟨_, (k_start_iff yo _).mpr rfl, _, (k_accept_iff yo _).mpr rfl, ?_⟩
      rw [reach_cons]
      refine ⟨_, (kstep_s0 yo _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      simp only [blkWord, startL_true, List.cons_append, List.append_assoc, reach_cons]
      refine ⟨_, (kstep_dollar yo _ _ _ _).mpr ⟨rfl, rfl, Or.inr ⟨rfl, hlin, rfl⟩⟩, ?_⟩
      rw [reach_append]
      exact ⟨_, (kblock hs hlin hes yo true true false (m0 B) c _).mpr
        ⟨true, on, a, sl, rfl, hphi⟩, krest_complete hs hlin hes yo l true true on a sl hl⟩

end KAcc

end Proof
