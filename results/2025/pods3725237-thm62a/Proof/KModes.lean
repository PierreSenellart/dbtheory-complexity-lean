import Proof.GModes

/-!
# The bottom-row automaton on encoded words
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

set_option quotPrecheck false in
local notation "NN" => (ds (A := A)).length

theorem kstep_bit (p q : KSt A) (d : A) (b c : Bool) :
    KAut.step p (.bit d b c) q ↔ KStepA p (.bit d b c) q := by
  simp only [KAut]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · cases q <;> simp [KStepC] at h
  · exact Or.inl

open Classical in
/-- The bit letters of a cell, for a list of digits. -/
noncomputable def bitsOf (s : A → Prop) (l : List A) : List (Ltr A) :=
  l.map fun d => .bit d (decide (s d)) (decide (Wd.carry s d))

open Classical in
theorem run_seg (s : A → Prop) (m : A) : ∀ (l : List A) (q : KSt A),
    KAut.Run (.seg m) (bitsOf s l) q ↔ q = .seg m ∧ ∀ d ∈ l, (s d ↔ WTLe d m ∧ WTHasFirst d)
  | [], q => by simp [bitsOf, Aut.Run, eq_comm]
  | d :: l, q => by
    simp only [bitsOf, List.map_cons, Aut.run_cons, kstep_bit, List.forall_mem_cons]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases r <;> simp only [KStepA] at hs
      obtain ⟨hmm, h⟩ := hs
      rw [hmm] at hr
      have := (run_seg s m l q).mp hr
      exact ⟨this.1, by simpa using h, this.2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨.seg m, ⟨rfl, by simpa using h1⟩, (run_seg s m l _).mpr ⟨rfl, h2⟩⟩

open Classical in
theorem run_zero (s : A → Prop) (p : KSt A) (hp : p = .kz ∨ p = .nsa) : ∀ (l : List A) (q : KSt A),
    KAut.Run p (bitsOf s l) q ↔ q = p ∧ ∀ d ∈ l, ¬s d
  | [], q => by simp [bitsOf, Aut.Run, eq_comm]
  | d :: l, q => by
    simp only [bitsOf, List.map_cons, Aut.run_cons, kstep_bit, List.forall_mem_cons]
    constructor
    · rintro ⟨r, hs, hr⟩
      by_cases hd : s d
      · rcases hp with rfl | rfl <;> rcases r <;> simp [KStepA, hd] at hs
      · have hr' : r = p := by
          rcases hp with rfl | rfl <;> rcases r <;> simp [KStepA, hd] at hs ⊢
        subst hr'
        have := (run_zero s r hp l q).mp hr
        exact ⟨this.1, hd, this.2⟩
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨q, ?_, (run_zero s q hp l _).mpr ⟨rfl, h2⟩⟩
      rcases hp with rfl | rfl <;> simp [KStepA, h1]

open Classical in
theorem run_kr (s : A → Prop) : ∀ (l : List A) (q : KSt A),
    KAut.Run .kr (bitsOf s l) q ↔ q = .kr
  | [], q => by simp [bitsOf, Aut.Run, eq_comm]
  | d :: l, q => by
    simp only [bitsOf, List.map_cons, Aut.run_cons, kstep_bit]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases r <;> simp only [KStepA] at hs
      exact (run_kr s l q).mp hr
    · rintro rfl
      exact ⟨.kr, trivial, (run_kr s l _).mpr rfl⟩

open Classical in
theorem run_nsb1 (s : A → Prop) : ∀ (l : List A) (q : KSt A),
    KAut.Run .nsb1 (bitsOf s l) q ↔ q = .nsb1
  | [], q => by simp [bitsOf, Aut.Run, eq_comm]
  | d :: l, q => by
    simp only [bitsOf, List.map_cons, Aut.run_cons, kstep_bit]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases r <;> simp only [KStepA] at hs
      exact (run_nsb1 s l q).mp hr
    · rintro rfl
      exact ⟨.nsb1, trivial, (run_nsb1 s l _).mpr rfl⟩

open Classical in
theorem run_nsb0 (s : A → Prop) : ∀ (l : List A) (q : KSt A),
    KAut.Run .nsb0 (bitsOf s l) q ↔ q = .nsb0 ∨ (q = .nsb1 ∧ ∃ d ∈ l, s d ∧ ¬WTHasFirst d)
  | [], q => by simp [bitsOf, Aut.Run, eq_comm]
  | d :: l, q => by
    simp only [bitsOf, List.map_cons, Aut.run_cons, kstep_bit, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ⟨r, hs, hr⟩
      by_cases hd : s d
      · rcases r <;> simp [KStepA, hd] at hs
        · rcases (run_nsb0 s l q).mp hr with h | ⟨h1, d', hd', h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr ⟨d', hd', h2⟩⟩
        · rw [(run_nsb1 s l q).mp hr]
          exact Or.inr ⟨rfl, Or.inl ⟨hd, hs⟩⟩
      · rcases r <;> simp [KStepA, hd] at hs
        rcases (run_nsb0 s l q).mp hr with h | ⟨h1, d', hd', h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inr ⟨d', hd', h2⟩⟩
    · rintro (rfl | ⟨rfl, h | ⟨d', hd', h2⟩⟩)
      · exact ⟨.nsb0, by simp [KStepA], (run_nsb0 s l _).mpr (Or.inl rfl)⟩
      · exact ⟨.nsb1, by simp [KStepA, h.1, h.2], (run_nsb1 s l _).mpr rfl⟩
      · exact ⟨.nsb0, by simp [KStepA], (run_nsb0 s l _).mpr (Or.inr ⟨rfl, d', hd', h2⟩)⟩

open Classical in
theorem run_nsc (s : A → Prop) (y : A) : ∀ (l : List A) (f1 f2 : Bool) (q : KSt A),
    KAut.Run (.nsc y f1 f2) (bitsOf s l) q ↔ ∃ f1' f2', q = .nsc y f1' f2' ∧
      (f1' = true ↔ (f1 = true ∨ ∃ d ∈ l, d = y ∧ ¬s d)) ∧
      (f2' = true ↔ (f2 = true ∨ ∃ d ∈ l, s d ∧ Wd.Lt y d))
  | [], f1, f2, q => by
    simp only [bitsOf, List.map_nil, Aut.run_nil, List.not_mem_nil, false_and, exists_false,
      or_false]
    constructor
    · rintro rfl
      exact ⟨f1, f2, rfl, Iff.rfl, Iff.rfl⟩
    · rintro ⟨f1', f2', rfl, h1, h2⟩
      have e1 : f1' = f1 := Bool.eq_iff_iff.mpr h1
      have e2 : f2' = f2 := Bool.eq_iff_iff.mpr h2
      rw [e1, e2]
  | d :: l, f1, f2, q => by
    simp only [bitsOf, List.map_cons, Aut.run_cons, kstep_bit, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases r <;> simp only [KStepA] at hs
      rename_i y' g1 g2
      obtain ⟨hy, hg1, hg2⟩ := hs
      rw [hy] at hr
      obtain ⟨f1', f2', rfl, h1, h2⟩ := (run_nsc s y l g1 g2 q).mp hr
      refine ⟨f1', f2', rfl, ?_, ?_⟩
      · rw [h1, hg1]
        simp only [decide_eq_false_iff_not]
        exact or_assoc
      · rw [h2, hg2]
        simp only [decide_eq_true_eq]
        exact or_assoc
    · rintro ⟨f1', f2', rfl, h1, h2⟩
      refine ⟨.nsc y (f1 || (decide (d = y ∧ ¬s d))) (f2 || decide (s d ∧ Wd.Lt y d)), ?_,
        (run_nsc s y l _ _ _).mpr ⟨f1', f2', rfl, ?_, ?_⟩⟩
      · simp only [KStepA]
        refine ⟨?_, ?_, ?_⟩ <;> simp
      · rw [h1]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact or_assoc.symm
      · rw [h2]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact or_assoc.symm


/-- The bottom-row condition checked by the automaton on a cell. -/
def KFirst (s : A → Prop) (t : A) : Prop :=
  (∃ m, WTFirst m t ∧ Static m ∧ ∀ d ∈ ds (A := A), (s d ↔ WTLe d m ∧ WTHasFirst d)) ∨
  (WTBase t ∧ ((∀ d ∈ ds (A := A), ¬s d) ∨ (∃ d ∈ ds (A := A), s d ∧ ¬WTHasFirst d) ∨
    (∃ y, WTHasFirst y ∧ (¬WTDig y ∨ ∃ d ∈ ds (A := A), d = y ∧ ¬s d) ∧
      ∃ d ∈ ds (A := A), s d ∧ Wd.Lt y d)))

theorem cellL_eq (c : Cell A) : cellL c = .tile c.t c.r :: bitsOf c.s (ds (A := A)) := rfl

/-- The branch states. -/
def KBranch : KSt A → Prop
  | .seg _ => True
  | .nsa => True
  | .nsb0 => True
  | .nsb1 => True
  | .nsc .. => True
  | _ => False

theorem kstep_tile_from_complete (p q : KSt A) (hp : KComplete p) (t : A) (r : Bool) :
    KAut.step p (.tile t r) q ↔ KStepC (.tile t r) q := by
  simp only [KAut]
  constructor
  · rintro (h | ⟨-, h⟩)
    · rcases p <;> simp [KComplete] at hp <;> rcases q <;> simp [KStepA] at h
    · exact h
  · exact fun h => Or.inr ⟨hp, h⟩

/-- A cell of the bottom row read from a complete state. -/
theorem kcell_out (p q : KSt A) (hp : KComplete p) (c : Cell A) (hr : c.r = false)
    (h : KAut.Run p (cellL c) q) : KBranch q ∧ (KComplete q → KFirst c.s c.t) := by
  rw [cellL_eq, hr] at h
  obtain ⟨q₁, hs, hrun⟩ := h
  rw [kstep_tile_from_complete p q₁ hp] at hs
  rcases q₁ <;> simp only [KStepC] at hs
  · -- seg
    rename_i m
    obtain ⟨rfl, h2⟩ := (run_seg c.s m _ q).mp hrun
    exact ⟨trivial, fun _ => Or.inl ⟨m, hs.1, hs.2, h2⟩⟩
  · obtain ⟨rfl, h2⟩ := (run_zero c.s .nsa (Or.inr rfl) _ q).mp hrun
    exact ⟨trivial, fun _ => Or.inr ⟨hs, Or.inl h2⟩⟩
  · rcases (run_nsb0 c.s _ q).mp hrun with rfl | ⟨rfl, h2⟩
    · exact ⟨trivial, fun h => h.elim⟩
    · exact ⟨trivial, fun _ => Or.inr ⟨hs, Or.inr (Or.inl h2)⟩⟩
  · rename_i y f1 f2
    obtain ⟨hb, hy, hf1, hf2⟩ := hs
    obtain ⟨f1', f2', rfl, h1, h2⟩ := (run_nsc c.s y _ f1 f2 q).mp hrun
    refine ⟨trivial, fun hc => ?_⟩
    rcases f1' <;> rcases f2' <;> simp only [KComplete] at hc
    refine Or.inr ⟨hb, Or.inr (Or.inr ⟨y, hy, ?_, ?_⟩)⟩
    · rcases h1.mp rfl with h | h
      · exact Or.inl (hf1.mp h)
      · exact Or.inr h
    · rcases h2.mp rfl with h | h
      · rw [hf2] at h; cases h
      · exact h

/-- And conversely. -/
theorem kcell_in (p : KSt A) (hp : KComplete p) (c : Cell A) (hr : c.r = false)
    (h : KFirst c.s c.t) : ∃ q, KComplete q ∧ KAut.Run p (cellL c) q := by
  rw [cellL_eq, hr]
  rcases h with ⟨m, h1, h2, h3⟩ | ⟨hb, h | h | ⟨y, hy, h1, h2⟩⟩
  · exact ⟨.seg m, trivial, .seg m, (kstep_tile_from_complete p _ hp _ _).mpr ⟨h1, h2⟩,
      (run_seg c.s m _ _).mpr ⟨rfl, h3⟩⟩
  · exact ⟨.nsa, trivial, .nsa, (kstep_tile_from_complete p _ hp _ _).mpr hb,
      (run_zero c.s .nsa (Or.inr rfl) _ _).mpr ⟨rfl, h⟩⟩
  · exact ⟨.nsb1, trivial, .nsb0, (kstep_tile_from_complete p _ hp _ _).mpr hb,
      (run_nsb0 c.s _ _).mpr (Or.inr ⟨rfl, h⟩)⟩
  · classical
    refine ⟨.nsc y true true, trivial, .nsc y (decide ¬WTDig y) false,
      (kstep_tile_from_complete p _ hp _ _).mpr ⟨hb, hy, by simp, rfl⟩,
      (run_nsc c.s y _ _ _ _).mpr ⟨true, true, rfl, ?_, ?_⟩⟩
    · simp only [decide_eq_true_eq, true_iff]
      exact h1
    · simp only [true_iff]
      exact Or.inr h2

/-- A row start leads to the rest state. -/
theorem kcell_rs (p q : KSt A) (hp : KComplete p ∨ p = .kr) (c : Cell A) (hr : c.r = true) :
    KAut.Run p (cellL c) q ↔ q = .kr := by
  rw [cellL_eq, hr]
  constructor
  · rintro ⟨q₁, hs, hrun⟩
    have : q₁ = .kr := by
      rcases hp with hp | rfl
      · rw [kstep_tile_from_complete p q₁ hp] at hs
        rcases q₁ <;> simp [KStepC] at hs ⊢
      · rcases hs with h | ⟨h, -⟩
        · rcases q₁ <;> simp [KStepA] at h ⊢
        · exact h.elim
    subst this
    exact (run_kr c.s _ q).mp hrun
  · rintro rfl
    refine ⟨.kr, ?_, (run_kr c.s _ _).mpr rfl⟩
    rcases hp with hp | rfl
    · exact (kstep_tile_from_complete p _ hp _ _).mpr trivial
    · exact Or.inl trivial

theorem kcell_kr (q : KSt A) (c : Cell A) : KAut.Run .kr (cellL c) q ↔ q = .kr := by
  rw [cellL_eq]
  constructor
  · rintro ⟨q₁, hs, hrun⟩
    have : q₁ = .kr := by
      rcases hs with h | ⟨h, -⟩
      · rcases q₁ <;> simp [KStepA] at h ⊢
      · exact h.elim
    subst this
    exact (run_kr c.s _ q).mp hrun
  · rintro rfl
    exact ⟨.kr, Or.inl trivial, (run_kr c.s _ _).mpr rfl⟩

theorem kr_run : ∀ L : List (Cell A), KAut.Run .kr (L.flatMap cellL ++ [.fin]) .kf
  | [] => ⟨.kf, Or.inl trivial, rfl⟩
  | c :: L => by
    rw [List.flatMap_cons, List.append_assoc, Aut.run_append]
    exact ⟨.kr, (kcell_kr _ c).mpr rfl, kr_run L⟩

/-- The letter after the bits of a cell is read only from complete states or the rest state. -/
theorem kstep_next (q q' : KSt A) (a : Ltr A) (ha : a = .fin ∨ ∃ t r, a = .tile t r)
    (hq : KBranch q) (h : KAut.step q a q') : KComplete q := by
  rcases h with h | ⟨h, -⟩
  · exfalso
    rcases ha with rfl | ⟨t, r, rfl⟩ <;> rcases q <;> simp [KBranch] at hq <;>
      rcases q' <;> simp [KStepA] at h
  · exact h

theorem flatMap_fin_cons (L : List (Cell A)) :
    ∃ a rest, L.flatMap cellL ++ [.fin] = a :: rest ∧ (a = .fin ∨ ∃ t r, a = .tile t r) := by
  rcases L with _ | ⟨c, L⟩
  · exact ⟨.fin, [], rfl, Or.inl rfl⟩
  · exact ⟨.tile c.t c.r, bitsOf c.s (ds (A := A)) ++ (L.flatMap cellL ++ [.fin]),
      by simp [cellL_eq], Or.inr ⟨_, _, rfl⟩⟩

theorem krest_out : ∀ (L : List (Cell A)) (p : KSt A), KComplete p →
    KAut.Run p (L.flatMap cellL ++ [.fin]) .kf →
    ∀ i (hi : i < L.length), (∀ j (hj : j < L.length), j ≤ i → L[j].r = false) →
      KFirst L[i].s L[i].t
  | [], _, _, _, i, hi, _ => absurd hi (by simp)
  | c :: L, p, hp, h, i, hi, hr => by
    rw [List.flatMap_cons, List.append_assoc, Aut.run_append] at h
    obtain ⟨q, h1, h2⟩ := h
    have hc : c.r = false := hr 0 (by simp) (Nat.zero_le _)
    obtain ⟨hbr, hfirst⟩ := kcell_out p q hp c hc h1
    obtain ⟨a, rest, he, ha⟩ := flatMap_fin_cons L
    have h2' := h2
    rw [he] at h2'
    obtain ⟨q', hs, -⟩ := h2'
    have hqc := kstep_next q q' a ha hbr hs
    rcases i with _ | i
    · exact hfirst hqc
    · exact krest_out L q hqc h2 i (by simpa using hi)
        (fun j hj hji => hr (j + 1) (by simpa using hj) (by omega))

theorem krest_in : ∀ (L : List (Cell A)) (p : KSt A), KComplete p →
    (∀ i (hi : i < L.length), (∀ j (hj : j < L.length), j ≤ i → L[j].r = false) →
      KFirst L[i].s L[i].t) →
    KAut.Run p (L.flatMap cellL ++ [.fin]) .kf
  | [], p, hp, _ => ⟨.kf, Or.inr ⟨hp, trivial⟩, rfl⟩
  | c :: L, p, hp, h => by
    rw [List.flatMap_cons, List.append_assoc, Aut.run_append]
    cases hc : c.r
    · obtain ⟨q, hq, hrun⟩ := kcell_in p hp c hc (h 0 (by simp) (fun j hj hj0 => by
        have : j = 0 := by omega
        subst this; exact hc))
      exact ⟨q, hrun, krest_in L q hq (fun i hi hr => h (i + 1) (by simpa using hi)
        (fun j hj hji => by
          rcases j with _ | j
          · exact hc
          · exact hr j (by simpa using hj) (by omega)))⟩
    · exact ⟨.kr, (kcell_rs p _ (Or.inl hp) c hc).mpr rfl, kr_run L⟩

/-- **The bottom-row automaton on an encoded word.** -/
theorem kacc_fmt (cs : List (Cell A)) (hne : 0 < cs.length) :
    KAut.Acc (fmt cs) ↔ cs[0].r = true ∧ WTStart cs[0].t ∧ (∀ d ∈ ds (A := A), ¬cs[0].s d) ∧
      ∀ i (hi : i < cs.length), 1 ≤ i →
        (∀ j (hj : j < cs.length), 1 ≤ j → j ≤ i → cs[j].r = false) → KFirst cs[i].s cs[i].t := by
  obtain ⟨c, L, rfl⟩ : ∃ c L, cs = c :: L := ⟨cs[0], cs.tail, by
    rcases cs with _ | ⟨c, L⟩
    · simp at hne
    · rfl⟩
  simp only [fmt, List.flatMap_cons, List.getElem_cons_zero]
  have hfirst : ∀ q, KAut.Run .k1 (cellL c) q ↔
      c.r = true ∧ WTStart c.t ∧ q = .kz ∧ ∀ d ∈ ds (A := A), ¬c.s d := by
    intro q
    rw [cellL_eq]
    constructor
    · rintro ⟨q₁, hs, hrun⟩
      rcases hs with h | ⟨h, -⟩
      · cases hr : c.r <;> rw [hr] at h <;> rcases q₁ <;> simp [KStepA] at h
        obtain ⟨rfl, h2⟩ := (run_zero c.s .kz (Or.inl rfl) _ q).mp hrun
        exact ⟨rfl, h, rfl, h2⟩
      · exact h.elim
    · rintro ⟨hr, hst, rfl, hz⟩
      refine ⟨.kz, Or.inl ?_, (run_zero c.s .kz (Or.inl rfl) _ _).mpr ⟨rfl, hz⟩⟩
      rw [hr]
      exact hst
  constructor
  · rintro ⟨p, q, rfl, rfl, hr⟩
    obtain ⟨q₁, hs, hrun⟩ := hr
    have hq₁ : q₁ = .k1 := by
      rcases hs with h | ⟨h, -⟩
      · rcases q₁ <;> simp [KStepA] at h ⊢
      · exact h.elim
    subst hq₁
    rw [List.append_assoc, Aut.run_append] at hrun
    obtain ⟨q₂, h1, h2⟩ := hrun
    obtain ⟨hr, hst, rfl, hz⟩ := (hfirst q₂).mp h1
    refine ⟨hr, hst, hz, fun i hi hi1 hrs => ?_⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [List.getElem_cons_succ]
    exact krest_out L .kz trivial h2 i' (by simpa using hi) (fun j hj hji => by
      have := hrs (j + 1) (by simpa using hj) (by omega) (by omega)
      simpa using this)
  · rintro ⟨hr, hst, hz, hrest⟩
    refine ⟨.k0, .kf, rfl, rfl, .k1, Or.inl trivial, ?_⟩
    rw [List.append_assoc, Aut.run_append]
    refine ⟨.kz, (hfirst _).mpr ⟨hr, hst, rfl, hz⟩, krest_in L .kz trivial fun i hi hrs => ?_⟩
    have := hrest (i + 1) (by simpa using hi) (by omega) (fun j hj hj1 hji => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa using hrs j' (by simpa using hj) (by omega))
    simpa using this

/-- A word accepted by the bottom-row automaton starts with `$` and ends with `§`. -/
theorem kacc_ends (u : List (Ltr A)) (h : KAut.Acc u) :
    ∃ h0 : 0 < u.length, u[0] = .dollar ∧ u[u.length - 1] = .fin := by
  obtain ⟨p, q, rfl, rfl, hr⟩ := h
  rcases u with _ | ⟨a, u⟩
  · cases hr
  obtain ⟨q₁, hs, hrun⟩ := hr
  have ha : a = .dollar := by
    rcases hs with h | ⟨h, -⟩
    · rcases a <;> rcases q₁ <;> simp [KStepA] at h ⊢
    · exact h.elim
  subst ha
  refine ⟨by simp, rfl, ?_⟩
  -- the last letter enters the final state
  have key : ∀ (w : List (Ltr A)) (p : KSt A), p ≠ .kf → KAut.Run p w .kf →
      ∃ w' , w = w' ++ [.fin] := by
    intro w
    induction w with
    | nil => intro p hp h; exact absurd h hp
    | cons b w ih =>
      intro p hp h
      obtain ⟨r, hs, hr⟩ := h
      by_cases hrk : r = .kf
      · subst hrk
        rcases w with _ | ⟨c, w⟩
        · have : b = .fin := by
            rcases hs with h | ⟨-, h⟩
            · rcases b <;> rcases p <;> simp [KStepA] at h ⊢
            · rcases b <;> simp [KStepC] at h ⊢
          subst this
          exact ⟨[], rfl⟩
        · obtain ⟨r', hs', -⟩ := hr
          exfalso
          rcases hs' with h | ⟨h, -⟩
          · rcases c <;> rcases r' <;> simp [KStepA] at h
          · exact h
      · obtain ⟨w', rfl⟩ := ih r hrk hr
        exact ⟨b :: w', rfl⟩
  obtain ⟨w', hw'⟩ := key u q₁ (by
    rintro rfl
    rcases hs with h | ⟨h, -⟩
    · simp [KStepA] at h
    · exact h) hrun
  subst hw'
  simp

end Enc
