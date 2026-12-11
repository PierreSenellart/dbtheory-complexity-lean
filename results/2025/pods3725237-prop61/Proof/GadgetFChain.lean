import Proof.GadgetF
import Proof.GadgetV

/-! # The bottom-row gadget: chains -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
  (c : B → Bool × Bool)

/-! ### Branch A -/

theorem chainF_a1_not_a0 : ∀ (l : List B) (p : Bool) (sl : B) (km' : Bool) (sl' : B),
    ¬ ChainR (RF B) c (.inl (.inr p), sl) l (.inl (.inl km'), sl')
  | [], p, sl, km', sl', h => by simp at h
  | z :: l, p, sl, km', sl', h => by
    rw [chainR_cons] at h
    obtain ⟨⟨(km2 | p2) | ⟨v2, km2⟩, sl2⟩, hR, h⟩ := h
    · simp [RF] at hR
    · exact chainF_a1_not_a0 l p2 sl2 km' sl' h
    · simp [RF] at hR

theorem chainF_inr_not_inl : ∀ (l : List B) (v : FV) (km : Bool) (sl : B) (k' : Bool ⊕ Bool)
    (sl' : B), ¬ ChainR (RF B) c (.inr (v, km), sl) l (.inl k', sl')
  | [], v, km, sl, k', sl', h => by simp at h
  | z :: l, v, km, sl, k', sl', h => by
    rw [chainR_cons] at h
    obtain ⟨⟨(km2 | p2) | ⟨v2, km2⟩, sl2⟩, hR, h⟩ := h
    · simp [RF] at hR
    · simp [RF] at hR
    · exact chainF_inr_not_inl l v2 km2 sl2 k' sl' h

theorem chainFA0 : ∀ (l : List B), l.Nodup → ∀ (km : Bool) (sl : B) (km' : Bool) (sl' : B),
    ChainR (RF B) c (.inl (.inl km), sl) l (.inl (.inl km'), sl') ↔
      (∀ z ∈ l, (c z).1 = false) ∧
      ((∀ z ∈ l, (c z).2 = false) ∧ km' = km ∧ sl' = sl ∨
        ∃ t ∈ l, (c t).2 = true ∧ (∀ z ∈ l, (c z).2 = true → z = t) ∧ km = false ∧ km' = true ∧
          sl' = t)
  | [], _, km, sl, km', sl' => by
    simp only [chainR_nil, Prod.mk.injEq, Sum.inl.injEq, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and, false_and, exists_false, or_false]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | z :: l, hnd, km, sl, km', sl' => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨(km1 | p1) | ⟨v1, km1⟩, sl1⟩, hR, h⟩
      · rw [chainFA0 l hl] at h
        obtain ⟨h1, h2⟩ := h
        simp only [RF] at hR
        obtain ⟨hb, hR⟩ := hR
        refine ⟨fun z' hz' => ?_, ?_⟩
        · rcases List.mem_cons.mp hz' with rfl | hz'
          · exact hb
          · exact h1 z' hz'
        cases hm : (c z).2
        · rw [hm] at hR; simp only [Bool.false_eq_true, ↓reduceIte] at hR
          obtain ⟨rfl, rfl⟩ := hR
          rcases h2 with ⟨h3, h4, h5⟩ | ⟨t, ht, h3, h4, h5, h6, h7⟩
          · refine Or.inl ⟨fun z' hz' => ?_, h4, h5⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact hm
            · exact h3 z' hz'
          · refine Or.inr ⟨t, List.mem_cons_of_mem _ ht, h3, fun z' hz' hm' => ?_, h5, h6, h7⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · simp [hm] at hm'
            · exact h4 z' hz' hm'
        · rw [hm] at hR; simp only [↓reduceIte] at hR
          obtain ⟨rfl, rfl, rfl⟩ := hR
          rcases h2 with ⟨h3, rfl, rfl⟩ | ⟨t, ht, -, -, h5, -⟩
          · refine Or.inr ⟨_, List.mem_cons_self, hm, fun z' hz' hm' => ?_, rfl, rfl, rfl⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · rfl
            · simp [h3 z' hz'] at hm'
          · cases h5
      · exact absurd h (chainF_a1_not_a0 c l p1 sl1 km' sl')
      · simp [RF] at hR
    · rintro ⟨hb, hm⟩
      have hb' : ∀ z' ∈ l, (c z').1 = false := fun z' h => hb z' (List.mem_cons_of_mem _ h)
      cases hmz : (c z).2
      · refine ⟨(.inl (.inl km), sl), by simp [RF, hb z List.mem_cons_self, hmz], ?_⟩
        rw [chainFA0 l hl]
        refine ⟨hb', ?_⟩
        rcases hm with ⟨h3, h4, h5⟩ | ⟨t, ht, h3, h4, h5, h6, h7⟩
        · exact Or.inl ⟨fun z' hz' => h3 z' (List.mem_cons_of_mem _ hz'), h4, h5⟩
        · rcases List.mem_cons.mp ht with rfl | ht
          · simp [hmz] at h3
          · exact Or.inr ⟨t, ht, h3, fun z' hz' => h4 z' (List.mem_cons_of_mem _ hz'), h5, h6, h7⟩
      · rcases hm with ⟨h3, -⟩ | ⟨t, ht, h3, h4, h5, h6, h7⟩
        · simp [h3 z List.mem_cons_self] at hmz
        · have htz : z = t := h4 z List.mem_cons_self hmz
          subst htz
          refine ⟨(.inl (.inl true), z), by simp [RF, hb z List.mem_cons_self, hmz, h5], ?_⟩
          rw [chainFA0 l hl]
          refine ⟨hb', Or.inl ⟨fun z' hz' => ?_, h6, h7⟩⟩
          cases hm' : (c z').2
          · rfl
          · exact absurd (h4 z' (List.mem_cons_of_mem _ hz') hm' ▸ hz') hz

theorem chainF_inl_not_inr : ∀ (l : List B) (k : Bool ⊕ Bool) (sl : B) (v : FV) (km : Bool)
    (sl' : B), ¬ ChainR (RF B) c (.inl k, sl) l (.inr (v, km), sl')
  | [], k, sl, v, km, sl', h => by simp at h
  | z :: l, k, sl, v, km, sl', h => by
    rw [chainR_cons] at h
    obtain ⟨⟨(km2 | p2) | ⟨v2, km2⟩, sl2⟩, hR, h⟩ := h
    · exact chainF_inl_not_inr l _ sl2 v km sl' h
    · exact chainF_inl_not_inr l _ sl2 v km sl' h
    · rcases k with km1 | p1 <;> simp [RF] at hR

theorem chainFA1 : ∀ (l : List B), l.Nodup → ∀ (p : Bool) (sl : B),
    ChainR (RF B) c (.inl (.inr p), sl) l (.inl (.inr false), m0 B) ↔
      (∀ z ∈ l, ((c z).1 = true ↔ WTHasFirst z)) ∧
      ((p = false ∧ sl = m0 B ∧ ∀ z ∈ l, (c z).2 = false) ∨
        (p = true ∧ ∃ t ∈ l, (c t).2 = true ∧ (∀ z ∈ l, (c z).2 = true → z = t) ∧
          ¬ WTFirst sl t))
  | [], _, p, sl => by
    simp only [chainR_nil, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, true_and, and_true, false_and, exists_false, and_false,
      or_false]
  | z :: l, hnd, p, sl => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨(km1 | p1) | ⟨v1, km1⟩, sl1⟩, hR, h⟩
      · simp [RF] at hR
      · rw [chainFA1 l hl] at h
        obtain ⟨h1, h2⟩ := h
        simp only [RF] at hR
        obtain ⟨hb, hR⟩ := hR
        refine ⟨fun z' hz' => ?_, ?_⟩
        · rcases List.mem_cons.mp hz' with rfl | hz'
          · exact hb
          · exact h1 z' hz'
        rcases hR with ⟨rfl, hm, rfl, hf, rfl⟩ | ⟨rfl, hm, rfl, rfl⟩ | ⟨rfl, hm, rfl, rfl, rfl⟩
        · rcases h2 with ⟨-, -, h3⟩ | ⟨h, -⟩
          · refine Or.inr ⟨rfl, z, List.mem_cons_self, hm, fun z' hz' hm' => ?_, hf⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · rfl
            · simp [h3 z' hz'] at hm'
          · cases h
        · rcases h2 with ⟨h, -⟩ | ⟨-, t, ht, h3, h4, h5⟩
          · cases h
          · refine Or.inr ⟨rfl, t, List.mem_cons_of_mem _ ht, h3, fun z' hz' hm' => ?_, h5⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · simp [hm] at hm'
            · exact h4 z' hz' hm'
        · rcases h2 with ⟨-, -, h3⟩ | ⟨h, -⟩
          · refine Or.inl ⟨rfl, rfl, fun z' hz' => ?_⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact hm
            · exact h3 z' hz'
          · cases h
      · simp [RF] at hR
    · rintro ⟨hb, hm⟩
      have hb' : ∀ z' ∈ l, ((c z').1 = true ↔ WTHasFirst z') :=
        fun z' h => hb z' (List.mem_cons_of_mem _ h)
      rcases hm with ⟨rfl, rfl, h3⟩ | ⟨rfl, t, ht, h3, h4, h5⟩
      · refine ⟨(.inl (.inr false), m0 B), ?_, (chainFA1 l hl _ _).mpr
          ⟨hb', Or.inl ⟨rfl, rfl, fun z' hz' => h3 z' (List.mem_cons_of_mem _ hz')⟩⟩⟩
        simp [RF, hb z List.mem_cons_self, h3 z List.mem_cons_self]
      · rcases List.mem_cons.mp ht with rfl | ht
        · refine ⟨(.inl (.inr false), m0 B), ?_, (chainFA1 l hl _ _).mpr
            ⟨hb', Or.inl ⟨rfl, rfl, fun z' hz' => ?_⟩⟩⟩
          · simp [RF, hb t List.mem_cons_self, h3, h5]
          · cases hm' : (c z').2
            · rfl
            · exact absurd (h4 z' (List.mem_cons_of_mem _ hz') hm' ▸ hz') hz
        · have hmz : (c z).2 = false := by
            cases hm' : (c z).2
            · rfl
            · exact absurd (h4 z List.mem_cons_self hm' ▸ ht) hz
          refine ⟨(.inl (.inr true), sl), ?_, (chainFA1 l hl _ _).mpr
            ⟨hb', Or.inr ⟨rfl, t, ht, h3, fun z' hz' => h4 z' (List.mem_cons_of_mem _ hz'), h5⟩⟩⟩
          simp [RF, hb z List.mem_cons_self, hmz]

theorem chainFA_split : ∀ (l : List B) (km : Bool) (sl : B) (p' : Bool) (sl' : B),
    ChainR (RF B) c (.inl (.inl km), sl) l (.inl (.inr p'), sl') ↔
      ∃ l1 x l2, l = l1 ++ x :: l2 ∧ ∃ km1 sl1 p1 sl2,
        ChainR (RF B) c (.inl (.inl km), sl) l1 (.inl (.inl km1), sl1) ∧
        RF B (.inl (.inl km1), sl1) x (c x) (.inl (.inr p1), sl2) ∧
        ChainR (RF B) c (.inl (.inr p1), sl2) l2 (.inl (.inr p'), sl')
  | [], km, sl, p', sl' => by simp
  | z :: l, km, sl, p', sl' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨(km1 | p1) | ⟨v1, km1⟩, sl1⟩, hR, h⟩
      · obtain ⟨l1, x, l2, rfl, km2, sl2, p2, sl3, h1, h2, h3⟩ := (chainFA_split l km1 sl1 p' sl').mp h
        exact ⟨z :: l1, x, l2, rfl, km2, sl2, p2, sl3, ⟨_, hR, h1⟩, h2, h3⟩
      · exact ⟨[], z, l, rfl, km, sl, p1, sl1, rfl, hR, h⟩
      · simp [RF] at hR
    · rintro ⟨l1, x, l2, hl, km1, sl1, p1, sl2, h1, h2, h3⟩
      rcases l1 with _ | ⟨z', l1⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [chainR_nil, Prod.mk.injEq, Sum.inl.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨_, h2, h3⟩
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [chainR_cons] at h1
        obtain ⟨x1, hx1, h1⟩ := h1
        refine ⟨x1, hx1, ?_⟩
        rcases x1 with ⟨(km3 | p3) | ⟨v3, km3⟩, sl3⟩
        · exact (chainFA_split _ km3 sl3 p' sl').mpr ⟨l1, x, l2, rfl, km1, sl1, p1, sl2, h1, h2, h3⟩
        · exact absurd h1 (chainF_a1_not_a0 c l1 p3 sl3 km1 sl1)
        · exact absurd h1 (chainF_inr_not_inl c l1 v3 km3 sl3 _ sl1)

/-- Branch A: the address is a prefix of the elements with a bottom-row description, `x` is its
largest element, and the tile is not one `x` describes. -/
def FBadA (c : B → Bool × Bool) : Prop :=
  ∃ x, (∀ z, (c z).1 = true ↔ (WTLe z x ∧ WTHasFirst z)) ∧ WTHasFirst x ∧
    ∃ t, OneMark c t ∧ ¬ WTFirst x t

section Es

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
include hs hlin

theorem nodup_split {l1 l2 : List B} {x : B} (h : es = l1 ++ x :: l2) :
    l1.Nodup ∧ l2.Nodup ∧ x ∉ l1 ∧ x ∉ l2 := by
  have := hs.nodup
  rw [h] at this
  simp only [List.nodup_append, List.nodup_cons] at this
  exact ⟨this.1, this.2.1.2, fun hx => this.2.2 x hx x List.mem_cons_self rfl, this.2.1.1⟩

theorem chainFA_es : ChainR (RF B) c (.inl (.inl false), m0 B) es (.inl (.inr false), m0 B) ↔
    FBadA c := by
  constructor
  · intro h
    obtain ⟨l1, x, l2, hsplit, km1, sl1, p1, sl2, h1, h2, h3⟩ := (chainFA_split c _ _ _ _ _).mp h
    obtain ⟨hn1, hn2, hx1, hx2⟩ := nodup_split hs hlin hsplit
    rw [chainFA0 c l1 hn1] at h1
    rw [chainFA1 c l2 hn2] at h3
    obtain ⟨hb1, hm1⟩ := h1
    obtain ⟨hb2, hm2⟩ := h3
    simp only [RF] at h2
    obtain ⟨hbx, hHx, h2⟩ := h2
    refine ⟨x, fun z => ?_, hHx, ?_⟩
    · have hz := hs.mem z
      rw [hsplit] at hz
      rcases List.mem_append.mp hz with hz | hz
      · rw [hb1 z hz]
        have := (hs.mem_prefix_iff hlin hsplit z).mp hz
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hle
        exact absurd (hlin.2.2.1 _ _ hle this.1) this.2
      · rcases List.mem_cons.mp hz with rfl | hz
        · simp [hbx, hHx, hlin.1 z]
        · rw [hb2 z hz]
          have := (hs.mem_suffix_iff hlin hsplit z).mp hz
          simp [this.1]
    · have hmem : ∀ z, z ∈ es ↔ z ∈ l1 ∨ z = x ∨ z ∈ l2 := fun z => by rw [hsplit]; simp
      rcases h2 with ⟨rfl, hmx, rfl, rfl⟩ | ⟨rfl, hmx, rfl, hf, rfl⟩ | ⟨rfl, hmx, rfl, hf, rfl⟩
      · rcases hm1 with ⟨hm1, -, -⟩ | ⟨-, -, -, -, -, h, -⟩
        · rcases hm2 with ⟨h, -⟩ | ⟨-, t, ht, hmt, hu, hf⟩
          · cases h
          · refine ⟨t, ⟨hmt, fun z hz => ?_⟩, hf⟩
            rcases (hmem z).mp (hs.mem z) with hz' | rfl | hz'
            · simp [hm1 z hz'] at hz
            · simp [hmx] at hz
            · exact hu z hz' hz
        · cases h
      · rcases hm1 with ⟨hm1, -, -⟩ | ⟨-, -, -, -, -, h, -⟩
        · rcases hm2 with ⟨-, -, hm2⟩ | ⟨h, -⟩
          · refine ⟨x, ⟨hmx, fun z hz => ?_⟩, hf⟩
            rcases (hmem z).mp (hs.mem z) with hz' | rfl | hz'
            · simp [hm1 z hz'] at hz
            · rfl
            · simp [hm2 z hz'] at hz
          · cases h
        · cases h
      · rcases hm1 with ⟨-, h, -⟩ | ⟨t, ht, hmt, hu, -, -, hsl⟩
        · cases h
        · rcases hm2 with ⟨-, -, hm2⟩ | ⟨h, -⟩
          · refine ⟨t, ⟨hmt, fun z hz => ?_⟩, hsl ▸ hf⟩
            rcases (hmem z).mp (hs.mem z) with hz' | rfl | hz'
            · exact hu z hz' hz
            · simp [hmx] at hz
            · simp [hm2 z hz'] at hz
          · cases h
  · rintro ⟨x, hbits, hHx, t, ⟨hmt, hmu⟩, hf⟩
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem (hs.mem x)
    obtain ⟨hn1, hn2, hx1, hx2⟩ := nodup_split hs hlin hsplit
    have hb1 : ∀ z ∈ l1, (c z).1 = false := by
      intro z hz
      have := (hs.mem_prefix_iff hlin hsplit z).mp hz
      cases h : (c z).1
      · rfl
      · exact absurd (hlin.2.2.1 _ _ ((hbits z).mp h).1 this.1) this.2
    have hb2 : ∀ z ∈ l2, ((c z).1 = true ↔ WTHasFirst z) := by
      intro z hz
      rw [hbits z]
      have := (hs.mem_suffix_iff hlin hsplit z).mp hz
      simp [this.1]
    have hbx : (c x).1 = true := (hbits x).mpr ⟨hlin.1 x, hHx⟩
    rw [chainFA_split]
    have ht := hs.mem t
    rw [hsplit] at ht
    rcases List.mem_append.mp ht with ht | ht
    · -- the mark comes before `x`
      have htx : t ≠ x := fun h => hx1 (h ▸ ht)
      refine ⟨l1, x, l2, hsplit, true, t, false, m0 B, ?_, ?_, ?_⟩
      · rw [chainFA0 c l1 hn1]
        exact ⟨hb1, Or.inr ⟨t, ht, hmt, fun z _ hz => hmu z hz, rfl, rfl, rfl⟩⟩
      · have hmx : (c x).2 = false := by
          cases h : (c x).2
          · rfl
          · exact absurd (hmu x h).symm htx
        simp [RF, hbx, hHx, hmx, hf]
      · rw [chainFA1 c l2 hn2]
        refine ⟨hb2, Or.inl ⟨rfl, rfl, fun z hz => ?_⟩⟩
        cases h : (c z).2
        · rfl
        · exact absurd (hmu z h ▸ hz) (fun h' => hx2 (by
            have := (hs.mem_suffix_iff hlin hsplit t).mp h'
            have := (hs.mem_prefix_iff hlin hsplit t).mp ht
            exact absurd (hlin.2.2.1 _ _ ‹WTLe t x ∧ t ≠ x›.1 this.1) this.2))
    · rcases List.mem_cons.mp ht with rfl | ht
      · -- the mark is at `x`
        refine ⟨l1, t, l2, hsplit, false, m0 B, false, m0 B, ?_, ?_, ?_⟩
        · rw [chainFA0 c l1 hn1]
          refine ⟨hb1, Or.inl ⟨fun z hz => ?_, rfl, rfl⟩⟩
          cases h : (c z).2
          · rfl
          · exact absurd (hmu z h ▸ hz) hx1
        · simp [RF, hbx, hHx, hmt, hf]
        · rw [chainFA1 c l2 hn2]
          refine ⟨hb2, Or.inl ⟨rfl, rfl, fun z hz => ?_⟩⟩
          cases h : (c z).2
          · rfl
          · exact absurd (hmu z h ▸ hz) hx2
      · -- the mark comes after `x`
        have htx : t ≠ x := fun h => hx2 (h ▸ ht)
        have hmx : (c x).2 = false := by
          cases h : (c x).2
          · rfl
          · exact absurd (hmu x h).symm htx
        refine ⟨l1, x, l2, hsplit, false, m0 B, true, x, ?_, ?_, ?_⟩
        · rw [chainFA0 c l1 hn1]
          refine ⟨hb1, Or.inl ⟨fun z hz => ?_, rfl, rfl⟩⟩
          cases h : (c z).2
          · rfl
          · have := hmu z h
            subst this
            have h1 := (hs.mem_prefix_iff hlin hsplit z).mp hz
            have h2 := (hs.mem_suffix_iff hlin hsplit z).mp ht
            exact absurd (hlin.2.2.1 _ _ h2.1 h1.1) h2.2
        · simp [RF, hbx, hHx, hmx]
        · rw [chainFA1 c l2 hn2]
          exact ⟨hb2, Or.inr ⟨rfl, t, ht, hmt, fun z _ hz => hmu z hz, hf⟩⟩

end Es

/-! ### Branch B -/

open Classical in
/-- One step of the violation status. -/
noncomputable def fvNext (b : Bool) (H : Prop) : FV → FV
  | .none => if b = true then (if H then .seen1 else .done) else .none
  | .seen1 => if (b = true ↔ ¬ H) then .done else .seen1
  | .done => .done

theorem FVR_iff (b : Bool) (H : Prop) (v v' : FV) : FVR b H v v' ↔ v' = fvNext b H v := by
  classical
  by_cases hH : H <;> cases b <;> cases v <;> cases v' <;> simp [FVR, fvNext, hH]

/-- The violation status after a list of positions. -/
noncomputable def fvRun : FV → List B → FV
  | v, [] => v
  | v, z :: l => fvRun (fvNext (c z).1 (WTHasFirst z) v) l

theorem fvRun_done : ∀ l : List B, fvRun c .done l = .done
  | [] => rfl
  | _ :: l => fvRun_done l

theorem fvRun_seen1 : ∀ l : List B, fvRun c .seen1 l = .done ↔
    ∃ y ∈ l, ((c y).1 = true ↔ ¬ WTHasFirst y)
  | [] => by simp [fvRun]
  | z :: l => by
    classical
    simp only [fvRun, fvNext]
    split_ifs with h
    · rw [fvRun_done]; simp only [true_iff]; exact ⟨z, List.mem_cons_self, h⟩
    · rw [fvRun_seen1 l]
      constructor
      · rintro ⟨y, hy, h'⟩; exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩
      · rintro ⟨y, hy, h'⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd h' h
        · exact ⟨y, hy, h'⟩

theorem fvRun_none : ∀ l : List B, fvRun c .none l = .done ↔
    (∃ y ∈ l, (c y).1 = true ∧ ¬ WTHasFirst y) ∨
      ∃ l1 z l2, l = l1 ++ z :: l2 ∧ (c z).1 = true ∧ ∃ y ∈ l2, (c y).1 = false ∧ WTHasFirst y
  | [] => by simp [fvRun]
  | z :: l => by
    classical
    simp only [fvRun, fvNext]
    by_cases hb : (c z).1 = true
    · by_cases hH : WTHasFirst z
      · simp only [hb, hH, ↓reduceIte]
        rw [fvRun_seen1]
        constructor
        · rintro ⟨y, hy, h⟩
          by_cases hby : (c y).1 = true
          · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hby, h.mp hby⟩
          · refine Or.inr ⟨[], z, l, rfl, hb, y, hy, by simpa using hby, ?_⟩
            by_contra hc
            exact hby (h.mpr hc)
        · rintro (⟨y, hy, hby, hHy⟩ | ⟨l1, z', l2, hl, hbz, y, hy, hby, hHy⟩)
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact absurd hH hHy
            · exact ⟨y, hy, iff_of_true hby hHy⟩
          · rcases l1 with _ | ⟨z'', l1⟩
            · simp only [List.nil_append, List.cons.injEq] at hl
              obtain ⟨rfl, rfl⟩ := hl
              exact ⟨y, hy, by simp [hby, hHy]⟩
            · simp only [List.cons_append, List.cons.injEq] at hl
              obtain ⟨rfl, rfl⟩ := hl
              exact ⟨y, by simp [hy], by simp [hby, hHy]⟩
      · simp only [hb, hH, ↓reduceIte, fvRun_done, true_iff]
        exact Or.inl ⟨z, List.mem_cons_self, hb, hH⟩
    · simp only [hb, ↓reduceIte, Bool.false_eq_true]
      rw [fvRun_none l]
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨l1, z', l2, hl, h⟩)
        · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, h⟩
        · exact Or.inr ⟨z :: l1, z', l2, by simp [hl], h⟩
      · rintro (⟨y, hy, hby, hHy⟩ | ⟨l1, z', l2, hl, hbz, h⟩)
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd hby hb
          · exact Or.inl ⟨y, hy, hby, hHy⟩
        · rcases l1 with _ | ⟨z'', l1⟩
          · simp only [List.nil_append, List.cons.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            exact absurd hbz hb
          · simp only [List.cons_append, List.cons.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            exact Or.inr ⟨l1, z', l2, rfl, hbz, h⟩

theorem chainFB : ∀ (l : List B), l.Nodup → ∀ (v : FV) (km : Bool) (v' : FV) (km' : Bool) (s : B),
    ChainR (RF B) c (.inr (v, km), m0 B) l (.inr (v', km'), s) ↔
      s = m0 B ∧ v' = fvRun c v l ∧
      ((∀ z ∈ l, (c z).2 = false) ∧ km' = km ∨
        ∃ t ∈ l, (c t).2 = true ∧ (∀ z ∈ l, (c z).2 = true → z = t) ∧ km = false ∧ km' = true ∧
          ¬ WTBase t)
  | [], _, v, km, v', km', s => by
    simp only [chainR_nil, Prod.mk.injEq, Sum.inr.injEq, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and, false_and, exists_false, or_false, fvRun]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | z :: l, hnd, v, km, v', km', s => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨(km1 | p1) | ⟨v1, km1⟩, sl1⟩, hR, h⟩
      · simp [RF] at hR
      · simp [RF] at hR
      · simp only [RF] at hR
        obtain ⟨-, rfl, hfv, hR⟩ := hR
        rw [chainFB l hl] at h
        obtain ⟨rfl, rfl, hm⟩ := h
        rw [FVR_iff] at hfv
        subst hfv
        refine ⟨rfl, rfl, ?_⟩
        cases hmz : (c z).2
        · rw [hmz] at hR; simp only [Bool.false_eq_true, ↓reduceIte] at hR
          subst hR
          rcases hm with ⟨h1, h2⟩ | ⟨t, ht, h1, h2, h3, h4, h5⟩
          · refine Or.inl ⟨fun z' hz' => ?_, h2⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact hmz
            · exact h1 z' hz'
          · refine Or.inr ⟨t, List.mem_cons_of_mem _ ht, h1, fun z' hz' hm' => ?_, h3, h4, h5⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · simp [hmz] at hm'
            · exact h2 z' hz' hm'
        · rw [hmz] at hR; simp only [↓reduceIte] at hR
          obtain ⟨rfl, rfl, hbase⟩ := hR
          rcases hm with ⟨h1, rfl⟩ | ⟨t, ht, -, -, h, -⟩
          · refine Or.inr ⟨z, List.mem_cons_self, hmz, fun z' hz' hm' => ?_, rfl, rfl, hbase⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · rfl
            · simp [h1 z' hz'] at hm'
          · cases h
    · rintro ⟨rfl, rfl, hm⟩
      cases hmz : (c z).2
      · refine ⟨(.inr (fvNext (c z).1 (WTHasFirst z) v, km), m0 B), ?_, ?_⟩
        · simp [RF, hmz, FVR_iff]
        · rw [chainFB l hl]
          refine ⟨rfl, rfl, ?_⟩
          rcases hm with ⟨h1, h2⟩ | ⟨t, ht, h1, h2, h3, h4, h5⟩
          · exact Or.inl ⟨fun z' hz' => h1 z' (List.mem_cons_of_mem _ hz'), h2⟩
          · rcases List.mem_cons.mp ht with rfl | ht
            · simp [hmz] at h1
            · exact Or.inr ⟨t, ht, h1, fun z' hz' => h2 z' (List.mem_cons_of_mem _ hz'), h3, h4, h5⟩
      · rcases hm with ⟨h1, -⟩ | ⟨t, ht, h1, h2, h3, h4, h5⟩
        · simp [h1 z List.mem_cons_self] at hmz
        · have htz : z = t := h2 z List.mem_cons_self hmz
          subst htz
          refine ⟨(.inr (fvNext (c z).1 (WTHasFirst z) v, true), m0 B), ?_, ?_⟩
          · simp [RF, hmz, FVR_iff, h3, h5]
          · rw [chainFB l hl]
            refine ⟨rfl, rfl, Or.inl ⟨fun z' hz' => ?_, h4⟩⟩
            cases hm' : (c z').2
            · rfl
            · exact absurd (h2 z' (List.mem_cons_of_mem _ hz') hm' ▸ hz') hz

/-- Branch B: the address is not a prefix of the elements with a bottom-row description, and
the tile is not a base tile. -/
def FBadB (c : B → Bool × Bool) : Prop :=
  ((∃ z, (c z).1 = true ∧ ¬ WTHasFirst z) ∨
    ∃ z y, WTLe y z ∧ y ≠ z ∧ (c z).1 = true ∧ (c y).1 = false ∧ WTHasFirst y) ∧
  ∃ t, OneMark c t ∧ ¬ WTBase t

section EsB

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
include hs hlin

theorem chainFB_es : ChainR (RF B) c (.inr (.none, false), m0 B) es (.inr (.done, true), m0 B) ↔
    FBadB c := by
  rw [chainFB c es hs.nodup]
  constructor
  · rintro ⟨-, hrun, hm⟩
    rcases hm with ⟨-, h⟩ | ⟨t, -, hmt, hu, -, -, hbase⟩
    · cases h
    refine ⟨?_, t, ⟨hmt, fun z hz => hu z (hs.mem z) hz⟩, hbase⟩
    have := (fvRun_none c es).mp hrun.symm
    rcases this with ⟨y, -, h⟩ | ⟨l1, z, l2, hl, hbz, y, hy, hby, hHy⟩
    · exact Or.inl ⟨y, h⟩
    · exact Or.inr ⟨z, y, ((hs.mem_suffix_iff hlin hl y).mp hy).1,
        ((hs.mem_suffix_iff hlin hl y).mp hy).2, hbz, hby, hHy⟩
  · rintro ⟨hv, t, ⟨hmt, hu⟩, hbase⟩
    refine ⟨rfl, ((fvRun_none c es).mpr ?_).symm,
      Or.inr ⟨t, hs.mem t, hmt, fun z _ hz => hu z hz, rfl, rfl, hbase⟩⟩
    rcases hv with ⟨y, h⟩ | ⟨z, y, h1, h2, hbz, hby, hHy⟩
    · exact Or.inl ⟨y, hs.mem y, h⟩
    · obtain ⟨l1, l2, hl⟩ := List.append_of_mem (hs.mem z)
      exact Or.inr ⟨l1, z, l2, hl, hbz, y, (hs.mem_suffix_iff hlin hl y).mpr ⟨h1, h2⟩, hby, hHy⟩

end EsB

/-! ### The language of the bottom-row gadget -/

section Lang

variable {o : OTag} (ho : o ≠ .K) (y : B) {es : List B} (hs : IsScan es)
  (hlin : IsLinOrd (WTLe (A := B))) {y0 : B} {rest : List B} (hes : es = y0 :: rest)
include ho hs hlin hes

omit c in
theorem lang_F (w : List (Fin 8)) :
    w ∈ (semNFA o y).acceptsFrom {st0 B (.F .f0)} ↔
      ∃ mid c, NoH mid ∧ w = LDol :: LH :: (mid ++ LD :: cellWord es c) ∧ (FBadA c ∨ FBadB c) := by
  have hlast : ∀ z, WTLe ((y0 :: rest).getLast (List.cons_ne_nil _ _)) z :=
    ((hs.last_iff hlin (p := (y0 :: rest).dropLast) (by rw [hes, List.dropLast_append_getLast]))
      _).mpr rfl
  set last := (y0 :: rest).getLast (List.cons_ne_nil _ _) with hlastdef
  rw [mem_acceptsFrom_single]
  constructor
  · rintro ⟨⟨σ, t1, t2⟩, ht, h⟩
    obtain ⟨s, rfl⟩ := reach_F ho y h
    rw [facc ho] at ht
    obtain ⟨hs', rfl, ht2⟩ := ht
    rcases w with _ | ⟨ℓ1, _ | ⟨ℓ2, w2⟩⟩
    · rw [reach_nil] at h; simp only [st0, Prod.mk.injEq, StTag.F.injEq] at h
      rcases hs' with rfl | rfl <;> simp at h
    · rw [reach_single, st0, fstep_f0 ho] at h
      obtain ⟨-, -, -, h⟩ := h
      simp only [st0, Prod.mk.injEq, StTag.F.injEq] at h
      rcases hs' with rfl | rfl <;> simp at h
    · rw [reach_cons, st0] at h
      obtain ⟨s1, hs1, h⟩ := h
      rw [fstep_f0 ho] at hs1
      obtain ⟨-, -, rfl, rfl⟩ := hs1
      rcases w2 with _ | ⟨ℓ3, w3⟩
      · rw [reach_single, st0, fstep_f1 ho] at h
        obtain ⟨-, -, -, h⟩ := h
        simp only [st0, Prod.mk.injEq, StTag.F.injEq] at h
        rcases hs' with rfl | rfl <;> simp at h
      rw [reach_cons, st0] at h
      obtain ⟨s2, hs2, h⟩ := h
      rw [fstep_f1 ho] at hs2
      obtain ⟨-, -, rfl, rfl⟩ := hs2
      obtain ⟨mid, w4, hw4, hmid, h⟩ := fskip_sound ho y _ _ h
        (by rcases hs' with rfl | rfl <;> simp)
      obtain ⟨c, w5, x0, ⟨k, sl⟩, rfl, h0, hc, h5⟩ :=
        parse_block hs hlin (semNFA o y) TF (RF B) (fstep_cell ho y) (fstep_noncell ho y)
          (st0 B (.F .bs)) (RF0 B) (fstep_bs ho y) (fstep_bs_noncell ho y) hes h
          (by rintro rfl; rw [reach_nil] at h; simp [st0] at h; rcases hs' with rfl | rfl <;>
            simp at h)
          (Or.inr ht2)
      cases w5 with
      | cons ℓ5 w6 =>
        rw [reach_cons] at h5
        obtain ⟨s6, hs6, -⟩ := h5
        exact absurd hs6 (fstep_end ho y hlin _ _ last hlast ℓ5 s6)
      | nil =>
      rw [reach_nil] at h5
      simp only [Prod.mk.injEq] at h5
      obtain ⟨hk, rfl, -⟩ := h5
      refine ⟨mid, c, hmid, by rw [hw4]; simp, ?_⟩
      rcases h0 with h0 | h0
      · have hch : ChainR (RF B) c (.inl (.inl false), m0 B) es (k, m0 B) := by
          rw [hes, chainR_cons]; exact ⟨x0, h0, hc⟩
        rcases k with (km | p) | ⟨v, km⟩
        · simp [TF] at hk; rcases hs' with rfl | rfl <;> simp at hk
        · simp only [TF, StTag.F.injEq] at hk
          subst hk
          rcases hs' with h' | h'
          · cases h'; exact Or.inl ((chainFA_es c hs hlin).mp hch)
          · cases h'
        · exact absurd hch (chainF_inl_not_inr c es _ _ v km _)
      · have hch : ChainR (RF B) c (.inr (.none, false), m0 B) es (k, m0 B) := by
          rw [hes, chainR_cons]; exact ⟨x0, h0, hc⟩
        rcases k with (km | p) | ⟨v, km⟩
        · exact absurd hch (chainF_inr_not_inl c es _ _ _ _ _)
        · exact absurd hch (chainF_inr_not_inl c es _ _ _ _ _)
        · simp only [TF, StTag.F.injEq] at hk
          subst hk
          rcases hs' with h' | h'
          · cases h'
          · cases h'; exact Or.inr ((chainFB_es c hs hlin).mp hch)
  · rintro ⟨mid, c, hmid, rfl, hbad⟩
    have key : ∃ x0 x, RF0 B y0 (c y0) x0 ∧ ChainR (RF B) c x0 rest x ∧
        (TF x.1, x.2, last) ∈ (semNFA o y).accept := by
      rcases hbad with hbad | hbad
      · have hch := (chainFA_es c hs hlin).mpr hbad
        rw [hes, chainR_cons] at hch
        obtain ⟨x0, h0, hc⟩ := hch
        exact ⟨x0, _, Or.inl h0, hc, (facc ho y _ _ _).mpr ⟨Or.inl rfl, rfl, hlast⟩⟩
      · have hch := (chainFB_es c hs hlin).mpr hbad
        rw [hes, chainR_cons] at hch
        obtain ⟨x0, h0, hc⟩ := hch
        exact ⟨x0, _, Or.inr h0, hc, (facc ho y _ _ _).mpr ⟨Or.inr rfl, rfl, hlast⟩⟩
    obtain ⟨x0, x, h0, hc, hacc⟩ := key
    refine ⟨_, hacc, ?_⟩
    rw [reach_cons]
    refine ⟨_, (fstep_f0 ho y _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [reach_cons]
    refine ⟨_, (fstep_f1 ho y _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [show mid ++ LD :: cellWord es c = (mid ++ [LD]) ++ cellWord es c by simp, reach_append]
    exact ⟨_, fskip_complete ho y mid hmid, (scan_block hs hlin _ TF (RF B) (fstep_cell ho y) _ _
      (fstep_bs ho y) hes c _).mpr ⟨x0, x, h0, hc, rfl⟩⟩

end Lang

end Proof
