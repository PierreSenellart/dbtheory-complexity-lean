import Proof.FORun
import Proof.Occ

/-!
# FO(TC) macros over the events of a content machine
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator

variable {α : Type} {S : Type} [Fintype S]

/-- The machine, the word, and the number occurrences whose events it produces. -/
structure EvCtx (M : Ordered.Structure wordLang) (w : List Bool) (c : ℕ) (m : CM S)
    (occs : List (Kind × ℕ)) : Prop where
  word : WordCtx M w c S
  events : (outsW m w).filterMap id = occs.flatMap blk
  faithful : m.Faithful

section Macros

variable (m : CM S) (c : ℕ)

/-- An event at `x`. -/
noncomputable def fEvt (x : α) : Fm α := fRole m c (fun o => o.isSome) x
/-- A data event at `x`. -/
noncomputable def fDat (x : α) : Fm α :=
  fRole m c (fun o => match o with | some e => e.isData | none => false) x
/-- An end event at `x`. -/
noncomputable def fFin (x : α) : Fm α :=
  fRole m c (fun o => match o with | some e => !e.isData | none => false) x
/-- The first event of a number of a kind satisfying `P` at `x`. -/
noncomputable def fFirstK (P : Kind → Bool) (x : α) : Fm α :=
  fRole m c (fun o => match o with | some e => e.first && P e.kind | none => false) x

/-- `y` is the event after the event `x`. -/
noncomputable def fNextEv (x y : α) : Fm α :=
  fAnd (fEvt m c x) (fAnd (fEvt m c y) (fAnd (fLt x y)
    (fAll (fImp (fAnd (fLt (some x) none) (fLt none (some y))) (fNot (fEvt m c none))))))

/-- `y` is the first number occurrence after `x`. -/
noncomputable def fNextFirst (x y : α) : Fm α :=
  fAnd (fFirstK m c (fun _ => true) y) (fAnd (fLt x y)
    (fAll (fImp (fAnd (fLt (some x) none) (fLt none (some y)))
      (fNot (fFirstK m c (fun _ => true) none)))))

/-- The body of the number comparison closure. -/
noncomputable def eqBody : Fm (α ⊕ Fin (2 * 2)) :=
  fAnd (fDat m c (.inr (i4 0))) (fAnd (fDat m c (.inr (i4 1)))
    (fAnd (fIff (fBit (.inr (i4 0))) (fBit (.inr (i4 1))))
      (fAnd (fNextEv m c (.inr (i4 0)) (.inr (i4 2))) (fNextEv m c (.inr (i4 1)) (.inr (i4 3))))))

/-- The numbers starting at `x` and `y` are equal. -/
noncomputable def fNumEq (x y : α) : Fm α :=
  fEx (fEx (fAnd (fFin m c (some none)) (fAnd (fFin m c none)
    (TC.tc (k := 2) (eqBody m c)
      (TC.pair ![Term.var (some (some x)), Term.var (some (some y))]
        ![Term.var (some none), Term.var none])))))

/-- The number starting at `x` has the binary digits `l`. -/
noncomputable def fNumIs : List Bool → {α : Type} → α → Fm α
  | [], _, x => fFin m c x
  | b :: l, _, x => fAnd (fDat m c x) (fAnd (fIff (fBit x) (fConst b))
      (fEx (fAnd (fNextEv m c (some x) none) (fNumIs l none))))

end Macros

section Semantics

variable {M : Ordered.Structure wordLang} {w : List Bool} {c : ℕ} {m : CM S}
  {occs : List (Kind × ℕ)} (h : EvCtx M w c m occs)
include h

local notation "E" => List.filterMap id (outsW m w)

theorem rl_evt (v : α → Fin M.size) (x : α) : Rl M (fEvt m c x) v ↔ IsEv (outsW m w) (v x).val := by
  rw [fEvt, rl_role h.word]
  simp [IsEv]

theorem rl_dat (v : α → Fin M.size) (x : α) {j : ℕ} (hx : IsEvAt (outsW m w) (v x).val j) :
    Rl M (fDat m c x) v ↔ (E[j]'hx.lt_length).isData := by
  rw [fDat, rl_role h.word]
  constructor
  · rintro ⟨_, hP⟩; rw [hx.getElem] at hP; exact hP
  · intro hd; refine ⟨by simpa using hx.1, ?_⟩; rw [hx.getElem]; exact hd

theorem rl_fin (v : α → Fin M.size) (x : α) {j : ℕ} (hx : IsEvAt (outsW m w) (v x).val j) :
    Rl M (fFin m c x) v ↔ (E[j]'hx.lt_length).isData = false := by
  rw [fFin, rl_role h.word]
  constructor
  · rintro ⟨_, hP⟩; rw [hx.getElem] at hP; simpa using hP
  · intro hd; refine ⟨by simpa using hx.1, ?_⟩; rw [hx.getElem]; simpa using hd

theorem rl_firstK (P : Kind → Bool) (v : α → Fin M.size) (x : α) :
    Rl M (fFirstK m c P x) v ↔ ∃ j, ∃ hx : IsEvAt (outsW m w) (v x).val j,
      (E[j]'hx.lt_length).first = true ∧ P (E[j]'hx.lt_length).kind = true := by
  rw [fFirstK, rl_role h.word]
  constructor
  · rintro ⟨hxl, hP⟩
    have hxl' : (v x).val < (outsW m w).length := by simpa using hxl
    cases hO : (outsW m w)[(v x).val] with
    | none => simp [hO] at hP
    | some e =>
      have hev : IsEv (outsW m w) (v x).val := ⟨hxl', by simp [hO]⟩
      have hx := hev.isEvAt
      refine ⟨_, hx, ?_⟩
      have := hx.getElem
      rw [hO, Option.some_inj] at this
      rw [← this]
      simp only [hO, Bool.and_eq_true] at hP
      exact hP
  · rintro ⟨j, hx, h1, h2⟩
    refine ⟨by simpa using hx.1, ?_⟩
    rw [hx.getElem]
    simp only [Bool.and_eq_true]
    exact ⟨h1, h2⟩

theorem rl_nextEv (v : α → Fin M.size) (x y : α) :
    Rl M (fNextEv m c x y) v ↔ ∃ j, IsEvAt (outsW m w) (v x).val j ∧ IsEvAt (outsW m w) (v y).val (j + 1) := by
  simp only [fNextEv, rl_and, rl_evt h, rl_lt, rl_all, rl_imp, rl_not, Option.elim]
  constructor
  · rintro ⟨hx, hy, hxy, hb⟩
    refine ⟨_, hx.isEvAt, (next_iff hx.isEvAt hy).mp ⟨Fin.lt_def.mp hxy, fun z h1 h2 hz => ?_⟩⟩
    have hzl : z < M.size := by
      have := hz.1; rw [length_outsW] at this; have := h.word.size_eq; omega
    exact hb ⟨z, hzl⟩ ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩ hz
  · rintro ⟨j, hx, hy⟩
    have := (next_iff hx hy.isEv).mpr hy
    refine ⟨hx.isEv, hy.isEv, Fin.lt_def.mpr this.1, fun z hz => ?_⟩
    exact this.2 z.val (Fin.lt_def.mp hz.1) (Fin.lt_def.mp hz.2)

end Semantics

/-! ### Number occurrences -/

/-- The first event of occurrence `i` is at position `x`. -/
def OccAt (Os : List (Option Ev)) (occs : List (Kind × ℕ)) (i x : ℕ) : Prop :=
  IsEvAt Os x (offB blk occs i)

/-- The event of index `off i + t`. -/
theorem occ_event {occs : List (Kind × ℕ)} {i t : ℕ} (hi : i < occs.length)
    (ht : t ≤ occs[i].2.bits.length) :
    (occs.flatMap blk)[offB blk occs i + t]? =
      some (if h : t < occs[i].2.bits.length then .data occs[i].1 (t == 0) occs[i].2.bits[t]
        else .fin occs[i].1 occs[i].2.bits.isEmpty) := by
  rw [flatMap_getElem? hi (by rw [blk_ne]; omega), List.getElem?_eq_getElem (by rw [blk_ne]; omega)]
  simp only [blk]
  rw [natEvs_getElem]
  simp

theorem occ_decomp {occs : List (Kind × ℕ)} {j : ℕ} (hj : j < (occs.flatMap blk).length) :
    ∃ i, ∃ hi : i < occs.length, ∃ t, t ≤ occs[i].2.bits.length ∧ j = offB blk occs i + t := by
  obtain ⟨i, hi, t, ht, rfl⟩ := flatMap_decomp hj
  rw [blk_ne] at ht
  exact ⟨i, hi, t, by omega, rfl⟩

theorem offB_lt_length {occs : List (Kind × ℕ)} {i t : ℕ} (hi : i < occs.length)
    (ht : t ≤ occs[i].2.bits.length) : offB blk occs i + t < (occs.flatMap blk).length := by
  have := offB_mono (f := blk) (l := occs) (show i + 1 ≤ occs.length by omega)
  rw [offB_length, offB_succ hi, blk_ne] at this
  omega

theorem offB_strictMono {occs : List (Kind × ℕ)} {i i' : ℕ} (hi : i' < occs.length) (h : i < i') :
    offB blk occs i < offB blk occs i' := by
  have h1 := offB_mono (f := blk) (l := occs) (show i + 1 ≤ i' by omega)
  have hi2 : i < occs.length := by omega
  rw [offB_succ hi2, blk_ne] at h1
  omega

section OccSemantics

variable {M : Ordered.Structure wordLang} {w : List Bool} {c : ℕ} {m : CM S}
  {occs : List (Kind × ℕ)} (h : EvCtx M w c m occs)
include h


theorem evAt_eq {x j : ℕ} (hx : IsEvAt (outsW m w) x j) :
    (occs.flatMap blk)[j]? = some ((List.filterMap id (outsW m w))[j]'hx.lt_length) := by
  rw [← h.events, List.getElem?_eq_getElem]

theorem exists_occAt {i : ℕ} (hi : i < occs.length) : ∃ x, OccAt (outsW m w) occs i x := by
  apply exists_isEvAt
  rw [h.events]
  have := offB_lt_length (occs := occs) hi (t := 0) (Nat.zero_le _)
  simpa using this

theorem OccAt.unique {i x y : ℕ} (hx : OccAt (outsW m w) occs i x) (hy : OccAt (outsW m w) occs i y) : x = y :=
  IsEvAt.unique hx hy

omit h in
theorem OccAt.lt {i x : ℕ} (hx : OccAt (outsW m w) occs i x) : x < w.length := by
  have := hx.1; simpa using this

/-- The event at index `off i + t`, for a position `a` holding it. -/
theorem walk_event {i t a : ℕ} (hi : i < occs.length) (ht : t ≤ occs[i].2.bits.length)
    (ha : IsEvAt (outsW m w) a (offB blk occs i + t)) :
    (List.filterMap id (outsW m w))[offB blk occs i + t]'ha.lt_length =
      if h : t < occs[i].2.bits.length then .data occs[i].1 (t == 0) occs[i].2.bits[t]
        else .fin occs[i].1 occs[i].2.bits.isEmpty := by
  have h1 := evAt_eq h ha
  rw [occ_event hi ht] at h1
  exact (Option.some_inj.mp h1).symm

theorem rl_firstK_occ (P : Kind → Bool) (v : α → Fin M.size) (x : α) :
    Rl M (fFirstK m c P x) v ↔
      ∃ i, ∃ hi : i < occs.length, OccAt (outsW m w) occs i (v x).val ∧ P occs[i].1 = true := by
  rw [rl_firstK h]
  constructor
  · rintro ⟨j, hx, h1, h2⟩
    have hj := hx.lt_length
    rw [h.events] at hj
    obtain ⟨i, hi, t, ht, rfl⟩ := occ_decomp hj
    have he := walk_event h hi ht hx
    rw [he] at h1 h2
    have ht0 : t = 0 := by
      split at h1
      · simpa [Ev.first] using h1
      · simp only [Ev.first, List.isEmpty_iff] at h1
        have := List.length_eq_zero_iff.mpr h1; omega
    subst ht0
    refine ⟨i, hi, by simpa [OccAt] using hx, ?_⟩
    split at h2 <;> simpa [Ev.kind] using h2
  · rintro ⟨i, hi, hx, hP⟩
    refine ⟨_, hx, ?_⟩
    have he := walk_event h hi (Nat.zero_le _) (t := 0) (by simpa [OccAt] using hx)
    simp only [Nat.add_zero] at he
    rw [he]
    split <;> simp_all [Ev.first, Ev.kind]

theorem rl_nextFirst_occ {i : ℕ} (hi : i < occs.length) (v : α → Fin M.size) (x y : α)
    (hx : OccAt (outsW m w) occs i (v x).val) :
    Rl M (fNextFirst m c x y) v ↔ ∃ _ : i + 1 < occs.length, OccAt (outsW m w) occs (i + 1) (v y).val := by
  simp only [fNextFirst, rl_and, rl_firstK_occ h, rl_lt, rl_all, rl_imp, rl_not, Option.elim,
    and_true]
  constructor
  · rintro ⟨⟨i', hi', hy⟩, hxy, hb⟩
    have hlt : i < i' := by
      have := (IsEvAt.lt_iff hx hy).mp (Fin.lt_def.mp hxy)
      by_contra hc
      have := offB_mono (f := blk) (l := occs) (show i' ≤ i by omega)
      omega
    by_cases heq : i' = i + 1
    · subst heq; exact ⟨hi', hy⟩
    · exfalso
      obtain ⟨z, hz⟩ := exists_occAt h (show i + 1 < occs.length by omega)
      have hzl : z < M.size := by
        have := hz.lt; have := h.word.size_eq; omega
      refine hb ⟨z, hzl⟩ ⟨Fin.lt_def.mpr ((IsEvAt.lt_iff hx hz).mpr (offB_strictMono (by omega)
        (by omega))), Fin.lt_def.mpr ((IsEvAt.lt_iff hz hy).mpr (offB_strictMono hi'
        (by omega)))⟩ ⟨i + 1, by omega, hz⟩
  · rintro ⟨hi', hy⟩
    refine ⟨⟨i + 1, hi', hy⟩, Fin.lt_def.mpr ((IsEvAt.lt_iff hx hy).mpr
      (offB_strictMono hi' (by omega))), ?_⟩
    rintro z ⟨h1, h2⟩ ⟨i'', hi'', hz⟩
    have a1 := (IsEvAt.lt_iff hx hz).mp (Fin.lt_def.mp h1)
    have a2 := (IsEvAt.lt_iff hz hy).mp (Fin.lt_def.mp h2)
    have b1 : i < i'' := by
      by_contra hc
      have := offB_mono (f := blk) (l := occs) (show i'' ≤ i by omega); omega
    have b2 : i'' < i + 1 := by
      by_contra hc
      have := offB_mono (f := blk) (l := occs) (show i + 1 ≤ i'' by omega); omega
    omega

omit h in
theorem isEvAt_index_unique {x j j' : ℕ} (hj : IsEvAt (outsW m w) x j) (hj' : IsEvAt (outsW m w) x j') : j = j' := by
  obtain ⟨_, _, rfl⟩ := hj; obtain ⟨_, _, rfl⟩ := hj'; rfl

/-- The facts about a position holding the event `off i + t` of occurrence `i`. -/
theorem walk_facts {i t : ℕ} (hi : i < occs.length) (ht : t ≤ occs[i].2.bits.length)
    (v : α → Fin M.size) (a : α) (ha : IsEvAt (outsW m w) (v a).val (offB blk occs i + t)) :
    (Rl M (fDat m c a) v ↔ t < occs[i].2.bits.length) ∧
    (Rl M (fFin m c a) v ↔ t = occs[i].2.bits.length) ∧
    (∀ ht' : t < occs[i].2.bits.length, (Rl M (fBit a) v ↔ occs[i].2.bits[t] = true)) := by
  have he := walk_event h hi ht ha
  refine ⟨?_, ?_, ?_⟩
  · rw [rl_dat h v a ha, he]
    split <;> simp_all [Ev.isData]
  · rw [rl_fin h v a ha, he]
    split
    · simp [Ev.isData]; omega
    · simp [Ev.isData]; omega
  · intro ht'
    rw [rl_bit]
    have hO := ha.getElem
    rw [he, dite_cond_eq_true (eq_true ht')] at hO
    have hw := h.faithful.outs _ _ _ (by simpa using ha.1) hO
    have hlt : (v a).val < w.length := by simpa using ha.1
    simp only [List.getElem_map, Option.some.injEq] at hw
    have hb := h.word.bits (v a) hlt
    rw [hw] at hb
    simp only [bitB, decide_eq_true_eq] at hb
    constructor
    · intro hbit; rw [← hb]; simpa using hbit
    · intro hbit; rw [← hb] at hbit; simpa using hbit

theorem walk_next {i t : ℕ} (v : α → Fin M.size) (a b : α)
    (ha : IsEvAt (outsW m w) (v a).val (offB blk occs i + t)) :
    Rl M (fNextEv m c a b) v ↔ IsEvAt (outsW m w) (v b).val (offB blk occs i + t + 1) := by
  rw [rl_nextEv h]
  constructor
  · rintro ⟨j, hj, hb⟩
    rwa [isEvAt_index_unique hj ha] at hb
  · intro hb; exact ⟨_, ha, hb⟩

omit h in
theorem bits_inj {a b : ℕ} (hab : a.bits = b.bits) : a = b := by
  have := (Turing.MultiTapeTM.encNat).injective (a₁ := a) (a₂ := b)
  simp only [Turing.MultiTapeTM.encNat_apply] at this
  exact this hab

/-- The walk invariant of the comparison closure. -/
def EqInv (Os : List (Option Ev)) (occs : List (Kind × ℕ)) (i j : ℕ) (hi : i < occs.length)
    (hj : j < occs.length) {N : ℕ} (us : Fin 2 → Fin N) : Prop :=
  ∃ t, t ≤ occs[i].2.bits.length ∧ t ≤ occs[j].2.bits.length ∧
    IsEvAt Os (us 0).val (offB blk occs i + t) ∧ IsEvAt Os (us 1).val (offB blk occs j + t) ∧
    occs[i].2.bits.take t = occs[j].2.bits.take t

theorem rl_numEq_occ {i j : ℕ} (hi : i < occs.length) (hj : j < occs.length)
    (v : α → Fin M.size) (x y : α) (hx : OccAt (outsW m w) occs i (v x).val)
    (hy : OccAt (outsW m w) occs j (v y).val) :
    Rl M (fNumEq m c x y) v ↔ occs[i].2 = occs[j].2 := by
  simp only [fNumEq, rl_ex, rl_and, rl_tc]
  -- the step relation
  have step : ∀ (v'' : Option (Option α) → Fin M.size) (us vs : Fin 2 → Fin M.size),
      EqInv (outsW m w) occs i j hi hj us →
      Rl M (eqBody m c) (Sum.elim v'' (TC.pair us vs)) → EqInv (outsW m w) occs i j hi hj vs := by
    rintro v'' us vs ⟨t, ht1, ht2, hu0, hu1, htake⟩ hr
    simp only [eqBody, rl_and, rl_iff] at hr
    obtain ⟨hd0, hd1, hbit, hn0, hn1⟩ := hr
    have f0 := walk_facts h hi ht1 (Sum.elim v'' (TC.pair us vs)) (.inr (i4 0)) hu0
    have f1 := walk_facts h hj ht2 (Sum.elim v'' (TC.pair us vs)) (.inr (i4 1)) hu1
    have hlt0 := f0.1.mp hd0
    have hlt1 := f1.1.mp hd1
    have hb := (f0.2.2 hlt0).symm.trans (hbit.trans (f1.2.2 hlt1))
    have hn0' := (walk_next h (Sum.elim v'' (TC.pair us vs)) (.inr (i4 0)) (.inr (i4 2)) hu0).mp hn0
    have hn1' := (walk_next h (Sum.elim v'' (TC.pair us vs)) (.inr (i4 1)) (.inr (i4 3)) hu1).mp hn1
    refine ⟨t + 1, hlt0, hlt1, hn0', hn1', ?_⟩
    rw [← List.take_append_getElem hlt0, ← List.take_append_getElem hlt1, htake]
    congr 2
    cases h1 : occs[i].2.bits[t] <;> cases h2 : occs[j].2.bits[t] <;> simp_all
  constructor
  · rintro ⟨a, b, hfa, hfb, hr⟩
    have hsrc : (fun k => (![(Term.var (some (some x)) : Lw.Term (Option (Option α))),
        Term.var (some (some y))] k).realize
        (fun o => Option.elim o b fun o => Option.elim o a v)) = ![v x, v y] :=
      fin2_ext (by simp) (by simp)
    have htgt : (fun k => (![(Term.var (some none) : Lw.Term (Option (Option α))),
        Term.var none] k).realize
        (fun o => Option.elim o b fun o => Option.elim o a v)) = ![a, b] :=
      fin2_ext (by simp) (by simp)
    rw [hsrc, htgt] at hr
    have hinv' : ∀ B, Relation.ReflTransGen (fun us vs => Rl M (eqBody m c)
        (Sum.elim (fun o => Option.elim o b fun o => Option.elim o a v) (TC.pair us vs)))
        ![v x, v y] B → EqInv (outsW m w) occs i j hi hj B := by
      intro B hB
      induction hB with
      | refl => exact ⟨0, Nat.zero_le _, Nat.zero_le _, hx, hy, rfl⟩
      | tail _ hst ih => exact step _ _ _ ih hst
    have hinv := hinv' _ hr
    obtain ⟨t, ht1, ht2, hb0, hb1, htake⟩ := hinv
    have e1 := (walk_facts h hi ht1 (fun o => Option.elim o b fun o => Option.elim o a v)
      (some none) hb0).2.1.mp hfa
    have e2 := (walk_facts h hj ht2 (fun o => Option.elim o b fun o => Option.elim o a v)
      none hb1).2.1.mp hfb
    have : occs[i].2.bits = occs[j].2.bits := by
      rw [← List.take_length (l := occs[i].2.bits), ← List.take_length (l := occs[j].2.bits),
        ← e1, ← e2]
      exact htake
    exact bits_inj this
  · intro heq
    have hbb : occs[i].2.bits = occs[j].2.bits := by rw [heq]
    have hlen : occs[i].2.bits.length = occs[j].2.bits.length := by rw [hbb]
    have hp : ∀ t ≤ occs[i].2.bits.length, ∃ p : Fin M.size,
        IsEvAt (outsW m w) p.val (offB blk occs i + t) := by
      intro t ht
      obtain ⟨p, hp⟩ := exists_isEvAt (O := outsW m w) (j := offB blk occs i + t)
        (by rw [h.events]; exact offB_lt_length hi ht)
      have := hp.1; rw [length_outsW] at this; have := h.word.size_eq
      exact ⟨⟨p, by omega⟩, hp⟩
    have hq : ∀ t ≤ occs[i].2.bits.length, ∃ q : Fin M.size,
        IsEvAt (outsW m w) q.val (offB blk occs j + t) := by
      intro t ht
      obtain ⟨q, hq⟩ := exists_isEvAt (O := outsW m w) (j := offB blk occs j + t)
        (by rw [h.events]; exact offB_lt_length hj (by omega))
      have := hq.1; rw [length_outsW] at this; have := h.word.size_eq
      exact ⟨⟨q, by omega⟩, hq⟩
    choose p hp' using hp
    choose q hq' using hq
    have hpl := hp' occs[i].2.bits.length le_rfl
    have hql := hq' occs[i].2.bits.length le_rfl
    refine ⟨p occs[i].2.bits.length le_rfl, q occs[i].2.bits.length le_rfl, ?_, ?_, ?_⟩
    · exact (walk_facts h hi le_rfl _ (some none) hpl).2.1.mpr rfl
    · exact (walk_facts h hj (by omega) _ none (t := occs[i].2.bits.length) hql).2.1.mpr (by omega)
    · have path : ∀ t (ht : t ≤ occs[i].2.bits.length), Relation.ReflTransGen
          (fun us vs => Rl M (eqBody m c) (Sum.elim
            (fun o => Option.elim o (q occs[i].2.bits.length le_rfl) fun o => Option.elim o (p occs[i].2.bits.length le_rfl) v)
              (TC.pair us vs)))
          ![v x, v y] ![p t ht, q t ht] := by
        intro t
        induction t with
        | zero =>
          intro ht
          have e1 : p 0 ht = v x := Fin.ext (IsEvAt.unique (hp' 0 ht) (by simpa [OccAt] using hx))
          have e2 : q 0 ht = v y := Fin.ext (IsEvAt.unique (hq' 0 ht) (by simpa [OccAt] using hy))
          rw [e1, e2]
        | succ t ih =>
          intro ht
          refine (ih (by omega)).tail ?_
          set V := Sum.elim (fun o => Option.elim o (q occs[i].2.bits.length le_rfl) fun o =>
              Option.elim o (p occs[i].2.bits.length le_rfl) v)
            (TC.pair ![p t (by omega), q t (by omega)] ![p (t + 1) ht, q (t + 1) ht])
          have hu0 : IsEvAt (outsW m w) (V (.inr (i4 0))).val (offB blk occs i + t) :=
            hp' t (by omega)
          have hu1 : IsEvAt (outsW m w) (V (.inr (i4 1))).val (offB blk occs j + t) :=
            hq' t (by omega)
          have htj : t < occs[j].2.bits.length := by omega
          have f0 := walk_facts h hi (by omega) V (.inr (i4 0)) hu0
          have f1 := walk_facts h hj (by omega) V (.inr (i4 1)) hu1
          simp only [eqBody, rl_and, rl_iff]
          refine ⟨f0.1.mpr (by omega), f1.1.mpr htj, ?_, ?_, ?_⟩
          · rw [f0.2.2 (by omega), f1.2.2 htj]
            have : occs[i].2.bits[t]'(by omega) = occs[j].2.bits[t] := by simp only [hbb]
            rw [this]
          · exact (walk_next h V (.inr (i4 0)) (.inr (i4 2)) hu0).mpr (by
              rw [Nat.add_assoc]; exact hp' (t + 1) ht)
          · exact (walk_next h V (.inr (i4 1)) (.inr (i4 3)) hu1).mpr (by
              rw [Nat.add_assoc]; exact hq' (t + 1) ht)
      have := path occs[i].2.bits.length le_rfl
      convert this using 1
      · exact fin2_ext (by simp) (by simp)
      · exact fin2_ext (by simp) (by simp)

theorem rl_numIs_walk {i : ℕ} (hi : i < occs.length) (l : List Bool) :
    ∀ {α : Type} (t : ℕ) (ht : t ≤ occs[i].2.bits.length) (v : α → Fin M.size) (x : α),
      IsEvAt (outsW m w) (v x).val (offB blk occs i + t) →
      (Rl M (fNumIs m c l x) v ↔ occs[i].2.bits.drop t = l) := by
  induction l with
  | nil =>
    intro α t ht v x hx
    rw [fNumIs, (walk_facts h hi ht v x hx).2.1, List.drop_eq_nil_iff]
    omega
  | cons b l ih =>
    intro α t ht v x hx
    have f := walk_facts h hi ht v x hx
    simp only [fNumIs, rl_and, rl_iff, rl_const, rl_ex, f.1]
    constructor
    · rintro ⟨hlt, hb, y, hn, hl⟩
      have hy := (walk_next h (fun o => Option.elim o y v) (some x) none hx).mp hn
      have := (ih (t + 1) hlt _ none (by rw [← Nat.add_assoc]; exact hy)).mp hl
      rw [List.drop_eq_getElem_cons hlt, this]
      congr 1
      have := f.2.2 hlt
      cases hb' : occs[i].2.bits[t] <;> cases b <;> simp_all
    · intro hd
      have hlt : t < occs[i].2.bits.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        exact List.cons_ne_nil _ _ hd.symm
      rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at hd
      refine ⟨hlt, ?_, ?_⟩
      · rw [f.2.2 hlt, hd.1]
      · obtain ⟨p, hp⟩ := exists_isEvAt (O := outsW m w) (j := offB blk occs i + (t + 1))
          (by rw [h.events]; exact offB_lt_length hi hlt)
        have := hp.1; rw [length_outsW] at this; have := h.word.size_eq
        refine ⟨⟨p, by omega⟩, ?_, ?_⟩
        · exact (walk_next h _ (some x) none hx).mpr (by rw [Nat.add_assoc]; exact hp)
        · exact (ih (t + 1) hlt _ none (by exact hp)).mpr hd.2

theorem rl_numIs_occ {i : ℕ} (hi : i < occs.length) (l : List Bool) (v : α → Fin M.size) (x : α)
    (hx : OccAt (outsW m w) occs i (v x).val) :
    Rl M (fNumIs m c l x) v ↔ occs[i].2.bits = l := by
  rw [rl_numIs_walk h hi l 0 (Nat.zero_le _) v x (by simpa [OccAt] using hx), List.drop_zero]

end OccSemantics

end Proof
