import Proof.Dom

/-! # Letters of the output, at the level of raw tags and coordinates -/

namespace Proof

open DescriptiveComplexity Spec

namespace Conc

noncomputable section

open Classical

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (M : TMData A)

/-- The marker of a token, read off its tags. -/
def markerRaw (f : Fin 5) (tt : Fin 3 × Fin 11 × Fin 3) : Letter :=
  if f = 4 then .goal else if tt.2.2 = 0 then (if tt.1 = 0 then .rule else .body) else .arg

/-- Descriptors of the name of a token. -/
inductive ND where
  | cst (k : Fin 11) | lab (k : Fin 4) | ivar | src | succSrc | pmn

def avt4 (a : Fin 11) : Fin 4 := ⟨a.val % 4, Nat.mod_lt _ (by norm_num)⟩

def ndOf (rt : Fin 5 × (Fin 4 → Fin 11)) (tt : Fin 3 × Fin 11 × Fin 3) : ND :=
  if rt.1 = 4 then .cst 0 else
  if tt.1 = 0 then (if tt.2.2 = 0 then (if rt.1 = 1 ∨ rt.1 = 3 then .cst 1 else .cst 0) else .cst 6)
  else if tt.1 = 1 then (if tt.2.2 = 0 then .cst 2 else if tt.2.2 = 1 then .src else .succSrc)
  else if tt.2.2 = 0 then
    (if rt.1 = 0 then .cst 1 else if rt.1 = 1 then (if tt.2.1 = 0 then .lab 0 else .cst 1)
      else if rt.1 = 2 then .lab 1 else .lab (avt4 tt.2.1))
  else
    (if rt.1 = 0 then .cst 6 else if rt.1 = 1 then (if tt.2.1 = 0 then .cst 6 else .cst 7)
      else if rt.1 = 2 then .ivar else
        (if tt.2.1 = 0 then .cst 6 else if tt.2.1 = 1 then .cst 7 else if tt.2.1 = 2 then .pmn
          else .cst 10))

def c2k (k : Fin 4) : Fin 11 := ⟨2 * k.val, by omega⟩
def c2k1 (k : Fin 4) : Fin 11 := ⟨2 * k.val + 1, by omega⟩

/-- The slot a descriptor denotes, in an element. -/
def ndSem : ND → E A → Slot A
  | .cst k, _ => slotDec k (m A) (m A)
  | .lab k, e => .Q (labDec (e.1.1.2 k) (e.2 (c2k k)) (e.2 (c2k1 k)))
  | .ivar, e => slotDec (e.1.1.2 0) (e.2 0) (e.2 1)
  | .src, e => slotDec e.1.2.1.2.1 (e.2 8) (m A)
  | .succSrc, e => succV M (slotDec e.1.2.1.2.1 (e.2 8) (m A))
  | .pmn, _ => pmin M

theorem slotY_srcs {σ : Slot A} (h : σ ∈ srcs M) : slotY σ = m A := keyS_src h

theorem nd_enc (r : RD A) (t : TD A) (d : DD A) (ht : t ∈ tdList M r) :
    ndSem M (ndOf (rT r) (tT t)) (enc (r, t, d)) = nameSlot M r t := by
  have hσ : ∀ σ ∈ srcs M, slotDec (slotT σ) (slotX σ) (m A) = σ := fun σ h => by
    rw [← slotY_srcs M h, slotDec_enc]
  by_cases hr : r = .goal
  · subst hr
    simp only [tdList, List.mem_singleton] at ht; subst ht
    rfl
  have htd : tdList M r = [TD.hd 0, TD.hd 1] ++
      (srcs M).flatMap (fun σ => [TD.pa σ 0, TD.pa σ 1, TD.pa σ 2]) ++ tails r := by
    cases r <;> simp_all [tdList]
  have h4 : (rT r).1 ≠ 4 := by cases r <;> simp_all [rT]
  rw [htd] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
  rcases ht with ((rfl | rfl) | ⟨σ, hs, rfl | rfl | rfl⟩) | ht
  · cases r <;> simp_all [ndOf, rT, tT, ndSem, nameSlot, headSlot, slotDec]
  · cases r <;> simp_all [ndOf, rT, tT, ndSem, nameSlot, slotDec]
  · simp [ndOf, h4, tT, ndSem, nameSlot, slotDec]
  · simp [ndOf, h4, tT, ndSem, nameSlot, enc, tC, hσ σ hs]
  · simp [ndOf, h4, tT, ndSem, nameSlot, enc, tC, hσ σ hs]
  · obtain ⟨a, j, rfl, ha⟩ := (mem_tails r t).mp ht
    cases r with
    | goal => exact absurd rfl hr
    | gf =>
      simp only [rT, nTail] at ha
      fin_cases a <;> fin_cases j <;> simp_all [ndOf, rT, tT, ndSem, nameSlot, tailSlot, slotDec]
    | ch ℓ =>
      simp only [rT, nTail] at ha
      fin_cases a <;> fin_cases j <;> try (simp at ha)
      all_goals simp [ndOf, rT, tT, ndSem, nameSlot, tailSlot, slotDec, enc, rC, c2k, c2k1,
        labDec_enc]
    | ini σ ℓ =>
      simp only [rT, nTail] at ha
      fin_cases a <;> fin_cases j <;> try (simp at ha)
      all_goals simp [ndOf, rT, tT, ndSem, nameSlot, tailSlot, enc, rC, c2k, c2k1,
        labDec_enc, slotDec_enc]
    | win a' b' c' d' =>
      simp only [rT, nTail] at ha
      fin_cases a <;> fin_cases j <;> try (simp at ha)
      all_goals simp [ndOf, rT, tT, ndSem, nameSlot, tailSlot, slotDec, enc, rC, c2k, c2k1,
        labDec_enc, avt4, succV]

/-! ### Equality with the name, in first-order friendly form -/

def labSlotT (t : Fin 11) : Fin 11 := if t = 1 then 4 else if t = 2 then 5 else 3

def PminP (st : Fin 11) (x : A) : Prop :=
  (st = 8 ∧ MinPos M.Le M.Posn x) ∨ (st = 9 ∧ ¬ ∃ p, MinPos M.Le M.Posn p)

def SuccP (p : A) (st : Fin 11) (x : A) : Prop :=
  (st = 8 ∧ SuccPos M.Le M.Posn p x) ∨ (st = 9 ∧ ¬ ∃ q, SuccPos M.Le M.Posn p q)

def NameEqD : ND → E A → Prop
  | .cst k, e => e.1.2.2.2 = k
  | .lab k, e => e.1.2.2.2 = labSlotT (e.1.1.2 k) ∧ e.2 9 = e.2 (c2k k) ∧ e.2 10 = e.2 (c2k1 k)
  | .ivar, e => e.1.2.2.2 = e.1.1.2 0 ∧ e.2 9 = e.2 0 ∧ e.2 10 = e.2 1
  | .src, e => e.1.2.2.2 = e.1.2.1.2.1 ∧ e.2 9 = e.2 8
  | .succSrc, e => (e.1.2.1.2.1 = 6 ∧ e.1.2.2.2 = 7) ∨
      (e.1.2.1.2.1 = 7 ∧ PminP M e.1.2.2.2 (e.2 9)) ∨
      (e.1.2.1.2.1 = 8 ∧ SuccP M (e.2 8) e.1.2.2.2 (e.2 9)) ∨ (e.1.2.1.2.1 = 9 ∧ e.1.2.2.2 = 10)
  | .pmn, e => PminP M e.1.2.2.2 (e.2 9)

theorem slotDec_eq_iff {st st' : Fin 11} {x y x' y' : A} (h : SlotOK st x y)
    (h' : SlotOK st' x' y') : slotDec st x y = slotDec st' x' y' ↔ st = st' ∧ x = x' ∧ y = y' := by
  constructor
  · intro e
    rw [slotOK_iff] at h h'
    refine ⟨?_, ?_, ?_⟩
    · rw [← h.1, ← h'.1, e]
    · rw [← h.2.1, ← h'.2.1, e]
    · rw [← h.2.2, ← h'.2.2, e]
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem slotOK_m (k : Fin 11) : SlotOK k (m A) (m A) := by
  unfold SlotOK; fin_cases k <;> simp

theorem slotOK_of_srcOK {t : Fin 11} {x y : A} (h : SrcOK M t x y) : SlotOK t x y := by
  unfold SrcOK at h; unfold SlotOK
  rcases h with ⟨h | h | h, rfl, rfl⟩ | ⟨rfl, -, rfl⟩ <;> subst_vars <;> simp

theorem slotOK_of_labOK {t : Fin 11} {x y : A} (h : LabOK t x y) : SlotOK (labSlotT t) x y := by
  unfold LabOK at h; unfold SlotOK labSlotT
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;> simp

theorem Q_labDec {t : Fin 11} {x y : A} (h : LabOK t x y) :
    Slot.Q (labDec t x y) = slotDec (labSlotT t) x y := by
  unfold LabOK at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;> simp [labDec, labSlotT, slotDec]

theorem minPos_unique (hlin : IsLinOrd M.Le) {p q : A} (hp : MinPos M.Le M.Posn p)
    (hq : MinPos M.Le M.Posn q) : p = q := hlin.2.2.1 _ _ (hp.2 q hq.1) (hq.2 p hp.1)

theorem succPos_unique (hlin : IsLinOrd M.Le) {p q q' : A} (h : SuccPos M.Le M.Posn p q)
    (h' : SuccPos M.Le M.Posn p q') : q = q' := by
  rcases hlin.2.2.2 q q' with hle | hle
  · rcases h'.2.2.2.2 q h.2.1 h.2.2.1 hle with e | e
    · exact absurd e.symm h.2.2.2.1
    · exact e
  · rcases h.2.2.2.2 q' h'.2.1 h'.2.2.1 hle with e | e
    · exact absurd e.symm h'.2.2.2.1
    · exact e.symm

theorem pmin_iff (hlin : IsLinOrd M.Le) {st : Fin 11} {x y : A} (hS : SlotOK st x y) :
    slotDec st x y = pmin M ↔ PminP M st x := by
  unfold pmin PminP
  split_ifs with hex
  · have e : Slot.Vp hex.choose = slotDec 8 hex.choose (m A) := rfl
    rw [e, slotDec_eq_iff hS (show SlotOK (8 : Fin 11) hex.choose (m A) by unfold SlotOK; simp)]
    constructor
    · rintro ⟨rfl, rfl, -⟩; exact Or.inl ⟨rfl, hex.choose_spec⟩
    · rintro (⟨rfl, hx⟩ | ⟨-, hn⟩)
      · refine ⟨rfl, minPos_unique M hlin hx hex.choose_spec, ?_⟩
        unfold SlotOK at hS; simp at hS; exact hS
      · exact absurd hex hn
  · have e : Slot.Vc = slotDec (A := A) 9 (m A) (m A) := rfl
    rw [e, slotDec_eq_iff hS (slotOK_m 9)]
    constructor
    · rintro ⟨rfl, -, -⟩; exact Or.inr ⟨rfl, hex⟩
    · rintro (⟨-, hx⟩ | ⟨rfl, -⟩)
      · exact absurd ⟨x, hx⟩ hex
      · unfold SlotOK at hS; simp at hS; exact ⟨rfl, hS⟩

theorem succ_iff (hlin : IsLinOrd M.Le) (p : A) {st : Fin 11} {x y : A} (hS : SlotOK st x y) :
    slotDec st x y = succV M (Slot.Vp p) ↔ SuccP M p st x := by
  simp only [succV, SuccP]
  split_ifs with hex
  · have e : Slot.Vp hex.choose = slotDec 8 hex.choose (m A) := rfl
    rw [e, slotDec_eq_iff hS (by unfold SlotOK; simp)]
    constructor
    · rintro ⟨rfl, rfl, -⟩; exact Or.inl ⟨rfl, hex.choose_spec⟩
    · rintro (⟨rfl, hx⟩ | ⟨-, hn⟩)
      · refine ⟨rfl, succPos_unique M hlin hx hex.choose_spec, ?_⟩
        unfold SlotOK at hS; simp at hS; exact hS
      · exact absurd hex hn
  · have e : Slot.Vc = slotDec (A := A) 9 (m A) (m A) := rfl
    rw [e, slotDec_eq_iff hS (slotOK_m 9)]
    constructor
    · rintro ⟨rfl, -, -⟩; exact Or.inr ⟨rfl, hex⟩
    · rintro (⟨-, hx⟩ | ⟨rfl, -⟩)
      · exact absurd ⟨x, hx⟩ hex
      · unfold SlotOK at hS; simp at hS; exact ⟨rfl, hS⟩

/-- What a descriptor needs from its element. -/
def NdOK : ND → E A → Prop
  | .cst k, _ => k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨ k = 10
  | .lab k, e => LabOK (e.1.1.2 k) (e.2 (c2k k)) (e.2 (c2k1 k))
  | .ivar, e => SlotOK (e.1.1.2 0) (e.2 0) (e.2 1)
  | .src, e => SrcOK M e.1.2.1.2.1 (e.2 8) (m A)
  | .succSrc, e => SrcOK M e.1.2.1.2.1 (e.2 8) (m A)
  | .pmn, _ => True

theorem nameEqD_iff (hlin : IsLinOrd M.Le) (nd : ND) (e : E A)
    (hS : SlotOK e.1.2.2.2 (e.2 9) (e.2 10)) (hnd : NdOK M nd e) :
    NameEqD M nd e ↔ slotDec e.1.2.2.2 (e.2 9) (e.2 10) = ndSem M nd e := by
  cases nd with
  | cst k =>
    simp only [NameEqD, ndSem]
    rw [slotDec_eq_iff hS (slotOK_m k)]
    constructor
    · intro h
      refine ⟨h, ?_⟩
      unfold SlotOK at hS; rw [h] at hS; simp only [NdOK] at hnd
      rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp at hS; tauto)
    · exact fun h => h.1
  | lab k =>
    simp only [NameEqD, ndSem]
    simp only [NdOK] at hnd
    rw [Q_labDec hnd, slotDec_eq_iff hS (slotOK_of_labOK hnd)]
  | ivar =>
    simp only [NameEqD, ndSem]
    simp only [NdOK] at hnd
    rw [slotDec_eq_iff hS hnd]
  | src =>
    simp only [NameEqD, ndSem]
    simp only [NdOK] at hnd
    rw [slotDec_eq_iff hS (slotOK_of_srcOK M hnd)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      unfold SrcOK at hnd; unfold SlotOK at hS
      rw [h1] at hS
      rcases hnd with ⟨h | h | h, -, -⟩ | ⟨h, -, -⟩ <;> rw [h] at hS <;> (simp at hS; tauto)
    · exact fun h => ⟨h.1, h.2.1⟩
  | succSrc =>
    simp only [NameEqD, ndSem]
    simp only [NdOK] at hnd
    unfold SrcOK at hnd
    rcases hnd with ⟨h | h | h, hx, -⟩ | ⟨h, -, -⟩
    · rw [h, show slotDec (A := A) 6 (e.2 8) (m A) = .Va from rfl,
        show succV M Slot.Va = slotDec 7 (m A) (m A) from rfl, slotDec_eq_iff hS (slotOK_m 7)]
      constructor
      · rintro (⟨-, h7⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩)
        · unfold SlotOK at hS; rw [h7] at hS ⊢; simp at hS; exact ⟨rfl, hS⟩
        all_goals exact absurd h' (by decide)
      · rintro ⟨h7, -, -⟩; exact Or.inl ⟨rfl, h7⟩
    · rw [h, show slotDec (A := A) 7 (e.2 8) (m A) = .Vb from rfl,
        show succV M Slot.Vb = pmin M from rfl, pmin_iff M hlin hS]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, hp⟩ | ⟨h', -⟩ | ⟨h', -⟩)
        · exact absurd h' (by decide)
        · exact hp
        all_goals exact absurd h' (by decide)
      · intro hp; exact Or.inr (Or.inl ⟨rfl, hp⟩)
    · rw [h, show slotDec (A := A) 9 (e.2 8) (m A) = .Vc from rfl,
        show succV M Slot.Vc = slotDec 10 (m A) (m A) from rfl,
        slotDec_eq_iff hS (slotOK_m 10)]
      constructor
      · rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h10⟩)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · unfold SlotOK at hS; rw [h10] at hS ⊢; simp at hS; exact ⟨rfl, hS⟩
      · rintro ⟨h10, -, -⟩; exact Or.inr (Or.inr (Or.inr ⟨rfl, h10⟩))
    · rw [h, show slotDec (A := A) 8 (e.2 8) (m A) = .Vp (e.2 8) from rfl, succ_iff M hlin _ hS]
      constructor
      · rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨-, hp⟩ | ⟨h', -⟩)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact hp
        · exact absurd h' (by decide)
      · intro hp; exact Or.inr (Or.inr (Or.inl ⟨rfl, hp⟩))
  | pmn =>
    simp only [NameEqD, ndSem]
    rw [pmin_iff M hlin hS]


theorem ndOK_of_dom (e : E A) (hD : Dom M e) : NdOK M (ndOf e.1.1 e.1.2.1) e := by
  obtain ⟨hR, hT, -⟩ := hD
  obtain ⟨⟨⟨f, tv⟩, ⟨s, a, j⟩, dt⟩, v⟩ := e
  simp only at hR hT ⊢
  unfold ndOf
  simp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 <;>
    simp only [NdOK] <;> (try decide)
  all_goals first
    | (unfold TDom at hT; simp_all; done)
    | (unfold RDom at hR
       simp only [rcOf, c2k, c2k1] at hR ⊢
       simp_all; done)
    | (unfold RDom at hR
       generalize avt4 a = k
       simp only [rcOf] at hR
       fin_cases k <;> simp_all [c2k, c2k1]; done)
    | (unfold RDom at hR
       simp only [rcOf] at hR
       apply slotOK_of_srcOK M
       simp_all; done)


/-! ### Letters -/

def LetRaw (c : Letter) (e : E A) : Prop :=
  (e.1.2.2.1 = 0 ∧ c = markerRaw e.1.1.1 e.1.2.1) ∨ (e.1.2.2.1 = 1 ∧ c = .bit1) ∨
  (e.1.2.2.1 = 2 ∧ ((c = .bit1 ∧ NameEqD M (ndOf e.1.1 e.1.2.1) e) ∨
    (c = .bit0 ∧ ¬ NameEqD M (ndOf e.1.1 e.1.2.1) e)))

theorem markerRaw_eq (r : RD A) (t : TD A) : markerRaw (rT r).1 (tT t) = markerOf r t := by
  cases r <;> cases t <;> (try (rename_i j; fin_cases j)) <;> rfl

theorem letRaw_enc (hlin : IsLinOrd M.Le) (s : RD A × TD A × DD A) (hs : s ∈ enumS M) (c : Letter) :
    LetRaw M c (enc s) ↔ letterSem M s = c := by
  have hD : Dom M (enc s) := (dom_iff M _).mpr (List.mem_map_of_mem hs)
  obtain ⟨r, t, d⟩ := s
  have ht := ((mem_enumS M _).mp hs).2.1
  cases d with
  | mk =>
    simp [LetRaw, enc, dT, letterSem, markerRaw_eq, eq_comm]
  | ld =>
    simp [LetRaw, enc, dT, letterSem, eq_comm]
  | sl σ =>
    have hS : SlotOK (enc (r, t, DD.sl σ)).1.2.2.2 ((enc (r, t, DD.sl σ)).2 9)
        ((enc (r, t, DD.sl σ)).2 10) := by
      simp only [enc, dT, dC]; exact slotOK_enc σ
    have key := nameEqD_iff M hlin _ _ hS (ndOK_of_dom M _ hD)
    have e1 : slotDec (enc (r, t, DD.sl σ)).1.2.2.2 ((enc (r, t, DD.sl σ)).2 9)
        ((enc (r, t, DD.sl σ)).2 10) = σ := by
      simp only [enc, dT, dC]; exact slotDec_enc σ
    have e2 : (enc (r, t, DD.sl σ)).1.1 = rT r := rfl
    have e3 : (enc (r, t, DD.sl σ)).1.2.1 = tT t := rfl
    rw [e1, e2, e3, nd_enc M r t _ ht] at key
    simp only [LetRaw, e2, e3, key, letterSem]
    have : (enc (r, t, DD.sl σ)).1.2.2.1 = 2 := rfl
    rw [this]
    split_ifs with h <;> cases c <;> simp [h]


end

end Conc

end Proof
