import Proof.Encode

/-! # The domain of the output, at the level of raw tags and coordinates -/

namespace Proof

open DescriptiveComplexity Spec

namespace Conc

noncomputable section

open Classical

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (M : TMData A)

/-! ### Decoding labels and slots -/

def labDec (t : Fin 11) (x y : A) : Lab A :=
  if t = 1 then .c0 x else if t = 2 then .c1 x y else .sep

def slotDec (t : Fin 11) (x y : A) : Slot A :=
  match t.val with
  | 0 => .G | 1 => .F | 2 => .N | 3 => .Q .sep | 4 => .Q (.c0 x) | 5 => .Q (.c1 x y)
  | 6 => .Va | 7 => .Vb | 8 => .Vp x | 9 => .Vc | _ => .Vl

def LabOK (t : Fin 11) (x y : A) : Prop := (t = 0 ∧ x = m A ∧ y = m A) ∨ (t = 1 ∧ y = m A) ∨ t = 2

def SlotOK (t : Fin 11) (x y : A) : Prop :=
  ((t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 9 ∨ t = 10) ∧ x = m A ∧ y = m A) ∨
    ((t = 4 ∨ t = 8) ∧ y = m A) ∨ t = 5

def SrcOK (t : Fin 11) (x y : A) : Prop :=
  ((t = 6 ∨ t = 7 ∨ t = 9) ∧ x = m A ∧ y = m A) ∨ (t = 8 ∧ M.Posn x ∧ y = m A)

theorem labDec_enc (ℓ : Lab A) : labDec (labT ℓ) (labX ℓ) (labY ℓ) = ℓ := by
  cases ℓ <;> simp [labDec, labT, labX, labY]

theorem slotDec_enc (σ : Slot A) : slotDec (slotT σ) (slotX σ) (slotY σ) = σ := by
  rcases σ with _ | _ | _ | ℓ | _ | _ | x | _ | _
  · rfl
  · rfl
  · rfl
  · cases ℓ <;> rfl
  all_goals rfl

theorem labOK_iff (t : Fin 11) (x y : A) :
    LabOK t x y ↔ labT (labDec t x y) = t ∧ labX (labDec t x y) = x ∧ labY (labDec t x y) = y := by
  unfold LabOK labDec
  by_cases h1 : t = 1
  · subst h1; simp [labT, labX, labY, eq_comm]
  by_cases h2 : t = 2
  · subst h2; simp [labT, labX, labY]
  simp only [h1, h2, if_false, labT, labX, labY, false_and, or_false]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; simp
  · rintro ⟨h, rfl, rfl⟩; exact ⟨h.symm, rfl, rfl⟩

theorem labOK_enc (ℓ : Lab A) : LabOK (labT ℓ) (labX ℓ) (labY ℓ) := by
  rw [labOK_iff, labDec_enc]; simp

theorem slotOK_iff (t : Fin 11) (x y : A) :
    SlotOK t x y ↔ slotT (slotDec t x y) = t ∧ slotX (slotDec t x y) = x ∧
      slotY (slotDec t x y) = y := by
  unfold SlotOK
  fin_cases t <;> simp [slotDec, slotT, slotX, slotY, labT, labX, labY, eq_comm]

theorem slotOK_enc (σ : Slot A) : SlotOK (slotT σ) (slotX σ) (slotY σ) := by
  rw [slotOK_iff, slotDec_enc]; simp

theorem srcOK_iff (t : Fin 11) (x y : A) :
    SrcOK M t x y ↔ slotDec t x y ∈ srcs M ∧ slotT (slotDec t x y) = t ∧
      slotX (slotDec t x y) = x ∧ slotY (slotDec t x y) = y := by
  unfold SrcOK
  fin_cases t <;>
    simp [slotDec, slotT, slotX, slotY, srcs, posAs, mem_as, eq_comm]

/-! ### The three parts of the domain -/

/-- The rule part. -/
def RDom (rt : Fin 5 × (Fin 4 → Fin 11)) (rc : Fin 8 → A) : Prop :=
  (rt.1 = 0 ∧ rt.2 = ![0, 0, 0, 0] ∧ ∀ i, rc i = m A) ∨
  (rt.1 = 1 ∧ rt.2 1 = 0 ∧ rt.2 2 = 0 ∧ rt.2 3 = 0 ∧ LabOK (rt.2 0) (rc 0) (rc 1) ∧
    rc 2 = m A ∧ rc 3 = m A ∧ rc 4 = m A ∧ rc 5 = m A ∧ rc 6 = m A ∧ rc 7 = m A) ∨
  (rt.1 = 2 ∧ rt.2 2 = 0 ∧ rt.2 3 = 0 ∧ SrcOK M (rt.2 0) (rc 0) (rc 1) ∧
    LabOK (rt.2 1) (rc 2) (rc 3) ∧ rc 4 = m A ∧ rc 5 = m A ∧ rc 6 = m A ∧ rc 7 = m A ∧
    InitErrC M (slotDec (rt.2 0) (rc 0) (rc 1)) (labDec (rt.2 1) (rc 2) (rc 3))) ∨
  (rt.1 = 3 ∧ LabOK (rt.2 0) (rc 0) (rc 1) ∧ LabOK (rt.2 1) (rc 2) (rc 3) ∧
    LabOK (rt.2 2) (rc 4) (rc 5) ∧ LabOK (rt.2 3) (rc 6) (rc 7) ∧
    ErrC M (labDec (rt.2 0) (rc 0) (rc 1)) (labDec (rt.2 1) (rc 2) (rc 3))
      (labDec (rt.2 2) (rc 4) (rc 5)) (labDec (rt.2 3) (rc 6) (rc 7))) ∨
  (rt.1 = 4 ∧ rt.2 = ![0, 0, 0, 0] ∧ ∀ i, rc i = m A)

theorem vec4_ext {α : Type} (v : Fin 4 → α) : v = ![v 0, v 1, v 2, v 3] := by
  funext i; fin_cases i <;> rfl

theorem vec8_ext {α : Type} (v : Fin 8 → α) :
    v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] := by
  funext i; fin_cases i <;> rfl

theorem rDom_iff (rt : Fin 5 × (Fin 4 → Fin 11)) (rc : Fin 8 → A) :
    RDom M rt rc ↔ ∃ r ∈ rdList M, rT r = rt ∧ rC r = rc := by
  obtain ⟨f, tv⟩ := rt
  have hmem : ∀ r, r ∈ rdList M ↔ r = .goal ∨ r ∈ rdReal M := by
    intro r; simp [rdList, or_comm]
  simp only [hmem, mem_rdReal]
  constructor
  · intro h
    rcases h with ⟨hf, ht, hc⟩ | ⟨hf, h1, h2, h3, hl, c2, c3, c4, c5, c6, c7⟩ |
      ⟨hf, h2, h3, hs, hl, c4, c5, c6, c7, herr⟩ | ⟨hf, l0, l1, l2, l3, herr⟩ | ⟨hf, ht, hc⟩
    · refine ⟨.gf, Or.inr (Or.inl rfl), ?_, ?_⟩
      · simp only at hf ht; simp [rT, hf, ht]
      · funext i; simp [rC, hc]
    · simp only at hl
      rw [labOK_iff] at hl
      refine ⟨.ch (labDec (tv 0) (rc 0) (rc 1)), Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_, ?_⟩
      · simp only at hf h1 h2 h3
        rw [rT, hl.1, hf]; congr 1; funext i; fin_cases i <;> simp [h1, h2, h3]
      · rw [vec8_ext rc]; simp [rC, hl.2.1, hl.2.2, c2, c3, c4, c5, c6, c7]
    · simp only at hl hs herr
      rw [labOK_iff] at hl
      rw [srcOK_iff] at hs
      refine ⟨.ini (slotDec (tv 0) (rc 0) (rc 1)) (labDec (tv 1) (rc 2) (rc 3)),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hs.1, herr, rfl⟩))), ?_, ?_⟩
      · simp only at hf h2 h3
        rw [rT, hl.1, hs.2.1, hf]; congr 1; funext i; fin_cases i <;> simp [h2, h3]
      · rw [vec8_ext rc]; simp [rC, hl.2.1, hl.2.2, hs.2.2.1, hs.2.2.2, c4, c5, c6, c7]
    · simp only at l0 l1 l2 l3 herr
      rw [labOK_iff] at l0 l1 l2 l3
      refine ⟨.win (labDec (tv 0) (rc 0) (rc 1)) (labDec (tv 1) (rc 2) (rc 3))
        (labDec (tv 2) (rc 4) (rc 5)) (labDec (tv 3) (rc 6) (rc 7)),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, herr, rfl⟩))), ?_, ?_⟩
      · simp only at hf
        rw [rT, l0.1, l1.1, l2.1, l3.1, hf, ← vec4_ext tv]
      · rw [vec8_ext rc]
        simp [rC, l0.2.1, l0.2.2, l1.2.1, l1.2.2, l2.2.1, l2.2.2, l3.2.1, l3.2.2]
    · refine ⟨.goal, Or.inl rfl, ?_, ?_⟩
      · simp only at hf ht; simp [rT, hf, ht]
      · funext i; simp [rC, hc]
  · rintro ⟨r, hr, e1, e2⟩
    rcases hr with rfl | rfl | ⟨ℓ, rfl⟩ | ⟨σ, ℓ, hσ, herr, rfl⟩ | ⟨a, b, c, d, herr, rfl⟩ <;>
      simp only [rT, rC, Prod.mk.injEq] at e1 e2 <;> obtain ⟨rfl, rfl⟩ := e1 <;> subst e2
    · right; right; right; right; exact ⟨rfl, rfl, fun i => rfl⟩
    · left; exact ⟨rfl, rfl, fun i => rfl⟩
    · right; left; simp [labOK_enc]
    · right; right; left
      have hs : SrcOK M (slotT σ) (slotX σ) (slotY σ) := by
        rw [srcOK_iff, slotDec_enc]; simp [hσ]
      simpa [labOK_enc, slotDec_enc, labDec_enc, hs] using herr
    · right; right; right; left
      simpa [labOK_enc, labDec_enc] using herr

/-- The token part, which depends on the family of the rule. -/
def nTail : Fin 5 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 4 | _ => 0

def TDom (f : Fin 5) (tt : Fin 3 × Fin 11 × Fin 3) (tc : A) : Prop :=
  (f = 4 ∧ tt = (0, 0, 0) ∧ tc = m A) ∨
  (f ≠ 4 ∧ ((tt.1 = 0 ∧ tt.2.1 = 0 ∧ tt.2.2 ≠ 2 ∧ tc = m A) ∨
    (tt.1 = 1 ∧ SrcOK M tt.2.1 tc (m A)) ∨
    (tt.1 = 2 ∧ (tt.2.1 : ℕ) < nTail f ∧ tt.2.2 ≠ 2 ∧ tc = m A)))

theorem mem_tails (r : RD A) (t : TD A) :
    t ∈ tails r ↔ ∃ a j, t = TD.tl a j ∧ (a : ℕ) < nTail (rT r).1 := by
  constructor
  · intro h
    cases r <;> simp only [tails, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | h <;> (try rcases h with rfl | h) <;> (try rcases h with rfl | h) <;>
      (try rcases h with rfl | h) <;> (try rcases h with rfl | h) <;>
      (try rcases h with rfl | h) <;> (try rcases h with rfl | h) <;>
      (try rcases h with rfl | h) <;> exact ⟨_, _, rfl, by simp [rT, nTail]⟩
  · rintro ⟨a, j, rfl, ha⟩
    cases r <;> simp only [rT, nTail] at ha <;> fin_cases a <;> fin_cases j <;>
      simp_all [tails]

theorem tDom_iff (r : RD A) (tt : Fin 3 × Fin 11 × Fin 3) (tc : A) :
    TDom M (rT r).1 tt tc ↔ ∃ t ∈ tdList M r, tT t = tt ∧ tC t = tc := by
  obtain ⟨s, a, j⟩ := tt
  have hgoal : (rT r).1 = 4 ↔ r = .goal := by cases r <;> simp [rT]
  have htd : r ≠ .goal → tdList M r = [TD.hd 0, TD.hd 1] ++
      (srcs M).flatMap (fun σ => [TD.pa σ 0, TD.pa σ 1, TD.pa σ 2]) ++ tails r := by
    intro h; cases r <;> simp_all [tdList]
  by_cases hr : r = .goal
  · subst hr
    simp only [TDom, rT, tdList, List.mem_singleton, exists_eq_left, tT, tC]
    constructor
    · rintro (⟨-, h, rfl⟩ | ⟨h, -⟩)
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
      · exact absurd rfl h
    · rintro ⟨h, rfl⟩
      left; simp only [Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  have h4 : (rT r).1 ≠ 4 := fun h => hr (hgoal.mp h)
  rw [htd hr]
  simp only [TDom, h4, false_and, false_or, ne_eq, not_false_eq_true, true_and,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap]
  constructor
  · rintro (⟨rfl, rfl, hj, rfl⟩ | ⟨rfl, hs⟩ | ⟨rfl, ha, hj, rfl⟩)
    · have : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
      rcases this with rfl | rfl
      · exact ⟨.hd 0, Or.inl (Or.inl (Or.inl rfl)), rfl, rfl⟩
      · exact ⟨.hd 1, Or.inl (Or.inl (Or.inr rfl)), rfl, rfl⟩
    · rw [srcOK_iff] at hs
      refine ⟨.pa (slotDec a tc (m A)) j, Or.inl (Or.inr ⟨_, hs.1, ?_⟩), ?_, hs.2.2.1⟩
      · fin_cases j <;> simp
      · simp [tT, hs.2.1]
    · refine ⟨.tl ⟨a, by
        have : nTail (rT r).1 ≤ 4 := by cases r <;> simp [rT, nTail]
        omega⟩ ⟨j, by fin_cases j <;> simp_all⟩, Or.inr ((mem_tails r _).mpr ⟨_, _, rfl, ha⟩),
        ?_, rfl⟩
      simp only [tT, Prod.mk.injEq, true_and]
      exact ⟨Fin.ext rfl, Fin.ext rfl⟩
  · rintro ⟨t, ht, e1, rfl⟩
    rcases ht with ((rfl | rfl) | ⟨σ, hσ, ht⟩) | ht
    · simp only [tT, Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1
      left; simp [tC]
    · simp only [tT, Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1
      left; simp [tC]
    · right; left
      have hy := keyS_src hσ
      rcases ht with rfl | rfl | rfl <;> simp only [tT, Prod.mk.injEq] at e1 <;>
        obtain ⟨rfl, rfl, rfl⟩ := e1 <;>
        exact ⟨rfl, (srcOK_iff M _ _ _).mpr (by simp only [tC]; rw [← hy, slotDec_enc]; simp [hσ, hy])⟩
    · obtain ⟨a', j', rfl, ha⟩ := (mem_tails r t).mp ht
      simp only [tT, Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1
      right; right
      refine ⟨rfl, by simpa using ha, ?_, rfl⟩
      fin_cases j' <;> simp

/-- The digit part. -/
def DDom (dt : Fin 3 × Fin 11) (dc : Fin 2 → A) : Prop :=
  (dt = (0, 0) ∧ dc 0 = m A ∧ dc 1 = m A) ∨ (dt = (1, 0) ∧ dc 0 = m A ∧ dc 1 = m A) ∨
    (dt.1 = 2 ∧ SlotOK dt.2 (dc 0) (dc 1))

theorem dDom_iff (dt : Fin 3 × Fin 11) (dc : Fin 2 → A) :
    DDom dt dc ↔ ∃ d ∈ ddList A, dT d = dt ∧ dC d = dc := by
  obtain ⟨g, st⟩ := dt
  have hdc : dc = ![dc 0, dc 1] := by funext i; fin_cases i <;> rfl
  constructor
  · rintro (⟨h, h0, h1⟩ | ⟨h, h0, h1⟩ | ⟨h, hs⟩)
    · refine ⟨.mk, by simp [ddList], h.symm, ?_⟩
      funext i; fin_cases i <;> simp [dC, h0, h1]
    · refine ⟨.ld, by simp [ddList], h.symm, ?_⟩
      funext i; fin_cases i <;> simp [dC, h0, h1]
    · rw [slotOK_iff] at hs
      refine ⟨.sl (slotDec st (dc 0) (dc 1)), by simp [ddList, mem_slots], ?_, ?_⟩
      · simp only at h; simp [dT, h, hs.1]
      · rw [hdc]; simp [dC, hs.2.1, hs.2.2]
  · rintro ⟨d, -, e1, rfl⟩
    rcases d with _ | _ | σ <;> simp only [dT, dC, Prod.mk.injEq] at e1 <;>
      obtain ⟨rfl, rfl⟩ := e1
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; exact ⟨rfl, slotOK_enc σ⟩

/-! ### The whole domain -/

def rcOf (e : E A) : Fin 8 → A := ![e.2 0, e.2 1, e.2 2, e.2 3, e.2 4, e.2 5, e.2 6, e.2 7]
def dcOf (e : E A) : Fin 2 → A := ![e.2 9, e.2 10]

def Dom (e : E A) : Prop :=
  RDom M e.1.1 (rcOf e) ∧ TDom M e.1.1.1 e.1.2.1 (e.2 8) ∧ DDom e.1.2.2 (dcOf e)

theorem mem_enumS (s : RD A × TD A × DD A) :
    s ∈ enumS M ↔ s.1 ∈ rdList M ∧ s.2.1 ∈ tdList M s.1 ∧ s.2.2 ∈ ddList A := by
  obtain ⟨r, t, d⟩ := s
  simp only [enumS, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr, t', ht, d', hd, rfl, rfl, rfl⟩; exact ⟨hr, ht, hd⟩
  · rintro ⟨hr, ht, hd⟩; exact ⟨r, hr, t, ht, d, hd, rfl, rfl, rfl⟩

theorem dom_iff (e : E A) : Dom M e ↔ e ∈ (enumS M).map enc := by
  rw [List.mem_map]
  constructor
  · rintro ⟨hR, hT, hD⟩
    obtain ⟨r, hr, e1, e2⟩ := (rDom_iff M _ _).mp hR
    rw [← e1] at hT
    obtain ⟨t, ht, e3, e4⟩ := (tDom_iff M r _ _).mp hT
    obtain ⟨d, hd, e5, e6⟩ := (dDom_iff _ _).mp hD
    refine ⟨(r, t, d), (mem_enumS M _).mpr ⟨hr, ht, hd⟩, ?_⟩
    obtain ⟨⟨rt, tt, dt⟩, v⟩ := e
    simp only at e1 e3 e5
    simp only [enc, e1, e3, e5, Prod.mk.injEq, true_and]
    funext i
    have e2' := congrFun e2; have e6' := congrFun e6
    fin_cases i
    all_goals first
      | (have := e2' 0; simpa [rcOf] using this) | (have := e2' 1; simpa [rcOf] using this)
      | (have := e2' 2; simpa [rcOf] using this) | (have := e2' 3; simpa [rcOf] using this)
      | (have := e2' 4; simpa [rcOf] using this) | (have := e2' 5; simpa [rcOf] using this)
      | (have := e2' 6; simpa [rcOf] using this) | (have := e2' 7; simpa [rcOf] using this)
      | (simpa using e4)
      | (have := e6' 0; simpa [dcOf] using this) | (have := e6' 1; simpa [dcOf] using this)
  · rintro ⟨⟨r, t, d⟩, hs, rfl⟩
    obtain ⟨hr, ht, hd⟩ := (mem_enumS M _).mp hs
    have h1 : rcOf (enc (r, t, d)) = rC r := by
      funext i; fin_cases i <;> rfl
    have h2 : dcOf (enc (r, t, d)) = dC d := by
      funext i; fin_cases i <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; exact (rDom_iff M _ _).mpr ⟨r, hr, rfl, rfl⟩
    · exact (tDom_iff M r _ _).mpr ⟨t, ht, rfl, rfl⟩
    · rw [h2]; exact (dDom_iff _ _).mpr ⟨d, hd, rfl, rfl⟩

end

end Conc

end Proof
