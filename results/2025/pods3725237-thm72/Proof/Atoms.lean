import Proof.Trans

/-!
# The output structure, relation by relation
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] (m : A) (hm : ∀ a : A, m ≤ a)

theorem vec4 {X Y : Type} (f : X → Y) (x0 x1 x2 x3 : X) :
    (fun i => f (![x0, x1, x2, x3] i)) = ![f x0, f x1, f x2, f x3] := by
  funext i; fin_cases i <;> rfl

theorem vec2 {X Y : Type} (f : X → Y) (x0 x1 : X) :
    (fun i => f (![x0, x1] i)) = ![f x0, f x1] := by
  funext i; fin_cases i <;> rfl

theorem vec1 {X Y : Type} (f : X → Y) (x0 : X) : (fun i => f (![x0] i)) = ![f x0] := by
  funext i; fin_cases i; rfl

theorem cvTrans_iff (α s z s' : Out A) : CVTrans α s z s' ↔
    ∃ a st l st', α.1 = .at a ∧ s.1 = .st st ∧ z.1 = .lt l ∧ s'.1 = .st st' ∧
      (transCond a st l st').eval ![α.2 0, s.2 0, z.2 0, s'.2 0] := by
  unfold CVTrans
  rw [relMap_interp, vec4 (fun x : Out A => x.1), vec4 (fun x : Out A => x.2 0), eval_trans]
  rfl

omit [Language.wtile.Structure A] [LinearOrder A] in
theorem tag_lam (l : Letter A) : (lam m l).1 = .lt (ltT (lam m l).1) := by cases l <;> rfl

omit [Language.wtile.Structure A] [LinearOrder A] in
theorem tag_encK (x : KS A) : (encK m x).1 = .st (stT (encK m x).1) := by cases x <;> rfl

omit [Language.wtile.Structure A] [LinearOrder A] in
theorem tag_encL (x : LS A) : (encL m x).1 = .st (stT (encL m x).1) := by
  rcases x with x | ((x | x | x | x | x | x | x) | x) <;> cases x <;> rfl

omit [Language.wtile.Structure A] [LinearOrder A] in
theorem tag_encO (b : Bool) : (encO m b).1 = .st (stT (encO m b).1) := rfl

theorem mk_eq_of {s : Out A} {p : Pt A} {st : STg} (h1 : s.1 = .st st) (h2 : p = (.st st, s.2 0)) :
    s = mk p := eq_mk_iff.mpr ⟨by rw [h1, h2], by rw [h2]⟩

theorem mk_eq_of' {s : Out A} {p : Pt A} {l : LTg} (h1 : s.1 = .lt l) (h2 : p = (.lt l, s.2 0)) :
    s = mk p := eq_mk_iff.mpr ⟨by rw [h1, h2], by rw [h2]⟩

include hm

/-- **The transitions of the shape atom.** -/
theorem trans_K (s z s' : Out A) : CVTrans (mk (.at .K, m)) s z s' ↔
    ∃ s0 l0 s0', s = mk (encK m s0) ∧ z = mk (lam m l0) ∧ Real l0 ∧ s' = mk (encK m s0') ∧
      KStep' (tsysOf A) s0 l0 s0' := by
  rw [cvTrans_iff]
  constructor
  · rintro ⟨a, st, l, st', h0, h1, h2, h3, h⟩
    cases h0
    rw [eval_transCond_K] at h
    obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := kArms_sound' m hm h.2
    exact ⟨s0, l0, s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3, hst⟩
  · rintro ⟨s0, l0, s0', rfl, rfl, hr, rfl, hst⟩
    refine ⟨.K, _, _, _, rfl, tag_encK m s0, tag_lam m l0, tag_encK m s0', ?_⟩
    rw [eval_transCond_K]
    exact ⟨hm, kArms_complete' m hm hr hst m⟩

/-- **The transitions of the marker atoms.** -/
theorem trans_O {a : ATg} {c : Letter A} (hc : (a = .A ∧ c = .ma) ∨ (a = .B ∧ c = .mb))
    (s z s' : Out A) : CVTrans (mk (.at a, m)) s z s' ↔
    ∃ b0 l0 b0', s = mk (encO m b0) ∧ z = mk (lam m l0) ∧ Real l0 ∧ s' = mk (encO m b0') ∧
      b0' ∈ (oneNFA c).step b0 l0 := by
  rw [cvTrans_iff]
  constructor
  · rintro ⟨a', st, l, st', h0, h1, h2, h3, h⟩
    cases h0
    have h' : (oArms a st l st').eval ![m, s.2 0, z.2 0, s'.2 0] := by
      rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (eval_transCond_A _ _ _ _).mp h
      · exact (eval_transCond_B _ _ _ _).mp h
    obtain ⟨c', hc', -, b0, l0, b0', e1, e2, hr, e3, hst⟩ := oArms_sound' m hm h'
    have : c' = c := by
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | cases h
    subst this
    exact ⟨b0, l0, b0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3, hst⟩
  · rintro ⟨b0, l0, b0', rfl, rfl, hr, rfl, hst⟩
    refine ⟨a, _, _, _, rfl, tag_encO m b0, tag_lam m l0, tag_encO m b0', ?_⟩
    have := oArms_complete' m hm hc hst
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (eval_transCond_A _ _ _ _).mpr this
    · exact (eval_transCond_B _ _ _ _).mpr this

/-- **The transitions of the atoms `Lⱼ`.** -/
theorem trans_L {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa))
    (s z s' : Out A) : CVTrans (mk (.at a, pa)) s z s' ↔
    ∃ s0 l0 s0', s = mk (encL m s0) ∧ z = mk (lam m l0) ∧ Real l0 ∧ s' = mk (encL m s0') ∧
      s0' ∈ (lNFA (tsysOf A) j).step s0 l0 := by
  have ha : a = .L0 ∨ a = .Ld := by rcases hj with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hat : (atomL a).eval ![pa, s.2 0, z.2 0, s'.2 0] := by
    rcases hj with ⟨rfl, -, rfl⟩ | ⟨rfl, -, hd⟩
    · exact hm
    · exact hd
  rw [cvTrans_iff]
  constructor
  · rintro ⟨a', st, l, st', h0, h1, h2, h3, h⟩
    cases h0
    rw [eval_transCond_L ha] at h
    obtain ⟨-, hc | hc | hc | hc | hc | hc | hc | hc | hc⟩ := h
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := vArms_sound' m hm hj hc
      exact ⟨liftV s0, l0, liftV s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_V]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := incArms_sound m hm hc
      exact ⟨liftInc s0, l0, liftInc s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Inc]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := horArms_sound' m hm hc
      exact ⟨liftHor s0, l0, liftHor s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Hor]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := fstArms_sound' m hm hc
      exact ⟨liftFst s0, l0, liftFst s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Fst]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := lstArms_sound' m hm hc
      exact ⟨liftLst s0, l0, liftLst s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Lst]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := stArms_sound' m hm hc
      exact ⟨liftSt s0, l0, liftSt s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_St]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := accArms_sound' m hm hc
      exact ⟨liftAcc s0, l0, liftAcc s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Acc]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := botArms_sound' m hm hc
      exact ⟨liftBot s0, l0, liftBot s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Bot]; exact Set.mem_image_of_mem _ hst⟩
    · obtain ⟨s0, l0, s0', e1, e2, hr, e3, hst⟩ := mcArms_sound' m hm hc
      exact ⟨liftMc s0, l0, liftMc s0', mk_eq_of h1 e1, mk_eq_of' h2 e2, hr, mk_eq_of h3 e3,
        by rw [lstep_Mc]; exact Set.mem_image_of_mem _ hst⟩
  · rintro ⟨s0, l0, s0', rfl, rfl, hr, rfl, hst⟩
    refine ⟨a, _, _, _, rfl, tag_encL m s0, tag_lam m l0, tag_encL m s0', ?_⟩
    rw [eval_transCond_L ha]
    rcases s0 with x | ((x | x | x | x | x | x | x) | x)
    · rw [lstep_V] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inl (vArms_complete' m hm hj hr hx')⟩
    · rw [lstep_Inc] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inl (incArms_complete m hm hr hx' pa))⟩
    · rw [lstep_Hor] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inl (horArms_complete' m hm hr hx' pa)))⟩
    · rw [lstep_Fst] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inr (Or.inl (fstArms_complete' m hm hr hx' pa))))⟩
    · rw [lstep_Lst] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lstArms_complete' m hm hr hx' pa)))))⟩
    · rw [lstep_St] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stArms_complete' m hm hr hx' pa))))))⟩
    · rw [lstep_Acc] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (accArms_complete' m hm hr hx' pa)))))))⟩
    · rw [lstep_Bot] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (botArms_complete' m hm hr hx' pa))))))))⟩
    · rw [lstep_Mc] at hst
      obtain ⟨x', hx', rfl⟩ := hst
      exact ⟨hat, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mcArms_complete' m hm hr hx' pa))))))))⟩

omit hm in
theorem relMap1 (R : Language.crpqVM.Relations 1) (x : Out A) :
    RelMap R ![x] ↔ (relCond (n := 1) R ![x.1]).eval ![x.2 0] := by
  rw [relMap_interp, vec1 (fun x : Out A => x.1), vec1 (fun x : Out A => x.2 0)]

omit hm in
theorem relMap2 (R : Language.crpqVM.Relations 2) (x y : Out A) :
    RelMap R ![x, y] ↔ (relCond (n := 2) R ![x.1, y.1]).eval ![x.2 0, y.2 0] := by
  rw [relMap_interp, vec2 (fun x : Out A => x.1), vec2 (fun x : Out A => x.2 0)]

/-! ### Initial and final states -/

theorem cvInit_iff (a : ATg) (pa : A) (s : Out A) : CVInit (mk (.at a, pa)) s ↔
    ∃ st, s.1 = .st st ∧ isInit a st = true ∧ (atomP a 0).eval ![pa, s.2 0] ∧ s.2 0 = m := by
  unfold CVInit
  rw [relMap2]
  rcases s with ⟨t, v⟩
  cases t <;> simp [relCond, mk, Cond.eval, isMin_iff m hm]
  split_ifs with h <;> simp [h, Cond.eval, isMin_iff m hm]

theorem cvFinal_iff (a : ATg) (pa : A) (s : Out A) : CVFinal (mk (.at a, pa)) s ↔
    ∃ st, s.1 = .st st ∧ isFinal a st = true ∧ (atomP a 0).eval ![pa, s.2 0] ∧ s.2 0 = m ∧
      (a = .K → IsLinOrd (WTLe (A := A))) := by
  unfold CVFinal
  rw [relMap2]
  rcases s with ⟨t, v⟩
  cases t <;> simp [relCond, mk, Cond.eval, isMin_iff m hm]
  split_ifs with h h' <;> (try subst h') <;> simp_all [Cond.eval, isMin_iff m hm]

theorem init_K (s : Out A) : CVInit (mk (.at .K, m)) s ↔ s = mk (encK m .k0) := by
  rw [cvInit_iff m hm, eq_mk_iff]
  constructor
  · rintro ⟨st, h1, hi, -, h2⟩
    cases st <;> (try cases ‹Bool›) <;> simp [isInit] at hi
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨.k0, h1, rfl, hm, h2⟩

theorem final_K (s : Out A) : CVFinal (mk (.at .K, m)) s ↔
    s = mk (encK m .kF) ∧ IsLinOrd (WTLe (A := A)) := by
  rw [cvFinal_iff m hm, eq_mk_iff]
  constructor
  · rintro ⟨st, h1, hi, -, h2, hl⟩
    cases st <;> (try cases ‹Bool›) <;> simp [isFinal] at hi
    exact ⟨⟨h1, h2⟩, hl rfl⟩
  · rintro ⟨⟨h1, h2⟩, hl⟩
    exact ⟨.kF, h1, rfl, hm, h2, fun _ => hl⟩

theorem init_O {a : ATg} (ha : a = .A ∨ a = .B) (s : Out A) :
    CVInit (mk (.at a, m)) s ↔ s = mk (encO m false) := by
  rw [cvInit_iff m hm, eq_mk_iff]
  constructor
  · rintro ⟨st, h1, hi, -, h2⟩
    rcases ha with rfl | rfl <;>
    · cases st <;> (try cases ‹Bool›) <;> simp [isInit] at hi
      exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨.o false, h1, ?_, ?_, h2⟩ <;> rcases ha with rfl | rfl <;> first | rfl | exact hm

theorem final_O {a : ATg} (ha : a = .A ∨ a = .B) (s : Out A) :
    CVFinal (mk (.at a, m)) s ↔ s = mk (encO m true) := by
  rw [cvFinal_iff m hm, eq_mk_iff]
  constructor
  · rintro ⟨st, h1, hi, -, h2, -⟩
    rcases ha with rfl | rfl <;>
    · cases st <;> (try cases ‹Bool›) <;> simp [isFinal] at hi
      exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨.o true, h1, ?_, ?_, h2, fun h => ?_⟩ <;> rcases ha with rfl | rfl <;>
      first | rfl | exact hm | cases h

theorem atomP_L {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa)) (x : A) :
    (atomP a 0).eval ![pa, x] := by
  rcases hj with ⟨rfl, -, rfl⟩ | ⟨rfl, -, hd⟩
  · exact hm
  · exact hd

theorem init_L {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa)) (s : Out A) :
    CVInit (mk (.at a, pa)) s ↔ ∃ s0 ∈ (lNFA (tsysOf A) j).start, s = mk (encL m s0) := by
  rw [cvInit_iff m hm]
  constructor
  · rintro ⟨st, h1, hi, -, h2⟩
    rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    · cases st <;> (try cases ‹Bool›) <;> simp [isInit] at hi <;>
        first | exact ⟨liftV .w0, (lstart_V _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftInc .i0, (lstart_Inc _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftHor .h0, (lstart_Hor _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftFst .f0, (lstart_Fst _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftLst .l0, (lstart_Lst _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftSt .s0, (lstart_St _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftAcc .a0, (lstart_Acc _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftBot .b0, (lstart_Bot _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftMc .m0, (lstart_Mc _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩
  · rintro ⟨s0, hs0, rfl⟩
    have hat := atomP_L m hm hj
    rcases s0 with x | ((x | x | x | x | x | x | x) | x)
    · rw [lstart_V] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Inc] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Hor] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Fst] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Lst] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_St] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Acc] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Bot] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩
    · rw [lstart_Mc] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl⟩

theorem final_L {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa)) (s : Out A) :
    CVFinal (mk (.at a, pa)) s ↔ ∃ s0 ∈ (lNFA (tsysOf A) j).accept, s = mk (encL m s0) := by
  rw [cvFinal_iff m hm]
  constructor
  · rintro ⟨st, h1, hi, -, h2, -⟩
    rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    · cases st <;> (try cases ‹Bool›) <;> simp [isFinal] at hi <;>
        first | exact ⟨liftV .wF, (laccept_V _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftInc .iF, (laccept_Inc _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftHor .hF, (laccept_Hor _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftFst .fF, (laccept_Fst _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftLst .lF, (laccept_Lst _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftSt .sF, (laccept_St _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftAcc .aF, (laccept_Acc _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftBot .bF, (laccept_Bot _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩ | exact ⟨liftMc .mF, (laccept_Mc _ _ _).mpr rfl, mk_eq_of h1 (by rw [h2]; rfl)⟩
  · rintro ⟨s0, hs0, rfl⟩
    have hat := atomP_L m hm hj
    rcases s0 with x | ((x | x | x | x | x | x | x) | x)
    · rw [laccept_V] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Inc] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Hor] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Fst] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Lst] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_St] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Acc] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Bot] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩
    · rw [laccept_Mc] at hs0
      obtain rfl := Set.mem_singleton_iff.mp hs0
      exact ⟨_, rfl, by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl, hat _, rfl,
        by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> intro h <;> cases h⟩

end VM
