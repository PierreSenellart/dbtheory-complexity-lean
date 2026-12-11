import Proof.PhaseA

/-!
# Phase B: the passes, step lemmas and loops
-/

namespace Proof.TM

open Turing Proof

/-- The fields of the state that matter in phase B. -/
structure Core where
  j4 : Fin 4
  j0 : Bool
  hJ : Bool
  h0 : Bool
  occ : Bool
  more : Bool
  sc : Fin 3
  bS : Bool
  bC : Fin 3
  bO : Bool

/-- The core of a state. -/
def St.core (v : St) : Core := ⟨v.j4, v.j0, v.hJ, v.h0, v.occ, v.more, v.sc, v.bS, v.bC, v.bO⟩

/-- Symbols. -/
abbrev MK : Option Bool := some true

/-! ### Step lemmas -/

theorem stB0 (v : St) (s : Stk) :
    TM2.stepAux (prog .B0) v s.f = cfg (some .B1) (b0upd v) s := by
  simp [prog, cfg]

theorem stB1_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (hg : s.g = a :: r) :
    TM2.stepAux (prog .B1) v s.f =
      cfg (some .B2) { v with reg := some a, z := (some a == some (some false)), mc := 0 } { s with g := r, h := a :: s.h } := by
  simp [prog, hg, cfg, regv]

theorem stB1_nil (v : St) (s : Stk) (hg : s.g = []) :
    TM2.stepAux (prog .B1) v s.f = cfg (some .B5) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hg; subst hg
  simp [prog, cfg]

theorem stB2_m0 (v : St) (s : Stk) (r : List (Option Bool)) (hg : s.g = MK :: r) (hm : v.mc = 0) :
    TM2.stepAux (prog .B2) v s.f =
      cfg (some .B2) { v with reg := some MK, mc := inc3 v.mc } { s with g := r } := by
  simp [prog, hg, cfg, hm]

theorem stB2_m (v : St) (s : Stk) (r : List (Option Bool)) (hg : s.g = MK :: r) (hm : v.mc ≠ 0) :
    TM2.stepAux (prog .B2) v s.f =
      cfg (some .B2) { v with reg := some MK, mc := inc3 v.mc } { s with g := r, h := MK :: s.h } := by
  simp [prog, hg, cfg, hm]

theorem stB2_stop (v : St) (s : Stk) (hg : s.g.head? ≠ some MK) :
    TM2.stepAux (prog .B2) v s.f = cfg (some .B3) { v with reg := s.g.head? } s := by
  have : (s.g.head? == some (some true)) = false := by simpa using hg
  simp [prog, cfg, this]

theorem stB3_2 (v : St) (s : Stk) (hm : v.mc = 2) :
    TM2.stepAux (prog .B3) v s.f = cfg (some .B1) { (closeSeg v) with more := true } s := by
  simp [prog, cfg, hm]

theorem stB3_1 (v : St) (s : Stk) (hm : v.mc = 1) :
    TM2.stepAux (prog .B3) v s.f =
      cfg (some (if v.j0 then .B1 else .INC)) { v with occ := true, hJ := true, h0 := v.h0 || v.z } s := by
  simp [prog, cfg, hm]

theorem stB3_0 (v : St) (s : Stk) (hm : v.mc = 0) :
    TM2.stepAux (prog .B3) v s.f = cfg (some .B1) { v with h0 := v.h0 || v.z } s := by
  simp [prog, cfg, hm]

theorem stINC_one (v : St) (s : Stk) (r : List (Option Bool)) (ha : s.ah = MK :: r) :
    TM2.stepAux (prog .INC) v s.f =
      cfg (some .INC) { v with reg := some MK } { s with ah := r, t := some false :: s.t } := by
  simp [prog, ha, cfg]

theorem stINC_stop (v : St) (s : Stk) (ha : s.ah.head? ≠ some MK) :
    TM2.stepAux (prog .INC) v s.f =
      cfg (some .INC2) { v with reg := s.ah.head? } { s with ah := MK :: s.ah.tail } := by
  have : (s.ah.head? == some (some true)) = false := by simpa using ha
  simp [prog, cfg, this]

theorem stINC2_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (ht : s.t = a :: r) :
    TM2.stepAux (prog .INC2) v s.f =
      cfg (some .INC2) { v with reg := some a } { s with t := r, ah := a :: s.ah } := by
  simp [prog, ht, cfg, regv]

theorem stINC2_nil (v : St) (s : Stk) (ht : s.t = []) :
    TM2.stepAux (prog .INC2) v s.f = cfg (some .B1) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ht; subst ht
  simp [prog, cfg]

theorem stB5 (v : St) (s : Stk) :
    TM2.stepAux (prog .B5) v s.f =
      cfg (some (if (bupd (closeSeg v)).j0 then .B7 else .B6)) (bupd (closeSeg v)) s := by
  simp [prog, cfg]

theorem stB6 (v : St) (s : Stk) :
    TM2.stepAux (prog .B6) v s.f =
      cfg (some .B7) { v with reg := s.ah.head? } { s with ah := s.ah.tail, al := s.ah.head?.getD (some false) :: s.al } := by
  cases h : s.ah with
  | nil => simp [prog, cfg, h]
  | cons a r => simp [prog, cfg, h]

theorem stB7_more (v : St) (s : Stk) (hm : v.more = true) :
    TM2.stepAux (prog .B7) v s.f = cfg (some .B8) { (b7upd v) with more := false } s := by
  simp [prog, cfg, b7upd, hm]

theorem stB7_stop (v : St) (s : Stk) (hm : v.more = false) :
    TM2.stepAux (prog .B7) v s.f = cfg (some .F0) (b7upd v) s := by
  simp [prog, cfg, b7upd, hm]

theorem stB8_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (hh : s.h = a :: r) :
    TM2.stepAux (prog .B8) v s.f =
      cfg (some .B8) { v with reg := some a } { s with h := r, g := a :: s.g } := by
  simp [prog, hh, cfg, regv]

theorem stB8_nil (v : St) (s : Stk) (hh : s.h = []) :
    TM2.stepAux (prog .B8) v s.f = cfg (some .B1) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hh; subst hh
  simp [prog, cfg]

theorem stF0_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (hh : s.h = a :: r) :
    TM2.stepAux (prog .F0) v s.f = cfg (some .F0) { v with reg := some a } { s with h := r } := by
  simp [prog, hh, cfg]

theorem stF0_nil (v : St) (s : Stk) (hh : s.h = []) :
    TM2.stepAux (prog .F0) v s.f = cfg (some .F1) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hh; subst hh
  simp [prog, cfg]

theorem stF1 (v : St) (s : Stk) :
    TM2.stepAux (prog .F1) v s.f = cfg (some .F2) v { s with o := none :: MK :: none :: s.o } := by
  simp [prog, cfg]

theorem stF2_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (ha : s.ah = a :: r) :
    TM2.stepAux (prog .F2) v s.f =
      cfg (some .F2) { v with reg := some a } { s with ah := r, al := a :: s.al } := by
  simp [prog, ha, cfg, regv]

theorem stF2_nil (v : St) (s : Stk) (ha : s.ah = []) :
    TM2.stepAux (prog .F2) v s.f = cfg (some .F3) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ha; subst ha
  simp [prog, cfg]

theorem stF3_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (ha : s.al = a :: r) :
    TM2.stepAux (prog .F3) v s.f =
      cfg (some .F3) { v with reg := some a } { s with al := r, o := a :: s.o } := by
  simp [prog, ha, cfg, regv]

theorem stF3_nil (v : St) (s : Stk) (ha : s.al = []) :
    TM2.stepAux (prog .F3) v s.f = cfg none init { s with o := some (bfinS v) :: s.o } := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ha; subst ha
  simp [prog, cfg, bfinS]

theorem stE0 (v : St) (s : Stk) :
    TM2.stepAux (prog .E0) v s.f = cfg none init { s with o := none :: MK :: none :: s.o } := by
  simp [prog, cfg]

theorem stE1 (v : St) (s : Stk) :
    TM2.stepAux (prog .E1) v s.f =
      cfg (some .E2) v { s with o := none :: MK :: none :: s.o, g := s.g.tail } := by
  simp [prog, cfg]

theorem stE2_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool)) (hg : s.g = a :: r) :
    TM2.stepAux (prog .E2) v s.f =
      cfg (some .E2) { v with reg := some a } { s with g := r, o := MK :: s.o } := by
  simp [prog, hg, cfg]

theorem stE2_nil (v : St) (s : Stk) (hg : s.g = []) :
    TM2.stepAux (prog .E2) v s.f = cfg none init s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hg; subst hg
  simp [prog, cfg]

/-! ### Moving loops -/

theorem INC2_loop (l : List (Option Bool)) (v : St) (s : Stk) (ht : s.t = l) :
    ∃ v' : St, v'.core = v.core ∧
      Reach (cfg (some .INC2) v s) (cfg (some .B1) v' { s with t := [], ah := l.reverse ++ s.ah }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ht; subst ht
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stINC2_nil v _ rfl) (Reach.refl _)) (by simp)⟩
  | cons a l ih =>
    obtain ⟨v', h1, h⟩ := ih { v with reg := some a } { s with t := l, ah := a :: s.ah } rfl
    exact ⟨v', h1, Reach.cast (Reach.step (stINC2_ne v s a l ht) h) (by simp)⟩

theorem B8_loop (l : List (Option Bool)) (v : St) (s : Stk) (hh : s.h = l) :
    ∃ v' : St, v'.core = v.core ∧
      Reach (cfg (some .B8) v s) (cfg (some .B1) v' { s with h := [], g := l.reverse ++ s.g }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hh; subst hh
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stB8_nil v _ rfl) (Reach.refl _)) (by simp)⟩
  | cons a l ih =>
    obtain ⟨v', h1, h⟩ := ih { v with reg := some a } { s with h := l, g := a :: s.g } rfl
    exact ⟨v', h1, Reach.cast (Reach.step (stB8_ne v s a l hh) h) (by simp)⟩

theorem F0_loop (l : List (Option Bool)) (v : St) (s : Stk) (hh : s.h = l) :
    ∃ v' : St, v'.core = v.core ∧
      Reach (cfg (some .F0) v s) (cfg (some .F1) v' { s with h := [] }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hh; subst hh
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stF0_nil v _ rfl) (Reach.refl _)) (by simp)⟩
  | cons a l ih =>
    obtain ⟨v', h1, h⟩ := ih { v with reg := some a } { s with h := l } rfl
    exact ⟨v', h1, Reach.cast (Reach.step (stF0_ne v s a l hh) h) (by simp)⟩

theorem F2_loop (l : List (Option Bool)) (v : St) (s : Stk) (ha : s.ah = l) :
    ∃ v' : St, v'.core = v.core ∧
      Reach (cfg (some .F2) v s) (cfg (some .F3) v' { s with ah := [], al := l.reverse ++ s.al }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ha; subst ha
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stF2_nil v _ rfl) (Reach.refl _)) (by simp)⟩
  | cons a l ih =>
    obtain ⟨v', h1, h⟩ := ih { v with reg := some a } { s with ah := l, al := a :: s.al } rfl
    exact ⟨v', h1, Reach.cast (Reach.step (stF2_ne v s a l ha) h) (by simp)⟩

theorem bfinS_core {v v' : St} (h : v'.core = v.core) : bfinS v' = bfinS v := by
  unfold bfinS St.core at *
  simp only [Core.mk.injEq] at h
  rw [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2]

theorem F3_loop (l : List (Option Bool)) (v : St) (s : Stk) (ha : s.al = l) :
    Reach (cfg (some .F3) v s) (cfg none init { s with al := [], o := some (bfinS v) :: l.reverse ++ s.o }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ha; subst ha
    exact Reach.cast (Reach.last (stF3_nil v _ rfl)) (by simp)
  | cons a l ih =>
    have h := ih { v with reg := some a } { s with al := l, o := a :: s.o } rfl
    have e : bfinS { v with reg := some a } = bfinS v := rfl
    rw [e] at h
    exact Reach.cast (Reach.step (stF3_ne v s a l ha) h) (by simp)

end Proof.TM

namespace Proof.TM

open Turing Proof

theorem inc3_ne_zero (m : Fin 3) : inc3 m ≠ 0 := by unfold inc3; split_ifs <;> decide

theorem B2_loop_pos (r : ℕ) (v : St) (s : Stk) (rest : List (Option Bool))
    (hg : s.g = List.replicate r MK ++ rest) (hr : rest.head? ≠ some MK) (hm : v.mc ≠ 0) :
    ∃ v' : St, v'.core = v.core ∧ v'.mc = inc3^[r] v.mc ∧ v'.z = v.z ∧
      Reach (cfg (some .B2) v s) (cfg (some .B3) v' { s with g := rest, h := List.replicate r MK ++ s.h }) (r + 1) := by
  induction r generalizing v s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hg
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hg; subst hg
    exact ⟨{ v with reg := g.head? }, rfl, rfl, rfl, Reach.cast (Reach.step (stB2_stop v _ hr) (Reach.refl _)) (by simp)⟩
  | succ r ih =>
    simp only [List.replicate_succ, List.cons_append] at hg
    obtain ⟨v', h1, h2, h3, h⟩ := ih { v with reg := some MK, mc := inc3 v.mc } { s with g := List.replicate r MK ++ rest, h := MK :: s.h } rfl (inc3_ne_zero _)
    refine ⟨v', h1, by rw [h2, Function.iterate_succ_apply], h3, Reach.cast (Reach.step (stB2_m v s _ hg hm) h) ?_⟩
    simp [List.replicate_succ']

theorem B2_loop (r : ℕ) (v : St) (s : Stk) (rest : List (Option Bool))
    (hg : s.g = List.replicate r MK ++ rest) (hr : rest.head? ≠ some MK) (hm : v.mc = 0) :
    ∃ v' : St, v'.core = v.core ∧ v'.mc = inc3^[r] 0 ∧ v'.z = v.z ∧
      Reach (cfg (some .B2) v s) (cfg (some .B3) v' { s with g := rest, h := List.replicate (r - 1) MK ++ s.h }) (r + 1) := by
  cases r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hg
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hg; subst hg
    exact ⟨{ v with reg := g.head? }, rfl, by simp [hm], rfl, Reach.cast (Reach.step (stB2_stop v _ hr) (Reach.refl _)) (by simp)⟩
  | succ r =>
    simp only [List.replicate_succ, List.cons_append] at hg
    obtain ⟨v', h1, h2, h3, h⟩ := B2_loop_pos r { v with reg := some MK, mc := inc3 v.mc } { s with g := List.replicate r MK ++ rest } rest rfl hr (inc3_ne_zero _)
    refine ⟨v', h1, by rw [h2, Function.iterate_succ_apply, hm], h3, Reach.cast (Reach.step (stB2_m0 v s _ hg hm) h) ?_⟩
    simp

theorem INC1_loop (c : ℕ) (v : St) (s : Stk) (rest : List (Option Bool))
    (ha : s.ah = List.replicate c MK ++ rest) (hr : rest.head? ≠ some MK) :
    ∃ v' : St, v'.core = v.core ∧
      Reach (cfg (some .INC) v s) (cfg (some .INC2) v' { s with ah := MK :: rest.tail, t := List.replicate c (some false) ++ s.t }) (c + 1) := by
  induction c generalizing v s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at ha
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at ha; subst ha
    exact ⟨{ v with reg := ah.head? }, rfl, Reach.cast (Reach.step (stINC_stop v _ hr) (Reach.refl _)) (by simp)⟩
  | succ c ih =>
    simp only [List.replicate_succ, List.cons_append] at ha
    obtain ⟨v', h1, h⟩ := ih { v with reg := some MK } { s with ah := List.replicate c MK ++ rest, t := some false :: s.t } rfl
    refine ⟨v', h1, Reach.cast (Reach.step (stINC_one v s _ ha) h) ?_⟩
    simp [List.replicate_succ']

theorem takeWhile_len_le {α : Type} (p : α → Bool) (l : List α) : (l.takeWhile p).length ≤ l.length := by
  have := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  rw [List.length_append] at this; omega

theorem dropWhile_eq_drop {α : Type} (p : α → Bool) (l : List α) :
    l.dropWhile p = l.drop (l.takeWhile p).length := by
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  calc l.dropWhile p = ((l.takeWhile p) ++ l.dropWhile p).drop (l.takeWhile p).length := by
        rw [List.drop_left]
    _ = l.drop (l.takeWhile p).length := by rw [h]

/-- Increment of a bit list (least significant bit first). -/
def incL (l : List (Option Bool)) : List (Option Bool) :=
  List.replicate (l.takeWhile (· == MK)).length (some false) ++
    MK :: (l.drop (l.takeWhile (· == MK)).length).tail

theorem incL_length (l : List (Option Bool)) : (incL l).length ≤ l.length + 1 := by
  unfold incL
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_tail,
    List.length_drop]
  have := takeWhile_len_le (· == MK) l
  omega

theorem INC_loop (v : St) (s : Stk) (ht : s.t = []) :
    ∃ v' : St, v'.core = v.core ∧
      Reach (cfg (some .INC) v s) (cfg (some .B1) v' { s with ah := incL s.ah }) (2 * s.ah.length + 2) := by
  set c := (s.ah.takeWhile (· == MK)).length
  have hsplit : s.ah = List.replicate c MK ++ s.ah.drop c := by
    conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == MK)) (l := s.ah)]
    rw [← dropWhile_eq_drop]
    congr 1
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.mem_takeWhile_imp hb; simpa using this
  have hr : (s.ah.drop c).head? ≠ some MK := by
    rw [← dropWhile_eq_drop]
    intro h
    have := List.head?_dropWhile_not (p := (· == MK)) (l := s.ah)
    rw [h] at this; simp at this
  obtain ⟨v1, h1, r1⟩ := INC1_loop c v s _ hsplit hr
  obtain ⟨v2, h2, r2⟩ := INC2_loop (List.replicate c (some false)) v1
    { s with ah := MK :: (s.ah.drop c).tail, t := List.replicate c (some false) ++ s.t } (by simp [ht])
  refine ⟨v2, by rw [h2, h1], Reach.mono (Reach.cast (r1.trans r2) ?_) ?_⟩
  · simp [incL, c, ht]
  · have : c ≤ s.ah.length := takeWhile_len_le _ _
    simp; omega

/-! ### One entry -/

/-- Separator of a gap. -/
def termS (d : ℕ) : Option Bool := if d = 0 then some false else none

/-- The entry of gap `d` at level `j`. -/
def entryR (j d : ℕ) : List (Option Bool) := termS d :: List.replicate (d + 1 - j) MK

/-- What the pass at level `j` leaves on `H` for gap `d`. -/
def outH (j d : ℕ) : List (Option Bool) := List.replicate (d - j) MK ++ [termS d]

/-- Update of the core for one entry. -/
def eCore (j d : ℕ) (c : Core) : Core :=
  if j < d then { c with sc := addb c.sc (c.hJ && c.h0), hJ := false, h0 := false, more := true }
  else if d = j then { c with occ := true, hJ := true, h0 := c.h0 || decide (d = 0) }
  else { c with h0 := c.h0 || decide (d = 0) }

theorem entry_eq (d : ℕ) : entry d = entryR 0 d := by
  simp [entry, entryR, termS]

theorem inc3_iter_two (n : ℕ) : inc3^[n + 2] 0 = 2 := by
  have : ∀ m : ℕ, inc3^[m] 2 = 2 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show inc3 (inc3 0) = 2 by decide, this]

theorem entry_step (j d : ℕ) (v : St) (s : Stk) (g' : List (Option Bool))
    (hj : v.j0 = decide (j = 0)) (hg : s.g = entryR j d ++ g') (hg' : g'.head? ≠ some MK) (ht : s.t = []) :
    ∃ v' : St, v'.core = eCore j d v.core ∧
      Reach (cfg (some .B1) v s)
        (cfg (some .B1) v' { s with g := g', h := outH j d ++ s.h, ah := if d = j ∧ j ≠ 0 then incL s.ah else s.ah })
        (d + 6 + 2 * s.ah.length) := by
  rw [entryR, List.cons_append] at hg
  have s1 := stB1_ne v s _ _ hg
  obtain ⟨v2, c2, m2, z2, r2⟩ := B2_loop (d + 1 - j) { v with reg := some (termS d), z := (some (termS d) == some (some false)), mc := 0 }
    { s with g := List.replicate (d + 1 - j) MK ++ g', h := termS d :: s.h } g' rfl hg' rfl
  have hz : v2.z = decide (d = 0) := by rw [z2]; unfold termS; split_ifs <;> simp_all
  have hH : List.replicate (d + 1 - j - 1) MK ++ termS d :: s.h = outH j d ++ s.h := by
    simp [outH, show d + 1 - j - 1 = d - j by omega]
  rcases lt_trichotomy j d with hlt | heq | hgt
  · -- boundary
    have hm : v2.mc = 2 := by
      rw [m2, show d + 1 - j = (d - j - 1) + 2 by omega, inc3_iter_two]
    have s3 := stB3_2 v2 { s with g := g', h := List.replicate (d + 1 - j - 1) MK ++ termS d :: s.h } hm
    refine ⟨{ (closeSeg v2) with more := true }, ?_, Reach.mono (Reach.cast (Reach.step s1 (r2.trans (Reach.step s3 (Reach.refl _)))) ?_) ?_⟩
    · rw [eCore, if_pos hlt]
      simp only [St.core, closeSeg] at c2 ⊢
      simp only [Core.mk.injEq] at c2
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := c2
      simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    · rw [hH, if_neg (by omega)]
    · omega
  · subst heq
    have hm : v2.mc = 1 := by rw [m2, show j + 1 - j = 1 by omega]; rfl
    have s3 := stB3_1 v2 { s with g := g', h := List.replicate (j + 1 - j - 1) MK ++ termS j :: s.h } hm
    have hj2 : v2.j0 = decide (j = 0) := by
      simp only [St.core, Core.mk.injEq] at c2; rw [c2.2.1]; exact hj
    have hcore : ({ v2 with occ := true, hJ := true, h0 := v2.h0 || v2.z } : St).core = eCore j j v.core := by
      rw [eCore, if_neg (lt_irrefl j), if_pos rfl]
      simp only [St.core] at c2 ⊢
      simp only [Core.mk.injEq] at c2
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := c2
      simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hz]
    by_cases hj0 : j = 0
    · rw [if_pos (by simp [hj2, hj0])] at s3
      refine ⟨_, hcore, Reach.mono (Reach.cast (Reach.step s1 (r2.trans (Reach.step s3 (Reach.refl _)))) ?_) ?_⟩
      · rw [hH, if_neg (by omega)]
      · omega
    · rw [if_neg (by simp [hj2, hj0])] at s3
      obtain ⟨v4, c4, r4⟩ := INC_loop { v2 with occ := true, hJ := true, h0 := v2.h0 || v2.z }
        { s with g := g', h := List.replicate (j + 1 - j - 1) MK ++ termS j :: s.h } ht
      refine ⟨v4, by rw [c4, hcore], Reach.mono (Reach.cast (Reach.step s1 (r2.trans (Reach.step s3 r4))) ?_) ?_⟩
      · rw [hH, if_pos ⟨rfl, hj0⟩]
      · simp only; omega
  · -- below
    have hm : v2.mc = 0 := by rw [m2, show d + 1 - j = 0 by omega]; rfl
    have s3 := stB3_0 v2 { s with g := g', h := List.replicate (d + 1 - j - 1) MK ++ termS d :: s.h } hm
    refine ⟨{ v2 with h0 := v2.h0 || v2.z }, ?_, Reach.mono (Reach.cast (Reach.step s1 (r2.trans (Reach.step s3 (Reach.refl _)))) ?_) ?_⟩
    · rw [eCore, if_neg (by omega), if_neg (by omega)]
      simp only [St.core] at c2 ⊢
      simp only [Core.mk.injEq] at c2
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := c2
      simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hz]
    · rw [hH, if_neg (by omega)]
    · omega

end Proof.TM

namespace Proof.TM

open Turing Proof

theorem eCore_j0 (j d : ℕ) (c : Core) : (eCore j d c).j0 = c.j0 := by
  unfold eCore; split_ifs <;> rfl

theorem foldl_eCore_j0 (j : ℕ) (ds : List ℕ) (c : Core) :
    (ds.foldl (fun c d => eCore j d c) c).j0 = c.j0 := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => rw [List.foldl_cons, ih, eCore_j0]

theorem entries_head (j : ℕ) (ds : List ℕ) : ((ds.map (entryR j)).flatten).head? ≠ some MK := by
  cases ds with
  | nil => simp
  | cons d ds => simp [entryR, termS]

theorem incL_iter_length (n : ℕ) (l : List (Option Bool)) : (incL^[n] l).length ≤ l.length + n := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (incL l); have := incL_length l; omega

theorem pass_loop (j : ℕ) (ds : List ℕ) (A : ℕ) (v : St) (s : Stk) (hj : v.j0 = decide (j = 0))
    (hg : s.g = (ds.map (entryR j)).flatten) (ht : s.t = []) (hA : s.ah.length + ds.length ≤ A) :
    ∃ v' : St, v'.core = ds.foldl (fun c d => eCore j d c) v.core ∧
      Reach (cfg (some .B1) v s)
        (cfg (some .B5) v' { s with g := [], h := ((ds.reverse).map (outH j)).flatten ++ s.h, ah := incL^[if j = 0 then 0 else ds.count j] s.ah })
        ((ds.map (fun d => d + 6 + 2 * A)).sum + 1) := by
  induction ds generalizing v s with
  | nil =>
    simp only [List.map_nil, List.flatten_nil] at hg
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hg; subst hg
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stB1_nil v _ rfl) (Reach.refl _)) (by simp)⟩
  | cons d ds ih =>
    rw [List.map_cons, List.flatten_cons] at hg
    obtain ⟨v1, c1, r1⟩ := entry_step j d v s _ hj hg (entries_head j ds) ht
    have hj1 : v1.j0 = decide (j = 0) := by
      have := congrArg Core.j0 c1; simp only [St.core] at this; rw [this, eCore_j0]; exact hj
    have hlen : ({ s with g := (ds.map (entryR j)).flatten, h := outH j d ++ s.h, ah := if d = j ∧ j ≠ 0 then incL s.ah else s.ah } : Stk).ah.length + ds.length ≤ A := by
      simp only
      have := incL_length s.ah
      simp only [List.length_cons] at hA
      split_ifs <;> omega
    obtain ⟨v2, c2, r2⟩ := ih v1 { s with g := (ds.map (entryR j)).flatten, h := outH j d ++ s.h, ah := if d = j ∧ j ≠ 0 then incL s.ah else s.ah } hj1 rfl ht hlen
    refine ⟨v2, by rw [c2, c1, List.foldl_cons], Reach.mono (Reach.cast (r1.trans r2) ?_) ?_⟩
    · simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      congr 2
      by_cases h0 : j = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0, List.count_cons]
        by_cases hd : d = j
        · rw [if_pos ⟨hd, h0⟩]; simp [hd, Function.iterate_succ_apply]
        · rw [if_neg (fun h => hd h.1)]; simp [hd]
    · simp only [List.map_cons, List.sum_cons]
      simp only [List.length_cons] at hA
      omega

/-! ### Core-level functions -/

/-- `closeSeg` on cores. -/
def closeSegC (c : Core) : Core := { c with sc := addb c.sc (c.hJ && c.h0), hJ := false, h0 := false }

/-- `bupd` on cores. -/
def bupdC (c : Core) : Core :=
  if c.j4 = 1 then
    (if c.occ then { c with bS := true, bC := 0, bO := c.bO && (!c.bS || c.bC == 1) } else c)
  else if c.j4 = 2 then
    (if c.sc ≠ 0 then { c with bC := add3 c.bC c.sc, bO := c.bO && c.bS } else c)
  else c

/-- Next level, on cores. -/
def b7C (c : Core) : Core :=
  { c with j4 := c.j4 + 1, j0 := false, occ := false, hJ := false, h0 := false, sc := 0, more := false }

/-- The core after a level. -/
def levelC (j : ℕ) (ds : List ℕ) (c : Core) : Core :=
  b7C (bupdC (closeSegC (ds.foldl (fun c d => eCore j d c) c)))

theorem core_closeSeg (v : St) : (closeSeg v).core = closeSegC v.core := rfl

theorem core_bupd (v : St) : (bupd v).core = bupdC v.core := by
  unfold bupd bupdC St.core; split_ifs <;> rfl

theorem bupd_j0 (v : St) : (bupd v).j0 = v.j0 := by unfold bupd; split_ifs <;> rfl
theorem bupd_more (v : St) : (bupd v).more = v.more := by unfold bupd; split_ifs <;> rfl

/-- `AH` after the shift of a level. -/
def shiftH (j : ℕ) (l : List (Option Bool)) : List (Option Bool) := if j = 0 then l else l.tail

/-- `AL` after the shift of a level. -/
def shiftL (j : ℕ) (l al : List (Option Bool)) : List (Option Bool) :=
  if j = 0 then al else l.head?.getD (some false) :: al

theorem outH_rev (j d : ℕ) : (outH j d).reverse = entryR (j + 1) d := by
  simp [outH, entryR, show d + 1 - (j + 1) = d - j by omega]

theorem flat_outH_rev (j : ℕ) (ds : List ℕ) :
    (((ds.reverse).map (outH j)).flatten).reverse = (ds.map (entryR (j + 1))).flatten := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.reverse_cons, List.map_append, List.flatten_append, List.reverse_append, ih]
    simp [outH_rev]

/-- Cost of one level. -/
def levelCost (ds : List ℕ) : ℕ := (ds.map (fun d => 2 * d + 8 + 4 * ds.length)).sum + 6

theorem level_step (j : ℕ) (ds : List ℕ) (v : St) (s : Stk) (hj : v.j0 = decide (j = 0)) (hmore : v.more = false)
    (hg : s.g = (ds.map (entryR j)).flatten) (ht : s.t = []) (hh : s.h = []) (hA : s.ah.length ≤ ds.length) :
    let c1 := ds.foldl (fun c d => eCore j d c) v.core
    let a := incL^[if j = 0 then 0 else ds.count j] s.ah
    (c1.more = true → ∃ v' : St, v'.core = levelC j ds v.core ∧
      Reach (cfg (some .B1) v s) (cfg (some .B1) v' { s with g := (ds.map (entryR (j + 1))).flatten, h := [], ah := shiftH j a, al := shiftL j a s.al }) (levelCost ds)) ∧
    (c1.more = false → ∃ v' : St, v'.core = levelC j ds v.core ∧
      Reach (cfg (some .B1) v s) (cfg (some .F0) v' { s with g := [], h := ((ds.reverse).map (outH j)).flatten, ah := shiftH j a, al := shiftL j a s.al }) (levelCost ds)) := by
  intro c1 a
  obtain ⟨v1, cv1, r1⟩ := pass_loop j ds (2 * ds.length) v s hj hg ht (by omega)
  have hj1 : v1.j0 = decide (j = 0) := by
    have := congrArg Core.j0 cv1; simp only [St.core] at this; rw [this, foldl_eCore_j0]; exact hj
  set s1 : Stk := { s with g := [], h := ((ds.reverse).map (outH j)).flatten ++ s.h, ah := a }
  have s5 := stB5 v1 s1
  set v5 := bupd (closeSeg v1)
  have hj5 : v5.j0 = decide (j = 0) := by simp only [v5]; rw [bupd_j0]; exact hj1
  have hm5 : v5.more = c1.more := by
    simp only [v5]; rw [bupd_more]
    have := congrArg Core.more cv1; simp only [St.core] at this; exact this
  have hc5 : v5.core = bupdC (closeSegC c1) := by
    simp only [v5]; rw [core_bupd, core_closeSeg, cv1]
  -- the shift
  have hshift : ∃ v6 : St, v6.core = v5.core ∧ Reach (cfg (some (if v5.j0 then .B7 else .B6)) v5 s1)
      (cfg (some .B7) v6 { s1 with ah := shiftH j a, al := shiftL j a s.al }) 1 := by
    by_cases h0 : j = 0
    · rw [if_pos (by simp [hj5, h0])]
      exact ⟨v5, rfl, Reach.mono (Reach.cast (Reach.refl _) (by simp [shiftH, shiftL, h0, s1])) (by omega)⟩
    · rw [if_neg (by simp [hj5, h0])]
      exact ⟨{ v5 with reg := s1.ah.head? }, rfl, Reach.cast (Reach.step (stB6 v5 s1) (Reach.refl _)) (by simp [shiftH, shiftL, h0, s1])⟩
  obtain ⟨v6, cv6, r6⟩ := hshift
  have hcost : (ds.map (fun d => d + 6 + 2 * (2 * ds.length))).sum + 1 + 1 + 1 + 1 + ((ds.reverse.map (outH j)).flatten.length + 1) ≤ levelCost ds := by
    unfold levelCost
    have h2 : ((ds.reverse.map (outH j)).flatten.length) ≤ (ds.map (fun d => d + 1)).sum := by
      rw [List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse]
      apply List.sum_le_sum; intro d _
      simp only [Function.comp, outH, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have h1 : (ds.map (fun d => d + 6 + 2 * (2 * ds.length))).sum + (ds.map (fun d => d + 1)).sum ≤
        (ds.map (fun d => 2 * d + 8 + 4 * ds.length)).sum := by
      rw [← List.sum_map_add]
      apply List.sum_le_sum; intro d _; omega
    omega
  have hm6 : v6.more = c1.more := by
    have := congrArg Core.more cv6; simp only [St.core] at this; rw [this, hm5]
  have hc6 : v6.core = bupdC (closeSegC c1) := by rw [cv6, hc5]
  set s6 : Stk := { s1 with ah := shiftH j a, al := shiftL j a s.al }
  refine ⟨fun hmt => ?_, fun hmf => ?_⟩
  · have s7 := stB7_more v6 s6 (by rw [hm6]; exact hmt)
    obtain ⟨v8, cv8, r8⟩ := B8_loop ((ds.reverse.map (outH j)).flatten) { (b7upd v6) with more := false } s6 (by simp [s6, s1, hh])
    refine ⟨v8, ?_, Reach.mono (Reach.cast (r1.trans (Reach.step s5 (r6.trans (Reach.step s7 r8)))) ?_) ?_⟩
    · rw [cv8]; unfold levelC; rw [← hc6]; rfl
    · have e := flat_outH_rev j ds
      rw [List.map_reverse] at e
      simp [s6, s1, e]
    · omega
  · have s7 := stB7_stop v6 s6 (by rw [hm6]; exact hmf)
    refine ⟨b7upd v6, ?_, Reach.mono (Reach.cast (r1.trans (Reach.step s5 (r6.trans (Reach.step s7 (Reach.refl _))))) ?_) ?_⟩
    · unfold levelC; rw [← hc6]
      simp only [St.core, b7upd, b7C, Core.mk.injEq]
      simp [hm6, hmf]
    · simp [s6, s1, hh]
    · omega

end Proof.TM

namespace Proof.TM

open Turing Proof

/-- Largest gap. -/
def maxD (ds : List ℕ) : ℕ := ds.foldr max 0

theorem le_maxD {ds : List ℕ} {d : ℕ} (h : d ∈ ds) : d ≤ maxD ds := by
  induction ds with
  | nil => simp at h
  | cons a ds ih =>
    simp only [maxD, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem exists_gt_of_lt_maxD {ds : List ℕ} {j : ℕ} (h : j < maxD ds) : ∃ d ∈ ds, j < d := by
  induction ds with
  | nil => simp [maxD] at h
  | cons a ds ih =>
    simp only [maxD, List.foldr_cons] at ih h
    rcases le_total a (ds.foldr max 0) with h' | h'
    · rw [max_eq_right h'] at h; obtain ⟨d, hd, e⟩ := ih h; exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
    · rw [max_eq_left h'] at h; exact ⟨a, List.mem_cons_self, h⟩

theorem fold_more (j : ℕ) (ds : List ℕ) (c : Core) :
    (ds.foldl (fun c d => eCore j d c) c).more = (c.more || ds.any (fun d => decide (j < d))) := by
  induction ds generalizing c with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    unfold eCore
    split_ifs with h1 h2 <;> simp [h1, Bool.or_assoc]
    all_goals omega

/-- Iterated cores. -/
def levelsC (ds : List ℕ) : ℕ → ℕ → Core → Core
  | _, 0, c => c
  | j, m + 1, c => levelsC ds (j + 1) m (levelC j ds c)

/-- Accumulator update of a level. -/
def accStep (ds : List ℕ) (j : ℕ) (p : List (Option Bool) × List (Option Bool)) :
    List (Option Bool) × List (Option Bool) :=
  let a := incL^[if j = 0 then 0 else ds.count j] p.1
  (shiftH j a, shiftL j a p.2)

/-- Iterated accumulator updates. -/
def accIter (ds : List ℕ) : ℕ → ℕ → List (Option Bool) × List (Option Bool) →
    List (Option Bool) × List (Option Bool)
  | _, 0, p => p
  | j, m + 1, p => accIter ds (j + 1) m (accStep ds j p)

theorem levelC_j0 (j : ℕ) (ds : List ℕ) (c : Core) : (levelC j ds c).j0 = false := rfl
theorem levelC_more (j : ℕ) (ds : List ℕ) (c : Core) : (levelC j ds c).more = false := rfl

theorem shiftH_len (j : ℕ) (a : List (Option Bool)) : (shiftH j a).length ≤ a.length := by
  unfold shiftH; split_ifs <;> simp

theorem countP_lt_succ (ds : List ℕ) (j : ℕ) :
    ds.countP (· < j + 1) = ds.countP (· < j) + ds.count j := by
  induction ds with
  | nil => simp
  | cons d ds ih' =>
    simp only [List.countP_cons, List.count_cons, ih']
    by_cases h : d = j
    · subst h; simp; omega
    · by_cases h' : d < j
      · simp [h, h', show d < j + 1 by omega]; omega
      · simp [h, h', show ¬ d < j + 1 by omega]

theorem levels (ds : List ℕ) (n : ℕ) : ∀ (j : ℕ), j + n = maxD ds → ∀ (v : St) (s : Stk),
    v.j0 = decide (j = 0) → v.more = false → s.g = (ds.map (entryR j)).flatten → s.t = [] →
    s.h = [] → s.ah.length ≤ ds.countP (· < j) →
    ∃ v' : St, v'.core = levelsC ds j (n + 1) v.core ∧
      Reach (cfg (some .B1) v s)
        (cfg (some .F0) v' { s with g := [], h := ((ds.reverse).map (outH (j + n))).flatten, ah := (accIter ds j (n + 1) (s.ah, s.al)).1, al := (accIter ds j (n + 1) (s.ah, s.al)).2 })
        ((n + 1) * levelCost ds) := by
  induction n with
  | zero =>
    intro j hj v s hj0 hm hg ht hh hA
    have hA' : s.ah.length ≤ ds.length := le_trans hA (List.countP_le_length)
    obtain ⟨-, h2⟩ := level_step j ds v s hj0 hm hg ht hh hA'
    have hmore : (ds.foldl (fun c d => eCore j d c) v.core).more = false := by
      rw [fold_more]
      simp only [St.core, hm, Bool.false_or, List.any_eq_false, decide_eq_true_eq, not_lt]
      intro d hd; have := le_maxD hd; omega
    obtain ⟨v', c', r⟩ := h2 hmore
    exact ⟨v', c', Reach.mono (Reach.cast r (by simp [accIter, accStep])) (by omega)⟩
  | succ n ih =>
    intro j hj v s hj0 hm hg ht hh hA
    have hA' : s.ah.length ≤ ds.length := le_trans hA (List.countP_le_length)
    obtain ⟨h1, -⟩ := level_step j ds v s hj0 hm hg ht hh hA'
    have hmore : (ds.foldl (fun c d => eCore j d c) v.core).more = true := by
      rw [fold_more]
      obtain ⟨d, hd, e⟩ := exists_gt_of_lt_maxD (show j < maxD ds by omega)
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨d, hd, e⟩
    obtain ⟨v1, c1, r1⟩ := h1 hmore
    set a := incL^[if j = 0 then 0 else ds.count j] s.ah
    have hA1 : (shiftH j a).length ≤ ds.countP (· < j + 1) := by
      have e1 := shiftH_len j a
      have e2 : a.length ≤ s.ah.length + (if j = 0 then 0 else ds.count j) := incL_iter_length _ _
      have e3 := countP_lt_succ ds j
      have : (if j = 0 then 0 else ds.count j) ≤ ds.count j := by split_ifs <;> omega
      omega
    obtain ⟨v2, c2, r2⟩ := ih (j + 1) (by omega) v1
      { s with g := (ds.map (entryR (j + 1))).flatten, h := [], ah := shiftH j a, al := shiftL j a s.al }
      (by have := congrArg Core.j0 c1; simp only [St.core] at this; rw [this, levelC_j0]; simp)
      (by have := congrArg Core.more c1; simp only [St.core] at this; rw [this, levelC_more])
      rfl ht rfl hA1
    refine ⟨v2, by rw [c2, c1]; rfl, Reach.mono (Reach.cast (r1.trans r2) ?_) ?_⟩
    · simp [accIter, accStep, a, show j + 1 + n = j + (n + 1) by omega]
    · exact le_of_eq (by ring)

end Proof.TM
