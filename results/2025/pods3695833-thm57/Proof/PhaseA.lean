import Proof.MachineSem
import Proof.Bits
import Proof.Gaps

/-!
# Phase A: the gaps
-/

namespace Proof.TM

open Turing Proof

/-- Bits as symbols. -/
def sb (l : List Bool) : List (Option Bool) := l.map some

theorem Reach.cast {a b b' : Cfg} {n : ℕ} (h : Reach a b n) (e : b = b') : Reach a b' n :=
  e ▸ h

/-! ### Step lemmas -/

theorem stA0_bit (v : St) (s : Stk) (b : Bool) (r : List (Option Bool)) (hi : s.i = some b :: r) :
    TM2.stepAux (prog .A0) v s.f =
      cfg (some .A0) { v with reg := some (some b) } { s with i := r, p := some b :: s.p } := by
  simp [prog, hi, isBit, regv, cfg]

theorem stA0_sep (v : St) (s : Stk) (r : List (Option Bool)) (hi : s.i = none :: r) :
    TM2.stepAux (prog .A0) v s.f = cfg (some .A1) { v with reg := some none } { s with i := r } := by
  simp [prog, hi, isBit, regv, cfg]

theorem stA1_ne (v : St) (s : Stk) (hi : s.i ≠ []) :
    TM2.stepAux (prog .A1) v s.f = cfg (some .A2) { v with reg := s.i.head? } s := by
  obtain ⟨a, r, h⟩ := List.exists_cons_of_ne_nil hi
  simp [prog, h, cfg]

theorem stA1_nil (v : St) (s : Stk) (hi : s.i = []) :
    TM2.stepAux (prog .A1) v s.f = cfg (some .C0) { v with reg := none } s := by
  simp [prog, hi, cfg]

theorem stA2_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool))
    (hp : s.p = a :: r) :
    TM2.stepAux (prog .A2) v s.f =
      cfg (some .A2) { v with reg := some a } { s with p := r, q := a :: s.q } := by
  simp [prog, hp, cfg, regv]

theorem stA2_nil (v : St) (s : Stk) (hp : s.p = []) :
    TM2.stepAux (prog .A2) v s.f = cfg (some .A3) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hp; subst hp
  simp [prog, cfg]

/-- The xor bit pushed in phase A. -/
def xbit (a : Bool) (q : List (Option Bool)) : Option Bool :=
  some ((some (some a) == some (some true)) != (q.head? == some (some true)))

theorem stA3_bit (v : St) (s : Stk) (a : Bool) (r : List (Option Bool)) (hi : s.i = some a :: r) :
    TM2.stepAux (prog .A3) v s.f =
      cfg (some .A3) { v with reg := some (some a), reg2 := s.q.head? }
        { s with i := r, q := s.q.tail, p := some a :: s.p, x := xbit a s.q :: s.x } := by
  simp [prog, hi, cfg, regv, isBit, xorb, xbit]

theorem stA3_sep (v : St) (s : Stk) (r : List (Option Bool)) (hi : s.i = none :: r) :
    TM2.stepAux (prog .A3) v s.f = cfg (some .A4) { v with reg := some none } { s with i := r } := by
  simp [prog, hi, cfg, isBit]

theorem stA4_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool))
    (hq : s.q = a :: r) :
    TM2.stepAux (prog .A4) v s.f =
      cfg (some .A4) { v with reg := some a } { s with q := r, x := a :: s.x } := by
  simp [prog, hq, cfg, regv]

theorem stA4_nil (v : St) (s : Stk) (hq : s.q = []) :
    TM2.stepAux (prog .A4) v s.f = cfg (some .A5) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hq; subst hq
  simp [prog, cfg]

theorem stA5_zero (v : St) (s : Stk) (r : List (Option Bool)) (hx : s.x = some false :: r) :
    TM2.stepAux (prog .A5) v s.f =
      cfg (some .A5) { v with reg := some (some false) } { s with x := r } := by
  simp [prog, hx, cfg]

theorem stA5_stop (v : St) (s : Stk) (hx : s.x.head? ≠ some (some false)) :
    TM2.stepAux (prog .A5) v s.f =
      cfg (some .A6) { v with reg := s.x.head?, mc := 0 } s := by
  have : (s.x.head? == some (some false)) = false := by simpa using hx
  simp [prog, cfg, this]

theorem stA6_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool))
    (hx : s.x = a :: r) :
    TM2.stepAux (prog .A6) v s.f =
      cfg (some .A6) { v with reg := some a, mc := inc3 v.mc }
        { s with x := r, g := some true :: s.g } := by
  simp [prog, hx, cfg]

/-- The separator ending an entry. -/
def termOf (m : Fin 3) : Option Bool := if m = 1 then some false else none

theorem stA6_nil (v : St) (s : Stk) (hx : s.x = []) :
    TM2.stepAux (prog .A6) v s.f =
      cfg (some .A1) { v with reg := none, gc := inc3 v.gc } { s with g := termOf v.mc :: s.g } := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hx; subst hx
  simp [prog, cfg, termOf]

theorem stC0_ne (v : St) (s : Stk) (a : Option Bool) (r : List (Option Bool))
    (hp : s.p = a :: r) :
    TM2.stepAux (prog .C0) v s.f = cfg (some .C0) { v with reg := some a } { s with p := r } := by
  simp [prog, hp, cfg]

theorem stC0_nil (v : St) (s : Stk) (hp : s.p = []) :
    TM2.stepAux (prog .C0) v s.f = cfg (some .D0) { v with reg := none } s := by
  rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hp; subst hp
  simp [prog, cfg]

/-! ### Loops -/

theorem A0_loop (l : List Bool) (v : St) (s : Stk) (rest : List (Option Bool))
    (hi : s.i = sb l ++ none :: rest) :
    Reach (cfg (some .A0) v s)
      (cfg (some .A1) { v with reg := some none } { s with i := rest, p := (sb l).reverse ++ s.p })
      (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    simp only [sb, List.map_nil, List.nil_append] at hi
    refine Reach.cast (Reach.step (stA0_sep v s rest hi) (Reach.refl _)) ?_
    simp [sb]
  | cons b l ih =>
    simp only [sb, List.map_cons, List.cons_append] at hi
    have := ih { v with reg := some (some b) } { s with i := sb l ++ none :: rest, p := some b :: s.p } rfl
    refine Reach.cast (Reach.step (stA0_bit v s b _ hi) this) ?_
    simp [sb]

theorem A2_loop (l : List (Option Bool)) (v : St) (s : Stk) (hp : s.p = l) :
    Reach (cfg (some .A2) v s)
      (cfg (some .A3) { v with reg := none } { s with p := [], q := l.reverse ++ s.q })
      (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hp; subst hp
    exact Reach.cast (Reach.step (stA2_nil v _ rfl) (Reach.refl _)) (by simp)
  | cons a l ih =>
    have := ih { v with reg := some a } { s with p := l, q := a :: s.q } rfl
    exact Reach.cast (Reach.step (stA2_ne v s a l hp) this) (by simp)

theorem A3_loop (c q : List Bool) (v : St) (s : Stk) (rest : List (Option Bool))
    (hi : s.i = sb c ++ none :: rest) (hq : s.q = sb q) :
    ∃ v' : St, v'.gc = v.gc ∧ Reach (cfg (some .A3) v s)
      (cfg (some .A4) v' { s with i := rest, q := sb (q.drop c.length), p := (sb c).reverse ++ s.p, x := (sb (xorPre c q)).reverse ++ s.x })
      (c.length + 1) := by
  induction c generalizing v s q with
  | nil =>
    simp only [sb, List.map_nil, List.nil_append] at hi
    refine ⟨{ v with reg := some none }, rfl, Reach.cast (Reach.step (stA3_sep v s rest hi) (Reach.refl _)) ?_⟩
    simp [sb, xorPre, hq]
  | cons a c ih =>
    simp only [sb, List.map_cons, List.cons_append] at hi
    obtain ⟨v', hv', h⟩ := ih q.tail { v with reg := some (some a), reg2 := s.q.head? }
      { s with i := sb c ++ none :: rest, q := s.q.tail, p := some a :: s.p, x := xbit a s.q :: s.x }
      rfl (by rw [hq]; cases q <;> simp [sb])
    refine ⟨v', hv', Reach.cast (Reach.step (stA3_bit v s a _ hi) h) ?_⟩
    rw [hq]
    cases q with
    | nil => cases a <;> simp [sb, xorPre, xbit]
    | cons b q => cases a <;> cases b <;> simp [sb, xorPre, xbit]

theorem A4_loop (l : List (Option Bool)) (v : St) (s : Stk) (hq : s.q = l) :
    ∃ v' : St, v'.gc = v.gc ∧ Reach (cfg (some .A4) v s)
      (cfg (some .A5) v' { s with q := [], x := l.reverse ++ s.x }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hq; subst hq
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stA4_nil v _ rfl) (Reach.refl _)) (by simp)⟩
  | cons a l ih =>
    obtain ⟨v', hv', h⟩ := ih { v with reg := some a } { s with q := l, x := a :: s.x } rfl
    exact ⟨v', hv', Reach.cast (Reach.step (stA4_ne v s a l hq) h) (by simp)⟩

theorem A5_loop (n : ℕ) (v : St) (s : Stk) (rest : List (Option Bool))
    (hx : s.x = List.replicate n (some false) ++ rest) (hr : rest.head? ≠ some (some false)) :
    ∃ v' : St, v'.gc = v.gc ∧ v'.mc = 0 ∧
      Reach (cfg (some .A5) v s) (cfg (some .A6) v' { s with x := rest }) (n + 1) := by
  induction n generalizing v s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hx
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hx; subst hx
    exact ⟨{ v with reg := x.head?, mc := 0 }, rfl, rfl,
      Reach.cast (Reach.step (stA5_stop v _ hr) (Reach.refl _)) (by simp)⟩
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append] at hx
    obtain ⟨v', h1, h2, h⟩ := ih { v with reg := some (some false) }
      { s with x := List.replicate n (some false) ++ rest } rfl
    exact ⟨v', h1, h2, Reach.cast (Reach.step (stA5_zero v s _ hx) h) (by simp)⟩

theorem A6_loop (l : List (Option Bool)) (v : St) (s : Stk) (hx : s.x = l) :
    ∃ v' : St, v'.gc = inc3 v.gc ∧ Reach (cfg (some .A6) v s)
      (cfg (some .A1) v' { s with x := [], g := termOf (inc3^[l.length] v.mc) :: List.replicate l.length (some true) ++ s.g }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hx; subst hx
    exact ⟨{ v with reg := none, gc := inc3 v.gc }, rfl,
      Reach.cast (Reach.step (stA6_nil v _ rfl) (Reach.refl _)) rfl⟩
  | cons a l ih =>
    obtain ⟨v', h1, h⟩ := ih { v with reg := some a, mc := inc3 v.mc }
      { s with x := l, g := some true :: s.g } rfl
    have e : termOf (inc3^[(a :: l).length] v.mc) :: List.replicate (a :: l).length (some true) ++ s.g =
        termOf (inc3^[l.length] (inc3 v.mc)) :: List.replicate l.length (some true) ++ some true :: s.g := by
      simp [Function.iterate_succ_apply, List.replicate_succ']
    refine ⟨v', h1, Reach.cast (Reach.step (stA6_ne v s a l hx) h) ?_⟩
    rw [e]

theorem inc3_iter_zero (n : ℕ) : inc3^[n] 0 = 1 ↔ n = 1 := by
  rcases n with _ | _ | n
  · decide
  · decide
  · have : ∀ m : ℕ, inc3^[m] 2 = 2 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show inc3 (inc3 0) = 2 by decide, this]
    simp

/-! ### One round -/

/-- The entry of a gap `d` on `G`. -/
def entry (d : ℕ) : List (Option Bool) :=
  (if d = 0 then some false else none) :: List.replicate (d + 1) (some true)

theorem sb_split (M : List Bool) :
    sb M = List.replicate (M.takeWhile (fun b => b == false)).length (some false) ++
      sb (M.dropWhile (fun b => b == false)) := by
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := fun b => b == false) (l := M)]
  rw [sb, List.map_append]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  rw [List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have := List.mem_takeWhile_imp ha
  simp at this; rw [this]

theorem sb_dropWhile_head (M : List Bool) :
    (sb (M.dropWhile (fun b => b == false))).head? ≠ some (some false) := by
  intro h
  rw [sb, List.head?_map] at h
  cases h' : (M.dropWhile (fun b => b == false)).head? with
  | none => rw [h'] at h; simp at h
  | some a =>
    rw [h'] at h
    have := List.head?_dropWhile_not (p := fun b => b == false) (l := M)
    rw [h'] at this
    simp at h this
    rw [h] at this; simp at this

theorem round (prev cur : ℕ) (hne : prev ≠ cur) (v : St) (s : Stk)
    (rest : List (Option Bool)) (hi : s.i = sb (Nat.bits cur) ++ none :: rest)
    (hp : s.p = (sb (Nat.bits prev)).reverse) (hq : s.q = []) (hx : s.x = []) :
    ∃ v' : St, v'.gc = inc3 v.gc ∧ Reach (cfg (some .A1) v s)
      (cfg (some .A1) v' { s with i := rest, p := (sb (Nat.bits cur)).reverse, g := entry (msbx prev cur) ++ s.g })
      (3 * ((Nat.bits prev).length + (Nat.bits cur).length) + 7) := by
  set bp := Nat.bits prev
  set bc := Nat.bits cur
  -- A1 → A2
  have s1 := stA1_ne v s (by rw [hi]; simp)
  have s2 := A2_loop (sb bp).reverse { v with reg := s.i.head? } s hp
  obtain ⟨v3, hv3, s3⟩ := A3_loop bc bp { { v with reg := s.i.head? } with reg := none }
    { s with p := [], q := (sb bp).reverse.reverse ++ s.q } rest hi (by simp [hq, sb])
  obtain ⟨v4, hv4, s4⟩ := A4_loop (sb (bp.drop bc.length)) v3
    { s with i := rest, p := (sb bc).reverse ++ [], q := sb (bp.drop bc.length), x := (sb (xorPre bc bp)).reverse ++ s.x } rfl
  set L := xorPad bc bp with hL
  have hX : (sb (bp.drop bc.length)).reverse ++ ((sb (xorPre bc bp)).reverse ++ s.x) =
      sb L.reverse := by
    rw [hx, hL, xorPad_eq]; simp [sb, List.map_reverse]
  have hsplit := sb_split L.reverse
  obtain ⟨v5, hv5, hm5, s5⟩ := A5_loop _ v4
    { s with i := rest, p := (sb bc).reverse ++ [], q := [], x := (sb (bp.drop bc.length)).reverse ++ ((sb (xorPre bc bp)).reverse ++ s.x) }
    _ (hX.trans hsplit) (sb_dropWhile_head L.reverse)
  obtain ⟨v6, hv6, s6⟩ := A6_loop (sb (L.reverse.dropWhile (fun b => b == false))) v5
    { s with i := rest, p := (sb bc).reverse ++ [], q := [], x := sb (L.reverse.dropWhile (fun b => b == false)) } rfl
  have hlen : (sb (L.reverse.dropWhile (fun b => b == false))).length = msbx prev cur + 1 := by
    rw [sb, List.length_map, strip_len, hL, valBits_xorPad, valBits_bits, valBits_bits, Nat.xor_comm]
    have := size_xor_pos hne; unfold msbx; omega
  refine ⟨v6, by rw [hv6, hv5, hv4, hv3], ?_⟩
  have total := Reach.step s1 (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  refine Reach.mono (Reach.cast total ?_) ?_
  · rw [hlen, hm5]
    have h1 : termOf (inc3^[msbx prev cur + 1] 0) = (if msbx prev cur = 0 then some false else none) := by
      unfold termOf
      have hh := inc3_iter_zero (msbx prev cur + 1)
      split_ifs with h2 h3 h3
      · rfl
      · exfalso; have := hh.mp h2; omega
      · exfalso; exact h2 (hh.mpr (by omega))
      · rfl
    rw [h1]
    simp [entry, hq, hx]
  · have e1 : (sb bp).reverse.length = bp.length := by simp [sb]
    have e2 : (sb (bp.drop bc.length)).length ≤ bp.length := by simp [sb]
    have hlen' : (L.reverse.dropWhile (fun b => b == false)).length = msbx prev cur + 1 := by
      rw [← hlen, sb, List.length_map]
    have hLl : L.length ≤ bp.length + bc.length := by
      rw [hL, xorPad_eq]; simp [xorPre_length]; omega
    have htd := congrArg List.length (List.takeWhile_append_dropWhile (p := fun b => b == false) (l := L.reverse))
    rw [List.length_append, List.length_reverse] at htd
    have e4 : msbx prev cur + 1 ≤ bp.length + bc.length := by
      rw [← hlen, sb, List.length_map]; omega
    have e2 : (sb (bp.drop bc.length)).length ≤ bp.length := by simp [sb]
    have hlen' : (L.reverse.dropWhile (fun b => b == false)).length = msbx prev cur + 1 := by
      rw [← hlen, sb, List.length_map]
    rw [e1]
    omega

end Proof.TM

namespace Proof.TM

open Turing Proof

/-- Encoding of one element. -/
def enc (x : ℕ) : List (Option Bool) := sb (Nat.bits x) ++ [none]

theorem gapsR_append_last (L : List ℕ) (hL : L ≠ []) (a : ℕ) :
    gapsR (L ++ [a]) = gapsR L ++ [msbx (L.getLast hL) a] := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x r ih =>
    cases r with
    | nil => simp [gapsR]
    | cons y r' =>
      simp only [List.cons_append, gapsR]
      rw [← List.cons_append, ih (by simp)]
      simp

/-- Cost of the loop of phase A. -/
def costA (prev : ℕ) (ys : List ℕ) : ℕ :=
  4 * ((Nat.bits prev).length + 1) + (ys.map fun y => 7 * ((Nat.bits y).length + 1)).sum

theorem A_loop (ys : List ℕ) (prev : ℕ) (hd : (prev :: ys).Pairwise (· < ·)) (v : St) (s : Stk)
    (hi : s.i = (ys.map enc).flatten) (hp : s.p = (sb (Nat.bits prev)).reverse)
    (hq : s.q = []) (hx : s.x = []) :
    ∃ v' : St, v'.gc = inc3^[ys.length] v.gc ∧ Reach (cfg (some .A1) v s)
      (cfg (some .C0) v' { s with i := [], p := (sb (Nat.bits ((prev :: ys).getLast (by simp)))).reverse, g := ((gapsR (prev :: ys).reverse).map entry).flatten ++ s.g })
      (costA prev ys) := by
  induction ys generalizing prev v s with
  | nil =>
    simp only [List.map_nil, List.flatten_nil] at hi
    refine ⟨{ v with reg := none }, rfl, Reach.mono (Reach.cast (Reach.step (stA1_nil v s hi) (Reach.refl _)) ?_) ?_⟩
    · rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩
      simp only at hi hp; subst hi hp
      simp [gapsR]
    · unfold costA; simp; omega
  | cons y ys ih =>
    rw [List.pairwise_cons] at hd
    have hne : prev ≠ y := Nat.ne_of_lt (hd.1 y (by simp))
    simp only [List.map_cons, List.flatten_cons, enc, List.append_assoc, List.singleton_append] at hi
    obtain ⟨v1, hv1, r1⟩ := round prev y hne v s _ hi hp hq hx
    obtain ⟨v2, hv2, r2⟩ := ih y hd.2 v1
      { s with i := (ys.map enc).flatten, p := (sb (Nat.bits y)).reverse, g := entry (msbx prev y) ++ s.g } rfl rfl hq hx
    refine ⟨v2, by rw [hv2, hv1, List.length_cons, Function.iterate_succ_apply], Reach.mono (Reach.cast (r1.trans r2) ?_) ?_⟩
    · have e1 : (prev :: y :: ys).reverse = (y :: ys).reverse ++ [prev] := by simp
      have e2 : ((y :: ys).reverse).getLast (by simp) = y := by simp
      rw [e1, gapsR_append_last _ (by simp), e2, msbx_comm]
      simp
    · unfold costA; simp; omega

theorem stD0 (v : St) (s : Stk) :
    TM2.stepAux (prog .D0) v s.f =
      cfg (some (if v.gc = 0 then .E0 else if v.gc = 1 then .E1 else .B0)) v s := by
  simp [prog, cfg]

theorem C0_loop (l : List (Option Bool)) (v : St) (s : Stk) (hp : s.p = l) :
    ∃ v' : St, v'.gc = v.gc ∧
      Reach (cfg (some .C0) v s) (cfg (some .D0) v' { s with p := [] }) (l.length + 1) := by
  induction l generalizing v s with
  | nil =>
    rcases s with ⟨i, o, g, h, p, q, x, ah, al, t⟩; simp only at hp; subst hp
    exact ⟨{ v with reg := none }, rfl, Reach.cast (Reach.step (stC0_nil v _ rfl) (Reach.refl _)) rfl⟩
  | cons a l ih =>
    obtain ⟨v', h1, h⟩ := ih { v with reg := some a } { s with p := l } rfl
    exact ⟨v', h1, Reach.cast (Reach.step (stC0_ne v s a l hp) h) rfl⟩

/-- Input length of a list of elements. -/
def inLen (xs : List ℕ) : ℕ := (xs.map fun x => (Nat.bits x).length + 1).sum

theorem phaseA (xs : List ℕ) (hxs : xs.Pairwise (· < ·)) (hne : xs ≠ []) (v : St) (s : Stk)
    (hi : s.i = (xs.map enc).flatten) (hp : s.p = []) (hq : s.q = []) (hx : s.x = []) :
    ∃ v' : St, v'.gc = inc3^[xs.length - 1] v.gc ∧ Reach (cfg (some .A0) v s)
      (cfg (some .D0) v' { s with i := [], g := ((gapsR xs.reverse).map entry).flatten ++ s.g })
      (9 * inLen xs + 1) := by
  obtain ⟨x, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.map_cons, List.flatten_cons, enc, List.append_assoc, List.singleton_append] at hi
  have r0 := A0_loop (Nat.bits x) v s _ hi
  obtain ⟨v1, hv1, r1⟩ := A_loop ys x hxs { v with reg := some none }
    { s with i := (ys.map enc).flatten, p := (sb (Nat.bits x)).reverse ++ s.p } rfl (by simp [hp]) hq hx
  obtain ⟨v2, hv2, r2⟩ := C0_loop _ v1 _ rfl
  refine ⟨v2, by rw [hv2, hv1]; simp, Reach.mono (Reach.cast (r0.trans (r1.trans r2)) ?_) ?_⟩
  · rcases s with ⟨i, o, g, h, p, q, x', ah, al, t⟩
    simp only at hp; subst hp
    rfl
  · have hl : (Nat.bits ((x :: ys).getLast (by simp))).length + 1 ≤ inLen (x :: ys) := by
      unfold inLen
      have hm : (x :: ys).getLast (by simp) ∈ x :: ys := List.getLast_mem _
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
    have hc : costA x ys ≤ 7 * inLen (x :: ys) := by
      unfold costA inLen
      simp only [List.map_cons, List.sum_cons]
      have : (ys.map fun y => 7 * ((Nat.bits y).length + 1)).sum =
          7 * (ys.map fun y => (Nat.bits y).length + 1).sum := by
        rw [List.sum_map_mul_left]
      omega
    have hx1 : (Nat.bits x).length + 1 ≤ inLen (x :: ys) := by
      unfold inLen; simp
    simp only [List.length_reverse, sb, List.length_map] at hl ⊢
    omega

end Proof.TM
