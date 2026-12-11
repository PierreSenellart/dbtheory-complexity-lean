import Proof.PhaseB

/-!
# Complete runs of the machine
-/

namespace Proof.TM

open Turing Proof

/-- Empty stacks except the input. -/
def stk0 (w : List (Option Bool)) : Stk := ⟨w, [], [], [], [], [], [], [], [], []⟩

/-- Empty stacks except the output. -/
def stkO (o : List (Option Bool)) : Stk := ⟨[], o, [], [], [], [], [], [], [], []⟩

theorem fin_out (v : St) (s : Stk) :
    Reach (cfg (some .F0) v s)
      (cfg none init { s with h := [], ah := [], al := [], o := some (bfinS v) :: (s.al.reverse ++ s.ah) ++ none :: MK :: none :: s.o })
      (s.h.length + s.ah.length + s.al.length + s.ah.length + 4) := by
  obtain ⟨v0, c0, r0⟩ := F0_loop s.h v s rfl
  have s1 := stF1 v0 { s with h := [] }
  obtain ⟨v2, c2, r2⟩ := F2_loop s.ah v0 { s with h := [], o := none :: MK :: none :: s.o } rfl
  have r3 := F3_loop (s.ah.reverse ++ s.al) v2 { s with h := [], o := none :: MK :: none :: s.o, ah := [], al := s.ah.reverse ++ s.al } rfl
  have hb : bfinS v2 = bfinS v := by rw [bfinS_core c2, bfinS_core c0]
  rw [hb] at r3
  refine Reach.mono (Reach.cast (r0.trans (Reach.step s1 (r2.trans r3))) ?_) ?_
  · simp
  · simp; omega

/-- The core at the start of phase B. -/
def c0 : Core := ⟨0, true, false, false, false, false, 0, false, 0, true⟩

theorem b0upd_core (v : St) : (b0upd v).core = c0 := rfl

theorem gc_iter (m : ℕ) : inc3^[m + 2] 0 = 2 := inc3_iter_two m

/-- The main run, for at least three elements. -/
theorem run_main (xs : List ℕ) (hxs : xs.Pairwise (· < ·)) (h3 : 3 ≤ xs.length) :
    ∃ vF : St, vF.core = levelsC (gapsR xs.reverse) 0 (maxD (gapsR xs.reverse) + 1) c0 ∧
      Reach (cfg (some .A0) init (stk0 (xs.map enc).flatten))
        (cfg none init (stkO (some (bfinS vF) :: ((accIter (gapsR xs.reverse) 0 (maxD (gapsR xs.reverse) + 1) ([], [])).2.reverse ++ (accIter (gapsR xs.reverse) 0 (maxD (gapsR xs.reverse) + 1) ([], [])).1) ++ [none, MK, none])))
        (9 * inLen xs + 1 + 1 + 1 + (maxD (gapsR xs.reverse) + 1) * levelCost (gapsR xs.reverse) +
          ((((gapsR xs.reverse).reverse).map (outH (maxD (gapsR xs.reverse)))).flatten.length +
            2 * (accIter (gapsR xs.reverse) 0 (maxD (gapsR xs.reverse) + 1) ([], [])).1.length +
            (accIter (gapsR xs.reverse) 0 (maxD (gapsR xs.reverse) + 1) ([], [])).2.length + 4)) := by
  set ds := gapsR xs.reverse with hds
  have hne : xs ≠ [] := by rintro rfl; simp at h3
  obtain ⟨v1, hv1, r1⟩ := phaseA xs hxs hne init (stk0 (xs.map enc).flatten) rfl rfl rfl rfl
  have hgc : v1.gc = 2 := by
    rw [hv1, show xs.length - 1 = (xs.length - 3) + 2 by omega]; exact gc_iter _
  have sD := stD0 v1 { stk0 (xs.map enc).flatten with i := [], g := (ds.map entry).flatten ++ (stk0 (xs.map enc).flatten).g }
  rw [hgc] at sD
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false] at sD
  have sB := stB0 v1 { stk0 (xs.map enc).flatten with i := [], g := (ds.map entry).flatten ++ (stk0 (xs.map enc).flatten).g }
  have hmap : ds.map entry = ds.map (entryR 0) := by
    apply List.map_congr_left; intro d _; exact entry_eq d
  obtain ⟨v2, c2, r2⟩ := levels ds (maxD ds) 0 (by simp) (b0upd v1)
    { stk0 (xs.map enc).flatten with i := [], g := (ds.map entry).flatten ++ (stk0 (xs.map enc).flatten).g }
    rfl rfl (by simp [stk0, hmap]) rfl rfl (by simp [stk0])
  have r3 := fin_out v2 { { stk0 (xs.map enc).flatten with i := [], g := (ds.map entry).flatten ++ (stk0 (xs.map enc).flatten).g } with g := [], h := ((ds.reverse).map (outH (0 + maxD ds))).flatten, ah := (accIter ds 0 (maxD ds + 1) ([], [])).1, al := (accIter ds 0 (maxD ds + 1) ([], [])).2 }
  refine ⟨v2, by rw [c2, b0upd_core], Reach.mono (Reach.cast (r1.trans (Reach.step sD (Reach.step sB (r2.trans r3)))) ?_) ?_⟩
  · simp [stk0, stkO]
  · simp only [stk0, zero_add]
    omega

/-- The run for one element. -/
theorem run_one (x : ℕ) :
    Reach (cfg (some .A0) init (stk0 ([x].map enc).flatten))
      (cfg none init (stkO [none, MK, none])) (9 * inLen [x] + 3) := by
  obtain ⟨v1, hv1, r1⟩ := phaseA [x] (by simp) (by simp) init (stk0 ([x].map enc).flatten) rfl rfl rfl rfl
  have hgc : v1.gc = 0 := by rw [hv1]; rfl
  have sD := stD0 v1 { stk0 ([x].map enc).flatten with i := [], g := ((gapsR [x].reverse).map entry).flatten ++ (stk0 ([x].map enc).flatten).g }
  rw [hgc] at sD
  simp only [if_true] at sD
  have sE := stE0 v1 { stk0 ([x].map enc).flatten with i := [], g := ((gapsR [x].reverse).map entry).flatten ++ (stk0 ([x].map enc).flatten).g }
  refine Reach.mono (Reach.cast (r1.trans (Reach.step sD (Reach.last sE))) ?_) ?_
  · simp [stk0, stkO, gapsR]
  · omega

/-- The run for two elements. -/
theorem run_two (x y : ℕ) (hxy : x < y) :
    Reach (cfg (some .A0) init (stk0 ([x, y].map enc).flatten))
      (cfg none init (stkO (List.replicate (msbx y x + 1) MK ++ [none, MK, none])))
      (9 * inLen [x, y] + msbx y x + 6) := by
  obtain ⟨v1, hv1, r1⟩ := phaseA [x, y] (by simp [hxy]) (by simp) init (stk0 ([x, y].map enc).flatten) rfl rfl rfl rfl
  have hgc : v1.gc = 1 := by rw [hv1]; rfl
  set s1 : Stk := { stk0 ([x, y].map enc).flatten with i := [], g := ((gapsR [x, y].reverse).map entry).flatten ++ (stk0 ([x, y].map enc).flatten).g }
  have sD := stD0 v1 s1
  rw [hgc] at sD
  simp only [show (1 : Fin 3) ≠ 0 by decide, if_true, if_false] at sD
  have sE := stE1 v1 s1
  have hg : s1.g = entry (msbx y x) := by simp [s1, stk0, gapsR]
  -- E2 loop
  have E2_loop : ∀ (n : ℕ) (v : St) (s : Stk), s.g = List.replicate n MK →
      Reach (cfg (some .E2) v s) (cfg none init { s with g := [], o := List.replicate n MK ++ s.o }) (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro v s h
      rcases s with ⟨i, o, g, h', p, q, x', ah, al, t⟩; simp only at h; subst h
      exact Reach.cast (Reach.last (stE2_nil v _ rfl)) (by simp)
    | succ n ih =>
      intro v s h
      rw [List.replicate_succ] at h
      have := ih { v with reg := some MK } { s with g := List.replicate n MK, o := MK :: s.o } rfl
      exact Reach.cast (Reach.step (stE2_ne v s _ _ h) this) (by simp [List.replicate_succ'])
  have r2 := E2_loop (msbx y x + 1) v1 { s1 with o := none :: MK :: none :: s1.o, g := s1.g.tail } (by simp [hg, entry])
  refine Reach.mono (Reach.cast (r1.trans (Reach.step sD (Reach.step sE r2))) ?_) ?_
  · simp [s1, stk0, stkO]
  · omega

end Proof.TM
