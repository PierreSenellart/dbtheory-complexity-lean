import Proof.Mem.Round

/-!
# Membership in PSPACE: the game decides the problem on well-formed instances
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

variable (Q : Param) (a : Instance)

/-- **A round of single-bit moves**: the existential player's bits of the first `2 W` moves form
its move `x`, then the universal player's bits of the next `2 W` moves form its move `y`. -/
theorem alternation_round {w : ℕ} {ns : List ℕ} {F : List Bool → List Bool → List Bool → Prop} :
    Alternation true (List.replicate (2 * w) 1 ++ (List.replicate (2 * w) 1 ++ ns))
      (fun z => F (GeneralizedGeography.moverBits w true z)
        (GeneralizedGeography.moverBits w false (z.drop (2 * w))) (z.drop (4 * w))) ↔
    ∃ x : List Bool, x.length = w ∧ ∀ y : List Bool, y.length = w → Alternation true ns (F x y) := by
  have h1 : ∀ z : List Bool, F (GeneralizedGeography.moverBits w true z)
      (GeneralizedGeography.moverBits w false (z.drop (2 * w))) (z.drop (4 * w)) ↔
      (fun x r => F x (GeneralizedGeography.moverBits w false r) (r.drop (2 * w)))
        (GeneralizedGeography.moverBits w true z) (z.drop (2 * w)) := by
    intro z
    simp only [List.drop_drop]
    rw [show 2 * w + 2 * w = 4 * w by ring]
  refine (alternation_congr h1).trans
    ((GeneralizedGeography.alternation_moverBits_true
      (F := fun x r => F x (GeneralizedGeography.moverBits w false r) (r.drop (2 * w)))).trans ?_)
  refine exists_congr fun x => and_congr_right fun _ => ?_
  exact GeneralizedGeography.alternation_moverBits_false (F := F x)

theorem blocks4_succ (w r : ℕ) (z : List Bool) :
    blocks4 w (r + 1) z = z.take (4 * w) :: blocks4 w r (z.drop (4 * w)) := by
  simp only [blocks4, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    List.drop_zero]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
  congr 2
  ring

theorem blocks4_take (w R : ℕ) (z : List Bool) :
    blocks4 w R (z.take (4 * w * R)) = blocks4 w R z := by
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.drop_take, List.take_take]
  congr 1
  have : 4 * w * r + 4 * w ≤ 4 * w * R := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  omega

theorem step_eq (st : St) (z : List Bool) :
    step Q a st (z.take (4 * W Q a)) = step2 Q a st (GeneralizedGeography.moverBits (W Q a) true z)
      (GeneralizedGeography.moverBits (W Q a) false (z.drop (2 * W Q a))) := by
  unfold step
  congr 1
  · rw [← moverBits_take, List.take_take, show min (2 * W Q a) (4 * W Q a) = 2 * W Q a by omega,
      moverBits_take]
  · rw [← moverBits_take, List.drop_take, List.take_take,
      show min (2 * W Q a) (4 * W Q a - 2 * W Q a) = 2 * W Q a by omega, moverBits_take]

theorem pot_pos {st : St} (h : st.1 = none) : 1 ≤ pot Q a st := by
  simp [pot, h]

theorem step2_decided {st : St} (h : st.1.isSome) (x y : List Bool) : step2 Q a st x y = st := by
  simp [step2, h]

/-- **The game of `r` rounds** decides the state when its potential is at most `r`. -/
theorem rounds_iff (hwf : WellFormed Q a) : ∀ (r : ℕ) (st : St),
    (st.1 = none → InvU Q a st.2.1 st.2.2.1 st.2.2.2) → pot Q a st ≤ r →
    (Alternation true (List.replicate (4 * W Q a * r) 1)
      (fun z => ((blocks4 (W Q a) r z).foldl (step Q a) st).1.getD false = true) ↔ Win Q a st)
  | 0, st, hinv, hpot => by
    rcases h : st.1 with _ | b
    · have := pot_pos Q a h; omega
    · simp [blocks4, Win, h]
  | r + 1, st, hinv, hpot => by
    rw [show 4 * W Q a * (r + 1) = 2 * W Q a + (2 * W Q a + 4 * W Q a * r) by ring,
      List.replicate_add, List.replicate_add]
    have hpred : ∀ z : List Bool,
        (((blocks4 (W Q a) (r + 1) z).foldl (step Q a) st).1.getD false = true) ↔
        (fun x y rest => ((blocks4 (W Q a) r rest).foldl (step Q a) (step2 Q a st x y)).1.getD
          false = true) (GeneralizedGeography.moverBits (W Q a) true z)
          (GeneralizedGeography.moverBits (W Q a) false (z.drop (2 * W Q a)))
          (z.drop (4 * W Q a)) := by
      intro z
      rw [blocks4_succ, List.foldl_cons, step_eq]
    refine (alternation_congr hpred).trans ((alternation_round (F := fun x y rest =>
      ((blocks4 (W Q a) r rest).foldl (step Q a) (step2 Q a st x y)).1.getD false = true)).trans ?_)
    rcases hst : st.1 with _ | b
    · obtain ⟨o, L, B, P⟩ := st
      simp only at hst
      subst hst
      have hinv' := hinv rfl
      have key : ∀ x y, (Alternation true (List.replicate (4 * W Q a * r) 1) fun rest =>
          ((blocks4 (W Q a) r rest).foldl (step Q a)
            (step2 Q a (none, L, B, P) x y)).1.getD false = true) ↔
          Win Q a (step2 Q a (none, L, B, P) x y) := by
        intro x y
        apply rounds_iff hwf r
        · intro h
          exact (round_inv Q a L B P hinv' x y h).1
        · by_cases h : (step2 Q a (none, L, B, P) x y).1 = none
          · have := (round_inv Q a L B P hinv' x y h).2; omega
          · simp [pot, Option.ne_none_iff_isSome.1 h]
      simp only [key]
      exact round_iff Q a hwf L B P hinv'
    · have hd : st.1.isSome := by simp [hst]
      simp only [step2_decided Q a hd]
      have hpot0 : pot Q a st ≤ r := by simp [pot, hd]
      rw [rounds_iff hwf r st hinv hpot0]
      obtain ⟨x0, hx0⟩ := exists_W Q a
      exact ⟨fun ⟨x, _, h⟩ => h x0 hx0, fun h => ⟨x0, hx0, fun _ _ => h⟩⟩

theorem inv_init (hwf : WellFormed Q a) :
    InvU Q a [⟨Q.answer, a.tuple⟩] (B0 a) [] := by
  refine ⟨fun f hf => ?_, by simp, List.nodup_nil, by simp [B0, bf], fun n hn => lt_of_mem_B0 a hn⟩
  simp only [List.mem_singleton] at hf
  subst hf
  exact ⟨⟨hwf.2.1, fun c hc => hwf.2.2.1 c hc⟩, by simp⟩

theorem pot_init : pot Q a (init Q a) ≤ Rnd Q a := by
  have h := card_baseFin Q a
  simp only [pot, init, Option.isSome_none, Bool.false_eq_true, if_false, List.length_nil,
    Nat.sub_zero, List.length_singleton, Rnd]
  nlinarith

theorem winP_init_iff (hwf : WellFormed Q a) :
    WinP Q a [⟨Q.answer, a.tuple⟩] (B0 a) [] ↔ InWhyMultNR Q a := by
  have hB0 : ∀ l : List Fact, B0 a = cnts a l ↔ ∀ p ∈ a.bag, l.count p.1 = p.2 := by
    intro l
    simp only [B0, cnts, bf, List.map_map]
    rw [List.map_inj_left]
    simp only [Function.comp_apply, mem_bagL]
    exact ⟨fun h p hp => (h p hp).symm, fun h p hp => (h p hp).symm⟩
  constructor
  · rintro ⟨ts, hts, hval, hbf, hcnt⟩
    obtain ⟨T, rfl, hT⟩ : ∃ T, ts = [T] ∧ T.label = ⟨Q.answer, a.tuple⟩ := by
      rcases ts with _ | ⟨T, _ | ⟨T', ts⟩⟩ <;> simp at hts
      exact ⟨T, rfl, hts⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hbf hcnt
    obtain ⟨hv, hav⟩ := hval T (by simp)
    have hc := (hB0 _).1 hcnt
    refine ⟨T, hv, hT, avoid_nil_iff.1 hav, fun f => ⟨fun hf => (mem_bf a).1 (hbf f hf), ?_⟩, hc⟩
    rintro ⟨k, hk⟩
    have := hc _ hk
    have hpos := (hwf.2.2.2.1 _ hk).2
    simp only at this hpos
    exact List.count_pos_iff.1 (by omega)
  · rintro ⟨T, hv, hT, hnr, hbag1, hbag2⟩
    refine ⟨[T], by simp [hT], by simp [hv, avoid_nil_iff.2 hnr], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact fun f hf => (mem_bf a).2 ((hbag1 f).1 hf)
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact (hB0 _).2 hbag2

/-- **The game decides the problem** on well-formed instances. -/
theorem game_correct (hwf : WellFormed Q a) :
    InWhyMultNR Q a ↔ Alternation true (List.replicate (4 * W Q a * Rnd Q a) 1)
      (fun z => ((blocks4 (W Q a) (Rnd Q a) z).foldl (step Q a) (init Q a)).1.getD false = true) := by
  rw [rounds_iff Q a hwf _ _ (fun _ => inv_init Q a hwf) (pot_init Q a)]
  exact (winP_init_iff Q a hwf).symm

end Mem
