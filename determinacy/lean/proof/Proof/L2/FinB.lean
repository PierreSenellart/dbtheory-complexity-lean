import Proof.L2.TreeB
import Proof.L2.GridB

/-!
# (B2): assembling the finite model for a halting rainworm

* the slime trail of a reachable word (forward invariant `TrailOK`);
* the α/β edges of the model `GM` are those of the trail of `u`;
* the model with its grids, restricted to a finite set of vertices.
-/

set_option linter.unusedSectionVars false

namespace L2

open Green Rainworm RSym RW Relation

/-- `γ` symbols and `γ`-states. -/
def isG : RSym → Bool
  | gamma0 | gamma1 | qG0 _ | qG1 _ => true
  | _ => false

/-- `α` and `β` symbols. -/
def isAB : RSym → Bool
  | alpha | beta0 | beta1 => true
  | _ => false

/-- Reachable words: `α`, the slime trail, then a part without `α, β` where `γ`'s can only
be first (with the parity continuing the trail); `η₁₁` only in the initial word. -/
def TrailOK (w : List RSym) : Prop :=
  (eta11 ∈ w → w = initial) ∧ ∃ n r, w = alpha :: trail n ++ r ∧ (∀ y ∈ r, isAB y = false) ∧
    (∀ y ∈ r.tail, isG y = false) ∧ (∀ g, r.head? = some g → isG g = true → par g = !n.bodd)

theorem trail_isAB (n : ℕ) : ∀ y ∈ trail n, isAB y = true := by
  induction n with
  | zero => simp [trail]
  | succ n ih =>
    intro y hy
    simp only [trail, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ih y hy
    · cases h : (!n.bodd) <;> simp [bet, isAB]

theorem lhs_head_noAB (i : Instr) : ∃ y t, i.lhs = y :: t ∧ isAB y = false := by
  cases i <;> exact ⟨_, _, rfl, rfl⟩

theorem trailOK_initial : TrailOK initial :=
  ⟨fun _ => rfl, 0, [eta11], rfl, by simp [isAB], by simp, by simp [isG]⟩

theorem locate {n : ℕ} {r w1 w2 : List RSym} {i : Instr}
    (h : w1 ++ i.lhs ++ w2 = alpha :: trail n ++ r) :
    ∃ c, w1 = alpha :: trail n ++ c ∧ r = c ++ i.lhs ++ w2 := by
  rw [List.append_assoc, show alpha :: trail n ++ r = (alpha :: trail n) ++ r from rfl] at h
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rcases a' with _ | ⟨y, a'⟩
    · exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    · exfalso
      obtain ⟨z, t, hz, hzab⟩ := lhs_head_noAB i
      rw [hz] at h2
      simp only [List.cons_append, List.cons.injEq] at h2
      have hy : y ∈ alpha :: trail n := by rw [h1]; simp
      simp only [List.mem_cons] at hy
      rw [h2.1] at hzab
      rcases hy with rfl | hy
      · simp [isAB] at hzab
      · have := trail_isAB n y hy; rw [hzab] at this; cases this
  · exact ⟨c', h1, by rw [h2]; simp⟩

theorem rhs_no_eta11 (i : Instr) : eta11 ∉ i.rhs := by cases i <;> simp [Instr.rhs]

/-- The invariant for the trail part, for an instruction not touching `γ`'s. -/
theorem plain_part {i : Instr} {n : ℕ} {c w2 : List RSym}
    (hlg : ∀ y ∈ i.lhs, isG y = false) (hrg : ∀ y ∈ i.rhs, isG y = false)
    (hrab : ∀ y ∈ i.rhs, isAB y = false) (hrne : i.rhs ≠ [])
    (hab : ∀ y ∈ c ++ i.lhs ++ w2, isAB y = false) (htl : ∀ y ∈ (c ++ i.lhs ++ w2).tail, isG y = false)
    (hhd : ∀ g, (c ++ i.lhs ++ w2).head? = some g → isG g = true → par g = !n.bodd) :
    (∀ y ∈ c ++ i.rhs ++ w2, isAB y = false) ∧ (∀ y ∈ (c ++ i.rhs ++ w2).tail, isG y = false) ∧
      (∀ g, (c ++ i.rhs ++ w2).head? = some g → isG g = true → par g = !n.bodd) := by
  obtain ⟨z, t, hz, -⟩ := lhs_head_noAB i
  obtain ⟨z', t', hz'⟩ := List.exists_cons_of_ne_nil hrne
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun g hg hgG => ?_⟩
  · simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hab y (by simp [hy])
    · exact hrab y hy
    · exact hab y (by simp [hy])
  · rcases c with _ | ⟨c0, c1⟩
    · rw [hz'] at hy; simp only [List.nil_append, List.cons_append, List.tail_cons,
        List.mem_append] at hy
      rcases hy with hy | hy
      · exact hrg y (by rw [hz']; simp [hy])
      · exact htl y (by rw [hz]; simp [hy])
    · simp only [List.cons_append, List.tail_cons, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact htl y (by simp [hy])
      · exact hrg y hy
      · exact htl y (by simp [hy])
  · rcases c with _ | ⟨c0, c1⟩
    · rw [hz'] at hg; simp only [List.nil_append, List.cons_append, List.head?_cons,
        Option.some.injEq] at hg
      subst hg
      rw [hrg _ (by rw [hz']; simp)] at hgG; cases hgG
    · exact hhd g (by simpa using hg) hgG

theorem trailOK_step {Δ : Instance} {w v : List RSym} (h : Step Δ w v) (hw : TrailOK w) :
    TrailOK v := by
  obtain ⟨i, -, w1, w2, rfl, rfl⟩ := h
  obtain ⟨heta, n, r, hwr, hab, htl, hhd⟩ := hw
  obtain ⟨c, rfl, rfl⟩ := locate hwr
  -- the `η₁₁` part, for instructions other than `♦₁`
  have heta' : i ≠ .d1 → eta11 ∈ alpha :: trail n ++ c ++ i.rhs ++ w2 →
      alpha :: trail n ++ c ++ i.rhs ++ w2 = initial := by
    intro hi hv
    exfalso
    have hw' : eta11 ∈ alpha :: trail n ++ c ++ i.lhs ++ w2 := by
      simp only [List.mem_append] at hv ⊢
      rcases hv with ((hv | hv) | hv) | hv
      · exact Or.inl (Or.inl (Or.inl hv))
      · exact Or.inl (Or.inl (Or.inr hv))
      · exact absurd hv (rhs_no_eta11 i)
      · exact Or.inr hv
    have e := heta hw'
    have hl := congrArg List.length e
    simp only [initial, List.length_append, List.length_cons, List.length_nil] at hl
    have hlp := List.length_pos_iff.2 (instr_lhs_ne i)
    have hn : n = 0 := by rw [trail_length] at hl; omega
    subst hn
    have hc : c = [] := List.eq_nil_of_length_eq_zero (by rw [trail_length] at hl; omega)
    have hw2 : w2 = [] := List.eq_nil_of_length_eq_zero (by rw [trail_length] at hl; omega)
    subst hc hw2
    simp only [trail, List.nil_append, List.append_nil, List.cons_append, initial,
      List.cons.injEq, true_and] at e
    exact hi (by cases i <;> simp_all [Instr.lhs])
  -- `γ`-instructions start the remainder
  have hc0 : ∀ y t, i.lhs = y :: t → isG y = true → c = [] := by
    intro y t hy hyG
    rcases c with _ | ⟨c0, c1⟩
    · rfl
    · exfalso
      have := htl y (by rw [hy]; simp)
      rw [hyG] at this; cases this
  cases i
  case d1 =>
    have e := heta (by simp [Instr.lhs])
    have hl := congrArg List.length e
    simp only [initial, List.length_append, List.length_cons, List.length_nil, Instr.lhs,
      trail_length] at hl
    have hn : n = 0 := by omega
    subst hn
    have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hw2 : w2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc hw2
    refine ⟨fun h => by simp [Instr.rhs, trail] at h, 0, [gamma1, eta0], by simp [Instr.rhs, trail],
      by simp [isAB], by simp [isG], by simp [isG, par]⟩
  case d5 q q' =>
    have hc := hc0 _ _ rfl rfl
    subst hc
    have hp := hhd gamma1 (by simp [Instr.lhs]) rfl
    simp only [par] at hp
    have hb : n.bodd = false := by cases h : n.bodd <;> simp [h] at hp ⊢
    refine ⟨heta' (by simp), n + 1, qG0 q' :: w2, ?_, ?_, ?_, ?_⟩
    · simp [trail, hb, bet, Instr.rhs]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · exact hab y (by simp [Instr.lhs, hy])
    · intro y hy
      exact htl y (show y ∈ qL0 q :: w2 from List.mem_cons_of_mem _ (by simpa using hy))
    · intro g hg _
      simp at hg; subst hg; simp [par, hb]
  case d5' q q' =>
    have hc := hc0 _ _ rfl rfl
    subst hc
    have hp := hhd gamma0 (by simp [Instr.lhs]) rfl
    simp only [par] at hp
    have hb : n.bodd = true := by cases h : n.bodd <;> simp [h] at hp ⊢
    refine ⟨heta' (by simp), n + 1, qG1 q' :: w2, ?_, ?_, ?_, ?_⟩
    · simp [trail, hb, bet, Instr.rhs]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · exact hab y (by simp [Instr.lhs, hy])
    · intro y hy
      exact htl y (show y ∈ qL1 q :: w2 from List.mem_cons_of_mem _ (by simpa using hy))
    · intro g hg _
      simp at hg; subst hg; simp [par, hb]
  case d6 q q' b =>
    have hc := hc0 _ _ rfl rfl
    subst hc
    have hp := hhd (qG1 q) (by simp [Instr.lhs]) rfl
    refine ⟨heta' (by simp), n, gamma1 :: qR0 q' :: w2, by simp [Instr.rhs], ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · rfl
      · rfl
      · exact hab y (by simp [Instr.lhs, hy])
    · intro y hy
      simp only [List.tail_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · exact htl y (by simp [Instr.lhs, hy])
    · intro g hg _
      simp at hg; subst hg; simpa [par] using hp
  case d6' q q' b =>
    have hc := hc0 _ _ rfl rfl
    subst hc
    have hp := hhd (qG0 q) (by simp [Instr.lhs]) rfl
    refine ⟨heta' (by simp), n, gamma0 :: qR1 q' :: w2, by simp [Instr.rhs], ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · rfl
      · rfl
      · exact hab y (by simp [Instr.lhs, hy])
    · intro y hy
      simp only [List.tail_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · exact htl y (by simp [Instr.lhs, hy])
    · intro g hg _
      simp at hg; subst hg; simpa [par] using hp
  all_goals
    refine ⟨heta' (by simp), n, _, by simp, plain_part (by simp [Instr.lhs, isG])
      (by simp [Instr.rhs, isG]) (by simp [Instr.rhs, isAB]) (by simp [Instr.rhs]) hab htl hhd⟩

theorem trailOK_reach {Δ : Instance} {w : List RSym} (h : Reach Δ initial w) : TrailOK w := by
  induction h with
  | refl => exact trailOK_initial
  | tail _ hs ih => exact trailOK_step hs ih

theorem lhs_noAB (i : Instr) : ∀ y ∈ i.lhs, isAB y = false := by
  cases i <;> simp [Instr.lhs, isAB]

theorem get_left {α : Type} {A L L' B : List α} {q : ℕ} (hq : q < A.length) :
    (A ++ L ++ B)[q]? = (A ++ L' ++ B)[q]? := by
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hq,
    List.getElem?_append_left hq]

theorem get_right {α : Type} {A L L' B : List α} {q : ℕ} (hl : L.length = L'.length)
    (hq : A.length + L.length ≤ q) : (A ++ L ++ B)[q]? = (A ++ L' ++ B)[q]? := by
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [hl]

section AB

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

/-- `α`/`β` letters of the words of `C` are those of `u`, with the same vertices. -/
theorem ab_edge : ∀ n (w : List RSym), C Δ u w → dist Δ u w = n → ∀ q (hq : q < w.length),
    isAB w[q] = true → u[q]? = w[q]? ∧ pv Δ u w q = pv Δ u u q ∧
      pv Δ u w (q + 1) = pv Δ u u (q + 1) := by
  intro n
  induction n with
  | zero =>
    intro w hw hd q _ _
    obtain rfl := dist_zero H hw hd
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro w hw hdn q hq hab
    have hne : w ≠ u := by rintro rfl; simp [dist_eq H hw (n := 0) rfl] at hdn
    have hd' : dist Δ u (succ Δ w) = n := by rw [dist_succ H hw hne] at hdn; omega
    obtain ⟨-, e1, e2⟩ := sdat_spec H hw hne
    obtain ⟨l1, l2⟩ := sdat_len H hw hne
    set k := (sdat Δ w).2.1.length with hk
    have hsl := succ_len_ge H hw hne
    -- the position is outside the rewritten window
    have hout : q < k ∨ k + (sdat Δ w).1.lhs.length ≤ q := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      have hmem : w[q] ∈ (sdat Δ w).1.lhs := by
        have : w[q] = ((sdat Δ w).2.1 ++ (sdat Δ w).1.lhs ++ (sdat Δ w).2.2)[q]'(by
          rw [← e1]; exact hq) := by congr 1
        rw [this, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        exact List.getElem_mem _
      rw [lhs_noAB _ _ hmem] at hab; cases hab
    rcases hout with hq1 | hq1
    · have hs : (succ Δ w)[q]? = w[q]? := by
        have h := get_left (A := (sdat Δ w).2.1) (L := (sdat Δ w).1.rhs) (L' := (sdat Δ w).1.lhs)
          (B := (sdat Δ w).2.2) (q := q) (by omega)
        rw [← e2, ← e1] at h; exact h
      have hq' : q < (succ Δ w).length := by omega
      have hab' : isAB (succ Δ w)[q] = true := by
        have := hs; rw [List.getElem?_eq_getElem hq', List.getElem?_eq_getElem hq] at this
        rw [Option.some_injective _ this]; exact hab
      obtain ⟨a1, a2, a3⟩ := ih (succ Δ w) (C_succ H hw hne) hd' q hq' hab'
      refine ⟨a1.trans hs, (pv_lo H hw hne (by omega)).trans a2,
        (pv_lo H hw hne (by omega)).trans a3⟩
    · cases h2 : two (sdat Δ w).1
      · obtain ⟨-, hl⟩ := pv_one H hw hne h2
        obtain ⟨x, hx, -, -⟩ := one_len h2
        rw [hx] at hq1; simp at hq1; omega
      · have t1 := (two_len h2).1
        have t2 := (two_len h2).2
        have hs : (succ Δ w)[q]? = w[q]? := by
          have h := get_right (A := (sdat Δ w).2.1) (L := (sdat Δ w).1.rhs)
            (L' := (sdat Δ w).1.lhs) (B := (sdat Δ w).2.2) (q := q) (by rw [t1, t2]) (by omega)
          rw [← e2, ← e1] at h; exact h
        have hq' : q < (succ Δ w).length := by omega
        have hab' : isAB (succ Δ w)[q] = true := by
          have := hs; rw [List.getElem?_eq_getElem hq', List.getElem?_eq_getElem hq] at this
          rw [Option.some_injective _ this]; exact hab
        obtain ⟨a1, a2, a3⟩ := ih (succ Δ w) (C_succ H hw hne) hd' q hq' hab'
        refine ⟨a1.trans hs, (pv_hi H hw hne h2 (by omega) (by omega)).trans a2,
          (pv_hi H hw hne h2 (by omega) (by omega)).trans a3⟩

omit H in
theorem prefix_blab {n : ℕ} (r : List RSym) {q : ℕ} (hq : q ≤ n) :
    (alpha :: trail n ++ r)[q]? = some (blab q) := by
  rcases q with _ | j
  · rfl
  · have e : alpha :: trail n ++ r = alpha :: (trail n ++ r) := rfl
    rw [e, List.getElem?_cons_succ, List.getElem?_append_left (by rw [trail_length]; omega),
      trail_get _ _ (by omega)]
    simp only [blab]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [if_pos h]
      have : j.bodd = false := by
        have := Nat.mod_two_of_bodd j; cases hb : j.bodd <;> simp_all
      simp [this, bet]
    · rw [if_neg (by omega)]
      have : j.bodd = true := by
        have := Nat.mod_two_of_bodd j; cases hb : j.bodd <;> simp_all
      simp [this, bet]

omit H in
theorem isAB_blab (q : ℕ) : isAB (blab q) = true := by
  rcases blab_cases q with h | h | h <;> rw [h] <;> rfl

omit H in
theorem not_state_ab {y : RSym} (h : isAB y = true) : isState y = false := by
  cases y <;> simp_all [isAB, isState]

/-- The base graph `GM` satisfies the hypotheses of the grid construction. -/
theorem base_GM {n : ℕ} {r : List RSym} (hu : u = alpha :: trail n ++ r)
    (hr : ∀ y ∈ r, isAB y = false) : Base (p := pv Δ u u) (L := n + 1) (GM Δ u) := by
  have hCu : C Δ u u := ReflTransGen.refl
  have hlen : n + 1 < u.length := by
    obtain ⟨A, st, B, hAB, -, hst, -⟩ := (C_wInv H hCu).one
    have hmem : st ∈ u := by rw [hAB]; simp
    rw [hu] at hmem
    have hr0 : r ≠ [] := by
      rintro rfl
      simp only [List.append_nil, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp [isState] at hst
      · rw [not_state_ab (trail_isAB n st hmem)] at hst; cases hst
    have := List.length_pos_iff.2 hr0
    rw [hu]; simp [trail_length]; omega
  refine ⟨fun k k' hk hk' he => ?_, fun x hx s v => ?_, fun g s v h => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> rcases Nat.eq_zero_or_pos k' with rfl | hk0'
    · rfl
    · exfalso; rw [pv_zero H] at he
      exact (pv_inner_ne H hCu hk0' (by omega)).1 he.symm
    · exfalso; rw [pv_zero H] at he
      exact (pv_inner_ne H hCu hk0 (by omega)).1 he
    · exact pv_pos H hCu hCu hk0 (by omega) hk0' (by omega) he
  · have hxab : isAB x = true := by rcases hx with rfl | rfl | rfl <;> rfl
    constructor
    · rintro ⟨x', hx', s', v', ⟨w, hw, q, hq, hwq, hs', hv'⟩, he⟩
      obtain rfl := rlab_inj hx'
      have hwq' := (List.getElem?_eq_some_iff.1 hwq).2
      obtain ⟨a1, a2, a3⟩ := ab_edge H _ w hw rfl q hq (by rw [hwq']; exact hxab)
      rw [List.getElem?_eq_getElem hq, hwq'] at a1
      have hqn : q ≤ n := by
        by_contra hc
        rw [hu, List.getElem?_append_right (by simp [trail_length]; omega)] at a1
        have := hr _ (List.mem_of_getElem? a1)
        rw [hxab] at this; cases this
      have hb : blab q = x := by
        rw [hu, prefix_blab r hqn] at a1; exact Option.some_injective _ a1
      exact ⟨q, by omega, hb, by rw [he, ← hs', ← hv', a2, a3]⟩
    · rintro ⟨k, hk, hb, he⟩
      refine ⟨x, rfl, pv Δ u u k, pv Δ u u (k + 1), ⟨u, hCu, k, by omega, ?_, rfl, rfl⟩, he⟩
      rw [hu, prefix_blab r (by omega), hb]
  · obtain ⟨x, hx, -⟩ := h
    exact glab_ne_rlab g x hx

end AB

/-! ## Generic: transfer to the graph with grids, and restriction -/

section Generic

variable {X : Type} {p : ℕ → X} {L : ℕ} {G0 : GG X}

/-- Labels that are not grid labels. -/
def NonGrid (l : Option ℕ) : Prop := l = none ∨ ∃ x, l = some (rlab x)

theorem G1_nonGrid {l : Option ℕ} (hl : NonGrid l) {s v : GY X} :
    G1 p L G0 l s v ↔ ∃ s0 v0, s = .inl s0 ∧ v = .inl v0 ∧ G0 l s0 v0 := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact h
    all_goals
      exfalso
      have hl' := h.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      rcases hl with rfl | ⟨x, rfl⟩
      · cases hl'
      · exact glab_ne_rlab _ x (Option.some_injective _ hl').symm
  · intro h; exact Or.inl h

theorem ed_inl {Y : Type} (amp : Bool) (w u : X) :
    (ed amp (Sum.inl w : X ⊕ Y) (Sum.inl u)) = (.inl (ed amp w u).1, .inl (ed amp w u).2) := by
  cases amp <;> rfl

theorem ed_of_inl {Y : Type} {amp : Bool} {w u : X ⊕ Y} {s0 v0 : X}
    (h1 : (ed amp w u).1 = .inl s0) (h2 : (ed amp w u).2 = .inl v0) :
    ∃ w0 u0, w = .inl w0 ∧ u = .inl u0 ∧ ed amp w0 u0 = (s0, v0) := by
  cases amp <;> simp only [ed, Bool.false_eq_true, if_false, if_true] at h1 h2
  · exact ⟨s0, v0, h1, h2, rfl⟩
  · exact ⟨v0, s0, h2, h1, rfl⟩

theorem G1_transfer {r : GRule} (hl : NonGrid r.l1 ∧ NonGrid r.l2 ∧ NonGrid r.l3 ∧ NonGrid r.l4)
    (hs : r.Sat G0) : r.Sat (G1 p L G0) := by
  have key : ∀ (l : Option ℕ), NonGrid l → ∀ w u : GY X,
      G1 p L G0 l (ed r.amp w u).1 (ed r.amp w u).2 →
        ∃ w0 u0, w = .inl w0 ∧ u = .inl u0 ∧ G0 l (ed r.amp w0 u0).1 (ed r.amp w0 u0).2 := by
    intro l hl w u h
    obtain ⟨s0, v0, h1, h2, hg⟩ := (G1_nonGrid hl).1 h
    obtain ⟨w0, u0, rfl, rfl, he⟩ := ed_of_inl h1 h2
    exact ⟨w0, u0, rfl, rfl, by rw [he]; exact hg⟩
  have back : ∀ (l : Option ℕ), NonGrid l → ∀ w0 u0 : X,
      G0 l (ed r.amp w0 u0).1 (ed r.amp w0 u0).2 →
        G1 p L G0 l (ed r.amp (.inl w0) (.inl u0)).1 (ed r.amp (.inl w0) (.inl u0)).2 := by
    intro l hl w0 u0 h
    rw [ed_inl]; exact (G1_nonGrid hl).2 ⟨_, _, rfl, rfl, h⟩
  intro u u'
  constructor
  · rintro ⟨w, h1, h2⟩
    obtain ⟨w0, u0, rfl, rfl, g1⟩ := key _ hl.1 w u h1
    obtain ⟨w0', u0', hw', rfl, g2⟩ := key _ hl.2.1 _ u' h2
    obtain rfl := Sum.inl_injective hw'
    obtain ⟨w1, k1, k2⟩ := (hs u0 u0').1 ⟨w0, g1, g2⟩
    exact ⟨.inl w1, back _ hl.2.2.1 _ _ k1, back _ hl.2.2.2 _ _ k2⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨w0, u0, rfl, rfl, g1⟩ := key _ hl.2.2.1 w u h1
    obtain ⟨w0', u0', hw', rfl, g2⟩ := key _ hl.2.2.2 _ u' h2
    obtain rfl := Sum.inl_injective hw'
    obtain ⟨w1, k1, k2⟩ := (hs u0 u0').2 ⟨w0, g1, g2⟩
    exact ⟨.inl w1, back _ hl.1 _ _ k1, back _ hl.2.1 _ _ k2⟩

/-- Restriction of a green graph to a set of vertices. -/
def restr {Y : Type} (G : GG Y) (S : Set Y) : GG S := fun l a b => G l a.1 b.1

theorem ed_val {Y : Type} {S : Set Y} (amp : Bool) (w u : S) :
    ((ed amp w u).1 : Y) = (ed amp w.1 u.1).1 ∧ ((ed amp w u).2 : Y) = (ed amp w.1 u.1).2 := by
  cases amp <;> exact ⟨rfl, rfl⟩

theorem restr_sat {Y : Type} {G : GG Y} {S : Set Y} (hS : ∀ l s v, G l s v → s ∈ S ∧ v ∈ S)
    {r : GRule} (h : r.Sat G) : r.Sat (restr G S) := by
  have mem : ∀ l (w : Y) (u : S), G l (ed r.amp w u.1).1 (ed r.amp w u.1).2 → w ∈ S := by
    intro l w u hg
    have := hS _ _ _ hg
    cases hamp : r.amp <;> simp only [ed, hamp, Bool.false_eq_true, if_false, if_true] at this
    · exact this.1
    · exact this.2
  have lift : ∀ l (w u : S), restr G S l (ed r.amp w u).1 (ed r.amp w u).2 ↔
      G l (ed r.amp w.1 u.1).1 (ed r.amp w.1 u.1).2 := by
    intro l w u
    simp only [restr, (ed_val r.amp w u).1, (ed_val r.amp w u).2]
  intro u u'
  simp only [lift]
  constructor
  · rintro ⟨w, h1, h2⟩
    obtain ⟨w', k1, k2⟩ := (h u.1 u'.1).1 ⟨w.1, h1, h2⟩
    exact ⟨⟨w', mem _ _ u k1⟩, k1, k2⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨w', k1, k2⟩ := (h u.1 u'.1).2 ⟨w.1, h1, h2⟩
    exact ⟨⟨w', mem _ _ u k1⟩, k1, k2⟩

end Generic

/-! ## Finiteness -/

theorem instr_len_le (i : Instr) : i.lhs.length ≤ i.rhs.length := by
  cases i <;> simp [Instr.lhs, Instr.rhs]

theorem exists_list_sub {A : Set RSym} : ∀ w : List RSym, (∀ y ∈ w, y ∈ A) →
    ∃ l : List A, l.map Subtype.val = w
  | [], _ => ⟨[], rfl⟩
  | y :: w, h => by
    obtain ⟨l, hl⟩ := exists_list_sub w (fun z hz => h z (by simp [hz]))
    exact ⟨⟨y, h y (by simp)⟩ :: l, by simp [hl]⟩

section Fin

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

theorem C_bound {w : List RSym} (hw : C Δ u w) :
    w.length ≤ u.length ∧ ∀ y ∈ w, y ∈ u ∨ ∃ i ∈ Δ, y ∈ i.lhs := by
  induction hw using ReflTransGen.head_induction_on with
  | refl => exact ⟨le_rfl, fun y hy => Or.inl hy⟩
  | head hs _ ih =>
    obtain ⟨i, hi, w1, w2, rfl, rfl⟩ := hs
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, fun y hy => ?_⟩
    · have := instr_len_le i
      simp only [List.length_append] at ih1 ⊢; omega
    · simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact ih2 y (by simp [hy])
      · exact Or.inr ⟨i, hi, hy⟩
      · exact ih2 y (by simp [hy])

theorem C_finite : {w | C Δ u w}.Finite := by
  classical
  let A : Finset RSym := u.toFinset ∪ Δ.biUnion (fun i => i.lhs.toFinset)
  have hfin : {l : List (A : Set RSym) | l.length ≤ u.length}.Finite :=
    List.finite_length_le _ _
  refine (hfin.image (List.map Subtype.val)).subset ?_
  intro w hw
  obtain ⟨h1, h2⟩ := C_bound H hw
  have hA : ∀ y ∈ w, y ∈ (A : Set RSym) := by
    intro y hy
    rcases h2 y hy with h | ⟨i, hi, h⟩
    · simp [A, h]
    · simp only [A, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Finset.mem_coe,
        List.mem_toFinset, Set.mem_iUnion]
      exact Or.inr ⟨i, hi, h⟩
  obtain ⟨l, hl⟩ := exists_list_sub w hA
  exact ⟨l, by simpa [← hl] using h1, hl⟩

end Fin

end L2
