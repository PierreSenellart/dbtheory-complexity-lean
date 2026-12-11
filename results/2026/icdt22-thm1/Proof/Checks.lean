import Proof.Format

/-!
# The clause and link automata
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity

open Classical

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A]

/-- The clause `c` is satisfied by `ν`. -/
def SatC (c : A) (ν : A → Bool) : Prop :=
  ∃ x, (RelMap tsPosIn ![c, x] ∧ ν x = true) ∨ (RelMap tsNegIn ![c, x] ∧ ν x = false)

theorem sat_iff (g : Fin 3) (ν : A → Bool) :
    Sat g ν ↔ ∀ c, RelMap (grp g) ![c] → SatC c ν := by
  unfold Sat ClausesHold SatC toPred
  simp

theorem enum_dropLast {xs : List A} (hE : Enum xs) [Nonempty A] :
    ∃ M, IsMaxA M ∧ xs = xs.dropLast ++ [M] ∧ ∀ y ∈ xs.dropLast, ¬ IsMaxA y := by
  have hne := hE.ne_nil
  refine ⟨xs.getLast hne, ?_, (List.dropLast_append_getLast hne).symm, ?_⟩
  · exact hE.last_max (List.dropLast_append_getLast hne).symm
  · intro y hy
    have hs := hE.sorted
    rw [← List.dropLast_append_getLast hne, List.pairwise_append] at hs
    exact not_max_of_lt (hs.2.2 y hy _ List.mem_cons_self)

/-! ### Clause automata -/

/-- The state of a clause automaton inside a block. -/
def cst (g : Fin 3) : Bool → St
  | true => .cY g
  | false => .cN g

theorem δ_cst (g : Fin 3) (cur : Bool) (k : Fin 3) (b : Bool) (c : Cd) :
    δ (cst g cur) (.sym k b) c = some (clStep g cur k b c, .same) := by
  cases cur <;> rfl

theorem clStep_nomax {g : Fin 3} {c : Cd} (h : c.aMax = false) (cur b : Bool) :
    clStep g cur g b c = cst g (cur || (c.pos && b || c.neg && !b)) := by
  unfold clStep
  rw [if_pos rfl, h]
  cases hh : (cur || (c.pos && b || c.neg && !b)) <;> simp [cst, Bool.or_assoc, hh]

theorem clStep_max {g : Fin 3} {c : Cd} (h : c.aMax = true) (cur b : Bool) :
    clStep g cur g b c = if (cur || (c.pos && b || c.neg && !b)) = true then .cN g else .cAcc g := by
  unfold clStep
  rw [if_pos rfl, h]
  simp [Bool.or_assoc]

theorem run_cl_other (g k : Fin 3) (hk : k ≠ g) (ν : A → Bool) (c : A) :
    ∀ (l : List A) (cur : Bool), l ≠ [] →
      runL (cst g cur, c) (l.map (letter k ν)) = some (.cN g, c)
  | [], _, h => absurd rfl h
  | y :: l, cur, _ => by
      rw [List.map_cons, runL_cons]
      have : δ (cst g cur) (letter k ν y).1 (cd c (letter k ν y).2) = some (.cN g, .same) := by
        simp only [letter]
        rw [δ_cst]
        simp [clStep, hk]
      rw [stepL_eq this]
      simp only [Option.bind_some, selC]
      cases l with
      | nil => rfl
      | cons y' l' => exact run_cl_other g k hk ν c (y' :: l') false (by simp)

/-- A literal of `c` made true. -/
def litB (c y : A) (b : Bool) : Bool := ((cd c y).pos && b) || ((cd c y).neg && !b)

theorem run_cl_same (g : Fin 3) (ν : A → Bool) (c : A) :
    ∀ (l : List A) (cur : Bool), (∀ y ∈ l, ¬ IsMaxA y) →
      runL (cst g cur, c) (l.map (letter g ν)) =
        some (cst g (cur || decide (∃ y ∈ l, litB c y (ν y) = true)), c)
  | [], cur, _ => by simp
  | y :: l, cur, h => by
      rw [List.map_cons, runL_cons]
      have hy : (cd c y).aMax = false := by
        cases hh : (cd c y).aMax
        · rfl
        · exact absurd ((cd_aMax _ _).1 hh) (h y List.mem_cons_self)
      have : δ (cst g cur) (letter g ν y).1 (cd c (letter g ν y).2) =
          some (cst g (cur || litB c y (ν y)), .same) := by
        simp only [letter]
        rw [δ_cst, clStep_nomax hy]
        rfl
      rw [stepL_eq this]
      simp only [Option.bind_some, selC]
      rw [run_cl_same g ν c l _ (fun y' hy' => h y' (List.mem_cons_of_mem _ hy'))]
      congr 2
      cases cur <;> simp [Bool.or_assoc]

theorem run_cl_acc (g : Fin 3) (c : A) : ∀ u : List (LTag × A), (∀ a ∈ u, IsSymT a.1) →
    runL (.cAcc g, c) u = some (.cAcc g, c)
  | [], _ => rfl
  | a :: u, h => by
      obtain ⟨ℓ, y⟩ := a
      have ha := h _ List.mem_cons_self
      cases ℓ with
      | start => exact absurd rfl ha.1
      | stop => exact absurd rfl ha.2
      | sym k b =>
          rw [runL_cons, stepL_eq (σ' := .cAcc g) (sel := .same) rfl]
          exact run_cl_acc g c u fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem syms_W (xs : List A) (bl : List (Blk A)) : ∀ a ∈ W xs bl, IsSymT a.1 := by
  intro a ha
  simp only [W, enc, List.mem_flatMap, List.mem_map, letter] at ha
  obtain ⟨p, -, y, -, rfl⟩ := ha
  exact ⟨by simp, by simp⟩

section C

variable {xs : List A} (hE : Enum xs) [Nonempty A]
include hE

theorem run_cl_block (g k : Fin 3) (ν : A → Bool) (c : A) :
    runL (.cN g, c) (enc xs k ν) =
      some (if k = g ∧ ¬ SatC c ν then .cAcc g else .cN g, c) := by
  by_cases hk : k = g
  · subst hk
    obtain ⟨M, hM, hxs, hd⟩ := enum_dropLast hE
    rw [enc, hxs, List.map_append, runL_append]
    have h0 : (St.cN k) = cst k false := rfl
    rw [h0, run_cl_same k ν c _ false hd]
    simp only [Bool.false_or, Option.bind_some, List.map_cons, List.map_nil, runL_cons, runL_nil]
    have hMa : (cd c M).aMax = true := (cd_aMax _ _).2 hM
    have hsat : (decide (∃ y ∈ xs.dropLast, litB c y (ν y) = true) || litB c M (ν M)) = true ↔
        SatC c ν := by
      simp only [Bool.or_eq_true, decide_eq_true_iff, SatC]
      constructor
      · rintro (⟨y, -, hy⟩ | hy)
        · refine ⟨y, ?_⟩
          simp only [litB, Bool.or_eq_true, Bool.and_eq_true, cd_pos, cd_neg, Bool.not_eq_true']
            at hy
          exact hy
        · refine ⟨M, ?_⟩
          simp only [litB, Bool.or_eq_true, Bool.and_eq_true, cd_pos, cd_neg, Bool.not_eq_true']
            at hy
          exact hy
      · rintro ⟨y, hy⟩
        have hyx := hE.complete y
        rw [hxs] at hyx
        have hl : litB c y (ν y) = true := by
          simp only [litB, Bool.or_eq_true, Bool.and_eq_true, cd_pos, cd_neg, Bool.not_eq_true']
          exact hy
        rcases List.mem_append.1 hyx with hy' | hy'
        · exact Or.inl ⟨y, hy', hl⟩
        · rw [List.mem_singleton.1 hy'] at hl; exact Or.inr hl
    have : δ (cst k (decide (∃ y ∈ xs.dropLast, litB c y (ν y) = true))) (letter k ν M).1
        (cd c (letter k ν M).2) =
        some (if k = k ∧ ¬ SatC c ν then .cAcc k else .cN k, .same) := by
      simp only [letter]
      rw [δ_cst, clStep_max hMa]
      rw [show ((cd c M).pos && ν M || (cd c M).neg && !ν M) = litB c M (ν M) from rfl]
      by_cases hS : SatC c ν
      · rw [if_pos (hsat.2 hS), if_neg (by simp [hS])]
      · rw [if_neg (fun h => hS (hsat.1 h)), if_pos (by simp [hS])]
    rw [stepL_eq this]
    simp [selC, cst]
  · have h0 : (St.cN g) = cst g false := rfl
    rw [h0, enc, run_cl_other g k hk ν c xs false hE.ne_nil]
    simp [hk, cst]

theorem run_cl_W (g : Fin 3) (c : A) : ∀ bl : List (Blk A),
    runL (.cN g, c) (W xs bl) =
      some (if ∃ p ∈ bl, p.1 = g ∧ ¬ SatC c p.2 then .cAcc g else .cN g, c)
  | [] => by simp
  | p :: bl => by
      rw [W_cons, runL_append, run_cl_block hE g p.1 p.2 c]
      simp only [Option.bind_some]
      by_cases hp : p.1 = g ∧ ¬ SatC c p.2
      · rw [if_pos hp, run_cl_acc g c _ (syms_W xs bl), if_pos ⟨p, List.mem_cons_self, hp⟩]
      · rw [if_neg hp, run_cl_W g c bl]
        congr 3
        apply propext
        constructor
        · rintro ⟨q, hq, hq'⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
        · rintro ⟨q, hq, hq'⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact absurd hq' hp
          · exact ⟨q, hq, hq'⟩

/-- **The clause automata.** -/
theorem accC_iff (g : Fin 3) (c s0 e0 : A) (bl : List (Blk A)) :
    AccL (.C g) c ((.start, s0) :: (W xs bl ++ [(.stop, e0)])) ↔
      ∃ p ∈ bl, p.1 = g ∧ ¬ SatC c p.2 := by
  unfold AccL
  rw [show (Fam.C g).init = .c0 g from rfl, runL_cons,
    stepL_eq (σ' := .cN g) (sel := .same) (by simp [δ])]
  simp only [Option.bind_some, selC]
  rw [runL_append, run_cl_W hE g c bl]
  simp only [Option.bind_some, runL_cons, runL_nil]
  split_ifs with h
  · rw [stepL_eq (σ' := .cFin g) (sel := .same) (by simp [δ])]
    simp [St.final, h]
  · rw [stepL_none (by simp [δ])]
    simp [h]

end C

/-! ### Link automata -/

/-- The value carried by a block into the next one, for the link automaton `(g, z)`. -/
def carry (g : Fin 3) (z : A) (p : Blk A) : Option Bool := if p.1 = g then some (p.2 z) else none

/-- A link violation for the automaton `(g, z)`, the previous block carrying `cr`. -/
def LV (g : Fin 3) (z : A) : Option Bool → List (Blk A) → Prop
  | _, [] => False
  | cr, p :: bl => (∃ v, cr = some v ∧ ∃ y, Link g z y ∧ p.2 y ≠ v) ∨ LV g z (carry g z p) bl

theorem lkCond_iff (g : Fin 3) (z y : A) : lkCond g (cd z y) ↔ Link g z y := by
  simp only [lkCond, Link, cd_eq, cd_sv, cd_nxt]

theorem run_lk_acc (g : Fin 3) (c : A) : ∀ u : List (LTag × A), (∀ a ∈ u, IsSymT a.1) →
    runL (.lAcc g, c) u = some (.lAcc g, c)
  | [], _ => rfl
  | a :: u, h => by
      obtain ⟨ℓ, y⟩ := a
      have ha := h _ List.mem_cons_self
      cases ℓ with
      | start => exact absurd rfl ha.1
      | stop => exact absurd rfl ha.2
      | sym k b =>
          rw [runL_cons, stepL_eq (σ' := .lAcc g) (sel := .same) rfl]
          exact run_lk_acc g c u fun a ha => h a (List.mem_cons_of_mem _ ha)

/-- The result of the link automaton on a list of letters without the greatest element. -/
def lkRes (g : Fin 3) (z : A) (k : Fin 3) (ν : A → Bool) (cr r : Option Bool) (l : List A) :
    St :=
  if ∃ v, cr = some v ∧ ∃ y ∈ l, Link g z y ∧ ν y ≠ v then .lAcc g
  else .lM g cr (if k = g ∧ z ∈ l then some (ν z) else r)

theorem run_lk_mid (g k : Fin 3) (ν : A → Bool) (z : A) :
    ∀ (l : List A) (cr r : Option Bool), (∀ y ∈ l, ¬ IsMaxA y) →
      runL (.lM g cr r, z) (l.map (letter k ν)) = some (lkRes g z k ν cr r l, z)
  | [], cr, r, _ => by simp [lkRes]
  | y :: l, cr, r, h => by
      rw [List.map_cons, runL_cons]
      have hy : (cd z y).aMax = false := by
        cases hh : (cd z y).aMax
        · rfl
        · exact absurd ((cd_aMax _ _).1 hh) (h y List.mem_cons_self)
      have hl : ∀ y' ∈ l, ¬ IsMaxA y' := fun y' hy' => h y' (List.mem_cons_of_mem _ hy')
      by_cases hv : ∃ v, cr = some v ∧ Link g z y ∧ ν y ≠ v
      · have : δ (.lM g cr r) (letter k ν y).1 (cd z (letter k ν y).2) = some (.lAcc g, .same) := by
          obtain ⟨v, rfl, hlk, hne⟩ := hv
          have := (lkCond_iff g z y).2 hlk
          simp [δ, letter, lkStep, this, hne.symm]
        rw [stepL_eq this]
        simp only [Option.bind_some, selC]
        rw [run_lk_acc g z _ (fun a ha => by
          simp only [List.mem_map, letter] at ha
          obtain ⟨_, _, rfl⟩ := ha
          exact ⟨by simp, by simp⟩)]
        obtain ⟨v, hcr, hlk, hne⟩ := hv
        simp only [lkRes]
        rw [if_pos ⟨v, hcr, y, List.mem_cons_self, hlk, hne⟩]
      · have : δ (.lM g cr r) (letter k ν y).1 (cd z (letter k ν y).2) =
            some (.lM g cr (if k = g ∧ y = z then some (ν y) else r), .same) := by
          have hnot : ¬ (lkCond g (cd z y) ∧ cr ≠ none ∧ cr ≠ some (ν y)) := by
            rintro ⟨h1, h2, h3⟩
            obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h2
            exact hv ⟨v, rfl, (lkCond_iff g z y).1 h1, fun h => h3 (by rw [h])⟩
          simp only [δ, letter, lkStep, hy, if_neg hnot, cd_eq]
          simp
        rw [stepL_eq this]
        simp only [Option.bind_some, selC]
        rw [run_lk_mid g k ν z l _ _ hl]
        simp only [lkRes]
        have hr : (if k = g ∧ z ∈ l then some (ν z) else
            (if k = g ∧ y = z then some (ν y) else r)) =
            (if k = g ∧ z ∈ y :: l then some (ν z) else r) := by
          by_cases hkg : k = g
          · by_cases hzl : z ∈ l
            · rw [if_pos ⟨hkg, hzl⟩, if_pos ⟨hkg, List.mem_cons_of_mem _ hzl⟩]
            · by_cases hyz : y = z
              · subst hyz
                rw [if_neg (fun h => hzl h.2), if_pos ⟨hkg, rfl⟩, if_pos ⟨hkg, List.mem_cons_self⟩]
              · rw [if_neg (fun h => hzl h.2), if_neg (fun h => hyz h.2), if_neg]
                rintro ⟨-, h⟩
                rcases List.mem_cons.1 h with h | h
                · exact hyz h.symm
                · exact hzl h
          · rw [if_neg (fun h => hkg h.1), if_neg (fun h => hkg h.1), if_neg (fun h => hkg h.1)]
        by_cases hv' : ∃ v, cr = some v ∧ ∃ y ∈ l, Link g z y ∧ ν y ≠ v
        · rw [if_pos hv', if_pos]
          obtain ⟨v, h1, y', hy', h2⟩ := hv'
          exact ⟨v, h1, y', List.mem_cons_of_mem _ hy', h2⟩
        · have hv'' : ¬ ∃ v, cr = some v ∧ ∃ y' ∈ y :: l, Link g z y' ∧ ν y' ≠ v := by
            rintro ⟨v, h1, y', hy', h2⟩
            rcases List.mem_cons.1 hy' with rfl | hy'
            · exact hv ⟨v, h1, h2⟩
            · exact hv' ⟨v, h1, y', hy', h2⟩
          rw [if_neg hv', hr, if_neg hv'']

section L

variable {xs : List A} (hE : Enum xs) [Nonempty A]
include hE

theorem run_lk_block (g k : Fin 3) (ν : A → Bool) (z : A) (cr : Option Bool) :
    runL (.lM g cr none, z) (enc xs k ν) =
      some (if ∃ v, cr = some v ∧ ∃ y, Link g z y ∧ ν y ≠ v then .lAcc g
        else .lM g (carry g z (k, ν)) none, z) := by
  obtain ⟨M, hM, hxs, hd⟩ := enum_dropLast hE
  rw [enc, hxs, List.map_append, runL_append, run_lk_mid g k ν z _ cr none hd]
  simp only [Option.bind_some, List.map_cons, List.map_nil, runL_cons, runL_nil]
  have hmem : ∀ y, y ∈ xs.dropLast ∨ y = M := by
    intro y
    have := hE.complete y
    rw [hxs] at this
    simpa using this
  simp only [lkRes]
  by_cases hv : ∃ v, cr = some v ∧ ∃ y ∈ xs.dropLast, Link g z y ∧ ν y ≠ v
  · rw [if_pos hv, stepL_eq (σ' := .lAcc g) (sel := .same) (by simp [δ, letter])]
    simp only [Option.bind_some, selC]
    rw [if_pos]
    obtain ⟨v, h1, y, -, h2⟩ := hv
    exact ⟨v, h1, y, h2⟩
  · rw [if_neg hv]
    have hMa : (cd z M).aMax = true := (cd_aMax _ _).2 hM
    by_cases hvM : ∃ v, cr = some v ∧ Link g z M ∧ ν M ≠ v
    · have : δ (.lM g cr (if k = g ∧ z ∈ xs.dropLast then some (ν z) else none))
          (letter k ν M).1 (cd z (letter k ν M).2) = some (.lAcc g, .same) := by
        obtain ⟨v, rfl, hlk, hne⟩ := hvM
        have := (lkCond_iff g z M).2 hlk
        simp [δ, letter, lkStep, this, hne.symm]
      rw [stepL_eq this]
      simp only [Option.bind_some, selC]
      rw [if_pos]
      obtain ⟨v, h1, h2, h3⟩ := hvM
      exact ⟨v, h1, M, h2, h3⟩
    · have hnot : ¬ (lkCond g (cd z M) ∧ cr ≠ none ∧ cr ≠ some (ν M)) := by
        rintro ⟨h1, h2, h3⟩
        obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h2
        exact hvM ⟨v, rfl, (lkCond_iff g z M).1 h1, fun h => h3 (by rw [h])⟩
      have : δ (.lM g cr (if k = g ∧ z ∈ xs.dropLast then some (ν z) else none))
          (letter k ν M).1 (cd z (letter k ν M).2) =
          some (.lM g (carry g z (k, ν)) none, .same) := by
        simp only [δ, letter, lkStep, hMa, if_neg hnot, cd_eq, carry]
        simp only [if_true, Option.some.injEq, Prod.mk.injEq, St.lM.injEq, and_true]
        by_cases hkg : k = g
        · rcases hmem z with hz | hz
          · simp only [hkg, hz, and_true, if_true, true_and]
            split_ifs with h
            · rw [h]
            · rfl
          · subst hz; simp [hkg]
        · simp [hkg]
      rw [stepL_eq this]
      simp only [Option.bind_some, selC]
      rw [if_neg]
      rintro ⟨v, h1, y, h2, h3⟩
      rcases hmem y with hy | rfl
      · exact hv ⟨v, h1, y, hy, h2, h3⟩
      · exact hvM ⟨v, h1, h2, h3⟩

theorem run_lk_W (g : Fin 3) (z : A) : ∀ (bl : List (Blk A)) (cr : Option Bool),
    ∃ s, runL (.lM g cr none, z) (W xs bl) = some (s, z) ∧
      (s = .lAcc g ↔ LV g z cr bl) ∧ (s = .lAcc g ∨ ∃ cr', s = .lM g cr' none)
  | [], cr => ⟨_, rfl, by simp [LV], Or.inr ⟨cr, rfl⟩⟩
  | p :: bl, cr => by
      rw [W_cons, runL_append, run_lk_block hE g p.1 p.2 z cr]
      simp only [Option.bind_some]
      by_cases hv : ∃ v, cr = some v ∧ ∃ y, Link g z y ∧ p.2 y ≠ v
      · rw [if_pos hv, run_lk_acc g z _ (syms_W xs bl)]
        exact ⟨_, rfl, by simp [LV, hv], Or.inl rfl⟩
      · rw [if_neg hv]
        obtain ⟨s, hs, hs1, hs2⟩ := run_lk_W g z bl (carry g z (p.1, p.2))
        exact ⟨s, hs, by simp [LV, hv, hs1], hs2⟩

/-- **The link automata.** -/
theorem accL_iff (g : Fin 3) (z s0 e0 : A) (bl : List (Blk A)) :
    AccL (.L g) z ((.start, s0) :: (W xs bl ++ [(.stop, e0)])) ↔ LV g z none bl := by
  unfold AccL
  rw [show (Fam.L g).init = .l0 g from rfl, runL_cons,
    stepL_eq (σ' := .lM g none none) (sel := .same) (by simp [δ])]
  simp only [Option.bind_some, selC]
  rw [runL_append]
  obtain ⟨s, hs, hs1, hs2⟩ := run_lk_W hE g z bl none
  rw [hs]
  simp only [Option.bind_some, runL_cons, runL_nil]
  by_cases hacc : s = .lAcc g
  · subst hacc
    rw [stepL_eq (σ' := .lFin g) (sel := .same) (by simp [δ])]
    simp [St.final, ← hs1]
  · have : δ s LTag.stop (cd z e0) = none := by
      rcases hs2 with h | ⟨cr', rfl⟩
      · exact absurd h hacc
      · rfl
    rw [stepL_none this]
    simp [← hs1, hacc]

end L

theorem not_LV_iff : ∀ (p : Blk A) (bl : List (Blk A)),
    (∀ g z, ¬ LV g z (carry g z p) bl) ↔ (p :: bl).IsChain LinkOK
  | p, [] => by simp [LV]
  | p, p' :: bl => by
      rw [List.isChain_cons_cons, ← not_LV_iff p' bl]
      simp only [LV, not_or, forall_and]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro h z x hl
        by_contra hne
        exact h p.1 z ⟨p.2 z, by simp [carry], x, hl, fun h' => hne h'.symm⟩
      · rintro h g z ⟨v, hv, x, hl, hne⟩
        simp only [carry] at hv
        split_ifs at hv with hg
        simp only [Option.some.injEq] at hv
        subst hv hg
        exact hne (h z x hl).symm

theorem not_LV_none_iff (bl : List (Blk A)) :
    (∀ g z, ¬ LV g z none bl) ↔ bl.IsChain LinkOK := by
  cases bl with
  | nil => simp [LV]
  | cons p bl =>
      rw [← not_LV_iff p bl]
      simp [LV]

end Thm1

end
