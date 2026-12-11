import Proof.Run

/-!
# The format automaton

Over an enumeration `xs` of the universe in increasing order, the words of blocks of kinds
`0 1* 2` are exactly the words on which the format automaton does not accept.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A]

/-- `xs` enumerates the universe in increasing order. -/
structure Enum (xs : List A) : Prop where
  sorted : xs.Pairwise (· < ·)
  complete : ∀ x, x ∈ xs

/-- The letter of variable `y` in a block of kind `k` with valuation `ν`. -/
def letter (k : Fin 3) (ν : A → Bool) (y : A) : LTag × A := (.sym k (ν y), y)

/-- The word of a block. -/
def enc (xs : List A) (k : Fin 3) (ν : A → Bool) : List (LTag × A) := xs.map (letter k ν)

/-- The word of a sequence of blocks. -/
def W (xs : List A) (bl : List (Blk A)) : List (LTag × A) := bl.flatMap fun p => enc xs p.1 p.2

@[simp] theorem W_nil (xs : List A) : W xs [] = [] := rfl

theorem W_cons (xs : List A) (p : Blk A) (bl : List (Blk A)) :
    W xs (p :: bl) = enc xs p.1 p.2 ++ W xs bl := rfl

theorem W_append (xs : List A) (bl bl' : List (Blk A)) :
    W xs (bl ++ bl') = W xs bl ++ W xs bl' := by
  simp [W, List.flatMap_append]

section Enum

variable {xs : List A} (hE : Enum xs)
include hE

theorem Enum.nodup : xs.Nodup := hE.sorted.imp fun h => ne_of_lt h

theorem Enum.succ_of_split {l1 l2 : List A} {a b : A} (h : xs = l1 ++ a :: b :: l2) :
    SuccA a b := by
  have hs := hE.sorted
  rw [h, List.pairwise_append] at hs
  obtain ⟨-, hs2, hs12⟩ := hs
  rw [List.pairwise_cons, List.pairwise_cons] at hs2
  refine ⟨hs2.1 b List.mem_cons_self, fun z hz => ?_⟩
  have hzm := hE.complete z
  rw [h] at hzm
  rcases List.mem_append.1 hzm with hz1 | hz2
  · exact absurd hz (not_lt.2 (le_of_lt (hs12 z hz1 a List.mem_cons_self)))
  · rcases List.mem_cons.1 hz2 with rfl | hz3
    · exact absurd hz (lt_irrefl _)
    · rcases List.mem_cons.1 hz3 with rfl | hz4
      · exact le_rfl
      · exact le_of_lt (hs2.2.1 z hz4)

theorem Enum.isChain_suffix : ∀ l : List A, l <:+ xs → l.IsChain SuccA
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: l, ⟨pre, hpre⟩ => by
      refine List.IsChain.cons_cons (hE.succ_of_split hpre.symm) ?_
      exact Enum.isChain_suffix (b :: l) ⟨pre ++ [a], by simp [← hpre]⟩

theorem Enum.isChain : xs.IsChain SuccA := hE.isChain_suffix xs (List.suffix_refl xs)

theorem Enum.head_min {m : A} {rest : List A} (h : xs = m :: rest) : IsMinA m := by
  intro y
  have hy := hE.complete y
  have hs := hE.sorted
  rw [h] at hy hs
  rcases List.mem_cons.1 hy with rfl | hy
  · exact le_rfl
  · exact le_of_lt ((List.pairwise_cons.1 hs).1 y hy)

theorem Enum.last_max {M : A} {l : List A} (h : xs = l ++ [M]) : IsMaxA M := by
  intro y
  have hy := hE.complete y
  have hs := hE.sorted
  rw [h] at hy hs
  rcases List.mem_append.1 hy with hy | hy
  · exact le_of_lt ((List.pairwise_append.1 hs).2.2 y hy M List.mem_cons_self)
  · rw [List.mem_singleton.1 hy]

theorem Enum.min_eq {m m' : A} (hm : IsMinA m) (hm' : IsMinA m') : m = m' :=
  le_antisymm (hm m') (hm' m)

theorem Enum.ne_nil [Nonempty A] : xs ≠ [] := by
  intro h
  have := hE.complete (Classical.arbitrary A)
  rw [h] at this
  simp at this

/-- A prefix of the enumeration whose last element is the greatest is the whole
enumeration. -/
theorem Enum.prefix_max {p : List A} {M : A} (hp : p <+: xs) (hl : p.getLast? = some M)
    (hM : IsMaxA M) : p = xs := by
  obtain ⟨rest, hrest⟩ := hp
  cases rest with
  | nil => simpa using hrest
  | cons r rest' =>
      exfalso
      have hs := hE.sorted
      rw [← hrest, List.pairwise_append] at hs
      have hMp : M ∈ p := List.mem_of_getLast? hl
      have := hs.2.2 M hMp r List.mem_cons_self
      exact absurd (hM r) (not_le.2 this)

end Enum

/-! ### Runs of the format automaton -/

theorem cd_sMax (s a : A) : (cd s a).sMax = true ↔ IsMaxA s := by simp [cd]
theorem cd_aMin (s a : A) : (cd s a).aMin = true ↔ IsMinA a := by simp [cd]
theorem cd_aMax (s a : A) : (cd s a).aMax = true ↔ IsMaxA a := by simp [cd]
theorem cd_succ (s a : A) : (cd s a).succ = true ↔ SuccA s a := by simp [cd]
theorem cd_eq (s a : A) : (cd s a).eq = true ↔ a = s := by simp [cd]
theorem cd_pos (s a : A) : (cd s a).pos = true ↔ RelMap tsPosIn ![s, a] := by simp [cd]
theorem cd_neg (s a : A) : (cd s a).neg = true ↔ RelMap tsNegIn ![s, a] := by simp [cd]
theorem cd_sv (s a : A) : (cd s a).sv = true ↔ RelMap tsStateVar ![a] := by simp [cd]
theorem cd_nxt (s a : A) : (cd s a).nxt = true ↔ RelMap tsNext ![a, s] := by simp [cd]

theorem not_max_of_lt {x y : A} (h : x < y) : ¬ IsMaxA x := fun hx => absurd (hx y) (not_le.2 h)

theorem run_chain (k : Fin 3) (ν : A → Bool) :
    ∀ (l : List A) (y0 : A), (y0 :: l).IsChain SuccA →
      runL (.fK k, y0) (l.map (letter k ν)) = some (.fK k, (y0 :: l).getLast (by simp))
  | [], y0, _ => rfl
  | y1 :: l, y0, h => by
      obtain ⟨h01, h1l⟩ := List.isChain_cons_cons.1 h
      have hok : FmtOK k k (cd y0 y1) := by
        left
        refine ⟨?_, rfl, (cd_succ _ _).2 h01⟩
        cases hh : (cd y0 y1).sMax
        · rfl
        · exact absurd ((cd_sMax _ _).1 hh) (not_max_of_lt h01.1)
      rw [List.map_cons, runL_cons]
      rw [stepL_eq (σ' := .fK k) (sel := .letter) (by simp [letter, δ, hok])]
      simp only [Option.bind_some, selC, letter]
      rw [run_chain k ν l y1 h1l]
      simp

section F

variable {xs : List A} (hE : Enum xs)
include hE

/-- From the end of a block (at the greatest element) of kind `k`, a block of an allowed kind
`k'` runs to the end of that block. -/
theorem run_block {k k' : Fin 3} (hk : Allowed k k') {M : A} (hM : IsMaxA M) (ν : A → Bool) :
    ∃ M', IsMaxA M' ∧ runL (.fK k, M) (enc xs k' ν) = some (.fK k', M') := by
  cases hxs : xs with
  | nil =>
      exfalso
      have := hE.complete M
      rw [hxs] at this; simp at this
  | cons m rest =>
      have hm := hE.head_min hxs
      have hok : FmtOK k k' (cd M m) := Or.inr ⟨(cd_sMax _ _).2 hM, (cd_aMin _ _).2 hm, hk⟩
      refine ⟨(m :: rest).getLast (by simp), ?_, ?_⟩
      · exact hE.last_max (by rw [hxs]; exact (List.dropLast_append_getLast _).symm)
      · rw [enc, List.map_cons, runL_cons]
        rw [stepL_eq (σ' := .fK k') (sel := .letter) (by simp [letter, δ, hok])]
        simp only [Option.bind_some, selC, letter]
        exact run_chain k' ν rest m (hxs ▸ hE.isChain)

theorem run_first (y : A) (ν : A → Bool) :
    ∃ M', IsMaxA M' ∧ runL (.fI, y) (enc xs 0 ν) = some (.fK 0, M') := by
  cases hxs : xs with
  | nil =>
      exfalso
      have := hE.complete y
      rw [hxs] at this; simp at this
  | cons m rest =>
      have hm := hE.head_min hxs
      refine ⟨(m :: rest).getLast (by simp), ?_, ?_⟩
      · exact hE.last_max (by rw [hxs]; exact (List.dropLast_append_getLast _).symm)
      · rw [enc, List.map_cons, runL_cons]
        rw [stepL_eq (σ' := .fK 0) (sel := .letter)
          (by simp [letter, δ, (cd_aMin _ _).2 hm])]
        simp only [Option.bind_some, selC, letter]
        exact run_chain 0 ν rest m (hxs ▸ hE.isChain)

theorem run_tail : ∀ (m : ℕ) (rest : List (Blk A)) (k : Fin 3) (M : A), (k = 0 ∨ k = 1) →
    IsMaxA M → rest.map Prod.fst = List.replicate m 1 ++ [2] →
      ∃ M', IsMaxA M' ∧ runL (.fK k, M) (W xs rest) = some (.fK 2, M')
  | 0, rest, k, M, hk, hM, hm => by
      cases rest with
      | nil => simp at hm
      | cons p t =>
          simp only [List.replicate_zero, List.nil_append, List.map_cons, List.cons.injEq,
            List.map_eq_nil_iff] at hm
          obtain ⟨hp, rfl⟩ := hm
          obtain ⟨M', hM', hr⟩ := run_block hE (k := k) (k' := 2) ⟨hk, Or.inr rfl⟩ hM p.2
          refine ⟨M', hM', ?_⟩
          rw [W_cons, W_nil, List.append_nil, hp]
          exact hr
  | m + 1, rest, k, M, hk, hM, hm => by
      cases rest with
      | nil => simp at hm
      | cons p t =>
          simp only [List.replicate_succ, List.cons_append, List.map_cons, List.cons.injEq] at hm
          obtain ⟨hp, ht⟩ := hm
          obtain ⟨M1, hM1, hr⟩ := run_block hE (k := k) (k' := 1) ⟨hk, Or.inl rfl⟩ hM p.2
          obtain ⟨M', hM', hr'⟩ := run_tail m t 1 M1 (Or.inr rfl) hM1 ht
          refine ⟨M', hM', ?_⟩
          rw [W_cons, runL_append, hp, hr]
          exact hr'

/-- The format automaton runs through a well-formatted word to the end of a target block. -/
theorem run_good (y : A) {bl : List (Blk A)} (h : KindsOK (bl.map Prod.fst)) :
    ∃ M, IsMaxA M ∧ runL (.fI, y) (W xs bl) = some (.fK 2, M) := by
  obtain ⟨m, hm⟩ := h
  cases bl with
  | nil => simp at hm
  | cons p rest =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨hp, hrest⟩ := hm
      obtain ⟨M1, hM1, hr⟩ := run_first hE y p.2
      obtain ⟨M', hM', hr'⟩ := run_tail hE m rest 0 M1 (Or.inl rfl) hM1 hrest
      refine ⟨M', hM', ?_⟩
      rw [W_cons, runL_append, hp, hr]
      exact hr'

end F

/-- The states of the format automaton reached from `fI` on `Γ`-words. -/
def FState (σ : St) : Prop := σ = .fI ∨ (∃ k, σ = .fK k) ∨ σ = .fErr

theorem run_fstate : ∀ (u : List (LTag × A)) (σ : St) (y : A), FState σ →
    (∀ c ∈ u, IsSymT c.1) → ∃ t, runL (σ, y) u = some t ∧ FState t.1
  | [], σ, y, hσ, _ => ⟨(σ, y), rfl, hσ⟩
  | a :: u, σ, y, hσ, hu => by
      obtain ⟨ℓ, z⟩ := a
      have ha := hu _ List.mem_cons_self
      have hu' : ∀ c ∈ u, IsSymT c.1 := fun c hc => hu c (List.mem_cons_of_mem _ hc)
      cases ℓ with
      | start => exact absurd rfl ha.1
      | stop => exact absurd rfl ha.2
      | sym k b =>
          rw [runL_cons]
          rcases hσ with rfl | ⟨k1, rfl⟩ | rfl
          · by_cases hc : k = 0 ∧ (cd y z).aMin = true
            · rw [stepL_eq (σ' := .fK 0) (sel := .letter) (by simp [δ, hc])]
              exact run_fstate u _ _ (Or.inr (Or.inl ⟨0, rfl⟩)) hu'
            · rw [stepL_eq (σ' := .fErr) (sel := .same) (by simp [δ, hc])]
              exact run_fstate u _ _ (Or.inr (Or.inr rfl)) hu'
          · by_cases hc : FmtOK k1 k (cd y z)
            · rw [stepL_eq (σ' := .fK k) (sel := .letter) (by simp [δ, hc])]
              exact run_fstate u _ _ (Or.inr (Or.inl ⟨k, rfl⟩)) hu'
            · rw [stepL_eq (σ' := .fErr) (sel := .same) (by simp [δ, hc])]
              exact run_fstate u _ _ (Or.inr (Or.inr rfl)) hu'
          · rw [stepL_eq (σ' := .fErr) (sel := .same) (by simp [δ])]
            exact run_fstate u _ _ (Or.inr (Or.inr rfl)) hu'

/-- Acceptance by the format automaton, in terms of the run from `fI`. -/
theorem accF_iff_run (x s0 e0 : A) (u : List (LTag × A)) (hu : ∀ c ∈ u, IsSymT c.1) :
    AccL .F x ((.start, s0) :: (u ++ [(.stop, e0)])) ↔
      ¬ ∃ M, IsMaxA M ∧ runL (.fI, x) u = some (.fK 2, M) := by
  unfold AccL
  rw [show Fam.F.init = .f0 from rfl, runL_cons,
    stepL_eq (σ' := .fI) (sel := .same) (by simp [δ])]
  simp only [Option.bind_some, selC]
  rw [runL_append]
  obtain ⟨t, ht, hts⟩ := run_fstate u .fI x (Or.inl rfl) hu
  rw [ht]
  simp only [Option.bind_some, runL_cons, runL_nil]
  obtain ⟨σ, y⟩ := t
  rcases hts with rfl | ⟨k, rfl⟩ | rfl
  · rw [stepL_eq (σ' := .fFin) (sel := .same) (by simp [δ])]
    simp [St.final]
  · by_cases hk : k = 2 ∧ (cd y e0).sMax = true
    · rw [stepL_none (by simp [δ, hk])]
      simp only [Option.bind_none, reduceCtorEq, false_and, exists_false, false_iff, not_not]
      exact ⟨y, (cd_sMax _ _).1 hk.2, by rw [hk.1]⟩
    · rw [stepL_eq (σ' := .fFin) (sel := .same) (by simp [δ, hk])]
      simp only [Option.bind_some, Option.some.injEq, exists_eq_left', St.final, true_iff]
      rintro ⟨M, hM, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq, St.fK.injEq] at h
      exact hk ⟨h.1, (cd_sMax _ _).2 (h.2 ▸ hM)⟩
  · rw [stepL_eq (σ' := .fFin) (sel := .same) (by simp [δ])]
    simp [St.final]

/-! ### Parsing -/

theorem δ_to_fK {σ : St} {ℓ : LTag} {c : Cd} {k : Fin 3} {sel : Sel}
    (h : δ σ ℓ c = some (.fK k, sel)) :
    (∃ b, σ = .fI ∧ ℓ = .sym 0 b ∧ k = 0 ∧ c.aMin = true ∧ sel = .letter) ∨
      (∃ k1 b, σ = .fK k1 ∧ ℓ = .sym k b ∧ FmtOK k1 k c ∧ sel = .letter) := by
  cases σ <;> cases ℓ <;> simp only [δ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try split_ifs at h) <;> (try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
      St.fK.injEq] at h) <;> (try simp_all)
  all_goals (have h' := congrArg St.fam h.1; first
    | (simp only [clStep_fam] at h'; simp [St.fam] at h')
    | (simp only [lkStep_fam] at h'; simp [St.fam] at h'))

theorem δ_to_fI {σ : St} {ℓ : LTag} {c : Cd} {sel : Sel} (h : δ σ ℓ c = some (.fI, sel)) :
    σ = .f0 := by
  cases σ <;> cases ℓ <;> simp only [δ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try split_ifs at h) <;> (try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h)
    <;> (try simp_all)
  all_goals (have h' := congrArg St.fam h.1; first
    | (simp only [clStep_fam] at h'; simp [St.fam] at h')
    | (simp only [lkStep_fam] at h'; simp [St.fam] at h'))

theorem run_fI {y0 y : A} {u : List (LTag × A)} (h : runL (.fI, y0) u = some (.fI, y)) :
    u = [] := by
  induction u using List.reverseRecOn generalizing y with
  | nil => rfl
  | append_singleton u a _ =>
      exfalso
      rw [runL_concat] at h
      cases h2 : runL (.fI, y0) u with
      | none => rw [h2] at h; simp at h
      | some t =>
          rw [h2] at h
          simp only [Option.bind_some] at h
          obtain ⟨sel, hδ, -⟩ := stepL_some h
          have ht := δ_to_fI hδ
          have hu := run_to_init h2 (by rw [ht]; rfl)
          subst hu
          simp only [runL_nil, Option.some.injEq] at h2
          rw [← h2] at ht
          exact absurd ht (by simp)

/-- The kinds of the complete blocks read so far, followed by the kind `k` of the current
block, form a prefix of `0 1* 2`. -/
def KP (κ : List (Fin 3)) (k : Fin 3) : Prop :=
  (κ = [] ∧ k = 0) ∨ ∃ m, κ = 0 :: List.replicate m 1 ∧ (k = 1 ∨ k = 2)

section Parse

/-- The invariant of the format automaton in state `fK k` at `x`. -/
def PInv (xs : List A) (u : List (LTag × A)) (k : Fin 3) (x : A) : Prop :=
  ∃ (bl : List (Blk A)) (ν : A → Bool) (p : List A), KP (bl.map Prod.fst) k ∧ p <+: xs ∧
    p.getLast? = some x ∧ u = W xs bl ++ p.map (letter k ν)

variable {xs : List A} (hE : Enum xs)
include hE

theorem parse (y0 : A) : ∀ (u : List (LTag × A)) (k : Fin 3) (x : A),
    runL (.fI, y0) u = some (.fK k, x) → PInv xs u k x := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro k x h; simp at h
  | append_singleton u a ih =>
      intro k x h
      rw [runL_concat] at h
      cases h2 : runL (.fI, y0) u with
      | none => rw [h2] at h; simp at h
      | some t =>
          rw [h2] at h
          simp only [Option.bind_some] at h
          obtain ⟨sel, hδ, hx⟩ := stepL_some h
          obtain ⟨σ, y⟩ := t
          obtain ⟨ℓ, z⟩ := a
          simp only at hδ hx
          rcases δ_to_fK hδ with ⟨b, rfl, rfl, rfl, hmin, rfl⟩ | ⟨k1, b, rfl, rfl, hok, rfl⟩
          · -- first letter of the first block
            have hu := run_fI h2
            subst hu
            simp only [selC] at hx
            subst x
            have hzmin := (cd_aMin _ _).1 hmin
            cases hxs : xs with
            | nil => have := hE.complete z; rw [hxs] at this; simp at this
            | cons m rest =>
                have hzm : z = m := hE.min_eq hzmin (hE.head_min hxs)
                subst hzm
                refine ⟨[], fun _ => b, [z], Or.inl ⟨rfl, rfl⟩, ⟨rest, by simp⟩, rfl, ?_⟩
                simp [letter]
          · simp only [selC] at hx
            subst x
            obtain ⟨bl, ν, p, hKP, ⟨rest, hrest⟩, hlast, hu⟩ := ih k1 y h2
            obtain ⟨p', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
            rcases hok with ⟨hsm, rfl, hsu⟩ | ⟨hsm, hzm, hall⟩
            · -- inside a block
              have hsuc := (cd_succ _ _).1 hsu
              cases rest with
              | nil =>
                  exfalso
                  have := hE.last_max (by rw [← hrest, List.append_nil])
                  rw [(cd_sMax y z).2 this] at hsm
                  exact absurd hsm (by simp)
              | cons r rest' =>
                  have hsr : SuccA y r := hE.succ_of_split (l1 := p') (l2 := rest')
                    (by rw [← hrest]; simp)
                  have hzr : z = r := le_antisymm (hsuc.2 r hsr.1) (hsr.2 z hsuc.1)
                  subst hzr
                  have hnd := hE.nodup
                  rw [← hrest, List.nodup_append] at hnd
                  have hzp : z ∉ p' ++ [y] := fun hz => hnd.2.2 z hz z List.mem_cons_self rfl
                  refine ⟨bl, Function.update ν z b, p' ++ [y] ++ [z], hKP,
                    ⟨rest', by rw [← hrest]; simp⟩, by simp, ?_⟩
                  have hfix : ∀ w ∈ p' ++ [y], Function.update ν z b w = ν w := fun w hw =>
                    Function.update_of_ne (fun h => hzp (by rw [← h]; exact hw)) _ _
                  have hp' : p'.map (letter k (Function.update ν z b)) = p'.map (letter k ν) :=
                    List.map_congr_left (fun w hw => by
                      simp only [letter, hfix w (List.mem_append_left _ hw)])
                  have hy' : Function.update ν z b y = ν y := hfix y (by simp)
                  rw [hu]
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, hp',
                    letter, hy', Function.update_self]
            · -- first letter of a new block
              have hymax := (cd_sMax _ _).1 hsm
              have hzmin := (cd_aMin _ _).1 hzm
              have hpx : p' ++ [y] = xs :=
                hE.prefix_max ⟨rest, hrest⟩ (by simp) hymax
              cases hxs : xs with
              | nil => have := hE.complete z; rw [hxs] at this; simp at this
              | cons m rest2 =>
                  have hzm' : z = m := hE.min_eq hzmin (hE.head_min hxs)
                  subst hzm'
                  refine ⟨bl ++ [(k1, ν)], fun _ => b, [z], ?_, ⟨rest2, by simp⟩, rfl, ?_⟩
                  · rcases hKP with ⟨h1, rfl⟩ | ⟨m', h1, h2⟩
                    · right
                      exact ⟨0, by simp [h1], hall.2⟩
                    · right
                      have hk1 : k1 = 1 := by
                        rcases hall.1 with rfl | rfl
                        · rcases h2 with h2 | h2 <;> exact absurd h2 (by decide)
                        · rfl
                      subst hk1
                      exact ⟨m' + 1, by simp [h1, List.replicate_succ'], hall.2⟩
                  · rw [hu, hpx, W_append, W_cons, W_nil, List.append_nil]
                    rw [hxs]
                    simp [enc, letter]

/-- **The format automaton.** It accepts `start · u · stop` exactly when `u` is not the word
of a sequence of blocks of kinds `0 1* 2`. -/
theorem accF_iff (x s0 e0 : A) (u : List (LTag × A)) (hu : ∀ c ∈ u, IsSymT c.1) :
    AccL .F x ((.start, s0) :: (u ++ [(.stop, e0)])) ↔
      ¬ ∃ bl : List (Blk A), KindsOK (bl.map Prod.fst) ∧ u = W xs bl := by
  rw [accF_iff_run x s0 e0 u hu]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨M, hM, hr⟩
    obtain ⟨bl, ν, p, hKP, hp, hlast, hu⟩ := parse hE x u 2 M hr
    have hpx := hE.prefix_max hp hlast hM
    refine ⟨bl ++ [(2, ν)], ?_, ?_⟩
    · rcases hKP with ⟨-, h⟩ | ⟨m, h1, -⟩
      · exact absurd h (by decide)
      · exact ⟨m, by simp [h1]⟩
    · rw [hu, hpx, W_append, W_cons, W_nil, List.append_nil]
      rfl
  · rintro ⟨bl, hbl, rfl⟩
    exact run_good hE x hbl

end Parse

end Thm1
