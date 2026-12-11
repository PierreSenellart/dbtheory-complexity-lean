import Proof.Mem.AnnSeg

/-!
# Filters of the annotated encoding
-/

set_option linter.unusedSimpArgs false

namespace Mem

open Spec

theorem numA_filter_lead (k : Kind) (c : Ctx) (n i : ℕ) (l : Loc) :
    (numA k c n i l).filter (fun a => isLd a.tok) = [⟨(numToks k c n).headD (.head k), i, l, 0, n⟩] := by
  obtain ⟨b, rest, hr, hrest⟩ := numA_shape k c n i l
  obtain ⟨b', rest', hr', -⟩ := numToks_shape k c n
  rw [hr, List.filter_cons, if_pos (by simp [isLd])]
  have : rest.filter (fun a => isLd a.tok) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨b'', hb⟩ := hrest e he
    simp [hb, isLd]
  rw [this, hr']
  have : b = b' := by
    have := congrArg (fun l => (l.map Ann.tok).head?) hr
    simp only [numA_tok, hr', List.map_cons, List.head?_cons, Option.some.injEq,
      Tok.lead.injEq] at this
    exact this.2.2.symm
  subst this
  rfl

/-- A predicate on annotations that only holds on leads. -/
def LeadOnly (Q : Ann → Bool) : Prop := ∀ a, Q a = true → isLd a.tok = true

theorem numA_filter (Q : Ann → Bool) (hQ : LeadOnly Q) (k : Kind) (c : Ctx) (n i : ℕ) (l : Loc) :
    (numA k c n i l).filter Q =
      if Q ⟨(numToks k c n).headD (.head k), i, l, 0, n⟩ then
        [⟨(numToks k c n).headD (.head k), i, l, 0, n⟩] else [] := by
  have : (numA k c n i l).filter Q = ((numA k c n i l).filter (fun a => isLd a.tok)).filter Q := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases h : Q a
    · simp [h, hQ a h]
    · simp [h]
  rw [this, numA_filter_lead]
  simp [List.filter_cons]

theorem lead_headD (k : Kind) (c : Ctx) (n : ℕ) :
    ∃ b, (numToks k c n).headD (.head k) = Tok.lead k c b := by
  obtain ⟨b, rest, hr, -⟩ := numToks_shape k c n
  exact ⟨b, by simp [hr]⟩

/-! ### Leads of a block -/

theorem tupA_filter_tup (k : Kind) (i : ℕ) : ∀ j t,
    ((tupA k i j t).filter fun a => isTupLd a.tok).map Ann.val = t
  | _, [] => rfl
  | j, n :: t => by
    rw [tupA, List.filter_append, List.map_append, tupA_filter_tup k i (j + 1) t,
      numA_filter _ (fun a h => by revert h; cases a.tok <;> simp_all [isTupLd, isLd])]
    obtain ⟨b, hb⟩ := lead_headD k .tup n
    rw [hb]
    simp [isTupLd]

theorem tupA_filter_none (Q : Ann → Bool) (hQ : LeadOnly Q)
    (hc : ∀ a : Ann, (∃ k b, a.tok = Tok.lead k .tup b) → Q a = false) (k : Kind) (i : ℕ) :
    ∀ j t, (tupA k i j t).filter Q = []
  | _, [] => rfl
  | j, n :: t => by
    rw [tupA, List.filter_append, tupA_filter_none Q hQ hc k i (j + 1) t, numA_filter Q hQ]
    obtain ⟨b, hb⟩ := lead_headD k .tup n
    rw [hb, if_neg (by rw [hc _ ⟨k, b, rfl⟩]; simp)]
    rfl

theorem argA_filter_none (Q : Ann → Bool) (hQ : LeadOnly Q)
    (hc : ∀ a : Ann, (∃ k b, a.tok = Tok.lead k .arg b) → Q a = false) (k : Kind) (i a : ℕ) :
    ∀ m t, (argA k i a m t).filter Q = []
  | _, [] => rfl
  | m, n :: t => by
    rw [argA, List.filter_append, argA_filter_none Q hQ hc k i a (m + 1) t, numA_filter Q hQ]
    obtain ⟨b, hb⟩ := lead_headD k .arg n
    rw [hb, if_neg (by rw [hc _ ⟨k, b, rfl⟩]; simp)]
    rfl

theorem argA_filter_arg (k : Kind) (i a : ℕ) : ∀ m t,
    ((argA k i a m t).filter fun e => isArgLd e.tok).map Ann.val = t
  | _, [] => rfl
  | m, n :: t => by
    rw [argA, List.filter_append, List.map_append, argA_filter_arg k i a (m + 1) t,
      numA_filter _ (fun a h => by revert h; cases a.tok <;> simp_all [isArgLd, isLd])]
    obtain ⟨b, hb⟩ := lead_headD k .arg n
    rw [hb]
    simp [isArgLd]

end Mem

namespace Mem

open Spec

theorem blockA_blk' {i : ℕ} {kb : Kind × Block} {e : Ann} (he : e ∈ blockA i kb) : e.blk = i :=
  blockA_blk he

/-- Filtering one block out of the encoding. -/
theorem blocksA_filter_blk (Q : Ann → Bool) (bi : ℕ) : ∀ (i0 : ℕ) (bs : List (Kind × Block)),
    (blocksA i0 bs).filter (fun e => Q e && e.blk == bi) =
      if h : i0 ≤ bi ∧ bi < i0 + bs.length then (blockA bi bs[bi - i0]).filter Q else []
  | _, [] => by simp [blocksA]
  | i0, kb :: bs => by
    rw [blocksA, List.filter_append, blocksA_filter_blk Q bi (i0 + 1) bs]
    have e1 : (blockA i0 kb).filter (fun e => Q e && e.blk == bi) =
        if i0 = bi then (blockA i0 kb).filter Q else [] := by
      split
      · subst_vars
        apply List.filter_congr
        intro e he; simp [blockA_blk he]
      · rw [List.filter_eq_nil_iff]
        intro e he
        simp [blockA_blk he]; omega
    rw [e1]
    by_cases h0 : i0 = bi
    · subst h0
      simp
    · rw [if_neg h0, List.nil_append]
      by_cases h1 : i0 + 1 ≤ bi ∧ bi < i0 + 1 + bs.length
      · rw [dif_pos h1, dif_pos (by simp; omega)]
        have : (kb :: bs)[bi - i0]'(by simp; omega) = bs[bi - (i0 + 1)]'(by omega) := by
          simp only [List.getElem_cons, show bi - i0 ≠ 0 by omega, dite_false]
          congr 1 <;> omega
        rw [this]
      · rw [dif_neg h1, dif_neg (by simp; omega)]

/-- Filtering the heads of a kind. -/
theorem blocksA_filter_head (K : Kind) : ∀ (i0 : ℕ) (bs : List (Kind × Block)),
    (blocksA i0 bs).filter (fun e => e.tok == Tok.head K) =
      ((bs.zipIdx i0).filter fun p => p.1.1 == K).map fun p => headA K p.2
  | _, [] => by simp [blocksA]
  | i0, kb :: bs => by
    rw [blocksA, List.filter_append, blocksA_filter_head K (i0 + 1) bs, List.zipIdx_cons,
      List.filter_cons]
    have : (blockA i0 kb).filter (fun e => e.tok == Tok.head K) =
        if kb.1 = K then [headA K i0] else [] := by
      simp only [blockA, List.filter_cons]
      have hrest : (tupA kb.1 i0 0 kb.2.1 ++ atomsA kb.1 i0 0 kb.2.2).filter
          (fun e => e.tok == Tok.head K) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨-, -, b, hb | hb⟩ := mem_tupA he <;> simp [hb]
        · obtain ⟨-, -, -, -, (⟨b, hb | hb⟩ | ⟨b, hb | hb⟩)⟩ := mem_atomsA he <;> simp [hb]
      rw [hrest]
      by_cases h : kb.1 = K
      · subst h; simp [headA]
      · simp [headA, h]
    rw [this]
    by_cases h : kb.1 = K
    · subst h; simp
    · simp [h]

/-! ### Inside a block -/

theorem atomA_filter_none (Q : Ann → Bool) (hQ : LeadOnly Q)
    (hc : ∀ a : Ann, ((∃ k b, a.tok = Tok.lead k .sym b) ∨ (∃ k b, a.tok = Tok.lead k .arg b)) →
      Q a = false) (k : Kind) (i : ℕ) : ∀ a ats, (atomsA k i a ats).filter Q = []
  | _, [] => rfl
  | a, at' :: ats => by
    rw [atomsA, List.filter_append, atomA_filter_none Q hQ hc k i (a + 1) ats, atomA,
      List.filter_append, numA_filter Q hQ,
      argA_filter_none Q hQ (fun e h => hc e (Or.inr h))]
    obtain ⟨b, hb⟩ := lead_headD k .sym at'.1
    rw [hb, if_neg (by rw [hc _ (Or.inl ⟨k, b, rfl⟩)]; simp)]
    rfl

theorem blockA_filter_tup (i : ℕ) (kb : Kind × Block) :
    ((blockA i kb).filter fun e => isTupLd e.tok).map Ann.val = kb.2.1 := by
  rw [blockA, List.filter_cons, if_neg (by simp [headA, isTupLd]), List.filter_append,
    List.map_append, tupA_filter_tup,
    atomA_filter_none _ (fun a h => by revert h; cases a.tok <;> simp_all [isTupLd, isLd])]
  · simp
  · rintro e (⟨k, b, hb⟩ | ⟨k, b, hb⟩) <;> simp [hb, isTupLd]

/-- The sym leads of the atoms, with the atom index. -/
theorem atomsA_filter_sym (k : Kind) (i : ℕ) : ∀ a ats,
    ((atomsA k i a ats).filter fun e => isSymLd e.tok).map (fun e => (e.val, e.loc)) =
      ats.mapIdx fun j at' => (at'.1, Loc.sym (a + j))
  | _, [] => rfl
  | a, at' :: ats => by
    rw [atomsA, List.filter_append, List.map_append, atomsA_filter_sym k i (a + 1) ats, atomA,
      List.filter_append, numA_filter _ (fun a h => by revert h; cases a.tok <;> simp_all [isSymLd, isLd]),
      argA_filter_none _ (fun a h => by revert h; cases a.tok <;> simp_all [isSymLd, isLd])]
    · obtain ⟨b, hb⟩ := lead_headD k .sym at'.1
      rw [hb]
      simp only [isSymLd, if_true, List.append_nil, List.map_cons, List.map_nil, List.mapIdx_cons,
        add_zero, List.singleton_append]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp; omega
    · rintro e ⟨k, b, hb⟩; simp [hb, isSymLd]

theorem blockA_filter_sym (i : ℕ) (kb : Kind × Block) :
    ((blockA i kb).filter fun e => isSymLd e.tok).map (fun e => (e.val, e.loc)) =
      kb.2.2.mapIdx fun j at' => (at'.1, Loc.sym j) := by
  rw [blockA, List.filter_cons, if_neg (by simp [headA, isSymLd]), List.filter_append,
    List.map_append, atomsA_filter_sym,
    tupA_filter_none _ (fun a h => by revert h; cases a.tok <;> simp_all [isSymLd, isLd])]
  · simp
  · rintro e ⟨k, b, hb⟩; simp [hb, isSymLd]

/-- The arguments of an atom. -/
theorem atomsA_filter_arg (k : Kind) (i a0 : ℕ) : ∀ ats (a : ℕ),
    ((atomsA k i a0 ats).filter fun e => isArgLd e.tok && e.loc.aid == a + 1).map Ann.val =
      if h : a0 ≤ a ∧ a < a0 + ats.length then (ats[a - a0]).2 else []
  | [], a => by simp [atomsA]
  | at' :: ats, a => by
    rw [atomsA, List.filter_append, List.map_append, atomsA_filter_arg k i (a0 + 1) ats a, atomA,
      List.filter_append, List.map_append,
      numA_filter _ (fun a h => by revert h; cases a.tok <;> simp_all [isArgLd, isLd])]
    obtain ⟨b, hb⟩ := lead_headD k .sym at'.1
    rw [hb, if_neg (by simp [isArgLd])]
    have hargs : ((argA k i a0 0 at'.2).filter fun e => isArgLd e.tok && e.loc.aid == a + 1).map
        Ann.val = if a0 = a then at'.2 else [] := by
      split
      · rename_i h0
        subst h0
        have : (argA k i a0 0 at'.2).filter (fun e => isArgLd e.tok && e.loc.aid == a0 + 1) =
            (argA k i a0 0 at'.2).filter (fun e => isArgLd e.tok) := by
          apply List.filter_congr
          intro e he
          obtain ⟨-, ⟨m, -, hl⟩, -⟩ := mem_argA he
          simp [hl, Loc.aid]
        rw [this, argA_filter_arg k i a0 0 at'.2]
      · rw [List.filter_eq_nil_iff.mpr, List.map_nil]
        intro e he
        obtain ⟨-, ⟨m, -, hl⟩, -⟩ := mem_argA he
        simp [hl, Loc.aid]; omega
    rw [hargs]
    by_cases h0 : a0 = a
    · subst h0; simp
    · rw [if_neg h0]
      by_cases h1 : a0 + 1 ≤ a ∧ a < a0 + 1 + ats.length
      · rw [dif_pos h1, dif_pos (by simp; omega)]
        simp only [List.map_nil, List.nil_append]
        simp only [List.getElem_cons, show a - a0 ≠ 0 by omega, dite_false]
        congr 2 <;> omega
      · rw [dif_neg h1, dif_neg (by simp; omega)]; simp

theorem blockA_filter_arg (i : ℕ) (kb : Kind × Block) (a : ℕ) :
    ((blockA i kb).filter fun e => isArgLd e.tok && e.loc.aid == a + 1).map Ann.val =
      if h : a < kb.2.2.length then (kb.2.2[a]).2 else [] := by
  rw [blockA, List.filter_cons, if_neg (by simp [headA, isArgLd]), List.filter_append,
    List.map_append, atomsA_filter_arg,
    tupA_filter_none _ (fun a h => by revert h; cases a.tok <;> simp_all [isArgLd, isLd])]
  · simp
  · rintro e ⟨k, b, hb⟩; simp [hb, isArgLd]

end Mem
