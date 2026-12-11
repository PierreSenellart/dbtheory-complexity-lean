import Proof.Mem.Node

/-! # From a countermodel to a lasso -/

namespace Proof.Mem
open Problem

variable (q : Query)

/-- The code of a time. -/
def alignCode (I : Instance) (t : ℤ) : ℕ :=
  if t ≤ I.start - K q - 1 then 0
  else if I.start + I.slices.length + K q ≤ t then L q I + 1
  else (t - (I.start - K q - 1)).toNat

theorem aligned_alignCode (I : Instance) (t : ℤ) : Aligned q I (alignCode q I t) t := by
  unfold alignCode Aligned L
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inr ⟨rfl, h2⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)

theorem alignCode_le (I : Instance) (t : ℤ) : alignCode q I t ≤ C q I := by
  unfold alignCode C L
  split_ifs <;> omega

section Model

variable (I : Instance) (E : ℤ → ℕ → List ℕ → Prop)

open Classical in
/-- The bits of the node of a model at time `t`. -/
noncomputable def mbits (t : ℤ) (b x : ℕ) : Bool :=
  decide (∃ t', inBlock (K q) t b t' ∧
    E t' ((GA q I).getD x (0, [])).1 ((GA q I).getD x (0, [])).2)

noncomputable def mnode (t : ℤ) : List Bool := nodeOf q I (alignCode q I t) (mbits q I E t)

theorem code_mnode (t : ℤ) : code q I (mnode q I E t) = alignCode q I t :=
  code_nodeOf q I (alignCode_le q I t) _

theorem bit_mnode (t : ℤ) {b x : ℕ} (hb : b < 2 * K q + 3) (hx : x < m q I) :
    bit q I (mnode q I E t) b x = mbits q I E t b x :=
  bit_nodeOf q I _ _ hb hx

variable {q I E}

theorem atomBit_mnode (hq : q.WellFormed) (hE : IsModel q I E) (t : ℤ) {b : ℕ}
    (hb : b < 2 * K q + 3) (a : ℕ × List ℕ) :
    atomBit q I (mnode q I E t) b a = true ↔ ∃ t', inBlock (K q) t b t' ∧ E t' a.1 a.2 := by
  rw [atomBit_iff]
  constructor
  · rintro ⟨ha, h⟩
    rw [bit_mnode q I E t hb (idxOf_lt q I ha)] at h
    simp only [mbits, decide_eq_true_eq, getD_GA_idxOf q I ha] at h
    exact h
  · rintro ⟨t', hb', ht'⟩
    have ha : a ∈ GA q I := by
      obtain ⟨h1, h2, h3⟩ := hE.1 t' a.1 a.2 ht'
      rw [mem_GA]
      exact ⟨h1, (arity_eq q hq h2).symm, fun x hx => (mem_dom I x).2 (h3 x hx)⟩
    refine ⟨ha, ?_⟩
    rw [bit_mnode q I E t hb (idxOf_lt q I ha)]
    simp only [mbits, decide_eq_true_eq, getD_GA_idxOf q I ha]
    exact ⟨t', hb', ht'⟩

theorem mem_vars_head {r : Rule} {x : ℕ} (hx : x ∈ r.head.args) : x ∈ r.vars := by
  simp [Rule.vars, hx]

theorem mem_vars_body {r : Rule} {lit : Literal} (hl : lit ∈ r.body) {x : ℕ}
    (hx : x ∈ lit.atom.args) : x ∈ r.vars := by
  simp only [Rule.vars, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨lit, hl, hx⟩

theorem asg_mem {vs tup : List ℕ} {D : List ℕ} (htup : tup ∈ tuples D vs.length) {x : ℕ}
    (hx : x ∈ vs) : asg vs tup x ∈ D := by
  rw [mem_tuples] at htup
  unfold asg
  have : vs.idxOf x < tup.length := by rw [htup.1]; exact List.idxOf_lt_length_iff.2 hx
  rw [List.getD_eq_getElem _ _ this]
  exact htup.2 _ (List.getElem_mem _)

theorem rulesOK_mnode (hq : q.WellFormed) (hE : IsModel q I E) (t : ℤ) :
    rulesOK q I (mnode q I E t) (alignCode q I t) = true := by
  unfold rulesOK
  rw [List.all_eq_true]
  intro r hr
  unfold ruleOK
  rw [List.all_eq_true]
  intro tup htup
  set ν := asg r.vars.dedup tup
  rw [Bool.or_eq_true, Bool.not_eq_true']
  by_cases hbody : (r.body.all fun lit => litEval q I (mnode q I E t) (alignCode q I t) lit ν) = true
  · right
    have hν : ∀ v ∈ r.vars, I.InDomain (ν v) := fun v hv =>
      (mem_dom I _).1 (asg_mem htup (List.mem_dedup.2 hv))
    have hsem := hE.2 r hr t ν hν (by
      intro lit hl
      have hle := (List.all_eq_true.1 hbody) lit hl
      have hoff := off_le_K q hr hl
      rw [evalOps_iff, sem_blocks hoff]
      unfold litEval at hle
      split_ifs at hle with hidb
      · rw [idbEval_iff] at hle
        obtain ⟨b, hb1, hb2, hbit⟩ := hle
        have hb3 : b < 2 * K q + 3 := by have := hi_le hoff; omega
        obtain ⟨t', hbl, ht'⟩ := (atomBit_mnode hq hE t hb3 _).1 hbit
        exact ⟨b, hb1, hb2, t', hbl, Or.inl ⟨hidb, ht'⟩⟩
      · rw [edbEval_iff q I (aligned_alignCode q I t) (lo_le_hi hoff) (hi_le hoff)] at hle
        obtain ⟨b, hb1, hb2, t', hbl, ht'⟩ := hle
        exact ⟨b, hb1, hb2, t', hbl, Or.inr ⟨hidb, ht'⟩⟩)
    have hidb : r.head.rel ∈ q.idb := List.mem_map.2 ⟨r, hr, rfl⟩
    rcases hsem with ⟨-, hs⟩ | ⟨hn, -⟩
    · rw [atomBit_mnode hq hE t (by omega)]
      exact ⟨t, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), hs⟩
    · exact absurd hidb hn
  · left; simpa using hbody

theorem goalOK_mnode (hq : q.WellFormed) (hE : IsModel q I E) (hg : ¬ E I.time q.goal I.tuple)
    (h1 : I.start ≤ I.time) (h2 : I.time ≤ I.start + I.slices.length - 1) (t : ℤ) :
    goalOK q I (mnode q I E t) (alignCode q I t) = true := by
  unfold goalOK
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_eq_false_iff_ne]
  by_cases ht : alignCode q I t = goalCode q I
  · right
    rw [goalCode_eq q I h1 h2] at ht
    have htt : t = I.time := by
      unfold alignCode L at ht
      split_ifs at ht <;> omega
    subst htt
    rw [Bool.eq_false_iff, Ne, atomBit_mnode hq hE _ (by omega)]
    rintro ⟨t', hbl, ht'⟩
    have : t' = I.time := by unfold inBlock at hbl; omega
    subst this
    exact hg ht'
  · exact Or.inl ht

theorem edge_mnode (hq : q.WellFormed) (hE : IsModel q I E) (hg : ¬ E I.time q.goal I.tuple)
    (h1 : I.start ≤ I.time) (h2 : I.time ≤ I.start + I.slices.length - 1) (t : ℤ) :
    Step q I (mnode q I E t) (mnode q I E (t + 1)) := by
  refine ⟨length_nodeOf .., length_nodeOf .., ?_⟩
  unfold edge
  simp only [Bool.and_eq_true, code_mnode]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, rulesOK_mnode hq hE t⟩, goalOK_mnode hq hE hg h1 h2 t⟩
  · unfold codeOK alignCode
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    unfold L
    split_ifs <;> omega
  · rw [overlapOK_iff]
    intro b x hb1 hb2 hx
    rw [bit_mnode q I E _ (by omega) hx, bit_mnode q I E _ (by omega) hx]
    unfold mbits
    congr 1
    apply propext
    refine exists_congr fun t' => and_congr_left fun _ => ?_
    unfold inBlock
    omega
  · rw [summaryOK_iff]
    intro x hx
    rw [bit_mnode q I E _ (by omega) hx, bit_mnode q I E _ (by omega) hx,
      bit_mnode q I E _ (by omega) hx, bit_mnode q I E _ (by omega) hx,
      bit_mnode q I E _ (by omega) hx, bit_mnode q I E _ (by omega) hx]
    unfold mbits
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨t', hb, ht'⟩ | ⟨t', hb, ht'⟩) <;> exact ⟨t', by unfold inBlock at hb ⊢; omega, ht'⟩
    · rintro (⟨t', hb, ht'⟩ | ⟨t', hb, ht'⟩) <;> exact ⟨t', by unfold inBlock at hb ⊢; omega, ht'⟩

end Model

theorem rtg_of_le {α : Type*} {S : α → α → Prop} (f : ℤ → α) (hf : ∀ t, S (f t) (f (t + 1)))
    {s s' : ℤ} (h : s ≤ s') : Relation.ReflTransGen S (f s) (f s') := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s' = s + n := ⟨(s' - s).toNat, by omega⟩
  clear h
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ?_
    have := hf (s + n)
    rwa [show s + ((n + 1 : ℕ) : ℤ) = s + n + 1 by push_cast; ring]

/-- **Completeness**: a countermodel gives a lasso. -/
theorem lasso_of_not_certain (hq : q.WellFormed) (I : Instance) (h1 : I.start ≤ I.time)
    (h2 : I.time ≤ I.start + I.slices.length - 1) (h : ¬ CertainAnswer q I) : Lasso q I := by
  unfold CertainAnswer at h
  push Not at h
  obtain ⟨E, hE, hg⟩ := h
  set f := mnode q I E
  have hf : ∀ t, Step q I (f t) (f (t + 1)) := edge_mnode hq hE hg h1 h2
  have hlen : ∀ t, (f t).length = width q I := fun t => length_nodeOf ..
  -- left pigeonhole
  let gl : ℕ → List.Vector Bool (width q I) := fun n =>
    ⟨f (I.start - K q - 1 - n), hlen _⟩
  obtain ⟨n1, n2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite gl
  let gr : ℕ → List.Vector Bool (width q I) := fun n =>
    ⟨f (I.start + I.slices.length + K q + n), hlen _⟩
  obtain ⟨n3, n4, hne', heq'⟩ := Finite.exists_ne_map_eq_of_infinite gr
  have heq1 : f (I.start - K q - 1 - n1) = f (I.start - K q - 1 - n2) := congrArg Subtype.val heq
  have heq2 : f (I.start + I.slices.length + K q + n3) =
      f (I.start + I.slices.length + K q + n4) := congrArg Subtype.val heq'
  -- t1 < t2 on the left, t3 < t4 on the right
  obtain ⟨t1, t2, ht12, ht2, he12⟩ : ∃ t1 t2 : ℤ, t1 < t2 ∧ t2 ≤ I.start - K q - 1 ∧ f t1 = f t2 := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, by omega, by omega, heq1.symm⟩
    · exact ⟨_, _, by omega, by omega, heq1⟩
  obtain ⟨t3, t4, ht34, ht3, he34⟩ : ∃ t3 t4 : ℤ, t3 < t4 ∧
      I.start + I.slices.length + K q ≤ t3 ∧ f t3 = f t4 := by
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact ⟨_, _, by omega, by omega, heq2⟩
    · exact ⟨_, _, by omega, by omega, heq2.symm⟩
  refine ⟨f t1, f t3, f (t1 + 1), f (t3 + 1), ?_, ?_, hf t1, ?_, rtg_of_le f hf (by omega), hf t3, ?_⟩
  · rw [code_mnode]; unfold alignCode; rw [if_pos (by omega)]
  · rw [code_mnode]; unfold alignCode; rw [if_neg (by omega), if_pos ht3]
  · rw [he12]; exact rtg_of_le f hf (by omega)
  · conv => rhs; rw [he34]
    exact rtg_of_le f hf (by omega)

end Proof.Mem
