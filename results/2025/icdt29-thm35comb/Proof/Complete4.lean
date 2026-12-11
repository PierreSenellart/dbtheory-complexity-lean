import Proof.Complete3

/-!
# Completeness, part 4: stacks of frames and the steps between them
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- A frame of the walk: a rule, a substitution, pending atoms, the parent atom. -/
structure Fr where
  r : ℕ
  θ : ℕ → List ℕ
  pend : List ℕ
  par : Option ℕ

/-- The state of a stack of frames (top first). -/
def enc (l : List Token) (stk : List Fr) : St where
  D := D0 l
  E := E0 l
  T := T0 l
  Act x := ∃ f ∈ stk, f.r = x
  Par x b := ∃ f ∈ stk, f.r = x ∧ f.par = some b
  Pend a := ∃ f ∈ stk, InRule l f.r a ∧ kd l .relAtom a ∧ a ∈ f.pend
  Th o b b' := ∃ f ∈ stk, thRel l f.r (thOf l f.θ) o b b'

/-- The relation atoms of a rule. -/
noncomputable def relAtoms (l : List Token) (r : ℕ) : List ℕ :=
  (atoms l r).filter fun a => kk l a == .relAtom

theorem mem_relAtoms {r a : ℕ} (hr : kk l r = .rule) :
    a ∈ relAtoms l r ↔ InRule l r a ∧ kd l .relAtom a := by
  unfold relAtoms
  rw [List.mem_filter, mem_atoms hr, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨⟨⟨h1, by rw [h3]; rfl⟩, h2⟩, h3⟩

/-- The invariant of a single frame. -/
structure FrOK (l : List Token) (f : Fr) : Prop where
  rule : kd l .rule f.r
  good : GoodTh l f.θ f.r (thOf l f.θ)
  univ : f.θ (nameAt l 0) = wordL l
  pend : ∀ a ∈ f.pend, InRule l f.r a ∧ kd l .relAtom a

/-- Two frames are a child and its parent. -/
def ChildOf (l : List Token) (c p : Fr) : Prop :=
  ∃ b, c.par = some b ∧ InRule l p.r b ∧ kd l .relAtom b ∧ b ∈ p.pend ∧
    Relation.TransGen (viewInst l).program.Calls (nameAt l p.r) (nameAt l c.r) ∧
    ¬ Relation.TransGen (viewInst l).program.Calls (nameAt l c.r) (nameAt l p.r)

/-- A valid stack. -/
structure Valid (l : List Token) (stk : List Fr) : Prop where
  nodup : (stk.map Fr.r).Nodup
  frames : ∀ f ∈ stk, FrOK l f
  chain : ∀ i (h : i + 1 < stk.length), ChildOf l stk[i] stk[i + 1]
  last : ∀ h : 0 < stk.length, stk[stk.length - 1].par = none

section Basic

variable {stk : List Fr}

theorem frame_unique (hv : Valid l stk) {f f' : Fr} (hf : f ∈ stk) (hf' : f' ∈ stk)
    (h : f.r = f'.r) : f = f' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf'
  have := (List.Nodup.getElem_inj_iff (l := stk.map Fr.r) hv.nodup (i := i) (j := j)
    (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using h)
  subst this; rfl

theorem par_parent (hv : Valid l stk) {i : ℕ} (hi : i < stk.length) {b : ℕ}
    (hb : stk[i].par = some b) :
    ∃ h : i + 1 < stk.length, InRule l stk[i + 1].r b ∧ kd l .relAtom b ∧ b ∈ stk[i + 1].pend := by
  by_cases h : i + 1 < stk.length
  · obtain ⟨b', hb', h1, h2, h3, -⟩ := hv.chain i h
    rw [hb] at hb'
    cases hb'
    exact ⟨h, h1, h2, h3⟩
  · have : i = stk.length - 1 := by omega
    subst this
    rw [hv.last (by omega)] at hb; cases hb

theorem enc_Th (hv : Valid l stk) {f : Fr} (hf : f ∈ stk) {o : ℕ} (ho : InRule l f.r o)
    (b b' : ℕ) : (enc l stk).Th o b b' ↔ thRel l f.r (thOf l f.θ) o b b' := by
  constructor
  · rintro ⟨f', hf', h⟩
    have := frame_unique hv hf' hf (inRule_unique h.1 ho)
    subst this; exact h
  · intro h; exact ⟨f, hf, h⟩

theorem enc_Pend (hv : Valid l stk) {f : Fr} (hf : f ∈ stk) {a : ℕ} (ha : InRule l f.r a) :
    (enc l stk).Pend a ↔ kd l .relAtom a ∧ a ∈ f.pend := by
  constructor
  · rintro ⟨f', hf', h1, h2, h3⟩
    have := frame_unique hv hf' hf (inRule_unique h1 ha)
    subst this; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨f, hf, ha, h2, h3⟩

theorem enc_Par (hv : Valid l stk) {f : Fr} (hf : f ∈ stk) (b : ℕ) :
    (enc l stk).Par f.r b ↔ f.par = some b := by
  constructor
  · rintro ⟨f', hf', h1, h2⟩
    have := frame_unique hv hf' hf h1
    subst this; exact h2
  · intro h; exact ⟨f, hf, rfl, h⟩

theorem enc_top (hv : Valid l stk) (h0 : 0 < stk.length) : Top l (enc l stk) stk[0].r := by
  refine ⟨⟨stk[0], List.getElem_mem _, rfl⟩, fun x _ b _ ⟨f, hf, hfx⟩ ⟨f', hf', h1, h2⟩ hgb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
  obtain ⟨hi1, hb, -, -⟩ := par_parent hv hi h2
  have := inRule_unique hgb hb
  have e := frame_unique hv (List.getElem_mem h0) (List.getElem_mem hi1) this
  have := (List.Nodup.getElem_inj_iff (l := stk.map Fr.r) hv.nodup (i := 0) (j := i + 1)
    (hi := by simpa using h0) (hj := by simpa using hi1)).mp (by simp [e])
  omega

end Basic

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem bounded_enc {stk : List Fr} (hv : Valid l stk) : Bounded l (enc l stk) := by
  refine ⟨fun p q h => D0_lt h, fun a b c d h => E0_lt hg hn h, fun p q h => ⟨h.1, h.2.1⟩,
    fun p ⟨f, hf, he⟩ => he ▸ (hv.frames f hf).rule.1, fun p q ⟨f, hf, he, hp⟩ => ?_,
    fun p ⟨f, _, _, h, _⟩ => h.1, fun a b c ⟨f, _, h⟩ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨_, hb, -, -⟩ := par_parent hv hi hp
    exact ⟨he ▸ (hv.frames _ hf).rule.1, inRule_lt hb⟩
  · obtain ⟨h1, -, h3, h4, rfl, rfl⟩ := h
    exact ⟨inRule_lt h1, bd_lt hg hn (by omega), bd_lt hg hn h3⟩

theorem frameOK_enc {stk : List Fr} (hv : Valid l stk) {f : Fr} (hf : f ∈ stk) :
    FrameOK l (D0 l) (E0 l) (enc l stk).Th f.r := by
  have hF := frameOK_of_good hg hn (hv.frames f hf).good (hv.frames f hf).univ
  exact frameOK_congr (fun o ho => funext fun b => funext fun b' => propext
    ((enc_Th hv hf ho b b').trans Iff.rfl)) hF

end WithGrammar

end FCD
