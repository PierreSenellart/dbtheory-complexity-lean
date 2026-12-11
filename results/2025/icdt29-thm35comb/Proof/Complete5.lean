import Proof.Complete4

/-!
# Completeness, part 5: the steps of the walk on stacks
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- The frame `f'` proves the atom `a` of the frame `g`. -/
def LinkS (l : List Token) (g f' : Fr) (a : ℕ) : Prop :=
  nameAt l f'.r = nameAt l a ∧
    (heads l f'.r).map (fun h => f'.θ (nameAt l h)) = (args l a).map (fun y => g.θ (nameAt l y))

theorem keep_enc {stk stk' : List Fr} (hv : Valid l stk) (hv' : Valid l stk') {f : Fr}
    (hf : f ∈ stk) (hf' : f ∈ stk') : Keep l (enc l stk) (enc l stk') f.r := by
  refine ⟨fun o _ ho b _ b' _ => ?_, fun a _ ha => ?_, fun b _ => ?_⟩
  · rw [enc_Th hv hf ho, enc_Th hv' hf' ho]
  · rw [enc_Pend hv hf ha, enc_Pend hv' hf' ha]
  · rw [enc_Par hv hf, enc_Par hv' hf']

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem link_enc {stk stk' : List Fr} (hv : Valid l stk) (hv' : Valid l stk') {g f' : Fr}
    (hg' : g ∈ stk) (hf' : f' ∈ stk') {a : ℕ} (hga : InRule l g.r a) (ha : kd l .relAtom a)
    (hL : LinkS l g f' a) : Link l (D0 l) (E0 l) (enc l stk).Th (enc l stk').Th f'.r a := by
  have hD := dok_D0 (l := l)
  have hE := eok_E0 hg hn
  have hfr := (hv'.frames f' hf').rule
  have hak : isAtomK (kk l a) = true := by rw [ha.2]; rfl
  obtain ⟨hname, htup⟩ := hL
  have hlen : (heads l f'.r).length = (args l a).length := by
    have := congrArg List.length htup; simpa using this
  obtain ⟨hs1, hs2⟩ := (sameLen_iff hD (sib_or_heads hfr.2) (sib_or_args ha.2)).mpr hlen
  refine ⟨(nameEq_iff hD (by rw [hfr.2]; rfl) (by rw [ha.2]; rfl)).mpr hname, ?_, ?_, ?_⟩
  · intro h _ hh hrh
    obtain ⟨y, hy, hD'⟩ := hs1 h ((mem_heads hfr.2).mpr ⟨hh, hrh⟩)
    obtain ⟨hyk, hay⟩ := (mem_args hak).mp hy
    exact ⟨y, hyk.1, hyk, hay, hD'⟩
  · intro y _ hy hay
    obtain ⟨h, hh, hD'⟩ := hs2 y ((mem_args hak).mpr ⟨hy, hay⟩)
    obtain ⟨hhk, hrh⟩ := (mem_heads hfr.2).mp hh
    exact ⟨h, hhk.1, hhk, hrh, hD'⟩
  · intro h _ y _ hh hrh hy hay hD' b1 _ b2 _ b3 _ b4 _ hT1 hT2
    have hpy : InRule l g.r y := inRule_of_inAtom hga hay
    rw [enc_Th hv' hf' hrh] at hT1
    rw [enc_Th hv hg' hpy] at hT2
    obtain ⟨i1, i2, hi1, hi2, rfl, rfl, e1, e2⟩ := thRel_bd hg hn hT1
    obtain ⟨j1, j2, hj1, hj2, rfl, rfl, e3, e4⟩ := thRel_bd hg hn hT2
    rw [wordEq_get hg hn hD hE hi2 hj2 (by rw [e1, e2]; exact hT1.2.2.2.1)
      (by rw [e3, e4]; exact hT2.2.2.2.1), e1, e2, e3, e4]
    rw [(hv'.frames f' hf').good.word h hrh ⟨hh.1, by rw [hh.2]; rfl⟩,
      (hv.frames g hg').good.word y hpy ⟨hy.1, by rw [hy.2]; rfl⟩]
    -- the indices agree
    have hhm := (mem_heads hfr.2).mpr ⟨hh, hrh⟩
    have hym := (mem_args hak).mpr ⟨hy, hay⟩
    have hne1 : heads l f'.r ≠ [] := List.ne_nil_of_mem hhm
    have hne2 : args l a ≠ [] := List.ne_nil_of_mem hym
    rw [dok_mem hD (sibList_heads hfr.2 hne1) (sibList_args ha.2 hne2) hhm hym] at hD'
    have hi := List.idxOf_lt_length_of_mem hhm
    have hj := List.idxOf_lt_length_of_mem hym
    have := congrArg (fun L => L[(heads l f'.r).idxOf h]?) htup
    simp only [List.getElem?_map] at this
    have e1 : (heads l f'.r)[(heads l f'.r).idxOf h]? = some h := by
      rw [List.getElem?_eq_getElem hi, List.getElem_idxOf]
    have e2 : (args l a)[(heads l f'.r).idxOf h]? = some y := by
      rw [hD', List.getElem?_eq_getElem hj, List.getElem_idxOf]
    rw [e1, e2] at this
    exact Option.some_injective _ this

/-- Shorthand for the reachability relation between rule heads. -/
abbrev TG (l : List Token) (R R' : ℕ) : Prop := Relation.TransGen (viewInst l).program.Calls R R'

omit hg hn in
theorem const_enc (stk stk' : List Fr) : Const l (enc l stk) (enc l stk') :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- **A push step.** -/
theorem step_push {g : Fr} {rest : List Fr} (hv : Valid l (g :: rest)) {a : ℕ} (ha : a ∈ g.pend)
    {f' : Fr} (hf' : FrOK l f') (hfresh : f'.r ∉ (g :: rest).map Fr.r) (hpar : f'.par = some a)
    (hpend : f'.pend = relAtoms l f'.r) (hL : LinkS l g f' a) (hsc : TG l (nameAt l g.r) (nameAt l f'.r))
    (hsc' : ¬ TG l (nameAt l f'.r) (nameAt l g.r)) :
    Valid l (f' :: g :: rest) ∧ StepB l (enc l (g :: rest)) (enc l (f' :: g :: rest)) := by
  have hgm : g ∈ g :: rest := List.mem_cons_self
  obtain ⟨hga, hrelA⟩ := (hv.frames g hgm).pend a ha
  have hv' : Valid l (f' :: g :: rest) := by
    refine ⟨List.nodup_cons.mpr ⟨hfresh, hv.nodup⟩, fun f hf => ?_, fun i hi => ?_, fun h => ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact hf'
      · exact hv.frames f hf
    · rcases i with _ | i
      · exact ⟨a, hpar, hga, hrelA, ha, hsc, hsc'⟩
      · exact hv.chain i (by simpa using hi)
    · simpa using hv.last (by simp)
  have hf'm : f' ∈ f' :: g :: rest := List.mem_cons_self
  refine ⟨hv', bounded_enc hg hn hv', const_enc _ _, Or.inl ⟨g.r, (hv.frames g hgm).rule.1, a,
    hrelA.1, f'.r, hf'.rule.1, enc_top hv (by simp), hga, hrelA.2, ⟨g, hgm, hga, hrelA, ha⟩,
    hf'.rule.2, ?_, link_enc hg hn hv hv' hgm hf'm hga hrelA hL, frameOK_enc hg hn hv' hf'm, ?_, ?_,
    ?_, ?_⟩⟩
  · rintro ⟨f, hf, he⟩
    exact hfresh (List.mem_map.mpr ⟨f, hf, he⟩)
  · intro b _ hb hrel
    exact ⟨f', hf'm, hb, hrel, by rw [hpend]; exact (mem_relAtoms hf'.rule.2).mpr ⟨hb, hrel⟩⟩
  · intro b _
    rw [enc_Par hv' hf'm, hpar]
    exact ⟨fun h => (Option.some_injective _ h).symm, fun h => h ▸ rfl⟩
  · intro x _
    simp only [enc, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
  · rintro x _ ⟨f, hf, rfl⟩
    exact keep_enc hv hv' hf (List.mem_cons_of_mem _ hf)

/-- **A replace step** (tail call). -/
theorem step_replace {g : Fr} {rest : List Fr} (hv : Valid l (g :: rest)) {a : ℕ}
    (ha : a ∈ g.pend) (honly : ∀ b ∈ g.pend, b = a) {f' : Fr} (hf' : FrOK l f')
    (hfresh : f'.r ∉ rest.map Fr.r) (hpar : f'.par = g.par) (hpend : f'.pend = relAtoms l f'.r)
    (hL : LinkS l g f' a)
    (hsc : ∀ p, rest.head? = some p → TG l (nameAt l p.r) (nameAt l f'.r) ∧
      ¬ TG l (nameAt l f'.r) (nameAt l p.r)) :
    Valid l (f' :: rest) ∧ StepB l (enc l (g :: rest)) (enc l (f' :: rest)) := by
  have hgm : g ∈ g :: rest := List.mem_cons_self
  obtain ⟨hga, hrelA⟩ := (hv.frames g hgm).pend a ha
  have hnd := List.nodup_cons.mp hv.nodup
  have hv' : Valid l (f' :: rest) := by
    refine ⟨List.nodup_cons.mpr ⟨hfresh, hnd.2⟩, fun f hf => ?_, fun i hi => ?_, fun h => ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact hf'
      · exact hv.frames f (List.mem_cons_of_mem _ hf)
    · rcases i with _ | i
      · obtain ⟨b, hb1, hb2, hb3, hb4, -, -⟩ := hv.chain 0 (by simpa using hi)
        have hr0 : 0 < rest.length := by simpa using hi
        have hr : rest.head? = some rest[0] := by
          cases rest with
          | nil => simp at hi
          | cons x xs => rfl
        obtain ⟨h1, h2⟩ := hsc _ hr
        exact ⟨b, hpar.trans hb1, hb2, hb3, hb4, h1, h2⟩
      · exact hv.chain (i + 1) (by simpa using hi)
    · cases rest with
      | nil => simpa [hpar] using hv.last (by simp)
      | cons x xs => simpa using hv.last (by simp)
  have hf'm : f' ∈ f' :: rest := List.mem_cons_self
  refine ⟨hv', bounded_enc hg hn hv', const_enc _ _, Or.inr (Or.inl ⟨g.r, (hv.frames g hgm).rule.1,
    a, hrelA.1, f'.r, hf'.rule.1, enc_top hv (by simp), hga, hrelA.2, ⟨g, hgm, hga, hrelA, ha⟩,
    ?_, hf'.rule.2, ?_, link_enc hg hn hv hv' hgm hf'm hga hrelA hL, frameOK_enc hg hn hv' hf'm,
    ?_, ?_, ?_, ?_⟩)⟩
  · intro b _ hb hrel hP
    rw [enc_Pend hv hgm hb] at hP
    exact honly b hP.2
  · by_cases h : f'.r = g.r
    · exact Or.inr h
    · left
      rintro ⟨f, hf, he⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h he.symm
      · exact hfresh (List.mem_map.mpr ⟨f, hf, he⟩)
  · intro b _ hb hrel
    exact ⟨f', hf'm, hb, hrel, by rw [hpend]; exact (mem_relAtoms hf'.rule.2).mpr ⟨hb, hrel⟩⟩
  · intro b _
    rw [enc_Par hv' hf'm, enc_Par hv hgm, hpar]
  · intro x _
    have hrest : ∀ f ∈ rest, f.r ≠ g.r := fun f hf he =>
      hnd.1 (List.mem_map.mpr ⟨f, hf, he⟩)
    simp only [enc, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | ⟨f, hf, he⟩)
      · exact Or.inr h.symm
      · exact Or.inl ⟨Or.inr ⟨f, hf, he⟩, fun h => hrest f hf (he.trans h)⟩
    · rintro (⟨h1 | ⟨f, hf, he⟩, h2⟩ | h)
      · exact absurd h1.symm h2
      · exact Or.inr ⟨f, hf, he⟩
      · exact Or.inl h.symm
  · rintro x _ ⟨f, hf, rfl⟩ hfg
    rcases List.mem_cons.mp hf with rfl | hf
    · exact absurd rfl hfg
    · exact keep_enc hv hv' (List.mem_cons_of_mem _ hf) (List.mem_cons_of_mem _ hf)

/-- The parent after a pop: the popped atom is no longer pending. -/
def popped (p : Fr) (a : ℕ) : Fr := { p with pend := p.pend.filter fun b => b != a }

/-- **A pop step.** -/
theorem step_pop {g p : Fr} {rest : List Fr} (hv : Valid l (g :: p :: rest)) (hnp : g.pend = [])
    {a : ℕ} (hpa : g.par = some a) :
    Valid l (popped p a :: rest) ∧ StepB l (enc l (g :: p :: rest)) (enc l (popped p a :: rest)) := by
  have hgm : g ∈ g :: p :: rest := List.mem_cons_self
  have hpm : p ∈ g :: p :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hnd := List.nodup_cons.mp hv.nodup
  have hnd2 := List.nodup_cons.mp hnd.2
  obtain ⟨b, hb1, hb2, hb3, hb4, -, -⟩ := hv.chain 0 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb1 hb2 hb3 hb4
  rw [hpa] at hb1
  cases hb1
  have hv' : Valid l (popped p a :: rest) := by
    refine ⟨by simpa [popped] using hnd.2, fun f hf => ?_, fun i hi => ?_, fun h => ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · have hp := hv.frames p hpm
        exact ⟨hp.rule, hp.good, hp.univ, fun b hb => hp.pend b (List.mem_filter.mp hb).1⟩
      · exact hv.frames f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
    · rcases i with _ | i
      · have := hv.chain 1 (by simpa using hi)
        simpa [popped, ChildOf] using this
      · exact hv.chain (i + 2) (by simp at hi ⊢; omega)
    · cases rest with
      | nil => simpa [popped] using hv.last (by simp)
      | cons x xs => simpa using hv.last (by simp)
  have hp'm : popped p a ∈ popped p a :: rest := List.mem_cons_self
  have hpr : (popped p a).r = p.r := rfl
  refine ⟨hv', bounded_enc hg hn hv', const_enc _ _, Or.inr (Or.inr ⟨g.r, (hv.frames g hgm).rule.1,
    a, hb2.2.2.1, p.r, (hv.frames p hpm).rule.1, enc_top hv (by simp), ?_,
    (enc_Par hv hgm a).mpr hpa, ⟨p, hpm, rfl⟩, ?_, hb2, ?_, ?_, ?_⟩)⟩
  · intro b _ hb hrel hP
    rw [enc_Pend hv hgm hb, hnp] at hP
    exact absurd hP.2 (by simp)
  · intro h
    exact hnd.1 (List.mem_map.mpr ⟨p, List.mem_cons_self, h⟩)
  · intro x _
    have hrest : ∀ f ∈ p :: rest, f.r ≠ g.r := fun f hf he =>
      hnd.1 (List.mem_map.mpr ⟨f, hf, he⟩)
    simp only [enc, List.mem_cons, exists_eq_or_imp, hpr]
    constructor
    · rintro (h | ⟨f, hf, he⟩)
      · exact ⟨Or.inr (Or.inl h), fun h' => hrest p List.mem_cons_self (h.trans h')⟩
      · exact ⟨Or.inr (Or.inr ⟨f, hf, he⟩), fun h' =>
          hrest f (List.mem_cons_of_mem _ hf) (he.trans h')⟩
    · rintro ⟨h1 | h1 | ⟨f, hf, he⟩, h2⟩
      · exact absurd h1.symm h2
      · exact Or.inl h1
      · exact Or.inr ⟨f, hf, he⟩
  · rintro x _ ⟨f, hf, rfl⟩ hfg hfp
    rcases List.mem_cons.mp hf with rfl | hf
    · exact absurd rfl hfg
    rcases List.mem_cons.mp hf with rfl | hf
    · exact absurd rfl hfp
    exact keep_enc hv hv' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
      (List.mem_cons_of_mem _ hf)
  · refine ⟨fun o _ ho c _ c' _ => ?_, fun b' _ hb' => ?_, fun b' _ => ?_⟩
    · rw [enc_Th hv hpm ho, ← hpr, enc_Th hv' hp'm (by rw [hpr]; exact ho)]; rfl
    · rw [enc_Pend hv hpm hb', enc_Pend hv' hp'm (by rw [hpr]; exact hb')]
      simp [popped, and_assoc]
    · rw [enc_Par hv hpm, ← hpr, enc_Par hv' hp'm]; rfl

end WithGrammar

end FCD
