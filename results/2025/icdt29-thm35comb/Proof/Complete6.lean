import Proof.Complete5

/-!
# Completeness, part 6: the induction on derivations
-/

namespace FCD

open Spec Problem

attribute [local instance] Classical.propDecidable

variable {l : List Token}

theorem anc_tg {stk : List Fr} (hv : Valid l stk) :
    ∀ i (hi : i + 1 < stk.length),
      TG l (nameAt l stk[i + 1].r) (nameAt l stk[0].r) ∧
        ¬ TG l (nameAt l stk[0].r) (nameAt l stk[i + 1].r) := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨b, -, -, -, -, h1, h2⟩ := hv.chain 0 hi
    exact ⟨h1, h2⟩
  | succ i ih =>
    intro hi
    obtain ⟨b, -, -, -, -, h1, h2⟩ := hv.chain (i + 1) hi
    obtain ⟨i1, i2⟩ := ih (by omega)
    exact ⟨h1.trans i1, fun h => i2 (h.trans h1)⟩

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem rules_view {ρ : Rule} (h : ρ ∈ (viewInst l).program.rules) :
    ∃ r, kd l .rule r ∧ ruleV l r = ρ := by
  unfold viewInst at h
  simp only [List.mem_map, mem_posIn, beq_iff_eq] at h
  obtain ⟨r, ⟨-, h1, h2⟩, rfl⟩ := h
  exact ⟨r, ⟨h1, h2⟩, rfl⟩

/-- The frame of a rule application. -/
theorem frOK_of_rule (hwf : (viewInst l).program.WellFormedBoolean) {r : ℕ} (hr : kd l .rule r)
    {θ : ℕ → List ℕ} (hu : θ (viewInst l).program.univ = wordL l)
    (hb : ∀ x ∈ (ruleV l r).bodyVars, θ x <:+: wordL l)
    (he : ∀ x α, Atom.eq x α ∈ (ruleV l r).body →
      θ x = applySubst θ α ∧ θ x <:+: wordL l ∧ applySubst θ α <:+: wordL l) (par : Option ℕ) :
    FrOK l ⟨r, θ, relAtoms l r, par⟩ := by
  have hrw := hwf.2.2 _ (ruleV_mem hr)
  exact ⟨hr, good_thOf hg hn hr hb he hrw.2.2.1, hu, fun a ha => (mem_relAtoms hr.2).mp ha⟩

/-- The motive of the induction: a derivable atom of the top frame can be proved by the walk. -/
def Motive (l : List Token) (R : ℕ) (t : List (List ℕ)) : Prop :=
  ∀ (g : Fr) (rest : List Fr) (a : ℕ), Valid l (g :: rest) → a ∈ g.pend → nameAt l a = R →
    (args l a).map (fun y => g.θ (nameAt l y)) = t →
    (¬ TG l R (nameAt l g.r) → ∃ f'' : Fr, f''.pend = [] ∧ f''.par = some a ∧
      Valid l (f'' :: g :: rest) ∧
      Relation.ReflTransGen (StepB l) (enc l (g :: rest)) (enc l (f'' :: g :: rest))) ∧
    ((∀ b ∈ g.pend, b = a) → TG l (nameAt l g.r) R → ∃ f'' : Fr, f''.pend = [] ∧
      f''.par = g.par ∧ Valid l (f'' :: rest) ∧
      Relation.ReflTransGen (StepB l) (enc l (g :: rest)) (enc l (f'' :: rest)))

/-- Processing the non-recursive pending atoms of the top frame one by one. -/
theorem proc : ∀ (L : List ℕ) (f : Fr) (rest : List Fr), L.Nodup → Valid l (f :: rest) →
    (∀ b ∈ L, b ∈ f.pend ∧ ¬ TG l (nameAt l b) (nameAt l f.r) ∧
      Motive l (nameAt l b) ((args l b).map fun y => f.θ (nameAt l y))) →
    ∃ f2 : Fr, f2.r = f.r ∧ f2.θ = f.θ ∧ f2.par = f.par ∧
      (∀ b, b ∈ f2.pend ↔ b ∈ f.pend ∧ b ∉ L) ∧ Valid l (f2 :: rest) ∧
      Relation.ReflTransGen (StepB l) (enc l (f :: rest)) (enc l (f2 :: rest))
  | [], f, rest, _, hv, _ => ⟨f, rfl, rfl, rfl, fun b => by simp, hv, Relation.ReflTransGen.refl⟩
  | b :: L, f, rest, hnd, hv, hL => by
    obtain ⟨hb1, hb2, hb3⟩ := hL b List.mem_cons_self
    obtain ⟨f3, hf3p, hf3a, hv3, hr3⟩ := (hb3 f rest b hv hb1 rfl rfl).1 hb2
    obtain ⟨hv4, hs4⟩ := step_pop hg hn hv3 hf3p hf3a
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨f2, e1, e2, e3, e4, hv2, hr2⟩ := proc L (popped f b) rest hnd'.2 hv4 (fun b' hb' => by
      obtain ⟨h1, h2, h3⟩ := hL b' (List.mem_cons_of_mem _ hb')
      refine ⟨List.mem_filter.mpr ⟨h1, ?_⟩, h2, h3⟩
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      rintro rfl; exact hnd'.1 hb')
    refine ⟨f2, e1, e2, e3, fun b' => ?_, hv2, (hr3.tail hs4).trans hr2⟩
    rw [e4]
    simp only [popped, List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq, List.mem_cons]
    tauto

omit hg hn in
theorem calls_of_rel {r b : ℕ} (hr : kd l .rule r) (hb : b ∈ relAtoms l r) :
    TG l (nameAt l r) (nameAt l b) := by
  obtain ⟨hrb, hrel⟩ := (mem_relAtoms hr.2).mp hb
  exact Relation.TransGen.single (calls_iff.mpr ⟨r, hr, rfl, b,
    (mem_atoms hr.2).mpr ⟨⟨hrel.1, by rw [hrel.2]; rfl⟩, hrb⟩, hrel.2, rfl⟩)

omit hg hn in
theorem rec_unique (hlin : (viewInst l).program.Linear) {r c c' : ℕ} (hr : kd l .rule r)
    (hc : c ∈ relAtoms l r) (hc' : c' ∈ relAtoms l r) (h1 : TG l (nameAt l c) (nameAt l r))
    (h2 : TG l (nameAt l c') (nameAt l r)) : c = c' := by
  obtain ⟨hrc, hrelc⟩ := (mem_relAtoms hr.2).mp hc
  obtain ⟨hrc', hrelc'⟩ := (mem_relAtoms hr.2).mp hc'
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem
    ((mem_atoms hr.2).mpr ⟨⟨hrelc.1, by rw [hrelc.2]; rfl⟩, hrc⟩)
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem
    ((mem_atoms hr.2).mpr ⟨⟨hrelc'.1, by rw [hrelc'.2]; rfl⟩, hrc'⟩)
  have := hlin _ (ruleV_mem hr) i j (by rw [ruleV_eq]; simpa using hi) (by rw [ruleV_eq]; simpa using hj)
    (by
      simp only [ruleV_eq, List.getElem_map, hie, atomV_rel hrelc.2]
      exact ⟨calls_of_rel hr hc, h1⟩)
    (by
      simp only [ruleV_eq, List.getElem_map, hje, atomV_rel hrelc'.2]
      exact ⟨calls_of_rel hr hc', h2⟩)
  subst this
  rw [← hie, ← hje]

/-- **Every derivable atom satisfies the motive.** -/
theorem motive_all (hy : IsYes (viewInst l)) :
    ∀ R t, Derives (viewInst l).program (wordL l) R t → Motive l R t := by
  intro R t h
  induction h with
  | rule ρ θ hρ hu hb he hrf hrel ih =>
    obtain ⟨r, hr, rfl⟩ := rules_view hg hn hρ
    intro g rest a hv ha hname htup
    have hgm : g ∈ g :: rest := List.mem_cons_self
    obtain ⟨hga, hrelA⟩ := (hv.frames g hgm).pend a ha
    have hfr : ∀ par, FrOK l ⟨r, θ, relAtoms l r, par⟩ :=
      frOK_of_rule hg hn hy.1 hr hu hb he
    have hH : (ruleV l r).headRel = nameAt l r := rfl
    rw [hH] at hname ⊢
    have hlink : ∀ par, LinkS l g ⟨r, θ, relAtoms l r, par⟩ a := fun par => ⟨hname.symm, by
      rw [htup]; simp [ruleV_eq, List.map_map]⟩
    have hcall : TG l (nameAt l g.r) (nameAt l r) := by
      rw [← hname]
      exact calls_of_rel (hv.frames g hgm).rule ((mem_relAtoms (hv.frames g hgm).rule.2).mpr
        ⟨hga, hrelA⟩)
    -- the motive of every body atom
    have hmot : ∀ b ∈ relAtoms l r, Motive l (nameAt l b) ((args l b).map fun y => θ (nameAt l y)) := by
      intro b hb
      have hrel' := ((mem_relAtoms hr.2).mp hb).2
      have := ih (nameAt l b) ((args l b).map (nameAt l)) (by
        rw [ruleV_eq]
        exact List.mem_map.mpr ⟨b, (mem_atoms hr.2).mpr ⟨⟨hrel'.1, by rw [hrel'.2]; rfl⟩,
          ((mem_relAtoms hr.2).mp hb).1⟩, atomV_rel hrel'.2⟩)
      rwa [List.map_map] at this
    -- processing a freshly created frame
    have hfinish : ∀ (par : Option ℕ) (rest' : List Fr),
        Valid l (⟨r, θ, relAtoms l r, par⟩ :: rest') →
        ∃ f'' : Fr, f''.pend = [] ∧ f''.par = par ∧ Valid l (f'' :: rest') ∧
          Relation.ReflTransGen (StepB l) (enc l (⟨r, θ, relAtoms l r, par⟩ :: rest'))
            (enc l (f'' :: rest')) := by
      intro par rest' hv1
      set f1 : Fr := ⟨r, θ, relAtoms l r, par⟩
      let Lnr := (relAtoms l r).filter fun b => !decide (TG l (nameAt l b) (nameAt l r))
      have hLnd : Lnr.Nodup := (List.Nodup.filter _ (List.Nodup.filter _ (posIn_nodup _ _ _)))
      obtain ⟨f2, e1, e2, e3, e4, hv2, hr2⟩ := proc hg hn Lnr f1 rest' hLnd hv1 (fun b hb => by
        obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb2
        exact ⟨hb1, hb2, hmot b hb1⟩)
      have hpend2 : ∀ b, b ∈ f2.pend ↔ b ∈ relAtoms l r ∧ TG l (nameAt l b) (nameAt l r) := by
        intro b
        rw [e4]
        simp only [f1, Lnr, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
          not_not]
        tauto
      by_cases hc : ∃ c, c ∈ f2.pend
      · obtain ⟨c, hcp⟩ := hc
        obtain ⟨hc1, hc2⟩ := (hpend2 c).mp hcp
        have honly : ∀ b ∈ f2.pend, b = c := fun b hb => by
          obtain ⟨hb1, hb2⟩ := (hpend2 b).mp hb
          exact rec_unique hy.2.1 hr hb1 hc1 hb2 hc2
        have hm := hmot c hc1
        have e2' : f2.θ = θ := e2
        rw [← e2'] at hm
        obtain ⟨f'', h1, h2, h3, h4⟩ := (hm f2 rest' c hv2 hcp rfl rfl).2 honly
          (by rw [e1]; exact calls_of_rel hr hc1)
        exact ⟨f'', h1, h2.trans e3, h3, hr2.trans h4⟩
      · push Not at hc
        refine ⟨f2, List.eq_nil_iff_forall_not_mem.mpr hc, e3, hv2, hr2⟩
    constructor
    · -- push mode
      intro hnrec
      have hfresh : r ∉ (g :: rest).map Fr.r := by
        intro hm
        obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        rcases i with _ | i
        · simp only [List.getElem_cons_zero] at hfe
          rw [← hfe] at hcall hnrec
          exact hnrec hcall
        · have := (anc_tg hv i hi).1
          rw [hfe] at this
          exact hnrec this
      obtain ⟨hv1, hs1⟩ := step_push hg hn hv ha (hfr (some a)) hfresh rfl rfl (hlink (some a))
        hcall hnrec
      obtain ⟨f'', h1, h2, h3, h4⟩ := hfinish (some a) (g :: rest) hv1
      exact ⟨f'', h1, h2, h3, (Relation.ReflTransGen.single hs1).trans h4⟩
    · -- replace mode
      intro honly hcall'
      have hfresh : r ∉ rest.map Fr.r := by
        intro hm
        obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        have := (anc_tg hv i (by simpa using hi)).2
        simp only [List.getElem_cons_succ] at this
        rw [hfe] at this
        exact this hcall'
      obtain ⟨hv1, hs1⟩ := step_replace hg hn hv ha honly (hfr g.par) hfresh rfl rfl (hlink g.par)
        (fun p hp => by
          cases rest with
          | nil => simp at hp
          | cons q qs =>
            simp only [List.head?_cons, Option.some.injEq] at hp
            subst hp
            obtain ⟨i1, i2⟩ := anc_tg hv 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at i1 i2
            exact ⟨i1.trans hcall', fun h => i2 (hcall'.trans h)⟩)
      obtain ⟨f'', h1, h2, h3, h4⟩ := hfinish g.par rest hv1
      exact ⟨f'', h1, h2, h3, (Relation.ReflTransGen.single hs1).trans h4⟩

end WithGrammar

end FCD
