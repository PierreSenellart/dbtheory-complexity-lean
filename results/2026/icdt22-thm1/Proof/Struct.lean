import Proof.Interp

/-!
# The output structure of the interpretation
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev BB (A : Type) [Language.transSys.Structure A] [LinearOrder A] : Type := interp.MapRel A

/-- The tag of an element. -/
def tg (b : BB A) : Tag := b.1.1

/-- The coordinate of an element. -/
def co (b : BB A) : A := b.1.2 0

theorem realize_domF {k : DomK} {v : Fin 1 → A} : (domF k).Realize v ↔ DomP k (v 0) := by
  cases k <;> simp [domF, DomP]

theorem dom_of (b : BB A) : DomP (tagDom (tg b)) (co b) := realize_domF.1 b.2

/-- An element of the output structure. -/
def mkB (t : Tag) (x : A) (h : DomP (tagDom t) x) : BB A :=
  ⟨(t, fun _ => x), realize_domF.2 h⟩

@[simp] theorem tg_mkB {t : Tag} {x : A} {h : DomP (tagDom t) x} : tg (mkB t x h) = t := rfl
@[simp] theorem co_mkB {t : Tag} {x : A} {h : DomP (tagDom t) x} : co (mkB t x h) = x := rfl

theorem BB.ext {b b' : BB A} (h1 : tg b = tg b') (h2 : co b = co b') : b = b' := by
  obtain ⟨⟨t, v⟩, hb⟩ := b
  obtain ⟨⟨t', v'⟩, hb'⟩ := b'
  simp only [tg, co] at h1 h2
  subst h1
  have : v = v' := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h2
  subst this
  rfl

theorem relMap_BB {n : ℕ} (R : Language.rpqViews.Relations n) (xs : Fin n → BB A) :
    RelMap R xs ↔ (relF R fun i => tg (xs i)).Realize fun p => co (xs p.1) := by
  rw [RelFOInterpretation.relMap_mapRel]
  have : (fun p : Fin n × Fin 1 => (xs p.1).1.2 p.2) = fun p => co (xs p.1) := by
    funext p; rw [Fin.fin_one_eq_zero p.2]; rfl
  rw [this]
  rfl

theorem relMap1_BB (R : Language.rpqViews.Relations 1) (b : BB A) :
    RelMap R ![b] ↔ (relF R fun _ => tg b).Realize fun _ => co b := by
  rw [relMap_BB]
  have h1 : (fun i => tg ((![b] : Fin 1 → BB A) i)) = fun _ => tg b :=
    funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have h2 : (fun p : Fin 1 × Fin 1 => co ((![b] : Fin 1 → BB A) p.1)) = fun _ => co b :=
    funext fun p => by rw [Fin.fin_one_eq_zero p.1]; rfl
  rw [h1, h2]

theorem relMap2_BB (R : Language.rpqViews.Relations 2) (b b' : BB A) :
    RelMap R ![b, b'] ↔ (relF R ![tg b, tg b']).Realize fun p => co (![b, b'] p.1) := by
  rw [relMap_BB]
  have h1 : (fun i => tg ((![b, b'] : Fin 2 → BB A) i)) = ![tg b, tg b'] :=
    funext fun i => by fin_cases i <;> rfl
  rw [h1]

theorem sym_iff (b : BB A) : RVSym b ↔ ∃ ℓ, tg b = .inl ℓ := by
  unfold RVSym
  rw [relMap1_BB]
  rcases tg b with ℓ | f | σ <;> simp [relF]

theorem view_iff (b : BB A) : RVView b ↔ ∃ f, tg b = .inr (.inl f) ∧ f ≠ .Q := by
  unfold RVView
  rw [relMap1_BB]
  rcases tg b with ℓ | f | σ <;> simp [relF]
  split_ifs <;> simp_all

theorem query_iff (b : BB A) : RVQuery b ↔ tg b = .inr (.inl .Q) := by
  unfold RVQuery
  rw [relMap1_BB]
  rcases tg b with ℓ | f | σ <;> simp [relF]
  split_ifs <;> simp_all

theorem stateOf_iff (s v : BB A) : RVStateOf s v ↔
    ∃ σ f, tg s = .inr (.inr σ) ∧ tg v = .inr (.inl f) ∧ σ.fam = f ∧
      (f.ownerSame = true → co v = co s) := by
  unfold RVStateOf
  rw [relMap2_BB]
  rcases tg s with ℓ | f | σ <;> rcases tg v with ℓ' | f' | σ' <;> simp [relF]
  split_ifs with h1 h2 <;> simp_all
  intro h; exact absurd h.symm h1

theorem init_iff (b : BB A) : RVInit b ↔ ∃ σ, tg b = .inr (.inr σ) ∧ σ = σ.fam.init := by
  unfold RVInit
  rw [relMap1_BB]
  rcases tg b with ℓ | f | σ <;> simp [relF]
  by_cases h : σ = σ.fam.init
  · rw [if_pos h]; simp only [Formula.realize_top, true_iff]; exact h
  · rw [if_neg h]; simp only [Formula.realize_bot, false_iff]; exact h

theorem final_iff (b : BB A) : RVFinal b ↔ ∃ σ, tg b = .inr (.inr σ) ∧ σ.final = true := by
  unfold RVFinal
  rw [relMap1_BB]
  rcases tg b with ℓ | f | σ <;> simp [relF]
  split_ifs <;> simp_all

theorem realize_tgtF (o : Option (St × Sel)) (σ' : St) (V : Fin 3 × Fin 1 → A) :
    (tgtF o σ').Realize V ↔
      o.map (fun p => (p.1, selC p.2 (V (0, 0)) (V (1, 0)))) = some (σ', V (2, 0)) := by
  rcases o with _ | ⟨σ'', _ | _⟩ <;> simp [tgtF, selC] <;> split_ifs <;> simp_all [eq_comm]

theorem realize_transF (σ : St) (ℓ : LTag) (σ' : St) (V : Fin 3 × Fin 1 → A) :
    (transF σ ℓ σ').Realize V ↔ stepL (σ, V (0, 0)) (ℓ, V (1, 0)) = some (σ', V (2, 0)) := by
  unfold transF Formula.Realize
  rw [BoundedFormula.realize_iSup]
  simp only [BoundedFormula.realize_inf]
  constructor
  · rintro ⟨c, hc, ht⟩
    have hc' := realize_cdF.1 hc
    subst hc'
    exact (realize_tgtF _ σ' V).1 ht
  · intro h
    exact ⟨cd (V (0, 0)) (V (1, 0)), realize_cdF.2 rfl, (realize_tgtF _ σ' V).2 h⟩

theorem trans_iff (s a t : BB A) : RVTrans s a t ↔
    ∃ σ ℓ σ', tg s = .inr (.inr σ) ∧ tg a = .inl ℓ ∧ tg t = .inr (.inr σ') ∧
      stepL (σ, co s) (ℓ, co a) = some (σ', co t) := by
  unfold RVTrans
  rw [relMap_BB]
  have h1 : (fun i => tg ((![s, a, t] : Fin 3 → BB A) i)) = ![tg s, tg a, tg t] :=
    funext fun i => by fin_cases i <;> rfl
  rw [h1]
  rcases hs : tg s with ℓ | f | σ <;> rcases ha : tg a with ℓ' | f' | σ' <;>
    rcases ht : tg t with ℓ'' | f'' | σ'' <;> simp [relF]
  exact realize_transF σ ℓ' σ'' _

/-! ### Static facts on domains and owners -/

theorem δ_sel {σ σ' : St} {ℓ : LTag} {c : Cd} {sel : Sel} (h : δ σ ℓ c = some (σ', sel)) :
    (sel = .same ∧ (σ'.dom = σ.dom ∨ σ'.dom = .all)) ∨
      (sel = .letter ∧ σ'.dom = .all ∧ σ.fam = .F) := by
  cases σ <;> cases ℓ <;> simp only [δ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try split_ifs at h) <;> (try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h) <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> (try simp [St.dom, St.fam])
  all_goals first
    | (rcases clStep_cases .. with h | h | h <;> rw [h] <;> simp [St.dom])
    | (rcases lkStep_cases .. with ⟨_, _, h⟩ | h <;> rw [h] <;> simp [St.dom])

theorem dom_owner (σ : St) (h : σ.fam.ownerSame = true) : σ.dom = σ.fam.dom := by
  cases σ <;> simp_all [St.fam, Fam.ownerSame, St.dom, Fam.dom]

theorem fam_dom_min (f : Fam) (h : f.ownerSame = false) : f.dom = .min := by
  cases f <;> simp_all [Fam.ownerSame, Fam.dom]

theorem init_dom (f : Fam) : f.init.dom = f.dom := by
  cases f <;> rfl

theorem min_unique {x y : A} (hx : IsMinA x) (hy : IsMinA y) : x = y :=
  le_antisymm (hx y) (hy x)

/-- The owner coordinate of a state of family `f` at coordinate `y`. -/
def ownerCo (m0 : A) (f : Fam) (y : A) : A := if f.ownerSame then y else m0

theorem owner_dom {m0 : A} (hm0 : IsMinA m0) (σ : St) (y : A) (h : DomP σ.dom y) :
    DomP (tagDom (.inr (.inl σ.fam))) (ownerCo m0 σ.fam y) := by
  unfold ownerCo
  cases ho : σ.fam.ownerSame
  · simp only [tagDom, fam_dom_min _ ho, DomP, Bool.false_eq_true, if_false]; exact hm0
  · simp only [tagDom, if_true]; rw [← dom_owner σ ho]; exact h

/-- The automaton of a state. -/
def owner {m0 : A} (hm0 : IsMinA m0) (s : BB A) (σ : St) (hs : tg s = .inr (.inr σ)) : BB A :=
  mkB (.inr (.inl σ.fam)) (ownerCo m0 σ.fam (co s))
    (owner_dom hm0 σ (co s) (by have := dom_of s; rw [hs] at this; exact this))

theorem stateOf_owner {m0 : A} (hm0 : IsMinA m0) (s : BB A) (σ : St)
    (hs : tg s = .inr (.inr σ)) : RVStateOf s (owner hm0 s σ hs) := by
  rw [stateOf_iff]
  refine ⟨σ, σ.fam, hs, rfl, rfl, fun h => ?_⟩
  simp [owner, ownerCo, h]

theorem co_of_min_dom {m0 : A} (hm0 : IsMinA m0) (b : BB A) (h : tagDom (tg b) = .min) :
    co b = m0 := by
  have := dom_of b
  rw [h] at this
  exact min_unique this hm0

/-! ### Well-formedness -/

theorem wf_BB {m0 : A} (hm0 : IsMinA m0) : WF (BB A) := by
  have hstate : ∀ s : BB A, ∀ σ, tg s = .inr (.inr σ) → ∃ x, RVStateOf s x :=
    fun s σ hs => ⟨_, stateOf_owner hm0 s σ hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨mkB (.inr (.inl .Q)) m0 hm0, (query_iff _).2 rfl, fun y hy => ?_⟩
    have hy' := (query_iff y).1 hy
    exact BB.ext hy' (co_of_min_dom hm0 y (by rw [hy']; rfl))
  · intro x
    rcases h : tg x with ℓ | f | σ
    · exact Or.inl ((sym_iff x).2 ⟨ℓ, h⟩)
    · by_cases hf : f = .Q
      · subst hf; exact Or.inr (Or.inr (Or.inl ((query_iff x).2 h)))
      · exact Or.inr (Or.inl ((view_iff x).2 ⟨f, h, hf⟩))
    · exact Or.inr (Or.inr (Or.inr (hstate x σ h)))
  · intro x
    simp only [sym_iff, view_iff, query_iff]
    rcases tg x with ℓ | f | σ <;> simp
  · intro s x h
    obtain ⟨σ, f, hs, hx, -, -⟩ := (stateOf_iff s x).1 h
    refine ⟨by simp [sym_iff, hs], by simp [view_iff, hs], by simp [query_iff, hs], ?_⟩
    by_cases hf : f = .Q
    · subst hf; exact Or.inr ((query_iff x).2 hx)
    · exact Or.inl ((view_iff x).2 ⟨f, hx, hf⟩)
  · intro s x y h1 h2
    obtain ⟨σ, f, hs, hx, hf, hox⟩ := (stateOf_iff s x).1 h1
    obtain ⟨σ', f', hs', hy, hf', hoy⟩ := (stateOf_iff s y).1 h2
    rw [hs] at hs'
    simp only [Sum.inr.injEq] at hs'
    subst hs' hf hf'
    refine BB.ext (hx.trans hy.symm) ?_
    cases ho : σ.fam.ownerSame
    · rw [co_of_min_dom hm0 x (by rw [hx]; exact fam_dom_min _ ho),
        co_of_min_dom hm0 y (by rw [hy]; exact fam_dom_min _ ho)]
    · rw [hox ho, hoy ho]
  · intro s a t h
    obtain ⟨σ, ℓ, σ', hs, ha, ht, hstep⟩ := (trans_iff s a t).1 h
    refine ⟨(sym_iff a).2 ⟨ℓ, ha⟩, owner hm0 s σ hs, stateOf_owner hm0 s σ hs, ?_⟩
    obtain ⟨sel, hδ, hco⟩ := stepL_some hstep
    have hfam := (δ_some hδ).1
    rw [stateOf_iff]
    refine ⟨σ', σ.fam, ht, rfl, hfam, fun ho => ?_⟩
    simp only [owner, co_mkB, ownerCo, ho, if_true]
    rcases δ_sel hδ with ⟨rfl, -⟩ | ⟨rfl, -, hF⟩
    · exact hco.symm
    · rw [hF] at ho; simp [Fam.ownerSame] at ho
  · intro s h
    obtain ⟨σ, hs, -⟩ := (init_iff s).1 h
    exact hstate s σ hs
  · intro s h
    obtain ⟨σ, hs, -⟩ := (final_iff s).1 h
    exact hstate s σ hs
  · intro s s' x h1 h2 h3 h4
    obtain ⟨σ, hs, hσ⟩ := (init_iff s).1 h1
    obtain ⟨σ', hs', hσ'⟩ := (init_iff s').1 h2
    obtain ⟨σ1, f, hs1, hx, hf, hox⟩ := (stateOf_iff s x).1 h3
    obtain ⟨σ2, f', hs2, hx', hf', hox'⟩ := (stateOf_iff s' x).1 h4
    rw [hs] at hs1; rw [hs'] at hs2
    simp only [Sum.inr.injEq] at hs1 hs2
    subst hs1 hs2
    rw [hx] at hx'
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hx'
    subst hx'
    have hσσ' : σ = σ' := by rw [hσ, hσ', hf, hf']
    subst hσσ'
    refine BB.ext (hs.trans hs'.symm) ?_
    cases ho : σ.fam.ownerSame
    · rw [co_of_min_dom hm0 s (by rw [hs, tagDom, hσ, init_dom]; exact fam_dom_min _ ho),
        co_of_min_dom hm0 s' (by rw [hs', tagDom, hσ, init_dom]; exact fam_dom_min _ ho)]
    · rw [hf] at ho
      rw [← hox ho, ← hox' ho]
  · intro s a t t' h1 h2
    obtain ⟨σ, ℓ, σ', hs, ha, ht, hstep⟩ := (trans_iff s a t).1 h1
    obtain ⟨σ2, ℓ2, σ2', hs2, ha2, ht2, hstep2⟩ := (trans_iff s a t').1 h2
    rw [hs] at hs2; rw [ha] at ha2
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hs2 ha2
    subst hs2 ha2
    rw [hstep] at hstep2
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep2
    exact BB.ext (by rw [ht, ht2, hstep2.1]) hstep2.2

end Thm1
