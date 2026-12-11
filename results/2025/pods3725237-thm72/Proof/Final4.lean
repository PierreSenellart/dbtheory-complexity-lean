import Proof.Final3

/-!
# The minimization lemma applied to the output structure
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] (m : A) (hm : ∀ a : A, m ≤ a)
  [Fintype (Out A)] [Nonempty (Out A)]

/-- The disjunct element. -/
def d0 : Out A := mk (.disj, m)

/-- The variable elements, numbered. -/
noncomputable def vnum (t : VTg) : ℕ := encE (mk (.var t, m) : Out A)

/-- The represented query. -/
noncomputable def gamma : Problem.CRPQ := gammaOf (d0 m : Out A)

/-- The language of the shape atom. -/
noncomputable def Klang : Language ℕ := (EN (mk (.at .K, m) : Out A)).accepts

include hm

theorem atom_kinds {α : Out A} (hα : CVAtomOf α (d0 m)) : ∃ a pa, α = mk (.at a, pa) ∧
    ((a = .K ∧ pa = m) ∨ (a = .A ∧ pa = m) ∨ (a = .B ∧ pa = m) ∨ (a = .L0 ∧ pa = m) ∨
      (a = .Ld ∧ WTDig pa)) := by
  obtain ⟨-, a, pa, rfl, hp⟩ := (atomOf_iff m hm α _).mp hα
  refine ⟨a, pa, rfl, ?_⟩
  cases a <;> simp [atomP, Cond.eval, isMin_iff m hm] at hp <;> simp [hp] <;> exact hp

theorem atomOf_mk {a : ATg} {pa : A} (hp : (atomP a 0).eval ![pa, m]) :
    CVAtomOf (mk (.at a, pa)) (d0 m) :=
  (atomOf_iff m hm _ _).mpr ⟨rfl, a, pa, rfl, hp⟩

theorem atomP_of {a : ATg} {pa : A} (h : (a ≠ .Ld ∧ pa = m) ∨ (a = .Ld ∧ WTDig pa)) :
    (atomP a 0).eval ![pa, m] := by
  rcases h with ⟨ha, rfl⟩ | ⟨rfl, hd⟩
  · cases a <;> simp_all [atomP, Cond.eval]
  · exact hd

theorem srcOf_mk {a : ATg} {pa : A} (hp : (atomP a 0).eval ![pa, m]) :
    srcOf (mk (.at a, pa) : Out A) = mk (.var (srcV a), m) :=
  ((srcOf_spec ((goodShape_out m hm).src _ (atomOf_mk m hm hp)) _).mp
    ((src_iff m hm a pa _).mpr ⟨hp, rfl⟩)).symm

theorem tgtOf_mk {a : ATg} {pa : A} (hp : (atomP a 0).eval ![pa, m]) :
    tgtOf (mk (.at a, pa) : Out A) = mk (.var (tgtV a), m) :=
  ((tgtOf_spec ((goodShape_out m hm).tgt _ (atomOf_mk m hm hp)) _).mp
    ((tgt_iff m hm a pa _).mpr ⟨hp, rfl⟩)).symm

theorem vnum_ne {t t' : VTg} (h : t ≠ t') : vnum m t ≠ vnum m t' := by
  intro he
  have := mk_inj (encE_inj he)
  simp only [Prod.mk.injEq, Tag.var.injEq] at this
  exact h this.1

theorem num_ne {l l' : Letter A} (hl : Real l) (hl' : Real l') (h : l ≠ l') : num m l ≠ num m l' :=
  fun he => h (num_inj m hm hl hl' he)

theorem real_of_noMark_map {w : List (Letter A)} (hw : ∀ l ∈ w, NoMark l) (hr : ∀ l ∈ w, Real l)
    {c : Letter A} (hc : c = .ma ∨ c = .mb ∨ c = .mc) : num m c ∉ w.map (num m) := by
  intro hmem
  obtain ⟨l, hl, he⟩ := List.mem_map.mp hmem
  have hcr : Real c := by rcases hc with rfl | rfl | rfl <;> trivial
  have := num_inj m hm (hr l hl) hcr he
  subst this
  rcases hc with rfl | rfl | rfl
  · exact (hw _ hl).1 rfl
  · exact (hw _ hl).2.1 rfl
  · exact (hw _ hl).2.2 rfl

theorem trans_letter {α s z s' : Out A} (hα : CVAtomOf α (d0 m)) (h : CVTrans α s z s') :
    CVLetter z := by
  obtain ⟨a, pa, rfl, hk⟩ := atom_kinds m hm hα
  rcases hk with ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hd⟩ <;>
    (try subst pa)
  · obtain ⟨_, l, _, -, rfl, hr, -⟩ := (trans_K m hm s z s').mp h
    exact letter_lam m hm hr
  · obtain ⟨_, l, _, -, rfl, hr, -⟩ := (trans_O m hm (Or.inl ⟨rfl, rfl⟩) s z s').mp h
    exact letter_lam m hm hr
  · obtain ⟨_, l, _, -, rfl, hr, -⟩ := (trans_O m hm (Or.inr ⟨rfl, rfl⟩) s z s').mp h
    exact letter_lam m hm hr
  · obtain ⟨_, l, _, -, rfl, hr, -⟩ := (trans_L m hm (Or.inl ⟨rfl, rfl, rfl⟩) s z s').mp h
    exact letter_lam m hm hr
  · obtain ⟨_, l, _, -, rfl, hr, -⟩ := (trans_L m hm (Or.inr ⟨rfl, rfl, hd⟩) s z s').mp h
    exact letter_lam m hm hr

theorem lang_L_shape {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa)) :
    [num m .mc] ∈ (atomOfE (mk (.at a, pa) : Out A)).lang.language ∧
    ∀ z ∈ (atomOfE (mk (.at a, pa) : Out A)).lang.language, z = [num m .mc] ∨
      (z ≠ [] ∧ num m .ma ∉ z ∧ num m .mb ∉ z ∧ num m .mc ∉ z) := by
  rw [language_atomOfE]
  refine ⟨(lang_L m hm hj _).mpr ⟨[.mc], (mem_lNFA _).mpr (Or.inr (Or.inr
    (mcNFA_accepts.mpr rfl))), by simp [Real], rfl⟩, fun z hz => ?_⟩
  obtain ⟨w', hw', hr, rfl⟩ := (lang_L m hm hj z).mp hz
  rcases noMark_l _ j hw' with rfl | ⟨hne, hnm⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨by simpa using hne, real_of_noMark_map m hm hnm hr (Or.inl rfl),
      real_of_noMark_map m hm hnm hr (Or.inr (Or.inl rfl)),
      real_of_noMark_map m hm hnm hr (Or.inr (Or.inr rfl))⟩

theorem lang_O_eq {a : ATg} {c : Letter A} (hc : (a = .A ∧ c = .ma) ∨ (a = .B ∧ c = .mb)) :
    (atomOfE (mk (.at a, m) : Out A)).lang.language = {[num m c]} := by
  rw [language_atomOfE]
  ext w
  rw [lang_O m hm hc]
  change _ ↔ w = [num m c]
  constructor
  · rintro ⟨w', hw', -, rfl⟩
    rw [oneNFA_accepts] at hw'
    subst hw'; rfl
  · rintro rfl
    refine ⟨[c], (oneNFA_accepts c).mpr rfl, ?_, rfl⟩
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Real]

/-- **The represented query has the shape of the minimization lemma.** -/
theorem shape_gamma : Shape (nL (Out A)) (num m .ma) (num m .mb) (num m .mc) (vnum m .x)
    (vnum m .y) (vnum m .u) (vnum m .v) (Klang m) (gamma m) where
  out := rfl
  alph := by
    intro at' hat t ht
    obtain ⟨α, hα, rfl⟩ := mem_gammaOf.mp hat
    simp only [atomOfE, nfaOf, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact letterVal_lt_nL before_irrefl before_trans (trans_letter m hm hα hu)
  hxy := vnum_ne m hm (by decide)
  hxu := vnum_ne m hm (by decide)
  hxv := vnum_ne m hm (by decide)
  hyu := vnum_ne m hm (by decide)
  hyv := vnum_ne m hm (by decide)
  huv := vnum_ne m hm (by decide)
  hab := num_ne m hm trivial trivial (by simp)
  hac := num_ne m hm trivial trivial (by simp)
  hbc := num_ne m hm trivial trivial (by simp)
  atoms := by
    intro at' hat
    obtain ⟨α, hα, rfl⟩ := mem_gammaOf.mp hat
    obtain ⟨a, pa, rfl, hk⟩ := atom_kinds m hm hα
    have hp : (atomP a 0).eval ![pa, m] := ((atomOf_iff m hm _ _).mp hα).2 |> fun _ => by
        rcases hk with ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hd⟩ <;>
          (try subst pa) <;> first | exact hm | exact hd
    simp only [atomOfE]
    rw [srcOf_mk m hm hp, tgtOf_mk m hm hp]
    rcases hk with ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hd⟩ <;>
      (try subst pa)
    · exact Or.inl ⟨rfl, rfl, language_atomOfE (mk (.at .K, m))⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, by
        rw [← lang_O_eq m hm (Or.inl ⟨rfl, rfl⟩)]; rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by
        rw [← lang_O_eq m hm (Or.inr ⟨rfl, rfl⟩)]; rfl⟩))
    · obtain ⟨h1, h2⟩ := lang_L_shape m hm (Or.inl ⟨rfl, rfl, rfl⟩)
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h1, h2⟩))
    · obtain ⟨h1, h2⟩ := lang_L_shape m hm (Or.inr ⟨rfl, rfl, hd⟩)
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h1, h2⟩))
  hasK := by
    have hp : (atomP ATg.K 0).eval ![m, m] := hm
    refine ⟨atomOfE (mk (.at .K, m)), mem_gammaOf.mpr ⟨_, atomOf_mk m hm hp, rfl⟩, ?_, ?_, ?_⟩
    · simp only [atomOfE]; rw [srcOf_mk m hm hp]; rfl
    · simp only [atomOfE]; rw [tgtOf_mk m hm hp]; rfl
    · rw [language_atomOfE]; rfl
  hasA := by
    have hp : (atomP ATg.A 0).eval ![m, m] := hm
    refine ⟨atomOfE (mk (.at .A, m)), mem_gammaOf.mpr ⟨_, atomOf_mk m hm hp, rfl⟩, ?_, ?_, ?_⟩
    · simp only [atomOfE]; rw [srcOf_mk m hm hp]; rfl
    · simp only [atomOfE]; rw [tgtOf_mk m hm hp]; rfl
    · exact lang_O_eq m hm (Or.inl ⟨rfl, rfl⟩)
  hasB := by
    have hp : (atomP ATg.B 0).eval ![m, m] := hm
    refine ⟨atomOfE (mk (.at .B, m)), mem_gammaOf.mpr ⟨_, atomOf_mk m hm hp, rfl⟩, ?_, ?_, ?_⟩
    · simp only [atomOfE]; rw [srcOf_mk m hm hp]; rfl
    · simp only [atomOfE]; rw [tgtOf_mk m hm hp]; rfl
    · exact lang_O_eq m hm (Or.inr ⟨rfl, rfl⟩)
  hasL := by
    have hp : (atomP ATg.L0 0).eval ![m, m] := hm
    refine ⟨atomOfE (mk (.at .L0, m)), mem_gammaOf.mpr ⟨_, atomOf_mk m hm hp, rfl⟩, ?_⟩
    simp only [atomOfE]; rw [srcOf_mk m hm hp]; rfl
  wordsK := by
    intro w hw
    obtain ⟨w', hw', hr, rfl⟩ := (lang_K m hm w).mp hw
    obtain ⟨hne, hnm⟩ := noMark_shape hw'
    exact ⟨by simpa using hne, real_of_noMark_map m hm hnm hr (Or.inl rfl),
      real_of_noMark_map m hm hnm hr (Or.inr (Or.inl rfl)),
      real_of_noMark_map m hm hnm hr (Or.inr (Or.inr rfl))⟩
  ha := num_lt m hm trivial
  hb := num_lt m hm trivial
  hc := num_lt m hm trivial

end VM
