import Proof.LowerProg

/-!
# The simulating program is a Boolean FC-Datalog program
-/

namespace FCProof.Lower

open Problem FCProof Turing

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m O : ℕ}

/-- Block `b` is covered by the body: all its variables occur in some atom. -/
def Covers (m : ℕ) (body : List Atom) (b : ℕ) : Prop :=
  ∀ j < m, ∃ φ ∈ body, vnum (NB k) b j ∈ atomVars φ

/-- Atoms of the right shape. -/
def Good (m : ℕ) (φ : Atom) : Prop :=
  (∃ (R : Rel k State) (bs : List ℕ), φ = relA k State m R bs ∧ bs.length = R.nb) ∨
    ∃ v α, φ = .eq v α

theorem length_bargs (NB m : ℕ) (bs : List ℕ) : (bargs NB m bs).length = m * bs.length := by
  induction bs with
  | nil => simp [bargs]
  | cons b bs ih =>
    simp only [bargs, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [blk, Nat.mul_succ]; ring

theorem mem_bargs {NB m : ℕ} {bs : List ℕ} {v : Var} (h : v ∈ bargs NB m bs) :
    ∃ b ∈ bs, ∃ j < m, v = vnum NB b j := by
  simp only [bargs, List.mem_flatMap, blk, List.mem_map, List.mem_range] at h
  obtain ⟨b, hb, j, hj, rfl⟩ := h
  exact ⟨b, hb, j, hj, rfl⟩

theorem mem_allRels (R : Rel k State) : R ∈ (allRels : List (Rel k State)) :=
  Finset.mem_toList.mpr (Finset.mem_univ _)

theorem ruleWF_mkRule {R : Rel k State} {bs : List ℕ} {body : List Atom}
    (hbs : bs.length = R.nb) (hne : body ≠ []) (hgood : ∀ φ ∈ body, Good (k := k) (State := State) m φ)
    (hcov : ∀ b ∈ bs, Covers (k := k) m body b) :
    (prog tm x m O).RuleWF (mkRule k State m R bs body) := by
  refine ⟨?_, hne, fun φ hφ => ?_, fun v hv => ?_⟩
  · simp only [Program.HasArity, prog, mkRule, List.mem_map]
    exact ⟨R, mem_allRels R, by rw [length_bargs, hbs]⟩
  · rcases hgood φ hφ with ⟨R', bs', rfl, hl⟩ | ⟨v, α, rfl⟩
    · simp only [relA, Program.AtomWF, Program.HasArity, prog, List.mem_map]
      exact ⟨R', mem_allRels R', by rw [length_bargs, hl]⟩
    · trivial
  · obtain ⟨b, hb, j, hj, rfl⟩ := mem_bargs hv
    exact hcov b hb j hj

theorem covers_constA {body : List Atom} {b c : ℕ}
    (h : ∀ φ ∈ constA (NB k) m b c, φ ∈ body) : Covers (k := k) m body b := by
  intro j hj
  refine ⟨_, h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
  simp [eqBitA, atomVars]

theorem covers_trivA {body : List Atom} {b : ℕ}
    (h : ∀ φ ∈ trivA (NB k) m b, φ ∈ body) : Covers (k := k) m body b := by
  intro j hj
  refine ⟨_, h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
  simp [atomVars]

theorem covers_relA {body : List Atom} {R : Rel k State} {bs : List ℕ} {b : ℕ}
    (h : relA k State m R bs ∈ body) (hb : b ∈ bs) : Covers (k := k) m body b := by
  intro j hj
  refine ⟨_, h, ?_⟩
  simp only [relA, atomVars, bargs, List.mem_flatMap, blk, List.mem_map, List.mem_range]
  exact ⟨b, hb, j, hj, rfl⟩

theorem good_relA {R : Rel k State} {bs : List ℕ} (h : bs.length = R.nb) :
    Good (k := k) (State := State) m (relA k State m R bs) := Or.inl ⟨R, bs, rfl, h⟩

theorem good_eq (v : Var) (α : Pattern) : Good (k := k) (State := State) m (.eq v α) :=
  Or.inr ⟨v, α, rfl⟩

theorem good_eqBitA (v : Var) (b : Bool) : Good (k := k) (State := State) m (eqBitA v b) :=
  good_eq _ _

theorem good_constA {b c : ℕ} : ∀ φ ∈ constA (NB k) m b c, Good (k := k) (State := State) m φ := by
  intro φ hφ
  simp only [constA, List.mem_map] at hφ
  obtain ⟨j, -, rfl⟩ := hφ
  exact good_eqBitA _ _

theorem good_trivA {b : ℕ} : ∀ φ ∈ trivA (NB k) m b, Good (k := k) (State := State) m φ := by
  intro φ hφ
  simp only [trivA, List.mem_map] at hφ
  obtain ⟨j, -, rfl⟩ := hφ
  exact good_eq _ _

theorem ctlBs_length : (ctlBs k).length = k + 2 := by simp [ctlBs]

theorem transBody_good (d : TData k State) :
    ∀ φ ∈ transBody tm m d, Good (k := k) (State := State) m φ := by
  intro φ hφ
  simp only [transBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_finRange, true_and, List.mem_flatMap] at hφ
  rcases hφ with ((((rfl | rfl | rfl) | ⟨i, rfl⟩) | rfl) | ⟨i, hφ⟩)
  · exact good_relA (by rw [ctlBs_length]; rfl)
  · exact good_relA rfl
  · exact good_relA rfl
  · exact good_relA rfl
  · exact good_relA rfl
  · unfold moveAtoms at hφ
    split_ifs at hφ
    · simp only [List.mem_singleton] at hφ; subst hφ; exact good_relA rfl
    · simp only [List.mem_singleton] at hφ; subst hφ; exact good_relA rfl
    · simp at hφ

theorem prog_wf (hm : 0 < m) : (prog tm x m O).IsBooleanProgram := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [prog, List.map_map]
    exact (Finset.nodup_toList _).map rnum_injective
  · simp only [Program.HasArity, prog, List.mem_map]
    exact ⟨.ans, mem_allRels _, by simp [Rel.nb]⟩
  · intro ρ hρ
    simp only [prog, rules, List.mem_append, List.mem_singleton] at hρ
    rcases hρ with ((((((((hρ | hρ) | hρ) | hρ) | hρ) | hρ) | hρ) | hρ) | hρ)
    · subst hρ
      refine ruleWF_mkRule (by rw [ctlBs_length]; rfl) (by simp [constA]; omega) ?_ ?_
      · intro φ hφ
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hφ
        rcases hφ with (hφ | hφ) | ⟨i, hφ⟩
        · exact good_constA φ hφ
        · exact good_constA φ hφ
        · exact good_constA φ hφ
      · intro b hb
        simp only [ctlBs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
        rcases hb with rfl | rfl | ⟨i, rfl⟩
        · exact covers_constA (c := 0) fun φ hφ => by simp [hφ]
        · exact covers_constA (c := 1) fun φ hφ => by simp [hφ]
        · exact covers_constA (c := O) fun φ hφ => by
            simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
            exact Or.inr ⟨i, hφ⟩
    · simp only [initCellRules, List.mem_map, List.mem_finRange, true_and] at hρ
      obtain ⟨i, rfl⟩ := hρ
      refine ruleWF_mkRule rfl (by simp [constA]; omega) ?_ ?_
      · intro φ hφ
        rcases List.mem_append.mp hφ with hφ | hφ
        · exact good_constA φ hφ
        · exact good_trivA φ hφ
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact covers_constA (c := 0) fun φ hφ => List.mem_append_left _ hφ
        · exact covers_trivA fun φ hφ => List.mem_append_right _ hφ
    · simp only [inSymRules, List.mem_map, List.mem_range] at hρ
      obtain ⟨j, -, rfl⟩ := hρ
      refine ruleWF_mkRule rfl (by simp [constA]; omega) good_constA ?_
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact covers_constA fun φ hφ => hφ
    · simp only [moveInRules, List.mem_flatMap, List.mem_map, List.mem_range] at hρ
      obtain ⟨d, -, j, -, rfl⟩ := hρ
      refine ruleWF_mkRule rfl (by simp [constA]; omega) ?_ ?_
      · intro φ hφ
        rcases List.mem_append.mp hφ with hφ | hφ
        · exact good_constA φ hφ
        · exact good_constA φ hφ
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact covers_constA fun φ hφ => List.mem_append_left _ hφ
        · exact covers_constA fun φ hφ => List.mem_append_right _ hφ
    · simp only [succRules, List.mem_map, List.mem_range] at hρ
      obtain ⟨j, -, rfl⟩ := hρ
      refine ruleWF_mkRule rfl (by simp [succBody0]; omega) ?_ ?_
      · intro φ hφ
        simp only [List.mem_append, succBody0, succBody1, List.mem_map, List.mem_range] at hφ
        rcases hφ with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> split_ifs <;> first
          | exact good_eqBitA _ _ | exact good_eq _ _
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · intro i hi
          refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), ?_⟩
          split_ifs <;> simp [eqBitA, copyA, atomVars]
        · intro i hi
          refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), ?_⟩
          split_ifs <;> simp [eqBitA, copyA, atomVars]
    · simp only [neqRules, List.mem_flatMap, List.mem_map, List.mem_range] at hρ
      obtain ⟨j, -, b, -, rfl⟩ := hρ
      refine ruleWF_mkRule rfl (by simp) ?_ ?_
      · intro φ hφ
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with (hφ | hφ) | rfl | rfl
        · exact good_trivA φ hφ
        · exact good_trivA φ hφ
        · exact good_eqBitA _ _
        · exact good_eqBitA _ _
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact covers_trivA fun φ hφ => by simp [hφ]
        · exact covers_trivA fun φ hφ => by simp [hφ]
    · simp only [transRules, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange,
        true_and] at hρ
      obtain ⟨d, -, rfl | ⟨i, rfl⟩⟩ := hρ
      · refine ruleWF_mkRule (by simp [Rel.nb]) (by simp [transBody]) (transBody_good d) ?_
        intro b hb
        simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
        rcases hb with rfl | rfl | ⟨i, rfl⟩
        · exact covers_relA (R := (Rel.succ : Rel k State)) (bs := [0, 1]) (by simp [transBody]) (by simp)
        · exact covers_relA (R := (Rel.moveIn (d.act tm).inputTape : Rel k State)) (bs := [2, 3]) (by simp [transBody]) (by simp)
        · unfold newHB
          split_ifs with h0
          · exact covers_relA (R := (Rel.ctl (some d.1) d.2.2.2 : Rel k State)) (bs := ctlBs k)
              (by simp [transBody]) (by simp [ctlBs])
          · rcases (show dir (d.act tm) i = 1 ∨ dir (d.act tm) i = -1 by
              rcases h : dir (d.act tm) i with _ | _ | _ <;> simp_all) with h1 | h1
            · exact covers_relA (R := (Rel.succ : Rel k State)) (bs := [hB i, h'B k i]) (by
                simp only [transBody, List.mem_append, List.mem_flatMap, List.mem_finRange,
                  true_and]
                exact Or.inr ⟨i, by simp [moveAtoms, h1]⟩) (by simp)
            · exact covers_relA (R := (Rel.succ : Rel k State)) (bs := [h'B k i, hB i]) (by
                simp only [transBody, List.mem_append, List.mem_flatMap, List.mem_finRange,
                  true_and]
                exact Or.inr ⟨i, by simp [moveAtoms, h1]⟩) (by simp)
      · refine ruleWF_mkRule rfl (by simp [transBody]) (transBody_good d) ?_
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact covers_relA (R := (Rel.succ : Rel k State)) (bs := [0, 1]) (by simp [transBody]) (by simp)
        · exact covers_relA (R := (Rel.ctl (some d.1) d.2.2.2 : Rel k State)) (bs := ctlBs k)
            (by simp [transBody]) (by simp [ctlBs])
    · simp only [inertiaRules, List.mem_map] at hρ
      obtain ⟨e, -, rfl⟩ := hρ
      refine ruleWF_mkRule rfl (by simp [inertiaRule]) ?_ ?_
      · intro φ hφ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl
        · exact good_relA rfl
        · exact good_relA (by rw [ctlBs_length]; rfl)
        · exact good_relA rfl
        · exact good_relA rfl
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact covers_relA (R := (Rel.succ : Rel k State)) (bs := [0, 1]) (by simp) (by simp)
        · exact covers_relA (R := (Rel.cell e.1 e.2.1 : Rel k State)) (bs := [0, 4]) (by simp)
            (by simp)
    · subst hρ
      refine ruleWF_mkRule rfl (by simp) ?_ (by simp)
      intro φ hφ
      simp only [List.mem_singleton] at hφ
      subst hφ
      exact good_relA (by rw [ctlBs_length]; rfl)

end

end FCProof.Lower
