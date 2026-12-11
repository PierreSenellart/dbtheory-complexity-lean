import Proof.HardDefs
import Proof.Semantics

/-!
# Correctness of the reduction from `TQBFCNF`
-/

open Turing.MultiTapeTM Problem Cslib.Logic.PL Cslib.Complexity

namespace Proof.Hard

/-! ### Syntax of the program -/

theorem length_roundVars (ps : List (ℕ × ℕ)) : (QBF.roundVars ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [QBF.roundVars] at ih ⊢; omega

theorem mem_posVars {i j : ℕ} : j ∈ posVars i ↔ 1 ≤ j ∧ j ≤ i := by
  simp only [posVars, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨j - 1, by omega, by omega⟩

theorem length_posVars (i : ℕ) : (posVars i).length = i := by simp [posVars]

theorem posVars_succ (i : ℕ) : posVars (i + 1) = posVars i ++ [i + 1] := by
  simp only [posVars, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem map_posVars (i : ℕ) (θ : ℕ → List ℕ) :
    (posVars i).map θ = (List.range i).map fun j => θ (j + 1) := by
  simp [posVars]

theorem mem_qRules {L n : ℕ} {ρ : Rule} :
    ρ ∈ qRules L n ↔ ∃ r < n, ρ = exRule (2 * r) ∨ ρ = allRule L (2 * r + 1) := by
  simp only [qRules, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]

theorem mem_clauseRules {xs : List ℕ} {ψ : CNF ℕ} {ρ : Rule} :
    ρ ∈ clauseRules xs ψ ↔ ∃ c, ∃ h : c < ψ.length, ∃ l ∈ ψ[c], ρ = litRule xs c l := by
  simp only [clauseRules, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨cl, c⟩, hp, l, hl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hp
    obtain ⟨hc, hcl⟩ := List.getElem?_eq_some_iff.1 hp
    exact ⟨c, hc, l, hcl ▸ hl, rfl⟩
  · rintro ⟨c, hc, l, hl, rfl⟩
    refine ⟨(ψ[c], c), ?_, l, hl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hc]

@[simp] theorem ansRule_headRel : ansRule.headRel = 0 := rfl
@[simp] theorem exRule_headRel (i : ℕ) : (exRule i).headRel = i + 1 := rfl
@[simp] theorem allRule_headRel (L i : ℕ) : (allRule L i).headRel = i + 1 := rfl
@[simp] theorem topRule_headRel (L m : ℕ) : (topRule L m).headRel = L + 1 := rfl
@[simp] theorem litRule_headRel (xs : List ℕ) (c : ℕ) (l : ℕ × Bool) :
    (litRule xs c l).headRel = xs.length + 2 + c := rfl

@[simp] theorem ansRule_headArgs : ansRule.headArgs = [] := rfl
@[simp] theorem exRule_headArgs (i : ℕ) : (exRule i).headArgs = posVars i := rfl
@[simp] theorem allRule_headArgs (L i : ℕ) : (allRule L i).headArgs = posVars i := rfl
@[simp] theorem topRule_headArgs (L m : ℕ) : (topRule L m).headArgs = posVars L := rfl
@[simp] theorem litRule_headArgs (xs : List ℕ) (c : ℕ) (l : ℕ × Bool) :
    (litRule xs c l).headArgs = posVars xs.length := rfl

@[simp] theorem ansRule_body : ansRule.body = [Atom.rel 1 []] := rfl
@[simp] theorem exRule_body (i : ℕ) :
    (exRule i).body = [Atom.rel (i + 2) (posVars (i + 1))] := rfl
@[simp] theorem allRule_body (L i : ℕ) : (allRule L i).body =
    [Atom.rel (i + 2) (posVars (i + 1)), Atom.eq (i + 1) [],
      Atom.rel (i + 2) (posVars i ++ [L + 1]), Atom.eq (L + 1) [Sym.term 0]] := rfl
@[simp] theorem topRule_body (L m : ℕ) : (topRule L m).body =
    triv L ++ (List.range m).map fun c => Atom.rel (L + 2 + c) (posVars L) := rfl
@[simp] theorem litRule_body (xs : List ℕ) (c : ℕ) (l : ℕ × Bool) : (litRule xs c l).body =
    triv xs.length ++ [Atom.eq (GeneralizedGeography.lastIdx xs l.1 + 1) (litPat l.2)] := rfl

section Program

variable (ps : List (ℕ × ℕ)) (ψ : CNF ℕ)

@[simp] theorem qbfProgram_rules : (qbfProgram ps ψ).rules =
    ansRule :: topRule (QBF.roundVars ps).length ψ.length ::
      qRules (QBF.roundVars ps).length ps.length ++ clauseRules (QBF.roundVars ps) ψ := rfl

@[simp] theorem qbfProgram_univVar : (qbfProgram ps ψ).univVar = 0 := rfl
@[simp] theorem qbfProgram_ans : (qbfProgram ps ψ).ans = 0 := rfl
@[simp] theorem qbfProgram_relations : (qbfProgram ps ψ).relations =
    rels (QBF.roundVars ps).length ψ.length := rfl

/-- Rules of the program with a given head symbol. -/
theorem mem_rules_head {ρ : Rule} (hρ : ρ ∈ (qbfProgram ps ψ).rules) :
    (ρ = ansRule) ∨ (ρ = topRule (QBF.roundVars ps).length ψ.length) ∨
      (∃ r < ps.length, ρ = exRule (2 * r) ∨
        ρ = allRule (QBF.roundVars ps).length (2 * r + 1)) ∨
      (∃ c, ∃ h : c < ψ.length, ∃ l ∈ ψ[c], ρ = litRule (QBF.roundVars ps) c l) := by
  rw [qbfProgram_rules] at hρ
  rcases List.mem_cons.1 hρ with h | hρ
  · exact .inl h
  rcases List.mem_cons.1 hρ with h | hρ
  · exact .inr (.inl h)
  rcases List.mem_append.1 hρ with h | h
  · exact .inr (.inr (.inl (mem_qRules.1 h)))
  · exact .inr (.inr (.inr (mem_clauseRules.1 h)))

end Program

end Proof.Hard

namespace Proof.Hard

/-! ### Values over the word `a` -/

/-- The word of a truth value. -/
def wordOf (b : Bool) : List ℕ := if b then [0] else []

theorem wordOf_injective : Function.Injective wordOf := by
  intro a b h; cases a <;> cases b <;> simp_all [wordOf]

theorem infix_zero {v : List ℕ} : v <:+: [0] ↔ v = [] ∨ v = [0] := by
  constructor
  · intro h
    exact List.sublist_singleton.1 h.sublist
  · rintro (rfl | rfl)
    · exact List.nil_infix
    · exact List.infix_refl _

theorem eq_wordOf_of_infix {v : List ℕ} (h : v <:+: [0]) : v = wordOf (decide (v = [0])) := by
  rcases infix_zero.1 h with rfl | rfl <;> simp [wordOf]

theorem wordOf_infix (b : Bool) : wordOf b <:+: [0] := by
  cases b
  · exact List.nil_infix
  · exact List.infix_refl _

@[simp] theorem applySubst_litPat (θ : ℕ → List ℕ) (b : Bool) :
    applySubst θ (litPat b) = wordOf b := by
  cases b <;> simp [applySubst, litPat, wordOf]

@[simp] theorem applySubst_var (θ : ℕ → List ℕ) (j : ℕ) : applySubst θ [Sym.var j] = θ j := by
  simp [applySubst]

theorem bodyOK_cons2 {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} {φ φ' : Atom}
    {b : List Atom} :
    BodyOK P w θ (φ :: φ' :: b) ↔ BodyOK P w θ [φ] ∧ BodyOK P w θ (φ' :: b) :=
  bodyOK_cons

theorem bodyOK_triv {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} (L : ℕ) :
    BodyOK P w θ (triv L) := by
  refine ⟨fun x α h => ?_, fun R ys h => ?_⟩
  · simp only [triv, List.mem_map, List.mem_range, Atom.eq.injEq] at h
    obtain ⟨j, -, rfl, rfl⟩ := h
    simp
  · simp [triv] at h

/-- The substitution of a list of truth values: position `j` is variable `j + 1`, and the
universe variable `0` and the extra variable `L + 1` hold `a`. -/
def θz (L : ℕ) (z : List Bool) (j : ℕ) : List ℕ :=
  if j = 0 ∨ j = L + 1 then [0] else wordOf (z.getD (j - 1) false)

theorem θz_infix (L : ℕ) (z : List Bool) (j : ℕ) : θz L z j <:+: [0] := by
  unfold θz
  split_ifs
  · exact List.infix_refl _
  · exact wordOf_infix _

theorem θz_succ {L : ℕ} (z : List Bool) {j : ℕ} (hj : j < L) :
    θz L z (j + 1) = wordOf (z.getD j false) := by
  simp [θz, show j ≠ L by omega]

theorem map_posVars_θz {L i : ℕ} {z : List Bool} (hz : z.length = i) (hi : i ≤ L) :
    (posVars i).map (θz L z) = z.map wordOf := by
  rw [map_posVars]
  apply List.ext_getElem (by simp [hz])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [θz_succ z (by simp at h1; omega)]
  have : j < z.length := by simpa using h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

theorem map_posVars_θz_append {L i : ℕ} {z : List Bool} (y : List Bool) (hz : z.length = i)
    (hi : i ≤ L) : (posVars i).map (θz L (z ++ y)) = z.map wordOf := by
  rw [map_posVars]
  apply List.ext_getElem (by simp [hz])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [θz_succ _ (by simp at h1; omega)]
  have : j < z.length := by simpa using h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this,
    List.getElem?_eq_getElem this]

/-- Reading the values of the positions from an image of `posVars`. -/
theorem getElem_of_map_posVars {i : ℕ} {z : List Bool} {θ : ℕ → List ℕ}
    (h : z.map wordOf = (posVars i).map θ) {j : ℕ} (hj : j < i) :
    θ (j + 1) = wordOf (z.getD j false) := by
  have hl : z.length = i := by simpa [length_posVars] using congrArg List.length h
  have := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, map_posVars] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa using hj)] at this
  simp only [Option.map_some, Option.some.injEq, List.getElem_range] at this
  rw [← this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < z.length)]

theorem map_posVars_eq_map_wordOf {i : ℕ} {θ : ℕ → List ℕ} (hθ : ∀ x, θ x <:+: [0]) :
    ∃ z : List Bool, z.length = i ∧ (posVars i).map θ = z.map wordOf := by
  refine ⟨(posVars i).map fun x => decide (θ x = [0]), by simp [length_posVars], ?_⟩
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => eq_wordOf_of_infix (hθ x)

end Proof.Hard

namespace Proof.Hard

section Derivations

variable {ps : List (ℕ × ℕ)} {ψ : CNF ℕ}

local notation "xs" => QBF.roundVars ps
local notation "PP" => qbfProgram ps ψ

theorem lastIdx_lt {v : ℕ} (hv : v ∈ xs) : GeneralizedGeography.lastIdx xs v < (QBF.roundVars ps).length := by
  have := List.length_pos_of_mem hv
  unfold GeneralizedGeography.lastIdx
  omega

theorem derived_lit (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) (c : ℕ) {z : List Bool}
    (hz : z.length = (QBF.roundVars ps).length) :
    Derived PP [0] ((QBF.roundVars ps).length + 2 + c) (z.map wordOf) ↔
      ∃ h : c < ψ.length, ∃ l ∈ ψ[c], z.getD (GeneralizedGeography.lastIdx xs l.1) false = l.2 := by
  rw [derived_iff]
  constructor
  · rintro ⟨ρ, hρ, hhead, θ, -, hθ, hbody, ht⟩
    rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r, hr, rfl | rfl⟩ | ⟨c', hc', l, hl, rfl⟩
    · simp only [ansRule_headRel] at hhead; omega
    · simp only [topRule_headRel] at hhead; omega
    · simp [length_roundVars] at hhead; omega
    · simp [length_roundVars] at hhead; omega
    · simp only [litRule_headRel] at hhead
      obtain rfl : c' = c := by omega
      refine ⟨hc', l, hl, ?_⟩
      simp only [litRule_body, bodyOK_append, bodyOK_eq, applySubst_litPat] at hbody
      simp only [litRule_headArgs] at ht
      have hlt := lastIdx_lt (hclosed _ (List.getElem_mem hc') _ hl)
      rw [getElem_of_map_posVars ht hlt] at hbody
      exact wordOf_injective hbody.2
  · rintro ⟨hc, l, hl, hzl⟩
    refine ⟨litRule xs c l, ?_, rfl, θz (QBF.roundVars ps).length z, ?_, θz_infix _ _, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (mem_clauseRules.2 ⟨c, hc, l, hl, rfl⟩)))
    · simp [θz]
    · simp only [litRule_body, bodyOK_append, bodyOK_eq, applySubst_litPat]
      refine ⟨bodyOK_triv _, ?_⟩
      rw [θz_succ z (lastIdx_lt (hclosed _ (List.getElem_mem hc) _ hl)), hzl]
    · simp only [litRule_headArgs]
      exact (map_posVars_θz hz le_rfl).symm

theorem derived_top {z : List Bool}
    (hz : z.length = (QBF.roundVars ps).length) :
    Derived PP [0] ((QBF.roundVars ps).length + 1) (z.map wordOf) ↔
      ∀ c < ψ.length, Derived PP [0] ((QBF.roundVars ps).length + 2 + c) (z.map wordOf) := by
  rw [derived_iff]
  constructor
  · rintro ⟨ρ, hρ, hhead, θ, -, hθ, hbody, ht⟩
    rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r, hr, rfl | rfl⟩ | ⟨c', hc', l, hl, rfl⟩
    · simp at hhead
    · intro c hc
      simp only [topRule_body, bodyOK_append] at hbody
      simp only [topRule_headArgs] at ht
      rw [ht]
      exact hbody.2.2 _ _ (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)
    · simp [length_roundVars] at hhead; omega
    · simp [length_roundVars] at hhead; omega
    · simp only [litRule_headRel] at hhead; omega
  · intro h
    refine ⟨topRule (QBF.roundVars ps).length ψ.length, ?_, rfl, θz (QBF.roundVars ps).length z, ?_, θz_infix _ _, ?_, ?_⟩
    · simp
    · simp [θz]
    · simp only [topRule_body, bodyOK_append]
      refine ⟨bodyOK_triv _, fun x α hx => ?_, fun R ys hx => ?_⟩
      · simp at hx
      · simp only [List.mem_map, List.mem_range, Atom.rel.injEq] at hx
        obtain ⟨c, hc, rfl, rfl⟩ := hx
        rw [map_posVars_θz hz le_rfl]
        exact h c hc
    · simp only [topRule_headArgs]
      exact (map_posVars_θz hz le_rfl).symm

theorem derived_ex {r : ℕ} (hr : r < ps.length) {z : List Bool} (hz : z.length = 2 * r) :
    Derived PP [0] (2 * r + 1) (z.map wordOf) ↔
      ∃ b, Derived PP [0] (2 * r + 2) ((z ++ [b]).map wordOf) := by
  have hL := length_roundVars ps
  rw [derived_iff]
  constructor
  · rintro ⟨ρ, hρ, hhead, θ, -, hθ, hbody, ht⟩
    rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r', hr', rfl | rfl⟩ | ⟨c', hc', l, hl, rfl⟩
    · simp at hhead
    · simp at hhead; omega
    · simp only [exRule_headRel] at hhead
      obtain rfl : r' = r := by omega
      simp only [exRule_body, bodyOK_rel] at hbody
      simp only [exRule_headArgs] at ht
      refine ⟨decide (θ (2 * r' + 1) = [0]), ?_⟩
      rw [posVars_succ, List.map_append, ← ht] at hbody
      rw [List.map_append]
      simpa only [List.map_cons, List.map_nil, ← eq_wordOf_of_infix (hθ _)] using hbody
    · simp at hhead; omega
    · simp only [litRule_headRel] at hhead; omega
  · rintro ⟨b, h⟩
    refine ⟨exRule (2 * r), ?_, rfl, θz (QBF.roundVars ps).length (z ++ [b]), ?_, θz_infix _ _, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_qRules.2 ⟨r, hr, .inl rfl⟩)))
    · simp [θz]
    · simp only [exRule_body, bodyOK_rel]
      rw [map_posVars_θz (by simp [hz]) (by omega)]
      exact h
    · simp only [exRule_headArgs]
      exact (map_posVars_θz_append _ hz (by omega)).symm

theorem derived_all {r : ℕ} (hr : r < ps.length) {z : List Bool} (hz : z.length = 2 * r + 1) :
    Derived PP [0] (2 * r + 2) (z.map wordOf) ↔
      Derived PP [0] (2 * r + 3) ((z ++ [false]).map wordOf) ∧
        Derived PP [0] (2 * r + 3) ((z ++ [true]).map wordOf) := by
  have hL := length_roundVars ps
  rw [derived_iff]
  constructor
  · rintro ⟨ρ, hρ, hhead, θ, -, hθ, hbody, ht⟩
    rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r', hr', rfl | rfl⟩ | ⟨c', hc', l, hl, rfl⟩
    · simp at hhead
    · simp at hhead; omega
    · simp at hhead; omega
    · simp only [allRule_headRel] at hhead
      obtain rfl : r' = r := by omega
      simp only [allRule_body] at hbody
      rw [bodyOK_cons2, bodyOK_cons2, bodyOK_cons2] at hbody
      obtain ⟨h1, h2, h3, h4⟩ := hbody
      simp only [bodyOK_rel, bodyOK_eq] at h1 h2 h3 h4
      simp only [allRule_headArgs] at ht
      simp [applySubst] at h2 h4
      rw [posVars_succ, List.map_append, ← ht] at h1
      rw [List.map_append, ← ht] at h3
      refine ⟨?_, ?_⟩
      · simpa [wordOf, h2] using h1
      · simpa [wordOf, h4] using h3
    · simp only [litRule_headRel] at hhead; omega
  · rintro ⟨hf, ht⟩
    refine ⟨allRule (QBF.roundVars ps).length (2 * r + 1), ?_, rfl,
      θz (QBF.roundVars ps).length z, ?_, θz_infix _ _, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_qRules.2 ⟨r, hr, .inr rfl⟩)))
    · simp [θz]
    · simp only [allRule_body]
      rw [bodyOK_cons2, bodyOK_cons2, bodyOK_cons2]
      simp only [bodyOK_rel, bodyOK_eq]
      have e1 : θz (QBF.roundVars ps).length z (2 * r + 1 + 1) = [] := by
        rw [θz_succ _ (by omega)]
        simp [wordOf, List.getD_eq_getElem?_getD, hz]
      have e2 : θz (QBF.roundVars ps).length z ((QBF.roundVars ps).length + 1) = [0] := by
        simp [θz]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [posVars_succ, List.map_append, map_posVars_θz hz (by omega)]
        simpa [e1, wordOf] using hf
      · simp [applySubst, e1]
      · rw [List.map_append, map_posVars_θz hz (by omega)]
        simpa [e2, wordOf] using ht
      · simp [applySubst, e2]
    · simp only [allRule_headArgs]
      exact (map_posVars_θz hz (by omega)).symm

theorem derived_ans :
    Derived PP [0] 0 [] ↔ Derived PP [0] 1 [] := by
  rw [derived_iff]
  constructor
  · rintro ⟨ρ, hρ, hhead, θ, -, hθ, hbody, ht⟩
    rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r', hr', rfl | rfl⟩ | ⟨c', hc', l, hl, rfl⟩
    · simpa using hbody
    · simp at hhead
    · simp at hhead
    · simp at hhead
    · simp only [litRule_headRel] at hhead; omega
  · intro h
    refine ⟨ansRule, List.mem_cons_self, rfl, θz (QBF.roundVars ps).length [], ?_,
      θz_infix _ _, ?_, rfl⟩
    · simp [θz]
    · simpa using h

end Derivations

end Proof.Hard

namespace Proof.Hard

/-! ### The quantifier prefix -/

/-- The quantifiers of rounds: `true` for existential, `false` for universal. -/
def qlist (ps : List (ℕ × ℕ)) : List (Bool × ℕ) := ps.flatMap fun p => [(true, p.1), (false, p.2)]

/-- One quantifier. -/
def qstep (kv : Bool × ℕ) (φ : QBF ℕ) : QBF ℕ := if kv.1 then .ex kv.2 φ else .all kv.2 φ

theorem rounds_eq (ps : List (ℕ × ℕ)) (φ : QBF ℕ) :
    QBF.rounds ps φ = (qlist ps).foldr qstep φ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [QBF.rounds, List.foldr_cons, qlist, List.flatMap_cons, List.foldr_append] at ih ⊢
    rw [ih]
    rfl

theorem map_snd_qlist (ps : List (ℕ × ℕ)) : (qlist ps).map Prod.snd = QBF.roundVars ps := by
  simp [qlist, QBF.roundVars, List.map_flatMap]

theorem qlist_drop (ps : List (ℕ × ℕ)) (r : ℕ) : (qlist ps).drop (2 * r) = qlist (ps.drop r) := by
  induction ps generalizing r with
  | nil => simp [qlist]
  | cons p ps ih =>
    cases r with
    | zero => simp
    | succ r =>
      have : 2 * (r + 1) = 2 * r + 1 + 1 := by ring
      simp only [qlist, List.flatMap_cons, List.cons_append, List.nil_append, this,
        List.drop_succ_cons, List.drop_succ_cons] at ih ⊢
      exact ih r

theorem qlist_drop_eq {ps : List (ℕ × ℕ)} {r : ℕ} (hr : r < ps.length) :
    (qlist ps).drop (2 * r) = (true, ps[r].1) :: (false, ps[r].2) :: (qlist ps).drop (2 * r + 2) := by
  rw [qlist_drop, show 2 * r + 2 = 2 * (r + 1) by ring, qlist_drop, List.drop_eq_getElem_cons hr]
  simp only [qlist, List.flatMap_cons, List.cons_append, List.nil_append]

theorem roundVars_drop_eq {ps : List (ℕ × ℕ)} {r : ℕ} (hr : r < ps.length) :
    (QBF.roundVars ps).drop (2 * r) =
      ps[r].1 :: ps[r].2 :: (QBF.roundVars ps).drop (2 * r + 2) := by
  rw [← map_snd_qlist, ← List.map_drop, qlist_drop_eq hr, ← List.map_drop]
  rfl

theorem take_succ_of_drop {l : List ℕ} {k : ℕ} {a : ℕ} {t : List ℕ} (h : l.drop k = a :: t) :
    l.take (k + 1) = l.take k ++ [a] := by
  rw [List.take_add, h]
  rfl

theorem updates_append (σ : ℕ → Bool) (vs : List ℕ) (bs : List Bool)
    (h : vs.length = bs.length) (v : ℕ) (b : Bool) :
    QBF.updates σ (vs ++ [v]) (bs ++ [b]) = Function.update (QBF.updates σ vs bs) v b := by
  induction vs generalizing σ bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x vs ih =>
    cases bs with
    | nil => simp at h
    | cons c bs =>
      simp only [List.cons_append, QBF.updates]
      exact ih _ bs (by simpa using h)

section Value

variable (ps : List (ℕ × ℕ)) (ψ : CNF ℕ)

/-- The value of the formula after position `i`, under the values `z` of the positions before. -/
def V (i : ℕ) (z : List Bool) : Bool :=
  (((qlist ps).drop i).foldr qstep (QBF.ofCNF ψ)).eval
    (QBF.updates (fun _ => false) ((QBF.roundVars ps).take i) z)

theorem V_ex {r : ℕ} (hr : r < ps.length) {z : List Bool} (hz : z.length = 2 * r) :
    V ps ψ (2 * r) z = (V ps ψ (2 * r + 1) (z ++ [false]) || V ps ψ (2 * r + 1) (z ++ [true])) := by
  have hd := qlist_drop_eq hr
  have hd1 : (qlist ps).drop (2 * r + 1) = (false, ps[r].2) :: (qlist ps).drop (2 * r + 2) := by
    rw [show 2 * r + 1 = 2 * r + 1 by rfl, ← List.drop_drop, hd]; rfl
  have ht := take_succ_of_drop (roundVars_drop_eq hr)
  have hlen : ((QBF.roundVars ps).take (2 * r)).length = z.length := by
    simp [length_roundVars, hz]; omega
  simp only [V, hd, ← hd1, List.foldr_cons, qstep, ite_true, ht, updates_append _ _ _ hlen]
  rfl

theorem V_all {r : ℕ} (hr : r < ps.length) {z : List Bool} (hz : z.length = 2 * r + 1) :
    V ps ψ (2 * r + 1) z =
      (V ps ψ (2 * r + 2) (z ++ [false]) && V ps ψ (2 * r + 2) (z ++ [true])) := by
  have hd := qlist_drop_eq hr
  have hd1 : (qlist ps).drop (2 * r + 1) = (false, ps[r].2) :: (qlist ps).drop (2 * r + 2) := by
    rw [← List.drop_drop, hd]; rfl
  have hv : (QBF.roundVars ps).drop (2 * r + 1) =
      ps[r].2 :: (QBF.roundVars ps).drop (2 * r + 2) := by
    rw [← List.drop_drop, roundVars_drop_eq hr]; rfl
  have ht := take_succ_of_drop hv
  have hlen : ((QBF.roundVars ps).take (2 * r + 1)).length = z.length := by
    simp [length_roundVars, hz]; omega
  simp only [V, hd1, List.foldr_cons, qstep, Bool.false_eq_true, ite_false,
    show 2 * r + 2 = 2 * r + 1 + 1 by rfl, ht, updates_append _ _ _ hlen]
  rfl

end Value

end Proof.Hard

namespace Proof.Hard

section Main

variable {ps : List (ℕ × ℕ)} {ψ : CNF ℕ}

theorem V_last {z : List Bool} (hz : z.length = (QBF.roundVars ps).length) :
    V ps ψ (QBF.roundVars ps).length z =
      CNF.eval (QBF.updates (fun _ => false) (QBF.roundVars ps) z) ψ := by
  have : (qlist ps).drop (QBF.roundVars ps).length = [] := by
    rw [← map_snd_qlist]; simp
  simp only [V, this, List.foldr_nil, QBF.eval_ofCNF, List.take_length]

theorem derived_iff_V (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) :
    ∀ d i, i + d = (QBF.roundVars ps).length → ∀ z : List Bool, z.length = i →
      (Derived (qbfProgram ps ψ) [0] (i + 1) (z.map wordOf) ↔ V ps ψ i z = true) := by
  have hL := length_roundVars ps
  intro d
  induction d with
  | zero =>
    intro i hi z hz
    simp only [Nat.add_zero] at hi
    subst hi
    rw [derived_top hz, V_last hz]
    simp only [derived_lit hclosed _ hz, CNF.eval, List.all_eq_true, Clause.eval,
      List.any_eq_true, Literal.eval, beq_iff_eq]
    constructor
    · intro h cl hcl
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcl
      obtain ⟨_, l, hl, hzl⟩ := h c hc
      refine ⟨l, hl, ?_⟩
      rw [GeneralizedGeography.updates_eq_getD_lastIdx _ _ _ hz _
        (hclosed _ (List.getElem_mem hc) _ hl), hzl]
    · intro h c hc
      obtain ⟨l, hl, hzl⟩ := h _ (List.getElem_mem hc)
      refine ⟨hc, l, hl, ?_⟩
      rw [← hzl, GeneralizedGeography.updates_eq_getD_lastIdx _ _ _ hz _
        (hclosed _ (List.getElem_mem hc) _ hl)]
  | succ d ih =>
    intro i hi z hz
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' i
    · have hr : r < ps.length := by omega
      rw [derived_ex hr hz, V_ex ps ψ hr hz]
      simp only [Bool.or_eq_true]
      have h1 := ih (2 * r + 1) (by omega) (z ++ [false]) (by simp [hz])
      have h2 := ih (2 * r + 1) (by omega) (z ++ [true]) (by simp [hz])
      constructor
      · rintro ⟨b, hb⟩
        cases b
        · exact .inl (h1.1 hb)
        · exact .inr (h2.1 hb)
      · rintro (hb | hb)
        · exact ⟨false, h1.2 hb⟩
        · exact ⟨true, h2.2 hb⟩
    · have hr : r < ps.length := by omega
      rw [derived_all hr hz, V_all ps ψ hr hz]
      simp only [Bool.and_eq_true]
      have h1 := ih (2 * r + 2) (by omega) (z ++ [false]) (by simp [hz])
      have h2 := ih (2 * r + 2) (by omega) (z ++ [true]) (by simp [hz])
      rw [← h1, ← h2]

theorem accepts_qbfProgram_iff (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) :
    Accepts (qbfProgram ps ψ) [0] ↔
      (QBF.rounds ps (QBF.ofCNF ψ)).eval (fun _ => false) = true := by
  have h := derived_iff_V hclosed (QBF.roundVars ps).length 0 (by simp) [] rfl
  simp only [List.map_nil, Nat.zero_add] at h
  rw [Accepts, qbfProgram_ans, derived_ans, h, V, rounds_eq]
  rfl

end Main

end Proof.Hard

namespace Proof.Hard

/-! ### Well-formedness and linearity -/

theorem mem_rels {L m R a : ℕ} : (R, a) ∈ rels L m ↔
    (R = 0 ∧ a = 0) ∨ (∃ i ≤ L, R = i + 1 ∧ a = i) ∨ (∃ c < m, R = L + 2 + c ∧ a = L) := by
  simp only [rels, List.cons_append, List.mem_cons, Prod.mk.injEq, List.mem_append,
    List.mem_map, List.mem_range]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨i, hi, h1, h2⟩ | ⟨c, hc, h1, h2⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨i, by omega, h1.symm, h2.symm⟩)
    · exact .inr (.inr ⟨c, hc, h1.symm, h2.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨i, hi, h1, h2⟩ | ⟨c, hc, h1, h2⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨i, by omega, h1.symm, h2.symm⟩)
    · exact .inr (.inr ⟨c, hc, h1.symm, h2.symm⟩)

theorem nodup_rels (L m : ℕ) : ((rels L m).map Prod.fst).Nodup := by
  simp only [rels, List.cons_append, List.map_cons, List.map_append, List.map_map]
  refine List.Nodup.cons ?_ ?_
  · simp only [List.mem_append, List.mem_map, List.mem_range, Function.comp_apply, not_or,
      not_exists, not_and]
    exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩
  · refine List.Nodup.append ?_ ?_ ?_
    · exact (List.nodup_range).map fun a b h => by simpa using h
    · exact (List.nodup_range).map fun a b h => by simp only [Function.comp_apply] at h; omega
    · simp only [List.disjoint_left, List.mem_map, List.mem_range, Function.comp_apply]
      rintro _ ⟨i, hi, rfl⟩ ⟨c, hc, h⟩
      omega

theorem atomWF_triv {k : ℕ} {rels' : List (ℕ × ℕ)} {L : ℕ} :
    ∀ φ ∈ triv L, AtomWF k rels' φ := by
  intro φ hφ
  simp only [triv, List.mem_map, List.mem_range] at hφ
  obtain ⟨j, -, rfl⟩ := hφ
  intro a ha
  simp at ha

theorem mem_vars_triv {L x : ℕ} (hx : x ≤ L) : ∃ φ ∈ triv L, x ∈ φ.vars :=
  ⟨Atom.eq x [Sym.var x], List.mem_map.2 ⟨x, List.mem_range.2 (by omega), rfl⟩, by
    simp [Atom.vars]⟩

theorem isBooleanProgram_qbfProgram (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) :
    IsBooleanProgram 1 (qbfProgram ps ψ) := by
  have hL := length_roundVars ps
  refine ⟨nodup_rels _ _, mem_rels.2 (.inl ⟨rfl, rfl⟩), fun ρ hρ => ?_⟩
  simp only [qbfProgram_relations]
  rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r, hr, rfl | rfl⟩ | ⟨c, hc, l, hl, rfl⟩
  · refine ⟨mem_rels.2 (.inl ⟨rfl, rfl⟩), by simp, by simp, ?_⟩
    simp only [ansRule_body, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ rfl
    exact mem_rels.2 (.inr (.inl ⟨0, by omega, rfl, rfl⟩))
  · refine ⟨mem_rels.2 (.inr (.inl ⟨_, le_rfl, rfl, by simp [length_posVars]⟩)), by simp [triv],
      fun x hx => ?_, fun φ hφ => ?_⟩
    · obtain ⟨φ, h1, h2⟩ := mem_vars_triv (L := (QBF.roundVars ps).length)
        (x := x) (by simp [mem_posVars] at hx; omega)
      exact ⟨φ, by simp [h1], h2⟩
    · simp only [topRule_body, List.mem_append] at hφ
      rcases hφ with h | h
      · exact atomWF_triv _ h
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨c, hc, rfl⟩ := h
        exact mem_rels.2 (.inr (.inr ⟨c, hc, rfl, by simp [length_posVars]⟩))
  · refine ⟨mem_rels.2 (.inr (.inl ⟨2 * r, by omega, rfl, by simp [length_posVars]⟩)), by simp,
      fun x hx => ⟨_, List.mem_cons_self, ?_⟩, fun φ hφ => ?_⟩
    · simp only [exRule_headArgs, mem_posVars] at hx
      simp [Atom.vars, mem_posVars]; omega
    · simp only [exRule_body, List.mem_cons, List.not_mem_nil, or_false] at hφ
      subst hφ
      exact mem_rels.2 (.inr (.inl ⟨2 * r + 1, by omega, rfl, by simp [length_posVars]⟩))
  · refine ⟨mem_rels.2 (.inr (.inl ⟨2 * r + 1, by omega, rfl, by simp [length_posVars]⟩)),
      by simp, fun x hx => ⟨_, List.mem_cons_self, ?_⟩, fun φ hφ => ?_⟩
    · simp only [allRule_headArgs, mem_posVars] at hx
      simp [Atom.vars, mem_posVars]; omega
    · simp only [allRule_body, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · exact mem_rels.2 (.inr (.inl ⟨2 * r + 2, by omega, rfl, by simp [length_posVars]⟩))
      · intro a ha; simp at ha
      · exact mem_rels.2 (.inr (.inl ⟨2 * r + 2, by omega, rfl, by simp [length_posVars]⟩))
      · intro a ha; simp at ha; omega
  · refine ⟨mem_rels.2 (.inr (.inr ⟨c, hc, rfl, by simp [length_posVars]⟩)), by simp [triv],
      fun x hx => ?_, fun φ hφ => ?_⟩
    · obtain ⟨φ, h1, h2⟩ := mem_vars_triv (L := (QBF.roundVars ps).length)
        (x := x) (by simp [mem_posVars] at hx; omega)
      exact ⟨φ, by simp [h1], h2⟩
    · simp only [litRule_body, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with h | rfl
      · exact atomWF_triv _ h
      · intro a ha
        cases h : l.2 <;> simp [litPat, h] at ha
        omega

/-- The rank of a relation symbol, decreasing along dependencies. -/
def rk (L R : ℕ) : ℕ := if R = 0 then L + 5 else L + 3 - R

theorem rk_lt_of_dependsOn {ps : List (ℕ × ℕ)} {ψ : CNF ℕ} {R R' : ℕ}
    (h : DependsOn (qbfProgram ps ψ) R R') :
    rk (QBF.roundVars ps).length R' < rk (QBF.roundVars ps).length R := by
  have hL := length_roundVars ps
  obtain ⟨ρ, hρ, rfl, ys, hys⟩ := h
  rcases mem_rules_head ps ψ hρ with rfl | rfl | ⟨r, hr, rfl | rfl⟩ | ⟨c, hc, l, hl, rfl⟩
  · simp only [ansRule_body, List.mem_cons, List.not_mem_nil, or_false, Atom.rel.injEq] at hys
    obtain ⟨rfl, -⟩ := hys
    simp [rk]
  · simp only [topRule_body, List.mem_append, List.mem_map, List.mem_range, Atom.rel.injEq] at hys
    rcases hys with h | ⟨c, hc, rfl, -⟩
    · simp [triv] at h
    · simp only [rk, topRule_headRel]; split_ifs <;> first | contradiction | omega
  · simp only [exRule_body, List.mem_cons, List.not_mem_nil, or_false, Atom.rel.injEq] at hys
    obtain ⟨rfl, -⟩ := hys
    simp only [rk, exRule_headRel]; split_ifs <;> first | contradiction | omega
  · simp only [allRule_body, List.mem_cons, List.not_mem_nil, or_false, Atom.rel.injEq,
      reduceCtorEq, false_or] at hys
    rcases hys with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · simp only [rk, allRule_headRel]; split_ifs <;> first | contradiction | omega
  · simp only [litRule_body, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq] at hys
    simp [triv] at hys

theorem isLinear_qbfProgram (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) : IsLinear (qbfProgram ps ψ) := by
  have htg : ∀ a b, Relation.TransGen (DependsOn (qbfProgram ps ψ)) a b →
      rk (QBF.roundVars ps).length b < rk (QBF.roundVars ps).length a := by
    intro a b h
    induction h with
    | single h => exact rk_lt_of_dependsOn h
    | tail _ h ih => exact (rk_lt_of_dependsOn h).trans ih
  intro ρ _ i j hi hj h1 _
  exfalso
  revert h1
  generalize ρ.body[i] = φ
  cases φ with
  | eq _ _ => exact id
  | rel R _ =>
    rintro ⟨h1, h2⟩
    exact absurd ((htg _ _ h1).trans (htg _ _ h2)) (lt_irrefl _)

end Proof.Hard

namespace Proof.Hard

/-- The fixed word `a` over the alphabet `{0}`. -/
def q0 : Param := ⟨1, [0]⟩

theorem q0_w : q0.w = [0] := rfl

theorem not_accepts_emptyProgram (w : List ℕ) : ¬ Accepts emptyProgram w := by
  intro h
  rw [Accepts, derived_iff] at h
  obtain ⟨ρ, hρ, -⟩ := h
  simp [emptyProgram, progOfTuple] at hρ

theorem reduce_correct (x : List (ℕ × ℕ) × CNF ℕ) :
    x ∈ TQBFCNF ↔ reduce x ∈ {i | IsYes q0 i} := by
  obtain ⟨ps, ψ⟩ := x
  simp only [TQBFCNF, TQBF, Set.mem_ofPred_eq, reduce, IsYes, q0_w]
  split_ifs with h
  · have hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using h
    rw [accepts_qbfProgram_iff hclosed]
    have hc := (QBF.closed_rounds_ofCNF_iff ps ψ).2 hclosed
    exact ⟨fun h' => ⟨isBooleanProgram_qbfProgram _ _, isLinear_qbfProgram _ _, h'.2⟩,
      fun h' => ⟨hc, h'.2.2⟩⟩
  · refine iff_of_false (fun h' => h ?_) fun h' => not_accepts_emptyProgram _ h'.2.2
    have := (QBF.closed_rounds_ofCNF_iff ps ψ).1 h'.1
    simpa only [List.all_eq_true, decide_eq_true_eq] using this

/-- **Expression complexity of linear FC-Datalog is `PSPACE`-hard**, already for the word `a`. -/
theorem pspaceHard : PSPACEHard Spec.enc {i | IsYes q0 i} :=
  TQBFCNF_pspaceHard.trans ⟨reduce, reduce_pt, reduce_correct⟩

end Proof.Hard
