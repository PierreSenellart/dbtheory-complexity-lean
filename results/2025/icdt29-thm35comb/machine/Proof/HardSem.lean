import Proof.Basic
import Proof.HardDefs

/-!
# Correctness of the reduction from `TQBFCNF`
-/

open Problem ProofBasic Cslib.Complexity Cslib.Logic.PL

namespace Hard

/-! ### Words over the one-letter word -/

/-- A truth value as a factor of the word `a` (the letter `0`). -/
def encB (b : Bool) : Word := if b then [0] else []

theorem encB_injective : Function.Injective encB := by
  intro a b h; cases a <;> cases b <;> simp_all [encB]

theorem infix_single {s : Word} : s <:+: [0] ↔ s = [] ∨ s = [0] := by
  constructor
  · rintro ⟨l₁, l₂, h⟩
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hl
    rcases s with _ | ⟨a, s⟩
    · exact Or.inl rfl
    · right
      have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      have h2 : s = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      have h3 : l₂ = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      subst h1 h2 h3
      simpa using h
  · rintro (rfl | rfl)
    · exact List.nil_infix
    · exact List.infix_refl _

theorem encB_infix (b : Bool) : encB b <:+: [0] := by
  cases b <;> simp [encB]

theorem eq_encB {s : Word} (h : s <:+: [0]) : s = encB (decide (s = [0])) := by
  rcases infix_single.1 h with rfl | rfl <;> simp [encB]

/-- The substitution of an assignment `z` of the variables `1, 2, …`. -/
def thetaOf (z : List Bool) (v : ℕ) : Word := if v = 0 then [0] else encB (z.getD (v - 1) false)

theorem thetaOf_infix (z : List Bool) (v : ℕ) : thetaOf z v <:+: [0] := by
  unfold thetaOf; split
  · exact List.infix_refl _
  · exact encB_infix _

theorem mem_vars {j v : ℕ} : v ∈ vars j ↔ 1 ≤ v ∧ v ≤ j := by
  simp only [vars, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨v - 1, by omega, by omega⟩

theorem vars_succ (j : ℕ) : vars (j + 1) = vars j ++ [j + 1] := by
  simp [vars, List.range_succ]

theorem length_vars (j : ℕ) : (vars j).length = j := by simp [vars]

theorem map_vars_thetaOf (z : List Bool) : ∀ k, k ≤ z.length →
    (vars k).map (thetaOf z) = (z.take k).map encB
  | 0, _ => by simp [vars]
  | k + 1, hk => by
    rw [vars_succ, List.map_append, map_vars_thetaOf z k (by omega), List.take_add_one]
    simp only [List.map_cons, List.map_nil, thetaOf, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, List.map_append]
    congr 1
    rw [List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < z.length by omega)]

theorem map_vars_thetaOf_length (z : List Bool) :
    (vars z.length).map (thetaOf z) = z.map encB := by
  rw [map_vars_thetaOf z _ le_rfl, List.take_length]

/-- The assignment read off a substitution on the variables `1, …, k`. -/
def zOf (θ : ℕ → Word) (k : ℕ) : List Bool := (List.range k).map fun i => decide (θ (i + 1) = [0])

theorem length_zOf (θ : ℕ → Word) (k : ℕ) : (zOf θ k).length = k := by simp [zOf]

theorem map_vars_eq_zOf {θ : ℕ → Word} {k : ℕ} (h : ∀ v ∈ vars k, θ v <:+: [0]) :
    (vars k).map θ = (zOf θ k).map encB := by
  simp only [vars, zOf, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp_apply]
  exact eq_encB (h _ (by simp only [vars, List.mem_map]; exact ⟨i, hi, rfl⟩))

theorem map_encB_inj {a b : List Bool} (h : a.map encB = b.map encB) : a = b :=
  List.map_injective_iff.2 encB_injective h


/-! ### The rules of the program -/

section Rules

variable {xs : List ℕ} {ψ : CNF ℕ}

theorem quantRule_headRel (N j : ℕ) : (quantRule N j).headRel = j := by
  unfold quantRule; split <;> rfl

theorem mem_clauseRules {r : Rule} :
    r ∈ clauseRules xs ψ ↔ ∃ i, ∃ h : i < ψ.length, ∃ l ∈ ψ[i], r = litRule xs i l := by
  simp only [clauseRules, clauseRulesOf, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨c, i⟩, hci, l, hl, rfl⟩
    obtain ⟨hi, rfl⟩ : ∃ h : i < ψ.length, ψ[i] = c := by
      rw [List.mem_zipIdx_iff_getElem?] at hci
      simpa using List.getElem?_eq_some_iff.1 hci
    exact ⟨i, hi, l, hl, rfl⟩
  · rintro ⟨i, hi, l, hl, rfl⟩
    exact ⟨(ψ[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), l, hl, rfl⟩

theorem mem_rules {r : Rule} : r ∈ (program xs ψ).rules ↔
    (∃ j < xs.length, r = quantRule xs.length j) ∨ r = matrixRule xs.length ψ.length ∨
      ∃ i, ∃ h : i < ψ.length, ∃ l ∈ ψ[i], r = litRule xs i l := by
  simp only [program, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    mem_clauseRules]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl | h)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  · rintro (⟨j, hj, rfl⟩ | rfl | h)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- The rules with head relation `R`. -/
theorem rules_head {r : Rule} (hr : r ∈ (program xs ψ).rules) :
    (r.headRel < xs.length ∧ r = quantRule xs.length r.headRel) ∨
      (r.headRel = xs.length ∧ r = matrixRule xs.length ψ.length) ∨
      ∃ i, ∃ h : i < ψ.length, r.headRel = xs.length + 1 + i ∧ ∃ l ∈ ψ[i], r = litRule xs i l := by
  rcases mem_rules.1 hr with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, l, hl, rfl⟩
  · left; rw [quantRule_headRel]; exact ⟨hj, rfl⟩
  · right; left; exact ⟨rfl, rfl⟩
  · right; right; exact ⟨i, hi, rfl, l, hl, rfl⟩

end Rules

/-! ### The clause relations -/

section Claims

open GeneralizedGeography

variable {xs : List ℕ} {ψ : CNF ℕ}

/-- The assignment of the formula variables read from the positions of the quantifier prefix. -/
def σ (xs : List ℕ) (z : List Bool) (x : ℕ) : Bool := z.getD (lastIdx xs x) false

theorem lastIdx_lt' {x : ℕ} (hx : x ∈ xs) : lastIdx xs x < xs.length := by
  have := List.length_pos_of_mem hx
  unfold lastIdx
  omega

theorem getD_zOf {θ : ℕ → Word} {k i : ℕ} (hi : i < k) :
    (zOf θ k).getD i false = decide (θ (i + 1) = [0]) := by
  simp [zOf, List.getD_eq_getElem?_getD, hi]

theorem getD_thetaOf {z : List Bool} {i : ℕ} :
    thetaOf z (i + 1) = encB (z.getD i false) := by
  simp [thetaOf]

theorem mem_domAtoms_vars {N v : ℕ} (hv : v ∈ vars N) :
    Atom.eq v [.var v] ∈ domAtoms N := by
  simp only [domAtoms, List.mem_cons, List.mem_map]
  exact Or.inr ⟨v, hv, rfl⟩

/-- Every atom of `domAtoms` holds under a substitution. -/
theorem domAtoms_eq {N : ℕ} {x : ℕ} {α : Pattern} (h : Atom.eq x α ∈ domAtoms N) :
    α = [.var x] := by
  simp only [domAtoms, List.mem_cons, List.mem_map, Atom.eq.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨v, -, rfl, rfl⟩ <;> rfl

theorem not_rel_domAtoms {N R : ℕ} {ys : List ℕ} : Atom.rel R ys ∉ domAtoms N := by
  simp [domAtoms]

theorem vars_domAtoms {N x : ℕ} {φ : Atom} (hφ : φ ∈ domAtoms N) (hx : x ∈ φ.vars) :
    x = 0 ∨ x ∈ vars N := by
  simp only [domAtoms, List.mem_cons, List.mem_map] at hφ
  rcases hφ with rfl | ⟨v, hv, rfl⟩
  · left; simpa [Atom.vars, patternVars] using hx
  · right; simp only [Atom.vars, patternVars, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    exact hx ▸ hv

theorem applySubst_lit (θ : ℕ → Word) (b : Bool) :
    applySubst θ (if b then [.term 0] else []) = encB b := by
  cases b <;> simp [encB]

theorem derives_clause (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) {i : ℕ} (hi : i < ψ.length)
    {t : List Word} :
    Derives (program xs ψ) [0] (xs.length + 1 + i) t ↔
      ∃ z : List Bool, z.length = xs.length ∧ t = z.map encB ∧
        Clause.eval (σ xs z) ψ[i] = true := by
  rw [derives_iff]
  constructor
  · rintro ⟨r, hr, θ, hhead, rfl, hu, hv, he, hf, hd⟩
    rcases rules_head hr with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨i', hi', h1, l, hl, rfl⟩
    · omega
    · omega
    · obtain rfl : i' = i := by omega
      have hfac : ∀ v ∈ vars xs.length, θ v <:+: [0] := fun v hv' =>
        hv v (mem_bodyVars.2 ⟨.eq v [.var v], by
          simp only [litRule, List.mem_append]; exact Or.inl (mem_domAtoms_vars hv'),
          by simp [Atom.vars]⟩)
      refine ⟨zOf θ xs.length, length_zOf _ _, map_vars_eq_zOf hfac, ?_⟩
      have hlit := (he (lastIdx xs l.1 + 1) (if l.2 then [.term 0] else [])
        (by simp [litRule, litAtom])).1
      rw [applySubst_lit] at hlit
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hl, ?_⟩
      have hlt := lastIdx_lt' (hcl _ (List.getElem_mem hi) l hl)
      rw [σ, getD_zOf hlt, hlit]
      cases l.2 <;> simp [encB]
  · rintro ⟨z, hz, rfl, hc⟩
    obtain ⟨l, hl, hlz⟩ := (Clause.eval_eq_true_iff _ _).1 hc
    refine ⟨litRule xs i l, mem_rules.2 (Or.inr (Or.inr ⟨i, hi, l, hl, rfl⟩)), thetaOf z,
      rfl, by simp only [litRule]; rw [← hz]; exact map_vars_thetaOf_length z, rfl,
      fun x _ => thetaOf_infix z x, fun x α hx => ?_, fun R ys hR => ?_, fun R ys hR => ?_⟩
    · refine ⟨?_, thetaOf_infix z x, ?_⟩
      · simp only [litRule, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [domAtoms_eq hx]; simp
        · simp only [litAtom, Atom.eq.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          rw [applySubst_lit, getD_thetaOf]
          exact congrArg encB hlz
      · simp only [litRule, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [domAtoms_eq hx]; simpa using thetaOf_infix z x
        · simp only [litAtom, Atom.eq.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          rw [applySubst_lit]; exact encB_infix _
    · exfalso
      simp only [litRule, List.mem_append, List.mem_singleton, litAtom, reduceCtorEq,
        or_false] at hR
      exact not_rel_domAtoms hR
    · exfalso
      simp only [litRule, List.mem_append, List.mem_singleton, litAtom, reduceCtorEq,
        or_false] at hR
      exact not_rel_domAtoms hR

theorem eq_mem_matrixRule {N m x : ℕ} {α : Pattern} (h : Atom.eq x α ∈ (matrixRule N m).body) :
    Atom.eq x α ∈ domAtoms N := by
  simpa [matrixRule] using h

theorem rel_mem_matrixRule {N m R : ℕ} {ys : List ℕ} :
    Atom.rel R ys ∈ (matrixRule N m).body ↔ ∃ i < m, R = N + 1 + i ∧ ys = vars N := by
  simp only [matrixRule, List.mem_append, List.mem_map, List.mem_range, Atom.rel.injEq]
  constructor
  · rintro (h | ⟨i, hi, rfl, rfl⟩)
    · exact absurd h not_rel_domAtoms
    · exact ⟨i, hi, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact Or.inr ⟨i, hi, rfl, rfl⟩

theorem derives_matrix (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) {t : List Word} :
    Derives (program xs ψ) [0] xs.length t ↔
      ∃ z : List Bool, z.length = xs.length ∧ t = z.map encB ∧ CNF.eval (σ xs z) ψ = true := by
  rw [derives_iff]
  constructor
  · rintro ⟨r, hr, θ, hhead, rfl, hu, hv, he, hf, hd⟩
    rcases rules_head hr with ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨i', hi', h1, l, hl, rfl⟩
    · omega
    · have hfac : ∀ v ∈ vars xs.length, θ v <:+: [0] := fun v hv' =>
        hv v (mem_bodyVars.2 ⟨.eq v [.var v], by
          simp only [matrixRule, List.mem_append]; exact Or.inl (mem_domAtoms_vars hv'),
          by simp [Atom.vars]⟩)
      refine ⟨zOf θ xs.length, length_zOf _ _, map_vars_eq_zOf hfac, ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have h := hd _ _ (rel_mem_matrixRule.2 ⟨i, hi, rfl, rfl⟩)
      obtain ⟨z', -, hz', hcz⟩ := (derives_clause hcl hi).1 h
      rw [map_vars_eq_zOf hfac] at hz'
      rw [← map_encB_inj hz'] at hcz
      exact hcz
    · simp [litRule] at hhead; omega
  · rintro ⟨z, hz, rfl, hc⟩
    refine ⟨matrixRule xs.length ψ.length, mem_rules.2 (Or.inr (Or.inl rfl)), thetaOf z,
      rfl, by simp only [matrixRule]; rw [← hz]; exact map_vars_thetaOf_length z, rfl,
      fun x _ => thetaOf_infix z x, fun x α hx => ?_, fun R ys _ y _ => thetaOf_infix z y,
      fun R ys hR => ?_⟩
    · rw [domAtoms_eq (eq_mem_matrixRule hx)]
      simpa using thetaOf_infix z x
    · obtain ⟨i, hi, rfl, rfl⟩ := rel_mem_matrixRule.1 hR
      rw [← hz, map_vars_thetaOf_length z]
      rw [hz]
      exact (derives_clause hcl hi).2 ⟨z, hz, rfl, (CNF.eval_eq_true_iff _ _).1 hc _
        (List.getElem_mem hi)⟩

theorem split_last {z' : List Bool} {A : List Word} {s : Word} (h : z'.map encB = A ++ [s]) :
    ∃ z b, z' = z ++ [b] ∧ z.map encB = A ∧ encB b = s := by
  rcases List.eq_nil_or_concat z' with rfl | ⟨z, b, rfl⟩
  · simp at h
  · rw [List.concat_eq_append, List.map_append, List.map_singleton] at h
    rw [List.concat_eq_append]
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨z, b, rfl, h1, by simpa using h2⟩

theorem quantRule_even {N j : ℕ} (h : j % 2 = 0) :
    quantRule N j = ⟨j, vars j, [.rel (j + 1) (vars (j + 1))]⟩ := by
  simp [quantRule, h]

theorem quantRule_odd {N j : ℕ} (h : ¬j % 2 = 0) :
    quantRule N j = ⟨j, vars j, [.rel (j + 1) (vars (j + 1)), .rel (j + 1) (vars j ++ [N + 1]),
      .eq (j + 1) [], .eq (N + 1) [.term 0]]⟩ := by
  simp [quantRule, h]

theorem derives_quant (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    ∀ d j, j + d = xs.length → ∀ t, Derives (program xs ψ) [0] j t ↔
      ∃ z : List Bool, z.length = j ∧ t = z.map encB ∧
        Alternation (decide (j % 2 = 0)) (List.replicate d 1)
          (fun z' => CNF.eval (σ xs (z ++ z')) ψ = true)
  | 0, j, hj, t => by
    obtain rfl : j = xs.length := by omega
    rw [derives_matrix hcl]
    simp only [List.replicate_zero, alternation_nil, List.append_nil]
  | d + 1, j, hj, t => by
    have ih := derives_quant hcl d (j + 1) (by omega)
    have hjN : j < xs.length := by omega
    rw [derives_iff, List.replicate_succ]
    have hrules : ∀ r ∈ (program xs ψ).rules, r.headRel = j → r = quantRule xs.length j := by
      intro r hr hhead
      rcases rules_head hr with ⟨-, hq⟩ | ⟨h1, -⟩ | ⟨i', hi', h1, l, hl, rfl⟩
      · rw [hq, hhead]
      · omega
      · omega
    have hmem : quantRule xs.length j ∈ (program xs ψ).rules := mem_rules.2 (Or.inl ⟨j, hjN, rfl⟩)
    by_cases hpar : j % 2 = 0
    · have hpar' : ¬(j + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', decide_true, decide_false] at ih ⊢
      simp only [alternation_true_one_cons]
      constructor
      · rintro ⟨r, hr, θ, hhead, rfl, hu, hv, he, hf, hd⟩
        obtain rfl := hrules r hr hhead
        rw [quantRule_even hpar] at hd ⊢
        have h := hd _ _ (List.mem_singleton_self _)
        obtain ⟨z', -, hz', halt⟩ := (ih _).1 h
        rw [vars_succ, List.map_append, List.map_singleton] at hz'
        obtain ⟨z, b, rfl, hz, -⟩ := split_last hz'.symm
        refine ⟨z, by simpa [length_vars] using congrArg List.length hz, hz.symm, b, ?_⟩
        refine (alternation_congr fun v => ?_).1 halt
        simp
      · rintro ⟨z, hz, rfl, b, halt⟩
        have hd := (ih ((z ++ [b]).map encB)).2 ⟨z ++ [b], by simp [hz], rfl,
          (alternation_congr fun v => by simp).1 halt⟩
        refine ⟨_, hmem, thetaOf (z ++ [b]), quantRule_headRel _ _, ?_, rfl,
          fun x _ => thetaOf_infix _ x, fun x α hx => ?_, fun R ys _ y _ => thetaOf_infix _ y,
          fun R ys hR => ?_⟩
        · rw [quantRule_even hpar]
          dsimp only
          rw [map_vars_thetaOf _ _ (by simp [hz]), List.take_left' hz]
        · rw [quantRule_even hpar] at hx; simp at hx
        · rw [quantRule_even hpar] at hR
          simp only [List.mem_singleton, Atom.rel.injEq] at hR
          obtain ⟨rfl, rfl⟩ := hR
          have hl : (z ++ [b]).length = j + 1 := by simp [hz]
          rw [← hl, map_vars_thetaOf_length]
          rw [hl]; exact hd
    · have hpar' : (j + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', decide_true, decide_false] at ih ⊢
      simp only [alternation_false_one_cons]
      constructor
      · rintro ⟨r, hr, θ, hhead, rfl, hu, hv, he, hf, hd⟩
        obtain rfl := hrules r hr hhead
        rw [quantRule_odd hpar] at hd he ⊢
        have h1 := hd (j + 1) (vars (j + 1)) (by simp)
        have h2 := hd (j + 1) (vars j ++ [xs.length + 1]) (by simp)
        have he1 := (he (j + 1) [] (by simp)).1
        have he2 := (he (xs.length + 1) [.term 0] (by simp)).1
        simp only [applySubst_nil, applySubst_cons_term] at he1 he2
        obtain ⟨z1, -, hz1, halt1⟩ := (ih _).1 h1
        obtain ⟨z2, -, hz2, halt2⟩ := (ih _).1 h2
        rw [vars_succ, List.map_append, List.map_singleton, he1] at hz1
        rw [List.map_append, List.map_singleton, he2] at hz2
        obtain ⟨z, b, rfl, hz, hb⟩ := split_last hz1.symm
        obtain ⟨z', b', rfl, hz', hb'⟩ := split_last hz2.symm
        obtain rfl : b = false := by cases b; rfl; simp [encB] at hb
        obtain rfl : b' = true := by cases b'; simp [encB] at hb'; rfl
        have hzz : z' = z := map_encB_inj (hz'.trans hz.symm)
        rw [hzz] at halt2
        refine ⟨z, by simpa [length_vars] using congrArg List.length hz, hz.symm, fun b => ?_⟩
        cases b
        · exact (alternation_congr fun v => by simp).1 halt1
        · exact (alternation_congr fun v => by simp).1 halt2
      · rintro ⟨z, hz, rfl, halt⟩
        have hd1 := (ih ((z ++ [false]).map encB)).2 ⟨z ++ [false], by simp [hz], rfl,
          (alternation_congr fun v => by simp).1 (halt false)⟩
        have hd2 := (ih ((z ++ [true]).map encB)).2 ⟨z ++ [true], by simp [hz], rfl,
          (alternation_congr fun v => by simp).1 (halt true)⟩
        set θ : ℕ → Word := fun v => if v = xs.length + 1 then [0] else thetaOf (z ++ [false]) v
          with hθ
        have hθinf : ∀ v, θ v <:+: [0] := fun v => by
          simp only [hθ]; split
          · exact List.infix_refl _
          · exact thetaOf_infix _ _
        have hθvars : ∀ k ≤ j + 1, (vars k).map θ = (vars k).map (thetaOf (z ++ [false])) := by
          intro k hk
          refine List.map_congr_left fun v hv => ?_
          have := (mem_vars.1 hv).2
          simp only [hθ]
          rw [ite_eq_right_iff.2 (by omega)]
        have hl : (z ++ [false]).length = j + 1 := by simp [hz]
        refine ⟨_, hmem, θ, quantRule_headRel _ _, ?_, by simp [hθ, program, thetaOf],
          fun x _ => hθinf x, fun x α hx => ?_, fun R ys _ y _ => hθinf y,
          fun R ys hR => ?_⟩
        · rw [quantRule_odd hpar]
          dsimp only
          rw [hθvars j (by omega), map_vars_thetaOf _ _ (by simp [hz]), List.take_left' hz]
        · rw [quantRule_odd hpar] at hx
          simp only [List.mem_cons, Atom.eq.injEq, reduceCtorEq, false_or, List.not_mem_nil,
            or_false] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have : θ (j + 1) = [] := by
              simp only [hθ]
              rw [ite_eq_right_iff.2 (by omega), getD_thetaOf, List.getD_append_right _ _ _ _ (by omega)]
              simp [hz, encB]
            refine ⟨by rw [this]; rfl, hθinf _, by simp⟩
          · refine ⟨by simp [hθ], hθinf _, by simp⟩
        · rw [quantRule_odd hpar] at hR
          simp only [List.mem_cons, Atom.rel.injEq, reduceCtorEq, or_false,
            List.not_mem_nil] at hR
          rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hθvars _ le_rfl, ← hl, map_vars_thetaOf_length, hl]; exact hd1
          · rw [List.map_append, hθvars _ (by omega), map_vars_thetaOf _ _ (by simp [hz]),
              List.take_left' hz]
            simpa [hθ, encB] using hd2

/-- **The program accepts `a`** exactly when the existential player wins the game of the
quantifier prefix. -/
theorem accepts_program (hcl : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    Accepts (program xs ψ) [0] ↔ Alternation true (List.replicate xs.length 1)
      (fun z => CNF.eval (σ xs z) ψ = true) := by
  unfold Accepts
  rw [show (program xs ψ).ans = 0 from rfl, derives_quant hcl xs.length 0 (by omega)]
  constructor
  · rintro ⟨z, hz, -, h⟩
    rw [List.length_eq_zero_iff.1 hz] at h
    simpa using h
  · intro h
    exact ⟨[], rfl, rfl, by simpa using h⟩

end Claims

end Hard
