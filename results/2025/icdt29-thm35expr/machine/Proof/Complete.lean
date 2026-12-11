import Proof.Bound
import Proof.Sound
import Proof.Linear

/-!
# Completeness of the search for linear programs
-/

open Turing.MultiTapeTM Problem

namespace Proof.Search

open Classical

variable {w : List ℕ} {P : Program}

/-! ### Ranks -/

/-- The rank of a relation symbol: the number of head symbols reachable from it. -/
noncomputable def rank (P : Program) (X : ℕ) : ℕ :=
  ((P.rules.map Rule.headRel).toFinset.filter fun Y => Relation.ReflTransGen (DependsOn P) X Y).card

theorem rank_le (X : ℕ) : rank P X ≤ (Spec.enc P).length := by
  refine (Finset.card_filter_le _ _).trans ?_
  refine (List.toFinset_card_le _).trans ?_
  simpa using rules_length_le P

theorem rank_mono {R R' : ℕ} (h : DependsOn P R R') : rank P R' ≤ rank P R := by
  refine Finset.card_le_card fun Y hY => ?_
  simp only [Finset.mem_filter] at hY ⊢
  exact ⟨hY.1, .head h hY.2⟩

theorem rank_lt {R R' : ℕ} (h : DependsOn P R R') (hn : ¬ Relation.TransGen (DependsOn P) R' R) :
    rank P R' < rank P R := by
  refine Finset.card_lt_card ⟨fun Y hY => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hY ⊢
    exact ⟨hY.1, .head h hY.2⟩
  · have hR : R ∈ (P.rules.map Rule.headRel).toFinset.filter
        fun Y => Relation.ReflTransGen (DependsOn P) R Y := by
      obtain ⟨ρ, hρ, rfl, -⟩ := h
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map]
      exact ⟨⟨ρ, hρ, rfl⟩, .refl⟩
    have := hsub hR
    simp only [Finset.mem_filter] at this
    rcases Relation.ReflTransGen.cases_head this.2 with heq | ⟨c, h1, h2⟩
    · subst heq; exact hn (.single h)
    · exact hn (Relation.TransGen.head' h1 h2)

/-! ### The substitution of a rule application -/

/-- The association list of a substitution on the variables of a rule. -/
def assocOf (ρ : Rule) (θ : ℕ → List ℕ) : List (ℕ × List ℕ) := (ruleVars ρ).map fun y => (y, θ y)

theorem thetaF_assocOf {u : ℕ} {ρ : Rule} {θ : ℕ → List ℕ} (hu : θ u = w) {y : ℕ}
    (hy : y ∈ ruleVars ρ) : thetaF w (u, assocOf ρ θ) y = θ y := by
  unfold thetaF
  split_ifs with h
  · simp only at h; subst h; exact hu.symm
  · cases hf : (assocOf ρ θ).find? (fun p => p.1 == y) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf (y, θ y) (List.mem_map.2 ⟨y, hy, rfl⟩))
    | some p =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      obtain ⟨y', -, rfl⟩ := List.mem_map.1 h2
      simp only [beq_iff_eq] at h1
      subst h1
      rfl

theorem mem_ruleVars_head {ρ : Rule} {y : ℕ} (h : y ∈ ρ.headArgs) : y ∈ ruleVars ρ :=
  List.mem_append_left _ h

theorem mem_ruleVars_body {ρ : Rule} {φ : Atom} (hφ : φ ∈ ρ.body) {y : ℕ} (h : y ∈ φ.vars) :
    y ∈ ruleVars ρ :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨φ, hφ, h⟩)

theorem valsOK_assocOf {ρ : Rule} {θ : ℕ → List ℕ} (hf : ∀ x, θ x <:+: w) :
    valsOK w (assocOf ρ θ) = true := by
  simp only [valsOK, assocOf, List.all_map, List.all_eq_true, Function.comp_apply,
    List.contains_iff_mem, mem_factors]
  exact fun y _ => hf y

/-! ### The chain of goals -/

variable (w P)

/-- The edges of the search, with the width bound on the target. -/
def Rel (s t : St) : Prop := step w P s t = true ∧ 2 * (encSt t).length + 1 ≤ Wb w (Spec.enc P).length

/-- The statement proved for every derived goal. -/
def Claim (g : Goal) (b : ℕ) : Prop :=
  ∀ (rest : List Goal) (s : St), s.1 = g :: rest →
    (∀ x ∈ rest, GoodGoal w (Spec.enc P).length x) → rest.length + b ≤ Nmax (Spec.enc P).length →
    ∃ s' : St, s'.1 = rest ∧ GoodSt w (Spec.enc P).length s' ∧ Relation.ReflTransGen (Rel w P) s s'

variable {w P}

theorem chain : ∀ (G rest : List Goal) (s : St), s.1 = G ++ rest →
    GoodSt w (Spec.enc P).length s →
    (∀ g ∈ G, ∃ b, Claim w P g b ∧ G.length - 1 + rest.length + b ≤ Nmax (Spec.enc P).length) →
    ∃ s' : St, s'.1 = rest ∧ GoodSt w (Spec.enc P).length s' ∧ Relation.ReflTransGen (Rel w P) s s'
  | [], rest, s, hs, hgood, _ => ⟨s, by simpa using hs, hgood, .refl⟩
  | g :: G, rest, s, hs, hgood, hG => by
    obtain ⟨b, hc, hb⟩ := hG g List.mem_cons_self
    obtain ⟨s1, hs1, hgood1, hp1⟩ := hc (G ++ rest) s (by simpa using hs)
      (fun x hx => hgood.1 x (by rw [hs]; simp only [List.cons_append, List.mem_cons]; exact .inr hx))
      (by simp only [List.length_append, List.length_cons] at hb ⊢; omega)
    obtain ⟨s2, hs2, hgood2, hp2⟩ := chain G rest s1 hs1 hgood1 fun g' hg' => by
      obtain ⟨b', hc', hb'⟩ := hG g' (List.mem_cons_of_mem _ hg')
      exact ⟨b', hc', by simp only [List.length_cons] at hb'; omega⟩
    exact ⟨s2, hs2, hgood2, hp1.trans hp2⟩

theorem dependsOn_of_mem {ρ : Rule} (hρ : ρ ∈ P.rules) {R : ℕ} {ys : List ℕ}
    (h : Atom.rel R ys ∈ ρ.body) : DependsOn P ρ.headRel R := ⟨ρ, hρ, rfl, ys, h⟩

/-- Atoms whose relation symbol is mutually recursive with the head. -/
noncomputable def mutP (P : Program) (H : ℕ) (φ : Atom) : Bool := decide (φ.IsMutRecWith P H)

theorem countP_mutP_le {ρ : Rule} (hlin : IsLinear P) (hρ : ρ ∈ P.rules) :
    ((ρ.body.filter fun φ => (relC φ).isSome).countP (mutP P ρ.headRel)) ≤ 1 := by
  refine (List.filter_sublist.countP_le).trans ?_
  rw [← pairwise_unique_iff_countP_le_one]
  intro i j hi hj h1 h2
  exact hlin ρ hρ i j hi hj (by simpa [mutP] using h1) (by simpa [mutP] using h2)

theorem not_mut_of_mem_drop {l : List Atom} {p : Atom → Bool} (hc : l.countP p ≤ 1) {φ : Atom}
    (hφ : φ ∈ l.drop (l.findIdx p + 1)) : p φ = false := by
  by_cases hj : l.findIdx p < l.length
  · have hpj := List.findIdx_getElem (w := hj)
    have hsplit : l = l.take (l.findIdx p) ++ l[l.findIdx p] :: l.drop (l.findIdx p + 1) := by
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hc' := hc
    rw [hsplit, List.countP_append, List.countP_cons, ite_eq_left_iff.2 (fun h => absurd hpj h)] at hc'
    have h0 : (l.drop (l.findIdx p + 1)).countP p = 0 := by omega
    rw [List.countP_eq_zero] at h0
    simpa using h0 φ hφ
  · simp [List.drop_eq_nil_of_le (show l.length ≤ l.findIdx p + 1 by omega)] at hφ

theorem not_mut_of_mem_take {l : List Atom} {p : Atom → Bool} {φ : Atom}
    (hφ : φ ∈ l.take (l.findIdx p)) : p φ = false := by
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hφ
  have := List.not_of_lt_findIdx (lt_min_iff.1 hi).1
  simpa using this

theorem rel_of_mem_filter {φ : Atom} {body : List Atom} (h : φ ∈ body.filter fun φ => (relC φ).isSome) :
    ∃ R ys, φ = .rel R ys ∧ Atom.rel R ys ∈ body := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  cases φ with
  | eq x α => simp at h2
  | rel R ys => exact ⟨R, ys, rfl, h1⟩

/-- **Completeness**: every derived goal can be popped by a run of the search whose states are
of bounded size. -/
theorem complete (hlin : IsLinear P) {R : ℕ} {t : List (List ℕ)} (h : Derived P w R t) :
    Claim w P (R, t) ((Spec.enc P).length * (rank P R + 1)) := by
  induction h with
  | rule ρ hρ θ huniv hfactor heq hrelfactor hrel ih =>
  intro rest s hs hgood hbound
  set n := (Spec.enc P).length with hn
  set A := assocOf ρ θ with hA
  set c : ℕ × List (ℕ × List ℕ) := (P.univVar, A) with hc
  have hagree : ∀ y ∈ ruleVars ρ, thetaF w c y = θ y := fun y hy => thetaF_assocOf huniv hy
  set Lφ := ρ.body.filter fun φ => (relC φ).isSome with hLφ
  set L := bodyGoals w c ρ.body with hL
  have hLmap : L = Lφ.map (goalOf w c) := rfl
  set j := Lφ.findIdx (mutP P ρ.headRel) with hj
  obtain ⟨i, hi, hρi⟩ := List.getElem_of_mem hρ
  set s1 : St := (arrange L j ++ rest, A, i, j) with hs1
  have hρn : (Spec.encRule ρ).length ≤ n := encRule_le hρ
  -- the goals of the body
  have hgoalOf : ∀ φ ∈ Lφ, ∃ R' ys, φ = .rel R' ys ∧ Atom.rel R' ys ∈ ρ.body ∧
      goalOf w c φ = (R', ys.map θ) := by
    intro φ hφ
    obtain ⟨R', ys, rfl, hmem⟩ := rel_of_mem_filter hφ
    refine ⟨R', ys, rfl, hmem, ?_⟩
    rw [goalOf_rel]
    congr 1
    exact List.map_congr_left fun y hy => hagree y (mem_ruleVars_body hmem (by simpa [Atom.vars]))
  have hgoodL : ∀ x ∈ L, GoodGoal w n x := by
    intro x hx
    rw [hLmap, List.mem_map] at hx
    obtain ⟨φ, hφ, rfl⟩ := hx
    obtain ⟨R', ys, rfl, hmem, he⟩ := hgoalOf _ hφ
    rw [he]
    have h1 := (rel_le (R := R') (ys := ys))
    have h2 := encAtom_le hmem
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · show R'.bits.length ≤ n; omega
    · show (ys.map θ).length ≤ n; simp; omega
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
      exact hfactor y
  have hLlen : L.length ≤ n := by
    have := body_length_le ρ
    have : Lφ.length ≤ ρ.body.length := List.length_filter_le _ _
    rw [hLmap, List.length_map]; omega
  have hjn : j ≤ n := by
    have := List.findIdx_le_length (p := mutP P ρ.headRel) (xs := Lφ)
    rw [hLmap, List.length_map] at hLlen; omega
  have hrank := rank_le (P := P) ρ.headRel
  -- the first step
  have hgood1 : GoodSt w n s1 := by
    refine ⟨fun x hx => ?_, ?_, ⟨?_, fun p hp => ?_⟩, ?_, hjn⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hgoodL x (mem_arrange.1 hx)
      · exact hgood x hx
    · have : (arrange L j).length = L.length := (arrange_perm L j).length_eq
      simp only [hs1, List.length_append, this]
      have : n ≤ n * (rank P ρ.headRel + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have := ruleVars_length_le ρ
      simp only [hs1, hA, assocOf, List.length_map]; omega
    · simp only [hs1, hA, assocOf, List.mem_map] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      exact ⟨(bits_le_of_mem_ruleVars hy).trans hρn, hfactor y⟩
    · have := rules_length_le P
      simp only [hs1]; omega
  have hstep1 : Rel w P s s1 := by
    refine ⟨?_, st_width hgood1⟩
    have hdrop : (P.rules.drop i).take 1 = [ρ] := by
      rw [List.drop_eq_getElem_cons hi, hρi]; rfl
    simp only [step, hs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, hs1, hdrop, List.any_cons, List.any_nil, Bool.or_false]
    simp only [ruleStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨?_, valsOK_assocOf hfactor⟩, fun φ hφ => ?_⟩, rfl⟩
    · congr 1
      exact (List.map_congr_left fun y hy => hagree y (mem_ruleVars_head hy)).symm
    · rw [eqOK_iff]
      rintro x α rfl
      rw [show thetaF w (P.univVar, A) = thetaF w c from rfl,
        hagree x (mem_ruleVars_body hφ (by simp [Atom.vars])), heq x α hφ |>.1]
      unfold applySubst
      refine List.flatMap_congr fun sy hsy => ?_
      cases sy with
      | term a => rfl
      | var y =>
        exact (hagree y (mem_ruleVars_body hφ (by
          simp only [Atom.vars, patVars, List.mem_cons, List.mem_filterMap]
          exact .inr ⟨_, hsy, rfl⟩))).symm
  -- the goals pushed above the pivot, then the pivot
  have hcount := countP_mutP_le hlin hρ
  have hlenperm : (arrange L j).length = L.length := (arrange_perm L j).length_eq
  have hlenG : (L.take j ++ L.drop (j + 1)).length + ((L.drop j).take 1).length = L.length := by
    rw [← hlenperm]; simp [arrange]; omega
  have e1 : n * (rank P ρ.headRel + 1) = n * rank P ρ.headRel + n := by ring
  obtain ⟨s2, hs2, hgood2, hp2⟩ := chain (L.take j ++ L.drop (j + 1)) ((L.drop j).take 1 ++ rest) s1
    (by simp only [hs1, arrange, List.append_assoc]) hgood1 fun g hg => by
      have hmem : ∃ φ, (φ ∈ Lφ.take j ∨ φ ∈ Lφ.drop (j + 1)) ∧ g = goalOf w c φ := by
        rw [hLmap, ← List.map_take, ← List.map_drop, ← List.map_append, List.mem_map] at hg
        obtain ⟨φ, hφ, rfl⟩ := hg
        exact ⟨φ, List.mem_append.1 hφ, rfl⟩
      obtain ⟨φ, hφ, rfl⟩ := hmem
      have hφL : φ ∈ Lφ := hφ.elim List.mem_of_mem_take List.mem_of_mem_drop
      have hnot : mutP P ρ.headRel φ = false :=
        hφ.elim not_mut_of_mem_take (not_mut_of_mem_drop hcount)
      obtain ⟨R', ys, rfl, hmemb, he⟩ := hgoalOf _ hφL
      have hlt : rank P R' < rank P ρ.headRel := by
        refine rank_lt (dependsOn_of_mem hρ hmemb) fun htg => ?_
        have hnot' := of_decide_eq_false hnot
        exact hnot' ⟨.single (dependsOn_of_mem hρ hmemb), htg⟩
      refine ⟨n * (rank P R' + 1), he ▸ ih R' ys hmemb, ?_⟩
      have e2 : n * (rank P R' + 1) ≤ n * rank P ρ.headRel := Nat.mul_le_mul_left _ hlt
      have hpos : 1 ≤ (L.take j ++ L.drop (j + 1)).length := List.length_pos_of_mem hg
      simp only [List.length_append] at hlenG hpos ⊢
      show _ ≤ Nmax n
      omega
  obtain ⟨s3, hs3, hgood3, hp3⟩ := chain ((L.drop j).take 1) rest s2 hs2 hgood2 fun g hg => by
      have hmem : ∃ φ, φ ∈ Lφ ∧ g = goalOf w c φ := by
        rw [hLmap, ← List.map_drop, ← List.map_take, List.mem_map] at hg
        obtain ⟨φ, hφ, rfl⟩ := hg
        exact ⟨φ, List.mem_of_mem_drop (List.mem_of_mem_take hφ), rfl⟩
      obtain ⟨φ, hφL, rfl⟩ := hmem
      obtain ⟨R', ys, rfl, hmemb, he⟩ := hgoalOf _ hφL
      have hle : rank P R' ≤ rank P ρ.headRel := rank_mono (dependsOn_of_mem hρ hmemb)
      refine ⟨n * (rank P R' + 1), he ▸ ih R' ys hmemb, ?_⟩
      have e2 : n * (rank P R' + 1) ≤ n * (rank P ρ.headRel + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h1 : ((L.drop j).take 1).length ≤ 1 := by simp
      show _ ≤ Nmax n
      omega
  exact ⟨s3, hs3, hgood3, .head hstep1 (hp2.trans hp3)⟩

/-- **Completeness at the top level.** -/
theorem reach_of_accepts (hlin : IsLinear P) (h : Accepts P w) :
    Relation.ReflTransGen (Rel w P) (initSt P) finalSt := by
  have hr := rank_le (P := P) P.ans
  have e : (Spec.enc P).length * (rank P P.ans + 1) ≤ Nmax (Spec.enc P).length := by
    have := Nat.mul_le_mul_left (Spec.enc P).length (show rank P P.ans + 1 ≤ (Spec.enc P).length + 1
      by omega)
    unfold Nmax; omega
  obtain ⟨s', hs', -, hp⟩ := complete hlin h [] (initSt P) rfl (by simp) (by simpa using e)
  refine hp.tail ⟨?_, st_width (goodSt_final _)⟩
  simp [step, hs']

end Proof.Search
