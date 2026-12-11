import Proof.GameWin

/-!
# Length bounds for the game, and the depth bound
-/

namespace ProofDL

open Problem Turing.MultiTapeTM Spec

/-! ### Generic encoding lengths -/

section Generic
variable {α : Type} (e : α ↪ List Bool)

theorem le_encList_of_mem {l : List α} {a : α} (h : a ∈ l) :
    2 * (e a).length + 1 ≤ (encList e l).length := by
  rw [length_encList]
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (e a).length + 1) h)

theorem encList_sublist {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (encList e l₁).length ≤ (encList e l₂).length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem length_le_encList (l : List α) : l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem encList_le_of_bound (l : List α) (B : ℕ) (h : ∀ a ∈ l, (e a).length ≤ B) :
    (encList e l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

end Generic

/-! ### Parts of the input -/

theorem query_le (x : Problem.Instance) : (encProgram x.query).length ≤ (enc x).length := by
  rw [enc_length]; omega

theorem rule_le {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) :
    (encRule r).length ≤ (enc x).length := by
  have h1 := le_encList_of_mem encRule hr
  have h2 := encProgram_length x.query
  have h3 := query_le x
  omega

theorem headSym_le {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) :
    (encIdb r.headSym).length ≤ (enc x).length := by
  have := encRule_length r; have := rule_le hr; omega

theorem headVars_le {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) :
    r.headVars.length ≤ (enc x).length := by
  have := encRule_length r; have := rule_le hr
  have := length_le_encList encNat r.headVars; omega

theorem body_le {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) :
    r.body.length ≤ (enc x).length := by
  have := encRule_length r; have := rule_le hr
  have := length_le_encList encLiteral r.body; omega

theorem lit_le {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) {l : Literal}
    (hl : l ∈ r.body) : (encLiteral l).length ≤ (enc x).length := by
  have := encRule_length r; have := rule_le hr
  have := le_encList_of_mem encLiteral hl; omega

theorem idbLit_le (S : IdbSym) (ts : List Term) :
    (encIdb S).length ≤ (encLiteral (.idb S ts)).length ∧
      ts.length ≤ (encLiteral (.idb S ts)).length := by
  have h := length_le_encList encTerm ts
  simp only [encLiteral, encLiteralSum, Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk, literalToSum, encSum_inr, encSum_inl, List.length_cons,
    length_encPair]
  omega

theorem ans_le (x : Problem.Instance) : (encIdb x.query.ans).length ≤ (enc x).length := by
  have := encProgram_length x.query; have := query_le x; omega

theorem tuple_le (x : Problem.Instance) : x.tuple.length ≤ (enc x).length := by
  have := enc_length x; have := length_le_encList encNat x.tuple; omega

/-! ### Goals -/

/-- The length bound for goals. -/
def ellG (sch : Schema) (x : Problem.Instance) : ℕ :=
  2 * (enc x).length + 1 + (2 * ((enc x).length * (2 * (encList encNat (dom x)).length + 1)) + 1) +
    (1 + (encList encFact (atomsX sch x)).length)

/-- The goals arising in the game. -/
def GoodGoal (sch : Schema) (x : Problem.Instance) (g : Goal) : Prop :=
  (encIdb g.1).length ≤ (enc x).length ∧ g.2.1.length ≤ (enc x).length ∧
    (∀ v ∈ g.2.1, v ∈ dom x) ∧ ∀ P ∈ g.2.2, P.Sublist (atomsX sch x)

theorem goal_len {sch : Schema} {x : Problem.Instance} {g : Goal} (h : GoodGoal sch x g) :
    (encGoal g).length ≤ ellG sch x := by
  obtain ⟨S, a, Pg⟩ := g
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [encGoal, length_encPair, ellG]
  have ha : (encList encNat a).length ≤ a.length * (2 * (encList encNat (dom x)).length + 1) :=
    encList_le_of_bound encNat a _ fun v hv => by
      have := le_encList_of_mem encNat (h3 v hv); omega
  have ha' : a.length * (2 * (encList encNat (dom x)).length + 1) ≤
      (enc x).length * (2 * (encList encNat (dom x)).length + 1) := Nat.mul_le_mul_right _ h2
  have hP : (encOption (encList encFact) Pg).length ≤ 1 + (encList encFact (atomsX sch x)).length := by
    cases Pg with
    | none => simp
    | some P =>
      simp only [encOption_some, List.length_cons]
      have := encList_sublist encFact (h4 P rfl); omega
  simp only at h1
  omega

theorem selectBits_sublist (A : List Fact) (bits : List Bool) : (selectBits A bits).Sublist A := by
  unfold selectBits
  induction A generalizing bits with
  | nil => simp
  | cons a A ih =>
    cases bits with
    | nil => simp
    | cons b bits =>
      simp only [List.zip_cons_cons, List.filter_cons]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (ih bits).cons a
      · simp only [↓reduceIte, List.map_cons]
        exact (ih bits).cons₂ a

theorem decP_sublist (sch : Schema) (x : Problem.Instance) (buf : List Bool) :
    (decP sch x buf).Sublist (atomsX sch x) :=
  selectBits_sublist _ _

theorem evalT_mem_dom {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) {l : Literal}
    (hl : l ∈ r.body) {t : Term} (ht : t ∈ Literal.terms l) (buf : List Bool) :
    t.eval (lookupD (decNu x buf)) ∈ dom x := by
  rcases eval_cases hl ht (lookupD (decNu x buf)) with ⟨v, hv, he, -⟩ | ⟨c, rfl, he⟩
  · rw [he]; exact decNu_mem buf (vars_sub_varList hr hv)
  · rw [he]
    have := constsIn_cstList x r hr l hl c ht
    simp only [List.mem_toFinset] at this
    simp [dom, this]

theorem prems_good {sch : Schema} {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules)
    (buf : List Bool) :
    ∀ g ∈ premsOf r (decNu x buf) (decP sch x buf), GoodGoal sch x g := by
  intro g hg
  obtain ⟨S, ts, hl, rfl⟩ := mem_premsOf.mp hg
  have hle := lit_le hr hl
  have hS := idbLit_le S ts
  refine ⟨by simp only; omega, by simp only [List.length_map]; omega, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    exact evalT_mem_dom hr hl (t := t) ht buf
  · intro P hP
    simp only [Option.mem_def, Option.some.injEq] at hP
    subst hP
    exact decP_sublist sch x buf

theorem prems_length_le {sch : Schema} {x : Problem.Instance} {r : Rule}
    (hr : r ∈ x.query.rules) (buf : List Bool) :
    (premsOf r (decNu x buf) (decP sch x buf)).length ≤ (enc x).length := by
  refine le_trans ?_ (body_le hr)
  unfold premsOf
  rw [List.length_flatMap]
  have : ∀ l ∈ r.body, (Literal.elim l (fun _ _ => ([] : List Goal))
      (fun S ts => [(S, ts.map (evalT (decNu x buf)), some (decP sch x buf))])
      (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).length ≤ 1 := by
    intro l _; cases l <;> simp [Literal.elim]
  calc (r.body.map _).sum ≤ (r.body.map (fun _ => 1)).sum :=
        List.sum_le_sum (fun l hl => this l hl)
    _ = r.body.length := by simp

theorem root_good (sch : Schema) (x : Problem.Instance) :
    GoodGoal sch x (x.query.ans, x.tuple, none) := by
  refine ⟨ans_le x, tuple_le x, fun v hv => ?_, by simp⟩
  simp [dom, tuple_sub_cstList x v hv]

/-! ### Keys -/

/-- The part of a goal that matters. -/
def key (sch : Schema) (x : Problem.Instance) (g : Goal) : Goal :=
  (g.1, g.2.1, g.2.2.map (fun Pg => (atomsX sch x).filter (fun f =>
    f.2.all (fun c => decide (c ∈ g.2.1 ++ cstList x)) && decide (f ∈ Pg))))

theorem agreeB_filter (A : List Fact) (H : List ℕ) (Pg P : List Fact) :
    agreeB A H (some (A.filter (fun f => f.2.all (fun c => decide (c ∈ H)) && decide (f ∈ Pg)))) P
      = agreeB A H (some Pg) P := by
  simp only [agreeB, Option.elim_some]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall₂_congr
  intro f hf
  by_cases h : f.2.all (fun c => decide (c ∈ H)) = true
  · have hm : f ∈ A.filter (fun f => f.2.all (fun c => decide (c ∈ H)) && decide (f ∈ Pg)) ↔
        f ∈ Pg := by
      rw [List.mem_filter]; simp only [h, Bool.true_and, decide_eq_true_eq]
      exact ⟨fun h' => h'.2, fun h' => ⟨hf, h'⟩⟩
    simp only [h, Bool.not_true, Bool.false_or, beq_iff_eq, decide_eq_decide, hm]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, Bool.true_or]

theorem validB_key (sch : Schema) (x : Problem.Instance) (g : Goal) (r : Rule)
    (al : List (ℕ × ℕ)) (P : List Fact) :
    validB sch x (key sch x g) r al P = validB sch x g r al P := by
  obtain ⟨S, a, Pg⟩ := g
  simp only [validB, key]
  congr 1
  cases Pg with
  | none => rfl
  | some Pg => exact agreeB_filter _ _ _ _

theorem absDerG_key (sch : Schema) (x : Problem.Instance) (n : ℕ) (g : Goal) :
    AbsDerG sch x n (key sch x g) ↔ AbsDerG sch x n g := by
  cases n with
  | zero => rfl
  | succ n => simp only [AbsDerG, validB_key]

theorem key_good {sch : Schema} {x : Problem.Instance} {n : ℕ} {g : Goal}
    (h : AbsDerG sch x (n + 1) g) : GoodGoal sch x (key sch x g) := by
  obtain ⟨buf, -, r, hr, hv, -⟩ := h
  have hrm := decRule_mem hr
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hS, ha⟩, -⟩, -⟩ := hv
  obtain ⟨S, a, Pg⟩ := g
  simp only at hS ha
  subst hS ha
  refine ⟨headSym_le hrm, by simp only [key, List.length_map]; exact headVars_le hrm, ?_, ?_⟩
  · intro v hv
    simp only [key, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact decNu_mem buf (vars_sub_varList hrm (Rule.mem_vars_of_head hw))
  · intro P hP
    simp only [key, Option.mem_def, Option.map_eq_some_iff] at hP
    obtain ⟨Pg, -, rfl⟩ := hP
    exact List.filter_sublist

/-! ### Counting words -/

def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWords k).flatMap (fun w => [false :: w, true :: w])

theorem mem_allWords : ∀ (k : ℕ) (w : List Bool), w ∈ allWords k ↔ w.length = k
  | 0, w => by simp [allWords, List.length_eq_zero_iff]
  | k + 1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩ <;> simp [(mem_allWords k v).mp hv]
    · intro h
      cases w with
      | nil => simp at h
      | cons b w =>
        refine ⟨w, (mem_allWords k w).mpr (by simpa using h), ?_⟩
        cases b <;> simp

theorem length_allWords : ∀ k : ℕ, (allWords k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [allWords, List.length_flatMap, List.length_cons, List.length_nil]
    rw [show (fun _ : List Bool => 0 + 1 + 1) = fun _ => 2 from rfl]
    simp [length_allWords k, pow_succ, mul_comm]

/-- The words of length at most `ℓ`. -/
def wordsUpTo (ℓ : ℕ) : Finset (List Bool) := ((List.range (ℓ + 1)).flatMap allWords).toFinset

theorem mem_wordsUpTo {ℓ : ℕ} {w : List Bool} : w ∈ wordsUpTo ℓ ↔ w.length ≤ ℓ := by
  simp only [wordsUpTo, List.mem_toFinset, List.mem_flatMap, List.mem_range, mem_allWords]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨w.length, by omega, rfl⟩

theorem sum_two_pow (n : ℕ) : ((List.range n).map (fun k => 2 ^ k)).sum + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_succ]
    omega

theorem card_wordsUpTo (ℓ : ℕ) : (wordsUpTo ℓ).card ≤ 2 ^ (ℓ + 1) := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatMap]
  have : (fun k => (allWords k).length) = fun k => 2 ^ k := funext length_allWords
  rw [this]
  have := sum_two_pow (ℓ + 1)
  omega

/-! ### Stabilization -/

theorem stage_bound {κ : Type} [DecidableEq κ] (KS : Finset κ) (A : ℕ → Finset κ)
    (hA : ∀ n, A n ⊆ KS) (hmono : ∀ n, A n ⊆ A (n + 1))
    (hdet : ∀ n m, A n = A m → A (n + 1) = A (m + 1)) : ∀ n, A n ⊆ A KS.card := by
  have hmono' : ∀ n k, A n ⊆ A (n + k) := by
    intro n k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hmono _)
  -- some stage repeats
  have hrep : ∃ i ≤ KS.card, A i = A (i + 1) := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ i ≤ KS.card + 1, i ≤ (A i).card := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := ih (by omega)
        have h2 : (A i).card < (A (i + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono i, hno i (by omega)⟩)
        omega
    have := hgrow (KS.card + 1) le_rfl
    have := Finset.card_le_card (hA (KS.card + 1))
    omega
  obtain ⟨i, hi, hrep⟩ := hrep
  have hstable : ∀ j, A (i + j) = A i := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, hdet (i + j) i ih, hrep]
  intro n
  by_cases hn : n ≤ KS.card
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk]
    exact hmono' n k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
    rw [hstable j]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk]
    exact hmono' i k

/-- The depth bound. -/
def c0 (sch : Schema) (x : Problem.Instance) : ℕ := 2 ^ (ellG sch x + 1)

theorem absDerG_collapse (sch : Schema) (x : Problem.Instance) {n : ℕ} {g : Goal}
    (h : AbsDerG sch x n g) : AbsDerG sch x (c0 sch x) g := by
  classical
  set KS := wordsUpTo (ellG sch x)
  let A : ℕ → Finset (List Bool) := fun n =>
    KS.filter (fun w => ∃ g, encGoal (key sch x g) = w ∧ AbsDerG sch x n g)
  have hmemA : ∀ n g, AbsDerG sch x n g → encGoal (key sch x g) ∈ A n := by
    intro n g hg
    refine Finset.mem_filter.mpr ⟨mem_wordsUpTo.mpr ?_, g, rfl, hg⟩
    cases n with
    | zero => exact hg.elim
    | succ n => exact goal_len (key_good hg)
  have hAiff : ∀ n g, encGoal (key sch x g) ∈ A n ↔ AbsDerG sch x n g := by
    intro n g
    refine ⟨fun hm => ?_, hmemA n g⟩
    obtain ⟨-, g', hg', hd⟩ := Finset.mem_filter.mp hm
    have hk : key sch x g' = key sch x g := encGoal.injective hg'
    have h1 := (absDerG_key sch x n g').mpr hd
    rw [hk] at h1
    exact (absDerG_key sch x n g).mp h1
  have hst := stage_bound KS A (fun n => Finset.filter_subset _ _)
    (fun n w hw => by
      obtain ⟨hw1, g', rfl, hd⟩ := Finset.mem_filter.mp hw
      exact hmemA (n + 1) g' (hd.mono (by omega)))
    (fun n m hnm => by
      have hiff : ∀ g, AbsDerG sch x n g ↔ AbsDerG sch x m g := by
        intro g; rw [← hAiff n g, ← hAiff m g, hnm]
      have hiff' : ∀ g, AbsDerG sch x (n + 1) g ↔ AbsDerG sch x (m + 1) g := by
        intro g
        simp only [AbsDerG, hiff]
      ext w
      simp only [A, Finset.mem_filter, hiff'])
  have h1 := (hAiff _ g).mp (hst n (hmemA n g h))
  exact h1.mono ((card_wordsUpTo _).trans le_rfl)

end ProofDL
