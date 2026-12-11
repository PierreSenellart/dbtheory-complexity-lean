import Proof.Derive

/-!
# A list-based Datalog evaluator

Facts are represented by their fields `(name, arity, constants)`. The evaluator computes, by
naive forward chaining over the candidate intensional facts (intensional predicates applied to
tuples of constants of the base facts), the intensional facts derivable from a list of base facts.
-/

namespace Problem.Eval

open Classical

/-- A fact as its fields `(name, arity, constants)`. -/
abbrev F3 := ℕ × ℕ × List ℕ

/-- The fields of a fact. -/
def fields (f : Fact) : F3 := (f.pred.name, f.pred.arity, f.args)

/-- The fact with given fields. -/
def ofFields (x : F3) : Fact := ⟨⟨x.1, x.2.1⟩, x.2.2⟩

@[simp] theorem ofFields_fields (f : Fact) : ofFields (fields f) = f := rfl

@[simp] theorem fields_ofFields (x : F3) : fields (ofFields x) = x := rfl

theorem fields_injective : Function.Injective fields := fun a b h => by
  rw [← ofFields_fields a, h, ofFields_fields]

/-- All tuples of length `k` over `l`. -/
def tuples : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun c => (tuples k l).map (c :: ·)

theorem mem_tuples {k : ℕ} {l vals : List ℕ} :
    vals ∈ tuples k l ↔ vals.length = k ∧ ∀ c ∈ vals, c ∈ l := by
  induction k generalizing vals with
  | zero => cases vals <;> simp [tuples]
  | succ k ih =>
    cases vals with
    | nil => simp [tuples]
    | cons c vals =>
      simp only [tuples, List.mem_flatMap, List.mem_map, List.cons.injEq, ih, List.length_cons,
        List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨c', hc', vals', ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨h1, hc', h2⟩
      · rintro ⟨h1, hc, h2⟩
        exact ⟨c, hc, vals, ⟨h1, h2⟩, rfl, rfl⟩

/-- The variables of a rule, as listed in its body. -/
def ruleVars (r : Rule) : List ℕ := r.body.flatMap Atom.args

/-- The assignment of the values `vals` to the variables `vs`. -/
def asg (vs vals : List ℕ) (x : ℕ) : ℕ := vals.getD (vs.idxOf x) 0

/-- An atom instantiated by the assignment of `vals` to `vs`, as fields. -/
def instT (vs vals : List ℕ) (a : Atom) : F3 :=
  (a.pred.name, a.pred.arity, a.args.map (asg vs vals))

theorem ofFields_instT (vs vals : List ℕ) (a : Atom) :
    ofFields (instT vs vals a) = a.inst (asg vs vals) := rfl

theorem asg_map {vs : List ℕ} (h : ℕ → ℕ) {x : ℕ} (hx : x ∈ vs) : asg vs (vs.map h) x = h x := by
  have hlt : vs.idxOf x < vs.length := List.idxOf_lt_length_of_mem hx
  simp only [asg, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, List.getElem_idxOf]

theorem instT_map {vs : List ℕ} (h : ℕ → ℕ) {a : Atom} (ha : ∀ x ∈ a.args, x ∈ vs) :
    instT vs (vs.map h) a = fields (a.inst h) := by
  simp only [instT, fields, Atom.inst, Prod.mk.injEq, true_and]
  exact List.map_congr_left fun x hx => asg_map h (ha x hx)

/-- The constants of a list of facts. -/
def domL (S : List F3) : List ℕ := S.flatMap fun x => x.2.2

/-- The heads of the rule applications whose premises are base facts or facts of `st`. -/
def heads (rules : List Rule) (S st : List F3) : List F3 :=
  rules.flatMap fun r =>
    ((tuples (ruleVars r).length (domL S)).filter fun vals =>
      r.body.all fun a => decide (instT (ruleVars r) vals a ∈ S ++ st)).map
        fun vals => instT (ruleVars r) vals r.head

/-- The candidate facts: the predicates `preds` applied to tuples of constants of `S`. -/
def cands (preds : List (ℕ × ℕ)) (S : List F3) : List F3 :=
  preds.flatMap fun p => (tuples p.2 (domL S)).map fun args => (p.1, p.2, args)

/-- One round of forward chaining. -/
def step (rules : List Rule) (preds : List (ℕ × ℕ)) (S st : List F3) : List F3 :=
  (cands preds S).filter fun c => decide (c ∈ st) || decide (c ∈ heads rules S st)

/-- The result of forward chaining. -/
def fixp (rules : List Rule) (preds : List (ℕ × ℕ)) (S : List F3) : List F3 :=
  (step rules preds S)^[(cands preds S).length + 1] []

/-! ### Correctness -/

section Correctness

variable (rules : List Rule) (preds : List (ℕ × ℕ)) (S : List F3)

theorem step_sublist (st : List F3) : (step rules preds S st).Sublist (cands preds S) :=
  List.filter_sublist

theorem mem_step {st : List F3} {c : F3} :
    c ∈ step rules preds S st ↔ c ∈ cands preds S ∧ (c ∈ st ∨ c ∈ heads rules S st) := by
  simp [step]

theorem heads_mono {st st' : List F3} (h : ∀ x, x ∈ st → x ∈ st') {c : F3}
    (hc : c ∈ heads rules S st) : c ∈ heads rules S st' := by
  simp only [heads, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq, List.mem_append] at hc ⊢
  obtain ⟨r, hr, vals, ⟨hv, hb⟩, rfl⟩ := hc
  exact ⟨r, hr, vals, ⟨hv, fun a ha => (hb a ha).imp id (h _)⟩, rfl⟩

theorem step_congr {st st' : List F3} (h : ∀ x, x ∈ st ↔ x ∈ st') :
    step rules preds S st = step rules preds S st' := by
  have h1 : heads rules S st = heads rules S st' := by
    simp only [heads]
    congr 1
    funext r
    congr 2
    funext vals
    congr 1
    funext a
    simp only [List.mem_append, h]
  simp only [step, h1, h]

/-- The `n`-th iterate. -/
def iter (n : ℕ) : List F3 := (step rules preds S)^[n] []

theorem iter_succ (n : ℕ) : iter rules preds S (n + 1) = step rules preds S (iter rules preds S n) :=
  Function.iterate_succ_apply' _ _ _

theorem iter_sublist (n : ℕ) : (iter rules preds S n).Sublist (cands preds S) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n => rw [iter_succ]; exact step_sublist _ _ _ _

theorem iter_subset_succ (n : ℕ) : ∀ x, x ∈ iter rules preds S n → x ∈ iter rules preds S (n + 1) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    intro x hx
    rw [iter_succ] at hx ⊢
    rw [mem_step] at hx ⊢
    exact ⟨hx.1, hx.2.imp (ih x) (heads_mono rules S ih)⟩

theorem fixp_eq : fixp rules preds S = iter rules preds S ((cands preds S).length + 1) := rfl

theorem step_fixp : step rules preds S (fixp rules preds S) = fixp rules preds S := by
  let s (n : ℕ) := (iter rules preds S n).toFinset
  have hincl (n : ℕ) : s n ⊆ s (n + 1) := by
    intro v hv
    exact List.mem_toFinset.mpr (iter_subset_succ rules preds S n v (List.mem_toFinset.mp hv))
  have hmono : Monotone (fun n => (s n).card) :=
    monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)
  have hbound (n : ℕ) : (s n).card ≤ (cands preds S).length := by
    refine (Finset.card_le_card (t := (cands preds S).toFinset) ?_).trans
      (List.toFinset_card_le _)
    intro v hv
    exact List.mem_toFinset.mpr ((iter_sublist rules preds S n).subset (List.mem_toFinset.mp hv))
  have heq (n : ℕ) (h : (s n).card = (s (n + 1)).card) : s n = s (n + 1) :=
    Finset.eq_of_subset_of_card_le (hincl n) h.ge
  have hnext (n : ℕ) (h : (s n).card = (s (n + 1)).card) :
      iter rules preds S (n + 1) = iter rules preds S (n + 2) := by
    have hm (v : F3) : v ∈ iter rules preds S n ↔ v ∈ iter rules preds S (n + 1) := by
      have hm := Finset.ext_iff.mp (heq n h) v
      simpa only [s, List.mem_toFinset] using hm
    rw [iter_succ, iter_succ rules preds S (n + 1)]
    exact step_congr rules preds S hm
  have hstab (n : ℕ) (h : (s n).card = (s (n + 1)).card) :
      (s (n + 1)).card = (s (n + 2)).card := by
    simp only [s, hnext n h]
  have hc := Nat.stabilises_of_monotone hmono hbound hstab
    (n := (cands preds S).length + 1) (by omega)
  have hl := hnext (cands preds S).length hc.symm
  rw [fixp_eq, ← iter_succ]
  exact hl.symm

end Correctness

variable {Sig : Program}

/-- The base facts represented by a list of fields. -/
def baseSet (S : List F3) : Set Fact := {f | fields f ∈ S}

/-- The rules of a program, as a list. -/
noncomputable def ruleList (Sig : Program) : List Rule := Sig.toList

/-- The intensional predicates of a program, as a list of pairs (name, arity). -/
noncomputable def idbList (Sig : Program) : List (ℕ × ℕ) :=
  Sig.toList.map fun r => (r.head.pred.name, r.head.pred.arity)

theorem args_mem_domL (hwf : ∀ r ∈ Sig, r.WellFormed) {S : List F3} {f : Fact}
    (hf : Derivable Sig (baseSet S) f) : ∀ c ∈ f.args, c ∈ domL S := by
  induction hf with
  | base hf =>
    intro c hc
    simp only [domL, List.mem_flatMap]
    exact ⟨_, hf, hc⟩
  | @rule r h hr _ ih =>
    intro c hc
    simp only [Atom.inst, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨a, ha, hxa⟩ := (hwf r hr).2.2.2 x hx
    exact ih a ha _ (by simp only [Atom.inst]; exact List.mem_map_of_mem hxa)

theorem derivable_of_mem_iter {S : List F3} (n : ℕ) :
    ∀ c ∈ iter (ruleList Sig) (idbList Sig) S n, Derivable Sig (baseSet S) (ofFields c) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    intro c hc
    rw [iter_succ, mem_step] at hc
    rcases hc.2 with hc | hc
    · exact ih c hc
    · simp only [heads, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq, List.mem_append] at hc
      obtain ⟨r, hr, vals, ⟨-, hb⟩, rfl⟩ := hc
      rw [ofFields_instT]
      refine .rule _ (Finset.mem_toList.mp hr) fun a ha => ?_
      rw [← ofFields_instT]
      rcases hb a ha with hb | hb
      · exact .base (by simp only [baseSet, Set.mem_setOf_eq, fields_ofFields]; exact hb)
      · exact ih _ hb

theorem derivable_of_mem_fixp {S : List F3} {c : F3}
    (hc : c ∈ fixp (ruleList Sig) (idbList Sig) S) :
    Derivable Sig (baseSet S) (ofFields c) :=
  derivable_of_mem_iter _ c hc

theorem mem_fixp_of_derivable (hwf : ∀ r ∈ Sig, r.WellFormed) {S : List F3} {f : Fact}
    (hf : Derivable Sig (baseSet S) f) :
    fields f ∈ S ∨ fields f ∈ fixp (ruleList Sig) (idbList Sig) S := by
  induction hf with
  | base hf => exact Or.inl hf
  | @rule r h hr hb ih =>
    right
    rw [← step_fixp]
    set vs := ruleVars r
    have hvs : ∀ x ∈ vs, h x ∈ domL S := by
      intro x hx
      simp only [vs, ruleVars, List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      exact args_mem_domL hwf (hb a ha) _ (by simp only [Atom.inst]; exact List.mem_map_of_mem hxa)
    have hvals : vs.map h ∈ tuples vs.length (domL S) := by
      rw [mem_tuples]
      refine ⟨List.length_map _, fun c hc => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact hvs x hx
    have hbody : ∀ a ∈ r.body, ∀ x ∈ a.args, x ∈ vs := fun a ha x hx => by
      simp only [vs, ruleVars, List.mem_flatMap]; exact ⟨a, ha, hx⟩
    have hhead : ∀ x ∈ r.head.args, x ∈ vs := fun x hx => by
      obtain ⟨a, ha, hxa⟩ := (hwf r hr).2.2.2 x hx
      exact hbody a ha x hxa
    rw [mem_step]
    refine ⟨?_, Or.inr ?_⟩
    · simp only [cands, List.mem_flatMap, List.mem_map]
      refine ⟨(r.head.pred.name, r.head.pred.arity), ?_, r.head.args.map h, ?_, rfl⟩
      · simp only [idbList, List.mem_map]
        exact ⟨r, Finset.mem_toList.mpr hr, rfl⟩
      · rw [mem_tuples]
        refine ⟨by rw [List.length_map]; exact (hwf r hr).2.1, fun c hc => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        exact hvs x (hhead x hx)
    · simp only [heads, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,
        decide_eq_true_eq, List.mem_append]
      refine ⟨r, Finset.mem_toList.mpr hr, vs.map h, ⟨hvals, fun a ha => ?_⟩, instT_map h hhead⟩
      rw [instT_map h (hbody a ha)]
      exact ih a ha

/-- **Correctness of the evaluator** for a fact over an intensional predicate, when the base facts
are over extensional predicates. -/
theorem mem_fixp_iff (hwf : ∀ r ∈ Sig, r.WellFormed) {S : List F3}
    (hS : ∀ x ∈ S, ⟨x.1, x.2.1⟩ ∉ idb Sig) {f : Fact} (hfi : f.pred ∈ idb Sig) :
    fields f ∈ fixp (ruleList Sig) (idbList Sig) S ↔ Derivable Sig (baseSet S) f := by
  constructor
  · intro h
    simpa using derivable_of_mem_fixp h
  · intro h
    rcases mem_fixp_of_derivable hwf h with h' | h'
    · exact absurd hfi (hS _ h')
    · exact h'

end Problem.Eval
