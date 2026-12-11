import Proof.HardQuery
import DescriptiveComplexity.Problems.Machine.SpaceHard
import DescriptiveComplexity.Problems.Machine.Space

/-!
# Semantics of the hard query over a machine

The temporal database of a machine: the rigid facts are asserted at time `0`,
and the objects are the elements of the universe of the machine.
-/

namespace Hard

open Problem Spec DescriptiveComplexity

variable {A : Type} (T : TMData A)

/-- One step of the machine as a fact: in state `q` reading `a` with the head on `p`,
the machine moves to state `q'`, writes `b` and moves its head to `p'`. -/
def StepFact (q a q' b p p' : A) : Prop :=
  ∃ τ, T.Tr τ ∧ T.Src τ q ∧ T.Read τ a ∧ T.Dst τ q' ∧ T.Write τ b ∧
    ((T.Right τ ∧ SuccPos T.Le T.Posn p p') ∨ (¬ T.Right τ ∧ SuccPos T.Le T.Posn p' p))

/-- The rigid facts of the database. -/
def Sem : ℕ → List A → Prop
  | 0, [p, a] => T.InitTape p a
  | 1, [q] => T.Start q
  | 2, [p] => MinPos T.Le T.Posn p
  | 3, [q, a, q', b, p, p'] => StepFact T q a q' b p p'
  | 4, [q] => T.Acc q
  | 5, [x, y] => x ≠ y
  | 6, [_] => True
  | _, _ => False

/-- The temporal database of the machine. -/
def tdb : TDB A := ⟨fun t R xs => t = 0 ∧ Sem T R xs, fun _ => True⟩

/-- A valuation given by a list. -/
def nu (d : A) (l : List A) : ℕ → A := fun v => l.getD v d

section
variable {T}
variable (E : ℤ → ℕ → List A → Prop)

theorem gholds_edb (t : ℤ) (R : ℕ) (hR : R ∉ query.idb) (xs : List A) :
    GHolds query (tdb T) E t R xs ↔ t = 0 ∧ Sem T R xs := by
  simp only [GHolds, hR, false_and, false_or, not_false_eq_true, true_and]
  rfl

theorem gholds_idb (t : ℤ) (R : ℕ) (hR : R ∈ query.idb) (xs : List A) :
    GHolds query (tdb T) E t R xs ↔ E t R xs := by
  simp [GHolds, hR]

end


/-! ### Every model contains the run -/

section Forward

variable {T}

/-- Configuration `c` is in `E` at time `t`. -/
def CfgIn (E : ℤ → ℕ → List A → Prop) (t : ℤ) (c : Config A) : Prop :=
  E t 11 [c.state] ∧ E t 12 [c.head] ∧ ∀ x, E t 10 [x, c.tape x]

variable {E : ℤ → ℕ → List A → Prop} (hE : GIsModel query (tdb T) E)
include hE

theorem apply_rule {r : Rule} (hr : r ∈ rules) (t : ℤ) (ν : ℕ → A)
    (hb : ∀ l ∈ r.body,
      evalOps (fun t' => GHolds query (tdb T) E t' l.atom.rel (l.atom.args.map ν)) l.ops t) :
    GHolds query (tdb T) E t r.head.rel (r.head.args.map ν) :=
  hE.2 r hr t ν (fun _ _ => trivial) hb

theorem init_in (c : Config A) (hc : T.IsInit c) : CfgIn E 1 c := by
  obtain ⟨hs, hm, ht⟩ := hc
  refine ⟨?_, ?_, fun x => ?_⟩
  · have := apply_rule hE (r := rules[1]) (by simp [rules]) 1 (nu c.state [c.state])
      (by simp [rules, evalOps, GHolds, tdb, Sem, nu, idb_eq, hs])
    simpa [rules, GHolds, idb_eq, nu] using this
  · have := apply_rule hE (r := rules[2]) (by simp [rules]) 1 (nu c.head [c.head])
      (by simp [rules, evalOps, GHolds, tdb, Sem, nu, idb_eq, hm])
    simpa [rules, GHolds, idb_eq, nu] using this
  · have := apply_rule hE (r := rules[0]) (by simp [rules]) 1 (nu x [x, c.tape x])
      (by simp [rules, evalOps, GHolds, tdb, Sem, nu, idb_eq, ht x])
    simpa [rules, GHolds, idb_eq, nu] using this

theorem step_in {t : ℤ} (ht : 0 ≤ t) {c c' : Config A} (hc : CfgIn E t c) (hs : T.Step c c') :
    CfgIn E (t + 1) c' := by
  obtain ⟨hst, hhd, htp⟩ := hc
  obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hframe, hmv⟩ := hs
  have hf : StepFact T c.state (c.tape c.head) c'.state (c'.tape c.head) c.head c'.head :=
    ⟨τ, htr, hsrc, hrd, hdst, hwr, hmv⟩
  have hpos : (0 : ℤ) < t + 1 := by omega
  let ν : A → ℕ → A := fun x => nu x [c.head, c.tape c.head, c.state, c'.state,
    c'.tape c.head, c'.head, x, c.tape x]
  have hbody : ∀ x, ∀ l ∈ stepBody,
      evalOps (fun t' => GHolds query (tdb T) E t' l.atom.rel (l.atom.args.map (ν x))) l.ops
        (t + 1) := by
    intro x
    simp only [stepBody, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [evalOps, GHolds, idb_eq, nu, ν, hst]
    · simp [evalOps, GHolds, idb_eq, nu, ν, hhd]
    · simp [evalOps, GHolds, idb_eq, nu, ν, htp]
    · simp only [evalOps]
      exact ⟨0, hpos, by simp [GHolds, idb_eq, nu, ν, tdb, Sem, hf]⟩
  refine ⟨?_, ?_, fun x => ?_⟩
  · have := apply_rule hE (r := rules[3]) (by simp [rules]) (t + 1) (ν c.head) (hbody c.head)
    simpa [rules, GHolds, idb_eq, nu, ν] using this
  · have := apply_rule hE (r := rules[4]) (by simp [rules]) (t + 1) (ν c.head) (hbody c.head)
    simpa [rules, GHolds, idb_eq, nu, ν] using this
  · by_cases hx : x = c.head
    · subst hx
      have := apply_rule hE (r := rules[5]) (by simp [rules]) (t + 1) (ν c.head)
        (hbody c.head)
      simpa [rules, GHolds, idb_eq, nu, ν] using this
    · have := apply_rule hE (r := rules[6]) (by simp [rules]) (t + 1) (ν x) (by
        intro l hl
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, rules, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with hl | rfl | rfl
        · exact hbody x l hl
        · simp [evalOps, GHolds, idb_eq, nu, ν, htp]
        · simp only [evalOps]
          exact ⟨0, hpos, by simp [GHolds, idb_eq, nu, ν, tdb, Sem, hx]⟩)
      simpa [rules, GHolds, idb_eq, nu, ν, hframe x hx] using this

theorem reach_in {c₀ c : Config A} (h0 : T.IsInit c₀) (h : Relation.ReflTransGen T.Step c₀ c) :
    ∃ t : ℤ, 1 ≤ t ∧ CfgIn E t c := by
  induction h with
  | refl => exact ⟨1, le_refl _, init_in hE c₀ h0⟩
  | tail _ hs ih =>
    obtain ⟨t, ht, hc⟩ := ih
    exact ⟨t + 1, by omega, step_in hE (by omega) hc hs⟩

end Forward

/-- **If the machine accepts, the goal is a certain answer at time `0`.** -/
theorem certain_of_accepts (h : T.AcceptsSpace) : GCertain query (tdb T) 0 [] := by
  intro E hE
  obtain ⟨c₀, c, h0, hr, hacc⟩ := h
  obtain ⟨t, ht, hst, -, -⟩ := reach_in hE h0 hr
  have hw := apply_rule hE (r := rules[7]) (by simp [rules]) t (nu c.state [c.state]) (by
    simp only [rules, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨by simp [evalOps, GHolds, idb_eq, nu, hst], ?_⟩
    simp only [evalOps]
    exact ⟨0, by omega, by simp [GHolds, idb_eq, nu, tdb, Sem, hacc]⟩)
  have hg := apply_rule hE (r := rules[8]) (by simp [rules]) 0 (nu c.state []) (by
    simp only [rules, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq]
    simp only [evalOps]
    exact ⟨t, by omega, by simpa [rules, GHolds, idb_eq, nu] using hw⟩)
  show E 0 14 []
  simpa [rules, GHolds, idb_eq, nu] using hg

/-! ### Uniqueness facts for well-formed deterministic machines -/

section Unique

variable {T}

theorem succPos_unique (hlin : IsLinOrd T.Le) {p q q' : A}
    (h : SuccPos T.Le T.Posn p q) (h' : SuccPos T.Le T.Posn p q') : q = q' := by
  obtain ⟨-, hq, hpq, hne, hmin⟩ := h
  obtain ⟨-, hq', hpq', hne', hmin'⟩ := h'
  rcases hlin.2.2.2 q q' with hle | hle
  · rcases hmin' q hq hpq hle with h | h
    · exact absurd h.symm hne
    · exact h
  · rcases hmin q' hq' hpq' hle with h | h
    · exact absurd h.symm hne'
    · exact h.symm

theorem predPos_unique (hlin : IsLinOrd T.Le) {p p' q : A}
    (h : SuccPos T.Le T.Posn p q) (h' : SuccPos T.Le T.Posn p' q) : p = p' := by
  obtain ⟨hp, -, hpq, hne, hmin⟩ := h
  obtain ⟨hp', -, hpq', hne', hmin'⟩ := h'
  rcases hlin.2.2.2 p p' with hle | hle
  · rcases hmin p' hp' hle hpq' with h | h
    · exact h.symm
    · exact absurd h hne'
  · rcases hmin' p hp hle hpq with h | h
    · exact h
    · exact absurd h hne

theorem initTape_unique (hwf : T.WellFormed) {p a b : A} (ha : T.InitTape p a)
    (hb : T.InitTape p b) : a = b := by
  rcases ha with ha | ⟨hna, ha⟩ <;> rcases hb with hb | ⟨hnb, hb⟩
  · exact hwf.2.2.1 p _ _ ha hb
  · exact absurd ha (hnb _)
  · exact absurd hb (hna _)
  · exact hwf.2.2.2.2 _ _ ha hb

theorem minPos_unique (hwf : T.WellFormed) {p p' : A} (h : MinPos T.Le T.Posn p)
    (h' : MinPos T.Le T.Posn p') : p = p' :=
  hwf.1.2.2.1 _ _ (h.2 p' h'.1) (h'.2 p h.1)

theorem config_ext {c d : Config A} (h1 : c.state = d.state) (h2 : c.head = d.head)
    (h3 : ∀ x, c.tape x = d.tape x) : c = d := by
  cases c; cases d
  simp only at h1 h2
  subst h1 h2
  congr
  funext x
  exact h3 x

theorem isInit_unique' (hwf : T.WellFormed) (hdet : T.Deterministic) {c d : Config A}
    (hc : T.IsInit c) (hd : T.IsInit d) : c = d :=
  config_ext (hdet.1 _ _ hc.1 hd.1) (minPos_unique hwf hc.2.1 hd.2.1)
    (fun x => initTape_unique hwf (hc.2.2 x) (hd.2.2 x))

theorem step_unique (hwf : T.WellFormed) (hdet : T.Deterministic) {c d d' : Config A}
    (h : T.Step c d) (h' : T.Step c d') : d = d' := by
  obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hfr, hmv⟩ := h
  obtain ⟨τ', htr', hsrc', hrd', hdst', hwr', hfr', hmv'⟩ := h'
  have hττ : τ = τ' := hdet.2.1 τ τ' _ _ htr htr' hsrc hsrc' hrd hrd'
  subst hττ
  refine config_ext (hdet.2.2.1 _ _ _ hdst hdst') ?_ (fun x => ?_)
  · rcases hmv with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> rcases hmv' with ⟨hr', hs'⟩ | ⟨hr', hs'⟩
    · exact succPos_unique hwf.1 hs hs'
    · exact absurd hr hr'
    · exact absurd hr' hr
    · exact predPos_unique hwf.1 hs hs'
  · by_cases hx : x = c.head
    · subst hx
      exact hdet.2.2.2 _ _ _ hwr hwr'
    · rw [hfr x hx, hfr' x hx]

theorem stepsIn_unique (hwf : T.WellFormed) (hdet : T.Deterministic) :
    ∀ {k : ℕ} {c d d' : Config A}, T.StepsIn k c d → T.StepsIn k c d' → d = d'
  | 0, _, _, _, h, h' => h.symm.trans h'
  | k + 1, _, _, _, ⟨e, he, h⟩, ⟨e', he', h'⟩ => by
    rw [step_unique hwf hdet he he'] at h
    exact stepsIn_unique hwf hdet h h'

theorem stepsIn_reflTransGen : ∀ {k : ℕ} {c d : Config A}, T.StepsIn k c d →
    Relation.ReflTransGen T.Step c d
  | 0, _, _, h => h ▸ Relation.ReflTransGen.refl
  | _ + 1, _, _, ⟨_, he, h⟩ => Relation.ReflTransGen.head he (stepsIn_reflTransGen h)

theorem stepsIn_succ : ∀ {k : ℕ} {c d e : Config A}, T.StepsIn k c d → T.Step d e →
    T.StepsIn (k + 1) c e
  | 0, _, _, _, h, hs => ⟨_, h ▸ hs, rfl⟩
  | _ + 1, _, _, _, ⟨f, hf, h⟩, hs => ⟨f, hf, stepsIn_succ h hs⟩

end Unique

/-! ### The run is a model -/

section Backward

variable {T}

/-- `c` is reached from an initial configuration in exactly `k` steps. -/
def Reach (k : ℕ) (c : Config A) : Prop := ∃ c₀, T.IsInit c₀ ∧ T.StepsIn k c₀ c

theorem reach_unique (hwf : T.WellFormed) (hdet : T.Deterministic) {k : ℕ} {c d : Config A}
    (hc : Reach (T := T) k c) (hd : Reach (T := T) k d) : c = d := by
  obtain ⟨c₀, hc₀, hc⟩ := hc
  obtain ⟨d₀, hd₀, hd⟩ := hd
  rw [isInit_unique' hwf hdet hc₀ hd₀] at hc
  exact stepsIn_unique hwf hdet hc hd

/-- The run model, when there is an initial configuration: the atoms of the
configuration reached in `t - 1` steps. -/
def runE (T : TMData A) (t : ℤ) : ℕ → List A → Prop
  | 10, [x, a] => ∃ (k : ℕ) (c : Config A), t = k + 1 ∧ Reach (T := T) k c ∧ c.tape x = a
  | 11, [q] => ∃ (k : ℕ) (c : Config A), t = k + 1 ∧ Reach (T := T) k c ∧ c.state = q
  | 12, [p] => ∃ (k : ℕ) (c : Config A), t = k + 1 ∧ Reach (T := T) k c ∧ c.head = p
  | _, _ => False

/-- The model when there is no initial configuration (no start state): the
initial tape and head only. -/
def noStartE (T : TMData A) (t : ℤ) : ℕ → List A → Prop
  | 10, [x, a] => t = 1 ∧ T.InitTape x a
  | 12, [p] => t = 1 ∧ MinPos T.Le T.Posn p
  | _, _ => False

theorem runE_cases {t : ℤ} {R : ℕ} {args : List A} (h : runE T t R args) :
    (R = 10 ∧ args.length = 2) ∨ (R = 11 ∧ args.length = 1) ∨ (R = 12 ∧ args.length = 1) := by
  unfold runE at h
  split at h <;> simp_all

theorem noStartE_cases {t : ℤ} {R : ℕ} {args : List A} (h : noStartE T t R args) :
    (R = 10 ∧ args.length = 2) ∨ (R = 12 ∧ args.length = 1) := by
  unfold noStartE at h
  split at h <;> simp_all

instance (q : Query) (R n : ℕ) : Decidable (q.HasArity R n) := by
  unfold Query.HasArity; infer_instance

theorem hasArity10 : query.HasArity 10 2 := by decide
theorem hasArity11 : query.HasArity 11 1 := by decide
theorem hasArity12 : query.HasArity 12 1 := by decide

theorem forall_rules (P : Rule → Prop) : (∀ r ∈ rules, P r) ↔
    P rules[0] ∧ P rules[1] ∧ P rules[2] ∧ P rules[3] ∧ P rules[4] ∧ P rules[5] ∧
      P rules[6] ∧ P rules[7] ∧ P rules[8] := by
  simp [rules]

end Backward

section Backward2

variable {T}

theorem runE_model (hwf : T.WellFormed) (hdet : T.Deterministic) (hna : ¬ T.AcceptsSpace)
    {c₀ : Config A} (h0 : T.IsInit c₀) : GIsModel query (tdb T) (runE T) := by
  classical
  refine ⟨fun t R args h => ?_, ?_⟩
  · rcases runE_cases h with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact ⟨by simp [idb_eq], hl ▸ hasArity10, fun _ _ => trivial⟩
    · exact ⟨by simp [idb_eq], hl ▸ hasArity11, fun _ _ => trivial⟩
    · exact ⟨by simp [idb_eq], hl ▸ hasArity12, fun _ _ => trivial⟩
  rw [show query.rules = rules from rfl, forall_rules]
  have hr0 : Reach (T := T) 0 c₀ := ⟨c₀, h0, rfl⟩
  -- the configuration of time `t` determines the atoms there
  have cfg : ∀ (t : ℤ) (q p x a : A), runE T t 11 [q] → runE T t 12 [p] → runE T t 10 [x, a] →
      ∃ (k : ℕ) (c : Config A), t = k + 1 ∧ Reach (T := T) k c ∧ c.state = q ∧ c.head = p ∧
        c.tape x = a := by
    intro t q p x a h1 h2 h3
    simp only [runE] at h1 h2 h3
    obtain ⟨k, c, rfl, hc, hq⟩ := h1
    obtain ⟨k', c', hk', hc', hp⟩ := h2
    obtain ⟨k'', c'', hk'', hc'', hx⟩ := h3
    have e1 : k = k' := by omega
    have e2 : k = k'' := by omega
    subst e1 e2
    rw [reach_unique hwf hdet hc' hc] at hp
    rw [reach_unique hwf hdet hc'' hc] at hx
    exact ⟨k, c, rfl, hc, hq, hp, hx⟩
  -- a step fact from the configuration of time `t - 1` gives the configuration of time `t`
  have next : ∀ (k : ℕ) (c : Config A) (q' b p' : A), Reach (T := T) k c →
      StepFact T c.state (c.tape c.head) q' b c.head p' →
      Reach (T := T) (k + 1) ⟨q', p', Function.update c.tape c.head b⟩ := by
    rintro k c q' b p' ⟨d, hd, hk⟩ ⟨τ, htr, hsrc, hrd, hdst, hwr, hmv⟩
    refine ⟨d, hd, stepsIn_succ hk ⟨τ, htr, hsrc, hrd, hdst, by simpa using hwr, ?_, hmv⟩⟩
    intro x hx
    simp [Function.update_of_ne hx]
  have stepCase : ∀ (t : ℤ) (ν : ℕ → A), runE T (t - 1) 11 [ν 2] → runE T (t - 1) 12 [ν 0] →
      runE T (t - 1) 10 [ν 0, ν 1] → StepFact T (ν 2) (ν 1) (ν 3) (ν 4) (ν 0) (ν 5) →
      ∃ (k : ℕ) (c : Config A), t - 1 = k + 1 ∧ Reach (T := T) k c ∧ c.state = ν 2 ∧
        c.head = ν 0 ∧ c.tape (ν 0) = ν 1 ∧
        Reach (T := T) (k + 1) ⟨ν 3, ν 5, Function.update c.tape c.head (ν 4)⟩ := by
    intro t ν h1 h2 h3 hf
    obtain ⟨k, c, hk, hc, hq, hp, hx⟩ := cfg _ _ _ _ _ h1 h2 h3
    refine ⟨k, c, hk, hc, hq, hp, hx, next k c _ _ _ hc ?_⟩
    rw [← hx] at hf
    rw [← hp] at hf
    rw [← hq] at hf
    exact hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ν _ hb
    simp [rules, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨⟨ht, hi⟩, -⟩ := hb
    exact ⟨0, c₀, by omega, hr0, initTape_unique hwf (h0.2.2 _) hi⟩
  · intro t ν _ hb
    simp [rules, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨ht, hi⟩ := hb
    exact ⟨0, c₀, by omega, hr0, hdet.1 _ _ h0.1 hi⟩
  · intro t ν _ hb
    simp [rules, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨ht, hi⟩ := hb
    exact ⟨0, c₀, by omega, hr0, minPos_unique hwf h0.2.1 hi⟩
  · intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨k, c, hk, -, -, -, -, hr⟩ := stepCase t ν hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
    simp only [runE]
    exact ⟨k + 1, _, by push_cast; omega, hr, rfl⟩
  · intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨k, c, hk, -, -, -, -, hr⟩ := stepCase t ν hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
    simp only [runE]
    exact ⟨k + 1, _, by push_cast; omega, hr, rfl⟩
  · intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨k, c, hk, -, -, hp, -, hr⟩ := stepCase t ν hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
    simp only [runE]
    exact ⟨k + 1, _, by push_cast; omega, hr, by simp [hp]⟩
  · intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨k, c, hk, hcr, -, hp, -, hr⟩ := stepCase t ν hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1.2
    obtain ⟨h6, hne⟩ := hb.2.2.2.2
    simp only [runE] at h6 ⊢
    obtain ⟨k', c', hk', hc', hx⟩ := h6
    have e : k = k' := by omega
    subst e
    rw [reach_unique hwf hdet hc' hcr] at hx
    refine ⟨k + 1, _, by push_cast; omega, hr, ?_⟩
    simp only
    rw [Function.update_of_ne (by rw [hp]; exact hne.2), hx]
  · intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨h1, -, hacc⟩ := hb
    simp only [runE] at h1
    obtain ⟨k, c, -, ⟨d, hd, hk⟩, hq⟩ := h1
    exact hna ⟨d, c, hd, stepsIn_reflTransGen hk, hq ▸ hacc⟩
  · intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    obtain ⟨t', -, h⟩ := hb
    simp [runE] at h

theorem noStartE_model (hwf : T.WellFormed) (hns : ∀ q, ¬ T.Start q) :
    GIsModel query (tdb T) (noStartE T) := by
  classical
  refine ⟨fun t R args h => ?_, ?_⟩
  · rcases noStartE_cases h with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact ⟨by simp [idb_eq], hl ▸ hasArity10, fun _ _ => trivial⟩
    · exact ⟨by simp [idb_eq], hl ▸ hasArity12, fun _ _ => trivial⟩
  rw [show query.rules = rules from rfl, forall_rules]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ν _ hb
    simp [rules, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    simp only [noStartE]
    exact ⟨by omega, hb.1.2⟩
  · intro t ν _ hb
    simp [rules, evalOps, GHolds, idb_eq, tdb, Sem] at hb
    exact absurd hb.2 (hns _)
  · intro t ν _ hb
    simp [rules, evalOps, GHolds, idb_eq, tdb, Sem] at hb ⊢
    simp only [noStartE]
    exact ⟨by omega, hb.2⟩
  all_goals
    intro t ν _ hb
    simp [rules, stepBody, evalOps, GHolds, idb_eq, tdb, Sem, noStartE] at hb

theorem exists_minPos [Finite A] (hwf : T.WellFormed) : ∃ p, MinPos T.Le T.Posn p := by
  letI := hwf.1.toLinearOrder
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image {p | T.Posn p} id (Set.toFinite _) hwf.2.1
  exact ⟨p, hp, fun q hq => hmin q hq⟩

theorem exists_initTape (hwf : T.WellFormed) (p : A) : ∃ a, T.InitTape p a := by
  by_cases h : ∃ b, T.Inp p b
  · obtain ⟨b, hb⟩ := h
    exact ⟨b, Or.inl hb⟩
  · obtain ⟨b, hb⟩ := hwf.2.2.2.1
    exact ⟨b, Or.inr ⟨fun b' hb' => h ⟨b', hb'⟩, hb⟩⟩

/-- **If the machine does not accept, the goal is not a certain answer.** -/
theorem not_certain [Finite A] (hwf : T.WellFormed) (hdet : T.Deterministic)
    (hna : ¬ T.AcceptsSpace) : ¬ GCertain query (tdb T) 0 [] := by
  by_cases hs : ∃ q, T.Start q
  · obtain ⟨q, hq⟩ := hs
    obtain ⟨p, hp⟩ := exists_minPos hwf
    choose f hf using exists_initTape hwf
    have h0 : T.IsInit ⟨q, p, f⟩ := ⟨hq, hp, hf⟩
    intro hc
    have := hc _ (runE_model hwf hdet hna h0)
    simp [query, runE] at this
  · push_neg at hs
    intro hc
    have := hc _ (noStartE_model hwf hs)
    simp [query, noStartE] at this

/-- **The goal is a certain answer exactly when the machine accepts.** -/
theorem certain_iff [Finite A] (hwf : T.WellFormed) (hdet : T.Deterministic) :
    GCertain query (tdb T) 0 [] ↔ T.AcceptsSpace :=
  ⟨fun h => by_contra fun hna => not_certain hwf hdet hna h, certain_of_accepts T⟩

end Backward2

end Hard
