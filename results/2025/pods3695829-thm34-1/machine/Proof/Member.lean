import Proof.Eval
import Spec
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# Membership in `P` (upper bound of Theorem 3.4(1))

By Lemma 4.3, `D' ∈ whymin_PT(t̄, D, Q)` iff `R(t̄)` is derivable from `D'` and from no
`D' \ {β}`; each check is a run of the polynomial-time evaluator of `Proof.Eval`.
-/

namespace Problem.Member

open Classical Turing.MultiTapeTM Problem.Eval

/-- The encoding of a fact by its fields. -/
abbrev E3 : F3 ↪ List Bool := encPair encNat (encPair encNat (encList encNat))

/-! ### Polynomial-time certificates -/

@[fun_prop] theorem tuples_poly (k : ℕ) :
    ComputableInPolyTime (fun l => tuples k l) (encList encNat) (encList (encList encNat)) := by
  induction k with
  | zero => exact ComputableInPolyTime.const _
  | succ k ih =>
    simp only [tuples]
    fun_prop

@[fun_prop] theorem domL_poly : ComputableInPolyTime domL (encList E3) (encList encNat) := by
  unfold domL
  fun_prop

@[fun_prop] theorem instT_poly (vs : List ℕ) (a : Atom) :
    ComputableInPolyTime (fun vals => instT vs vals a) (encList encNat) E3 := by
  unfold instT asg
  fun_prop

@[fun_prop] theorem heads_poly (rules : List Rule) :
    ComputableInPolyTime (fun p : List F3 × List F3 => heads rules p.1 p.2)
      (encPair (encList E3) (encList E3)) (encList E3) := by
  unfold heads
  fun_prop

@[fun_prop] theorem cands_poly (preds : List (ℕ × ℕ)) :
    ComputableInPolyTime (fun S => cands preds S) (encList E3) (encList E3) := by
  unfold cands
  fun_prop

@[fun_prop] theorem step_poly (rules : List Rule) (preds : List (ℕ × ℕ)) :
    ComputableInPolyTime (fun p : List F3 × List F3 => Eval.step rules preds p.1 p.2)
      (encPair (encList E3) (encList E3)) (encList E3) := by
  unfold Eval.step
  fun_prop

@[fun_prop] theorem fixp_poly (rules : List Rule) (preds : List (ℕ × ℕ)) :
    ComputableInPolyTime (fun S => fixp rules preds S) (encList E3) (encList E3) := by
  have hcount : ComputableInPolyTime (fun S => (cands preds S).length + 1)
      (encList E3) encUnary := by fun_prop
  exact ComputableInPolyTime.iterateWith .id' hcount (.const [])
    (step_poly rules preds) (cands_poly preds).polyBounded_length
    (fun S n _ => by
      have := iter_sublist rules preds S n
      exact length_encList_sublist E3 this)

/-! ### The decider -/

/-- The extensional predicates of a program, as pairs (name, arity). -/
noncomputable def edbList (Sig : Program) : List (ℕ × ℕ) :=
  ((Sig.toList.flatMap fun r => r.head :: r.body).map fun a => (a.pred.name, a.pred.arity)).filter
    fun q => decide ((⟨q.1, q.2⟩ : Pred) ∉ idb Sig)

theorem mem_edbList {Sig : Program} {n m : ℕ} : (n, m) ∈ edbList Sig ↔ ⟨n, m⟩ ∈ edb Sig := by
  simp only [edbList, List.mem_filter, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    List.mem_cons, decide_eq_true_eq, edb, preds, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨a, ⟨r, hr, ha⟩, he⟩, hn⟩
    refine ⟨⟨r, hr, ?_⟩, hn⟩
    have hp : a.pred = ⟨n, m⟩ := by
      simp only [Prod.mk.injEq] at he
      rw [← he.1, ← he.2]
    rcases ha with rfl | ha
    · exact Or.inl hp
    · exact Or.inr ⟨a, ha, hp⟩
  · rintro ⟨⟨r, hr, h⟩, hn⟩
    refine ⟨?_, hn⟩
    rcases h with h | ⟨a, ha, h⟩
    · exact ⟨r.head, ⟨r, hr, Or.inl rfl⟩, by rw [h]⟩
    · exact ⟨a, ⟨r, hr, Or.inr ha⟩, by rw [h]⟩

/-- The decider, on the facts of `D`, the tuple and the facts of `D'` given as fields. -/
noncomputable def decider (p : Param) (x : List F3 × List ℕ × List F3) : Bool :=
  x.1.all (fun f => decide ((f.1, f.2.1) ∈ edbList p.program) && decide (f.2.2.length = f.2.1)) &&
    decide (x.2.1.length = p.answer.arity) &&
    x.2.1.all (fun c => decide (c ∈ domL x.1)) &&
    x.2.2.all (fun f => decide (f ∈ x.1)) &&
    decide ((p.answer.name, p.answer.arity, x.2.1) ∈
      fixp (ruleList p.program) (idbList p.program) x.2.2) &&
    x.2.2.all (fun β => !decide ((p.answer.name, p.answer.arity, x.2.1) ∈
      fixp (ruleList p.program) (idbList p.program) (x.2.2.filter fun y => decide (y ≠ β))))

theorem decider_poly (p : Param) :
    ComputableInPolyTime (decider p)
      (encPair (encList E3) (encPair (encList encNat) (encList E3))) encBool := by
  unfold decider
  fun_prop

/-! ### From instances to lists of fields -/

instance : Nonempty Fact := ⟨⟨⟨0, 0⟩, []⟩⟩

/-- The facts of a set, as fields, in the order of the canonical listing of the encoding. -/
noncomputable def factList (s : Finset Fact) : List F3 :=
  (Spec.factWords s).map fun w => fields (Function.invFun Spec.encFact w)

theorem mem_factList {s : Finset Fact} {y : F3} : y ∈ factList s ↔ ∃ f ∈ s, fields f = y := by
  simp only [factList, Spec.factWords, List.mem_map, Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨w, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, hf, ?_⟩
    rw [Function.leftInverse_invFun Spec.encFact.injective f]
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, by rw [Function.leftInverse_invFun Spec.encFact.injective f]⟩

theorem fields_mem_factList {s : Finset Fact} {f : Fact} : fields f ∈ factList s ↔ f ∈ s := by
  rw [mem_factList]
  exact ⟨fun ⟨g, hg, he⟩ => fields_injective he ▸ hg, fun h => ⟨f, h, rfl⟩⟩

theorem encFactSet_eq (s : Finset Fact) : Spec.encFactSet s = encList E3 (factList s) := by
  change (Spec.factWords s).flatMap (frame ∘ encBits) = (factList s).flatMap (frame ∘ E3)
  rw [factList, List.flatMap_map]
  apply List.flatMap_congr
  intro w hw
  simp only [Spec.factWords, Finset.mem_sort, Finset.mem_map] at hw
  obtain ⟨f, -, rfl⟩ := hw
  rw [Function.leftInverse_invFun Spec.encFact.injective f]
  rfl

/-- An instance as lists of fields. -/
noncomputable def rep (i : Instance) : List F3 × List ℕ × List F3 :=
  (factList i.db, i.tuple, factList i.sub)

theorem enc_eq (i : Instance) :
    (encPair (encList E3) (encPair (encList encNat) (encList E3))) (rep i) = Spec.enc i := by
  simp only [Spec.enc, Function.Embedding.coeFn_mk, Spec.instFields, encPair_apply, rep,
    encFactSet_eq]

theorem baseSet_factList (s : Finset Fact) : baseSet (factList s) = ↑s := by
  ext f
  simp only [baseSet, Set.mem_setOf_eq, fields_mem_factList, Finset.mem_coe]

theorem baseSet_filter (s : Finset Fact) (β : Fact) :
    baseSet ((factList s).filter fun y => decide (y ≠ fields β)) = ↑s \ {β} := by
  ext f
  simp only [baseSet, Set.mem_setOf_eq, List.mem_filter, fields_mem_factList, ne_eq,
    decide_eq_true_eq, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
  exact and_congr Iff.rfl ⟨fun h he => h (he ▸ rfl), fun h he => h (fields_injective he)⟩

theorem decider_iff (p : Param) (i : Instance) : decider p (rep i) = true ↔ IsYes p i := by
  have hA : (factList i.db).all (fun f => decide ((f.1, f.2.1) ∈ edbList p.program) &&
      decide (f.2.2.length = f.2.1)) = true ↔ DatabaseOver p.program i.db := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_factList,
      DatabaseOver]
    constructor
    · intro h f hf
      have := h (fields f) ⟨f, hf, rfl⟩
      exact ⟨mem_edbList.mp this.1, this.2⟩
    · rintro h _ ⟨f, hf, rfl⟩
      exact ⟨mem_edbList.mpr (h f hf).1, (h f hf).2⟩
  have hC : i.tuple.all (fun c => decide (c ∈ domL (factList i.db))) = true ↔
      ∀ c ∈ i.tuple, c ∈ dom i.db := by
    simp only [List.all_eq_true, decide_eq_true_eq, domL, List.mem_flatMap, mem_factList, dom,
      Set.mem_setOf_eq]
    constructor
    · rintro h c hc
      obtain ⟨_, ⟨f, hf, rfl⟩, hcf⟩ := h c hc
      exact ⟨f, hf, hcf⟩
    · rintro h c hc
      obtain ⟨f, hf, hcf⟩ := h c hc
      exact ⟨_, ⟨f, hf, rfl⟩, hcf⟩
  have hD : (factList i.sub).all (fun f => decide (f ∈ factList i.db)) = true ↔ i.sub ⊆ i.db := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h f hf
      exact fields_mem_factList.mp (h (fields f) (fields_mem_factList.mpr hf))
    · intro h y hy
      obtain ⟨f, hf, rfl⟩ := mem_factList.mp hy
      exact fields_mem_factList.mpr (h hf)
  have hgoal : ((p.answer.name, p.answer.arity, i.tuple) : F3) = fields ⟨p.answer, i.tuple⟩ := rfl
  unfold decider rep IsYes
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    replace h1 := hA.mp h1
    replace h2 := of_decide_eq_true h2
    replace h3 := hC.mp h3
    replace h4 := hD.mp h4
    simp only [List.all_eq_true] at h6
    replace h5 := of_decide_eq_true h5
    have hS : ∀ s : List F3, (∀ x ∈ s, x ∈ factList i.db) → ∀ x ∈ s, (⟨x.1, x.2.1⟩ : Pred) ∉ idb p.program := by
      intro s hs x hx
      obtain ⟨f, hf, rfl⟩ := mem_factList.mp (hs x hx)
      exact (h1 f hf).1.2
    have hsub : ∀ x ∈ factList i.sub, x ∈ factList i.db := fun x hx => by
      obtain ⟨f, hf, rfl⟩ := mem_factList.mp hx
      exact fields_mem_factList.mpr (h4 hf)
    refine ⟨h1, h2, h3, h4, (inWhyMin_iff p.program_wf h1 h4).mpr ⟨?_, fun β hβ hd => ?_⟩⟩
    · rw [hgoal, mem_fixp_iff p.program_wf (hS _ hsub) p.answer_idb, baseSet_factList] at h5
      exact h5
    · have := h6 (fields β) (fields_mem_factList.mpr hβ)
      rw [hgoal, Bool.not_eq_true', decide_eq_false_iff_not, mem_fixp_iff p.program_wf
        (hS _ fun x hx => hsub x (List.mem_of_mem_filter hx)) p.answer_idb,
        baseSet_filter] at this
      exact this hd
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hS : ∀ s : List F3, (∀ x ∈ s, x ∈ factList i.db) → ∀ x ∈ s, (⟨x.1, x.2.1⟩ : Pred) ∉ idb p.program := by
      intro s hs x hx
      obtain ⟨f, hf, rfl⟩ := mem_factList.mp (hs x hx)
      exact (h1 f hf).1.2
    have hsub : ∀ x ∈ factList i.sub, x ∈ factList i.db := fun x hx => by
      obtain ⟨f, hf, rfl⟩ := mem_factList.mp hx
      exact fields_mem_factList.mpr (h4 hf)
    obtain ⟨hd, hnd⟩ := (inWhyMin_iff p.program_wf h1 h4).mp h5
    refine ⟨⟨⟨⟨⟨hA.mpr h1, decide_eq_true h2⟩, hC.mpr h3⟩, hD.mpr h4⟩, decide_eq_true ?_⟩, ?_⟩
    · rw [hgoal, mem_fixp_iff p.program_wf (hS _ hsub) p.answer_idb, baseSet_factList]
      exact hd
    · rw [List.all_eq_true]
      intro y hy
      obtain ⟨β, hβ, rfl⟩ := mem_factList.mp hy
      rw [hgoal, Bool.not_eq_true', decide_eq_false_iff_not, mem_fixp_iff p.program_wf
        (hS _ fun x hx => hsub x (List.mem_of_mem_filter hx)) p.answer_idb,
        baseSet_filter]
      exact hnd β hβ

/-- **Upper bound**: for every fixed class and Datalog query, `WhyMinimal_PT[Q]` is in `P`. -/
theorem mem_P (p : Param) : {i | IsYes p i} ∈ Cslib.Complexity.P Spec.enc := by
  refine ⟨fun i => decider p (rep i), ?_, fun i => (decider_iff p i).symm⟩
  exact (decider_poly p).comp (ComputableInPolyTime.of_eq enc_eq)

end Problem.Member
