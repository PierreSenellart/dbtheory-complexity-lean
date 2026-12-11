import Proof.Mem.Growth

/-!
# `WhyMultiplicity_NR[Q]` is in PSPACE, for every Datalog query `Q`
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

variable (Q : Param)

abbrev encV : Instance × List Bool ↪ List Bool := encPair Spec.enc encBits

theorem blocks4_pt : ComputableInPolyTime (fun p : Instance × List Bool =>
    blocks4 (W Q p.1) (Rnd Q p.1) p.2) encV (encList encBits) := by
  unfold blocks4
  have ha : ComputableInPolyTime (fun p : Instance × List Bool => p.1) encV Spec.enc :=
    ComputableInPolyTime.fst _ _
  have hW := W_pt Q ha
  have h4W : ComputableInPolyTime (fun p : Instance × List Bool => 4 * W Q p.1) encV encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hW
  exact ComputableInPolyTime.mapWithInput (f := fun p r => (p.2.drop (4 * W Q p.1 * r)).take
    (4 * W Q p.1)) (ComputableInPolyTime.range.comp (Rnd_pt Q ha))
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_mul' (h4W.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))) (h4W.comp (ComputableInPolyTime.fst _ _)))

theorem step_eq2 (p : Instance × List Bool) (st : St) (blk : List Bool) :
    step Q p.1 st blk = step2 Q p.1 st (GeneralizedGeography.moverBits (W Q p.1) true blk)
      (GeneralizedGeography.moverBits (W Q p.1) false (blk.drop (2 * W Q p.1))) := rfl

theorem Len_le (p : Instance × List Bool) : Len p.1 ≤ (encV p).length :=
  length_le_encPair_left Spec.enc encBits p

theorem growth_bd (p : Instance × List Bool) (st : St) (blk : List Bool) :
    (encSt (step Q p.1 st blk)).length ≤
      (encSt st).length + (2 * Gb Q 1 + 14) * ((encV p).length + 1) ^ 2 := by
  rw [step_eq2]
  have h0 := step2_growth Q p.1 st (GeneralizedGeography.moverBits (W Q p.1) true blk)
    (GeneralizedGeography.moverBits (W Q p.1) false (blk.drop (2 * W Q p.1)))
  have h1 := grow_le Q p.1
  have h2 := Len_le p
  have h3 : (Len p.1 + 1) ^ 2 ≤ ((encV p).length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 := Nat.mul_le_mul_left (2 * Gb Q 1 + 14) h3
  generalize (encSt (step2 Q p.1 st (GeneralizedGeography.moverBits (W Q p.1) true blk)
    (GeneralizedGeography.moverBits (W Q p.1) false (blk.drop (2 * W Q p.1))))).length = A at *
  generalize (encSt st).length = B at *
  generalize grow Q p.1 = C at *
  generalize (2 * Gb Q 1 + 14) * (Len p.1 + 1) ^ 2 = D at *
  generalize (2 * Gb Q 1 + 14) * ((encV p).length + 1) ^ 2 = E at *
  omega

theorem hstep_pt : ComputableInPolyTime (fun q : ((Instance × List Bool) × St) × List Bool =>
    step Q q.1.1.1 q.1.2 q.2) (encPair (encPair encV encSt) encBits) encSt :=
  step_pt Q ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))) ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)

theorem hinit_pt : ComputableInPolyTime (fun p : Instance × List Bool => init Q p.1) encV encSt := by
  have ha : ComputableInPolyTime (fun p : Instance × List Bool => p.1) encV Spec.enc :=
    ComputableInPolyTime.fst _ _
  exact (ComputableInPolyTime.const _).prod ((ComputableInPolyTime.cons'
    (Hard.fact_mk (ComputableInPolyTime.const Q.answer) (inst_tuple ha))
    (ComputableInPolyTime.const [])).prod ((B0_pt ha).prod (ComputableInPolyTime.const [])))

theorem growth_pb : PolyBounded (fun p : Instance × List Bool => (encV p).length)
    (fun p => (2 * Gb Q 1 + 14) * ((encV p).length + 1) ^ 2) :=
  PolyBounded.of_forall_le (2 * Gb Q 1 + 14) 2 fun _ => le_rfl

theorem fold_pt : ComputableInPolyTime (fun p : Instance × List Bool =>
    (blocks4 (W Q p.1) (Rnd Q p.1) p.2).foldl (step Q p.1) (init Q p.1)) encV encSt := by
  have hc : ComputableInPolyTime (fun p : Instance × List Bool => blocks4 (W Q p.1) (Rnd Q p.1) p.2)
      encV (encList encBits) ∧
      ComputableInPolyTime (fun q : ((Instance × List Bool) × St) × List Bool =>
        step Q q.1.1.1 q.1.2 q.2) (encPair (encPair encV encSt) encBits) encSt ∧
      ListEncoding encBits (encList encBits) ∧ SizedListEncoding encBits (encList encBits) :=
    ⟨blocks4_pt Q, hstep_pt Q, inferInstance, inferInstance⟩
  have hb : PolyBounded (fun p : Instance × List Bool => (encV p).length)
      (fun p => (2 * Gb Q 1 + 14) * ((encV p).length + 1) ^ 2) ∧
      ∀ (p : Instance × List Bool) (st : St) (blk : List Bool),
        blk ∈ blocks4 (W Q p.1) (Rnd Q p.1) p.2 →
        (encSt (step Q p.1 st blk)).length ≤
          (encSt st).length + (2 * Gb Q 1 + 14) * ((encV p).length + 1) ^ 2 :=
    ⟨growth_pb Q, fun p st blk _ => growth_bd Q p st blk⟩
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth (hinit_pt Q) hc hb

theorem V_pt : ComputableInPolyTime (V Q) encV encBool :=
  ComputableInPolyTime.optionGetDWithInput ((ComputableInPolyTime.fst _ _).comp (fold_pt Q))
    (ComputableInPolyTime.const false)

/-! ### The number of moves -/

noncomputable def Cc : ℕ := 2 * (Rn Q + Vm Q + 2) * (((preds Q).length + 1) * (bm Q + 1) + 2)

noncomputable def pp : Polynomial ℕ := Polynomial.C (Cc Q) * (Polynomial.X + 1) ^ (Am Q + 2)

theorem moves_le (a : Instance) : 2 * W Q a * Rnd Q a ≤ (pp Q).eval (Len a) := by
  set L := Len a
  have hp : 1 ≤ (L + 1) ^ Am Q := Nat.one_le_pow _ _ (by omega)
  have hW : W Q a ≤ (Rn Q + Vm Q + 2) * (L + 1) ^ 2 := by
    unfold W
    nlinarith
  have hR : Rnd Q a ≤ (((preds Q).length + 1) * (bm Q + 1) + 2) * (L + 1) ^ Am Q := by
    unfold Rnd
    nlinarith
  simp only [pp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Cc]
  rw [pow_add]
  have := Nat.mul_le_mul hW hR
  nlinarith

/-- The problem decided by the game. -/
def G : Set Instance :=
  {a | Alternation true (List.replicate (2 * (pp Q).eval (Spec.enc a).length) 1)
    fun w => V Q (a, w) = true}

theorem G_mem : G Q ∈ PSPACE Spec.enc :=
  IsGameVerifier.mem_PSPACE (V_pt Q) fun _ => Iff.rfl

theorem inWhy_iff (a : Instance) (hwf : WellFormed Q a) : InWhyMultNR Q a ↔ a ∈ G Q := by
  rw [game_correct Q a hwf]
  have hle := moves_le Q a
  simp only [G, Set.mem_setOf_eq]
  change _ ↔ Alternation true (List.replicate (2 * (pp Q).eval (Len a)) 1) _
  rw [← Nat.add_sub_cancel' (show 4 * W Q a * Rnd Q a ≤ 2 * (pp Q).eval (Len a) by nlinarith),
    List.replicate_add, alternation_append_iff (fun z => by
      rw [sum_replicate_one]
      simp only [V, blocks4_take])]
  rfl

/-! ### Well-formedness -/

noncomputable def edbAr : List (ℕ × ℕ) :=
  ((rl Q).flatMap fun σ => σ.atoms.map fun b => (b.pred, b.vars.length)).filter
    fun q => decide (q.1 ∈ edbL Q)

noncomputable def ansAr : List ℕ :=
  (((rl Q).flatMap fun σ => σ.atoms).filter fun b => decide (b.pred = Q.answer)).map
    fun b => b.vars.length

theorem hasArity_iff {p n : ℕ} : HasArity Q p n ↔
    (p, n) ∈ (rl Q).flatMap fun σ => σ.atoms.map fun b => (b.pred, b.vars.length) := by
  simp only [HasArity, List.mem_flatMap, List.mem_map, mem_rl, Prod.mk.injEq]

theorem overEdb_iff (f : Fact) : OverEdb Q f ↔ (f.pred, f.args.length) ∈ edbAr Q := by
  simp only [edbAr, List.mem_filter, decide_eq_true_eq, mem_edbL_iff, ← hasArity_iff, OverEdb,
    OverSch]
  exact And.comm

theorem hasArity_answer_iff (n : ℕ) : HasArity Q Q.answer n ↔ n ∈ ansAr Q := by
  simp only [ansAr, HasArity, List.mem_map, List.mem_filter, List.mem_flatMap, mem_rl,
    decide_eq_true_eq]
  constructor
  · rintro ⟨σ, hσ, b, hb, h1, h2⟩; exact ⟨b, ⟨⟨σ, hσ, hb⟩, h1⟩, h2⟩
  · rintro ⟨b, ⟨⟨σ, hσ, hb⟩, h1⟩, h2⟩; exact ⟨σ, hσ, b, hb, h1, h2⟩

/-- A Boolean test of well-formedness. -/
noncomputable def wfB (a : Instance) : Bool :=
  (dbL a).all (fun f => decide ((f.pred, f.args.length) ∈ edbAr Q)) &&
  decide (a.tuple.length ∈ ansAr Q) &&
  a.tuple.all (fun c => decide (c ∈ domL a)) &&
  (bagL a).all (fun p => decide (p.1 ∈ dbL a) && decide (0 < p.2)) &&
  (bagL a).all (fun p => (bagL a).all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2))

theorem wfB_iff (a : Instance) : wfB Q a = true ↔ WellFormed Q a := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, mem_dbL, mem_bagL,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, WellFormed, ← overEdb_iff,
    ← hasArity_answer_iff, mem_domL]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, fun p hp q hq hpq => (h5 p hp q hq).resolve_left (not_not.2 hpq)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun p hp q hq => ?_⟩
    by_cases hpq : p.1 = q.1
    · exact Or.inr (h5 p hp q hq hpq)
    · exact Or.inl hpq

theorem wfB_pt : ComputableInPolyTime (wfB Q) Spec.enc encBool := by
  have ha : ComputableInPolyTime (fun a : Instance => a) Spec.enc Spec.enc :=
    ComputableInPolyTime.id'
  have hpa : ComputableInPolyTime (fun c : Instance × Fact => (c.2.pred, c.2.args.length))
      (encPair Spec.enc encF) (encPair encNat encUnary) :=
    (fact_pred (ComputableInPolyTime.snd _ _)).prod
      ((ComputableInPolyTime.length_list _).comp (fact_args (ComputableInPolyTime.snd _ _)))
  have h1 : ComputableInPolyTime (fun a : Instance => (dbL a).all
      fun f => decide ((f.pred, f.args.length) ∈ edbAr Q)) Spec.enc encBool :=
    ComputableInPolyTime.allWithInput (test := fun _ f => decide ((f.pred, f.args.length) ∈ edbAr Q))
      (dbL_pt ha) (ComputableInPolyTime.decide_mem (ComputableInPolyTime.const _) hpa)
  have h2 : ComputableInPolyTime (fun a : Instance => decide (a.tuple.length ∈ ansAr Q)) Spec.enc
      encBool :=
    ComputableInPolyTime.decide_mem (encA := encUnary) (ComputableInPolyTime.const _)
      ((ComputableInPolyTime.length_list _).comp (inst_tuple ha))
  have h3 : ComputableInPolyTime (fun a : Instance => a.tuple.all fun c => decide (c ∈ domL a))
      Spec.enc encBool :=
    ComputableInPolyTime.allWithInput (test := fun a c => decide (c ∈ domL a)) (inst_tuple ha)
      (ComputableInPolyTime.decide_mem ((domL_pt ha).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hpos : ComputableInPolyTime (fun c : Instance × (Fact × ℕ) => decide (0 < c.2.2))
      (encPair Spec.enc (encPair encF encNat)) encBool := by
    have := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.snd encF encNat).comp
        (ComputableInPolyTime.snd Spec.enc (encPair encF encNat)))
      (ComputableInPolyTime.const (encIn := encPair Spec.enc (encPair encF encNat))
        (encOut := encNat) 0))
    convert this using 2 with c
    simp [Nat.pos_iff_ne_zero]
  have h4 : ComputableInPolyTime (fun a : Instance => (bagL a).all
      fun p => decide (p.1 ∈ dbL a) && decide (0 < p.2)) Spec.enc encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (a : Instance) (p : Fact × ℕ) => decide (p.1 ∈ dbL a) && decide (0 < p.2))
      (bagL_pt ha) (ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.decide_mem
        ((dbL_pt ha).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
        hpos))
  have h5 : ComputableInPolyTime (fun a : Instance => (bagL a).all
      fun p => (bagL a).all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)) Spec.enc encBool :=
    ComputableInPolyTime.allWithInput (test := fun (a : Instance) (p : Fact × ℕ) => (bagL a).all
      fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)) (bagL_pt ha)
      (ComputableInPolyTime.allWithInput (test := fun (c : Instance × (Fact × ℕ)) (q : Fact × ℕ) =>
        !decide (c.2.1 = q.1) || decide (c.2.2 = q.2))
        ((bagL_pt ha).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq'
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
              (ComputableInPolyTime.fst _ _)))
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
          (ComputableInPolyTime.decide_eq'
            ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
              (ComputableInPolyTime.fst _ _)))
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))))
  unfold wfB
  exact ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
      (h1.prod h2)).prod h3)).prod h4)).prod h5)

theorem wf_mem : {a | WellFormed Q a} ∈ PSPACE Spec.enc :=
  ⟨wfB Q, ComputableInPolySpace.of_polyTime (wfB_pt Q), fun a => (wfB_iff Q a).symm⟩

/-- **`WhyMultiplicity_NR[Q]` is in PSPACE.** -/
theorem mem_PSPACE : {i | IsYes Q i} ∈ PSPACE Spec.enc := by
  have : {i | IsYes Q i} = {a | WellFormed Q a} ∩ G Q := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, IsYes]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (inWhy_iff Q a h1).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (inWhy_iff Q a h1).2 h2⟩⟩
  rw [this]
  exact inter_mem_PSPACE (wf_mem Q) (G_mem Q)

end Mem
