import Proof.MemCorr

/-!
# Membership in PTIME
-/

set_option linter.deprecated false
set_option linter.style.haveILetI false

namespace WhyMin.Mem
open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {q : Param} {A : Type} [(L q).Structure A] [LinearOrder A]

theorem lfp_iff [Nonempty A] {ι : A → ℕ} (hι : Function.Injective ι) (o : Option (EP q)) (Q : IP q)
    (rem : Fin (remAr q o) → A) (u : Fin Q.1.arity → A) :
    lfpAssign (rules q) (o, Q) (Fin.append rem u) ↔
      Der q.program (Sset ι o rem) ⟨Q.1, List.ofFn (ι ∘ u)⟩ := by
  constructor
  · intro h
    have := derives_der hι (p := ⟨(o, Q), Fin.append rem u⟩) h
    simpa only [Fin.append_left, Fin.append_right] using this
  · intro h
    exact der_derives hι o rem h Q u rfl

/-- Reading the output sentence at an assignment `ρ`. -/
abbrev SR (ρ : (blk q).Assignment A) (φ : (LL q).Sentence) : Prop :=
  @Sentence.Realize (LL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) φ

section Realize
variable (ρ : (blk q).Assignment A)

theorem sr_wfF : SR ρ (wfF q) ↔ wellFormed q A := by
  letI := (blk q).structure ρ
  rw [wellFormed_iff]
  simp only [SR, wfF, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel, Formula.realize_iExsUnique, Term.realize_var, Sum.elim_inr]
  have : (fun i : Fin 0 => (![] : Fin 0 → (LL q).Term Empty) i |>.realize
      (default : Empty → A)) = ![] := Subsingleton.elim _ _
  rw [this]
  exact Iff.rfl

theorem sr_subInDbF : SR ρ (subInDbF q) ↔ ∀ P : EP q, ∀ args : Fin P.1.arity → A,
    RelMap (factRel q .sub P.1 P.2) args → RelMap (factRel q .db P.1 P.2) args := by
  letI := (blk q).structure ρ
  simp only [SR, subInDbF, Sentence.Realize]
  rw [realize_conj_map]
  simp only [Finset.mem_toList, Finset.mem_attach, true_implies, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel, Term.realize_var, Sum.elim_inr]
  exact Iff.rfl

theorem sr_inDomF {β : Type} (y : β) (w : β → A) :
    @Formula.Realize (LL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) _ (inDomF q y) w ↔
      ∃ P : EP q, ∃ j : Fin P.1.arity, ∃ args : Fin P.1.arity → A,
        RelMap (factRel q .db P.1 P.2) args ∧ args j = w y := by
  letI := (blk q).structure ρ
  simp only [inDomF]
  rw [realize_disj]
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_attach, true_and, List.mem_map,
    List.mem_finRange]
  constructor
  · rintro ⟨φ, ⟨P, j, rfl⟩, h⟩
    simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel, Term.realize_var,
      Sum.elim_inr, Formula.realize_equal, Sum.elim_inl] at h
    obtain ⟨args, h1, h2⟩ := h
    exact ⟨P, j, args, h1, h2⟩
  · rintro ⟨P, j, args, h1, h2⟩
    refine ⟨_, ⟨P, j, rfl⟩, ?_⟩
    simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel, Term.realize_var,
      Sum.elim_inr, Formula.realize_equal, Sum.elim_inl]
    exact ⟨args, h1, h2⟩

theorem sr_tupDomF : SR ρ (tupDomF q) ↔ ∀ t : Fin q.answer.arity → A, RelMap (tupRel q) t →
    ∀ i, ∃ P : EP q, ∃ j : Fin P.1.arity, ∃ args : Fin P.1.arity → A,
      RelMap (factRel q .db P.1 P.2) args ∧ args j = t i := by
  letI := (blk q).structure ρ
  simp only [SR, tupDomF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel, Term.realize_var, Sum.elim_inr]
  refine forall_congr' fun t => imp_congr Iff.rfl ?_
  rw [realize_conj_map]
  simp only [List.mem_finRange, true_implies]
  exact forall_congr' fun i => sr_inDomF ρ _ _

theorem sr_mainF : SR ρ (mainF q) ↔ ∃ t : Fin q.answer.arity → A, RelMap (tupRel q) t ∧
    ρ (none, RQ q) (Fin.append (fun j : Fin 0 => j.elim0) t) ∧
    ∀ P : EP q, ∀ args : Fin P.1.arity → A, RelMap (factRel q .sub P.1 P.2) args →
      ¬ρ (some P, RQ q) (Fin.append args t) := by
  letI := (blk q).structure ρ
  simp only [SR, mainF, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel, Term.realize_var, Sum.elim_inr, and_assoc]
  refine exists_congr fun t => and_congr Iff.rfl (and_congr ?_ ?_)
  · have : (fun i => Term.realize (Sum.elim (default : Empty → A) t)
        (Fin.append (fun j : Fin 0 => j.elim0) (fun j => (Term.var (Sum.inr j) :
          (LL q).Term (Empty ⊕ Fin q.answer.arity))) i)) =
        Fin.append (fun j : Fin 0 => j.elim0) t := by
      funext i
      refine Fin.addCases (fun k => k.elim0) (fun k => ?_) i
      simp
    rw [this]
    exact Iff.rfl
  · rw [realize_conj_map]
    simp only [Finset.mem_toList, Finset.mem_attach, true_implies]
    refine forall_congr' fun P => ?_
    simp only [Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_not, Formula.realize_rel, Term.realize_var,
      Sum.elim_inr]
    refine forall_congr' fun args => imp_congr Iff.rfl (not_congr ?_)
    have : (fun i => Term.realize (Sum.elim (Sum.elim (default : Empty → A) t) args)
        (Fin.append (fun j => (Term.var (Sum.inr j) :
          (LL q).Term ((Empty ⊕ Fin q.answer.arity) ⊕ Fin P.1.arity)))
          (fun j => Term.var (Sum.inl (Sum.inr j))) i)) = Fin.append args t := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [this]
    exact Iff.rfl

end Realize

omit [LinearOrder A] in
theorem mem_factsOf_iff {ι : A → ℕ} (hι : Function.Injective ι) (k : Part) (P : EP q)
    (args : Fin P.1.arity → A) :
    (⟨P.1, List.ofFn (ι ∘ args)⟩ : Fact) ∈ factsOf q k ι ↔ RelMap (factRel q k P.1 P.2) args := by
  constructor
  · rintro ⟨p, hp, args', hrel, he⟩
    simp only [Fact.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have := List.ofFn_injective he
    have : args = args' := funext fun j => hι (congrFun this j)
    subst this
    exact hrel
  · intro h
    exact ⟨P.1, P.2, args, h, rfl⟩

theorem holds_iff [Finite A] [Nonempty A] :
    (wellFormed q ⊓ problem q) A ↔ (lfpDef q).Holds A := by
  have hout : (lfpDef q).Holds A ↔ SR (lfpAssign (rules q)) (out q) := Iff.rfl
  rw [hout]
  simp only [SR, out, Sentence.Realize, Formula.realize_inf]
  change _ ↔ ((SR _ (wfF q) ∧ SR _ (subInDbF q)) ∧ SR _ (tupDomF q)) ∧ SR _ (mainF q)
  rw [sr_wfF, sr_subInDbF, sr_tupDomF, sr_mainF]
  by_cases hwf : wellFormed q A
  swap
  · rw [DescriptiveComplexity.DecisionProblem.min_holds]
    exact ⟨fun h => absurd h.1 hwf, fun h => absurd h.1.1.1 hwf⟩
  obtain ⟨ι, hι⟩ := exists_injective_nat (A := A)
  obtain ⟨-, t0, ht0, huniq⟩ := wellFormed_iff.mp hwf
  obtain ⟨x, hx, hxt⟩ := exists_reads ι t0 ht0
  rw [inf_iff_of_reads hι hx hwf, isYes_iff]
  have hsub : (↑x.sub : Set Fact) = factsOf q .sub ι := hx.1 .sub
  have hdb : (↑x.db : Set Fact) = factsOf q .db ι := hx.1 .db
  have hmemsub : ∀ f, f ∈ x.sub ↔ f ∈ factsOf q .sub ι := fun f => by
    rw [← hsub]; rfl
  have hmemdb : ∀ f, f ∈ x.db ↔ f ∈ factsOf q .db ι := fun f => by
    rw [← hdb]; rfl
  -- the three conditions
  have hS : x.sub ⊆ x.db ↔ ∀ P : EP q, ∀ args : Fin P.1.arity → A,
      RelMap (factRel q .sub P.1 P.2) args → RelMap (factRel q .db P.1 P.2) args := by
    constructor
    · intro h P args hr
      exact (mem_factsOf_iff hι .db P args).mp
        ((hmemdb _).mp (h ((hmemsub _).mpr ((mem_factsOf_iff hι .sub P args).mpr hr))))
    · intro h f hf
      obtain ⟨p, hp, args, hr, rfl⟩ := (hmemsub f).mp hf
      exact (hmemdb _).mpr ((mem_factsOf_iff hι .db ⟨p, hp⟩ args).mpr (h ⟨p, hp⟩ args hr))
  have hT : (∀ c ∈ x.tuple, c ∈ dom x.db) ↔ ∀ t : Fin q.answer.arity → A,
      RelMap (tupRel q) t → ∀ i, ∃ P : EP q, ∃ j : Fin P.1.arity, ∃ args : Fin P.1.arity → A,
        RelMap (factRel q .db P.1 P.2) args ∧ args j = t i := by
    constructor
    · intro h t ht i
      rw [huniq t ht]
      have hc : ι (t0 i) ∈ x.tuple := by rw [hxt]; simp
      obtain ⟨f, hf, hcf⟩ := h _ hc
      obtain ⟨p, hp, args, hr, rfl⟩ := (hmemdb f).mp hf
      simp only [List.mem_ofFn, Function.comp_apply] at hcf
      obtain ⟨j, hj⟩ := hcf
      exact ⟨⟨p, hp⟩, j, args, hr, hι hj⟩
    · intro h c hc
      rw [hxt] at hc
      simp only [List.mem_ofFn, Function.comp_apply] at hc
      obtain ⟨i, rfl⟩ := hc
      obtain ⟨P, j, args, hr, hj⟩ := h t0 ht0 i
      refine ⟨⟨P.1, List.ofFn (ι ∘ args)⟩, (hmemdb _).mpr ⟨P.1, P.2, args, hr, rfl⟩, ?_⟩
      simp only [List.mem_ofFn, Function.comp_apply]
      exact ⟨j, by rw [hj]⟩
  have hM : (Der q.program ↑x.sub ⟨q.answer, x.tuple⟩ ∧
      ∀ α ∈ x.sub, ¬Der q.program (↑x.sub \ {α}) ⟨q.answer, x.tuple⟩) ↔
      ∃ t : Fin q.answer.arity → A, RelMap (tupRel q) t ∧
        lfpAssign (rules q) (none, RQ q) (Fin.append (fun j : Fin 0 => j.elim0) t) ∧
        ∀ P : EP q, ∀ args : Fin P.1.arity → A, RelMap (factRel q .sub P.1 P.2) args →
          ¬lfpAssign (rules q) (some P, RQ q) (Fin.append args t) := by
    have h0 : lfpAssign (rules q) (none, RQ q) (Fin.append (fun j : Fin 0 => j.elim0) t0) ↔
        Der q.program ↑x.sub ⟨q.answer, x.tuple⟩ := by
      rw [lfp_iff hι none (RQ q) (fun j : Fin 0 => j.elim0) t0, hxt, hsub]
      simp [Sset, remFact]
    have h1 : ∀ (P : EP q) (args : Fin P.1.arity → A),
        lfpAssign (rules q) (some P, RQ q) (Fin.append args t0) ↔
          Der q.program (↑x.sub \ {⟨P.1, List.ofFn (ι ∘ args)⟩}) ⟨q.answer, x.tuple⟩ := by
      intro P args
      rw [lfp_iff hι (some P) (RQ q) args t0, hxt, hsub]
      rfl
    constructor
    · rintro ⟨hd, hn⟩
      refine ⟨t0, ht0, h0.mpr hd, fun P args hr hl => ?_⟩
      exact hn _ ((hmemsub _).mpr ((mem_factsOf_iff hι .sub P args).mpr hr)) ((h1 P args).mp hl)
    · rintro ⟨t, ht, hd, hn⟩
      rw [huniq t ht] at hd hn
      refine ⟨h0.mp hd, fun α hα hl => ?_⟩
      obtain ⟨p, hp, args, hr, rfl⟩ := (hmemsub α).mp hα
      exact hn ⟨p, hp⟩ args hr ((h1 ⟨p, hp⟩ args).mpr hl)
  rw [hS, hT, ← hM]
  have hdbo := databaseOver_of_reads hx .db
  have hlen := tuple_length_of_reads hx
  constructor
  · rintro ⟨-, -, h2, h3, h4, h5⟩
    exact ⟨⟨⟨hwf, h3⟩, h2⟩, h4, h5⟩
  · rintro ⟨⟨⟨-, h3⟩, h2⟩, h4, h5⟩
    exact ⟨hdbo, hlen, h2, h3, h4, h5⟩

/-- **Membership**: `WhyMinimal_PT[Q]` is in PTIME for every Datalog query `Q`. -/
theorem mem_PTIME (q : Param) : (wellFormed q ⊓ problem q) ∈ PTIME :=
  (lfpDefinable_iff_mem_PTIME _).mp ⟨lfpDef q, fun _ _ _ _ _ => holds_iff⟩

end WhyMin.Mem
