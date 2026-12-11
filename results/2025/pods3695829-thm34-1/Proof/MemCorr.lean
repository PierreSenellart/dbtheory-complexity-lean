import Proof.MemLemmas

/-!
# The fixed point computes derivability

`X[o, Q](rem, ū)` is in the least fixed point iff `Q(ι ū)` is derivable from `D'` minus the
removed fact `o(ι rem)`.
-/

set_option linter.deprecated false

namespace WhyMin.Mem
open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {q : Param} {A : Type} [(L q).Structure A] [LinearOrder A] (ι : A → ℕ)

/-- The removed fact. -/
def remFact : (o : Option (EP q)) → (Fin (remAr q o) → A) → Set Fact
  | none, _ => ∅
  | some P, rem => {⟨P.1, List.ofFn (ι ∘ rem)⟩}

/-- `D'` minus the removed fact. -/
def Sset (o : Option (EP q)) (rem : Fin (remAr q o) → A) : Set Fact :=
  factsOf q .sub ι \ remFact ι o rem

/-- The removal condition, semantically. -/
def NR : Option (EP q) → Atom → (Fin (K q) → A) → Prop
  | none, _, _ => True
  | some P, b, v => b.pred = P.1 → ¬∀ j : Fin P.1.arity, v (vIdx q (b.args.getD j 0)) = v (rIdx q j)

variable {ι}

omit [(L q).Structure A] [LinearOrder A] in
theorem ofFn_v {n : ℕ} (v : Fin (K q) → A) (l : List ℕ) (hl : l.length = n) :
    List.ofFn (ι ∘ fun j : Fin n => v (vIdx q (l.getD j 0))) = l.map fun x => ι (v (vIdx q x)) :=
  ofFn_getD l hl (fun x => ι (v (vIdx q x)))

theorem realize_notRem_some (P : EP q) (b : Atom) (hP : b.pred = P.1) (v : Fin (K q) → A) :
    (notRem q (some P) b).Realize v ↔
      ¬∀ j : Fin P.1.arity, v (vIdx q (b.args.getD j 0)) = v (rIdx q j) := by
  simp only [notRem, if_pos hP, Formula.realize_not]
  rw [realize_conj_map]
  simp only [List.mem_finRange, true_implies, Formula.realize_equal, Term.realize_var]

theorem realize_notRem_some' (P : EP q) (b : Atom) (hP : b.pred ≠ P.1) (v : Fin (K q) → A) :
    (notRem q (some P) b).Realize v := by
  simp only [notRem, if_neg hP]
  exact Formula.realize_top.mpr trivial

theorem realize_guard (r : Rule) (o : Option (EP q)) (v : Fin (K q) → A) :
    (clause q r o).guard.Realize v ↔ ∀ b ∈ r.body, (atomGuard q o b).Realize v := by
  simp only [clause, realize_conj, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h b hb; exact h _ b hb rfl
  · rintro h _ b hb rfl; exact h b hb

theorem realize_atomGuard {o : Option (EP q)} {b : Atom} (hb : b.pred ∉ idbF q)
    (v : Fin (K q) → A) :
    (atomGuard q o b).Realize v ↔ ∃ h : b.pred ∈ edbF q.program,
      RelMap (factRel q .sub b.pred h) (fun j => v (vIdx q (b.args.getD j 0))) ∧ NR o b v := by
  unfold atomGuard
  rw [if_neg hb]
  by_cases hE : b.pred ∈ edbF q.program
  · rw [dif_pos hE, Formula.realize_inf]
    refine ⟨fun ⟨h1, h2⟩ => ⟨hE, h1, ?_⟩, fun ⟨_, h1, h2⟩ => ⟨h1, ?_⟩⟩
    · cases o with
      | none => trivial
      | some P =>
        intro hP
        exact (realize_notRem_some P b hP v).mp h2
    · cases o with
      | none => exact Formula.realize_top.mpr trivial
      | some P =>
        by_cases hP : b.pred = P.1
        · exact (realize_notRem_some P b hP v).mpr (h2 hP)
        · exact realize_notRem_some' P b hP v
  · rw [dif_neg hE]
    simp only [Formula.realize_bot, false_iff, not_exists]
    exact fun h => absurd h hE

omit [(L q).Structure A] [LinearOrder A] in
theorem getD_eq_of_map {g : ℕ → ℕ} {b : Atom} {n : ℕ} {F : Fin n → A}
    (hargs : b.args.map g = List.ofFn (ι ∘ F)) (j : Fin n) (hj : j.val < b.args.length)
    {G : ℕ → A} (hG : ∀ x ∈ b.args, g x = ι (G x)) (hι : Function.Injective ι) :
    G (b.args.getD j 0) = F j := by
  have := congrArg (fun l => l[j.val]?) hargs
  simp only [List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hj,
    Option.map_some, Function.comp_apply] at this
  rw [List.getD_eq_getElem _ _ hj]
  apply hι
  rw [← hG _ (List.getElem_mem hj)]
  simpa [Fin.is_lt] using this

/-- **Direction 1**: the fixed point only contains derivable facts. -/
theorem derives_der (hι : Function.Injective ι) {p : BAtom (blk q) A}
    (h : Derives (rules q) p) :
    Der q.program (Sset ι p.1.1 (fun j => p.2 (Fin.castAdd _ j)))
      ⟨p.1.2.1, List.ofFn (ι ∘ fun j => p.2 (Fin.natAdd _ j))⟩ := by
  induction h with
  | @rule c hc a ha v hg hb ih =>
    obtain ⟨r, hr, o, rfl⟩ := mem_rules.mp hc
    rw [clause_head hr] at ha
    obtain rfl := Option.some.inj ha
    have hwf := q.program_wf r hr
    show Der q.program (Sset ι o fun j => v (argMap q o _ r.head.args (Fin.castAdd _ j)))
      ⟨r.head.pred, List.ofFn (ι ∘ fun j => v (argMap q o _ r.head.args (Fin.natAdd _ j)))⟩
    simp only [argMap_castAdd, argMap_natAdd]
    change Der q.program (Sset ι o fun j => v (rIdx q ↑j)) ⟨r.head.pred,
      List.ofFn (ι ∘ fun j : Fin r.head.pred.arity => v (vIdx q (r.head.args.getD j 0)))⟩
    rw [ofFn_v v _ hwf.2.1]
    refine Der.rule (r := r) (fun x => ι (v (vIdx q x))) hr fun b hb' => ?_
    have hbwf : b.args.length = b.pred.arity := hwf.2.2.1 b hb'
    by_cases hbI : b.pred ∈ idbF q
    · have hsb : mkAtom q o ⟨b.pred, hbI⟩ b.args ∈ (clause q r o).body :=
        mem_bodyAtoms.mpr ⟨b, hb', hbI, rfl⟩
      have := ih _ hsb
      simp only [mkAtom, argMap_castAdd, argMap_natAdd] at this
      change Der q.program (Sset ι o fun j => v (rIdx q ↑j)) ⟨b.pred,
        List.ofFn (ι ∘ fun j : Fin b.pred.arity => v (vIdx q (b.args.getD j 0)))⟩ at this
      rw [ofFn_v v _ hbwf] at this
      exact this
    · obtain ⟨hE, hrel, hnr⟩ := (realize_atomGuard hbI v).mp ((realize_guard r o v).mp hg b hb')
      have hmem : (⟨b.pred, List.ofFn (ι ∘ fun j => v (vIdx q (b.args.getD j 0)))⟩ : Fact) ∈
          factsOf q .sub ι := ⟨b.pred, hE, _, hrel, rfl⟩
      rw [ofFn_v v _ hbwf] at hmem
      refine Der.base ⟨hmem, ?_⟩
      cases o with
      | none => exact id
      | some P =>
        intro heq
        simp only [remFact, Set.mem_singleton_iff, Atom.inst, Fact.mk.injEq] at heq
        obtain ⟨hp, hargs⟩ := heq
        refine hnr hp fun j => ?_
        exact getD_eq_of_map hargs j (by rw [hbwf, hp]; exact j.2) (fun _ _ => rfl) hι

variable [Nonempty A]

/-- **Direction 2**: derivable facts are in the fixed point. -/
theorem der_derives (hι : Function.Injective ι) (o : Option (EP q)) (rem : Fin (remAr q o) → A)
    {f : Fact} (h : Der q.program (Sset ι o rem) f) :
    ∀ (Q : IP q) (u : Fin Q.1.arity → A), f = ⟨Q.1, List.ofFn (ι ∘ u)⟩ →
      Derives (rules q) (⟨(o, Q), Fin.append rem u⟩ : BAtom (blk q) A) := by
  have hSsub : ∀ f ∈ Sset ι o rem, ∀ c ∈ f.args, c ∈ Set.range ι := by
    rintro f ⟨⟨p, hp, args, -, rfl⟩, -⟩ c hc
    simp only [List.mem_ofFn, Function.comp_apply] at hc
    obtain ⟨j, rfl⟩ := hc
    exact ⟨_, rfl⟩
  induction h with
  | base hf =>
    intro Q u heq
    subst heq
    obtain ⟨⟨p, hp, args, -, he⟩, -⟩ := hf
    simp only [Fact.mk.injEq] at he
    rw [← he.1] at hp
    exact absurd Q.2 (edb_not_idb hp)
  | @rule r g hr hbody ih =>
    intro Q u heq
    obtain ⟨Q, hQ⟩ := Q
    simp only [Atom.inst, Fact.mk.injEq] at heq
    obtain ⟨rfl, hargs⟩ := heq
    have hwf := q.program_wf r hr
    have hrange : ∀ b ∈ r.body, ∀ x ∈ b.args, g x ∈ Set.range ι := fun b hb x hx =>
      der_consts q.program_wf hSsub (hbody b hb) _ (List.mem_map_of_mem hx)
    let v : Fin (K q) → A := fun i =>
      if hi : i.val < remAr q o then rem ⟨i.val, hi⟩ else Function.invFun ι (g (i.val - Mx q))
    have hvr : ∀ j : Fin (remAr q o), v (rIdx q j) = rem j := by
      intro j
      have hj : (rIdx q j).val = j.val := rIdx_val (by have := remAr_le o; omega)
      simp only [v, hj, dif_pos j.2]
    have hvv : ∀ x, x < V q → v (vIdx q x) = Function.invFun ι (g x) := by
      intro x hx
      have hj := vIdx_val (q := q) hx
      have hle := remAr_le o
      simp only [v, hj, dif_neg (show ¬ Mx q + x < remAr q o by omega),
        show Mx q + x - Mx q = x by omega]
    have hG : ∀ b ∈ r.body, ∀ x ∈ b.args, g x = ι (v (vIdx q x)) := by
      intro b hb x hx
      rw [hvv x (var_lt hr (List.mem_cons_of_mem _ hb) hx)]
      exact (Function.invFun_eq (hrange b hb x hx)).symm
    have hGh : ∀ x ∈ r.head.args, g x = ι (v (vIdx q x)) := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := hwf.2.2.2 x hx
      exact hG b hb x hxb
    have hd := Derives.rule (rules := rules q) (c := clause q r o) (mem_rules.mpr ⟨r, hr, o, rfl⟩)
      (clause_head hr o) (v := v) ?guard ?body
    case guard =>
      refine (realize_guard r o v).mpr fun b hb => ?_
      by_cases hbI : b.pred ∈ idbF q
      · simp only [atomGuard, if_pos hbI]
        exact Formula.realize_top.mpr trivial
      · refine (realize_atomGuard hbI v).mpr ?_
        have hbS : b.inst g ∈ Sset ι o rem :=
          der_of_not_idb (hbody b hb) (by rw [← mem_idbF]; exact hbI)
        obtain ⟨⟨p, hp, args, hrel, he⟩, hnot⟩ := hbS
        simp only [Atom.inst, Fact.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        have hbwf : b.args.length = b.pred.arity := hwf.2.2.1 b hb
        have hargs' : (fun j : Fin b.pred.arity => v (vIdx q (b.args.getD j 0))) = args :=
          funext fun j => getD_eq_of_map he j (by rw [hbwf]; exact j.2) (hG b hb) hι
        refine ⟨hp, hargs' ▸ hrel, ?_⟩
        cases o with
        | none => trivial
        | some P =>
          intro hP hall
          apply hnot
          simp only [remFact, Set.mem_singleton_iff, Atom.inst, Fact.mk.injEq]
          obtain ⟨P, hPm⟩ := P
          simp only at hP
          subst hP
          refine ⟨rfl, ?_⟩
          rw [he, ← hargs']
          congr 1
          funext j
          simp only [Function.comp_apply, hall j, hvr j]
    case body =>
      intro sb hsb
      obtain ⟨b, hb, hbI, rfl⟩ := mem_bodyAtoms.mp hsb
      have hbwf : b.args.length = b.pred.arity := hwf.2.2.1 b hb
      have := ih b hb ⟨b.pred, hbI⟩ (fun j => v (vIdx q (b.args.getD j 0))) (by
        simp only [Atom.inst, Fact.mk.injEq, true_and]
        rw [ofFn_v v _ hbwf]
        exact List.map_congr_left (hG b hb))
      simp only [mkAtom]
      rw [argMap_eq_append]
      convert this using 3
      funext j
      exact hvr j
    simp only [mkAtom] at hd
    rw [argMap_eq_append] at hd
    convert hd using 3
    · funext j; exact (hvr j).symm
    · funext j
      exact (getD_eq_of_map (b := r.head) hargs j (by rw [hwf.2.1]; exact j.2) hGh hι).symm

end WhyMin.Mem
