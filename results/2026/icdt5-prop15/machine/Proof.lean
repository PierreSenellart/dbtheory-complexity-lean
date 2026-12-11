import Spec
import Proof.Halting
import Proof.Compile

/-!
# Proof of Proposition 15

We reduce the halting problem (on input `0`) to non-entailment `F ⊭ ⊥`, following the paper:
the halting set is Diophantine (`H10.haltSet_dioph`, a consequence of Matiyasevich's theorem
`Dioph.pow_dioph` together with Davis's bounded quantifier theorem `H10.bforall_dioph`), so
it is defined by an equation `P(c, y) = N(c, y)` between polynomials with natural
coefficients. The translation `r` of the paper (`H10.comp`) turns this equation into a filter
formula `F_c` with `F_c ⊨ ⊥` iff the equation has no solution.
-/

open Problem Encodable Nat.Partrec H10

theorem main : MainStatement := by
  classical
  intro hdec
  obtain ⟨β, P, N, hS⟩ := exists_nterm_of_dioph haltSet_dioph
  -- markers of variables
  let vs : List (Unit ⊕ β) := Sum.inl () :: (P.vars ++ N.vars)
  let mk : Unit ⊕ β → ℕ := fun x => vs.idxOf x + 1
  let nx0 := vs.length + 1
  let r1 := comp mk P nx0
  let r2 := comp mk N r1.2.2
  let z := r2.2.2
  let F0 : Formula :=
    .and r1.1 (.and r2.1 (.and (.atom (.eqNat 0 z)) (.atom (.add r1.2.1 r2.2.1 z))))
  let inst : ℕ → Instance := fun c => ⟨z, .and F0 (.atom (.eqNat c 1)), .bot⟩
  -- bookkeeping
  have hnx0 : 2 ≤ nx0 := by simp [nx0, vs]
  have hmk : ∀ x ∈ vs, 1 ≤ mk x ∧ mk x < nx0 := fun x hx => by
    have := List.idxOf_lt_length_of_mem hx
    simp only [mk, nx0]; omega
  have hv1 : ∀ x ∈ P.vars, 1 ≤ mk x ∧ mk x < nx0 := fun x hx => hmk x (by simp [vs, hx])
  have m1 : nx0 ≤ r1.2.2 ∧ 1 ≤ r1.2.1 ∧ r1.2.1 < r1.2.2 ∧
      ∀ m ∈ fmarkers r1.1, 1 ≤ m ∧ m < r1.2.2 := comp_markers mk P nx0 (by omega) hv1
  have hv2 : ∀ x ∈ N.vars, 1 ≤ mk x ∧ mk x < r1.2.2 := fun x hx => by
    have := hmk x (by simp [vs, hx]); omega
  have m2 : r1.2.2 ≤ z ∧ 1 ≤ r2.2.1 ∧ r2.2.1 < z ∧
      ∀ m ∈ fmarkers r2.1, 1 ≤ m ∧ m < z := comp_markers mk N r1.2.2 (by omega) hv2
  have hmk1 : mk (Sum.inl ()) = 1 := by simp [mk, vs]
  have key : ∀ c, IsYes (inst c) ↔ (fun _ => c) ∉ haltSet := by
    intro c
    rw [hS]
    constructor
    · rintro ⟨-, -, -, hent⟩ ⟨t, ht⟩
      let ρ : Unit ⊕ β → ℕ := Sum.elim (fun _ => c) t
      let g0 : ℕ → ℕ := fun m => if h : 1 ≤ m ∧ m < nx0 then ρ (vs[m - 1]'(by omega)) else 0
      have hg0 : ∀ x ∈ vs, g0 (mk x) = ρ x := by
        intro x hx
        have h := hmk x hx
        have hl := List.idxOf_lt_length_of_mem hx
        simp only [g0]
        rw [dite_eq_left h]
        congr 1
        simp only [mk, Nat.add_sub_cancel]
        exact List.getElem_idxOf hl
      obtain ⟨g1, a1, f1, o1⟩ : ∃ g1 : ℕ → ℕ, (∀ m < nx0, g1 m = g0 m) ∧ r1.1.Holds (tup z g1) ∧
          g1 r1.2.1 = P.eval fun x => g0 (mk x) :=
        comp_complete mk z P nx0 (by omega) hv1 (show r1.2.2 ≤ z + 1 by omega) g0
      obtain ⟨g2, a2, f2, o2⟩ : ∃ g2 : ℕ → ℕ, (∀ m < r1.2.2, g2 m = g1 m) ∧
          r2.1.Holds (tup z g2) ∧ g2 r2.2.1 = N.eval fun x => g1 (mk x) :=
        comp_complete mk z N r1.2.2 (by omega) hv2 (show z ≤ z + 1 by omega) g1
      apply hent (tup z (Function.update g2 z 0))
      simp only [inst, F0, Formula.Holds, FilterAtom.Holds]
      refine ⟨⟨(holds_congr _ _ _ fun m hm => ?_).1 f1, (holds_congr _ _ _ fun m hm => ?_).1 f2,
        ?_, ?_⟩, ?_⟩
      · have := m1.2.2.2 m hm
        rw [markerVal_tup _ this.1 (by omega), markerVal_tup _ this.1 (by omega),
          Function.update_of_ne (by omega), a2 m (by omega)]
      · have := m2.2.2.2 m hm
        rw [markerVal_tup _ this.1 (by omega), markerVal_tup _ this.1 (by omega),
          Function.update_of_ne (by omega)]
      · rw [markerVal_tup _ (by omega) le_rfl, Function.update_self]
      · refine ⟨_, _, _, markerVal_tup _ (by omega) (by omega),
          markerVal_tup _ (by omega) (by omega), markerVal_tup _ (by omega) le_rfl, ?_⟩
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), a2 _ m1.2.2.1, o1, o2, add_zero]
        rw [NTerm.eval_congr P _ ρ fun x hx => hg0 x (by simp [vs, hx]),
          NTerm.eval_congr N _ ρ fun x hx => by
            rw [a1 _ (hmk x (by simp [vs, hx])).2]; exact hg0 x (by simp [vs, hx])]
        exact ht
      · rw [markerVal_tup _ le_rfl (by omega), Function.update_of_ne (by omega), a2 1 (by omega),
          a1 1 (by omega)]
        simp only [g0]
        split_ifs with h'
        · rfl
        · exact absurd ⟨le_rfl, by omega⟩ h'
    · intro hno
      refine ⟨show 0 < z by omega, ?_, trivial, ?_⟩
      · apply wellFormed_of_markers
        intro m hm
        show 1 ≤ m ∧ m ≤ z
        simp only [inst, F0, fmarkers, atomMarkers, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hm
        rcases hm with ((hm | hm | hm | hm) | hm)
        · have := m1.2.2.2 m hm; exact ⟨this.1, by omega⟩
        · have := m2.2.2.2 m hm; exact ⟨this.1, by omega⟩
        · exact ⟨by omega, by omega⟩
        · rcases hm with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      · intro cc hF
        simp only [inst, F0, Formula.Holds, FilterAtom.Holds] at hF
        obtain ⟨⟨h1, h2, h3, a, b, d, ha, hb, hd, e⟩, h5⟩ := hF
        rw [h3] at hd
        simp only [Option.some.injEq, Const.num.injEq] at hd
        have sa := comp_sound mk cc P nx0 h1 a ha
        have sb := comp_sound mk cc N r1.2.2 h2 b hb
        apply hno
        refine ⟨fun j => valOf cc (mk (Sum.inr j)), ?_⟩
        have hρ : Sum.elim (fun _ => c) (fun j => valOf cc (mk (Sum.inr j))) =
            fun x => valOf cc (mk x) := by
          funext x
          rcases x with ⟨⟩ | j
          · simp only [Sum.elim_inl]
            rw [show mk (Sum.inl ()) = 1 from hmk1, valOf_eq h5]
          · rfl
        rw [hρ, ← sa, ← sb, e, ← hd, add_zero]
  -- the reduction is computable
  have hinst : Primrec inst := by
    apply Primrec.encode_iff.1
    have he : ∀ c, encode (inst c) = Nat.pair z (Nat.pair (3 * Nat.pair (Spec.formulaToNat F0)
        (3 * (2 * (2 * Nat.pair c 1 + 1) + 1) + 2) + 3) 1) := fun c => rfl
    simp only [he]
    refine Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp ?_ (Primrec.const _))
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) (Primrec₂.natPair.comp (Primrec.const _) ?_))
      (Primrec.const _)
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) ?_) (Primrec.const _)
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) ?_) (Primrec.const _)
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _)
      (Primrec₂.natPair.comp Primrec.id (Primrec.const _))) (Primrec.const _)
  have hcomp : Computable fun code : Code => inst (encode code) :=
    (hinst.comp Primrec.encode).to_comp
  -- conclude with the undecidability of the halting problem
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 hdec
  have hred : ComputablePred fun code : Code => ¬ (Code.eval code 0).Dom := by
    refine ComputablePred.computable_iff.2 ⟨fun code => f (inst (encode code)), hf.comp hcomp, ?_⟩
    funext code
    have h1 := congrFun hfeq (inst (encode code))
    rw [← h1, key, dom_iff]
    rfl
  apply ComputablePred.halting_problem 0
  have := hred.not
  simpa only [not_not] using this
