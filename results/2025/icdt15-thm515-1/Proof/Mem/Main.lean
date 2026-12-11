import Proof.Mem.Kernel

/-!
# Membership in `Σᵖ₂`
-/

namespace EDF.Mem
open Problem Spec FirstOrder Language DescriptiveComplexity

variable {A : Type} [L.Structure A]

/-- The kernel, as a sentence of the language of the blocks. -/
noncomputable def kernel' : (soLang L [B1, B2]).Sentence := kernel

theorem sorealize_kernel :
    SORealize L A [B1, B2] kernel' true ↔
      ∃ ρ1 : B1.Assignment A, ∀ ρ2 : B2.Assignment A,
        @Sentence.Realize KL A (kstr ρ1 ρ2) kernel := Iff.rfl

/-- The assignment of the existential block given by relations. -/
def mkρ1 (C1 : A → Prop) (H : A → A → Prop) (D : QData A) (I1 : A → A → Prop)
    (P : A → T3 A → A → Prop) : B1.Assignment A := fun i => match i with
  | .c1 => fun (v : Fin 1 → A) => C1 (v 0)
  | .h => fun (v : Fin 2 → A) => H (v 0) (v 1)
  | .m => fun (v : Fin 1 → A) => D.M (v 0)
  | .new => fun (v : Fin 1 → A) => D.New (v 0)
  | .nsym => fun (v : Fin 2 → A) => D.NSym (v 0) (v 1)
  | .nar => fun (v : Fin 5 → A) => D.NAr (v 0) (v 1) (v 2, v 3, v 4)
  | .i1 => fun (v : Fin 2 → A) => I1 (v 0) (v 1)
  | .p => fun (v : Fin 5 → A) => P (v 0) (v 1, v 2, v 3) (v 4)

/-- The assignment of the universal block given by relations. -/
def mkρ2 (G : A → T3 A → A → Prop) (K : A → A → Prop) (KQ : T3 A → T3 A → Prop) :
    B2.Assignment A := fun i => match i with
  | .g => fun (v : Fin 5 → A) => G (v 0) (v 1, v 2, v 3) (v 4)
  | .k => fun (v : Fin 2 → A) => K (v 0) (v 1)
  | .kq => fun (v : Fin 6 → A) => KQ (v 0, v 1, v 2) (v 3, v 4, v 5)

theorem of_mkρ1 (C1 : A → Prop) (H : A → A → Prop) (D : QData A) (I1 : A → A → Prop)
    (P : A → T3 A → A → Prop) :
    C1of (mkρ1 C1 H D I1 P) = C1 ∧ Hof (mkρ1 C1 H D I1 P) = H ∧ Dof (mkρ1 C1 H D I1 P) = D ∧
      I1of (mkρ1 C1 H D I1 P) = I1 ∧ Pof (mkρ1 C1 H D I1 P) = P := by
  obtain ⟨M, New, NSym, NAr⟩ := D
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem of_mkρ2 (G : A → T3 A → A → Prop) (K : A → A → Prop) (KQ : T3 A → T3 A → Prop) :
    Gof (mkρ2 G K KQ) = G ∧ Kof (mkρ2 G K KQ) = K ∧ KQof (mkρ2 G K KQ) = KQ :=
  ⟨rfl, rfl, rfl⟩

theorem sorealize_iff_absYes' : SORealize L A [B1, B2] kernel' true ↔ AbsYes' A := by
  rw [sorealize_kernel]
  constructor
  · rintro ⟨ρ1, h⟩
    have h0 := (realize_kernel ρ1 (mkρ2 (fun _ _ _ => True) (fun _ _ => True)
      (fun _ _ => True))).1 (h _)
    refine ⟨C1of ρ1, Hof ρ1, Dof ρ1, I1of ρ1, Pof ρ1, h0.1.1, h0.1.2.1, h0.1.2.2.1,
      h0.1.2.2.2.1, h0.1.2.2.2.2, fun G K KQ => ?_⟩
    have := ((realize_kernel ρ1 (mkρ2 G K KQ)).1 (h _)).2
    obtain ⟨e1, e2, e3⟩ := of_mkρ2 G K KQ
    rw [e1, e2, e3] at this
    exact this
  · rintro ⟨C1, H, D, I1, P, h1, h2, h3, h4, h5, hall⟩
    refine ⟨mkρ1 C1 H D I1 P, fun ρ2 => (realize_kernel _ ρ2).2 ?_⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := of_mkρ1 C1 H D I1 P
    rw [e1, e2, e3, e4, e5]
    exact ⟨⟨h1, h2, h3, h4, h5⟩, hall _ _ _⟩

/-- The problem defined by the kernel. -/
noncomputable def kernelProblem : DecisionProblem L where
  Holds A _ := SORealize L A [B1, B2] kernel' true
  iso_invariant e := sorealize_iso e [B1, B2] kernel' true

/-- No element is marked `bad`. -/
noncomputable def noBad : L.Sentence := fo% ∀ a, ¬ efBad(a)

theorem realize_noBad : A ⊨ noBad ↔ ∀ a : A, ¬ EFBad a := by
  simp only [noBad, Sentence.Realize, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero]
  rfl

end EDF.Mem

namespace EDF
open Problem Spec FirstOrder Language DescriptiveComplexity Mem

/-- **Membership**: edit-dist-bounded fitting existence is in `Σᵖ₂`. -/
theorem mem_sigmaP2 : (wellFormed ⊓ problem) ∈ SigmaP 2 := by
  have hdef : SigmaSODefinable 2 (wellFormed ⊓ (DecisionProblem.ofSentence noBad ⊓ kernelProblem)) :=
    (SigmaSODefinable.inf_ofSentence (k := 2) ⟨[B1, B2], rfl, kernel', fun A _ _ _ => Iff.rfl⟩
      noBad).inf_ofSentence wfSentence
  refine ((SigmaP 2).mem_congr_finite fun A _ _ => ?_).2 hdef
  rw [DecisionProblem.min_holds, DecisionProblem.min_holds, DecisionProblem.min_holds]
  rw [wellFormed_iff]
  show _ ↔ _ ∧ A ⊨ noBad ∧ SORealize L A [B1, B2] kernel' true
  rw [realize_noBad]
  by_cases hb : ∃ a : A, EFBad a
  · obtain ⟨a, ha⟩ := hb
    refine iff_of_false (fun ⟨_, x, hx, _⟩ => hx.2.1 a ha) (fun h => h.2.1 a ha)
  · have hnb : ∀ a : A, ¬ EFBad a := fun a ha => hb ⟨a, ha⟩
    by_cases hc : WFCore A
    · have hW : WFProp A := Or.inr hc
      rw [problem_iff_absYes A hc hnb, absYes_iff_absYes' hc hnb, sorealize_iff_absYes']
      exact ⟨fun h => ⟨hW, hnb, h.2⟩, fun h => ⟨hW, h.2.2⟩⟩
    · have : ¬ WFProp A := fun h => h.elim hb hc
      exact iff_of_false (fun h => this h.1) (fun h => this h.1)

end EDF
