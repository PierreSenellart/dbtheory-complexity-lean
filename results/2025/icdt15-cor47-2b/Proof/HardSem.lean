import Proof.HardRead
import Proof.Sem

/-!
# The reduction from SAT-UNSAT: semantics of the instance read
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ## Distinctness of codes -/

theorem box_eq' {t t' : HT} {P P' : (Fin 3 → A) → Prop} (h : box A t P = box A t' P')
    (h0 : t ≠ .p0) (h1 : t ≠ .p1) {x : Fin 3 → A} (hx : P x) : t' = t ∧ P' x :=
  box_eq h0 h1 hx h

theorem box_ne {t t' : HT} {P P' : (Fin 3 → A) → Prop} (h0 : t ≠ .p0) (h1 : t ≠ .p1)
    {x : Fin 3 → A} (hx : P x) (htt : t ≠ t') : box A t P ≠ box A t' P' :=
  fun h => htt (box_eq h0 h1 hx h).1.symm

theorem nmCl_inj {σ σ' : Bool} {c c' : A} (h : nmCl A σ c = nmCl A σ' c') :
    σ = σ' ∧ c = c' := by
  have := box_eq' h (by simp) (by simp) (x := fun _ => c) rfl
  simp only [HT.qcl.injEq] at this
  exact ⟨this.1.symm, this.2⟩

theorem nmOcc_inj {σ σ' : Bool} {c c' v v' : A} (h : nmOcc A σ c v = nmOcc A σ' c' v') :
    σ = σ' ∧ c = c' ∧ v = v' := by
  have := box_eq' h (by simp) (by simp) (x := ![c, v, c]) ⟨rfl, rfl⟩
  simp only [HT.qocc.injEq] at this
  exact ⟨this.1.symm, this.2.1, this.2.2⟩

theorem nmCl_ne_nmOcc {σ σ' : Bool} {c c' v' : A} : nmCl A σ c ≠ nmOcc A σ' c' v' :=
  box_ne (by simp) (by simp) (x := fun _ => c) rfl (by simp)

theorem nmCl_ne_zero {σ : Bool} {c : A} : nmCl A σ c ≠ 0 :=
  box_ne_zero (by simp) (by simp) (x := fun _ => c) rfl

theorem nmOcc_ne_zero {σ : Bool} {c v : A} : nmOcc A σ c v ≠ 0 :=
  box_ne_zero (by simp) (by simp) (x := ![c, v, c]) ⟨rfl, rfl⟩

theorem vZ_inj {σ σ' : Bool} {c c' : A} (h : vZ A σ c = vZ A σ' c') : σ = σ' ∧ c = c' := by
  have := box_eq' h (by simp) (by simp) (x := fun _ => c) rfl
  simp only [HT.vz.injEq] at this
  exact ⟨this.1.symm, this.2⟩

theorem vX_inj {σ σ' : Bool} {c c' : A} (h : vX A σ c = vX A σ' c') : σ = σ' ∧ c = c' := by
  have := box_eq' h (by simp) (by simp) (x := fun _ => c) rfl
  simp only [HT.vx.injEq] at this
  exact ⟨this.1.symm, this.2⟩

theorem vO_inj {s s' : Bool} {c c' w w' : A} (h : vO A s c w = vO A s' c' w') :
    s = s' ∧ c = c' ∧ w = w' := by
  have := box_eq' h (by simp) (by simp) (x := ![c, w, c]) ⟨rfl, rfl⟩
  simp only [HT.vo.injEq] at this
  exact ⟨this.1.symm, this.2.1, this.2.2⟩

theorem wO_inj {σ σ' s s' : Bool} {c c' w w' : A} (h : wO A σ s c w = wO A σ' s' c' w') :
    σ = σ' ∧ s = s' ∧ c = c' ∧ w = w' := by
  have := box_eq' h (by simp) (by simp) (x := ![c, w, c]) ⟨rfl, rfl⟩
  simp only [HT.wo.injEq] at this
  exact ⟨this.1.1.symm, this.1.2.symm, this.2.1, this.2.2⟩

theorem vT_ne_vF : vT A ≠ vF A :=
  box_ne (by simp) (by simp) (x := fun _ => Classical.arbitrary A) trivial (by simp)

theorem wT_ne_wF {σ : Bool} : wT A σ ≠ wF A σ :=
  box_ne (by simp) (by simp) (x := fun _ => Classical.arbitrary A) trivial (by simp)


/-! ## Inversion -/

theorem inv_atom_cl {s σ : Bool} {t : HT} {x : Fin 3 → A} {c : A} {args : List ℕ}
    (h : atomSpec s t x = (nmCl A σ c, args)) :
    (t = .qcl σ ∧ x 0 = c ∧ args = [vZ A σ c] ∧ RealA s t x) ∨
      (σ = true ∧ ∃ s', t = .dcl s' ∧ x 0 = c ∧ args = [vO A s' c (x 1)] ∧
        Lit true s' c (x 1)) := by
  classical
  unfold atomSpec at h
  split_ifs at h with hr
  · cases t with
    | qocc σ' =>
      simp only [realAtom, Prod.mk.injEq] at h
      exact absurd h.1.symm nmCl_ne_nmOcc
    | qcl σ' =>
      simp only [realAtom, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := nmCl_inj h.1
      exact Or.inl ⟨rfl, rfl, h.2.symm, hr⟩
    | docc s' t' =>
      simp only [realAtom, Prod.mk.injEq] at h
      exact absurd h.1.symm nmCl_ne_nmOcc
    | dcl s' =>
      simp only [realAtom, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := nmCl_inj h.1
      exact Or.inr ⟨rfl, s', rfl, rfl, h.2.symm, hr⟩
    | _ => exact absurd hr (by simp [RealA])
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1.symm nmCl_ne_zero

theorem inv_atom_occ {s σ : Bool} {t : HT} {x : Fin 3 → A} {c v : A} {args : List ℕ}
    (h : atomSpec s t x = (nmOcc A σ c v, args)) :
    (t = .qocc σ ∧ x 0 = c ∧ x 1 = v ∧ args = [vZ A σ c, vX A σ v] ∧ RealA s t x) ∨
      (σ = true ∧ ∃ s' t', t = .docc s' t' ∧ x 0 = c ∧ x 1 = v ∧
        args = [vO A s' c (x 2), if t' then vT A else vF A] ∧ Lit true s' c (x 2) ∧
        (x 2 = v → t' = s')) := by
  classical
  unfold atomSpec at h
  split_ifs at h with hr
  · cases t with
    | qocc σ' =>
      simp only [realAtom, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := nmOcc_inj h.1
      exact Or.inl ⟨rfl, rfl, rfl, h.2.symm, hr⟩
    | qcl σ' =>
      simp only [realAtom, Prod.mk.injEq] at h
      exact absurd h.1 nmCl_ne_nmOcc
    | docc s' t' =>
      simp only [realAtom, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := nmOcc_inj h.1
      exact Or.inr ⟨rfl, s', t', rfl, rfl, rfl, h.2.symm, hr⟩
    | dcl s' =>
      simp only [realAtom, Prod.mk.injEq] at h
      exact absurd h.1 nmCl_ne_nmOcc
    | _ => exact absurd hr (by simp [RealA])
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1.symm nmOcc_ne_zero

theorem inv_fact_cl {σ : Bool} {f : Out A} {c : A} {args : List ℕ}
    (h : factSpec f = (nmCl A σ c, args)) :
    ∃ s, tg f = .fcl σ s ∧ cr f 0 = c ∧ args = [wO A σ s c (cr f 1)] ∧
      Lit σ s c (cr f 1) := by
  classical
  unfold factSpec at h
  split_ifs at h with hr
  · generalize ht : tg f = t at hr h
    cases t with
    | focc σ' s' t' =>
      simp only [realFact, Prod.mk.injEq] at h
      exact absurd h.1.symm nmCl_ne_nmOcc
    | fcl σ' s' =>
      simp only [realFact, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := nmCl_inj h.1
      exact ⟨s', rfl, rfl, h.2.symm, hr.1⟩
    | _ => exact absurd hr (by simp [RealF])
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1.symm nmCl_ne_zero

theorem inv_fact_occ {σ : Bool} {f : Out A} {c v : A} {args : List ℕ}
    (h : factSpec f = (nmOcc A σ c v, args)) :
    ∃ s t', tg f = .focc σ s t' ∧ cr f 0 = c ∧ cr f 1 = v ∧
      args = [wO A σ s c (cr f 2), if t' then wT A σ else wF A σ] ∧
      Lit σ s c (cr f 2) ∧ (cr f 2 = v → t' = s) := by
  classical
  unfold factSpec at h
  split_ifs at h with hr
  · generalize ht : tg f = t at hr h
    cases t with
    | focc σ' s' t' =>
      simp only [realFact, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := nmOcc_inj h.1
      exact ⟨s', t', rfl, rfl, rfl, h.2.symm, hr⟩
    | fcl σ' s' =>
      simp only [realFact, Prod.mk.injEq] at h
      exact absurd h.1 nmCl_ne_nmOcc
    | _ => exact absurd hr (by simp [RealF])
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1.symm nmOcc_ne_zero

/-! ## The instance read -/

theorem mem_body (s : Bool) (α : Problem.Atom) :
    α ∈ (Spec.eCQ 1 (Out A) s).body ↔ ∃ a : Out A, atomSpec s (tg a) (cr a) = α := by
  unfold Spec.eCQ
  simp only
  rw [Spec.mem_lstE linLt]
  simp [o_bodyLen, eAtom_eq]

theorem head_nil (s : Bool) : (Spec.eCQ 1 (Out A) s).head = [] := by
  unfold Spec.eCQ
  dsimp only
  exact lstE_nil (A := A) _ (fun k => o_headLen s k) _

theorem eExs_true : Spec.eExs 1 (Out A) true = ∅ := by
  ext y
  simp only [Spec.eExs, Finset.notMem_empty, iff_false]
  rw [Spec.mem_fsetE linLt]
  rintro ⟨a, ha, -⟩
  exact absurd ((o_ex true a).mp ha).1 (by simp)

theorem eExs_false : Spec.eExs 1 (Out A) false = {Spec.eEx 1 (Out A) false e0} := by
  ext y
  simp only [Spec.eExs, Finset.mem_singleton]
  rw [Spec.mem_fsetE linLt]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [eq_e0 ((o_ex false a).mp ha).2]
  · rintro rfl
    exact ⟨e0, (o_ex false e0).mpr ⟨rfl, rfl⟩, rfl⟩

theorem mem_N (φ : Problem.Fact) :
    φ ∈ (Spec.eEx 1 (Out A) false e0).1 ↔ ∃ f : Out A, factSpec f = φ := by
  unfold Spec.eEx
  simp only
  rw [Spec.mem_fsetE linLt]
  simp [o_fact, tg_e0, eFact_eq]

theorem N_tuple : (Spec.eEx 1 (Out A) false e0).2 = [] := by
  unfold Spec.eEx
  dsimp only
  exact lstE_nil (A := A) _ (fun k => o_tupLen false e0 k) _

theorem atomSpec_false_true {t : HT} {x : Fin 3 → A} (h : RealA false t x) :
    RealA true t x := by
  cases t with
  | qocc σ => exact ⟨Or.inl rfl, h.2⟩
  | qcl σ => exact ⟨Or.inl rfl, h.2⟩
  | _ => exact h

theorem body_subset (α : Problem.Atom) (h : α ∈ (Spec.eCQ 1 (Out A) false).body) :
    α ∈ (Spec.eCQ 1 (Out A) true).body := by
  classical
  rw [mem_body] at h ⊢
  obtain ⟨a, rfl⟩ := h
  by_cases hr : RealA false (tg a) (cr a)
  · refine ⟨a, ?_⟩
    simp [atomSpec, hr, atomSpec_false_true hr]
  · refine ⟨e0, ?_⟩
    have h0 : ¬ RealA true (tg (e0 : Out A)) (cr (e0 : Out A)) := by simp [tg_e0, RealA]
    rw [atomSpec, atomSpec, if_neg hr, if_neg h0]

end Hard
