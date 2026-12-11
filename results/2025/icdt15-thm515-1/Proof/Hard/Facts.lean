import Proof.Hard.Struct

/-!
# The examples of the output instance, as sets of atoms
-/

set_option linter.unusedSimpArgs false

namespace EDF.Hard
open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ### Ranks in well-formed structures -/

section Rank
variable {B : Type} [L.Structure B] [Finite B]

open Classical in
theorem rk_eq_card [Fintype B] (n : B) : rk n = (Finset.univ.filter fun b : B => EFLt b n).card := by
  unfold rk
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem rk_lt_rk (h : WFCore B) {n n' : B} (hl : EFLt n n') : rk n < rk n' := by
  classical
  have : Fintype B := Fintype.ofFinite B
  rw [rk_eq_card, rk_eq_card]
  refine Finset.card_lt_card ⟨fun b hb => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact h.2.2.1 _ _ _ hb hl
  · have := hsub (by simp [hl] : n ∈ Finset.univ.filter fun b => EFLt b n')
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact h.2.1 n this

theorem rk_inj (h : WFCore B) {n n' : B} (hn : EFNum n) (hn' : EFNum n') (he : rk n = rk n') :
    n = n' := by
  rcases h.2.2.2.1 n n' hn hn' with e | l | l
  · exact e
  · exact absurd he (rk_lt_rk h l).ne
  · exact absurd he (rk_lt_rk h l).ne'

end Rank

variable {A : Type} [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance : Finite (U A) := interp.mapRel_finite A

theorem rk_pos0 : rk (pos0E A) = 0 := by
  classical
  have : Fintype (U A) := Fintype.ofFinite _
  rw [rk_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _; exact not_lt_pos0 m

theorem rk_pos1 : rk (pos1E A) = 1 := by
  classical
  have : Fintype (U A) := Fintype.ofFinite _
  rw [rk_eq_card, Finset.card_eq_one]
  refine ⟨pos0E A, ?_⟩
  ext m; simp [lt_pos1_iff]

/-! ### Atoms of fact elements -/

theorem sym_unique {a n n' : U A} (h : EFSym a n) (h' : EFSym a n') : n = n' :=
  wfCore.2.2.2.2.2.2.1 a n n' h h'

theorem arg_unique {a n w w' : U A} (h : EFArg a n w) (h' : EFArg a n w') : w = w' :=
  wfCore.2.2.2.2.2.2.2.2.2.1 a n w w' h h'

theorem repFactB_unary {a n w0 : U A} {f : FK} (ha : a.1.1 = .fact f) (hf : symKind f ≠ .occ)
    (hs : EFSym a n) (h0 : EFArg a (pos0E A) w0) : RepFactB a (rk n, [w0]) := by
  refine ⟨⟨n, rfl, hs⟩, fun n' h' => by rw [sym_unique h' hs], fun i w hi => ?_,
    fun m w hw => ?_⟩
  · rcases i with _ | i
    · simp at hi; subst hi; exact ⟨_, rk_pos0, h0⟩
    · simp at hi
  · rcases idx_of_arg hw with rfl | ⟨rfl, f', ha', hf'⟩
    · rw [rk_pos0, arg_unique hw h0]; rfl
    · rw [ha] at ha'; obtain rfl := Tag.fact.inj ha'; exact absurd hf' hf

theorem repFactB_binary {a n w0 w1 : U A} (hs : EFSym a n) (h0 : EFArg a (pos0E A) w0)
    (h1 : EFArg a (pos1E A) w1) : RepFactB a (rk n, [w0, w1]) := by
  refine ⟨⟨n, rfl, hs⟩, fun n' h' => by rw [sym_unique h' hs], fun i w hi => ?_,
    fun m w hw => ?_⟩
  · rcases i with _ | _ | i
    · simp at hi; subst hi; exact ⟨_, rk_pos0, h0⟩
    · simp at hi; subst hi; exact ⟨_, rk_pos1, h1⟩
    · simp at hi
  · rcases idx_of_arg hw with rfl | ⟨rfl, -⟩
    · rw [rk_pos0, arg_unique hw h0]; rfl
    · rw [rk_pos1, arg_unique hw h1]; rfl

/-! ### Named elements -/

/-- Relation symbols of the output instance. -/
inductive Sy (A : Type) | cl (c : A) | occ (c x : A) | lab (b : Bool) (x : A)
/-- Classes of relation symbols. -/
inductive Cl (A : Type) | cl (c : A) | occ (c x : A) | lab (x : A)

section Named

def Sy.OK : Sy A → Prop
  | .cl c => IsCl c
  | .occ c x => Occ c x
  | .lab _ _ => True
def Cl.OK : Cl A → Prop
  | .cl c => IsCl c
  | .occ c x => Occ c x
  | .lab _ => True
def Sy.cls : Sy A → Cl A
  | .cl c => .cl c
  | .occ c x => .occ c x
  | .lab _ x => .lab x
def Sy.ik : Sy A → IK
  | .cl _ => .cl
  | .occ _ _ => .occ
  | .lab b _ => .lab b
def Sy.arity : Sy A → ℕ
  | .occ _ _ => 2
  | _ => 1
def Cl.sk : Cl A → SK
  | .cl _ => .cl
  | .occ _ _ => .occ
  | .lab _ => .lab

variable (A) in
/-- Coordinates `0`, `1` of a symbol or class. -/
noncomputable def syC (R : Sy A) : A × A :=
  match R with
  | .cl c => (c, bot A)
  | .occ c x => (c, x)
  | .lab _ x => (bot A, x)

variable (A) in
noncomputable def clC (κ : Cl A) : A × A :=
  match κ with
  | .cl c => (c, bot A)
  | .occ c x => (c, x)
  | .lab x => (bot A, x)

/-- The index element of a symbol. -/
noncomputable def Sy.elt (R : Sy A) (h : R.OK) : U A :=
  mk (.idx R.ik) (cv (syC A R).1 (syC A R).2 (bot A) (bot A)) (by
    cases R <;> simp_all [Sy.OK, Sy.ik, syC, validF, used, usedIK, forall_fin4, occF, Occ])

/-- The escape example of a class. -/
noncomputable def Cl.ex (κ : Cl A) (h : κ.OK) : U A :=
  mk (.ex (ekOf κ.sk)) (cv (clC A κ).1 (clC A κ).2 (bot A) (bot A)) (by
    cases κ <;> simp_all [Cl.OK, Cl.sk, ekOf, clC, validF, used, forall_fin4, occF, Occ])

variable (A) in
noncomputable def exPE : U A :=
  mk (.ex .p) (cv (bot A) (bot A) (bot A) (bot A)) (by simp [validF, used, forall_fin4])
variable (A) in
noncomputable def exNE : U A :=
  mk (.ex .n) (cv (bot A) (bot A) (bot A) (bot A)) (by simp [validF, used, forall_fin4])

noncomputable def vW (c : A) (hc : IsCl c) : U A :=
  mk (.val .w) (cv c (bot A) (bot A) (bot A)) (by simp [validF, used, forall_fin4, hc])
noncomputable def vZ (b : Bool) (x : A) : U A :=
  mk (.val (.z b)) (cv (bot A) x (bot A) (bot A)) (by simp [validF, used, forall_fin4])
noncomputable def vN (b : Bool) : U A :=
  mk (.val (.nb b)) (cv (bot A) (bot A) (bot A) (bot A)) (by simp [validF, used, forall_fin4])
noncomputable def vS (c x : A) (h : Occ c x) : U A :=
  mk (.val .s) (cv c x (bot A) (bot A)) (by
    simp [validF, used, forall_fin4, occF]; exact h)

noncomputable def fPCl (c : A) (hc : IsCl c) : U A :=
  mk (.fact .pcl) (cv c (bot A) (bot A) (bot A)) (by simp [validF, used, forall_fin4, hc])
noncomputable def fPOcc (b : Bool) (c x : A) (h : Occ c x) : U A :=
  mk (.fact (.pocc b)) (cv c x (bot A) (bot A)) (by
    simp [validF, used, forall_fin4, occF]; exact h)
noncomputable def fPLab (b : Bool) (x : A) : U A :=
  mk (.fact (.plab b)) (cv (bot A) x (bot A) (bot A)) (by simp [validF, used, forall_fin4])
noncomputable def fNCl (c x : A) (h : Occ c x) : U A :=
  mk (.fact .ncl) (cv c x (bot A) (bot A)) (by
    simp [validF, used, forall_fin4, occF]; exact h)
noncomputable def fNOcc (b : Bool) (c x u : A) (h : Occ c x) (h' : Occ c u)
    (hs : x ≠ u ∨ SatV b c x) : U A :=
  mk (.fact (.nocc b)) (cv c x u (bot A)) (by
    simp [validF, used, forall_fin4, occF]; exact ⟨h, h', hs⟩)
noncomputable def fNLab (t b : Bool) (x : A) (h : Allowed t b x) : U A :=
  mk (.fact (.nlab t b)) (cv (bot A) x (bot A) (bot A)) (by
    simp [validF, used, forall_fin4]; exact h)
noncomputable def fE (κ : Cl A) (R : Sy A) (hκ : κ.OK) (hR : R.OK) (hne : R.cls ≠ κ) : U A :=
  mk (.fact (.e κ.sk R.ik)) (cv (clC A κ).1 (clC A κ).2 (syC A R).1 (syC A R).2) (by
    cases κ <;> cases R <;> simp_all [Cl.OK, Sy.OK, Cl.sk, Sy.ik, Sy.cls, clC, syC, validF,
      validSK, validR, notInF, used, usedIK, usedSK, forall_fin4, occF, Occ] <;> tauto)

end Named

/-! ### The atoms of the named facts -/

section Atoms

theorem fo_of {a e : U A} {f : FK} (ha : a.1.1 = .fact f) (he : e.1.1 = .ex (exOf f))
    (hc : (∃ σ r, f = .e σ r) → a.1.2 0 = e.1.2 0 ∧ a.1.2 1 = e.1.2 1) : EFFactOf a e :=
  (factOf_iff _ _).2 ⟨f, ha, he, hc⟩

theorem rep_fPCl (c : A) (hc : IsCl c) :
    EFFactOf (fPCl c hc) (exPE A) ∧
      RepFactB (fPCl c hc) (rk ((Sy.cl c).elt hc), [vW c hc]) :=
  ⟨fo_of rfl rfl (by simp), repFactB_unary (f := .pcl) rfl (by simp [symKind])
    ((sym_iff _ _).2 ⟨.pcl, rfl, rfl, by simp [Sy.elt, fPCl, syC, sc0],
      by simp [Sy.elt, fPCl, syC, sc1]⟩)
    ((arg_iff _ _ _).2 ⟨.pcl, .pos0, rfl, rfl, by simp [ArgP, vW, fPCl, pos0E]⟩)⟩

theorem rep_fPOcc (b : Bool) (c x : A) (h : Occ c x) :
    EFFactOf (fPOcc b c x h) (exPE A) ∧
      RepFactB (fPOcc b c x h) (rk ((Sy.occ c x).elt h), [vW c h.1, vZ b x]) :=
  ⟨fo_of rfl rfl (by simp), repFactB_binary
    ((sym_iff _ _).2 ⟨.pocc b, rfl, rfl, by simp [Sy.elt, fPOcc, syC, sc0],
      by simp [Sy.elt, fPOcc, syC, sc1]⟩)
    ((arg_iff _ _ _).2 ⟨.pocc b, .pos0, rfl, rfl, by simp [ArgP, vW, fPOcc, pos0E]⟩)
    ((arg_iff _ _ _).2 ⟨.pocc b, .pos1, rfl, rfl, by simp [ArgP, vZ, fPOcc, pos1E]⟩)⟩

theorem rep_fPLab (b : Bool) (x : A) :
    EFFactOf (fPLab b x) (exPE A) ∧
      RepFactB (fPLab b x) (rk ((Sy.lab b x).elt trivial), [vZ b x]) :=
  ⟨fo_of rfl rfl (by simp), repFactB_unary (f := .plab b) rfl (by simp [symKind])
    ((sym_iff _ _).2 ⟨.plab b, rfl, rfl, by simp [Sy.elt, fPLab, syC, sc0],
      by simp [Sy.elt, fPLab, syC, sc1]⟩)
    ((arg_iff _ _ _).2 ⟨.plab b, .pos0, rfl, rfl, by simp [ArgP, vZ, fPLab, pos0E]⟩)⟩

theorem rep_fNCl (c x : A) (h : Occ c x) :
    EFFactOf (fNCl c x h) (exNE A) ∧
      RepFactB (fNCl c x h) (rk ((Sy.cl c).elt h.1), [vS c x h]) :=
  ⟨fo_of rfl rfl (by simp), repFactB_unary (f := .ncl) rfl (by simp [symKind])
    ((sym_iff _ _).2 ⟨.ncl, rfl, rfl, by simp [Sy.elt, fNCl, syC, sc0],
      by simp [Sy.elt, fNCl, syC, sc1]⟩)
    ((arg_iff _ _ _).2 ⟨.ncl, .pos0, rfl, rfl, by simp [ArgP, vS, fNCl, pos0E]⟩)⟩

theorem rep_fNOcc (b : Bool) (c x u : A) (h : Occ c x) (h' : Occ c u)
    (hs : x ≠ u ∨ SatV b c x) :
    EFFactOf (fNOcc b c x u h h' hs) (exNE A) ∧
      RepFactB (fNOcc b c x u h h' hs) (rk ((Sy.occ c u).elt h'), [vS c x h, vN b]) :=
  ⟨fo_of rfl rfl (by simp), repFactB_binary
    ((sym_iff _ _).2 ⟨.nocc b, rfl, rfl, by simp [Sy.elt, fNOcc, syC, sc0],
      by simp [Sy.elt, fNOcc, syC, sc1]⟩)
    ((arg_iff _ _ _).2 ⟨.nocc b, .pos0, rfl, rfl, by simp [ArgP, vS, fNOcc, pos0E]⟩)
    ((arg_iff _ _ _).2 ⟨.nocc b, .pos1, rfl, rfl, by simp [ArgP, vN, fNOcc, pos1E]⟩)⟩

theorem rep_fNLab (t b : Bool) (x : A) (h : Allowed t b x) :
    EFFactOf (fNLab t b x h) (exNE A) ∧
      RepFactB (fNLab t b x h) (rk ((Sy.lab t x).elt trivial), [vN b]) :=
  ⟨fo_of rfl rfl (by simp), repFactB_unary (f := .nlab t b) rfl (by simp [symKind])
    ((sym_iff _ _).2 ⟨.nlab t b, rfl, rfl, by simp [Sy.elt, fNLab, syC, sc0],
      by simp [Sy.elt, fNLab, syC, sc1]⟩)
    ((arg_iff _ _ _).2 ⟨.nlab t b, .pos0, rfl, rfl, by simp [ArgP, vN, fNLab, pos0E]⟩)⟩

theorem rep_fE (κ : Cl A) (R : Sy A) (hκ : κ.OK) (hR : R.OK) (hne : R.cls ≠ κ) :
    EFFactOf (fE κ R hκ hR hne) (κ.ex hκ) ∧
      RepFactB (fE κ R hκ hR hne) (rk (R.elt hR), List.replicate R.arity (κ.ex hκ)) := by
  refine ⟨fo_of (f := .e κ.sk R.ik) rfl (by cases κ <;> rfl) (fun _ => ⟨rfl, rfl⟩), ?_⟩
  have hs : EFSym (fE κ R hκ hR hne) (R.elt hR) :=
    (sym_iff _ _).2 ⟨.e κ.sk R.ik, rfl, rfl, by simp [Sy.elt, fE, sc0], by simp [Sy.elt, fE, sc1]⟩
  have h0 : EFArg (fE κ R hκ hR hne) (pos0E A) (κ.ex hκ) :=
    (arg_iff _ _ _).2 ⟨.e κ.sk R.ik, .pos0, rfl, rfl, by simp [ArgP, Cl.ex, fE, pos0E]⟩
  cases R with
  | occ c x =>
    exact repFactB_binary hs h0
      ((arg_iff _ _ _).2 ⟨.e κ.sk .occ, .pos1, rfl, rfl, by simp [ArgP, Cl.ex, fE, pos1E, Sy.ik]⟩)
  | cl c => exact repFactB_unary (f := .e κ.sk .cl) rfl (by simp [symKind]) hs h0
  | lab b x => exact repFactB_unary (f := .e κ.sk (.lab b)) rfl (by simp [symKind]) hs h0

end Atoms

/-! ### Inversion -/

section Inversion

theorem fact_of_P {a : U A} (h : EFFactOf a (exPE A)) :
    (∃ c hc, a = fPCl c hc) ∨ (∃ b c x h, a = fPOcc b c x h) ∨ (∃ b x, a = fPLab b x) := by
  obtain ⟨f, ha, he, -⟩ := (factOf_iff _ _).1 h
  obtain ⟨hv, hb⟩ := dom a
  rw [ha] at hv hb
  simp only [exPE, mk_tag, Tag.ex.injEq] at he
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨σ, r⟩ <;> simp [exOf] at he <;>
    (try cases σ <;> simp [exOf] at he)
  · simp [validF] at hv
    exact Or.inl ⟨a.1.2 0, hv, ext' (by simp [ha, fPCl]) (fun j hj => by
      rw [ha] at hj; fin_cases j <;> simp_all [used, fPCl])⟩
  · simp [validF, occF] at hv
    exact Or.inr (Or.inl ⟨b, a.1.2 0, a.1.2 1, hv, ext' (by simp [ha, fPOcc]) (fun j hj => by
      rw [ha] at hj; fin_cases j <;> simp_all [used, fPOcc])⟩)
  · exact Or.inr (Or.inr ⟨b, a.1.2 1, ext' (by simp [ha, fPLab]) (fun j hj => by
      rw [ha] at hj; fin_cases j <;> simp_all [used, fPLab])⟩)

theorem fact_of_N {a : U A} (h : EFFactOf a (exNE A)) :
    (∃ c x h, a = fNCl c x h) ∨ (∃ b c x u h h' hs, a = fNOcc b c x u h h' hs) ∨
      (∃ t b x h, a = fNLab t b x h) := by
  obtain ⟨f, ha, he, -⟩ := (factOf_iff _ _).1 h
  obtain ⟨hv, hb⟩ := dom a
  rw [ha] at hv hb
  simp only [exNE, mk_tag, Tag.ex.injEq] at he
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨σ, r⟩ <;> simp [exOf] at he <;>
    (try cases σ <;> simp [exOf] at he)
  · simp [validF, occF] at hv
    exact Or.inl ⟨a.1.2 0, a.1.2 1, hv, ext' (by simp [ha, fNCl]) (fun j hj => by
      rw [ha] at hj; fin_cases j <;> simp_all [used, fNCl])⟩
  · simp only [validF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
      realize_occF, realize_eqF, realize_satF] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    exact Or.inr (Or.inl ⟨b, a.1.2 0, a.1.2 1, a.1.2 2, h1, h2, h3, ext' (by simp [ha, fNOcc])
      (fun j hj => by
      rw [ha] at hj; fin_cases j <;> simp_all [used, fNOcc])⟩)
  · simp only [validF, realize_allowedF] at hv
    exact Or.inr (Or.inr ⟨t, b, a.1.2 1, hv, ext' (by simp [ha, fNLab]) (fun j hj => by
      rw [ha] at hj; fin_cases j <;> simp_all [used, fNLab])⟩)

theorem fact_of_E {κ : Cl A} {hκ : κ.OK} {a : U A} (h : EFFactOf a (κ.ex hκ)) :
    ∃ R hR hne, a = fE κ R hκ hR hne := by
  obtain ⟨f, ha, he, hc⟩ := (factOf_iff _ _).1 h
  obtain ⟨hv, -⟩ := dom a
  rw [ha] at hv
  simp only [Cl.ex, mk_tag, Tag.ex.injEq] at he
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨σ, r⟩
  iterate 6 (exfalso; cases κ <;> simp [exOf, ekOf, Cl.sk] at he)
  obtain ⟨hc0, hc1⟩ := hc ⟨σ, r, rfl⟩
  simp only [Cl.ex, mk_w, cv0, cv1] at hc0 hc1
  simp only [validF, Formula.realize_inf] at hv
  obtain ⟨-, hvr, hni⟩ := hv
  have hσ : σ = κ.sk := by cases κ <;> cases σ <;> simp_all [exOf, ekOf, Cl.sk]
  subst hσ
  rcases r with _ | _ | _ | _ | b
  · simp [validR] at hvr
  · simp [validR] at hvr
  · simp only [validR, realize_clF] at hvr
    refine ⟨.cl (a.1.2 2), hvr, ?_, ext' (by simp [ha, fE, Sy.ik]) (fun j hj => ?_)⟩
    · cases κ <;> simp_all [Sy.cls, notInF, Cl.sk, clC]
      intro h1; exact hni h1.symm
    · rw [ha] at hj
      cases κ <;> fin_cases j <;> simp_all [used, usedSK, usedIK, fE, Cl.sk, clC, syC]
  · simp only [validR, realize_occF] at hvr
    refine ⟨.occ (a.1.2 2) (a.1.2 3), hvr, ?_, ext' (by simp [ha, fE, Sy.ik]) (fun j hj => ?_)⟩
    · cases κ <;> simp_all [Sy.cls, notInF, Cl.sk, clC]
      intro h1 h2; exact hni h1.symm h2.symm
    · rw [ha] at hj
      cases κ <;> fin_cases j <;> simp_all [used, usedSK, usedIK, fE, Cl.sk, clC, syC]
  · refine ⟨.lab b (a.1.2 3), trivial, ?_, ext' (by simp [ha, fE, Sy.ik]) (fun j hj => ?_)⟩
    · cases κ <;> simp_all [Sy.cls, notInF, Cl.sk, clC]
      intro h1; exact hni h1.symm
    · rw [ha] at hj
      cases κ <;> fin_cases j <;> simp_all [used, usedSK, usedIK, fE, Cl.sk, clC, syC]

end Inversion

/-! ### The examples -/

section Examples

theorem mem_factsP {g : GAtom (U A)} : g ∈ FactsB (exPE A) ↔
    (∃ (c : A) (hc : IsCl c), g = (rk ((Sy.cl c).elt hc), [vW c hc])) ∨
    (∃ (b : Bool) (c x : A) (h : Occ c x), g = (rk ((Sy.occ c x).elt h), [vW c h.1, vZ b x])) ∨
    (∃ (b : Bool) (x : A), g = (rk ((Sy.lab b x).elt trivial), [vZ b x])) := by
  constructor
  · rintro ⟨a, hfo, hrep⟩
    rcases fact_of_P hfo with ⟨c, hc, rfl⟩ | ⟨b, c, x, h, rfl⟩ | ⟨b, x, rfl⟩
    · exact Or.inl ⟨c, hc, repFactB_unique hrep (rep_fPCl c hc).2⟩
    · exact Or.inr (Or.inl ⟨b, c, x, h, repFactB_unique hrep (rep_fPOcc b c x h).2⟩)
    · exact Or.inr (Or.inr ⟨b, x, repFactB_unique hrep (rep_fPLab b x).2⟩)
  · rintro (⟨c, hc, rfl⟩ | ⟨b, c, x, h, rfl⟩ | ⟨b, x, rfl⟩)
    · exact ⟨_, rep_fPCl c hc⟩
    · exact ⟨_, rep_fPOcc b c x h⟩
    · exact ⟨_, rep_fPLab b x⟩

theorem mem_factsN {g : GAtom (U A)} : g ∈ FactsB (exNE A) ↔
    (∃ (c x : A) (h : Occ c x), g = (rk ((Sy.cl c).elt h.1), [vS c x h])) ∨
    (∃ (b : Bool) (c x u : A) (h : Occ c x) (h' : Occ c u), (x ≠ u ∨ SatV b c x) ∧
      g = (rk ((Sy.occ c u).elt h'), [vS c x h, vN b])) ∨
    (∃ (t b : Bool) (x : A), Allowed t b x ∧ g = (rk ((Sy.lab t x).elt trivial), [vN b])) := by
  constructor
  · rintro ⟨a, hfo, hrep⟩
    rcases fact_of_N hfo with ⟨c, x, h, rfl⟩ | ⟨b, c, x, u, h, h', hs, rfl⟩ | ⟨t, b, x, h, rfl⟩
    · exact Or.inl ⟨c, x, h, repFactB_unique hrep (rep_fNCl c x h).2⟩
    · exact Or.inr (Or.inl ⟨b, c, x, u, h, h', hs,
        repFactB_unique hrep (rep_fNOcc b c x u h h' hs).2⟩)
    · exact Or.inr (Or.inr ⟨t, b, x, h, repFactB_unique hrep (rep_fNLab t b x h).2⟩)
  · rintro (⟨c, x, h, rfl⟩ | ⟨b, c, x, u, h, h', hs, rfl⟩ | ⟨t, b, x, h, rfl⟩)
    · exact ⟨_, rep_fNCl c x h⟩
    · exact ⟨_, rep_fNOcc b c x u h h' hs⟩
    · exact ⟨_, rep_fNLab t b x h⟩

theorem mem_factsE {κ : Cl A} {hκ : κ.OK} {g : GAtom (U A)} : g ∈ FactsB (κ.ex hκ) ↔
    ∃ (R : Sy A) (hR : R.OK), R.cls ≠ κ ∧ g = (rk (R.elt hR), List.replicate R.arity (κ.ex hκ)) := by
  constructor
  · rintro ⟨a, hfo, hrep⟩
    obtain ⟨R, hR, hne, rfl⟩ := fact_of_E hfo
    exact ⟨R, hR, hne, repFactB_unique hrep (rep_fE κ R hκ hR hne).2⟩
  · rintro ⟨R, hR, hne, rfl⟩
    exact ⟨_, rep_fE κ R hκ hR hne⟩

theorem factsQ : FactsB (exQE A) = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, hfo, -⟩
  obtain ⟨f, -, he, -⟩ := (factOf_iff _ _).1 hfo
  simp only [exQE, mk_tag, Tag.ex.injEq] at he
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨σ, r⟩ <;> (try cases σ) <;> simp [exOf] at he

theorem query_unique (e : U A) (h1 : EFEx e) (h2 : EFQuery e) : e = exQE A :=
  ext' (by rw [(query_iff _).1 h2]; rfl) (by rw [(query_iff _).1 h2]; simp [used])

theorem isPosB_iff (e : U A) : IsPosB e ↔ e = exPE A := by
  constructor
  · rintro ⟨-, -, hp⟩
    exact ext' (by rw [(pos_iff _).1 hp]; rfl) (by rw [(pos_iff _).1 hp]; simp [used])
  · rintro rfl
    exact ⟨(ex_iff _).2 ⟨_, rfl⟩, by rw [query_iff]; simp [exPE], (pos_iff _).2 rfl⟩

theorem isNegB_iff (e : U A) : IsNegB e ↔ e = exNE A ∨ ∃ κ hκ, e = Cl.ex κ hκ := by
  constructor
  · rintro ⟨he, hq, hp⟩
    obtain ⟨k, hk⟩ := (ex_iff _).1 he
    rw [query_iff, hk] at hq
    rw [pos_iff, hk] at hp
    obtain ⟨hv, -⟩ := dom e
    rw [hk] at hv
    rcases k with _ | _ | _ | _ | _ | _
    · exact absurd rfl hq
    · exact absurd rfl hp
    · exact Or.inl (ext' (by rw [hk]; rfl) (by rw [hk]; simp [used]))
    · simp only [validF, realize_clF] at hv
      refine Or.inr ⟨.cl (e.1.2 0), hv, ext' (by rw [hk]; rfl) (fun j hj => ?_)⟩
      rw [hk] at hj; fin_cases j <;> simp_all [used, Cl.ex, clC]
    · simp only [validF, realize_occF] at hv
      refine Or.inr ⟨.occ (e.1.2 0) (e.1.2 1), hv, ext' (by rw [hk]; rfl) (fun j hj => ?_)⟩
      rw [hk] at hj; fin_cases j <;> simp_all [used, Cl.ex, clC]
    · refine Or.inr ⟨.lab (e.1.2 1), trivial, ext' (by rw [hk]; rfl) (fun j hj => ?_)⟩
      rw [hk] at hj; fin_cases j <;> simp_all [used, Cl.ex, clC]
  · rintro (rfl | ⟨κ, hκ, rfl⟩)
    · exact ⟨(ex_iff _).2 ⟨_, rfl⟩, by rw [query_iff]; simp [exNE], by rw [pos_iff]; simp [exNE]⟩
    · refine ⟨(ex_iff _).2 ⟨_, rfl⟩, ?_, ?_⟩
      · rw [query_iff]; cases κ <;> simp [Cl.ex, Cl.sk, ekOf]
      · rw [pos_iff]; cases κ <;> simp [Cl.ex, Cl.sk, ekOf]

theorem not_tup' (e n w : U A) : ¬ EFTup e n w := not_tup e n w

/-- The representative bound element of a class. -/
def Cl.rep : Cl A → Sy A
  | .cl c => .cl c
  | .occ c x => .occ c x
  | .lab x => .lab true x

theorem Cl.rep_ok {κ : Cl A} (h : κ.OK) : κ.rep.OK := by cases κ <;> exact h

theorem Sy.elt_inj {R R' : Sy A} {h : R.OK} {h' : R'.OK} (he : R.elt h = R'.elt h') : R = R' := by
  have ht := congrArg (fun x : U A => x.1.1) he
  have h0 := congrArg (fun x : U A => x.1.2 0) he
  have h1 := congrArg (fun x : U A => x.1.2 1) he
  clear he
  cases R <;> cases R' <;> simp [Sy.elt, Sy.ik, syC] at ht h0 h1 <;> simp [*]

theorem Sy.elt_num (R : Sy A) (h : R.OK) : EFNum (R.elt h) := (num_iff _).2 ⟨_, rfl⟩

theorem rk_elt_inj {R R' : Sy A} {h : R.OK} {h' : R'.OK} (he : rk (R.elt h) = rk (R'.elt h')) :
    R = R' :=
  Sy.elt_inj (rk_inj wfCore (Sy.elt_num _ _) (Sy.elt_num _ _) he)

theorem boundB_eq : boundB (U A) = Nat.card {κ : Cl A // κ.OK} := by
  unfold boundB
  symm
  refine Nat.card_eq_of_bijective (fun κ => ⟨κ.1.rep.elt (Cl.rep_ok κ.2), ?_⟩) ⟨?_, ?_⟩
  · rw [bnd_iff]; rcases κ with ⟨_ | _ | _, _⟩ <;> simp [Cl.rep, Sy.elt, Sy.ik]
  · rintro ⟨κ, hκ⟩ ⟨κ', hκ'⟩ h
    have := Sy.elt_inj (h := Cl.rep_ok hκ) (h' := Cl.rep_ok hκ') (congrArg Subtype.val h)
    cases κ <;> cases κ' <;> simp_all [Cl.rep]
  · rintro ⟨b, hb⟩
    obtain ⟨hv, -⟩ := dom b
    rcases (bnd_iff _).1 hb with hk | hk | hk <;> rw [hk] at hv
    · simp only [validF, realize_clF] at hv
      refine ⟨⟨.cl (b.1.2 0), hv⟩, Subtype.ext (ext' (by rw [hk]; rfl) (fun j hj => ?_))⟩
      fin_cases j <;> simp_all [used, usedIK, Cl.rep, Sy.elt, Sy.ik, syC]
    · simp only [validF, realize_occF] at hv
      refine ⟨⟨.occ (b.1.2 0) (b.1.2 1), hv⟩, Subtype.ext (ext' (by rw [hk]; rfl) (fun j hj => ?_))⟩
      fin_cases j <;> simp_all [used, usedIK, Cl.rep, Sy.elt, Sy.ik, syC]
    · refine ⟨⟨.lab (b.1.2 1), trivial⟩, Subtype.ext (ext' (by rw [hk]; rfl) (fun j hj => ?_))⟩
      fin_cases j <;> simp_all [used, usedIK, Cl.rep, Sy.elt, Sy.ik, syC]

end Examples

end EDF.Hard
