import Proof.MainF1

/-!
# Formulas of the main phase, part 2: rules, steps, acceptance
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param}

section Defs

variable {α : Type}

/-- The timestamp `x` (a time point) is reached from the timestamp of the node by the
normal form `p`. -/
noncomputable def cmpF (p : Kd × ℤ) (z : Fin (2 * KK q + 1) ⊕ Bool) (s : Slot q → α) (t' : α) :
    (Lq q).Formula α :=
  match z with
  | .inl δ =>
    match p.1 with
    | .pt => distF ((δ : ℤ) - KK q + p.2) (s tS) t'
    | .aft => gtF ((δ : ℤ) - KK q + p.2) (s tS) t'
    | .bef => ltF' ((δ : ℤ) - KK q + p.2) (s tS) t'
    | .all => ⊤
  | .inr true =>
    match p.1 with
    | .bef => ⊤
    | .all => ⊤
    | _ => ⊥
  | .inr false =>
    match p.1 with
    | .aft => ⊤
    | .all => ⊤
    | _ => ⊥

/-- A temporalised extensional atom holds at the timestamp of the node, its variables
being held by `w`. -/
noncomputable def evalF (b : TAtom) (w : ℕ → α) (z : Fin (2 * KK q + 1) ⊕ Bool)
    (s : Slot q → α) : (Lq q).Formula α :=
  if h : (edbList q).idxOf b.atom.rel < (edbList q).length then
    ex1 (r1F .tm none ⊓
      atomRF ⟨_, h⟩ (Fin.cons none fun i => some (w (b.atom.args.getD i 0))) ⊓
      cmpF (nf b.ops) z (fun x => some (s x)) none)
  else ⊥

open Classical in
/-- The body of the rule `r` fires at the timestamp of the first node, its head is the atom of
the first node, and (if `bo = some b`) the intensional body atom `b` is the atom of the
second node. -/
noncomputable def ruleBodyF (r : Rule) (bo : Option TAtom) (c c' : Fin (nI q))
    (z : Fin (2 * KK q + 1) ⊕ Bool) (s s' : Slot q → α) : (Lq q).Formula α :=
  Formula.iExs (Fin (varB q))
    (Formula.iInf (fun i : Fin r.head.args.length =>
        inDomF (Sum.inr (vix q (r.head.args.get i)))) ⊓
      Formula.iInf (fun j : Fin r.body.length =>
        Formula.iInf fun i : Fin (r.body.get j).atom.args.length =>
          inDomF (Sum.inr (vix q ((r.body.get j).atom.args.get i)))) ⊓
      Formula.iInf (fun i : Fin (ar q c) =>
        eqF (Sum.inl (s (oSl c i))) (Sum.inr (vix q (r.head.args.getD i 0)))) ⊓
      (match bo with
        | some b => Formula.iInf fun i : Fin (ar q c') =>
            eqF (Sum.inl (s' (oSl c' i))) (Sum.inr (vix q (b.atom.args.getD i 0)))
        | none => ⊤) ⊓
      Formula.iInf fun j : Fin r.body.length =>
        impF (¬ IsIDB q.1.prog (r.body.get j).atom.rel)
          (evalF (r.body.get j) (fun x => Sum.inr (vix q x)) z (fun x => Sum.inl (s x))))

end Defs

/-! ## Realization -/

section Realize

variable {α : Type} {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] {v : α → A}

theorem inS_add (p : Kd × ℤ) (l i j : ℤ) : InS p (l + i) (l + j) ↔ InS p i j := by
  rcases p with ⟨k, n⟩
  cases k <;> simp only [InS] <;> omega

variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW

theorem realize_cmpF (p : Kd × ℤ) (hp : |p.2| ≤ KK q) (z : Fin (2 * KK q + 1) ⊕ Bool)
    (s : Slot q → α) (t' : α) (hz : ∀ δ, z = .inl δ → Rel1 (q := q) .tm (v (s tS)))
    (ht' : Rel1 (q := q) .tm (v t')) :
    (cmpF p z s t').Realize v ↔ InS p (relIdx z (v ∘ s)) (tix (q := q) (v t')) := by
  rcases p with ⟨k, n⟩
  rw [abs_le] at hp
  simp only at hp
  have h0 := tix_nonneg (q := q) (v t')
  have h1 := tix_lt hW ht'
  cases z with
  | inl δ =>
    have ht := hz δ rfl
    cases k <;> simp only [cmpF, InS, relIdx, Function.comp_apply]
    · rw [realize_distF hW]
      constructor
      · rintro ⟨-, -, h⟩; omega
      · intro h; exact ⟨ht, ht', by omega⟩
    · rw [realize_gtF hW _ _ _ ht]
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨ht', by omega⟩
    · rw [realize_ltF' hW _ _ _ ht]
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨ht', by omega⟩
    · simp
  | inr b =>
    have hl : (0 : ℤ) ≤ lexv (ctr (v ∘ s)) := by positivity
    cases b <;> cases k <;> simp only [cmpF, InS, relIdx, Formula.realize_bot,
      Formula.realize_top, true_iff, false_iff] <;> omega

include hI

theorem realize_evalF {b : TAtom} (hb : IsEDB q.1.prog b.atom.rel)
    (har : b.atom.args.length = b.atom.rel.arity) (hp : |(nf b.ops).2| ≤ KK q)
    (w : ℕ → α) (z : Fin (2 * KK q + 1) ⊕ Bool) (s : Slot q → α)
    (hz : ∀ δ, z = .inl δ → Rel1 (q := q) .tm (v (s tS)))
    (hw : ∀ x ∈ b.atom.args, Rel1 (q := q) .obj (v (w x))) :
    (evalF b w z s).Realize v ↔
      evalOps I.db.Holds b.ops (I.db.start + relIdx z (v ∘ s))
        (b.atom.ground fun x => name (q := q) (v (w x))) := by
  have hmem : b.atom.rel ∈ edbList q := (mem_edbList q _).mpr hb
  have hidx : (edbList q).idxOf b.atom.rel < (edbList q).length := List.idxOf_lt_length_iff.mpr hmem
  have hget : (edbList q)[(edbList q).idxOf b.atom.rel] = b.atom.rel := List.getElem_idxOf hidx
  set j : Fin (edbList q).length := ⟨_, hidx⟩ with hj
  have hgetj : (edbList q)[j] = b.atom.rel := hget
  have harj : edbArity q j = b.atom.args.length := by
    rw [har]; exact congrArg RelSym.arity hgetj
  let o : Fin (edbArity q j) → A := fun i => v (w (b.atom.args.getD i 0))
  have ho : ∀ i, Rel1 (q := q) .obj (o i) := fun i => hw _ (by
    rw [List.getD_eq_getElem _ _ (by have := i.isLt; omega)]; exact List.getElem_mem _)
  have hg : b.atom.ground (fun x => name (q := q) (v (w x))) =
      ⟨(edbList q)[j], List.ofFn fun i => name (q := q) (o i)⟩ := by
    simp only [Atom.ground, hgetj, GroundAtom.mk.injEq, true_and]
    apply List.ext_getElem
    · simp [harj]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, o]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  have hz' : ∀ δ, z = .inl δ → Rel1 (q := q) .tm
      ((fun o : Option α => o.elim (v (s tS)) v) ((fun x => some (s x)) tS)) := hz
  unfold evalF
  rw [dif_pos hidx]
  simp only [realize_ex1, Formula.realize_inf, realize_r1F, realize_atomRF, elim_none]
  rw [evalOps_iff, hg]
  constructor
  · rintro ⟨t', ⟨ht', hat⟩, hc⟩
    rw [realize_cmpF (v := fun o : Option α => o.elim t' v) hW _ hp z (fun x => some (s x)) none
      (fun δ h => hz δ h) ht'] at hc
    rw [Fin.comp_cons] at hat
    exact ⟨I.db.start + tix (q := q) t', (inS_add _ _ _ _).mpr hc,
      (holds_atom_iff hW hI ht' ho).mpr hat⟩
  · rintro ⟨x, hx, hh⟩
    obtain ⟨t', ht', rfl⟩ := holds_time_point hW hI hh
    refine ⟨t', ⟨ht', ?_⟩, ?_⟩
    · rw [Fin.comp_cons]; exact (holds_atom_iff hW hI ht' ho).mp hh
    · rw [realize_cmpF (v := fun o : Option α => o.elim t' v) hW _ hp z (fun x => some (s x)) none
      (fun δ h => hz δ h) ht']
      exact (inS_add _ _ _ _).mp hx

omit hW hI in
theorem gAtom_eq_ground {c : Fin (nI q)} {X : Slot q → A} {a : Atom} {ν : ℕ → ℕ}
    (hrel : a.rel = idbR q c) (hlen : a.args.length = ar q c) :
    gAtom c X = a.ground ν ↔ ∀ i : Fin (ar q c), name (q := q) (X (oSl c i)) = ν (a.args.getD i 0) := by
  simp only [gAtom, Atom.ground, hrel, GroundAtom.mk.injEq, true_and]
  constructor
  · intro h i
    have := congrArg (fun l => l[(i : ℕ)]?) h
    simp only [List.getElem?_ofFn, List.getElem?_map] at this
    rw [List.getD_eq_getElem _ _ (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · intro h
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_map]
      have := h ⟨n, by simpa using h1⟩
      rw [List.getD_eq_getElem _ _ (by simpa using h2)] at this
      exact this

theorem realize_ruleBodyF {r : Rule} (hr : r ∈ q.1.prog) (bo : Option TAtom)
    (hbo : ∀ b, bo = some b → b ∈ r.body) (c c' : Fin (nI q)) (hhead : r.head.rel = idbR q c)
    (hbrel : ∀ b, bo = some b → b.atom.rel = idbR q c')
    (z : Fin (2 * KK q + 1) ⊕ Bool) (s s' : Slot q → α)
    (hz : ∀ δ, z = .inl δ → Rel1 (q := q) .tm (v (s tS)))
    (ho : ∀ i, Rel1 (q := q) .obj (v (s (oSl c i))))
    (ho' : ∀ b, bo = some b → ∀ i, Rel1 (q := q) .obj (v (s' (oSl c' i)))) :
    (ruleBodyF r bo c c' z s s').Realize v ↔ ∃ ν : ℕ → ℕ,
      Fires q.1.prog I.db r ν (I.db.start + relIdx z (v ∘ s)) ∧ gAtom c (v ∘ s) = r.head.ground ν ∧
        ∀ b, bo = some b → gAtom c' (v ∘ s') = b.atom.ground ν := by
  classical
  obtain ⟨hwh, hwb, -, -⟩ := q.2.1.1 r hr
  have hlen : r.head.args.length = ar q c := by rw [hwh, hhead]
  have hblen : ∀ b, bo = some b → b.atom.args.length = ar q c' := fun b hb => by
    rw [hwb b (hbo b hb), hbrel b hb]
  have hnf : ∀ b ∈ r.body, |(nf b.ops).2| ≤ KK q := fun b hb => by
    have h1 := nf_bound b.ops
    have h2 : (b.ops.length : ℤ) ≤ KK q := by exact_mod_cast ops_le q.1.prog hr hb
    omega
  unfold ruleBodyF
  rw [Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_iInf, realize_inDomF hW hI, realize_eqF,
    realize_impF, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨zv, ⟨⟨⟨⟨hhd, hbd⟩, heq⟩, hbeq⟩, hev⟩⟩
    refine ⟨fun x => name (q := q) (zv (vix q x)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
      exact (hhd i).2
    · intro b' hb' x hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb'
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
      exact (hbd j i).2
    · intro b' hb' hni
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb'
      have := hev j hni
      rwa [realize_evalF (v := Sum.elim v zv) hW hI (edb_of_body hr hb' hni) (hwb _ hb') (hnf _ hb')
        (fun x => Sum.inr (vix q x)) z (fun x => Sum.inl (s x)) hz (fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
          exact (hbd j i).1)] at this
    · rw [gAtom_eq_ground hhead hlen]
      intro i
      exact congrArg (name (q := q)) (heq i)
    · intro b hb
      subst hb
      simp only [Formula.realize_iInf, realize_eqF, Sum.elim_inl, Sum.elim_inr] at hbeq
      rw [gAtom_eq_ground (hbrel _ rfl) (hblen _ rfl)]
      intro i
      exact congrArg (name (q := q)) (hbeq i)
  · rintro ⟨ν, ⟨hhd, hbd, hedb⟩, hg, hgb⟩
    let zv : Fin (varB q) → A := fun y =>
      if h : ∃ o : A, Rel1 (q := q) .obj o ∧ name (q := q) o = ν y then Classical.choose h
      else v (s tS)
    have hzv : ∀ x, x < varB q → I.db.InDomain (ν x) →
        Rel1 (q := q) .obj (zv (vix q x)) ∧ name (q := q) (zv (vix q x)) = ν x := by
      intro x hx hd
      have hv : (vix q x : ℕ) = x := vix_val q hx
      obtain ⟨o, ho1, ho2, -⟩ := (inDomain_iff hW hI).mp hd
      have hex : ∃ o : A, Rel1 (q := q) .obj o ∧ name (q := q) o = ν (vix q x) :=
        ⟨o, ho1, by rw [hv]; exact ho2⟩
      have := Classical.choose_spec hex
      simp only [zv, dif_pos hex]
      exact ⟨this.1, this.2.trans (congrArg ν hv)⟩
    have hzh : ∀ x ∈ r.head.args, Rel1 (q := q) .obj (zv (vix q x)) ∧
        name (q := q) (zv (vix q x)) = ν x := fun x hx => hzv x (var_lt_head q hr hx) (hhd x hx)
    have hzb : ∀ b ∈ r.body, ∀ x ∈ b.atom.args, Rel1 (q := q) .obj (zv (vix q x)) ∧
        name (q := q) (zv (vix q x)) = ν x := fun b hb x hx =>
      hzv x (var_lt_body q hr hb hx) (hbd b hb x hx)
    refine ⟨zv, ⟨⟨⟨⟨fun i => ?_, fun j i => ?_⟩, fun i => ?_⟩, ?_⟩, fun j hni => ?_⟩⟩
    · have := hzh (r.head.args.get i) (List.get_mem _ _)
      exact ⟨this.1, this.2 ▸ hhd _ (List.get_mem _ _)⟩
    · have := hzb (r.body.get j) (List.get_mem _ _) ((r.body.get j).atom.args.get i)
        (List.get_mem _ _)
      exact ⟨this.1, this.2 ▸ hbd _ (List.get_mem _ _) _ (List.get_mem _ _)⟩
    · have hmem : r.head.args.getD i 0 ∈ r.head.args := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h1 := (gAtom_eq_ground hhead hlen).mp hg i
      exact name_inj hW (ho i) (hzh _ hmem).1 (h1.trans (hzh _ hmem).2.symm)
    · cases bo with
      | none => simp
      | some b =>
        simp only [Formula.realize_iInf, realize_eqF, Sum.elim_inl, Sum.elim_inr]
        intro i
        have hb := hbo b rfl
        have hmem : b.atom.args.getD i 0 ∈ b.atom.args := by
          rw [List.getD_eq_getElem _ _ (by have := hblen b rfl; omega)]; exact List.getElem_mem _
        have h1 := (gAtom_eq_ground (hbrel b rfl) (hblen b rfl)).mp (hgb b rfl) i
        exact name_inj hW (ho' b rfl i) (hzb _ hb _ hmem).1 (h1.trans (hzb _ hb _ hmem).2.symm)
    · have hb' := List.get_mem r.body j
      rw [realize_evalF (v := Sum.elim v zv) hW hI (edb_of_body hr hb' hni) (hwb _ hb') (hnf _ hb')
        (fun x => Sum.inr (vix q x)) z (fun x => Sum.inl (s x)) hz (fun x hx => (hzb _ hb' x hx).1)]
      have hground : (r.body.get j).atom.ground
          (fun x => name (q := q) (Sum.elim v zv (Sum.inr (vix q x)))) =
          (r.body.get j).atom.ground ν := by
        simp only [Atom.ground, GroundAtom.mk.injEq, true_and, Sum.elim_inr]
        exact List.map_congr_left fun x hx => (hzb _ hb' x hx).2
      rw [hground]
      exact hedb _ hb' hni

end Realize

end Proof
