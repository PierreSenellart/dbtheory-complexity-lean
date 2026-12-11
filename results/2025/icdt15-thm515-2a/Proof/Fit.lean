import Proof.Struct

/-!
# Fitting existence read on structures

`fits_iff`: on a well-formed finite structure describing a well-formed instance, some
candidate fits exactly when there is no obstruction `NoFit`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Problem Spec

section Common

variable {A : Type} [Spec.L.Structure A] {i : Instance} (R : Rep A i)

theorem Rep.ex_of_pos (e : PosT A) : ∃ ex ∈ i.pos, ExAt R.ν e.1 ex := R.p2 e.1 e.2

theorem names_tuple_getElem {ex : DataExample} (hex : ex ∈ i.pos ∨ ex ∈ i.neg) {j : ℕ}
    (hj : j < ex.tuple.length) : ex.tuple[j] ∈ names i :=
  tuple_mem_names hex (List.getElem_mem hj)

theorem names_args_getElem {α : Atom} (hα : α ∈ i.atoms) {j : ℕ} (hj : j < α.args.length) :
    α.args[j] ∈ names i :=
  args_mem_names hα (List.getElem_mem hj)

theorem fact_atom_mem {ex : DataExample} (hex : ex ∈ i.pos ∨ ex ∈ i.neg) {α : Atom}
    (hα : α ∈ ex.facts) : α ∈ i.atoms :=
  atoms_mem_iff.mpr (Or.inr ⟨ex, hex, hα⟩)

end Common

/-! ### A fitting candidate excludes the obstruction -/

section Forward

variable {A : Type} [Spec.L.Structure A] [Finite A] (hW : WF A) {i : Instance} (R : Rep A i)
include hW R

theorem not_noFit_of_fits (hwf : i.WellFormed) {q' : CQ} (hc : i.IsCandidate q')
    (hf : q'.Fits i) : ¬ NoFit A := by
  classical
  have hK : q'.head.length = i.query.head.length := hc.1
  have htl : ∀ ex, ex ∈ i.pos ∨ ex ∈ i.neg → ex.tuple.length = i.query.head.length :=
    fun ex hex => hwf.2.2 ex (List.mem_append.mpr hex)
  have hex := R.ex_of_pos
  choose exOf hexOf hExAt using hex
  have hans : ∀ e : PosT A, q'.Answers (exOf e).facts (exOf e).tuple :=
    fun e => hf.1 _ (hexOf e)
  choose H hHb hHh using hans
  let P : ℕ → PosT A → A := fun v e => R.ν (H e v)
  have hFact : ∀ β ∈ q'.body, ∀ e : PosT A, ∃ a, Fact e.1 a ∧ AtomAt R.ν a (β.map (H e)) :=
    fun β hβ e => (hExAt e).2.1 _ (hHb e β hβ)
  choose F hF1 hF2 using hFact
  have hSym : ∀ β ∈ q'.body, ∃ a0, IsAtomEl a0 ∧ ∃ α ∈ i.atoms, AtomAt R.ν a0 α ∧
      α.rel = β.rel ∧ α.args.length = β.args.length := by
    intro β hβ
    obtain ⟨α, hα, h1, h2⟩ := hc.2.2.2 β hβ
    obtain ⟨a, ha, haα⟩ := R.el_of_atom hα
    exact ⟨a, ha, α, hα, haα, h1, h2⟩
  choose a0 ha0 α0 hα0 hα0at hα0rel hα0len using hSym
  have hPF : ∀ β (hβ : β ∈ q'.body), ProdFact (a0 β hβ) (F β hβ) := by
    intro β hβ
    refine ⟨ha0 β hβ, fun e => ⟨hF1 β hβ e, fun r => ?_, ?_⟩⟩
    · rw [(hF2 β hβ e).rel_iff, (hα0at β hβ).rel_iff, hα0rel]; rfl
    · rw [(hF2 β hβ e).2.sameShape_iff (hα0at β hβ).2, hα0len]
      simp [Atom.map]
  have hArg : ∀ β (hβ : β ∈ q'.body) (k : A), IsIdx k → ∀ (hr : rank k < β.args.length)
      (p : PosT A → A), ArgOf (F β hβ) k p ↔ p = P (β.args[rank k]) := by
    intro β hβ k hk hr p
    constructor
    · intro h
      funext e
      obtain ⟨hr', he⟩ := (hF2 β hβ e).2.entry_eq (h e)
      simp only [Atom.map, List.getElem_map] at he
      exact he
    · rintro rfl e
      have := (hF2 β hβ e).2.entry hk (by simp [Atom.map, hr])
      simp only [Atom.map, List.getElem_map] at this
      exact this
  have hHead : ∀ (j : ℕ) (hj : j < q'.head.length) (e : PosT A),
      H e q'.head[j] = (exOf e).tuple[j]'(by rw [htl _ (Or.inl (hexOf e)), ← hK]; exact hj) := by
    intro j hj e
    have := congrArg (fun l => l[j]?) (hHh e)
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem] at this
    · simpa using this
  have hTup : ∀ (j : ℕ) (hj : j < q'.head.length) (k : A), IsIdx k → rank k = j →
      TupOf k (P q'.head[j]) := by
    intro j hj k hk hkj e
    have hlt : rank k < (exOf e).tuple.length := by
      rw [htl _ (Or.inl (hexOf e)), ← hK, hkj]; exact hj
    have := (hExAt e).1.entry hk hlt
    simp only [P, hHead j hj e]
    convert this using 3
    exact hkj.symm
  intro hnf
  rcases hnf with ⟨k, ⟨h, x, hh, hx⟩, hall⟩ | ⟨E, hE, g, hg⟩
  · -- the product is safe
    obtain ⟨hk, hkr, -⟩ := ((R.head h hh).1 k x).mp hx
    have hj : rank k < q'.head.length := hK ▸ hkr
    obtain ⟨β, hβ, hmem⟩ := hc.2.2.1 _ (List.getElem_mem hj)
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
    obtain ⟨k', hk', hkr'⟩ := (hα0at β hβ).2.2 r (by rw [hα0len]; exact hr)
    have hent : HasEntry (a0 β hβ) k' :=
      ((hα0at β hβ).2.hasEntry_iff k').mpr ⟨hk', by rw [hkr', hα0len]; exact hr⟩
    apply hall _ _ (hPF β hβ) k' hent (P q'.head[rank k])
    · rw [hArg β hβ k' hk' (hkr' ▸ hr), ← hreq]; simp only [hkr']
    · exact hTup _ hj k hk rfl
  · -- no homomorphism to a negative example
    obtain ⟨exE, hexE, hEat⟩ := R.n2 E hE
    have hKE : exE.tuple.length = i.query.head.length := htl _ (Or.inr hexE)
    let h' : ℕ → ℕ := fun v => if v ∈ q'.head then exE.tuple.getD (q'.head.idxOf v) 0 else
      if hn : ∃ n ∈ names i, R.ν n = g (P v) then hn.choose else 0
    apply hf.2 exE hexE
    refine ⟨h', fun β hβ => ?_, ?_⟩
    swap
    · refine List.ext_getElem (by simp [hK, hKE]) fun j h1 h2 => ?_
      simp only [List.getElem_map, h', List.getElem_mem, ite_true,
        hc.2.1.idxOf_getElem, List.getD_eq_getElem _ _ h2]
    -- the image of an atom
    let s : A → A := fun k => if hk : IsIdx k ∧ rank k < β.args.length then
      (if β.args[rank k] ∈ q'.head then
        R.ν (exE.tuple.getD (q'.head.idxOf β.args[rank k]) 0) else g (P β.args[rank k]))
      else k
    have hs : ∀ k, HasEntry (a0 β hβ) k → VCond E g (F β hβ) k (s k) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := ((hα0at β hβ).2.hasEntry_iff k).mp hk
      rw [hα0len] at hk2
      by_cases hv : β.args[rank k] ∈ q'.head
      · right
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
        obtain ⟨kj, hkj, hkjr⟩ := (R.head R.h0 R.hh0).2 j (hK ▸ hj)
        refine ⟨kj, ⟨R.h0, _, R.hh0, (R.head R.h0 R.hh0).entry hkj (hkjr ▸ hK ▸ hj)⟩,
          ⟨P q'.head[j], (hArg β hβ k hk1 hk2 _).mpr (by rw [hjv]),
            hTup j hj kj hkj hkjr⟩, ?_⟩
        have he := hEat.1.entry hkj (by rw [hKE, hkjr, ← hK]; exact hj)
        simp only [s, hk1, hk2, and_self, dite_true, hv, ite_true]
        rw [← hjv, hc.2.1.idxOf_getElem, List.getD_eq_getElem _ _ (by rw [hKE, ← hK]; exact hj)]
        convert he using 3
        exact hkjr.symm
      · left
        intro p hp
        rw [(hArg β hβ k hk1 hk2 p).mp hp]
        simp only [s, hk1, hk2, and_self, dite_true, hv, ite_false]
    obtain ⟨b, hbE, hbrel, hbent⟩ := hg _ _ (hPF β hβ) s hs
    obtain ⟨α'', hα'', hbat⟩ := hEat.2.2 b hbE
    have hα''at : α'' ∈ i.atoms := fact_atom_mem (Or.inr hexE) hα''
    have hshape : SameShape b (a0 β hβ) := by
      intro k
      constructor
      · rintro ⟨x, hx⟩; exact ((hbent k x).mp hx).1
      · intro hk; exact ⟨s k, (hbent k (s k)).mpr ⟨hk, rfl⟩⟩
    have hlen : α''.args.length = β.args.length := by
      rw [← hα0len β hβ]; exact (hbat.2.sameShape_iff (hα0at β hβ).2).mp hshape
    have heq : β.map h' = α'' := by
      obtain ⟨rel'', args''⟩ := α''
      simp only [Atom.map, Atom.mk.injEq]
      constructor
      · have h1 := (hbrel (R.ν rel'')).mp ((hbat.rel_iff _).mpr rfl)
        have h2 := ((hα0at β hβ).rel_iff _).mp h1
        rw [← hα0rel]
        exact (R.inj' (rel_mem_names (α := ⟨rel'', args''⟩) hα''at)
          (rel_mem_names (hα0 β hβ)) h2).symm
      · refine List.ext_getElem (by simp [hlen]) fun r h1 h2 => ?_
        simp only [List.getElem_map]
        obtain ⟨k, hk, hkr⟩ := hbat.2.2 r h2
        have hent := hbat.2.entry hk (hkr ▸ h2)
        obtain ⟨-, hsk⟩ := (hbent k _).mp hent
        have hr' : rank k < β.args.length := by rw [hkr]; simpa using h1
        simp only [s, hk, hr', and_self, dite_true] at hsk
        simp only [hkr] at hsk
        have hnm : args''[r] ∈ names i := names_args_getElem (α := ⟨rel'', args''⟩) hα''at h2
        by_cases hv : β.args[r] ∈ q'.head
        · simp only [hv, ite_true] at hsk
          simp only [h', hv, ite_true]
          have hidx : q'.head.idxOf β.args[r] < exE.tuple.length := by
            rw [hKE, ← hK]; exact List.idxOf_lt_length_of_mem hv
          rw [List.getD_eq_getElem _ _ hidx] at hsk ⊢
          exact R.inj' (names_tuple_getElem (Or.inr hexE) hidx) hnm hsk.symm
        · simp only [hv, ite_false] at hsk
          have hn : ∃ n ∈ names i, R.ν n = g (P β.args[r]) := ⟨_, hnm, hsk⟩
          simp only [h', hv, ite_false, hn, dite_true]
          exact R.inj' hn.choose_spec.1 hnm (hn.choose_spec.2.trans hsk.symm)
    rw [heq]; exact hα''

end Forward

/-! ### Without the obstruction, the most specific candidate fits -/

section Backward

variable {A : Type} [Spec.L.Structure A] [Finite A] {i : Instance} (R : Rep A i)

/-- The atom an atom element stands for. -/
noncomputable def Rep.atomOf (a : A) : Atom :=
  open Classical in if h : ∃ α ∈ i.atoms, AtomAt R.ν a α then h.choose else ⟨0, []⟩

theorem Rep.atomOf_spec {a : A} (ha : IsAtomEl a) :
    R.atomOf a ∈ i.atoms ∧ AtomAt R.ν a (R.atomOf a) := by
  have h := R.atom_of_el ha
  simp only [Rep.atomOf, h, dite_true]
  exact h.choose_spec

/-- The position of rank `r`. -/
noncomputable def posR (a : A) (r : ℕ) : A :=
  open Classical in if h : ∃ k : A, IsIdx k ∧ rank k = r then h.choose else a

theorem posR_spec {a : A} {r : ℕ} (h : ∃ k : A, IsIdx k ∧ rank k = r) :
    IsIdx (posR a r) ∧ rank (posR a r) = r := by
  simp only [posR, h, dite_true]
  exact h.choose_spec

theorem posR_rank (hW : WF A) (a : A) {k : A} (hk : IsIdx k) : posR a (rank k) = k :=
  rank_inj hW (posR_spec ⟨k, hk, rfl⟩).1 hk (posR_spec ⟨k, hk, rfl⟩).2

/-- The product element at position `k` of the product fact chosen by `F`. -/
noncomputable def argFun (F : PosT A → A) (k : A) : PosT A → A :=
  open Classical in fun e => if h : ∃ x, Entry (F e) k x then h.choose else k

theorem argFun_spec {F : PosT A → A} {k : A} {e : PosT A} (h : HasEntry (F e) k) :
    Entry (F e) k (argFun F k e) := by
  have h' : ∃ x, Entry (F e) k x := h
  unfold argFun; rw [dite_cond_eq_true (eq_true h')]; exact h'.choose_spec

/-- A numbering of the product elements, above the answer variables. -/
noncomputable def varEquiv (A : Type) [Spec.L.Structure A] [Finite A] :
    (PosT A → A) ≃ Fin (Nat.card (PosT A → A)) :=
  Finite.equivFin _

/-- The variable of a product element. -/
noncomputable def pvar (K : ℕ) (p : PosT A → A) : ℕ := K + (varEquiv A p : ℕ)

theorem pvar_inj (K : ℕ) {p p' : PosT A → A} (h : pvar K p = pvar K p') : p = p' := by
  simp only [pvar, Nat.add_left_cancel_iff, Fin.val_inj] at h
  exact (varEquiv A).injective h

/-- An atom of the most specific candidate: a product fact `(a0, F)`, with some positions
`k` replaced by the answer variable of the head position `lam k`. -/
noncomputable def Rep.jAtom (a0 : A) (F : PosT A → A) (lam : A → Option A) : Atom :=
  ⟨(R.atomOf a0).rel, List.ofFn (n := (R.atomOf a0).args.length) fun r =>
    match lam (posR a0 r) with
    | some j => rank j
    | none => pvar i.query.head.length (argFun F (posR a0 r))⟩

/-- The lifts that are atoms of the most specific candidate. -/
def Valid (a0 : A) (F : PosT A → A) (lam : A → Option A) : Prop :=
  ProdFact a0 F ∧ ∀ k j, lam k = some j → HeadPos j ∧ ∃ p, ArgOf F k p ∧ TupOf j p

theorem jAtoms_finite :
    {β : Atom | ∃ a0 F lam, Valid a0 F lam ∧ β = R.jAtom a0 F lam}.Finite := by
  apply Set.Finite.subset (Set.finite_range fun t : A × (PosT A → A) × (A → Option A) =>
    R.jAtom t.1 t.2.1 t.2.2)
  rintro β ⟨a0, F, lam, -, rfl⟩
  exact ⟨(a0, F, lam), rfl⟩

/-- **The most specific candidate.** -/
noncomputable def Rep.jq : CQ :=
  ⟨List.range i.query.head.length, (jAtoms_finite R).toFinset.toList⟩

theorem Rep.mem_jq {β : Atom} :
    β ∈ R.jq.body ↔ ∃ a0 F lam, Valid a0 F lam ∧ β = R.jAtom a0 F lam := by
  simp [Rep.jq]

variable (hW : WF A)
include hW

theorem Rep.jAtom_arg {a0 : A} (ha0 : IsAtomEl a0) (F : PosT A → A) (lam : A → Option A)
    {k : A} (hk : IsIdx k) (hr : rank k < (R.atomOf a0).args.length) :
    ∃ h : rank k < (R.jAtom a0 F lam).args.length, (R.jAtom a0 F lam).args[rank k] =
      match lam k with
      | some j => rank j
      | none => pvar i.query.head.length (argFun F k) := by
  refine ⟨by simpa [Rep.jAtom] using hr, ?_⟩
  simp only [Rep.jAtom, List.getElem_ofFn, posR_rank hW a0 hk]

theorem Rep.jq_candidate (hnu : ¬ Unsafe A) : i.IsCandidate R.jq := by
  classical
  refine ⟨by simp [Rep.jq], List.nodup_range, fun x hx => ?_, fun β hβ => ?_⟩
  · have hx' : x < i.query.head.length := List.mem_range.mp hx
    obtain ⟨kx, hkx, hkxr⟩ := (R.head R.h0 R.hh0).2 x hx'
    have hhp : HeadPos kx := ⟨R.h0, _, R.hh0, (R.head R.h0 R.hh0).entry hkx (hkxr ▸ hx')⟩
    simp only [Unsafe, not_exists, not_and, not_forall, not_not] at hnu
    obtain ⟨a0, F, hPF, k', hk', p, hp, ht⟩ := hnu kx hhp
    let lam : A → Option A := fun k => if k = k' then some kx else none
    have hv : Valid a0 F lam := by
      refine ⟨hPF, fun k j hkj => ?_⟩
      simp only [lam] at hkj
      split_ifs at hkj with hkk
      cases hkj; subst hkk
      exact ⟨hhp, p, hp, ht⟩
    obtain ⟨-, hat⟩ := R.atomOf_spec hPF.1
    obtain ⟨hk'1, hk'2⟩ := (hat.2.hasEntry_iff k').mp hk'
    obtain ⟨hlt, heq⟩ := R.jAtom_arg hW hPF.1 F lam hk'1 hk'2
    refine ⟨R.jAtom a0 F lam, R.mem_jq.mpr ⟨a0, F, lam, hv, rfl⟩, ?_⟩
    have : (R.jAtom a0 F lam).args[rank k'] = x := by
      rw [heq]; simp [lam, hkxr]
    rw [← this]; exact List.getElem_mem _
  · obtain ⟨a0, F, lam, hv, rfl⟩ := R.mem_jq.mp hβ
    obtain ⟨hα, -⟩ := R.atomOf_spec hv.1.1
    exact ⟨R.atomOf a0, hα, rfl, by simp [Rep.jAtom]⟩

theorem Rep.jq_fits_pos (hwf : i.WellFormed) {ex : DataExample} (hex : ex ∈ i.pos) :
    R.jq.Answers ex.facts ex.tuple := by
  classical
  obtain ⟨e0, he0, hat⟩ := R.p1 ex hex
  let e0' : PosT A := ⟨e0, he0⟩
  have hKt : ex.tuple.length = i.query.head.length := hwf.2.2 ex (List.mem_append_left _ hex)
  let h : ℕ → ℕ := fun v => if v < i.query.head.length then ex.tuple.getD v 0 else
    if hn : ∃ n ∈ names i, ∃ p, pvar i.query.head.length p = v ∧ R.ν n = p e0' then hn.choose else 0
  refine ⟨h, fun β hβ => ?_, ?_⟩
  swap
  · refine List.ext_getElem (by simp [Rep.jq, hKt]) fun j h1 h2 => ?_
    simp only [Rep.jq, List.getElem_map, List.getElem_range]
    have hj : j < i.query.head.length := by simpa [Rep.jq] using h1
    simp only [h, hj, ite_true, List.getD_eq_getElem _ _ h2]
  obtain ⟨a0, F, lam, hv, rfl⟩ := R.mem_jq.mp hβ
  obtain ⟨hα, hat0⟩ := R.atomOf_spec hv.1.1
  obtain ⟨hFe, hrel, hshape⟩ := hv.1.2 e0'
  obtain ⟨α', hα', hat'⟩ := hat.2.2 _ hFe
  have hα'at : α' ∈ i.atoms := fact_atom_mem (Or.inl hex) hα'
  have hlen : α'.args.length = (R.atomOf a0).args.length :=
    (hat'.2.sameShape_iff hat0.2).mp hshape
  suffices heq : (R.jAtom a0 F lam).map h = α' by rw [heq]; exact hα'
  obtain ⟨rel', args'⟩ := α'
  simp only [Atom.map, Rep.jAtom, Atom.mk.injEq]
  constructor
  · have h1 := (hrel (R.ν (R.atomOf a0).rel)).mpr ((hat0.rel_iff _).mpr rfl)
    exact R.inj' (rel_mem_names hα) (rel_mem_names hα'at) ((hat'.rel_iff _).mp h1)
  · refine List.ext_getElem (by simp [← hlen]) fun r h1 h2 => ?_
    have hr : r < (R.atomOf a0).args.length := by simpa using h1
    obtain ⟨k, hk, hkr⟩ := hat0.2.2 r hr
    have hent : Entry (F e0') k (R.ν args'[r]) := by
      have := hat'.2.entry hk (by rw [hkr]; exact h2)
      simp only [hkr] at this; exact this
    have hnm : args'[r] ∈ names i := names_args_getElem (α := ⟨rel', args'⟩) hα'at h2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hp : posR a0 r = k := by rw [← hkr]; exact posR_rank hW a0 hk
    rw [hp]
    cases hl : lam k with
    | some j =>
      obtain ⟨hj, p, hp, ht⟩ := hv.2 k j hl
      obtain ⟨hh, x, hhh, hjx⟩ := hj
      obtain ⟨hjr, -⟩ := (R.head hh hhh).entry_eq hjx
      have hjK : rank j < i.query.head.length := hjr
      simp only [h, hjK, ite_true]
      have e1 : p e0' = R.ν args'[r] := hW.2.2.2.2.2.1 _ _ _ _ ⟨hp e0', hent⟩
      obtain ⟨hlt, e2⟩ := hat.1.entry_eq (ht e0')
      rw [List.getD_eq_getElem _ _ hlt]
      exact R.inj' (names_tuple_getElem (Or.inl hex) hlt) hnm (e2.symm.trans e1)
    | none =>
      have hge : ¬ pvar i.query.head.length (argFun F k) < i.query.head.length := by simp [pvar]
      have e1 : argFun F k e0' = R.ν args'[r] :=
        hW.2.2.2.2.2.1 _ _ _ _ ⟨argFun_spec ⟨_, hent⟩, hent⟩
      have hn : ∃ n ∈ names i, ∃ p, pvar i.query.head.length p = pvar i.query.head.length (argFun F k) ∧ R.ν n = p e0' :=
        ⟨_, hnm, _, rfl, e1.symm⟩
      simp only [h, hge, ite_false, hn, dite_true]
      obtain ⟨hn1, p, hp1, hp2⟩ := hn.choose_spec
      have := pvar_inj _ hp1
      subst this
      exact R.inj' hn1 hnm (hp2.trans e1)

theorem Rep.jq_not_neg (hwf : i.WellFormed) (hnf : ¬ NoFit A) {ex : DataExample}
    (hex : ex ∈ i.neg) : ¬ R.jq.Answers ex.facts ex.tuple := by
  classical
  rintro ⟨h, hb, hh⟩
  obtain ⟨E, hE, hat⟩ := R.n1 ex hex
  have hKt : ex.tuple.length = i.query.head.length := hwf.2.2 ex (List.mem_append_right _ hex)
  have hhd : ∀ j < i.query.head.length, h j = ex.tuple.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by rw [hKt]; exact hj)]
    have := List.getElem_of_eq hh (i := j) (by simpa [Rep.jq] using hj)
    simpa [Rep.jq] using this
  let g : (PosT A → A) → A := fun p => R.ν (h (pvar i.query.head.length p))
  apply hnf
  refine Or.inr ⟨E, hE, g, fun a0 F hPF s hs => ?_⟩
  obtain ⟨hα, hat0⟩ := R.atomOf_spec hPF.1
  -- the lift chosen by `s`
  let lam : A → Option A := fun k =>
    if hk : HasEntry a0 k ∧ ¬ (∀ p, ArgOf F k p → s k = g p) then
      some (((hs k hk.1).resolve_left hk.2).choose) else none
  have hv : Valid a0 F lam := by
    refine ⟨hPF, fun k j hkj => ?_⟩
    simp only [lam] at hkj
    split_ifs at hkj with hk
    cases hkj
    obtain ⟨h1, h2, -⟩ := ((hs k hk.1).resolve_left hk.2).choose_spec
    exact ⟨h1, h2⟩
  have hβ := hb _ (R.mem_jq.mpr ⟨a0, F, lam, hv, rfl⟩)
  obtain ⟨b, hbE, hbat⟩ := hat.2.1 _ hβ
  refine ⟨b, hbE, fun r => ?_, fun k x => ?_⟩
  · rw [hbat.rel_iff, hat0.rel_iff]; rfl
  · rw [hbat.2.1 k x, hat0.2.hasEntry_iff k]
    simp only [Atom.map, List.length_map, Rep.jAtom, List.length_ofFn]
    constructor
    · rintro ⟨hk, hr, rfl⟩
      refine ⟨⟨hk, hr⟩, ?_⟩
      simp only [List.getElem_map, List.getElem_ofFn, posR_rank hW a0 hk]
      have hk' : HasEntry a0 k := (hat0.2.hasEntry_iff k).mpr ⟨hk, hr⟩
      cases hl : lam k with
      | some j =>
        simp only [lam] at hl
        split_ifs at hl with hc
        cases hl
        obtain ⟨⟨hh0, x0, hhh0, hjx⟩, -, hEj⟩ := ((hs k hc.1).resolve_left hc.2).choose_spec
        obtain ⟨hjr, -⟩ := (R.head hh0 hhh0).entry_eq hjx
        rw [hhd _ hjr]
        obtain ⟨hlt, e2⟩ := hat.1.entry_eq hEj
        rw [List.getD_eq_getElem _ _ hlt]
        exact e2.symm
      | none =>
        simp only [lam] at hl
        split_ifs at hl with hc
        have hfirst : ∀ p, ArgOf F k p → s k = g p := by
          by_contra hno; exact hc ⟨hk', hno⟩
        refine (hfirst _ fun e => argFun_spec ((hPF.2 e).2.2 k |>.mpr hk')).symm
    · rintro ⟨⟨hk, hr⟩, rfl⟩
      refine ⟨hk, hr, ?_⟩
      simp only [List.getElem_map, List.getElem_ofFn, posR_rank hW a0 hk]
      have hk' : HasEntry a0 k := (hat0.2.hasEntry_iff k).mpr ⟨hk, hr⟩
      cases hl : lam k with
      | some j =>
        simp only [lam] at hl
        split_ifs at hl with hc
        cases hl
        obtain ⟨⟨hh0, x0, hhh0, hjx⟩, -, hEj⟩ := ((hs k hc.1).resolve_left hc.2).choose_spec
        obtain ⟨hjr, -⟩ := (R.head hh0 hhh0).entry_eq hjx
        rw [hhd _ hjr]
        obtain ⟨hlt, e2⟩ := hat.1.entry_eq hEj
        rw [List.getD_eq_getElem _ _ hlt]
        exact e2
      | none =>
        simp only [lam] at hl
        split_ifs at hl with hc
        have hfirst : ∀ p, ArgOf F k p → s k = g p := by
          by_contra hno; exact hc ⟨hk', hno⟩
        exact hfirst _ fun e => argFun_spec ((hPF.2 e).2.2 k |>.mpr hk')

include R in
theorem fits_iff (hwf : i.WellFormed) :
    (∃ q', i.IsCandidate q' ∧ q'.Fits i) ↔ ¬ NoFit A := by
  constructor
  · rintro ⟨q', hc, hf⟩
    exact not_noFit_of_fits hW R hwf hc hf
  · intro hnf
    have hnu : ¬ Unsafe A := fun h => hnf (Or.inl h)
    exact ⟨R.jq, R.jq_candidate hW hnu, fun ex hex => R.jq_fits_pos hW hwf hex,
      fun ex hex => R.jq_not_neg hW hwf hnf hex⟩

end Backward

/-- **The answer, read on the structure.** -/
theorem isYes_iff_struct {A : Type} [Spec.L.Structure A] [Finite A] (hW : WF A) {i : Instance}
    (hR : Represents A i) : IsYes i ↔ StructWF A ∧ ¬ NoFit A := by
  obtain ⟨R⟩ := Represents.rep hR
  rw [isYes_iff, structWF_iff hW R]
  constructor
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, (fits_iff R hW hwf).mp h⟩
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, (fits_iff R hW hwf).mpr h⟩

/-- **The problem, read on the structure**: on well-formed finite structures. -/
theorem problem_iff_struct (A : Type) [Spec.L.Structure A] [Finite A] (hW : WF A) :
    problem A ↔ StructWF A ∧ ¬ NoFit A := by
  obtain ⟨i, hi⟩ := exists_represents A hW
  rw [problem_iff_of_represents hi]
  exact isYes_iff_struct hW hi

end Proof
