import Proof.FOGraph

/-!
# Evaluating rule bodies on token structures
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

/-- The atom starting at `a` is `R(zs)`, the objects being the runs at the positions `zs`. -/
def AtomMatch (M : Ordered.Structure tokLang) (a : M) (R : RelSym) (zs : List M) : Prop :=
  RunConst M a R.name.bits ∧ (∃ f : M, FStart M a 1 f ∧ RunConst M f R.arity.bits) ∧
    (∀ t (ht : t < zs.length), ∃ f : M, FStart M a (t + 2) f ∧ SameRun M f zs[t]) ∧
    ∃ f : M, FStart M a (zs.length + 2) f ∧ TokAt M .eA f

/-- The constraint `RelC os (rank D - rank T)` between a timestamp tuple and a data time. -/
def RelCF (M : Ordered.Structure tokLang) {kT : ℕ} (os : List TOp) (T D : Fin kT → M) : Prop :=
  (nfut os = 0 → npast os = 0 → (lexRank D : ℤ) = lexRank T + nshift os) ∧
  (0 < nfut os → npast os = 0 → ∃ X : Fin kT → M,
    (lexRank D : ℤ) = lexRank X + (nshift os + nfut os) ∧ lexRank T ≤ lexRank X) ∧
  (nfut os = 0 → 0 < npast os → ∃ X : Fin kT → M,
    (lexRank D : ℤ) = lexRank X + (nshift os - npast os) ∧ lexRank X ≤ lexRank T)

/-- The temporalised atom `os R(zs)` holds at the timestamp `T`. -/
def EdbAtom (M : Ordered.Structure tokLang) {kT : ℕ} (os : List TOp) (R : RelSym) (zs : List M)
    (T : Fin kT → M) : Prop :=
  ∃ p o : M, SliceIdx M p o ∧ ∃ D : Fin kT → M, TData M D o ∧ RelCF M os T D ∧
    ∃ a : M, AStart M p a ∧ AtomMatch M a R zs

/-- The value assigned to a variable `z` by positions for the variables `vs`. -/
def νget {β : Type} (dflt : β) (vs : List ℕ) {n : ℕ} (s : Fin n → β) (z : ℕ) : β :=
  if h : vs.idxOf z < n then s ⟨_, h⟩ else dflt

/-- The variables of a rule. -/
def varsOf (r : Rule) : List ℕ := (r.head.args ++ r.body.flatMap (·.atom.args)).dedup

/-- The non-IDB body atoms of `r` hold at `T`, under the positions `s` of its variables. -/
def EdbOKF (M : Ordered.Structure tokLang) (π : Program) (r : Rule) {kT : ℕ} (dflt : M)
    (s : Fin (varsOf r).length → M) (T : Fin kT → M) : Prop :=
  ∀ b ∈ r.body, ¬ IsIDB π b.atom.rel →
    EdbAtom M b.ops b.atom.rel (b.atom.args.map (νget dflt (varsOf r) s)) T

namespace FO

variable {α : Type} {kT : ℕ}

theorem def_atomMatch (a : α) (R : RelSym) (zs : List α) :
    Def tokLang α fun M v => AtomMatch M (v a) R (zs.map v) := by
  have h3 : Def tokLang α fun M v => ∀ t : Fin zs.length, ∃ f : M,
      FStart M (v a) (t.val + 2) f ∧ SameRun M f (v zs[t]) :=
    Def.fin_and fun t => ((def_fStart (some a) none _).and (def_sameRun none (some zs[t]))).ex
  refine ((def_runConst a R.name.bits).and ((((def_fStart (some a) none 1).and
    (def_runConst none R.arity.bits)).ex).and
    (h3.and (((def_fStart (some a) none (zs.length + 2)).and (def_tok .eA none)).ex)))).congr
    fun M v => ?_
  simp only [AtomMatch, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, fun t ht => h3 ⟨t, ht⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, fun t => h3 t.val t.isLt, h4⟩

theorem def_relCF (os : List TOp) (s t : Fin kT → α) :
    Def tokLang α fun M v => RelCF M os (v ∘ s) (v ∘ t) := by
  have h2 : Def tokLang α fun M v => ∃ X : Fin kT → M,
      (lexRank (v ∘ t) : ℤ) = lexRank X + (nshift os + nfut os) ∧ lexRank (v ∘ s) ≤ lexRank X :=
    ((def_tShift Sum.inr (Sum.inl ∘ t) _).and (def_tLe (Sum.inl ∘ s) Sum.inr)).exs.congr
      fun M v => Iff.rfl
  have h3 : Def tokLang α fun M v => ∃ X : Fin kT → M,
      (lexRank (v ∘ t) : ℤ) = lexRank X + (nshift os - npast os) ∧ lexRank X ≤ lexRank (v ∘ s) :=
    ((def_tShift Sum.inr (Sum.inl ∘ t) _).and (def_tLe Sum.inr (Sum.inl ∘ s))).exs.congr
      fun M v => Iff.rfl
  exact (((Def.ofProp _).imp ((Def.ofProp _).imp (def_tShift s t _))).and
    (((Def.ofProp _).imp ((Def.ofProp _).imp h2)).and
    ((Def.ofProp _).imp ((Def.ofProp _).imp h3)))).congr fun M v => Iff.rfl

theorem def_edbAtom (os : List TOp) (R : RelSym) (zs : List α) (T : Fin kT → α) :
    Def tokLang α fun M v => EdbAtom M os R (zs.map v) (v ∘ T) := by
  have hAM : Def tokLang (Option ((α ⊕ Fin 2) ⊕ Fin kT)) fun M v =>
      AtomMatch M (v none) R (zs.map fun x => v (some (.inl (.inl x)))) :=
    (def_atomMatch none R (zs.map (some ∘ Sum.inl ∘ Sum.inl))).congr fun M v => by
      simp [List.map_map, Function.comp_def]
  have hA : Def tokLang (Option ((α ⊕ Fin 2) ⊕ Fin kT)) fun M v =>
      AStart M (v (some (.inl (.inr 0)))) (v none) := def_aStart _ _
  have inner : Def tokLang ((α ⊕ Fin 2) ⊕ Fin kT) fun M v =>
      TData M (v ∘ Sum.inr) (v (.inl (.inr 1))) ∧ RelCF M os (v ∘ Sum.inl ∘ Sum.inl ∘ T)
        (v ∘ Sum.inr) ∧ ∃ a : M, AStart M (v (.inl (.inr 0))) a ∧
          AtomMatch M a R (zs.map fun x => v (.inl (.inl x))) :=
    (def_tData Sum.inr _).and ((def_relCF os (Sum.inl ∘ Sum.inl ∘ T) Sum.inr).and
      ((hA.and hAM).ex.congr fun M v => Iff.rfl))
  have inner2 : Def tokLang (α ⊕ Fin 2) fun M v =>
      SliceIdx M (v (.inr 0)) (v (.inr 1)) ∧ ∃ D : Fin kT → M, TData M D (v (.inr 1)) ∧
        RelCF M os (v ∘ Sum.inl ∘ T) D ∧ ∃ a : M, AStart M (v (.inr 0)) a ∧
          AtomMatch M a R (zs.map fun x => v (.inl x)) :=
    (def_sliceIdx _ _).and (inner.exs.congr fun M v => Iff.rfl)
  refine inner2.exs.congr fun M v => ?_
  simp only [EdbAtom, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
  · rintro ⟨p, o, h⟩; exact ⟨![p, o], h⟩

theorem νget_comp {β γ : Type} (f : β → γ) (dflt : β) (vs : List ℕ) {n : ℕ} (s : Fin n → β)
    (z : ℕ) : f (νget dflt vs s z) = νget (f dflt) vs (f ∘ s) z := by
  unfold νget; split_ifs <;> rfl

theorem def_edbOKF (π : Program) (r : Rule) (d : α) (s : Fin (varsOf r).length → α)
    (T : Fin kT → α) :
    Def tokLang α fun M v => EdbOKF M π r (v d) (v ∘ s) (v ∘ T) :=
  (Def.list_and r.body fun b _ => (Def.ofProp (¬ IsIDB π b.atom.rel)).imp
    (def_edbAtom b.ops b.atom.rel (b.atom.args.map (νget d (varsOf r) s)) T)).congr fun M v => by
    simp only [EdbOKF, List.map_map]
    refine forall₂_congr fun b _ => imp_congr_right fun _ => ?_
    have : (v ∘ νget d (varsOf r) s) = νget (v d) (varsOf r) (v ∘ s) := by
      funext z; exact νget_comp v d _ s z
    rw [this]

end FO

/-! ### Correctness -/

theorem bits_inj {n m : ℕ} (h : n.bits = m.bits) : n = m := by
  rw [← bval_bits n, ← bval_bits m, h]

variable {M : Ordered.Structure tokLang} {i : Instance}

theorem fStart_bound (hM : RepW M (toks i)) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) (a : M) (ha : a.val = aStart i t u) :
    ∀ j f, FStart M a j f → j ≤ (fieldNums (atomAt i t u)).length := by
  intro j
  induction j with
  | zero => intro _ _; exact Nat.zero_le _
  | succ j ih =>
    rintro f ⟨f', e, hf', hre, hE, -⟩
    have hj := ih f' hf'
    rw [fStart_iff hM ht hu a ha j hj] at hf'
    by_contra hc
    have hjF : j = (fieldNums (atomAt i t u)).length := by omega
    rw [hjF, fStart_end] at hf'
    have hrun : runAt (toks i) f'.val = [] := runAt_eq_of _ _ _ (fun d hd => by simp at hd)
      (fun x => by rw [hf']; simp [toks_atom_end i ht hu])
    rw [runEnd_iff hM, hrun] at hre
    simp only [List.length_nil, Nat.add_zero] at hre
    rw [hM.2, hre, hf', toks_atom_end i ht hu] at hE
    cases hE

theorem tok_fStart_ne_eA {t u : ℕ} (ht : t < i.db.slices.length) (hu : u < (gsAt i t).length)
    {j : ℕ} (hj : j < (fieldNums (atomAt i t u)).length) :
    (toks i)[fStart i t u j]? ≠ some Tok.eA := by
  have h1 := (fStart_lt_iff i t u (j := j) (k := (fieldNums (atomAt i t u)).length) hj.le le_rfl).2 hj
  rw [fStart_end] at h1
  have h2 := (fStart_lt_iff i t u (j := 0) (k := j) (Nat.zero_le _) hj.le)
  rw [fStart_zero] at h2
  have h3 : aStart i t u ≤ fStart i t u j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [fStart_zero]
    · exact (h2.2 h).le
  exact toks_atom_ne_eA i ht hu h3 h1

theorem atomMatch_sound (hM : RepW M (toks i)) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) (a : M) (ha : a.val = aStart i t u) (R : RelSym) (zs : List M)
    (h : AtomMatch M a R zs) :
    atomAt i t u = ⟨R, zs.map fun z => bval (runAt (toks i) z.val)⟩ ∧
      ∀ z ∈ zs, ∃ n : ℕ, runAt (toks i) z.val = n.bits := by
  obtain ⟨h1, ⟨f₁, hf₁, h2⟩, h3, ⟨f, hf, hfA⟩⟩ := h
  have hb := fStart_bound hM ht hu a ha _ f hf
  have hFlen : (fieldNums (atomAt i t u)).length = (atomAt i t u).args.length + 2 := by
    simp [fieldNums]
  rw [fStart_iff hM ht hu a ha _ hb] at hf
  rw [hM.2, hf] at hfA
  have hlen : zs.length = (atomAt i t u).args.length := by
    by_contra hc
    exact tok_fStart_ne_eA ht hu (by omega) hfA
  rw [runConst_iff hM, ha, ← fStart_zero, runAt_field i ht hu (by simp [fieldNums])] at h1
  rw [fStart_iff hM ht hu a ha 1 (by simp [fieldNums]), ] at hf₁
  rw [runConst_iff hM, hf₁, runAt_field i ht hu (by simp [fieldNums])] at h2
  simp only [fieldNums, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
  have hargs : ∀ t' (ht' : t' < zs.length),
      (atomAt i t u).args.getD t' 0 = bval (runAt (toks i) zs[t'].val) ∧
        runAt (toks i) zs[t'].val = ((atomAt i t u).args.getD t' 0).bits := by
    intro t' ht'
    obtain ⟨g, hg, hsr⟩ := h3 t' ht'
    rw [fStart_iff hM ht hu a ha _ (by omega)] at hg
    rw [sameRun_iff hM, hg, runAt_field i ht hu (by omega)] at hsr
    simp only [fieldNums, List.getD_cons_succ] at hsr
    exact ⟨by rw [← hsr, bval_bits], hsr.symm⟩
  refine ⟨?_, fun z hz => ?_⟩
  · have hrel : (atomAt i t u).rel = R := by
      have e1 := bits_inj h1
      have e2 := bits_inj h2
      rcases hr : (atomAt i t u).rel with ⟨n, ar⟩
      rw [hr] at e1 e2
      cases R; simp_all
    have hargs' : (atomAt i t u).args = zs.map fun z => bval (runAt (toks i) z.val) := by
      refine List.ext_getElem (by simp [hlen]) fun t' h1' h2' => ?_
      have := (hargs t' (by simpa using h2')).1
      simp only [List.getElem_map]
      rw [← this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1']; rfl
    rw [show atomAt i t u = ⟨(atomAt i t u).rel, (atomAt i t u).args⟩ from rfl, hrel, hargs']
  · obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hz
    exact ⟨_, (hargs t' ht').2⟩

theorem atomMatch_complete (hM : RepW M (toks i)) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) (a : M) (ha : a.val = aStart i t u) (R : RelSym) (zs : List M)
    (hz : ∀ z ∈ zs, runAt (toks i) z.val = (bval (runAt (toks i) z.val)).bits)
    (hg : atomAt i t u = ⟨R, zs.map fun z => bval (runAt (toks i) z.val)⟩) :
    AtomMatch M a R zs := by
  have hlt := sStart_add_sLen_lt i ht
  have hend := aStart_lt_end i ht hu
  have hFlen : (fieldNums (atomAt i t u)).length = zs.length + 2 := by
    simp [fieldNums, hg]
  have hle : ∀ j ≤ (fieldNums (atomAt i t u)).length, fStart i t u j < M.size := by
    intro j hj
    have := fStart_le_end i t u hj
    have := hM.1
    omega
  refine ⟨?_, ⟨⟨fStart i t u 1, hle 1 (by omega)⟩,
    (fStart_iff hM ht hu a ha 1 (by omega) _).2 rfl, ?_⟩, fun t' ht' => ?_,
    ⟨⟨fStart i t u (zs.length + 2), hle _ (by omega)⟩, (fStart_iff hM ht hu a ha _ (by omega) _).2 rfl,
      ?_⟩⟩
  · rw [runConst_iff hM, ha, ← fStart_zero, runAt_field i ht hu (by omega)]
    simp [fieldNums, hg]
  · rw [runConst_iff hM, runAt_field i ht hu (by omega)]
    simp [fieldNums, hg]
  · refine ⟨⟨fStart i t u (t' + 2), hle _ (by omega)⟩,
      (fStart_iff hM ht hu a ha _ (by omega) _).2 rfl, ?_⟩
    rw [sameRun_iff hM, runAt_field i ht hu (by omega)]
    simp only [fieldNums, hg, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht']
    simp only [Option.map_some, Option.getD_some]
    exact (hz _ (List.getElem_mem ht')).symm
  · rw [hM.2]
    show (toks i)[fStart i t u (zs.length + 2)]? = some Tok.eA
    rw [← hFlen, fStart_end, toks_atom_end i ht hu]

/-- A tuple of a given rank. -/
noncomputable def ofRank (M : Ordered.Structure tokLang) (kT r : ℕ) (h : r < M.size ^ kT) :
    Fin kT → M :=
  lexEquiv.symm ⟨r, h⟩

theorem lexRank_ofRank (M : Ordered.Structure tokLang) (kT r : ℕ) (h : r < M.size ^ kT) :
    lexRank (ofRank M kT r h) = r := by
  simp [ofRank, lexRank]

theorem relCF_iff {kT : ℕ} (os : List TOp) (T D : Fin kT → M)
    (h1 : os.length ≤ lexRank D) (h2 : lexRank D + os.length < M.size ^ kT) :
    RelCF M os T D ↔ RelC os ((lexRank D : ℤ) - lexRank T) := by
  have hb := nshift_bounds os
  simp only [RelCF, RelC]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine imp_congr_right fun _ => imp_congr_right fun _ => ?_; omega
  · refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨X, hX, hT⟩; omega
    · intro h
      have hr : ((lexRank D : ℤ) - (nshift os + nfut os)).toNat < M.size ^ kT := by omega
      refine ⟨ofRank M kT _ hr, ?_, ?_⟩ <;> rw [lexRank_ofRank] <;> omega
  · refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨X, hX, hT⟩; omega
    · intro h
      have hr : ((lexRank D : ℤ) - (nshift os - npast os)).toNat < M.size ^ kT := by omega
      refine ⟨ofRank M kT _ hr, ?_, ?_⟩ <;> rw [lexRank_ofRank] <;> omega

/-- The values of a list of positions. -/
noncomputable def valsOf (w : List Tok) {M : Ordered.Structure tokLang} (zs : List M) : List ℕ :=
  zs.map fun z => bval (runAt w z.val)

theorem holds_iff (i : Instance) (t : ℤ) (g : GroundAtom) :
    i.db.Holds t g ↔ ∃ o < i.db.slices.length, t = i.db.start + o ∧
      ∃ u < (gsAt i o).length, atomAt i o u = g := by
  constructor
  · rintro ⟨o, S, hS, rfl, hg⟩
    have ho := (List.getElem?_eq_some_iff.1 hS).1
    have hS' : i.db.slices.getD o ∅ = S := by simp [List.getD_eq_getElem?_getD, hS]
    have : g ∈ gsAt i o := by rw [gsAt, hS', mem_sliceAtoms]; exact hg
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem this
    exact ⟨o, ho, rfl, u, hu, by simp [atomAt, List.getD_eq_getElem?_getD, hu]⟩
  · rintro ⟨o, ho, rfl, u, hu, rfl⟩
    refine ⟨o, i.db.slices[o], List.getElem?_eq_getElem ho, rfl, ?_⟩
    have : atomAt i o u ∈ gsAt i o := by
      simp only [atomAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      exact List.getElem_mem hu
    rw [gsAt, mem_sliceAtoms] at this
    simpa [List.getD_eq_getElem?_getD, ho] using this

theorem edbAtom_sound (hM : RepW M (toks i)) {kT : ℕ} (hk : 2 ≤ kT) (os : List TOp)
    (hW1 : os.length ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + os.length < M.size ^ kT) (R : RelSym) (zs : List M)
    (T : Fin kT → M) (h : EdbAtom M os R zs T) :
    evalOps (dbI i.db) os (i.db.start - (M.size ^ (kT - 1) : ℕ) + (lexRank T : ℕ))
      ⟨R, valsOf (toks i) zs⟩ ∧ ∀ z ∈ zs, ∃ n : ℕ, runAt (toks i) z.val = n.bits := by
  obtain ⟨p, o, hpo, D, hD, hrel, a, ha, hm⟩ := h
  obtain ⟨ho, hp⟩ := (sliceIdx_iff hM p o).1 hpo
  rw [lexRank_tData hk] at hD
  obtain ⟨o', ho', hpo', u, hu, hau⟩ := (aStart_iff hM p a).1 ha
  have hoo : o' = o.val := sStart_inj ho'.le ho.le (by rw [← hpo', hp])
  subst hoo
  obtain ⟨hg, hcan⟩ := atomMatch_sound hM ho' hu a hau R zs hm
  refine ⟨?_, hcan⟩
  rw [evalOps_iff]
  refine ⟨i.db.start + o.val, ?_, (holds_iff i _ _).2 ⟨o.val, ho', rfl, u, hu, hg⟩⟩
  rw [rel_iff]
  rw [relCF_iff os T D (by omega) (by have := o.isLt; omega)] at hrel
  convert hrel using 1
  omega

theorem edbAtom_complete (hM : RepW M (toks i)) {kT : ℕ} (hk : 2 ≤ kT) (os : List TOp)
    (hW1 : os.length ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + os.length < M.size ^ kT) (R : RelSym) (zs : List M)
    (T : Fin kT → M) (hz : ∀ z ∈ zs, runAt (toks i) z.val = (bval (runAt (toks i) z.val)).bits)
    (h : evalOps (dbI i.db) os (i.db.start - (M.size ^ (kT - 1) : ℕ) + (lexRank T : ℕ))
      ⟨R, valsOf (toks i) zs⟩) : EdbAtom M os R zs T := by
  rw [evalOps_iff] at h
  obtain ⟨t', hrel, hh⟩ := h
  obtain ⟨o, ho, rfl, u, hu, hg⟩ := (holds_iff i _ _).1 hh
  have hsz : i.db.slices.length < M.size := by
    have := slices_le_partB i; have := posS_lt_size hM; simp [posS] at *; omega
  have hp : sStart i o < M.size := by
    have := sStart_le_posS (i := i) (t := o) ho.le; have := posS_lt_size hM; omega
  have hrk : M.size ^ (kT - 1) + o < M.size ^ kT := by omega
  let D := ofRank M kT _ hrk
  have hDr : lexRank D = M.size ^ (kT - 1) + o := lexRank_ofRank M kT _ hrk
  have hlt := sStart_add_sLen_lt i ho
  have hend := aStart_lt_end i ho hu
  refine ⟨⟨sStart i o, hp⟩, ⟨o, by omega⟩, (sliceIdx_iff hM _ _).2 ⟨ho, rfl⟩, D,
    (lexRank_tData hk _ _).2 hDr, ?_, ⟨aStart i o u, by have := hM.1; omega⟩,
    (aStart_iff hM _ _).2 ⟨o, ho, rfl, u, hu, rfl⟩, atomMatch_complete hM ho hu _ rfl R zs hz hg⟩
  rw [relCF_iff os T D (by omega) (by omega), hDr]
  rw [rel_iff] at hrel
  convert hrel using 1
  omega

end Proof
