import Proof.FORegion

/-!
# Atoms, fields and tuple elements
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

/-- `a` starts an atom of the slice starting at `p`. -/
def AStart (M : Ordered.Structure tokLang) (p a : M) : Prop :=
  SStart M p ∧ p ≤ a ∧ (a = p ∨ ∃ q : M, a.val = q.val + 1 ∧ TokAt M .eA q) ∧
    ∀ q : M, p ≤ q → q ≤ a → ¬ TokAt M .eSl q

/-- `f` starts the field `j` of the atom starting at `a`. -/
def FStart (M : Ordered.Structure tokLang) (a : M) : ℕ → M → Prop
  | 0, f => f = a
  | j + 1, f => ∃ f' e : M, FStart M a j f' ∧ RunEnd M f' e ∧ TokAt M .eF e ∧ f.val = e.val + 1

/-- `f` starts an argument of an atom. -/
def ArgPos (M : Ordered.Structure tokLang) (f : M) : Prop :=
  ∃ p a e₁ e₂ : M, AStart M p a ∧ a ≤ e₁ ∧ e₁ < e₂ ∧ e₂ < f ∧ TokAt M .eF e₁ ∧ TokAt M .eF e₂ ∧
    (∃ q : M, f.val = q.val + 1 ∧ TokAt M .eF q) ∧ ¬ TokAt M .eA f ∧
    ∀ q : M, a ≤ q → q < f → ¬ TokAt M .eA q

/-- The run of bits at `p` is `L`. -/
def RunConst (M : Ordered.Structure tokLang) (p : M) (L : List Bool) : Prop :=
  ∃ e : M, RunEnd M p e ∧ e.val = p.val + L.length ∧
    ∀ d : Fin L.length, ∃ u : M, u.val = p.val + d ∧ TokAt M (.b L[d]) u

/-- `f` starts the element `t` of the tuple. -/
def ElemPos (M : Ordered.Structure tokLang) : ℕ → M → Prop
  | 0, f => ∃ s : M, TokAt M .eS s ∧ f.val = s.val + 1
  | t + 1, f => ∃ f' e : M, ElemPos M t f' ∧ RunEnd M f' e ∧ TokAt M .eE e ∧ f.val = e.val + 1

namespace FO

variable {α : Type}

theorem def_aStart (a b : α) : Def tokLang α fun M v => AStart M (v a) (v b) :=
  ((def_sStart a).and ((Def.le a b).and (((Def.eq b a).or
    ((def_succ none (some b)).and (def_tok .eA none)).ex).and
    ((Def.le (some a) none).imp ((Def.le none (some b)).imp (def_tok .eSl none).not)).all))).congr
    fun M v => Iff.rfl

theorem def_fStart (a b : α) (j : ℕ) : Def tokLang α fun M v => FStart M (v a) j (v b) := by
  induction j generalizing α a b with
  | zero => exact (Def.eq b a).congr fun M v => Iff.rfl
  | succ j ih =>
    have inner : Def tokLang (α ⊕ Fin 2) fun M v =>
        FStart M (v (.inl a)) j (v (.inr 0)) ∧ RunEnd M (v (.inr 0)) (v (.inr 1)) ∧
        TokAt M .eF (v (.inr 1)) ∧ (v (.inl b)).val = (v (.inr 1)).val + 1 :=
      (ih _ _).and ((def_runEnd _ _).and ((def_tok _ _).and (def_succ _ _)))
    refine inner.exs.congr fun M v => ?_
    simp only [FStart, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
    · rintro ⟨f', e, h⟩; exact ⟨![f', e], h⟩

theorem def_argPos (a : α) : Def tokLang α fun M v => ArgPos M (v a) := by
  have inner : Def tokLang (α ⊕ Fin 4) fun M v =>
      AStart M (v (.inr 0)) (v (.inr 1)) ∧ v (.inr 1) ≤ v (.inr 2) ∧ v (.inr 2) < v (.inr 3) ∧
      v (.inr 3) < v (.inl a) ∧ TokAt M .eF (v (.inr 2)) ∧ TokAt M .eF (v (.inr 3)) ∧
      (∃ q : M, (v (.inl a)).val = q.val + 1 ∧ TokAt M .eF q) ∧ ¬ TokAt M .eA (v (.inl a)) ∧
      ∀ q : M, v (.inr 1) ≤ q → q < v (.inl a) → ¬ TokAt M .eA q :=
    ((def_aStart _ _).and ((Def.le _ _).and ((Def.lt _ _).and ((Def.lt _ _).and ((def_tok _ _).and
      ((def_tok _ _).and (((def_succ none (some _)).and (def_tok _ none)).ex.and
      ((def_tok _ _).not.and ((Def.le (some _) none).imp ((Def.lt none (some _)).imp
      (def_tok _ none).not)).all)))))))).congr fun M v => Iff.rfl
  refine inner.exs.congr fun M v => ?_
  simp only [ArgPos, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, xs 2, xs 3, h⟩
  · rintro ⟨p, a', e₁, e₂, h⟩; exact ⟨![p, a', e₁, e₂], h⟩

theorem def_runConst (a : α) (L : List Bool) : Def tokLang α fun M v => RunConst M (v a) L := by
  refine (((def_runEnd (some a) none).and (def_addC (some a) none L.length)).and
    (Def.fin_and fun d => ((def_addC (some (some a)) none d).and
      (def_tok (.b L[d]) none)).ex)).ex.congr fun M v => ?_
  simp only [RunConst, Option.elim, and_assoc]

theorem def_elemPos (a : α) (t : ℕ) : Def tokLang α fun M v => ElemPos M t (v a) := by
  induction t generalizing α a with
  | zero => exact ((def_tok .eS none).and (def_succ none (some a))).ex.congr fun M v => Iff.rfl
  | succ t ih =>
    have inner : Def tokLang (α ⊕ Fin 2) fun M v =>
        ElemPos M t (v (.inr 0)) ∧ RunEnd M (v (.inr 0)) (v (.inr 1)) ∧
        TokAt M .eE (v (.inr 1)) ∧ (v (.inl a)).val = (v (.inr 1)).val + 1 :=
      (ih _).and ((def_runEnd _ _).and ((def_tok _ _).and (def_succ _ _)))
    refine inner.exs.congr fun M v => ?_
    simp only [ElemPos, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
    · rintro ⟨f', e, h⟩; exact ⟨![f', e], h⟩

end FO

/-! ### Layout of slices, atoms and fields -/

instance : Inhabited GroundAtom := ⟨⟨⟨0, 0⟩, []⟩⟩

/-- The atoms of the slice `t`, in the order of the encoding. -/
noncomputable def gsAt (i : Instance) (t : ℕ) : List GroundAtom :=
  sliceAtoms (i.db.slices.getD t ∅)

/-- The atom blocks of the slice `t`. -/
noncomputable def aBlocks (i : Instance) (t : ℕ) : List (List Tok) := (gsAt i t).map atomToks

/-- The position of the atom `u` of the slice `t`. -/
noncomputable def aStart (i : Instance) (t u : ℕ) : ℕ := sStart i t + bstart (aBlocks i t) u

/-- The atom `u` of the slice `t`. -/
noncomputable def atomAt (i : Instance) (t u : ℕ) : GroundAtom := (gsAt i t).getD u default

/-- The numbers of the fields of an atom. -/
def fieldNums (g : GroundAtom) : List ℕ := g.rel.name :: g.rel.arity :: g.args

theorem fieldsOf_eq (g : GroundAtom) : fieldsOf g = (fieldNums g).map numToks := rfl

/-- The position of the field `j` of the atom `u` of the slice `t`. -/
noncomputable def fStart (i : Instance) (t u j : ℕ) : ℕ :=
  aStart i t u + bstart (fieldsOf (atomAt i t u)) j

/-- The length of the body of the slice `t`. -/
noncomputable def sLen (i : Instance) (t : ℕ) : ℕ := ((sBlocks i).getD t []).length

/-- The length of the atom `u` of the slice `t`. -/
noncomputable def aLen (i : Instance) (t u : ℕ) : ℕ := (atomToks (atomAt i t u)).length

theorem sBlocks_getD (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) :
    (sBlocks i).getD t [] = sepJoin (aBlocks i t) Tok.eA := by
  simp [sBlocks, aBlocks, gsAt, sliceBody, List.getD_eq_getElem?_getD, ht]

theorem aBlocks_getD (i : Instance) {t u : ℕ} (hu : u < (gsAt i t).length) :
    (aBlocks i t).getD u [] = atomToks (atomAt i t u) := by
  simp [aBlocks, atomAt, List.getD_eq_getElem?_getD, hu]

theorem toks_slice (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) {x : ℕ}
    (hx : x < sLen i t) :
    (toks i)[sStart i t + x]? = ((sBlocks i).getD t [])[x]? := by
  unfold sLen at hx
  have hlt := bstart_length_le (sBlocks i) (t := t) (by rwa [length_sBlocks])
  rw [show sStart i t + x = posL i + 1 + (bstart (sBlocks i) t + x) by simp [sStart]; omega,
    toks_getElem_B, if_pos (by rw [partB_eq, length_sepJoin]; omega), partB_eq,
    getElem?_sepJoin_block' _ _ (by rwa [length_sBlocks]) hx]

theorem toks_atom (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) {y : ℕ} (hy : y < aLen i t u) :
    (toks i)[aStart i t u + y]? = (atomToks (atomAt i t u))[y]? := by
  unfold aLen at hy
  have hu' : u < (aBlocks i t).length := by simpa [aBlocks] using hu
  have hlt := bstart_length_le (aBlocks i t) hu'
  rw [aBlocks_getD i hu] at hlt
  rw [aStart, Nat.add_assoc, toks_slice i ht (by unfold sLen; rw [sBlocks_getD i ht, length_sepJoin]; omega),
    sBlocks_getD i ht, getElem?_sepJoin_block' _ _ hu' (by rwa [aBlocks_getD i hu]),
    aBlocks_getD i hu]

theorem toks_atom_end (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) :
    (toks i)[aStart i t u + aLen i t u]? = some Tok.eA := by
  unfold aLen
  have hu' : u < (aBlocks i t).length := by simpa [aBlocks] using hu
  have hlt := bstart_length_le (aBlocks i t) hu'
  rw [aBlocks_getD i hu] at hlt
  rw [aStart, Nat.add_assoc, toks_slice i ht (by unfold sLen; rw [sBlocks_getD i ht, length_sepJoin]; omega),
    sBlocks_getD i ht, ← aBlocks_getD i hu, getElem?_sepJoin_sep' _ _ hu']

theorem toks_slice_end (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) :
    (toks i)[sStart i t + sLen i t]? = some Tok.eSl := by
  unfold sLen
  have ht' : t < (sBlocks i).length := by rwa [length_sBlocks]
  rw [toks_eSl]
  exact ⟨t, ht', by rw [getD_eq_getElem' _ ht']⟩

theorem toks_field (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) {j : ℕ} (hj : j < (fieldNums (atomAt i t u)).length) {d : ℕ}
    (hd : d < ((fieldNums (atomAt i t u)).getD j 0).bits.length) :
    (toks i)[fStart i t u j + d]? =
      some (Tok.b (((fieldNums (atomAt i t u)).getD j 0).bits.getD d false)) := by
  have hj' : j < (fieldsOf (atomAt i t u)).length := by simpa [fieldsOf_eq] using hj
  have hF : (fieldsOf (atomAt i t u)).getD j [] = numToks ((fieldNums (atomAt i t u)).getD j 0) := by
    simp [fieldsOf_eq, List.getD_eq_getElem?_getD, hj]
  have hlt := bstart_length_le (fieldsOf (atomAt i t u)) hj'
  rw [hF] at hlt
  have hd' : d < (numToks ((fieldNums (atomAt i t u)).getD j 0)).length := by simpa [numToks] using hd
  rw [fStart, Nat.add_assoc, toks_atom i ht hu (by unfold aLen; rw [atomToks_eq, length_sepJoin]; omega),
    atomToks_eq, getElem?_sepJoin_block' _ _ hj' (by rwa [hF]), hF]
  have key : ∀ (l : List Bool) d, d < l.length → (l.map Tok.b)[d]? = some (Tok.b (l.getD d false)) :=
    fun l d h => by simp [List.getD_eq_getElem?_getD, h]
  exact key _ _ hd

theorem toks_field_end (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) {j : ℕ} (hj : j < (fieldNums (atomAt i t u)).length) :
    (toks i)[fStart i t u j + ((fieldNums (atomAt i t u)).getD j 0).bits.length]? =
      some Tok.eF := by
  have hj' : j < (fieldsOf (atomAt i t u)).length := by simpa [fieldsOf_eq] using hj
  have hF : (fieldsOf (atomAt i t u)).getD j [] = numToks ((fieldNums (atomAt i t u)).getD j 0) := by
    simp [fieldsOf_eq, List.getD_eq_getElem?_getD, hj]
  have hlt := bstart_length_le (fieldsOf (atomAt i t u)) hj'
  rw [hF] at hlt
  have hlen : (numToks ((fieldNums (atomAt i t u)).getD j 0)).length =
      ((fieldNums (atomAt i t u)).getD j 0).bits.length := by simp [numToks]
  rw [fStart, Nat.add_assoc, toks_atom i ht hu (by unfold aLen; rw [atomToks_eq, length_sepJoin]; omega),
    atomToks_eq, ← hlen, ← hF, getElem?_sepJoin_sep' _ _ hj']

theorem runAt_field (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) {j : ℕ} (hj : j < (fieldNums (atomAt i t u)).length) :
    runAt (toks i) (fStart i t u j) = ((fieldNums (atomAt i t u)).getD j 0).bits := by
  refine runAt_eq_of _ _ _ (fun d hd => ?_) (fun x => ?_)
  · rw [toks_field i ht hu hj hd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
  · rw [toks_field_end i ht hu hj]; simp

theorem atomToks_noEA (g : GroundAtom) : Tok.eA ∉ atomToks g := fun h => by
  rcases mem_atomToks h with h | ⟨x, h⟩ <;> cases h

theorem atomToks_noESl (g : GroundAtom) : Tok.eSl ∉ atomToks g := fun h => by
  rcases mem_atomToks h with h | ⟨x, h⟩ <;> cases h

theorem eA_notMem_aBlocks (i : Instance) (t : ℕ) : ∀ b ∈ aBlocks i t, Tok.eA ∉ b := by
  intro b hb
  simp only [aBlocks, List.mem_map] at hb
  obtain ⟨g, -, rfl⟩ := hb
  exact atomToks_noEA g

theorem eF_notMem_fields (g : GroundAtom) : ∀ b ∈ fieldsOf g, Tok.eF ∉ b := by
  intro b hb h
  simp only [fieldsOf_eq, List.mem_map] at hb
  obtain ⟨n, -, rfl⟩ := hb
  obtain ⟨x, hx⟩ := mem_numToks h; cases hx

theorem length_sBlocks_getD (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) :
    sLen i t = bstart (aBlocks i t) (aBlocks i t).length := by
  unfold sLen; rw [sBlocks_getD i ht, length_sepJoin]

theorem sliceBody_notESl (i : Instance) {t : ℕ} {x : ℕ} {y : Tok}
    (h : ((sBlocks i).getD t [])[x]? = some y) : y ≠ Tok.eSl := by
  intro hy; subst hy
  have hm := List.mem_of_getElem? h
  have : (sBlocks i).getD t [] ∈ sBlocks i ∨ (sBlocks i).getD t [] = [] := by
    rcases Nat.lt_or_ge t (sBlocks i).length with h' | h'
    · left; rw [getD_eq_getElem' _ h']; exact List.getElem_mem h'
    · right; simp [List.getD_eq_getElem?_getD, h']
  rcases this with h' | h'
  · exact eSl_notMem i _ h' hm
  · rw [h'] at hm; simp at hm

theorem sStart_succ (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) :
    sStart i (t + 1) = sStart i t + sLen i t + 1 := by
  unfold sStart sLen; rw [bstart_succ' _ (by rwa [length_sBlocks])]; omega

theorem aStart_succ (i : Instance) {t u : ℕ} (hu : u < (gsAt i t).length) :
    aStart i t (u + 1) = aStart i t u + aLen i t u + 1 := by
  have hu' : u < (aBlocks i t).length := by simpa [aBlocks] using hu
  unfold aStart aLen; rw [bstart_succ' _ hu', aBlocks_getD i hu]; omega

theorem aStart_zero (i : Instance) (t : ℕ) : aStart i t 0 = sStart i t := by
  simp [aStart]

theorem aStart_lt_end (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) : aStart i t u + aLen i t u < sStart i t + sLen i t := by
  have hu' : u < (aBlocks i t).length := by simpa [aBlocks] using hu
  have := bstart_length_le (aBlocks i t) hu'
  rw [aBlocks_getD i hu] at this
  rw [length_sBlocks_getD i ht]
  unfold aStart aLen; omega

theorem sStart_le_aStart (i : Instance) (t u : ℕ) : sStart i t ≤ aStart i t u := by
  unfold aStart; omega

theorem toks_before_sStart (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) :
    1 ≤ sStart i t ∧ ((toks i)[sStart i t - 1]? = some Tok.eL ∨
      (toks i)[sStart i t - 1]? = some Tok.eSl) := by
  cases t with
  | zero => exact ⟨by unfold sStart; omega, .inl (by rw [toks_eL]; unfold sStart; simp)⟩
  | succ t =>
    have ht' : t < (sBlocks i).length := by rw [length_sBlocks]; omega
    have e := sStart_succ i (t := t) (by omega)
    refine ⟨by omega, .inr ?_⟩
    rw [toks_eSl]
    have : sLen i t = (sBlocks i)[t].length := by unfold sLen; rw [getD_eq_getElem' _ ht']
    exact ⟨t, ht', by omega⟩

variable {M : Ordered.Structure tokLang} {i : Instance}

theorem aStart_iff (hM : RepW M (toks i)) (p a : M) : AStart M p a ↔
    ∃ t < i.db.slices.length, p.val = sStart i t ∧
      ∃ u < (gsAt i t).length, a.val = aStart i t u := by
  constructor
  · rintro ⟨hp, hpa, ha, hno⟩
    obtain ⟨t, ht, hpt⟩ := (sStart_iff hM p).1 hp
    refine ⟨t, ht, hpt, ?_⟩
    rw [Fin.le_def] at hpa
    have hL := length_sBlocks_getD i ht
    have hend := toks_slice_end i ht
    have hS := posS_lt_size hM
    have hsl := sStart_le_posS (i := i) (t := t + 1) (by omega)
    have e1 := sStart_succ i ht
    have hendlt : sStart i t + sLen i t < M.size := by omega
    have hax : a.val < sStart i t + sLen i t := by
      by_contra hc
      exact hno ⟨_, hendlt⟩ (by rw [Fin.le_def]; simp; omega) (by rw [Fin.le_def]; simp; omega)
        (by rw [hM.2]; exact hend)
    have hlen : (aBlocks i t).length = (gsAt i t).length := by simp [aBlocks]
    rcases ha with rfl | ⟨q, hq, hqA⟩
    · refine ⟨0, ?_, by rw [aStart_zero, hpt]⟩
      by_contra h0
      have : (aBlocks i t).length = 0 := by omega
      rw [this] at hL; simp at hL; omega
    · rw [hM.2] at hqA
      have hqp : p.val ≤ q.val := by
        by_contra hc
        have hq' : q.val = sStart i t - 1 := by omega
        rcases (toks_before_sStart i ht).2 with h | h <;> rw [← hq', hqA] at h <;> cases h
      have hx : q.val - p.val < sLen i t := by omega
      have := toks_slice i ht hx
      rw [show sStart i t + (q.val - p.val) = q.val by omega, hqA, sBlocks_getD i ht] at this
      obtain ⟨u, hu, hqu⟩ := (sep_iff' _ _ (eA_notMem_aBlocks i t) _).1 this.symm
      have hu2 : u < (gsAt i t).length := by omega
      have e2 := aStart_succ i hu2
      rw [aBlocks_getD i hu2] at hqu
      have e3 : aStart i t u = sStart i t + bstart (aBlocks i t) u := rfl
      have e5 : aLen i t u = (atomToks (atomAt i t u)).length := rfl
      refine ⟨u + 1, ?_, by omega⟩
      by_contra hc
      have h6 : u + 1 = (gsAt i t).length := by omega
      have e4 := bstart_succ' (aBlocks i t) hu
      rw [aBlocks_getD i hu2] at e4
      rw [hlen, ← h6] at hL
      omega
  · rintro ⟨t, ht, hpt, u, hu, hau⟩
    have hend := aStart_lt_end i ht hu
    have hle := sStart_le_aStart i t u
    refine ⟨(sStart_iff hM p).2 ⟨t, ht, hpt⟩, by rw [Fin.le_def]; omega, ?_, ?_⟩
    · cases u with
      | zero => left; exact Fin.ext (by rw [hau, hpt, aStart_zero])
      | succ u =>
        right
        have hu'' : u < (gsAt i t).length := by omega
        have e := aStart_succ i hu''
        have hend' := aStart_lt_end i ht hu''
        refine ⟨⟨a.val - 1, by omega⟩, by simp; omega, ?_⟩
        rw [hM.2]
        have h7 : a.val - 1 = aStart i t u + aLen i t u := by omega
        simp only [h7]
        exact toks_atom_end i ht hu''
    · intro q hq1 hq2 hq
      rw [Fin.le_def] at hq1 hq2
      rw [hM.2] at hq
      have hx : q.val - sStart i t < sLen i t := by omega
      have := toks_slice i ht hx
      rw [show sStart i t + (q.val - sStart i t) = q.val by omega, hq] at this
      exact sliceBody_notESl i this.symm rfl

theorem length_fieldsOf (g : GroundAtom) : (fieldsOf g).length = (fieldNums g).length := by
  simp [fieldsOf_eq]

theorem fStart_succ (i : Instance) (t u : ℕ) {j : ℕ} (hj : j < (fieldNums (atomAt i t u)).length) :
    fStart i t u (j + 1) =
      fStart i t u j + ((fieldNums (atomAt i t u)).getD j 0).bits.length + 1 := by
  have hj' : j < (fieldsOf (atomAt i t u)).length := by rwa [length_fieldsOf]
  have hF : (fieldsOf (atomAt i t u)).getD j [] = numToks ((fieldNums (atomAt i t u)).getD j 0) := by
    simp [fieldsOf_eq, List.getD_eq_getElem?_getD, hj]
  unfold fStart; rw [bstart_succ' _ hj', hF]; simp [numToks]; omega

theorem fStart_zero (i : Instance) (t u : ℕ) : fStart i t u 0 = aStart i t u := by
  simp [fStart]

theorem fStart_le_end (i : Instance) (t u : ℕ) {j : ℕ}
    (hj : j ≤ (fieldNums (atomAt i t u)).length) : fStart i t u j ≤ aStart i t u + aLen i t u := by
  have h1 := bstart_mono (fieldsOf (atomAt i t u)) (show j ≤ (fieldsOf (atomAt i t u)).length by
    rwa [length_fieldsOf])
  have h2 : aLen i t u = bstart (fieldsOf (atomAt i t u)) (fieldsOf (atomAt i t u)).length := by
    unfold aLen; rw [atomToks_eq, length_sepJoin]
  unfold fStart; omega

theorem fStart_end (i : Instance) (t u : ℕ) :
    fStart i t u (fieldNums (atomAt i t u)).length = aStart i t u + aLen i t u := by
  have h2 : aLen i t u = bstart (fieldsOf (atomAt i t u)) (fieldsOf (atomAt i t u)).length := by
    unfold aLen; rw [atomToks_eq, length_sepJoin]
  unfold fStart; rw [h2, length_fieldsOf]

theorem lt_size_of_toks (hM : RepW M (toks i)) {q : ℕ} (hq : q < (toks i).length) : q < M.size :=
  lt_trans hq hM.1

theorem sStart_add_sLen_lt (i : Instance) {t : ℕ} (ht : t < i.db.slices.length) :
    sStart i t + sLen i t < (toks i).length := by
  have := sStart_le_posS (i := i) (t := t + 1) (by omega)
  have := sStart_succ i ht
  have := length_toks i
  simp only [posT] at this
  omega

theorem fStart_iff (hM : RepW M (toks i)) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) (a : M) (ha : a.val = aStart i t u) :
    ∀ j ≤ (fieldNums (atomAt i t u)).length, ∀ f : M, FStart M a j f ↔ f.val = fStart i t u j := by
  intro j hj
  have hend := aStart_lt_end i ht hu
  have hlt := sStart_add_sLen_lt i ht
  induction j with
  | zero => intro f; simp only [FStart, fStart_zero, ← ha]; exact Fin.ext_iff
  | succ j ih =>
    intro f
    have hj' : j < (fieldNums (atomAt i t u)).length := by omega
    have e := fStart_succ i t u hj'
    have hle := fStart_le_end i t u (j := j + 1) hj
    simp only [FStart]
    constructor
    · rintro ⟨f', e', hf', hre, -, hfe⟩
      rw [ih (by omega) f'] at hf'
      rw [runEnd_iff hM, hf', runAt_field i ht hu hj'] at hre
      omega
    · intro hf
      refine ⟨⟨fStart i t u j, by have := lt_size_of_toks hM hlt; omega⟩,
        ⟨fStart i t u j + ((fieldNums (atomAt i t u)).getD j 0).bits.length,
          by have := lt_size_of_toks hM hlt; omega⟩,
        (ih (by omega) _).2 rfl, (runEnd_iff hM _ _).2 (by simp [runAt_field i ht hu hj']),
        by rw [hM.2]; exact toks_field_end i ht hu hj', by simp only; omega⟩

theorem runConst_iff {w : List Tok} (hM : RepW M w) (p : M) (L : List Bool) :
    RunConst M p L ↔ runAt w p.val = L := by
  constructor
  · rintro ⟨e, hre, he, hd⟩
    rw [runEnd_iff hM] at hre
    have hlen : (runAt w p.val).length = L.length := by omega
    refine List.ext_getElem hlen fun d h1 h2 => ?_
    obtain ⟨u, hu, hut⟩ := hd ⟨d, h2⟩
    rw [hM.2, hu, runAt_getElem w p.val h1] at hut
    simpa using hut
  · intro h
    have hp := runAt_le_size hM p
    refine ⟨⟨p.val + L.length, by rw [← h]; exact hp⟩, (runEnd_iff hM _ _).2 (by simp [h]), rfl,
      fun d => ⟨⟨p.val + d, by have := d.isLt; rw [h] at hp; omega⟩, rfl, ?_⟩⟩
    rw [hM.2]
    have hd : d.val < (runAt w p.val).length := by rw [h]; exact d.isLt
    rw [runAt_getElem w p.val hd]
    simp [h]

theorem toks_atom_ne_eA (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) {q : ℕ} (hq1 : aStart i t u ≤ q) (hq2 : q < aStart i t u + aLen i t u) :
    (toks i)[q]? ≠ some Tok.eA := by
  intro h
  have := toks_atom i ht hu (y := q - aStart i t u) (by omega)
  rw [show aStart i t u + (q - aStart i t u) = q by omega, h] at this
  exact atomToks_noEA _ (List.mem_of_getElem? this.symm)

theorem fStart_lt_iff (i : Instance) (t u : ℕ) {j k : ℕ}
    (hj : j ≤ (fieldNums (atomAt i t u)).length) (hk : k ≤ (fieldNums (atomAt i t u)).length) :
    fStart i t u j < fStart i t u k ↔ j < k := by
  unfold fStart
  have := bstart_lt_iff (fieldsOf (atomAt i t u)) (t := j) (u := k) (by rwa [length_fieldsOf])
    (by rwa [length_fieldsOf])
  omega

/-- An `eF` inside the atom `u` of the slice `t` ends one of its fields. -/
theorem eF_in_atom (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) {q : ℕ} (hq1 : aStart i t u ≤ q)
    (hq2 : q < aStart i t u + aLen i t u) (h : (toks i)[q]? = some Tok.eF) :
    ∃ j < (fieldNums (atomAt i t u)).length, q + 1 = fStart i t u (j + 1) := by
  have := toks_atom i ht hu (y := q - aStart i t u) (by omega)
  rw [show aStart i t u + (q - aStart i t u) = q by omega, h, atomToks_eq] at this
  obtain ⟨j, hj, hqj⟩ := (sep_iff' _ _ (eF_notMem_fields _) _).1 this.symm
  have hj' : j < (fieldNums (atomAt i t u)).length := by rwa [length_fieldsOf] at hj
  have e := bstart_succ' (fieldsOf (atomAt i t u)) hj
  refine ⟨j, hj', ?_⟩
  unfold fStart; omega

theorem argPos_iff (hM : RepW M (toks i)) (f : M) : ArgPos M f ↔
    ∃ t < i.db.slices.length, ∃ u < (gsAt i t).length,
      ∃ j < (atomAt i t u).args.length, f.val = fStart i t u (j + 2) := by
  have hFlen : ∀ t u, (fieldNums (atomAt i t u)).length = (atomAt i t u).args.length + 2 := by
    intro t u; simp [fieldNums]
  constructor
  · rintro ⟨p, a, e₁, e₂, ha, hae, he12, he2f, hF1, hF2, ⟨q, hq, hqF⟩, hnA, hno⟩
    obtain ⟨t, ht, -, u, hu, hau⟩ := (aStart_iff hM p a).1 ha
    rw [Fin.le_def] at hae; rw [Fin.lt_def] at he12 he2f
    rw [hM.2] at hF1 hF2 hqF hnA
    have hlt := sStart_add_sLen_lt i ht
    have hend := aStart_lt_end i ht hu
    have hfA : f.val < aStart i t u + aLen i t u := by
      by_contra hc
      rcases Nat.lt_or_ge (aStart i t u + aLen i t u) f.val with h | h
      · exact hno ⟨aStart i t u + aLen i t u, lt_size_of_toks hM (by omega)⟩
          (by rw [Fin.le_def]; simp; omega)
          (by rw [Fin.lt_def]; simp; omega) (by rw [hM.2]; exact toks_atom_end i ht hu)
      · have : f.val = aStart i t u + aLen i t u := by omega
        rw [this] at hnA; exact hnA (toks_atom_end i ht hu)
    obtain ⟨j, hj, hqj⟩ := eF_in_atom i ht hu (q := q.val) (by omega) (by omega) hqF
    obtain ⟨j₁, hj₁, h1⟩ := eF_in_atom i ht hu (q := e₁.val) (by omega) (by omega) hF1
    obtain ⟨j₂, hj₂, h2⟩ := eF_in_atom i ht hu (q := e₂.val) (by omega) (by omega) hF2
    have hj12 : j₁ < j₂ := by
      have := (fStart_lt_iff i t u (j := j₁ + 1) (k := j₂ + 1) (by omega) (by omega)).1
        (by omega)
      omega
    have hj2 : j₂ ≤ j := by
      by_contra hc
      have := (fStart_lt_iff i t u (j := j + 1) (k := j₂ + 1) (by omega) (by omega)).2
        (by omega)
      omega
    have hjF : j + 1 < (fieldNums (atomAt i t u)).length := by
      have := fStart_end i t u
      exact (fStart_lt_iff i t u (j := j + 1) (k := (fieldNums (atomAt i t u)).length)
        (by omega) le_rfl).1 (by omega)
    exact ⟨t, ht, u, hu, j - 1, by rw [hFlen] at hjF; omega, by
      rw [show j - 1 + 2 = j + 1 by omega]; omega⟩
  · rintro ⟨t, ht, u, hu, j, hj, hf⟩
    have hlt := sStart_add_sLen_lt i ht
    have hend := aStart_lt_end i ht hu
    have hF := hFlen t u
    have hfe := fStart_le_end i t u (j := (fieldNums (atomAt i t u)).length) le_rfl
    have hfend := fStart_end i t u
    have hj2 : fStart i t u (j + 2) < aStart i t u + aLen i t u := by
      rw [← hfend]; exact (fStart_lt_iff i t u (by omega) le_rfl).2 (by omega)
    have e0 := fStart_succ i t u (j := 0) (by omega)
    have e1 := fStart_succ i t u (j := 1) (by omega)
    have e2 : fStart i t u (j + 2) = fStart i t u (j + 1) +
        ((fieldNums (atomAt i t u)).getD (j + 1) 0).bits.length + 1 :=
      fStart_succ i t u (j := j + 1) (by omega)
    have h01 := (fStart_lt_iff i t u (j := 2) (k := j + 2) (by omega) (by omega))
    have h2le : fStart i t u 2 ≤ aStart i t u + aLen i t u := fStart_le_end i t u (by omega)
    rw [fStart_zero] at e0
    simp only [Nat.zero_add, Nat.reduceAdd] at e0 e1
    have ez := fStart_zero i t u
    have hsz := lt_size_of_toks hM (show aStart i t u + aLen i t u < (toks i).length by omega)
    refine ⟨⟨sStart i t, by have := sStart_le_aStart i t u; omega⟩,
      ⟨aStart i t u, by omega⟩,
      ⟨fStart i t u 0 + ((fieldNums (atomAt i t u)).getD 0 0).bits.length, by
        rw [fStart_zero]; omega⟩,
      ⟨fStart i t u 1 + ((fieldNums (atomAt i t u)).getD 1 0).bits.length, by omega⟩,
      (aStart_iff hM _ _).2 ⟨t, ht, rfl, u, hu, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.le_def]; simp [fStart_zero]
    · rw [Fin.lt_def]; simp only; omega
    · rw [Fin.lt_def]; simp only
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp only [Nat.zero_add, Nat.reduceAdd] at *; omega
      · have := h01.2 (by omega); omega
    · rw [hM.2]; exact toks_field_end i ht hu (by omega)
    · rw [hM.2]; exact toks_field_end i ht hu (by omega)
    · refine ⟨⟨fStart i t u (j + 1) + ((fieldNums (atomAt i t u)).getD (j + 1) 0).bits.length,
        by omega⟩, by simp only; omega, ?_⟩
      rw [hM.2]; exact toks_field_end i ht hu (by omega)
    · rw [hM.2, hf]
      have h3 := (fStart_lt_iff i t u (j := 0) (k := j + 2) (by omega) (by omega)).2 (by omega)
      rw [fStart_zero] at h3
      exact toks_atom_ne_eA i ht hu h3.le hj2
    · intro q hq1 hq2
      rw [Fin.le_def] at hq1; rw [Fin.lt_def] at hq2
      rw [hM.2]
      exact toks_atom_ne_eA i ht hu hq1 (by omega)

end Proof
