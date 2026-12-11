import Proof.FOEdges

/-!
# The FO(TC) sentence defining the yes-instances
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

open scoped Classical in
/-- The EDB relations of a program. -/
noncomputable def edbList (π : Program) : List RelSym :=
  (π.flatMap fun r => r.body.map (·.atom.rel)).filter fun R => ¬ IsIDB π R

theorem mem_edbList {π : Program} {R : RelSym} : R ∈ edbList π ↔ IsEDB π R := by
  classical
  simp only [edbList, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq, IsEDB]

/-- The atom starting at `a` is over `R`, with the right number of arguments. -/
def AtomIsR (M : Ordered.Structure tokLang) (a : M) (R : RelSym) : Prop :=
  RunConst M a R.name.bits ∧ (∃ f : M, FStart M a 1 f ∧ RunConst M f R.arity.bits) ∧
    ∃ f : M, FStart M a (R.arity + 2) f ∧ TokAt M .eA f

section Sentence

variable (π : Program) (G : RelSym) (A kT : ℕ)

/-- At least two slices. -/
def V1 (M : Ordered.Structure tokLang) : Prop := ∃ p o : M, SliceIdx M p o ∧ o.val = 1

/-- All atoms are over EDB relations, with the right arities. -/
def V2 (M : Ordered.Structure tokLang) : Prop :=
  ∀ p a : M, AStart M p a → ∃ R ∈ edbList π, AtomIsR M a R

/-- The tuple has the arity of the goal. -/
def V3 (M : Ordered.Structure tokLang) : Prop := ∃ f : M, ElemPos M G.arity f ∧ TokAt M .eT f

/-- The objects of the tuple are objects of the database. -/
def V4 (M : Ordered.Structure tokLang) : Prop :=
  ∀ t < G.arity, ∀ f : M, ElemPos M t f → ∃ g : M, ArgPos M g ∧ SameRun M f g

/-- The start tuple: `G(d̄)` at the time of the slice `o`. -/
def StartF (M : Ordered.Structure tokLang) (o : M) (x : Fin (wid A kT) → M) : Prop :=
  (x (iLab A kT)).val = code π (.node G) ∧ (∀ t < G.arity, ElemPos M t (x (iObj A kT t))) ∧
    TData M (timT A kT x) o

/-- The main condition. -/
def MainF (M : Ordered.Structure tokLang) : Prop :=
  ∃ o : M, InTemAt M o ∧ ∃ x y : Fin (wid A kT) → M, StartF π G A kT M o x ∧
    Relation.ReflTransGen (EdgeF π A kT M) x y ∧ BaseF π A kT M y

/-- The sentence. -/
def PhiF (M : Ordered.Structure tokLang) : Prop :=
  V1 M ∧ V2 π M ∧ V3 G M ∧ V4 G M ∧ MainF π G A kT M

end Sentence

namespace FO

variable {α : Type} (π : Program) (G : RelSym) (A kT : ℕ)

theorem def_atomIsR (a : α) (R : RelSym) : Def tokLang α fun M v => AtomIsR M (v a) R :=
  ((def_runConst a R.name.bits).and ((((def_fStart (some a) none 1).and
    (def_runConst none R.arity.bits)).ex).and
    (((def_fStart (some a) none (R.arity + 2)).and (def_tok .eA none)).ex))).congr
    fun M v => Iff.rfl

theorem def_V1 : Def tokLang α fun M _ => V1 M := by
  have inner : Def tokLang (α ⊕ Fin 2) fun M v => SliceIdx M (v (.inr 0)) (v (.inr 1)) ∧
      (v (.inr 1)).val = 1 := (def_sliceIdx _ _).and (Def.isOne _)
  refine inner.exs.congr fun M v => ?_
  simp only [V1, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
  · rintro ⟨p, o, h⟩; exact ⟨![p, o], h⟩

theorem def_V2 : Def tokLang α fun M _ => V2 π M := by
  have inner : Def tokLang (α ⊕ Fin 2) fun M v => AStart M (v (.inr 0)) (v (.inr 1)) →
      ∃ R ∈ edbList π, AtomIsR M (v (.inr 1)) R :=
    (def_aStart _ _).imp (Def.list_or _ fun R _ => def_atomIsR _ R)
  refine inner.alls.congr fun M v => ?_
  simp only [V2, Sum.elim_inr]
  constructor
  · intro h p a; exact h ![p, a]
  · intro h xs; exact h (xs 0) (xs 1)

theorem def_V3 : Def tokLang α fun M _ => V3 G M :=
  ((def_elemPos none G.arity).and (def_tok .eT none)).ex.congr fun M v => Iff.rfl

theorem def_V4 : Def tokLang α fun M _ => V4 G M :=
  (def_forall_lt G.arity fun t _ => ((def_elemPos none t).imp
    ((def_argPos none).and (def_sameRun (some none) none)).ex).all).congr fun M v => Iff.rfl

theorem def_startF (o : α) (X : Fin (wid A kT) → α) :
    Def tokLang α fun M v => StartF π G A kT M (v o) (v ∘ X) :=
  ((def_isConst (X (iLab A kT)) (code π (.node G))).and
    ((def_forall_lt G.arity fun t _ => def_elemPos (X (iObj A kT t)) t).and
    (def_tData (X ∘ iTim A kT) o))).congr fun M v => Iff.rfl

theorem pair_left {β : Type} {n : ℕ} (xs ys : Fin n → β) (i : Fin n) :
    TC.pair xs ys (Fin.cast (Nat.two_mul n).symm (Fin.castAdd n i)) = xs i := by
  simp [TC.pair]

theorem pair_right {β : Type} {n : ℕ} (xs ys : Fin n → β) (i : Fin n) :
    TC.pair xs ys (Fin.cast (Nat.two_mul n).symm (Fin.natAdd n i)) = ys i := by
  simp only [TC.pair, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]

theorem def_reach {β : Type} (s t : Fin (wid A kT) → β) :
    Def tokLang β fun M v => Relation.ReflTransGen (EdgeF π A kT M) (v ∘ s) (v ∘ t) := by
  have hb := def_edgeF (α := β ⊕ Fin (2 * wid A kT)) π A kT
    (fun i => .inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ i)))
    (fun i => .inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ i)))
  refine (Def.tc hb s t).congr fun M v => ?_
  have e : (fun xs ys : Fin (wid A kT) → M => EdgeF π A kT M
      (Sum.elim v (TC.pair xs ys) ∘ fun i => .inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ i)))
      (Sum.elim v (TC.pair xs ys) ∘ fun i => .inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ i)))) =
      EdgeF π A kT M := by
    funext xs ys
    have h1 : (Sum.elim v (TC.pair xs ys) ∘ fun i =>
        (.inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ i)) : β ⊕ Fin (2 * wid A kT))) = xs := by
      funext i; simp only [Function.comp_apply, Sum.elim_inr]; exact pair_left xs ys i
    have h2 : (Sum.elim v (TC.pair xs ys) ∘ fun i =>
        (.inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ i)) : β ⊕ Fin (2 * wid A kT))) = ys := by
      funext i; simp only [Function.comp_apply, Sum.elim_inr]; exact pair_right xs ys i
    rw [h1, h2]
  rw [e]

theorem def_mainF : Def tokLang α fun M _ => MainF π G A kT M := by
  -- variables: `o`, then `x`, then `y`
  have inner : Def tokLang ((Option α ⊕ Fin (wid A kT)) ⊕ Fin (wid A kT)) fun M v =>
      StartF π G A kT M (v (.inl (.inl none))) (v ∘ Sum.inl ∘ Sum.inr) ∧
      Relation.ReflTransGen (EdgeF π A kT M) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr) ∧
      BaseF π A kT M (v ∘ Sum.inr) :=
    (def_startF π G A kT _ _).and ((def_reach π A kT _ _).and (def_baseF π A kT _))
  have h2 : Def tokLang (Option α) fun M v => InTemAt M (v none) ∧
      ∃ x y : Fin (wid A kT) → M, StartF π G A kT M (v none) x ∧
        Relation.ReflTransGen (EdgeF π A kT M) x y ∧ BaseF π A kT M y :=
    (def_inTemAt none).and (inner.exs.exs.congr fun M v => Iff.rfl)
  exact h2.ex.congr fun M v => Iff.rfl

theorem def_phiF : Def tokLang α fun M _ => PhiF π G A kT M :=
  (def_V1.and ((def_V2 π).and ((def_V3 G).and ((def_V4 G).and (def_mainF π G A kT))))).congr
    fun M v => Iff.rfl

end FO

/-! ### The validity conditions -/

variable {M : Ordered.Structure tokLang} {i : Instance}

theorem slices_lt_size (hM : RepW M (toks i)) : i.db.slices.length < M.size := by
  have := slices_le_partB i; have := posS_lt_size hM; simp [posS] at *; omega

theorem v1_iff (hM : RepW M (toks i)) : V1 M ↔ 2 ≤ i.db.slices.length := by
  constructor
  · rintro ⟨p, o, h, ho⟩
    have := ((sliceIdx_iff hM p o).1 h).1; omega
  · intro h
    have hsz := slices_lt_size hM
    have := sStart_le_posS (i := i) (t := 1) (by omega)
    have := posS_lt_size hM
    exact ⟨⟨sStart i 1, by omega⟩, ⟨1, by omega⟩, (sliceIdx_iff hM _ _).2 ⟨by simp; omega, rfl⟩,
      rfl⟩

theorem atomIsR_iff (hM : RepW M (toks i)) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) (a : M) (ha : a.val = aStart i t u) (R : RelSym) :
    AtomIsR M a R ↔ (atomAt i t u).rel = R ∧ (atomAt i t u).args.length = R.arity := by
  have hFlen : (fieldNums (atomAt i t u)).length = (atomAt i t u).args.length + 2 := by
    simp [fieldNums]
  have hle : ∀ j ≤ (fieldNums (atomAt i t u)).length, fStart i t u j < M.size := by
    intro j hj
    have := fStart_le_end i t u hj
    have := aStart_lt_end i ht hu
    have := sStart_add_sLen_lt i ht
    have := hM.1
    omega
  constructor
  · rintro ⟨h1, ⟨f₁, hf₁, h2⟩, ⟨f, hf, hfA⟩⟩
    have hb := fStart_bound hM ht hu a ha _ f hf
    rw [fStart_iff hM ht hu a ha _ hb] at hf
    rw [hM.2, hf] at hfA
    have hlen : R.arity = (atomAt i t u).args.length := by
      by_contra hc
      exact tok_fStart_ne_eA ht hu (by omega) hfA
    rw [runConst_iff hM, ha, ← fStart_zero, runAt_field i ht hu (by simp [fieldNums])] at h1
    rw [fStart_iff hM ht hu a ha 1 (by simp [fieldNums])] at hf₁
    rw [runConst_iff hM, hf₁, runAt_field i ht hu (by simp [fieldNums])] at h2
    simp only [fieldNums, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
    refine ⟨?_, hlen.symm⟩
    have e1 := bits_inj h1
    have e2 := bits_inj h2
    rcases hr : (atomAt i t u).rel with ⟨n, ar⟩
    rw [hr] at e1 e2
    cases R; simp_all
  · rintro ⟨hR, hlen⟩
    subst hR
    refine ⟨?_, ⟨⟨fStart i t u 1, hle 1 (by omega)⟩,
      (fStart_iff hM ht hu a ha 1 (by omega) _).2 rfl, ?_⟩,
      ⟨⟨fStart i t u ((atomAt i t u).rel.arity + 2), hle _ (by omega)⟩,
        (fStart_iff hM ht hu a ha _ (by omega) _).2 rfl, ?_⟩⟩
    · rw [runConst_iff hM, ha, ← fStart_zero, runAt_field i ht hu (by omega)]
      simp [fieldNums]
    · rw [runConst_iff hM, runAt_field i ht hu (by omega)]
      simp [fieldNums]
    · rw [hM.2]
      show (toks i)[fStart i t u ((atomAt i t u).rel.arity + 2)]? = some Tok.eA
      rw [← hlen, ← hFlen, fStart_end, toks_atom_end i ht hu]

theorem mem_slice_iff (i : Instance) {S : Finset GroundAtom} (hS : S ∈ i.db.slices)
    {g : GroundAtom} (hg : g ∈ S) :
    ∃ t < i.db.slices.length, ∃ u < (gsAt i t).length, atomAt i t u = g := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hS
  have hg' : g ∈ gsAt i t := by
    rw [gsAt, mem_sliceAtoms]; simpa [List.getD_eq_getElem?_getD, ht] using hg
  obtain ⟨u, hu, hgu⟩ := List.getElem_of_mem hg'
  exact ⟨t, ht, u, hu, by simp [atomAt, List.getD_eq_getElem?_getD, hu, hgu]⟩

theorem atomAt_mem (i : Instance) {t u : ℕ} (ht : t < i.db.slices.length)
    (hu : u < (gsAt i t).length) : atomAt i t u ∈ i.db.slices[t] := by
  have : atomAt i t u ∈ gsAt i t := by
    simp only [atomAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    exact List.getElem_mem hu
  rw [gsAt, mem_sliceAtoms] at this
  simpa [List.getD_eq_getElem?_getD, ht] using this

theorem v2_iff (π : Program) (hM : RepW M (toks i)) : V2 π M ↔
    ∀ S ∈ i.db.slices, ∀ g ∈ S, IsEDB π g.rel ∧ g.args.length = g.rel.arity := by
  constructor
  · intro h S hS g hg
    obtain ⟨t, ht, u, hu, rfl⟩ := mem_slice_iff i hS hg
    have hlt := sStart_add_sLen_lt i ht
    have hend := aStart_lt_end i ht hu
    have hsz := hM.1
    have hle := sStart_le_aStart i t u
    obtain ⟨R, hR, hAR⟩ := h ⟨sStart i t, by omega⟩ ⟨aStart i t u, by omega⟩
      ((aStart_iff hM _ _).2 ⟨t, ht, rfl, u, hu, rfl⟩)
    obtain ⟨e1, e2⟩ := (atomIsR_iff hM ht hu _ rfl R).1 hAR
    rw [e1]
    exact ⟨mem_edbList.1 hR, e2⟩
  · intro h p a ha
    obtain ⟨t, ht, -, u, hu, hau⟩ := (aStart_iff hM p a).1 ha
    have := h _ (List.getElem_mem ht) _ (atomAt_mem i ht hu)
    exact ⟨_, mem_edbList.2 this.1, (atomIsR_iff hM ht hu a hau _).2 ⟨rfl, this.2⟩⟩

theorem eStart_inj (i : Instance) {t u : ℕ} (ht : t ≤ i.tuple.length) (hu : u ≤ i.tuple.length)
    (h : eStart i t = eStart i u) : t = u :=
  bstart_inj (eBlocks i) (by simpa [eBlocks] using ht) (by simpa [eBlocks] using hu)
    (by unfold eStart at h; omega)

theorem v3_iff (G : RelSym) (hM : RepW M (toks i)) : V3 G M ↔ i.tuple.length = G.arity := by
  have hT := posT_lt_size hM
  constructor
  · rintro ⟨f, hf, hT'⟩
    obtain ⟨hle, hf⟩ := (elemPos_iff hM _ f).1 hf
    rw [hM.2, toks_eT, ← eStart_tuple] at hT'
    exact (eStart_inj i hle le_rfl (hf.symm.trans hT')).symm
  · intro h
    refine ⟨⟨posT i, hT⟩, (elemPos_iff hM _ _).2 ⟨by omega, by rw [← h, eStart_tuple]⟩,
      by rw [hM.2]; exact toks_eT_at i⟩

theorem v4_iff (G : RelSym) (hM : RepW M (toks i)) (h3 : i.tuple.length = G.arity) :
    V4 G M ↔ ∀ d ∈ i.tuple, i.db.InDomain d := by
  constructor
  · intro h d hd
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
    have := eStart_le_posT i (t := t) ht.le
    have hT := posT_lt_size hM
    obtain ⟨g, hg, hs⟩ := h t (by omega) ⟨eStart i t, by omega⟩
      ((elemPos_iff hM _ _).2 ⟨ht.le, rfl⟩)
    obtain ⟨d', hd', hrun⟩ := argPos_val hM hg
    rw [sameRun_iff hM, runAt_elem i ht, hrun] at hs
    have : i.tuple.getD t 0 = d' := bits_inj hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at this
    simpa [← this] using hd'
  · intro h t ht f hf
    obtain ⟨hle, hf⟩ := (elemPos_iff hM _ f).1 hf
    have ht' : t < i.tuple.length := by omega
    obtain ⟨g, hg, hrun⟩ := exists_argPos hM (h _ (List.getElem_mem ht'))
    refine ⟨g, hg, ?_⟩
    rw [sameRun_iff hM, hf, runAt_elem i ht', hrun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht']
    rfl

/-! ### The main condition -/

section MainCond

variable {π : Program} {G : RelSym} {A kT : ℕ}

theorem timeOf_bounds (x : Fin (wid A kT) → M) :
    ∃ rr < M.size ^ kT, timeOf i x = i.db.start - (M.size ^ (kT - 1) : ℕ) + (rr : ℕ) :=
  ⟨_, lexRank_lt _, rfl⟩

theorem decV_time (π : Program) (x : Fin (wid A kT) → M) : (decV π i x).2 = timeOf i x := by
  unfold decV; split <;> rfl

theorem inWin_of_rank (hk : 2 ≤ kT) {τ : ℤ} {rr : ℕ} (hrr : rr < M.size ^ kT)
    (hτ : τ = i.db.start - (M.size ^ (kT - 1) : ℕ) + (rr : ℕ)) (v : Vx) :
    InWin i.db (M.size ^ (kT - 1) : ℕ)
      ((M.size ^ kT : ℕ) - (M.size ^ (kT - 1) : ℕ) - i.db.slices.length) (v, τ) := by
  simp only [InWin, Problem.TemporalDB.last]; omega

theorem rank_of_inWin {τ : ℤ} (v : Vx)
    (h : InWin i.db (M.size ^ (kT - 1) : ℕ)
      ((M.size ^ kT : ℕ) - (M.size ^ (kT - 1) : ℕ) - i.db.slices.length) (v, τ)) :
    ∃ rr < M.size ^ kT, τ = i.db.start - (M.size ^ (kT - 1) : ℕ) + (rr : ℕ) := by
  simp only [InWin, Problem.TemporalDB.last] at h
  refine ⟨(τ - i.db.start + (M.size ^ (kT - 1) : ℕ)).toNat, by omega, by omega⟩

theorem mainF_iff (hM : RepW M (toks i)) (hk : 2 ≤ kT) (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (hwf : WFR π)
    (hlin : ∀ r ∈ π, r.IsLinear π) (hA : ∀ l ∈ labList π, objCount π l ≤ A)
    (hlab : (labList π).length ≤ M.size) (hG : IsIDB π G)
    (hD : ∀ S ∈ i.db.slices, ∀ a ∈ S, a.args.length = a.rel.arity)
    (h3 : i.tuple.length = G.arity) (h4 : ∀ d ∈ i.tuple, i.db.InDomain d)
    (hb1 : (opsBound π : ℤ) + 1 + (vset π i.db).card * ((vset π i.db).card + 1) ≤
      (M.size ^ (kT - 1) : ℕ))
    (hb2 : (opsBound π : ℤ) + 1 + (vset π i.db).card * ((vset π i.db).card + 1) ≤
      (M.size ^ kT : ℕ) - (M.size ^ (kT - 1) : ℕ) - i.db.slices.length) :
    MainF π G A kT M ↔ i.db.InTem i.time ∧ Entails π i.db i.time ⟨G, i.tuple⟩ := by
  have hent := entails_iff_der (π := π) (D := i.db) (fun r hr => (hwf r hr).1) hD i.time
    ⟨G, i.tuple⟩ hG
  obtain ⟨rG, hrG, hrGG⟩ := hG
  have hnode : Vx.node G i.tuple ∈ vset π i.db := by
    rw [← hrGG]
    exact node_mem_vset hrG (by rw [hrGG, h3]) h4
  have hlabG : Lab.node G ∈ labList π := hrGG ▸ mem_labList_node hrG
  -- decoding the start tuple
  have hstart : ∀ (o : M) (x : Fin (wid A kT) → M), StartF π G A kT M o x →
      o.val < i.db.slices.length → decV π i x = (.node G i.tuple, i.db.start + o.val) := by
    rintro o x ⟨hl, hobj, hT⟩ ho
    rw [decV_node hlabG hl]
    refine Prod.ext ?_ ?_
    · simp only [Vx.node.injEq, true_and]
      rw [← h3]
      refine List.ext_getElem (by simp [objVals]) fun t h1 h2 => ?_
      simp only [objVals, List.getElem_map, List.getElem_range]
      simp only [objVals, List.length_map, List.length_range] at h1
      obtain ⟨-, hf⟩ := (elemPos_iff hM t _).1 (hobj t (by omega))
      rw [hf, runAt_elem i h1, bval_bits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    · rw [lexRank_tData hk] at hT
      have hT' : lexRank (fun d => x (iTim A kT d)) = M.size ^ (kT - 1) + o.val := hT
      unfold timeOf; rw [hT']; push_cast; ring
  constructor
  · rintro ⟨o, hIn, x, y, hS, hpath, hB⟩
    obtain ⟨ho, hτ⟩ := (inTemAt_iff hM o).1 hIn
    refine ⟨⟨by omega, by omega⟩, hent.2 ?_⟩
    have hdx := hstart o x hS ho
    rw [hτ, der_iff_window hlin hwf hnode (by omega) (by simp [Problem.TemporalDB.last]; omega)
      _ _ hb1 hb2]
    refine ⟨decV π i y, ?_, baseF_sound hM hk hW1 hW2 hwf hB⟩
    rw [← hdx]
    clear hB hdx
    induction hpath with
    | refl => exact .refl
    | @tail b c _ hst ih =>
      refine ih.tail ⟨edgeF_sound hM hk hW1 hW2 hwf hst, ?_, ?_⟩
      · obtain ⟨rr, hrr, he⟩ := timeOf_bounds (i := i) b
        have := inWin_of_rank (i := i) hk hrr he (decV π i b).1
        rwa [← decV_time π b, Prod.mk.eta] at this
      · obtain ⟨rr, hrr, he⟩ := timeOf_bounds (i := i) c
        have := inWin_of_rank (i := i) hk hrr he (decV π i c).1
        rwa [← decV_time π c, Prod.mk.eta] at this
  · rintro ⟨⟨hl1, hl2⟩, hE⟩
    have hsz := slices_lt_size hM
    obtain ⟨o, ho, hτ⟩ : ∃ o : ℕ, o < i.db.slices.length ∧ i.time = i.db.start + o :=
      ⟨(i.time - i.db.start).toNat, by omega, by omega⟩
    have hder := hent.1 hE
    rw [hτ, der_iff_window hlin hwf hnode (by omega) (by simp [Problem.TemporalDB.last]; omega)
      _ _ hb1 hb2] at hder
    obtain ⟨v, hpath, hvB⟩ := hder
    -- the start tuple
    have hrk : M.size ^ (kT - 1) + o < M.size ^ kT := by omega
    have hlabp := labPos_lt hlab hlabG
    have hT := posT_lt_size hM
    have hAG : G.arity ≤ A := by have := hA _ hlabG; simpa [objCount] using this
    let x : Fin (wid A kT) → M := mkTuple (A := A) ⟨code π (.node G), hlabp⟩
      (fun t => if h : t < G.arity then ⟨eStart i t, by
        have := eStart_le_posT i (t := t) (by omega); omega⟩ else filler hM)
      (ofRank M kT _ hrk)
    have hxS : StartF π G A kT M ⟨o, by omega⟩ x := by
      refine ⟨by simp [x], fun t ht => ?_, ?_⟩
      · simp only [x, mkTuple_obj _ _ _ (show t < A by omega), dif_pos ht]
        exact (elemPos_iff hM _ _).2 ⟨by omega, rfl⟩
      · rw [lexRank_tData hk]
        have : timT A kT x = ofRank M kT _ hrk := by funext d; simp [x, timT]
        rw [this, lexRank_ofRank]
    have hdx := hstart _ x hxS ho
    have hxg : GoodRep π i x := by
      refine ⟨fun t ht => ?_, by rw [hdx]; exact hlabG, by rw [hdx]; simp [x]; rfl⟩
      simp only [x, mkTuple_obj _ _ _ ht]
      split_ifs with h
      · exact canon_of_bits (runAt_elem i (by omega))
      · exact canon_of_bits (d := 0) (filler_run hM)
    -- lifting the path
    have key : ∀ w, Relation.ReflTransGen (fun a b => U π i.db a b ∧
        InWin i.db (M.size ^ (kT - 1) : ℕ)
          ((M.size ^ kT : ℕ) - (M.size ^ (kT - 1) : ℕ) - i.db.slices.length) a ∧
        InWin i.db (M.size ^ (kT - 1) : ℕ)
          ((M.size ^ kT : ℕ) - (M.size ^ (kT - 1) : ℕ) - i.db.slices.length) b)
        (.node G i.tuple, i.db.start + o) w →
        ∃ y, GoodRep π i y ∧ decV π i y = w ∧ Relation.ReflTransGen (EdgeF π A kT M) x y := by
      intro w hw
      induction hw with
      | refl => exact ⟨x, hxg, hdx, .refl⟩
      | @tail b c _ hst ih =>
        obtain ⟨y, hyg, hdy, hpy⟩ := ih
        obtain ⟨hU, -, hwin⟩ := hst
        rw [← hdy] at hU
        obtain ⟨y', hy'g, hdy', he⟩ := edgeF_complete hM hk hW1 hW2 hwf hA hlab hyg hU
          (rank_of_inWin c.1 hwin)
        exact ⟨y', hy'g, hdy', hpy.tail he⟩
    obtain ⟨y, hyg, hdy, hpy⟩ := key v hpath
    refine ⟨⟨o, by omega⟩, (inTemAt_iff hM _).2 ⟨ho, hτ⟩, x, y, hxS, hpy, ?_⟩
    exact baseF_complete hM hk hW1 hW2 hwf hA hyg (by rw [hdy]; exact hvB)

end MainCond

end Proof
