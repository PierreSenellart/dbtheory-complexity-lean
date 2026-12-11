import Proof.Member
import Proof.Stage

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-! ### Reading points -/

section Read

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- The position of digit `0` of the token with key `k`. -/
noncomputable def posK (k : List ℕ) : A := Classical.epsilon fun a => kk e a = k ∧ dg e a = 0

theorem posK_spec {k : List ℕ} {t : Tok} (h : Valid j k t) :
    kk e (posK e k) = k ∧ dg e (posK e k) = 0 ∧ tk e (posK e k) = t := by
  obtain ⟨a, h1, h2, h3⟩ := exists_of_valid e k t h 0 (syms_length_pos _)
  have := Classical.epsilon_spec (p := fun a => kk e a = k ∧ dg e a = 0) ⟨a, h1, h3⟩
  refine ⟨this.1, this.2, ?_⟩
  rw [← h2]; exact tk_eq_of_kk e _ _ (this.1.trans h1.symm)

theorem posK_eq {k : List ℕ} {t : Tok} (h : Valid j k t) (a : A) (ha : kk e a = k)
    (ha0 : dg e a = 0) : a = posK e k := by
  obtain ⟨h1, h2, -⟩ := posK_spec e h
  exact eq_of_kk e _ _ ha0 h2 (ha.trans h1.symm)

/-- The factor pair of an occurrence. -/
noncomputable def vp (ρ : blk.Assignment A) (q : A) : A × A :=
  Classical.epsilon fun xy : A × A => VR ρ q xy.1 xy.2 ∧ FPair xy.1 xy.2

/-- The word of an occurrence. -/
noncomputable def vw (ρ : blk.Assignment A) (q : A) : List ℕ := fwd e (vp ρ q).1 (vp ρ q).2

theorem vp_spec {ρ : blk.Assignment A} {q : A} (h : ValFun ρ q) :
    VR ρ q (vp ρ q).1 (vp ρ q).2 ∧ FPair (vp ρ q).1 (vp ρ q).2 ∧
      ∀ x y, VR ρ q x y → x = (vp ρ q).1 ∧ y = (vp ρ q).2 := by
  obtain ⟨⟨x, y, hv, hf⟩, huniq⟩ := h
  have := Classical.epsilon_spec (p := fun xy : A × A => VR ρ q xy.1 xy.2 ∧ FPair xy.1 xy.2)
    ⟨(x, y), hv, hf⟩
  exact ⟨this.1, this.2, fun x' y' h' => huniq _ _ _ _ h' this.1⟩

theorem vw_eq {ρ : blk.Assignment A} {q : A} (h : ValFun ρ q) (x y : A) (hv : VR ρ q x y) :
    vw e ρ q = fwd e x y := by
  obtain ⟨-, -, hu⟩ := vp_spec h
  obtain ⟨rfl, rfl⟩ := hu x y hv
  rfl

theorem vw_infix {ρ : blk.Assignment A} {q : A} (h : ValFun ρ q) : vw e ρ q <:+: j.word :=
  fwd_infix e _ _ (vp_spec h).2.1

open Classical in
/-- The substitution read on a rule instance anchored at `r`. -/
noncomputable def thetaOf (ρ : blk.Assignment A) (r : A) : Subst := fun v =>
  if h : ∃ q, VarOcc r q ∧ (tk e q).val = v then vw e ρ (Classical.choose h)
  else if v = j.program.univ then j.word else []

end Read

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Rule

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- The items of an atom, as positions. -/
theorem items_spec (ri ai : ℕ) (ρr : Rule) (φ : Atom) (hρ : j.program.rules[ri]? = some ρr)
    (hφ : ρr.body[ai]? = some φ) :
    let p := posK e [3, ri, 2, ai, 0]
    let qs := fun i => posK e [3, ri, 2, ai, 1, i]
    kk e p = [3, ri, 2, ai, 0] ∧ dg e p = 0 ∧ tk e p = atomHd φ ∧
    (∀ i (hi : i < (atomIt φ).length), kk e (qs i) = [3, ri, 2, ai, 1, i] ∧ dg e (qs i) = 0 ∧
      tk e (qs i) = (atomIt φ)[i] ∧ ti e (qs i) = ti e p + 1 + i) ∧
    (∀ q, ItemOf p q ↔ ∃ i < (atomIt φ).length, q = qs i) := by
  intro p qs
  have hvp : Valid j [3, ri, 2, ai, 0] (atomHd φ) := (valid_k3r2a0 ri ai _).mpr ⟨ρr, φ, hρ, hφ, rfl⟩
  obtain ⟨hp1, hp2, hp3⟩ := posK_spec e hvp
  have hvq : ∀ i (hi : i < (atomIt φ).length), Valid j [3, ri, 2, ai, 1, i] (atomIt φ)[i] :=
    fun i hi => (valid_k3r2a1i ri ai i _).mpr ⟨ρr, φ, hρ, hφ, List.getElem?_eq_getElem hi⟩
  have hti : ∀ i (hi : i < (atomIt φ).length), ti e (qs i) = ti e p + 1 + i := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨h1, h2, -⟩ := posK_spec e (hvq 0 hi)
      have := ti_succ_of_adjacent e p (qs 0) (by rw [hp1, h1]; key_simp)
        (by rw [hp1, h1]; exact nb_item0 ri ai)
      omega
    | succ i ih =>
      obtain ⟨h1, -, -⟩ := posK_spec e (hvq i (by omega))
      obtain ⟨h1', -, -⟩ := posK_spec e (hvq (i + 1) hi)
      have := ti_succ_of_adjacent e (qs i) (qs (i + 1)) (by rw [h1, h1']; key_simp; omega)
        (by rw [h1, h1']; exact nb_item ri ai i)
      have := ih (by omega)
      omega
  refine ⟨hp1, hp2, hp3, fun i hi => ?_, fun q => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := posK_spec e (hvq i hi)
    exact ⟨h1, h2, h3, hti i hi⟩
  · rw [itemOf_iff e]
    constructor
    · rintro ⟨ri', ai', i, ρ', φ', t, hρ', hφ', hit, hp', -, hq, hq0, -, -⟩
      rw [hp1] at hp'; simp only [List.cons.injEq] at hp'
      obtain ⟨-, rfl, -, rfl, -⟩ := hp'
      rw [hρ] at hρ'; cases hρ'
      rw [hφ] at hφ'; cases hφ'
      have hi := (List.getElem?_eq_some_iff.mp hit).1
      exact ⟨i, hi, posK_eq e (hvq i hi) q hq hq0⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2, h3⟩ := posK_spec e (hvq i hi)
      exact ⟨ri, ai, i, ρr, φ, _, hρ, hφ, List.getElem?_eq_getElem hi, hp1, hp2, h1, h2, h3, hp3⟩

theorem varOcc_iff (r q : A) (ri : ℕ) (ρr : Rule) (hρ : j.program.rules[ri]? = some ρr)
    (hr : kk e r = [3, ri, 0]) (hr0 : dg e r = 0) :
    VarOcc r q ↔ HArg r q ∨ (InRule r q ∧ TS q ∧ (KindIs .eqv q ∨ KindIs .pvar q ∨ KindIs .rarg q)) := by
  unfold VarOcc HArg
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr h3⟩

theorem varOcc_num (r q : A) (h : VarOcc r q) : ∃ K, tk e q = .num K (tk e q).val := by
  obtain ⟨-, -, hk⟩ := h
  rcases hk with hk | hk | hk | hk <;> rw [kindIs_iff e] at hk <;>
    exact ⟨_, tok_val_of_kind _ _ hk⟩

/-- The substitution agrees with the word of every occurrence. -/
theorem thetaOf_occ (ρ : blk.Assignment A) (r : A) (hP : PlusPin (PlR ρ)) (hB : InstBody ρ r)
    (q : A) (hq : VarOcc r q) : thetaOf e ρ r (tk e q).val = vw e ρ q := by
  have hex : ∃ q', VarOcc r q' ∧ (tk e q').val = (tk e q).val := ⟨q, hq, rfl⟩
  classical
  unfold thetaOf
  rw [dif_pos hex]
  set q' := Classical.choose hex
  obtain ⟨hq', hval⟩ := Classical.choose_spec hex
  obtain ⟨hV, hC, -, -⟩ := hB
  obtain ⟨K, hK⟩ := varOcc_num e r q hq
  obtain ⟨K', hK'⟩ := varOcc_num e r q' hq'
  have hne : NumEq (PlR ρ) q' q := by
    rw [numEq_num_iff e hP q' q hq'.2.1 hq.2.1 hK' hK]; exact hval
  obtain ⟨h1, h2, -⟩ := vp_spec (hV q' hq')
  obtain ⟨h1', h2', -⟩ := vp_spec (hV q hq)
  have := hC q' q hq' hq hne _ _ _ _ h1 h1'
  rw [wEq_fpair_iff e hP _ _ _ _ h2 h2'] at this
  exact this

theorem wStart_iff (x : A) : WStart x ↔ idx e x + 1 = Np j := by
  unfold WStart
  simp only [lt_iff_idx e, letter_iff e]
  have hN := ser_length (j := j)
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    obtain ⟨z, hz⟩ := exists_idx e (idx e x + 1) (by omega)
    have := h1 z (by omega)
    omega
  · intro h
    exact ⟨fun z hz => by omega, by omega⟩

theorem isLastP_iff (y : A) : IsLastP y ↔ idx e y + 1 = (ser j).length := by
  unfold IsLastP
  simp only [lt_iff_idx e]
  constructor
  · intro h
    by_contra hne
    have := idx_lt_card e y
    obtain ⟨z, hz⟩ := exists_idx e (idx e y + 1) (by omega)
    exact h z (by omega)
  · intro h z; have := idx_lt_card e z; omega

theorem fwd_whole (x y : A) (hx : WStart x) (hy : IsLastP y) : fwd e x y = j.word := by
  rw [wStart_iff e] at hx
  rw [isLastP_iff e] at hy
  rw [fwd_eq e x y 0 j.word.length (Nat.zero_le _) (by simp [B]; exact hx)
    (by rw [hy, ser_length, ← B_length])]
  simp

theorem thetaOf_wsubst (ρ : blk.Assignment A) (r : A) (hP : PlusPin (PlR ρ)) (hB : InstBody ρ r) :
    IsWSubst j.program.univ j.word (thetaOf e ρ r) := by
  classical
  refine ⟨?_, fun v => ?_⟩
  · by_cases hex : ∃ q, VarOcc r q ∧ (tk e q).val = j.program.univ
    · obtain ⟨q, hq, hval⟩ := hex
      rw [← hval, thetaOf_occ e ρ r hP hB q hq]
      obtain ⟨u0, hu1, hu2, hu3⟩ := exists_of_valid e [0] (.num .univ j.program.univ)
        ((valid_k0 _).mpr rfl) 0 (syms_length_pos _)
      have hU : UnivTok u0 := (univTok_iff e u0).mpr ⟨hu1, hu3⟩
      obtain ⟨K, hK⟩ := varOcc_num e r q hq
      have hne : NumEq (PlR ρ) q u0 := by
        rw [numEq_num_iff e hP q u0 hq.2.1 hU.1 hK hu2]; exact hval
      obtain ⟨hv, hf, -⟩ := vp_spec (hB.1 q hq)
      obtain ⟨h1, h2⟩ := hB.2.2.1 q u0 hq hU hne _ _ hv
      exact fwd_whole e _ _ h1 h2
    · unfold thetaOf; rw [dif_neg hex, if_pos rfl]
  · unfold thetaOf
    split_ifs with h1 h2
    · exact vw_infix e (hB.1 _ (Classical.choose_spec h1).1)
    · exact List.infix_refl _
    · exact List.nil_infix

end Rule

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section InstSem

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

include e in
theorem kindIs_unique {K K' : Kind} (a : A) (h : KindIs K a) (h' : KindIs K' a) : K = K' := by
  rw [kindIs_iff e] at h h'
  rw [h] at h'
  exact Option.some.inj h'

theorem eqAtom_holds (ρ : blk.Assignment A) (r : A) (hP : PlusPin (PlR ρ)) (hB : InstBody ρ r)
    (ri : ℕ) (ρr : Rule) (hri : j.program.rules[ri]? = some ρr) (hr : kk e r = [3, ri, 0])
    (hr0 : dg e r = 0) (ai : ℕ) (x : Var) (α : Pattern) (hφ : ρr.body[ai]? = some (.eq x α))
    (I : Interp) : AtomHolds j.word I (thetaOf e ρ r) (.eq x α) := by
  obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai ρr _ hri hφ
  set p := posK e [3, ri, 2, ai, 0]
  set qs := fun i => posK e [3, ri, 2, ai, 1, i]
  have hIt : Items e p α qs := by
    refine ⟨fun q => by rw [hitem q]; simp [atomIt], fun i hi => (hit i (by simpa [atomIt] using hi)).2.2.2,
      fun i hi => (hit i (by simpa [atomIt] using hi)).2.1, fun i hi => ?_, hp2⟩
    rw [(hit i (by simpa [atomIt] using hi)).2.2.1]
    simp [atomIt]
  have hBE : BodyEq r p := (bodyAtom_iff e r p .eqv (Or.inl rfl)).mpr
    ⟨ri, ai, ρr, _, hri, hφ, hr, hr0, hp1, hp2, hp3, rfl⟩
  have hPat := hB.2.2.2 p hBE
  have hpo : VarOcc r p := ⟨hBE.1, hBE.2.1, Or.inr (Or.inl hBE.2.2)⟩
  obtain ⟨hv, hf, -⟩ := vp_spec (hB.1 p hpo)
  have hθ := thetaOf_wsubst e ρ r hP hB
  have heq : thetaOf e ρ r x = applySubst (thetaOf e ρ r) α := by
    refine patOK_sound e hP hIt (thetaOf e ρ r) hv hf ?_ ?_ hPat
    · have := thetaOf_occ e ρ r hP hB p hpo
      rw [hp3] at this
      exact this.symm
    · intro i hi y hy
      have hk := hit i (by simpa [atomIt] using hi)
      have htk : tk e (qs i) = .num .pvar y := by rw [hk.2.2.1]; simp [atomIt, hy, psymTok]
      have hqo : VarOcc r (qs i) := by
        refine ⟨(inRule_iff e r _).mpr ⟨ri, hr, hr0, _, hk.1⟩, (ts_iff e _).mpr hk.2.1,
          Or.inr (Or.inr (Or.inl ?_))⟩
        rw [kindIs_iff e, htk]; rfl
      obtain ⟨hv', hf', -⟩ := vp_spec (hB.1 _ hqo)
      refine ⟨_, _, hv', hf', ?_⟩
      have := thetaOf_occ e ρ r hP hB _ hqo
      rw [htk] at this
      exact this.symm
  exact ⟨heq, hθ.2 x, heq ▸ hθ.2 x⟩

theorem harg_pos (r : A) (ri : ℕ) (ρr : Rule) (hri : j.program.rules[ri]? = some ρr)
    (hr : kk e r = [3, ri, 0]) (hr0 : dg e r = 0) (i : ℕ) (hi : i < ρr.headArgs.length) :
    HArg r (posK e [3, ri, 1, i]) ∧ tk e (posK e [3, ri, 1, i]) = .num .harg ρr.headArgs[i] ∧
      kk e (posK e [3, ri, 1, i]) = [3, ri, 1, i] ∧ dg e (posK e [3, ri, 1, i]) = 0 := by
  have hv : Valid j [3, ri, 1, i] (.num .harg ρr.headArgs[i]) :=
    (valid_k3r1i ri i _).mpr ⟨ρr, _, hri, List.getElem?_eq_getElem hi, rfl⟩
  obtain ⟨h1, h2, h3⟩ := posK_spec e hv
  exact ⟨(hArg_iff e r _).mpr ⟨ri, ρr, i, _, hri, List.getElem?_eq_getElem hi, hr, hr0, h1, h2, h3⟩,
    h3, h1, h2⟩

theorem head_tuple (ρ : blk.Assignment A) (r : A) (hP : PlusPin (PlR ρ)) (hB : InstBody ρ r)
    (ri : ℕ) (ρr : Rule) (hri : j.program.rules[ri]? = some ρr) (hr : kk e r = [3, ri, 0])
    (hr0 : dg e r = 0) :
    ρr.headArgs.map (thetaOf e ρ r) =
      (List.range ρr.headArgs.length).map fun i => vw e ρ (posK e [3, ri, 1, i]) := by
  symm
  apply range_map_eq
  intro i hi
  obtain ⟨h1, h2, -, -⟩ := harg_pos e r ri ρr hri hr hr0 i hi
  have := thetaOf_occ e ρ r hP hB _ ⟨h1.1, h1.2.1, Or.inl h1.2.2⟩
  rw [h2] at this
  exact this.symm

theorem rel_tuple (ρ : blk.Assignment A) (r : A) (hP : PlusPin (PlR ρ)) (hB : InstBody ρ r)
    (ri : ℕ) (ρr : Rule) (hri : j.program.rules[ri]? = some ρr) (hr : kk e r = [3, ri, 0])
    (hr0 : dg e r = 0) (ai : ℕ) (R : RelSym) (args : List Var)
    (hφ : ρr.body[ai]? = some (.rel R args)) :
    args.map (thetaOf e ρ r) =
      (List.range args.length).map fun i => vw e ρ (posK e [3, ri, 2, ai, 1, i]) := by
  obtain ⟨hp1, hp2, hp3, hit, -⟩ := items_spec e ri ai ρr _ hri hφ
  symm
  apply range_map_eq
  intro i hi
  have hk := hit i (by simpa [atomIt] using hi)
  have htk : tk e (posK e [3, ri, 2, ai, 1, i]) = .num .rarg args[i] := by
    rw [hk.2.2.1]; simp [atomIt]
  have hqo : VarOcc r (posK e [3, ri, 2, ai, 1, i]) := by
    refine ⟨(inRule_iff e r _).mpr ⟨ri, hr, hr0, _, hk.1⟩, (ts_iff e _).mpr hk.2.1,
      Or.inr (Or.inr (Or.inr ?_))⟩
    rw [kindIs_iff e, htk]; rfl
  have := thetaOf_occ e ρ r hP hB _ hqo
  rw [htk] at this
  exact this.symm

end InstSem

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Sound

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- Winning, read on assignments. -/
inductive GW : blk.Assignment A → Prop
  | won {ρ : blk.Assignment A} : WonNode ρ → GW ρ
  | ex {ρ σ : blk.Assignment A} : ¬ UnivNode ρ → MoveN ρ σ → GW σ → GW ρ
  | all {ρ : blk.Assignment A} : UnivNode ρ → (∃ σ, MoveN ρ σ) → (∀ σ, MoveN ρ σ → GW σ) → GW ρ

theorem ancIs_unique {ρ : blk.Assignment A} {a b : A} (ha : AncIs ρ a) (hb : AncIs ρ b) : a = b :=
  (ha.2 b hb.1).symm

include e in
/-- The kind of the anchor of a point. -/
theorem anc_kind {ρ : blk.Assignment A} {a b : A} {K K' : Kind} (ha : AncIs ρ a) (hb : AncIs ρ b)
    (hka : KindIs K a) (hkb : KindIs K' b) : K = K' := by
  rw [ancIs_unique ha hb] at hka
  exact kindIs_unique e b hka hkb

include e in
theorem inst_not_fact {ρ : blk.Assignment A} (h : UnivNode ρ) : ¬ FactNode ρ := by
  obtain ⟨r, hr, -, hk⟩ := h
  rintro ⟨-, p, hp, -, hk', -⟩
  exact absurd (anc_kind e hr hp hk hk') (by simp)

include e in
theorem inst_not_start {ρ : blk.Assignment A} (h : UnivNode ρ) : ¬ StartNode ρ := by
  obtain ⟨r, hr, -, hk⟩ := h
  rintro ⟨-, -, a, ha, -, hk'⟩
  exact absurd (anc_kind e hr ha hk hk') (by simp)

include e in
theorem fact_not_start {ρ : blk.Assignment A} (h : FactNode ρ) : ¬ StartNode ρ := by
  obtain ⟨-, p, hp, -, hk, -⟩ := h
  rintro ⟨-, -, a, ha, -, hk'⟩
  exact absurd (anc_kind e hp ha hk hk') (by simp)

include e in
theorem fact_not_univ {ρ : blk.Assignment A} (h : FactNode ρ) : ¬ UnivNode ρ :=
  fun hu => inst_not_fact e hu h

include e in
theorem start_not_univ {ρ : blk.Assignment A} (h : StartNode ρ) : ¬ UnivNode ρ :=
  fun hu => inst_not_start e hu h

theorem instNode_univ {ρ : blk.Assignment A} (h : InstNode ρ) : UnivNode ρ := by
  obtain ⟨-, r, hr, hts, hk, -⟩ := h
  exact ⟨r, hr, hts, hk⟩

/-- The point with the same relations as `ρ` and anchor `p`. -/
def childFact (ρ : blk.Assignment A) (p : A) : blk.Assignment A := fun b =>
  match b with
  | .plus => ρ .plus
  | .ix => ρ .ix
  | .val => ρ .val
  | .piece => ρ .piece
  | .anc => fun xs => xs 0 = p

theorem childFact_anc (ρ : blk.Assignment A) (p : A) : AncIs (childFact ρ p) p :=
  ⟨rfl, fun y hy => hy⟩

/-- What a winning fact point means. -/
def FactSem (σ : blk.Assignment A) : Prop :=
  ∀ p ri ai ρr R args, AncIs σ p → j.program.rules[ri]? = some ρr →
    ρr.body[ai]? = some (.rel R args) → kk e p = [3, ri, 2, ai, 0] →
    ∃ k, (List.range args.length).map (fun i => vw e σ (posK e [3, ri, 2, ai, 1, i])) ∈
      stage j.program j.word k R

/-- What a winning rule-instance point means. -/
def InstSem (ρ : blk.Assignment A) : Prop :=
  ∀ r ri ρr, AncIs ρ r → j.program.rules[ri]? = some ρr → kk e r = [3, ri, 0] →
    ∃ k, ρr.headArgs.map (thetaOf e ρ r) ∈ stage j.program j.word k ρr.head

/-- What a winning start point means. -/
def StartSem : Prop := ∃ k, [] ∈ stage j.program j.word k j.program.ans

end Sound

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Align

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem count_match {I : A → A → Prop} (hI : IxPin I) (R1 R2 : A → Prop) (n m : ℕ)
    (h1 : ∀ q, R1 q → RunTok q) (h1' : ∀ i, (∃ q, R1 q ∧ lastKey (kk e q) = i) ↔ i < n)
    (h2 : ∀ q, R2 q → RunTok q) (h2' : ∀ i, (∃ q, R2 q ∧ lastKey (kk e q) = i) ↔ i < m) :
    (∀ c, (∃ q, R1 q ∧ I q c) ↔ (∃ q, R2 q ∧ I q c)) ↔ n = m := by
  simp only [ixPin_iff e hI]
  have hbound : ∀ k, (∀ i, i < k → ∃ q : A, RunTok q ∧ lastKey (kk e q) = i) →
      k ≤ (ser j).length := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · obtain ⟨q, hq, hl⟩ := hk (k - 1) (by omega)
      have := lastKey_le_ti e q hq
      have := ti_le_idx e q
      have := idx_lt_card e q
      omega
  have hn := hbound n (fun i hi => by
    obtain ⟨q, hq, hl⟩ := (h1' i).mpr hi; exact ⟨q, h1 q hq, hl⟩)
  have hm := hbound m (fun i hi => by
    obtain ⟨q, hq, hl⟩ := (h2' i).mpr hi; exact ⟨q, h2 q hq, hl⟩)
  have e1 : ∀ c : A, (∃ q, R1 q ∧ RunTok q ∧ idx e c = lastKey (kk e q)) ↔ idx e c < n := by
    intro c; rw [← h1']
    exact ⟨fun ⟨q, a, _, b⟩ => ⟨q, a, b.symm⟩, fun ⟨q, a, b⟩ => ⟨q, a, h1 q a, b.symm⟩⟩
  have e2 : ∀ c : A, (∃ q, R2 q ∧ RunTok q ∧ idx e c = lastKey (kk e q)) ↔ idx e c < m := by
    intro c; rw [← h2']
    exact ⟨fun ⟨q, a, _, b⟩ => ⟨q, a, b.symm⟩, fun ⟨q, a, b⟩ => ⟨q, a, h2 q a, b.symm⟩⟩
  simp only [e1, e2]
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c, hc⟩ := exists_idx e n (by omega)
      have := (h c).mpr (by omega); omega
    · obtain ⟨c, hc⟩ := exists_idx e m (by omega)
      have := (h c).mp (by omega); omega
  · intro h c; rw [h]

end Align

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Sound2

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem atomHolds_stage_mono (θ : Subst) :
    ∀ k k' (φ : Atom), k ≤ k' → AtomHolds j.word (stage j.program j.word k) θ φ →
      AtomHolds j.word (stage j.program j.word k') θ φ :=
  fun k k' φ h => atomHolds_mono j.word (fun R => stage_mono j.program j.word h R) θ φ

/-- An instance point all of whose relation atoms are derived derives its head. -/
theorem inst_derive (ρ : blk.Assignment A) (r : A) (hP : PlusPin (PlR ρ)) (hB : InstBody ρ r)
    (ri : ℕ) (ρr : Rule) (hri : j.program.rules[ri]? = some ρr) (hr : kk e r = [3, ri, 0])
    (hr0 : dg e r = 0)
    (hrel : ∀ (ai : ℕ) (R : RelSym) (args : List Var), ρr.body[ai]? = some (Atom.rel R args) →
      ∃ k, args.map (thetaOf e ρ r) ∈ stage j.program j.word k R) :
    ∃ k, ρr.headArgs.map (thetaOf e ρ r) ∈ stage j.program j.word k ρr.head := by
  have hθ := thetaOf_wsubst e ρ r hP hB
  obtain ⟨K, hK⟩ := exists_uniform ρr.body
    (fun k φ => AtomHolds j.word (stage j.program j.word k) (thetaOf e ρ r) φ)
    (atomHolds_stage_mono (thetaOf e ρ r)) (fun φ hφ => by
      obtain ⟨ai, hai⟩ := List.mem_iff_getElem?.mp hφ
      cases φ with
      | eq x α => exact ⟨0, eqAtom_holds e ρ r hP hB ri ρr hri hr hr0 ai x α hai _⟩
      | rel R args =>
        obtain ⟨k, hk⟩ := hrel ai R args hai
        exact ⟨k, hk, fun y _ => hθ.2 y⟩)
  exact ⟨K + 1, derive _ _ K ρr (List.mem_of_getElem? hri) _ hθ hK⟩

theorem gw_sound {ρ : blk.Assignment A} (h : GW ρ) :
    (FactNode ρ → FactSem e ρ) ∧ (InstNode ρ → InstSem e ρ) ∧ (StartNode ρ → StartSem (j := j)) := by
  induction h with
  | @won ρ hW =>
    obtain ⟨hI, r0, hr0, hno⟩ := hW
    refine ⟨fun hF => absurd hF (inst_not_fact e (instNode_univ hI)), fun _ => ?_,
      fun hS => absurd hS (inst_not_start e (instNode_univ hI))⟩
    intro r ri ρr hr hri hkr
    obtain ⟨⟨hP, -⟩, r', hr', hts, hk, hB⟩ := hI
    obtain rfl := ancIs_unique hr hr'
    obtain rfl := ancIs_unique hr0 hr
    have hd : dg e r0 = 0 := (ts_iff e r0).mp hts
    apply inst_derive e ρ r0 hP hB ri ρr hri hkr hd
    intro ai R args hai
    exfalso
    apply hno
    obtain ⟨hp1, hp2, hp3, -, -⟩ := items_spec e ri ai ρr _ hri hai
    exact ⟨_, (bodyAtom_iff e r0 _ .rsym (Or.inr rfl)).mpr
      ⟨ri, ai, ρr, _, hri, hai, hkr, hd, hp1, hp2, hp3, rfl⟩⟩
  | @ex ρ σ hu hm hσ ih =>
    obtain ⟨ihF, ihI, -⟩ := ih
    rcases hm with ⟨hS, hIσ, r, a, hr, ha, hne, hnoarg⟩ | ⟨hF, hIσ, hmove⟩ | ⟨hIρ, -, -⟩
    · -- a start point moving to a rule instance
      refine ⟨fun hF => absurd hS (fact_not_start e hF), fun hI => absurd hS
        (inst_not_start e (instNode_univ hI)), fun _ => ?_⟩
      show ∃ k, [] ∈ stage j.program j.word k j.program.ans
      obtain ⟨-, r', hr', hts, hk, -⟩ := id hIσ
      obtain rfl := ancIs_unique hr hr'
      obtain ⟨ri, ρr, hri, hkr, hd, htr⟩ := (headTok_iff e r).mp ⟨hts, hk⟩
      obtain ⟨k, hk⟩ := ihI hIσ r ri ρr hr hri hkr
      have hnil : ρr.headArgs = [] := by
        rcases hh : ρr.headArgs with _ | ⟨x, xs⟩
        · rfl
        · exfalso; apply hnoarg
          exact ⟨_, (harg_pos e r ri ρr hri hkr hd 0 (by rw [hh]; simp)).1⟩
      rw [hnil] at hk
      have hat : tk e a = .num .ans j.program.ans := by
        obtain ⟨h1, -⟩ := (ansTok_iff e a).mp ha
        have hv := valid_kk e a; rw [h1, valid_k2] at hv; exact hv
      rw [numEq_num_iff e hS.1.1 a r ha.1 hts hat htr] at hne
      rw [hne]
      exact ⟨k, hk⟩
    · -- a fact point moving to a rule instance
      refine ⟨fun _ => ?_, fun hI => absurd hF (inst_not_fact e (instNode_univ hI)),
        fun hS => absurd hS (fact_not_start e hF)⟩
      intro p ri ai ρr R args hp hri hai hkp
      obtain ⟨p', r, hp', hr, hne, halign, hweq⟩ := hmove
      obtain rfl := ancIs_unique hp hp'
      obtain ⟨⟨hP, hIx⟩, p'', hp'', htsp, hkindp, hVF⟩ := hF
      obtain rfl := ancIs_unique hp hp''
      have hdp : dg e p = 0 := (ts_iff e p).mp htsp
      obtain ⟨hσc, r', hr', htsr, hkr, hB⟩ := hIσ
      obtain rfl := ancIs_unique hr hr'
      obtain ⟨ri', ρr', hri', hkr', hdr, htr⟩ := (headTok_iff e r).mp ⟨htsr, hkr⟩
      obtain ⟨k, hk⟩ := ihI ⟨hσc, r, hr, htsr, hkr, hB⟩ r ri' ρr' hr hri' hkr'
      obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai ρr _ hri hai
      have hpp : p = posK e [3, ri, 2, ai, 0] := by
        obtain ⟨h1, -, -⟩ := posK_spec e ((valid_k3r2a0 ri ai _).mpr ⟨ρr, _, hri, hai, rfl⟩)
        exact eq_of_kk e _ _ hdp hp2 (hkp.trans h1.symm)
      subst hpp
      have hRel : R = ρr'.head := by
        rw [numEq_num_iff e hP _ r htsp htsr (hp3.trans rfl) htr] at hne
        exact hne
      have hlen : args.length = ρr'.headArgs.length := by
        have := (count_match e hIx (ItemOf (posK e [3, ri, 2, ai, 0])) (HArg r) args.length
          ρr'.headArgs.length (fun q hq => itemOf_run e _ q ⟨htsp, hkindp⟩ hq)
          (fun i => by
            have := itemIdx e (posK e [3, ri, 2, ai, 0]) ri ai ρr _ hri hai hp1 hp2 i
            simpa [atomIt] using this)
          (hArg_run r) (hargIdx e r ri' ρr' hri' hkr' hdr)).mp halign
        exact this
      rw [hRel]
      refine ⟨k, ?_⟩
      rw [head_tuple e σ r hσc.1 hB ri' ρr' hri' hkr' hdr] at hk
      rw [← hlen] at hk
      convert hk using 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have hiq := hit i (by simpa [atomIt] using hi)
      obtain ⟨hh1, -, hh3, hh4⟩ := harg_pos e r ri' ρr' hri' hkr' hdr i (by omega)
      have hq_item : ItemOf (posK e [3, ri, 2, ai, 0]) (posK e [3, ri, 2, ai, 1, i]) :=
        (hitem _).mpr ⟨i, by simpa [atomIt] using hi, rfl⟩
      obtain ⟨c, hc⟩ := exists_idx e i (by
        have := ti_le_idx e (posK e [3, ri, 2, ai, 1, i])
        have := idx_lt_card e (posK e [3, ri, 2, ai, 1, i])
        have h' := lastKey_le_ti e _ (itemOf_run e _ _ ⟨htsp, hkindp⟩ hq_item)
        rw [hiq.1] at h'; simp [lastKey] at h'; omega)
      have hx1 : IxR ρ (posK e [3, ri, 2, ai, 1, i]) c := by
        rw [ixPin_iff e hIx]
        exact ⟨itemOf_run e _ _ ⟨htsp, hkindp⟩ hq_item, by rw [hc, hiq.1]; simp [lastKey]⟩
      have hx2 : IxR ρ (posK e [3, ri', 1, i]) c := by
        rw [ixPin_iff e hIx]
        exact ⟨hArg_run r _ hh1, by rw [hc, hh3]; simp [lastKey]⟩
      have hVq := hVF _ hq_item
      have hVq' := hB.1 _ ⟨hh1.1, hh1.2.1, Or.inl hh1.2.2⟩
      obtain ⟨hv1, hf1, -⟩ := vp_spec hVq
      obtain ⟨hv2, hf2, -⟩ := vp_spec hVq'
      have := hweq _ _ c hq_item hh1 hx1 hx2 _ _ _ _ hv1 hv2
      rw [wEq_fpair_iff e hP _ _ _ _ hf1 hf2] at this
      exact this
    · exact absurd (instNode_univ hIρ) hu
  | @all ρ hu hex hall ih =>
    refine ⟨fun hF => absurd hF (inst_not_fact e hu), fun hI => ?_,
      fun hS => absurd hS (inst_not_start e hu)⟩
    intro r ri ρr hr hri hkr
    obtain ⟨⟨hP, hIx⟩, r', hr', hts, hk, hB⟩ := hI
    obtain rfl := ancIs_unique hr hr'
    have hd : dg e r = 0 := (ts_iff e r).mp hts
    apply inst_derive e ρ r hP hB ri ρr hri hkr hd
    intro ai R args hai
    obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai ρr _ hri hai
    set p := posK e [3, ri, 2, ai, 0]
    have hBR : BodyRel r p := (bodyAtom_iff e r p .rsym (Or.inr rfl)).mpr
      ⟨ri, ai, ρr, _, hri, hai, hkr, hd, hp1, hp2, hp3, rfl⟩
    have hFσ : FactNode (childFact ρ p) := by
      refine ⟨⟨hP, hIx⟩, p, childFact_anc ρ p, hBR.2.1, hBR.2.2, fun q hq => ?_⟩
      obtain ⟨i, hi, rfl⟩ := (hitem q).mp hq
      have hk := hit i hi
      have htk : (tk e (posK e [3, ri, 2, ai, 1, i])).kind = some .rarg := by
        rw [hk.2.2.1]; simp [atomIt, Tok.kind]
      exact hB.1 _ ⟨(inRule_iff e r _).mpr ⟨ri, hkr, hd, _, hk.1⟩, (ts_iff e _).mpr hk.2.1,
        Or.inr (Or.inr (Or.inr ((kindIs_iff e _ _).mpr htk)))⟩
    have hmove : MoveN ρ (childFact ρ p) :=
      Or.inr (Or.inr ⟨⟨⟨hP, hIx⟩, r, hr, hts, hk, hB⟩, hFσ, r, p, hr, childFact_anc ρ p, hBR,
        fun _ _ _ _ => Iff.rfl⟩)
    obtain ⟨k, hk'⟩ := (ih _ hmove).1 hFσ p ri ai ρr R args (childFact_anc ρ p) hri hai hp1
    refine ⟨k, ?_⟩
    rw [rel_tuple e ρ r hP hB ri ρr hri hkr hd ai R args hai]
    exact hk'

end Sound2

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Build

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- A canonical factor pair of a factor of the word. -/
noncomputable def cpair (u : List ℕ) : A × A :=
  Classical.epsilon fun xy : A × A => FPair xy.1 xy.2 ∧ fwd e xy.1 xy.2 = u

theorem cpair_spec {u : List ℕ} (hu : u <:+: j.word) :
    FPair (cpair e u).1 (cpair e u).2 ∧ fwd e (cpair e u).1 (cpair e u).2 = u := by
  obtain ⟨x, y, h1, h2⟩ := exists_fpair e u hu
  exact Classical.epsilon_spec (p := fun xy : A × A => FPair xy.1 xy.2 ∧ fwd e xy.1 xy.2 = u)
    ⟨(x, y), h1, h2⟩

/-- The rule-instance point of rule `ri` under `θ`. -/
def instPt (ri : ℕ) (ρr : Rule) (θ : Subst) : blk.Assignment A := fun b =>
  match b with
  | .plus => fun xs => cPlus e (xs 0) (xs 1) (xs 2)
  | .ix => fun xs => cIx e (xs 0) (xs 1)
  | .val => fun xs => VarOcc (posK e [3, ri, 0]) (xs 0) ∧
      (xs 1, xs 2) = cpair e (θ (tk e (xs 0)).val)
  | .piece => fun xs => ∃ (ai : ℕ) (x : Var) (α : Pattern) (i : ℕ),
      ρr.body[ai]? = some (.eq x α) ∧ i < α.length ∧ xs 0 = posK e [3, ri, 2, ai, 1, i] ∧
      idx e (xs 1) = cut (idx e (cpair e (θ x)).1) θ α i ∧
      idx e (xs 2) = cut (idx e (cpair e (θ x)).1) θ α (i + 1)
  | .anc => fun xs => xs 0 = posK e [3, ri, 0]

theorem instPt_plus (ri : ℕ) (ρr : Rule) (θ : Subst) : PlR (instPt e ri ρr θ) = cPlus e := rfl

theorem instPt_ix (ri : ℕ) (ρr : Rule) (θ : Subst) : IxR (instPt e ri ρr θ) = cIx e := rfl

theorem instPt_val (ri : ℕ) (ρr : Rule) (θ : Subst) (q x y : A) :
    VR (instPt e ri ρr θ) q x y ↔ VarOcc (posK e [3, ri, 0]) q ∧
      (x, y) = cpair e (θ (tk e q).val) := Iff.rfl

theorem instPt_anc (ri : ℕ) (ρr : Rule) (θ : Subst) :
    AncIs (instPt e ri ρr θ) (posK e [3, ri, 0]) := ⟨rfl, fun _ h => h⟩

theorem fpair_whole (x y : A) (h : FPair x y) (hw : fwd e x y = j.word) :
    WStart x ∧ IsLastP y := by
  obtain ⟨l1, l2, h12, hl2, h1, h2⟩ := (fPair_iff e x y).mp h
  rw [fwd_eq e x y l1 l2 h12 h1 h2] at hw
  have hlen := congrArg List.length hw
  simp only [List.length_take, List.length_drop] at hlen
  have hl1 : l1 = 0 := by omega
  have hl2' : l2 = j.word.length := by omega
  subst hl1; subst hl2'
  rw [wStart_iff e, isLastP_iff e, ser_length, ← B_length]
  simp [B] at h1
  exact ⟨h1, h2⟩

end Build

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Build2

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem instPt_valFun (ri : ℕ) (ρr : Rule) (θ : Subst) (hθ : IsWSubst j.program.univ j.word θ)
    (q : A) (hq : VarOcc (posK e [3, ri, 0]) q) :
    ValFun (instPt e ri ρr θ) q ∧ vw e (instPt e ri ρr θ) q = θ (tk e q).val := by
  obtain ⟨hf, hw⟩ := cpair_spec e (hθ.2 (tk e q).val)
  have hV : ValFun (instPt e ri ρr θ) q := by
    refine ⟨⟨_, _, (instPt_val e ri ρr θ q _ _).mpr ⟨hq, rfl⟩, hf⟩, fun x y x' y' h1 h2 => ?_⟩
    rw [instPt_val] at h1 h2
    have := h1.2.trans h2.2.symm
    simp only [Prod.mk.injEq] at this
    exact this
  refine ⟨hV, ?_⟩
  rw [vw_eq e hV _ _ ((instPt_val e ri ρr θ q _ _).mpr ⟨hq, rfl⟩)]
  exact hw

theorem posK_inj {k k' : List ℕ} {t t' : Tok} (h : Valid j k t) (h' : Valid j k' t')
    (heq : posK e k = posK (A := A) e k') : k = k' := by
  have h1 := (posK_spec e h).1
  have h2 := (posK_spec e h').1
  rw [heq] at h1
  exact h1.symm.trans h2

theorem instPt_node (ri : ℕ) (ρr : Rule) (θ : Subst) (hri : j.program.rules[ri]? = some ρr)
    (hθ : IsWSubst j.program.univ j.word θ)
    (heq : ∀ (ai : ℕ) (x : Var) (α : Pattern), ρr.body[ai]? = some (Atom.eq x α) →
      θ x = applySubst θ α) :
    InstNode (instPt e ri ρr θ) := by
  set τ := instPt e ri ρr θ
  set r := posK (A := A) e [3, ri, 0]
  have hvr : Valid j [3, ri, 0] (.num .head ρr.head) := (valid_k3r0 ri _).mpr ⟨ρr, hri, rfl⟩
  obtain ⟨hr1, hr2, hr3⟩ := posK_spec e hvr
  have hP : PlusPin (PlR τ) := cPlus_pin e
  refine ⟨⟨cPlus_pin e, cIx_pin e⟩, r, instPt_anc e ri ρr θ, (ts_iff e r).mpr hr2,
    by rw [kindIs_iff e, hr3]; rfl, ?_, ?_, ?_, ?_⟩
  · exact fun q hq => (instPt_valFun e ri ρr θ hθ q hq).1
  · intro q q' hq hq' hne x y x' y' h1 h2
    obtain ⟨K, hK⟩ := varOcc_num e r q hq
    obtain ⟨K', hK'⟩ := varOcc_num e r q' hq'
    rw [numEq_num_iff e hP q q' hq.2.1 hq'.2.1 hK hK'] at hne
    rw [instPt_val] at h1 h2
    rw [hne] at h1
    have := h1.2.trans h2.2.symm
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨hf, -⟩ := cpair_spec e (hθ.2 (tk e q').val)
    rw [← h2.2] at hf
    exact (wEq_fpair_iff e hP x y x y hf hf).mpr rfl
  · intro q u0 hq hu hne x y hv
    obtain ⟨K, hK⟩ := varOcc_num e r q hq
    obtain ⟨hu1, hu0⟩ := (univTok_iff e u0).mp hu
    have hut : tk e u0 = .num .univ j.program.univ := by
      have hv' := valid_kk e u0; rw [hu1, valid_k0] at hv'; exact hv'
    rw [numEq_num_iff e hP q u0 hq.2.1 hu.1 hK hut] at hne
    rw [instPt_val] at hv
    obtain ⟨hf, hw⟩ := cpair_spec e (hθ.2 (tk e q).val)
    rw [hne, hθ.1] at hf hw
    rw [hne, hθ.1] at hv
    have := hv.2
    simp only [Prod.ext_iff] at this
    obtain ⟨rfl, rfl⟩ := this
    exact fpair_whole e _ _ hf hw
  · intro p hp
    obtain ⟨ri', ai, ρ', φ, hri', hφ, hkr, hdr, hkp, hdp, htp, hkind⟩ :=
      (bodyAtom_iff e r p .eqv (Or.inl rfl)).mp hp
    rw [hr1] at hkr; simp only [List.cons.injEq] at hkr; obtain ⟨-, rfl, -⟩ := hkr
    rw [hri] at hri'; cases hri'
    obtain ⟨x, α, rfl⟩ : ∃ x α, φ = .eq x α := by
      cases φ with
      | eq x α => exact ⟨x, α, rfl⟩
      | rel R args => simp [atomHd, Tok.kind] at hkind
    obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai ρr _ hri hφ
    have hpp : p = posK e [3, ri, 2, ai, 0] := by
      obtain ⟨h1, -, -⟩ := posK_spec e ((valid_k3r2a0 ri ai _).mpr ⟨ρr, _, hri, hφ, rfl⟩)
      exact eq_of_kk e _ _ hdp hp2 (hkp.trans h1.symm)
    subst hpp
    set qs := fun i => posK (A := A) e [3, ri, 2, ai, 1, i]
    have hIt : Items e (posK e [3, ri, 2, ai, 0]) α qs := by
      refine ⟨fun q => by rw [hitem q]; simp [atomIt],
        fun i hi => (hit i (by simpa [atomIt] using hi)).2.2.2,
        fun i hi => (hit i (by simpa [atomIt] using hi)).2.1, fun i hi => ?_, hp2⟩
      rw [(hit i (by simpa [atomIt] using hi)).2.2.1]
      simp [atomIt]
    have hpo : VarOcc r (posK e [3, ri, 2, ai, 0]) := ⟨hp.1, hp.2.1, Or.inr (Or.inl hp.2.2)⟩
    have hpname : (tk e (posK e [3, ri, 2, ai, 0])).val = x := by rw [hp3]; rfl
    obtain ⟨hf, hw⟩ := cpair_spec e (hθ.2 x)
    refine patOK_complete e hP hIt θ (s := (cpair e (θ x)).1) (t := (cpair e (θ x)).2)
      (fun s' t' => ?_) hf hw ?_ (heq ai x α hφ) ?_
    · rw [instPt_val, hpname]
      constructor
      · rintro ⟨-, h⟩; exact Prod.ext_iff.mp h
      · rintro ⟨h1, h2⟩; exact ⟨hpo, Prod.ext h1 h2⟩
    · intro i hi y hy x' y' hv
      rw [instPt_val] at hv
      have hk := hit i (by simpa [atomIt] using hi)
      have htk : tk e (qs i) = .num .pvar y := by rw [hk.2.2.1]; simp [atomIt, hy, psymTok]
      rw [htk] at hv
      obtain ⟨hf', hw'⟩ := cpair_spec e (hθ.2 y)
      have := hv.2
      simp only [Prod.ext_iff] at this
      rw [this.1, this.2]
      exact ⟨hf', hw'⟩
    · intro i hi a b
      show (∃ (ai' : ℕ) (x' : Var) (α' : Pattern) (i' : ℕ),
        ρr.body[ai']? = some (.eq x' α') ∧ i' < α'.length ∧ qs i = posK e [3, ri, 2, ai', 1, i'] ∧
        idx e a = cut (idx e (cpair e (θ x')).1) θ α' i' ∧
        idx e b = cut (idx e (cpair e (θ x')).1) θ α' (i' + 1)) ↔ _
      constructor
      · rintro ⟨ai', x', α', i', hφ', hi', hq, h1, h2⟩
        have hkey := posK_inj e ((valid_k3r2a1i ri ai i _).mpr ⟨ρr, _, hri, hφ,
          List.getElem?_eq_getElem (show i < (atomIt (.eq x α)).length by simpa [atomIt] using hi)⟩)
          ((valid_k3r2a1i ri ai' i' _).mpr ⟨ρr, _, hri, hφ',
          List.getElem?_eq_getElem (show i' < (atomIt (.eq x' α')).length by simpa [atomIt] using hi')⟩) hq
        simp only [List.cons.injEq, true_and, and_true] at hkey
        obtain ⟨rfl, rfl⟩ := hkey
        rw [hφ] at hφ'; cases hφ'
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨ai, x, α, i, hφ, hi, rfl, h1, h2⟩

end Build2

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Complete

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem child_move (ρ : blk.Assignment A) (r : A) (hI : InstNode ρ) (hr : AncIs ρ r)
    (ri : ℕ) (ρr : Rule) (hri : j.program.rules[ri]? = some ρr) (hkr : kk e r = [3, ri, 0])
    (ai : ℕ) (R : RelSym) (args : List Var) (hai : ρr.body[ai]? = some (.rel R args)) :
    FactNode (childFact ρ (posK e [3, ri, 2, ai, 0])) ∧
      MoveN ρ (childFact ρ (posK e [3, ri, 2, ai, 0])) := by
  obtain ⟨⟨hP, hIx⟩, r', hr', hts, hk, hB⟩ := id hI
  obtain rfl := ancIs_unique hr hr'
  have hd : dg e r = 0 := (ts_iff e r).mp hts
  obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai ρr _ hri hai
  set p := posK e [3, ri, 2, ai, 0]
  have hBR : BodyRel r p := (bodyAtom_iff e r p .rsym (Or.inr rfl)).mpr
    ⟨ri, ai, ρr, _, hri, hai, hkr, hd, hp1, hp2, hp3, rfl⟩
  have hFσ : FactNode (childFact ρ p) := by
    refine ⟨⟨hP, hIx⟩, p, childFact_anc ρ p, hBR.2.1, hBR.2.2, fun q hq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (hitem q).mp hq
    have hk := hit i hi
    have htk : (tk e (posK e [3, ri, 2, ai, 1, i])).kind = some .rarg := by
      rw [hk.2.2.1]; simp [atomIt, Tok.kind]
    exact hB.1 _ ⟨(inRule_iff e r _).mpr ⟨ri, hkr, hd, _, hk.1⟩, (ts_iff e _).mpr hk.2.1,
      Or.inr (Or.inr (Or.inr ((kindIs_iff e _ _).mpr htk)))⟩
  exact ⟨hFσ, Or.inr (Or.inr ⟨hI, hFσ, r, p, hr, childFact_anc ρ p, hBR,
    fun _ _ _ _ => Iff.rfl⟩)⟩

theorem vp_congr {ρ σ : blk.Assignment A} {q : A} (h : ∀ x y, VR ρ q x y ↔ VR σ q x y) :
    vp ρ q = vp σ q := by
  unfold vp
  congr 1
  funext xy
  rw [h]

/-- Facts derived at a stage are won by their points. -/
def FactWin (k : ℕ) : Prop :=
  ∀ σ : blk.Assignment A, FactNode σ → ∀ p ri ai ρr R args, AncIs σ p →
    j.program.rules[ri]? = some ρr → ρr.body[ai]? = some (.rel R args) →
    kk e p = [3, ri, 2, ai, 0] →
    (List.range args.length).map (fun i => vw e σ (posK e [3, ri, 2, ai, 1, i])) ∈
      stage j.program j.word k R → GW σ

theorem inst_win (k : ℕ) (hF : FactWin e k) (ri : ℕ) (ρr : Rule)
    (hri : j.program.rules[ri]? = some ρr) (θ : Subst) (hθ : IsWSubst j.program.univ j.word θ)
    (hb : ∀ φ ∈ ρr.body, AtomHolds j.word (stage j.program j.word k) θ φ) :
    GW (instPt e ri ρr θ) := by
  have heq : ∀ (ai : ℕ) (x : Var) (α : Pattern), ρr.body[ai]? = some (Atom.eq x α) →
      θ x = applySubst θ α := fun ai x α h => (hb _ (List.mem_of_getElem? h)).1
  have hI := instPt_node e ri ρr θ hri hθ heq
  set τ := instPt e ri ρr θ
  set r := posK (A := A) e [3, ri, 0]
  have hvr : Valid j [3, ri, 0] (.num .head ρr.head) := (valid_k3r0 ri _).mpr ⟨ρr, hri, rfl⟩
  obtain ⟨hr1, hr2, hr3⟩ := posK_spec e hvr
  have hrA : AncIs τ r := instPt_anc e ri ρr θ
  by_cases hrel : ∃ (ai : ℕ) (R : RelSym) (args : List Var), ρr.body[ai]? = some (.rel R args)
  · obtain ⟨ai, R, args, hai⟩ := hrel
    refine GW.all (instNode_univ hI) ⟨_, (child_move e τ r hI hrA ri ρr hri hr1 ai R args hai).2⟩ ?_
    intro σ hm
    rcases hm with ⟨hS, -⟩ | ⟨hF', -⟩ | ⟨-, hFσ, r', p, hr', hp, hBR, hVeq⟩
    · exact absurd hS (inst_not_start e (instNode_univ hI))
    · exact absurd hF' (inst_not_fact e (instNode_univ hI))
    · obtain rfl := ancIs_unique hr' hrA
      obtain ⟨ri', ai', ρ', φ, hri', hφ, hkr, hdr, hkp, hdp, htp, hkind⟩ :=
        (bodyAtom_iff e r p .rsym (Or.inr rfl)).mp hBR
      rw [hr1] at hkr; simp only [List.cons.injEq] at hkr; obtain ⟨-, rfl, -⟩ := hkr
      rw [hri] at hri'; cases hri'
      obtain ⟨R', args', rfl⟩ : ∃ R' args', φ = .rel R' args' := by
        cases φ with
        | eq x α => simp [atomHd, Tok.kind] at hkind
        | rel R' args' => exact ⟨R', args', rfl⟩
      apply hF σ hFσ p ri ai' ρr R' args' hp hri hφ hkp
      obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai' ρr _ hri hφ
      have hrt := (hb _ (List.mem_of_getElem? hφ)).1
      convert hrt using 1
      apply range_map_eq
      intro i hi
      have hk := hit i (by simpa [atomIt] using hi)
      have hq_item : ItemOf p (posK e [3, ri, 2, ai', 1, i]) := by
        have hpp : p = posK e [3, ri, 2, ai', 0] :=
          eq_of_kk e _ _ hdp hp2 (hkp.trans hp1.symm)
        rw [hpp]; exact (hitem _).mpr ⟨i, by simpa [atomIt] using hi, rfl⟩
      have hvw : vw e σ (posK e [3, ri, 2, ai', 1, i]) = vw e τ (posK e [3, ri, 2, ai', 1, i]) := by
        unfold vw
        rw [vp_congr (fun x y => (hVeq _ hq_item x y).symm)]
      rw [hvw]
      have htk : tk e (posK e [3, ri, 2, ai', 1, i]) = .num .rarg args'[i] := by
        rw [hk.2.2.1]; simp [atomIt]
      have hqo : VarOcc r (posK e [3, ri, 2, ai', 1, i]) :=
        ⟨(inRule_iff e r _).mpr ⟨ri, hr1, hr2, _, hk.1⟩, (ts_iff e _).mpr hk.2.1,
          Or.inr (Or.inr (Or.inr (by rw [kindIs_iff e, htk]; rfl)))⟩
      rw [(instPt_valFun e ri ρr θ hθ _ hqo).2, htk]
      rfl
  · refine GW.won ⟨hI, r, hrA, ?_⟩
    rintro ⟨p, hBR⟩
    obtain ⟨ri', ai', ρ', φ, hri', hφ, hkr, -, -, -, -, hkind⟩ :=
      (bodyAtom_iff e r p .rsym (Or.inr rfl)).mp hBR
    rw [hr1] at hkr; simp only [List.cons.injEq] at hkr; obtain ⟨-, rfl, -⟩ := hkr
    rw [hri] at hri'; cases hri'
    cases φ with
    | eq x α => simp [atomHd, Tok.kind] at hkind
    | rel R' args' => exact hrel ⟨ai', R', args', hφ⟩

end Complete

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Complete2

variable {A : Type} [Spec.L.Structure A] [Nonempty A] {j : Instance}
  (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem factWin_all : ∀ k, FactWin e k := by
  intro k
  induction k with
  | zero =>
    intro σ _ p ri ai ρr R args _ _ _ _ ht
    exact absurd ht (by simp [stage])
  | succ k ih =>
    intro σ hF p ri ai ρr R args hp hri hai hkp ht
    rcases stage_succ_cases _ _ k R _ ht with ht | ⟨ρr', hρr', hhead, θ, hθ, hb, ht⟩
    · exact ih σ hF p ri ai ρr R args hp hri hai hkp ht
    obtain ⟨ri', hri'⟩ := List.mem_iff_getElem?.mp hρr'
    have hτ := inst_win e k ih ri' ρr' hri' θ hθ hb
    have heq : ∀ (ai : ℕ) (x : Var) (α : Pattern), ρr'.body[ai]? = some (Atom.eq x α) →
        θ x = applySubst θ α := fun ai x α h => (hb _ (List.mem_of_getElem? h)).1
    have hIτ := instPt_node e ri' ρr' θ hri' hθ heq
    set τ := instPt e ri' ρr' θ
    set r := posK (A := A) e [3, ri', 0]
    have hvr : Valid j [3, ri', 0] (.num .head ρr'.head) := (valid_k3r0 ri' _).mpr ⟨ρr', hri', rfl⟩
    obtain ⟨hr1, hr2, hr3⟩ := posK_spec e hvr
    obtain ⟨⟨hP, hIx⟩, p', hp', htsp, hkindp, hVF⟩ := id hF
    obtain rfl := ancIs_unique hp hp'
    have hdp : dg e p = 0 := (ts_iff e p).mp htsp
    obtain ⟨hp1, hp2, hp3, hit, hitem⟩ := items_spec e ri ai ρr _ hri hai
    have hpp : p = posK e [3, ri, 2, ai, 0] := eq_of_kk e _ _ hdp hp2 (hkp.trans hp1.symm)
    subst hpp
    have hlen : args.length = ρr'.headArgs.length := by
      have := congrArg List.length ht; simpa using this
    have hfi : ∀ i (hi : i < args.length),
        vw e σ (posK e [3, ri, 2, ai, 1, i]) = θ (ρr'.headArgs[i]'(by omega)) := by
      intro i hi
      have := congrArg (fun l => l[i]?) ht
      simpa [hi, show i < ρr'.headArgs.length by omega] using this
    refine GW.ex (fact_not_univ e hF) (Or.inr (Or.inl ⟨hF, hIτ, ?_⟩)) hτ
    refine ⟨_, r, hp, instPt_anc e ri' ρr' θ, ?_, ?_, ?_⟩
    · rw [numEq_num_iff e hP _ r htsp ((ts_iff e r).mpr hr2) (hp3.trans rfl) hr3, hhead]
    · rw [count_match e hIx (ItemOf (posK e [3, ri, 2, ai, 0])) (HArg r) args.length
        ρr'.headArgs.length (fun q hq => itemOf_run e _ q ⟨htsp, hkindp⟩ hq)
        (fun i => by
          have := itemIdx e (posK e [3, ri, 2, ai, 0]) ri ai ρr _ hri hai hp1 hp2 i
          simpa [atomIt] using this)
        (hArg_run r) (hargIdx e r ri' ρr' hri' hr1 hr2)]
      exact hlen
    · intro q q' c hq hq' hx1 hx2 x y x' y' hv1 hv2
      obtain ⟨i, hi, rfl⟩ := (hitem q).mp hq
      obtain ⟨ri'', ρ'', i', xn, hri'', hxn, hrk, -, hq'k, hq'0, hq't⟩ := (hArg_iff e r q').mp hq'
      rw [hr1] at hrk; simp only [List.cons.injEq] at hrk; obtain ⟨-, rfl, -⟩ := hrk
      rw [hri'] at hri''; cases hri''
      rw [ixPin_iff e hIx] at hx1 hx2
      have hk := hit i hi
      rw [hk.1] at hx1; rw [hq'k] at hx2
      simp only [lastKey, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.getD_some] at hx1 hx2
      have hii : i' = i := by omega
      subst hii
      have hi' : i' < args.length := by simpa [atomIt] using hi
      have hVq := hVF _ hq
      have hw1 := vw_eq e hVq x y hv1
      rw [instPt_val] at hv2
      obtain ⟨hqo, hc⟩ := hv2
      obtain ⟨hf2, hw2⟩ := cpair_spec e (hθ.2 (tk e q').val)
      rw [← hc] at hf2 hw2
      obtain ⟨-, hf1, -⟩ := vp_spec hVq
      have hf1' : FPair x y := by
        obtain ⟨-, -, hu⟩ := vp_spec hVq
        obtain ⟨rfl, rfl⟩ := hu x y hv1
        exact hf1
      rw [wEq_fpair_iff e hP x y x' y' hf1' hf2, ← hw1, hfi i' hi', hw2, hq't]
      have := (List.getElem?_eq_some_iff.mp hxn).2
      rw [this]
      rfl

/-- The start point. -/
def startPt : blk.Assignment A := fun b =>
  match b with
  | .plus => fun xs => cPlus e (xs 0) (xs 1) (xs 2)
  | .ix => fun xs => cIx e (xs 0) (xs 1)
  | .val => fun _ => False
  | .piece => fun _ => False
  | .anc => fun xs => xs 0 = posK e [2]

theorem startPt_node (hB : j.program.IsBooleanProgram) : StartNode (startPt e) := by
  obtain ⟨h1, h2, h3⟩ := posK_spec (A := A) e ((valid_k2 (j := j) _).mpr rfl)
  exact ⟨⟨cPlus_pin e, cIx_pin e⟩, (boolProg_iff e (cPlus_pin e) (cIx_pin e)).mpr hB,
    posK e [2], ⟨rfl, fun _ h => h⟩, (ansTok_iff e _).mpr ⟨h1, h2⟩⟩

theorem start_win (hB : j.program.IsBooleanProgram) :
    ∀ k, [] ∈ stage j.program j.word k j.program.ans → GW (startPt e) := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (by simp [stage])
  | succ k ih =>
    intro ht
    rcases stage_succ_cases _ _ k _ _ ht with ht | ⟨ρr, hρr, hhead, θ, hθ, hb, ht⟩
    · exact ih ht
    obtain ⟨ri, hri⟩ := List.mem_iff_getElem?.mp hρr
    have hτ := inst_win e k (factWin_all e k) ri ρr hri θ hθ hb
    have heq : ∀ (ai : ℕ) (x : Var) (α : Pattern), ρr.body[ai]? = some (Atom.eq x α) →
        θ x = applySubst θ α := fun ai x α h => (hb _ (List.mem_of_getElem? h)).1
    have hIτ := instPt_node e ri ρr θ hri hθ heq
    have hvr : Valid j [3, ri, 0] (.num .head ρr.head) := (valid_k3r0 ri _).mpr ⟨ρr, hri, rfl⟩
    obtain ⟨hr1, hr2, hr3⟩ := posK_spec (A := A) e hvr
    obtain ⟨ha1, ha2, ha3⟩ := posK_spec (A := A) e ((valid_k2 (j := j) _).mpr rfl)
    have hS := startPt_node e hB
    have hnil : ρr.headArgs = [] := by
      have := congrArg List.length ht; simp at this
      exact List.eq_nil_of_length_eq_zero this.symm
    refine GW.ex (start_not_univ e hS) (Or.inl ⟨hS, hIτ, ?_⟩) hτ
    refine ⟨posK e [3, ri, 0], posK e [2], instPt_anc e ri ρr θ, (ansTok_iff e _).mpr ⟨ha1, ha2⟩,
      ?_, ?_⟩
    · rw [numEq_num_iff e hS.1.1 _ _ ((ts_iff e _).mpr ha2) ((ts_iff e _).mpr hr2) ha3 hr3, hhead]
    · rintro ⟨q, hq⟩
      obtain ⟨ri', ρ', i, x, hri', hx, hrk, -⟩ := (hArg_iff e _ q).mp hq
      rw [hr1] at hrk; simp only [List.cons.injEq] at hrk; obtain ⟨-, rfl, -⟩ := hrk
      rw [hri] at hri'; cases hri'
      rw [hnil] at hx; simp at hx

end Complete2

end FCD
