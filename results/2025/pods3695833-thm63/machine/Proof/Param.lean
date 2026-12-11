import Proof.Rows
import Proof.Ball
import Proof.Children
import Proof.Member

/-! # The fixed part: implicit schema, ultrametric, implicit ultrametric tree -/

namespace ProofParam
open ProofSyms ProofBall ProofDist Problem Turing ProofTM

/-- The element `(γ, b)` of the universe (as a word: `γ ++ [b]`, reversed). -/
def E (γ : List Bool) (b : Bool) : List Bool := (γ ++ [b]).reverse

theorem E_inj {γ γ' : List Bool} {b b' : Bool} (h : E γ b = E γ' b') : γ = γ' ∧ b = b' := by
  have := List.reverse_injective h
  simpa using List.append_inj' this rfl

def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap (fun w => [w ++ [false], w ++ [true]])

theorem mem_allWords (n : ℕ) (w : List Bool) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allWords, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, ih]
    constructor
    · rintro ⟨w', hw', rfl | rfl⟩ <;> simp [hw']
    · intro hw
      rcases List.eq_nil_or_concat w with rfl | ⟨L, y, rfl⟩
      · simp at hw
      · refine ⟨L, by simpa using hw, ?_⟩
        cases y <;> simp

open Classical in
/-- `⟦I⟧`: all `(γ, 0)` for `γ` of length `n`, and `(γ, 1)` for the models `γ`. -/
noncomputable def sem (I : List Bool) : Finset (List Bool) :=
  ((allWords (nOf I)).map (E · false)).toFinset ∪
    (((allWords (nOf I)).filter (fun γ => decide (IsModel I γ))).map (E · true)).toFinset

theorem mem_sem (I e : List Bool) :
    e ∈ sem I ↔ ∃ γ b, γ.length = nOf I ∧ (b = false ∨ IsModel I γ) ∧ e = E γ b := by
  classical
  simp only [sem, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    mem_allWords, decide_eq_true_eq]
  constructor
  · rintro (⟨γ, hγ, rfl⟩ | ⟨γ, ⟨hγ, hm⟩, rfl⟩)
    · exact ⟨γ, false, hγ, Or.inl rfl, rfl⟩
    · exact ⟨γ, true, hγ, Or.inr hm, rfl⟩
  · rintro ⟨γ, b, hγ, hb, rfl⟩
    cases b
    · exact Or.inl ⟨γ, hγ, rfl⟩
    · exact Or.inr ⟨γ, ⟨hγ, hb.resolve_left (by simp)⟩, rfl⟩

/-- `id` is an ID of a ball containing `e`. -/
def IdOf (I id e : List Bool) : Prop :=
  (∃ j ≤ nOf I, id = st I (e.reverse.take j)) ∨
    id = st I (e.reverse.take (nOf I)) ++ scode (.mark (e.reverse.getLastD false))

open Classical in
noncomputable def idBall (I id : List Bool) : Finset (List Bool) := (sem I).filter (IdOf I id)

def reprs : Set (List Bool) := {I | ∃ cls n, Valid cls n ∧ I = encF cls n}

section valid
variable (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n)
include hv

theorem uniform_sem : Uniform (sem (encF cls n)) (n + 1) := by
  intro e he
  obtain ⟨γ, b, hγ, -, rfl⟩ := (mem_sem _ _).1 he
  rw [nOf_encF] at hγ
  simp [E, hγ]

theorem mem_cyl_E {γ : List Bool} {b : Bool} {δ : List Bool} :
    E γ b ∈ cyl (sem (encF cls n)) δ ↔ E γ b ∈ sem (encF cls n) ∧ δ <+: γ ++ [b] := by
  rw [mem_cyl]; simp [E]

theorem E_mem_sem_false {γ : List Bool} (hγ : γ.length = n) : E γ false ∈ sem (encF cls n) :=
  (mem_sem _ _).2 ⟨γ, false, by rw [nOf_encF, hγ], Or.inl rfl, rfl⟩

theorem idBall_st {β : List Bool} (hβ : β.length ≤ n) :
    idBall (encF cls n) (st (encF cls n) β) = cyl (sem (encF cls n)) β := by
  classical
  ext e
  simp only [idBall, Finset.mem_filter, mem_cyl]
  refine and_congr_right fun he => ?_
  obtain ⟨γ, b, hγ, -, rfl⟩ := (mem_sem _ _).1 he
  rw [nOf_encF] at hγ
  have hrev : (E γ b).reverse = γ ++ [b] := by simp [E]
  simp only [IdOf, hrev, nOf_encF]
  constructor
  · rintro (⟨j, hj, h⟩ | h)
    · rw [List.take_append_of_le_length (by omega)] at h
      have := st_inj cls n hv hβ (by simp; omega) h
      rw [this]
      exact (List.take_prefix _ _).trans (List.prefix_append _ _)
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
      exact absurd h (st_ne_leaf cls n hv β γ hβ (by omega) _)
  · intro h
    left
    exact ⟨β.length, hβ, congrArg _ (List.prefix_iff_eq_take.1 h)⟩

theorem idBall_leaf {γ : List Bool} {b : Bool} (hγ : γ.length = n)
    (hmem : E γ b ∈ sem (encF cls n)) :
    idBall (encF cls n) (st (encF cls n) γ ++ scode (.mark b)) = {E γ b} := by
  classical
  ext e
  simp only [idBall, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hid⟩
    obtain ⟨γ', b', hγ', -, rfl⟩ := (mem_sem _ _).1 he
    rw [nOf_encF] at hγ'
    have hrev : (E γ' b').reverse = γ' ++ [b'] := by simp [E]
    simp only [IdOf, hrev, nOf_encF] at hid
    rcases hid with ⟨j, hj, h⟩ | h
    · rw [List.take_append_of_le_length (by omega)] at h
      exact absurd h.symm (st_ne_leaf cls n hv _ γ (by simp; omega) (by omega) _)
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
      have hb' : (γ' ++ [b']).getLastD false = b' := by simp
      rw [hb'] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
      have := st_inj cls n hv (by omega) (by omega) h1
      subst this
      cases b <;> cases b' <;> simp_all [scode]
  · rintro rfl
    refine ⟨hmem, Or.inr ?_⟩
    have hrev : (E γ b).reverse = γ ++ [b] := by simp [E]
    rw [hrev, nOf_encF, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
    simp

theorem cyl_leaf {γ : List Bool} {b : Bool} (hγ : γ.length = n)
    (hmem : E γ b ∈ sem (encF cls n)) : cyl (sem (encF cls n)) (γ ++ [b]) = {E γ b} := by
  ext e
  rw [mem_cyl, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hp⟩
    obtain ⟨γ', b', hγ', -, rfl⟩ := (mem_sem _ _).1 he
    rw [nOf_encF] at hγ'
    have hrev : (E γ' b').reverse = γ' ++ [b'] := by simp [E]
    rw [hrev] at hp
    have := hp.eq_of_length (by simp; omega)
    obtain ⟨h1, h2⟩ := List.append_inj' this rfl
    simp at h2
    rw [h1, h2]
  · rintro rfl
    exact ⟨hmem, by simp [E]⟩

theorem cyl_nonmodel {β : List Bool} (hβ : β.length = n) (hm : ¬ IsModel (encF cls n) β) :
    cyl (sem (encF cls n)) β = {E β false} := by
  ext e
  rw [mem_cyl, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hp⟩
    obtain ⟨γ', b', hγ', hb', rfl⟩ := (mem_sem _ _).1 he
    rw [nOf_encF] at hγ'
    have hrev : (E γ' b').reverse = γ' ++ [b'] := by simp [E]
    rw [hrev] at hp
    have h1 : β = γ' := by
      rw [List.prefix_iff_eq_take] at hp
      rw [hp, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    subst h1
    rcases hb' with rfl | h
    · rfl
    · exact absurd h hm
  · rintro rfl
    exact ⟨E_mem_sem_false cls n hv hβ, by simp [E]⟩

theorem length_syms_le {β : List Bool} (hβ : β.length ≤ n) :
    (symsOfRows (rowsOf cls n β)).length ≤ (encF cls n).length := by
  have h := length_st_le cls n hv β hβ
  rw [st_eq cls n hv β hβ, length_encSyms] at h
  omega

end valid

/-- The polynomial bounding all the machines. -/
noncomputable def pT : Polynomial ℕ := 11 * Polynomial.X + 20

theorem pT_eval (k : ℕ) : pT.eval k = 11 * k + 20 := by simp [pT]

/-- The specification of `Children` on one ID (from `AdmitsImplicitUltrametricTree`). -/
def ChildSpec (I id : List Bool) : Prop :=
  let x := (pairWord I id).map ProofChildren.Children.inputAlphabet.symm
  (∀ t c c', runAt ProofChildren.Children.tm x t = some c →
      runAt ProofChildren.Children.tm x (t + 1) = some c' → outputWord c <+: outputWord c') ∧
  (∀ t c, runAt ProofChildren.Children.tm x t = some c → ¬ IsHalted c →
      ∃ t' c', t < t' ∧ t' ≤ t + pT.eval I.length ∧ runAt ProofChildren.Children.tm x t' = some c' ∧
        (IsHalted c' ∨ (itemsAt ProofChildren.Children c).length <
          (itemsAt ProofChildren.Children c').length)) ∧
  (∃ t c, runAt ProofChildren.Children.tm x t = some c ∧ IsHalted c ∧
      ((itemsAt ProofChildren.Children c).map (idBall I)).Nodup ∧
      ∀ B', B' ∈ (itemsAt ProofChildren.Children c).map (idBall I) ↔
        IsChildBall u (sem I) (idBall I id) B')

theorem childSpec_of_run (I id : List Bool) (T : ℕ) (c : ProofChildren.Cfg)
    (hrun : run ProofChildren.childM T ⟨some ProofChildren.CL.discard,
      ((none, none, none, .start) : ProofChildren.CS),
      ProofChildren.cstk (pairWord I id) [] [] [] []⟩ = some c)
    (hl : c.l = none) (hT : T ≤ pT.eval I.length)
    (hfin : ((outputItems (c.stk ProofChildren.CK.out).reverse).map (idBall I)).Nodup ∧
      ∀ B', B' ∈ (outputItems (c.stk ProofChildren.CK.out).reverse).map (idBall I) ↔
        IsChildBall u (sem I) (idBall I id) B') : ChildSpec I id := by
  have hrun' : runAt ProofChildren.Children.tm
      ((pairWord I id).map ProofChildren.Children.inputAlphabet.symm) T = some c := by
    rw [ProofChildren.runAt_Children]; exact hrun
  obtain ⟨h1, h2⟩ := enum_conditions ProofChildren.Children _ (pT.eval I.length)
    ProofChildren.childM_onlyPushes T c hrun' hl hT
  refine ⟨h1, h2, T, c, hrun', hl, ?_⟩
  rw [ProofChildren.itemsAt_Children]
  exact hfin

section valid2
variable (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n)
include hv

theorem two_children {δ : List Bool}
    (h0 : (cyl (sem (encF cls n)) (δ ++ [false])).Nonempty)
    (h1 : (cyl (sem (encF cls n)) (δ ++ [true])).Nonempty) :
    [cyl (sem (encF cls n)) (δ ++ [false]), cyl (sem (encF cls n)) (δ ++ [true])].Nodup ∧
    ∀ B', B' ∈ [cyl (sem (encF cls n)) (δ ++ [false]), cyl (sem (encF cls n)) (δ ++ [true])] ↔
      IsChildBall u (sem (encF cls n)) (cyl (sem (encF cls n)) δ) B' := by
  refine ⟨?_, fun B' => ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro heq
    obtain ⟨e, he⟩ := h0
    have he' := heq ▸ he
    rw [mem_cyl] at he he'
    rcases prefix_comparable he.2 he'.2 with h | h <;>
      · have := h.eq_of_length (by simp); simp at this
  · rw [isChildBall_cyl_iff (uniform_sem cls n hv) h0 h1]
    simp

theorem childSpec_st (β : List Bool) (hβ : β.length ≤ n) :
    ChildSpec (encF cls n) (st (encF cls n) β) := by
  set I := encF cls n with hI
  have hIl : I.length = (encF cls n).length := by rw [hI]
  have hlen := length_syms_le cls n hv hβ
  rw [symsOfRows_rowsOf] at hlen
  rcases Nat.lt_or_ge β.length n with hlt | hge
  · obtain ⟨k, hk⟩ : ∃ k, n - β.length = k + 1 := ⟨n - β.length - 1, by omega⟩
    set rest : List Sym := (List.replicate k Ent.Z).map .ent ++ β.map .mark ++
      .eoh :: clauseSyms cls β with hrest
    have hid : st I β = encSyms (.ent .Z :: rest) := by
      rw [hI, st_eq cls n hv β hβ, symsOfRows_rowsOf, hk, List.replicate_succ]
      simp [hrest]
    obtain ⟨T, c, hrun, hl, hT, hout⟩ := ProofChildren.children_internal I .Z rest
    refine childSpec_of_run I _ T c (by rw [hid]; exact hrun) hl ?_ ?_
    · rw [pT_eval]
      simp only [hk, List.length_append, List.length_map, List.length_replicate,
        List.length_cons] at hlen
      simp only [hrest, List.length_append, List.length_map, List.length_replicate,
        List.length_cons] at hT
      omega
    · rw [hout, ← hid, ProofTM.outputItems_two, ← st_append, ← st_append]
      simp only [List.map_cons, List.map_nil]
      rw [idBall_st cls n hv (by simp; omega), idBall_st cls n hv (by simp; omega),
        idBall_st cls n hv hβ]
      have hne : ∀ b : Bool, (cyl (sem I) (β ++ [b])).Nonempty := by
        intro b
        refine ⟨E (β ++ [b] ++ List.replicate k false) false, ?_⟩
        rw [mem_cyl_E cls n hv]
        refine ⟨E_mem_sem_false cls n hv (by simp; omega), ?_⟩
        exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      exact two_children cls n hv (hne false) (hne true)
  · have hβn : β.length = n := le_antisymm hβ hge
    have hid : st I β = encSyms (β.map .mark ++ .eoh :: clauseSyms cls β) := by
      rw [hI, st_eq cls n hv β hβ, symsOfRows_rowsOf, hβn, Nat.sub_self]
      simp
    obtain ⟨T, c, hrun, hl, hT, hout⟩ := ProofChildren.children_hdr I β (clauseSyms cls β)
    refine childSpec_of_run I _ T c (by rw [hid]; exact hrun) hl ?_ ?_
    · rw [pT_eval]
      simp only [hβn, Nat.sub_self, List.replicate_zero, List.map_nil, List.nil_append,
        List.length_append, List.length_map, List.length_cons] at hlen
      omega
    · rw [hout]
      by_cases hcs : clauseSyms cls β = []
      · have hmodel : IsModel I β :=
          (isModel_iff cls n hv β hβn).2 ((clauseSyms_eq_nil_iff cls β).1 hcs)
        have hmem : ∀ b, E β b ∈ sem I := fun b =>
          (mem_sem _ _).2 ⟨β, b, by rw [hI, nOf_encF, hβn], by cases b <;> simp [hmodel], rfl⟩
        simp only [hcs, if_true]
        rw [ProofTM.outputItems_two]
        have he : ∀ b : Bool, encSyms (β.map .mark ++ [.eoh, .mark b]) =
            st I β ++ scode (.mark b) := by
          intro b; rw [hid, hcs]; simp [encSyms]
        simp only [List.map_cons, List.map_nil, he]
        rw [idBall_leaf cls n hv hβn (hmem false), idBall_leaf cls n hv hβn (hmem true),
          idBall_st cls n hv hβ, ← cyl_leaf cls n hv hβn (hmem false),
          ← cyl_leaf cls n hv hβn (hmem true)]
        refine two_children cls n hv ?_ ?_
        · rw [cyl_leaf cls n hv hβn (hmem false)]; simp
        · rw [cyl_leaf cls n hv hβn (hmem true)]; simp
      · simp only [hcs, if_false, ProofTM.outputItems_nil, List.map_nil, List.nodup_nil,
          List.not_mem_nil, false_iff, true_and]
        have hnm : ¬ IsModel I β := fun h =>
          hcs ((clauseSyms_eq_nil_iff cls β).2 ((isModel_iff cls n hv β hβn).1 h))
        rw [idBall_st cls n hv hβ, cyl_nonmodel cls n hv hβn hnm]
        exact fun B' => not_isChildBall_singleton _ _ B'

theorem childSpec_leaf (γ : List Bool) (b : Bool) (hγ : γ.length = n)
    (hmem : E γ b ∈ sem (encF cls n)) :
    ChildSpec (encF cls n) (st (encF cls n) γ ++ scode (.mark b)) := by
  set I := encF cls n with hI
  have hIl : I.length = (encF cls n).length := by rw [hI]
  have hlen := length_syms_le cls n hv hγ.le
  rw [symsOfRows_rowsOf] at hlen
  have hid : st I γ ++ scode (.mark b) =
      encSyms (γ.map .mark ++ .eoh :: (clauseSyms cls γ ++ [.mark b])) := by
    rw [hI, st_eq cls n hv γ hγ.le, symsOfRows_rowsOf, hγ, Nat.sub_self]
    simp [encSyms]
  obtain ⟨T, c, hrun, hl, hT, hout⟩ :=
    ProofChildren.children_hdr I γ (clauseSyms cls γ ++ [.mark b])
  refine childSpec_of_run I _ T c (by rw [hid]; exact hrun) hl ?_ ?_
  · rw [pT_eval]
    simp only [hγ, Nat.sub_self, List.replicate_zero, List.map_nil, List.nil_append,
      List.length_append, List.length_map, List.length_cons] at hlen
    omega
  · rw [hout]
    simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, if_false,
      ProofTM.outputItems_nil, List.map_nil, List.nodup_nil, List.not_mem_nil, false_iff, true_and]
    rw [idBall_leaf cls n hv hγ hmem]
    exact fun B' => not_isChildBall_singleton _ _ B'

def MemSpec (I id : List Bool) : Prop :=
  ∃ out : List (ProofMember.Member.tm.Γ ProofMember.Member.tm.k₁),
    Nonempty (TM2OutputsInTime ProofMember.Member.tm
      ((pairWord I id).map ProofMember.Member.inputAlphabet.symm) (some out) (pT.eval I.length)) ∧
    out.map ProofMember.Member.outputAlphabet ∈ idBall I id

theorem memSpec_st (β : List Bool) (hβ : β.length ≤ n) :
    MemSpec (encF cls n) (st (encF cls n) β) := by
  set I := encF cls n with hI
  have hIl : I.length = (encF cls n).length := by rw [hI]
  have hlen := length_syms_le cls n hv hβ
  rw [symsOfRows_rowsOf] at hlen
  have hid : st I β = encSyms ((List.replicate (n - β.length) Ent.Z).map .ent ++ β.map .mark ++
      .eoh :: clauseSyms cls β) := by
    rw [hI, st_eq cls n hv β hβ, symsOfRows_rowsOf]
  obtain ⟨out, hout, hval⟩ := ProofMember.member_run I (List.replicate (n - β.length) Ent.Z) β
    .eoh rfl (clauseSyms cls β)
  refine ⟨out, ?_, ?_⟩
  · rw [hid]
    refine outputsInTime_mono hout ?_
    rw [pT_eval]
    simp only [List.length_append, List.length_map, List.length_replicate,
      List.length_cons] at hlen ⊢
    omega
  · rw [hval, idBall_st cls n hv hβ]
    have hb : decide ((clauseSyms cls β).getLastD Sym.eoh = Sym.mark true) = false := by
      simpa using clauseSyms_last cls β
    rw [hb, List.length_replicate]
    have : (β ++ List.replicate (n - β.length) false ++ [false]).reverse =
        E (β ++ List.replicate (n - β.length) false) false := rfl
    rw [this, mem_cyl_E cls n hv]
    exact ⟨E_mem_sem_false cls n hv (by simp; omega),
      (List.prefix_append _ _).trans (List.prefix_append _ _)⟩

theorem memSpec_leaf (γ : List Bool) (b : Bool) (hγ : γ.length = n)
    (hmem : E γ b ∈ sem (encF cls n)) :
    MemSpec (encF cls n) (st (encF cls n) γ ++ scode (.mark b)) := by
  set I := encF cls n with hI
  have hIl : I.length = (encF cls n).length := by rw [hI]
  have hlen := length_syms_le cls n hv hγ.le
  rw [symsOfRows_rowsOf] at hlen
  have hid : st I γ ++ scode (.mark b) = encSyms (([] : List Ent).map .ent ++ γ.map .mark ++
      .eoh :: (clauseSyms cls γ ++ [.mark b])) := by
    rw [hI, st_eq cls n hv γ hγ.le, symsOfRows_rowsOf, hγ, Nat.sub_self]
    simp [encSyms]
  obtain ⟨out, hout, hval⟩ := ProofMember.member_run I [] γ .eoh rfl (clauseSyms cls γ ++ [.mark b])
  refine ⟨out, ?_, ?_⟩
  · rw [hid]
    refine outputsInTime_mono hout ?_
    rw [pT_eval]
    simp only [hγ, Nat.sub_self, List.replicate_zero, List.map_nil, List.nil_append,
      List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen ⊢
    omega
  · rw [hval, idBall_leaf cls n hv hγ hmem, Finset.mem_singleton]
    cases b <;> simp [E]

end valid2

theorem admits : AdmitsImplicitUltrametricTree reprs sem u := by
  refine ⟨idBall, ProofMember.Root, ProofChildren.Children, ProofMember.Member, pT, ?_⟩
  rintro I ⟨cls, n, hv, rfl⟩
  refine ⟨⟨_, outputsInTime_mono (ProofMember.root_run _) (by rw [pT_eval]; omega), ?_⟩, ?_⟩
  · rw [ProofMember.root_out]
    have := idBall_st cls n hv (β := []) (by simp)
    simp only [st, List.foldl_nil] at this
    rw [this]
    ext e; simp [mem_cyl]
  · intro id hball
    obtain ⟨e, he⟩ := ball_nonempty hball
    classical
    simp only [idBall, Finset.mem_filter] at he
    obtain ⟨hes, hid⟩ := he
    obtain ⟨γ, b, hγ, hb, rfl⟩ := (mem_sem _ _).1 hes
    rw [nOf_encF] at hγ
    have hrev : (E γ b).reverse = γ ++ [b] := by simp [E]
    simp only [IdOf, hrev, nOf_encF] at hid
    rcases hid with ⟨j, hj, rfl⟩ | rfl
    · rw [List.take_append_of_le_length (by omega)]
      exact ⟨childSpec_st cls n hv _ (by simp; omega), memSpec_st cls n hv _ (by simp; omega)⟩
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hb' : (γ ++ [b]).getLastD false = b := by simp
      rw [hb']
      exact ⟨childSpec_leaf cls n hv γ b hγ hes, memSpec_leaf cls n hv γ b hγ hes⟩

/-- The fixed part. -/
noncomputable def param : Problem.Param where
  U := Set.univ
  reprs := reprs
  sem := sem
  u := u
  U_infinite := Set.infinite_univ
  u_ultrametric := u_ultrametric
  sem_subset := fun _ _ => by simp
  sem_nonempty := by
    rintro I ⟨cls, n, hv, rfl⟩
    exact ⟨_, E_mem_sem_false cls n hv (γ := List.replicate n false) (by simp)⟩
  u_polyTime := dist_polyTime
  admits_tree := admits

end ProofParam
