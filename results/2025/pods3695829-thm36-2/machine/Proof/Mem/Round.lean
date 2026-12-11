import Proof.Mem.Bits

/-!
# Membership in PSPACE: one round of the game
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

variable (Q : Param) (a : Instance)

/-- The existential player wins from a state. -/
def Win (st : St) : Prop :=
  match st.1 with
  | some b => b = true
  | none => WinP Q a st.2.1 st.2.2.1 st.2.2.2

/-- The invariant of the undecided states. -/
structure InvU (L : List Fact) (B : List ℕ) (P : List Fact) : Prop where
  hL : ∀ f ∈ L, InBase Q a.db f ∧ f ∉ P
  hP : ∀ f ∈ P, InBase Q a.db f
  nd : P.Nodup
  len : B.length = (bf a).length
  lt : ∀ n ∈ B, n < 2 ^ Len a

theorem length_rv_le {σ : Rule} (hσ : σ ∈ rl Q) : (rv σ).length ≤ Vm Q :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun σ => (rv σ).length) hσ)

theorem length_body_le {σ : Rule} (hσ : σ ∈ rl Q) : σ.body.length ≤ bm Q :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun σ : Rule => σ.body.length) hσ)

theorem getD_rawRules {i : ℕ} (hi : i < Rn Q) :
    (rawRules Q).getD i ((0, []), [], []) = rawR ((rl Q)[i]'hi) := by
  have hi' : i < (rl Q).length := hi
  rw [List.getD_eq_getElem _ _ (by simp [rawRules]; exact hi')]
  simp only [rawRules, List.getElem_map]
  rfl

theorem instR_rawA (vs vals : List ℕ) (b : RAtom) :
    instR vs vals (rawA b) = b.inst fun v => vals.getD (vs.idxOf v) 0 := rfl

theorem inst_congr {g g' : ℕ → ℕ} {b : RAtom} (h : ∀ v ∈ b.vars, g v = g' v) :
    b.inst g = b.inst g' := by
  simp only [RAtom.inst, Fact.mk.injEq, true_and]
  exact List.map_congr_left h

theorem W_ge : Rn Q + Vm Q * Len a ≤ W Q a ∧ (bagL a).length * Len a ≤ W Q a := by
  have := length_bagL_le a
  have : (bagL a).length * Len a ≤ Len a * Len a := Nat.mul_le_mul_right _ this
  unfold W; constructor <;> omega

/-! ### Expansion -/

theorem expand_spec {x : List Bool} {β : Fact} {B : List ℕ} {P : List Fact}
    (h : (expand Q a x β B P).1 = none) :
    ∃ σ ∈ Q.program, ∃ g : ℕ → ℕ, (∀ v ∈ rv σ, g v ∈ domL a) ∧ σ.head.inst g = β ∧
      (∀ f ∈ σ.body.map (RAtom.inst g), f ∉ β :: P) ∧
      expand Q a x β B P = (none, σ.body.map (RAtom.inst g), B, β :: P) ∧
      σ.body.length ≤ bm Q := by
  unfold expand at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨⟨hi, hval⟩, hhead⟩, hnr⟩ := hok
    set σ := (rl Q)[rIdx Q x]'hi with hσdef
    have hσ : σ ∈ rl Q := List.getElem_mem _
    rw [getD_rawRules Q hi] at hval hhead hnr ⊢
    simp only [rawR, ← hσdef, List.map_map] at hval hhead hnr ⊢
    set vals := (hIdx Q x (Len a)).map fun c => (domL a).getD c 0
    have hlenhs : (hIdx Q x (Len a)).length = Vm Q := by simp [hIdx]
    refine ⟨σ, (mem_rl Q).1 hσ, fun v => vals.getD ((rv σ).idxOf v) 0, ?_, ?_, ?_, ?_,
      length_body_le Q hσ⟩
    · intro v hv
      have hidx : (rv σ).idxOf v < (rv σ).length := List.idxOf_lt_length_of_mem hv
      have hlt := length_rv_le Q hσ
      have hc := hval ((hIdx Q x (Len a))[(rv σ).idxOf v]'(by omega)) (by
        rw [List.mem_iff_getElem]
        exact ⟨(rv σ).idxOf v, by simp; omega, by simp⟩)
      show vals.getD _ 0 ∈ domL a
      rw [List.getD_eq_getElem _ _ (by simp [vals]; omega)]
      simp only [vals, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hc]
      exact List.getElem_mem _
    · rw [← instR_rawA]; exact hhead
    · intro f hf
      have := hnr f (by simpa [Function.comp_def, instR_rawA] using hf)
      exact this
    · simp [Function.comp_def, instR_rawA]

/-- The bits choosing the rule of index `i` and the values `cs` of the variables. -/
noncomputable def expBits (i : ℕ) (cs : List ℕ) : List Bool :=
  ind1 (Rn Q) i ++ (cs.map (ind1 (Len a))).flatten ++
    List.replicate (W Q a - Rn Q - Vm Q * Len a) false

theorem expand_of_choice (σ : Rule) (hσ : σ ∈ Q.program) (g : ℕ → ℕ)
    (hg : ∀ v ∈ rv σ, g v ∈ domL a) (β : Fact) (B : List ℕ) (P : List Fact)
    (hhead : σ.head.inst g = β) (hnr : ∀ f ∈ σ.body.map (RAtom.inst g), f ∉ β :: P) :
    ∃ x, x.length = W Q a ∧ expand Q a x β B P = (none, σ.body.map (RAtom.inst g), B, β :: P) := by
  have hσ' : σ ∈ rl Q := (mem_rl Q).2 hσ
  set i := (rl Q).idxOf σ
  have hi : i < Rn Q := List.idxOf_lt_length_of_mem hσ'
  have hσi : (rl Q)[i]'hi = σ := List.getElem_idxOf hi
  set cs : List ℕ := (List.range (Vm Q)).map fun j =>
    if hj : j < (rv σ).length then (domL a).idxOf (g ((rv σ)[j])) else 0
  have hlen1 := one_le_len a
  have hdom := length_domL_le a
  have hcs : ∀ c ∈ cs, c < Len a := by
    intro c hc
    simp only [cs, List.mem_map, List.mem_range] at hc
    obtain ⟨j, -, rfl⟩ := hc
    split_ifs with hj
    · have := List.idxOf_lt_length_of_mem (hg _ (List.getElem_mem hj)); omega
    · omega
  have hW := W_ge Q a
  refine ⟨expBits Q a i cs, ?_, ?_⟩
  · simp only [expBits, List.length_append, List.length_replicate, length_ind1 hi,
      List.length_flatten, List.map_map]
    have : (cs.map ((List.length) ∘ ind1 (Len a))).sum = Vm Q * Len a := by
      rw [List.map_congr_left (g := fun _ => Len a) (fun c hc => by
        simp [Function.comp_def, length_ind1 (hcs c hc)])]
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
      simp [cs]
    simp only [Function.comp_def] at this ⊢
    rw [this]
    omega
  · have hr : rIdx Q (expBits Q a i cs) = i := by
      simp only [rIdx, expBits, List.append_assoc]
      rw [List.take_left' (length_ind1 hi), choice_ind1]
    have hh : hIdx Q (expBits Q a i cs) (Len a) = cs := by
      simp only [hIdx]
      apply List.ext_getElem (by simp [cs])
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have := slot_flatten (pre := ind1 (Rn Q) i) (ws := cs.map (ind1 (Len a)))
        (pad := List.replicate (W Q a - Rn Q - Vm Q * Len a) false) (L := Len a) (j := j)
        (fun w hw => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw; exact length_ind1 (hcs c hc))
        (by simp [cs] at h1 ⊢; omega)
      rw [length_ind1 hi] at this
      simp only [expBits]
      rw [this]
      simp [choice_ind1]
    unfold expand
    simp only [hr, hh, getD_rawRules Q hi, hσi, rawR, List.map_map]
    -- the decoded substitution agrees with `g` on the variables of `σ`
    have hagree : ∀ v ∈ rv σ, (cs.map fun c => (domL a).getD c 0).getD ((rv σ).idxOf v) 0 = g v := by
      intro v hv
      have hidx : (rv σ).idxOf v < (rv σ).length := List.idxOf_lt_length_of_mem hv
      have hlt := length_rv_le Q hσ'
      rw [List.getD_eq_getElem _ _ (by simp [cs]; omega)]
      simp only [cs, List.getElem_map, List.getElem_range, dif_pos hidx, List.getElem_idxOf]
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (hg v hv)), List.getElem_idxOf]
    have hatom : ∀ b ∈ σ.atoms, b.inst (fun v => (cs.map fun c => (domL a).getD c 0).getD
        ((rv σ).idxOf v) 0) = b.inst g := by
      intro b hb
      exact inst_congr fun v hv => hagree v ((mem_rv).2 ⟨b, hb, hv⟩)
    have hbody : σ.body.map (instR (rv σ) (cs.map fun c => (domL a).getD c 0) ∘ rawA) =
        σ.body.map (RAtom.inst g) := by
      apply List.map_congr_left
      intro b hb
      simp only [Function.comp_apply, instR_rawA]
      exact hatom b (List.mem_cons_of_mem _ hb)
    rw [hbody, if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨⟨⟨hi, ?_⟩, ?_⟩, hnr⟩
    · intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_take] at hj
      simp only [List.getElem_take, cs, List.getElem_map, List.getElem_range]
      rw [dif_pos (by omega)]
      exact List.idxOf_lt_length_of_mem (hg _ (List.getElem_mem _))
    · rw [instR_rawA, hatom σ.head (by simp [Rule.atoms])]; exact hhead

/-! ### Splitting -/

/-- The bits writing the multiplicities `B1`. -/
noncomputable def splitBits (B1 : List ℕ) : List Bool :=
  (B1.map (bitsOf (Len a))).flatten ++ List.replicate (W Q a - B1.length * Len a) false

theorem bDec_splitBits (B1 : List ℕ) (hB1 : ∀ n ∈ B1, n < 2 ^ Len a) :
    bDec (splitBits Q a B1) (Len a) B1.length = B1 := by
  apply List.ext_getElem (by simp [bDec])
  intro j h1 h2
  simp only [bDec, List.getElem_map, List.getElem_range]
  have := slot_flatten (pre := []) (ws := B1.map (bitsOf (Len a)))
    (pad := List.replicate (W Q a - B1.length * Len a) false) (L := Len a) (j := j)
    (fun w hw => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw; exact length_bitsOf _ _)
    (by simpa using h2)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
  simp only [splitBits]
  rw [this, List.getElem_map, binaryValue_bitsOf _ _ (hB1 _ (List.getElem_mem _))]

theorem length_splitBits (B1 : List ℕ) (hB1 : B1.length = (bagL a).length) :
    (splitBits Q a B1).length = W Q a := by
  have hW := W_ge Q a
  simp only [splitBits, List.length_append, List.length_flatten, List.map_map,
    List.length_replicate]
  rw [List.map_congr_left (g := fun _ => Len a) (fun c _ => by
    simp [Function.comp_def, length_bitsOf])]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, hB1]
  omega

theorem length_bagL_eq : (bagL a).length = (bf a).length := by simp [bf]

/-! ### The invariant and the potential -/

/-- Lists of length at most `n` over `S`. -/
def listsUpTo (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => insert [] ((S ×ˢ listsUpTo S n).image fun p => p.1 :: p.2)

theorem mem_listsUpTo (S : Finset ℕ) : ∀ (n : ℕ) (l : List ℕ),
    l.length ≤ n → (∀ c ∈ l, c ∈ S) → l ∈ listsUpTo S n
  | 0, l, h, _ => by simp at h; simp [listsUpTo, h]
  | n + 1, [], _, _ => by simp [listsUpTo]
  | n + 1, c :: l, h, hS => by
    simp only [listsUpTo, Finset.mem_insert, Finset.mem_image, Finset.mem_product]
    refine Or.inr ⟨(c, l), ⟨hS c (by simp), mem_listsUpTo S n l (by simp at h; omega)
      (fun d hd => hS d (by simp [hd]))⟩, rfl⟩

theorem card_listsUpTo (S : Finset ℕ) : ∀ n, (listsUpTo S n).card ≤ (S.card + 1) ^ n
  | 0 => by simp [listsUpTo]
  | n + 1 => by
    simp only [listsUpTo]
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := S ×ˢ listsUpTo S n) (f := fun p => p.1 :: p.2)
    rw [Finset.card_product] at h1
    have h2 := card_listsUpTo S n
    have h3 : S.card * (listsUpTo S n).card ≤ S.card * (S.card + 1) ^ n :=
      Nat.mul_le_mul_left _ h2
    have h4 : 1 ≤ (S.card + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

/-- A finite set containing every fact of `base(D, Σ)`. -/
noncomputable def baseFin : Finset Fact :=
  (preds Q).toFinset.biUnion fun p =>
    (listsUpTo (domL a).toFinset (Am Q)).image fun l => (⟨p, l⟩ : Fact)

theorem mem_baseFin {f : Fact} (hf : InBase Q a.db f) : f ∈ baseFin Q a := by
  obtain ⟨⟨σ, hσ, b, hb, hp, hn⟩, hdom⟩ := hf
  simp only [baseFin, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image]
  refine ⟨f.pred, (mem_preds_iff Q).2 ⟨_, σ, hσ, b, hb, hp, hn⟩, f.args, ?_, rfl⟩
  apply mem_listsUpTo
  · rw [← hn]
    have hσ' := (mem_rl Q).2 hσ
    apply List.le_sum_of_mem
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨σ, hσ', b, hb, rfl⟩
  · intro c hc; rw [List.mem_toFinset]; exact (mem_domL a).2 (hdom c hc)

theorem card_baseFin : (baseFin Q a).card ≤ (preds Q).length * (Len a + 1) ^ Am Q := by
  refine (Finset.card_biUnion_le).trans ?_
  have h : ∀ p ∈ (preds Q).toFinset, ((listsUpTo (domL a).toFinset (Am Q)).image
      fun l => (⟨p, l⟩ : Fact)).card ≤ (Len a + 1) ^ Am Q := by
    intro p _
    refine Finset.card_image_le.trans ((card_listsUpTo _ _).trans ?_)
    apply Nat.pow_le_pow_left
    have := List.toFinset_card_le (domL a)
    have := length_domL_le a
    omega
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- The potential: a bound on the number of rounds before the game is decided. -/
noncomputable def pot (st : St) : ℕ :=
  if st.1.isSome then 0 else
    ((baseFin Q a).card - st.2.2.2.length) * (bm Q + 1) + st.2.1.length + 1

theorem length_P_le {L : List Fact} {B : List ℕ} {P : List Fact} (h : InvU Q a L B P) :
    P.length ≤ (baseFin Q a).card := by
  rw [← List.toFinset_card_of_nodup h.nd]
  exact Finset.card_le_card fun f hf => mem_baseFin Q a (h.hP f (List.mem_toFinset.1 hf))

/-! ### One round -/

theorem step2_nil (B : List ℕ) (P : List Fact) (x y : List Bool) :
    step2 Q a (none, [], B, P) x y = (some (B.all (· == 0)), [], B, P) := by
  simp [step2]

theorem step2_one (β : Fact) (B : List ℕ) (P : List Fact) (x y : List Bool) :
    step2 Q a (none, [β], B, P) x y = if β.pred ∈ edbL Q then
      (some (decide (β ∈ bf a) && decide (B = ind (bf a) β)), [β], B, P)
      else expand Q a x β B P := by
  simp only [step2]
  simp

theorem step2_two (β γ : Fact) (rest : List Fact) (B : List ℕ) (P : List Fact)
    (x y : List Bool) :
    step2 Q a (none, β :: γ :: rest, B, P) x y = split a x y (β :: γ :: rest) B P := by
  simp [step2]

theorem le_of_zip_all {B1 B : List ℕ} (hl : B1.length = B.length)
    (h : (B1.zip B).all (fun u => decide (u.1 ≤ u.2)) = true) (j : ℕ) (hj : j < B1.length) :
    B1[j] ≤ B[j]'(hl ▸ hj) := by
  have := List.all_eq_true.1 h (B1[j], B[j]'(hl ▸ hj))
    (List.mem_iff_getElem.2 ⟨j, by simp [hl]; omega, by simp⟩)
  simpa using this

theorem exists_W : ∃ x : List Bool, x.length = W Q a := ⟨List.replicate (W Q a) false, by simp⟩

theorem one_le_W : 1 ≤ W Q a := by unfold W; omega

theorem round_iff (hwf : WellFormed Q a) (L : List Fact) (B : List ℕ) (P : List Fact)
    (hinv : InvU Q a L B P) :
    (∃ x, x.length = W Q a ∧ ∀ y, y.length = W Q a → Win Q a (step2 Q a (none, L, B, P) x y)) ↔
      WinP Q a L B P := by
  have hW1 := one_le_W Q a
  rcases L with _ | ⟨β, _ | ⟨γ, rest⟩⟩
  · simp only [step2_nil, Win]
    rw [winP_nil Q a B P hinv.len]
    obtain ⟨x0, hx0⟩ := exists_W Q a
    exact ⟨fun ⟨x, _, h⟩ => h x0 hx0, fun h => ⟨x0, hx0, fun _ _ => h⟩⟩
  · simp only [step2_one]
    have hβP := (hinv.hL β (by simp)).2
    by_cases he : β.pred ∈ edbL Q
    · simp only [if_pos he, Win, Bool.and_eq_true, decide_eq_true_eq]
      rw [winP_edb Q a hwf β B P ((mem_edbL_iff Q).1 he) hβP]
      obtain ⟨x0, hx0⟩ := exists_W Q a
      exact ⟨fun ⟨x, _, h⟩ => h x0 hx0, fun h => ⟨x0, hx0, fun _ _ => h⟩⟩
    · simp only [if_neg he]
      rw [winP_expand Q a hwf β B P (fun h => he ((mem_edbL_iff Q).2 h)) hβP
        (hinv.hL β (by simp)).1]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨x0, hx0⟩ := exists_W Q a
        have h' := h x0 hx0
        rcases hst : (expand Q a x β B P).1 with _ | b
        · obtain ⟨σ, hσ, g, hg, hhead, hnr, heq, -⟩ := expand_spec Q a hst
          rw [heq] at h'
          exact ⟨σ, hσ, g, hg, hhead, hnr, h'⟩
        · simp only [Win, hst] at h'
          unfold expand at hst
          simp only at hst
          split_ifs at hst <;> simp_all
      · rintro ⟨σ, hσ, g, hg, hhead, hnr, hw⟩
        obtain ⟨x, hx, heq⟩ := expand_of_choice Q a σ hσ g hg β B P hhead hnr
        exact ⟨x, hx, fun _ _ => by rw [heq]; exact hw⟩
  · simp only [step2_two]
    rw [winP_split Q a β γ rest B P hinv.len]
    constructor
    · rintro ⟨x, hx, h⟩
      have hy0 := h (List.replicate (W Q a) false) (by simp)
      have hy1 := h (true :: List.replicate (W Q a - 1) false) (by simp; omega)
      have hd0 : (List.replicate (W Q a) false).headD false = false := by
        obtain ⟨k, hk⟩ : ∃ k, W Q a = k + 1 := ⟨W Q a - 1, by omega⟩
        rw [hk, List.replicate_succ]; rfl
      by_cases hok : ((bDec x (Len a) (bagL a).length).zip B).all
          (fun u => decide (u.1 ≤ u.2)) = true
      · rw [split, if_pos hok, hd0] at hy0
        rw [split, if_pos hok] at hy1
        simp only [Bool.false_eq_true, ↓reduceIte, Win, List.tail_cons] at hy0
        simp only [List.headD_cons, ↓reduceIte, Win] at hy1
        exact ⟨_, by simp [bDec, length_bagL_eq], hok, hy1, hy0⟩
      · rw [split, if_neg hok] at hy0
        simp [Win] at hy0
    · rintro ⟨B1, hB1, hok, h1, h2⟩
      have hlt : ∀ n ∈ B1, n < 2 ^ Len a := by
        intro n hn
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        exact lt_of_le_of_lt (le_of_zip_all (hB1.trans hinv.len.symm) hok j hj)
          (hinv.lt _ (List.getElem_mem _))
      have hdec := bDec_splitBits Q a B1 hlt
      rw [hB1, ← length_bagL_eq] at hdec
      refine ⟨splitBits Q a B1, length_splitBits Q a B1 (hB1.trans (length_bagL_eq a).symm),
        fun y _ => ?_⟩
      unfold split
      simp only [hdec, if_pos hok]
      split_ifs
      · simpa [Win] using h1
      · simpa [Win] using h2

theorem round_inv (L : List Fact) (B : List ℕ) (P : List Fact) (hinv : InvU Q a L B P)
    (x y : List Bool) (hst : (step2 Q a (none, L, B, P) x y).1 = none) :
    InvU Q a (step2 Q a (none, L, B, P) x y).2.1 (step2 Q a (none, L, B, P) x y).2.2.1
        (step2 Q a (none, L, B, P) x y).2.2.2 ∧
      pot Q a (step2 Q a (none, L, B, P) x y) < pot Q a (none, L, B, P) := by
  rcases L with _ | ⟨β, _ | ⟨γ, rest⟩⟩
  · simp [step2_nil] at hst
  · rw [step2_one] at hst ⊢
    split_ifs at hst ⊢ with he
    obtain ⟨σ, hσ, g, hg, hhead, hnr, heq, hbody⟩ := expand_spec Q a hst
    rw [heq]
    have hβ := hinv.hL β (by simp)
    have hinv' : InvU Q a (σ.body.map (RAtom.inst g)) B (β :: P) := by
      refine ⟨fun f hf => ⟨?_, hnr f hf⟩, ?_, List.nodup_cons.2 ⟨hβ.2, hinv.nd⟩, hinv.len,
        hinv.lt⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        refine ⟨⟨σ, hσ, b, List.mem_cons_of_mem _ hb, rfl, by simp [RAtom.inst]⟩, ?_⟩
        intro c hc
        simp only [RAtom.inst, List.mem_map] at hc
        obtain ⟨v, hv, rfl⟩ := hc
        exact (mem_domL a).1 (hg v ((mem_rv).2 ⟨b, List.mem_cons_of_mem _ hb, hv⟩))
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hβ.1
        · exact hinv.hP f hf
    refine ⟨hinv', ?_⟩
    have hM := length_P_le Q a hinv'
    simp only [List.length_cons] at hM
    simp only [pot, Option.isSome_none, Bool.false_eq_true, if_false, List.length_cons,
      List.length_map, List.length_nil]
    have h1 : (baseFin Q a).card - P.length = ((baseFin Q a).card - (P.length + 1)) + 1 := by
      omega
    rw [h1]
    nlinarith
  · rw [step2_two] at hst ⊢
    unfold split at hst ⊢
    simp only at hst ⊢
    split_ifs at hst ⊢ with hok hy
    · have hlenB1 : (bDec x (Len a) (bagL a).length).length = B.length := by
        simp [bDec, length_bagL_eq, hinv.len]
      refine ⟨⟨fun f hf => hinv.hL f (by simp at hf; simp [hf]), hinv.hP, hinv.nd,
        by simp [bDec, length_bagL_eq], fun n hn => ?_⟩, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        exact lt_of_le_of_lt (le_of_zip_all hlenB1 hok j hj) (hinv.lt _ (List.getElem_mem _))
      · simp [pot]
    · have hlenB1 : (bDec x (Len a) (bagL a).length).length = B.length := by
        simp [bDec, length_bagL_eq, hinv.len]
      refine ⟨⟨fun f hf => hinv.hL f (by simp at hf ⊢; tauto), hinv.hP, hinv.nd,
        by simp [hinv.len, bDec, length_bagL_eq], fun n hn => ?_⟩, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        simp only [List.getElem_zipWith]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (hinv.lt _ (List.getElem_mem _))
      · simp [pot]

end Mem
