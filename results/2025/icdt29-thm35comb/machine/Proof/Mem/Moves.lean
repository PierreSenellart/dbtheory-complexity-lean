import Proof.Mem.Code

/-!
# Moves realizing rule applications and facts
-/

open Problem ProofBasic

namespace Mem

/-- The instance fits in the parameters of `n`. -/
structure Fits (n : ℕ) (I : Instance) : Prop where
  word : I.word.length ≤ n
  rules : I.program.rules.length ≤ n
  body : ∀ r ∈ I.program.rules, r.body.length ≤ n
  bodyVars : ∀ r ∈ I.program.rules, r.bodyVars.length ≤ n
  headArgs : ∀ r ∈ I.program.rules, r.headArgs.length ≤ n

variable {n : ℕ} {I : Instance}

/-- The numbers of the move applying rule `ri` with designated position `d` and substitution `θ`. -/
noncomputable def stepG (I : Instance) (ri d : ℕ) (θ : ℕ → Word) (k : ℕ) : ℕ :=
  if k = 0 then ri else if k = 1 then d else
    if (k - 2) % 2 = 0 then
      facPos I.word (θ ((I.program.rules.getD ri dfltRule).bodyVars.getD ((k - 2) / 2) 0))
    else facLen I.word (θ ((I.program.rules.getD ri dfltRule).bodyVars.getD ((k - 2) / 2) 0))

/-- The move applying rule `ri` with designated position `d` and substitution `θ`. -/
noncomputable def stepMove (n : ℕ) (I : Instance) (ri d : ℕ) (θ : ℕ → Word) : List Bool :=
  codeBits (width n) (slots n) (stepG I ri d θ)

theorem stepG_lt (hI : Fits n I) {ri d : ℕ} (hri : ri < I.program.rules.length) (hd : d ≤ n)
    (θ : ℕ → Word) : ∀ k < slots n, stepG I ri d θ k < width n := by
  intro k _
  have := hI.word; have := hI.rules
  have := facPos_le I.word; have := facLen_le I.word
  unfold stepG width
  split_ifs
  · omega
  · omega
  · have := facPos_le I.word (θ ((I.program.rules.getD ri dfltRule).bodyVars.getD ((k - 2) / 2) 0))
    omega
  · have := facLen_le I.word (θ ((I.program.rules.getD ri dfltRule).bodyVars.getD ((k - 2) / 2) 0))
    omega

theorem length_stepMove (hI : Fits n I) {ri d : ℕ} (hri : ri < I.program.rules.length)
    (hd : d ≤ n) (θ : ℕ → Word) : (stepMove n I ri d θ).length = blockLen n :=
  length_codeBits (stepG_lt hI hri hd θ)

theorem slots_pos (n : ℕ) : 2 ≤ slots n := by unfold slots; omega

section Step

variable (hI : Fits n I) {ri d : ℕ} (hri : ri < I.program.rules.length) (hd : d ≤ n)
  (θ : ℕ → Word)
include hI hri hd

theorem moveNum0_stepMove : (nums (width n) (slots n) (stepMove n I ri d θ)).getD 0 0 = ri := by
  rw [stepMove, getD_nums_codeBits (stepG_lt hI hri hd θ) (by have := slots_pos n; omega)]
  simp [stepG]

theorem moveRule_stepMove : moveRule n I (stepMove n I ri d θ) = I.program.rules[ri] := by
  rw [moveRule, moveNum0_stepMove hI hri hd, List.getD_eq_getElem _ _ hri]

theorem moveDesig_stepMove : moveDesig n (stepMove n I ri d θ) = d := by
  rw [moveDesig, stepMove, getD_nums_codeBits (stepG_lt hI hri hd θ)
    (by have := slots_pos n; omega)]
  simp [stepG]

theorem moveVals_getD_stepMove {m : ℕ} (hm : m + 2 < slots n) :
    (moveVals n (stepMove n I ri d θ)).getD m 0 = stepG I ri d θ (m + 2) := by
  rw [moveVals, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    Nat.add_comm 2 m, stepMove, getD_nums_codeBits (stepG_lt hI hri hd θ) hm]

/-- **The substitution of the move agrees with `θ`** on the universe variable and the body
variables. -/
theorem substV_stepMove (hu : θ I.program.univ = I.word)
    (hfac : ∀ v ∈ I.program.rules[ri].bodyVars, θ v <:+: I.word) {v : ℕ}
    (hv : v = I.program.univ ∨ v ∈ I.program.rules[ri].bodyVars) :
    substV I.word I.program.univ (moveRule n I (stepMove n I ri d θ)).bodyVars
      (moveVals n (stepMove n I ri d θ)) v = θ v := by
  rw [moveRule_stepMove hI hri hd]
  unfold substV
  split_ifs with hvu
  · rw [hvu, hu]
  · have hvb : v ∈ I.program.rules[ri].bodyVars := hv.resolve_left hvu
    set bv := I.program.rules[ri].bodyVars
    have hidx : bv.idxOf v < bv.length := List.idxOf_lt_length_of_mem hvb
    have hbv : bv.length ≤ n := hI.bodyVars _ (List.getElem_mem hri)
    have hsl : 2 * bv.idxOf v + 1 + 2 < slots n := by unfold slots; omega
    rw [moveVals_getD_stepMove hI hri hd θ (by omega), moveVals_getD_stepMove hI hri hd θ hsl]
    have hget : (I.program.rules.getD ri dfltRule).bodyVars.getD (bv.idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ _ hri, List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
    simp only [stepG, show 2 * bv.idxOf v + 2 ≠ 0 by omega, show 2 * bv.idxOf v + 2 ≠ 1 by omega,
      show 2 * bv.idxOf v + 1 + 2 ≠ 0 by omega, show 2 * bv.idxOf v + 1 + 2 ≠ 1 by omega,
      if_false, show (2 * bv.idxOf v + 2 - 2) % 2 = 0 by omega,
      show ¬(2 * bv.idxOf v + 1 + 2 - 2) % 2 = 0 by omega, if_true,
      show (2 * bv.idxOf v + 2 - 2) / 2 = bv.idxOf v by omega,
      show (2 * bv.idxOf v + 1 + 2 - 2) / 2 = bv.idxOf v by omega, hget]
    exact fac_facPos (hfac v hvb)

end Step

/-! ### Moves naming facts -/

/-- The numbers of the move naming the head fact of rule `ri` under `θ`. -/
noncomputable def factG (I : Instance) (ri : ℕ) (θ : ℕ → Word) (k : ℕ) : ℕ :=
  if k = 0 then ri else
    if (k - 1) % 2 = 0 then
      facPos I.word (θ ((I.program.rules.getD ri dfltRule).headArgs.getD ((k - 1) / 2) 0))
    else facLen I.word (θ ((I.program.rules.getD ri dfltRule).headArgs.getD ((k - 1) / 2) 0))

theorem factG_lt (hI : Fits n I) {ri : ℕ} (hri : ri < I.program.rules.length) (θ : ℕ → Word) :
    ∀ k < slots n, factG I ri θ k < width n := by
  intro k _
  have := hI.word; have := hI.rules
  unfold factG width
  split_ifs
  · omega
  · have := facPos_le I.word (θ ((I.program.rules.getD ri dfltRule).headArgs.getD ((k - 1) / 2) 0))
    omega
  · have := facLen_le I.word (θ ((I.program.rules.getD ri dfltRule).headArgs.getD ((k - 1) / 2) 0))
    omega

/-- **The head fact of a rule application is named by a move.** -/
theorem decodeFact_factMove (hI : Fits n I) {ri : ℕ} (hri : ri < I.program.rules.length)
    (θ : ℕ → Word) (hfac : ∀ v ∈ I.program.rules[ri].headArgs, θ v <:+: I.word) :
    ∃ x, x.length = blockLen n ∧ decodeFact n I x =
      some (I.program.rules[ri].headRel, I.program.rules[ri].headArgs.map θ) := by
  have hg := factG_lt hI hri θ
  have h0 : (nums (width n) (slots n) (codeBits (width n) (slots n) (factG I ri θ))).getD 0 0 = ri := by
    rw [getD_nums_codeBits hg (by have := slots_pos n; omega)]; simp [factG]
  refine ⟨_, length_codeBits hg, ?_⟩
  have hrule : moveRule n I (codeBits (width n) (slots n) (factG I ri θ)) = I.program.rules[ri] := by
    rw [moveRule, h0, List.getD_eq_getElem _ _ hri]
  rw [decodeFact, h0, if_pos hri, hrule]
  congr 2
  have hha : I.program.rules[ri].headArgs.length ≤ n := hI.headArgs _ (List.getElem_mem hri)
  apply List.ext_getElem (by simp [factArgs])
  intro k _ hk2
  have hk : k < I.program.rules[ri].headArgs.length := by simpa using hk2
  simp only [factArgs, List.getElem_map, List.getElem_range]
  have hs1 : 2 * k + 1 < slots n := by unfold slots; omega
  have hs2 : 2 * k + 2 < slots n := by unfold slots; omega
  rw [getD_nums_codeBits hg hs1, getD_nums_codeBits hg hs2]
  have hget : (I.program.rules.getD ri dfltRule).headArgs.getD k 0 =
      I.program.rules[ri].headArgs[k] := by
    rw [List.getD_eq_getElem _ _ hri, List.getD_eq_getElem _ _ hk]
  simp only [factG, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 2 ≠ 0 by omega, if_false,
    show (2 * k + 1 - 1) % 2 = 0 by omega, show ¬(2 * k + 2 - 1) % 2 = 0 by omega, if_true,
    show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 2 - 1) / 2 = k by omega, hget]
  exact fac_facPos (hfac _ (List.getElem_mem _))

/-- **No fact is named by the move of only `false` bits.** -/
theorem decodeFact_none (hI : Fits n I) :
    decodeFact n I (List.replicate (blockLen n) false) = none := by
  have h0 : (nums (width n) (slots n) (List.replicate (blockLen n) false)).getD 0 0 = width n := by
    simp only [nums, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (show 0 < slots n by have := slots_pos n; omega), Option.map_some, Option.getD_some, num,
      Nat.mul_zero, List.drop_zero, List.take_replicate]
    rw [List.idxOf_eq_length (by simp)]
    simp only [List.length_replicate]
    have := width_le_blockLen n
    omega
  rw [decodeFact, h0, if_neg (by have := hI.rules; unfold width; omega)]

theorem applySubst_congr {θ θ' : ℕ → Word} {α : Pattern} (h : ∀ v ∈ patternVars α, θ v = θ' v) :
    applySubst θ α = applySubst θ' α := by
  induction α with
  | nil => rfl
  | cons s α ih =>
    have h' : ∀ v ∈ patternVars α, θ v = θ' v := fun v hv => h v (by
      unfold patternVars at hv ⊢; simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hv)
    cases s with
    | term a => simp only [applySubst_cons_term, ih h']
    | var x =>
      simp only [applySubst_cons_var]
      rw [h x (by unfold patternVars; simp), ih h']

theorem mem_bodyVars_of_eq {r : Rule} {x : ℕ} {α : Pattern} (h : Atom.eq x α ∈ r.body) :
    x ∈ r.bodyVars ∧ ∀ v ∈ patternVars α, v ∈ r.bodyVars :=
  ⟨mem_bodyVars.2 ⟨_, h, by simp [Atom.vars]⟩,
    fun v hv => mem_bodyVars.2 ⟨_, h, by simp [Atom.vars, hv]⟩⟩

theorem mem_bodyVars_of_rel {r : Rule} {R : ℕ} {ys : List ℕ} (h : Atom.rel R ys ∈ r.body) :
    ∀ v ∈ ys, v ∈ r.bodyVars :=
  fun v hv => mem_bodyVars.2 ⟨_, h, by simpa [Atom.vars] using hv⟩

/-- **A rule application is a legal step**, whose other relation atoms are those at the other
positions. -/
theorem stepOk_complete (hI : Fits n I) {ri d : ℕ} (hri : ri < I.program.rules.length)
    {θ : ℕ → Word} (hu : θ I.program.univ = I.word)
    (hfac : ∀ v ∈ I.program.rules[ri].bodyVars, θ v <:+: I.word)
    (heq : ∀ x α, Atom.eq x α ∈ I.program.rules[ri].body → θ x = applySubst θ α)
    (hwf : ∀ v ∈ I.program.rules[ri].headArgs, v ∈ I.program.rules[ri].bodyVars)
    {G : Option Fact}
    (hG : (G = none ∧ d = I.program.rules[ri].body.length) ∨
      ∃ R ys, ∃ hd : d < I.program.rules[ri].body.length,
        I.program.rules[ri].body[d] = .rel R ys ∧ G = some (R, ys.map θ)) :
    stepOk n I (I.program.rules[ri].headRel, I.program.rules[ri].headArgs.map θ) G
        (stepMove n I ri d θ) = true ∧
      ∀ s ∈ stepSide n I (stepMove n I ri d θ), ∃ k, ∃ hk : k < I.program.rules[ri].body.length,
        k ≠ d ∧ ∃ R ys, I.program.rules[ri].body[k] = .rel R ys ∧ s = (R, ys.map θ) := by
  have hd : d ≤ n := by
    have := hI.body _ (List.getElem_mem hri)
    rcases hG with ⟨-, rfl⟩ | ⟨R, ys, hd, -⟩ <;> omega
  have hR := moveRule_stepMove hI hri hd θ
  have hD := moveDesig_stepMove hI hri hd θ
  have hag : ∀ v ∈ I.program.rules[ri].bodyVars, substV I.word I.program.univ
      I.program.rules[ri].bodyVars (moveVals n (stepMove n I ri d θ)) v = θ v := by
    intro v hv
    have := substV_stepMove hI hri hd θ hu hfac (Or.inr hv)
    rwa [hR] at this
  constructor
  · simp only [stepOk, hR, hD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨?_, trivial⟩, ?_⟩, fun a ha => ?_⟩, ?_⟩
    · rw [moveNum0_stepMove hI hri hd θ]; exact hri
    · exact List.map_congr_left fun v hv => hag v (hwf v hv)
    · cases a with
      | rel _ _ => rfl
      | eq y α =>
        obtain ⟨hy, hα⟩ := mem_bodyVars_of_eq ha
        simp only [eqOk, atomView, Sum.elim_inl, decide_eq_true_eq, applyS_eq]
        rw [hag y hy, applySubst_congr (θ' := θ) fun v hv => hag v (hα v hv)]
        exact heq y α ha
    · rcases hG with ⟨rfl, rfl⟩ | ⟨R, ys, hd', hdR, rfl⟩
      · simp [desigOk]
      · simp only [desigOk, Option.elim_some, decide_eq_true_eq]
        rw [List.getD_eq_getElem _ _ hd', hdR]
        simp only [relFact, atomView, Sum.elim_inr, List.cons.injEq, Prod.mk.injEq, true_and,
          and_true]
        exact List.map_congr_left fun v hv =>
          hag v (mem_bodyVars_of_rel (hdR ▸ List.getElem_mem hd') v hv)
  · intro s hs
    simp only [stepSide, sideFacts, hR, hD, List.mem_flatMap] at hs
    obtain ⟨⟨a, k⟩, hk, hs⟩ := hs
    split_ifs at hs with hkd
    · simp at hs
    obtain ⟨hk', rfl⟩ : ∃ h : k < I.program.rules[ri].body.length,
        I.program.rules[ri].body[k] = a := by
      rw [List.mem_zipIdx_iff_getElem?] at hk
      simpa using List.getElem?_eq_some_iff.1 hk
    cases ha : I.program.rules[ri].body[k] with
    | eq _ _ => simp [ha, relFact, atomView] at hs
    | rel R ys =>
      rw [ha] at hs
      simp only [relFact, atomView, Sum.elim_inr, List.mem_singleton] at hs
      refine ⟨k, hk', hkd, R, ys, ha, ?_⟩
      rw [hs]
      congr 1
      exact List.map_congr_left fun v hv =>
        hag v (mem_bodyVars_of_rel (ha ▸ List.getElem_mem hk') v hv)

end Mem
