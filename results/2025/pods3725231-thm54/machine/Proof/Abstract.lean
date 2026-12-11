import Proof.Joint
import Proof.Guards
import Proof.Events

/-!
# The abstract graph of joint configurations

A node is a list of natural numbers:

* `0`: the kind (`0` a joint configuration, `1` after a step with different resets, `2` the
  accepting node);
* `1`, `2`: the two states;
* `3`, `4`, `5`, `6`: the indices of the two transitions of the step into the node, its delay
  (in units of `1 / (2 (N + 1) D)`) and the type of its event;
* `7 + 2 z`, `8 + 2 z` for each clock `z < N`: whether it is defined and its value, in units of
  `1 / ((N + 1) D)`;
* `7 + 2 N + 4 s`, …, `10 + 2 N + 4 s` for each slot `s` of the event of the step: presence,
  sign, magnitude and denominator minus one of the value of its attribute.
-/

namespace Memb

open Problem Hard

variable (T : Instance)

def fld (u : List ℕ) (i : ℕ) : ℕ := u.getD i 0

def nS : ℕ := (slotNames T).length

def nF : ℕ := 7 + 2 * T.numClocks + 4 * nS T

def absVal (u : List ℕ) : Valuation := fun z =>
  if z < T.numClocks ∧ fld u (7 + 2 * z) ≠ 0 then
    some ((fld u (8 + 2 * z) : ℚ) / ((T.numClocks + 1) * DD T))
  else none

def absDelay (u : List ℕ) : ℚ := (fld u 5 : ℚ) / (2 * (T.numClocks + 1) * DD T)

def slotOf (u : List ℕ) (s : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (fld u (7 + 2 * T.numClocks + 4 * s), fld u (8 + 2 * T.numClocks + 4 * s),
    fld u (9 + 2 * T.numClocks + 4 * s), fld u (10 + 2 * T.numClocks + 4 * s))

def absEv (u : List ℕ) : Event := evOf (slotNames T) (fld u 6) (slotOf T u)

/-- A step of the abstract graph. -/
def NStep (u v : List ℕ) : Prop :=
  fld u 0 = 0 ∧ ∃ τ τ', T.trans[fld v 3]? = some τ ∧ T.trans[fld v 4]? = some τ' ∧
    τ.src = fld u 1 ∧ τ'.src = fld u 2 ∧ τ.labels = τ'.labels ∧ 0 < fld v 5 ∧
    Pred.Sat (absEv T v) τ.pred ∧ Pred.Sat (absEv T v) τ'.pred ∧
    ClockCond.Sat ((absVal T u).add (absDelay T v)) τ.guard ∧
    ClockCond.Sat ((absVal T u).add (absDelay T v)) τ'.guard ∧
    ((fld v 0 = 0 ∧ τ.resets = τ'.resets ∧ τ.dst = fld v 1 ∧ τ'.dst = fld v 2 ∧
      RR T.numClocks (KK T)
        (scaleV (DD T) (Valuation.reset τ.resets ((absVal T u).add (absDelay T v))))
        (scaleV (DD T) (absVal T v))) ∨
     (fld v 0 = 1 ∧ τ.resets ≠ τ'.resets))

def NEdge (u v : List ℕ) : Prop := NStep T u v ∨ (fld u 0 = 1 ∧ fld v 0 = 2)

def nstart : List ℕ := [0, T.init, T.init] ++ List.replicate (nF T - 3) 0

def nacc : List ℕ := [2] ++ List.replicate (nF T - 1) 0

/-- The simulation of a concrete joint configuration by a node. -/
def Sim (c : JConf) (u : List ℕ) : Prop :=
  fld u 0 = 0 ∧ c.p = fld u 1 ∧ c.p' = fld u 2 ∧
    RR T.numClocks (KK T) (scaleV (DD T) c.ν) (scaleV (DD T) (absVal T u)) ∧ NonNeg c.ν

variable {T}

theorem fld_nstart_kind : fld (nstart T) 0 = 0 := rfl

theorem absVal_nstart : absVal T (nstart T) = Valuation.empty := by
  funext z
  simp only [absVal, Valuation.empty_apply]
  rw [if_neg]
  rintro ⟨-, h⟩
  apply h
  simp only [fld, nstart, List.cons_append, List.nil_append]
  rw [show 7 + 2 * z = (4 + 2 * z) + 3 by omega]
  simp only [List.getD_cons_succ]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem absVal_nonneg (u : List ℕ) : NonNeg (absVal T u) := by
  intro z a ha
  simp only [absVal] at ha
  split_ifs at ha
  cases ha; positivity

theorem sim_start : Sim T (jinit T) (nstart T) := by
  refine ⟨rfl, rfl, rfl, ?_, fun z a h => by simp [jinit] at h⟩
  rw [absVal_nstart]; exact RR.refl _

theorem nonneg_add {ν : Valuation} (h : NonNeg ν) {δ : ℚ} (hδ : 0 ≤ δ) : NonNeg (ν.add δ) := by
  intro z a ha
  obtain ⟨b, hb, rfl⟩ := add_eq_some.mp ha
  have := h z b hb; linarith

theorem nonneg_reset {ν : Valuation} (h : NonNeg ν) (Z : Finset ℕ) :
    NonNeg (Valuation.reset Z ν) := by
  intro z a ha
  simp only [Valuation.reset_apply] at ha
  split_ifs at ha
  · cases ha; exact le_rfl
  · exact h z a ha

theorem mem_of_getElem? {τ : Transition} {i : ℕ} (h : T.trans[i]? = some τ) : τ ∈ T.trans :=
  List.mem_of_getElem? h

/-- **Soundness of a step.** -/
theorem sim_step (hT : T.WellFormed) {c : JConf} {u v : List ℕ} (hs : Sim T c u)
    (h : NStep T u v) :
    (fld v 0 = 0 → ∃ c', JStep T c c' ∧ Sim T c' v) ∧ (fld v 0 = 1 → JBad T c) := by
  obtain ⟨hk, hp, hp', hR, hnn⟩ := hs
  obtain ⟨-, τ, τ', hτ, hτ', hsrc, hsrc', hlab, hd, hP, hP', hg, hg', hrest⟩ := h
  have hD := DD_pos hT
  have hDq : (0 : ℚ) < DD T := by exact_mod_cast hD
  have hmem := mem_of_getElem? hτ
  have hmem' := mem_of_getElem? hτ'
  have hδa : 0 < absDelay T v := by
    unfold absDelay
    have : (0 : ℚ) < fld v 5 := by exact_mod_cast hd
    positivity
  obtain ⟨t', ht'0, ht'pos, -, hR', -⟩ := hR.symm.elapse (scaleV_nonneg hDq.le (absVal_nonneg u))
    (scaleV_nonneg hDq.le hnn) (absDelay T v * DD T) (by positivity)
  have ht' := ht'pos (by positivity)
  set δ := t' / DD T with hδdef
  have hδ : 0 < δ := by positivity
  have hscale : scaleV (DD T) (c.ν.add δ) = (scaleV (DD T) c.ν).add t' := by
    rw [scaleV_add, hδdef, div_mul_cancel₀ _ hDq.ne']
  rw [← scaleV_add, ← hscale] at hR'
  have hgt : ∀ τ ∈ T.trans, ClockCond.Sat ((absVal T u).add (absDelay T v)) τ.guard →
      ClockCond.Sat (c.ν.add δ) τ.guard := fun τ hτ h =>
    (sat_transfer hD (goodAtom hT hτ) hR').mp h
  refine ⟨fun hv0 => ?_, fun hv1 => ?_⟩
  · rcases hrest with ⟨-, hres, hdst, hdst', hRv⟩ | ⟨h1, -⟩
    · refine ⟨⟨τ.dst, τ'.dst, Valuation.reset τ.resets (c.ν.add δ)⟩,
        ⟨τ, hmem, τ', hmem', absEv T v, δ, evOf_valid _ _ _, hδ, hsrc ▸ hp ▸ rfl,
          hsrc' ▸ hp' ▸ rfl, hlab, hres, hP, hP', hgt τ hmem hg, hgt τ' hmem' hg', rfl⟩,
        hv0, hdst, hdst', ?_, nonneg_reset (nonneg_add hnn hδ.le) _⟩
      rw [scaleV_reset]
      refine (hR'.reset τ.resets).symm.trans ?_
      rw [← scaleV_reset]
      exact hRv
    · omega
  · rcases hrest with ⟨h0, -⟩ | ⟨-, hres⟩
    · omega
    · exact ⟨τ, hmem, τ', hmem', absEv T v, δ, evOf_valid _ _ _, hδ, hsrc ▸ hp ▸ rfl,
        hsrc' ▸ hp' ▸ rfl, hlab, hres, hP, hP', hgt τ hmem hg, hgt τ' hmem' hg'⟩

/-- **Soundness**: a path of the abstract graph to the accepting node gives a joint run. -/
theorem jreach_of_path (hT : T.WellFormed)
    (h : Relation.ReflTransGen (NEdge T) (nstart T) (nacc T)) : JReach T := by
  have key : ∀ w, Relation.ReflTransGen (NEdge T) (nstart T) w →
      (fld w 0 = 0 ∧ ∃ c, Relation.ReflTransGen (JStep T) (jinit T) c ∧ Sim T c w) ∨
      (fld w 0 ≠ 0 ∧ JReach T) := by
    intro w hw
    induction hw with
    | refl => exact Or.inl ⟨rfl, _, Relation.ReflTransGen.refl, sim_start⟩
    | @tail u v _ he ih =>
      rcases ih with ⟨hu0, c, hc, hs⟩ | ⟨hu0, hJ⟩
      · rcases he with hst | ⟨h1, -⟩
        · have := sim_step hT hs hst
          by_cases hv0 : fld v 0 = 0
          · obtain ⟨c', hc', hs'⟩ := this.1 hv0
            exact Or.inl ⟨hv0, c', hc.tail hc', hs'⟩
          · have hv1 : fld v 0 = 1 := by
              obtain ⟨-, τ, τ', -, -, -, -, -, -, -, -, -, -, hr⟩ := hst
              rcases hr with ⟨h0, -⟩ | ⟨h1, -⟩
              · exact absurd h0 hv0
              · exact h1
            exact Or.inr ⟨hv0, c, hc, this.2 hv1⟩
        · omega
      · rcases he with hst | ⟨-, h2⟩
        · exact absurd hst.1 hu0
        · exact Or.inr ⟨by omega, hJ⟩
  rcases key _ h with ⟨h0, -⟩ | ⟨-, hJ⟩
  · simp [nacc, fld] at h0
  · exact hJ

/-! ### Completeness -/

theorem length_flatMap_range {α : Type} (f : ℕ → List α) (m : ℕ) (hf : ∀ z, (f z).length = m)
    (n : ℕ) : ((List.range n).flatMap f).length = m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

theorem getD_flatMap_range {α : Type} (f : ℕ → List α) (m : ℕ) (hf : ∀ z, (f z).length = m)
    (n z j : ℕ) (hz : z < n) (hj : j < m) (d : α) :
    ((List.range n).flatMap f).getD (m * z + j) d = (f z).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen := length_flatMap_range f m hf n
    by_cases hzn : z < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith), ih hzn]
    · have : z = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen]
      simp [hf]

theorem evOf_congr {names : List ℕ} {ty : ℕ} {data data' : ℕ → ℕ × ℕ × ℕ × ℕ}
    (h : ∀ s < names.length, data s = data' s) : evOf names ty data = evOf names ty data' := by
  simp only [evOf, Event.mk.injEq, true_and]
  funext A
  split
  · rfl
  · rename_i s hs
    have := List.mem_of_find?_eq_some hs
    rw [List.mem_range] at this
    rw [h s this]

theorem gridV_absVal (hT : T.WellFormed) (u : List ℕ) :
    GridV (T.numClocks + 1) (scaleV (DD T) (absVal T u)) := by
  intro z a ha
  simp only [scaleV, absVal] at ha
  split_ifs at ha
  · simp only [Option.map_some, Option.some.injEq] at ha
    refine ⟨fld u (8 + 2 * z), ?_⟩
    rw [← ha]
    have : (0 : ℚ) < DD T := by exact_mod_cast DD_pos hT
    push_cast; field_simp
  · simp at ha

/-- A bound on the fields of the nodes used by the completeness argument. -/
def VB (T : Instance) : ℕ := T.numStates + T.trans.length + 2 * (T.numClocks + 1) * (KK T + 2) +
  ((tTypes T).sum + 1) + (KK T + 1) * (T.numClocks + 1) + 2 * Dp T * (Cb T + 1) + 2 * Dp T + 2

def GoodN (T : Instance) (u : List ℕ) : Prop := u.length = nF T ∧ ∀ i, fld u i ≤ VB T

open Classical in
/-- An index of a transition. -/
noncomputable def idxT (T : Instance) (τ : Transition) : ℕ :=
  if h : ∃ i : ℕ, T.trans[i]? = some τ then Classical.choose h else 0

theorem idxT_spec {τ : Transition} (h : τ ∈ T.trans) :
    T.trans[idxT T τ]? = some τ ∧ idxT T τ < T.trans.length := by
  have hex : ∃ i : ℕ, T.trans[i]? = some τ := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨i, List.getElem?_eq_getElem hi⟩
  have hspec := Classical.choose_spec hex
  have e : idxT T τ = Classical.choose hex := by simp [idxT, hex]
  rw [e]
  refine ⟨hspec, ?_⟩
  by_contra hc
  rw [List.getElem?_eq_none (not_lt.mp hc)] at hspec
  cases hspec

/-- The node after a step. -/
noncomputable def nextNode (T : Instance) (k : ℕ) (τ τ' : Transition) (d : ℕ) (e : Event)
    (w : Valuation) : List ℕ :=
  [k, τ.dst, τ'.dst, idxT T τ, idxT T τ', d, witType T e] ++
    ((List.range T.numClocks).flatMap fun z => match w z with
      | some q => [1, ⌊q * (T.numClocks + 1)⌋₊]
      | none => [0, 0]) ++
    ((List.range (nS T)).flatMap fun s =>
      [(slotData T e s).1, (slotData T e s).2.1, (slotData T e s).2.2.1, (slotData T e s).2.2.2])

variable (k : ℕ) (τ τ' : Transition) (d : ℕ) (e : Event) (w : Valuation)

theorem length_nextNode : (nextNode T k τ τ' d e w).length = nF T := by
  unfold nextNode nF
  rw [List.length_append, List.length_append,
    length_flatMap_range _ 2 (fun z => by split <;> rfl),
    length_flatMap_range _ 4 (fun z => rfl)]
  simp only [List.length_cons, List.length_nil]

theorem fld_nextNode_low :
    fld (nextNode T k τ τ' d e w) 0 = k ∧ fld (nextNode T k τ τ' d e w) 1 = τ.dst ∧
    fld (nextNode T k τ τ' d e w) 2 = τ'.dst ∧
    fld (nextNode T k τ τ' d e w) 3 = idxT T τ ∧
    fld (nextNode T k τ τ' d e w) 4 = idxT T τ' ∧
    fld (nextNode T k τ τ' d e w) 5 = d ∧ fld (nextNode T k τ τ' d e w) 6 = witType T e := by
  simp [fld, nextNode]

theorem fld_nextNode_clock (z : ℕ) (hz : z < T.numClocks) (j : ℕ) (hj : j < 2) :
    fld (nextNode T k τ τ' d e w) (7 + (2 * z + j)) = (match w z with
      | some q => [1, ⌊q * (T.numClocks + 1)⌋₊]
      | none => [0, 0]).getD j 0 := by
  unfold fld nextNode
  have h2 := length_flatMap_range (fun z => match w z with
      | some q => [1, ⌊q * (T.numClocks + 1)⌋₊]
      | none => [0, 0]) 2 (fun z => by split <;> rfl) T.numClocks
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _
    (by simp only [List.length_cons, List.length_nil, h2]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 7 + (2 * z + j) - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 2 * z + j by omega,
    getD_flatMap_range _ 2 (fun z => by split <;> rfl) _ z j hz hj]

theorem fld_nextNode_slot (s : ℕ) (hs : s < nS T) (j : ℕ) (hj : j < 4) :
    fld (nextNode T k τ τ' d e w) (7 + 2 * T.numClocks + (4 * s + j)) =
      [(slotData T e s).1, (slotData T e s).2.1, (slotData T e s).2.2.1,
        (slotData T e s).2.2.2].getD j 0 := by
  unfold fld nextNode
  have h2 := length_flatMap_range (fun z => match w z with
      | some q => [1, ⌊q * (T.numClocks + 1)⌋₊]
      | none => [0, 0]) 2 (fun z => by split <;> rfl) T.numClocks
  have hlen : ([k, τ.dst, τ'.dst, idxT T τ, idxT T τ', d, witType T e] ++
      List.flatMap (fun z => match w z with
        | some q => [1, ⌊q * (T.numClocks + 1)⌋₊]
        | none => [0, 0]) (List.range T.numClocks)).length = 7 + 2 * T.numClocks := by
    simp only [List.length_append, List.length_cons, List.length_nil, h2]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
  rw [show 7 + 2 * T.numClocks + (4 * s + j) - (7 + 2 * T.numClocks) = 4 * s + j by omega,
    getD_flatMap_range _ 4 (fun z => rfl) _ s j hs hj]

theorem slotOf_nextNode (s : ℕ) (hs : s < nS T) :
    slotOf T (nextNode T k τ τ' d e w) s = slotData T e s := by
  have h := fun j hj => fld_nextNode_slot k τ τ' d e w s hs j hj
  simp only [slotOf]
  rw [show 7 + 2 * T.numClocks + 4 * s = 7 + 2 * T.numClocks + (4 * s + 0) by ring,
    show 8 + 2 * T.numClocks + 4 * s = 7 + 2 * T.numClocks + (4 * s + 1) by ring,
    show 9 + 2 * T.numClocks + 4 * s = 7 + 2 * T.numClocks + (4 * s + 2) by ring,
    show 10 + 2 * T.numClocks + 4 * s = 7 + 2 * T.numClocks + (4 * s + 3) by ring,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp

theorem absEv_nextNode :
    absEv T (nextNode T k τ τ' d e w) = evOf (slotNames T) (witType T e) (slotData T e) := by
  unfold absEv
  rw [(fld_nextNode_low k τ τ' d e w).2.2.2.2.2.2]
  exact evOf_congr fun s hs => slotOf_nextNode k τ τ' d e w s hs

theorem fld_beyond {u : List ℕ} {i : ℕ} (h : u.length ≤ i) : fld u i = 0 := by
  simp [fld, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem scaleV_absVal_nextNode (hT : T.WellFormed) {x : Valuation} (hx : NonNeg x) :
    scaleV (DD T) (absVal T (nextNode T k τ τ' d e (canonV T.numClocks (KK T) x))) =
      canonV T.numClocks (KK T) x := by
  have hDq : (0 : ℚ) < DD T := by exact_mod_cast DD_pos hT
  funext z
  by_cases hz : z < T.numClocks
  · have h0 := fld_nextNode_clock k τ τ' d e (canonV T.numClocks (KK T) x) z hz 0 (by omega)
    have h1 := fld_nextNode_clock k τ τ' d e (canonV T.numClocks (KK T) x) z hz 1 (by omega)
    rw [show 7 + (2 * z + 0) = 7 + 2 * z by ring] at h0
    rw [show 7 + (2 * z + 1) = 8 + 2 * z by ring] at h1
    simp only [scaleV, absVal, hz, true_and, h0, h1]
    cases hw : canonV T.numClocks (KK T) x z with
    | none => simp
    | some q =>
      obtain ⟨m, hm, -⟩ := canon_grid hx hw
      simp only [List.getD_cons_zero, List.getD_cons_succ, ne_eq, one_ne_zero, not_false_eq_true,
        if_true, Option.map_some, Option.some.injEq]
      have : ⌊q * (T.numClocks + 1)⌋₊ = m := by
        rw [hm, div_mul_cancel₀ _ (by positivity)]; simp
      rw [this, hm]
      field_simp
  · simp [scaleV, absVal, hz, canonV]

variable {k τ τ' d e w}

/-- **Completeness of a step.** -/
theorem complete_step (hT : T.WellFormed) {c : JConf} {u : List ℕ} (hs : Sim T c u)
    (hgu : GoodN T u)
    (hτ : τ ∈ T.trans) (hτ' : τ' ∈ T.trans) {e : Event} {δ : ℚ} (hδ : 0 < δ)
    (hsrc : τ.src = c.p) (hsrc' : τ'.src = c.p') (hlab : τ.labels = τ'.labels)
    (hP : Pred.Sat e τ.pred) (hP' : Pred.Sat e τ'.pred)
    (hg : ClockCond.Sat (c.ν.add δ) τ.guard) (hg' : ClockCond.Sat (c.ν.add δ) τ'.guard)
    (k : ℕ) (hk : (k = 0 ∧ τ.resets = τ'.resets) ∨ (k = 1 ∧ τ.resets ≠ τ'.resets)) :
    ∃ v, NStep T u v ∧ fld v 0 = k ∧ GoodN T v ∧
      (k = 0 → Sim T ⟨τ.dst, τ'.dst, Valuation.reset τ.resets (c.ν.add δ)⟩ v) := by
  obtain ⟨hu0, hp, hp', hR, hnn⟩ := hs
  have hD := DD_pos hT
  have hDq : (0 : ℚ) < DD T := by exact_mod_cast hD
  have hNq : (0 : ℚ) < T.numClocks + 1 := by positivity
  obtain ⟨t', ht'0, ht'pos, ht'K, hR', hgrid⟩ := hR.elapse (scaleV_nonneg hDq.le hnn)
    (scaleV_nonneg hDq.le (absVal_nonneg u)) (δ * DD T) (by positivity)
  have ht' := ht'pos (by positivity)
  obtain ⟨m, hm⟩ := hgrid (gridV_absVal hT u)
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := by
      rw [hm] at ht'
      have : (0 : ℚ) < 2 * ((T.numClocks + 1 : ℕ) : ℚ) := by positivity
      exact (div_pos_iff_of_pos_right this).mp ht'
    exact_mod_cast this
  set dd := m.toNat with hdd
  have hddq : (dd : ℚ) = m := by rw [hdd]; exact_mod_cast Int.toNat_of_nonneg hm0.le
  set x := Valuation.reset τ.resets ((scaleV (DD T) (absVal T u)).add t') with hx
  have hxnn : NonNeg x := nonneg_reset (nonneg_add (scaleV_nonneg hDq.le (absVal_nonneg u))
    ht'0) _
  set w := canonV T.numClocks (KK T) x with hw
  set v := nextNode T k τ τ' dd e w with hv
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := fld_nextNode_low (T := T) k τ τ' dd e w
  have hsv : scaleV (DD T) (absVal T v) = w := scaleV_absVal_nextNode k τ τ' dd e hT hxnn
  have hdelay : absDelay T v * DD T = t' := by
    simp only [absDelay, hv, f5, hddq, hm]
    push_cast; field_simp
  have hsc1 : scaleV (DD T) ((absVal T u).add (absDelay T v)) =
      (scaleV (DD T) (absVal T u)).add t' := by rw [scaleV_add, hdelay]
  have hsc2 : scaleV (DD T) (c.ν.add δ) = (scaleV (DD T) c.ν).add (δ * DD T) := scaleV_add _ _ _
  have hRg : RR T.numClocks (KK T) (scaleV (DD T) ((absVal T u).add (absDelay T v)))
      (scaleV (DD T) (c.ν.add δ)) := by rw [hsc1, hsc2]; exact hR'.symm
  have hgt : ∀ σ ∈ T.trans, ClockCond.Sat (c.ν.add δ) σ.guard →
      ClockCond.Sat ((absVal T u).add (absDelay T v)) σ.guard := fun σ hσ h =>
    (sat_transfer hD (goodAtom hT hσ) hRg).mpr h
  have hev : absEv T v = evOf (slotNames T) (witType T e) (slotData T e) := absEv_nextNode ..
  refine ⟨v, ⟨hu0, τ, τ', ?_, ?_, hsrc.trans hp, hsrc'.trans hp', hlab, ?_, ?_, ?_,
    hgt τ hτ hg, hgt τ' hτ' hg', ?_⟩, f0, ⟨length_nextNode .., ?_⟩, fun hk0 => ?_⟩
  · rw [f3]; exact (idxT_spec hτ).1
  · rw [f4]; exact (idxT_spec hτ').1
  · rw [f5, hdd]; omega
  · rw [hev]; exact (small_event hT e τ hτ).mp hP
  · rw [hev]; exact (small_event hT e τ' hτ').mp hP'
  · rcases hk with ⟨rfl, hres⟩ | ⟨rfl, hres⟩
    · refine Or.inl ⟨f0, hres, f1.symm, f2.symm, ?_⟩
      rw [scaleV_reset, hsc1, hsv]
      exact RR_canon _
    · exact Or.inr ⟨f0, hres⟩
  · -- the bounds of the fields
    intro i
    have hVB : ∀ a, a ≤ T.numStates ∨ a ≤ T.trans.length ∨
        a ≤ 2 * (T.numClocks + 1) * (KK T + 2) ∨ a ≤ (tTypes T).sum + 1 ∨
        a ≤ (KK T + 1) * (T.numClocks + 1) ∨ a ≤ 2 * Dp T * (Cb T + 1) ∨ a ≤ 2 * Dp T ∨
        a ≤ 2 → a ≤ VB T := by
      intro a ha; unfold VB; omega
    by_cases hi7 : i < 7
    · interval_cases i
      · rw [f0]; apply hVB; right; right; right; right; right; right; right
        rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      · rw [f1]; apply hVB; left; exact ((hT.2.2 τ hτ).2.1).le
      · rw [f2]; apply hVB; left; exact ((hT.2.2 τ' hτ').2.1).le
      · rw [f3]; apply hVB; right; left; exact (idxT_spec hτ).2.le
      · rw [f4]; apply hVB; right; left; exact (idxT_spec hτ').2.le
      · rw [f5]; apply hVB; right; right; left
        have : (dd : ℚ) ≤ 2 * (T.numClocks + 1) * (KK T + 2) := by
          rw [hddq]
          have h1 : (m : ℚ) = t' * (2 * (T.numClocks + 1)) := by
            rw [hm]; push_cast; field_simp
          rw [h1]
          have : t' ≤ KK T + 2 := ht'K
          nlinarith
        exact_mod_cast this
      · rw [f6]; apply hVB; right; right; right; left; exact witType_le T e
    by_cases hiN : i < 7 + 2 * T.numClocks
    · obtain ⟨z, j, hj, rfl⟩ : ∃ z j, j < 2 ∧ i = 7 + (2 * z + j) :=
        ⟨(i - 7) / 2, (i - 7) % 2, Nat.mod_lt _ (by omega), by omega⟩
      have hz : z < T.numClocks := by omega
      rw [fld_nextNode_clock k τ τ' dd e w z hz j hj]
      cases hwz : w z with
      | none => interval_cases j <;> simp
      | some q =>
        obtain ⟨m', hm', hm'b⟩ := canon_grid hxnn hwz
        interval_cases j
        · simp only [List.getD_cons_zero]; apply hVB; omega
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          have : ⌊q * (T.numClocks + 1)⌋₊ = m' := by
            rw [hm', div_mul_cancel₀ _ (by positivity)]; simp
          rw [this]; apply hVB; right; right; right; right; left; exact hm'b
    by_cases hiF : i < nF T
    · obtain ⟨s, j, hj, rfl⟩ : ∃ s j, j < 4 ∧ i = 7 + 2 * T.numClocks + (4 * s + j) :=
        ⟨(i - 7 - 2 * T.numClocks) / 4, (i - 7 - 2 * T.numClocks) % 4, Nat.mod_lt _ (by omega),
          by omega⟩
      have hs : s < nS T := by unfold nF at hiF; omega
      rw [fld_nextNode_slot k τ τ' dd e w s hs j hj]
      obtain ⟨b1, b2, b3, b4⟩ := slotData_bound T hT e s
      interval_cases j
      · simp only [List.getD_cons_zero]; apply hVB; omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; apply hVB; omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; apply hVB
        right; right; right; right; right; left; exact b3
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; apply hVB
        right; right; right; right; right; right; left; exact b4
    · rw [fld_beyond (by rw [length_nextNode]; omega)]; exact Nat.zero_le _
  · refine ⟨hk0 ▸ f0, f1.symm, f2.symm, ?_, nonneg_reset (nonneg_add hnn hδ.le) _⟩
    rw [hsv, scaleV_reset, hsc2]
    exact (hR'.reset τ.resets).trans (RR_canon _)

theorem goodN_nstart (hT : T.WellFormed) : GoodN T (nstart T) := by
  refine ⟨by simp [nstart, nF]; omega, fun i => ?_⟩
  have hinit := hT.1
  have : fld (nstart T) i ≤ T.numStates := by
    simp only [fld, nstart, List.cons_append, List.nil_append]
    match i with
    | 0 => simp
    | 1 => simp; omega
    | 2 => simp; omega
    | i + 3 =>
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
  exact this.trans (by unfold VB; omega)

theorem goodN_nacc : GoodN T (nacc T) := by
  refine ⟨by simp [nacc, nF]; omega, fun i => ?_⟩
  have : fld (nacc T) i ≤ 2 := by
    simp only [fld, nacc, List.cons_append, List.nil_append]
    match i with
    | 0 => simp
    | i + 1 =>
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
  exact this.trans (by unfold VB; omega)

/-- **Completeness**: a joint run gives a path of the abstract graph through bounded nodes. -/
theorem path_of_jreach (hT : T.WellFormed) (h : JReach T) :
    Relation.ReflTransGen (fun u v => NEdge T u v ∧ GoodN T u ∧ GoodN T v) (nstart T)
      (nacc T) := by
  obtain ⟨c, hc, hbad⟩ := h
  have key : ∀ c, Relation.ReflTransGen (JStep T) (jinit T) c → ∃ u,
      Relation.ReflTransGen (fun u v => NEdge T u v ∧ GoodN T u ∧ GoodN T v) (nstart T) u ∧
        Sim T c u ∧ GoodN T u := by
    intro c hc
    induction hc with
    | refl => exact ⟨_, Relation.ReflTransGen.refl, sim_start, goodN_nstart hT⟩
    | @tail c₁ c₂ _ hstep ih =>
      obtain ⟨u, hu, hs, hg⟩ := ih
      obtain ⟨τ, hτ, τ', hτ', e, δ, -, hδ, hsrc, hsrc', hlab, hres, hP, hP', hgd, hgd', rfl⟩ :=
        hstep
      obtain ⟨v, hst, -, hgv, hsim⟩ := complete_step hT hs hg hτ hτ' hδ hsrc hsrc' hlab hP hP'
        hgd hgd' 0 (Or.inl ⟨rfl, hres⟩)
      exact ⟨v, hu.tail ⟨Or.inl hst, hg, hgv⟩, hsim rfl, hgv⟩
  obtain ⟨u, hu, hs, hg⟩ := key c hc
  obtain ⟨τ, hτ, τ', hτ', e, δ, -, hδ, hsrc, hsrc', hlab, hres, hP, hP', hgd, hgd'⟩ := hbad
  obtain ⟨v, hst, hv1, hgv, -⟩ := complete_step hT hs hg hτ hτ' hδ hsrc hsrc' hlab hP hP'
    hgd hgd' 1 (Or.inr ⟨rfl, hres⟩)
  exact (hu.tail ⟨Or.inl hst, hg, hgv⟩).tail ⟨Or.inr ⟨hv1, rfl⟩, hgv, goodN_nacc⟩

end Memb
