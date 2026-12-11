import Proof.FO.ProvF

/-!
# Semantics of the derivability formula: values, equalities, states
-/

namespace WM.FO
open Problem Turing.MultiTapeTM

variable (q : Param) (i : Instance)

local notation "MI" => WS (Spec.enc i) (two_le_length_enc i)

open Classical in
/-- The constant whose frame (stride 4) starts at `x`. -/
noncomputable def valOf (x : MI) : ℕ :=
  if h : ∃ c, FrameAt (Spec.enc i) x.val 4 (encNat c) then h.choose else 0

theorem valOf_eq {x : MI} {c : ℕ} (h : FrameAt (Spec.enc i) x.val 4 (encNat c)) :
    valOf i x = c := by
  have hex : ∃ c, FrameAt (Spec.enc i) x.val 4 (encNat c) := ⟨c, h⟩
  unfold valOf
  rw [dif_pos hex]
  exact encNat.injective (FrameAt.unique (by omega) hex.choose_spec h)

/-- `x` is the position of a constant of the database. -/
def DC (x : MI) : Prop := Sat (MI) (DConstF (edbL q)) ![x]

theorem dc_spec {x : MI} (h : DC q i x) :
    FrameAt (Spec.enc i) x.val 4 (encNat (valOf i x)) ∧ valOf i x ∈ dom i.database := by
  obtain ⟨f, hf, j, hj, hfr⟩ := dconst_frame i _ h
  rw [valOf_eq i hfr]
  refine ⟨hfr, f, hf, ?_⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem dc_exists (hD : DatabaseOver i.database (edb q.program)) {c : ℕ}
    (hc : c ∈ dom i.database) : ∃ x : MI, DC q i x ∧ valOf i x = c := by
  obtain ⟨f, hf, hcf⟩ := hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcf
  obtain ⟨hpred, hwf⟩ := hD f hf
  obtain ⟨x, hx, hfr⟩ := dconst_of_mem i (edbL q) hf ((mem_edbL q).mpr hpred) hwf hj
  exact ⟨x, hx, valOf_eq i hfr⟩

open Classical in
/-- A position of a given constant of the database. -/
noncomputable def cpos (c : ℕ) : MI :=
  if h : ∃ x : MI, DC q i x ∧ valOf i x = c then h.choose else ⟨0, by
    have := two_le_length_enc i; rw [size_MI]; omega⟩

theorem cpos_spec (hD : DatabaseOver i.database (edb q.program)) {c : ℕ}
    (hc : c ∈ dom i.database) : DC q i (cpos q i c) ∧ valOf i (cpos q i c) = c := by
  have hex := dc_exists q i hD hc
  unfold cpos
  rw [dif_pos hex]
  exact hex.choose_spec

theorem eq44 {x y : MI} (hx : DC q i x) (hy : DC q i y) :
    Sat (MI) (eqF 4 4) ![x, y] ↔ valOf i x = valOf i y := by
  rw [sat_eqF (dc_spec q i hx).1 (dc_spec q i hy).1 (by omega) (by omega) _ rfl rfl, encNat_inj]

theorem eq24 {z y : MI} {c : ℕ} (hz : FrameAt (Spec.enc i) z.val 2 (encNat c)) (hy : DC q i y) :
    Sat (MI) (eqF 2 4) ![z, y] ↔ c = valOf i y := by
  rw [sat_eqF hz (dc_spec q i hy).1 (by omega) (by omega) _ rfl rfl, encNat_inj]

theorem eq42 {x z : MI} {c : ℕ} (hx : DC q i x) (hz : FrameAt (Spec.enc i) z.val 2 (encNat c)) :
    Sat (MI) (eqF 4 2) ![x, z] ↔ valOf i x = c := by
  rw [sat_eqF (dc_spec q i hx).1 hz (by omega) (by omega) _ rfl rfl, encNat_inj]

/-! ### One-hot states -/

/-- The slots `us` encode the predicate index `k`. -/
def Hot (us : Fin (W q) → MI) (k : ℕ) : Prop :=
  ∀ j : Fin (NI q), (us (uHot q j)).val = if j.val = k then (MI).size - 1 else 0

theorem sat_oneHotF {α : Type} (k : ℕ) (u : Fin (W q) → α) (v : α → MI) :
    Sat (MI) (oneHotF q k u) v ↔ Hot q i (v ∘ u) k := by
  simp only [oneHotF, sat_conjL, List.mem_finRange, true_implies, Hot, Function.comp_apply]
  refine forall_congr' fun j => ?_
  split_ifs <;> simp

theorem hot_unique {us : Fin (W q) → MI} {k k' : ℕ} (h : Hot q i us k) (h' : Hot q i us k')
    (hk : k < NI q) : k = k' := by
  have e1 := h ⟨k, hk⟩
  have e2 := h' ⟨k, hk⟩
  simp only [↓reduceIte] at e1
  rw [e1] at e2
  have := two_le_length_enc i
  rw [size_MI] at e2
  split_ifs at e2 with hh
  · exact hh
  · omega

/-- The default predicate. -/
def pdef : Pred := ⟨0, 0⟩

/-- The predicate of index `k`. -/
noncomputable def predOf (k : ℕ) : Pred := (idbL q).getD k pdef

theorem predOf_idx {P : Pred} (h : P ∈ idbL q) : predOf q (idx q P) = P := by
  rw [predOf, List.getD_eq_getElem _ _ (idx_lt q h), getElem_idx q h]

/-- The fact encoded by a state. -/
noncomputable def factOf (us : Fin (W q) → MI) (k : ℕ) : Fact :=
  ⟨predOf q k, (List.range (predOf q k).arity).map fun j => valOf i (us (uArg q j))⟩

/-- A well-formed state for the predicate index `k`. -/
def Good (us : Fin (W q) → MI) (k : ℕ) : Prop :=
  k < NI q ∧ Hot q i us k ∧ ∀ j < (predOf q k).arity, DC q i (us (uArg q j))

theorem predOf_mem {k : ℕ} (hk : k < NI q) : predOf q k ∈ idbL q := by
  rw [predOf, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem arity_predOf_le {k : ℕ} (hk : k < NI q) : (predOf q k).arity ≤ AR q :=
  arity_le_AR q (predOf_mem q hk)

/-- The state encoding a fact over an intensional predicate. -/
noncomputable def mkState (k : ℕ) (cs : List ℕ) : Fin (W q) → MI := fun s =>
  if s.val < NI q then
    (if s.val = k then ⟨(MI).size - 1, by have := two_le_length_enc i; rw [size_MI]; omega⟩
      else ⟨0, by have := two_le_length_enc i; rw [size_MI]; omega⟩)
  else cpos q i (cs.getD (s.val - NI q) 0)

theorem mkState_good (hD : DatabaseOver i.database (edb q.program)) {f : Fact}
    (hf : f.pred ∈ idbL q) (hwf : f.args.length = f.pred.arity)
    (hdom : ∀ c ∈ f.args, c ∈ dom i.database) :
    Good q i (mkState q i (idx q f.pred) f.args) (idx q f.pred) ∧
      factOf q i (mkState q i (idx q f.pred) f.args) (idx q f.pred) = f := by
  have hk := idx_lt q hf
  have harg : ∀ j < f.pred.arity, mkState q i (idx q f.pred) f.args (uArg q j) =
      cpos q i f.args[j]! := by
    intro j hj
    have hle := arity_le_AR q hf
    have hu := uArg_val q (j := j) (by omega)
    simp only [mkState, hu, show ¬ (NI q + j < NI q) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨⟨hk, fun j => ?_, fun j hj => ?_⟩, ?_⟩
  · simp only [mkState, uHot, j.isLt, ↓reduceIte]
    split_ifs with hh <;> simp [hh]
  · rw [predOf_idx q hf] at hj
    rw [harg j hj]
    refine (cpos_spec q i hD (hdom _ ?_)).1
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  · unfold factOf
    rw [predOf_idx q hf]
    congr 1
    apply List.ext_getElem (by simp [hwf])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [harg j (by simpa using h1)]
    have hj : j < f.args.length := by simpa [hwf] using h1
    rw [(cpos_spec q i hD (hdom _ ?_)).2]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem _

end WM.FO
