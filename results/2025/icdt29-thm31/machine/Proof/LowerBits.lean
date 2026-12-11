import Proof.Semantics

/-!
# Binary counters in FC-Datalog over the word `[0]`

Variables range over the factors `[]` and `[0]` of the word `[0]`, which we read as bits.
A *block* is a list of `m` variables, read as an `m`-bit number (least significant bit first).
-/

namespace FCProof.Lower

open Problem FCProof

def w0 : Word := [0]

def bw : Bool → Word
  | false => []
  | true => [0]

/-- The `m` low bits of `v`, least significant first. -/
def cbits (m v : ℕ) : List Bool := (List.range m).map v.testBit

def numOf : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * numOf l

def cw (m v : ℕ) : List Word := (cbits m v).map bw

def tw (m : ℕ) (vs : List ℕ) : List Word := vs.flatMap (cw m)

def vnum (NB b j : ℕ) : Var := j * NB + b + 1

def blk (NB m b : ℕ) : List Var := (List.range m).map (vnum NB b)

def bargs (NB m : ℕ) (bs : List ℕ) : List Var := bs.flatMap (blk NB m)

def eqBitA (v : Var) (b : Bool) : Atom := .eq v (if b then [.term 0] else [])

def constA (NB m b c : ℕ) : List Atom :=
  (List.range m).map fun j => eqBitA (vnum NB b j) (c.testBit j)

def trivA (NB m b : ℕ) : List Atom :=
  (List.range m).map fun j => .eq (vnum NB b j) [.var (vnum NB b j)]

def copyA (v u : Var) : Atom := .eq v [.var u]

/-! ### Bits -/

theorem bw_injective : Function.Injective bw := by
  intro a b h; cases a <;> cases b <;> simp_all [bw]

theorem numOf_lt : ∀ l : List Bool, numOf l < 2 ^ l.length
  | [] => by simp [numOf]
  | b :: l => by
    have := numOf_lt l
    cases b <;> simp [numOf, pow_succ] <;> omega

theorem cbits_succ (m v : ℕ) : cbits (m + 1) v = v.testBit 0 :: cbits m (v / 2) := by
  simp only [cbits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.testBit_div_two]

theorem cbits_length (m v : ℕ) : (cbits m v).length = m := by simp [cbits]

theorem numOf_cbits : ∀ (m v : ℕ), numOf (cbits m v) = v % 2 ^ m
  | 0, v => by simp [cbits, numOf, Nat.mod_one]
  | m + 1, v => by
    rw [cbits_succ, numOf, numOf_cbits m (v / 2), Nat.testBit_zero]
    rw [pow_succ, mul_comm (2 ^ m) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem numOf_cbits_of_lt {m v : ℕ} (h : v < 2 ^ m) : numOf (cbits m v) = v := by
  rw [numOf_cbits, Nat.mod_eq_of_lt h]

theorem cbits_numOf : ∀ (l : List Bool), cbits l.length (numOf l) = l
  | [] => rfl
  | b :: l => by
    rw [List.length_cons, cbits_succ, numOf]
    have h1 : (b.toNat + 2 * numOf l).testBit 0 = b := by
      cases b <;> simp [Nat.testBit_zero, Nat.add_mul_mod_self_left]
    have h2 : (b.toNat + 2 * numOf l) / 2 = numOf l := by
      cases b <;> simp <;> omega
    rw [h1, h2, cbits_numOf l]

theorem cbits_injective {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m)
    (h : cbits m u = cbits m v) : u = v := by
  rw [← numOf_cbits_of_lt hu, ← numOf_cbits_of_lt hv, h]

theorem getElem_cbits {m v j : ℕ} (hj : j < (cbits m v).length) :
    (cbits m v)[j] = v.testBit j := by simp [cbits]

theorem cw_length (m v : ℕ) : (cw m v).length = m := by simp [cw, cbits_length]

theorem cw_injective {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m) (h : cw m u = cw m v) :
    u = v :=
  cbits_injective hu hv ((List.map_injective_iff.mpr bw_injective) h)

theorem tw_injective {m : ℕ} (hm : 0 < m) :
    ∀ {us vs : List ℕ}, (∀ u ∈ us, u < 2 ^ m) → (∀ v ∈ vs, v < 2 ^ m) → tw m us = tw m vs →
      us = vs
  | [], [], _, _, _ => rfl
  | [], v :: vs, _, _, h => by
    have := congrArg List.length h
    simp [tw, cw_length] at this; omega
  | u :: us, [], _, _, h => by
    have := congrArg List.length h
    simp [tw, cw_length] at this; omega
  | u :: us, v :: vs, hus, hvs, h => by
    simp only [tw, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [cw_length, cw_length])
    rw [cw_injective (hus u (by simp)) (hvs v (by simp)) h1,
      tw_injective hm (fun u hu => hus u (by simp [hu])) (fun v hv => hvs v (by simp [hv])) h2]

/-! ### Substitutions over `w0` -/

def bitOf (θ : Subst) (v : Var) : Bool := decide (θ v = [0])

def val (NB m : ℕ) (θ : Subst) (b : ℕ) : ℕ :=
  numOf ((List.range m).map fun j => bitOf θ (vnum NB b j))

theorem val_lt (NB m : ℕ) (θ : Subst) (b : ℕ) : val NB m θ b < 2 ^ m := by
  have := numOf_lt ((List.range m).map fun j => bitOf θ (vnum NB b j))
  simpa [val] using this

theorem eq_bw_bitOf {θ : Subst} (hθ : IsWSubst 0 w0 θ) (v : Var) : θ v = bw (bitOf θ v) := by
  have h := (hθ.2 v).sublist
  rw [w0, List.sublist_singleton] at h
  rcases h with h | h <;> simp [h, bitOf, bw]

theorem cbits_val (NB m : ℕ) (θ : Subst) (b : ℕ) :
    cbits m (val NB m θ b) = (List.range m).map fun j => bitOf θ (vnum NB b j) := by
  have := cbits_numOf ((List.range m).map fun j => bitOf θ (vnum NB b j))
  simpa [val] using this

theorem testBit_val {NB m : ℕ} {θ : Subst} {b j : ℕ} (hj : j < m) :
    (val NB m θ b).testBit j = bitOf θ (vnum NB b j) := by
  have := congrArg (fun l => l[j]?) (cbits_val NB m θ b)
  simp only [cbits, List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
  exact Option.some.inj this

theorem blk_map {NB m : ℕ} {θ : Subst} (hθ : IsWSubst 0 w0 θ) (b : ℕ) :
    (blk NB m b).map θ = cw m (val NB m θ b) := by
  rw [cw, cbits_val, blk, List.map_map, List.map_map]
  exact List.map_congr_left fun j _ => eq_bw_bitOf hθ _

theorem bargs_map {NB m : ℕ} {θ : Subst} (hθ : IsWSubst 0 w0 θ) (bs : List ℕ) :
    (bargs NB m bs).map θ = tw m (bs.map (val NB m θ)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bargs, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih, blk_map hθ]
    simp [tw]

/-! ### Atoms under a `w0`-substitution -/

theorem eqBitA_holds_iff {I : Interp} {θ : Subst} (hθ : IsWSubst 0 w0 θ) (v : Var) (b : Bool) :
    AtomHolds w0 I θ (eqBitA v b) ↔ bitOf θ v = b := by
  have hv := eq_bw_bitOf hθ v
  cases b <;> cases hb : bitOf θ v <;> simp_all [eqBitA, AtomHolds, applySubst, bw, w0]

theorem constA_val {NB m b c : ℕ} {I : Interp} {θ : Subst} (hθ : IsWSubst 0 w0 θ)
    (hc : c < 2 ^ m) (h : ∀ φ ∈ constA NB m b c, AtomHolds w0 I θ φ) : val NB m θ b = c := by
  apply cbits_injective (val_lt NB m θ b) hc
  rw [cbits_val]
  simp only [cbits]
  apply List.map_congr_left
  intro j hj
  exact (eqBitA_holds_iff hθ _ _).mp (h _ (List.mem_map.mpr ⟨j, hj, rfl⟩))

theorem trivA_holds {NB m b : ℕ} {I : Interp} {θ : Subst} (hθ : IsWSubst 0 w0 θ) :
    ∀ φ ∈ trivA NB m b, AtomHolds w0 I θ φ := by
  intro φ hφ
  simp only [trivA, List.mem_map] at hφ
  obtain ⟨j, -, rfl⟩ := hφ
  simp [AtomHolds, applySubst, hθ.2]

theorem copyA_holds_iff {I : Interp} {θ : Subst} (hθ : IsWSubst 0 w0 θ) (v u : Var) :
    AtomHolds w0 I θ (copyA v u) ↔ θ v = θ u := by
  simp [copyA, AtomHolds, applySubst, hθ.2]

/-! ### Substitutions given by block values -/

def thetaOf (NB : ℕ) (f : ℕ → ℕ) : Subst := fun v =>
  if v = 0 then w0 else bw ((f ((v - 1) % NB)).testBit ((v - 1) / NB))

theorem isWSubst_thetaOf (NB : ℕ) (f : ℕ → ℕ) : IsWSubst 0 w0 (thetaOf NB f) := by
  refine ⟨by simp [thetaOf], fun v => ?_⟩
  unfold thetaOf
  split_ifs
  · exact List.infix_refl _
  · cases (f ((v - 1) % NB)).testBit ((v - 1) / NB)
    · exact List.nil_infix
    · exact List.infix_refl _

theorem thetaOf_vnum {NB : ℕ} (f : ℕ → ℕ) {b : ℕ} (hb : b < NB) (j : ℕ) :
    thetaOf NB f (vnum NB b j) = bw ((f b).testBit j) := by
  have h1 : (j * NB + b) % NB = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have h2 : (j * NB + b) / NB = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  simp [thetaOf, vnum, h1, h2]

theorem bitOf_bw (b : Bool) : decide (bw b = [0]) = b := by cases b <;> simp [bw]

theorem val_thetaOf {NB m : ℕ} {f : ℕ → ℕ} {b : ℕ} (hb : b < NB) (hf : f b < 2 ^ m) :
    val NB m (thetaOf NB f) b = f b := by
  apply cbits_injective (val_lt _ _ _ _) hf
  rw [cbits_val]
  simp only [cbits, bitOf, thetaOf_vnum f hb, bitOf_bw]

theorem bargs_map_thetaOf {NB m : ℕ} {f : ℕ → ℕ} {bs : List ℕ} (hbs : ∀ b ∈ bs, b < NB)
    (hf : ∀ b ∈ bs, f b < 2 ^ m) :
    (bargs NB m bs).map (thetaOf NB f) = tw m (bs.map f) := by
  rw [bargs_map (isWSubst_thetaOf NB f)]
  congr 1
  exact List.map_congr_left fun b hb => val_thetaOf (hbs b hb) (hf b hb)

theorem eqBitA_thetaOf {NB : ℕ} {f : ℕ → ℕ} {I : Interp} {b j : ℕ} (hb : b < NB) {bit : Bool}
    (h : (f b).testBit j = bit) : AtomHolds w0 I (thetaOf NB f) (eqBitA (vnum NB b j) bit) := by
  rw [eqBitA_holds_iff (isWSubst_thetaOf NB f), bitOf, thetaOf_vnum f hb, bitOf_bw, h]

theorem constA_thetaOf {NB m : ℕ} {f : ℕ → ℕ} {I : Interp} {b c : ℕ} (hb : b < NB)
    (h : f b = c) : ∀ φ ∈ constA NB m b c, AtomHolds w0 I (thetaOf NB f) φ := by
  intro φ hφ
  simp only [constA, List.mem_map] at hφ
  obtain ⟨j, -, rfl⟩ := hφ
  exact eqBitA_thetaOf hb (by rw [h])

/-! ### Interpretations given by predicates on tuples of numbers -/

def model {ρT : Type} (m : ℕ) (rnum : ρT → ℕ) (Pred : ρT → List ℕ → Prop) : Interp := fun n =>
  {τ | ∃ R vs, rnum R = n ∧ τ = tw m vs ∧ (∀ v ∈ vs, v < 2 ^ m) ∧ Pred R vs}

theorem model_rel {ρT : Type} {m NB : ℕ} (hm : 0 < m) {rnum : ρT → ℕ}
    (hr : Function.Injective rnum) {Pred : ρT → List ℕ → Prop} {θ : Subst}
    (hθ : IsWSubst 0 w0 θ) {R : ρT} {bs : List ℕ}
    (h : AtomHolds w0 (model m rnum Pred) θ (.rel (rnum R) (bargs NB m bs))) :
    Pred R (bs.map (val NB m θ)) := by
  obtain ⟨⟨R', vs, hR, hτ, hvs, hP⟩, -⟩ := h
  rw [hr hR] at hP
  rw [bargs_map hθ] at hτ
  rwa [tw_injective hm (by simp [val_lt]) hvs hτ]

theorem model_mem {ρT : Type} {m NB : ℕ} {rnum : ρT → ℕ} {Pred : ρT → List ℕ → Prop}
    {θ : Subst} (hθ : IsWSubst 0 w0 θ) {R : ρT} {bs : List ℕ}
    (h : Pred R (bs.map (val NB m θ))) :
    (bargs NB m bs).map θ ∈ model m rnum Pred (rnum R) :=
  ⟨R, _, rfl, bargs_map hθ bs, by simp [val_lt], h⟩

end FCProof.Lower
