import Proof.Count

/-!
# Reading the interpreted structure: numbers and tuples
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable {q : Problem.Param} {prov : Bool}

/-! ### Value positions and values -/

variable (q prov) in
/-- The position of the value of class `c` of the element `a`. -/
noncomputable def idpPt (c : VC) (a : Option A) : BB q prov A :=
  mkPt q prov (.idp c a.isNone) (coordsOf a)

variable (q prov) in
/-- The value of class `c` of the element `a`: `2 ^ L + 2 ^ ρ`, `L` the rank of the marker and
`ρ` the rank of the position of the value. -/
noncomputable def val (c : VC) (a : Option A) : ℕ :=
  2 ^ rk q prov (markEl q prov (A := A)) + 2 ^ rk q prov (idpPt q prov c a)

theorem dom_idpPt {c : VC} {a : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c) :
    Dom (.idp c a.isNone) (coordsOf a) :=
  dom_one (dom_idp_true c) (dom_idp_false c) (mem_cls.mp h)

theorem tg_idpPt {c : VC} {a : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c) :
    tg (idpPt q prov c a) = .idp c a.isNone := mkPt_tg (dom_idpPt h)

theorem ix_idpPt {c : VC} {a : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c) :
    ix (idpPt q prov c a) = a := ix_mkPt (dom_idpPt h) rfl

theorem pos_idpPt {c : VC} {a : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c) :
    Spec.Pos q (idpPt q prov c a) := by
  rw [pos_iff, tg_idpPt h]; rfl

theorem pos_markEl : Spec.Pos q (markEl q prov (A := A)) := by
  rw [pos_iff, tg_markEl]; rfl

theorem pos_minEl : Spec.Pos q (minEl q prov (A := A)) := by
  rw [pos_iff, tg_minEl]; rfl

theorem rk_markEl_lt {c : VC} {a : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c) :
    rk q prov (markEl q prov (A := A)) < rk q prov (idpPt q prov c a) := by
  refine rk_lt pos_markEl (le_of_tg_lt ?_) fun he => ?_
  · rw [tg_markEl, tg_idpPt h, Tg.lt_iff]
    simp only [Tg.code]
    omega
  · have := congrArg tg he
    rw [tg_markEl, tg_idpPt h] at this
    exact Tg.noConfusion this

theorem val_inj {c c' : VC} {a a' : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c)
    (h' : a' ∈ cls (Xs A) (Ys A) (Zs A) c') (he : val q prov c a = val q prov c' a') :
    (c, a) = (c', a') := by
  rw [val, val, Nat.add_left_cancel_iff] at he
  have hr := Nat.pow_right_injective (le_refl 2) he
  have hp := rk_inj (pos_idpPt h) (pos_idpPt h') hr
  have ht := congrArg tg hp
  rw [tg_idpPt h, tg_idpPt h'] at ht
  have hi := congrArg ix hp
  rw [ix_idpPt h, ix_idpPt h'] at hi
  injection ht with hc
  rw [hc, hi]

theorem factorization_val {c : VC} {a : Option A} (h : a ∈ cls (Xs A) (Ys A) (Zs A) c) :
    (val q prov c a).factorization 2 = rk q prov (markEl q prov (A := A)) := by
  have hlt := rk_markEl_lt (q := q) (prov := prov) h
  set L := rk q prov (markEl q prov (A := A))
  set ρ := rk q prov (idpPt q prov c a)
  have : val q prov c a = 2 ^ L * (2 * 2 ^ (ρ - L - 1) + 1) := by
    rw [val, mul_add, mul_one, ← mul_assoc, ← pow_succ, ← pow_add]
    have : L + 1 + (ρ - L - 1) = ρ := by omega
    rw [this, add_comm]
  rw [this, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]

/-! ### Numbers -/

theorem num_eq {x : BB q prov A} {S : Set (BB q prov A)}
    (h : {p | Spec.Pos q p ∧ Spec.Bit q x p} = S) :
    Spec.num q x = ∑ᶠ p ∈ S, 2 ^ rk q prov p := by
  rw [Spec.num, binNum, h]
  rfl

theorem num_tupT {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) : Spec.num q t = 0 := by
  rw [Spec.num, binNum_congr (b' := fun _ => False), binNum_bot]
  intro p
  rw [bit_iff, ht]
  simp [Tg.isEnt, Tg.isTupU]

theorem num_tupU {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    Spec.num q t = 1 := by
  rw [num_eq (S := {minEl q prov}), finsum_mem_singleton, rk_minEl, pow_zero]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, bit_iff, ht, Tg.isEnt, Tg.isTupU,
    Bool.false_eq_true, false_and, false_or, true_and]
  rw [eq_minEl_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [pos_iff, h]; rfl

/-- The index of the value carried by an entry. -/
def ixv (e : BB q prov A) : Option A := if (tg e).dflag then none else some (co e (tg e).eci)

theorem ixv_mem {e : BB q prov A} (he : (tg e).isEnt = true) :
    ixv e ∈ cls (Xs A) (Ys A) (Zs A) (tg e).vc := by
  rw [mem_cls, ixv]
  by_cases hd : (tg e).dflag = true
  · left; rw [if_pos hd]
  · right
    rw [if_neg hd]
    refine ⟨_, ?_, rfl⟩
    have hdom := dom e
    rcases hx : tg e with _ | _ | _ | _ | ⟨c, d⟩ | _ | ⟨c, d⟩ <;> rw [hx] at he hd hdom <;>
      simp only [Tg.isEnt, Bool.false_eq_true, Tg.dflag] at he hd
    · simp only [Dom, hd, Bool.false_eq_true, if_false] at hdom
      obtain ⟨-, hx', hy', hz'⟩ := hdom
      cases c <;> assumption
    · simp only [Dom, hd, Bool.false_eq_true, if_false, Diag] at hdom
      cases c <;> exact hdom.1

theorem tg_ent {e : BB q prov A} (he : (tg e).isEnt = true) :
    (tg e).idpOf = .idp (tg e).vc (ixv e).isNone := by
  rw [ixv]
  rcases hx : tg e with _ | _ | _ | _ | ⟨c, d⟩ | _ | ⟨c, d⟩ <;> rw [hx] at he <;>
    simp only [Tg.isEnt, Bool.false_eq_true] at he <;> cases d <;> rfl

theorem bit_ent_iff {e p : BB q prov A} (he : (tg e).isEnt = true) :
    Spec.Bit q e p ↔ p = markEl q prov ∨ p = idpPt q prov (tg e).vc (ixv e) := by
  have hm := ixv_mem he
  rw [bit_iff, eq_markEl_iff]
  have hnt : (tg e).isTupU = false := by
    rcases hx : tg e <;> rw [hx] at he <;> simp_all [Tg.isEnt, Tg.isTupU]
  simp only [he, hnt, true_and, Bool.false_eq_true, false_and, or_false]
  refine or_congr Iff.rfl ?_
  rw [tg_ent he]
  constructor
  · rintro ⟨h1, h2⟩
    refine ext_one (by rw [h1]; rfl) (by rw [h1, tg_idpPt hm]) ?_
    rw [ix_idpPt hm, ix, h1]
    change (if (ixv e).isNone then none else some (co p 0)) = ixv e
    by_cases hd : (tg e).dflag = true
    · have h' : ixv e = none := by rw [ixv, if_pos hd]
      rw [h']; rfl
    · have h' : ixv e = some (co e (tg e).eci) := by rw [ixv, if_neg hd]
      rw [h', h2]; rfl
  · rintro rfl
    refine ⟨tg_idpPt hm, ?_⟩
    rw [idpPt, mkPt_co (dom_idpPt hm), ixv]
    by_cases hd : (tg e).dflag = true
    · rw [if_pos hd, dflag_co hd]; rfl
    · rw [if_neg hd]; rfl

theorem num_ent {e : BB q prov A} (he : (tg e).isEnt = true) :
    Spec.num q e = val q prov (tg e).vc (ixv e) := by
  have hm := ixv_mem he
  rw [num_eq (S := {markEl q prov, idpPt q prov (tg e).vc (ixv e)}), finsum_mem_pair, val]
  · intro h
    have := congrArg tg h
    rw [tg_markEl, tg_idpPt hm] at this
    exact Tg.noConfusion this
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [bit_ent_iff he]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨pos_markEl, Or.inl rfl⟩
      · exact ⟨pos_idpPt hm, Or.inr rfl⟩

end Proof
