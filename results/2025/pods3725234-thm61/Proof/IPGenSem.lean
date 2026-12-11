import Proof.IPGen
import DescriptiveComplexity.Numbers.BinEnum
import Mathlib.Data.Fintype.Sort

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The interpreted program, read off

Unfolding of the relations of `ipI S`, its order (a linear order), and the enumeration of its
positions (`binEnum_pos`): the position of block `j` carrying `(a, b)` has rank
`j N² + rank a · N + rank b`.
-/

namespace CF.IPGen

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} (S : Sys L)
variable {A : Type} [L.Structure A] [LinearOrder A]

/-- The interpreted program. -/
abbrev Out (S : Sys L) (A : Type) [L.Structure A] [LinearOrder A] : Type := (ipI S).Map A

/-- An element of the interpreted program. -/
def ot (t : Tg S.NF S.BF S.RF S.mN) (v : Fin 5 → A) : Out S A := (t, v)

@[simp] theorem ot_fst (t : Tg S.NF S.BF S.RF S.mN) (v : Fin 5 → A) : (ot S t v).1 = t := rfl
@[simp] theorem ot_snd (t : Tg S.NF S.BF S.RF S.mN) (v : Fin 5 → A) : (ot S t v).2 = v := rfl

/-! ### Tuples -/

section Tuples

variable {A' : Type}

/-- The index part of a tuple. -/
def ix (v : Fin 5 → A') : Fin 3 → A' := fun k => v ⟨k.val, by omega⟩

/-- The tuple with a given index part and position part. -/
def mkv (idx : Fin 3 → A') (a b : A') : Fin 5 → A' := ![idx 0, idx 1, idx 2, a, b]

@[simp] theorem ix_mkv (idx : Fin 3 → A') (a b : A') : ix (mkv idx a b) = idx := by
  funext k; fin_cases k <;> rfl

@[simp] theorem mkv_three (idx : Fin 3 → A') (a b : A') : mkv idx a b 3 = a := rfl
@[simp] theorem mkv_four (idx : Fin 3 → A') (a b : A') : mkv idx a b 4 = b := rfl

theorem mkv_ix (v : Fin 5 → A') : mkv (ix v) (v 3) (v 4) = v := by
  funext k; fin_cases k <;> rfl

/-- Tuples are index parts with position parts. -/
def tupEquiv : (Fin 5 → A') ≃ (Fin 3 → A') × A' × A' where
  toFun v := (ix v, v 3, v 4)
  invFun p := mkv p.1 p.2.1 p.2.2
  left_inv v := mkv_ix v
  right_inv p := by simp

/-- Two index parts as a valuation of `Fin 2 × Fin 3`. -/
def pr2 (a b : Fin 3 → A') : Fin 2 × Fin 3 → A' := fun q => if q.1 = 0 then a q.2 else b q.2

end Tuples

/-! ### Realization of the builders -/

section Realize

variable {n : ℕ} {v : Fin n × Fin 5 → A}

theorem realize_rel2 (i j : Fin n) (φ : (LO L).Formula (Fin 2 × Fin 3)) :
    (rel2 i j φ).Realize v ↔ φ.Realize (pr2 (fun k => v (iv i k)) (fun k => v (iv j k))) := by
  rw [rel2, Formula.realize_relabel]
  have : (v ∘ fun p : Fin 2 × Fin 3 => if p.1 = 0 then iv i p.2 else iv j p.2) =
      pr2 (fun k => v (iv i k)) (fun k => v (iv j k)) := by
    funext p
    simp only [Function.comp_apply, pr2]
    split_ifs <;> rfl
  rw [this]

theorem realize_rel1 (i : Fin n) (φ : (LO L).Formula (Fin 3)) :
    (rel1 i φ).Realize v ↔ φ.Realize (fun k => v (iv i k)) := by
  rw [rel1, Formula.realize_relabel]
  rfl

@[simp] theorem realize_canonF (i : Fin n) :
    (canonF (L := L) i).Realize v ↔ (∀ a, v (i, 3) ≤ a) ∧ ∀ a, v (i, 4) ≤ a := by
  simp [canonF]

@[simp] theorem realize_canonPF (i : Fin n) :
    (canonPF (L := L) i).Realize v ↔
      (∀ a, v (i, 0) ≤ a) ∧ (∀ a, v (i, 1) ≤ a) ∧ ∀ a, v (i, 2) ≤ a := by
  simp [canonPF]

@[simp] theorem realize_posAtF (j p : Fin n) :
    (posAtF (L := L) j p).Realize v ↔ ((∀ a, v (p, 0) ≤ a) ∧ (∀ a, v (p, 1) ≤ a) ∧
      ∀ a, v (p, 2) ≤ a) ∧ v (p, 3) = v (j, 3) ∧ v (p, 4) = v (j, 4) := by
  simp [posAtF]

theorem realize_minPosF {mN : ℕ} (jp : Fin (mN + 1)) (p : Fin n) :
    (minPosF (L := L) jp p).Realize v ↔ jp.val = 0 ∧ ((∀ a, v (p, 0) ≤ a) ∧
      (∀ a, v (p, 1) ≤ a) ∧ ∀ a, v (p, 2) ≤ a) ∧ (∀ a, v (p, 3) ≤ a) ∧ ∀ a, v (p, 4) ≤ a := by
  unfold minPosF
  split_ifs with h <;> simp [h]

theorem realize_mPosF {mN : ℕ} (jp : Fin (mN + 1)) (p : Fin n) :
    (mPosF (L := L) jp p).Realize v ↔ jp.val + 1 = mN ∧ ((∀ a, v (p, 0) ≤ a) ∧
      (∀ a, v (p, 1) ≤ a) ∧ ∀ a, v (p, 2) ≤ a) ∧ (∀ a, a ≤ v (p, 3)) ∧ ∀ a, a ≤ v (p, 4) := by
  unfold mPosF
  split_ifs with h <;> simp [h]

theorem realize_eqTupF (i j : Fin n) :
    (eqTupF (L := L) i j).Realize v ↔ (fun k => v (i, k)) = fun k => v (j, k) := by
  simp only [eqTupF, Formula.realize_inf, Formula.realize_equal, Term.realize_var]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext k
    fin_cases k <;> assumption
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4⟩

/-- A lexicographic key of a tuple. -/
def tkey {A' : Type} (w : Fin 5 → A') : A' ×ₗ (A' ×ₗ (A' ×ₗ (A' ×ₗ A'))) :=
  toLex (w 0, toLex (w 1, toLex (w 2, toLex (w 3, w 4))))

theorem tkey_injective {A' : Type} : Function.Injective (tkey (A' := A')) := by
  intro w w' h
  simp only [tkey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  funext k
  fin_cases k <;> assumption

theorem realize_lexF (i j : Fin n) :
    (lexF (L := L) i j).Realize v ↔ tkey (fun k => v (i, k)) ≤ tkey (fun k => v (j, k)) := by
  simp only [lexF, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Term.realize_var, realize_ltF, realize_leF, tkey, Prod.Lex.toLex_le_toLex]

end Realize

/-! ### The relations of the program -/

section Rel

variable {S}

/-- The valuation of a coefficient atom. -/
def vv3 (r j p : Out S A) : Fin 3 × Fin 5 → A := fun q => (![r, j, p] q.1).2 q.2

/-- The valuation of a binary atom. -/
def vv2 (r p : Out S A) : Fin 2 × Fin 5 → A := fun q => (![r, p] q.1).2 q.2

theorem ipCoef_iff (r j p : Out S A) :
    IPCoef r j p ↔ (coefF S r.1 j.1 p.1).Realize (vv3 r j p) := Iff.rfl

theorem ipRhs_iff (r p : Out S A) : IPRhs r p ↔ (rhsF S r.1 p.1).Realize (vv2 r p) := Iff.rfl

theorem ipLe_iff' (r p : Out S A) : IPLe r p ↔ (leTF S r.1 p.1).Realize (vv2 r p) := Iff.rfl

theorem ipCol_iff (o : Out S A) : IPCol o ↔
    (∃ f j, o.1 = .num f j) ∨ (∃ f j, o.1 = .cnum f j) ∨
      ((∃ g, o.1 = .bit g) ∨ (∃ g, o.1 = .cbit g)) ∧ (∀ a, o.2 3 ≤ a) ∧ ∀ a, o.2 4 ≤ a := by
  show (match o.1 with
      | .num _ _ | .cnum _ _ => ⊤
      | .bit _ | .cbit _ => canonF 0
      | _ => (⊥ : (LO L).Formula (Fin 1 × Fin 5))).Realize _ ↔ _
  rcases o with ⟨t, w⟩
  cases t <;> simp [vv3]

theorem ipRow_iff (o : Out S A) : IPRow o ↔
    (∃ ρ, o.1 = .row ρ ∧ (S.dom ρ).Realize (ix o.2) ∧ (∀ a, o.2 3 ≤ a) ∧ ∀ a, o.2 4 ≤ a) ∨
      (∃ f j, o.1 = .crow f j) ∨ ((∃ g, o.1 = .cbrow g) ∧ (∀ a, o.2 3 ≤ a) ∧ ∀ a, o.2 4 ≤ a) := by
  show (match o.1 with
      | .row ρ => rel1 0 (S.dom ρ) ⊓ canonF 0
      | .crow _ _ => ⊤
      | .cbrow _ => canonF 0
      | _ => (⊥ : (LO L).Formula (Fin 1 × Fin 5))).Realize _ ↔ _
  rcases o with ⟨t, w⟩
  cases t <;> simp [realize_rel1]
  intro _ _
  rfl

theorem ipPosn_iff (o : Out S A) : IPPosn o ↔
    (∃ j, o.1 = .pos j) ∧ (∀ a, o.2 0 ≤ a) ∧ (∀ a, o.2 1 ≤ a) ∧ ∀ a, o.2 2 ≤ a := by
  show (match o.1 with
      | .pos _ => canonPF 0
      | _ => (⊥ : (LO L).Formula (Fin 1 × Fin 5))).Realize _ ↔ _
  rcases o with ⟨t, w⟩
  cases t <;> simp

theorem ipLe_iff (r p : Out S A) : IPLe r p ↔ toLex (tk S r.1, tkey r.2) ≤ toLex (tk S p.1, tkey p.2) := by
  rw [ipLe_iff', leTF, Prod.Lex.toLex_le_toLex]
  split_ifs with h1 h2
  · simp [h1]
  · simp only [Formula.realize_bot, false_iff]
    omega
  · rw [realize_lexF]
    have : tk S r.1 = tk S p.1 := by omega
    simp only [this, lt_self_iff_false, true_and, false_or]
    rfl

theorem isLinOrd_ipLe : IsLinOrd (IPLe (A := Out S A)) := by
  have hK : IsLinOrd (fun a b : ℕ ×ₗ (A ×ₗ (A ×ₗ (A ×ₗ (A ×ₗ A)))) => a ≤ b) :=
    ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩
  refine isLinOrd_of_key hK (fun o : Out S A => toLex (tk S o.1, tkey o.2)) ?_ ipLe_iff
  intro o o' h
  simp only [toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext (tk_injective S h.1) (tkey_injective h.2)

end Rel

/-! ### The positions -/

theorem lex3 {n j j' x x' y y' : ℕ} (hx : x < n) (hx' : x' < n) (hy : y < n) (hy' : y' < n) :
    j * (n * n) + x * n + y ≤ j' * (n * n) + x' * n + y' ↔
      j < j' ∨ (j = j' ∧ (x < x' ∨ (x = x' ∧ y ≤ y'))) := by
  have key2 : ∀ {m a a' b b' : ℕ}, b < m → b' < m →
      (a * m + b ≤ a' * m + b' ↔ a < a' ∨ (a = a' ∧ b ≤ b')) := by
    intro m a a' b b' hb hb'
    constructor
    · intro h
      rcases lt_trichotomy a a' with h1 | h1 | h1
      · exact Or.inl h1
      · subst h1; right; exact ⟨rfl, by omega⟩
      · exfalso
        have : (a' + 1) * m ≤ a * m := Nat.mul_le_mul_right m h1
        nlinarith
    · rintro (h1 | ⟨rfl, h2⟩)
      · have : (a + 1) * m ≤ a' * m := Nat.mul_le_mul_right m h1
        nlinarith
      · omega
  have hxy : x * n + y < n * n := by nlinarith
  have hxy' : x' * n + y' < n * n := by nlinarith
  rw [show j * (n * n) + x * n + y = j * (n * n) + (x * n + y) by ring,
    show j' * (n * n) + x' * n + y' = j' * (n * n) + (x' * n + y') by ring, key2 hxy hxy', key2 hy hy']

section Pos

variable [Finite A] [Nonempty A]
variable {S}

/-- The minimum of the input. -/
noncomputable def m0 (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : A :=
  (Finite.exists_min (id : A → A)).choose

theorem m0_le (a : A) : m0 A ≤ a := (Finite.exists_min (id : A → A)).choose_spec a

/-- The maximum of the input. -/
noncomputable def m1 (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : A :=
  (Finite.exists_max (id : A → A)).choose

theorem le_m1 (a : A) : a ≤ m1 A := (Finite.exists_max (id : A → A)).choose_spec a

theorem eq_m0 {a : A} (h : ∀ b, a ≤ b) : a = m0 A := le_antisymm (h _) (m0_le a)
theorem eq_m1 {a : A} (h : ∀ b, b ≤ a) : a = m1 A := le_antisymm (le_m1 a) (h _)

/-- The (classical) enumeration of a finite input. -/
@[instance_reducible] noncomputable def ftA (A : Type) [Finite A] : Fintype A := Fintype.ofFinite A

/-- The size of the input. -/
noncomputable def NA (A : Type) [Finite A] : ℕ := Nat.card A

theorem NA_pos : 0 < NA A := Nat.card_pos

/-- The increasing enumeration of the input. -/
noncomputable def ea (A : Type) [LinearOrder A] [Finite A] : Fin (NA A) ≃o A :=
  letI := Fintype.ofFinite A
  monoEquivOfFin A (by rw [NA, Nat.card_eq_fintype_card])

/-- The rank of an element of the input. -/
noncomputable def ra (a : A) : ℕ := ((ea A).symm a : ℕ)

theorem ra_lt (a : A) : ra a < NA A := ((ea A).symm a).2

theorem ra_le_iff {a b : A} : ra a ≤ ra b ↔ a ≤ b := by
  rw [ra, ra, ← Fin.le_def, OrderIso.le_iff_le]

theorem ra_lt_iff {a b : A} : ra a < ra b ↔ a < b := by
  rw [ra, ra, ← Fin.lt_def, OrderIso.lt_iff_lt]

theorem ra_inj {a b : A} (h : ra a = ra b) : a = b :=
  (ea A).symm.injective (Fin.ext h)

theorem ra_m0 : ra (m0 A) = 0 := by
  have h := ra_le_iff.mpr (m0_le ((ea A) ⟨0, NA_pos⟩))
  rw [ra, ra, OrderIso.symm_apply_apply] at h
  simp only at h
  rw [ra]
  omega

theorem ra_m1 : ra (m1 A) = NA A - 1 := by
  have h1 := ra_lt (m1 A)
  have h := ra_le_iff.mpr (le_m1 ((ea A) ⟨NA A - 1, by have := NA_pos (A := A); omega⟩))
  rw [ra, ra, OrderIso.symm_apply_apply] at h
  simp only at h
  rw [ra] at h1
  rw [ra]
  omega

/-- The canonical (minimal) index part. -/
noncomputable def z3 (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : Fin 3 → A := fun _ => m0 A

/-- The position of block `j` carrying `(a, b)`. -/
noncomputable def pe (j : Fin (S.mN + 1)) (a b : A) : Out S A := ot S (Tg.pos j) (mkv (z3 A) a b)

/-- Its rank. -/
noncomputable def prk (j : ℕ) (a b : A) : ℕ := j * (NA A * NA A) + ra a * NA A + ra b

/-- The rank function on positions. -/
noncomputable def R (o : Out S A) : ℕ :=
  match o.1 with
  | .pos j => prk j (o.2 3) (o.2 4)
  | _ => 0

@[simp] theorem R_pe (j : Fin (S.mN + 1)) (a b : A) : R (pe (S := S) j a b) = prk j a b := rfl

theorem ipPosn_pe (j : Fin (S.mN + 1)) (a b : A) : IPPosn (pe (S := S) j a b) := by
  rw [ipPosn_iff]
  exact ⟨⟨j, rfl⟩, fun c => m0_le c, fun c => m0_le c, fun c => m0_le c⟩

theorem eq_pe {o : Out S A} (h : IPPosn o) : ∃ j, o = pe j (o.2 3) (o.2 4) := by
  rw [ipPosn_iff] at h
  obtain ⟨⟨j, hj⟩, h0, h1, h2⟩ := h
  refine ⟨j, Prod.ext hj ?_⟩
  funext k
  fin_cases k
  · exact eq_m0 h0
  · exact eq_m0 h1
  · exact eq_m0 h2
  · rfl
  · rfl

theorem eq_pe' {o : Out S A} (h : IPPosn o) : ∃ j a b, o = pe j a b := by
  obtain ⟨j, hj⟩ := eq_pe h
  exact ⟨j, _, _, hj⟩

theorem tkey_mkv_le {a b a' b' : A} :
    tkey (mkv (z3 A) a b) ≤ tkey (mkv (z3 A) a' b') ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp [tkey, mkv, z3, Prod.Lex.toLex_le_toLex]

theorem ipLe_pe (j j' : Fin (S.mN + 1)) (a b a' b' : A) :
    IPLe (pe (S := S) j a b) (pe j' a' b') ↔ prk j a b ≤ prk j' a' b' := by
  rw [ipLe_iff, Prod.Lex.toLex_le_toLex]
  simp only [pe, tk, ot_fst, ot_snd]
  rw [tkey_mkv_le, prk, prk, lex3 (ra_lt a) (ra_lt a') (ra_lt b) (ra_lt b'), ra_lt_iff,
    ra_le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨rfl, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, h3⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨ra_inj h2, h3⟩

/-- The total number of positions. -/
noncomputable def T (S : Sys L) (A : Type) [Finite A] : ℕ := (S.mN + 1) * (NA A * NA A)

theorem prk_lt (j : Fin (S.mN + 1)) (a b : A) : prk j a b < T S A := by
  have h1 := ra_lt a
  have h2 := ra_lt b
  have : ra a * NA A + ra b < NA A * NA A := by nlinarith
  have : (j : ℕ) * (NA A * NA A) + (NA A * NA A) ≤ (S.mN + 1) * (NA A * NA A) := by
    have := j.2
    nlinarith
  unfold prk T
  omega

/-- The enumeration of the positions. -/
noncomputable def epos (i : Fin (T S A)) : Out S A :=
  pe ⟨i / (NA A * NA A), by
      have := i.2; unfold T at this
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    (ea A ⟨i / NA A % NA A, Nat.mod_lt _ NA_pos⟩) (ea A ⟨i % NA A, Nat.mod_lt _ NA_pos⟩)

theorem R_epos (i : Fin (T S A)) : R (epos i) = i := by
  rw [epos, R_pe, prk, ra, ra, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
  have h1 := Nat.div_add_mod (i : ℕ) (NA A * NA A)
  have h2 : (i : ℕ) % (NA A * NA A) = (i : ℕ) % NA A + NA A * ((i : ℕ) / NA A % NA A) :=
    Nat.mod_mul
  rw [h2] at h1
  simp only
  linarith

theorem epos_prk (j : Fin (S.mN + 1)) (a b : A) :
    epos ⟨prk j a b, prk_lt j a b⟩ = pe j a b := by
  have hn := NA_pos (A := A)
  have ha := ra_lt a
  have hb := ra_lt b
  have hx : ra a * NA A + ra b < NA A * NA A := by nlinarith
  have hdiv : prk j a b / (NA A * NA A) = j := by
    unfold prk
    rw [show (j : ℕ) * (NA A * NA A) + ra a * NA A + ra b =
      (ra a * NA A + ra b) + (NA A * NA A) * j by ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hx, zero_add]
  have hdiv2 : prk j a b / NA A % NA A = ra a := by
    unfold prk
    rw [show (j : ℕ) * (NA A * NA A) + ra a * NA A + ra b =
      ra b + NA A * (j * NA A + ra a) by ring, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hb, zero_add, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
  have hmod : prk j a b % NA A = ra b := by
    unfold prk
    rw [show (j : ℕ) * (NA A * NA A) + ra a * NA A + ra b =
      ra b + NA A * (j * NA A + ra a) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  simp only [epos]
  congr 1
  · exact Fin.ext hdiv
  · rw [show (⟨prk j a b / NA A % NA A, _⟩ : Fin (NA A)) = (ea A).symm a from Fin.ext hdiv2]
    simp
  · rw [show (⟨prk j a b % NA A, _⟩ : Fin (NA A)) = (ea A).symm b from Fin.ext hmod]
    simp

theorem epos_R {o : Out S A} (h : IPPosn o) : ∃ i, o = epos i ∧ (i : ℕ) = R o := by
  obtain ⟨j, hj⟩ := eq_pe h
  refine ⟨⟨prk j (o.2 3) (o.2 4), prk_lt _ _ _⟩, ?_, ?_⟩
  · rw [epos_prk]; exact hj
  · conv_rhs => rw [hj]
    rfl

theorem binEnum_pos : BinEnum (IPLe (A := Out S A)) IPPosn (epos (S := S) (A := A)) where
  injective i i' h := by
    have := congrArg R h
    rw [R_epos, R_epos] at this
    exact Fin.ext this
  posn_iff q := by
    constructor
    · intro h
      obtain ⟨i, hi, -⟩ := epos_R h
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ipPosn_pe _ _ _
  le_iff i i' := by
    simp only [epos]
    rw [ipLe_pe, ← R_pe, ← R_pe]
    have h1 := R_epos (S := S) i
    have h2 := R_epos (S := S) i'
    simp only [epos] at h1 h2
    rw [h1, h2]
    rfl

theorem bitRank_pe (j : Fin (S.mN + 1)) (a b : A) :
    bitRank IPLe IPPosn (pe (S := S) j a b) = prk j a b := by
  rw [← epos_prk, binEnum_pos.bitRank_eq]

end Pos

end CF.IPGen
