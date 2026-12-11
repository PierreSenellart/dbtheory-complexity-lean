import Proof.Enc

/-!
# The languages of the atoms of the reduction

The alphabet of the query has, beside the letters of the encoding, one marker letter per
atom `x' —Lⱼ→ y'` and one more letter `dd`. With them

* `K = K₀ ∪ {dd}`, and
* `Lⱼ = Gⱼ ∪ F ∪ {cⱼ} ∪ {dd}`,

so that the side conditions of Proposition 6.1 hold by construction: no language is empty
or contains `ε`, and `cⱼ ∈ Lⱼ` has no factor in `⋂ⱼ Lⱼ` (there are at least two atoms).
The containment `K ⊆ A* (⋂ⱼ Lⱼ) A*` is then the absence of tilings.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

/-- The letters of the query. -/
inductive FL (A : Type)
  | core (ℓ : Ltr A)
  | cm0 (b : Bool)
  | cmD (d : A)
  | dd

variable {A : Type} [Language.wtile.Structure A]

/-- The letters of the alphabet. -/
def FL.Valid : FL A → Prop
  | .core ℓ => ℓ.Valid
  | .cmD d => WTDig d
  | _ => True

namespace Aut

variable {Q : Type}

/-- An automaton on the letters of the encoding, read on the letters of the query. -/
def lift (N : Aut Q (Ltr A)) : Aut Q (FL A) where
  init := N.init
  final := N.final
  step p a q := match a with
    | .core ℓ => N.step p ℓ q
    | _ => False

theorem run_lift (N : Aut Q (Ltr A)) : ∀ (w : List (FL A)) (p q : Q),
    N.lift.Run p w q ↔ ∃ u, w = u.map FL.core ∧ N.Run p u q
  | [], p, q => by
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨u, hu, hr⟩
      rcases u with _ | _
      · exact hr
      · cases hu
  | a :: w, p, q => by
    simp only [Run]
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases a with ℓ | _ | _ | _
      · obtain ⟨u, rfl, hu⟩ := (run_lift N w r q).mp hr
        exact ⟨ℓ :: u, rfl, r, hs, hu⟩
      all_goals exact hs.elim
    · rintro ⟨u, hu, hrun⟩
      rcases u with _ | ⟨ℓ, u⟩
      · cases hu
      · simp only [List.map_cons, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨r, hs, hr⟩ := hrun
        exact ⟨r, hs, (run_lift N _ r q).mpr ⟨u, rfl, hr⟩⟩

theorem acc_lift (N : Aut Q (Ltr A)) (w : List (FL A)) :
    N.lift.Acc w ↔ ∃ u, w = u.map FL.core ∧ N.Acc u := by
  constructor
  · rintro ⟨p, q, hp, hq, hr⟩
    obtain ⟨u, rfl, hu⟩ := (run_lift N w p q).mp hr
    exact ⟨u, rfl, p, q, hp, hq, hu⟩
  · rintro ⟨u, rfl, p, q, hp, hq, hu⟩
    exact ⟨p, q, hp, hq, (run_lift N _ p q).mpr ⟨u, rfl, hu⟩⟩

end Aut

/-- The bottom-row automaton, guarded by `hl`. -/
def KAut' (hl : Prop) : Aut (KSt A) (Ltr A) := { KAut with init := fun p => p = .k0 ∧ hl }

/-- The automaton of `K`. -/
def KFull (hl : Prop) : Aut (KSt A ⊕ Bool) (FL A) :=
  (KAut' (A := A) hl).lift.union (Aut.single .dd)

/-- The automaton of `Lⱼ` for the atoms comparing tiles. -/
def LFull0 (b : Bool) : Aut ((GSt A ⊕ FSt A) ⊕ (Bool ⊕ Bool)) (FL A) :=
  ((GAut (A := A)).lift.union (FAut (A := A)).lift).union
    ((Aut.single (FL.cm0 b)).union (Aut.single .dd))

/-- The automaton of `Lⱼ` for the atom comparing the bits of the digit `d`. -/
def LFullD (d : A) : Aut ((DSt ⊕ FSt A) ⊕ (Bool ⊕ Bool)) (FL A) :=
  ((DAut d).lift.union (FAut (A := A)).lift).union
    ((Aut.single (FL.cmD d)).union (Aut.single .dd))

/-- The intersection of all the `Lⱼ`. -/
def LAll (v : List (FL A)) : Prop :=
  (∀ b, (LFull0 b).Acc v) ∧ ∀ d, WTDig d → (LFullD d).Acc v

theorem run_kaut' (hl : Prop) : ∀ (w : List (Ltr A)) (p q : KSt A),
    (KAut' hl).Run p w q ↔ KAut.Run p w q
  | [], _, _ => Iff.rfl
  | a :: w, p, q => by
    simp only [Aut.Run]
    exact exists_congr fun r => and_congr Iff.rfl (run_kaut' hl w r q)

theorem kfull_acc (hl : Prop) (w : List (FL A)) :
    (KFull hl).Acc w ↔ (hl ∧ ∃ u, w = u.map FL.core ∧ KAut.Acc u) ∨ w = [.dd] := by
  rw [KFull, Aut.acc_union, Aut.acc_lift, Aut.acc_single]
  constructor
  · rintro (⟨u, rfl, p, q, ⟨rfl, hl'⟩, hq, hr⟩ | h)
    · exact Or.inl ⟨hl', u, rfl, .k0, q, rfl, hq, (run_kaut' hl u _ _).mp hr⟩
    · exact Or.inr h
  · rintro (⟨hl', u, rfl, p, q, rfl, hq, hr⟩ | h)
    · exact Or.inl ⟨u, rfl, .k0, q, ⟨rfl, hl'⟩, hq, (run_kaut' hl u _ _).mpr hr⟩
    · exact Or.inr h

theorem lfull0_acc (b : Bool) (v : List (FL A)) :
    (LFull0 b).Acc v ↔ (∃ u, v = u.map FL.core ∧ (GAut.Acc u ∨ FAut.Acc u)) ∨
      v = [.cm0 b] ∨ v = [.dd] := by
  rw [LFull0, Aut.acc_union, Aut.acc_union, Aut.acc_union, Aut.acc_lift, Aut.acc_lift,
    Aut.acc_single, Aut.acc_single]
  constructor
  · rintro ((⟨u, rfl, h⟩ | ⟨u, rfl, h⟩) | h)
    · exact Or.inl ⟨u, rfl, Or.inl h⟩
    · exact Or.inl ⟨u, rfl, Or.inr h⟩
    · exact Or.inr h
  · rintro (⟨u, rfl, h | h⟩ | h)
    · exact Or.inl (Or.inl ⟨u, rfl, h⟩)
    · exact Or.inl (Or.inr ⟨u, rfl, h⟩)
    · exact Or.inr h

theorem lfullD_acc (d : A) (v : List (FL A)) :
    (LFullD d).Acc v ↔ (∃ u, v = u.map FL.core ∧ ((DAut d).Acc u ∨ FAut.Acc u)) ∨
      v = [.cmD d] ∨ v = [.dd] := by
  rw [LFullD, Aut.acc_union, Aut.acc_union, Aut.acc_union, Aut.acc_lift, Aut.acc_lift,
    Aut.acc_single, Aut.acc_single]
  constructor
  · rintro ((⟨u, rfl, h⟩ | ⟨u, rfl, h⟩) | h)
    · exact Or.inl ⟨u, rfl, Or.inl h⟩
    · exact Or.inl ⟨u, rfl, Or.inr h⟩
    · exact Or.inr h
  · rintro (⟨u, rfl, h | h⟩ | h)
    · exact Or.inl (Or.inl ⟨u, rfl, h⟩)
    · exact Or.inl (Or.inr ⟨u, rfl, h⟩)
    · exact Or.inr h

/-! ### No language contains the empty word -/

theorem not_kacc_nil : ¬KAut.Acc ([] : List (Ltr A)) := by
  rintro ⟨p, q, rfl, rfl, h⟩
  cases h

theorem not_facc_nil : ¬FAut.Acc ([] : List (Ltr A)) := by
  rintro ⟨p, q, rfl, rfl, h⟩
  cases h

theorem not_gacc_nil : ¬GAut.Acc ([] : List (Ltr A)) := by
  rintro ⟨p, q, rfl, rfl, h⟩
  cases h

theorem not_dacc_nil (d : A) : ¬(DAut d).Acc ([] : List (Ltr A)) := by
  rintro ⟨p, q, rfl, rfl, h⟩
  cases h

theorem not_kfull_nil (hl : Prop) : ¬(KFull (A := A) hl).Acc [] := by
  rw [kfull_acc]
  rintro (⟨-, u, hu, h⟩ | h)
  · rcases u with _ | _
    · exact not_kacc_nil h
    · cases hu
  · cases h

theorem not_lfull0_nil (b : Bool) : ¬(LFull0 (A := A) b).Acc [] := by
  rw [lfull0_acc]
  rintro (⟨u, hu, h | h⟩ | h | h)
  · rcases u with _ | _
    · exact not_gacc_nil h
    · cases hu
  · rcases u with _ | _
    · exact not_facc_nil h
    · cases hu
  · cases h
  · cases h

theorem not_lfullD_nil (d : A) : ¬(LFullD d).Acc [] := by
  rw [lfullD_acc]
  rintro (⟨u, hu, h | h⟩ | h | h)
  · rcases u with _ | _
    · exact not_dacc_nil d h
    · cases hu
  · rcases u with _ | _
    · exact not_facc_nil h
    · cases hu
  · cases h
  · cases h

/-! ### The intersection on words of the encoding -/

theorem infix_map_core {v : List (FL A)} {u : List (Ltr A)} (h : v <:+: u.map FL.core) :
    ∃ v', v = v'.map FL.core ∧ v' <:+: u := by
  obtain ⟨x, -, hx⟩ := infix_sub _ h
  refine ⟨sub u x (x + v.length), ?_, sub_infix _ _ _⟩
  rw [hx]
  simp only [sub, List.map_take, List.map_drop]
  simp

theorem map_core_inj {u v : List (Ltr A)} (h : u.map FL.core = v.map FL.core) : u = v :=
  List.map_injective_iff.mpr (fun a b h => by cases h; rfl) h

theorem lAll_core (u : List (Ltr A)) : LAll (u.map FL.core) ↔ FAut.Acc u ∨ GAll u := by
  have hnot : ∀ x : FL A, x ≠ .core (Ltr.dollar) → ¬(u.map FL.core = [x] ∧ ∀ ℓ, x ≠ .core ℓ) :=
    fun _ _ h => by
      obtain ⟨h1, h2⟩ := h
      rcases u with _ | ⟨ℓ, _ | _⟩
      · cases h1
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
        exact h2 ℓ h1.symm
      · simp at h1
  have hc0 : ∀ b, u.map FL.core ≠ [.cm0 b] := by
    intro b h
    rcases u with _ | ⟨ℓ, _ | _⟩ <;> simp at h
  have hcD : ∀ d, u.map FL.core ≠ [.cmD d] := by
    intro d h
    rcases u with _ | ⟨ℓ, _ | _⟩ <;> simp at h
  have hdd : u.map FL.core ≠ [.dd] := by
    intro h
    rcases u with _ | ⟨ℓ, _ | _⟩ <;> simp at h
  have h0 : ∀ b, (LFull0 b).Acc (u.map FL.core) ↔ GAut.Acc u ∨ FAut.Acc u := by
    intro b
    rw [lfull0_acc]
    constructor
    · rintro (⟨u', hu', h⟩ | h | h)
      · rwa [map_core_inj hu'.symm] at h
      · exact absurd h (hc0 b)
      · exact absurd h hdd
    · exact fun h => Or.inl ⟨u, rfl, h⟩
  have hD : ∀ d, (LFullD d).Acc (u.map FL.core) ↔ (DAut d).Acc u ∨ FAut.Acc u := by
    intro d
    rw [lfullD_acc]
    constructor
    · rintro (⟨u', hu', h⟩ | h | h)
      · rwa [map_core_inj hu'.symm] at h
      · exact absurd h (hcD d)
      · exact absurd h hdd
    · exact fun h => Or.inl ⟨u, rfl, h⟩
  unfold LAll GAll
  simp only [h0, hD]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hf : FAut.Acc u
    · exact Or.inl hf
    · refine Or.inr ⟨(h1 false).resolve_right hf, fun d hd => (h2 d hd).resolve_right hf⟩
  · rintro (hf | ⟨hg, hd⟩)
    · exact ⟨fun _ => Or.inr hf, fun _ _ => Or.inr hf⟩
    · exact ⟨fun _ => Or.inl hg, fun d h => Or.inl (hd d h)⟩

/-! ### The containment and the tilings -/

theorem valid_map_core (u : List (Ltr A)) :
    (∀ ℓ ∈ u.map FL.core, ℓ.Valid) ↔ ∀ ℓ ∈ u, ℓ.Valid := by
  simp [FL.Valid]

variable [Finite A]

/-- **The containment is the absence of tilings.** -/
theorem containment_iff (hl : Prop) (hlin : hl → IsLinOrd (WTLe (A := A))) :
    (∀ w : List (FL A), (∀ ℓ ∈ w, ℓ.Valid) → (KFull hl).Acc w → HasFactor LAll w) ↔
      (hl → ¬(wideTileData A).CorridorTileable) := by
  constructor
  · intro hcont hl' htil
    obtain ⟨u, hval, hK, hF, hG⟩ := (enc_iff (hlin hl')).mpr htil
    obtain ⟨v, hv, hL⟩ := hcont (u.map FL.core) ((valid_map_core u).mpr hval)
      ((kfull_acc hl _).mpr (Or.inl ⟨hl', u, rfl, hK⟩))
    obtain ⟨v', rfl, hv'⟩ := infix_map_core hv
    rcases (lAll_core v').mp hL with h | h
    · exact hF ⟨v', hv', h⟩
    · exact hG ⟨v', hv', h⟩
  · intro h w hval hK
    rcases (kfull_acc hl w).mp hK with ⟨hl', u, rfl, hKu⟩ | rfl
    · have hval' := (valid_map_core u).mp hval
      by_contra hno
      apply h hl'
      refine (enc_iff (hlin hl')).mp ⟨u, hval', hKu, fun ⟨v, hv, hF⟩ => hno ?_,
        fun ⟨v, hv, hG⟩ => hno ?_⟩
      · exact ⟨v.map FL.core, hv.map _, (lAll_core v).mpr (Or.inl hF)⟩
      · exact ⟨v.map FL.core, hv.map _, (lAll_core v).mpr (Or.inr hG)⟩
    · refine ⟨[.dd], List.infix_refl _, fun b => ?_, fun d _ => ?_⟩
      · exact (lfull0_acc b _).mpr (Or.inr (Or.inr rfl))
      · exact (lfullD_acc d _).mpr (Or.inr (Or.inr rfl))

/-! ### The side conditions -/

theorem lAll_single_cm0 (b : Bool) : ¬LAll (A := A) [.cm0 b] := by
  rintro ⟨h, -⟩
  have := h (!b)
  rw [lfull0_acc] at this
  rcases this with ⟨u, hu, -⟩ | h | h
  · rcases u with _ | ⟨ℓ, _ | _⟩ <;> simp at hu
  · cases b <;> simp at h
  · simp at h

theorem lAll_single_cmD (d : A) : ¬LAll [.cmD d] := by
  rintro ⟨h, -⟩
  have := h false
  rw [lfull0_acc] at this
  rcases this with ⟨u, hu, -⟩ | h | h
  · rcases u with _ | ⟨ℓ, _ | _⟩ <;> simp at hu
  · simp at h
  · simp at h

theorem lAll_nil : ¬LAll (A := A) [] := fun h => not_lfull0_nil false (h.1 false)

theorem no_factor_single (x : FL A) (hx : ¬LAll [x]) : ¬HasFactor LAll [x] := by
  rintro ⟨v, hv, hL⟩
  have hlen := hv.length_le
  rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩
  · exact lAll_nil hL
  · have : a = x := by simpa using hv.subset (List.mem_singleton_self a)
    subst this
    exact hx hL
  · simp at hlen

end Enc
