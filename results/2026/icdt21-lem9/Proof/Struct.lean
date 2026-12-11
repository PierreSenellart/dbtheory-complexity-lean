import Proof.Semantic

/-!
# Well-formed structures: positions, numbers, slots and terms

On a finite structure satisfying `Spec.WF`, the positions are enumerated in increasing
order (`penum`), so ranks, binary numbers, argument slots and terms can be read off
explicitly.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace CcqProof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section WFAccess

variable {A : Type} [L.Structure A]

theorem wf_kind (hw : WF A) : ∀ x : A, ∃ i, Kind i x ∧ ∀ j, j = i ∨ ¬ Kind j x := hw.1
theorem wf_le_posn (hw : WF A) : ∀ p q : A, Le p q → Posn p ∧ Posn q := hw.2.1
theorem wf_le_refl (hw : WF A) : ∀ p : A, Posn p → Le p p := hw.2.2.1
theorem wf_le_trans (hw : WF A) : ∀ p q r : A, Le p q → Le q r → Le p r := hw.2.2.2.1
theorem wf_le_antisymm (hw : WF A) : ∀ p q : A, Le p q → Le q p → p = q := hw.2.2.2.2.1
theorem wf_le_total (hw : WF A) : ∀ p q : A, Posn p → Posn q → Le p q ∨ Le q p :=
  hw.2.2.2.2.2.1
theorem wf_bit (hw : WF A) :
    ∀ x p : A, Bit x p → (Sch x ∨ Ans x ∨ PAtom x ∨ ∃ b, InBlk x b) ∧ Posn p :=
  hw.2.2.2.2.2.2.1
theorem wf_abit (hw : WF A) : ∀ x p : A, ABit x p → Sch x ∧ Posn p := hw.2.2.2.2.2.2.2.1
theorem wf_inBlk (hw : WF A) : ∀ x b : A, InBlk x b → Blk b ∧ ∀ c, InBlk x c → c = b :=
  hw.2.2.2.2.2.2.2.2.1
theorem wf_hasArg (hw : WF A) :
    ∀ x s : A, HasArg x s → (PAtom x ∨ (∃ b, InBlk x b) ∨ Eqp x ∨ Neqp x) ∧ Posn s :=
  hw.2.2.2.2.2.2.2.2.2.1
theorem wf_argVar (hw : WF A) : ∀ x s : A, ArgVar x s → HasArg x s :=
  hw.2.2.2.2.2.2.2.2.2.2.1
theorem wf_argBit (hw : WF A) : ∀ x s p : A, ArgBit x s p → HasArg x s ∧ Posn p :=
  hw.2.2.2.2.2.2.2.2.2.2.2.1
theorem wf_init (hw : WF A) : ∀ x s t : A, HasArg x s → Le t s → HasArg x t :=
  hw.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem wf_eq2 (hw : WF A) : ∀ x : A, Eqp x ∨ Neqp x →
    ∃ s t, s ≠ t ∧ HasArg x s ∧ HasArg x t ∧ ∀ u, HasArg x u → u = s ∨ u = t :=
  hw.2.2.2.2.2.2.2.2.2.2.2.2.2

end WFAccess

/-! ### The enumeration of the positions -/

section Enum

variable {A : Type} [L.Structure A] [Finite A]

theorem isLinOrd_pos (hw : WF A) : IsLinOrd (fun p q : {p : A // Posn p} => Le p.1 q.1) :=
  ⟨fun p => wf_le_refl hw _ p.2, fun _ _ _ h1 h2 => wf_le_trans hw _ _ _ h1 h2,
    fun _ _ h1 h2 => Subtype.ext (wf_le_antisymm hw _ _ h1 h2),
    fun p q => wf_le_total hw _ _ p.2 q.2⟩

variable (A) in
/-- The number of positions. -/
noncomputable def NP : ℕ := Nat.card {p : A // Posn p}

/-- The increasing enumeration of the positions. -/
noncomputable def penum (hw : WF A) : Fin (NP A) → A :=
  letI := (isLinOrd_pos hw).toLinearOrder
  letI : Fintype {p : A // Posn p} := Fintype.ofFinite _
  fun k => (monoEquivOfFin {p : A // Posn p} (Nat.card_eq_fintype_card).symm k).1

theorem binEnum_penum (hw : WF A) : BinEnum (Le (A := A)) Posn (penum hw) := by
  letI := (isLinOrd_pos hw).toLinearOrder
  letI : Fintype {p : A // Posn p} := Fintype.ofFinite _
  set iso := monoEquivOfFin {p : A // Posn p}
    (Nat.card_eq_fintype_card (α := {p : A // Posn p})).symm
  have he : ∀ k, penum hw k = (iso k).1 := fun k => rfl
  refine ⟨fun i j h => ?_, fun q => ⟨fun hq => ⟨iso.symm ⟨q, hq⟩, ?_⟩, ?_⟩, fun i j => ?_⟩
  · rw [he, he] at h
    exact iso.injective (Subtype.ext h)
  · show q = (iso (iso.symm ⟨q, hq⟩)).1
    rw [OrderIso.apply_symm_apply]
  · rintro ⟨p, rfl⟩
    rw [he]
    exact (iso p).2
  · rw [he, he]
    exact iso.le_iff_le

variable (hw : WF A)
include hw

theorem penum_injective : Function.Injective (penum hw) := (binEnum_penum hw).injective

theorem posn_iff_penum (q : A) : Posn q ↔ ∃ k, q = penum hw k := (binEnum_penum hw).posn_iff q

theorem posn_penum (k : Fin (NP A)) : Posn (penum hw k) :=
  (posn_iff_penum hw _).mpr ⟨k, rfl⟩

theorem le_penum (i j : Fin (NP A)) : Le (penum hw i) (penum hw j) ↔ i ≤ j :=
  (binEnum_penum hw).le_iff i j

theorem rank_penum (k : Fin (NP A)) : rank (penum hw k) = k := (binEnum_penum hw).bitRank_eq k

open Classical in
theorem numOf_eq_binValue (b : A → Prop) :
    numOf b = binValue (Fin (NP A)) (fun k => b (penum hw k)) := by
  unfold numOf
  rw [(binEnum_penum hw).binNum_eq_sum, binValue]
  simp

theorem numOf_lt (b : A → Prop) : numOf b < 2 ^ NP A := by
  rw [numOf_eq_binValue hw]
  simpa using binValue_lt_two_pow (P := Fin (NP A)) _

theorem testBit_numOf (b : A → Prop) (k : Fin (NP A)) :
    (numOf b).testBit k = true ↔ b (penum hw k) := by
  rw [numOf_eq_binValue hw]
  have := testBit_binValue (P := Fin (NP A)) (fun k => b (penum hw k)) k
  simpa using this

theorem numOf_eq_iff (b b' : A → Prop) :
    numOf b = numOf b' ↔ ∀ p, Posn p → (b p ↔ b' p) := by
  constructor
  · intro h p hp
    obtain ⟨k, rfl⟩ := (posn_iff_penum hw p).mp hp
    rw [← testBit_numOf hw b k, ← testBit_numOf hw b' k, h]
  · intro h
    exact binNum_congr_on h

theorem numOf_eq_of_testBit (b : A → Prop) (w : ℕ) (hw' : w < 2 ^ NP A)
    (hb : ∀ k : Fin (NP A), b (penum hw k) ↔ w.testBit k = true) : numOf b = w :=
  (binEnum_penum hw).binNum_eq_of_testBit w (by simpa using hw') b hb

theorem numOf_eq_zero_iff (b : A → Prop) : numOf b = 0 ↔ ∀ p, Posn p → ¬ b p := by
  have h0 : numOf (fun _ : A => False) = 0 := binNum_bot _ _
  rw [← h0, numOf_eq_iff hw]
  simp

end Enum

/-! ### Slots and terms -/

/-- The term in the slot `s` of `x`: a variable or a constant, named by the bits. -/
noncomputable def occTerm {A : Type} [L.Structure A] (x s : A) : Problem.Term :=
  open Classical in
  if ArgVar x s then .var (numOf (ArgBit x s)) else .const (numOf (ArgBit x s))

/-- The slots `s` and `t` of `x` and `y` carry the same term. -/
def SameTerm {A : Type} [L.Structure A] (x s y t : A) : Prop :=
  (ArgVar x s ↔ ArgVar y t) ∧ ∀ p, (ArgBit x s p ↔ ArgBit y t p)

/-- `x` and `y` carry the same number. -/
def SameName {A : Type} [L.Structure A] (x y : A) : Prop := ∀ p, Bit x p ↔ Bit y p

/-- `x` and `y` carry the same arity. -/
def SameArity {A : Type} [L.Structure A] (x y : A) : Prop := ∀ p, ABit x p ↔ ABit y p

/-- The slot `t` of `y` holds a variable of `Φ₁`. -/
def PosOcc {A : Type} [L.Structure A] (y t : A) : Prop :=
  (PAtom y ∨ Eqp y) ∧ HasArg y t ∧ ArgVar y t

section Slots

variable {A : Type} [L.Structure A]

theorem occTerm_eq_var (x s : A) (v : ℕ) :
    occTerm x s = .var v ↔ ArgVar x s ∧ numOf (ArgBit x s) = v := by
  classical
  unfold occTerm
  by_cases h : ArgVar x s <;> simp [h]

theorem occTerm_eq_const (x s : A) (c : ℕ) :
    occTerm x s = .const c ↔ ¬ ArgVar x s ∧ numOf (ArgBit x s) = c := by
  classical
  unfold occTerm
  by_cases h : ArgVar x s <;> simp [h]

variable [Finite A] (hw : WF A)
include hw

theorem small_occTerm (x s : A) : Small (2 ^ NP A) (occTerm x s) := by
  classical
  unfold occTerm
  split_ifs
  · trivial
  · exact numOf_lt hw _

theorem small_termAt (x : A) (k : ℕ) : Small (2 ^ NP A) (termAt x k) := by
  classical
  unfold termAt
  split_ifs
  · trivial
  · exact numOf_lt hw _

theorem name_eq_iff (x y : A) : name x = name y ↔ SameName x y := by
  unfold name SameName
  rw [numOf_eq_iff hw]
  exact ⟨fun h p => ⟨fun hb => (h p (wf_bit hw _ _ hb).2).mp hb,
    fun hb => (h p (wf_bit hw _ _ hb).2).mpr hb⟩, fun h p _ => h p⟩

theorem arity_eq_iff (x y : A) : arity x = arity y ↔ SameArity x y := by
  unfold arity SameArity
  rw [numOf_eq_iff hw]
  exact ⟨fun h p => ⟨fun hb => (h p (wf_abit hw _ _ hb).2).mp hb,
    fun hb => (h p (wf_abit hw _ _ hb).2).mpr hb⟩, fun h p _ => h p⟩

theorem sameTerm_iff (x s y t : A) : SameTerm x s y t ↔ occTerm x s = occTerm y t := by
  classical
  have hbits : numOf (ArgBit x s) = numOf (ArgBit y t) ↔ ∀ p, (ArgBit x s p ↔ ArgBit y t p) := by
    rw [numOf_eq_iff hw]
    exact ⟨fun h p => ⟨fun hb => (h p (wf_argBit hw _ _ _ hb).2).mp hb,
      fun hb => (h p (wf_argBit hw _ _ _ hb).2).mpr hb⟩, fun h p _ => h p⟩
  unfold SameTerm occTerm
  by_cases h1 : ArgVar x s <;> by_cases h2 : ArgVar y t <;> simp [h1, h2, hbits]

theorem sameTerm_refl (x s : A) : SameTerm x s x s := ⟨Iff.rfl, fun _ => Iff.rfl⟩

theorem sameTerm_symm {x s y t : A} (h : SameTerm x s y t) : SameTerm y t x s :=
  ⟨h.1.symm, fun p => (h.2 p).symm⟩

theorem sameTerm_trans {x s y t z u : A} (h : SameTerm x s y t) (h' : SameTerm y t z u) :
    SameTerm x s z u :=
  ⟨h.1.trans h'.1, fun p => (h.2 p).trans (h'.2 p)⟩

theorem hasArg_posn {x s : A} (h : HasArg x s) : Posn s := (wf_hasArg hw _ _ h).2

open Classical in
/-- The slots of `x` are the positions of index below `nargs x`. -/
theorem hasArg_penum_iff (x : A) (k : Fin (NP A)) :
    HasArg x (penum hw k) ↔ (k : ℕ) < nargs x := by
  let D : Finset (Fin (NP A)) := Finset.univ.filter fun k => HasArg x (penum hw k)
  have hmem : ∀ k, k ∈ D ↔ HasArg x (penum hw k) := by simp [D]
  have hset : {s : A | Posn s ∧ HasArg x s} = penum hw '' ↑D := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hmem]
    constructor
    · rintro ⟨hs, ha⟩
      obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp hs
      exact ⟨k, ha, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨posn_penum hw k, hk⟩
  have hcard : nargs x = D.card := by
    unfold nargs
    rw [hset, Set.ncard_image_of_injective _ (penum_injective hw), Set.ncard_coe_finset]
  have hdown : ∀ j k, k ∈ D → j ≤ k → j ∈ D := by
    intro j k hk hjk
    rw [hmem] at hk ⊢
    exact wf_init hw _ _ _ hk ((le_penum hw j k).mpr hjk)
  rw [hcard, ← hmem]
  constructor
  · intro hk
    have hsub : Finset.Iic k ⊆ D := fun j hj => hdown j k hk (Finset.mem_Iic.mp hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hk
    by_contra hnk
    have hsub : D ⊆ Finset.Iio k := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hjk
      exact hnk (hdown k j hj (not_lt.mp hjk))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem nargs_le (x : A) : nargs x ≤ NP A := by
  unfold nargs NP
  calc ({s : A | Posn s ∧ HasArg x s} : Set A).ncard ≤ ({s : A | Posn s} : Set A).ncard :=
        Set.ncard_le_ncard (fun s (hs : Posn s ∧ HasArg x s) => hs.1) (Set.toFinite _)
    _ = _ := by rw [← Nat.card_coe_set_eq]; rfl

end Slots

section Terms

variable {A : Type} [L.Structure A] [Finite A] (hw : WF A)
include hw

theorem slotVar_iff (x : A) (k : Fin (NP A)) : SlotVar x k ↔ ArgVar x (penum hw k) := by
  constructor
  · rintro ⟨s, hs, hr, ha⟩
    obtain ⟨j, rfl⟩ := (posn_iff_penum hw s).mp hs
    rw [rank_penum hw] at hr
    rwa [Fin.ext hr] at ha
  · intro h
    exact ⟨_, posn_penum hw k, rank_penum hw k, h⟩

theorem slotBit_iff (x : A) (k : Fin (NP A)) (p : A) :
    SlotBit x k p ↔ ArgBit x (penum hw k) p := by
  constructor
  · rintro ⟨s, hs, hr, ha⟩
    obtain ⟨j, rfl⟩ := (posn_iff_penum hw s).mp hs
    rw [rank_penum hw] at hr
    rwa [Fin.ext hr] at ha
  · intro h
    exact ⟨_, posn_penum hw k, rank_penum hw k, h⟩

theorem termAt_penum (x : A) (k : Fin (NP A)) : termAt x k = occTerm x (penum hw k) := by
  classical
  have hb : numOf (SlotBit x k) = numOf (ArgBit x (penum hw k)) :=
    binNum_congr fun p => slotBit_iff hw x k p
  unfold termAt occTerm
  rw [hb]
  by_cases h : ArgVar x (penum hw k) <;> simp [slotVar_iff hw x k, h]

theorem atomAt_length (x : A) : (atomAt x).args.length = nargs x := by
  simp [atomAt]

theorem argAt_atomAt (x : A) {i : ℕ} (hi : i < nargs x) :
    argAt (atomAt x) i = occTerm x (penum hw ⟨i, lt_of_lt_of_le hi (nargs_le hw x)⟩) := by
  rw [← termAt_penum hw]
  simp [argAt, atomAt, hi]

theorem mem_atomAt_args (x : A) (t : Problem.Term) :
    t ∈ (atomAt x).args ↔ ∃ s, HasArg x s ∧ t = occTerm x s := by
  simp only [atomAt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hiN := lt_of_lt_of_le hi (nargs_le hw x)
    refine ⟨penum hw ⟨i, hiN⟩, (hasArg_penum_iff hw x _).mpr hi, ?_⟩
    exact termAt_penum hw x ⟨i, hiN⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
    exact ⟨k, (hasArg_penum_iff hw x k).mp hs, termAt_penum hw x k⟩

/-- An (in)equality has two slots, of indices `0` and `1`. -/
theorem eq_slots (x : A) (hx : Eqp x ∨ Neqp x) :
    ∃ h2 : 2 ≤ NP A, nargs x = 2 ∧
      termAt x 0 = occTerm x (penum hw ⟨0, by omega⟩) ∧
      termAt x 1 = occTerm x (penum hw ⟨1, by omega⟩) ∧
      (∀ u, HasArg x u ↔ u = penum hw ⟨0, by omega⟩ ∨ u = penum hw ⟨1, by omega⟩) := by
  obtain ⟨s, t, hst, hs, ht, hu⟩ := wf_eq2 hw x hx
  have hset : {u : A | Posn u ∧ HasArg x u} = {s, t} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h => hu u h.2
    · rintro (rfl | rfl)
      · exact ⟨hasArg_posn hw hs, hs⟩
      · exact ⟨hasArg_posn hw ht, ht⟩
  have hn : nargs x = 2 := by
    unfold nargs
    rw [hset, Set.ncard_pair hst]
  have h2 : 2 ≤ NP A := hn ▸ nargs_le hw x
  refine ⟨h2, hn, termAt_penum hw x ⟨0, by omega⟩, termAt_penum hw x ⟨1, by omega⟩,
    fun u => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := (posn_iff_penum hw u).mp (hasArg_posn hw h)
    have hk := (hasArg_penum_iff hw x k).mp h
    rw [hn] at hk
    rcases k with ⟨k, hk'⟩
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> exact (hasArg_penum_iff hw x _).mpr (by rw [hn]; simp)

theorem read_posVar (v : ℕ) :
    (Spec.read A).PosVar v ↔ ∃ y t : A, PosOcc y t ∧ numOf (ArgBit y t) = v := by
  unfold AbsInstance.PosVar
  simp only [Spec.read, Set.mem_ofPred_eq, Problem.Term.HasVar]
  constructor
  · rintro (⟨a, ⟨y, hy, rfl⟩, ha⟩ | ⟨e, ⟨y, hy, rfl⟩, he⟩)
    · obtain ⟨s, hs, hst⟩ := (mem_atomAt_args hw y _).mp ha
      obtain ⟨h1, h2⟩ := (occTerm_eq_var y s v).mp hst.symm
      exact ⟨y, s, ⟨Or.inl hy, hs, h1⟩, h2⟩
    · obtain ⟨h2, -, hz0, hz1, hu⟩ := eq_slots hw y (Or.inl hy)
      rcases he with he | he
      · rw [hz0] at he
        obtain ⟨h1', h2'⟩ := (occTerm_eq_var _ _ v).mp he
        exact ⟨y, _, ⟨Or.inr hy, (hu _).mpr (Or.inl rfl), h1'⟩, h2'⟩
      · rw [hz1] at he
        obtain ⟨h1', h2'⟩ := (occTerm_eq_var _ _ v).mp he
        exact ⟨y, _, ⟨Or.inr hy, (hu _).mpr (Or.inr rfl), h1'⟩, h2'⟩
  · rintro ⟨y, t, ⟨hy | hy, ht, hv⟩, rfl⟩
    · refine Or.inl ⟨atomAt y, ⟨y, hy, rfl⟩, (mem_atomAt_args hw y _).mpr ⟨t, ht, ?_⟩⟩
      exact ((occTerm_eq_var y t _).mpr ⟨hv, rfl⟩).symm
    · obtain ⟨h2, -, hz0, hz1, hu⟩ := eq_slots hw y (Or.inl hy)
      refine Or.inr ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rcases (hu t).mp ht with rfl | rfl
      · left
        rw [hz0]
        exact (occTerm_eq_var _ _ _).mpr ⟨hv, rfl⟩
      · right
        rw [hz1]
        exact (occTerm_eq_var _ _ _).mpr ⟨hv, rfl⟩

/-- `PosVar` of the variable in the slot `s` of `x`, structurally. -/
def PVarT {A : Type} [L.Structure A] (x s : A) : Prop := ∃ y t, PosOcc y t ∧ SameTerm x s y t

theorem pvarT_iff (x s : A) (hv : ArgVar x s) :
    PVarT x s ↔ (Spec.read A).PosVar (numOf (ArgBit x s)) := by
  rw [read_posVar hw]
  refine exists_congr fun y => exists_congr fun t => and_congr_right fun ho => ?_
  rw [sameTerm_iff hw]
  constructor
  · intro h
    have h' := h.symm
    rw [(occTerm_eq_var x s _).mpr ⟨hv, rfl⟩, occTerm_eq_var] at h'
    exact h'.2
  · intro h
    rw [(occTerm_eq_var x s _).mpr ⟨hv, rfl⟩, eq_comm, occTerm_eq_var]
    exact ⟨ho.2.2, h⟩

end Terms

/-! ### Chains of occurrences -/

/-- One step between two slots: they carry the same term, or they are the two sides of
an equality. -/
def BaseRel {A : Type} [L.Structure A] (x s y t : A) : Prop :=
  SameTerm x s y t ∨ (x = y ∧ Eqp x ∧ s ≠ t)

/-- A step between two occurrences (element, slot). -/
def Base {A : Type} [L.Structure A] (o o' : A × A) : Prop :=
  HasArg o.1 o.2 ∧ HasArg o'.1 o'.2 ∧ BaseRel o.1 o.2 o'.1 o'.2

/-- Paths of `n + 1` steps. -/
def Path {A : Type} [L.Structure A] : ℕ → A × A → A × A → Prop
  | 0, o, o' => Base o o'
  | n + 1, o, o' => ∃ m, Path n o m ∧ Base m o'

/-- Reachability between occurrences. -/
def Reach {A : Type} [L.Structure A] (o o' : A × A) : Prop := ∃ n, Path n o o'

/-- The equivalence on terms induced by the chains. -/
def Eocc (A : Type) [L.Structure A] (t t' : Problem.Term) : Prop :=
  t = t' ∨ ∃ o o' : A × A, occTerm o.1 o.2 = t ∧ occTerm o'.1 o'.2 = t' ∧ Reach o o'

section Chains

variable {A : Type} [L.Structure A]

theorem base_symm {o o' : A × A} (h : Base o o') : Base o' o := by
  obtain ⟨h1, h2, h3 | ⟨h4, h5, h6⟩⟩ := h
  · exact ⟨h2, h1, Or.inl ⟨h3.1.symm, fun p => (h3.2 p).symm⟩⟩
  · exact ⟨h2, h1, Or.inr ⟨h4.symm, h4 ▸ h5, Ne.symm h6⟩⟩

theorem path_occ : ∀ {n : ℕ} {o o' : A × A}, Path n o o' → HasArg o.1 o.2 ∧ HasArg o'.1 o'.2
  | 0, _, _, h => ⟨h.1, h.2.1⟩
  | _ + 1, _, _, ⟨_, h1, h2⟩ => ⟨(path_occ h1).1, h2.2.1⟩

theorem path_append {m : ℕ} {o p : A × A} (hm : Path m o p) :
    ∀ {n : ℕ} {q : A × A}, Path n p q → Path (m + n + 1) o q
  | 0, _, h => ⟨p, hm, h⟩
  | _ + 1, _, ⟨r, h1, h2⟩ => ⟨r, path_append hm h1, h2⟩

theorem path_symm : ∀ {n : ℕ} {o o' : A × A}, Path n o o' → Path n o' o
  | 0, _, _, h => base_symm h
  | _ + 1, _, _, ⟨m, h1, h2⟩ => by
    have hb : Path 0 _ m := base_symm h2
    have := path_append hb (path_symm h1)
    rwa [Nat.zero_add] at this

theorem reach_occ {o o' : A × A} (h : Reach o o') : HasArg o.1 o.2 ∧ HasArg o'.1 o'.2 :=
  let ⟨_, h⟩ := h
  path_occ h

theorem reach_symm {o o' : A × A} (h : Reach o o') : Reach o' o :=
  let ⟨n, h⟩ := h
  ⟨n, path_symm h⟩

theorem reach_trans {o o' o'' : A × A} (h : Reach o o') (h' : Reach o' o'') : Reach o o'' :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  ⟨_, path_append h h'⟩

theorem reach_of_base {o o' : A × A} (h : Base o o') : Reach o o' := ⟨0, h⟩

variable [Finite A] (hw : WF A)
include hw

theorem reach_of_same {o o' : A × A} (h : HasArg o.1 o.2) (h' : HasArg o'.1 o'.2)
    (he : occTerm o.1 o.2 = occTerm o'.1 o'.2) : Reach o o' :=
  reach_of_base ⟨h, h', Or.inl ((sameTerm_iff hw _ _ _ _).mpr he)⟩

/-- On occurrences, `Eocc` is reachability. -/
theorem eocc_iff_reach {o o' : A × A} (h : HasArg o.1 o.2) (h' : HasArg o'.1 o'.2) :
    Eocc A (occTerm o.1 o.2) (occTerm o'.1 o'.2) ↔ Reach o o' := by
  constructor
  · rintro (he | ⟨o1, o2, h1, h2, hr⟩)
    · exact reach_of_same hw h h' he
    · obtain ⟨ho1, ho2⟩ := reach_occ hr
      exact reach_trans (reach_trans (reach_of_same hw h ho1 h1.symm) hr)
        (reach_of_same hw ho2 h' h2)
  · exact fun hr => Or.inr ⟨o, o', rfl, rfl, hr⟩

theorem penum_zero_ne_one (h2 : 2 ≤ NP A) :
    penum hw ⟨0, by omega⟩ ≠ penum hw ⟨1, by omega⟩ := by
  intro h
  have := congrArg Fin.val (penum_injective hw h)
  simp at this

/-- Steps preserve the value of the term under any assignment satisfying the
equalities. -/
theorem base_sound (h : ℕ → ℕ)
    (heqs : ∀ e ∈ (Spec.read A).eqs, e.1.eval h = e.2.eval h) {o o' : A × A}
    (hb : Base o o') : (occTerm o.1 o.2).eval h = (occTerm o'.1 o'.2).eval h := by
  obtain ⟨h1, h2, h3 | ⟨hxy, hx, hst⟩⟩ := hb
  · rw [(sameTerm_iff hw _ _ _ _).mp h3]
  · obtain ⟨x, s⟩ := o
    obtain ⟨y, t⟩ := o'
    simp only at hxy hx hst h1 h2 ⊢
    subst hxy
    obtain ⟨hN, -, hz0, hz1, hu⟩ := eq_slots hw x (Or.inl hx)
    have he := heqs (termAt x 0, termAt x 1) ⟨x, hx, rfl⟩
    simp only [hz0, hz1] at he
    rcases (hu s).mp h1 with rfl | rfl <;> rcases (hu t).mp h2 with rfl | rfl
    · exact absurd rfl hst
    · exact he
    · exact he.symm
    · exact absurd rfl hst

theorem path_sound (h : ℕ → ℕ)
    (heqs : ∀ e ∈ (Spec.read A).eqs, e.1.eval h = e.2.eval h) :
    ∀ {n : ℕ} {o o' : A × A}, Path n o o' →
      (occTerm o.1 o.2).eval h = (occTerm o'.1 o'.2).eval h
  | 0, _, _, hb => base_sound hw h heqs hb
  | _ + 1, _, _, ⟨_, h1, h2⟩ => (path_sound h heqs h1).trans (base_sound hw h heqs h2)

/-- The hypotheses of the canonical characterization hold for `Eocc` on `read A`. -/
theorem canonHyp_read : CanonHyp (Spec.read A) (Eocc A) (2 ^ NP A) where
  refl _ := Or.inl rfl
  symm t t' := by
    rintro (rfl | ⟨o, o', h1, h2, hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨o', o, h2, h1, reach_symm hr⟩
  trans t t' t'' := by
    rintro (rfl | ⟨o1, o2, h1, h2, hr⟩) h'
    · exact h'
    rcases h' with rfl | ⟨o3, o4, h3, h4, hr'⟩
    · exact Or.inr ⟨o1, o2, h1, h2, hr⟩
    refine Or.inr ⟨o1, o4, h1, h4, reach_trans (reach_trans hr ?_) hr'⟩
    exact reach_of_same hw (reach_occ hr).2 (reach_occ hr').1 (h2.trans h3.symm)
  eqs e := by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨hN, -, hz0, hz1, hu⟩ := eq_slots hw x (Or.inl hx)
    rw [hz0, hz1]
    exact Or.inr ⟨(x, _), (x, _), rfl, rfl, reach_of_base ⟨(hu _).mpr (Or.inl rfl),
      (hu _).mpr (Or.inr rfl), Or.inr ⟨rfl, hx, penum_zero_ne_one hw hN⟩⟩⟩
  sound h heqs t t' := by
    rintro (rfl | ⟨o, o', rfl, rfl, n, hp⟩)
    · rfl
    · exact path_sound hw h heqs hp
  small t t' := by
    rintro (rfl | ⟨o, o', rfl, -, -⟩) hne
    · exact absurd rfl hne
    · exact small_occTerm hw _ _
  posSmall a := by
    rintro ⟨x, -, rfl⟩ t ht
    obtain ⟨s, -, rfl⟩ := (mem_atomAt_args hw x t).mp ht
    exact small_occTerm hw _ _
  negSmall B := by
    rintro ⟨b, -, rfl⟩ a ⟨x, -, rfl⟩ t ht
    obtain ⟨s, -, rfl⟩ := (mem_atomAt_args hw x t).mp ht
    exact small_occTerm hw _ _
  neqSmall e := by
    rintro ⟨x, -, rfl⟩
    exact ⟨small_termAt hw _ _, small_termAt hw _ _⟩
  finite := (Set.finite_range atomAt).subset (by rintro a ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)

end Chains

end CcqProof
