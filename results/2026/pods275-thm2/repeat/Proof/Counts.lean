import Proof.Sem

/-!
# Counts of the monomials
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

variable {V : Type}

/-- Satisfaction of a set of atoms only depends on the occurring variables. -/
theorem holds_congr_occ (D : Str) (S : Set (AAtom V)) (f f' : V → D.Dom)
    (h : ∀ v, Occ S v → f v = f' v) : (∀ α ∈ S, α.HoldsF D f) ↔ ∀ α ∈ S, α.HoldsF D f' := by
  have key : ∀ α ∈ S, α.HoldsF D f ↔ α.HoldsF D f' := by
    intro α hα
    unfold AAtom.HoldsF
    have : α.args.map (ATerm.eval D f) = α.args.map (ATerm.eval D f') := by
      refine List.map_congr_left fun t ht => ?_
      cases t with
      | var w => exact h w ⟨α, hα, ht⟩
      | mars => rfl
      | venus => rfl
    rw [this]
  exact ⟨fun h1 α hα => (key α hα).mp (h1 α hα), fun h1 α hα => (key α hα).mpr (h1 α hα)⟩

theorem card_le_of_imp {X : Type} [Finite X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun x => ⟨x.1, h x.1 x.2⟩)
    (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))

theorem card_eq_iff_of_imp {X : Type} [Finite X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x // P x} = Nat.card {x // Q x} ↔ ∀ x, Q x → P x := by
  constructor
  · intro heq x hx
    by_contra hne
    let ι : {x // P x} → {x // Q x} := fun x => ⟨x.1, h x.1 x.2⟩
    have hinj : Function.Injective ι := fun x y hxy =>
      Subtype.ext (by simpa [ι] using congrArg Subtype.val hxy)
    have hsurj : Function.Surjective ι :=
      (Function.Injective.bijective_of_nat_card_le hinj heq.symm.le).2
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    have : y.1 = x := by simpa [ι] using congrArg Subtype.val hy
    exact hne (this ▸ y.2)
  · intro h'
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨h x, h' x⟩)

section Counts

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Finite A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ) (D : Str)

/-- The number of elements of `U`. -/
noncomputable def NU : ℕ := Nat.card {d : D.Dom // uD els rn D d}

/-- The count of a monomial without its `U(z0)` factor. -/
noncomputable def c0 (t : MT) (ii : Fin 5 → A) : ℕ := cntO D (mono0 a0 els rn t ii)

theorem c0_eq (hels : a0 ∈ els) (t : MT) (ii : Fin 5 → A) (hm : mex a0 t ii) :
    c0 a0 els rn D t ii = Nat.card {f : RK × A → D.Dom //
      (∀ α ∈ mono0 a0 els rn t ii, α.HoldsF D f) ∧ ∀ v, ¬ GV a0 t ii v → f v = D.mars} :=
  cntO_eq D _ _ _ (fun _ => Iff.rfl) (occ_mono0 a0 els rn hels t ii hm)

theorem mono_eq (t : MT) (ii : Fin 5 → A) :
    mono a0 els rn t ii = mono0 a0 els rn t ii ∪
      {α | kinds t .gZ0 = true ∧ α = mkAtom a0 els rn t .gZ0 ii a0} := by
  ext α
  simp only [mono, mono0, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ak, b, hb, rfl⟩
    by_cases hz : ak = .gZ0
    · subst hz
      exact Or.inr ⟨hb.1, by rw [aex_param a0 hb (by decide) (by decide)]⟩
    · exact Or.inl ⟨ak, b, hb, hz, rfl⟩
  · rintro (⟨ak, b, hb, -, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨ak, b, hb, rfl⟩
    · exact ⟨.gZ0, a0, ⟨hk, rfl⟩, rfl⟩

theorem z0_not_occ (hels : a0 ∈ els) (t : MT) (ii : Fin 5 → A) (hm : mex a0 t ii) (b : A) :
    ¬ Occ (mono0 a0 els rn t ii) (.Z0, b) := by
  rw [occ_mono0 a0 els rn hels t ii hm]
  exact id

theorem holds_z0atom (t : MT) (ii : Fin 5 → A) (f : RK × A → D.Dom) :
    (mkAtom a0 els rn t .gZ0 ii a0).HoldsF D f ↔ uD els rn D (f (.Z0, a0)) := by
  rw [holdsF_mkAtom]
  simp [asym, aarg, aext, uD]

/-- **The `U(z0)` factor.** -/
theorem cntO_mono (hels : a0 ∈ els) (t : MT) (ii : Fin 5 → A) (hm : mex a0 t ii)
    (hk : kinds t .gZ0 = true) :
    cntO D (mono a0 els rn t ii) = c0 a0 els rn D t ii * NU els rn D := by
  classical
  have hocc : ∀ v, Occ (mono a0 els rn t ii) v ↔ Occ (mono0 a0 els rn t ii) v ∨
      v = (.Z0, a0) := by
    intro v
    rw [mono_eq]
    constructor
    · rintro ⟨α, hα | ⟨-, rfl⟩, hv⟩
      · exact Or.inl ⟨α, hα, hv⟩
      · right
        simp only [mkAtom, aarg, aext, Option.map_none, Option.toList_none, List.append_nil,
          List.mem_map] at hv
        obtain ⟨_, -, h⟩ := hv
        cases h; rfl
    · rintro (⟨α, hα, hv⟩ | rfl)
      · exact ⟨α, Or.inl hα, hv⟩
      · refine ⟨_, Or.inr ⟨hk, rfl⟩, ?_⟩
        simp only [mkAtom, aarg, aext, Option.map_none, Option.toList_none, List.append_nil]
        exact List.mem_map.mpr ⟨a0, hels, rfl⟩
  have hhold : ∀ f : RK × A → D.Dom, (∀ α ∈ mono a0 els rn t ii, α.HoldsF D f) ↔
      (∀ α ∈ mono0 a0 els rn t ii, α.HoldsF D f) ∧ uD els rn D (f (.Z0, a0)) := by
    intro f
    rw [mono_eq]
    constructor
    · intro h
      exact ⟨fun α hα => h α (Or.inl hα),
        (holds_z0atom a0 els rn D t ii f).mp (h _ (Or.inr ⟨hk, rfl⟩))⟩
    · rintro ⟨h1, h2⟩ α (hα | ⟨-, rfl⟩)
      · exact h1 α hα
      · exact (holds_z0atom a0 els rn D t ii f).mpr h2
  have hz := z0_not_occ a0 els rn hels t ii hm a0
  unfold cntO c0 NU cntO
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun f => (⟨Function.update f.1 (.Z0, a0) D.mars, ?_, ?_⟩, ⟨f.1 (.Z0, a0), ?_⟩)
      invFun := fun p => ⟨Function.update p.1.1 (.Z0, a0) p.2.1, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact (holds_congr_occ D _ f.1 _ fun v hv =>
      (Function.update_of_ne (by rintro rfl; exact hz hv) _ _).symm).mp ((hhold f.1).mp f.2.1).1
  · intro v hv
    by_cases hv' : v = (.Z0, a0)
    · subst hv'; simp
    · rw [Function.update_of_ne hv']
      exact f.2.2 v fun h => (hocc v).mp h |>.elim hv (fun h' => hv' h')
  · exact ((hhold f.1).mp f.2.1).2
  · refine (hhold _).mpr ⟨(holds_congr_occ D _ p.1.1 _ fun v hv =>
      (Function.update_of_ne (by rintro rfl; exact hz hv) _ _).symm).mp p.1.2.1, ?_⟩
    simpa using p.2.2
  · intro v hv
    have hv' : v ≠ (.Z0, a0) := fun h => hv ((hocc v).mpr (Or.inr h))
    rw [Function.update_of_ne hv']
    exact p.1.2.2 v fun h => hv ((hocc v).mpr (Or.inl h))
  · intro f
    ext v
    by_cases hv : v = (.Z0, a0)
    · subst hv; simp
    · simp [Function.update_of_ne hv]
  · intro p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext v
      by_cases hv : v = (.Z0, a0)
      · subst hv
        simp only [Function.update_self]
        exact (p.1.2.2 _ (z0_not_occ a0 els rn hels t ii hm a0)).symm
      · simp [Function.update_of_ne hv]
    · simp

end Counts

end Proof
