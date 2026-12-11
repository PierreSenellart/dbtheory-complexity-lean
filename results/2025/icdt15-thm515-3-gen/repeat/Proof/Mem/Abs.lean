import Proof.Mem.HomRel

/-!
# Instances described by positions

A `PD W` describes an instance through *positions* of type `W`: the heads of the blocks, and
for every block its tuple positions and atom positions, for every atom its argument
positions, and the value of every position.
-/

namespace Mem

open Problem

variable {W : Type}

/-- Positional description of an instance. -/
structure PD (W : Type) where
  hq : W
  hc : W
  pos : List W
  neg : List W
  tl : W → List W
  al : W → List W
  args : W → List W
  val : W → ℕ
  tIdx : W → ℕ
  aIdx : W → ℕ

namespace PD

variable (P : PD W)

def atm (s : W) : Atom := (P.val s, (P.args s).map P.val)
def cqOf (h : W) : CQ := ⟨(P.tl h).map P.val, (P.al h).map P.atm⟩
def exOf (h : W) : DataExample := ⟨(P.al h).map P.atm, (P.tl h).map P.val⟩

/-- The instance described. -/
def inst : Instance := ⟨P.cqOf P.hq, P.pos.map P.exOf, P.neg.map P.exOf, P.cqOf P.hc⟩

/-- Standing assumptions on a description. -/
structure Good : Prop where
  tIdx_get : ∀ h (i : ℕ) (hi : i < (P.tl h).length), P.tIdx (P.tl h)[i] = i
  aIdx_get : ∀ s (i : ℕ) (hi : i < (P.args s).length), P.aIdx (P.args s)[i] = i
  al_nodup : ∀ h, (P.al h).Nodup
  disj : ∀ s, s ∈ P.al P.hq → s ∉ P.al P.hc
  hq_ne_hc : P.hq ≠ P.hc

/-- The side of block `h` restricted to the atoms satisfying `F`. -/
noncomputable def side (h : W) (F : W → Prop) : Side W W := by
  classical
  exact ⟨((P.al h).filter fun s => F s).toFinset, P.val, P.args, P.tl h, P.val⟩

theorem side_ids (h : W) (F : W → Prop) [DecidablePred F] (s : W) :
    s ∈ (P.side h F).ids ↔ s ∈ P.al h ∧ F s := by
  classical
  simp [side]

theorem side_facts_top (h : W) : (P.side h fun _ => True).facts = canonicalFacts (P.cqOf h) := by
  classical
  ext β
  rw [Side.mem_facts]
  simp only [side, decide_true, List.filter_true, List.mem_toFinset, canonicalFacts, cqOf,
    List.mem_map]
  rfl

theorem side_facts_ex (h : W) : (P.side h fun _ => True).facts = (P.exOf h).facts.toFinset := by
  rw [side_facts_top]; rfl

theorem side_tuple (h : W) (F : W → Prop) : (P.side h F).tuple = (P.tl h).map P.val := rfl

open Classical in
theorem side_facts (h : W) (F : W → Prop) :
    (P.side h F).facts = (((P.al h).filter fun s => decide (F s)).map P.atm).toFinset := by
  classical
  ext β
  rw [Side.mem_facts]
  simp only [side, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, by convert ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, by convert ha, rfl⟩

end PD

/-! ### Cardinalities as injections -/

/-- `F` is an injective total relation from `X` to `Y`. -/
structure InjRel {α β : Type} (X : α → Prop) (Y : β → Prop) (F : α → β → Prop) : Prop where
  total : ∀ x, X x → ∃ y, Y y ∧ F x y
  func : ∀ x y y', X x → F x y → F x y' → y = y'
  inj : ∀ x x' y, X x → X x' → F x y → F x' y → x = x'

theorem exists_injRel_iff {α β : Type} [DecidableEq α] [DecidableEq β] (X : Finset α)
    (Y : Finset β) : (∃ F, InjRel (· ∈ X) (· ∈ Y) F) ↔ X.card ≤ Y.card := by
  constructor
  · rintro ⟨F, hF⟩
    classical
    have : ∀ x : X, ∃ y : Y, F x y := fun x => by
      obtain ⟨y, hy, hxy⟩ := hF.total x x.2; exact ⟨⟨y, hy⟩, hxy⟩
    choose f hf using this
    have hinj : Function.Injective f := by
      intro x x' hxx'
      apply Subtype.ext
      apply hF.inj x x' (f x) x.2 x'.2 (hf x)
      rw [hxx']; exact hf x'
    have := Fintype.card_le_of_injective f hinj
    simpa using this
  · intro h
    classical
    obtain ⟨f⟩ : Nonempty (X ↪ Y) := Function.Embedding.nonempty_of_card_le (by simpa using h)
    refine ⟨fun x y => ∃ hx : x ∈ X, (f ⟨x, hx⟩ : β) = y, ⟨?_, ?_, ?_⟩⟩
    · intro x hx; exact ⟨f ⟨x, hx⟩, (f ⟨x, hx⟩).2, hx, rfl⟩
    · rintro x y y' - ⟨hx, rfl⟩ ⟨hx', rfl⟩; rfl
    · rintro x x' y - - ⟨hx, rfl⟩ ⟨hx', he⟩
      have := f.injective (Subtype.ext he.symm)
      simpa using (congrArg Subtype.val this)

end Mem
