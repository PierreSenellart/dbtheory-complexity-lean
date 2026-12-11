import Spec
import DescriptiveComplexity.Problems.SatUnsat

/-!
# The gadget of the DP-hardness reduction, and its combinatorial analysis

For a pair of CNF formulas `(φ, ψ)` on a (finite, nonempty) universe `A`, we build two
Boolean CQs. Each side `σ` (`true` for `φ`, `false` for `ψ`) has

* query variables `u σ c` (one per element `c`, every element being read as a clause:
  non-clauses are tautological clauses) and `v σ x` (one per element `x`);
* database variables `d σ s y` (the literal `y` with sign `s`);
* query atoms `sel σ c (u σ c)` and `k σ x (u σ c, v σ x)`;
* database atoms `sel σ c (d σ s y)` when the literal `(y, s)` is in `c`,
  `k σ x (d σ s y, d σ b x)` when `y = x → s = b`, and the markers `md σ s y (d σ s y)`.

`q₁` is everything; `q₂` drops the query atoms of `φ` and adds the markers
`nu c (u ψ c)`, `nv x (v ψ x)` (the set `Δ`), and the bound is `|Δ|`.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace EDHard

/-- Kinds of variables. -/
inductive VK | u (σ : Bool) | v (σ : Bool) | d (σ s : Bool)
  deriving DecidableEq, Fintype

/-- Kinds of relation symbols. -/
inductive SK | sel (σ : Bool) | k (σ : Bool) | md (σ s : Bool) | nu | nv
  deriving DecidableEq, Fintype

/-- Kinds of atoms. -/
inductive AK | selQ (σ : Bool) | kQ (σ : Bool) | selD (σ s : Bool) | kD (σ s b : Bool)
  | md (σ s : Bool) | nu | nv
  deriving DecidableEq, Fintype

/-- The kind of the relation symbol of an atom kind. -/
def symK : AK → SK
  | .selQ σ => .sel σ
  | .kQ σ => .k σ
  | .selD σ _ => .sel σ
  | .kD σ _ _ => .k σ
  | .md σ s => .md σ s
  | .nu => .nu
  | .nv => .nv

/-- The coordinate of the atom that indexes its relation symbol. -/
def symJ : AK → Fin 2
  | .kQ _ => 1
  | _ => 0

/-- The arguments of an atom kind: the kind of each argument and the coordinate of the
atom indexing it. -/
def argSpec : AK → List (VK × Fin 2)
  | .selQ σ => [(.u σ, 0)]
  | .kQ σ => [(.u σ, 0), (.v σ, 1)]
  | .selD σ s => [(.d σ s, 1)]
  | .kD σ s b => [(.d σ s, 1), (.d σ b, 0)]
  | .md σ s => [(.d σ s, 0)]
  | .nu => [(.u false, 0)]
  | .nv => [(.v false, 0)]

section Abstract

variable {A : Type}

/-- An abstract atom: its kind and two coordinates. -/
abbrev AF (A : Type) := AK × A × A
/-- An abstract variable. -/
abbrev GV (A : Type) := VK × A
/-- An abstract relation symbol. -/
abbrev GS (A : Type) := SK × A

/-- The relation symbol of an abstract atom. -/
def symOf (F : AF A) : GS A := (symK F.1, ![F.2.1, F.2.2] (symJ F.1))

/-- The arguments of an abstract atom. -/
def argsOf (F : AF A) : List (GV A) := (argSpec F.1).map fun p => (p.1, ![F.2.1, F.2.2] p.2)

@[simp] theorem symOf_selQ (σ : Bool) (c c' : A) : symOf (.selQ σ, c, c') = (.sel σ, c) := rfl
@[simp] theorem symOf_kQ (σ : Bool) (c x : A) : symOf (.kQ σ, c, x) = (.k σ, x) := rfl
@[simp] theorem symOf_selD (σ s : Bool) (c y : A) : symOf (.selD σ s, c, y) = (.sel σ, c) := rfl
@[simp] theorem symOf_kD (σ s b : Bool) (x y : A) : symOf (.kD σ s b, x, y) = (.k σ, x) := rfl
@[simp] theorem symOf_md (σ s : Bool) (y y' : A) : symOf (.md σ s, y, y') = (.md σ s, y) := rfl
@[simp] theorem symOf_nu (c c' : A) : symOf (.nu, c, c') = (.nu, c) := rfl
@[simp] theorem symOf_nv (c c' : A) : symOf (.nv, c, c') = (.nv, c) := rfl

@[simp] theorem argsOf_selQ (σ : Bool) (c c' : A) : argsOf (.selQ σ, c, c') = [(.u σ, c)] := rfl
@[simp] theorem argsOf_kQ (σ : Bool) (c x : A) :
    argsOf (.kQ σ, c, x) = [(.u σ, c), (.v σ, x)] := rfl
@[simp] theorem argsOf_selD (σ s : Bool) (c y : A) :
    argsOf (.selD σ s, c, y) = [(.d σ s, y)] := rfl
@[simp] theorem argsOf_kD (σ s b : Bool) (x y : A) :
    argsOf (.kD σ s b, x, y) = [(.d σ s, y), (.d σ b, x)] := rfl
@[simp] theorem argsOf_md (σ s : Bool) (y y' : A) : argsOf (.md σ s, y, y') = [(.d σ s, y)] := rfl
@[simp] theorem argsOf_nu (c c' : A) : argsOf (.nu, c, c') = [(.u false, c)] := rfl
@[simp] theorem argsOf_nv (c c' : A) : argsOf (.nv, c, c') = [(.v false, c)] := rfl

/-- The clause relation of a side. -/
def clR : Bool → Language.satPair.Relations 1
  | true => spIsCl₁
  | false => spIsCl₂

/-- The positive-occurrence relation of a side. -/
def posR : Bool → Language.satPair.Relations 2
  | true => spPos₁
  | false => spPos₂

/-- The negative-occurrence relation of a side. -/
def negR : Bool → Language.satPair.Relations 2
  | true => spNeg₁
  | false => spNeg₂

variable [Language.satPair.Structure A]

/-- The literal `(y, s)` is in the (possibly tautological) clause `c` of side `σ`. -/
def Lit (σ s : Bool) (c y : A) : Prop :=
  RelMap (clR σ) ![c] →
    ((s = true → RelMap (posR σ) ![c, y]) ∧ (s = false → RelMap (negR σ) ![c, y]))

/-- Which abstract atoms exist. -/
def Valid : AF A → Prop
  | (.selQ _, c, c') => c' = c
  | (.kQ _, _, _) => True
  | (.selD σ s, c, y) => Lit σ s c y
  | (.kD _ s b, x, y) => y = x → s = b
  | (.md _ _, y, y') => y' = y
  | (.nu, c, c') => c' = c
  | (.nv, x, x') => x' = x

/-- The atom kinds of `q₁`. -/
def InQ1 : AK → Prop
  | .nu => False
  | .nv => False
  | _ => True

/-- The atom kinds of `q₂`. -/
def InQ2 : AK → Prop
  | .selQ σ => σ = false
  | .kQ σ => σ = false
  | _ => True

/-- The query atom kinds of side `σ`. -/
def IsQ (σ : Bool) : AK → Prop
  | .selQ σ' => σ' = σ
  | .kQ σ' => σ' = σ
  | _ => False

/-- The database atom kinds of side `σ`. -/
def IsD (σ : Bool) : AK → Prop
  | .selD σ' _ => σ' = σ
  | .kD σ' _ _ => σ' = σ
  | .md σ' _ => σ' = σ
  | _ => False

/-- The atom kinds of `Δ`. -/
def IsDelta : AK → Prop
  | .nu => True
  | .nv => True
  | _ => False

instance (k : AK) : Decidable (InQ1 k) := by cases k <;> simp only [InQ1] <;> infer_instance
instance (k : AK) : Decidable (InQ2 k) := by cases k <;> simp only [InQ2] <;> infer_instance
instance (σ : Bool) (k : AK) : Decidable (IsQ σ k) := by
  cases k <;> simp only [IsQ] <;> infer_instance
instance (σ : Bool) (k : AK) : Decidable (IsD σ k) := by
  cases k <;> simp only [IsD] <;> infer_instance
instance (k : AK) : Decidable (IsDelta k) := by
  cases k <;> simp only [IsDelta] <;> infer_instance

/-- The side of a symbol kind. -/
def sideS : SK → Option Bool
  | .sel σ => some σ
  | .k σ => some σ
  | .md σ _ => some σ
  | _ => none

/-- The side `σ` is satisfiable. -/
def SatSide (A : Type) [Language.satPair.Structure A] (σ : Bool) : Prop :=
  SatWith A (clR σ) (posR σ) (negR σ)

/-- A query variable of side `σ`. -/
def IsQV (σ : Bool) (w : GV A) : Prop := w.1 = .u σ ∨ w.1 = .v σ

/-- A database variable. -/
def IsDV (w : GV A) : Prop := ∃ σ s, w.1 = .d σ s

theorem args_cases {F : AF A} {w : GV A} (hw : w ∈ argsOf F) :
    IsDV w ∨ (∃ σ, IsQ σ F.1 ∧ IsQV σ w) ∨ (IsDelta F.1 ∧ IsQV false w) := by
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp [argsOf, argSpec] at hw <;> rcases hw with rfl | rfl <;>
    simp [IsDV, IsQ, IsQV, IsDelta]

/-! ### Encoded atoms -/

/-- The concrete fact of an abstract atom, through the namings `e` and `t`. -/
def enc (e : GV A → ℕ) (t : GS A → ℕ) (F : AF A) : Fact := (t (symOf F), (argsOf F).map e)

variable {e : GV A → ℕ} {t : GS A → ℕ}

theorem eq_of_valid {F G : AF A} (hF : Valid F) (hG : Valid G) (hs : symOf F = symOf G)
    (ha : argsOf F = argsOf G) : F = G := by
  obtain ⟨k, a, b⟩ := F
  obtain ⟨k', a', b'⟩ := G
  cases k <;> cases k' <;> simp [symOf, argsOf, argSpec, symK, symJ, Valid] at hs ha hF hG ⊢ <;>
    aesop

theorem enc_inj (he : Function.Injective e) (ht : Function.Injective t) {F G : AF A}
    (hF : Valid F) (hG : Valid G) (h : enc e t F = enc e t G) : F = G := by
  simp only [enc, Prod.mk.injEq] at h
  exact eq_of_valid hF hG (ht h.1) ((List.map_injective_iff.mpr he) h.2)

theorem enc_injOn (he : Function.Injective e) (ht : Function.Injective t) (X : Finset (AF A))
    (hX : ∀ F ∈ X, Valid F) : Set.InjOn (enc e t) X :=
  fun _ hF _ hG h => enc_inj he ht (hX _ hF) (hX _ hG) h

/-- Pulling a homomorphism back to the abstract atoms. -/
theorem hom_img {h : ℕ → ℕ} {X Y : Finset (AF A)}
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {F : AF A}
    (hF : F ∈ X) : ∃ G ∈ Y, t (symOf G) = t (symOf F) ∧
      (argsOf G).map e = (argsOf F).map (h ∘ e) := by
  obtain ⟨G, hG, hGe⟩ := Finset.mem_image.mp (H _ (Finset.mem_image_of_mem _ hF))
  simp only [enc, Prod.mk.injEq, List.map_map] at hGe
  exact ⟨G, hG, hGe.1, hGe.2⟩

section Fix

variable (he : Function.Injective e) (ht : Function.Injective t)
include he ht

theorem fix_md {h : ℕ → ℕ} {X Y : Finset (AF A)}
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {σ s : Bool} {y : A}
    (hF : (.md σ s, y, y) ∈ X) : h (e (.d σ s, y)) = e (.d σ s, y) := by
  obtain ⟨⟨k, a, b⟩, -, hs, ha⟩ := hom_img H hF
  have hs' := ht hs
  cases k <;> simp [symOf, symK, symJ] at hs'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs'
  simp [argsOf, argSpec] at ha
  exact ha.symm

theorem fix_nu {h : ℕ → ℕ} {X Y : Finset (AF A)}
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {c : A}
    (hF : (.nu, c, c) ∈ X) : h (e (.u false, c)) = e (.u false, c) := by
  obtain ⟨⟨k, a, b⟩, -, hs, ha⟩ := hom_img H hF
  have hs' := ht hs
  cases k <;> simp [symOf, symK, symJ] at hs'
  subst hs'
  simp [argsOf, argSpec] at ha
  exact ha.symm

theorem fix_nv {h : ℕ → ℕ} {X Y : Finset (AF A)}
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {c : A}
    (hF : (.nv, c, c) ∈ X) : h (e (.v false, c)) = e (.v false, c) := by
  obtain ⟨⟨k, a, b⟩, -, hs, ha⟩ := hom_img H hF
  have hs' := ht hs
  cases k <;> simp [symOf, symK, symJ] at hs'
  subst hs'
  simp [argsOf, argSpec] at ha
  exact ha.symm

theorem img_selQ {h : ℕ → ℕ} {X Y : Finset (AF A)} (hY : ∀ G ∈ Y, Valid G)
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {σ : Bool} {c : A}
    (hF : (.selQ σ, c, c) ∈ X) :
    h (e (.u σ, c)) = e (.u σ, c) ∨ ∃ s y, Lit σ s c y ∧ h (e (.u σ, c)) = e (.d σ s, y) := by
  obtain ⟨⟨k, a, b⟩, hG, hs, ha⟩ := hom_img H hF
  have hv := hY _ hG
  have hs' := ht hs
  cases k <;> simp [symOf, symK, symJ] at hs'
  · obtain ⟨rfl, rfl⟩ := hs'
    simp [argsOf, argSpec] at ha
    exact Or.inl ha.symm
  · obtain ⟨rfl, rfl⟩ := hs'
    simp [argsOf, argSpec] at ha
    exact Or.inr ⟨_, _, hv, ha.symm⟩

theorem img_kQ {h : ℕ → ℕ} {X Y : Finset (AF A)} (hY : ∀ G ∈ Y, Valid G)
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {σ : Bool} {c x : A}
    (hF : (.kQ σ, c, x) ∈ X) :
    (∃ c', h (e (.u σ, c)) = e (.u σ, c') ∧ h (e (.v σ, x)) = e (.v σ, x)) ∨
      ∃ s b y, (y = x → s = b) ∧ h (e (.u σ, c)) = e (.d σ s, y) ∧
        h (e (.v σ, x)) = e (.d σ b, x) := by
  obtain ⟨⟨k, a, b⟩, hG, hs, ha⟩ := hom_img H hF
  have hv := hY _ hG
  have hs' := ht hs
  cases k <;> simp [symOf, symK, symJ] at hs'
  · obtain ⟨rfl, rfl⟩ := hs'
    simp [argsOf, argSpec] at ha
    exact Or.inl ⟨a, ha.1.symm, ha.2.symm⟩
  · obtain ⟨rfl, rfl⟩ := hs'
    simp [argsOf, argSpec] at ha
    exact Or.inr ⟨_, _, _, hv, ha.1.symm, ha.2.symm⟩

/-- **All or nothing**: a homomorphism from a set of atoms containing the query atoms of a
side into valid atoms either fixes every query variable of that side, or the side is
satisfiable. -/
theorem sat_of_not_fixed [Nonempty A] {h : ℕ → ℕ} {X Y : Finset (AF A)}
    (hY : ∀ G ∈ Y, Valid G)
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {σ : Bool}
    (hsel : ∀ c, (.selQ σ, c, c) ∈ X) (hk : ∀ c x, (.kQ σ, c, x) ∈ X)
    (hnf : ∃ w : GV A, IsQV σ w ∧ h (e w) ≠ e w) : SatSide A σ := by
  have hud : ∀ (c : A) (s : Bool) (y : A), e (.u σ, c) ≠ e (.d σ s, y) := by
    intro c s y hc; have := he hc; simp at this
  have hvd : ∀ (c : A) (s : Bool) (y : A), e (.v σ, c) ≠ e (.d σ s, y) := by
    intro c s y hc; have := he hc; simp at this
  -- some clause variable is not fixed
  have hu : ∃ c, h (e (.u σ, c)) ≠ e (.u σ, c) := by
    obtain ⟨⟨k, z⟩, hq, hz⟩ := hnf
    rcases hq with hq | hq <;> simp only at hq <;> subst hq
    · exact ⟨z, hz⟩
    · obtain ⟨c⟩ := ‹Nonempty A›
      refine ⟨c, fun hc => hz ?_⟩
      rcases img_kQ he ht hY H (hk c z) with ⟨c', -, hv⟩ | ⟨s, b, y, -, hu', -⟩
      · exact hv
      · exact absurd (hc.symm.trans hu') (hud c s y)
  obtain ⟨c₀, hc₀⟩ := hu
  -- then every truth variable goes to a database variable
  have hv : ∀ x, ∃ b, h (e (.v σ, x)) = e (.d σ b, x) := by
    intro x
    rcases img_kQ he ht hY H (hk c₀ x) with ⟨c', hu', -⟩ | ⟨s, b, y, -, -, hv'⟩
    · rcases img_selQ he ht hY H (hsel c₀) with h1 | ⟨s, y, -, h1⟩
      · exact absurd h1 hc₀
      · exact absurd (hu'.symm.trans h1) (by intro hh; have := he hh; simp at this)
    · exact ⟨b, hv'⟩
  -- and every clause variable to a database variable
  have hu' : ∀ c, ∃ s y, Lit σ s c y ∧ h (e (.u σ, c)) = e (.d σ s, y) := by
    intro c
    rcases img_selQ he ht hY H (hsel c) with h1 | h1
    · exfalso
      obtain ⟨x⟩ := ‹Nonempty A›
      obtain ⟨b, hb⟩ := hv x
      rcases img_kQ he ht hY H (hk c x) with ⟨c', -, hv'⟩ | ⟨s, b', y, -, hu'', -⟩
      · exact hvd x b x (hv'.symm.trans hb)
      · exact hud c s y (h1.symm.trans hu'')
    · exact h1
  classical
  refine ⟨fun x => h (e (.v σ, x)) = e (.d σ true, x), fun c hc => ?_⟩
  obtain ⟨s, y, hlit, hcy⟩ := hu' c
  refine ⟨y, ?_⟩
  rcases img_kQ he ht hY H (hk c y) with ⟨c', hu'', -⟩ | ⟨s', b, y', hsb, hu'', hv'⟩
  · exact absurd (hu''.symm.trans hcy) (hud c' s y)
  · have := he (hcy.symm.trans hu'')
    simp only [Prod.mk.injEq, VK.d.injEq] at this
    obtain ⟨⟨-, rfl⟩, rfl⟩ := this
    have hsb' := hsb rfl
    subst hsb'
    have hl := hlit hc
    cases s
    · exact Or.inr ⟨hl.2 rfl, fun hh => by
        have := he (hv'.symm.trans hh); simp at this⟩
    · exact Or.inl ⟨hl.1 rfl, hv'⟩

end Fix

/-! ### Lifting abstract maps to names -/

/-- A map of abstract variables, lifted to names through the injective naming `e`. -/
noncomputable def liftN (e : GV A → ℕ) (g : GV A → GV A) (n : ℕ) : ℕ :=
  open Classical in if hn : ∃ w, e w = n then e (g hn.choose) else n

theorem liftN_e (he : Function.Injective e) (g : GV A → GV A) (w : GV A) :
    liftN e g (e w) = e (g w) := by
  have hn : ∃ w', e w' = e w := ⟨w, rfl⟩
  rw [liftN, dite_eq_left hn, he hn.choose_spec]

theorem isHom_liftN (he : Function.Injective e) {g : GV A → GV A} {X Y : Finset (AF A)}
    (H : ∀ F ∈ X, ∃ G ∈ Y, symOf G = symOf F ∧ argsOf G = (argsOf F).map g) :
    IsHom (liftN e g) (X.image (enc e t)) [] (Y.image (enc e t)) [] := by
  refine ⟨fun f hf => ?_, rfl⟩
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨G, hG, hs, ha⟩ := H F hF
  refine Finset.mem_image.mpr ⟨G, hG, ?_⟩
  simp only [enc, hs, ha, List.map_map, Prod.mk.injEq, true_and]
  exact List.map_congr_left fun w _ => (liftN_e he g w).symm

theorem mem_adom_image {X : Finset (AF A)} {n : ℕ} :
    n ∈ adom (X.image (enc e t)) ↔ ∃ F ∈ X, ∃ w ∈ argsOf F, e w = n := by
  simp only [adom, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, enc]
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, hn⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
    exact ⟨F, hF, w, hw, rfl⟩
  · rintro ⟨F, hF, w, hw, rfl⟩
    exact ⟨_, ⟨F, hF, rfl⟩, List.mem_map_of_mem hw⟩

/-- A set of atoms whose endomorphisms fix every variable is a core. -/
theorem isCore_of_fix {C : DBInstance}
    (H : ∀ h, IsHom h C [] C [] → ∀ n ∈ adom C, h n = n) : IsCoreExample C [] :=
  fun h hh n hn => ⟨n, hn, H h hh n hn⟩

/-- The satisfying map of a side: clause variables to a true literal, truth variables to the
literal of their value. -/
theorem exists_satMap [Nonempty A] {σ : Bool} (hs : SatSide A σ) :
    ∃ g : GV A → GV A, (∀ w, ¬IsQV σ w → g w = w) ∧ (∀ w, IsQV σ w → IsDV (g w)) ∧
      ∀ F : AF A, Valid F → IsQ σ F.1 →
        ∃ G, Valid G ∧ IsD σ G.1 ∧ symOf G = symOf F ∧ argsOf G = (argsOf F).map g := by
  classical
  obtain ⟨ν, hν⟩ := hs
  have hch : ∀ c : A, ∃ p : Bool × A, Lit σ p.1 c p.2 ∧ p.1 = decide (ν p.2) := by
    intro c
    by_cases hc : RelMap (clR σ) ![c]
    · obtain ⟨y, hy⟩ := hν c hc
      rcases hy with ⟨hp, hy⟩ | ⟨hn, hy⟩
      · exact ⟨(true, y), fun _ => ⟨fun _ => hp, fun h => by simp at h⟩, by simp [hy]⟩
      · exact ⟨(false, y), fun _ => ⟨fun h => by simp at h, fun _ => hn⟩, by simp [hy]⟩
    · exact ⟨(decide (ν c), c), fun h => absurd h hc, rfl⟩
  choose p hp using hch
  let g : GV A → GV A := fun w =>
    match w with
    | (.u σ', c) => if σ' = σ then (.d σ (p c).1, (p c).2) else w
    | (.v σ', x) => if σ' = σ then (.d σ (decide (ν x)), x) else w
    | _ => w
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro ⟨k, z⟩ hk
    cases k <;> simp_all [IsQV, g]
  · rintro ⟨k, z⟩ hk
    cases k <;> simp_all [IsQV, IsDV, g]
  · rintro ⟨k, a, b⟩ hv hq
    cases k with
    | selQ σ' =>
      simp only [IsQ] at hq
      subst hq
      simp only [Valid] at hv
      subst hv
      refine ⟨(.selD σ' (p b).1, b, (p b).2), (hp b).1, rfl, rfl, ?_⟩
      simp [g]
    | kQ σ' =>
      simp only [IsQ] at hq
      subst hq
      refine ⟨(.kD σ' (p a).1 (decide (ν b)), b, (p a).2), ?_, rfl, rfl, ?_⟩
      · intro hy
        rw [(hp a).2, hy]
      · simp [g]
    | _ => simp [IsQ] at hq

end Abstract

end EDHard
