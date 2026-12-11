import Mathlib

/-!
# The gadget for `q₀ = R(x; y) ∧ S(y; x)` built from a deterministic-reachability instance

The constants are the nodes `vtx v`, `esc v` (one per vertex) and `top`. An `R`-fact
`R(a, b)` (`R0 a b`) lets the key `a` pick `b`, an `S`-fact `S(b, a)` (`S0 a b`) lets the key
`b` pick `a`. A repair falsifies `q₀` when no `a` picks a `b` that picks `a` back.

* `mutual_of_not_reach`: if no marked target is reachable from a marked source along forced
  arcs, every choice has a mutual pair;
* `choice_of_reach`: otherwise there is a choice with no mutual pair.
-/

namespace Gadget

variable {A : Type} (E : A → A → Prop) (src tgt : A → Prop)

/-- A forced arc. -/
def DE (a b : A) : Prop := E a b ∧ ∀ c, E a c → c = b

/-- The arcs of the gadget: a forced arc, out of a non-target, that is not a loop. -/
def Fs (v w : A) : Prop := ¬ tgt v ∧ DE E v w ∧ v ≠ w

/-- Deterministic reachability. -/
def Reach : Prop := ∃ s t, src s ∧ tgt t ∧ Relation.ReflTransGen (DE E) s t

/-- The constants of the gadget. -/
inductive Node (A : Type) where
  | vtx (v : A)
  | esc (v : A)
  | top
  deriving DecidableEq

open Node

/-- `R0 a b`: the fact `R(a, b)`. -/
inductive R0 : Node A → Node A → Prop
  | diag (v : A) : R0 (vtx v) (vtx v)
  | tgt (v : A) : tgt v → R0 top (vtx v)
  | step (v w : A) : Fs E tgt v w → R0 (vtx w) (vtx v)
  | esc (v : A) : src v → R0 (vtx v) (esc v)
  | top : R0 top top

/-- `S0 a b`: the fact `S(b, a)` (the key `b` may pick `a`). -/
inductive S0 : Node A → Node A → Prop
  | diag (v : A) : S0 (vtx v) (vtx v)
  | tgt (v : A) : tgt v → S0 top (vtx v)
  | step (v w : A) : Fs E tgt v w → S0 (vtx w) (vtx v)
  | esc (v : A) : ¬ tgt v → (∀ w, ¬ Fs E tgt v w) → S0 (esc v) (vtx v)
  | top : S0 top top

/-- `Depth n v`: following gadget arcs from `v`, a target is reached in exactly `n` steps. -/
def Depth : ℕ → A → Prop
  | 0, v => tgt v
  | n + 1, u => ∃ v, Fs E tgt u v ∧ Depth n v

variable {E src tgt}

theorem DE.unique {v w w' : A} (h : DE E v w) (h' : DE E v w') : w = w' :=
  (h.2 w' h'.1).symm

theorem depth_unique : ∀ {n m : ℕ} {v : A}, Depth E tgt n v → Depth E tgt m v → n = m
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h, ⟨_, hf, _⟩ => absurd h hf.1
  | _ + 1, 0, _, ⟨_, hf, _⟩, h => absurd h hf.1
  | _ + 1, _ + 1, _, ⟨w, hw, hd⟩, ⟨w', hw', hd'⟩ => by
    have : w = w' := hw.2.1.unique hw'.2.1
    subst this
    rw [depth_unique hd hd']

theorem reach_of_depth : ∀ {n : ℕ} {v : A}, Depth E tgt n v →
    ∃ t, tgt t ∧ Relation.ReflTransGen (DE E) v t
  | 0, v, h => ⟨v, h, .refl⟩
  | _ + 1, _, ⟨w, hw, hd⟩ => by
    obtain ⟨t, ht, hr⟩ := reach_of_depth hd
    exact ⟨t, ht, .head hw.2.1 hr⟩

/-- **No reachability: every choice has a mutual pair.** -/
theorem mutual_of_not_reach [Finite A] (pickA pickB : Node A → Node A → Prop)
    (hA : ∀ a b, pickA a b → R0 E src tgt a b) (hB : ∀ b a, pickB b a → S0 E tgt a b)
    (hA' : ∀ a b, R0 E src tgt a b → ∃ b', pickA a b')
    (hB' : ∀ a b, S0 E tgt a b → ∃ a', pickB b a')
    (hR : ¬ Reach E src tgt) : ∃ a b, pickA a b ∧ pickB b a := by
  by_contra hno
  push Not at hno
  have key : ∀ n, ∃ v, Depth E tgt n v ∧ ∃ a, pickA a (vtx v) ∧
      ((tgt v ∧ a = top) ∨ ∃ w, Fs E tgt v w ∧ a = vtx w) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨a', ha'⟩ := hB' _ _ S0.top
      have : a' = top := by
        have := hB _ _ ha'
        cases this; rfl
      subst this
      obtain ⟨b, hb⟩ := hA' _ _ R0.top
      have hr := hA _ _ hb
      cases hr with
      | top => exact absurd ha' (hno _ _ hb)
      | tgt v hv => exact ⟨v, hv, top, hb, .inl ⟨hv, rfl⟩⟩
    | succ n ih =>
      obtain ⟨v, hd, a, ha, hpar⟩ := ih
      obtain ⟨a', ha'⟩ := hB' _ _ (S0.diag v)
      have hav : a' = vtx v := by
        have hs := hB _ _ ha'
        cases hs with
        | diag => rfl
        | tgt _ hv =>
          rcases hpar with ⟨_, rfl⟩ | ⟨w, hw, _⟩
          · exact absurd ha' (hno _ _ ha)
          · exact absurd hv hw.1
        | step _ w' hw' =>
          rcases hpar with ⟨hv, _⟩ | ⟨w, hw, rfl⟩
          · exact absurd hv hw'.1
          · have : w = w' := hw.2.1.unique hw'.2.1
            subst this
            exact absurd ha' (hno _ _ ha)
        | esc _ hnt hnf =>
          rcases hpar with ⟨hv, _⟩ | ⟨w, hw, _⟩
          · exact absurd hv hnt
          · exact absurd hw (hnf w)
      subst hav
      obtain ⟨b, hb⟩ := hA' _ _ (R0.diag v)
      have hr := hA _ _ hb
      cases hr with
      | diag => exact absurd ha' (hno _ _ hb)
      | step u _ hu => exact ⟨u, ⟨v, hu, hd⟩, vtx v, hb, .inr ⟨v, hu, rfl⟩⟩
      | esc _ hs =>
        obtain ⟨t, ht, hrt⟩ := reach_of_depth hd
        exact (hR ⟨v, t, hs, ht, hrt⟩).elim
  choose f hf using key
  have hinj : Function.Injective f := by
    intro n m h
    have h1 := (hf n).1
    have h2 := (hf m).1
    rw [h] at h1
    exact depth_unique h1 h2
  exact not_injective_infinite_finite f hinj

theorem reach_fs (hR : Reach E src tgt) :
    ∃ s t, src s ∧ tgt t ∧ Relation.ReflTransGen (Fs E tgt) s t := by
  obtain ⟨s, t, hs, ht, hr⟩ := hR
  have : ∀ x, Relation.ReflTransGen (DE E) x t →
      ∃ t', tgt t' ∧ Relation.ReflTransGen (Fs E tgt) x t' := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨t, ht, .refl⟩
    | @head x y hxy _ ih =>
      obtain ⟨t', ht', hr'⟩ := ih
      by_cases hxt : tgt x
      · exact ⟨x, hxt, .refl⟩
      · by_cases hxy' : x = y
        · subst hxy'; exact ⟨t', ht', hr'⟩
        · exact ⟨t', ht', .head ⟨hxt, hxy, hxy'⟩ hr'⟩
  obtain ⟨t', ht', hr'⟩ := this s hr
  exact ⟨s, t', hs, ht', hr'⟩

/-- **Reachability: a choice with no mutual pair.** -/
theorem choice_of_reach (hR : Reach E src tgt) :
    ∃ chA chB : Node A → Node A,
      (∀ a b, R0 E src tgt a b → R0 E src tgt a (chA a)) ∧
      (∀ a b, S0 E tgt a b → S0 E tgt (chB b) b) ∧
      ∀ a b, (∃ b', R0 E src tgt a b') → (∃ a', S0 E tgt a' b) → chA a = b → chB b = a →
        False := by
  classical
  obtain ⟨s, t, hs, ht, hst⟩ := reach_fs hR
  let P : A → Prop := fun v => Relation.ReflTransGen (Fs E tgt) s v
  have hpred : ∀ v, P v → ¬ src v → ∃ u, P u ∧ Fs E tgt u v := by
    intro v hv hns
    rcases Relation.ReflTransGen.cases_tail hv with h | ⟨u, hu, huv⟩
    · subst h; exact absurd hs hns
    · exact ⟨u, hu, huv⟩
  let chB : Node A → Node A := fun
    | vtx v => if P v then vtx v else if tgt v then top else
        if h : ∃ w, Fs E tgt v w then vtx h.choose else esc v
    | esc _ => top
    | top => top
  let chA : Node A → Node A := fun
    | vtx v => if P v then (if src v then esc v else
        if h : ∃ u, P u ∧ Fs E tgt u v then vtx h.choose else vtx v) else vtx v
    | esc _ => top
    | top => vtx t
  refine ⟨chA, chB, ?_, ?_, ?_⟩
  · intro a b hab
    cases hab with
    | diag v | step _ v _ | esc v _ =>
      show R0 E src tgt (vtx v) (chA (vtx v))
      simp only [chA]
      by_cases hP : P v
      · rw [if_pos hP]
        by_cases hsv : src v
        · rw [if_pos hsv]; exact R0.esc v hsv
        · rw [if_neg hsv]
          have h := hpred v hP hsv
          rw [dif_pos h]
          exact R0.step _ _ h.choose_spec.2
      · rw [if_neg hP]; exact R0.diag v
    | tgt _ _ | top => exact R0.tgt t ht
  · intro a b hab
    cases hab with
    | diag v | tgt v _ | step v _ _ | esc v _ _ =>
      show S0 E tgt (chB (vtx v)) (vtx v)
      simp only [chB]
      by_cases hP : P v
      · rw [if_pos hP]; exact S0.diag v
      · rw [if_neg hP]
        by_cases htv : tgt v
        · rw [if_pos htv]; exact S0.tgt v htv
        · rw [if_neg htv]
          by_cases h : ∃ w, Fs E tgt v w
          · rw [dif_pos h]; exact S0.step _ _ h.choose_spec
          · rw [dif_neg h]
            exact S0.esc v htv (fun w hw => h ⟨w, hw⟩)
    | top => exact S0.top
  · intro a b ⟨b', hab'⟩ ⟨a', hab''⟩ hA hB
    cases hab' with
    | tgt _ _ | top =>
      subst hA
      have : chB (vtx t) = vtx t := by simp only [chB]; rw [if_pos hst]
      rw [this] at hB
      cases hB
    | diag v | step _ v _ | esc v _ =>
      simp only [chA] at hA
      by_cases hP : P v
      · rw [if_pos hP] at hA
        by_cases hsv : src v
        · rw [if_pos hsv] at hA
          subst hA
          cases hab''
        · rw [if_neg hsv] at hA
          have h := hpred v hP hsv
          rw [dif_pos h] at hA
          subst hA
          have hu := h.choose_spec
          have : chB (vtx h.choose) = vtx h.choose := by
            simp only [chB]; rw [if_pos hu.1]
          rw [this] at hB
          injection hB with hB
          exact hu.2.2.2 hB
      · rw [if_neg hP] at hA
        subst hA
        simp only [chB] at hB
        rw [if_neg hP] at hB
        by_cases htv : tgt v
        · rw [if_pos htv] at hB; cases hB
        · rw [if_neg htv] at hB
          by_cases h : ∃ w, Fs E tgt v w
          · rw [dif_pos h] at hB
            have hw := h.choose_spec
            injection hB with hB
            exact hw.2.2 hB.symm
          · rw [dif_neg h] at hB; cases hB

end Gadget
