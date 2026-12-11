import Proof.Struct

/-!
# The condition `C1` on elements, with valuations given as relations

This is the form checked by the second-order sentence: for all relations `H` (a valuation
of the right query) and `F` (an injection of the facts of the image into the unit elements
minus one), there is a relation `G` (a valuation of the left query) matching the left query
into the image.
-/

set_option linter.unusedSectionVars false

open FirstOrder Language Structure Spec Problem

namespace Proof

section Rel

variable {A : Type} [Spec.L.Structure A]

/-- The atom `a` under `G` and the atom `b` under `H` have the same image. -/
def Match (G H : A → A → Prop) (a b : A) : Prop :=
  (∃ r, AtomRel a r ∧ AtomRel b r) ∧ (∀ j, (∃ v, Arg a j v) ↔ (∃ w, Arg b j w)) ∧
    ∀ j v w y y', Arg a j v → Arg b j w → G v y → H w y' → y = y'

/-- `H` is the graph of a function defined on the variables. -/
def FunR (H : A → A → Prop) : Prop :=
  (∀ x, IsVar x → ∃ y, H x y) ∧ ∀ x y y', H x y → H x y' → y = y'

/-- `F` maps the atoms `PR` to unit elements other than some `u₀`, so that atoms with the
same image get the same unit only if they have the same image under `H`. -/
def SmallR (PR : A → Prop) (H F : A → A → Prop) : Prop :=
  (∀ b, PR b → ∃ u, F b u) ∧ (∀ b u u', F b u → F b u' → u = u') ∧
    (∃ u₀, Spec.IsUnit u₀ ∧ ∀ b u, PR b → F b u → Spec.IsUnit u ∧ u ≠ u₀) ∧
    ∀ b b' u, PR b → PR b' → F b u → F b' u → Match H H b b'

/-- The heads under `G` and `H` agree. -/
def HeadMatch (HL HR G H : A → A → Prop) : Prop :=
  (∀ j, (∃ v, HL j v) ↔ (∃ w, HR j w)) ∧ ∀ j v w y y', HL j v → HR j w → G v y → H w y' → y = y'

/-- The conclusion: `G` maps the left query into the image of the right one under `H`. -/
def ConclR (PL PR : A → Prop) (HL HR : A → A → Prop) (H G : A → A → Prop) : Prop :=
  FunR G ∧ (∀ a, PL a → ∃ b, PR b ∧ Match G H a b) ∧ HeadMatch HL HR G H

/-- The relational form of `C1`. -/
def DirR (PL PR : A → Prop) (HL HR : A → A → Prop) : Prop :=
  ∀ H F : A → A → Prop, FunR H → SmallR PR H F → ∃ G, ConclR PL PR HL HR H G

/-- The graph of a function. -/
def Gr (f : A → A) : A → A → Prop := fun x y => f x = y

theorem funR_gr (f : A → A) : FunR (Gr f) :=
  ⟨fun x _ => ⟨f x, rfl⟩, fun _ _ _ h h' => h.symm.trans h'⟩

section Congr

variable (hwf : WF A)
include hwf

theorem isVar_of_arg {a j v : A} (h : Arg a j v) : IsVar v := (hwf.2.2.2.2.2.2.1.1 a j v h).2.2

theorem match_congr {G G' H H' : A → A → Prop} (hG : ∀ x, IsVar x → ∀ y, G x y ↔ G' x y)
    (hH : ∀ x, IsVar x → ∀ y, H x y ↔ H' x y) {a b : A} :
    Match G H a b ↔ Match G' H' a b := by
  unfold Match
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h j v w y y' hv hw hg hh
    exact h j v w y y' hv hw ((hG v (isVar_of_arg hwf hv) y).2 hg)
      ((hH w (isVar_of_arg hwf hw) y').2 hh)
  · intro h j v w y y' hv hw hg hh
    exact h j v w y y' hv hw ((hG v (isVar_of_arg hwf hv) y).1 hg)
      ((hH w (isVar_of_arg hwf hw) y').1 hh)

theorem smallR_congr {PR : A → Prop} {H H' F : A → A → Prop}
    (hH : ∀ x, IsVar x → ∀ y, H x y ↔ H' x y) : SmallR PR H F ↔ SmallR PR H' F := by
  unfold SmallR
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact forall_congr' fun b => forall_congr' fun b' => forall_congr' fun u =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => match_congr hwf hH hH

theorem headMatch_congr {HL HR G G' H H' : A → A → Prop} (hHL : IsList HL) (hHR : IsList HR)
    (hG : ∀ x, IsVar x → ∀ y, G x y ↔ G' x y)
    (hH : ∀ x, IsVar x → ∀ y, H x y ↔ H' x y) :
    HeadMatch HL HR G H ↔ HeadMatch HL HR G' H' := by
  unfold HeadMatch
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h j v w y y' hv hw hg hh
    exact h j v w y y' hv hw ((hG v (hHL.dom j v hv).2 y).2 hg)
      ((hH w (hHR.dom j w hw).2 y').2 hh)
  · intro h j v w y y' hv hw hg hh
    exact h j v w y y' hv hw ((hG v (hHL.dom j v hv).2 y).1 hg)
      ((hH w (hHR.dom j w hw).2 y').1 hh)

end Congr

variable [Nonempty A]

/-- The function whose graph a relation is, on the variables. -/
noncomputable def funOf (H : A → A → Prop) : A → A := fun x => Classical.epsilon (H x)

theorem funOf_spec {H : A → A → Prop} (hH : FunR H) :
    ∀ x, IsVar x → ∀ y, H x y ↔ Gr (funOf H) x y := by
  intro x hx y
  have hs : H x (funOf H x) := Classical.epsilon_spec (hH.1 x hx)
  exact ⟨fun h => hH.2 x _ _ hs h, fun h => h ▸ hs⟩

variable [Fintype A] [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]

theorem match_gr (hwf : WF A) {a b : A} (ha : AtomL a ∨ AtomR a) (hb : AtomL b ∨ AtomR b)
    (g h : A → A) :
    Match (Gr g) (Gr h) a b ↔ relE a = relE b ∧
      (elist fun j v => Arg a j v).map g = (elist fun j v => Arg b j v).map h := by
  unfold Match
  rw [relE_eq_iff hwf ha hb, elist_map_eq_iff hwf.2.1 (listArg hwf a) (listArg hwf b)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [Gr]
  constructor
  · intro H j v w hv hw
    exact H j v w _ _ hv hw rfl rfl
  · rintro H j v w y y' hv hw rfl rfl
    exact H j v w hv hw

theorem headMatch_gr (hwf : WF A) {HL HR : A → A → Prop} [DecidableRel HL] [DecidableRel HR]
    (hHL : IsList HL) (hHR : IsList HR) (g h : A → A) :
    HeadMatch HL HR (Gr g) (Gr h) ↔ (elist HL).map g = (elist HR).map h := by
  unfold HeadMatch
  rw [elist_map_eq_iff hwf.2.1 hHL hHR]
  refine and_congr Iff.rfl ?_
  simp only [Gr]
  constructor
  · intro H j v w hv hw
    exact H j v w _ _ hv hw rfl rfl
  · rintro H j v w y y' hv hw rfl rfl
    exact H j v w hv hw

/-- The image fact of an atom under `h`. -/
noncomputable def factF (h : A → A) (b : A) : A × List A :=
  (relE b, (elist fun j v => Arg b j v).map h)

theorem image_bodyS (P : A → Prop) (h : A → A) :
    (fun β : A × List A => (β.1, β.2.map h)) '' bodyS P = factF h '' {b | P b} := by
  ext p
  simp only [Set.mem_image, bodyS, Set.mem_ofPred_eq, factF]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩

theorem small_iff (hwf : WF A) {PR : A → Prop} (hPR : ∀ a, PR a → AtomL a ∨ AtomR a)
    (h : A → A) :
    (∃ F, SmallR PR (Gr h) F) ↔
      ((fun β : A × List A => (β.1, β.2.map h)) '' bodyS PR).ncard < numUnits A := by
  classical
  rw [image_bodyS]
  let fT : Finset (A × List A) := (Finset.univ.filter PR).image (factF h)
  have hfT : factF h '' {b | PR b} = ↑fT := by
    ext p; simp [fT]
  rw [hfT, Set.ncard_coe_finset]
  let U : Finset A := Finset.univ.filter fun u => IsUnit u
  have hU : numUnits A = U.card := rfl
  rw [hU]
  have hmatch : ∀ b b', PR b → PR b' → (Match (Gr h) (Gr h) b b' ↔ factF h b = factF h b') := by
    intro b b' hb hb'
    rw [match_gr hwf (hPR b hb) (hPR b' hb'), factF, factF, Prod.mk.injEq]
  constructor
  · rintro ⟨F, hF1, hF2, ⟨u₀, hu₀, hF3⟩, hF4⟩
    have hu₀U : u₀ ∈ U := by simp [U, hu₀]
    have hcard : fT.card ≤ (U.erase u₀).card := by
      let fF : A → A := fun b => Classical.epsilon (F b)
      have hfF : ∀ b, PR b → F b (fF b) := fun b hb => Classical.epsilon_spec (hF1 b hb)
      let pick : A × List A → A := fun s =>
        if hs : ∃ b, PR b ∧ factF h b = s then fF (Classical.choose hs) else u₀
      have hpick : ∀ s ∈ fT, ∃ b, PR b ∧ factF h b = s ∧ pick s = fF b := by
        intro s hs
        have hex : ∃ b, PR b ∧ factF h b = s := by simpa [fT] using hs
        exact ⟨_, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2,
          by simp only [pick, dite_eq_left hex]⟩
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro s hs
        obtain ⟨b, hb, -, hp⟩ := hpick s hs
        have := hF3 b _ hb (hfF b hb)
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
        rw [hp]
        exact ⟨by simp [U, this.1], this.2⟩
      · intro s hs s' hs' heq
        obtain ⟨b, hb, rfl, hp⟩ := hpick s hs
        obtain ⟨b', hb', rfl, hp'⟩ := hpick s' hs'
        rw [hp, hp'] at heq
        have h2 : F b' (fF b) := heq ▸ hfF b' hb'
        exact (hmatch b b' hb hb').1 (hF4 b b' _ hb hb' (hfF b hb) h2)
    have := Finset.card_erase_of_mem hu₀U
    have hpos : 0 < U.card := Finset.card_pos.2 ⟨u₀, hu₀U⟩
    omega
  · intro hlt
    obtain ⟨u₀, hu₀U⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
    have hcard : fT.card ≤ (U.erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀U]; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := fT) (β := U.erase u₀)
      (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
    have hmem : ∀ b, PR b → factF h b ∈ fT := fun b hb => by simp [fT]; exact ⟨b, hb, rfl⟩
    let F : A → A → Prop := fun b u => ∃ hb : PR b, u = (e ⟨factF h b, hmem b hb⟩ : A)
    refine ⟨F, fun b hb => ⟨_, hb, rfl⟩, ?_, ⟨u₀, by simpa [U] using hu₀U, ?_⟩, ?_⟩
    · rintro b u u' ⟨_, rfl⟩ ⟨_, rfl⟩
      rfl
    · rintro b u hb ⟨_, rfl⟩
      have := (e ⟨factF h b, hmem b hb⟩).2
      simp only [Finset.mem_erase, U, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨this.2, this.1⟩
    · rintro b b' u hb hb' ⟨_, rfl⟩ ⟨_, heq⟩
      have := e.injective (Subtype.ext heq)
      simp only [Subtype.mk.injEq] at this
      exact (hmatch b b' hb hb').2 this

/-- **`C1` on elements is its relational form.** -/
theorem c1_iff_dirR (hwf : WF A) {PL PR : A → Prop} {HL HR : A → A → Prop}
    [DecidableRel HL] [DecidableRel HR] (hHL : IsList HL) (hHR : IsList HR)
    (hPL : ∀ a, PL a → AtomL a ∨ AtomR a) (hPR : ∀ a, PR a → AtomL a ∨ AtomR a) :
    C1 A (bodyS PL) (bodyS PR) (elist HL) (elist HR) (numUnits A) ↔ DirR PL PR HL HR := by
  constructor
  · intro HC H F hH hS
    let h := funOf H
    have hcong := funOf_spec hH
    have hsmall := (small_iff hwf hPR h).1 ⟨F, (smallR_congr hwf hcong).1 hS⟩
    obtain ⟨g, hg, hhead⟩ := HC h hsmall
    refine ⟨Gr g, funR_gr g, fun a ha => ?_, ?_⟩
    · obtain ⟨_, ⟨b, hb, rfl⟩, h1, h2⟩ := hg _ ⟨a, ha, rfl⟩
      refine ⟨b, hb, (match_congr hwf (fun _ _ _ => Iff.rfl) hcong).2 ?_⟩
      exact (match_gr hwf (hPL a ha) (hPR b hb) g h).2 ⟨h1, h2⟩
    · refine (headMatch_congr hwf hHL hHR (fun _ _ _ => Iff.rfl) hcong).2 ?_
      exact (headMatch_gr hwf hHL hHR g h).2 hhead
  · intro HD h hsmall
    obtain ⟨F, hF⟩ := (small_iff hwf hPR h).2 hsmall
    obtain ⟨G, hG, hatoms, hhead⟩ := HD (Gr h) F (funR_gr h) hF
    let g := funOf G
    have hcong := funOf_spec hG
    refine ⟨g, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hm⟩ := hatoms a ha
      have := (match_gr hwf (hPL a ha) (hPR b hb) g h).1
        ((match_congr hwf hcong (fun _ _ _ => Iff.rfl)).1 hm)
      exact ⟨_, ⟨b, hb, rfl⟩, this.1, this.2⟩
    · exact (headMatch_gr hwf hHL hHR g h).1
        ((headMatch_congr hwf hHL hHR hcong (fun _ _ _ => Iff.rfl)).1 hhead)

end Rel

end Proof
