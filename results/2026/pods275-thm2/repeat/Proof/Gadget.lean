import Proof.Count

/-!
# The CQ-isation gadget of the paper (Sections 6 and 9)

For a family of "small" monomials `Ms i` and of "big" monomials `Mb i` (CQs over a signature
`Σ` not containing the two binary-like relations `R` and `V`), the paper's Theorem 2 queries are

* `Φ_s = ⋁_i Good ∧ Planet(♂) ∧ (♂ ↠ Ms i)`,
* `φ_b = cq(⋁_i Mb i) = RClique(x_1, …) ∧ ⋀_i (x_i ↠ Mb i)`,

and `Φ_s ≤∀^nt φ_b` holds iff `Σ_i Ms i (D') ≤ 1 + Σ_i Mb i (D')` for every structure `D'`
(the "(15) ⇔ (16)" of Section 9). Here `R` and `V` are padded to arity `k + 1`:
`R(u, w)` is written `R(u, w, …, w)`.
-/

namespace Proof

open Problem

section Gadget

variable (k : ℕ) (rR rV : ℕ)

/-- The padded pair `u, w, …, w` (`k` copies of `w`). -/
def patA {W : Type} (u w : ATerm W) : List (ATerm W) := u :: List.replicate k w

/-- The padded pair, on elements. -/
def patD {X : Type} (u w : X) : List X := u :: List.replicate k w

theorem map_patA {W : Type} (D : Str) (f : W → D.Dom) (u w : ATerm W) :
    (patA k u w).map (ATerm.eval D f) = patD k (u.eval D f) (w.eval D f) := by
  simp [patA, patD, List.map_replicate]

theorem patD_inj {X : Type} (hk : 1 ≤ k) {u w u' w' : X} (h : patD k u w = patD k u' w') :
    u = u' ∧ w = w' := by
  unfold patD at h
  obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp h
  refine ⟨h1, ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [List.replicate_succ, List.cons.injEq] at h2
  exact h2.1

/-- The atoms of `Good`: the `♀`-atoms of the signature (given as pairs name/arity), together
with `R(♀, ♀)` and `V(♀, ♀)`. -/
def goodA {W : Type} (G : Set (ℕ × ℕ)) : Set (AAtom W) :=
  {α | ∃ p ∈ G, α = ⟨p.1, List.replicate p.2 .venus⟩} ∪
    {⟨rR, patA k .venus .venus⟩, ⟨rV, patA k .venus .venus⟩}

/-- A disjunct of `Φ_s`: `Good ∧ Planet(♂) ∧ (♂ ↠ M)`. -/
def smallA {W : Type} (G : Set (ℕ × ℕ)) (M : Set (AAtom W)) : Set (AAtom W) :=
  goodA k rR rV G ∪ {⟨rR, patA k .venus .mars⟩, ⟨rR, patA k .mars .venus⟩} ∪
    {α | ∃ w, α = ⟨rV, patA k .mars (.var w)⟩} ∪ M

variable {BI : Type} {BW : BI → Type}

/-- The CQ `φ_b = cq(⋁_i Mb i)`, over the variables of the monomials (tagged by their index)
and the aliens (one per index). -/
def bigA (Mb : (i : BI) → Set (AAtom (BW i))) : Set (AAtom ((Σ i, BW i) ⊕ BI)) :=
  {α | ∃ i j, i ≠ j ∧ α = ⟨rR, patA k (.var (.inr i)) (.var (.inr j))⟩} ∪
  {α | ∃ i, α = ⟨rR, patA k .venus (.var (.inr i))⟩ ∨ α = ⟨rR, patA k (.var (.inr i)) .venus⟩} ∪
  {α | ∃ i w, α = ⟨rV, patA k (.var (.inr i)) (.var (.inl ⟨i, w⟩))⟩} ∪
  {α | ∃ i, ∃ β ∈ Mb i, α = β.map (fun w => .inl ⟨i, w⟩)}

/-- An atom of a monomial: not `R` nor `V`, nonempty arguments, all of them variables. -/
def MonoAtom {W : Type} (α : AAtom W) : Prop :=
  α.rel ≠ rR ∧ α.rel ≠ rV ∧ α.args ≠ [] ∧ ∀ t ∈ α.args, ∃ w, t = .var w

/-- The hypotheses of the gadget. -/
structure GadgetHyp (G : Set (ℕ × ℕ)) {SI : Type} {SW : SI → Type}
    (Ms : (i : SI) → Set (AAtom (SW i))) (Mb : (i : BI) → Set (AAtom (BW i))) : Prop where
  hk : 1 ≤ k
  hRV : rR ≠ rV
  hG : ∀ p ∈ G, p.1 ≠ rR ∧ p.1 ≠ rV
  hMs : ∀ i, ∀ α ∈ Ms i, MonoAtom rR rV α
  hMb : ∀ i, ∀ α ∈ Mb i, MonoAtom rR rV α ∧ (α.rel, α.args.length) ∈ G
  hoccS : ∀ i w, ∃ α ∈ Ms i, ATerm.var w ∈ α.args
  hoccB : ∀ i w, ∃ α ∈ Mb i, ATerm.var w ∈ α.args

end Gadget

/-! ### Evaluating atoms whose arguments are variables -/

section AllVar

variable {W : Type}

/-- On a list of variables, evaluation commutes with any map of the values. -/
theorem map_eval_allVar {D D' : Str} (g : D.Dom → D'.Dom) (f : W → D.Dom) (f' : W → D'.Dom)
    (hf : ∀ w, g (f w) = f' w) (l : List (ATerm W)) (hl : ∀ t ∈ l, ∃ w, t = .var w) :
    (l.map (ATerm.eval D f)).map g = l.map (ATerm.eval D' f') := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons, List.cons.injEq]
    obtain ⟨w, rfl⟩ := hl t (by simp)
    exact ⟨hf w, ih fun t ht => hl t (by simp [ht])⟩

theorem map_eval_const_of_allVar (D : Str) (l : List (ATerm W))
    (hl : ∀ t ∈ l, ∃ w, t = .var w) :
    l.map (ATerm.eval D (fun _ => D.venus)) = List.replicate l.length D.venus := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    obtain ⟨w, rfl⟩ := hl t (by simp)
    rw [ih fun t ht => hl t (by simp [ht])]
    rfl

end AllVar

/-! ### Marsification (Section 6.5) -/

section Mars

variable (k : ℕ) (rR rV : ℕ)

/-- The relations of `mr(D')`: those of `D'` lifted, plus every `♀`-tuple, and `R`, `V` as in
`canonical structure(Good ∧ Planet(♂)) ∪ {V(♂, a)}`. -/
def mrRel (D' : Str) (r : ℕ) (l : List (D'.Dom ⊕ Bool)) : Prop :=
  if r = rR then
    l = patD k (.inr false) (.inr false) ∨ l = patD k (.inr false) (.inr true) ∨
      l = patD k (.inr true) (.inr false)
  else if r = rV then
    l = patD k (.inr false) (.inr false) ∨ ∃ d, l = patD k (.inr true) (.inl d)
  else
    (∃ l0, l = l0.map Sum.inl ∧ D'.rel r l0) ∨ (l ≠ [] ∧ ∀ x ∈ l, x = .inr false)

/-- The marsification `mr(D')`: `♂ = inr true`, `♀ = inr false`. -/
abbrev mr (D' : Str) : Str where
  Dom := D'.Dom ⊕ Bool
  finite := by have := D'.finite; infer_instance
  cnst := fun _ => .inr false
  mars := .inr true
  venus := .inr false
  rel := mrRel k rR rV D'

theorem mr_nonTrivial (D' : Str) : (mr k rR rV D').NonTrivial := by
  simp [Str.NonTrivial, mr]

end Mars

/-! ### The view from Mars -/

section View

variable (k : ℕ) (rR rV : ℕ)

/-- `seen(♂, D)`: the elements of `D` (only those visible from `♂` occur in facts), with a
dummy element added to interpret the constants. -/
abbrev view (D : Str) : Str where
  Dom := D.Dom ⊕ Unit
  finite := by have := D.finite; infer_instance
  cnst := fun _ => .inr ()
  mars := .inr ()
  venus := .inr ()
  rel := fun r l => ∃ l0 : List D.Dom, l = l0.map Sum.inl ∧
    (∀ x ∈ l0, D.rel rV (patD k D.mars x)) ∧ D.rel r l0

end View

/-! ### Reading the gadget atoms -/

section Read

variable (k : ℕ) (rR rV : ℕ)

theorem holdsF_pat {W : Type} (D : Str) (f : W → D.Dom) (r : ℕ) (u w : ATerm W) :
    AAtom.HoldsF D f ⟨r, patA k u w⟩ ↔ D.rel r (patD k (u.eval D f) (w.eval D f)) := by
  unfold AAtom.HoldsF
  rw [map_patA]

/-- `D ⊨ Good ∧ Planet(♂)`. -/
def GoodPlanet (G : Set (ℕ × ℕ)) (D : Str) : Prop :=
  (∀ p ∈ G, D.rel p.1 (List.replicate p.2 D.venus)) ∧ D.rel rR (patD k D.venus D.venus) ∧
    D.rel rV (patD k D.venus D.venus) ∧ D.rel rR (patD k D.venus D.mars) ∧
    D.rel rR (patD k D.mars D.venus)

theorem holdsF_replicate_venus {W : Type} (D : Str) (f : W → D.Dom) (r n : ℕ) :
    AAtom.HoldsF D f ⟨r, List.replicate n .venus⟩ ↔ D.rel r (List.replicate n D.venus) := by
  unfold AAtom.HoldsF
  simp only [List.map_replicate]
  rfl

theorem smallA_iff {W : Type} (G : Set (ℕ × ℕ)) (M : Set (AAtom W)) (D : Str) (f : W → D.Dom) :
    (∀ α ∈ smallA k rR rV G M, α.HoldsF D f) ↔
      GoodPlanet k rR rV G D ∧ (∀ w, D.rel rV (patD k D.mars (f w))) ∧ ∀ α ∈ M, α.HoldsF D f := by
  simp only [smallA, goodA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨⟨fun p hp => ?_, ?_, ?_, ?_, ?_⟩, fun w => ?_, fun α hα => h α (Or.inr hα)⟩
    · exact (holdsF_replicate_venus D f _ _).mp (h _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))))
    · exact (holdsF_pat k D f _ _ _).mp (h _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))
    · exact (holdsF_pat k D f _ _ _).mp (h _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))))
    · exact (holdsF_pat k D f _ _ _).mp (h _ (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
    · exact (holdsF_pat k D f _ _ _).mp (h _ (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))
    · exact (holdsF_pat k D f _ _ _).mp (h _ (Or.inl (Or.inr ⟨w, rfl⟩)))
  · rintro ⟨⟨hG, h1, h2, h3, h4⟩, hV, hM⟩ α hα
    rcases hα with ((((⟨p, hp, rfl⟩ | rfl | rfl) | rfl | rfl) | ⟨w, rfl⟩) | hα)
    · exact (holdsF_replicate_venus D f _ _).mpr (hG p hp)
    · exact (holdsF_pat k D f _ _ _).mpr h1
    · exact (holdsF_pat k D f _ _ _).mpr h2
    · exact (holdsF_pat k D f _ _ _).mpr h3
    · exact (holdsF_pat k D f _ _ _).mpr h4
    · exact (holdsF_pat k D f _ _ _).mpr (hV w)
    · exact hM α hα

variable {BI : Type} {BW : BI → Type}

theorem bigA_iff (Mb : (i : BI) → Set (AAtom (BW i))) (D : Str) (F : (Σ i, BW i) ⊕ BI → D.Dom) :
    (∀ α ∈ bigA k rR rV Mb, α.HoldsF D F) ↔
      (∀ i j, i ≠ j → D.rel rR (patD k (F (.inr i)) (F (.inr j)))) ∧
      (∀ i, D.rel rR (patD k D.venus (F (.inr i))) ∧ D.rel rR (patD k (F (.inr i)) D.venus)) ∧
      (∀ i w, D.rel rV (patD k (F (.inr i)) (F (.inl ⟨i, w⟩)))) ∧
      (∀ i, ∀ β ∈ Mb i, β.HoldsF D (fun w => F (.inl ⟨i, w⟩))) := by
  simp only [bigA, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩, fun i w => ?_, fun i β hβ => ?_⟩
    · exact (holdsF_pat k D F _ _ _).mp (h _ (Or.inl (Or.inl (Or.inl ⟨i, j, hij, rfl⟩))))
    · exact (holdsF_pat k D F _ _ _).mp (h _ (Or.inl (Or.inl (Or.inr ⟨i, Or.inl rfl⟩))))
    · exact (holdsF_pat k D F _ _ _).mp (h _ (Or.inl (Or.inl (Or.inr ⟨i, Or.inr rfl⟩))))
    · exact (holdsF_pat k D F _ _ _).mp (h _ (Or.inl (Or.inr ⟨i, w, rfl⟩)))
    · have := h _ (Or.inr ⟨i, β, hβ, rfl⟩)
      rwa [AAtom.holdsF_map] at this
  · rintro ⟨hc, hp, hv, hm⟩ α hα
    rcases hα with (((⟨i, j, hij, rfl⟩ | ⟨i, rfl | rfl⟩) | ⟨i, w, rfl⟩) | ⟨i, β, hβ, rfl⟩)
    · exact (holdsF_pat k D F _ _ _).mpr (hc i j hij)
    · exact (holdsF_pat k D F _ _ _).mpr (hp i).1
    · exact (holdsF_pat k D F _ _ _).mpr (hp i).2
    · exact (holdsF_pat k D F _ _ _).mpr (hv i w)
    · rw [AAtom.holdsF_map]
      exact hm i β hβ

end Read

/-! ### The two counting bounds -/

section Bounds

variable {k : ℕ} {rR rV : ℕ} {G : Set (ℕ × ℕ)} {SI : Type} {SW : SI → Type}
  {BI : Type} {BW : BI → Type} {Ms : (i : SI) → Set (AAtom (SW i))}
  {Mb : (i : BI) → Set (AAtom (BW i))}

/-- Left component of an element of `mr(D')`. -/
def getL {X : Type} (x0 : X) : X ⊕ Bool → X
  | .inl x => x
  | .inr _ => x0

/-- Left component of an element of a view. -/
def getV {X : Type} (x0 : X) : X ⊕ Unit → X
  | .inl x => x
  | .inr _ => x0

theorem mr_holdsF {W : Type} (D' : Str) (f : W → D'.Dom)
    (α : AAtom W) (hα : MonoAtom rR rV α) :
    α.HoldsF (mr k rR rV D') (Sum.inl ∘ f) ↔ α.HoldsF D' f := by
  obtain ⟨h1, h2, -, h4⟩ := hα
  unfold AAtom.HoldsF
  rw [← map_eval_allVar (D := D') (D' := mr k rR rV D')
    (Sum.inl : D'.Dom → (mr k rR rV D').Dom) f (Sum.inl ∘ f) (fun _ => rfl) _ h4]
  change mrRel k rR rV D' _ _ ↔ _
  unfold mrRel
  rw [if_neg h1, if_neg h2]
  constructor
  · rintro (⟨l0, hl0, hr⟩ | ⟨hne, hall⟩)
    · rwa [List.map_injective_iff.mpr Sum.inl_injective hl0]
    · exfalso
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact Sum.inl_ne_inr (hall _ hx)
  · intro h
    exact Or.inl ⟨_, rfl, h⟩

theorem view_holdsF {W : Type} (D : Str) (f : W → D.Dom) (α : AAtom W)
    (hα : MonoAtom rR rV α) :
    α.HoldsF (view k rV D) (Sum.inl ∘ f) ↔
      (∀ t ∈ α.args, D.rel rV (patD k D.mars (t.eval D f))) ∧ α.HoldsF D f := by
  obtain ⟨-, -, -, h4⟩ := hα
  unfold AAtom.HoldsF
  rw [← map_eval_allVar (D := D) (D' := view k rV D)
    (Sum.inl : D.Dom → (view k rV D).Dom) f (Sum.inl ∘ f) (fun _ => rfl) _ h4]
  change (∃ l0 : List D.Dom, _ = l0.map Sum.inl ∧ _) ↔ _
  constructor
  · rintro ⟨l0, hl0, hv, hr⟩
    have := List.map_injective_iff.mpr Sum.inl_injective hl0
    subst this
    exact ⟨fun t ht => hv _ (List.mem_map_of_mem ht), hr⟩
  · rintro ⟨hv, hr⟩
    refine ⟨_, rfl, fun x hx => ?_, hr⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hv t ht

/-- In a view, a satisfying assignment of a monomial only takes values in `D`. -/
theorem view_inl {W : Type} {D : Str} {M : Set (AAtom W)}
    (hocc : ∀ w, ∃ α ∈ M, ATerm.var w ∈ α.args)
    (f : W → (view k rV D).Dom) (hf : ∀ α ∈ M, α.HoldsF (view k rV D) f) (w : W) :
    ∃ x, f w = .inl x ∧ D.rel rV (patD k D.mars x) := by
  obtain ⟨α, hα, hw⟩ := hocc w
  obtain ⟨l0, hl0, hv, -⟩ := hf α hα
  have hmem : f w ∈ α.args.map (ATerm.eval (view k rV D) f) := List.mem_map_of_mem hw
  rw [hl0] at hmem
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  exact ⟨x, hxe.symm, hv x hx⟩

theorem mr_rel_rV (hyp : GadgetHyp k rR rV G Ms Mb) (D' : Str) (l : List (D'.Dom ⊕ Bool)) :
    (mr k rR rV D').rel rV l ↔
      l = patD k (.inr false) (.inr false) ∨ ∃ d, l = patD k (.inr true) (.inl d) := by
  change mrRel k rR rV D' rV l ↔ _
  unfold mrRel
  rw [if_neg (Ne.symm hyp.hRV), if_pos rfl]

theorem mr_rel_rR (D' : Str) (l : List (D'.Dom ⊕ Bool)) :
    (mr k rR rV D').rel rR l ↔
      l = patD k (.inr false) (.inr false) ∨ l = patD k (.inr false) (.inr true) ∨
        l = patD k (.inr true) (.inr false) := by
  change mrRel k rR rV D' rR l ↔ _
  unfold mrRel
  rw [if_pos rfl]

/-- An element visible from `♂` in `mr(D')` comes from `D'`. -/
theorem mr_visible (hyp : GadgetHyp k rR rV G Ms Mb) (D' : Str) (x : D'.Dom ⊕ Bool)
    (h : (mr k rR rV D').rel rV (patD k (.inr true) x)) : x = .inl (getL D'.mars x) := by
  rcases (mr_rel_rV hyp D' _).mp h with hV | ⟨d, hd⟩
  · exact absurd (patD_inj k hyp.hk hV).1 (by simp)
  · rw [(patD_inj k hyp.hk hd).2]; rfl

theorem mr_goodPlanet (hyp : GadgetHyp k rR rV G Ms Mb) (hGpos : ∀ p ∈ G, 0 < p.2) (D' : Str) :
    GoodPlanet k rR rV G (mr k rR rV D') := by
  refine ⟨fun p hp => ?_, (mr_rel_rR D' _).mpr (Or.inl rfl),
    (mr_rel_rV hyp D' _).mpr (Or.inl rfl), (mr_rel_rR D' _).mpr (Or.inr (Or.inl rfl)),
    (mr_rel_rR D' _).mpr (Or.inr (Or.inr rfl))⟩
  change mrRel k rR rV D' _ _
  unfold mrRel
  rw [if_neg (hyp.hG p hp).1, if_neg (hyp.hG p hp).2]
  refine Or.inr ⟨?_, fun x hx => List.eq_of_mem_replicate hx⟩
  have := hGpos p hp
  simp only [ne_eq, List.replicate_eq_nil_iff]
  omega

/-- `Φ_s` on `mr(D')` is `Ms` on `D'`. -/
theorem cnt_mr_small (hyp : GadgetHyp k rR rV G Ms Mb) (hGpos : ∀ p ∈ G, 0 < p.2) (D' : Str)
    (i : SI) : cnt (mr k rR rV D') (smallA k rR rV G (Ms i)) = cnt D' (Ms i) := by
  unfold cnt
  have hin : ∀ f : SW i → (mr k rR rV D').Dom,
      (∀ α ∈ smallA k rR rV G (Ms i), α.HoldsF (mr k rR rV D') f) →
        f = Sum.inl ∘ (fun w => getL D'.mars (f w)) := by
    intro f hf
    funext w
    exact mr_visible hyp D' _ (((smallA_iff k rR rV G (Ms i) _ f).mp hf).2.1 w)
  refine Nat.card_congr
    { toFun := fun f => ⟨fun w => getL D'.mars (f.1 w), ?_⟩
      invFun := fun f => ⟨Sum.inl ∘ f.1, ?_⟩
      left_inv := fun f => Subtype.ext (hin f.1 f.2).symm
      right_inv := fun f => rfl }
  · intro α hα
    have := ((smallA_iff k rR rV G (Ms i) _ f.1).mp f.2).2.2 α hα
    rw [hin f.1 f.2] at this
    exact (mr_holdsF D' _ α (hyp.hMs i α hα)).mp this
  · rw [smallA_iff]
    exact ⟨mr_goodPlanet hyp hGpos D', fun w => (mr_rel_rV hyp D' _).mpr (Or.inr ⟨f.1 w, rfl⟩),
      fun α hα => (mr_holdsF D' _ α (hyp.hMs i α hα)).mpr (f.2 α hα)⟩

/-- The assignment of the big query attached to a trip: the alien `i` (if any) goes to `♂`, the
others stay on `♀`; the variables of the monomial `i` follow `g i`, the others stay on `♀`. -/
def trip [DecidableEq BI] (D : Str) (i : Option BI) (g : (j : BI) → BW j → D.Dom) :
    (Σ j, BW j) ⊕ BI → D.Dom
  | .inr j => if some j = i then D.mars else D.venus
  | .inl p => if some p.1 = i then g p.1 p.2 else D.venus

theorem allVenus_holds (hyp : GadgetHyp k rR rV G Ms Mb) (D : Str)
    (hG : GoodPlanet k rR rV G D) (j : BI) (β : AAtom (BW j)) (hβ : β ∈ Mb j) :
    β.HoldsF D (fun _ => D.venus) := by
  obtain ⟨⟨-, -, -, h4⟩, hmem⟩ := hyp.hMb j β hβ
  unfold AAtom.HoldsF
  rw [map_eval_const_of_allVar D _ h4]
  exact hG.1 _ hmem

/-- A trip satisfies the big query as soon as `D ⊨ Good ∧ Planet(♂)` and the monomial of the
travelling alien is satisfied in the part of `D` visible from `♂`. -/
theorem trip_sat [DecidableEq BI] (hyp : GadgetHyp k rR rV G Ms Mb) (D : Str)
    (hG : GoodPlanet k rR rV G D) (i : Option BI) (g : (j : BI) → BW j → D.Dom)
    (hg : ∀ i0, i = some i0 → (∀ w, D.rel rV (patD k D.mars (g i0 w))) ∧
      ∀ β ∈ Mb i0, β.HoldsF D (g i0)) :
    ∀ α ∈ bigA k rR rV Mb, α.HoldsF D (trip D i g) := by
  obtain ⟨hGG, hRvv, hVvv, hRvm, hRmv⟩ := hG
  rw [bigA_iff]
  refine ⟨fun j j' hjj => ?_, fun j => ⟨?_, ?_⟩, fun j w => ?_, fun j β hβ => ?_⟩
  · simp only [trip]
    by_cases h1 : some j = i
    · have h2 : ¬ some j' = i := by rw [← h1]; simpa using Ne.symm hjj
      rw [if_pos h1, if_neg h2]; exact hRmv
    · by_cases h2 : some j' = i
      · rw [if_neg h1, if_pos h2]; exact hRvm
      · rw [if_neg h1, if_neg h2]; exact hRvv
  · simp only [trip]; split_ifs
    · exact hRvm
    · exact hRvv
  · simp only [trip]; split_ifs
    · exact hRmv
    · exact hRvv
  · simp only [trip]
    by_cases h1 : some j = i
    · rw [if_pos h1, if_pos h1]; exact (hg j h1.symm).1 w
    · rw [if_neg h1, if_neg h1]; exact hVvv
  · have hfun : (fun w => trip D i g (.inl ⟨j, w⟩)) =
        if some j = i then g j else fun _ => D.venus := by
      funext w; simp only [trip]; split_ifs <;> rfl
    rw [hfun]
    split_ifs with h1
    · exact (hg j h1.symm).2 β hβ
    · exact allVenus_holds hyp D ⟨hGG, hRvv, hVvv, hRvm, hRmv⟩ j β hβ

section MrBig

variable (hyp : GadgetHyp k rR rV G Ms Mb) (D' : Str) (F : (Σ i, BW i) ⊕ BI → D'.Dom ⊕ Bool)
  (hF : ∀ α ∈ bigA k rR rV Mb, α.HoldsF (mr k rR rV D') F)
include hyp hF

theorem mr_alien (i : BI) : F (.inr i) = .inr false ∨ F (.inr i) = .inr true := by
  have h := (((bigA_iff k rR rV Mb (mr k rR rV D') F).mp hF).2.1 i).1
  rcases (mr_rel_rR D' _).mp h with h | h | h
  · exact Or.inl (patD_inj k hyp.hk h).2
  · exact Or.inr (patD_inj k hyp.hk h).2
  · exact absurd (patD_inj k hyp.hk h).1 (by simp)

theorem mr_clique {i j : BI} (hij : i ≠ j) (hi : F (.inr i) = .inr true) :
    F (.inr j) = .inr false := by
  rcases mr_alien hyp D' F hF j with h | hj
  · exact h
  have h := ((bigA_iff k rR rV Mb (mr k rR rV D') F).mp hF).1 i j hij
  rw [hi, hj] at h
  rcases (mr_rel_rR D' _).mp h with h | h | h
  · exact absurd (patD_inj k hyp.hk h).1 (by simp)
  · exact absurd (patD_inj k hyp.hk h).1 (by simp)
  · exact absurd (patD_inj k hyp.hk h).2 (by simp)

theorem mr_var_venus {i : BI} (hi : F (.inr i) = .inr false) (w : BW i) :
    F (.inl ⟨i, w⟩) = .inr false := by
  have h := ((bigA_iff k rR rV Mb (mr k rR rV D') F).mp hF).2.2.1 i w
  rw [hi] at h
  rcases (mr_rel_rV hyp D' _).mp h with h | ⟨d, h⟩
  · exact (patD_inj k hyp.hk h).2
  · exact absurd (patD_inj k hyp.hk h).1 (by simp)

theorem mr_var_mars {i : BI} (hi : F (.inr i) = .inr true) (w : BW i) :
    F (.inl ⟨i, w⟩) = .inl (getL D'.mars (F (.inl ⟨i, w⟩))) := by
  have h := ((bigA_iff k rR rV Mb (mr k rR rV D') F).mp hF).2.2.1 i w
  rw [hi] at h
  exact mr_visible hyp D' _ h

end MrBig

/-- `φ_b` on `mr(D')` is at most `1 + Σ_i Mb i (D')` (it is in fact equal). -/
theorem cnt_mr_big [Fintype BI] [DecidableEq BI] [∀ i, Finite (BW i)]
    (hyp : GadgetHyp k rR rV G Ms Mb) (hGpos : ∀ p ∈ G, 0 < p.2) (D' : Str) :
    cnt (mr k rR rV D') (bigA k rR rV Mb) ≤ 1 + ∑ i, cnt D' (Mb i) := by
  classical
  let T := Unit ⊕ Σ i, {f : BW i → D'.Dom // ∀ α ∈ Mb i, α.HoldsF D' f}
  have hT : Nat.card T = 1 + ∑ i, cnt D' (Mb i) := by
    rw [Nat.card_sum, Nat.card_unique, Nat.card_sigma]; rfl
  rw [← hT]
  unfold cnt
  let σ : T → {F : (Σ i, BW i) ⊕ BI → (mr k rR rV D').Dom //
      ∀ α ∈ bigA k rR rV Mb, α.HoldsF (mr k rR rV D') F} := fun t =>
    match t with
    | .inl _ => ⟨trip (mr k rR rV D') none (fun _ _ => .inr false),
        trip_sat hyp _ (mr_goodPlanet hyp hGpos D') _ _ (by simp)⟩
    | .inr ⟨i, f⟩ => ⟨trip (mr k rR rV D') (some i)
        (Function.update (fun _ _ => .inr false) i (Sum.inl ∘ f.1)),
        trip_sat hyp _ (mr_goodPlanet hyp hGpos D') _ _ (by
          rintro i0 ⟨⟩
          rw [Function.update_self]
          exact ⟨fun w => (mr_rel_rV hyp D' _).mpr (Or.inr ⟨f.1 w, rfl⟩),
            fun β hβ => (mr_holdsF D' _ β (hyp.hMb i β hβ).1).mpr (f.2 β hβ)⟩)⟩
  refine Nat.card_le_card_of_surjective σ ?_
  rintro ⟨F, hF⟩
  by_cases h : ∃ i, F (.inr i) = .inr true
  · obtain ⟨i, hi⟩ := h
    have hf : ∀ α ∈ Mb i, α.HoldsF D' (fun w => getL D'.mars (F (.inl ⟨i, w⟩))) := by
      intro β hβ
      have h1 := ((bigA_iff k rR rV Mb (mr k rR rV D') F).mp hF).2.2.2 i β hβ
      have h2 : (fun w => F (.inl ⟨i, w⟩)) =
          Sum.inl ∘ (fun w => getL D'.mars (F (.inl ⟨i, w⟩))) := by
        funext w; exact mr_var_mars hyp D' F hF hi w
      rw [h2] at h1
      exact (mr_holdsF D' _ β (hyp.hMb i β hβ).1).mp h1
    refine ⟨.inr ⟨i, ⟨_, hf⟩⟩, Subtype.ext ?_⟩
    funext x
    rcases x with ⟨j, w⟩ | j
    · change (if some j = some i then _ else _) = _
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, Function.update_self]
        exact (mr_var_mars hyp D' F hF hi w).symm
      · rw [if_neg (by simpa using hji)]
        exact (mr_var_venus hyp D' F hF (mr_clique hyp D' F hF (Ne.symm hji) hi) w).symm
    · change (if some j = some i then _ else _) = _
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl]; exact hi.symm
      · rw [if_neg (by simpa using hji)]
        exact (mr_clique hyp D' F hF (Ne.symm hji) hi).symm
  · simp only [not_exists] at h
    have ha : ∀ i, F (.inr i) = .inr false := fun i =>
      (mr_alien hyp D' F hF i).resolve_right (h i)
    refine ⟨.inl (), Subtype.ext ?_⟩
    funext x
    rcases x with ⟨j, w⟩ | j
    · exact (mr_var_venus hyp D' F hF (ha j) w).symm
    · exact (ha j).symm

/-- `Φ_s` on a structure satisfying `Good ∧ Planet(♂)` is `Ms` on the view from `♂`. -/
theorem cnt_view_small (hyp : GadgetHyp k rR rV G Ms Mb) (D : Str)
    (hG : GoodPlanet k rR rV G D) (i : SI) :
    cnt D (smallA k rR rV G (Ms i)) = cnt (view k rV D) (Ms i) := by
  unfold cnt
  refine Nat.card_congr
    { toFun := fun f => ⟨Sum.inl ∘ f.1, ?_⟩
      invFun := fun f => ⟨fun w => getV D.mars (f.1 w), ?_⟩
      left_inv := fun f => rfl
      right_inv := ?_ }
  · intro α hα
    have hf := (smallA_iff k rR rV G (Ms i) D f.1).mp f.2
    refine (view_holdsF D f.1 α (hyp.hMs i α hα)).mpr ⟨fun t ht => ?_, hf.2.2 α hα⟩
    obtain ⟨w, rfl⟩ := (hyp.hMs i α hα).2.2.2 t ht
    exact hf.2.1 w
  · have hin := fun w => view_inl (hyp.hoccS i) f.1 f.2 w
    have hfe : f.1 = Sum.inl ∘ (fun w => getV D.mars (f.1 w)) := by
      funext w
      obtain ⟨x, hx, -⟩ := hin w
      rw [Function.comp_apply, hx]; rfl
    rw [smallA_iff]
    refine ⟨hG, fun w => ?_, fun α hα => ?_⟩
    · obtain ⟨x, hx, hv⟩ := hin w
      rw [hx]; exact hv
    · have := f.2 α hα
      rw [hfe] at this
      exact ((view_holdsF D _ α (hyp.hMs i α hα)).mp this).2
  · intro f
    refine Subtype.ext (funext fun w => ?_)
    obtain ⟨x, hx, -⟩ := view_inl (hyp.hoccS i) f.1 f.2 w
    change Sum.inl (getV D.mars (f.1 w)) = f.1 w
    rw [hx]; rfl

/-- `Φ_s` vanishes on structures not satisfying `Good ∧ Planet(♂)`. -/
theorem cnt_small_zero (D : Str) (hG : ¬ GoodPlanet k rR rV G D) {W : Type}
    (M : Set (AAtom W)) : cnt D (smallA k rR rV G M) = 0 := by
  unfold cnt
  rw [Nat.card_eq_zero]
  left
  constructor
  intro f
  exact hG ((smallA_iff k rR rV G M D f.1).mp f.2).1

/-- **The lower bound of Section 9**: on a non-trivial structure satisfying `Good ∧ Planet(♂)`,
`φ_b` is at least `1 + Σ_i Mb i (seen(♂))`, counting only the trips `♀̄` and `♂̄ⁱ`. -/
theorem cnt_view_big [Fintype BI] [DecidableEq BI] [∀ i, Finite (BW i)]
    (hyp : GadgetHyp k rR rV G Ms Mb) (D : Str) (hnt : D.NonTrivial)
    (hG : GoodPlanet k rR rV G D) :
    1 + ∑ i, cnt (view k rV D) (Mb i) ≤ cnt D (bigA k rR rV Mb) := by
  classical
  let T := Unit ⊕ Σ i, {f : BW i → (view k rV D).Dom //
    ∀ α ∈ Mb i, α.HoldsF (view k rV D) f}
  have hT : Nat.card T = 1 + ∑ i, cnt (view k rV D) (Mb i) := by
    rw [Nat.card_sum, Nat.card_unique, Nat.card_sigma]; rfl
  rw [← hT]
  unfold cnt
  have hin : ∀ i (f : BW i → (view k rV D).Dom), (∀ α ∈ Mb i, α.HoldsF (view k rV D) f) →
      ∀ w, ∃ x, f w = .inl x ∧ D.rel rV (patD k D.mars x) :=
    fun i f hf w => view_inl (hyp.hoccB i) f hf w
  have hfe : ∀ i (f : BW i → (view k rV D).Dom), (∀ α ∈ Mb i, α.HoldsF (view k rV D) f) →
      f = Sum.inl ∘ (fun w => getV D.mars (f w)) := by
    intro i f hf
    funext w
    obtain ⟨x, hx, -⟩ := hin i f hf w
    rw [Function.comp_apply, hx]; rfl
  let σ : T → {F : (Σ i, BW i) ⊕ BI → D.Dom // ∀ α ∈ bigA k rR rV Mb, α.HoldsF D F} :=
    fun t => match t with
    | .inl _ => ⟨trip D none (fun _ _ => D.venus), trip_sat hyp D hG _ _ (by simp)⟩
    | .inr ⟨i, f⟩ => ⟨trip D (some i)
        (Function.update (fun _ _ => D.venus) i (fun w => getV D.mars (f.1 w))),
        trip_sat hyp D hG _ _ (by
          rintro i0 ⟨⟩
          rw [Function.update_self]
          refine ⟨fun w => ?_, fun β hβ => ?_⟩
          · obtain ⟨x, hx, hv⟩ := hin i f.1 f.2 w
            rw [hx]; exact hv
          · have := f.2 β hβ
            rw [hfe i f.1 f.2] at this
            exact ((view_holdsF D _ β (hyp.hMb i β hβ).1).mp this).2)⟩
  refine Nat.card_le_card_of_injective σ ?_
  have hmars : ∀ (i : Option BI) (g : (j : BI) → BW j → D.Dom) j,
      trip D i g (.inr j) = D.mars ↔ some j = i := by
    intro i g j
    simp only [trip]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]; exact fun h' => hnt h'.symm
  rintro (_ | ⟨i, f⟩) (_ | ⟨i', f'⟩) heq
  · rfl
  · exfalso
    have := congrArg (fun F => F.1 (.inr i')) heq
    simp only [σ] at this
    exact absurd ((hmars _ _ _).mpr rfl) (by rw [← this, hmars]; simp)
  · exfalso
    have := congrArg (fun F => F.1 (.inr i)) heq
    simp only [σ] at this
    exact absurd ((hmars _ _ _).mpr rfl) (by rw [this, hmars]; simp)
  · have h1 := congrArg (fun F => F.1 (.inr i)) heq
    simp only [σ] at h1
    have hii : some i = some i' := (hmars _ _ _).mp (h1 ▸ (hmars _ _ _).mpr rfl)
    obtain rfl : i = i' := Option.some_injective _ hii
    have hff : f = f' := by
      refine Subtype.ext (funext fun w => ?_)
      have h2 := congrArg (fun F => F.1 (.inl ⟨i, w⟩)) heq
      simp only [σ, trip, if_pos rfl, Function.update_self] at h2
      obtain ⟨x, hx, -⟩ := hin i f.1 f.2 w
      obtain ⟨x', hx', -⟩ := hin i f'.1 f'.2 w
      rw [hx, hx'] at h2 ⊢
      exact congrArg Sum.inl h2
    rw [hff]

/-- **The gadget theorem** (the equivalence (15) ⇔ (16) of Section 9, with polynomials over
counts of CQs in place of polynomials over valuations). -/
theorem gadget [Fintype SI] [Fintype BI] [DecidableEq BI] [∀ i, Finite (SW i)]
    [∀ i, Finite (BW i)] (hyp : GadgetHyp k rR rV G Ms Mb) (hGpos : ∀ p ∈ G, 0 < p.2) :
    (∀ D : Str, D.NonTrivial →
      ∑ i, cnt D (smallA k rR rV G (Ms i)) ≤ cnt D (bigA k rR rV Mb)) ↔
    (∀ D' : Str, ∑ i, cnt D' (Ms i) ≤ 1 + ∑ i, cnt D' (Mb i)) := by
  constructor
  · intro h D'
    have := h (mr k rR rV D') (mr_nonTrivial k rR rV D')
    simp only [cnt_mr_small hyp hGpos] at this
    exact this.trans (cnt_mr_big hyp hGpos D')
  · intro h D hnt
    by_cases hG : GoodPlanet k rR rV G D
    · simp only [cnt_view_small hyp D hG]
      exact (h (view k rV D)).trans (cnt_view_big hyp D hnt hG)
    · simp only [cnt_small_zero D hG, Finset.sum_const_zero]
      exact Nat.zero_le _

end Bounds

end Proof
