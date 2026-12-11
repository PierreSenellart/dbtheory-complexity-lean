import Proof.Crit

/-!
# The unfolding criterion: soundness, and unifiability

* `closed1_of_crit`: under the bound on unifiable atoms, the criterion makes the tgd closed
  after one chase step, hence (`inCQ1HT_of_closed1`) the query is in `CQ¹¬_HT`.
* `consistent1_iff`: a single unfolding is consistent iff the atom unifies with the head.
* `numUnifiable_le_iff`: the bound on unifiable atoms, on handles.
-/

namespace Problem

namespace Pres

variable {X J : Type} (P : Pres X J) {m : ℕ}

theorem tm_ground_of_eq {x x' : X} {σ σ' : ℕ → GroundTerm}
    (h : (P.atm x).ground σ = (P.atm x').ground σ') {j : J} (hj : P.valid x j)
    (hj' : P.valid x' j) : (P.tm x j).ground σ = (P.tm x' j).ground σ' := by
  rw [P.tm_eq hj, P.tm_eq hj']
  have := congrArg GroundAtom.args h
  simp only [Atom.ground] at this
  have h2 := congrArg (fun l => l[P.idx j]?) this
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj.2, List.getElem?_eq_getElem hj'.2,
    Option.map_some, Option.some.injEq] at h2
  exact h2

theorem tm_subst_of_eq {x x' : X} {σ σ' : ℕ → Term}
    (h : (P.atm x).subst σ = (P.atm x').subst σ') {j : J} (hj : P.valid x j)
    (hj' : P.valid x' j) : (P.tm x j).subst σ = (P.tm x' j).subst σ' := by
  rw [P.tm_eq hj, P.tm_eq hj']
  have := congrArg Atom.args h
  simp only [Atom.subst] at this
  have h2 := congrArg (fun l => l[P.idx j]?) this
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj.2, List.getElem?_eq_getElem hj'.2,
    Option.map_some, Option.some.injEq] at h2
  exact h2

theorem SPA_of_ground {x x' : X} {σ σ' : ℕ → GroundTerm}
    (h : (P.atm x).ground σ = (P.atm x').ground σ') : P.SPA x x' := by
  refine ⟨congrArg GroundAtom.pred h, ?_⟩
  have := congrArg (fun a => a.args.length) h
  simpa [Atom.ground_length] using this

theorem SPA_of_subst {x x' : X} {σ σ' : ℕ → Term}
    (h : (P.atm x).subst σ = (P.atm x').subst σ') : P.SPA x x' := by
  have h1 := congrArg (fun a : Atom => a.pred) h
  have h2 := congrArg (fun a : Atom => a.args.length) h
  simp only [Atom.subst_length] at h2
  exact ⟨h1, h2⟩

theorem ground_const {t : Term} (h : ¬t.IsVar) (σ σ' : ℕ → GroundTerm) :
    t.ground σ = t.ground σ' := by
  cases t with
  | var v => exact absurd trivial h
  | const n => rfl

theorem subst_const {t : Term} (h : ¬t.IsVar) (σ σ' : ℕ → Term) : t.subst σ = t.subst σ' := by
  cases t with
  | var v => exact absurd trivial h
  | const n => rfl

/-- A map from slots that respects the generators, given by one substitution per copy. -/
theorem gen_respect {β : Type} (s : Fin m → X) (nb : X) (g : Option (Fin m) → Term → β)
    (hconst : ∀ c c' t, ¬t.IsVar → g c t = g c' t)
    (hunif : ∀ i j, P.valid (s i) j → P.valid nb j → g none (P.tm (s i) j) = g (some i) (P.tm nb j)) :
    ∀ u v : Slot m X J, P.Gen s nb u v → g u.1 (P.stm u) = g v.1 (P.stm v) := by
  rintro ⟨c, x, j⟩ ⟨c', x', j'⟩ ⟨hu, hv, h⟩
  rcases h with ⟨hc, ht, -⟩ | ⟨hn, ht⟩ | ⟨i, h1, h2, h3, h4, h5⟩ | ⟨i, h1, h2, h3, h4, h5⟩
  · change c = c' at hc
    change g c (P.tm x j) = g c' (P.tm x' j')
    change P.tm x j = P.tm x' j' at ht
    rw [hc, ht]
  · change g c (P.tm x j) = g c' (P.tm x' j')
    change P.tm x j = P.tm x' j' at ht
    rw [← ht]; exact hconst _ _ _ hn
  · change c = none at h1; change x = s i at h2; change c' = some i at h3
    change x' = nb at h4; change j = j' at h5
    subst h1 h2 h3 h4 h5; exact hunif i j hu hv
  · change c' = none at h1; change x' = s i at h2; change c = some i at h3
    change x = nb at h4; change j = j' at h5
    subst h1 h2 h3 h4 h5; exact (hunif i _ hv hu).symm

/-! ### Soundness -/

theorem closed1_of_crit [Fintype X] [Finite J] {nb : X} (hnb : P.isN nb)
    (hneg : P.query.neg = {P.atm nb})
    (hinj : ∀ x x', P.isP x → P.isP x' → P.atm x = P.atm x' → x = x')
    (hsafe : P.query.Safe) {k : ℕ} (hk : P.query.numUnifiable ≤ k) (hcrit : P.Crit k nb) :
    Closed1 P.query (P.atm nb) := by
  classical
  intro F τ hτ
  let X0 : Finset X := Finset.univ.filter fun x => P.isP x ∧ (P.atm x).ground τ ∉ F
  have hX0 : ∀ x, x ∈ X0 ↔ P.isP x ∧ (P.atm x).ground τ ∉ F := fun x => by simp [X0]
  have hder : ∀ x ∈ X0, ∃ σ : ℕ → GroundTerm, (∀ a ∈ P.query.pos, a.ground σ ∈ F) ∧
      (P.atm nb).ground σ = (P.atm x).ground τ := by
    intro x hx
    rcases hτ _ ((P.mem_pos).mpr ⟨x, ((hX0 x).mp hx).1, rfl⟩) with h | h
    · exact absurd h ((hX0 x).mp hx).2
    · exact h
  by_cases h0 : X0 = ∅
  · right
    refine ⟨τ, fun a ha => ?_, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (P.mem_pos).mp ha
    by_contra hn
    have : x ∈ X0 := (hX0 x).mpr ⟨hx, hn⟩
    rw [h0] at this; simp at this
  -- the bound on the number of unfolded atoms
  have hcard : X0.card ≤ k := by
    refine le_trans ?_ hk
    have hsub : (↑(X0.image P.atm) : Set Atom) ⊆
        {a | a ∈ P.query.pos ∧ ∃ b ∈ P.query.neg, CanUnify a b} := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨σ, -, he⟩ := hder x hx
      have hnbm : P.atm nb ∈ P.query.neg := by rw [hneg]; exact Finset.mem_singleton_self _
      refine ⟨(P.mem_pos).mpr ⟨x, ((hX0 x).mp hx).1, rfl⟩, P.atm nb, hnbm,
        fun v => unfrz (τ v), fun v => unfrz (σ v), ?_⟩
      apply Atom.ground_frz_injective
      rw [Atom.subst_unfrz_ground, Atom.subst_unfrz_ground, he]
    have hfin : {a | a ∈ P.query.pos ∧ ∃ b ∈ P.query.neg, CanUnify a b}.Finite :=
      P.query.pos.finite_toSet.subset fun a ha => ha.1
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn] at this
    · exact this
    · intro x hx x' hx' he
      exact hinj x x' ((hX0 x).mp hx).1 ((hX0 x').mp hx').1 he
  -- enumerate the unfolded atoms
  obtain ⟨x0, hx0⟩ : X0.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
  let l := X0.toList
  let s : Fin k → X := fun i => if h : i.1 < l.length then l[i.1] else x0
  have hs : ∀ i, s i ∈ X0 := by
    intro i
    simp only [s]
    split_ifs with h
    · exact Finset.mem_toList.mp (List.getElem_mem _)
    · exact hx0
  have hsurj : ∀ x ∈ X0, ∃ i, s i = x := by
    intro x hx
    obtain ⟨n, hn, hne⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
    have hnk : n < k := lt_of_lt_of_le hn (by rw [Finset.length_toList]; exact hcard)
    refine ⟨⟨n, hnk⟩, ?_⟩
    change (if h : n < l.length then l[n] else x0) = x
    rw [dif_pos hn]; exact hne
  choose σx hσx using hder
  let σc : Option (Fin k) → ℕ → GroundTerm := fun c => match c with
    | none => τ
    | some i => σx (s i) (hs i)
  have hσc_some : ∀ i, σc (some i) = σx (s i) (hs i) := fun _ => rfl
  let γ : Slot k X J → GroundTerm := fun u => (P.stm u).ground (σc u.1)
  have hγ : ∀ u v, P.Gen s nb u v → γ u = γ v :=
    P.gen_respect s nb (fun c t => t.ground (σc c))
      (fun c c' t ht => ground_const ht _ _)
      (fun i j hj hj' => (P.tm_ground_of_eq (hσx (s i) (hs i)).2 hj' hj).symm)
  have hcons : P.Consistent s nb := by
    refine ⟨fun i => P.SPA_of_ground (hσx (s i) (hs i)).2.symm, ?_⟩
    rintro ⟨c, x, j⟩ ⟨c', x', j'⟩ hu hv hconn hn hn'
    have := P.conn_eq_of γ hγ hconn
    simp only [γ, stm] at this hn hn' ⊢
    revert this hn hn'
    cases P.tm x j <;> cases P.tm x' j' <;> simp [Term.IsVar, Term.ground]
  have hinF : ∀ c x', P.Body s c x' → (P.atm x').ground (σc c) ∈ F := by
    intro c x' hb
    cases c with
    | none =>
      by_contra hn
      obtain ⟨i, hi⟩ := hsurj x' ((hX0 x').mpr ⟨hb.1, hn⟩)
      exact hb.2 rfl i hi.symm
    | some i =>
      exact (hσx (s i) (hs i)).1 _ ((P.mem_pos).mpr ⟨x', hb.1, rfl⟩)
  rcases hcrit s (fun i => ((hX0 _).mp (hs i)).1) hcons with
    ⟨c, x', hb, hspa, hconn⟩ | ⟨f, hf1, hf2, hf3, hf4⟩
  · left
    have he : (P.atm x').ground (σc c) = (P.atm nb).ground τ := by
      refine P.ground_eq_of_slots _ _ hspa fun j hj => ?_
      exact P.conn_eq_of γ hγ (hconn j ((P.valid_of_SPA hspa).mp hj))
    rw [← he]
    exact hinF c x' hb
  · right
    let img : X → J → Slot k X J := fun x j => ((f x).1, (f x).2, j)
    let ρ : ℕ → GroundTerm := fun v =>
      if h : ∃ x j, P.isP x ∧ P.valid x j ∧ P.tm x j = .var v then
        γ (img (Classical.choose h) (Classical.choose (Classical.choose_spec h)))
      else τ v
    have hρ : ∀ x j v, P.isP x → P.valid x j → P.tm x j = .var v →
        ρ v = γ (img x j) := by
      intro x j v hx hj hv
      have h : ∃ x j, P.isP x ∧ P.valid x j ∧ P.tm x j = .var v := ⟨x, j, hx, hj, hv⟩
      simp only [ρ, dif_pos h]
      have hs := Classical.choose_spec (Classical.choose_spec h)
      exact P.conn_eq_of γ hγ (hf2 _ _ x j hs.1 hx hs.2.1 hj (by rw [hs.2.2]; trivial)
        (hs.2.2.trans hv.symm))
    have hpos : ∀ x, P.isP x → (P.atm x).ground ρ = (P.atm (f x).2).ground (σc (f x).1) := by
      intro x hx
      refine P.ground_eq_of_slots _ _ (hf1 x hx).2 fun j hj => ?_
      change _ = γ (img x j)
      cases h : P.tm x j with
      | var v => exact hρ x j v hx hj h
      | const n =>
        have := P.conn_eq_of γ hγ (hf3 x j hx hj (by rw [h]; exact id))
        rw [this]
        simp [γ, stm, h, Term.ground]
    refine ⟨ρ, fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (P.mem_pos).mp ha
      rw [hpos x hx]
      exact hinF _ _ (hf1 x hx).1
    · refine P.ground_eq_of_slots _ _ ⟨rfl, rfl⟩ fun j hj => ?_
      cases h : P.tm nb j with
      | var v =>
        obtain ⟨x1, j1, hx1, hv1, hw1⟩ := P.safe_occ hsafe hnb hj h
        simp only [Term.ground]
        rw [hρ x1 j1 v hx1 hv1 hw1]
        have := P.conn_eq_of γ hγ (hf4 x1 j1 j hx1 hv1 hj (by rw [hw1]; trivial)
          (hw1.trans h.symm))
        rw [this]
        simp [γ, stm, h, Term.ground, σc]
      | const n => rfl

/-! ### Unifiability -/

theorem consistent1_iff [Finite X] [Finite J] (x nb : X) :
    P.Consistent (m := 1) ![x] nb ↔ CanUnify (P.atm x) (P.atm nb) := by
  constructor
  · intro hc
    refine ⟨P.theta ![x] nb none, P.theta ![x] nb (some 0), ?_⟩
    rw [P.subst_theta hc, P.subst_theta hc]
    refine (P.atomQ_eq_iff).mpr ⟨hc.1 0, fun j hj => ?_⟩
    exact P.conn_of_gen (P.gen_unif (s := ![x]) 0 hj ((P.valid_of_SPA (hc.1 0)).mp hj))
  · rintro ⟨σ, τ, he⟩
    let σc : Option (Fin 1) → ℕ → Term := fun c => match c with
      | none => σ
      | some _ => τ
    have hγ := P.gen_respect ![x] nb (fun c t => t.subst (σc c))
      (fun c c' t ht => subst_const ht _ _)
      (fun i j hj hj' => by
        fin_cases i
        exact P.tm_subst_of_eq he hj hj')
    refine ⟨fun i => by fin_cases i; exact P.SPA_of_subst he, ?_⟩
    rintro ⟨c, x1, j⟩ ⟨c', x1', j'⟩ hu hv hconn hn hn'
    have := P.conn_eq_of (fun u : Slot 1 X J => (P.stm u).subst (σc u.1)) hγ hconn
    simp only [stm] at this hn hn' ⊢
    revert this hn hn'
    cases P.tm x1 j <;> cases P.tm x1' j' <;> simp [Term.IsVar, Term.subst]

theorem numUnifiable_le_iff [Fintype X] {nb : X} (hneg : P.query.neg = {P.atm nb})
    (hinj : ∀ x x', P.isP x → P.isP x' → P.atm x = P.atm x' → x = x') (k : ℕ) :
    P.query.numUnifiable ≤ k ↔ ∀ xs : Fin (k + 1) → X, Function.Injective xs →
      (∀ i, P.isP (xs i)) → ∃ i, ¬CanUnify (P.atm (xs i)) (P.atm nb) := by
  classical
  let T : Finset X := Finset.univ.filter fun x => P.isP x ∧ CanUnify (P.atm x) (P.atm nb)
  have hT : P.query.numUnifiable = T.card := by
    unfold Query.numUnifiable
    have : {a | a ∈ P.query.pos ∧ ∃ b ∈ P.query.neg, CanUnify a b} = ↑(T.image P.atm) := by
      ext a
      simp only [Set.mem_setOf_eq, hneg, Finset.mem_singleton, exists_eq_left, P.mem_pos,
        Finset.coe_image, Set.mem_image, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hu⟩; exact ⟨x, ⟨hx, hu⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hu⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hu⟩
    rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro x hx x' hx' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, T] at hx hx'
    exact hinj x x' hx.1 hx'.1 he
  rw [hT]
  constructor
  · intro hk xs hxs hxp
    by_contra hall
    push Not at hall
    have : Fintype.card (Fin (k + 1)) ≤ T.card := by
      rw [← Fintype.card_coe T]
      exact Fintype.card_le_of_injective (fun i => ⟨xs i, by simp [T, hxp i, hall i]⟩)
        fun i i' h => hxs (congrArg Subtype.val h)
    simp at this; omega
  · intro h
    by_contra hk
    push Not at hk
    obtain ⟨t, htT, htc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ T.card by omega)
    let xs : Fin (k + 1) → X := fun i => (t.equivFin.symm (Fin.cast htc.symm i)).1
    have hxs : Function.Injective xs := by
      intro i i' he
      have := Subtype.ext he
      simpa using this
    have hmem : ∀ i, xs i ∈ T := fun i => htT (t.equivFin.symm _).2
    obtain ⟨i, hi⟩ := h xs hxs fun i => by have := hmem i; simp [T] at this; exact this.1
    have := hmem i; simp [T] at this; exact hi this.2

/-! ### The characterization of yes-instances -/

theorem neg_eq_singleton [Fintype X] {nb : X} (hnb : P.isN nb)
    (hN : ∀ x y, P.isN x → P.isN y → P.atm x = P.atm y) : P.query.neg = {P.atm nb} := by
  ext a
  rw [P.mem_neg, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hN x nb hx hnb
  · rintro rfl; exact ⟨nb, hnb, rfl⟩

/-- **The yes-instances, on a presentation**: safety, a single negated atom, the bound on
unifiable atoms, and the unfolding criterion. -/
theorem isYes_iff [Fintype X] [Finite J] (k : ℕ)
    (hinj : ∀ x x', P.isP x → P.isP x' → P.atm x = P.atm x' → x = x') :
    IsYes k P.query ↔ P.query.Safe ∧ (∀ x y, P.isN x → P.isN y → P.atm x = P.atm y) ∧
      ∀ nb, P.isN nb → (∀ xs : Fin (k + 1) → X, Function.Injective xs →
        (∀ i, P.isP (xs i)) → ∃ i, ¬CanUnify (P.atm (xs i)) (P.atm nb)) ∧ P.Crit k nb := by
  constructor
  · rintro ⟨⟨hsafe, hcard⟩, hk, hHT⟩
    have hN : ∀ x y, P.isN x → P.isN y → P.atm x = P.atm y := fun x y hx hy =>
      Finset.card_le_one.mp hcard _ ((P.mem_neg).mpr ⟨x, hx, rfl⟩) _ ((P.mem_neg).mpr ⟨y, hy, rfl⟩)
    refine ⟨hsafe, hN, fun nb hnb => ?_⟩
    have hneg := P.neg_eq_singleton hnb hN
    exact ⟨(P.numUnifiable_le_iff hneg hinj k).mp hk, P.crit_of_HT hnb hneg k hHT⟩
  · rintro ⟨hsafe, hN, h⟩
    have hcard : P.query.neg.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := (P.mem_neg).mp ha
      obtain ⟨y, hy, rfl⟩ := (P.mem_neg).mp hb
      exact hN x y hx hy
    have hq : P.query.InCQ1 := ⟨hsafe, hcard⟩
    by_cases hex : ∃ nb, P.isN nb
    · obtain ⟨nb, hnb⟩ := hex
      have hneg := P.neg_eq_singleton hnb hN
      obtain ⟨hu, hc⟩ := h nb hnb
      have hk := (P.numUnifiable_le_iff hneg hinj k).mpr hu
      exact ⟨hq, hk, inCQ1HT_of_closed1 hq hneg (P.closed1_of_crit hnb hneg hinj hsafe hk hc)⟩
    · push Not at hex
      have hneg : P.query.neg = ∅ := by
        ext a; simp only [P.mem_neg, Finset.notMem_empty, iff_false]
        rintro ⟨x, hx, -⟩; exact hex x hx
      refine ⟨hq, ?_, inCQ1HT_of_neg_empty hq hneg⟩
      unfold Query.numUnifiable
      have : {a | a ∈ P.query.pos ∧ ∃ b ∈ P.query.neg, CanUnify a b} = ∅ := by
        ext a; simp [hneg]
      rw [this, Set.ncard_empty]; exact Nat.zero_le _

end Pres

end Problem
