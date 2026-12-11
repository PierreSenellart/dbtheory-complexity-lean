import Proof.MemRead

/-!
# Membership in NP: the semantic equivalence

On a finite, nonempty, clean structure reading as an instance `i` whose queries are
cores, the conditions `WFS` and `KSem` (for some guessed relations) hold exactly when
`i` is a yes-instance (`sem_iff`). The guessed relation `F` is the graph of the renaming
`ρ` on the variables (`exists_rho` builds `ρ` from `F`, sending the variables outside
the domain of `F` to fresh names); the representatives count the two halves of the
symmetric difference, and the injections compare their number with the bound.
-/

namespace Proof.Mem

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

variable {A : Type} [L.Structure A] {ν : A → ℕ}

theorem mem_canon {q : CQ} {α : Atom} : α ∈ q.canonicalInstance ↔ α ∈ q.body := by
  simp [CQ.canonicalInstance]

/-- A partial injection on variables is the graph of some permutation of the names, on
the variables. -/
theorem exists_rho [Finite A] (hvar : ∀ x y, IsVar x → IsVar y → ν x = ν y → x = y)
    {F : A → A → Prop} (c1 : ∀ x y, F x y → IsVar x ∧ IsVar y)
    (c2 : ∀ x y y', F x y → F x y' → y = y') (c3 : ∀ x x' y, F x y → F x' y → x = x') :
    ∃ ρ : Equiv.Perm ℕ, ∀ x y, IsVar x → IsVar y → (F x y ↔ ρ (ν x) = ν y) := by
  classical
  let V := {x : A // IsVar x}
  let _ : Fintype V := Fintype.ofFinite V
  let N : ℕ := (Finset.univ.image fun x : V => ν x.1).sup id + 1
  have hN : ∀ y, IsVar y → ν y < N := fun y hy => Nat.lt_succ_of_le
    (Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun x : V => ν x.1) (Finset.mem_univ ⟨y, hy⟩)))
  let idx : V → ℕ := fun x => (Fintype.equivFin V x : ℕ)
  have hidx : Function.Injective idx := Fin.val_injective.comp (Fintype.equivFin V).injective
  let g : V → ℕ := fun x => if h : ∃ y, F x.1 y then ν h.choose else N + idx x
  have hg : Function.Injective g := by
    intro x x' e
    simp only [g] at e
    split_ifs at e with h h'
    · have hc := h.choose_spec
      have hc' := h'.choose_spec
      have := hvar _ _ (c1 _ _ hc).2 (c1 _ _ hc').2 e
      rw [← this] at hc'
      exact Subtype.ext (c3 _ _ _ hc hc')
    · have := hN _ (c1 _ _ h.choose_spec).2
      omega
    · have := hN _ (c1 _ _ ‹∃ y, F x'.1 y›.choose_spec).2
      omega
    · exact hidx (by omega)
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (fun x : V => ν x.1) g
    (fun x x' e => Subtype.ext (hvar _ _ x.2 x'.2 e)) hg
  refine ⟨ρ, fun x y hx hy => ?_⟩
  have := hρ ⟨x, hx⟩
  simp only [g] at this
  rw [this]
  split_ifs with h
  · constructor
    · intro hxy
      rw [c2 _ _ _ h.choose_spec hxy]
    · intro e
      have := hvar _ _ (c1 _ _ h.choose_spec).2 hy e
      rw [← this]
      exact h.choose_spec
  · constructor
    · intro hxy
      exact absurd ⟨y, hxy⟩ h
    · intro e
      have := hN y hy
      omega

variable {i : Instance}

/-- The head condition, read on the structure. -/
theorem heads_iff (h : ReadsWith ν i) (w1 : ∀ p : A, (∃ x, Head1 p x) ↔ (∃ y, Head2 p y))
    {F : A → A → Prop} {ρ : Equiv.Perm ℕ}
    (hF : ∀ x y, IsVar x → IsVar y → (F x y ↔ ρ (ν x) = ν y)) :
    (∀ p x y, Head2 p y → Head1 p x → F y x) ↔ i.q2.head.map ρ = i.q1.head := by
  constructor
  · intro c4
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map]
    rcases hk : i.q2.head[k]? with _ | v
    · rcases hk' : i.q1.head[k]? with _ | u
      · rfl
      · obtain ⟨p, x, hpx, hr, -⟩ := lr_get h.head1 hk'
        obtain ⟨y, hpy⟩ := (w1 p).mp ⟨x, hpx⟩
        have := (lr_mem h.head2 hpy).2.2
        rw [hr, hk] at this
        exact absurd this (by simp)
    · obtain ⟨p, y, hpy, hr, hv⟩ := lr_get h.head2 hk
      obtain ⟨x, hpx⟩ := (w1 p).mpr ⟨y, hpy⟩
      obtain ⟨-, hx, he⟩ := lr_mem h.head1 hpx
      obtain ⟨-, hy, -⟩ := lr_mem h.head2 hpy
      rw [hr] at he
      rw [he, ← hv, Option.map_some, (hF y x hy hx).mp (c4 p x y hpy hpx)]
  · intro hh p x y hpy hpx
    obtain ⟨-, hy, ey⟩ := lr_mem h.head2 hpy
    obtain ⟨-, hx, ex⟩ := lr_mem h.head1 hpx
    refine (hF y x hy hx).mpr ?_
    rw [← hh, List.getElem?_map, ey, Option.map_some] at ex
    exact Option.some.inj ex

theorem card_le_cap (ρ : Equiv.Perm ℕ) :
    (i.q1.canonicalInstance \ i.q2.canonicalInstance.image (Atom.rename ρ)).card +
      (i.q2.canonicalInstance.image (Atom.rename ρ) \ i.q1.canonicalInstance).card ≤ cap i := by
  have h1 := Finset.card_le_card (Finset.sdiff_subset (s := i.q1.canonicalInstance)
    (t := i.q2.canonicalInstance.image (Atom.rename ρ)))
  have h2 := Finset.card_le_card (Finset.sdiff_subset
    (s := i.q2.canonicalInstance.image (Atom.rename ρ)) (t := i.q1.canonicalInstance))
  have h3 := Finset.card_image_le (s := i.q2.canonicalInstance) (f := Atom.rename ρ)
  have h4 := List.toFinset_card_le i.q1.body
  have h5 := List.toFinset_card_le i.q2.body
  unfold cap
  unfold CQ.canonicalInstance at *
  omega

/-- The heads of two well-formed queries can be matched by a renaming. -/
theorem exists_head_perm (hwf : WellFormed i) : ∃ ρ : Equiv.Perm ℕ, i.q2.head.map ρ = i.q1.head := by
  obtain ⟨hl, hn1, hn2, -⟩ := hwf
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin i.q2.head.length => i.q2.head[j]) (fun j => i.q1.head[(j : ℕ)]'(by rw [hl]; exact j.2))
    (fun j k e => Fin.ext ((List.Nodup.getElem_inj_iff hn2).mp e))
    (fun j k e => Fin.ext ((List.Nodup.getElem_inj_iff hn1).mp e))
  refine ⟨σ, List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_⟩
  simp only [List.getElem_map]
  exact hσ ⟨k, by simpa using h1⟩

section Main

variable [Finite A] [Nonempty A] (hc : Clean A) (h : ReadsWith ν i) (hp : Promise i)
include hc h hp

/-- Yes-instances give the guessed relations. -/
theorem ksem_of_isYes (hy : IsYes i) :
    WFS A ∧ ∃ (F : A → A → Prop) (R1 R2 : A → Prop) (G1 G2 : A → A → Prop),
      KSem F R1 R2 G1 G2 := by
  classical
  obtain ⟨hwf, hle⟩ := hy
  have hW := (wfs_iff hc h).mpr hwf
  refine ⟨hW, ?_⟩
  obtain ⟨ρ, hρh, hcard⟩ :=
    (editDist_le_iff_of_core hp.1 hp.2 (exists_head_perm hwf) i.n).mp hle
  set I1 := i.q1.canonicalInstance with hI1
  set I2 := i.q2.canonicalInstance with hI2
  let F : A → A → Prop := fun x y => IsVar x ∧ IsVar y ∧ ρ (ν x) = ν y
  have hF : ∀ x y, IsVar x → IsVar y → (F x y ↔ ρ (ν x) = ν y) := fun x y hx hy =>
    ⟨fun h => h.2.2, fun e => ⟨hx, hy, e⟩⟩
  have ex1 : ∀ α, ∃ a, α ∈ i.q1.body → InQ1 a ∧ AtomReads ν a α := by
    intro α
    by_cases hα : α ∈ i.q1.body
    · obtain ⟨a, ha, hr⟩ := h.body1.2 α hα
      exact ⟨a, fun _ => ⟨ha, hr⟩⟩
    · exact ⟨Classical.arbitrary A, fun h => absurd h hα⟩
  have ex2 : ∀ β, ∃ b, β ∈ i.q2.body → InQ2 b ∧ AtomReads ν b β := by
    intro β
    by_cases hβ : β ∈ i.q2.body
    · obtain ⟨b, hb, hr⟩ := h.body2.2 β hβ
      exact ⟨b, fun _ => ⟨hb, hr⟩⟩
    · exact ⟨Classical.arbitrary A, fun h => absurd h hβ⟩
  choose rep1 hrep1 using ex1
  choose rep2 hrep2 using ex2
  let S1 : Finset Atom := I1 \ I2.image (Atom.rename ρ)
  let S2 : Finset Atom := I2.filter fun β => β.rename ρ ∉ I1
  let R1 : A → Prop := fun a => ∃ α ∈ S1, a = rep1 α
  let R2 : A → Prop := fun b => ∃ β ∈ S2, b = rep2 β
  -- the element reading an atom of `q₂` and mapped onto an element of `q₁`
  have hmatch : ∀ a b α β, AtomReads ν b β → AtomReads ν a α →
      (MatchS F b a ↔ β.rename ρ = α) := fun a b α β hb ha => matchS_iff hF hb ha
  have hS1 : ∀ α ∈ S1, α ∈ i.q1.body := fun α hα =>
    mem_canon.mp (Finset.mem_sdiff.mp hα).1
  have hS2 : ∀ β ∈ S2, β ∈ i.q2.body := fun β hβ =>
    mem_canon.mp (Finset.mem_filter.mp hβ).1
  -- counting the representatives
  have hc1 : Nat.card {a // R1 a} = S1.card := by
    have : {a | R1 a} = rep1 '' (S1 : Set Atom) := by
      ext a; simp [R1, eq_comm]
    rw [show Nat.card {a // R1 a} = Set.ncard {a | R1 a} from Nat.card_coe_set_eq {a | R1 a}, this,
      Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro α hα α' hα' e
    have h1 := (hrep1 α (hS1 α hα)).2
    have h2 := (hrep1 α' (hS1 α' hα')).2
    rw [e] at h1
    exact atomReads_unique h1 h2
  have hc2 : Nat.card {b // R2 b} = S2.card := by
    have : {b | R2 b} = rep2 '' (S2 : Set Atom) := by
      ext b; simp [R2, eq_comm]
    rw [show Nat.card {b // R2 b} = Set.ncard {b | R2 b} from Nat.card_coe_set_eq {b | R2 b}, this,
      Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro β hβ β' hβ' e
    have h1 := (hrep2 β (hS2 β hβ)).2
    have h2 := (hrep2 β' (hS2 β' hβ')).2
    rw [e] at h1
    exact atomReads_unique h1 h2
  have hS2card : S2.card = (I2.image (Atom.rename ρ) \ I1).card := by
    rw [← Finset.card_image_of_injective S2 (rename_injective ρ.injective)]
    congr 1
    ext γ
    simp only [S2, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨β, ⟨hβ, hn⟩, rfl⟩
      exact ⟨⟨β, hβ, rfl⟩, hn⟩
    · rintro ⟨⟨β, hβ, rfl⟩, hn⟩
      exact ⟨β, ⟨hβ, hn⟩, rfl⟩
  have hsum : Nat.card {a // R1 a} + Nat.card {b // R2 b} ≤ Nat.card {c : A // Bound c} := by
    rw [hc1, hc2, hS2card]
    change (I1 \ I2.image (Atom.rename ρ)).card + _ ≤ _
    have hb := h.bound
    have hcap := card_le_cap (i := i) ρ
    rw [← hI1, ← hI2] at hcap
    rw [card_symmDiff] at hcard
    have := min_le_left (Nat.card {c : A // Bound c}) (cap i)
    have := le_min hcard (hcap)
    omega
  have : Finite {a // R1 a} := Subtype.finite
  have : Finite {b // R2 b} := Subtype.finite
  have : Finite {c : A // Bound c} := Subtype.finite
  obtain ⟨e⟩ : Nonempty ({a // R1 a} ⊕ {b // R2 b} ↪ {c : A // Bound c}) := by
    rw [← Nat.card_sum] at hsum
    let _ := Fintype.ofFinite ({a // R1 a} ⊕ {b // R2 b})
    let _ := Fintype.ofFinite {c : A // Bound c}
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hsum
    exact Function.Embedding.nonempty_of_card_le hsum
  let G1 : A → A → Prop := fun a c => ∃ ha : R1 a, (e (Sum.inl ⟨a, ha⟩)).1 = c
  let G2 : A → A → Prop := fun b c => ∃ hb : R2 b, (e (Sum.inr ⟨b, hb⟩)).1 = c
  refine ⟨F, R1, R2, G1, G2, ?_⟩
  refine
    { c1 := fun x y hxy => ⟨hxy.1, hxy.2.1⟩
      c2 := fun x y y' h1 h2 => h.var_inj _ _ h1.2.1 h2.2.1 (h1.2.2.symm.trans h2.2.2)
      c3 := fun x x' y h1 h2 => h.var_inj _ _ h1.1 h2.1
        (ρ.injective (h1.2.2.trans h2.2.2.symm))
      c4 := (heads_iff h hW.w1 hF).mpr hρh
      e1 := ?_, e2 := ?_, e3 := ?_, f1 := ?_, f2 := ?_, f3 := ?_
      g1 := fun a ha => ⟨_, ⟨ha, rfl⟩, (e (Sum.inl ⟨a, ha⟩)).2⟩
      g2 := ?_
      g3 := fun b hb => ⟨_, ⟨hb, rfl⟩, (e (Sum.inr ⟨b, hb⟩)).2⟩
      g4 := ?_
      g5 := ?_ }
  · rintro a ⟨α, hα, rfl⟩
    obtain ⟨hin, hr⟩ := hrep1 α (hS1 α hα)
    refine ⟨hin, ?_⟩
    rintro ⟨b, hb, hm⟩
    obtain ⟨β, hβ, hrb⟩ := h.body2.1 b hb
    have := (hmatch _ _ _ _ hrb hr).mp hm
    exact (Finset.mem_sdiff.mp hα).2 (Finset.mem_image.mpr ⟨β, mem_canon.mpr hβ, this⟩)
  · rintro a ⟨ha, hn⟩
    obtain ⟨α, hα, hr⟩ := h.body1.1 a ha
    have hαS : α ∈ S1 := by
      refine Finset.mem_sdiff.mpr ⟨mem_canon.mpr hα, fun hin => hn ?_⟩
      obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp hin
      obtain ⟨b, hb, hrb⟩ := h.body2.2 β (mem_canon.mp hβ)
      exact ⟨b, hb, (hmatch _ _ _ _ hrb hr).mpr he⟩
    exact ⟨rep1 α, ⟨α, hαS, rfl⟩, (sameS_iff hr (hrep1 α hα).2).mpr rfl⟩
  · rintro a a' ⟨α, hα, rfl⟩ ⟨α', hα', rfl⟩ hs
    rw [(sameS_iff (hrep1 α (hS1 α hα)).2 (hrep1 α' (hS1 α' hα')).2).mp hs]
  · rintro b ⟨β, hβ, rfl⟩
    obtain ⟨hin, hr⟩ := hrep2 β (hS2 β hβ)
    refine ⟨hin, ?_⟩
    rintro ⟨a, ha, hm⟩
    obtain ⟨α, hα, hra⟩ := h.body1.1 a ha
    have := (hmatch _ _ _ _ hr hra).mp hm
    exact (Finset.mem_filter.mp hβ).2 (this ▸ mem_canon.mpr hα)
  · rintro b ⟨hb, hn⟩
    obtain ⟨β, hβ, hr⟩ := h.body2.1 b hb
    have hβS : β ∈ S2 := by
      refine Finset.mem_filter.mpr ⟨mem_canon.mpr hβ, fun hin => hn ?_⟩
      obtain ⟨a, ha, hra⟩ := h.body1.2 _ (mem_canon.mp hin)
      exact ⟨a, ha, (hmatch _ _ _ _ hr hra).mpr rfl⟩
    exact ⟨rep2 β, ⟨β, hβS, rfl⟩, (sameS_iff hr (hrep2 β hβ).2).mpr rfl⟩
  · rintro b b' ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩ hs
    rw [(sameS_iff (hrep2 β (hS2 β hβ)).2 (hrep2 β' (hS2 β' hβ')).2).mp hs]
  · rintro a a' c ⟨ha, rfl⟩ ⟨ha', hc'⟩
    have := e.injective (Subtype.ext hc'.symm)
    simpa using this
  · rintro b b' c ⟨hb, rfl⟩ ⟨hb', hc'⟩
    have := e.injective (Subtype.ext hc'.symm)
    simpa using this
  · rintro a b c ⟨ha, rfl⟩ ⟨hb, hc'⟩
    have := e.injective (Subtype.ext hc'.symm)
    simp at this

/-- The guessed relations give a yes-instance. -/
theorem isYes_of_ksem (hW : WFS A) {F : A → A → Prop} {R1 R2 : A → Prop} {G1 G2 : A → A → Prop}
    (hK : KSem F R1 R2 G1 G2) : IsYes i := by
  classical
  have hwf := (wfs_iff hc h).mp hW
  refine ⟨hwf, ?_⟩
  obtain ⟨ρ, hF⟩ := exists_rho h.var_inj hK.c1 hK.c2 hK.c3
  have hρh := (heads_iff h hW.w1 hF).mp hK.c4
  refine (editDist_le_iff_of_core hp.1 hp.2 ⟨ρ, hρh⟩ i.n).mpr ⟨ρ, hρh, ?_⟩
  set I1 := i.q1.canonicalInstance
  set I2 := i.q2.canonicalInstance
  have hmatch : ∀ a b α β, AtomReads ν b β → AtomReads ν a α →
      (MatchS F b a ↔ β.rename ρ = α) := fun a b α β hb ha => matchS_iff hF hb ha
  -- the representatives of `I1 \ ρ(I2)`
  have ex1 : ∀ α, ∃ a, α ∈ I1 \ I2.image (Atom.rename ρ) → R1 a ∧ AtomReads ν a α := by
    intro α
    by_cases hα : α ∈ I1 \ I2.image (Atom.rename ρ)
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
      obtain ⟨a, ha, hr⟩ := h.body1.2 α (mem_canon.mp h1)
      have hd : D1 F a := by
        refine ⟨ha, ?_⟩
        rintro ⟨b, hb, hm⟩
        obtain ⟨β, hβ, hrb⟩ := h.body2.1 b hb
        exact h2 (Finset.mem_image.mpr ⟨β, mem_canon.mpr hβ, (hmatch _ _ _ _ hrb hr).mp hm⟩)
      obtain ⟨a', ha', hs⟩ := hK.e2 a hd
      obtain ⟨α', -, hr'⟩ := h.body1.1 a' (hK.e1 a' ha').1
      rw [← (sameS_iff hr hr').mp hs] at hr'
      exact ⟨a', fun _ => ⟨ha', hr'⟩⟩
    · exact ⟨Classical.arbitrary A, fun h => absurd h hα⟩
  choose f1 hf1 using ex1
  have hle1 : (I1 \ I2.image (Atom.rename ρ)).card ≤ Nat.card {a // R1 a} := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    refine Set.ncard_le_ncard_of_injOn f1 (fun α hα => (hf1 α hα).1) ?_ (Set.toFinite _)
    intro α hα α' hα' e
    have h1 := (hf1 α hα).2
    rw [e] at h1
    exact atomReads_unique h1 (hf1 α' hα').2
  -- the representatives of `ρ(I2) \ I1`
  have ex2 : ∀ γ, ∃ b, γ ∈ I2.image (Atom.rename ρ) \ I1 →
      R2 b ∧ ∃ β, AtomReads ν b β ∧ β.rename ρ = γ := by
    intro γ
    by_cases hγ : γ ∈ I2.image (Atom.rename ρ) \ I1
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hγ
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, hr⟩ := h.body2.2 β (mem_canon.mp hβ)
      have hd : D2 F b := by
        refine ⟨hb, ?_⟩
        rintro ⟨a, ha, hm⟩
        obtain ⟨α, hα, hra⟩ := h.body1.1 a ha
        exact h2 (((hmatch _ _ _ _ hr hra).mp hm) ▸ mem_canon.mpr hα)
      obtain ⟨b', hb', hs⟩ := hK.f2 b hd
      obtain ⟨β', -, hr'⟩ := h.body2.1 b' (hK.f1 b' hb').1
      rw [← (sameS_iff hr hr').mp hs] at hr'
      exact ⟨b', fun _ => ⟨hb', β, hr', rfl⟩⟩
    · exact ⟨Classical.arbitrary A, fun h => absurd h hγ⟩
  choose f2 hf2 using ex2
  have hle2 : (I2.image (Atom.rename ρ) \ I1).card ≤ Nat.card {b // R2 b} := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    refine Set.ncard_le_ncard_of_injOn f2 (fun γ hγ => (hf2 γ hγ).1) ?_ (Set.toFinite _)
    intro γ hγ γ' hγ' e
    obtain ⟨-, β, hr, rfl⟩ := hf2 γ hγ
    obtain ⟨-, β', hr', rfl⟩ := hf2 γ' hγ'
    rw [e] at hr
    rw [atomReads_unique hr hr']
  -- the injection into the bound
  have hsum : Nat.card {a // R1 a} + Nat.card {b // R2 b} ≤ Nat.card {c : A // Bound c} := by
    have ex : ∀ s : {a // R1 a} ⊕ {b // R2 b}, ∃ c : {c : A // Bound c},
        s.elim (fun a => G1 a.1 c.1) (fun b => G2 b.1 c.1) := by
      rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · obtain ⟨c, h1, h2⟩ := hK.g1 a ha
        exact ⟨⟨c, h2⟩, h1⟩
      · obtain ⟨c, h1, h2⟩ := hK.g3 b hb
        exact ⟨⟨c, h2⟩, h1⟩
    choose g hg using ex
    have hginj : Function.Injective g := by
      rintro (⟨a, ha⟩ | ⟨b, hb⟩) (⟨a', ha'⟩ | ⟨b', hb'⟩) e
      · have h1 := hg (Sum.inl ⟨a, ha⟩)
        have h2 := hg (Sum.inl ⟨a', ha'⟩)
        simp only [Sum.elim_inl] at h1 h2
        rw [e] at h1
        simp [hK.g2 _ _ _ h1 h2]
      · have h1 := hg (Sum.inl ⟨a, ha⟩)
        have h2 := hg (Sum.inr ⟨b', hb'⟩)
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
        rw [e] at h1
        exact (hK.g5 _ _ _ h1 h2).elim
      · have h1 := hg (Sum.inr ⟨b, hb⟩)
        have h2 := hg (Sum.inl ⟨a', ha'⟩)
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
        rw [e] at h1
        exact (hK.g5 _ _ _ h2 h1).elim
      · have h1 := hg (Sum.inr ⟨b, hb⟩)
        have h2 := hg (Sum.inr ⟨b', hb'⟩)
        simp only [Sum.elim_inr] at h1 h2
        rw [e] at h1
        simp [hK.g4 _ _ _ h1 h2]
    have : Finite {c : A // Bound c} := Subtype.finite
    rw [← Nat.card_sum]
    exact Nat.card_le_card_of_injective g hginj
  rw [card_symmDiff]
  have hb := h.bound
  have hcap := card_le_cap (i := i) ρ
  have := min_le_left i.n (cap i)
  have := le_min (le_trans (add_le_add hle1 hle2) hsum) hcap
  omega

/-- The semantic equivalence. -/
theorem sem_iff :
    (WFS A ∧ ∃ (F : A → A → Prop) (R1 R2 : A → Prop) (G1 G2 : A → A → Prop),
      KSem F R1 R2 G1 G2) ↔ IsYes i := by
  constructor
  · rintro ⟨hW, F, R1, R2, G1, G2, hK⟩
    exact isYes_of_ksem hc h hp hW hK
  · exact ksem_of_isYes hc h hp

end Main

end Proof.Mem
