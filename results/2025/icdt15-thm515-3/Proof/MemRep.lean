import Proof.MemMain

/-!
# Representations of CQs relative to a core, and counting

Decoding a representation (`del`, `sl`, `src`, `arg`) into a set of atoms, the
bound on its symmetric difference with `C`, and the encoding of a set of atoms
whose new variables are named by pairs of positions; injections and cardinals.
-/

open Problem

namespace PF

namespace MR

open WPos MP MS MF MK MM

variable {w : List Spec.Tok}

/-! ### Injections and cardinals -/

theorem card_tagged (a b : Pos w → Prop) [DecidablePred a] [DecidablePred b]
    [DecidablePred (tagged a b)] :
    (Finset.univ.filter (tagged a b)).card = (Finset.univ.filter a).card + (Finset.univ.filter b).card := by
  classical
  have h1 : ((Finset.univ.filter a).image fun x => (false, x)).card = (Finset.univ.filter a).card :=
    Finset.card_image_of_injective _ fun x y h => by simpa using h
  have h2 : ((Finset.univ.filter b).image fun x => (true, x)).card = (Finset.univ.filter b).card :=
    Finset.card_image_of_injective _ fun x y h => by simpa using h
  have hd : Disjoint ((Finset.univ.filter a).image fun x => (false, x))
      ((Finset.univ.filter b).image fun x => (true, x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, -, rfl⟩ := h1; obtain ⟨_, -, h⟩ := h2; simp at h
  have : Finset.univ.filter (tagged a b) =
      ((Finset.univ.filter a).image fun x => (false, x)) ∪
      ((Finset.univ.filter b).image fun x => (true, x)) := by
    ext ⟨c, x⟩
    cases c <;> simp [tagged]
  rw [this, Finset.card_union_of_disjoint hd, h1, h2]

theorem injOK_iff (dom cod : Bool × Pos w → Prop) [DecidablePred dom]
    [DecidablePred cod] :
    (∃ I, InjOK dom cod I) ↔ (Finset.univ.filter dom).card < (Finset.univ.filter cod).card := by
  constructor
  · rintro ⟨I, htot, hfun, hinj, y₀, hy₀, hmiss⟩
    classical
    let f : Bool × Pos w → Bool × Pos w := fun x => if h : dom x then (htot x h).choose else x
    have hf : ∀ x, dom x → cod (f x) ∧ I x (f x) := fun x hx => by
      simp only [f, dif_pos hx]; exact (htot x hx).choose_spec
    have hsub : (Finset.univ.filter dom).image f ⊆ (Finset.univ.filter cod).erase y₀ := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hmiss x hx (h ▸ (hf x hx).2), (hf x hx).1⟩
    have hcard : ((Finset.univ.filter dom).image f).card = (Finset.univ.filter dom).card := by
      apply Finset.card_image_of_injOn
      intro x hx x' hx' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hx'
      exact hinj x x' (f x) hx hx' (hf x hx).1 (hf x hx).2 (h ▸ (hf x' hx').2)
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_erase_of_mem (by simpa using hy₀)] at this
    have hpos : 0 < (Finset.univ.filter cod).card := Finset.card_pos.mpr ⟨y₀, by simpa using hy₀⟩
    omega
  · intro h
    classical
    -- an injection into the codomain minus one element
    obtain ⟨y₀, hy₀⟩ : (Finset.univ.filter cod).Nonempty :=
      Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    let D := Finset.univ.filter dom
    let T := (Finset.univ.filter cod).erase y₀
    have hDT : D.card ≤ T.card := by
      simp only [D, T]; rw [Finset.card_erase_of_mem hy₀]; omega
    obtain ⟨g⟩ : Nonempty (D ↪ T) := Function.Embedding.nonempty_of_card_le (by simpa using hDT)
    refine ⟨fun x y => ∃ hx : x ∈ D, (g ⟨x, hx⟩ : Bool × Pos w) = y, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxD : x ∈ D := by simpa [D] using hx
      refine ⟨g ⟨x, hxD⟩, ?_, hxD, rfl⟩
      have := (g ⟨x, hxD⟩).2
      simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2
    · rintro x y y' - - - ⟨hx, rfl⟩ ⟨hx', rfl⟩; rfl
    · rintro x x' y - - - ⟨hx, rfl⟩ ⟨hx', h⟩
      have := g.injective (Subtype.ext h.symm)
      simpa using congrArg Subtype.val this
    · refine ⟨y₀, by simpa using hy₀, fun x _ ⟨hx, h⟩ => ?_⟩
      have := (g ⟨x, hx⟩).2
      simp only [T, Finset.mem_erase] at this
      exact this.1 h

/-! ### Decoding -/

section Decode

variable (rc del sl : Pos w → Prop) (src : Pos w → Pos w → Prop) (arg : Pos w → Pos w → Tm w → Prop)
  (H : List (Tm w))

theorem slotFam_OK (h : RepOK rc del sl src arg) : (⟨sl, src, arg⟩ : Fam w).OK := by
  obtain ⟨-, h1, h2, -, h4, h5⟩ := h
  intro s hs
  refine ⟨h1 s hs, h2 s, fun a j ha hj => ⟨h4 s a j hs ha ((argOf_iff j a).mpr hj), h5 s j⟩⟩

theorem qFams_OK (h : RepOK rc del sl src arg) : ∀ F ∈ qFams rc del sl src arg, F.OK := by
  intro F hF
  simp only [qFams, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact diagFam_OK _
  · exact slotFam_OK rc del sl src arg h

theorem mem_C (α : Atom) : α ∈ (famPQ (CFams rc) H).atoms ↔ ∃ d, rc d ∧ α = atomT w d fun j => (j, j) := by
  classical
  rw [CFams, famPQ_diag_atoms _ _ (Finset.univ.filter rc).toList (fun d => by simp)]
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩, fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩⟩

theorem famPQ_cons_diag_src (A : Pos w → Prop) (rest : List (Fam w)) (H : List (Tm w)) (s : Pos w) :
    (famPQ (diagFam A :: rest) H).src ((0 : Fin (rest.length + 1)), s) = s := by
  classical
  simp only [famPQ]
  split_ifs with h
  · exact h.choose_spec
  · rfl

theorem famPQ_cons_diag_tm (A : Pos w → Prop) (rest : List (Fam w)) (H : List (Tm w)) (s j : Pos w) :
    (famPQ (diagFam A :: rest) H).tm ((0 : Fin (rest.length + 1)), s) j = (j, j) := by
  classical
  simp only [famPQ]
  split_ifs with h
  · exact h.choose_spec
  · rfl

theorem mem_Q (α : Atom) : α ∈ (famPQ (qFams rc del sl src arg) H).atoms ↔
    (∃ d, (rc d ∧ ¬ del d) ∧ α = atomT w d fun j => (j, j)) ∨
    (∃ s, sl s ∧ α = atomT w ((famPQ (qFams rc del sl src arg) H).src ((1 : Fin 2), s))
      ((famPQ (qFams rc del sl src arg) H).tm ((1 : Fin 2), s))) := by
  classical
  have hkept : ∀ d, atomT w ((famPQ (qFams rc del sl src arg) H).src ((0 : Fin 2), d))
      ((famPQ (qFams rc del sl src arg) H).tm ((0 : Fin 2), d)) = atomT w d fun j => (j, j) := by
    intro d
    have e1 := famPQ_cons_diag_src (fun d => rc d ∧ ¬ del d) [⟨sl, src, arg⟩] H d
    have e2 := famPQ_cons_diag_tm (fun d => rc d ∧ ¬ del d) [⟨sl, src, arg⟩] H d
    simp only [qFams] at e1 e2 ⊢
    rw [show (famPQ (diagFam (fun d => rc d ∧ ¬del d) :: [⟨sl, src, arg⟩]) H).tm ((0 : Fin 2), d) =
      fun j => (j, j) from funext e2]
    rw [e1]
  simp only [PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, s⟩, hm, rfl⟩
    fin_cases i
    · exact Or.inl ⟨s, hm, hkept s⟩
    · exact Or.inr ⟨s, hm, rfl⟩
  · rintro (⟨d, hd, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨((0 : Fin 2), d), hd, hkept d⟩
    · exact ⟨((1 : Fin 2), s), hs, rfl⟩

theorem decode_sd_le [DecidablePred del] [DecidablePred sl] :
    (sd (famPQ (CFams rc) H).atoms (famPQ (qFams rc del sl src arg) H).atoms).card ≤
      (Finset.univ.filter del).card + (Finset.univ.filter sl).card := by
  classical
  refine le_trans (card_sd_le _ _ ((Finset.univ.filter del).image fun d => atomT w d fun j => (j, j))
    ((Finset.univ.filter sl).image fun s => atomT w ((famPQ (qFams rc del sl src arg) H).src ((1 : Fin 2), s))
      ((famPQ (qFams rc del sl src arg) H).tm ((1 : Fin 2), s))) ?_ ?_)
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  · intro α hα
    rw [Finset.mem_sdiff, mem_C, mem_Q] at hα
    obtain ⟨⟨d, hd, rfl⟩, hn⟩ := hα
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hdel : del d
    · exact ⟨d, hdel, rfl⟩
    · exact absurd (Or.inl ⟨d, ⟨hd, hdel⟩, rfl⟩) hn
  · intro α hα
    rw [Finset.mem_sdiff, mem_C, mem_Q] at hα
    obtain ⟨hQ, hn⟩ := hα
    rcases hQ with ⟨d, ⟨hd, -⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · exact absurd ⟨d, hd, rfl⟩ hn
    · exact Finset.mem_image_of_mem _ (by simpa using hs)

end Decode

/-! ### Encoding -/

theorem encode (rc : Pos w → Prop) (H : List (Tm w))
    (hinj : ∀ d d', rc d → rc d' → (atomT w d fun j => (j, j)) = (atomT w d' fun j => (j, j)) → d = d')
    (Q : Finset Atom) (ι σ : Atom → Pos w) (τ : Atom → ℕ → Tm w)
    (hι : Set.InjOn ι ↑(Q \ (famPQ (CFams rc) H).atoms))
    (hσ : ∀ α ∈ Q \ (famPQ (CFams rc) H).atoms,
      SymOcc (σ α) ∧ relV w (σ α) = α.rel ∧ (args w (σ α)).length = α.args.length)
    (hτ : ∀ α ∈ Q \ (famPQ (CFams rc) H).atoms, ∀ k (hk : k < α.args.length), name w (τ α k) = α.args[k]) :
    ∃ (del sl : Pos w → Prop) (src : Pos w → Pos w → Prop) (arg : Pos w → Pos w → Tm w → Prop),
      RepOK rc del sl src arg ∧ (famPQ (qFams rc del sl src arg) H).atoms = Q ∧
      ∀ [DecidablePred del] [DecidablePred sl],
        (Finset.univ.filter del).card + (Finset.univ.filter sl).card =
          (sd (famPQ (CFams rc) H).atoms Q).card := by
  classical
  set C := (famPQ (CFams rc) H).atoms with hCdef
  let del : Pos w → Prop := fun d => rc d ∧ (atomT w d fun j => (j, j)) ∉ Q
  let sl : Pos w → Prop := fun s => ∃ α ∈ Q \ C, ι α = s
  let src : Pos w → Pos w → Prop := fun s a => ∃ α ∈ Q \ C, ι α = s ∧ σ α = a
  let arg : Pos w → Pos w → Tm w → Prop := fun s j t =>
    ∃ α ∈ Q \ C, ι α = s ∧ j ∈ args w (σ α) ∧ t = τ α (numIdx w j - 1)
  have hrep : RepOK rc del sl src arg := by
    refine ⟨fun d hd => hd.1, fun s ⟨α, hα, hs⟩ => ⟨σ α, α, hα, hs, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro s a a' ⟨α, hα, rfl, rfl⟩ ⟨α', hα', he, rfl⟩
      rw [hι hα' hα he]
    · rintro s a ⟨α, hα, rfl, rfl⟩
      exact ⟨⟨α, hα, rfl⟩, (hσ α hα).1⟩
    · rintro s a j - ⟨α, hα, rfl, rfl⟩ hj
      exact ⟨_, α, hα, rfl, (argOf_iff j _).mp hj, rfl⟩
    · rintro s j t t' ⟨α, hα, rfl, -, rfl⟩ ⟨α', hα', he, -, rfl⟩
      rw [hι hα' hα he]
  have hOK := qFams_OK rc del sl src arg hrep
  refine ⟨del, sl, src, arg, hrep, ?_, ?_⟩
  · -- the decoded atoms
    ext β
    rw [mem_Q]
    constructor
    · rintro (⟨d, ⟨hd, hnd⟩, rfl⟩ | ⟨s, ⟨α, hα, rfl⟩, rfl⟩)
      · by_contra hc; exact hnd ⟨hd, hc⟩
      · -- the atom of the slot `ι α` is `α`
        have hsrc : (famPQ (qFams rc del sl src arg) H).src ((1 : Fin 2), ι α) = σ α :=
          (famPQ_src_iff (qFams rc del sl src arg) hOK H (1 : Fin 2) (ι α) (σ α) ⟨α, hα, rfl⟩).mp
            ⟨α, hα, rfl, rfl⟩
        have htm : ∀ j ∈ args w (σ α), (famPQ (qFams rc del sl src arg) H).tm ((1 : Fin 2), ι α) j =
            τ α (numIdx w j - 1) := fun j hj =>
          (famPQ_tm_iff (qFams rc del sl src arg) hOK H (1 : Fin 2) (ι α) (σ α) j _ ⟨α, hα, rfl⟩
            ⟨α, hα, rfl, rfl⟩ hj).mp ⟨α, hα, rfl, hj, rfl⟩
        have : atomT w ((famPQ (qFams rc del sl src arg) H).src ((1 : Fin 2), ι α))
            ((famPQ (qFams rc del sl src arg) H).tm ((1 : Fin 2), ι α)) = α := by
          rw [hsrc]
          obtain ⟨-, hrel, hlen⟩ := hσ α hα
          apply Atom.ext' hrel
          refine list_eq_of_getElem (by simpa [atomT] using hlen) fun k a a' ha ha' => ?_
          simp only [atomT, List.getElem?_map] at ha
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp ha
          obtain ⟨hjm, hjk⟩ := (args_getElem w _ k j).mp hj
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp ha'
          rw [htm j hjm, hjk, Nat.add_sub_cancel, hτ α hα k hk]
        rw [this]; exact (Finset.mem_sdiff.mp hα).1
    · intro hβ
      by_cases hC : β ∈ C
      · obtain ⟨d, hd, rfl⟩ := (mem_C rc H β).mp hC
        exact Or.inl ⟨d, ⟨hd, fun h => h.2 hβ⟩, rfl⟩
      · have hα : β ∈ Q \ C := Finset.mem_sdiff.mpr ⟨hβ, hC⟩
        refine Or.inr ⟨ι β, ⟨β, hα, rfl⟩, ?_⟩
        have hsrc : (famPQ (qFams rc del sl src arg) H).src ((1 : Fin 2), ι β) = σ β :=
          (famPQ_src_iff (qFams rc del sl src arg) hOK H (1 : Fin 2) (ι β) (σ β) ⟨β, hα, rfl⟩).mp
            ⟨β, hα, rfl, rfl⟩
        have htm : ∀ j ∈ args w (σ β), (famPQ (qFams rc del sl src arg) H).tm ((1 : Fin 2), ι β) j =
            τ β (numIdx w j - 1) := fun j hj =>
          (famPQ_tm_iff (qFams rc del sl src arg) hOK H (1 : Fin 2) (ι β) (σ β) j _ ⟨β, hα, rfl⟩
            ⟨β, hα, rfl, rfl⟩ hj).mp ⟨β, hα, rfl, hj, rfl⟩
        rw [hsrc]
        obtain ⟨-, hrel, hlen⟩ := hσ β hα
        symm
        apply Atom.ext' hrel
        refine list_eq_of_getElem (by simpa [atomT] using hlen) fun k a a' ha ha' => ?_
        simp only [atomT, List.getElem?_map] at ha
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨hjm, hjk⟩ := (args_getElem w _ k j).mp hj
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp ha'
        rw [htm j hjm, hjk, Nat.add_sub_cancel, hτ β hα k hk]
  · intro _ _
    have h1 : (Finset.univ.filter del).card = (C \ Q).card := by
      rw [← Finset.card_image_of_injOn (f := fun d => atomT w d fun j => (j, j))]
      · congr 1
        ext β
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          del]
        constructor
        · rintro ⟨d, ⟨hd, hn⟩, rfl⟩; exact ⟨(mem_C rc H _).mpr ⟨d, hd, rfl⟩, hn⟩
        · rintro ⟨hC, hn⟩
          obtain ⟨d, hd, rfl⟩ := (mem_C rc H β).mp hC
          exact ⟨d, ⟨hd, hn⟩, rfl⟩
      · intro d hd d' hd' he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, del] at hd hd'
        exact hinj d d' hd.1 hd'.1 he
    have h2 : (Finset.univ.filter sl).card = (Q \ C).card := by
      rw [← Finset.card_image_of_injOn hι]
      congr 1
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, sl]
    rw [h1, h2, sd, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro β h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

/-! ### Permutations -/

theorem homTo_perm_left (π : Equiv.Perm ℕ) (I : Finset Atom) (a : List ℕ) (e' : Ex)
    (hfix : a.map π = a) : HomTo (I.image (Atom.rename π), a) e' ↔ HomTo (I, a) e' := by
  constructor
  · rintro ⟨g, hg1, hg2⟩
    refine ⟨g ∘ π, ?_, fun α hα => ?_⟩
    · simp only at hg1 ⊢; rw [← List.map_map, hfix, hg1]
    · rw [← Atom.rename_rename]; exact hg2 _ (Finset.mem_image_of_mem _ hα)
  · rintro ⟨g, hg1, hg2⟩
    refine ⟨g ∘ π.symm, ?_, fun α hα => ?_⟩
    · have : a.map π.symm = a := by conv_lhs => rw [← hfix]
                                    rw [List.map_map]; simp
      simp only at hg1 ⊢; rw [← List.map_map, this, hg1]
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
      rw [Atom.rename_rename]
      have : (g ∘ π.symm) ∘ π = g := by funext v; simp
      rw [this]; exact hg2 β hβ

theorem homTo_perm_right (π : Equiv.Perm ℕ) (e : Ex) (I : Finset Atom) (a : List ℕ)
    (hfix : a.map π = a) : HomTo e (I.image (Atom.rename π), a) ↔ HomTo e (I, a) := by
  constructor
  · rintro ⟨g, hg1, hg2⟩
    refine ⟨π.symm ∘ g, ?_, fun α hα => ?_⟩
    · have : a.map π.symm = a := by conv_lhs => rw [← hfix]
                                    rw [List.map_map]; simp
      simp only at hg1 ⊢; rw [← List.map_map, hg1, this]
    · obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp (hg2 α hα)
      rw [← Atom.rename_rename, ← he, Atom.rename_rename]
      have : ⇑π.symm ∘ ⇑π = id := by funext v; simp
      rw [this, Atom.rename_id']; exact hβ
  · rintro ⟨g, hg1, hg2⟩
    refine ⟨π ∘ g, ?_, fun α hα => ?_⟩
    · simp only at hg1 ⊢; rw [← List.map_map, hg1, hfix]
    · rw [← Atom.rename_rename]; exact Finset.mem_image_of_mem _ (hg2 α hα)

theorem isCoreEx_perm_iff (π : Equiv.Perm ℕ) (I : Finset Atom) (a : List ℕ) (hfix : a.map π = a) :
    IsCoreEx (I.image (Atom.rename π), a) ↔ IsCoreEx (I, a) := by
  constructor
  · intro h
    have := h.perm π.symm
    have e1 : (I.image (Atom.rename π)).image (Atom.rename π.symm) = I := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := I)]
      apply Finset.image_congr; intro α _
      simp [Function.comp, Atom.rename_rename]
    have e2 : a.map π.symm = a := by conv_lhs => rw [← hfix]
                                     rw [List.map_map]; simp
    rwa [e1, e2] at this
  · intro h
    have := h.perm π; rwa [hfix] at this

theorem args_nodup (d : Pos w) : (args w d).Nodup := by
  unfold args kids
  exact ((List.nodup_finRange _).filter _).tail

theorem isD_of_mem_args {d j : Pos w} (h : j ∈ args w d) : IsD w 1 j :=
  ((argOf_iff j d).mpr h).1.1

theorem name_ge_big {t : Tm w} (h : t.1 ≠ t.2) : big w ≤ name w t := by
  simp [name, h]

/-- **Renaming the new variables** to names of pairs of positions. -/
theorem rename_exists (C Q : Finset Atom) (hC : ∀ α ∈ C, ∀ v ∈ α.args, ∃ p, val w p = v)
    (ι σ : Atom → Pos w) (hι : Set.InjOn ι ↑(Q \ C)) (hιD : ∀ α ∈ Q \ C, IsD w 2 (ι α))
    (hσ : ∀ α ∈ Q \ C, (args w (σ α)).length = α.args.length) :
    ∃ π : Equiv.Perm ℕ, (∀ p, π (val w p) = val w p) ∧
      ∀ α ∈ Q \ C, ∀ v ∈ α.args, ∃ t, name w t = π v := by
  classical
  let R : Set ℕ := Set.range (val w)
  -- an occurrence of each value outside `R`
  have hocc : ∀ v ∈ adom Q, v ∉ R → ∃ α ∈ Q \ C, ∃ k, ∃ hk : k < α.args.length, α.args[k] = v := by
    intro v hv hvR
    obtain ⟨α, hα, hvα⟩ := mem_adom.mp hv
    have hαC : α ∉ C := fun h => hvR (hC α h v hvα)
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem hvα
    exact ⟨α, Finset.mem_sdiff.mpr ⟨hα, hαC⟩, k, hk, he⟩
  let occ : ℕ → Atom × ℕ := fun v =>
    if h : v ∈ adom Q ∧ v ∉ R then ((hocc v h.1 h.2).choose, (hocc v h.1 h.2).choose_spec.2.choose)
    else (⟨0, []⟩, 0)
  have hoccS : ∀ v (h : v ∈ adom Q ∧ v ∉ R), (occ v).1 ∈ Q \ C ∧ ∃ hk : (occ v).2 < (occ v).1.args.length,
      (occ v).1.args[(occ v).2] = v := by
    intro v h
    simp only [occ, dif_pos h]
    exact ⟨(hocc v h.1 h.2).choose_spec.1, (hocc v h.1 h.2).choose_spec.2.choose_spec⟩
  let jOf : ℕ → Pos w := fun v => ((args w (σ (occ v).1))[(occ v).2]?).getD (ι (occ v).1)
  let f : ℕ → ℕ := fun v => name w (ι (occ v).1, jOf v)
  have hjOf : ∀ v (h : v ∈ adom Q ∧ v ∉ R), jOf v ∈ args w (σ (occ v).1) ∧
      numIdx w (jOf v) = (occ v).2 + 1 := by
    intro v h
    obtain ⟨hα, hk, -⟩ := hoccS v h
    have hk' : (occ v).2 < (args w (σ (occ v).1)).length := by rw [hσ _ hα]; exact hk
    have := (args_getElem w _ (occ v).2 _).mp (List.getElem?_eq_getElem hk')
    simp only [jOf, List.getElem?_eq_getElem hk', Option.getD_some]
    exact this
  have hne : ∀ v (h : v ∈ adom Q ∧ v ∉ R), ι (occ v).1 ≠ jOf v := by
    intro v h he
    have h1 := hιD _ (hoccS v h).1
    have h2 := isD_of_mem_args (hjOf v h).1
    rw [he] at h1
    unfold IsD at h1 h2; rw [h1] at h2; simp [delim] at h2
  let g : ℕ → ℕ := fun v => if v ∈ R then v else f v
  let S : Finset ℕ := adom Q ∪ Finset.univ.image (val w)
  have hginj : Set.InjOn g ↑S := by
    intro v hv v' hv' he
    have hv : v ∈ adom Q ∨ ∃ p, val w p = v := by simpa [S] using hv
    have hv' : v' ∈ adom Q ∨ ∃ p, val w p = v' := by simpa [S] using hv'
    have hR : ∀ v, v ∈ adom Q ∨ (∃ p, val w p = v) → v ∉ R → v ∈ adom Q := by
      intro v hv hvR; rcases hv with hv | hv
      · exact hv
      · exact absurd hv hvR
    by_cases h1 : v ∈ R <;> by_cases h2 : v' ∈ R
    · simpa [g, h1, h2] using he
    · exfalso
      simp only [g, h1, h2, if_true, if_false] at he
      obtain ⟨p, rfl⟩ := h1
      have := name_ge_big (w := w) (t := (ι (occ v').1, jOf v')) (hne v' ⟨hR v' hv' h2, h2⟩)
      have := val_lt_big w p
      simp only [f] at he; omega
    · exfalso
      simp only [g, h1, h2, if_true, if_false] at he
      obtain ⟨p, rfl⟩ := h2
      have := name_ge_big (w := w) (t := (ι (occ v).1, jOf v)) (hne v ⟨hR v hv h1, h1⟩)
      have := val_lt_big w p
      simp only [f] at he; omega
    · simp only [g, h1, h2, if_false, f] at he
      have hv1 : v ∈ adom Q ∧ v ∉ R := ⟨hR v hv h1, h1⟩
      have hv2 : v' ∈ adom Q ∧ v' ∉ R := ⟨hR v' hv' h2, h2⟩
      rw [name_eq_iff] at he
      rcases he with ⟨h, -⟩ | ⟨-, -, he⟩
      · exact absurd h (hne v hv1)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨hι', hj⟩ := he
        have hα := hι (hoccS v hv1).1 (hoccS v' hv2).1 hι'
        have hk : (occ v).2 = (occ v').2 := by
          have e1 := (hjOf v hv1).2
          have e2 := (hjOf v' hv2).2
          rw [hj] at e1; omega
        obtain ⟨hk1, hv1e⟩ := (hoccS v hv1).2
        obtain ⟨hk2, hv2e⟩ := (hoccS v' hv2).2
        rw [← hv1e, ← hv2e]
        congr 1 <;> simp [hα, hk]
  obtain ⟨π, hπ⟩ := exists_perm_extend S g hginj
  refine ⟨π, fun p => ?_, fun α hα v hv => ?_⟩
  · rw [hπ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))]
    simp [g, R]
  · have hvS : v ∈ S := Finset.mem_union_left _ (mem_adom.mpr ⟨α, (Finset.mem_sdiff.mp hα).1, hv⟩)
    rw [hπ v hvS]
    by_cases hvR : v ∈ R
    · obtain ⟨p, rfl⟩ := hvR
      exact ⟨(p, p), by simp [g, R, name_diag]⟩
    · exact ⟨(ι (occ v).1, jOf v), by simp only [g, if_neg hvR, f]⟩

end MR

end PF
