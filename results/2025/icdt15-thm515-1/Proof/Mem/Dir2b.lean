import Proof.Mem.Dir2a

/-!
# From `AbsYes` to the certificate
-/

set_option linter.unusedSectionVars false

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A] [Finite A] (hwf : WFCore A) (hnb : ∀ a : A, ¬ EFBad a)
include hwf hnb

theorem absYes'_of_data {q0 : A} {t0 : List A} {C₁ : Finset (GAtom A)}
    {Q : Finset (GAtom (A ⊕ ℕ))} (h : AbsData q0 t0 C₁ Q)
    (hfresh : (∃ x y : A, x ≠ y) ∨ ∀ f ∈ Q, ∀ n : ℕ, Sum.inr n ∉ f.2) : AbsYes' A := by
  classical
  obtain ⟨hq0e, hq0q, ht0, hC₁sub, hhomC, hcoreC, hcoreQ, hsafe, harity, hcard, hpos, hneg⟩ := h
  have hq0 : EFEx q0 ∧ EFQuery q0 := ⟨hq0e, hq0q⟩
  have : Nonempty A := ⟨q0⟩
  have : Fintype A := Fintype.ofFinite A
  -- representatives of `C₁`
  have hrep_ex : ∀ f : GAtom A, ∃ a : A, f ∈ C₁ → EFFactOf a q0 ∧
      Presents (symOf a) (fun m w => EFArg a m w) f := by
    intro f
    by_cases hf : f ∈ C₁
    · have := hC₁sub hf
      rw [← atoms_sysEx hwf hnb hq0e] at this
      obtain ⟨a, ha, hp⟩ := this
      exact ⟨a, fun _ => ⟨ha, hp⟩⟩
    · exact ⟨q0, fun h => absurd h hf⟩
  choose rep hrep using hrep_ex
  let C1 : A → Prop := fun a => ∃ f ∈ C₁, a = rep f
  have hC1atoms : (sysC1 C1).atoms = ↑C₁ := by
    ext f
    constructor
    · rintro ⟨a, ⟨f₀, hf₀, rfl⟩, hp⟩
      rw [presents_unique hp (hrep f₀ hf₀).2]; exact hf₀
    · intro hf; exact ⟨rep f, ⟨f, hf, rfl⟩, (hrep f hf).2⟩
  -- templates of the atoms of `Q`
  have htpl_ex : ∀ f : GAtom (A ⊕ ℕ), ∃ p : A × A × GAtom A, f ∈ Q → EFEx p.1 ∧
      EFFactOf p.2.1 p.1 ∧ Presents (symOf p.2.1) (fun m w => EFArg p.2.1 m w) p.2.2 ∧
      p.2.2.1 = f.1 ∧ p.2.2.2.length = f.2.length := by
    intro f
    by_cases hf : f ∈ Q
    · obtain ⟨e, g, he, hg, h1, h2⟩ := harity f hf
      rw [← atoms_sysEx hwf hnb he] at hg
      obtain ⟨a, ha, hp⟩ := hg
      exact ⟨(e, a, g), fun _ => ⟨he, ha, hp, h1, h2⟩⟩
    · exact ⟨(q0, q0, (0, [])), fun h => absurd h hf⟩
  choose tpl htpl using htpl_ex
  let sOf : GAtom (A ⊕ ℕ) → A := fun f => symOf (tpl f).2.1
  have hsOf : ∀ f ∈ Q, EFSym (tpl f).2.1 (sOf f) := by
    intro f hf
    obtain ⟨he, ha, -⟩ := htpl f hf
    exact symOf_spec (exists_sym' hwf ha he)
  have hpos_ex : ∀ (f : GAtom (A ⊕ ℕ)) (i : ℕ), ∃ m : A, f ∈ Q → i < f.2.length →
      rk m = i ∧ PosOf (sOf f) m := by
    intro f i
    by_cases hf : f ∈ Q
    · by_cases hi : i < f.2.length
      · obtain ⟨he, ha, hp, h1, h2⟩ := htpl f hf
        have hi' : i < (tpl f).2.2.2.length := h2 ▸ hi
        obtain ⟨m, hm, harg⟩ := (hp.2 i _).1 (List.getElem?_eq_getElem hi')
        exact ⟨m, fun _ _ => ⟨hm, (tpl f).2.1, _, hsOf f hf, harg⟩⟩
      · exact ⟨q0, fun _ h => absurd h hi⟩
    · exact ⟨q0, fun h => absurd h hf⟩
  choose posE hposE using hpos_ex
  -- positions of the template
  have hposlen : ∀ f ∈ Q, ∀ m, PosOf (sOf f) m → rk m < f.2.length := by
    intro f hf m hm
    obtain ⟨-, -, hp, -, h2⟩ := htpl f hf
    obtain ⟨w, hw⟩ := (posOf_iff hwf (hsOf f hf) m).2 hm
    have := (hp.2 _ w).2 ⟨m, rfl, hw⟩
    rw [← h2]; exact (List.getElem?_eq_some_iff.1 this).1
  -- the new atoms and the atoms of `C₁` outside `Q`
  let QN := Q.filter fun f => f ∉ C₁.image (gmap Sum.inl)
  let QC := C₁.filter fun f => gmap Sum.inl f ∉ Q
  have hcard' : QN.card + QC.card ≤ boundB A := by
    refine le_trans (le_of_eq ?_) hcard
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 : C₁.image (gmap Sum.inl) \ Q = QC.image (gmap Sum.inl) := by
      ext f; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, QC]
      constructor
      · rintro ⟨⟨g, hg, rfl⟩, hn⟩; exact ⟨g, ⟨hg, hn⟩, rfl⟩
      · rintro ⟨g, ⟨hg, hn⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hn⟩
    have h2 : Q \ C₁.image (gmap Sum.inl) = QN := by
      ext f; simp [QN, Finset.mem_sdiff]
    have hinjg : Function.Injective (gmap (Sum.inl : A → A ⊕ ℕ)) := fun f g h =>
      gmap_injOn Sum.inl_injective.injOn (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) h
    rw [h1, h2, Finset.card_image_of_injective _ hinjg, add_comm]
  have hle : Fintype.card ({f // f ∈ QN} ⊕ {f // f ∈ QC}) ≤ Fintype.card {b : A // EFBnd b} := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact hcard'
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  let hostF : GAtom (A ⊕ ℕ) → A := fun f => if hf : f ∈ QN then (emb (Sum.inl ⟨f, hf⟩)).1 else q0
  let slotC : GAtom A → A := fun f => if hf : f ∈ QC then (emb (Sum.inr ⟨f, hf⟩)).1 else q0
  have hhostF : ∀ f (hf : f ∈ QN), hostF f = (emb (Sum.inl ⟨f, hf⟩)).1 := fun f hf => by
    simp only [hostF, dite_eq_left hf]
  have hslotC : ∀ f (hf : f ∈ QC), slotC f = (emb (Sum.inr ⟨f, hf⟩)).1 := fun f hf => by
    simp only [slotC, dite_eq_left hf]
  have hhost_inj : ∀ f ∈ QN, ∀ f' ∈ QN, hostF f = hostF f' → f = f' := by
    intro f hf f' hf' he
    rw [hhostF f hf, hhostF f' hf'] at he
    have := emb.injective (Subtype.ext he)
    simpa using this
  have hslot_inj : ∀ f ∈ QC, ∀ f' ∈ QC, slotC f = slotC f' → f = f' := by
    intro f hf f' hf' he
    rw [hslotC f hf, hslotC f' hf'] at he
    have := emb.injective (Subtype.ext he)
    simpa using this
  have hhost_slot : ∀ f ∈ QN, ∀ f' ∈ QC, hostF f ≠ slotC f' := by
    intro f hf f' hf' he
    rw [hhostF f hf, hslotC f' hf'] at he
    exact absurd (emb.injective (Subtype.ext he)) (by simp)
  have hhost_bnd : ∀ f ∈ QN, EFBnd (hostF f) := fun f hf => by
    rw [hhostF f hf]; exact (emb _).2
  have hslot_bnd : ∀ f ∈ QC, EFBnd (slotC f) := fun f hf => by
    rw [hslotC f hf]; exact (emb _).2
  -- the atoms of `C₁` carry no fresh variables
  have hinlC : ∀ f ∈ C₁.image (gmap (Sum.inl : A → A ⊕ ℕ)), ∀ n : ℕ, Sum.inr n ∉ f.2 := by
    intro f hf n hn
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf
    simp at hn
  -- slots of the fresh variables
  have hslot_ex : ∀ n : ℕ, ∃ p : GAtom (A ⊕ ℕ) × ℕ, (∃ f ∈ Q, Sum.inr n ∈ f.2) →
      p.1 ∈ QN ∧ p.1.2[p.2]? = some (Sum.inr n) := by
    intro n
    by_cases hx : ∃ f ∈ Q, Sum.inr n ∈ f.2
    · obtain ⟨f, hf, hn⟩ := hx
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hn
      refine ⟨(f, i), fun _ => ⟨Finset.mem_filter.2 ⟨hf, fun h => hinlC f h n hn⟩, ?_⟩⟩
      rw [List.getElem?_eq_getElem hi, he]
    · exact ⟨((0, []), 0), fun h => absurd h hx⟩
  choose slot hslot using hslot_ex
  let o : A → A := fun b => if hx : ∃ y, y ≠ b then Classical.choose hx else b
  have ho : (∃ x y : A, x ≠ y) → ∀ b, o b ≠ b := by
    rintro ⟨x, y, hxy⟩ b
    have hx : ∃ y, y ≠ b := by
      by_cases hb : x = b
      · exact ⟨y, fun h => hxy (hb.trans h.symm)⟩
      · exact ⟨x, hb⟩
    simp only [o, dite_eq_left hx]
    exact Classical.choose_spec hx
  let nameF : ℕ → T3 A := fun n =>
    (hostF (slot n).1, posE (slot n).1 (slot n).2,
      if hostF (slot n).1 = posE (slot n).1 (slot n).2 then o (hostF (slot n).1)
      else hostF (slot n).1)
  let ν : A ⊕ ℕ → T3 A := Sum.elim diag nameF
  let ρ : A ⊕ ℕ → A ⊕ ℕ := fun v => tau (ν v)
  have hρinl : ∀ w, ρ (Sum.inl w) = Sum.inl w := fun w => tau_diag w
  have hslotQ : ∀ n, (∃ f ∈ Q, Sum.inr n ∈ f.2) → (slot n).1 ∈ Q ∧
      (slot n).2 < (slot n).1.2.length := by
    intro n hn
    obtain ⟨h1, h2⟩ := hslot n hn
    exact ⟨(Finset.mem_filter.1 h1).1, (List.getElem?_eq_some_iff.1 h2).1⟩
  have hνinj : Set.InjOn ν (gvals (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl)) := by
    have hinr : ∀ n, Sum.inr n ∈ gvals (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl) →
        ∃ f ∈ Q, Sum.inr n ∈ f.2 := by
      rintro n (⟨f, hf, hn⟩ | hn)
      · exact ⟨f, hf, hn⟩
      · simp at hn
    have hnt : ∀ n, Sum.inr n ∈ gvals (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl) →
        ∃ x y : A, x ≠ y := by
      intro n hn
      rcases hfresh with h | h
      · exact h
      · obtain ⟨f, hf, hn'⟩ := hinr n hn; exact absurd hn' (h f hf n)
    have hnd : ∀ n, Sum.inr n ∈ gvals (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl) →
        ∀ w, nameF n ≠ diag w := by
      intro n hn w he
      simp only [nameF, diag, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      rw [if_pos (h1.trans h2.symm), h1] at h3
      exact ho (hnt n hn) w h3
    rintro (w | n) hv (w' | n') hv' he
    · exact congrArg Sum.inl (congrArg Prod.fst he)
    · exact absurd he.symm (hnd n' hv' w)
    · exact absurd he (hnd n hv w')
    · obtain ⟨hq1, hl1⟩ := hslotQ n (hinr n hv)
      obtain ⟨hq2, hl2⟩ := hslotQ n' (hinr n' hv')
      have hb : hostF (slot n).1 = hostF (slot n').1 := congrArg Prod.fst he
      have hm : posE (slot n).1 (slot n).2 = posE (slot n').1 (slot n').2 :=
        congrArg (fun t : T3 A => t.2.1) he
      have hf := hhost_inj _ (hslot n (hinr n hv)).1 _ (hslot n' (hinr n' hv')).1 hb
      have hi : (slot n).2 = (slot n').2 := by
        have e1 := (hposE _ _ hq1 hl1).1
        have e2 := (hposE _ _ hq2 hl2).1
        rw [← e1, ← e2, hm]
      have h1 := (hslot n (hinr n hv)).2
      have h2 := (hslot n' (hinr n' hv')).2
      rw [hf, hi, h2] at h1
      simp only [Option.some.injEq, Sum.inr.injEq] at h1
      exact congrArg Sum.inr h1.symm
  have hρinj : Set.InjOn ρ (gvals (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl)) :=
    fun v hv v' hv' he => hνinj hv hv' (tau_inj he)
  have hρt0 : (t0.map Sum.inl).map ρ = t0.map Sum.inl := by
    rw [List.map_map]; exact List.map_congr_left (fun w _ => hρinl w)
  -- the certificate
  let D : QData A :=
    { M := fun a => ∃ f ∈ C₁, a = rep f ∧ gmap Sum.inl f ∈ Q
      New := fun b => ∃ f ∈ QN, b = hostF f
      NSym := fun b s => ∃ f ∈ QN, b = hostF f ∧ s = sOf f
      NAr := fun b m t => ∃ f ∈ QN, b = hostF f ∧ ∃ v, f.2[rk m]? = some v ∧ PosOf (sOf f) m ∧
        t = ν v }
  let I1 : A → A → Prop := fun a b => ∃ f ∈ QC, a = rep f ∧ b = slotC f
  have hQN : ∀ f ∈ QN, f ∈ Q := fun f hf => (Finset.mem_filter.1 hf).1
  have hNAr : ∀ f ∈ QN, ∀ m t, D.NAr (hostF f) m t ↔
      ∃ v, f.2[rk m]? = some v ∧ PosOf (sOf f) m ∧ t = ν v := by
    intro f hf m t
    constructor
    · rintro ⟨f', hf', he, hr⟩
      rw [hhost_inj f hf f' hf' he]; exact hr
    · intro hr; exact ⟨f, hf, rfl, hr⟩
  have hNSym : ∀ f ∈ QN, ∀ s, D.NSym (hostF f) s ↔ s = sOf f := by
    intro f hf s
    constructor
    · rintro ⟨f', hf', he, rfl⟩; rw [hhost_inj f hf f' hf' he]
    · rintro rfl; exact ⟨f, hf, rfl, rfl⟩
  have hS : D.Struct C1 := by
    refine ⟨fun a ⟨f, hf, ha⟩ => ha ▸ (qf_iff hwf hnb hq0 ht0).2 (hrep f hf).1,
      fun a ⟨f, hf, ha, _⟩ => ⟨f, hf, ha⟩, fun b ⟨f, hf, hb⟩ => hb ▸ hhost_bnd f hf, ?_, ?_, ?_⟩
    · rintro b ⟨f, hf, rfl⟩
      obtain ⟨he, ha, hp, -, -⟩ := htpl f (hQN f hf)
      refine ⟨sOf f, (hNSym f hf _).2 rfl, (tpl f).1, (tpl f).2.1, he, ha, hsOf f (hQN f hf),
        fun m => ?_⟩
      rw [posOf_iff hwf (hsOf f (hQN f hf))]
      constructor
      · rintro ⟨t, ht⟩; obtain ⟨v, -, hm, -⟩ := (hNAr f hf m t).1 ht; exact hm
      · intro hm
        have hlt := hposlen f (hQN f hf) m hm
        exact ⟨_, (hNAr f hf m _).2 ⟨_, List.getElem?_eq_getElem hlt, hm, rfl⟩⟩
    · rintro b s s' ⟨f, hf, rfl, rfl⟩ hs'
      exact ((hNSym f hf s').1 hs').symm
    · rintro b m t t' ⟨f, hf, rfl, hr⟩ ht'
      obtain ⟨v, hv, -, rfl⟩ := hr
      obtain ⟨v', hv', -, rfl⟩ := (hNAr f hf m t').1 ht'
      rw [hv] at hv'; cases hv'; rfl
  -- the atoms of `Q` in the certificate
  have hpresN : ∀ f ∈ QN, Presents (symN D (hostF f)) (relN D (hostF f)) (gmap ρ f) := by
    intro f hf
    have hsym : symN D (hostF f) = sOf f :=
      (hNSym f hf _).1 (symN_spec ⟨sOf f, (hNSym f hf _).2 rfl⟩)
    obtain ⟨-, -, hp, h1, -⟩ := htpl f (hQN f hf)
    refine ⟨by rw [hsym]; simp only [gmap_fst]; rw [← h1, hp.1], fun i v' => ?_⟩
    simp only [gmap_snd, List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hi : i < f.2.length := (List.getElem?_eq_some_iff.1 hv).1
      obtain ⟨hm1, hm2⟩ := hposE f i (hQN f hf) hi
      exact ⟨posE f i, hm1, ν v, (hNAr f hf _ _).2 ⟨v, by rw [hm1]; exact hv, hm2, rfl⟩, rfl⟩
    · rintro ⟨m, rfl, t, ht, rfl⟩
      obtain ⟨v, hv, -, rfl⟩ := (hNAr f hf m t).1 ht
      exact ⟨v, hv, rfl⟩
  have hatomsQ : (sysQ D).atoms = gmap ρ '' (↑Q : Set (GAtom (A ⊕ ℕ))) := by
    ext f
    constructor
    · rintro ⟨a | b, hx, hp⟩
      · obtain ⟨f₀, hf₀, rfl, hQ⟩ := hx
        have := presents_unique hp (presents_map Sum.inl (hrep f₀ hf₀).2)
        subst this
        refine ⟨gmap Sum.inl f₀, hQ, ?_⟩
        rw [gmap_gmap]; exact congrArg (gmap · f₀) (funext hρinl)
      · obtain ⟨f₀, hf₀, rfl⟩ := hx
        exact ⟨f₀, hQN f₀ hf₀, presents_unique (hpresN f₀ hf₀) hp⟩
    · rintro ⟨f, hf, rfl⟩
      by_cases hfC : f ∈ C₁.image (gmap Sum.inl)
      · obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.1 hfC
        refine ⟨Sum.inl (rep f₀), ⟨f₀, hf₀, rfl, hf⟩, ?_⟩
        rw [gmap_gmap, show (ρ ∘ Sum.inl) = Sum.inl from funext hρinl]
        exact presents_map Sum.inl (hrep f₀ hf₀).2
      · have hfN : f ∈ QN := Finset.mem_filter.2 ⟨hf, hfC⟩
        exact ⟨Sum.inr (hostF f), ⟨f, hfN, rfl⟩, hpresN f hfN⟩
  have hsafe' : D.SafeOK := by
    refine (safe_iff hwf hnb hq0 ht0 hS).2 fun v hv => ?_
    rw [hatomsQ, gadom_image]
    exact ⟨Sum.inl v, hsafe v hv, hρinl v⟩
  have hhomQ : ∀ (e : A) (te : List A), GHomTo (gmap ρ '' (↑Q : Set (GAtom (A ⊕ ℕ))))
      (t0.map Sum.inl) (FactsB e) te ↔ GHomTo (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl)
      (FactsB e) te := by
    intro e te
    rw [← ghomTo_rename_left hρinj, hρt0]
  obtain ⟨H, hH⟩ := (homH_iff hwf hnb hq0 ht0 hS.1).2 (by rw [hC1atoms]; exact hhomC)
  have hc : D.CountOK C1 I1 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro a ⟨f, hf, rfl⟩ hM
      have hfC : f ∈ QC := Finset.mem_filter.2 ⟨hf, fun hq => hM ⟨f, hf, rfl, hq⟩⟩
      exact ⟨slotC f, f, hfC, rfl, rfl⟩
    · rintro a b ⟨f, hf, rfl, rfl⟩
      exact ⟨hslot_bnd f hf, fun ⟨f', hf', he⟩ => hhost_slot f' hf' f hf he.symm⟩
    · rintro a a' b ⟨f, hf, rfl, rfl⟩ ⟨f', hf', rfl, he⟩
      rw [hslot_inj f hf f' hf' he]
  have hP_ex : ∀ e : A, ∃ g : T3 A → A → Prop, IsPosB e → D.HomE g e := by
    intro e
    by_cases he : IsPosB e
    · obtain ⟨te, hte⟩ := exists_tup hwf hnb he.1
      have := (hhomQ e te).2 (hpos e te he hte)
      rw [← hatomsQ] at this
      obtain ⟨g, hg⟩ := (homE_iff hwf hnb hq0 ht0 hS hsafe' he.1 hte).2 this
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ _ => True, fun h => absurd h he⟩
  choose P hP using hP_ex
  refine ⟨C1, H, D, I1, P, hS, hH, hsafe', hc, fun e he => hP e he, fun G K KQ => ⟨?_, ?_, ?_⟩⟩
  · intro e he hg
    obtain ⟨te, hte⟩ := exists_tup hwf hnb he.1
    have := (homE_iff hwf hnb hq0 ht0 hS hsafe' he.1 hte).1 ⟨G e, hg⟩
    rw [hatomsQ, hhomQ] at this
    exact hneg e te he hte this
  · exact (coreC1_iff hwf hnb hq0 ht0 hS.1).2 (by rw [hC1atoms]; exact hcoreC) K
  · have hc' : GIsCore (gmap ρ '' (↑Q : Set (GAtom (A ⊕ ℕ)))) ((t0.map Sum.inl).map ρ) :=
      (gisCore_rename hρinj).2 hcoreQ
    rw [hρt0, ← hatomsQ] at hc'
    exact (coreQ_iff hwf hnb hq0 ht0 hS hsafe').2 hc' KQ

/-- **A yes-instance has a certificate.** -/
theorem absYes'_of_absYes (h : AbsYes A) : AbsYes' A := by
  obtain ⟨q0, t0, C₁, Q, hd⟩ := (absYes_iff_data (A := A)).1 h
  by_cases hnt : ∃ x y : A, x ≠ y
  · exact absYes'_of_data hwf hnb hd (Or.inl hnt)
  · have : Subsingleton A := ⟨fun x y => by by_contra hxy; exact hnt ⟨x, y, hxy⟩⟩
    refine absYes'_of_data hwf hnb (absData_subsingleton hwf hnb hd) (Or.inr ?_)
    intro f hf n hn
    classical
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf
    simp at hn

/-- **The certificate characterizes the yes-instances.** -/
theorem absYes_iff_absYes' : AbsYes A ↔ AbsYes' A :=
  ⟨absYes'_of_absYes hwf hnb, absYes_of_absYes' hwf hnb⟩

end EDF.Mem
