import Proof.Sizes

/-!
# Witnesses for yes-instances
-/

namespace Memb

open Problem

/-- The coNP part of the verifier. -/
def CoPart (x : Instance) (W : Wit) : Prop :=
  IsCore W.1.toFinset x.query.answer ∧ IsCore W.2.1.toFinset x.query.answer ∧
    ∀ e ∈ x.neg, ¬ HomTo W.2.1.toFinset x.query.answer e.facts.toFinset e.tuple

def Good (x : Instance) (W : Wit) : Prop := pcheck x W = true ∧ CoPart x W

theorem pcheck_iff {x : Instance} {W : Wit} : pcheck x W = true ↔
    x.WellFormed ∧ (∀ f ∈ W.1, f ∈ x.query.body) ∧
    IsHom x.query.canon x.query.answer W.1.toFinset x.query.answer (look W.2.2.1) ∧
    (CQ.mk x.query.answer W.2.1).WellFormed x.schema ∧ (∀ f ∈ W.2.1, f.1 ∈ x.symbols) ∧
    W.2.2.2.length = x.pos.length ∧
    (∀ p ∈ x.pos.zip W.2.2.2, IsHom W.2.1.toFinset x.query.answer p.1.facts.toFinset p.1.tuple
      (look p.2)) ∧
    (symmDiff W.1.toFinset W.2.1.toFinset).card ≤ x.bound := by
  simp only [pcheck, Bool.and_eq_true, wfB_iff, List.all_eq_true, List.contains_iff_mem,
    isHomB_iff, wfCQB_iff, symsL_iff, beq_iff_eq, decide_eq_true_eq, sdCard_eq, CQ.canon]
  tauto

theorem sound {x : Instance} {W : Wit} (h : Good x W) : IsYes x := by
  obtain ⟨hp, hc1, hc2, hneg⟩ := h
  obtain ⟨hwf, h1, h2, h3, h4, h5, h6, h7⟩ := pcheck_iff.1 hp
  refine ⟨hwf, ⟨x.query.answer, W.2.1⟩, h3, rfl, h4, ⟨fun e he => ?_, hneg⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hmem : (x.pos[i], W.2.2.2[i]'(h5 ▸ hi)) ∈ x.pos.zip W.2.2.2 := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [h5, hi], by simp⟩
    exact ⟨_, h6 _ hmem⟩
  · refine le_trans (Nat.sInf_le ⟨W.1.toFinset, W.2.1.toFinset, 1, ⟨fun f hf => ?_, hc1, ⟨_, h2⟩,
      homTo_of_subset _ fun f hf => ?_⟩, ⟨le_rfl, hc2, homTo_of_subset _ le_rfl,
      homTo_of_subset _ le_rfl⟩, by simp, rfl⟩) ?_
    · exact List.mem_toFinset.2 (h1 f (List.mem_toFinset.1 hf))
    · exact List.mem_toFinset.2 (h1 f (List.mem_toFinset.1 hf))
    · rw [Equiv.Perm.coe_one, mapFacts_id]
      exact h7

/-! ### Completeness -/

theorem map_eq_self_mem {a : List ℕ} {g : ℕ → ℕ} (h : a.map g = a) {v : ℕ} (hv : v ∈ a) :
    g v = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.some.injEq] at this
  exact this

theorem ans_mem_adom_of_isCoreOf {C I : Finset Atom} {a : List ℕ} (hC : IsCoreOf C I a)
    (hsafe : ∀ v ∈ a, ∃ f ∈ I, v ∈ f.2) : ∀ v ∈ a, v ∈ adom C := by
  intro v hv
  obtain ⟨g, hg⟩ := hC.2.2.1
  obtain ⟨f, hf, hvf⟩ := hsafe v hv
  have := hg.1 f hf
  rw [mem_adom]
  refine ⟨_, this, ?_⟩
  rw [← map_eq_self_mem hg.2 hv]
  exact List.mem_map_of_mem hvf

theorem mapFacts_eq_self {σ : ℕ → ℕ} {C : Finset Atom} (h : ∀ v ∈ adom C, σ v = v) :
    mapFacts σ C = C := by
  rw [mapFacts_congr (h := id) h, mapFacts_id]

theorem sym_atom {x : Instance} {R : ℕ} (hR : R ∈ x.symbols) :
    ∃ g, (g ∈ x.query.body ∨ ∃ e ∈ x.pos ++ x.neg, g ∈ e.facts) ∧ g.1 = R := by
  rcases hR with ⟨g, hg, rfl⟩ | ⟨e, he, g, hg, rfl⟩
  · exact ⟨g, .inl hg, rfl⟩
  · exact ⟨g, .inr ⟨e, he, hg⟩, rfl⟩

theorem sym_size_le {x : Instance} {R : ℕ} (hR : R ∈ x.symbols) :
    R.size ≤ (Spec.enc x).length := by
  obtain ⟨g, hg, rfl⟩ := sym_atom hR
  exact (size_sym_le g).trans (atom_le x hg)

theorem arity_le_N {x : Instance} (hwf : x.WellFormed) {f : Atom} (hf : f.1 ∈ x.symbols)
    (ho : AtomOver x.schema f) : f.2.length ≤ (Spec.enc x).length := by
  obtain ⟨g, hg, hgf⟩ := sym_atom hf
  have hgo : AtomOver x.schema g := by
    rcases hg with hg | ⟨e, he, hg⟩
    · exact hwf.1.1 g hg
    · exact (hwf.2 e he).1 g hg
  obtain ⟨h1, h2⟩ := ho
  obtain ⟨g1, g2⟩ := hgo
  have : f.2.length = g.2.length := by
    rw [h2, g2]; congr 1; exact hgf.symm
  rw [this]
  exact (arity_le g).trans (atom_le x hg)

theorem mem_zip_map_self {α β : Type} {l : List α} {g : α → β} {p : α × β}
    (hp : p ∈ l.zip (l.map g)) : p.1 ∈ l ∧ p.2 = g p.1 := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih hp).1, (ih hp).2⟩

/-- The structural smallness of a witness, from which its size bound follows. -/
def SmallW (x : Instance) (W : Wit) : Prop :=
  (W.1.Nodup ∧ ∀ f ∈ W.1, f ∈ x.query.body) ∧
  (W.2.1.Nodup ∧ W.2.1.length ≤ W.1.length + x.bound ∧
    ∀ f ∈ W.2.1, (f.1 ∈ x.symbols ∧ AtomOver x.schema f) ∧ ∀ u ∈ f.2,
      u ∈ adomL x.query.body ∨
        (2 ^ (Spec.enc x).length ≤ u ∧
          u < 2 ^ (Spec.enc x).length + x.bound * (Spec.enc x).length)) ∧
  (W.2.2.1.length = (adomL x.query.body ++ x.query.answer).length ∧
    ∀ p ∈ W.2.2.1, p.1 ∈ adomL x.query.body ++ x.query.answer ∧
      p.2 ∈ adomL W.1 ++ x.query.answer) ∧
  (W.2.2.2.length = x.pos.length ∧ ∀ m ∈ W.2.2.2,
    m.length = (adomL W.2.1 ++ x.query.answer).length ∧ ∀ p ∈ m,
      p.1 ∈ adomL W.2.1 ++ x.query.answer ∧ ∃ e ∈ x.pos, p.2 ∈ adomL e.facts ++ e.tuple)

theorem complete {x : Instance} (hy : IsYes x) : ∃ W : Wit, Good x W ∧ SmallW x W := by
  classical
  obtain ⟨hwf, q', hq'wf, hlen, hsym, ⟨hpos, hneg⟩, hd⟩ := hy
  set a := x.query.answer with ha
  set N := (Spec.enc x).length with hN
  obtain ⟨ρ₀, hρ₀⟩ := exists_perm_map hq'wf.2.2 hwf.1.2.2 hlen
  obtain ⟨C10, hC10⟩ := exists_isCoreOf x.query.canon a
  obtain ⟨C20, hC20⟩ := exists_isCoreOf q'.canon q'.answer
  have hne : {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
      IsCoreOf C₁ x.query.canon x.query.answer ∧ IsCoreOf C₂ q'.canon q'.answer ∧
      q'.answer.map ρ = x.query.answer ∧
      (symmDiff C₁ (mapFacts ρ C₂)).card = n}.Nonempty := ⟨_, C10, C20, ρ₀, hC10, hC20, hρ₀, rfl⟩
  obtain ⟨C1, C2, ρ, hC1, hC2, hρ, hcard⟩ := Nat.sInf_mem hne
  rw [← ha] at hρ hC1
  have hdist : (symmDiff C1 (mapFacts ρ C2)).card ≤ x.bound := hcard ▸ hd
  set J0 := mapFacts ρ C2 with hJ0
  -- properties of `J0`
  have hJ0core : IsCore J0 a := by
    rw [← hρ]; exact (isCore_mapFacts_iff ρ).2 hC2.2.1
  have hJ0pos : ∀ e ∈ x.pos, HomTo J0 a e.facts.toFinset e.tuple := by
    intro e he
    rw [← hρ]
    exact (homTo_mapFacts_left_iff ρ).2 ((hpos e he).mono_left hC2.1)
  have hJ0neg : ∀ e ∈ x.neg, ¬ HomTo J0 a e.facts.toFinset e.tuple := by
    intro e he h
    rw [← hρ] at h
    exact hneg e he (hC2.2.2.1.trans ((homTo_mapFacts_left_iff ρ).1 h))
  have hJ0atoms : ∀ f ∈ J0, f.1 ∈ x.symbols ∧ AtomOver x.schema f := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_mapFacts.1 hf
    have hg' : g ∈ q'.body := List.mem_toFinset.1 (hC2.1 hg)
    obtain ⟨h1, h2⟩ := hq'wf.1 g hg'
    exact ⟨hsym g hg', h1, by simpa using h2⟩
  have hJ0safe : ∀ v ∈ a, ∃ f ∈ J0, v ∈ f.2 := by
    intro v hv
    rw [← hρ] at hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    have := ans_mem_adom_of_isCoreOf hC2 (fun v hv => by
      obtain ⟨f, hf, hvf⟩ := hq'wf.2.1 v hv
      exact ⟨f, List.mem_toFinset.2 hf, hvf⟩) y hy
    obtain ⟨f, hf, hyf⟩ := mem_adom.1 this
    exact ⟨_, mem_mapFacts.2 ⟨f, hf, rfl⟩, List.mem_map_of_mem hyf⟩
  have haC1 : ∀ v ∈ a, v ∈ adom C1 := ans_mem_adom_of_isCoreOf hC1 (fun v hv => by
    obtain ⟨f, hf, hvf⟩ := hwf.1.2.1 v hv
    exact ⟨f, List.mem_toFinset.2 hf, hvf⟩)
  -- variables of the query are small
  have hC1small : ∀ v ∈ adom C1, v < 2 ^ N := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := mem_adom.1 hv
    have hf' : f ∈ x.query.body := List.mem_toFinset.1 (hC1.1 hf)
    have := (size_le_of_mem_atom hvf).trans (atom_le x (.inl hf'))
    exact Nat.size_le.1 this
  -- the fresh variables
  set V := adom C1 with hV
  set newL := (adom J0 \ V).toList with hnewL
  set K := newL.length with hK
  have hl1 : (newL ++ V.toList).Nodup := by
    refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) ?_
    intro u hu hu'
    rw [Finset.mem_toList, Finset.mem_sdiff] at hu
    rw [Finset.mem_toList] at hu'
    exact hu.2 hu'
  have hl2 : ((List.range K).map (2 ^ N + ·) ++ V.toList).Nodup := by
    refine List.Nodup.append ((List.nodup_range).map fun i j h => by simpa using h)
      (Finset.nodup_toList _) ?_
    intro u hu hu'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    rw [Finset.mem_toList] at hu'
    have := hC1small _ hu'
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_map hl1 hl2 (by simp [hK])
  have hσV : ∀ v ∈ V, σ v = v := by
    intro v hv
    rw [List.map_append] at hσ
    have := (List.append_inj hσ (by simp [hK])).2
    exact map_eq_self_mem this (Finset.mem_toList.2 hv)
  have hσnew : ∀ u ∈ newL, 2 ^ N ≤ σ u ∧ σ u < 2 ^ N + K := by
    intro u hu
    have h1 : σ u ∈ (newL ++ V.toList).map σ := List.mem_map_of_mem (List.mem_append_left _ hu)
    rw [hσ] at h1
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 h1
      rw [List.mem_range] at hi
      omega
    · exfalso
      rw [Finset.mem_toList] at h1
      have h2 := hσV _ h1
      have hinj : σ (σ u) = σ u := h2
      have := σ.injective hinj
      rw [hnewL, Finset.mem_toList, Finset.mem_sdiff] at hu
      exact hu.2 (this ▸ h1)
  have haσ : a.map σ = a := List.map_congr_left (g := id) (fun v hv => hσV v (haC1 v hv)) |>.trans
    (List.map_id _)
  have hC1σ : mapFacts σ C1 = C1 := mapFacts_eq_self hσV
  set J := mapFacts σ J0 with hJ
  -- the bound on the number of fresh variables
  have hKle : K ≤ x.bound * N := by
    have hsub : adom J0 \ V ⊆ (J0 \ C1).biUnion fun f => f.2.toFinset := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨f, hf, huf⟩ := mem_adom.1 hu.1
      refine Finset.mem_biUnion.2 ⟨f, Finset.mem_sdiff.2 ⟨hf, fun hfC => ?_⟩, by simpa using huf⟩
      exact hu.2 (mem_adom.2 ⟨f, hfC, huf⟩)
    have h1 : K ≤ ((J0 \ C1).biUnion fun f => f.2.toFinset).card := by
      rw [hK, hnewL, Finset.length_toList]; exact Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := J0 \ C1) (t := fun f => f.2.toFinset)
    have h3 : ∑ f ∈ J0 \ C1, f.2.toFinset.card ≤ ∑ _f ∈ J0 \ C1, N := by
      refine Finset.sum_le_sum fun f hf => ?_
      have hf' := (Finset.mem_sdiff.1 hf).1
      exact (List.toFinset_card_le _).trans
        (arity_le_N hwf (hJ0atoms f hf').1 (hJ0atoms f hf').2)
    have h4 : (J0 \ C1).card ≤ x.bound := by
      refine le_trans (Finset.card_le_card fun f hf => ?_) hdist
      rw [Finset.mem_symmDiff]; right; exact Finset.mem_sdiff.1 hf
    rw [Finset.sum_const, smul_eq_mul] at h3
    have := Nat.mul_le_mul_right N h4
    omega
  -- properties of `J`
  have hJcore : IsCore J a := by
    rw [hJ, ← haσ]; exact (isCore_mapFacts_iff σ).2 hJ0core
  have hJpos : ∀ e ∈ x.pos, HomTo J a e.facts.toFinset e.tuple := by
    intro e he
    rw [hJ, ← haσ, homTo_mapFacts_left_iff]; exact hJ0pos e he
  have hJneg : ∀ e ∈ x.neg, ¬ HomTo J a e.facts.toFinset e.tuple := by
    intro e he
    rw [hJ, ← haσ, homTo_mapFacts_left_iff]; exact hJ0neg e he
  have hJatoms : ∀ f ∈ J, f.1 ∈ x.symbols ∧ AtomOver x.schema f := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_mapFacts.1 hf
    obtain ⟨h1, h2, h3⟩ := hJ0atoms g hg
    exact ⟨h1, h2, by simpa using h3⟩
  have hJsafe : ∀ v ∈ a, ∃ f ∈ J, v ∈ f.2 := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := hJ0safe v hv
    refine ⟨_, mem_mapFacts.2 ⟨f, hf, rfl⟩, ?_⟩
    rw [← hσV v (haC1 v hv)]
    exact List.mem_map_of_mem hvf
  have hJdist : (symmDiff C1 J).card ≤ x.bound := by
    rw [hJ, ← hC1σ, ← mapFacts_symmDiff, card_mapFacts_perm]
    exact hdist
  have hJvars : ∀ f ∈ J, ∀ u ∈ f.2, u ∈ adomL x.query.body ∨
      (2 ^ N ≤ u ∧ u < 2 ^ N + x.bound * N) := by
    intro f hf u hu
    obtain ⟨g, hg, rfl⟩ := mem_mapFacts.1 hf
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    by_cases hwV : w ∈ V
    · left
      rw [hσV w hwV]
      obtain ⟨f', hf', hwf'⟩ := mem_adom.1 hwV
      exact mem_adomL.2 ⟨f', List.mem_toFinset.1 (hC1.1 hf'), hwf'⟩
    · right
      have hwn : w ∈ newL := by
        rw [hnewL, Finset.mem_toList, Finset.mem_sdiff]
        exact ⟨mem_adom.2 ⟨g, hg, hw⟩, hwV⟩
      have := hσnew w hwn
      constructor
      · exact this.1
      · have := this.2; omega
  -- the witness
  have hhq : HomTo x.query.body.toFinset a C1.toList.toFinset a := by
    rw [Finset.toList_toFinset]; exact hC1.2.2.1
  let g : DataExample → List (ℕ × ℕ) := fun e =>
    if h : HomTo J.toList.toFinset a e.facts.toFinset e.tuple then
      Classical.choose (homTo_iff.1 h) else []
  have hg : ∀ e ∈ x.pos, isHomB J.toList a e.facts e.tuple (g e) = true ∧
      (g e).length = (adomL J.toList ++ a).length ∧
      ∀ p ∈ g e, p.1 ∈ adomL J.toList ++ a ∧ p.2 ∈ adomL e.facts ++ e.tuple := by
    intro e he
    have h : HomTo J.toList.toFinset a e.facts.toFinset e.tuple := by
      rw [Finset.toList_toFinset]; exact hJpos e he
    simp only [g, dif_pos h]
    exact Classical.choose_spec (homTo_iff.1 h)
  obtain ⟨hq, hq1, hq2, hq3⟩ := homTo_iff.1 hhq
  refine ⟨(C1.toList, J.toList, hq, x.pos.map g), ⟨?_, ?_⟩, ?_⟩
  · rw [pcheck_iff]
    refine ⟨hwf, fun f hf => List.mem_toFinset.1 (hC1.1 (Finset.mem_toList.1 hf)),
      isHomB_iff.1 hq1, ⟨fun f hf => (hJatoms f (Finset.mem_toList.1 hf)).2,
      fun v hv => ?_, hwf.1.2.2⟩, fun f hf => (hJatoms f (Finset.mem_toList.1 hf)).1,
      by simp, fun p hp => ?_, ?_⟩
    · obtain ⟨f, hf, hvf⟩ := hJsafe v hv
      exact ⟨f, Finset.mem_toList.2 hf, hvf⟩
    · obtain ⟨hp1, hp2⟩ := mem_zip_map_self hp
      rw [hp2]
      exact isHomB_iff.1 (hg p.1 hp1).1
    · show (symmDiff C1.toList.toFinset J.toList.toFinset).card ≤ x.bound
      simp only [Finset.toList_toFinset]; exact hJdist
  · refine ⟨?_, ?_, ?_⟩
    · show IsCore C1.toList.toFinset a; rw [Finset.toList_toFinset]; exact hC1.2.1
    · show IsCore J.toList.toFinset a; rw [Finset.toList_toFinset]; exact hJcore
    · intro e he
      show ¬HomTo J.toList.toFinset a _ _
      rw [Finset.toList_toFinset]; exact hJneg e he
  · refine ⟨⟨Finset.nodup_toList _, fun f hf =>
      List.mem_toFinset.1 (hC1.1 (Finset.mem_toList.1 hf))⟩, ⟨Finset.nodup_toList _, ?_,
      fun f hf => ⟨hJatoms f (Finset.mem_toList.1 hf), hJvars f (Finset.mem_toList.1 hf)⟩⟩,
      ⟨hq2, hq3⟩, by simp, fun m hm => ?_⟩
    · simp only [Finset.length_toList]
      have h1 : J.card ≤ C1.card + (J \ C1).card := by
        have := Finset.card_le_card_sdiff_add_card (s := J) (t := C1)
        omega
      have h2 : (J \ C1).card ≤ (symmDiff C1 J).card :=
        Finset.card_le_card fun f hf => by
          rw [Finset.mem_symmDiff]; right; exact Finset.mem_sdiff.1 hf
      omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, h2, h3⟩ := hg e he
      exact ⟨h2, fun p hp => ⟨(h3 p hp).1, e, he, (h3 p hp).2⟩⟩

end Memb
