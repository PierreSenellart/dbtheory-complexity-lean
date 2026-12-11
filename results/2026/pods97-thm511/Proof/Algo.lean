import Problem
namespace Problem


theorem mem_foldr_union {α : Type} [DecidableEq α] (l : List (Finset α)) (S : Finset α) (x : α) :
    x ∈ l.foldr (· ∪ ·) S ↔ x ∈ S ∨ ∃ T ∈ l, x ∈ T := by
  induction l with
  | nil => simp
  | cons T l ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | h | ⟨T', hT', h⟩)
      · exact Or.inr ⟨T, Or.inl rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨T', Or.inr hT', h⟩
    · rintro (h | ⟨T', rfl | hT', h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨T', hT', h⟩)

theorem mem_choices (S : Finset Adornment) (as : List Atom) (ρs : List Adornment) :
    ρs ∈ choices S as ↔ List.Forall₂ (fun ρ a => ρ ∈ S ∧ ρ.pred = a.pred) ρs as := by
  induction as generalizing ρs with
  | nil => cases ρs <;> simp [choices]
  | cons a as ih =>
    cases ρs with
    | nil => simp [choices]
    | cons ρ ρs =>
      simp [choices, ih, and_assoc]

theorem mem_match_option (o : Option Adornment) (ρ : Adornment) :
    (ρ ∈ match o with
      | some ρ => ({ρ} : Finset Adornment)
      | none => ∅) ↔ o = some ρ := by
  cases o <;> simp [eq_comm]

theorem mem_round (P : Program) (S : Finset Adornment) (ρ : Adornment) :
    ρ ∈ round P S ↔ ρ ∈ S ∨ ∃ R ∈ P, ∃ ρs,
      List.Forall₂ (fun ρ a => ρ ∈ S ∧ ρ.pred = a.pred) ρs (R.body.filter (fun a => isIDB P a.pred))
        ∧ propagate P R ρs = some ρ := by
  unfold round
  rw [mem_foldr_union]
  simp only [List.mem_map, exists_exists_and_eq_and, Finset.mem_biUnion, mem_choices]
  refine or_congr Iff.rfl (exists_congr fun R => and_congr Iff.rfl
    (exists_congr fun ρs => and_congr Iff.rfl ?_))
  split
  · next h => rw [h]; simp [eq_comm]
  · next h => rw [h]; simp

theorem iterate_fix (P : Program) (S : Finset Adornment) (h : round P S = S) :
    ∀ k, iterate P k S = S
  | 0 => rfl
  | k + 1 => by simp [iterate, h]

theorem iterate_succ' (P : Program) (S : Finset Adornment) (k : ℕ) :
    iterate P (k + 1) S = iterate P k (round P S) := by
  by_cases h : round P S = S
  · simp only [h, iterate_fix P S h]
  · simp [iterate, h]

theorem roundBound_pos (P : Program) (hP : P ≠ []) : 1 ≤ roundBound P := by
  unfold roundBound
  simp only
  have h1 : 0 < P.length := List.length_pos_of_ne_nil hP
  generalize (List.map (fun R => R.head.args.length) P).foldr max 0 = n
  have h2 : ∀ C : ℕ, 0 < (n + C) ^ n := by
    intro C
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Nat.pow_pos (by omega)
  have h3 := h2 (List.length (List.flatMap (fun a => List.filter (fun t => match t with
    | .const _ => true
    | .var _ => false) a.args) (allAtoms P)))
  have h4 : 0 < 2 ^ ((P.flatMap Rule.body).length *
      (n + 1) ^ ((List.map (fun a => a.args.length) (P.flatMap Rule.body)).foldr max 0)) :=
    Nat.pow_pos (by norm_num)
  exact Nat.mul_pos (Nat.mul_pos h1 h3) h4

theorem adornments_eq (P : Program) (hP : P ≠ []) (h : round P (round P (round P ∅)) =
    round P (round P ∅)) : adornments P = round P (round P ∅) := by
  unfold adornments
  obtain ⟨k, hk⟩ : ∃ k, roundBound P = k + 1 := ⟨roundBound P - 1, by
    have := roundBound_pos P hP; omega⟩
  rw [hk, iterate_succ', iterate_succ', iterate_fix _ _ h]




/-- Unification of `0` successively with the variables of `cs`. -/
theorem unify_chain (cs : List ℕ) (ds : List ℕ) (d : ℕ) (σ : ℕ → Term)
    (hσ : ∀ y, σ y = if y ∈ ds then .var d else .var y) (hd : d ∈ ds) (h0 : 0 ∈ ds)
    (hcs : cs.Nodup) (hdisj : ∀ c ∈ cs, c ∉ ds) :
    ∃ σ', unify (cs.map fun c => (Term.var 0, Term.var c)) σ = some σ' ∧
      ∀ y, σ' y = if y ∈ ds ∨ y ∈ cs then .var (cs.getLastD d) else .var y := by
  induction cs generalizing ds d σ with
  | nil => exact ⟨σ, rfl, fun y => by simpa using hσ y⟩
  | cons c cs ih =>
    have hc : c ∉ ds := hdisj c (List.mem_cons_self ..)
    have hdc : d ≠ c := fun h => hc (h ▸ hd)
    have e0 : Term.subst σ (.var 0) = .var d := by simp [Term.subst, hσ, h0]
    have ec : Term.subst σ (.var c) = .var c := by simp [Term.subst, hσ, hc]
    simp only [List.map_cons, unify, e0, ec, Term.var.injEq, hdc, ite_false]
    have hσ' : ∀ y, bindVar σ d (.var c) y = if y ∈ c :: ds then .var c else .var y := by
      intro y
      simp only [bindVar, hσ, List.mem_cons]
      by_cases hy : y ∈ ds
      · simp [hy]
      · have : y ≠ d := fun h => hy (h ▸ hd)
        by_cases hyc : y = c <;> simp [hy, this, hyc, hc, Ne.symm hdc]
    have hdisj' : ∀ c' ∈ cs, c' ∉ c :: ds := by
      intro c' hc'
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => (List.nodup_cons.mp hcs).1 (h ▸ hc'), hdisj c' (List.mem_cons_of_mem _ hc')⟩
    obtain ⟨σ', h1, h2⟩ := ih (c :: ds) c (bindVar σ d (.var c)) hσ' (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ h0) (List.nodup_cons.mp hcs).2 hdisj'
    refine ⟨σ', h1, fun y => ?_⟩
    rw [h2 y]
    simp only [List.mem_cons, List.getLastD_cons]
    congr 1
    exact propext (by tauto)

def at0 (p : ℕ) : Atom := ⟨p, [.var 0]⟩
def baseAd (p e : ℕ) : Adornment := ⟨p, [.var 0], {(e, [some 0])}⟩

theorem propagate_base (P : Program) (h e : ℕ) (he : isIDB P e = false) :
    propagate P ⟨at0 h, [at0 e]⟩ [] = some (baseAd h e) := by
  simp [propagate, he, unify, Rule.maxVar, termVars, keepArg, Term.subst, gout, Adornment.canon,
    Adornment.rename, baseAd, Term.rename, at0, Finset.filter_singleton]

/-- An adornment of the shape `p(t) ← e₁(t), …`. -/
def Unary (ρ : Adornment) : Prop := ρ.head = [.var 0] ∧ ∀ b ∈ ρ.body, b.2 = [some 0]

theorem foldr_max_zero (l : List ℕ) (h : ∀ x ∈ l, x = 0) : l.foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem gout_unary (c : ℕ) (B : Finset AdAtom) (hB : ∀ b ∈ B, b.2 = [some c]) :
    gout [.var c] B = B := by
  unfold gout
  have h1 : B.image (fun a => (a.1, a.2.map (fun o => o.bind (fun v =>
      keepArg (termVars [.var c]) (.var v))))) = B := by
    conv_rhs => rw [← Finset.image_id (s := B)]
    apply Finset.image_congr
    intro a ha
    have := hB a ha
    obtain ⟨a1, a2⟩ := a
    simp only at this
    subst this
    simp [termVars, keepArg]
  simp only [h1]
  apply Finset.filter_true_of_mem
  intro a ha
  have hb := hB a ha
  refine ⟨by simp [hb], ?_⟩
  rintro ⟨b, hbB, hne, h1, -⟩
  exact hne (Prod.ext h1 ((hB b hbB).trans hb.symm))

theorem canon_unary (Q c : ℕ) (B : Finset AdAtom) (hB : ∀ b ∈ B, b.2 = [some c]) :
    Adornment.canon ⟨Q, [.var c], B⟩ = ⟨Q, [.var 0], B.image (fun b => (b.1, [some 0]))⟩ := by
  simp only [Adornment.canon, Adornment.rename, termVars, List.filterMap_cons,
    List.filterMap_nil, List.map_cons, List.map_nil, Term.rename, List.idxOf_cons_self,
    Adornment.mk.injEq, true_and]
  apply Finset.image_congr
  intro a ha
  have := hB a ha
  obtain ⟨a1, a2⟩ := a
  simp only at this
  subst this
  simp

theorem propagate_q (P : Program) (Q Z : ℕ) (idbs : List Atom)
    (hidb : ∀ a ∈ idbs, isIDB P a.pred = true ∧ a.args = [.var 0]) (hZ : isIDB P Z = false)
    (ρs : List Adornment)
    (hpred : List.Forall₂ (fun ρ a => ρ.pred = a.pred) ρs idbs)
    (hu : ∀ ρ ∈ ρs, Unary ρ) :
    propagate P ⟨at0 Q, at0 Z :: idbs⟩ ρs =
      some ⟨Q, [.var 0], insert (Z, [some 0]) ((ρs.map Adornment.body).foldr (· ∪ ·) ∅)⟩ := by
  have hf1 : (at0 Z :: idbs).filter (fun a => isIDB P a.pred) = idbs := by
    rw [List.filter_cons, List.filter_eq_self.mpr (fun a ha => (hidb a ha).1)]
    simp [at0, hZ]
  have hf2 : (at0 Z :: idbs).filter (fun a => !isIDB P a.pred) = [at0 Z] := by
    rw [List.filter_cons, List.filter_eq_nil_iff.mpr (fun a ha => by simp [(hidb a ha).1])]
    simp [at0, hZ]
  have hmax : Rule.maxVar ⟨at0 Q, at0 Z :: idbs⟩ = 0 := by
    apply foldr_max_zero
    intro x hx
    simp only [List.mem_flatMap, List.mem_cons] at hx
    obtain ⟨a, ha, hx⟩ := hx
    rcases ha with rfl | rfl | ha
    · simpa [at0, termVars] using hx
    · simpa [at0, termVars] using hx
    · rw [(hidb a ha).2] at hx
      simpa [termVars] using hx
  simp only [propagate, hf1, hf2, hmax]
  set f : ℕ → ℕ → ℕ := fun i v => 0 + 1 + Nat.pair i v with hf
  set ρs' := List.mapIdx (fun i ρ => Adornment.rename (f i) ρ) ρs with hρs'
  have hlen := hpred.length_eq
  have hlen' : ρs'.length = ρs.length := by simp [hρs']
  have hget : ∀ i (h : i < ρs'.length), ρs'[i] = (ρs[i]'(by omega)).rename (f i) := by
    intro i h
    simp [hρs']
  have hhead : ∀ i (h : i < ρs'.length), (ρs'[i]).head = [.var (f i 0)] := by
    intro i h
    rw [hget]
    simp [Adornment.rename, (hu _ (List.getElem_mem _)).1, Term.rename]
  have hcond : idbs.length = ρs'.length ∧ ((idbs.zip ρs').all fun p =>
      p.1.pred == p.2.pred && p.1.args.length == p.2.head.length) = true := by
    refine ⟨by omega, ?_⟩
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.getElem_zip, List.length_zip] at hi ⊢
    have hi1 : i < idbs.length := by simp at hi; omega
    have hi2 : i < ρs'.length := by simp at hi; omega
    rw [hhead i hi2, (hidb _ (List.getElem_mem hi1)).2, hget i hi2]
    have := List.forall₂_iff_get.mp hpred
    have h3 : ρs[i].pred = idbs[i].pred := this.2 i (by omega) hi1
    simp [Adornment.rename, h3]
  rw [if_pos hcond]
  set cs := (List.range ρs.length).map (fun i => f i 0) with hcs
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (h : α → β),
      (∀ x ∈ l, g x = [h x]) → l.flatMap g = l.map h := by
    intro α β l g h H
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_cons, H a (List.mem_cons_self ..),
        ih (fun x hx => H x (List.mem_cons_of_mem _ hx))]
      rfl
  have hL : List.flatMap (fun p => p.1.args.zip p.2.head) (idbs.zip ρs') =
      cs.map (fun c => (Term.var 0, Term.var c)) := by
    rw [hflat _ _ (fun p => (Term.var 0, p.2.head.headD (.var 0)))]
    · have : (fun p : Atom × Adornment => (Term.var 0, p.2.head.headD (.var 0))) =
          (fun ρ' : Adornment => (Term.var 0, ρ'.head.headD (.var 0))) ∘ Prod.snd := rfl
      rw [this, ← List.map_map, List.map_snd_zip (by omega)]
      apply List.ext_getElem (by simp [hcs, hlen'])
      intro i h1 h2
      simp only [List.getElem_map, hcs, List.getElem_range]
      rw [hhead i (by simpa using h1)]
      rfl
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip, List.length_zip] at hi ⊢
      have hi1 : i < idbs.length := by simp at hi; omega
      have hi2 : i < ρs'.length := by simp at hi; omega
      rw [hhead i hi2, (hidb _ (List.getElem_mem hi1)).2]
      rfl
  have hnd : cs.Nodup := by
    rw [hcs]
    apply List.Nodup.map _ List.nodup_range
    intro i j h
    simp only [hf, Nat.add_left_cancel_iff] at h
    exact (Nat.pair_eq_pair.mp h).1
  obtain ⟨σ', hu1, hu2⟩ := unify_chain cs [0] 0 Term.var
    (by intro y; by_cases hy : y = 0 <;> simp [hy]) (by simp) (by simp) hnd
    (by intro c hc; simp only [hcs, hf, List.mem_map] at hc; obtain ⟨i, -, rfl⟩ := hc; simp)
  rw [hL, hu1]
  set cstar := cs.getLastD 0 with hcstar
  have hσ0 : σ' 0 = .var cstar := by rw [hu2]; simp
  have hσc : ∀ i < ρs.length, σ' (f i 0) = .var cstar := by
    intro i hi
    rw [hu2]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rw [if_pos (Or.inr (by rw [hcs]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
  simp only [at0, List.map_cons, List.map_nil, Term.subst, hσ0, termVars, List.filterMap_cons,
    List.filterMap_nil]
  have hka : keepArg [cstar] (Term.var cstar) = some cstar := by simp [keepArg]
  rw [hka]
  set T := insert (Z, [some 0]) (List.foldr (fun x1 x2 => x1 ∪ x2) ∅ (List.map Adornment.body ρs))
    with hTdef
  have hmemT : ∀ y, y ∈ T ↔ y = (Z, [some 0]) ∨ ∃ ρ ∈ ρs, y ∈ ρ.body := by
    intro y
    rw [hTdef, Finset.mem_insert, mem_foldr_union]
    simp
  have hT : ∀ b ∈ T, b.2 = [some 0] := by
    intro b hb
    rcases (hmemT b).mp hb with rfl | ⟨ρ, hρ, hb⟩
    · rfl
    · exact (hu ρ hρ).2 b hb
  have hB : ([(Z, [some cstar])].toFinset ∪
      List.foldr (fun x1 x2 => x1 ∪ x2) ∅ (List.map (fun ρ => Finset.image
        (fun b => (b.1, List.map (fun o => o.bind fun a => keepArg [cstar] (σ' a)) b.2)) ρ.body) ρs'))
      = T.image (fun b => (b.1, [some cstar])) := by
    ext y
    simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, mem_foldr_union, List.mem_map, exists_exists_and_eq_and,
      Finset.mem_image, hρs', List.mem_mapIdx]
    constructor
    · rintro (rfl | h | ⟨ρ', ⟨i, hi, rfl⟩, b, hb, rfl⟩)
      · exact ⟨(Z, [some 0]), (hmemT _).mpr (Or.inl rfl), rfl⟩
      · simp at h
      · simp only [Adornment.rename, Finset.mem_image] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb
        refine ⟨b0, (hmemT _).mpr (Or.inr ⟨ρs[i], List.getElem_mem hi, hb0⟩), ?_⟩
        have h2 := (hu _ (List.getElem_mem hi)).2 b0 hb0
        obtain ⟨b1, b2⟩ := b0
        simp only at h2
        subst h2
        simp [hσc i hi, keepArg]
    · rintro ⟨b, hb, rfl⟩
      rcases (hmemT b).mp hb with rfl | ⟨ρ, hρ, hb'⟩
      · exact Or.inl rfl
      · right; right
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
        refine ⟨_, ⟨i, hi, rfl⟩, (b.1, [some (f i 0)]), ?_, ?_⟩
        · simp only [Adornment.rename, Finset.mem_image]
          refine ⟨b, hb', ?_⟩
          rw [(hu _ (List.getElem_mem hi)).2 b hb']
          rfl
        · simp [hσc i hi, keepArg]
  have hBu : ∀ b ∈ T.image (fun b => (b.1, [some cstar])), b.2 = [some cstar] := by
    intro b hb
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hb
    rfl
  rw [hB, gout_unary _ _ hBu, canon_unary _ _ _ hBu, Finset.image_image]
  congr
  conv_rhs => rw [← Finset.image_id (s := T)]
  apply Finset.image_congr
  intro b hb
  have := hT b hb
  obtain ⟨b1, b2⟩ := b
  simp only at this
  subst this
  rfl

end Problem
