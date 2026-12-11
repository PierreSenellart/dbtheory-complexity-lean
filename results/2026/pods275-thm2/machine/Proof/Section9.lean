import Proof.Pieces

/-!
# The machinery of Section 9: relativization to Mars and CQ-ization

* `eval_small`: a disjunct `Good ∧ Planet(♂) ∧ (♂ ↠ q)` counts the homomorphisms of `q` into the
  part of the structure visible from Mars (Lemma 19), or `0` if the ground part fails.
* `le_eval_cqize`: if `D` is non-trivial and satisfies `Good ∧ Planet(♂)`, then
  `cq(Ψ) ➋ D ≥ 1 + Σ_j φ_j ➋ seen(♂, D)` (the trips `♀̄` and `♂̄^j`, Lemmas 24, 25).
* `eval_cqize_le`: on structures shaped like a marsification, `cq(Ψ) ➋ D ≤ 1 + Σ_j φ_j ➋ seen(♂, D)`
  (Lemma 26).
-/

open Problem

namespace Red

open Classical

/-- The part of the universe visible from Mars. -/
def Um (D : Str) : D.Dom → Prop := fun x => D.rel nV [D.mars, x]

theorem holds_two {D : Str} {g : ℕ → D.Dom} {n : ℕ} {t₁ t₂ : Term} :
    (⟨n, [t₁, t₂]⟩ : Atom).Holds D g ↔ D.rel n [t₁.eval D g, t₂.eval D g] := by
  simp [Atom.Holds]

theorem holds_rename {D : Str} {G : ℕ → D.Dom} (j : ℕ) (a : Atom) :
    (renameAtom j a).Holds D G ↔ a.Holds D (fun s => G (Nat.pair j (s + 1))) := by
  unfold Atom.Holds renameAtom
  simp only [List.map_map]
  apply Iff.of_eq
  congr 2
  funext t
  cases t <;> rfl

/-- A ground CQ (no variables). -/
def Ground (G : CQ) : Prop := ∀ a ∈ G, ∀ t ∈ a.args, ∀ x, t ≠ Term.var x

theorem ground_holds {D : Str} {G : CQ} (hG : Ground G) {a : Atom} (ha : a ∈ G)
    (g g' : ℕ → D.Dom) : a.Holds D g ↔ a.Holds D g' :=
  holds_congr fun x hx => absurd rfl (hG a ha _ hx x)

/-! ### Relativization to Mars -/

theorem mem_relat_V {t : Term} {q : CQ} {K j : ℕ} (hj : j < K) :
    (⟨nV, [t, Term.var j]⟩ : Atom) ∈ relat t q K := by
  unfold relat
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨j, hj, rfl⟩

theorem planet_ground (t : Term) (ht : ∀ x, t ≠ Term.var x) : Ground (planet t) := by
  intro a ha s hs x
  simp only [planet, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp at hs <;> rcases hs with rfl | rfl <;> simp [ht]

theorem eval_small (D : Str) (G : CQ) (hG : Ground G) (q : CQ) (K : ℕ) (hq : Scoped q K) :
    CQ.eval D (G ++ planet Term.mars ++ relat Term.mars q K) =
      if ∀ a ∈ G ++ planet Term.mars, a.Holds D (fun _ => D.venus) then cnt D (Um D) q K
      else 0 := by
  have hGP : Ground (G ++ planet Term.mars) := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hG a ha
    · exact planet_ground _ (fun _ h => by cases h) a ha
  split_ifs with hgood
  · apply le_antisymm
    · refine eval_le_of_inj (β := Asg D (Um D) q K)
        (fun g hg => ⟨fun i => ⟨g i, by
          have := hg _ (List.mem_append.2 (Or.inr (mem_relat_V i.2)))
          simpa [holds_two, Term.eval, Um] using this⟩, fun a ha => by
          have := hg a (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl
            (List.mem_append.2 (Or.inl ha))))))
          exact (holds_ext_iff (hq a ha) fun i h => rfl).2 this⟩) ?_
      · intro g g' hg hg' e x hx
        obtain ⟨a, ha, hxa⟩ := hx
        rcases List.mem_append.1 ha with ha | ha
        · exact absurd rfl (hGP a ha _ hxa x)
        · unfold relat at ha
          rcases List.mem_append.1 ha with ha | ha
          · rcases List.mem_append.1 ha with ha | ha
            · obtain ⟨i, hi, he⟩ := hq a ha _ hxa
              have hx' : x < K := by rw [Term.var.inj he]; exact hi
              have := congrArg (fun f => (f.1 ⟨x, hx'⟩).1) e
              exact this
            · exact absurd rfl (planet_ground _ (fun _ h => by cases h) a ha _ hxa x)
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa
            rcases hxa with h | h
            · cases h
            · cases h
              have := congrArg (fun f => (f.1 ⟨x, List.mem_range.1 hj⟩).1) e
              exact this
    · refine le_eval_of_inj (fun g : Asg D (Um D) q K => ext fun i => (g.1 i).1) ?_ ?_
      · intro g a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact (ground_holds hGP ha _ _).1 (hgood a ha)
        · unfold relat at ha
          rcases List.mem_append.1 ha with ha | ha
          · rcases List.mem_append.1 ha with ha | ha
            · exact g.2 a ha
            · exact (ground_holds hGP (List.mem_append.2 (Or.inr ha)) _ _).1
                (hgood a (List.mem_append.2 (Or.inr ha)))
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
            rw [holds_two]
            simp only [Term.eval]
            rw [ext_lt _ (List.mem_range.1 hj)]
            exact (g.1 _).2
      · intro g g' e
        apply Subtype.ext
        funext i
        apply Subtype.ext
        have := e i ⟨_, List.mem_append.2 (Or.inr (mem_relat_V i.2)), by simp⟩
        simpa [ext_lt _ i.2] using this
  · apply eval_eq_zero
    intro g hg
    apply hgood
    intro a ha
    exact (ground_holds hGP ha _ _).1 (hg a (List.mem_append.2 (Or.inl ha)))

/-! ### CQ-ization: membership and variables -/

theorem mem_cqize_clique {L : List (CQ × ℕ)} {a : Atom} (h : a ∈ clique L.length) :
    a ∈ cqize L := List.mem_append.2 (Or.inl h)

theorem mem_cqize_disj {L : List (CQ × ℕ)} {j : ℕ} (hj : j < L.length) {a : Atom}
    (h : a ∈ disj j L[j]) : a ∈ cqize L := by
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ?_⟩))
  rw [List.getElem?_eq_getElem hj]
  exact h

theorem mem_clique {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : b ≠ a) :
    (⟨nR, [alien a, alien b]⟩ : Atom) ∈ clique m := by
  unfold clique
  refine List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_flatMap.2
    ⟨b, List.mem_range.2 hb, ?_⟩⟩
  simp [hab]

theorem mem_disj_planet (j : ℕ) (p : CQ × ℕ) : (⟨nR, [Term.venus, alien j]⟩ : Atom) ∈ disj j p := by
  simp [disj, planet]

theorem mem_disj_planet' (j : ℕ) (p : CQ × ℕ) :
    (⟨nR, [alien j, Term.venus]⟩ : Atom) ∈ disj j p := by
  simp [disj, planet]

theorem mem_disj_V {j : ℕ} {p : CQ × ℕ} {s : ℕ} (hs : s < p.2) :
    (⟨nV, [alien j, Term.var (Nat.pair j (s + 1))]⟩ : Atom) ∈ disj j p := by
  unfold disj
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨s, hs, rfl⟩

theorem mem_disj_rename {j : ℕ} {p : CQ × ℕ} {a : Atom} (ha : a ∈ p.1) :
    renameAtom j a ∈ disj j p := by
  unfold disj
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨a, ha, rfl⟩)

/-- Cases on an atom of a CQ-ization. -/
theorem mem_cqize_cases {L : List (CQ × ℕ)} {a : Atom} (h : a ∈ cqize L) :
    (∃ x < L.length, ∃ y < L.length, y ≠ x ∧ a = ⟨nR, [alien x, alien y]⟩) ∨
    ∃ j, ∃ hj : j < L.length,
      (∃ b ∈ L[j].1, a = renameAtom j b) ∨ a = ⟨nR, [Term.venus, alien j]⟩ ∨
        a = ⟨nR, [alien j, Term.venus]⟩ ∨
        ∃ s < L[j].2, a = ⟨nV, [alien j, Term.var (Nat.pair j (s + 1))]⟩ := by
  unfold cqize at h
  rcases List.mem_append.1 h with h | h
  · left
    unfold clique at h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    split_ifs at h with hxy
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact ⟨x, List.mem_range.1 hx, y, List.mem_range.1 hy, hxy, h⟩
  · right
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
    have hj := List.mem_range.1 hj
    rw [List.getElem?_eq_getElem hj] at h
    refine ⟨j, hj, ?_⟩
    unfold disj planet at h
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_range] at h
    rcases h with ((⟨b, hb, rfl⟩ | rfl | rfl) | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩))

theorem alien_ne (j x : ℕ) : alien j ≠ Term.var x ↔ Nat.pair j 0 ≠ x := by
  simp [alien]

/-- Variables of a CQ-ization. -/
theorem vars_cqize {L : List (CQ × ℕ)} (hL : ∀ p ∈ L, Scoped p.1 p.2) {x : ℕ}
    (hx : x ∈ (cqize L).vars) :
    (∃ j < L.length, x = Nat.pair j 0) ∨
      ∃ j, ∃ hj : j < L.length, ∃ s < L[j].2, x = Nat.pair j (s + 1) := by
  obtain ⟨a, ha, hxa⟩ := hx
  rcases mem_cqize_cases ha with ⟨y, hy, z, hz, _, rfl⟩ | ⟨j, hj, h⟩
  · simp only [alien, List.mem_cons, Term.var.injEq, List.not_mem_nil, or_false] at hxa
    rcases hxa with rfl | rfl
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
  · rcases h with ⟨b, hb, rfl⟩ | rfl | rfl | ⟨s, hs, rfl⟩
    · right
      unfold renameAtom at hxa
      obtain ⟨t, ht, he⟩ := List.mem_map.1 hxa
      obtain ⟨i, hi, rfl⟩ := hL _ (List.getElem_mem hj) b hb t ht
      simp only [renameTerm, Term.var.injEq] at he
      exact ⟨j, hj, i, hi, he.symm⟩
    · simp [alien] at hxa
      exact Or.inl ⟨j, hj, hxa⟩
    · simp [alien] at hxa
      exact Or.inl ⟨j, hj, hxa⟩
    · simp only [alien, List.mem_cons, Term.var.injEq, List.not_mem_nil, or_false] at hxa
      rcases hxa with rfl | rfl
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, s, hs, rfl⟩

theorem alien_mem_vars {L : List (CQ × ℕ)} {j : ℕ} (hj : j < L.length) :
    Nat.pair j 0 ∈ (cqize L).vars :=
  ⟨_, mem_cqize_disj hj (mem_disj_planet j _), by simp [alien]⟩

theorem slot_mem_vars {L : List (CQ × ℕ)} {j : ℕ} (hj : j < L.length) {s : ℕ}
    (hs : s < L[j].2) : Nat.pair j (s + 1) ∈ (cqize L).vars :=
  ⟨_, mem_cqize_disj hj (mem_disj_V hs), by simp⟩

/-! ### The encoding of trips `♀̄` and `♂̄^j` -/

/-- The data of the trips `♀̄` (`none`) and `♂̄^j` together with an assignment of the `j`-th
disjunct (`some ⟨j, g⟩`). -/
abbrev Trip (D : Str) (L : List (CQ × ℕ)) : Type :=
  Option (Σ j : Fin L.length, Asg D (Um D) L[j].1 L[j].2)

noncomputable def Fenc {D : Str} {L : List (CQ × ℕ)} : Trip D L → ℕ → D.Dom
  | none => fun _ => D.venus
  | some ⟨j, g⟩ => fun x =>
    if (Nat.unpair x).1 = j then
      (if (Nat.unpair x).2 = 0 then D.mars else ext (fun i => (g.1 i).1) ((Nat.unpair x).2 - 1))
    else D.venus

theorem card_trip (D : Str) (L : List (CQ × ℕ)) :
    Nat.card (Trip D L) = 1 + cntL D (Um D) L := by
  rw [Finite.card_option, Nat.card_sigma, add_comm]
  congr 1
  exact Fin.sum_univ_fun_getElem L (fun p => cnt D (Um D) p.1 p.2)

@[simp] theorem fenc_none {D : Str} {L : List (CQ × ℕ)} (x : ℕ) :
    Fenc (D := D) (L := L) none x = D.venus := rfl

theorem fenc_alien {D : Str} {L : List (CQ × ℕ)} (j : Fin L.length) (g) (j' : ℕ) :
    Fenc (D := D) (L := L) (some ⟨j, g⟩) (Nat.pair j' 0) =
      if j' = j then D.mars else D.venus := by
  simp [Fenc]

theorem fenc_slot {D : Str} {L : List (CQ × ℕ)} (j : Fin L.length) (g) (j' s : ℕ) :
    Fenc (D := D) (L := L) (some ⟨j, g⟩) (Nat.pair j' (s + 1)) =
      if j' = j then ext (fun i => (g.1 i).1) s else D.venus := by
  simp [Fenc]

/-- Lower bound: `cq(Ψ) ➋ D ≥ 1 + Σ_j φ_j ➋ seen(♂, D)`. -/
theorem le_eval_cqize (D : Str) (hD : D.NonTrivial) (L : List (CQ × ℕ))
    (hL : ∀ p ∈ L, Scoped p.1 p.2)
    (hR : D.rel nR [D.venus, D.venus]) (hV : D.rel nV [D.venus, D.venus])
    (hm1 : D.rel nR [D.venus, D.mars]) (hm2 : D.rel nR [D.mars, D.venus])
    (hven : ∀ p ∈ L, ∀ a ∈ p.1, a.Holds D (fun _ => D.venus)) :
    1 + cntL D (Um D) L ≤ CQ.eval D (cqize L) := by
  rw [← card_trip]
  -- values of aliens are Venus or Mars
  have hal : ∀ (τ : Trip D L) (j : ℕ), Fenc τ (Nat.pair j 0) = D.venus ∨
      Fenc τ (Nat.pair j 0) = D.mars := by
    intro τ j
    rcases τ with _ | ⟨j', g⟩
    · simp
    · rw [fenc_alien]; split_ifs <;> simp
  have hRall : ∀ u v : D.Dom, (u = D.venus ∨ u = D.mars) → (v = D.venus ∨ v = D.mars) →
      ¬ (u = D.mars ∧ v = D.mars) → D.rel nR [u, v] := by
    rintro u v (rfl | rfl) (rfl | rfl) h
    · exact hR
    · exact hm1
    · exact hm2
    · exact absurd ⟨rfl, rfl⟩ h
  refine le_eval_of_inj Fenc ?_ ?_
  · intro τ a ha
    rcases mem_cqize_cases ha with ⟨x, hx, y, hy, hxy, rfl⟩ | ⟨j, hj, h⟩
    · rw [holds_two]
      simp only [alien, Term.eval]
      refine hRall _ _ (hal τ x) (hal τ y) ?_
      rintro ⟨h1, h2⟩
      rcases τ with _ | ⟨j', g⟩
      · exact hD.symm h1
      · rw [fenc_alien] at h1 h2
        split_ifs at h1 h2 with e1 e2
        · exact hxy (e2.trans e1.symm)
        all_goals exact hD.symm (by assumption)
    · rcases h with ⟨b, hb, rfl⟩ | rfl | rfl | ⟨s, hs, rfl⟩
      · rw [holds_rename]
        rcases τ with _ | ⟨j', g⟩
        · exact hven _ (List.getElem_mem hj) b hb
        · simp only [fenc_slot]
          by_cases e : j = j'
          · subst e
            simp only [ite_true]
            exact (holds_ext_iff (hL _ (List.getElem_mem hj) b hb) fun i h => ext_lt _ h).1 (g.2 b hb)
          · simp only [e, ite_false]
            exact hven _ (List.getElem_mem hj) b hb
      · rw [holds_two]; simp only [alien, Term.eval]
        exact hRall _ _ (Or.inl rfl) (hal τ j) (fun h => hD.symm h.1)
      · rw [holds_two]; simp only [alien, Term.eval]
        exact hRall _ _ (hal τ j) (Or.inl rfl) (fun h => hD.symm h.2)
      · rw [holds_two]; simp only [alien, Term.eval]
        rcases τ with _ | ⟨j', g⟩
        · exact hV
        · rw [fenc_alien, fenc_slot]
          by_cases e : j = j'
          · subst e
            simp only [ite_true]
            rw [ext_lt _ hs]
            exact (g.1 _).2
          · simp only [e, ite_false]
            exact hV
  · intro τ τ' e
    rcases τ with _ | ⟨j, g⟩ <;> rcases τ' with _ | ⟨j', g'⟩
    · rfl
    · have := e _ (alien_mem_vars j'.2)
      rw [fenc_none, fenc_alien, if_pos rfl] at this
      exact absurd this.symm hD
    · have := e _ (alien_mem_vars j.2)
      rw [fenc_none, fenc_alien, if_pos rfl] at this
      exact absurd this hD
    · have hj : j = j' := by
        have := e _ (alien_mem_vars j.2)
        rw [fenc_alien, fenc_alien, if_pos rfl] at this
        by_contra hne
        rw [if_neg (fun h => hne (Fin.ext h))] at this
        exact hD this
      subst hj
      have hg : g = g' := by
        apply Subtype.ext
        funext i
        apply Subtype.ext
        have := e _ (slot_mem_vars j.2 i.2)
        rw [fenc_slot, fenc_slot, if_pos rfl, if_pos rfl, ext_lt _ i.2, ext_lt _ i.2] at this
        exact this
      rw [hg]

/-- Upper bound on structures shaped like marsifications: the only planets are `♀` and `♂`,
`¬R(♂, ♂)`, and `♀` only sees itself. -/
theorem eval_cqize_le (D : Str) (L : List (CQ × ℕ)) (hL : ∀ p ∈ L, Scoped p.1 p.2)
    (hpl : ∀ u, D.rel nR [D.venus, u] → D.rel nR [u, D.venus] → u = D.venus ∨ u = D.mars)
    (hmm : ¬ D.rel nR [D.mars, D.mars])
    (hfog : ∀ u, D.rel nV [D.venus, u] → u = D.venus) :
    CQ.eval D (cqize L) ≤ 1 + cntL D (Um D) L := by
  rw [← card_trip]
  -- the decoding
  let Φ : (G : ℕ → D.Dom) → (∀ a ∈ cqize L, a.Holds D G) → Trip D L := fun G hG =>
    if h : ∃ j : Fin L.length, G (Nat.pair j 0) = D.mars then
      some ⟨Classical.choose h,
        ⟨fun s => ⟨G (Nat.pair ((Classical.choose h : Fin L.length) : ℕ) (s + 1)), by
          have := hG _ (mem_cqize_disj (Classical.choose h).2 (mem_disj_V s.2))
          rw [holds_two] at this
          simp only [alien, Term.eval] at this
          rw [Classical.choose_spec h] at this
          exact this⟩, fun b hb => by
          have := hG _ (mem_cqize_disj (Classical.choose h).2 (mem_disj_rename hb))
          rw [holds_rename] at this
          refine (holds_ext_iff (hL _ (List.getElem_mem _) b hb) fun i hi => ?_).2 this
          rfl⟩⟩
    else none
  -- every valid assignment is the encoding of its decoding, on the variables
  have key : ∀ G hG, ∀ x ∈ (cqize L).vars, G x = Fenc (Φ G hG) x := by
    intro G hG x hx
    have hal : ∀ j < L.length, G (Nat.pair j 0) = D.venus ∨ G (Nat.pair j 0) = D.mars := by
      intro j hj
      have h1 := hG _ (mem_cqize_disj hj (mem_disj_planet j _))
      have h2 := hG _ (mem_cqize_disj hj (mem_disj_planet' j _))
      rw [holds_two] at h1 h2
      exact hpl _ h1 h2
    have hslot : ∀ j, ∀ hj : j < L.length, ∀ s < L[j].2, G (Nat.pair j 0) = D.venus →
        G (Nat.pair j (s + 1)) = D.venus := by
      intro j hj s hs h0
      have := hG _ (mem_cqize_disj hj (mem_disj_V hs))
      rw [holds_two] at this
      simp only [alien, Term.eval] at this
      rw [h0] at this
      exact hfog _ this
    have huniq : ∀ j < L.length, ∀ j' < L.length, G (Nat.pair j 0) = D.mars →
        G (Nat.pair j' 0) = D.mars → j = j' := by
      intro j hj j' hj' h h'
      by_contra hne
      have := hG _ (mem_cqize_clique (mem_clique hj hj' (Ne.symm hne)))
      rw [holds_two] at this
      simp only [alien, Term.eval] at this
      rw [h, h'] at this
      exact hmm this
    by_cases h : ∃ j : Fin L.length, G (Nat.pair j 0) = D.mars
    · obtain ⟨j0, g, hΦ, hc, hg⟩ : ∃ (j0 : Fin L.length) (g : Asg D (Um D) L[j0].1 L[j0].2),
          Φ G hG = some ⟨j0, g⟩ ∧ G (Nat.pair j0 0) = D.mars ∧
            ∀ s, (g.1 s).1 = G (Nat.pair j0 (s + 1)) :=
        ⟨_, _, dif_pos h, Classical.choose_spec h, fun s => rfl⟩
      rw [hΦ]
      rcases vars_cqize hL hx with ⟨j, hj, rfl⟩ | ⟨j, hj, s, hs, rfl⟩
      · rw [fenc_alien]
        split_ifs with e
        · rw [e]; exact hc
        · rcases hal j hj with h1 | h1
          · exact h1
          · exact absurd (huniq _ hj _ j0.2 h1 hc) e
      · rw [fenc_slot]
        split_ifs with e
        · subst e
          rw [ext_lt _ hs, hg]
        · apply hslot j hj s hs
          rcases hal j hj with h1 | h1
          · exact h1
          · exact absurd (huniq _ hj _ j0.2 h1 hc) e
    · have hΦ : Φ G hG = none := dif_neg h
      rw [hΦ, fenc_none]
      have hv : ∀ j < L.length, G (Nat.pair j 0) = D.venus := by
        intro j hj
        rcases hal j hj with h1 | h1
        · exact h1
        · exact absurd ⟨⟨j, hj⟩, h1⟩ h
      rcases vars_cqize hL hx with ⟨j, hj, rfl⟩ | ⟨j, hj, s, hs, rfl⟩
      · exact hv j hj
      · exact hslot j hj s hs (hv j hj)
  refine eval_le_of_inj Φ fun G G' hG hG' e x hx => ?_
  rw [key G hG x hx, key G' hG' x hx, e]

end Red
