import Proof.Interp

/-!
# The output structure: its strings, well-formedness and threshold

For a finite ordered CNF structure `A`, the strings of the interpreted structure are presented
by the words `S₀` and `S_C` of `MCSProof.Comb`, over the variable list `vars A` (the three
copies of `A`, in lexicographic order), mapped to symbol elements by `symE`.
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity SatOcc Spec

set_option linter.unusedSectionVars false

theorem flatten_map_single {α : Type} (l : List α) : (l.map fun a => [a]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem flatten_flatMap' {α β : Type} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap fun a => (f a).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_append, ih]

/-! ### A generic presentation lemma -/

section Generic

variable {M : Type} [Spec.L.Structure M]

theorem presents_of (t : M) (ps : List M) (f : M → M) (hpos : ∀ q, IsPos t q ↔ q ∈ ps)
    (hpw : ps.Pairwise fun a b => Spec.Lt a b) (hirr : ∀ q : M, ¬Spec.Lt q q)
    (hasym : ∀ q q' : M, Spec.Lt q q' → ¬Spec.Lt q' q)
    (hlab : ∀ q ∈ ps, ∀ s, Lab q s ↔ s = f q) : Presents t (ps.map f) := by
  have hlen : (ps.map f).length = ps.length := List.length_map _
  refine ⟨fun i => ps.get (Fin.cast hlen i), fun q => ?_, fun i j => ?_, fun i s => ?_⟩
  · rw [hpos, List.mem_iff_get]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hlen.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · constructor
    · intro h
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hij
      · subst hij
        exact absurd h (hirr _)
      · exact absurd (List.pairwise_iff_get.mp hpw (Fin.cast hlen j) (Fin.cast hlen i) hij)
          (hasym _ _ h)
    · intro hij
      exact List.pairwise_iff_get.mp hpw (Fin.cast hlen i) (Fin.cast hlen j) hij
  · rw [hlab _ (List.get_mem _ _)]
    simp

end Generic

/-! ### The variables -/

section Vars

variable (A : Type) [LinearOrder A] [Fintype A]

/-- The elements of `A`, in increasing order. -/
noncomputable def sortedA : List A := (Finset.univ : Finset A).sort (· ≤ ·)

/-- The variables: the three copies of `A`, in lexicographic order. -/
noncomputable def vars : List (Fin 3 × A) :=
  (List.finRange 3).flatMap fun c => (sortedA A).map fun a => (c, a)

variable {A}

theorem mem_sortedA (a : A) : a ∈ sortedA A := by simp [sortedA]

theorem mem_vars (x : Fin 3 × A) : x ∈ vars A := by
  simp [vars, mem_sortedA]

theorem pairwise_vars : (vars A).Pairwise vlt := by
  unfold vars
  rw [List.pairwise_flatMap]
  refine ⟨fun c _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (Finset.sortedLT_sort _).pairwise.imp fun h => Or.inr ⟨rfl, h⟩
  · exact (List.pairwise_lt_finRange 3).imp fun h x hx y hy => by
      simp only [List.mem_map] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, rfl⟩ := hy
      exact Or.inl h

theorem length_vars : (vars A).length = 3 * Fintype.card A := by
  simp [vars, sortedA, List.length_flatMap, Finset.length_sort]
  ring

theorem vars_ne_nil [Nonempty A] : vars A ≠ [] := by
  intro h
  have := mem_vars (A := A) (0, Classical.arbitrary A)
  rw [h] at this
  simp at this

/-- The first variable is `(0, min)`; every other one is in the tail. -/
theorem mem_tail_vars {j : Fin 3 × A} {rest : List (Fin 3 × A)} (h : vars A = j :: rest)
    (u : Fin 3 × A) : u ∈ rest ↔ ¬(u.1 = 0 ∧ ∀ b, u.2 ≤ b) := by
  have hpw := pairwise_vars (A := A)
  rw [h, List.pairwise_cons] at hpw
  have hj : ∀ x, x ≠ j → vlt j x := by
    intro x hx
    have := mem_vars x
    rw [h, List.mem_cons] at this
    exact hpw.1 x (this.resolve_left hx)
  have hfirst : j.1 = 0 ∧ ∀ b, j.2 ≤ b := by
    constructor
    · by_contra hne
      have := hj (0, j.2) (fun e => hne (congrArg Prod.fst e).symm)
      rcases this with h1 | ⟨h1, -⟩
      · exact absurd h1 (Fin.not_lt_zero _)
      · exact hne h1
    · intro b
      by_cases hb : (0, b) = j
      · rw [← hb]
      · rcases hj _ hb with h1 | ⟨-, h1⟩
        · exact absurd h1 (Fin.not_lt_zero _)
        · exact h1.le
  constructor
  · rintro hu ⟨h0, hmin⟩
    rcases hpw.1 u hu with h1 | ⟨-, h1⟩
    · rw [h0] at h1
      exact absurd h1 (Fin.not_lt_zero _)
    · exact absurd (hmin j.2) (not_le.mpr h1)
  · intro hu
    have := mem_vars u
    rw [h, List.mem_cons] at this
    rcases this with rfl | h'
    · exact absurd hfirst hu
    · exact h'

end Vars

/-! ### Clauses and positions -/

section Positions

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

open Classical in
/-- The clause of kind `k` and index `c`: the clause `c` of `A` on copy `0` if `k = 0`, the
unit clause `(k, c)` otherwise. -/
noncomputable def clauseOf (k : Fin 3) (c : A) : (Fin 3 × A) × Bool → Bool := fun l =>
  if k = 0 then decide (l.1.1 = 0 ∧ OccIn c l.1.2 l.2) else decide (l.1.1 = k ∧ l.1.2 = c ∧ l.2 = true)

theorem clauseOf_copy {k : Fin 3} {c : A} {l : (Fin 3 × A) × Bool} (h : clauseOf k c l = true) :
    l.1.1 = k := by
  unfold clauseOf at h
  by_cases hk : k = 0
  · simp only [hk, ite_true, decide_eq_true_eq] at h
    rw [hk]
    exact h.1
  · simp only [hk, ite_false, decide_eq_true_eq] at h
    exact h.1

/-- The literal position of a letter in the clause string `(k, c)`. -/
def litE (k : Fin 3) (c : A) (l : (Fin 3 × A) × Bool) : MA A := (Tg.lit k l.2, ![c, l.1.2, l.1.2])

/-- The position of a letter in the copy of `R` of the block `u` in the clause string
`(k, c)`. -/
def rposE (k : Fin 3) (c : A) (u : Fin 3 × A) (l : (Fin 3 × A) × Bool) : MA A :=
  (Tg.rpos k u.1 l.1.1 l.2, ![c, u.2, l.1.2])

/-- The literal positions of a block. -/
noncomputable def litPart (k : Fin 3) (c : A) (u : Fin 3 × A) : List (MA A) :=
  ((pair u).filter (clauseOf k c)).map (litE k c)

/-- The positions of the copy of `R` of a block. -/
def rPart (vs : List (Fin 3 × A)) (k : Fin 3) (c : A) (u : Fin 3 × A) : List (MA A) :=
  (RR vs).map (rposE k c u)

/-- The positions of the clause string `(k, c)`, in order. -/
noncomputable def PC (vs : List (Fin 3 × A)) (k : Fin 3) (c : A) : List (MA A) :=
  match vs with
  | [] => []
  | j :: rest => litPart k c j ++ rest.flatMap fun u => rPart (j :: rest) k c u ++ litPart k c u

/-- The label of a position. -/
def lblOf (q : MA A) : MA A :=
  match letter q with
  | some l => symE l
  | none => q

theorem letter_litE (k : Fin 3) (c : A) (l : (Fin 3 × A) × Bool) :
    letter (litE k c l) = some ((k, l.1.2), l.2) := rfl

theorem letter_rposE (k : Fin 3) (c : A) (u : Fin 3 × A) (l : (Fin 3 × A) × Bool) :
    letter (rposE k c u l) = some l := rfl

theorem letter_symE (l : (Fin 3 × A) × Bool) : letter (symE l) = some l := rfl

theorem lblOf_litE {k : Fin 3} {c : A} {l : (Fin 3 × A) × Bool} (h : l.1.1 = k) :
    lblOf (litE k c l) = symE l := by
  obtain ⟨⟨x, a⟩, p⟩ := l
  simp only at h
  subst h
  rfl

theorem PC_map_lblOf (vs : List (Fin 3 × A)) (k : Fin 3) (c : A) :
    (PC vs k c).map lblOf = (SC vs (clauseOf k c)).map symE := by
  have hlit : ∀ u, (litPart k c u).map lblOf = ((litU (clauseOf k c) u).flatten).map symE := by
    intro u
    simp only [litPart, litU, List.map_map]
    rw [flatten_map_single]
    refine List.map_congr_left fun l hl => ?_
    exact lblOf_litE (clauseOf_copy (List.mem_filter.mp hl).2)
  have hR : ∀ vs' u, (rPart vs' k c u).map lblOf = (RR vs').map symE := by
    intro vs' u
    simp only [rPart, List.map_map]
    rfl
  match vs with
  | [] => rfl
  | j :: rest =>
    simp only [PC, SC, units, List.flatten_append, List.map_append, hlit, List.map_flatMap,
      flatten_flatMap', List.flatten_cons, hR]

theorem key_litE (k : Fin 3) (c : A) (l : (Fin 3 × A) × Bool) :
    key (litE k c l) = ⟨(k, l.1.2), true, (0, l.1.2), l.2⟩ := rfl

theorem key_rposE (k : Fin 3) (c : A) (u : Fin 3 × A) (l : (Fin 3 × A) × Bool) :
    key (rposE k c u l) = ⟨u, false, l.1, l.2⟩ := rfl

theorem key_symE (l : (Fin 3 × A) × Bool) : key (symE l) = ⟨l.1, false, (0, l.1.2), l.2⟩ := rfl

theorem grp_litE (k : Fin 3) (c : A) (l : (Fin 3 × A) × Bool) :
    grp (litE k c l) = some (some (k, c)) := rfl

theorem grp_rposE (k : Fin 3) (c : A) (u : Fin 3 × A) (l : (Fin 3 × A) × Bool) :
    grp (rposE k c u l) = some (some (k, c)) := rfl

theorem grp_symE (l : (Fin 3 × A) × Bool) : grp (symE l) = some none := rfl

theorem lab_iff_of_letter {q : MA A} {l : (Fin 3 × A) × Bool} (h : letter q = some l)
    (s : MA A) : Lab q s ↔ s = lblOf q := by
  rw [lab_iff, h]
  simp [lblOf, h]

theorem pairwise_ltSem_of {ps : List (MA A)} {G : Option (Fin 3 × A)}
    (hg : ∀ q ∈ ps, grp q = some G) (h : ps.Pairwise fun x y => klt (key x) (key y)) :
    ps.Pairwise ltSem :=
  h.imp_of_mem fun hx hy hk => ⟨by rw [hg _ hx]; simp, by rw [hg _ hx, hg _ hy], hk⟩

theorem keyb_litPart {k : Fin 3} {c : A} {u : Fin 3 × A} {q : MA A} (hq : q ∈ litPart k c u) :
    (key q).b = u := by
  simp only [litPart, List.mem_map, List.mem_filter] at hq
  obtain ⟨l, ⟨hl, hC⟩, rfl⟩ := hq
  rw [key_litE, ← clauseOf_copy hC, ← mem_pair.mp hl]

theorem keyb_rPart {vs : List (Fin 3 × A)} {k : Fin 3} {c : A} {u : Fin 3 × A} {q : MA A}
    (hq : q ∈ rPart vs k c u) : (key q).b = u := by
  simp only [rPart, List.mem_map] at hq
  obtain ⟨l, -, rfl⟩ := hq
  rfl

theorem klt_of_blocks {X Y : List (MA A)} {u u' : Fin 3 × A} (hX : ∀ q ∈ X, (key q).b = u)
    (hY : ∀ q ∈ Y, (key q).b = u') (h : vlt u u') :
    ∀ q ∈ X, ∀ q' ∈ Y, klt (key q) (key q') := fun q hq q' hq' =>
  Or.inl (by rw [hX q hq, hY q' hq']; exact h)

theorem pairwise_litPart (k : Fin 3) (c : A) (u : Fin 3 × A) :
    (litPart k c u).Pairwise fun x y => klt (key x) (key y) := by
  unfold litPart
  rw [List.pairwise_map]
  refine List.Pairwise.sublist List.filter_sublist ?_
  simp [pair, key_litE, klt]

theorem pairwise_rPart {vs : List (Fin 3 × A)} (hvs : vs.Pairwise vlt) (k : Fin 3) (c : A)
    (u : Fin 3 × A) : (rPart vs k c u).Pairwise fun x y => klt (key x) (key y) := by
  unfold rPart
  rw [List.pairwise_map]
  exact (pairwise_RR hvs).imp fun h => Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩

theorem pairwise_PC {vs : List (Fin 3 × A)} (hvs : vs.Pairwise vlt) (k : Fin 3) (c : A) :
    (PC vs k c).Pairwise fun x y => klt (key x) (key y) := by
  match vs, hvs with
  | [], _ => exact List.Pairwise.nil
  | j :: rest, hvs =>
    have hvs' := List.pairwise_cons.mp hvs
    have hblock : ∀ u, ∀ q ∈ rPart (j :: rest) k c u ++ litPart k c u, (key q).b = u := by
      intro u q hq
      rcases List.mem_append.mp hq with h | h
      · exact keyb_rPart h
      · exact keyb_litPart h
    unfold PC
    rw [List.pairwise_append, List.pairwise_flatMap]
    refine ⟨pairwise_litPart k c j, ⟨fun u _ => ?_, hvs'.2.imp fun h => ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨pairwise_rPart hvs k c u, pairwise_litPart k c u, fun q hq q' hq' => ?_⟩
      refine Or.inr ⟨by rw [keyb_rPart hq, keyb_litPart hq'], Or.inl ⟨?_, ?_⟩⟩
      · simp only [rPart, List.mem_map] at hq
        obtain ⟨l, -, rfl⟩ := hq
        rfl
      · simp only [litPart, List.mem_map] at hq'
        obtain ⟨l, -, rfl⟩ := hq'
        rfl
    · exact klt_of_blocks (hblock _) (hblock _) h
    · intro q hq q' hq'
      obtain ⟨u, hu, hq'⟩ := List.mem_flatMap.mp hq'
      exact klt_of_blocks (fun _ h => keyb_litPart h) (hblock u) (hvs'.1 u hu) q hq q' hq'

theorem grp_PC {vs : List (Fin 3 × A)} {k : Fin 3} {c : A} :
    ∀ q ∈ PC vs k c, grp q = some (some (k, c)) := by
  have hlit : ∀ u, ∀ q ∈ litPart k c u, grp q = some (some (k, c)) := by
    intro u q hq
    simp only [litPart, List.mem_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    rfl
  have hR : ∀ vs' u, ∀ q ∈ rPart vs' k c u, grp q = some (some (k, c)) := by
    intro vs' u q hq
    simp only [rPart, List.mem_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    rfl
  match vs with
  | [] => simp [PC]
  | j :: rest =>
    intro q hq
    simp only [PC, List.mem_append, List.mem_flatMap] at hq
    rcases hq with hq | ⟨u, -, hq | hq⟩
    · exact hlit j q hq
    · exact hR _ u q hq
    · exact hlit u q hq

theorem letter_PC {vs : List (Fin 3 × A)} {k : Fin 3} {c : A} :
    ∀ q ∈ PC vs k c, ∃ l, letter q = some l := by
  have hlit : ∀ u, ∀ q ∈ litPart k c u, ∃ l, letter q = some l := by
    intro u q hq
    simp only [litPart, List.mem_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    exact ⟨_, rfl⟩
  have hR : ∀ vs' u, ∀ q ∈ rPart vs' k c u, ∃ l, letter q = some l := by
    intro vs' u q hq
    simp only [rPart, List.mem_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    exact ⟨_, rfl⟩
  match vs with
  | [] => simp [PC]
  | j :: rest =>
    intro q hq
    simp only [PC, List.mem_append, List.mem_flatMap] at hq
    rcases hq with hq | ⟨u, -, hq | hq⟩
    · exact hlit j q hq
    · exact hR _ u q hq
    · exact hlit u q hq

end Positions

section Mem

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The first variable `(0, min)`. -/
def IsFirst (u : Fin 3 × A) : Prop := u.1 = 0 ∧ ∀ b, u.2 ≤ b

theorem mem_PC_iff [Fintype A] [Nonempty A] (k : Fin 3) (c : A) (q : MA A) :
    q ∈ PC (vars A) k c ↔ (∃ l, clauseOf k c l = true ∧ q = litE k c l) ∨
      (∃ u : Fin 3 × A, ¬IsFirst u ∧ ∃ l, q = rposE k c u l) := by
  obtain ⟨j, rest, h⟩ : ∃ j rest, vars A = j :: rest := List.exists_cons_of_ne_nil vars_ne_nil
  have hall : ∀ x, x ∈ j :: rest := fun x => h ▸ mem_vars x
  have hlit : ∀ u l, l.1 = u → clauseOf k c l = true → litE k c l ∈ litPart k c u := by
    intro u l hu hC
    exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨mem_pair.mpr hu, hC⟩, rfl⟩
  rw [h]
  simp only [PC, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hq | ⟨u, hu, hq | hq⟩)
    · simp only [litPart, List.mem_map, List.mem_filter] at hq
      obtain ⟨l, ⟨-, hC⟩, rfl⟩ := hq
      exact Or.inl ⟨l, hC, rfl⟩
    · simp only [rPart, List.mem_map] at hq
      obtain ⟨l, -, rfl⟩ := hq
      exact Or.inr ⟨u, (mem_tail_vars h u).mp hu, l, rfl⟩
    · simp only [litPart, List.mem_map, List.mem_filter] at hq
      obtain ⟨l, ⟨-, hC⟩, rfl⟩ := hq
      exact Or.inl ⟨l, hC, rfl⟩
  · rintro (⟨l, hC, rfl⟩ | ⟨u, hu, l, rfl⟩)
    · rcases List.mem_cons.mp (hall l.1) with he | he
      · exact Or.inl (hlit j l he hC)
      · exact Or.inr ⟨l.1, he, Or.inr (hlit l.1 l rfl hC)⟩
    · refine Or.inr ⟨u, (mem_tail_vars h u).mpr hu, Or.inl ?_⟩
      exact List.mem_map.mpr ⟨l, mem_RR.mpr (hall _), rfl⟩

theorem posSem_strC_iff (k : Fin 3) (w : Fin 3 → A) (q : MA A) :
    posSem (Tg.strC k, w) q ↔ (∃ l, clauseOf k (w 0) l = true ∧ q = litE k (w 0) l) ∨
      (∃ u : Fin 3 × A, ¬IsFirst u ∧ ∃ l, q = rposE k (w 0) u l) := by
  obtain ⟨t, uu⟩ := q
  cases t with
  | lit k' p =>
    simp only [posSem, litE, rposE, Prod.mk.injEq, reduceCtorEq, false_and, exists_false,
      and_false, or_false, Tg.lit.injEq]
    constructor
    · rintro ⟨rfl, h0, h⟩
      refine ⟨((k', uu 1), p), ?_, ⟨rfl, rfl⟩, ?_⟩
      · unfold clauseOf
        split_ifs at h ⊢ with hk
        · simp [hk, ← h0, h.1]
        · simp only [decide_eq_true_eq, true_and]
          exact ⟨h.2.1.trans h0, h.1⟩
      · rw [fun3_eq]
        split_ifs at h
        · simp [h0, h.2]
        · simp [h0, h.2.1, h.2.2]
    · rintro ⟨l, hC, ⟨rfl, rfl⟩, rfl⟩
      have hk := clauseOf_copy hC
      refine ⟨hk.symm ▸ rfl, rfl, ?_⟩
      unfold clauseOf at hC
      split_ifs at hC ⊢ with h0
      · simp only [decide_eq_true_eq] at hC
        simp [hC.2]
      · simp only [decide_eq_true_eq] at hC
        simp [hC.2.1, hC.2.2]
  | rpos k' cu ck p =>
    simp only [posSem, litE, rposE, Prod.mk.injEq, reduceCtorEq, false_and, exists_false,
      and_false, false_or, Tg.rpos.injEq]
    constructor
    · rintro ⟨rfl, h0, h1⟩
      refine ⟨(cu, uu 1), h1, ((ck, uu 2), p), ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [fun3_eq]
      simp [h0]
    · rintro ⟨u, hu, l, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl, hu⟩
  | _ => simp [posSem, litE, rposE]

theorem posSem_str0_iff [Fintype A] (w : Fin 3 → A) (q : MA A) :
    posSem (Tg.str0, w) q ↔ q ∈ (S0 (vars A)).map symE := by
  obtain ⟨t, uu⟩ := q
  simp only [List.mem_map, mem_S0]
  cases t with
  | sym c p =>
    simp only [posSem, Canon, symE, Prod.mk.injEq, Tg.sym.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨((c, uu 0), p), mem_vars _, ⟨rfl, rfl⟩, ?_⟩
      rw [fun3_eq]
      simp [h1, h2]
    · rintro ⟨l, -, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  | _ => simp [posSem, symE]

end Mem

/-! ### Well-formedness -/

section WF

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

theorem ltSem_irrefl (x : MA A) : ¬ltSem x x := fun h => klt_irrefl _ h.2.2

theorem ltSem_trans {x y z : MA A} (h : ltSem x y) (h' : ltSem y z) : ltSem x z :=
  ⟨h.1, h.2.1.trans h'.2.1, klt_trans h.2.2 h'.2.2⟩

theorem ltSem_asymm {x y : MA A} (h : ltSem x y) : ¬ltSem y x := fun h' => klt_asymm h.2.2 h'.2.2

/-- The group of the positions of a string element. -/
def strGrp : MA A → Option (Option (Fin 3 × A))
  | (.str0, _) => some none
  | (.strC k, w) => some (some (k, w 0))
  | _ => none

theorem grp_of_posSem {t q : MA A} (h : posSem t q) : grp q = strGrp t ∧ strGrp t ≠ none := by
  obtain ⟨t, w⟩ := t
  obtain ⟨t', u⟩ := q
  cases t <;> cases t' <;> simp_all [posSem, grp, strGrp]

theorem letter_of_posSem {t q : MA A} (h : posSem t q) : ∃ l, letter q = some l := by
  obtain ⟨t, w⟩ := t
  obtain ⟨t', u⟩ := q
  cases t <;> cases t' <;> simp_all [posSem, letter, symLetter]

theorem key_inj_of_posSem {t q q' : MA A} (h : posSem t q) (h' : posSem t q')
    (hk : key q = key q') : q = q' := by
  obtain ⟨t, w⟩ := t
  obtain ⟨t1, u⟩ := q
  obtain ⟨t2, u'⟩ := q'
  cases t <;> cases t1 <;> cases t2 <;>
    simp only [posSem, key, skey, evalKey, Key.mk.injEq, Prod.mk.injEq, Canon] at h h' hk ⊢ <;>
    simp_all [fun3_eq]
  obtain ⟨h0, h⟩ := h
  obtain ⟨-, h0', h'⟩ := h'
  obtain ⟨⟨-, h1⟩, -, -⟩ := hk
  split_ifs at h h'
  · rw [h.2, h'.2]
  · rw [h.2.2, h'.2.2, h0, h0']

theorem posSem_str0_of_symSem {q : MA A} (w : Fin 3 → A) (h : symSem q) :
    posSem (Tg.str0, w) q := by
  obtain ⟨t, u⟩ := q
  cases t <;> simp_all [symSem, posSem]

theorem total_of_posSem {t p q : MA A} (hp : posSem t p) (hq : posSem t q) :
    ltSem p q ∨ p = q ∨ ltSem q p := by
  obtain ⟨hg, hne⟩ := grp_of_posSem hp
  obtain ⟨hg', -⟩ := grp_of_posSem hq
  rcases klt_trichotomy (key p) (key q) with h | h | h
  · exact Or.inl ⟨by rw [hg]; exact hne, by rw [hg, hg'], h⟩
  · exact Or.inr (Or.inl (key_inj_of_posSem hp hq h))
  · exact Or.inr (Or.inr ⟨by rw [hg']; exact hne, by rw [hg, hg'], h⟩)

/-- The interpreted structure is well-formed. -/
theorem wf_MA : WF (MA A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t p _ _ h
    rw [lt_iff] at h
    exact ltSem_irrefl _ h
  · intro t p q r _ _ _ _ h1 h2
    rw [lt_iff] at *
    exact ltSem_trans h1 h2
  · intro t p q _ hp hq
    rw [isPos_iff] at hp hq
    rw [lt_iff, lt_iff]
    exact total_of_posSem hp hq
  · intro t p _ hp
    rw [isPos_iff] at hp
    obtain ⟨l, hl⟩ := letter_of_posSem hp
    refine ⟨symE l, (lab_iff _ _).mpr ⟨l, hl, rfl⟩, fun s hs => ?_⟩
    obtain ⟨l', hl', rfl⟩ := (lab_iff _ _).mp hs
    rw [hl, Option.some.injEq] at hl'
    rw [hl']
  · intro p s h
    obtain ⟨l, -, rfl⟩ := (lab_iff _ _).mp h
    rw [isSym_iff]
    exact ⟨rfl, rfl⟩
  · intro j _ h
    rw [bitLt_iff] at h
    exact ltSem_irrefl _ h
  · intro j j' j'' _ _ _ h1 h2
    rw [bitLt_iff] at *
    exact ltSem_trans h1 h2
  · intro j j' hj hj'
    rw [isBpos_iff] at hj hj'
    rw [bitLt_iff, bitLt_iff]
    exact total_of_posSem (posSem_str0_of_symSem j.2 hj) (posSem_str0_of_symSem j.2 hj')
  · intro s s' hs _ hne
    refine ⟨s, (isBpos_iff s).mpr ((isSym_iff s).mp hs), fun h => hne ?_⟩
    exact ((bit_iff s' s).mp (h.mp ((bit_iff s s).mpr rfl))).symm

end WF

/-! ### The words of the strings -/

section Strings

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The word of a string element. -/
noncomputable def word : MA A → List (MA A)
  | (.str0, _) => (S0 (vars A)).map symE
  | (.strC k, w) => (SC (vars A) (clauseOf k (w 0))).map symE
  | _ => []

theorem pairwise_Lt_of {ps : List (MA A)} (h : ps.Pairwise ltSem) :
    ps.Pairwise fun a b => Spec.Lt a b :=
  h.imp fun h => (lt_iff _ _).mpr h

theorem presents_word (t : MA A) (ht : IsStr t) : Presents t (word t) := by
  have hirr : ∀ q : MA A, ¬Spec.Lt q q := fun q h => ltSem_irrefl q ((lt_iff _ _).mp h)
  have hasym : ∀ q q' : MA A, Spec.Lt q q' → ¬Spec.Lt q' q := fun q q' h h' =>
    ltSem_asymm ((lt_iff _ _).mp h) ((lt_iff _ _).mp h')
  obtain ⟨t, w⟩ := t
  rw [isStr_iff] at ht
  cases t with
  | str0 =>
    have hw : word (Tg.str0, w) = ((S0 (vars A)).map symE).map lblOf := by
      rw [List.map_map]
      rfl
    rw [hw]
    refine presents_of _ _ _ (fun q => by rw [isPos_iff, posSem_str0_iff]) ?_ hirr hasym ?_
    · refine pairwise_Lt_of (pairwise_ltSem_of (G := none) ?_ ?_)
      · intro q hq
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
        rfl
      · rw [List.pairwise_map]
        refine (pairwise_S0 pairwise_vars).imp fun h => ?_
        rcases h with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inr ⟨rfl, Or.inr ⟨by rw [key_symE, key_symE, h1], h2, h3⟩⟩⟩
    · intro q hq s
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
      exact lab_iff_of_letter (letter_symE l) s
  | strC k =>
    have hw : word (Tg.strC k, w) = (PC (vars A) k (w 0)).map lblOf := by
      rw [PC_map_lblOf]
      rfl
    rw [hw]
    refine presents_of _ _ _ (fun q => by rw [isPos_iff, posSem_strC_iff, mem_PC_iff]) ?_ hirr
      hasym ?_
    · exact pairwise_Lt_of (pairwise_ltSem_of grp_PC (pairwise_PC pairwise_vars k (w 0)))
    · intro q hq s
      obtain ⟨l, hl⟩ := letter_PC q hq
      exact lab_iff_of_letter hl s
  | _ => simp [strSem] at ht

/-- Reading a symbol element back as a letter. -/
def decL : MA A → (Fin 3 × A) × Bool
  | (.sym c p, w) => ((c, w 0), p)
  | (_, w) => ((0, w 0), false)

theorem decL_symE (l : (Fin 3 × A) × Bool) : decL (symE l) = l := rfl

theorem map_decL_symE (X : List ((Fin 3 × A) × Bool)) : (X.map symE).map decL = X := by
  rw [List.map_map]
  exact List.map_id'' decL_symE X

/-- The clauses of the output instance. -/
def cls (A : Type) [Language.sat.Structure A] [LinearOrder A] :
    Set ((Fin 3 × A) × Bool → Bool) :=
  {C | ∃ k c, (k = 0 → IsCl c) ∧ C = clauseOf k c}

theorem min_exists : ∃ m : A, ∀ b, m ≤ b :=
  ⟨Finset.univ.min' Finset.univ_nonempty, fun _ => Finset.min'_le _ _ (Finset.mem_univ _)⟩

theorem image_words :
    (List.map decL) '' {w | ∃ t : MA A, IsStr t ∧ word t = w} =
      insert (S0 (vars A)) (SC (vars A) '' cls A) := by
  obtain ⟨m, -⟩ := min_exists (A := A)
  ext X
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, cls]
  constructor
  · rintro ⟨_, ⟨⟨t, w⟩, ht, rfl⟩, rfl⟩
    rw [isStr_iff] at ht
    cases t with
    | str0 => exact Or.inl (map_decL_symE _)
    | strC k =>
      exact Or.inr ⟨clauseOf k (w 0), ⟨k, w 0, ht, rfl⟩, (map_decL_symE _).symm⟩
    | _ => simp [strSem] at ht
  · rintro (rfl | ⟨C, ⟨k, c, hk, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨(Tg.str0, fun _ => m), by simp [isStr_iff, strSem], rfl⟩, map_decL_symE _⟩
    · exact ⟨_, ⟨(Tg.strC k, fun _ => c), by simpa [isStr_iff, strSem] using hk, rfl⟩,
        map_decL_symE _⟩

theorem thrCard_MA : thrCard (MA A) = 3 * Fintype.card A + 1 := by
  obtain ⟨m, hm⟩ := min_exists (A := A)
  let F : (Fin 3 × A) ⊕ Unit → MA A := fun x =>
    match x with
    | .inl (c, a) => symE ((c, a), true)
    | .inr _ => (Tg.thrX, fun _ => m)
  have hF : Function.Injective F := by
    rintro (⟨c, a⟩ | _) (⟨c', a'⟩ | _) h <;> simp [F, symE] at h ⊢
    · obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, congrFun h 0⟩
  have hset : {c : MA A | IsThr c} = Set.range F := by
    ext ⟨t, w⟩
    simp only [Set.mem_ofPred_eq, isThr_iff, Set.mem_range]
    constructor
    · intro h
      cases t with
      | sym c p =>
        cases p
        · simp [thrSem] at h
        · refine ⟨.inl (c, w 0), ?_⟩
          simp only [F, symE, Prod.mk.injEq, true_and]
          rw [fun3_eq]
          exact ⟨rfl, h.1.symm, h.2.symm⟩
      | thrX =>
        refine ⟨.inr (), ?_⟩
        simp only [F, Prod.mk.injEq, true_and]
        rw [fun3_eq]
        exact ⟨le_antisymm (hm _) (h.1 m), le_antisymm (hm _) (h.2.1 m),
          le_antisymm (hm _) (h.2.2 m)⟩
      | _ => simp [thrSem] at h
    · rintro ⟨(⟨c, a⟩ | _), h⟩
      · simp only [F, symE, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp only [F, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm, hm, hm⟩
  rw [thrCard, hset, Set.ncard_range_of_injective hF, Nat.card_eq_fintype_card]
  simp

theorem sat_iff :
    (∃ f : Fin 3 × A → Bool, ∀ C ∈ cls A, ∃ j ∈ vars A, C (j, f j) = true) ↔
      DescriptiveComplexity.Satisfiable A := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => f (0, x) = true, fun c hc => ?_⟩
    obtain ⟨⟨cj, x⟩, -, hj⟩ := hf (clauseOf 0 c) ⟨0, c, fun _ => hc, rfl⟩
    simp only [clauseOf, ite_true, decide_eq_true_eq] at hj
    obtain ⟨rfl, hocc⟩ := hj
    refine ⟨x, ?_⟩
    cases hfx : f (0, x)
    · rw [hfx] at hocc
      exact Or.inr ⟨hocc.2, by simp [hfx]⟩
    · rw [hfx] at hocc
      exact Or.inl ⟨hocc.2, hfx⟩
  · rintro ⟨ν, hν⟩
    refine ⟨fun y => if y.1 = 0 then decide (ν y.2) else true, ?_⟩
    rintro C ⟨k, c, hk, rfl⟩
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨x, hx⟩ := hν c (hk rfl)
      refine ⟨(0, x), mem_vars _, ?_⟩
      simp only [clauseOf, ite_true, decide_eq_true_eq, true_and]
      rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
      · simp only [hx, decide_true]
        exact ⟨hk rfl, hp⟩
      · simp only [hx, decide_false]
        exact ⟨hk rfl, hn⟩
    · refine ⟨(k, c), mem_vars _, ?_⟩
      simp [clauseOf, h0]

theorem length_S0 {V : Type} [DecidableEq V] (vs : List V) : (S0 vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons j vs ih =>
    simp only [S0, List.flatMap_cons, List.length_append] at ih ⊢
    simp [pair, ih]
    ring

theorem mem_word {t : MA A} {a : MA A} (h : a ∈ word t) : ∃ l, a = symE l := by
  obtain ⟨t, w⟩ := t
  cases t <;> simp only [word, List.mem_map, List.not_mem_nil] at h
  all_goals obtain ⟨l, -, rfl⟩ := h; exact ⟨l, rfl⟩

theorem hgood : ∀ i ∈ vars A, ∃ C ∈ cls A, (∀ p, C (i, p) = false) ∧
    ∀ j, C (j, true) = false ∨ C (j, false) = false := by
  rintro ⟨c, x⟩ -
  obtain ⟨k, hk0, hkc⟩ : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ c := by
    by_cases h : c = 1
    · exact ⟨2, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, Ne.symm h⟩
  refine ⟨clauseOf k x, ⟨k, x, fun h => absurd h hk0, rfl⟩, fun p => ?_, fun j => Or.inr ?_⟩
  · simp [clauseOf, hk0, Ne.symm hkc]
  · simp [clauseOf, hk0]

/-- The interpreted structure is a yes-instance iff the CNF is satisfiable. -/
theorem holds_MA : Spec.Holds (MA A) ↔ DescriptiveComplexity.Satisfiable A := by
  obtain ⟨m, -⟩ := min_exists (A := A)
  have hstr0 : IsStr ((Tg.str0, fun _ => m) : MA A) := by simp [isStr_iff, strSem]
  rw [holds_iff_words word presents_word, thrCard_MA]
  have hne : {w | ∃ t : MA A, IsStr t ∧ word t = w}.Nonempty := ⟨_, _, hstr0, rfl⟩
  have hinj : Set.InjOn decL {a | ∃ w ∈ {w | ∃ t : MA A, IsStr t ∧ word t = w}, a ∈ w} := by
    rintro a ⟨_, ⟨t, -, rfl⟩, ha⟩ b ⟨_, ⟨t', -, rfl⟩, hb⟩ hab
    obtain ⟨l, rfl⟩ := mem_word ha
    obtain ⟨l', rfl⟩ := mem_word hb
    rw [decL_symE, decL_symE] at hab
    rw [hab]
  have hlen := length_vars (A := A)
  rw [countGe_map decL _ hne hinj, image_words,
    show 3 * Fintype.card A + 1 = (vars A).length + 1 by omega,
    countGe_iff_sat vlt_irrefl (fun _ _ h => vlt_asymm h) pairwise_vars vars_ne_nil (cls A) hgood,
    sat_iff]
  refine and_iff_right (Or.inr ⟨_, hstr0, ?_⟩)
  simp only [word, List.length_map, length_S0]
  omega

end Strings

end MCSProof
