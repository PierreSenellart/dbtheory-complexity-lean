import Proof.Defs
import Proof.Hom

/-!
# Violation counts of pieces
-/

open Problem

namespace Red

open Classical

noncomputable instance strFintype (D : Str) : Fintype D.Dom := Fintype.ofFinite _

variable (D : Str) (U : D.Dom → Prop)

/-- All atoms of `P` hold under the assignment `g`. -/
def HA {K : ℕ} (P : CQ) (g : Fin K → {a // U a}) : Prop :=
  ∀ a ∈ P, a.Holds D (ext fun i => (g i).1)

/-- One atom holds. -/
def H1 {K : ℕ} (X : Atom) (g : Fin K → {a // U a}) : Prop :=
  X.Holds D (ext fun i => (g i).1)

noncomputable def degCount (s n : ℕ) (h : Fin n → {a // U a}) : ℕ :=
  Nat.card {u : {a // U a} // D.rel s (List.ofFn (fun i => (h i).1) ++ [u.1])}

def fsq (d : ℕ) : ℕ := d * d + 1 - 2 * d

noncomputable def viol : Piece → ℕ
  | .p0 P K => Nat.card {g : Fin K → {a // U a} // HA D U P g}
  | .p1 P X K => Nat.card {g : Fin K → {a // U a} // HA D U P g ∧ ¬ H1 D U X g}
  | .p2 P X Y K =>
    Nat.card {g : Fin K → {a // U a} // HA D U P g ∧ ¬ H1 D U X g ∧ ¬ H1 D U Y g}
  | .deg s n => ∑ h : Fin n → {a // U a}, fsq (degCount D U s n h)

/-- `z` witnesses a violation of the piece in its slice. -/
def Bad : Piece → {a // U a} → Prop
  | .p0 P K, z => ∃ g : Fin K → {a // U a}, (∃ h : 0 < K, g ⟨0, h⟩ = z) ∧ HA D U P g
  | .p1 P X K, z => ∃ g : Fin K → {a // U a}, (∃ h : 0 < K, g ⟨0, h⟩ = z) ∧
      HA D U P g ∧ ¬ H1 D U X g
  | .p2 P X Y K, z => ∃ g : Fin K → {a // U a}, (∃ h : 0 < K, g ⟨0, h⟩ = z) ∧
      HA D U P g ∧ ¬ H1 D U X g ∧ ¬ H1 D U Y g
  | .deg s n, z => ∃ h : Fin n → {a // U a}, (∃ hn : 0 < n, h ⟨0, hn⟩ = z) ∧
      degCount D U s n h ≠ 1

/-! ### Elementary counting -/

theorem card_split {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬ q x} := by
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]; tauto
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto

theorem card_congr_iff {α : Type*} {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    Nat.card {x // p x} = Nat.card {x // q x} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

theorem card_ie2 {α : Type*} [Finite α] (A X Y : α → Prop) :
    Nat.card {x // A x} + Nat.card {x // A x ∧ X x ∧ Y x} =
      Nat.card {x // A x ∧ X x} + Nat.card {x // A x ∧ Y x} +
        Nat.card {x // A x ∧ ¬ X x ∧ ¬ Y x} := by
  have h1 := card_split A X
  have h2 := card_split (fun x => A x ∧ ¬ X x) Y
  have h3 := card_split (fun x => A x ∧ Y x) X
  have e1 : Nat.card {x // (A x ∧ ¬ X x) ∧ Y x} = Nat.card {x // (A x ∧ Y x) ∧ ¬ X x} :=
    card_congr_iff fun x => by tauto
  have e2 : Nat.card {x // (A x ∧ ¬ X x) ∧ ¬ Y x} = Nat.card {x // A x ∧ ¬ X x ∧ ¬ Y x} :=
    card_congr_iff fun x => by tauto
  have e3 : Nat.card {x // (A x ∧ Y x) ∧ X x} = Nat.card {x // A x ∧ X x ∧ Y x} :=
    card_congr_iff fun x => by tauto
  omega

theorem sum_snoc {β : Type*} [Fintype β] {n : ℕ} (f : (Fin n → β) → β → ℕ) :
    ∑ g : Fin (n + 1) → β, f (Fin.init g) (g (Fin.last n)) =
      ∑ h : Fin n → β, ∑ u : β, f h u := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun g => (Fin.init g, g (Fin.last n))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun g => by simp
      right_inv := fun p => by simp } _ _ fun g => rfl

theorem card_snoc {β : Type*} [Fintype β] {n : ℕ} (Q : (Fin n → β) → β → Prop) :
    Nat.card {g : Fin (n + 1) → β // Q (Fin.init g) (g (Fin.last n))} =
      ∑ h : Fin n → β, Nat.card {u // Q h u} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact sum_snoc (fun h u => if Q h u then 1 else 0)

theorem map_range_eq_ofFn {α : Type*} (σ : ℕ → α) (n : ℕ) :
    (List.range n).map σ = List.ofFn fun i : Fin n => σ i := by
  apply List.ext_getElem <;> simp

theorem map_tup (σ : ℕ → D.Dom) (n : ℕ) :
    (tup n).map (Term.eval D σ) = List.ofFn fun i : Fin n => σ i := by
  rw [tup, List.map_map]
  exact map_range_eq_ofFn _ _

/-! ### The identities -/

theorem holds_degAt {n : ℕ} (g : Fin (n + 1) → {a // U a}) (s : ℕ) :
    (degAt s n).Holds D (ext fun i => (g i).1) ↔
      D.rel s (List.ofFn (fun i => (Fin.init g i).1) ++ [(g (Fin.last n)).1]) := by
  unfold Atom.Holds degAt
  simp only [List.map_append, map_tup, List.map_cons, List.map_nil, Term.eval]
  rw [ext_lt _ (by omega : n < n + 1)]
  have : (List.ofFn fun i : Fin n => ext (fun i => (g i).1) (i : ℕ)) =
      List.ofFn fun i => (Fin.init g i).1 := by
    congr 1; funext i; rw [ext_lt _ (by omega)]; rfl
  rw [this]; rfl

theorem holds_degAt2 {n : ℕ} (g : Fin (n + 2) → {a // U a}) (s : ℕ) :
    (degAt s n).Holds D (ext fun i => (g i).1) ↔
      D.rel s (List.ofFn (fun i => (Fin.init (Fin.init g) i).1) ++
        [(Fin.init g (Fin.last n)).1]) := by
  unfold Atom.Holds degAt
  simp only [List.map_append, map_tup, List.map_cons, List.map_nil, Term.eval]
  rw [ext_lt _ (by omega : n < n + 2)]
  have : (List.ofFn fun i : Fin n => ext (fun i => (g i).1) (i : ℕ)) =
      List.ofFn fun i => (Fin.init (Fin.init g) i).1 := by
    congr 1; funext i; rw [ext_lt _ (by omega)]; rfl
  rw [this]; rfl

theorem holds_degAt'2 {n : ℕ} (g : Fin (n + 2) → {a // U a}) (s : ℕ) :
    (degAt' s n).Holds D (ext fun i => (g i).1) ↔
      D.rel s (List.ofFn (fun i => (Fin.init (Fin.init g) i).1) ++
        [(g (Fin.last (n + 1))).1]) := by
  unfold Atom.Holds degAt'
  simp only [List.map_append, map_tup, List.map_cons, List.map_nil, Term.eval]
  rw [ext_lt _ (by omega : n + 1 < n + 2)]
  have : (List.ofFn fun i : Fin n => ext (fun i => (g i).1) (i : ℕ)) =
      List.ofFn fun i => (Fin.init (Fin.init g) i).1 := by
    congr 1; funext i; rw [ext_lt _ (by omega)]; rfl
  rw [this]; rfl

theorem cnt_degAt (s n : ℕ) :
    cnt D U [degAt s n] (n + 1) = ∑ h : Fin n → {a // U a}, degCount D U s n h := by
  unfold cnt Asg degCount
  rw [← card_snoc (fun h (u : {a // U a}) => D.rel s (List.ofFn (fun i => (h i).1) ++ [u.1]))]
  exact card_congr_iff fun g => by simp [holds_degAt]

theorem cnt_nil (n : ℕ) : cnt D U [] n = ∑ _h : Fin n → {a // U a}, 1 := by
  unfold cnt Asg
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_true]

theorem sum_card_and {β : Type*} [Fintype β] (A : β → Prop) [DecidablePred A] :
    ∑ u, (Finset.univ.filter fun u' => A u ∧ A u').card =
      (Finset.univ.filter A).card * (Finset.univ.filter A).card := by
  have : ∀ u, (Finset.univ.filter fun u' => A u ∧ A u').card =
      if A u then (Finset.univ.filter A).card else 0 := by
    intro u; split_ifs with hu <;> simp [hu]
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

theorem cnt_degAt2 (s n : ℕ) :
    cnt D U [degAt s n, degAt' s n] (n + 2) =
      ∑ h : Fin n → {a // U a}, degCount D U s n h * degCount D U s n h := by
  unfold cnt Asg
  have e : ∀ g : Fin (n + 2) → {a // U a},
      (∀ a ∈ [degAt s n, degAt' s n], a.Holds D (ext fun i => (g i).1)) ↔
      (fun (h : Fin (n + 1) → {a // U a}) (u : {a // U a}) =>
        D.rel s (List.ofFn (fun i => (Fin.init h i).1) ++ [(h (Fin.last n)).1]) ∧
        D.rel s (List.ofFn (fun i => (Fin.init h i).1) ++ [u.1])) (Fin.init g)
        (g (Fin.last (n + 1))) := by
    intro g
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [holds_degAt2, holds_degAt'2]
  rw [card_congr_iff e, card_snoc (fun (h : Fin (n + 1) → {a // U a}) (u : {a // U a}) =>
        D.rel s (List.ofFn (fun i => (Fin.init h i).1) ++ [(h (Fin.last n)).1]) ∧
        D.rel s (List.ofFn (fun i => (Fin.init h i).1) ++ [u.1]))]
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sum_snoc (fun (h : Fin n → {a // U a}) (u : {a // U a}) =>
      (Finset.univ.filter fun u' : {a // U a} =>
      D.rel s (List.ofFn (fun i => (h i).1) ++ [u.1]) ∧
      D.rel s (List.ofFn (fun i => (h i).1) ++ [u'.1])).card)]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold degCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert sum_card_and (fun u : {a // U a} => D.rel s (List.ofFn (fun i => (h i).1) ++ [u.1]))

theorem fsq_spec (d : ℕ) : d * d + 1 = 2 * d + fsq d := by
  unfold fsq
  have : 2 * d ≤ d * d + 1 := by
    rcases d with _ | d
    · simp
    · nlinarith
  omega

theorem fsq_pos {d : ℕ} (h : d ≠ 1) : 1 ≤ fsq d := by
  unfold fsq
  rcases d with _ | _ | d
  · simp
  · exact absurd rfl h
  · apply Nat.le_sub_of_add_le; nlinarith

theorem fsq_eq_zero {d : ℕ} (h : fsq d = 0) : d = 1 := by
  by_contra h'
  have := fsq_pos h'
  omega

/-- The identity of a piece: positive part = negative part + violations. -/
theorem piece_identity (p : Piece) :
    cntL D U p.pos = cntL D U p.neg + viol D U p := by
  cases p with
  | p0 P K => simp [Piece.pos, Piece.neg, cntL, viol, cnt, Asg, HA]
  | p1 P X K =>
    simp only [Piece.pos, Piece.neg, cntL, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, viol, cnt, Asg]
    rw [card_split _ (fun g : Fin K → {a // U a} => H1 D U X g)]
    congr 1
    refine card_congr_iff fun g => ?_
    simp [H1, or_imp, forall_and]
  | p2 P X Y K =>
    simp only [Piece.pos, Piece.neg, cntL, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, viol, cnt, Asg]
    have := card_ie2 (fun g : Fin K → {a // U a} => HA D U P g) (H1 D U X) (H1 D U Y)
    have e1 : Nat.card {g : Fin K → {a // U a} //
        ∀ a ∈ P ++ [X, Y], a.Holds D (ext fun i => (g i).1)} =
        Nat.card {g // HA D U P g ∧ H1 D U X g ∧ H1 D U Y g} :=
      card_congr_iff fun g => by simp [HA, H1, or_imp, forall_and]
    have e2 : Nat.card {g : Fin K → {a // U a} //
        ∀ a ∈ P ++ [X], a.Holds D (ext fun i => (g i).1)} =
        Nat.card {g // HA D U P g ∧ H1 D U X g} :=
      card_congr_iff fun g => by simp [HA, H1, or_imp, forall_and]
    have e3 : Nat.card {g : Fin K → {a // U a} //
        ∀ a ∈ P ++ [Y], a.Holds D (ext fun i => (g i).1)} =
        Nat.card {g // HA D U P g ∧ H1 D U Y g} :=
      card_congr_iff fun g => by simp [HA, H1, or_imp, forall_and]
    have e0 : Nat.card {g : Fin K → {a // U a} //
        ∀ a ∈ P, a.Holds D (ext fun i => (g i).1)} =
        Nat.card {g // HA D U P g} := rfl
    rw [e0, e1, e2, e3]
    omega
  | deg s n =>
    simp only [Piece.pos, Piece.neg, cntL, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, viol]
    rw [cnt_degAt2, cnt_nil, cnt_degAt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    have := fsq_spec (degCount D U s n h)
    omega

/-- Total identity. -/
theorem total_identity (L : List Piece) :
    cntL D U (L.flatMap Piece.pos) = cntL D U (L.flatMap Piece.neg) +
      (L.map (viol D U)).sum := by
  induction L with
  | nil => simp [cntL]
  | cons p L ih =>
    simp only [List.flatMap_cons, cntL_append, List.map_cons, List.sum_cons, ih,
      piece_identity D U p]
    omega

/-! ### Bad slices are counted -/

theorem card_bad_le (p : Piece) : Nat.card {z // Bad D U p z} ≤ viol D U p := by
  cases p with
  | p0 P K =>
    refine Nat.card_le_card_of_injective
      (fun z => ⟨Classical.choose z.2, (Classical.choose_spec z.2).2⟩) fun z z' e => ?_
    have h1 := (Classical.choose_spec z.2).1
    have h2 := (Classical.choose_spec z'.2).1
    obtain ⟨k, hk⟩ := h1
    obtain ⟨k', hk'⟩ := h2
    apply Subtype.ext
    have := congrArg (fun g => g.1 ⟨0, k⟩) e
    simp only at this
    rw [hk, hk'] at this
    exact this
  | p1 P X K =>
    refine Nat.card_le_card_of_injective
      (fun z => ⟨Classical.choose z.2, (Classical.choose_spec z.2).2⟩) fun z z' e => ?_
    obtain ⟨k, hk⟩ := (Classical.choose_spec z.2).1
    obtain ⟨k', hk'⟩ := (Classical.choose_spec z'.2).1
    apply Subtype.ext
    have := congrArg (fun g => g.1 ⟨0, k⟩) e
    simp only at this
    rw [hk, hk'] at this
    exact this
  | p2 P X Y K =>
    refine Nat.card_le_card_of_injective
      (fun z => ⟨Classical.choose z.2, (Classical.choose_spec z.2).2⟩) fun z z' e => ?_
    obtain ⟨k, hk⟩ := (Classical.choose_spec z.2).1
    obtain ⟨k', hk'⟩ := (Classical.choose_spec z'.2).1
    apply Subtype.ext
    have := congrArg (fun g => g.1 ⟨0, k⟩) e
    simp only at this
    rw [hk, hk'] at this
    exact this
  | deg s n =>
    have h1 : Nat.card {z // Bad D U (.deg s n) z} ≤
        Nat.card {h : Fin n → {a // U a} // degCount D U s n h ≠ 1} := by
      refine Nat.card_le_card_of_injective
        (fun z => ⟨Classical.choose z.2, (Classical.choose_spec z.2).2⟩) fun z z' e => ?_
      obtain ⟨k, hk⟩ := (Classical.choose_spec z.2).1
      obtain ⟨k', hk'⟩ := (Classical.choose_spec z'.2).1
      apply Subtype.ext
      have := congrArg (fun g => g.1 ⟨0, k⟩) e
      simp only at this
      rw [hk, hk'] at this
      exact this
    refine h1.trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun h _ => ?_
    split_ifs with hh
    · exact fsq_pos hh
    · exact Nat.zero_le _

theorem card_le_viol_of_bad (L : List Piece) (H : ∀ z : {a // U a}, ∃ p ∈ L, Bad D U p z) :
    Nat.card {a // U a} ≤ (L.map (viol D U)).sum := by
  have hidx : ∀ z : {a // U a}, ∃ i : Fin L.length, Bad D U L[i] z := by
    intro z
    obtain ⟨p, hp, hb⟩ := H z
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, hb⟩
  have h1 : Nat.card {a // U a} ≤ Nat.card (Σ i : Fin L.length, {z // Bad D U L[i] z}) :=
    Nat.card_le_card_of_injective
      (fun z => ⟨Classical.choose (hidx z), z, Classical.choose_spec (hidx z)⟩)
      fun z z' e => by
        have := congrArg (fun x => x.2.1) e
        exact this
  refine h1.trans ?_
  rw [Nat.card_sigma]
  calc ∑ i : Fin L.length, Nat.card {z // Bad D U L[i] z}
      ≤ ∑ i : Fin L.length, viol D U L[i] :=
        Finset.sum_le_sum fun i _ => card_bad_le D U _
    _ = (L.map (viol D U)).sum := by
        exact Fin.sum_univ_fun_getElem L (viol D U)

end Red
