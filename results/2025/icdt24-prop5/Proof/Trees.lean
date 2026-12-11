import Proof.WF
import Proof.Core

/-!
# The trees read off the interpreted structures
-/

namespace Prop5

open FirstOrder Language Structure DescriptiveComplexity Problem OTree Spec

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

variable (A) in
/-- The largest rank. -/
noncomputable def KA : ℕ := Nat.card A - 1

/-- The tree rooted at a raw tagged triple. -/
noncomputable def tauRaw (t : Tg) (w : Fin 3 → A) : STree :=
  match t with
  | .sp => combK false (g (KA A) (rk (w 0)) (rk (w 1))) (KA A - rk (w 2)) (rk (w 2))
  | .cs0 | .cs1 | .cs2 => combK true (lf (rk (w 0)) (rk (w 1))) (KA A - rk (w 2)) (rk (w 2))
  | .cl0 | .cl1 | .cl2 => lf (rk (w 0)) (rk (w 1)) (rk (w 2))
  | _ => leaf false

/-- The tree rooted at an element. -/
noncomputable def tau (p : OB A) : STree := tauRaw p.1.1 p.1.2

open Classical in
/-- The trees rooted at an element and at its right sibling, if any. -/
noncomputable def sig (p : OB A) : List STree :=
  tau p :: (if h : ∃ q, NS p q then [tau (Classical.choose h)] else [])

@[simp] theorem label_node {α : Type} (a : α) (cs : List (OTree α)) : (OTree.node a cs).label = a :=
  rfl

theorem ns_last (p q r : OB A) (h1 : NS p q) : ¬ NS q r := by
  intro h2
  rw [ns_iff] at h1 h2
  obtain ⟨⟨tp, wp⟩, hp⟩ := p; obtain ⟨⟨tq, wq⟩, hq⟩ := q; obtain ⟨⟨tr, wr⟩, hr⟩ := r
  dsimp only at h1 h2
  cases tp <;> cases tq <;> simp only [NSRaw] at h1 <;> cases tr <;> simp only [NSRaw] at h2 <;>
    simp only [Eq2] at h1 h2 <;> omega

theorem sig_of_ns {p q : OB A} (h : NS p q) : sig p = [tau p, tau q] := by
  have hex : ∃ q, NS p q := ⟨q, h⟩
  rw [sig, dif_pos hex, wf_ns_fun p _ _ (Classical.choose_spec hex) h]

theorem sig_of_not {p : OB A} (h : ∀ q, ¬ NS p q) : sig p = [tau p] := by
  have hex : ¬ ∃ q, NS p q := fun ⟨q, hq⟩ => h q hq
  rw [sig, dif_neg hex]

theorem rk_le_K (x : A) : rk x ≤ KA A := rk_le x

/-- The sibling list of a node whose next sibling, if any, is the spine node `r + 1` of
the source tree. -/
theorem sig_sp_next (p : OB A) (r : ℕ)
    (hns : ∀ q : OB A, NSRaw p.1.1 p.1.2 q.1.1 q.1.2 ↔
      q.1.1 = .sp ∧ Eq2 p.1.2 q.1.2 ∧ rk (q.1.2 2) = r + 1)
    (hdom : Edge (p.1.2 0) (p.1.2 1)) :
    sig p = tau p :: (if KA A - r = 0 then [] else
      [combK false (g (KA A) (rk (p.1.2 0)) (rk (p.1.2 1))) (KA A - r - 1) (r + 1)]) := by
  by_cases hK : KA A - r = 0
  · rw [if_pos hK, sig_of_not]
    intro q hq
    have := (hns q).mp ((ns_iff p q).mp hq)
    have := rk_le_K (q.1.2 2)
    omega
  · rw [if_neg hK]
    obtain ⟨v, hv⟩ := exists_rk_eq (A := A) (m := r + 1) (by unfold KA at hK; omega)
    let q : OB A := mkOB .sp ![p.1.2 0, p.1.2 1, v] (by simpa [DomRaw] using hdom)
    have hq : NS p q := (ns_iff p q).mpr ((hns q).mpr ⟨rfl, by simp [q, Eq2], by simp [q, hv]⟩)
    rw [sig_of_ns hq]
    simp only [List.cons.injEq, true_and, q, tau, tauRaw, mkOB_tag, mkOB_w]
    simp [hv, Nat.sub_sub]

/-- The sibling list of a node whose next sibling, if any, is the code spine node `r + 1`. -/
theorem sig_cs_next (p : OB A) (r : ℕ) (tc : Tg)
    (htc : tc = .cs0 ∨ tc = .cs1 ∨ tc = .cs2)
    (hns : ∀ q : OB A, NSRaw p.1.1 p.1.2 q.1.1 q.1.2 ↔
      q.1.1 = tc ∧ Eq2 p.1.2 q.1.2 ∧ rk (q.1.2 2) = r + 1)
    (hdom : Edge (p.1.2 0) (p.1.2 1)) :
    sig p = tau p :: (if KA A - r = 0 then [] else
      [combK true (lf (rk (p.1.2 0)) (rk (p.1.2 1))) (KA A - r - 1) (r + 1)]) := by
  by_cases hK : KA A - r = 0
  · rw [if_pos hK, sig_of_not]
    intro q hq
    have := (hns q).mp ((ns_iff p q).mp hq)
    have := rk_le_K (q.1.2 2)
    omega
  · rw [if_neg hK]
    obtain ⟨v, hv⟩ := exists_rk_eq (A := A) (m := r + 1) (by unfold KA at hK; omega)
    have hd : DomRaw tc ![p.1.2 0, p.1.2 1, v] := by
      rcases htc with rfl | rfl | rfl <;> simpa [DomRaw] using hdom
    let q : OB A := mkOB tc ![p.1.2 0, p.1.2 1, v] hd
    have hq : NS p q := (ns_iff p q).mpr ((hns q).mpr ⟨rfl, by simp [q, Eq2], by simp [q, hv]⟩)
    rw [sig_of_ns hq]
    simp only [List.cons.injEq, true_and, q, tau, mkOB_tag, mkOB_w]
    rcases htc with rfl | rfl | rfl <;> simp [tauRaw, hv, Nat.sub_sub]

theorem edge_of_dom (p : OB A) (h : p.1.1 ≠ .dS ∧ p.1.1 ≠ .dT ∧ p.1.1 ≠ .bud) :
    Edge (p.1.2 0) (p.1.2 1) := by
  have d := dom p
  cases ht : p.1.1 <;> rw [ht] at d h <;> simp [DomRaw] at d h ⊢ <;> first | exact d | exact d.1

theorem fc_sp_sl (x c : OB A) (hx : x.1.1 = .sp) (hc : c.1.1 = .sl)
    (h : Eq2 x.1.2 c.1.2 ∧ rk (x.1.2 2) = rk (c.1.2 2)) : (tau x).children = sig c := by
  obtain ⟨⟨e0, e1⟩, e2⟩ := h
  have dc := dom c
  rw [hc] at dc
  simp only [DomRaw] at dc
  rw [sig_sp_next c (rk (c.1.2 2)) ?_ dc.1]
  · simp only [tau, hx, hc, tauRaw, combK_children, e0, e1, e2, List.cons.injEq, and_true]
    rw [g_of_not_mem _ (by omega)]
  · intro q
    rw [hc]
    cases hq : q.1.1 <;> simp [NSRaw, Eq2]

theorem fc_sp_cs (x c : OB A) (hx : x.1.1 = .sp) (j : Fin 3) (hj : j = 0 ∨ j = 1)
    (hc : c.1.1 = if j = 0 then .cs0 else .cs1)
    (h : Eq2 x.1.2 c.1.2 ∧ rk (x.1.2 2) = rk (x.1.2 j) ∧ rk (c.1.2 2) = 0) :
    (tau x).children = sig c := by
  obtain ⟨⟨e0, e1⟩, e2, e3⟩ := h
  have hdc : Edge (c.1.2 0) (c.1.2 1) :=
    edge_of_dom c (by rw [hc]; split <;> simp)
  rw [sig_sp_next c (rk (c.1.2 j)) ?_ hdc]
  · simp only [tau, hx, hc, tauRaw]
    rcases hj with rfl | rfl
    · simp only [if_pos, combK_children, e0, e1, List.cons.injEq] at e2 ⊢
      simp [e2, e3, g, T]
    · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, combK_children, e0, e1,
        List.cons.injEq] at e2 ⊢
      simp [e2, e3, g, T]
  · intro q
    rw [hc]
    rcases hj with rfl | rfl <;> cases hq : q.1.1 <;> simp [NSRaw, Eq2, e3]

theorem fc_cs_cl (x c : OB A) (tx tc : Tg)
    (ht : (tx = .cs0 ∧ tc = .cl0) ∨ (tx = .cs1 ∧ tc = .cl1) ∨ (tx = .cs2 ∧ tc = .cl2))
    (hx : x.1.1 = tx) (hc : c.1.1 = tc)
    (h : Eq2 x.1.2 c.1.2 ∧ rk (x.1.2 2) = rk (c.1.2 2)) : (tau x).children = sig c := by
  obtain ⟨⟨e0, e1⟩, e2⟩ := h
  have hdc : Edge (c.1.2 0) (c.1.2 1) :=
    edge_of_dom c (by rw [hc]; rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
  rw [sig_cs_next c (rk (c.1.2 2)) tx
    (by rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) ?_ hdc]
  · simp only [tau, hx, hc]
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [tauRaw, combK_children, e0, e1, e2]
  · intro q
    rw [hc]
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hq : q.1.1 <;> simp [NSRaw, Eq2]

theorem consistent_tau : Consistent (tau (A := A)) sig := by
  refine ⟨?_, ?_, ?_, fun x y h => ?_, fun x h => sig_of_not h⟩
  · -- labels
    intro x
    rw [lab_iff]
    obtain ⟨⟨t, w⟩, hx⟩ := x
    cases t <;> simp [tau, tauRaw, LabRaw, combK_label, lf, leaf, label_node]
  · -- first children
    intro x c h
    rw [fc_iff] at h
    cases htx : x.1.1 <;> cases htc : c.1.1 <;> simp only [htx, htc, FCRaw] at h
    case sp.sl => exact fc_sp_sl x c htx htc h
    case sp.cs0 => exact fc_sp_cs x c htx 0 (Or.inl rfl) (by simp [htc]) h
    case sp.cs1 => exact fc_sp_cs x c htx 1 (Or.inr rfl) (by simp [htc]) h
    case cs0.cl0 => exact fc_cs_cl x c _ _ (Or.inl ⟨rfl, rfl⟩) htx htc h
    case cs1.cl1 => exact fc_cs_cl x c _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) htx htc h
    case cs2.cl2 => exact fc_cs_cl x c _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) htx htc h
  · -- leaves
    intro x h
    have dx := dom x
    obtain ⟨⟨tx, wx⟩, hx⟩ := x
    dsimp only at dx
    obtain ⟨m0, hm0⟩ := exists_rk_eq (A := A) (m := 0) (by have := rk_lt_card (wx 0); omega)
    cases tx
    case sp =>
      exfalso
      simp only [DomRaw, Edge] at dx
      by_cases ha : rk (wx 2) = rk (wx 0)
      · refine h (mkOB .cs0 ![wx 0, wx 1, m0] (by simpa [DomRaw, Edge] using dx)) ?_
        apply (fc_iff _ _).mpr; simp [FCRaw, Eq2, hm0, ha]
      · by_cases hb : rk (wx 2) = rk (wx 1)
        · refine h (mkOB .cs1 ![wx 0, wx 1, m0] (by simpa [DomRaw, Edge] using dx)) ?_
          apply (fc_iff _ _).mpr; simp [FCRaw, Eq2, hm0, hb]
        · refine h (mkOB .sl wx (by simp only [DomRaw, Edge]; exact ⟨dx, ha, hb⟩)) ?_
          apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
    case cs0 =>
      exfalso
      refine h (mkOB .cl0 wx (by simp only [DomRaw] at dx ⊢; exact dx)) ?_
      apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
    case cs1 =>
      exfalso
      refine h (mkOB .cl1 wx (by simp only [DomRaw] at dx ⊢; exact dx)) ?_
      apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
    case cs2 =>
      exfalso
      refine h (mkOB .cl2 wx (by simp only [DomRaw] at dx ⊢; exact dx)) ?_
      apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
    all_goals simp [tau, tauRaw, lf, leaf, OTree.children]
  · -- next siblings
    rw [sig_of_ns h, sig_of_not (fun r => ns_last x y r h)]

/-- The pairs of trees at the endpoints of `Pair`. -/
theorem pair_trees (x y : OB A) (h : Pair x y) :
    (tau x = leaf false ∧ tau y = leaf false) ∨
      ∃ a b : A, Edge a b ∧ tau x = S (KA A) (rk a) (rk b) ∧ tau y = T (KA A) (rk a) (rk b) := by
  have dx := dom x
  rw [pair_iff] at h
  obtain ⟨⟨tx, wx⟩, hx⟩ := x
  obtain ⟨⟨ty, wy⟩, hy⟩ := y
  dsimp only at h dx
  cases tx <;> cases ty <;> simp only [PairRaw, Eq2] at h
  case dS.dT => left; simp [tau, tauRaw]
  case sp.cs2 =>
    obtain ⟨⟨e0, e1⟩, e2, e3⟩ := h
    right
    refine ⟨wx 0, wx 1, by simpa [DomRaw] using dx, ?_, ?_⟩
    · simp [tau, tauRaw, S, e2]
    · simp [tau, tauRaw, T, e0, e1, e3]

/-- Every edge has its example pair. -/
theorem edge_pair {a b : A} (h : Edge a b) :
    ∃ x y : OB A, Pair x y ∧ tau x = S (KA A) (rk a) (rk b) ∧ tau y = T (KA A) (rk a) (rk b) := by
  obtain ⟨m0, hm0⟩ := exists_rk_eq (A := A) (m := 0) (by have := rk_lt_card a; omega)
  refine ⟨mkOB .sp ![a, b, m0] (by simpa [DomRaw] using h),
    mkOB .cs2 ![a, b, m0] (by simpa [DomRaw] using h), ?_, ?_, ?_⟩
  · apply (pair_iff _ _).mpr; simp [PairRaw, Eq2, hm0]
  · simp [tau, tauRaw, S, hm0]
  · simp [tau, tauRaw, T, hm0]

/-- The budget elements are the marked vertices. -/
noncomputable def budEquivOB : {x : OB A // Bud x} ≃ {a : A // MGMarked a} where
  toFun x := ⟨x.1.1.2 0, by
    have h := (bud_iff _).mp x.2
    have d := dom x.1
    rw [h] at d
    exact d.1⟩
  invFun a := ⟨mkOB .bud ![a.1, a.1, a.1] (by simpa [DomRaw] using a.2),
    (bud_iff _).mpr rfl⟩
  left_inv x := by
    obtain ⟨x, hb⟩ := x
    have h := (bud_iff _).mp hb
    have d := dom x
    rw [h] at d
    simp only [DomRaw] at d
    apply Subtype.ext
    apply ob_ext (by simpa using h.symm) <;> simp [d.2.1, d.2.2]
  right_inv a := rfl

theorem card_bud_ob : Nat.card {x : OB A // Bud x} = {a : A | MGMarked a}.ncard := by
  rw [Nat.card_congr budEquivOB]
  exact Nat.card_coe_set_eq {a : A | MGMarked a}

end Prop5
