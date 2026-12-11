import Proof.Pat

/-!
# The view conditions, element-level
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {A : Type} [L0.Structure A]

/-- Element-level: `R` encodes a function from the edges to the nodes. -/
def EncEl (X : View) (k : ℕ) (R : Set (List ℕ)) (A : Type) [L0.Structure A] : Prop :=
  (∀ b : Fin (k + k) → A, InSet R b →
      InSet X.E (fun i => b (Fin.castAdd k i)) ∧ InSet X.N (fun i => b (Fin.natAdd k i))) ∧
    ∀ x : Fin k → A, InSet X.E x → ∃ y : Fin k → A, InSet X.N y ∧ InSet R (Fin.append x y) ∧
      ∀ y' : Fin k → A, InSet X.N y' → InSet R (Fin.append x y') → y' = y

/-- Element-level view conditions. -/
def ValidEl (X : View) (k : ℕ) (A : Type) [L0.Structure A] : Prop :=
  (¬ ∃ a : Fin k → A, InSet X.N a ∧ InSet X.E a) ∧ EncEl X k X.src A ∧ EncEl X k X.tgt A ∧
    (∀ b : Fin (k + 1) → A, InSet X.lab b →
      InSet X.N (fun i => b (Fin.castAdd 1 i)) ∨ InSet X.E (fun i => b (Fin.castAdd 1 i))) ∧
    (∀ b : Fin (k + 2) → A, InSet X.prop b →
      InSet X.N (fun i => b (Fin.castAdd 2 i)) ∨ InSet X.E (fun i => b (Fin.castAdd 2 i))) ∧
    ∀ b b' : Fin (k + 2) → A, InSet X.prop b → InSet X.prop b' →
      (∀ i, b (Fin.castAdd 2 i) = b' (Fin.castAdd 2 i)) → b (Fin.natAdd k 0) = b' (Fin.natAdd k 0) →
        b (Fin.natAdd k 1) = b' (Fin.natAdd k 1)

variable {G : ∀ (A : Type) [L0.Structure A], View} {W : SPred L0} {k : ℕ} (hR : ViewRep W k G)
include hR

omit hR in
theorem vals_split2 {n : ℕ} (b : Fin (n + 2) → A) :
    vals b = vals (fun i => b (Fin.castAdd 2 i)) ++
      [vlA (b (Fin.natAdd n 0)), vlA (b (Fin.natAdd n 1))] := by
  rw [vals_split (n := n) (m := 2) b]
  congr 1

omit hR in
theorem vals_split1 {n : ℕ} (b : Fin (n + 1) → A) :
    vals b = vals (fun i => b (Fin.castAdd 1 i)) ++ [vlA (b (Fin.natAdd n 0))] := by
  rw [vals_split (n := n) (m := 1) b]
  congr 1

omit hR in
theorem allVal_restr {n m : ℕ} {b : Fin (n + m) → A} (hb : AllVal b) :
    AllVal (fun i => b (Fin.castAdd m i)) ∧ AllVal (fun i => b (Fin.natAdd n i)) :=
  ⟨fun i => hb _, fun i => hb _⟩

theorem enc_iff {A : Type} [L0.Structure A] [LinearOrder A] [Finite A] (hW : W A)
    (R : Set (List ℕ)) (hrR : ∀ l ∈ R, ∃ a : Fin (k + k) → A, AllVal a ∧ l = vals a) :
    EncodesFun (G A).E (G A).N R ↔ EncEl (G A) k R A := by
  have hF := hR.wf A hW
  unfold EncodesFun EncEl
  refine and_congr ⟨fun h b hb => ?_, fun h t ht => ?_⟩ ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, hx, y, hy, he⟩ := h _ hb.2
    obtain ⟨xb, hxb, rfl⟩ := hR.rE A hW x hx
    obtain ⟨yb, hyb, rfl⟩ := hR.rN A hW y hy
    obtain ⟨h1, h2⟩ := allVal_restr hb.1
    rw [vals_split b] at he
    have := List.append_inj he (by simp)
    rw [(vals_eq_iff hF h1 hxb).mp this.1, (vals_eq_iff hF h2 hyb).mp this.2]
    exact ⟨⟨hxb, hx⟩, ⟨hyb, hy⟩⟩
  · obtain ⟨b, hb, rfl⟩ := hrR t ht
    obtain ⟨h1, h2⟩ := h b ⟨hb, ht⟩
    exact ⟨_, h1.2, _, h2.2, vals_split b⟩
  · obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := h _ hx.2
    obtain ⟨yb, hyb, rfl⟩ := hR.rN A hW y hy
    refine ⟨yb, ⟨hyb, hy⟩, ⟨allVal_append hx.1 hyb, by rw [vals_append]; exact hxy⟩,
      fun y' hy' hxy' => ?_⟩
    have h2 := hxy'.2
    rw [vals_append] at h2
    exact (vals_eq_iff hF hy'.1 hyb).mp (hu _ ⟨hy'.2, h2⟩)
  · obtain ⟨xb, hxb, rfl⟩ := hR.rE A hW x hx
    obtain ⟨y, hy, hxy, hu⟩ := h xb ⟨hxb, hx⟩
    refine ⟨vals y, ⟨hy.2, by rw [← vals_append]; exact hxy.2⟩, fun y' ⟨hy'N, hy'R⟩ => ?_⟩
    obtain ⟨yb', hyb', rfl⟩ := hR.rN A hW y' hy'N
    rw [hu yb' ⟨hyb', hy'N⟩ ⟨allVal_append hxb hyb', by rw [vals_append]; exact hy'R⟩]

theorem valid_iff {A : Type} [L0.Structure A] [LinearOrder A] [Finite A] (hW : W A) :
    (G A).Valid k ↔ ValidEl (G A) k A := by
  have hF := hR.wf A hW
  have hlenN : ∀ t ∈ (G A).N, t.length = k := fun t ht => by
    obtain ⟨a, -, rfl⟩ := hR.rN A hW t ht; simp
  have hlenE : ∀ t ∈ (G A).E, t.length = k := fun t ht => by
    obtain ⟨a, -, rfl⟩ := hR.rE A hW t ht; simp
  have hlens : ∀ t ∈ (G A).src, t.length = 2 * k := fun t ht => by
    obtain ⟨a, -, rfl⟩ := hR.rsrc A hW t ht; simp; omega
  have hlent : ∀ t ∈ (G A).tgt, t.length = 2 * k := fun t ht => by
    obtain ⟨a, -, rfl⟩ := hR.rtgt A hW t ht; simp; omega
  have hlenl : ∀ t ∈ (G A).lab, t.length = k + 1 := fun t ht => by
    obtain ⟨a, -, rfl⟩ := hR.rlab A hW t ht; simp
  have hlenp : ∀ t ∈ (G A).prop, t.length = k + 2 := fun t ht => by
    obtain ⟨a, -, rfl⟩ := hR.rprop A hW t ht; simp
  have hrest : (G A).Valid k ↔ Disjoint (G A).N (G A).E ∧
      EncodesFun (G A).E (G A).N (G A).src ∧ EncodesFun (G A).E (G A).N (G A).tgt ∧
      (∀ t ∈ (G A).lab, ∃ x ∈ (G A).N ∪ (G A).E, ∃ c, t = x ++ [c]) ∧
      (∀ t ∈ (G A).prop, ∃ x ∈ (G A).N ∪ (G A).E, ∃ c v, t = x ++ [c, v]) ∧
      (∀ x c v v', x ++ [c, v] ∈ (G A).prop → x ++ [c, v'] ∈ (G A).prop → v = v') :=
    ⟨fun h => h.2.2.2.2.2.2, fun h => ⟨hlenN, hlenE, hlens, hlent, hlenl, hlenp, h⟩⟩
  rw [hrest]
  unfold ValidEl
  rw [enc_iff hR hW _ (hR.rsrc A hW), enc_iff hR hW _ (hR.rtgt A hW)]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))))
  · constructor
    · rintro hd ⟨a, ⟨-, h1⟩, ⟨-, h2⟩⟩
      exact Set.disjoint_left.mp hd h1 h2
    · intro h
      refine Set.disjoint_left.mpr fun t h1 h2 => h ?_
      obtain ⟨a, ha, rfl⟩ := hR.rN A hW t h1
      exact ⟨a, ⟨ha, h1⟩, ⟨ha, h2⟩⟩
  · constructor
    · intro h b hb
      obtain ⟨x, hx, c, he⟩ := h _ hb.2
      rw [vals_split1 b] at he
      have hxl : x.length = k := by
        rcases hx with hx | hx
        · exact hlenN x hx
        · exact hlenE x hx
      have := List.append_inj he (by simp [hxl])
      rcases hx with hx | hx
      · exact Or.inl ⟨(allVal_restr hb.1).1, this.1 ▸ hx⟩
      · exact Or.inr ⟨(allVal_restr hb.1).1, this.1 ▸ hx⟩
    · intro h t ht
      obtain ⟨b, hb, rfl⟩ := hR.rlab A hW t ht
      refine ⟨_, ?_, _, vals_split1 b⟩
      rcases h b ⟨hb, ht⟩ with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
  · constructor
    · intro h b hb
      obtain ⟨x, hx, c, v, he⟩ := h _ hb.2
      rw [vals_split2 b] at he
      have hxl : x.length = k := by
        rcases hx with hx | hx
        · exact hlenN x hx
        · exact hlenE x hx
      have := List.append_inj he (by simp [hxl])
      rcases hx with hx | hx
      · exact Or.inl ⟨(allVal_restr hb.1).1, this.1 ▸ hx⟩
      · exact Or.inr ⟨(allVal_restr hb.1).1, this.1 ▸ hx⟩
    · intro h t ht
      obtain ⟨b, hb, rfl⟩ := hR.rprop A hW t ht
      refine ⟨_, ?_, _, _, vals_split2 b⟩
      rcases h b ⟨hb, ht⟩ with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
  · constructor
    · intro h b b' hb hb' hx hc
      have e := vals_split2 b
      have e' := vals_split2 b'
      have hxe : (fun i => b (Fin.castAdd 2 i)) = (fun i => b' (Fin.castAdd 2 i)) := funext hx
      rw [hxe, hc] at e
      have := h _ _ _ _ (e ▸ hb.2) (e' ▸ hb'.2)
      exact vlA_inj hF (hb.1 _) (hb'.1 _) this
    · intro h x c v v' h1 h2
      obtain ⟨b, hb, he0⟩ := hR.rprop A hW _ h1
      obtain ⟨b', hb', he0'⟩ := hR.rprop A hW _ h2
      have he := he0.trans (vals_split2 b)
      have he' := he0'.trans (vals_split2 b')
      have hl : x.length = k := by
        have := congrArg List.length he; simp at this; omega
      have q := List.append_inj he (by simp [hl])
      have q' := List.append_inj he' (by simp [hl])
      simp only [List.cons.injEq, and_true] at q q'
      have hx : ∀ i, b (Fin.castAdd 2 i) = b' (Fin.castAdd 2 i) := fun i =>
        congrFun ((vals_eq_iff hF (allVal_restr hb).1 (allVal_restr hb').1).mp
          (q.1.symm.trans q'.1)) i
      have hc : b (Fin.natAdd k 0) = b' (Fin.natAdd k 0) :=
        vlA_inj hF (hb _) (hb' _) (q.2.1.symm.trans q'.2.1)
      have := h b b' ⟨hb, he0 ▸ h1⟩ ⟨hb', he0' ▸ h2⟩ hx hc
      rw [q.2.2, q'.2.2, this]

theorem dec_validEl : DecW W Empty (fun A _ _ _ => ValidEl (G A) k A) := by
  -- disjointness
  have d1 : DecW W Empty (fun A _ _ _ => ¬ ∃ a : Fin k → A, InSet (G A).N a ∧ InSet (G A).E a) :=
    (DecW.ex (κ := Fin k) ((hR.dN.relabel Sum.inr).and' (hR.dE.relabel Sum.inr))).not'.congr
      fun _ _ _ _ _ _ _ => Iff.rfl
  have denc : ∀ (R : ∀ (A : Type) [L0.Structure A], Set (List ℕ)),
      DecW W (Fin (k + k)) (fun A _ _ v => InSet (R A) v) →
      DecW W Empty (fun A _ _ _ => EncEl (G A) k (R A) A) := by
    intro R hRd
    have e1 : DecW W Empty (fun A _ _ _ => ∀ b : Fin (k + k) → A, InSet (R A) b →
        InSet (G A).E (fun i => b (Fin.castAdd k i)) ∧
          InSet (G A).N (fun i => b (Fin.natAdd k i))) :=
      (DecW.all (κ := Fin (k + k)) ((hRd.relabel Sum.inr).imp'
        ((hR.dE.relabel (fun i => Sum.inr (Fin.castAdd k i))).and'
          (hR.dN.relabel (fun i => Sum.inr (Fin.natAdd k i)))))).congr
        fun _ _ _ _ _ _ _ => Iff.rfl
    have e2 : DecW W Empty (fun A _ _ _ => ∀ x : Fin k → A, InSet (G A).E x →
        ∃ y : Fin k → A, InSet (G A).N y ∧ InSet (R A) (Fin.append x y) ∧
          ∀ y' : Fin k → A, InSet (G A).N y' → InSet (R A) (Fin.append x y') → y' = y) := by
      have inner : DecW W (((Empty ⊕ Fin k) ⊕ Fin k) ⊕ Fin k) (fun A _ _ v =>
          InSet (G A).N (v ∘ Sum.inr) → InSet (R A) (Fin.append (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
            (v ∘ Sum.inr)) → ∀ i, v (Sum.inr i) = v (Sum.inl (Sum.inr i))) :=
        (hR.dN.relabel Sum.inr).imp' (((hRd.relabel (Fin.append (Sum.inl ∘ Sum.inl ∘ Sum.inr)
          Sum.inr)).congr (P' := fun A _ _ v => InSet (R A) (Fin.append
            (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr)))
          fun _ _ _ _ _ _ v => by rw [comp_append]).imp'
          (DecW.eqs (fun i => Sum.inr i) (fun i => Sum.inl (Sum.inr i))))
      have mid : DecW W ((Empty ⊕ Fin k) ⊕ Fin k) (fun A _ _ v =>
          InSet (G A).N (v ∘ Sum.inr) ∧ InSet (R A) (Fin.append (v ∘ Sum.inl ∘ Sum.inr)
            (v ∘ Sum.inr)) ∧ ∀ y' : Fin k → A, InSet (G A).N y' →
              InSet (R A) (Fin.append (v ∘ Sum.inl ∘ Sum.inr) y') → y' = v ∘ Sum.inr) := by
        refine ((hR.dN.relabel Sum.inr).and' (((hRd.relabel (Fin.append (Sum.inl ∘ Sum.inr)
          Sum.inr)).congr (P' := fun A _ _ v => InSet (R A) (Fin.append
            (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr)))
          fun _ _ _ _ _ _ v => by rw [comp_append]).and'
          (DecW.all (κ := Fin k) inner))).congr ?_
        intro A _ _ _ _ _ v
        refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun y' => ?_))
        simp only [funext_iff]
        rfl
      exact (DecW.all (κ := Fin k) ((hR.dE.relabel Sum.inr).imp' (DecW.ex (κ := Fin k) mid))).congr
        fun _ _ _ _ _ _ _ => Iff.rfl
    exact (e1.and' e2).congr fun _ _ _ _ _ _ _ => Iff.rfl
  have d4 : DecW W Empty (fun A _ _ _ => ∀ b : Fin (k + 1) → A, InSet (G A).lab b →
      InSet (G A).N (fun i => b (Fin.castAdd 1 i)) ∨ InSet (G A).E (fun i => b (Fin.castAdd 1 i))) :=
    (DecW.all (κ := Fin (k + 1)) ((hR.dlab.relabel Sum.inr).imp'
      ((hR.dN.relabel (fun i => Sum.inr (Fin.castAdd 1 i))).or'
        (hR.dE.relabel (fun i => Sum.inr (Fin.castAdd 1 i)))))).congr fun _ _ _ _ _ _ _ => Iff.rfl
  have d5 : DecW W Empty (fun A _ _ _ => ∀ b : Fin (k + 2) → A, InSet (G A).prop b →
      InSet (G A).N (fun i => b (Fin.castAdd 2 i)) ∨ InSet (G A).E (fun i => b (Fin.castAdd 2 i))) :=
    (DecW.all (κ := Fin (k + 2)) ((hR.dprop.relabel Sum.inr).imp'
      ((hR.dN.relabel (fun i => Sum.inr (Fin.castAdd 2 i))).or'
        (hR.dE.relabel (fun i => Sum.inr (Fin.castAdd 2 i)))))).congr fun _ _ _ _ _ _ _ => Iff.rfl
  have d6 : DecW W Empty (fun A _ _ _ => ∀ b b' : Fin (k + 2) → A, InSet (G A).prop b →
      InSet (G A).prop b' → (∀ i, b (Fin.castAdd 2 i) = b' (Fin.castAdd 2 i)) →
        b (Fin.natAdd k 0) = b' (Fin.natAdd k 0) → b (Fin.natAdd k 1) = b' (Fin.natAdd k 1)) := by
    have := DecW.all (κ := Fin (k + 2) ⊕ Fin (k + 2)) (W := W) (β := Empty)
      ((hR.dprop.relabel (fun i => Sum.inr (Sum.inl i))).imp'
        ((hR.dprop.relabel (fun i => Sum.inr (Sum.inr i))).imp'
          ((DecW.eqs (fun i => Sum.inr (Sum.inl (Fin.castAdd 2 i)))
              (fun i => Sum.inr (Sum.inr (Fin.castAdd 2 i)))).imp'
            ((DecW.eq (Sum.inr (Sum.inl (Fin.natAdd k 0))) (Sum.inr (Sum.inr (Fin.natAdd k 0)))).imp'
              (DecW.eq (Sum.inr (Sum.inl (Fin.natAdd k 1))) (Sum.inr (Sum.inr (Fin.natAdd k 1))))))))
    refine this.congr ?_
    intro A _ _ _ _ _ v
    constructor
    · intro h b b'
      exact h (Sum.elim b b')
    · intro h u
      exact h (u ∘ Sum.inl) (u ∘ Sum.inr)
  refine (d1.and' ((denc (fun A _ => (G A).src) hR.dsrc).and' ((denc (fun A _ => (G A).tgt) hR.dtgt).and'
    (d4.and' (d5.and' d6))))).congr ?_
  intro A _ _ _ _ _ v
  rfl

/-- `pgViewext`: some arity works iff the arity of the subqueries does. -/
theorem defined_ext_iff {A : Type} [L0.Structure A] [LinearOrder A] [Finite A] (hW : W A)
    (hk : 1 ≤ k) : (∃ k', 1 ≤ k' ∧ (G A).Valid k') ↔ (G A).Valid k := by
  refine ⟨fun ⟨k', hk', hv⟩ => ?_, fun h => ⟨k, hk, h⟩⟩
  by_cases hkk : k' = k
  · subst hkk; exact hv
  · -- all relations are empty
    have eN : ∀ t, t ∉ (G A).N := fun t ht => by
      obtain ⟨a, -, rfl⟩ := hR.rN A hW t ht; have := hv.1 _ ht; simp at this; omega
    have eE : ∀ t, t ∉ (G A).E := fun t ht => by
      obtain ⟨a, -, rfl⟩ := hR.rE A hW t ht; have := hv.2.1 _ ht; simp at this; omega
    have es : ∀ t, t ∉ (G A).src := fun t ht => by
      obtain ⟨a, -, rfl⟩ := hR.rsrc A hW t ht; have := hv.2.2.1 _ ht; simp at this; omega
    have et : ∀ t, t ∉ (G A).tgt := fun t ht => by
      obtain ⟨a, -, rfl⟩ := hR.rtgt A hW t ht; have := hv.2.2.2.1 _ ht; simp at this; omega
    have el : ∀ t, t ∉ (G A).lab := fun t ht => by
      obtain ⟨a, -, rfl⟩ := hR.rlab A hW t ht; have := hv.2.2.2.2.1 _ ht; simp at this; omega
    have ep : ∀ t, t ∉ (G A).prop := fun t ht => by
      obtain ⟨a, -, rfl⟩ := hR.rprop A hW t ht; have := hv.2.2.2.2.2.1 _ ht; simp at this; omega
    refine ⟨fun t h => absurd h (eN t), fun t h => absurd h (eE t), fun t h => absurd h (es t),
      fun t h => absurd h (et t), fun t h => absurd h (el t), fun t h => absurd h (ep t),
      Set.disjoint_left.mpr fun t h _ => eN t h, ⟨fun t h => absurd h (es t),
        fun x h => absurd h (eE x)⟩, ⟨fun t h => absurd h (et t), fun x h => absurd h (eE x)⟩,
      fun t h => absurd h (el t), fun t h => absurd h (ep t), fun x c v v' h => absurd h (ep _)⟩

end PGQ
