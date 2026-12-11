import Proof.Constraint

/-!
# The node constraint: `Σ_v (K_v − 1)² ≥ 0`
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

theorem sum_cons {A : Type} [Fintype A] {n : ℕ} (F : (Fin (n + 1) → A) → ℕ) :
    ∑ ii : Fin (n + 1) → A, F ii = ∑ a : A, ∑ f : Fin n → A, F (Fin.cons a f) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => A) _ _ (fun _ => rfl)).symm

theorem sum_fin5 {A : Type} [Fintype A] (F : (Fin 5 → A) → ℕ) :
    ∑ ii : Fin 5 → A, F ii = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a, b, c, d, e] := by
  simp only [sum_cons]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_unique]
  congr 1

section Perm

variable {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]

theorem sum_move2 (F : α → β → ℕ) : ∑ a, ∑ b, F a b = ∑ b, ∑ a, F a b := Finset.sum_comm

theorem sum_move3 (F : α → β → γ → ℕ) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem sum_move4 (F : α → β → γ → δ → ℕ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d :=
        Finset.sum_congr rfl fun a _ => sum_move3 _
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm

theorem sum_move5 (F : α → β → γ → δ → ε → ℕ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, F a b c d e :=
        Finset.sum_congr rfl fun a _ => sum_move4 _
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e := Finset.sum_comm

end Perm

section Node

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Fintype A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ) (D : Str)

open Classical

noncomputable instance instFintypeDom : Fintype D.Dom := Fintype.ofFinite _

/-- The number of selector witnesses of the clause instance `(k, g, a, b)` at `v`. -/
noncomputable def sc (k : Kind) (g a b : A) (v : A → D.Dom) : ℕ :=
  Nat.card {d // uD els rn D d ∧ sD els rn D k g a b v d}

/-- The number of clause selections at `v` for the node `g`. -/
noncomputable def Kc (g : A) (v : A → D.Dom) : ℕ :=
  ∑ k : Kind, ∑ a : A, ∑ b : A, if clex k g a b then sc els rn D k g a b v else 0

/-- `v` is an environment in `U` where `T g` holds. -/
def TS (g : A) (v : A → D.Dom) : Prop := Uall els rn D v ∧ tD els rn D g v

variable (ii : Fin 5 → A)

theorem c0_bNode1 (hels : a0 ∈ els) (hm : mex a0 .bNode1 ii) :
    c0 a0 els rn D .bNode1 ii = ∑ v : A → D.Dom, if TS els rn D (ii 0) v then 1 else 0 := by
  rw [c0_eq a0 els rn D hels _ ii hm, Finset.sum_boole, Nat.cast_id]
  rw [← Nat.card_eq_finsetCard (Finset.univ.filter _)]
  refine Nat.card_congr
    { toFun := fun f => ⟨fun a => f.1 (.X, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sem_bNode1 a0 els rn D ii f.1).mp f.2.1⟩⟩
      invFun := fun v => ⟨mkF a0 D v.1 D.mars D.mars D.mars (fun _ => D.mars),
        (sem_bNode1 a0 els rn D ii _).mpr (Finset.mem_filter.mp v.2).2, by off_tac⟩
      left_inv := ?_
      right_inv := fun v => rfl }
  intro f
  refine Subtype.ext (funext fun w => ?_)
  obtain ⟨r, b⟩ := w
  by_cases hr : r = .X
  · subst hr; rfl
  · have h1 : mkF a0 D (fun a => f.1 (.X, a)) D.mars D.mars D.mars (fun _ => D.mars) (r, b) =
        D.mars := by cases r <;> simp_all [mkF]
    exact h1.trans (f.2.2 (r, b) (by simp [gv_bNode1, hr])).symm

theorem sum_subtype_ite {X : Type} [Fintype X] (P : X → Prop) (F : X → ℕ) :
    ∑ x : {x // P x}, F x.1 = ∑ x, if P x then F x else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp)]

theorem eq_mkF (f : RK × A → D.Dom) (y y2 : D.Dom)
    (hY : ∀ b, b ≠ a0 → f (.Y, b) = D.mars) (hY0 : f (.Y, a0) = y)
    (hY2 : ∀ b, b ≠ a0 → f (.Y2, b) = D.mars) (hY20 : f (.Y2, a0) = y2)
    (hZ : ∀ b, f (.Z, b) = D.mars) (hZ0 : ∀ b, f (.Z0, b) = D.mars)
    (hW : ∀ b, f (.W, b) = D.mars) :
    f = mkF a0 D (fun a => f (.X, a)) y y2 D.mars (fun _ => D.mars) := by
  funext w
  obtain ⟨r, b⟩ := w
  cases r with
  | X => rfl
  | W => exact hW b
  | Y => by_cases hb : b = a0
         · subst hb; simp [hY0]
         · simp [mkF, hb, hY b hb]
  | Y2 => by_cases hb : b = a0
          · subst hb; simp [hY20]
          · simp [mkF, hb, hY2 b hb]
  | Z => simp [mkF, hZ b]
  | Z0 => exact hZ0 b

theorem c0_sNode (hels : a0 ∈ els) (k : Kind) (c : Bool) (hm : mex a0 (.sNode k c) ii) :
    c0 a0 els rn D (.sNode k c) ii = ∑ v : A → D.Dom,
      if TS els rn D (ii 0) v then sc els rn D k (ii 0) (ii 1) (ii 2) v else 0 := by
  rw [c0_eq a0 els rn D hels _ ii hm, ← sum_subtype_ite]
  unfold sc
  rw [← Nat.card_sigma]
  have hoff : ∀ f, Off a0 D (.sNode k c) ii f →
      f = mkF a0 D (fun a => f (.X, a)) (f (.Y, a0)) D.mars D.mars (fun _ => D.mars) := by
    intro f hf
    refine eq_mkF a0 D f _ _ (fun b hb => hf _ ?_) rfl (fun b _ => hf _ ?_) (hf _ ?_)
      (fun b => hf _ ?_) (fun b => hf _ ?_) (fun b => hf _ ?_) <;> simp_all [gv_sNode]
  refine Nat.card_congr
    { toFun := fun f => ⟨⟨fun a => f.1 (.X, a), ?_⟩, ⟨f.1 (.Y, a0), ?_⟩⟩
      invFun := fun p => ⟨mkF a0 D p.1.1 p.2.1 D.mars D.mars (fun _ => D.mars), ?_, ?_⟩
      left_inv := fun f => Subtype.ext (hoff f.1 f.2.2).symm
      right_inv := fun p => by
        obtain ⟨⟨v, hv⟩, d, hd⟩ := p
        simp only [mkF_X, mkF_Y] }
  · have := (sem_sNode a0 els rn D ii f.1 k c).mp f.2.1
    exact ⟨this.1, this.2.2.1⟩
  · have := (sem_sNode a0 els rn D ii f.1 k c).mp f.2.1
    exact ⟨this.2.1, this.2.2.2⟩
  · exact (sem_sNode a0 els rn D ii _ k c).mpr ⟨p.1.2.1, by simpa using p.2.2.1, p.1.2.2,
      by simpa using p.2.2.2⟩
  · off_tac

theorem c0_bNode2 (hels : a0 ∈ els) (k k' : Kind) (hm : mex a0 (.bNode2 k k') ii) :
    c0 a0 els rn D (.bNode2 k k') ii = ∑ v : A → D.Dom,
      if TS els rn D (ii 0) v then
        sc els rn D k (ii 0) (ii 1) (ii 2) v * sc els rn D k' (ii 0) (ii 3) (ii 4) v else 0 := by
  rw [c0_eq a0 els rn D hels _ ii hm, ← sum_subtype_ite]
  unfold sc
  simp only [← Nat.card_prod]
  rw [← Nat.card_sigma]
  have hoff : ∀ f, Off a0 D (.bNode2 k k') ii f →
      f = mkF a0 D (fun a => f (.X, a)) (f (.Y, a0)) (f (.Y2, a0)) D.mars (fun _ => D.mars) := by
    intro f hf
    refine eq_mkF a0 D f _ _ (fun b hb => hf _ ?_) rfl (fun b hb => hf _ ?_) rfl
      (fun b => hf _ ?_) (fun b => hf _ ?_) (fun b => hf _ ?_) <;> simp_all [gv_bNode2]
  refine Nat.card_congr
    { toFun := fun f => ⟨⟨fun a => f.1 (.X, a), ?_⟩, ⟨f.1 (.Y, a0), ?_⟩, ⟨f.1 (.Y2, a0), ?_⟩⟩
      invFun := fun p => ⟨mkF a0 D p.1.1 p.2.1.1 p.2.2.1 D.mars (fun _ => D.mars), ?_, ?_⟩
      left_inv := fun f => Subtype.ext (hoff f.1 f.2.2).symm
      right_inv := fun p => by
        obtain ⟨⟨v, hv⟩, ⟨d, hd⟩, ⟨d', hd'⟩⟩ := p
        simp only [mkF_X, mkF_Y, mkF_Y2] }
  · have := (sem_bNode2 a0 els rn D ii f.1 k k').mp f.2.1
    exact ⟨this.1, this.2.2.2.1⟩
  · have := (sem_bNode2 a0 els rn D ii f.1 k k').mp f.2.1
    exact ⟨this.2.1, this.2.2.2.2.1⟩
  · have := (sem_bNode2 a0 els rn D ii f.1 k k').mp f.2.1
    exact ⟨this.2.2.1, this.2.2.2.2.2⟩
  · exact (sem_bNode2 a0 els rn D ii _ k k').mpr ⟨p.1.2.1, by simpa using p.2.1.2.1,
      by simpa using p.2.2.2.1, p.1.2.2, by simpa using p.2.1.2.2, by simpa using p.2.2.2.2⟩
  · off_tac

/-- The total count of a tag, over its index tuples. -/
noncomputable def St (t : MT) : ℕ :=
  ∑ ii : Fin 5 → A, if mex a0 t ii then c0 a0 els rn D t ii else 0

theorem padded1 (a b c d e : A) : Padded a0 1 ![a, b, c, d, e] ↔ b = a0 ∧ c = a0 ∧ d = a0 ∧ e = a0 := by
  simp [Padded, Fin.forall_fin_succ]

theorem padded2 (a b c d e : A) : Padded a0 2 ![a, b, c, d, e] ↔ c = a0 ∧ d = a0 ∧ e = a0 := by
  simp [Padded, Fin.forall_fin_succ]

theorem padded3 (a b c d e : A) : Padded a0 3 ![a, b, c, d, e] ↔ d = a0 ∧ e = a0 := by
  simp [Padded, Fin.forall_fin_succ]

theorem padded5 (a b c d e : A) : Padded a0 5 ![a, b, c, d, e] := by
  simp [Padded, Fin.forall_fin_succ]

theorem St_bNode1 (hels : a0 ∈ els) : St a0 els rn D .bNode1 =
    ∑ g : A, ∑ v : A → D.Dom, if IsWF A ∧ TS els rn D g v then 1 else 0 := by
  unfold St
  rw [sum_fin5]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : ∀ b c d e : A, (if mex a0 .bNode1 ![g, b, c, d, e] then
      c0 a0 els rn D .bNode1 ![g, b, c, d, e] else 0) =
      if b = a0 ∧ c = a0 ∧ d = a0 ∧ e = a0 then
        ∑ v : A → D.Dom, (if IsWF A ∧ TS els rn D g v then 1 else 0) else 0 := by
    intro b c d e
    by_cases hm : mex a0 .bNode1 ![g, b, c, d, e]
    · rw [if_pos hm, c0_bNode1 a0 els rn D _ hels hm]
      obtain ⟨hwf, hp⟩ := hm
      rw [if_pos ((padded1 a0 _ _ _ _ _).mp hp)]
      simp only [hwf, true_and]
      rfl
    · rw [if_neg hm]
      split_ifs with h
      · obtain ⟨hb, hc, hd, he⟩ := h
        rw [hb, hc, hd, he] at hm
        have hwf : ¬ IsWF A := fun hwf => hm ⟨hwf, (padded1 a0 _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        simp [hwf]
      · rfl
  simp only [this, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem St_sNode (hels : a0 ∈ els) (k : Kind) (c : Bool) : St a0 els rn D (.sNode k c) =
    ∑ g : A, ∑ a : A, ∑ b : A, if IsWF A ∧ clex k g a b then
      ∑ v : A → D.Dom, (if TS els rn D g v then sc els rn D k g a b v else 0) else 0 := by
  unfold St
  rw [sum_fin5]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  have : ∀ d e : A, (if mex a0 (.sNode k c) ![g, a, b, d, e] then
      c0 a0 els rn D (.sNode k c) ![g, a, b, d, e] else 0) =
      if d = a0 ∧ e = a0 then (if IsWF A ∧ clex k g a b then
        ∑ v : A → D.Dom, (if TS els rn D g v then sc els rn D k g a b v else 0) else 0)
      else 0 := by
    intro d e
    by_cases hm : mex a0 (.sNode k c) ![g, a, b, d, e]
    · rw [if_pos hm, c0_sNode a0 els rn D _ hels k c hm]
      obtain ⟨hwf, hcl, hp⟩ := hm
      rw [if_pos ((padded3 a0 _ _ _ _ _).mp hp), if_pos ⟨hwf, hcl⟩]
      rfl
    · rw [if_neg hm]
      split_ifs with h h'
      · obtain ⟨hd, he⟩ := h
        rw [hd, he] at hm
        exact absurd ⟨h'.1, h'.2, (padded3 a0 _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩ hm
      · rfl
      · rfl
  simp only [this, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem St_bNode2 (hels : a0 ∈ els) (k k' : Kind) : St a0 els rn D (.bNode2 k k') =
    ∑ g : A, ∑ a : A, ∑ b : A, ∑ a' : A, ∑ b' : A,
      if IsWF A ∧ clex k g a b ∧ clex k' g a' b' then
      ∑ v : A → D.Dom, (if TS els rn D g v then
        sc els rn D k g a b v * sc els rn D k' g a' b' v else 0) else 0 := by
  unfold St
  rw [sum_fin5]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun b' _ => ?_
  by_cases hm : mex a0 (.bNode2 k k') ![g, a, b, a', b']
  · rw [if_pos hm, c0_bNode2 a0 els rn D _ hels k k' hm]
    obtain ⟨hwf, hcl, hcl', -⟩ := hm
    rw [if_pos ⟨hwf, hcl, hcl'⟩]
    rfl
  · rw [if_neg hm, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hm ⟨h1, h2, h3, padded5 a0 _ _ _ _ _⟩

theorem ite_sum_ite {X : Type} [Fintype X] (P : Prop) [Decidable P] (Q : X → Prop)
    [DecidablePred Q] (F : X → ℕ) :
    (if P then ∑ x, (if Q x then F x else 0) else 0) = ∑ x, if P ∧ Q x then F x else 0 := by
  by_cases hP : P <;> simp [hP]

theorem sum_St_sNode (hels : a0 ∈ els) :
    ∑ k : Kind, ∑ c : Bool, St a0 els rn D (.sNode k c) =
      ∑ v : A → D.Dom, ∑ g : A, if IsWF A ∧ TS els rn D g v then 2 * Kc els rn D g v else 0 := by
  simp only [St_sNode a0 els rn D hels, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
  simp only [ite_sum_ite]
  -- move `v` to the front
  have h1 : ∀ k : Kind, (∑ g : A, ∑ a : A, ∑ b : A, ∑ v : A → D.Dom,
      if (IsWF A ∧ clex k g a b) ∧ TS els rn D g v then sc els rn D k g a b v else 0) =
      ∑ v : A → D.Dom, ∑ g : A, ∑ a : A, ∑ b : A,
      if (IsWF A ∧ clex k g a b) ∧ TS els rn D g v then sc els rn D k g a b v else 0 :=
    fun k => sum_move4 _
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hT : IsWF A ∧ TS els rn D g v
  · rw [if_pos hT, Kc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hc : clex k g a b <;> simp [hc, hT]
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; · simp
    rintro ⟨⟨h1, -⟩, h2⟩; exact hT ⟨h1, h2⟩

theorem sum_St_bNode2 (hels : a0 ∈ els) :
    ∑ k : Kind, ∑ k' : Kind, St a0 els rn D (.bNode2 k k') =
      ∑ v : A → D.Dom, ∑ g : A, if IsWF A ∧ TS els rn D g v then Kc els rn D g v ^ 2 else 0 := by
  simp only [St_bNode2 a0 els rn D hels, ite_sum_ite]
  -- bring `v` then `g` to the front
  have h1 : ∀ k k' : Kind, (∑ g : A, ∑ a : A, ∑ b : A, ∑ a' : A, ∑ b' : A,
      ∑ v : A → D.Dom, if (IsWF A ∧ clex k g a b ∧ clex k' g a' b') ∧ TS els rn D g v then
        sc els rn D k g a b v * sc els rn D k' g a' b' v else 0) =
      ∑ v : A → D.Dom, ∑ g : A, ∑ a : A, ∑ b : A, ∑ a' : A, ∑ b' : A,
      if (IsWF A ∧ clex k g a b ∧ clex k' g a' b') ∧ TS els rn D g v then
        sc els rn D k g a b v * sc els rn D k' g a' b' v else 0 := by
    intro k k'
    exact (Finset.sum_congr rfl fun g _ => sum_move5 _).trans Finset.sum_comm
  simp only [h1]
  rw [sum_move3]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_move3]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hT : IsWF A ∧ TS els rn D g v
  · rw [if_pos hT, sq, Kc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(sum_move3 (fun a b k' => ∑ a' : A, ∑ b' : A,
      if (IsWF A ∧ clex k g a b ∧ clex k' g a' b') ∧ TS els rn D g v then
        sc els rn D k g a b v * sc els rn D k' g a' b' v else 0)).symm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b' _ => ?_
    by_cases hc : clex k g a b <;> by_cases hc' : clex k' g a' b' <;> simp [hc, hc', hT]
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
    rw [if_neg]
    rintro ⟨⟨h1, -⟩, h2⟩; exact hT ⟨h1, h2⟩

/-- **The node constraint.** -/
theorem node_ineq (hels : a0 ∈ els) :
    ∑ k : Kind, ∑ c : Bool, St a0 els rn D (.sNode k c) ≤
      St a0 els rn D .bNode1 + ∑ k : Kind, ∑ k' : Kind, St a0 els rn D (.bNode2 k k') ∧
    (∑ k : Kind, ∑ c : Bool, St a0 els rn D (.sNode k c) =
      St a0 els rn D .bNode1 + ∑ k : Kind, ∑ k' : Kind, St a0 els rn D (.bNode2 k k') ↔
      ∀ g v, IsWF A → TS els rn D g v → Kc els rn D g v = 1) := by
  rw [sum_St_sNode a0 els rn D hels, sum_St_bNode2 a0 els rn D hels, St_bNode1 a0 els rn D hels,
    sum_move2 (fun g v => if IsWF A ∧ TS els rn D g v then 1 else 0), ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have hpt : ∀ v g, (if IsWF A ∧ TS els rn D g v then 2 * Kc els rn D g v else 0) ≤
      (if IsWF A ∧ TS els rn D g v then 1 else 0) +
        (if IsWF A ∧ TS els rn D g v then Kc els rn D g v ^ 2 else 0) := by
    intro v g
    split_ifs
    · nlinarith [sq_nonneg ((Kc els rn D g v : ℤ) - 1)]
    · simp
  refine ⟨Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun g _ => hpt v g, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun v _ => Finset.sum_le_sum fun g _ => hpt v g]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h g v hwf hT
    have := (Finset.sum_eq_sum_iff_of_le fun g _ => hpt v g).mp (h v) g (Finset.mem_univ _)
    rw [if_pos ⟨hwf, hT⟩, if_pos ⟨hwf, hT⟩, if_pos ⟨hwf, hT⟩] at this
    have h2 : ((Kc els rn D g v : ℤ) - 1) ^ 2 = 0 := by push_cast [sq] at this ⊢; nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    omega
  · intro h v
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with hT
    · rw [h g v hT.1 hT.2]; norm_num
    · rfl

end Node

end Proof
