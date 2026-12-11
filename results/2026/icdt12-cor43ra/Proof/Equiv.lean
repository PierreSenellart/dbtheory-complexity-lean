import Proof.Sem

/-!
# The semantic equivalence

`MAProof.sem`: the filled template is true in some database over the schema
`MAProof.S0` exactly when the kernel has a model with invented values. A database
gives the model whose universe is its relation `0` (the old elements being the
constants `κ a`), and a model gives the database listing its universe and its
relations through an injection into `ℕ`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MAProof

open FirstOrder Language Structure Problem DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (B : SOBlock) {r : ℕ}
  (eqv : B.ι ≃ Fin r)

/-- The numbering of the relation variables. -/
def enc' : B.ι → ℕ := fun i => (eqv i : ℕ)

/-- The schema: the universe (arity `1`), then the relation variables. -/
def S0 : Schema := 1 :: List.ofFn (fun j : Fin r => B.arity (eqv.symm j))

theorem S0_zero : 0 < (S0 B eqv).length ∧ (S0 B eqv).getD 0 0 = 1 := by
  simp [S0]

theorem S0_X (i : B.ι) :
    1 + enc' B eqv i < (S0 B eqv).length ∧ (S0 B eqv).getD (1 + enc' B eqv i) 0 = B.arity i := by
  refine ⟨by simp [S0, enc']; omega, ?_⟩
  rw [S0, enc', Nat.add_comm, List.getD_cons_succ, getD_ofFn _ _ (eqv i).2]
  simp

theorem mem_eval_rel (D : Database) (R : ℕ) (t : List ℕ) :
    t ∈ RAExpr.eval D (.rel R) ↔ ∃ f ∈ D, f.1 = R ∧ f.2 = t := by
  simp only [RAExpr.eval, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨f, ⟨hf, h1⟩, h2⟩; exact ⟨f, hf, h1, h2⟩
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨f, ⟨hf, h1⟩, h2⟩

variable {A : Type} [L.Structure A] {dim : ℕ} (l : List (Fin dim → A)) (κ : A → ℕ)
  (yes no : ℕ)

theorem mem_final (φ : (Lk L B).Sentence) (hq : HD L → RAExpr) (D : Database) :
    [] ∈ RAExpr.eval D ((final B (enc' B eqv) φ).toRA yes hq) ↔
      [] ∈ RAExpr.eval D ((tr B (enc' B eqv) φ).toRA yes hq) ∧
        ∀ s ∈ RAExpr.eval D ((oldT : Tm (HD L)).toRA yes hq), s ∈ RAExpr.eval D (.rel 0) := by
  simp only [final, Tm.toRA, mem_eval_prod, mem_eval_diff, mem_eval_proj, Tm.un,
    mem_eval_const, List.append_eq_nil_iff, List.map_nil]
  constructor
  · rintro ⟨a, b, ha, ⟨_, hb⟩, rfl, rfl⟩
    refine ⟨ha, fun s hs => ?_⟩
    by_contra hn
    exact hb ⟨s, ⟨hs, hn⟩, rfl⟩
  · rintro ⟨ha, hb⟩
    refine ⟨[], [], ha, ⟨⟨[yes], rfl, rfl⟩, ?_⟩, rfl, rfl⟩
    rintro ⟨s, ⟨hs, hn⟩, -⟩
    exact hn (hb s hs)

variable {l κ yes no}

theorem l_ne [Nonempty A] (hl : ∀ a, a ∈ l) : l ≠ [] := by
  intro h
  have := hl (fun _ => Classical.arbitrary A)
  rw [h] at this
  simp at this

theorem mem_hqT_yes [Nonempty A] (hl : ∀ a, a ∈ l) (hyn : yes ≠ no) {k : ℕ}
    (rr : L.Relations k ⊕ Language.oldMark.Relations k) (hk : k ≤ dim) (D : Database)
    (w : List ℕ) :
    (yes :: w) ∈ RAExpr.eval D (hqT yes no κ l ⟨k, rr⟩) ↔
      ∃ a : Fin dim → A, psi ⟨k, rr⟩ a ∧ w = List.ofFn (fun j : Fin k => κ (a (Fin.castLE hk j))) := by
  rw [mem_hqT yes no κ l (l_ne hl)]
  simp only [vals, List.cons.injEq, take_ofFn _ hk, List.map_ofFn]
  constructor
  · rintro ⟨a, -, h1, rfl⟩
    refine ⟨a, ?_, rfl⟩
    by_contra hn
    rw [if_neg hn] at h1
    exact hyn h1
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, hl a, by rw [if_pos ha], rfl⟩

theorem hole_corr [Nonempty A] (hl : ∀ a, a ∈ l) (hyn : yes ≠ no) {m : ℕ}
    (ρ : B.Assignment (A ⊕ Fin m)) (e : A ⊕ Fin m → ℕ) (he : Function.Injective e)
    (heκ : ∀ a, e (Sum.inl a) = κ a) (D : Database) {k : ℕ}
    (rr : L.Relations k ⊕ Language.oldMark.Relations k) (hk : k ≤ dim) (x : Fin k → A ⊕ Fin m) :
    @RelMap (Lk L B) (A ⊕ Fin m)
        (@Language.sumStructure _ _ _ (extStructure L A m) (B.structure ρ)) k (Sum.inl rr) x ↔
      (yes :: List.ofFn (fun i => e (x i))) ∈ RAExpr.eval D (hqT yes no κ l ⟨k, rr⟩) := by
  rw [mem_hqT_yes hl hyn rr hk]
  have key : ∀ a : Fin dim → A, (List.ofFn (fun i => e (x i)) =
      List.ofFn (fun j : Fin k => κ (a (Fin.castLE hk j)))) ↔
        ∀ j, x j = Sum.inl (a (Fin.castLE hk j)) := by
    intro a
    constructor
    · intro h j
      have := congrFun (List.ofFn_injective h) j
      rw [← heκ] at this
      exact he this
    · intro h
      congr 1
      funext j
      rw [h j, heκ]
  let a₀ : A := Classical.arbitrary A
  let ext : (Fin k → A) → Fin dim → A := fun y i => if h : (i : ℕ) < k then y ⟨i, h⟩ else a₀
  have hext : ∀ y j, ext y (Fin.castLE hk j) = y j := by
    intro y j
    simp [ext, j.2]
  rcases rr with R | o
  · change (∃ y, (∀ i, x i = Sum.inl (y i)) ∧ RelMap R y) ↔ _
    simp only [key, psi]
    constructor
    · rintro ⟨y, hy, hR⟩
      refine ⟨ext y, ⟨hk, ?_⟩, fun j => by rw [hy j, hext]⟩
      convert hR using 1
      funext j
      exact hext y j
    · rintro ⟨a, ⟨hk', hR⟩, hx⟩
      exact ⟨fun j => a (Fin.castLE hk j), hx, hR⟩
  · cases o
    change IsOld (x 0) ↔ _
    simp only [key, psi, true_and]
    constructor
    · intro h
      obtain ⟨b, hb⟩ := isOld_iff.mp h
      refine ⟨fun _ => b, fun j => ?_⟩
      rw [Fin.fin_one_eq_zero j]
      exact hb
    · rintro ⟨a, ha⟩
      rw [ha 0]
      trivial

theorem mem_oldT [Nonempty A] (hd : 1 ≤ dim) (hl : ∀ a, a ∈ l) (D : Database) (s : List ℕ) :
    s ∈ RAExpr.eval D ((oldT : Tm (HD L)).toRA yes (hqT yes no κ l)) ↔ ∃ a : A, s = [κ a] := by
  simp only [oldT, Tm.toRA, mem_eval_proj, mem_eval_selConst, mem_hqT yes no κ l (l_ne hl)]
  constructor
  · rintro ⟨w, ⟨⟨a, -, rfl⟩, -⟩, rfl⟩
    refine ⟨a ⟨0, hd⟩, ?_⟩
    simp [vals, take_ofFn a hd]
    rfl
  · rintro ⟨b, rfl⟩
    refine ⟨vals yes no κ ⟨1, Sum.inr .old⟩ (fun _ => b), ⟨⟨_, hl _, rfl⟩, ?_⟩, ?_⟩
    · simp [vals, psi]
    · simp only [vals, take_ofFn _ hd]
      simp

theorem eq_single_of_length {t : List ℕ} (h : t.length = 1) : t = [t.headD 0] := by
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h
  rfl

/-- **The semantic equivalence**: some database makes the filled template true exactly when
the kernel has a model with invented values. -/
theorem sem [Fintype A] [Nonempty A] (hl : ∀ a, a ∈ l) (hκ : Function.Injective κ)
    (hyn : yes ≠ no) (hd : 1 ≤ dim) (φ : (Lk L B).Sentence) (hφ : maxAr B φ ≤ dim) :
    (∃ D : Database, IsDatabase (S0 B eqv) D ∧
      [] ∈ RAExpr.eval D ((final B (enc' B eqv) φ).toRA yes (hqT yes no κ l))) ↔
    ∃ m : ℕ, SORealize (newLang L) (A ⊕ Fin m) [B] φ true := by
  classical
  constructor
  · rintro ⟨D, hD, hmem⟩
    rw [mem_final] at hmem
    obtain ⟨htr, hchk⟩ := hmem
    set W : Finset ℕ := (D.filter (fun f => f.1 = 0)).image (fun f => f.2.headD 0) with hW
    have hlen0 : ∀ f ∈ D, f.1 = 0 → f.2.length = 1 := by
      intro f hf h1
      have := (hD f hf).2
      rw [h1] at this
      simpa [S0] using this
    have hrel0 : ∀ t, t ∈ RAExpr.eval D (.rel 0) ↔ ∃ x ∈ W, t = [x] := by
      intro t
      rw [mem_eval_rel]
      constructor
      · rintro ⟨f, hf, h1, rfl⟩
        exact ⟨f.2.headD 0, Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, h1⟩, rfl⟩,
          eq_single_of_length (hlen0 f hf h1)⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter] at hf
        exact ⟨f, hf.1, hf.2, eq_single_of_length (hlen0 f hf.1 hf.2)⟩
    have hκW : ∀ a, κ a ∈ W := fun a => by
      have := hchk [κ a] ((mem_oldT hd hl D _).mpr ⟨a, rfl⟩)
      obtain ⟨x, hx, hxe⟩ := (hrel0 _).mp this
      simp only [List.cons.injEq, and_true] at hxe
      rw [hxe]
      exact hx
    set Wn := W.filter (fun x => ∀ a, κ a ≠ x) with hWn
    let eqn := Wn.equivFin
    let ι : Fin Wn.card → ℕ := fun i => (eqn.symm i).1
    let e : A ⊕ Fin Wn.card → ℕ := Sum.elim κ ι
    have hιW : ∀ i, ι i ∈ Wn := fun i => (eqn.symm i).2
    have he : Function.Injective e := by
      rintro (a | i) (b | j) h
      · simp only [e, Sum.elim_inl] at h
        rw [hκ h]
      · exact absurd h ((Finset.mem_filter.mp (hιW j)).2 a)
      · exact absurd h.symm ((Finset.mem_filter.mp (hιW i)).2 b)
      · have : eqn.symm i = eqn.symm j := Subtype.ext h
        rw [eqn.symm.injective this]
    have hrange : ∀ x, x ∈ W ↔ ∃ y, e y = x := by
      intro x
      constructor
      · intro hx
        by_cases hk : ∃ a, κ a = x
        · obtain ⟨a, rfl⟩ := hk
          exact ⟨Sum.inl a, rfl⟩
        · simp only [not_exists] at hk
          have hxn : x ∈ Wn := Finset.mem_filter.mpr ⟨hx, hk⟩
          refine ⟨Sum.inr (eqn ⟨x, hxn⟩), ?_⟩
          simp only [e, ι, Sum.elim_inr, Equiv.symm_apply_apply]
      · rintro ⟨y, rfl⟩
        rcases y with a | i
        · exact hκW a
        · exact (Finset.mem_filter.mp (hιW i)).1
    let ρ : B.Assignment (A ⊕ Fin Wn.card) := fun i x =>
      List.ofFn (fun j => e (x j)) ∈ RAExpr.eval D (.rel (1 + enc' B eqv i))
    let inst : (Lk L B).Structure (A ⊕ Fin Wn.card) :=
      @Language.sumStructure _ _ _ (extStructure L A Wn.card) (B.structure ρ)
    have hR : Repr B (enc' B eqv) yes (hqT yes no κ l) D dim e :=
      { inj := he
        h0 := fun t => by
          rw [hrel0]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨y, rfl⟩ := (hrange x).mp hx
            exact ⟨y, rfl⟩
          · rintro ⟨y, rfl⟩
            exact ⟨e y, (hrange _).mpr ⟨y, rfl⟩, rfl⟩
        hXl := by
          intro k X w hw
          obtain ⟨f, hf, h1, rfl⟩ := (mem_eval_rel D _ w).mp hw
          have := (hD f hf).2
          rw [h1, (S0_X B eqv X.1).2] at this
          rw [this, X.2]
        hXm := by
          intro k X x
          obtain ⟨i, rfl⟩ := X
          exact Iff.rfl
        hHl := by
          intro k rr hk w hw
          obtain ⟨a, -, rfl⟩ := (mem_hqT yes no κ l (l_ne hl) (⟨k, rr⟩ : HD L) D w).mp hw
          exact length_vals yes no κ rr hk a
        hHm := fun rr hk x => hole_corr (L := L) B hl hyn ρ e he (fun a => rfl) D rr hk x }
    refine ⟨Wn.card, ρ, ?_⟩
    obtain ⟨v, -, hv⟩ := (mem_tr hR φ hφ []).mp htr
    rw [Subsingleton.elim v default] at hv
    exact hv
  · rintro ⟨m, ρ, hφm⟩
    let N0 := Finset.univ.sup κ + 1
    have hκN : ∀ a, κ a < N0 := fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
    let e : A ⊕ Fin m → ℕ := Sum.elim κ (fun i => N0 + i)
    have he : Function.Injective e := by
      rintro (a | i) (b | j) h
      · simp only [e, Sum.elim_inl] at h
        rw [hκ h]
      · simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        have := hκN a
        omega
      · simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        have := hκN b
        omega
      · simp only [e, Sum.elim_inr] at h
        rw [Fin.ext (by omega : (i : ℕ) = j)]
    letI := Fintype.ofFinite B.ι
    let DN : Database := Finset.univ.image (fun x : A ⊕ Fin m => ((0 : ℕ), [e x]))
    let DX : Database := Finset.univ.biUnion (fun i : B.ι =>
      (Finset.univ.filter (fun x : Fin (B.arity i) → A ⊕ Fin m => ρ i x)).image
        (fun x => (1 + enc' B eqv i, List.ofFn (fun j => e (x j)))))
    let D : Database := DN ∪ DX
    have hmemD : ∀ f, f ∈ D ↔ (∃ x, f = (0, [e x])) ∨
        ∃ i x, ρ i x ∧ f = (1 + enc' B eqv i, List.ofFn (fun j => e (x j))) := by
      intro f
      simp only [D, DN, DX, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro (⟨x, rfl⟩ | ⟨i, x, hx, rfl⟩)
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr ⟨i, x, hx, rfl⟩
      · rintro (⟨x, rfl⟩ | ⟨i, x, hx, rfl⟩)
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr ⟨i, x, hx, rfl⟩
    have hD : IsDatabase (S0 B eqv) D := by
      intro f hf
      rcases (hmemD f).mp hf with ⟨x, rfl⟩ | ⟨i, x, -, rfl⟩
      · simp [IsFact, S0]
      · exact ⟨(S0_X B eqv i).1, by rw [(S0_X B eqv i).2]; simp⟩
    have hrel0 : ∀ t, t ∈ RAExpr.eval D (.rel 0) ↔ ∃ x, t = [e x] := by
      intro t
      rw [mem_eval_rel]
      constructor
      · rintro ⟨f, hf, h1, rfl⟩
        rcases (hmemD f).mp hf with ⟨x, rfl⟩ | ⟨i, x, -, rfl⟩
        · exact ⟨x, rfl⟩
        · simp at h1
      · rintro ⟨x, rfl⟩
        exact ⟨_, (hmemD _).mpr (Or.inl ⟨x, rfl⟩), rfl, rfl⟩
    have hrelX : ∀ i t, t ∈ RAExpr.eval D (.rel (1 + enc' B eqv i)) ↔
        ∃ x, ρ i x ∧ t = List.ofFn (fun j => e (x j)) := by
      intro i t
      rw [mem_eval_rel]
      constructor
      · rintro ⟨f, hf, h1, rfl⟩
        rcases (hmemD f).mp hf with ⟨x, rfl⟩ | ⟨i', x, hx, rfl⟩
        · simp at h1
          omega
        · have : i' = i := by
            simp only [enc', Nat.add_left_cancel_iff] at h1
            exact eqv.injective (Fin.ext h1)
          subst this
          exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, (hmemD _).mpr (Or.inr ⟨i, x, hx, rfl⟩), rfl, rfl⟩
    let inst : (Lk L B).Structure (A ⊕ Fin m) :=
      @Language.sumStructure _ _ _ (extStructure L A m) (B.structure ρ)
    have hR : Repr B (enc' B eqv) yes (hqT yes no κ l) D dim e :=
      { inj := he
        h0 := hrel0
        hXl := by
          intro k X w hw
          obtain ⟨x, -, rfl⟩ := (hrelX X.1 w).mp hw
          simp [X.2]
        hXm := by
          intro k X x
          obtain ⟨i, rfl⟩ := X
          change ρ i x ↔ _
          rw [hrelX]
          constructor
          · intro h
            exact ⟨x, h, rfl⟩
          · rintro ⟨x', hx', h⟩
            rwa [ofFn_inj_comp he h]
        hHl := by
          intro k rr hk w hw
          obtain ⟨a, -, rfl⟩ := (mem_hqT yes no κ l (l_ne hl) (⟨k, rr⟩ : HD L) D w).mp hw
          exact length_vals yes no κ rr hk a
        hHm := fun rr hk x => hole_corr (L := L) B hl hyn ρ e he (fun a => rfl) D rr hk x }
    refine ⟨D, hD, (mem_final B eqv yes φ _ D).mpr ⟨?_, ?_⟩⟩
    · exact (mem_tr hR φ hφ []).mpr ⟨default, by simp, hφm⟩
    · intro s hs
      obtain ⟨a, rfl⟩ := (mem_oldT hd hl D s).mp hs
      exact (hrel0 _).mpr ⟨Sum.inl a, rfl⟩

end MAProof
