import Proof.Sem2

/-!
# The semantic equivalence
-/

namespace Proof

open Problem FirstOrder FirstOrder.Language DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

/-! ## From a database to a model -/

theorem sem_forward (lam D : ℕ → Set Tuple) (hD : IsDatabase (schemaA φ A) D)
    (hne : (eval lam D (.prod (trans (nm φ) φ) (Gexp φ A))).Nonempty) :
    ∃ m, SORealize (newLang L) (A ⊕ Fin m) [B] φ true := by
  obtain ⟨t, t₁, h₁, t₂, h₂, rfl⟩ := hne
  have ht₂ : t₂ = [] := by
    simp only [Gexp, mem_eval_diff] at h₂
    exact mem_eval_proj_nil lam D _ _ h₂.1
  subst ht₂
  have hc : Cons φ A D := (gexp_iff φ hD).mp h₂
  choose val hval using hc.ne
  have hfin0 : (D 0).Finite := db_fin hD (schemaA_zero φ A)
  have : Finite (Dom D) := by
    have := hfin0.to_subtype
    exact Finite.of_injective (fun v : Dom D => (⟨[v.1], v.2⟩ : D 0)) (by
      intro v w h
      simp only [Subtype.mk.injEq, List.cons.injEq, and_true] at h
      exact Subtype.ext h)
  let New := {v : Dom D // [v.1] ∉ D 1}
  let _ : Fintype New := Fintype.ofFinite New
  let m := Fintype.card New
  let en : New ≃ Fin m := Fintype.equivFin New
  let f : A ⊕ Fin m → Dom D := fun x =>
    match x with
    | Sum.inl a => ⟨val a, hc.inU a _ (hval a)⟩
    | Sum.inr i => (en.symm i).1
  have hinj : Function.Injective f := by
    rintro (a | i) (b | j) h
    · simp only [f, Subtype.mk.injEq] at h
      rw [hc.disj a b (val a) (hval a) (h ▸ hval b)]
    · exfalso
      exact (en.symm j).2 (by simp only [f] at h; rw [← h]; exact hc.inOld a _ (hval a))
    · exfalso
      exact (en.symm i).2 (by simp only [f] at h; rw [h]; exact hc.inOld b _ (hval b))
    · simp only [f] at h
      rw [en.symm.injective (Subtype.ext h)]
  have hsurj : Function.Surjective f := by
    intro v
    by_cases hv : [v.1] ∈ D 1
    · obtain ⟨a, w, hw, hn⟩ := hc.oldN _ hv
      simp only [List.cons.injEq, and_true] at hw
      refine ⟨Sum.inl a, Subtype.ext ?_⟩
      simp only [f]
      rw [hc.single a _ _ (hval a) hn, hw]
    · refine ⟨Sum.inr (en ⟨v, hv⟩), ?_⟩
      simp [f]
  let e : A ⊕ Fin m ≃ Dom D := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let ρ : B.Assignment (A ⊕ Fin m) := fun i z =>
    vals (e ∘ z) ∈ D (nm φ (Sum.inr ⟨i, rfl⟩ : (Lst L B).Relations (B.arity i)))
  have e1 : ∀ a, NameRel φ D a (e (Sum.inl a)).1 := fun a => hval a
  have e2 : ∀ i, [(e (Sum.inr i)).1] ∉ D 1 := fun i => (en.symm i).2
  have hT := (trans_iff φ ρ hD hc e e1 e2 (fun i _ z => Iff.rfl) lam t₁).mp h₁
  exact ⟨m, ρ, hT.2⟩

/-! ## From a model to a database -/

section Backward

variable {m : ℕ} (ρ : B.Assignment (A ⊕ Fin m))

/-- An injective coding of the extended universe by numbers. -/
noncomputable def enc (A : Type) [Fintype A] (m : ℕ) (x : A ⊕ Fin m) : ℕ :=
  (Fintype.equivFin (A ⊕ Fin m) x).val

theorem enc_injective : Function.Injective (enc A m) := by
  intro x y h
  exact (Fintype.equivFin _).injective (Fin.ext h)

/-- The relation of a symbol in the database built from a model. -/
def relD : (Σ l, (Lst L B).Relations l) → Set Tuple
  | ⟨l, Sum.inl (Sum.inl r)⟩ =>
    {t | ∃ y : Fin l → A, Structure.RelMap r y ∧ t = List.ofFn fun i => enc A m (Sum.inl (y i))}
  | ⟨l, Sum.inr ⟨i, h⟩⟩ =>
    {t | ∃ z : Fin l → A ⊕ Fin m, ρ i (fun p => z (Fin.cast h p)) ∧ t = List.ofFn fun p => enc A m (z p)}
  | _ => ∅

/-- The database built from a model. -/
def dbOf (k : ℕ) : Set Tuple :=
  {t | (k = 0 ∧ ∃ x, t = [enc A m x]) ∨ (k = 1 ∧ ∃ a, t = [enc A m (Sum.inl a)]) ∨
    (∃ (j : ℕ) (hj : j < (syms φ).length), k = 2 + j ∧ t ∈ relD ρ (syms φ)[j]) ∨
    (∃ a : A, k = c0 φ + rank a ∧ t = [enc A m (Sum.inl a)])}

theorem mem_dbOf_zero (t : Tuple) : t ∈ dbOf φ ρ 0 ↔ ∃ x, t = [enc A m x] := by
  simp only [dbOf, Set.mem_ofPred_eq, true_and]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨j, _, h, _⟩ | ⟨a, h, _⟩)
    · exact h
    · omega
    · omega
    · simp only [c0] at h; omega
  · intro h; exact Or.inl h

theorem mem_dbOf_one (t : Tuple) : t ∈ dbOf φ ρ 1 ↔ ∃ a, t = [enc A m (Sum.inl a)] := by
  simp only [dbOf, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨j, _, h, _⟩ | ⟨a, h, _⟩)
    · omega
    · exact h
    · omega
    · simp [c0] at h; omega
  · intro h; exact Or.inr (Or.inl ⟨by trivial, h⟩)

theorem mem_dbOf_sym (j : ℕ) (hj : j < (syms φ).length) (t : Tuple) :
    t ∈ dbOf φ ρ (2 + j) ↔ t ∈ relD ρ (syms φ)[j] := by
  simp only [dbOf, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨j', hj', h, ht⟩ | ⟨a, h, _⟩)
    · omega
    · omega
    · obtain rfl : j' = j := by omega
      exact ht
    · simp [c0] at h; omega
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, h⟩))

theorem mem_dbOf_N (a : A) (t : Tuple) :
    t ∈ dbOf φ ρ (c0 φ + rank a) ↔ t = [enc A m (Sum.inl a)] := by
  simp only [dbOf, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨j', hj', h, ht⟩ | ⟨b, h, ht⟩)
    · simp [c0] at h
    · simp [c0] at h; omega
    · simp [c0] at h; omega
    · rw [rank_injective (by omega : rank a = rank b)]; exact ht
  · intro h; exact Or.inr (Or.inr (Or.inr ⟨a, rfl, h⟩))

theorem nameRel_dbOf (a : A) (v : ℕ) : NameRel φ (dbOf φ ρ) a v ↔ v = enc A m (Sum.inl a) := by
  rw [NameRel, mem_dbOf_N]; simp

theorem relD_finite_len (s : Σ l, (Lst L B).Relations l) :
    (relD ρ s).Finite ∧ ∀ t ∈ relD ρ s, t.length = s.1 := by
  rcases s with ⟨l, (r | o) | ⟨i, h⟩⟩
  · refine ⟨(Set.finite_range fun y : Fin l → A => List.ofFn fun i => enc A m (Sum.inl (y i))).subset ?_, ?_⟩
    · rintro t ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
    · rintro t ⟨y, -, rfl⟩; simp
  · exact ⟨Set.finite_empty, by simp [relD]⟩
  · refine ⟨(Set.finite_range fun z : Fin l → A ⊕ Fin m => List.ofFn fun p => enc A m (z p)).subset ?_, ?_⟩
    · rintro t ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
    · rintro t ⟨z, -, rfl⟩; simp

theorem isDatabase_dbOf : IsDatabase (schemaA φ A) (dbOf φ ρ) := by
  intro R hR
  have hget : ∀ k, (schemaA φ A)[R]? = some k → (schemaA φ A)[R] = k := by
    intro k hk; rw [List.getElem?_eq_getElem hR] at hk; exact Option.some.inj hk
  rw [length_schemaA] at hR
  by_cases h0 : R = 0
  · subst h0
    refine ⟨(Set.finite_range fun x => [enc A m x]).subset ?_, ?_⟩
    · intro t ht; obtain ⟨x, rfl⟩ := (mem_dbOf_zero φ ρ t).mp ht; exact ⟨x, rfl⟩
    · intro t ht; obtain ⟨x, rfl⟩ := (mem_dbOf_zero φ ρ t).mp ht
      rw [hget 1 (schemaA_zero φ A)]; rfl
  by_cases h1 : R = 1
  · subst h1
    refine ⟨(Set.finite_range fun a : A => [enc A m (Sum.inl a)]).subset ?_, ?_⟩
    · intro t ht; obtain ⟨x, rfl⟩ := (mem_dbOf_one φ ρ t).mp ht; exact ⟨x, rfl⟩
    · intro t ht; obtain ⟨x, rfl⟩ := (mem_dbOf_one φ ρ t).mp ht
      rw [hget 1 (schemaA_one φ A)]; rfl
  by_cases hs : R < c0 φ
  · obtain ⟨j, rfl⟩ : ∃ j, R = 2 + j := ⟨R - 2, by omega⟩
    have hj : j < (syms φ).length := by simp [c0] at hs; omega
    have := relD_finite_len ρ (syms φ)[j]
    refine ⟨this.1.subset fun t ht => (mem_dbOf_sym φ ρ j hj t).mp ht, fun t ht => ?_⟩
    rw [hget _ (schemaA_sym φ A j hj)]
    exact this.2 t ((mem_dbOf_sym φ ρ j hj t).mp ht)
  · refine ⟨(Set.finite_range fun a : A => [enc A m (Sum.inl a)]).subset ?_, ?_⟩
    · intro t ht
      simp only [dbOf, Set.mem_ofPred_eq] at ht
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j, hj, h, _⟩ | ⟨a, _, rfl⟩
      · omega
      · omega
      · simp [c0] at hs; omega
      · exact ⟨a, rfl⟩
    · intro t ht
      simp only [dbOf, Set.mem_ofPred_eq] at ht
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j, hj, h, _⟩ | ⟨a, ha, rfl⟩
      · omega
      · omega
      · simp [c0] at hs; omega
      · subst ha
        rw [hget 1 (schemaA_N φ A a)]; rfl

theorem cons_dbOf : Cons φ A (dbOf φ ρ) := by
  have hn := nameRel_dbOf φ ρ (A := A)
  refine ⟨fun a => ⟨_, (hn a _).mpr rfl⟩, fun a v w hv hw => ?_, fun a b v ha hb => ?_,
    fun a v h => ?_, fun a v h => ?_, fun t ht => ?_, fun j hj => ?_⟩
  · rw [(hn a v).mp hv, (hn a w).mp hw]
  · rw [hn] at ha hb
    exact Sum.inl_injective (enc_injective (ha.symm.trans hb))
  · rw [hn] at h; subst h; exact (mem_dbOf_zero φ ρ _).mpr ⟨_, rfl⟩
  · rw [hn] at h; subst h; exact (mem_dbOf_one φ ρ _).mpr ⟨_, rfl⟩
  · obtain ⟨a, rfl⟩ := (mem_dbOf_one φ ρ t).mp ht
    exact ⟨a, _, rfl, (hn a _).mpr rfl⟩
  · have hm := mem_dbOf_sym φ ρ j hj
    revert hm
    generalize (syms φ)[j] = s
    rcases s with ⟨l, (r | o) | i⟩
    · intro hm t
      rw [hm]
      simp only [hn, forall₂_finRange_eq]
      simp only [relD, Set.mem_ofPred_eq]
    · intro; trivial
    · intro; trivial

theorem sem_backward (lam : ℕ → Set Tuple)
    (h : @Sentence.Realize (Lst L B) (A ⊕ Fin m) (extSt A m ρ) φ) :
    ∃ D, IsDatabase (schemaA φ A) D ∧ (eval lam D (.prod (trans (nm φ) φ) (Gexp φ A))).Nonempty := by
  let D := dbOf φ ρ
  have hD : IsDatabase (schemaA φ A) D := isDatabase_dbOf φ ρ
  have hc : Cons φ A D := cons_dbOf φ ρ
  let f : A ⊕ Fin m → Dom D := fun x => ⟨enc A m x, (mem_dbOf_zero φ ρ _).mpr ⟨x, rfl⟩⟩
  have hb : Function.Bijective f := by
    refine ⟨fun x y hxy => enc_injective (congrArg Subtype.val hxy), fun v => ?_⟩
    obtain ⟨x, hx⟩ := (mem_dbOf_zero φ ρ _).mp v.2
    exact ⟨x, Subtype.ext (by simp only [List.cons.injEq, and_true] at hx; exact hx.symm)⟩
  let e : A ⊕ Fin m ≃ Dom D := Equiv.ofBijective f hb
  have e1 : ∀ a, NameRel φ D a (e (Sum.inl a)).1 := fun a => (nameRel_dbOf φ ρ a _).mpr rfl
  have e2 : ∀ i, [(e (Sum.inr i)).1] ∉ D 1 := by
    intro i hi
    obtain ⟨a, ha⟩ := (mem_dbOf_one φ ρ _).mp hi
    simp only [List.cons.injEq, and_true] at ha
    exact Sum.inl_ne_inr (enc_injective ha).symm
  have eρ : ∀ i, (⟨B.arity i, Sum.inr ⟨i, rfl⟩⟩ : Σ l, (Lst L B).Relations l) ∈ syms φ →
      ∀ z, ρ i z ↔ vals (e ∘ z) ∈ D (nm φ (Sum.inr ⟨i, rfl⟩ : (Lst L B).Relations (B.arity i))) := by
    intro i hi z
    have hj := symIdx_lt φ hi
    have hsj := getElem_symIdx φ hi
    show _ ↔ vals (e ∘ z) ∈ D (2 + symIdx φ _)
    rw [mem_dbOf_sym φ ρ _ hj, hsj]
    simp only [relD, Set.mem_ofPred_eq, Fin.cast_eq_self]
    constructor
    · intro hz; exact ⟨z, hz, rfl⟩
    · rintro ⟨z', hz', hzz⟩
      have : z = z' := by
        funext p
        have := congrArg (fun l : List ℕ => l[(p : ℕ)]?) hzz
        simp only [vals, List.getElem?_ofFn] at this
        simp only [Fin.is_lt, ↓reduceDIte, Option.some.injEq] at this
        exact enc_injective this
      rw [this]; exact hz'
  refine ⟨D, hD, [] ++ [], [], (trans_iff φ ρ hD hc e e1 e2 eρ lam []).mpr ⟨rfl, h⟩, [],
    (gexp_iff φ hD).mpr hc, rfl⟩

end Backward

theorem sem_iff (lam : ℕ → Set Tuple) :
    (∃ D, IsDatabase (schemaA φ A) D ∧ (eval lam D (.prod (trans (nm φ) φ) (Gexp φ A))).Nonempty) ↔
      ∃ m, SORealize (newLang L) (A ⊕ Fin m) [B] φ true := by
  constructor
  · rintro ⟨D, hD, hne⟩; exact sem_forward φ lam D hD hne
  · rintro ⟨m, ρ, h⟩; exact sem_backward φ ρ lam h

end Proof
