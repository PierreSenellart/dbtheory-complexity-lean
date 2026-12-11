import Proof.Sem
import Proof.WF

namespace RAProof

open Problem Cslib.Logic.FO RawFormula

/-! ### From a finite model to a database -/

open Classical in
/-- The `k`-tuples over `{0, …, n}` satisfying `P`. -/
noncomputable def tupSet (n k : ℕ) (P : List (Fin (n + 1)) → Prop) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter fun f => P (List.ofFn f)).image
    fun f => (List.ofFn f).map Fin.val

theorem mem_tupSet {n k : ℕ} {P : List (Fin (n + 1)) → Prop} {u : List ℕ} :
    u ∈ tupSet n k P ↔ ∃ as : List (Fin (n + 1)), as.length = k ∧ P as ∧ u = as.map Fin.val := by
  simp only [tupSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨List.ofFn f, by simp, hf, rfl⟩
  · rintro ⟨as, rfl, h, rfl⟩
    exact ⟨fun i => as[i], by simpa [List.ofFn_getElem] using h, by simp [List.ofFn_getElem]⟩

/-- The database of a structure on `Fin (n + 1)`. -/
noncomputable def dbOf (φ : RawFormula) (n : ℕ) (I : ℕ → List (Fin (n + 1)) → Prop) :
    List (Finset (List ℕ)) :=
  (List.range (bnd φ)).map fun i =>
    if i = 0 then (Finset.range (n + 1)).image (fun a => [a])
    else tupSet n (Nat.unpair (i - 1)).2 (I (Nat.unpair (i - 1)).1)

theorem dbRel_dbOf (φ : RawFormula) (n : ℕ) (I : ℕ → List (Fin (n + 1)) → Prop) (i : ℕ)
    (hi : i < bnd φ) :
    dbRel (dbOf φ n I) i = ↑(if i = 0 then (Finset.range (n + 1)).image (fun a => [a])
      else tupSet n (Nat.unpair (i - 1)).2 (I (Nat.unpair (i - 1)).1)) := by
  simp [dbRel, dbOf, List.getD_eq_getElem?_getD, hi]

theorem isDB_dbOf (φ : RawFormula) (n : ℕ) (I : ℕ → List (Fin (n + 1)) → Prop) :
    IsDB (schema φ) (dbOf φ n I) := by
  refine ⟨by simp [dbOf, schema], ?_⟩
  intro r k T hk hT t ht
  have hr : r < bnd φ := by
    by_contra h
    simp [schema, h] at hk
  rw [schema_getElem? φ r hr] at hk
  simp only [dbOf, List.getElem?_map, List.getElem?_range hr, Option.map_some,
    Option.some.injEq] at hT
  cases hk; subst hT
  split_ifs at ht ⊢
  · simp only [Finset.mem_image, Finset.mem_range] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rfl
  · obtain ⟨as, hl, _, rfl⟩ := mem_tupSet.1 ht
    simp [hl]

theorem exists_db_of_finSat (lam : ℕ → Set (List ℕ)) (φ : RawFormula) (h : FinSat φ) :
    ∃ D, IsDB (schema φ) D ∧ ∃ t, t ∈ (tr (φ.varBound + 1) φ).sem lam (dbRel D) := by
  obtain ⟨n, I, v, hv⟩ := (finSat_iff_exists_satOnFin φ).1 h
  refine ⟨dbOf φ n I, isDB_dbOf φ n I, vec Fin.val (φ.varBound + 1) v, ?_⟩
  have h0 := dbRel_dbOf φ n I 0 (bnd_pos φ)
  simp only [ite_true] at h0
  refine (tr_sem lam (dbRel (dbOf φ n I)) Fin.val Fin.val_injective I ?_ ?_ _ φ (by omega)
    ?_ v).2 hv
  · intro u hu
    rw [h0] at hu
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hu
    obtain ⟨a, _, rfl⟩ := hu
    rfl
  · intro a
    rw [h0]
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      List.cons.injEq, and_true, exists_eq_right]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩
  · intro p hp
    have hlt := relIdx_lt_bnd φ hp
    have hne : relIdx p.1 p.2 ≠ 0 := by simp [relIdx]
    have hup : Nat.unpair (relIdx p.1 p.2 - 1) = p := by simp [relIdx]
    rw [dbRel_dbOf φ n I _ hlt]
    simp only [hne, ite_false, hup]
    refine ⟨fun u hu => ?_, fun as hl => ?_⟩
    · obtain ⟨as, hl, _, rfl⟩ := mem_tupSet.1 hu
      simp [hl]
    · rw [Finset.mem_coe, mem_tupSet]
      constructor
      · exact fun h => ⟨as, hl, h, rfl⟩
      · rintro ⟨bs, _, hb, he⟩
        rwa [List.map_injective_iff.2 Fin.val_injective he]

/-! ### From a database to a finite model -/

theorem len_of_isDB {S : List ℕ} {D : List (Finset (List ℕ))} (hD : IsDB S D) {r k : ℕ}
    (hk : S[r]? = some k) {u : List ℕ} (hu : u ∈ dbRel D r) : u.length = k := by
  have hr : r < S.length := by
    by_contra h
    simp [List.getElem?_eq_none (by omega : S.length ≤ r)] at hk
  have hr' : r < D.length := by rw [hD.1]; exact hr
  refine hD.2 r k (D[r]) hk (List.getElem?_eq_getElem hr') u ?_
  simpa [dbRel, List.getD_eq_getElem?_getD, hr'] using hu

theorem finSat_of_db (lam : ℕ → Set (List ℕ)) (φ : RawFormula) (D : List (Finset (List ℕ)))
    (hD : IsDB (schema φ) D) (t : List ℕ)
    (ht : t ∈ (tr (φ.varBound + 1) φ).sem lam (dbRel D)) : FinSat φ := by
  let M := {a : ℕ // [a] ∈ dbRel D 0}
  let I : ℕ → List M → Prop := fun r as => as.map Subtype.val ∈ dbRel D (relIdx r as.length)
  have hD0 : ∀ u ∈ dbRel D 0, u.length = 1 := fun u hu =>
    len_of_isDB hD (by rw [schema_getElem? φ 0 (bnd_pos φ)]; rfl) hu
  have hU : ∀ a, [a] ∈ dbRel D 0 ↔ ∃ m : M, m.val = a :=
    fun a => ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩
  have hpow := tr_sub_pow lam (dbRel D) _ φ hD0 t ht
  have hpow' := (mem_pow lam (dbRel D) hD0 _ t).1 hpow
  have hne : Nonempty M := by
    obtain ⟨a, as, rfl⟩ : ∃ a as, t = a :: as := by
      cases t with
      | nil => simp at hpow'
      | cons a as => exact ⟨a, as, rfl⟩
    exact ⟨⟨a, hpow'.2 a (by simp)⟩⟩
  obtain ⟨m0⟩ := hne
  obtain ⟨v, rfl⟩ := exists_vec lam (dbRel D) Subtype.val hD0 hU _ (fun _ => m0) t hpow
  have hfin : Finite M := by
    refine Finite.of_injective (β := {u // u ∈ D.getD 0 ∅})
      (fun m => ⟨[m.1], m.2⟩) fun a b hab => ?_
    have := congrArg Subtype.val hab
    simp only [List.cons.injEq, and_true] at this
    exact Subtype.ext this
  refine ⟨M, hfin, ⟨m0⟩, I, v, ?_⟩
  refine (tr_sem lam (dbRel D) Subtype.val Subtype.val_injective I hD0 hU _ φ (by omega)
    ?_ v).1 ht
  intro p hp
  have hlt := relIdx_lt_bnd φ hp
  refine ⟨fun u hu => len_of_isDB hD ?_ hu, fun as hl => ?_⟩
  · rw [schema_getElem? φ _ hlt]; simp [relIdx]
  · simp only [I, hl]

/-! ### The interpretation `λ₀(L₀) = V¹` -/

/-- Every external predicate is interpreted as the set of all unary tuples. -/
def lam0 : ℕ → Set (List ℕ) := fun _ => {t | t.length = 1}

theorem isInterp_lam0 : IsInterp accS lam0 := by
  intro l p hp
  obtain ⟨rfl, rfl⟩ : l = 0 ∧ p = ⟨1, []⟩ := by
    rcases l with _ | l
    · simp only [accS, List.getElem?_cons_zero, Option.some.injEq] at hp
      exact ⟨rfl, hp.symm⟩
    · simp [accS] at hp
  refine ⟨fun γ hγ => hγ, ?_⟩
  intro pat hpat
  simp only [ExtPred.allPatterns, List.nil_append, List.mem_singleton] at hpat
  subst hpat
  refine ⟨fun _ => [[]], Computable.const _, ?_⟩
  intro α hα
  simp only [Finset.Icc_self, Finset.card_singleton] at hα
  obtain ⟨a, rfl⟩ : ∃ a, α = [a] := by
    match α, hα with
    | [a], _ => exact ⟨a, rfl⟩
  ext β
  simp only [List.mem_singleton, Set.mem_ofPred_eq, Access, restrict, Finset.Icc_self,
    Finset.sort_singleton, Finset.sort_empty, List.map_nil, lam0]
  constructor
  · rintro rfl
    exact ⟨[a], rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, h⟩
    exact h.symm

/-! ### Yes-instances of the reduction -/

theorem isYes_inst_iff (φ : RawFormula) : IsYes (inst φ) ↔ ¬FinSat φ := by
  constructor
  · rintro ⟨_, _, c, hc⟩ hfs
    obtain ⟨D, hD, t0, ht0⟩ := exists_db_of_finSat lam0 φ hfs
    obtain ⟨y, s, _, _, hsub⟩ := hc lam0 isInterp_lam0 D hD
    have hinf : Set.Infinite (↑s : Set (List ℕ)) :=
      Set.infinite_of_injective_forall_mem (f := fun a : ℕ => [a] ++ t0)
        (fun a b hab => by simpa using hab)
        (fun a => hsub ⟨[a], by simp [lam0, Expr.sem], t0, ht0, rfl⟩)
    exact hinf s.finite_toSet
  · intro hns
    refine ⟨by simp [AccessSchemaWF, inst, accS], inst_wf φ, ?_⟩
    let y : ℕ := Encodable.encode (∅ : Finset (List ℕ))
    refine ⟨Nat.Partrec.Code.const
      (Encodable.encode (Sum.inr y : (ℕ × ℕ) ⊕ ℕ)), ?_⟩
    intro lam _ D hD
    refine ⟨y, ∅, ⟨[], Reaches.nil, ?_⟩, Encodable.encodek _, ?_⟩
    · simp only [step, Nat.Partrec.Code.eval_const, Part.map_some, Denumerable.ofNat_encode,
        Part.mem_some_iff]
    · rintro t ⟨_, _, t2, ht2, _⟩
      exact absurd (finSat_of_db lam φ D hD t2 ht2) hns

end RAProof
