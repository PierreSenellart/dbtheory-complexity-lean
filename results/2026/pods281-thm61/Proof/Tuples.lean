import Proof.Repr

/-!
# Reading the interpreted structure: the tuples of the database
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable {q : Problem.Param} {prov : Bool}

/-! ### Tuples of triples -/

variable (q prov) in
/-- The entry of class `c` of a tuple object of a triple. -/
noncomputable def entPt (c : VC) (t : BB q prov A) : BB q prov A :=
  mkPt q prov (.entT c (tg t).dflag) (co t)

theorem dom_entPt {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (c : VC) :
    Dom (.entT c (tg t).dflag) (co t) := by
  have h := dom t
  rw [ht] at h ⊢
  exact h

theorem tg_entPt {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (c : VC) :
    tg (entPt q prov c t) = .entT c d := by
  rw [entPt, mkPt_tg (dom_entPt ht c), ht]; rfl

theorem co_entPt {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (c : VC) :
    co (entPt q prov c t) = co t := mkPt_co (dom_entPt ht c)

theorem entryOf_tupT_iff {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (e : BB q prov A) :
    Spec.EntryOf q t e ↔ ∃ c, e = entPt q prov c t := by
  rw [entryOf_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [ht] at h2
    rcases he : tg e with _ | _ | _ | _ | ⟨c, d'⟩ | _ | ⟨c, d'⟩ <;> rw [he] at h1 h2 <;>
      simp only [Tg.isEnt, Bool.false_eq_true, Tg.tupOf] at h1 h2
    · injection h2 with h2
      subst h2
      exact ⟨c, BB.ext (by rw [he, tg_entPt ht]) (by rw [h3, co_entPt ht])⟩
    · exact Tg.noConfusion h2
  · rintro ⟨c, rfl⟩
    rw [tg_entPt ht, co_entPt ht, ht]
    exact ⟨rfl, rfl, rfl⟩

theorem enum_tupT {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) :
    BinEnum (Spec.Le q) (Spec.EntryOf q t) (fun j : Fin 5 => entPt q prov (VC.ofIdx j) t) where
  injective a b h := by
    have := congrArg tg h
    rw [tg_entPt ht, tg_entPt ht] at this
    injection this with h1
    have h2 := congrArg VC.idx h1
    rw [VC.idx_ofIdx, VC.idx_ofIdx] at h2
    exact Fin.ext h2
  posn_iff e := by
    rw [entryOf_tupT_iff ht]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨c.idx, c.idx_lt⟩, by rw [VC.ofIdx_idx]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
  le_iff a b := by
    rw [le_same_co (by rw [co_entPt ht, co_entPt ht]), tg_entPt ht, tg_entPt ht, Tg.le_iff]
    simp only [Tg.code, VC.idx_ofIdx, Fin.le_def]
    omega

theorem erank_entPt {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (c : VC) :
    Spec.erank q t (entPt q prov c t) = c.idx := by
  have := (enum_tupT ht).bitRank_eq ⟨c.idx, c.idx_lt⟩
  simp only [VC.ofIdx_idx] at this
  exact this

theorem ecount_tupT {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) :
    Spec.ecount q t = 5 := by
  have hset : {e | Spec.EntryOf q t e} =
      Set.range (fun j : Fin 5 => entPt q prov (VC.ofIdx j) t) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_range, (enum_tupT ht).posn_iff e, eq_comm]
  rw [Spec.ecount, hset, Set.ncard_range_of_injective (enum_tupT ht).injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ixv_entPt {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (c : VC) :
    ixv (entPt q prov c t) = coord c (ix3 t) := by
  rw [ixv, tg_entPt ht, co_entPt ht, ix3, ht]
  cases d <;> cases c <;> rfl

theorem num_entPt {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) (c : VC) :
    Spec.num q (entPt q prov c t) = val q prov c (coord c (ix3 t)) := by
  rw [num_ent (by rw [tg_entPt ht]; rfl), ixv_entPt ht, tg_entPt ht]
  rfl

theorem tl_getElem? (v : VC → Option A → ℕ) (trip : Option A × Option A × Option A) (c : VC) :
    (tl v trip)[c.idx]? = some (v c (coord c trip)) := by
  cases c <;> rfl

theorem tupleReads_tupT {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d)
    (τ : Problem.Tuple) :
    Spec.TupleReads q t τ ↔ τ = (0, tl (val q prov) (ix3 t)) := by
  unfold Spec.TupleReads
  rw [num_tupT ht, ecount_tupT ht]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext h1 (List.ext_getElem? fun n => ?_)
    by_cases hn : n < 5
    · have := h3 _ ((entryOf_tupT_iff ht _).mpr ⟨VC.ofIdx n, rfl⟩)
      have hidx : (VC.ofIdx n).idx = n := VC.idx_ofIdx ⟨n, hn⟩
      rw [erank_entPt ht, num_entPt ht, hidx] at this
      rw [this]
      have := tl_getElem? (val q prov) (ix3 t) (VC.ofIdx n)
      rw [hidx] at this
      exact this.symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [tl]; omega)]
  · rintro rfl
    refine ⟨rfl, by simp [tl], fun e he => ?_⟩
    obtain ⟨c, rfl⟩ := (entryOf_tupT_iff ht e).mp he
    rw [erank_entPt ht, num_entPt ht]
    exact tl_getElem? _ _ c

/-! ### Tuples of values -/

variable (q prov) in
/-- The entry of a tuple object of a value. -/
noncomputable def entUPt (t : BB q prov A) : BB q prov A :=
  mkPt q prov (.entU (tg t).vc (tg t).dflag) (co t)

theorem dom_entUPt {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    Dom (.entU (tg t).vc (tg t).dflag) (co t) := by
  have h := dom t
  rw [ht] at h ⊢
  exact h

theorem tg_entUPt {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    tg (entUPt q prov t) = .entU c d := by
  rw [entUPt, mkPt_tg (dom_entUPt ht), ht]; rfl

theorem co_entUPt {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    co (entUPt q prov t) = co t := mkPt_co (dom_entUPt ht)

theorem entryOf_tupU_iff {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d)
    (e : BB q prov A) : Spec.EntryOf q t e ↔ e = entUPt q prov t := by
  rw [entryOf_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [ht] at h2
    rcases he : tg e with _ | _ | _ | _ | ⟨c', d'⟩ | _ | ⟨c', d'⟩ <;> rw [he] at h1 h2 <;>
      simp only [Tg.isEnt, Bool.false_eq_true, Tg.tupOf] at h1 h2
    · exact Tg.noConfusion h2
    · injection h2 with h2 h2'
      subst h2 h2'
      exact BB.ext (by rw [he, tg_entUPt ht]) (by rw [h3, co_entUPt ht])
  · rintro rfl
    rw [tg_entUPt ht, co_entUPt ht, ht]
    exact ⟨rfl, rfl, rfl⟩

theorem erank_entUPt {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    Spec.erank q t (entUPt q prov t) = 0 := by
  rw [Spec.erank, bitRank, Set.ncard_eq_zero]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx _ hne
  exact hne ((entryOf_tupU_iff ht x).mp hx)

theorem ecount_tupU {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    Spec.ecount q t = 1 := by
  have hset : {e | Spec.EntryOf q t e} = {entUPt q prov t} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, entryOf_tupU_iff ht]
  rw [Spec.ecount, hset, Set.ncard_singleton]

theorem num_entUPt {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d) :
    Spec.num q (entUPt q prov t) = val q prov c (ix t) := by
  rw [num_ent (by rw [tg_entUPt ht]; rfl), tg_entUPt ht]
  congr 1
  rw [ixv, ix, tg_entUPt ht, co_entUPt ht, ht]
  rfl

theorem tupleReads_tupU {t : BB q prov A} {c : VC} {d : Bool} (ht : tg t = .tupU c d)
    (τ : Problem.Tuple) :
    Spec.TupleReads q t τ ↔ τ = (1, [val q prov c (ix t)]) := by
  unfold Spec.TupleReads
  rw [num_tupU ht, ecount_tupU ht]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext h1 ?_
    have := h3 _ ((entryOf_tupU_iff ht _).mpr rfl)
    rw [erank_entUPt ht, num_entUPt ht] at this
    match hτ : τ.2, h2 with
    | [a], _ =>
      rw [hτ] at this
      simp only [List.getElem?_cons_zero, Option.some.injEq] at this
      rw [this]
  · rintro rfl
    refine ⟨rfl, rfl, fun e he => ?_⟩
    rw [(entryOf_tupU_iff ht e).mp he, erank_entUPt ht, num_entUPt ht]
    rfl

/-! ### The database -/

theorem dom_tupT_of_mem {trip : Option A × Option A × Option A} (h : trip ∈ Ts A) :
    Dom (.tupT trip.1.isNone) (coords3 trip) := by
  rcases mem_Ts.mp h with rfl | ⟨⟨a, b, c⟩, hg, rfl⟩
  · exact allBot_iff.mpr rfl
  · exact hg

theorem ix3_mkPt_tupT {trip : Option A × Option A × Option A} (h : trip ∈ Ts A) :
    ix3 (mkPt q prov (.tupT trip.1.isNone) (coords3 trip)) = trip := by
  have hd := dom_tupT_of_mem h
  rw [ix3, mkPt_tg hd, mkPt_co hd]
  rcases mem_Ts.mp h with rfl | ⟨⟨a, b, c⟩, hg, rfl⟩ <;> rfl

theorem ix3_mem {t : BB q prov A} {d : Bool} (ht : tg t = .tupT d) : ix3 t ∈ Ts A := by
  rw [mem_Ts, ix3]
  have h := dom t
  rw [ht] at h
  by_cases hd : (tg t).dflag = true
  · rw [if_pos hd]; exact Or.inl rfl
  · rw [if_neg hd]
    rw [ht] at hd
    simp only [Tg.dflag] at hd
    simp only [Dom, hd, Bool.false_eq_true, if_false] at h
    exact Or.inr ⟨_, h, rfl⟩

theorem tg_tup {t : BB q prov A} (h : Spec.Tup q t) :
    (∃ d, tg t = .tupT d) ∨ ∃ c d, tg t = .tupU c d := by
  rw [tup_iff] at h
  rcases ht : tg t <;> rw [ht] at h <;> simp_all [Tg.isTup]

theorem mem_db_iff (τ : Problem.Tuple) :
    τ ∈ db (val q prov) (Xs A) (Ys A) (Zs A) (Ts A) ↔
      ∃ t : BB q prov A, Spec.Tup q t ∧ Spec.TupleReads q t τ := by
  simp only [db, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨trip, htrip, rfl⟩ | ⟨⟨c, a⟩, hp, rfl⟩)
    · have hd := dom_tupT_of_mem htrip
      refine ⟨mkPt q prov (.tupT trip.1.isNone) (coords3 trip), ?_, ?_⟩
      · rw [tup_iff, mkPt_tg hd]; rfl
      · rw [tupleReads_tupT (mkPt_tg hd), ix3_mkPt_tupT htrip]
    · have hm : a ∈ cls (Xs A) (Ys A) (Zs A) c := mem_vals.mp hp
      have hd := dom_one (dom_tupU_true c) (dom_tupU_false c) (mem_cls.mp hm)
      refine ⟨mkPt q prov (.tupU c a.isNone) (coordsOf a), ?_, ?_⟩
      · rw [tup_iff, mkPt_tg hd]; rfl
      · rw [tupleReads_tupU (mkPt_tg hd), ix_mkPt hd rfl]
  · rintro ⟨t, ht, hr⟩
    rcases tg_tup ht with ⟨d, hd⟩ | ⟨c, d, hd⟩
    · rw [tupleReads_tupT hd] at hr
      exact Or.inl ⟨ix3 t, ix3_mem hd, hr.symm⟩
    · rw [tupleReads_tupU hd] at hr
      refine Or.inr ⟨(c, ix t), mem_vals.mpr (mem_cls.mpr ?_), hr.symm⟩
      have hd' : tg t = Tg.tupU c (tg t).dflag := by rw [hd]; rfl
      exact ix_mem (dom_tupU_false c) hd'

end Proof
