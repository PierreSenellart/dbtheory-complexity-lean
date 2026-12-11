import Proof.Wf

/-!
# Element-level relations

Total versions of the decoding functions, and the basic relations of the encoding as
relations decided up to well-formedness.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The vocabulary. -/
abbrev L0 : Language := Language.pgqDb

variable {A : Type} [L0.Structure A]

/-! ### Total versions -/

open Classical in
/-- The number written by an element (`0` on infinite structures). -/
noncomputable def vlA (a : A) : ℕ :=
  if h : Nonempty (Fintype A) then @vl A _ h.some a else 0

open Classical in
/-- The rank of an element (`0` on infinite structures). -/
noncomputable def rkA (a : A) : ℕ :=
  if h : Nonempty (Fintype A) then @rk A _ h.some a else 0

open Classical in
variable (A) in
/-- The instance a structure stands for. -/
noncomputable def decA : Problem.Instance :=
  if h : Nonempty (Fintype A) then @decodeStr A _ h.some else ⟨[], []⟩

theorem vlA_eq [Fintype A] (a : A) : vlA a = vl a := by
  unfold vlA
  rw [dif_pos (⟨inferInstance⟩ : Nonempty (Fintype A))]
  congr
  exact Subsingleton.elim _ _

theorem rkA_eq [Fintype A] (a : A) : rkA a = rk a := by
  unfold rkA
  rw [dif_pos (⟨inferInstance⟩ : Nonempty (Fintype A))]
  congr
  exact Subsingleton.elim _ _

theorem decA_eq [Fintype A] : decA A = decodeStr A := by
  unfold decA
  rw [dif_pos (⟨inferInstance⟩ : Nonempty (Fintype A))]
  congr
  exact Subsingleton.elim _ _

/-- The values of a tuple of elements. -/
noncomputable def vals {n : ℕ} (a : Fin n → A) : List ℕ := List.ofFn fun i => vlA (a i)

@[simp] theorem length_vals {n : ℕ} (a : Fin n → A) : (vals a).length = n := by simp [vals]

/-- All the elements of a tuple are values. -/
def AllVal {ι : Type} (a : ι → A) : Prop := ∀ i, IsVal (a i)

/-- The well-formedness facts, as a predicate on structures. -/
def WF : SPred L0 := fun A _ => WfFacts A

theorem vals_inj (hF : WfFacts A) [Finite A] {n : ℕ} {a b : Fin n → A} (ha : AllVal a)
    (hb : AllVal b) (h : vals a = vals b) : a = b := by
  let _ := Fintype.ofFinite A
  funext i
  have := congrArg (fun l => l[i.1]?) h
  simp only [vals, List.getElem?_ofFn, i.2, dite_true, Fin.eta, Option.some.injEq] at this
  rw [vlA_eq, vlA_eq] at this
  exact vl_inj hF (ha i) (hb i) this

theorem vlA_inj (hF : WfFacts A) [Finite A] {a b : A} (ha : IsVal a) (hb : IsVal b)
    (h : vlA a = vlA b) : a = b := by
  let _ := Fintype.ofFinite A
  rw [vlA_eq, vlA_eq] at h
  exact vl_inj hF ha hb h

theorem vals_append {n m : ℕ} (a : Fin n → A) (b : Fin m → A) :
    vals (Fin.append a b) = vals a ++ vals b := by
  simp [vals, List.ofFn_add, Fin.append_left, Fin.append_right]

/-! ### Atoms -/

namespace Dec

variable {W : SPred L0} {β : Type}

theorem isVal (x : β) : DecW W β (fun A _ _ v => IsVal (v x)) :=
  (DecW.rel pqVal ![x]).congr fun A _ _ _ _ _ v => by
    simp only [IsVal]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

theorem isPos (x : β) : DecW W β (fun A _ _ v => IsPos (v x)) :=
  (DecW.rel pqPos ![x]).congr fun A _ _ _ _ _ v => by
    simp only [IsPos]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

theorem isTup (x : β) : DecW W β (fun A _ _ v => IsTup (v x)) :=
  (DecW.rel pqTup ![x]).congr fun A _ _ _ _ _ v => by
    simp only [IsTup]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

theorem isRel (x : β) : DecW W β (fun A _ _ v => IsRel (v x)) :=
  (DecW.rel pqRel ![x]).congr fun A _ _ _ _ _ v => by
    simp only [IsRel]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

theorem lt (x y : β) : DecW W β (fun A _ _ v => Lt (v x) (v y)) :=
  (DecW.rel pqLt ![x, y]).congr fun A _ _ _ _ _ v => by
    simp only [Lt]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem bit (x y : β) : DecW W β (fun A _ _ v => Bit (v x) (v y)) :=
  (DecW.rel pqBit ![x, y]).congr fun A _ _ _ _ _ v => by
    simp only [Bit]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem inRel (x y : β) : DecW W β (fun A _ _ v => InRel (v x) (v y)) :=
  (DecW.rel pqInRel ![x, y]).congr fun A _ _ _ _ _ v => by
    simp only [InRel]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem cand (x y : β) : DecW W β (fun A _ _ v => Cand (v x) (v y)) :=
  (DecW.rel pqCand ![x, y]).congr fun A _ _ _ _ _ v => by
    simp only [Cand]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem entry (x y z : β) : DecW W β (fun A _ _ v => Entry (v x) (v y) (v z)) :=
  (DecW.rel pqEntry ![x, y, z]).congr fun A _ _ _ _ _ v => by
    simp only [Entry]; exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem allVal {ι : Type} [Fintype ι] [Finite β] (f : ι → β) :
    DecW W β (fun A _ _ v => AllVal (v ∘ f)) :=
  DecW.fintypeAll fun i => isVal (f i)

end Dec

/-! ### Ranks and values -/

/-- `p` is a position of rank `j`. -/
def RankIs (j : ℕ) (p : A) : Prop := IsPos p ∧ rkA p = j

theorem Dec.rankIs (j : ℕ) : ∀ {β : Type} [Finite β] (x : β),
    DecW WF β (fun A _ _ v => RankIs j (v x)) := by
  induction j with
  | zero =>
    intro β _ x
    refine ((Dec.isPos x).and' (DecW.all (κ := Unit)
      (Dec.lt (W := WF) (Sum.inr ()) (Sum.inl x)).not')).congr ?_
    intro A _ _ _ _ hW v
    let _ := Fintype.ofFinite A
    simp only [RankIs, rkA_eq, rk_eq_zero_iff, Sum.elim_inl, Sum.elim_inr]
    exact and_congr_right fun _ => ⟨fun h b => h fun _ => b, fun h b => h (b ())⟩
  | succ j ih =>
    intro β _ x
    -- ∃ b, Lt b p ∧ RankIs j b ∧ ∀ c, Lt c p → c = b ∨ Lt c b
    have hin : DecW WF ((β ⊕ Unit) ⊕ Unit) (fun A _ _ v =>
        Lt (v (Sum.inr ())) (v (Sum.inl (Sum.inl x))) →
          v (Sum.inr ()) = v (Sum.inl (Sum.inr ())) ∨
            Lt (v (Sum.inr ())) (v (Sum.inl (Sum.inr ())))) :=
      (Dec.lt _ _).imp' ((DecW.eq _ _).or' (Dec.lt _ _))
    have hb : DecW WF (β ⊕ Unit) (fun A _ _ v =>
        Lt (v (Sum.inr ())) (v (Sum.inl x)) ∧ RankIs j (v (Sum.inr ())) ∧
          ∀ c : Unit → A, (Lt (c ()) (v (Sum.inl x)) → c () = v (Sum.inr ()) ∨
            Lt (c ()) (v (Sum.inr ())))) :=
      (Dec.lt _ _).and' ((ih (Sum.inr ())).and' (DecW.all hin))
    refine ((Dec.isPos x).and' (DecW.ex hb)).congr ?_
    intro A _ _ _ _ hW v
    let _ := Fintype.ofFinite A
    simp only [RankIs, rkA_eq, Sum.elim_inl, Sum.elim_inr]
    refine and_congr_right fun _ => ?_
    rw [rk_eq_succ_iff hW]
    constructor
    · rintro ⟨b, h1, ⟨h2, h3⟩, h4⟩
      exact ⟨b (), h1, h3, fun c hc => h4 (fun _ => c) hc⟩
    · rintro ⟨b, h1, h3, h4⟩
      refine ⟨fun _ => b, h1, ⟨(hW.lt_pos _ _ h1).1, h3⟩, fun c hc => h4 (c ()) hc⟩

/-- `v` is a value element writing the number `c`. -/
def ValIs (c : ℕ) (v : A) : Prop := IsVal v ∧ vlA v = c

theorem Dec.valIs (c : ℕ) {β : Type} [Finite β] (x : β) :
    DecW WF β (fun A _ _ v => ValIs c (v x)) := by
  have h1 : DecW WF (β ⊕ Unit) (fun A _ _ v => Bit (v (Sum.inl x)) (v (Sum.inr ())) →
      ∃ j ∈ c.bitIndices, RankIs j (v (Sum.inr ()))) :=
    (Dec.bit _ _).imp' (DecW.listAny _ fun j _ => Dec.rankIs j _)
  have h2 : DecW WF β (fun A _ _ v => ∀ j ∈ c.bitIndices,
      ∃ p : Unit → A, RankIs j (p ()) ∧ Bit (v x) (p ())) :=
    DecW.listAll _ fun j _ => DecW.ex ((Dec.rankIs (β := β ⊕ Unit) j (Sum.inr ())).and'
      (Dec.bit (Sum.inl x) (Sum.inr ())))
  refine ((Dec.isVal x).and' ((DecW.all h1).and' h2)).congr ?_
  intro A _ _ _ _ hW v
  let _ := Fintype.ofFinite A
  simp only [ValIs, vlA_eq, vl_eq_iff hW, RankIs, rkA_eq, Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right fun _ => and_congr ⟨fun h p hb => ?_, fun h p hb => ?_⟩
    ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · obtain ⟨j, hj, -, hr⟩ := h (fun _ => p) hb
    rw [hr]; exact Nat.mem_bitIndices.mp hj
  · exact ⟨rk (p ()), Nat.mem_bitIndices.mpr (h _ hb), (hW.bit_sort _ _ hb).2, rfl⟩
  · obtain ⟨p, ⟨hp, hr⟩, hb⟩ := h j hj
    exact ⟨p (), hp, hr, hb⟩
  · obtain ⟨p, hp, hr, hb⟩ := h j hj
    exact ⟨fun _ => p, ⟨hp, hr⟩, hb⟩

/-! ### Lists -/

/-- The list described by `E` is the tuple of values `a`, with element-level ranks. -/
def ListCharA (E : A → A → Prop) {n : ℕ} (a : Fin n → A) : Prop :=
  (∀ j : Fin n, ∃ p, RankIs j p ∧ E p (a j)) ∧ ¬ ∃ p v, RankIs n p ∧ E p v

theorem listCharA_iff [Fintype A] {E : A → A → Prop} (hE : ListRel E) {n : ℕ} (a : Fin n → A) :
    ListCharA E a ↔ ListChar E a := by
  simp only [ListCharA, ListChar, RankIs, rkA_eq]
  refine and_congr ⟨fun h j => ?_, fun h j => ?_⟩ (not_congr ⟨?_, ?_⟩)
  · obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h j; exact ⟨p, h1, h2, h3⟩
  · obtain ⟨p, h1, h2, h3⟩ := h j; exact ⟨p, ⟨h1, h2⟩, h3⟩
  · rintro ⟨p, v, ⟨-, h2⟩, h3⟩; exact ⟨p, v, h2, h3⟩
  · rintro ⟨p, v, h2, h3⟩; exact ⟨p, v, ⟨(hE.sort _ _ h3).1, h2⟩, h3⟩

theorem Dec.entryChar {β : Type} [Finite β] (t : β) {n : ℕ} (a : Fin n → β) :
    DecW WF β (fun A _ _ v => ListCharA (Entry (v t)) (v ∘ a)) := by
  have h1 : DecW WF β (fun A _ _ v => ∀ j : Fin n, ∃ u : Unit → A,
      RankIs j (u ()) ∧ Entry (v t) (u ()) (v (a j))) :=
    DecW.fintypeAll fun j => DecW.ex (κ := Unit)
      ((Dec.rankIs j (Sum.inr ())).and' (Dec.entry (Sum.inl t) (Sum.inr ()) (Sum.inl (a j))))
  have h2 : DecW WF β (fun A _ _ v => ∃ u : Fin 2 → A,
      RankIs n (u 0) ∧ Entry (v t) (u 0) (u 1)) :=
    DecW.ex (κ := Fin 2) ((Dec.rankIs n (Sum.inr 0)).and'
      (Dec.entry (Sum.inl t) (Sum.inr 0) (Sum.inr 1)))
  refine (h1.and' h2.not').congr ?_
  intro A _ _ _ _ hW v
  simp only [ListCharA, Function.comp_apply]
  refine and_congr (forall_congr' fun j => ⟨fun ⟨p, h⟩ => ⟨p (), h⟩, fun ⟨p, h⟩ => ⟨fun _ => p, h⟩⟩)
    (not_congr ⟨fun ⟨u, h⟩ => ⟨u 0, u 1, h⟩, fun ⟨p, w, h⟩ => ⟨![p, w], by simpa using h⟩⟩)

theorem Dec.candChar {β : Type} [Finite β] {n : ℕ} (a : Fin n → β) :
    DecW WF β (fun A _ _ v => ListCharA Cand (v ∘ a)) := by
  have h1 : DecW WF β (fun A _ _ v => ∀ j : Fin n, ∃ u : Unit → A,
      RankIs j (u ()) ∧ Cand (u ()) (v (a j))) :=
    DecW.fintypeAll fun j => DecW.ex (κ := Unit)
      ((Dec.rankIs j (Sum.inr ())).and' (Dec.cand (Sum.inr ()) (Sum.inl (a j))))
  have h2 : DecW WF β (fun A _ _ v => ∃ u : Fin 2 → A, RankIs n (u 0) ∧ Cand (u 0) (u 1)) :=
    DecW.ex (κ := Fin 2) ((Dec.rankIs n (Sum.inr 0)).and' (Dec.cand (Sum.inr 0) (Sum.inr 1)))
  refine (h1.and' h2.not').congr ?_
  intro A _ _ _ _ hW v
  simp only [ListCharA, Function.comp_apply]
  refine and_congr (forall_congr' fun j => ⟨fun ⟨p, h⟩ => ⟨p (), h⟩, fun ⟨p, h⟩ => ⟨fun _ => p, h⟩⟩)
    (not_congr ⟨fun ⟨u, h⟩ => ⟨u 0, u 1, h⟩, fun ⟨p, w, h⟩ => ⟨![p, w], by simpa using h⟩⟩)

/-- `a` is a tuple of the relation of index `r`. -/
def RelTuple (r : ℕ) {n : ℕ} (a : Fin n → A) : Prop :=
  ∃ t p, InRel t p ∧ IsRel p ∧ RankIs r p ∧ ListCharA (Entry t) a

theorem Dec.relTuple (r : ℕ) {β : Type} [Finite β] {n : ℕ} (a : Fin n → β) :
    DecW WF β (fun A _ _ v => RelTuple r (v ∘ a)) := by
  refine (DecW.ex (κ := Fin 2) ((Dec.inRel (Sum.inr 0) (Sum.inr 1)).and' ((Dec.isRel (Sum.inr 1)).and'
    ((Dec.rankIs r (Sum.inr 1)).and' (Dec.entryChar (Sum.inr 0) (Sum.inl ∘ a)))))).congr ?_
  intro A _ _ _ _ hW v
  simp only [RelTuple, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨u, h⟩; exact ⟨u 0, u 1, h⟩
  · rintro ⟨t, p, h⟩; exact ⟨![t, p], by simpa [Function.comp_def] using h⟩

section Corr

variable [Fintype A] (hF : WfFacts A)
include hF

theorem mem_db_iff_relTuple (r : ℕ) {n : ℕ} (a : Fin n → A) (ha : AllVal a) :
    vals a ∈ (decA A).db.getD r ∅ ↔ RelTuple r a := by
  rw [decA_eq, mem_db_iff hF]
  have hv : vals a = List.ofFn (fun j => vl (a j)) := by simp [vals, vlA_eq]
  simp only [hv, RelTuple, RankIs, rkA_eq]
  refine exists_congr fun t => exists_congr fun p => ?_
  rw [readList_eq_iff hF (listRel_entry hF t) a ha, listCharA_iff (listRel_entry hF t)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, ⟨hF.rel_pos _ h2, h3⟩, h4⟩
  · rintro ⟨h1, h2, ⟨-, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem tuple_eq_iff {n : ℕ} (a : Fin n → A) (ha : AllVal a) :
    (decA A).tuple = vals a ↔ ListCharA Cand a := by
  rw [decA_eq, tuple_eq]
  have hv : vals a = List.ofFn (fun j => vl (a j)) := by simp [vals, vlA_eq]
  rw [hv, readList_eq_iff hF (listRel_cand hF) a ha, listCharA_iff (listRel_cand hF)]

theorem mem_adom_iff_el (c : ℕ) :
    c ∈ Problem.Database.adom (decA A).db ↔ ∃ t p v : A, Entry t p v ∧ ValIs c v := by
  rw [decA_eq, mem_adom_iff hF]
  simp only [ValIs, vlA_eq]
  refine exists_congr fun t => exists_congr fun p => exists_congr fun v => ?_
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hF.entry_sort _ _ _ h1).2.2, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

/-- Every list of the database is the list of values of a tuple of value elements. -/
theorem db_vals {r : ℕ} {l : List ℕ} (hl : l ∈ (decA A).db.getD r ∅) :
    ∃ a : Fin l.length → A, AllVal a ∧ l = vals a := by
  rw [decA_eq, mem_db_iff hF] at hl
  obtain ⟨t, p, -, -, -, hl⟩ := hl
  obtain ⟨a, ha, hl'⟩ := readList_vals hF (listRel_entry hF t) l hl
  exact ⟨a, ha, hl'.trans (by simp [vals, vlA_eq])⟩

end Corr

/-- The element-level conformance to a schema. -/
def ConfEl (S : List ℕ) (A : Type) [L0.Structure A] : Prop :=
  ((∀ r < S.length, ∃ p : A, IsRel p ∧ RankIs r p) ∧ ¬ ∃ p : A, IsRel p ∧ RankIs S.length p) ∧
    ∀ (r : Fin S.length) (t p : A), InRel t p → RankIs r p →
      (∀ j < S[r], ∃ q v, RankIs j q ∧ Entry t q v) ∧ ¬ ∃ q v, RankIs S[r] q ∧ Entry t q v

theorem conforms_iff_el [Fintype A] (hF : WfFacts A) (S : List ℕ) :
    Problem.Conforms S (decA A).db ↔ ConfEl S A := by
  rw [decA_eq, conforms_iff]
  simp only [ConfEl, RankIs, rkA_eq]
  have hrel : ∀ r, (∃ p : A, IsRel p ∧ IsPos p ∧ rk p = r) ↔ r < nrel A := fun r =>
    ⟨fun ⟨p, h1, _, h2⟩ => (rel_rank_iff hF r).mp ⟨p, h1, h2⟩,
      fun h => let ⟨p, h1, h2⟩ := (rel_rank_iff hF r).mpr h; ⟨p, h1, hF.rel_pos _ h1, h2⟩⟩
  simp only [hrel]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨⟨fun r hr => by omega, by omega⟩, fun r t p ht ⟨hp, hr⟩ => ?_⟩
    have := (length_readList hF (listRel_entry hF t) _).mp (h r r.2 t p ht hr)
    refine ⟨fun j hj => ?_, fun ⟨q, v, ⟨_, hq⟩, he⟩ => this.2 ⟨q, v, hq, he⟩⟩
    obtain ⟨q, v, h1, h2, h3⟩ := this.1 j hj
    exact ⟨q, v, ⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨?_, fun r hr t p ht hpr => ?_⟩
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact absurd (h1 _ h') (lt_irrefl _)
      · exact h2 h'
    · have hp : IsPos p := hF.rel_pos _ (hF.inRel_sort _ _ ht).2
      obtain ⟨k1, k2⟩ := h ⟨r, hr⟩ t p ht ⟨hp, hpr⟩
      rw [length_readList hF (listRel_entry hF t)]
      refine ⟨fun j hj => ?_, fun ⟨q, v, hq, he⟩ =>
        k2 ⟨q, v, ⟨(hF.entry_sort _ _ _ he).2.1, hq⟩, he⟩⟩
      obtain ⟨q, v, ⟨a1, a2⟩, a3⟩ := k1 j hj
      exact ⟨q, v, a1, a2, a3⟩

end PGQ
