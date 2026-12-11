import Proof.Auto

/-!
# Reading blocks

When the order `WTLe` of the instance is linear, its elements form a sorted list
`es`; a *block* is a word of `|es|` block letters, one per element, in that order. A
*scanner* reads a block letter by letter, its position following `es`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

/-- `es` lists the elements of `A`, increasing in the order of the instance. -/
structure IsEs (es : List A) : Prop where
  nodup : es.Nodup
  mem : ∀ a, a ∈ es
  sorted : es.Pairwise (WLt (A := A))

theorem exists_es [Finite A] (h : IsLinOrd (WTLe (A := A))) : ∃ es : List A, IsEs es := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  haveI : IsTrans A WTLe := ⟨h.2.1⟩
  haveI : Std.Antisymm (WTLe (A := A)) := ⟨h.2.2.1⟩
  haveI : Std.Total (WTLe (A := A)) := ⟨h.2.2.2⟩
  refine ⟨Finset.univ.sort WTLe, ⟨Finset.sort_nodup _ _,
    fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a), ?_⟩⟩
  have hp := Finset.pairwise_sort (Finset.univ : Finset A) WTLe
  have hn : ((Finset.univ : Finset A).sort WTLe).Pairwise (· ≠ ·) := Finset.sort_nodup _ _
  refine (hp.and hn).imp ?_
  rintro a b ⟨hab, hne⟩
  exact ⟨hab, fun hba => hne (h.2.2.1 a b hab hba)⟩

section Es

variable {es : List A} (hl : IsLinOrd (WTLe (A := A))) (hes : IsEs es)
include hl hes

omit hl in
theorem es_lt {i j : ℕ} (hi : i < es.length) (hj : j < es.length) (h : i < j) :
    WLt es[i] es[j] := List.pairwise_iff_getElem.mp hes.sorted i j hi hj h

theorem es_le_iff {i j : ℕ} (hi : i < es.length) (hj : j < es.length) :
    WTLe es[i] es[j] ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hc
    exact (es_lt hes hj hi (by omega)).2 h
  · intro h
    rcases Nat.lt_or_ge i j with h' | h'
    · exact (es_lt hes hi hj h').1
    · have : i = j := by omega
      subst this; exact hl.1 _

theorem es_wlt_iff {i j : ℕ} (hi : i < es.length) (hj : j < es.length) :
    WLt es[i] es[j] ↔ i < j := by
  unfold WLt
  rw [es_le_iff hl hes hi hj, es_le_iff hl hes hj hi]
  omega

omit hl in
theorem es_idx (a : A) : ∃ i, ∃ h : i < es.length, es[i] = a :=
  List.getElem_of_mem (hes.mem a)

omit hl in
theorem es_inj {i j : ℕ} (hi : i < es.length) (hj : j < es.length) (h : es[i] = es[j]) :
    i = j := (List.Nodup.getElem_inj_iff hes.nodup).mp h

theorem es_pos : 0 < es.length ∨ ¬Nonempty A := by
  rcases es with _ | ⟨a, l⟩
  · right; rintro ⟨a⟩; exact absurd (hes.mem a) (by simp)
  · left; simp

theorem es_succW {i : ℕ} (h : i + 1 < es.length) : SuccW es[i] es[i + 1] := by
  refine ⟨(es_wlt_iff hl hes (by omega) h).mpr (by omega), fun z ⟨h1, h2⟩ => ?_⟩
  obtain ⟨k, hk, rfl⟩ := es_idx hes z
  rw [es_wlt_iff hl hes (by omega) hk] at h1
  rw [es_wlt_iff hl hes hk h] at h2
  omega

theorem es_succW_inv {i : ℕ} {b : A} (hi : i < es.length) (h : SuccW es[i] b) :
    ∃ h' : i + 1 < es.length, b = es[i + 1] := by
  obtain ⟨k, hk, rfl⟩ := es_idx hes b
  have h1 := (es_wlt_iff hl hes hi hk).mp h.1
  have hk' : k = i + 1 := by
    by_contra hc
    exact h.2 es[i + 1] ⟨(es_wlt_iff hl hes hi (by omega)).mpr (by omega),
      (es_wlt_iff hl hes (by omega) hk).mpr (by omega)⟩
  subst hk'
  exact ⟨hk, rfl⟩

theorem es_max_iff {i : ℕ} (hi : i < es.length) :
    (∀ z, WTLe z es[i]) ↔ i + 1 = es.length := by
  constructor
  · intro h
    by_contra hc
    have := (es_le_iff hl hes (by omega) hi).mp (h es[i + 1])
    omega
  · intro h z
    obtain ⟨k, hk, rfl⟩ := es_idx hes z
    exact (es_le_iff hl hes hk hi).mpr (by omega)

theorem es_min_iff {i : ℕ} (hi : i < es.length) : (∀ z, WTLe es[i] z) ↔ i = 0 := by
  constructor
  · intro h
    have := (es_le_iff hl hes hi (by omega)).mp (h es[0])
    omega
  · intro h z
    obtain ⟨k, hk, rfl⟩ := es_idx hes z
    exact (es_le_iff hl hes hi hk).mpr (by omega)

end Es

/-! ### Blocks -/

/-- The word of a block: the letters of `β`, in the order of `l`. -/
def blkw (l : List A) (β : A → Bool × Bool) : List Lt := l.map fun a => Lt.bl (β a).1 (β a).2

@[simp] theorem blkw_length (l : List A) (β : A → Bool × Bool) : (blkw l β).length = l.length := by
  simp [blkw]

theorem blkw_congr {l : List A} {β β' : A → Bool × Bool} (h : ∀ a ∈ l, β a = β' a) :
    blkw l β = blkw l β' := by
  unfold blkw
  exact List.map_congr_left fun a ha => by rw [h a ha]

theorem blkw_all_bl (l : List A) (β : A → Bool × Bool) : ∀ x ∈ blkw l β, x.isBl := by
  simp [blkw]

/-! ### Scanners -/

section Scanner

variable {σ D : Type} (M : NFA Lt σ) (S : A → D → σ) (Out : D → σ)
  (U : A → Bool → Bool → D → D) (acc : σ → Prop)

/-- The flags after reading a block. -/
def foldU (l : List A) (β : A → Bool × Bool) (d : D) : D :=
  l.foldl (fun d e => U e (β e).1 (β e).2 d) d

@[simp] theorem foldU_nil (β : A → Bool × Bool) (d : D) : foldU U [] β d = d := rfl

@[simp] theorem foldU_cons (e : A) (l : List A) (β : A → Bool × Bool) (d : D) :
    foldU U (e :: l) β d = foldU U l β (U e (β e).1 (β e).2 d) := rfl

theorem foldU_congr {l : List A} {β β' : A → Bool × Bool} (h : ∀ a ∈ l, β a = β' a) (d : D) :
    foldU U l β d = foldU U l β' d := by
  induction l generalizing d with
  | nil => rfl
  | cons e l ih =>
    simp only [foldU_cons]
    rw [h e (List.mem_cons_self ..)]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

/-- The hypotheses on a scanner: from position `e`, a block letter moves to the
next position, or to `Out` at the last position, or (early) to the sink `acc`;
another letter can only go to `acc`. -/
structure IsScanner : Prop where
  fwd_succ : ∀ e e' d b m, SuccW e e' → (¬∀ z, WTLe z e) → S e' (U e b m d) ∈ M.step (S e d) (.bl b m)
  fwd_max : ∀ e d b m, (∀ z, WTLe z e) → Out (U e b m d) ∈ M.step (S e d) (.bl b m)
  inv_bl : ∀ e d b m t, t ∈ M.step (S e d) (.bl b m) →
    (∃ e', SuccW e e' ∧ (¬∀ z, WTLe z e) ∧ t = S e' (U e b m d)) ∨
      ((∀ z, WTLe z e) ∧ t = Out (U e b m d)) ∨ acc t
  inv_other : ∀ e d y t, ¬y.isBl → t ∈ M.step (S e d) y → acc t
  sink : ∀ t, acc t → Sink (M := M) t
  not_acc : ∀ e d, ¬acc (S e d)

variable {M S Out U acc}
variable {es : List A} (hl : IsLinOrd (WTLe (A := A))) (hes : IsEs es)

include hl hes in
theorem scan_fwd (hS : IsScanner M S Out U acc) (β : A → Bool × Bool) :
    ∀ (r : ℕ) (hr : r < es.length) (d : D) (w : List Lt) (t : σ),
      Reach M (Out (foldU U (es.drop r) β d)) w t →
        Reach M (S es[r] d) (blkw (es.drop r) β ++ w) t := by
  intro r
  induction h : es.length - r generalizing r with
  | zero => intro hr; omega
  | succ k ih =>
    intro hr d w t hw
    rw [List.drop_eq_getElem_cons hr] at hw ⊢
    simp only [blkw, List.map_cons, List.cons_append] at hw ⊢
    rw [foldU_cons] at hw
    by_cases hlast : r + 1 = es.length
    · have hmax : ∀ z, WTLe z es[r] := (es_max_iff hl hes hr).mpr hlast
      rw [List.drop_eq_nil_of_le (by omega)] at hw ⊢
      simp only [List.map_nil, List.nil_append, foldU_nil] at hw ⊢
      exact reach_step (hS.fwd_max _ _ _ _ hmax) hw
    · have hr' : r + 1 < es.length := by omega
      have hnmax : ¬∀ z, WTLe z es[r] := fun hc => hlast ((es_max_iff hl hes hr).mp hc)
      refine reach_step (hS.fwd_succ _ _ _ _ _ (es_succW hl hes hr') hnmax) ?_
      exact ih (r + 1) (by omega) hr' _ w t hw

include hl hes in
/-- **Reading part of a block.** -/
theorem scan_fwd_part (hS : IsScanner M S Out U acc) (β : A → Bool × Bool) (d : D) :
    ∀ (k : ℕ) (hk : k < es.length),
      Reach M (S (es[0]'(by omega)) d) (blkw (es.take k) β) (S es[k] (foldU U (es.take k) β d)) := by
  intro k
  induction k with
  | zero => intro hk; simp [blkw]
  | succ k ih =>
    intro hk
    have hk' : k < es.length := by omega
    have e1 : es.take (k + 1) = es.take k ++ [es[k] ] := List.take_succ_eq_append_getElem hk'
    rw [e1]
    simp only [blkw, List.map_append, List.map_cons, List.map_nil]
    rw [← blkw]
    refine reach_trans (ih hk') ?_
    have hf : foldU U (es.take k ++ [es[k] ]) β d = U es[k] (β es[k]).1 (β es[k]).2
        (foldU U (es.take k) β d) := by
      simp only [foldU, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hf]
    refine reach_single.mpr ?_
    exact hS.fwd_succ _ _ _ _ _ (es_succW hl hes hk) (fun hc => by
      have := (es_max_iff hl hes hk').mp hc; omega)

include hl hes in
/-- **Reading a block, backwards**: a run from position `r` that ends outside the
scanner (and not in the sink) has read the rest of a block. -/
theorem scan_inv (hS : IsScanner M S Out U acc) :
    ∀ (r : ℕ) (hr : r < es.length) (d : D) (w : List Lt) (t : σ),
      Reach M (S es[r] d) w t → ¬acc t → (∀ e d', t ≠ S e d') →
        ∃ β w', w = blkw (es.drop r) β ++ w' ∧ Reach M (Out (foldU U (es.drop r) β d)) w' t := by
  classical
  intro r
  induction h : es.length - r generalizing r with
  | zero => intro hr; omega
  | succ k ih =>
    intro hr d w t hw hacc hS'
    rcases w with _ | ⟨y, w⟩
    · rw [reach_nil] at hw; exact absurd hw.symm (hS' _ _)
    rw [reach_cons] at hw
    obtain ⟨s', hs', hw⟩ := hw
    by_cases hy : y.isBl
    · obtain ⟨b, m, rfl⟩ : ∃ b m, y = .bl b m := by
        cases y <;> simp_all [Lt.isBl]
      rcases hS.inv_bl _ _ _ _ _ hs' with ⟨e', he', hnmax, rfl⟩ | ⟨hmax, rfl⟩ | hs'acc
      · obtain ⟨hr', rfl⟩ := es_succW_inv hl hes hr he'
        obtain ⟨β, w', rfl, hw'⟩ := ih (r + 1) (by omega) hr' _ w t hw hacc hS'
        have hnot : es[r] ∉ es.drop (r + 1) := by
          have hnd : (es.drop r).Nodup := hes.nodup.sublist (List.drop_sublist _ _)
          rw [List.drop_eq_getElem_cons hr] at hnd
          exact (List.nodup_cons.mp hnd).1
        let β' := Function.update β es[r] (b, m)
        have hagree : ∀ a ∈ es.drop (r + 1), β' a = β a := by
          intro a ha
          have : a ≠ es[r] := fun hc => hnot (hc ▸ ha)
          simp [β', Function.update, this]
        refine ⟨β', w', ?_, ?_⟩
        · rw [List.drop_eq_getElem_cons hr]
          simp only [blkw, List.map_cons, List.cons_append]
          simp only [β', Function.update_self]
          congr 1
          rw [← blkw, ← blkw, blkw_congr hagree]
        · rw [List.drop_eq_getElem_cons hr, foldU_cons]
          simp only [β', Function.update_self]
          rw [foldU_congr U hagree]
          exact hw'
      · have hlast := (es_max_iff hl hes hr).mp hmax
        refine ⟨fun _ => (b, m), w, ?_, ?_⟩
        · rw [List.drop_eq_getElem_cons hr, List.drop_eq_nil_of_le (by omega)]
          rfl
        · rw [List.drop_eq_getElem_cons hr, List.drop_eq_nil_of_le (by omega)]
          exact hw
      · obtain ⟨-, rfl⟩ := (reach_sink (hS.sink _ hs'acc)).mp hw
        exact absurd hs'acc hacc
    · have hs'acc := hS.inv_other _ _ _ _ hy hs'
      obtain ⟨-, rfl⟩ := (reach_sink (hS.sink _ hs'acc)).mp hw
      exact absurd hs'acc hacc

include hl hes in
/-- **Reading a block into the sink**: either the whole block is read and the run
goes on from `Out`, or the sink is entered on some letter in the middle. -/
theorem scan_inv_acc (hS : IsScanner M S Out U acc) :
    ∀ (r : ℕ) (hr : r < es.length) (d : D) (w : List Lt) (t : σ),
      Reach M (S es[r] d) w t → acc t →
        (∃ β w', w = blkw (es.drop r) β ++ w' ∧ Reach M (Out (foldU U (es.drop r) β d)) w' t) ∨
        (∃ k, ∃ hk : r + k < es.length, ∃ β y, w = blkw ((es.drop r).take k) β ++ [y] ∧
          t ∈ M.step (S es[r + k] (foldU U ((es.drop r).take k) β d)) y) := by
  classical
  intro r
  induction h : es.length - r generalizing r with
  | zero => intro hr; omega
  | succ k ih =>
    intro hr d w t hw ht
    rcases w with _ | ⟨y, w⟩
    · rw [reach_nil] at hw
      subst hw
      exact absurd ht (hS.not_acc _ _)
    rw [reach_cons] at hw
    obtain ⟨s', hs', hw⟩ := hw
    by_cases hy : y.isBl
    · obtain ⟨b, m, rfl⟩ : ∃ b m, y = .bl b m := by
        cases y <;> simp_all [Lt.isBl]
      rcases hS.inv_bl _ _ _ _ _ hs' with ⟨e', he', hnmax, rfl⟩ | ⟨hmax, rfl⟩ | hs'acc
      · obtain ⟨hr', rfl⟩ := es_succW_inv hl hes hr he'
        have hnot : es[r] ∉ es.drop (r + 1) := by
          have hnd : (es.drop r).Nodup := hes.nodup.sublist (List.drop_sublist _ _)
          rw [List.drop_eq_getElem_cons hr] at hnd
          exact (List.nodup_cons.mp hnd).1
        rcases ih (r + 1) (by omega) hr' _ w t hw ht with
          ⟨β, w', rfl, hw'⟩ | ⟨j, hj, β, y, rfl, hy'⟩
        · let β' := Function.update β es[r] (b, m)
          have hagree : ∀ a ∈ es.drop (r + 1), β' a = β a := by
            intro a ha
            have : a ≠ es[r] := fun hc => hnot (hc ▸ ha)
            simp [β', Function.update, this]
          refine Or.inl ⟨β', w', ?_, ?_⟩
          · rw [List.drop_eq_getElem_cons hr]
            simp only [blkw, List.map_cons, List.cons_append]
            simp only [β', Function.update_self]
            congr 1
            rw [← blkw, ← blkw, blkw_congr hagree]
          · rw [List.drop_eq_getElem_cons hr, foldU_cons]
            simp only [β', Function.update_self]
            rw [foldU_congr U hagree]
            exact hw'
        · let β' := Function.update β es[r] (b, m)
          have hagree : ∀ a ∈ (es.drop (r + 1)).take j, β' a = β a := by
            intro a ha
            have : a ≠ es[r] := fun hc => hnot (hc ▸ List.mem_of_mem_take ha)
            simp [β', Function.update, this]
          refine Or.inr ⟨j + 1, by omega, β', y, ?_, ?_⟩
          · rw [List.drop_eq_getElem_cons hr, List.take_succ_cons]
            simp only [blkw, List.map_cons, List.cons_append]
            simp only [β', Function.update_self]
            congr 1
            rw [← blkw, ← blkw, blkw_congr hagree]
          · rw [List.drop_eq_getElem_cons hr, List.take_succ_cons, foldU_cons]
            simp only [β', Function.update_self]
            rw [foldU_congr U hagree]
            have e1 : r + (j + 1) = r + 1 + j := by omega
            simp only [e1]
            exact hy'
      · have hlast := (es_max_iff hl hes hr).mp hmax
        refine Or.inl ⟨fun _ => (b, m), w, ?_, ?_⟩
        · rw [List.drop_eq_getElem_cons hr, List.drop_eq_nil_of_le (by omega)]
          rfl
        · rw [List.drop_eq_getElem_cons hr, List.drop_eq_nil_of_le (by omega)]
          exact hw
      · obtain ⟨rfl, rfl⟩ := (reach_sink (hS.sink _ hs'acc)).mp hw
        exact Or.inr ⟨0, by omega, fun _ => (b, m), .bl b m, by simp [blkw], by simpa using hs'⟩
    · have hs'acc := hS.inv_other _ _ _ _ hy hs'
      obtain ⟨rfl, rfl⟩ := (reach_sink (hS.sink _ hs'acc)).mp hw
      exact Or.inr ⟨0, by omega, fun _ => (false, false), y, by simp [blkw], by simpa using hs'⟩

end Scanner

end Proof
