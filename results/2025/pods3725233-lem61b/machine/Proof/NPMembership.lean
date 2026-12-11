import Proof.Verifier
import Proof.Basic

namespace RawCheck
open Spec

theorem subBits_iff (x y : List Bool) : subBits x y = true ↔
    ∀ i (h1 : i < x.length) (h2 : i < y.length), x[i] = true → y[i] = true := by
  unfold subBits
  rw [List.all_eq_true]
  constructor
  · intro h i h1 h2 hx
    have hm : (List.zipWith (fun a b => !a || b) x y)[i]'(by simp; omega) ∈
        List.zipWith (fun a b => !a || b) x y := List.getElem_mem _
    have := h _ hm
    simp only [List.getElem_zipWith, hx, Bool.not_true, Bool.false_or] at this
    exact this
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    simp only [List.length_zipWith, Nat.lt_min] at hi
    simp only [List.getElem_zipWith]
    cases hx : x[i]
    · simp
    · simp [h i hi.1 hi.2 hx]

theorem getElem_charVec {n : ℕ} (X : Finset (Fin n)) (j : ℕ) (h : j < (charVec X).length) :
    (charVec X)[j] = decide (⟨j, by simpa [length_charVec] using h⟩ ∈ X) := by
  simp [charVec]

theorem subBits_charVec {n : ℕ} (X Y : Finset (Fin n)) :
    subBits (charVec X) (charVec Y) = true ↔ X ⊆ Y := by
  rw [subBits_iff]
  constructor
  · intro h j hj
    have := h j.1 (by simp [length_charVec]) (by simp [length_charVec])
    simp only [getElem_charVec, decide_eq_true_eq] at this
    exact this hj
  · intro h i h1 h2
    simp only [getElem_charVec, decide_eq_true_eq]
    exact fun hx => h hx

end RawCheck

namespace RawCheck
open Spec Problem

theorem entryOK_rawEntry {n : ℕ} (e : Entry n) : entryOK (rawEntry e) = true ↔
    e.constraint.X ⊆ e.constraint.Y ∧ 1 ≤ e.constraint.bound ∧ 1 ≤ e.den := by
  unfold entryOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact and_congr (subBits_charVec _ _) Iff.rfl

theorem key_rawEntry {n : ℕ} (e : Entry n) : key (rawEntry e) =
    (fun c : DegreeConstraint n => (charVec c.X, charVec c.Y, c.bound)) e.constraint := rfl

theorem key_inj {n : ℕ} :
    Function.Injective (fun c : DegreeConstraint n => (charVec c.X, charVec c.Y, c.bound)) := by
  rintro ⟨X, Y, b⟩ ⟨X', Y', b'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hX, hY, rfl⟩ := h
  rw [charVec_injective hX, charVec_injective hY]

theorem wf_iff (I : Instance) : wf (rawInstance I) = true ↔ WellFormed I := by
  simp only [wf, rawInstance, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, entryOK_rawEntry,
    decide_eq_true_eq, WellFormed, List.map_map]
  have : key ∘ rawEntry = (fun c : DegreeConstraint I.n => (charVec c.X, charVec c.Y, c.bound))
      ∘ Entry.constraint := rfl
  rw [this, ← List.map_map, List.nodup_map_iff key_inj]
  rfl

theorem hits_rawEntry {n : ℕ} (V : Finset (Fin n)) (e : Entry n) :
    hits (charVec V) (rawEntry e) = true ↔ e.hits V := by
  simp only [hits, rawEntry, Bool.and_eq_true, subBits_charVec, Bool.not_eq_true',
    Entry.hits, ← Bool.not_eq_true]

theorem vec_eq (I : Instance) (w : List Bool) :
    vec (rawInstance I, w) =
      charVec (Finset.univ.filter fun j : Fin I.n => w.getD j false = true) := by
  apply List.ext_getElem
  · simp [vec, rawInstance, length_charVec]
  · intro j h1 h2
    rw [getElem_charVec]
    simp only [vec, rawInstance, List.getElem_take, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getElem_append]
    split_ifs with h
    · simp [h]
    · simp [h]

theorem any_charVec {n : ℕ} (V : Finset (Fin n)) :
    (charVec V).any (fun b => !b) = true ↔ V ≠ Finset.univ := by
  simp only [List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ne_eq,
    Finset.eq_univ_iff_forall, not_forall]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.1 hb
    rw [getElem_charVec] at h
    exact ⟨_, by simpa using h⟩
  · rintro ⟨j, hj⟩
    refine ⟨_, List.getElem_mem (l := charVec V) (n := j.1) (by simp [length_charVec]), ?_⟩
    rw [getElem_charVec]; simpa using hj

end RawCheck

namespace RawCheck
open Spec Problem

theorem cast_sum_filter {n : ℕ} (V : Finset (Fin n)) (l : List (Entry n)) (Q : ℕ)
    (hQ : ∀ e ∈ l, e.den ∣ Q) (hd : ∀ e ∈ l, 1 ≤ e.den) :
    ((((l.filter fun e => decide (e.hits V)).map fun e => e.num * (Q / e.den)).sum : ℕ) : ℝ) =
      (Q : ℝ) * (l.map fun e => if e.hits V then e.val else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun e he => hQ e (List.mem_cons_of_mem _ he))
      (fun e he => hd e (List.mem_cons_of_mem _ he))
    by_cases h : a.hits V
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, List.sum_cons,
        Nat.cast_add, ih', mul_add, Nat.cast_mul]
      congr 1
      have ha := hd a List.mem_cons_self
      rw [Nat.cast_div (hQ a List.mem_cons_self) (by exact_mod_cast (by omega : a.den ≠ 0)),
        Entry.val]
      field_simp
    · simp [List.filter_cons, h, ih']

theorem sumV_lt_iff (I : Instance) (w : List Bool) (hd : ∀ e ∈ I.entries, 1 ≤ e.den) :
    sumV (rawInstance I, w) < bigQ (rawInstance I) ↔
      Lsum I (Finset.univ.filter fun j : Fin I.n => w.getD j false = true) < 1 := by
  set V := Finset.univ.filter fun j : Fin I.n => w.getD j false = true
  set Q := (I.entries.map fun e => e.den).prod with hQdef
  have hQ : bigQ (rawInstance I) = Q := by
    simp [bigQ, rawInstance, rawEntry, Q, List.map_map, Function.comp_def]
  have hfilt : (I.entries.map rawEntry).filter (hits (charVec V)) =
      (I.entries.filter fun e => decide (e.hits V)).map rawEntry := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro e _
    simp only [Function.comp_apply]
    by_cases h : e.hits V
    · rw [(hits_rawEntry V e).2 h]; simp [h]
    · have : hits (charVec V) (rawEntry e) = false := by
        cases h' : hits (charVec V) (rawEntry e)
        · rfl
        · exact absurd ((hits_rawEntry V e).1 h') h
      rw [this]; simp [h]
  have hsum : sumV (rawInstance I, w) =
      ((I.entries.filter fun e => decide (e.hits V)).map fun e => e.num * (Q / e.den)).sum := by
    unfold sumV
    rw [vec_eq, hQ]
    simp only [rawInstance]
    rw [hfilt, List.map_map]
    rfl
  have hQpos : 0 < Q := by
    rw [hQdef]
    apply List.prod_pos
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hd e he
  rw [hsum, hQ, ← Nat.cast_lt (α := ℝ), cast_sum_filter V I.entries Q
    (fun e he => List.dvd_prod (List.mem_map_of_mem he)) hd]
  rw [Lsum]
  constructor
  · intro h; by_contra h'; push Not at h'
    have : (Q : ℝ) * 1 ≤ Q * (I.entries.map fun e => if e.hits V then e.val else 0).sum :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    linarith
  · intro h
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQpos
    nlinarith

end RawCheck

namespace RawCheck
open Spec Problem Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem rawInstance_poly : ComputableInPolyTime rawInstance Spec.enc encR :=
  of_eq fun _ => rfl

theorem check_true_iff (I : Instance) (w : List Bool) :
    check (rawInstance I, w) = true ↔ WellFormed I ∧
      (Finset.univ.filter fun j : Fin I.n => w.getD j false = true) ≠ Finset.univ ∧
      Lsum I (Finset.univ.filter fun j : Fin I.n => w.getD j false = true) < 1 := by
  unfold check
  simp only [Bool.and_eq_true, decide_eq_true_eq, wf_iff]
  rw [vec_eq, any_charVec]
  constructor
  · rintro ⟨⟨hw, hV⟩, hs⟩
    exact ⟨hw, hV, (sumV_lt_iff I w (fun e he => (hw.1 e he).2.2)).1 hs⟩
  · rintro ⟨hw, hV, hs⟩
    exact ⟨⟨hw, hV⟩, (sumV_lt_iff I w (fun e he => (hw.1 e he).2.2)).2 hs⟩

theorem filter_charVec_append {n : ℕ} (V : Finset (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun j : Fin n => (charVec V ++ List.replicate k false).getD j false = true)
      = V := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hj : (j : ℕ) < (charVec V).length := by simp [length_charVec]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj, getElem_charVec]
  simp

theorem yes_mem_NP : {I | IsYes I} ∈ NP Spec.enc := by
  refine mem_NP.mpr ⟨Polynomial.X, fun x => check (rawInstance x.1, x.2),
    check_poly.comp ((rawInstance_poly.comp (fst _ _)).prod (snd _ _)), ?_⟩
  refine IsVerifier.of_padding (fun I w _ h => ?_) (fun I hI => ?_)
  · obtain ⟨hw, hV, hs⟩ := (check_true_iff I w).1 h
    exact ⟨hw, (not_mem_Delta_iff I).2 ⟨_, hV, hs⟩⟩
  · obtain ⟨hw, hn⟩ := hI
    obtain ⟨V, hV, hs⟩ := (not_mem_Delta_iff I).1 hn
    refine ⟨charVec V, ?_, fun k => ?_⟩
    · rw [length_charVec, Polynomial.eval_X, Spec.length_enc]
      omega
    · refine (check_true_iff I _).2 ?_
      rw [filter_charVec_append]
      exact ⟨hw, hV, hs⟩

end RawCheck
