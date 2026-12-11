import Mathlib

/-!
# Sorted lists along a linear order given as a relation

Facts about a duplicate-free list sorted along a reflexive, antisymmetric
relation: its first elements are characterized by minimality and immediate
succession, which is what first-order formulas can say.
-/

namespace GQLProof

variable {α : Type} (r : α → α → Prop) (K : α → Prop)

/-- `p 0, …, p (m-1)` are the `m` first elements satisfying `K` along `r`:
`p 0` is below every `K`-element, and `p (i+1)` is the immediate strict
successor of `p i` among the `K`-elements. -/
def FirstSem (m : ℕ) (p : Fin m → α) : Prop :=
  ∀ i : Fin m, K (p i) ∧ ((i : ℕ) = 0 → ∀ q, K q → r (p i) q) ∧
    ∀ j : Fin m, (j : ℕ) + 1 = i → (r (p j) (p i) ∧ p j ≠ p i) ∧
      ∀ q, K q → r (p j) q → p j ≠ q → r (p i) q

variable {r K}

section List

variable {ks : List α} (hrefl : ∀ a, r a a) (hanti : ∀ a b, r a b → r b a → a = b)
  (hnd : ks.Nodup) (hsort : ks.Pairwise r) (hmem : ∀ x, x ∈ ks ↔ K x)
include hrefl hanti hnd hsort hmem

omit hrefl hanti hmem in
theorem sorted_lt {i j : ℕ} (hij : i < j) (hj : j < ks.length) :
    r ks[i] ks[j] ∧ ks[i] ≠ ks[j] := by
  refine ⟨List.pairwise_iff_getElem.mp hsort i j (by omega) hj hij, fun h => ?_⟩
  have := (List.Nodup.getElem_inj_iff hnd).mp h
  omega

omit hanti hmem in
theorem sorted_le {i j : ℕ} (hij : i ≤ j) (hj : j < ks.length) : r ks[i] ks[j] := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact hrefl _
  · exact (sorted_lt hnd hsort h hj).1

omit hrefl hmem in
theorem sorted_idx_lt {i j : ℕ} (hi : i < ks.length) (hj : j < ks.length)
    (h : r ks[j] ks[i]) (hne : ks[i] ≠ ks[j]) : j < i := by
  by_contra hc
  rcases Nat.eq_or_lt_of_le (not_lt.mp hc) with h' | h'
  · subst h'; exact hne rfl
  · exact hne (hanti _ _ (sorted_lt hnd hsort h' hj).1 h)

theorem firstSem_iff (m : ℕ) (p : Fin m → α) :
    FirstSem r K m p ↔ ∀ i : Fin m, ks[(i : ℕ)]? = some (p i) := by
  have memIdx : ∀ x, K x → ∃ j, ∃ hj : j < ks.length, ks[j] = x := by
    intro x hx
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem ((hmem x).mpr hx)
    exact ⟨j, hj, h⟩
  constructor
  · intro hF
    have key : ∀ n (hn : n < m), ∃ hl : n < ks.length, ks[n] = p ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        obtain ⟨hK, h0, -⟩ := hF ⟨0, hn⟩
        obtain ⟨j, hj, hjx⟩ := memIdx _ hK
        have hl : 0 < ks.length := by omega
        refine ⟨hl, ?_⟩
        have h1 := h0 rfl ks[0] ((hmem _).mp (List.getElem_mem hl))
        have h2 : r ks[0] ks[j] := sorted_le hrefl hnd hsort (Nat.zero_le j) hj
        rw [hjx] at h2
        exact hanti _ _ h2 h1
      | succ n ih =>
        intro hn
        obtain ⟨hl', hn'⟩ := ih (by omega)
        obtain ⟨hK, -, hsucc⟩ := hF ⟨n + 1, hn⟩
        obtain ⟨⟨hr, hne⟩, hmin⟩ := hsucc ⟨n, by omega⟩ rfl
        obtain ⟨j, hj, hjx⟩ := memIdx _ hK
        have hnj : n < j := by
          refine sorted_idx_lt hanti hnd hsort hj hl' ?_ ?_
          · rw [hn', hjx]; exact hr
          · rw [hn', hjx]; exact hne.symm
        have hl : n + 1 < ks.length := by omega
        refine ⟨hl, ?_⟩
        have hlt := sorted_lt hnd hsort (Nat.lt_succ_self n) hl
        rw [hn'] at hlt
        have h1 := hmin ks[n + 1] ((hmem _).mp (List.getElem_mem hl)) hlt.1 hlt.2
        have h2 : r ks[n + 1] ks[j] := sorted_le hrefl hnd hsort (by omega) hj
        rw [hjx] at h2
        exact hanti _ _ h2 h1
    intro i
    obtain ⟨hl, h⟩ := key i i.2
    rw [List.getElem?_eq_getElem hl, h]
  · intro hidx i
    have get : ∀ i : Fin m, ∃ hl : (i : ℕ) < ks.length, ks[(i : ℕ)] = p i := by
      intro i
      have := hidx i
      rw [List.getElem?_eq_some_iff] at this
      exact ⟨this.1, this.2⟩
    obtain ⟨hl, hi⟩ := get i
    refine ⟨(hmem _).mp (hi ▸ List.getElem_mem hl), fun h0 q hq => ?_, fun j hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := memIdx q hq
      rw [← hi]
      exact sorted_le hrefl hnd hsort (by omega) hj
    · obtain ⟨hlj, hjv⟩ := get j
      have hlt := sorted_lt hnd hsort (i := j) (j := i) (by omega) hl
      rw [hjv, hi] at hlt
      refine ⟨hlt, fun q hq hrq hne => ?_⟩
      obtain ⟨j', hj', rfl⟩ := memIdx q hq
      have : (j : ℕ) < j' := by
        refine sorted_idx_lt hanti hnd hsort hj' hlj ?_ ?_
        · rw [hjv]; exact hrq
        · rw [hjv]; exact hne.symm
      rw [← hi]
      exact sorted_le hrefl hnd hsort (by omega) hj'

theorem eq_ofFn_iff (m : ℕ) (p : Fin m → α) :
    ks = List.ofFn p ↔ FirstSem r K m p ∧ ∀ q, K q → ∃ i, q = p i := by
  rw [firstSem_iff hrefl hanti hnd hsort hmem]
  constructor
  · rintro rfl
    refine ⟨fun i => by simp, fun q hq => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((hmem q).mpr hq)
    exact ⟨i, rfl⟩
  · rintro ⟨hidx, hall⟩
    have hle : m ≤ ks.length := by
      rcases m with _ | m
      · exact Nat.zero_le _
      · have := hidx ⟨m, by omega⟩
        rw [List.getElem?_eq_some_iff] at this
        exact this.1
    have hge : ks.length ≤ m := by
      by_contra hc
      have hl : m < ks.length := by omega
      obtain ⟨i, hi⟩ := hall ks[m] ((hmem _).mp (List.getElem_mem hl))
      have := hidx i
      rw [List.getElem?_eq_some_iff] at this
      obtain ⟨hl', h'⟩ := this
      rw [← h'] at hi
      have := (List.Nodup.getElem_inj_iff hnd).mp hi
      omega
    refine List.ext_getElem (by simp; omega) fun n h1 h2 => ?_
    have := hidx ⟨n, by omega⟩
    rw [List.getElem?_eq_some_iff] at this
    simp [this.2]

end List

end GQLProof
