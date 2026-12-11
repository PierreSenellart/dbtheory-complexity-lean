import Proof.Hom

/-!
# The direct product of examples as a CQ
-/

namespace Proof

open Problem

theorem secN_mem {α : Type} (n : ℕ) : ∀ (L : List (List α)), L.length ≤ n → ∀ c : List α,
    c ∈ secN n L ↔ List.Forall₂ (· ∈ ·) c L := by
  induction n with
  | zero =>
    intro L hL c
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)]
    simp [secN]
  | succ n ih =>
    intro L hL c
    cases L with
    | nil => simp [secN]
    | cons l L =>
      simp only [secN, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        List.tail_cons, List.mem_flatMap, List.mem_map, List.forall₂_cons_right_iff]
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hL
      constructor
      · rintro ⟨a, ha, c', hc', rfl⟩
        exact ⟨a, c', ha, (ih L hL c').1 hc', rfl⟩
      · rintro ⟨a, c', ha, hc', rfl⟩
        exact ⟨a, ha, c', (ih L hL c').2 hc', rfl⟩

/-- Tuples as variables. -/
def ι (t : List ℕ) : ℕ := Encodable.encode t

/-- Projection of an encoded tuple. -/
def proj (i : ℕ) (m : ℕ) : ℕ := ((Encodable.decode m : Option (List ℕ)).getD []).getD i 0

theorem proj_ι (i : ℕ) (t : List ℕ) : proj i (ι t) = t.getD i 0 := by
  simp [proj, ι]

/-- A function on tuples, as a function on encoded tuples. -/
def unι (g : List ℕ → ℕ) (m : ℕ) : ℕ := g ((Encodable.decode m : Option (List ℕ)).getD [])

theorem unι_ι (g : List ℕ → ℕ) (t : List ℕ) : unι g (ι t) = g t := by
  simp [unι, ι]

/-- The product of the examples `l` (with combinations of at most `n` examples), as a CQ. -/
def qPL (n k : ℕ) (l : List REx) : CQ :=
  ⟨(headTL k l).map ι, (combosL n l).map fun c => ((patom c).1, (patom c).2.map ι)⟩

theorem range_map_eq {β : Type} (xs : List ℕ) (F : ℕ → β) (G : ℕ → β)
    (h : ∀ j (hj : j < xs.length), F j = G xs[j]) :
    (List.range xs.length).map F = xs.map G := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h j (by simpa using h2)

theorem range_getD (xs : List ℕ) : (List.range xs.length).map (fun j => xs.getD j 0) = xs := by
  rw [range_map_eq xs _ id, List.map_id]
  intro j hj
  simp [List.getElem?_eq_getElem hj]

theorem getD_map_lt {β γ : Type} (l : List β) (F : β → γ) (d : γ) {i : ℕ} (hi : i < l.length) :
    (l.map F).getD i d = F l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-- Universal property of the product: homomorphisms into every factor give one into the
product. -/
theorem prod_univ {n k : ℕ} {l : List REx} (hn : l.length ≤ n) (hl : l ≠ [])
    {body : List RFact} {head : List ℕ} (hk : head.length = k) (H : REx → ℕ → ℕ)
    (hH : ∀ r ∈ l, HomL body head r.1 r.2 (H r)) :
    HomL body head (qPL n k l).body (qPL n k l).head (fun v => ι (l.map fun r => H r v)) := by
  obtain ⟨r0, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  refine ⟨fun α hα => ?_, ?_⟩
  · set c := (r0 :: l').map fun r => (α.1, α.2.map (H r)) with hc
    have hcmem : c ∈ combosL n (r0 :: l') := by
      rw [combosL, List.mem_filter]
      constructor
      · rw [secN_mem n _ (by simpa using hn), hc, List.forall₂_map_left_iff,
          List.forall₂_map_right_iff, List.forall₂_same]
        exact fun r hr => (hH r hr).1 α hα
      · simp [validC, hc]
    refine List.mem_map.2 ⟨c, hcmem, ?_⟩
    simp only [patom, hc, List.map_cons, List.headD_cons, List.length_map, List.map_map]
    congr 1
    apply range_map_eq
    intro j hj
    simp only [Function.comp_apply, ι]
    congr 1
    congr 1
    · simp [List.getElem?_eq_getElem hj]
    · apply List.map_congr_left
      intro r _
      simp [List.getElem?_eq_getElem hj]
  · simp only [qPL, headTL, List.map_map]
    rw [← hk]
    symm
    apply range_map_eq
    intro j hj
    simp only [Function.comp_apply, ι]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [← (hH r hr).2, getD_map_lt _ _ _ hj]

/-- Projections of the product. -/
theorem prod_proj {n k : ℕ} {l : List REx} (hn : l.length ≤ n) (hk : ∀ r ∈ l, r.2.length = k)
    (i : ℕ) (hi : i < l.length) :
    HomL (qPL n k l).body (qPL n k l).head l[i].1 l[i].2 (proj i) := by
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨cb, hc, rfl⟩ := List.mem_map.1 hβ
    rw [combosL, List.mem_filter, secN_mem n _ (by simpa using hn)] at hc
    obtain ⟨h2, hv⟩ := hc
    have hlen : cb.length = l.length := by simpa using h2.length_eq
    have hci : i < cb.length := hlen ▸ hi
    have hmem : cb[i] ∈ l[i].1 := by
      have := h2.get hci (by simpa using hi)
      simpa using this
    have hval := (List.all_eq_true.1 hv) cb[i] (List.getElem_mem hci)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    simp only [patom, List.map_map]
    have : List.map (proj i ∘ ι ∘ fun j => List.map (fun f => f.2.getD j 0) cb)
        (List.range (cb.headD (0, [])).2.length) = cb[i].2 := by
      rw [← hval.2]
      conv_rhs => rw [← range_getD cb[i].2]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, proj_ι]
      rw [getD_map_lt _ _ _ hci]
    rw [this, ← hval.1]
    exact hmem
  · simp only [qPL, headTL, List.map_map]
    rw [← hk _ (List.getElem_mem hi)]
    conv_rhs => rw [← range_getD l[i].2]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, proj_ι]
    rw [getD_map_lt _ _ _ hi]

theorem qPL_head_length (n k : ℕ) (l : List REx) : (qPL n k l).head.length = k := by
  simp [qPL, headTL]

theorem qPL_sym {n k : ℕ} {r0 : REx} {l : List REx} (hn : (r0 :: l).length ≤ n) :
    ∀ β ∈ (qPL n k (r0 :: l)).body, ∃ α ∈ r0.1, relSym α = relSym β := by
  intro β hβ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hβ
  rw [combosL, List.mem_filter, secN_mem n _ (by simpa using hn)] at hc
  obtain ⟨h2, -⟩ := hc
  rw [List.map_cons, List.forall₂_cons_right_iff] at h2
  obtain ⟨f0, c', hf0, -, rfl⟩ := h2
  exact ⟨f0, hf0, by simp [relSym, patom]⟩

theorem safe_of_hom {Q : CQ} (hQ : Q.Safe) {D : List RFact} {a : List ℕ} {h : ℕ → ℕ}
    (hh : HomL Q.body Q.head D a h) : ∀ y ∈ a, ∃ f ∈ D, y ∈ f.2 := by
  intro y hy
  rw [← hh.2, List.mem_map] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨α, hα, hvα⟩ := hQ v hv
  exact ⟨_, hh.1 α hα, List.mem_map.2 ⟨v, hvα, rfl⟩⟩

end Proof
