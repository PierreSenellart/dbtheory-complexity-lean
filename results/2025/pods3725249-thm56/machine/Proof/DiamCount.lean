import Proof.DiamCanon

/-!
# Counting the weighted Hamiltonian paths of the diamond graph

With the weight `U` on every arc and `U + 1` on the arcs `top r → row r 0`, the simple walks from
`top 0` to `fin` of weight `U (10 |R| + 2 n + 1) + n` are the canonical paths of the permutations
`σ` with `(i, σ i) ∈ R` for all `i` (`card_good`).
-/

namespace Proof

open Problem

namespace Diam

variable {R : List (ℕ × ℕ)} {n : ℕ}

/-- A permutation as a function on `ℕ`. -/
def sig (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then (σ ⟨i, h⟩ : ℕ) else 0

variable (R) in
/-- The forward rows of a permutation. -/
def dirOf (σ : Equiv.Perm (Fin n)) (r : ℕ) : Bool := decide (sig σ (rU R r) = rV R r)

variable (R) in
/-- The permutations supported by `R`. -/
def Good (σ : Equiv.Perm (Fin n)) : Prop := ∀ i : Fin n, ((i : ℕ), (σ i : ℕ)) ∈ R

lemma getD_eq {r : ℕ} (hr : r < R.length) : R.getD r (0, 0) = R[r] := by
  simp [List.getD_eq_getElem?_getD, hr]

lemma exists_idx {i j : ℕ} (h : (i, j) ∈ R) : ∃ r < R.length, rU R r = i ∧ rV R r = j := by
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem h
  exact ⟨r, hr, by rw [rU, getD_eq hr, he], by rw [rV, getD_eq hr, he]⟩

lemma idx_inj (hnd : R.Nodup) {r r' : ℕ} (hr : r < R.length) (hr' : r' < R.length)
    (hu : rU R r = rU R r') (hv : rV R r = rV R r') : r = r' := by
  have : R[r] = R[r'] := by
    simp only [rU, rV, getD_eq hr, getD_eq hr'] at hu hv
    exact Prod.ext hu hv
  exact (hnd.getElem_inj_iff).1 this

lemma mem_of_idx {r : ℕ} (hr : r < R.length) : (rU R r, rV R r) ∈ R := by
  simp only [rU, rV, getD_eq hr]
  exact List.getElem_mem hr

lemma sig_lt {σ : Equiv.Perm (Fin n)} {i : ℕ} (hi : i < n) : sig σ i < n := by
  simp [sig, hi]

lemma sig_inj {σ : Equiv.Perm (Fin n)} {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (h : sig σ i = sig σ i') : i = i' := by
  simp only [sig, hi, hi', dif_pos] at h
  have := σ.injective (Fin.ext h)
  simpa using this

lemma distinct_dirOf (hR : InRange R n) (hnd : R.Nodup) (σ : Equiv.Perm (Fin n)) :
    Distinct R (dirOf R σ) := by
  intro r hr r' hr' hd hd' h
  simp only [dirOf, decide_eq_true_eq] at hd hd'
  rcases h with h | h
  · exact idx_inj hnd hr hr' h (by rw [← hd, ← hd', h])
  · have : rU R r = rU R r' := sig_inj (hR r hr).1 (hR r' hr').1 (by rw [hd, hd', h])
    exact idx_inj hnd hr hr' this h

lemma card_dirOf (hR : InRange R n) (hnd : R.Nodup) {σ : Equiv.Perm (Fin n)} (hσ : Good R σ) :
    ((Finset.range R.length).filter fun r => dirOf R σ r = true).card = n := by
  have : ((Finset.range R.length).filter fun r => dirOf R σ r = true).card =
      (Finset.range n).card := by
    apply Finset.card_bij (fun r _ => rU R r)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact Finset.mem_range.2 (hR r hr.1).1
    · intro r hr r' hr' h
      simp only [Finset.mem_filter, Finset.mem_range, dirOf, decide_eq_true_eq] at hr hr'
      exact idx_inj hnd hr.1 hr'.1 h (by rw [← hr.2, ← hr'.2, h])
    · intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨r, hr, hu, hv⟩ := exists_idx (hσ ⟨i, hi⟩)
      refine ⟨r, ?_, hu⟩
      simp only [Finset.mem_filter, Finset.mem_range, dirOf, decide_eq_true_eq]
      exact ⟨hr, by simp [sig, hu, hi, hv]⟩
  rw [this, Finset.card_range]

/-! ### Weights -/

variable {cd : Node → ℕ}

variable (cd) in
/-- The arcs `top r → row r 0`. -/
def IsTS (f : Fact) : Prop := ∃ r, f = cdE cd (.top r, .row r 0)

open Classical in
variable (cd) in
/-- The weight of an arc: `U`, plus one on the arcs `top r → row r 0`. -/
noncomputable def wf (U : ℕ) (f : Fact) : ℕ := U + if IsTS cd f then 1 else 0

/-- The number of arcs `top r → row r 0` used by `p`. -/
def tsCount (R : List (ℕ × ℕ)) (cd : Node → ℕ) (p : List Fact) : ℕ :=
  ((Finset.range R.length).filter fun r => cdE cd (.top r, .row r 0) ∈ p).card

lemma tsCount_le (p : List Fact) : tsCount R cd p ≤ R.length :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem weight_eq (hcd : Function.Injective cd) {p : List Fact} (hnd : p.Nodup)
    (hHs : ∀ f ∈ p, f ∈ Hs R cd) (U : ℕ) :
    (p.map (wf cd U)).sum = U * p.length + tsCount R cd p := by
  classical
  have h1 : (p.map (wf cd U)).sum = U * p.length + (p.map fun f => if IsTS cd f then 1 else 0).sum := by
    unfold wf
    induction p with
    | nil => simp
    | cons f p ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih (List.nodup_cons.1 hnd).2 (fun g hg => hHs g (List.mem_cons_of_mem _ hg))]
      ring
  rw [h1]
  clear h1
  congr 1
  have h2 : (p.map fun f => if IsTS cd f then 1 else 0).sum = (p.filter fun f => IsTS cd f).length := by
    induction p with
    | nil => simp
    | cons f p ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [ih (List.nodup_cons.1 hnd).2 (fun g hg => hHs g (List.mem_cons_of_mem _ hg))]
      split <;> simp_all [add_comm]
  rw [h2, ← List.toFinset_card_of_nodup (hnd.filter _), tsCount]
  have h3 : (p.filter fun f => IsTS cd f).toFinset =
      ((Finset.range R.length).filter fun r => cdE cd (.top r, .row r 0) ∈ p).image
        fun r => cdE cd (.top r, .row r 0) := by
    ext f
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hf, r, rfl⟩
      have := (cdE_mem_Hs hcd).1 (hHs _ hf)
      simp only [IsEdge] at this
      exact ⟨r, ⟨this.2.1, hf⟩, rfl⟩
    · rintro ⟨r, ⟨-, hf⟩, rfl⟩
      exact ⟨hf, r, rfl⟩
  rw [h3, Finset.card_image_of_injective]
  intro r r' h
  have := cdE_injective hcd h
  simpa using this

lemma mem_canon_ts {d : ℕ → Bool} {r : ℕ} :
    (Node.top r, Node.row r 0) ∈ canon R d ↔ r < R.length ∧ d r = true := by
  rw [mem_canon]
  constructor
  · rintro (⟨r', hr', h⟩ | h)
    · unfold seg at h
      split at h <;> simp [segT, segF] at h
      obtain rfl := h
      exact ⟨hr', by assumption⟩
    · simp at h
  · rintro ⟨hr, hd⟩
    exact Or.inl ⟨r, hr, by simp [seg, hd, segT]⟩

lemma tsCount_canon (hcd : Function.Injective cd) (d : ℕ → Bool) :
    tsCount R cd ((canon R d).map (cdE cd)) =
      ((Finset.range R.length).filter fun r => d r = true).card := by
  unfold tsCount
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [List.mem_map_of_injective (cdE_injective hcd), mem_canon_ts]
  tauto

/-! ### From a Hamiltonian path to a permutation -/

section Analysis

variable {used : Node → Node → Prop} [DecidableRel used] (h : Ham R n used) (hR : InRange R n) (hnd : R.Nodup)
include h

omit [DecidableRel used] in
lemma fwd_of_u {r : ℕ} (hr : r < R.length) (hu : used (.row r 2) (.cu (rU R r))) :
    Fwd used R r := by
  rcases row_cases h hr with hf | hb
  · exact hf
  · exact absurd (h.su hu hb.2.2.2.2.2.2.2.1) (by simp)

omit [DecidableRel used] in
lemma fwd_of_v {r : ℕ} (hr : r < R.length) (hv : used (.row r 5) (.cv (rV R r))) :
    Fwd used R r := by
  rcases row_cases h hr with hf | hb
  · exact hf
  · exact absurd (h.su hv hb.2.2.2.2.1) (by simp)

omit [DecidableRel used] in
lemma exists_u {i : ℕ} (hi : i < n) : ∃ r < R.length, rU R r = i ∧ used (.row r 2) (.cu i) := by
  obtain ⟨x, hx⟩ := h.pe _ (cu_mem hi) (by simp)
  obtain ⟨r, hr, hu, rfl⟩ := in_cu (h.edge hx)
  exact ⟨r, hr, hu, hx⟩

omit [DecidableRel used] in
lemma exists_v {j : ℕ} (hj : j < n) : ∃ r < R.length, rV R r = j ∧ used (.row r 5) (.cv j) := by
  obtain ⟨x, hx⟩ := h.pe _ (cv_mem hj) (by simp)
  obtain ⟨r, hr, hv, rfl⟩ := in_cv (h.edge hx)
  exact ⟨r, hr, hv, hx⟩

variable (hT : ((Finset.range R.length).filter fun r => used (.top r) (.row r 0)).card = n)
include hR hT

/-- Every forward row takes its detour through `cu`. -/
lemma detour_u {r : ℕ} (hr : r < R.length) (hf : used (.top r) (.row r 0)) :
    used (.row r 2) (.cu (rU R r)) := by
  classical
  choose g hg using fun (i : ℕ) (hi : i < n) => exists_u h hi
  have hmem : ∀ i (hi : i < n),
      g i hi ∈ (Finset.range R.length).filter fun r => used (.top r) (.row r 0) := by
    intro i hi
    have := (fwd_of_u h (hg i hi).1 (by rw [(hg i hi).2.1]; exact (hg i hi).2.2)).1
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨(hg i hi).1, this⟩
  have hinj : ∀ i i' (hi : i < n) (hi' : i' < n), g i hi = g i' hi' → i = i' := by
    intro i i' hi hi' he
    rw [← (hg i hi).2.1, ← (hg i' hi').2.1, he]
  obtain ⟨i, hi, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range n)
    (fun i hi => g i (Finset.mem_range.1 hi)) (fun i hi => hmem i _)
    (fun i i' hi hi' he => hinj i i' _ _ he) (by rw [hT, Finset.card_range]) r
    (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hr, hf⟩)
  rw [he, (hg i _).2.1]
  exact (hg i _).2.2

/-- Every forward row takes its detour through `cv`. -/
lemma detour_v {r : ℕ} (hr : r < R.length) (hf : used (.top r) (.row r 0)) :
    used (.row r 5) (.cv (rV R r)) := by
  classical
  choose g hg using fun (j : ℕ) (hj : j < n) => exists_v h hj
  have hmem : ∀ j (hj : j < n),
      g j hj ∈ (Finset.range R.length).filter fun r => used (.top r) (.row r 0) := by
    intro j hj
    have := (fwd_of_v h (hg j hj).1 (by rw [(hg j hj).2.1]; exact (hg j hj).2.2)).1
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨(hg j hj).1, this⟩
  have hinj : ∀ j j' (hj : j < n) (hj' : j' < n), g j hj = g j' hj' → j = j' := by
    intro j j' hj hj' he
    rw [← (hg j hj).2.1, ← (hg j' hj').2.1, he]
  obtain ⟨j, hj, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range n)
    (fun j hj => g j (Finset.mem_range.1 hj)) (fun j hj => hmem j _)
    (fun j j' hj hj' he => hinj j j' _ _ he) (by rw [hT, Finset.card_range]) r
    (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hr, hf⟩)
  rw [he, (hg j _).2.1]
  exact (hg j _).2.2

include hnd in
/-- The permutation of a Hamiltonian path of the right weight. -/
theorem exists_perm : ∃ σ : Equiv.Perm (Fin n), Good R σ ∧
    ∀ r < R.length, (used (.top r) (.row r 0) ↔ dirOf R σ r = true) := by
  classical
  choose g hg using fun (i : ℕ) (hi : i < n) => exists_u h hi
  have hfwd : ∀ i (hi : i < n), used (.top (g i hi)) (.row (g i hi) 0) := fun i hi =>
    (fwd_of_u h (hg i hi).1 (by rw [(hg i hi).2.1]; exact (hg i hi).2.2)).1
  let f : Fin n → Fin n := fun i => ⟨rV R (g i i.2), (hR _ (hg i i.2).1).2⟩
  have hf : Function.Injective f := by
    intro i i' he
    simp only [f, Fin.mk.injEq] at he
    have h1 := detour_v h hR hT (hg i i.2).1 (hfwd i i.2)
    have h2 := detour_v h hR hT (hg i' i'.2).1 (hfwd i' i'.2)
    rw [he] at h1
    have := h.pu h1 h2
    simp only [Node.row.injEq, and_true] at this
    apply Fin.ext
    rw [← (hg i i.2).2.1, ← (hg i' i'.2).2.1, this]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hσ : ∀ i (hi : i < n), sig σ i = rV R (g i hi) := by
    intro i hi
    simp [sig, hi, σ, f]
  refine ⟨σ, fun i => ?_, fun r hr => ?_⟩
  · have := mem_of_idx (hg i i.2).1
    rw [(hg i i.2).2.1] at this
    have h' := hσ i i.2
    simp only [sig, i.2, dif_pos] at h'
    rw [h']
    exact this
  · simp only [dirOf, decide_eq_true_eq]
    constructor
    · intro hu
      have hdu := detour_u h hR hT hr hu
      obtain ⟨r0, hr0, hu0, hused⟩ := exists_u h (hR r hr).1
      have := h.pu hdu (hg _ (hR r hr).1).2.2
      simp only [Node.row.injEq, and_true] at this
      rw [hσ _ (hR r hr).1, ← this]
    · intro he
      have hi := (hR r hr).1
      have h1 : rU R (g _ hi) = rU R r := (hg _ hi).2.1
      have h2 : rV R (g _ hi) = rV R r := by rw [← hσ _ hi, he]
      have := idx_inj hnd (hg _ hi).1 hr h1 h2
      rw [← this]
      exact hfwd _ hi

end Analysis

end Diam

end Proof
