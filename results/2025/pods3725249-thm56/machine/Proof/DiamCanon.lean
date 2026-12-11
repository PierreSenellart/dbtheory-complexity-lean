import Proof.Diam

/-!
# The canonical Hamiltonian paths of the diamond graph

For `d : ℕ → Bool` (the rows traversed forwards), `canon R d` traverses every row forwards with
both detours when `d r`, and backwards otherwise. When the forward rows have distinct row indices
and distinct column indices, it is a simple walk from `top 0` to `fin` (`canon_swin`).
-/

namespace Proof

open Problem

namespace Diam

variable (R : List (ℕ × ℕ)) {n : ℕ}

/-- The forward traversal of row `r`, with both detours. -/
def segT (r : ℕ) : List (Node × Node) :=
  [(.top r, .row r 0), (.row r 0, .row r 1), (.row r 1, .row r 2), (.row r 2, .cu (rU R r)),
    (.cu (rU R r), .row r 3), (.row r 3, .row r 4), (.row r 4, .row r 5),
    (.row r 5, .cv (rV R r)), (.cv (rV R r), .row r 6), (.row r 6, .row r 7),
    (.row r 7, .row r 8), (.row r 8, .top (r + 1))]

/-- The backward traversal of row `r`. -/
def segF (r : ℕ) : List (Node × Node) :=
  [(.top r, .row r 8), (.row r 8, .row r 7), (.row r 7, .row r 6), (.row r 6, .row r 5),
    (.row r 5, .row r 4), (.row r 4, .row r 3), (.row r 3, .row r 2), (.row r 2, .row r 1),
    (.row r 1, .row r 0), (.row r 0, .top (r + 1))]

/-- The traversal of row `r`. -/
def seg (d : ℕ → Bool) (r : ℕ) : List (Node × Node) := if d r then segT R r else segF r

/-- The canonical path. -/
def canon (d : ℕ → Bool) : List (Node × Node) :=
  (List.range R.length).flatMap (seg R d) ++ [(.top R.length, .fin)]

variable {R}

/-! ### Walks of arcs -/

/-- Walks of arcs of nodes. -/
def NWalk : Node → List (Node × Node) → Node → Prop
  | a, [], b => a = b
  | a, e :: l, b => e.1 = a ∧ NWalk e.2 l b

lemma nwalk_append {a b : Node} {l l' : List (Node × Node)} {m : Node} (h : NWalk a l m)
    (h' : NWalk m l' b) : NWalk a (l ++ l') b := by
  induction l generalizing a with
  | nil => simp only [NWalk] at h; subst h; exact h'
  | cons e l ih => exact ⟨h.1, ih h.2⟩

lemma isWalk_map (cd : Node → ℕ) {a b : Node} {l : List (Node × Node)} (h : NWalk a l b) :
    IsWalk (cd a) (l.map (cdE cd)) (cd b) := by
  induction l generalizing a with
  | nil => simp only [NWalk] at h; subst h; rfl
  | cons e l ih => exact ⟨by simp [cdE, Fact.src, h.1], ih h.2⟩

lemma nwalk_seg (d : ℕ → Bool) (r : ℕ) : NWalk (.top r) (seg R d r) (.top (r + 1)) := by
  unfold seg; split <;> simp [segT, segF, NWalk]

lemma nwalk_range (d : ℕ → Bool) :
    ∀ m, NWalk (.top 0) ((List.range m).flatMap (seg R d)) (.top m)
  | 0 => by simp [NWalk]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append]
    exact nwalk_append (nwalk_range d m) (by simpa using nwalk_seg (R := R) d m)

lemma nwalk_canon (d : ℕ → Bool) : NWalk (.top 0) (canon R d) .fin :=
  nwalk_append (nwalk_range d R.length) (by simp [NWalk])

/-! ### Membership -/

lemma mem_canon {d : ℕ → Bool} {e : Node × Node} :
    e ∈ canon R d ↔ (∃ r < R.length, e ∈ seg R d r) ∨ e = (.top R.length, .fin) := by
  simp [canon]

lemma fst_mem_seg {d : ℕ → Bool} {r : ℕ} {x : Node} (h : x ∈ (seg R d r).map Prod.fst) :
    x = .top r ∨ (∃ a, x = .row r a) ∨ (d r = true ∧ (x = .cu (rU R r) ∨ x = .cv (rV R r))) := by
  unfold seg at h
  split at h <;> simp [segT, segF] at h <;> aesop

lemma snd_mem_seg {d : ℕ → Bool} {r : ℕ} {x : Node} (h : x ∈ (seg R d r).map Prod.snd) :
    x = .top (r + 1) ∨ (∃ a, x = .row r a) ∨
      (d r = true ∧ (x = .cu (rU R r) ∨ x = .cv (rV R r))) := by
  unfold seg at h
  split at h <;> simp [segT, segF] at h <;> aesop

lemma nodup_fst_seg (d : ℕ → Bool) (r : ℕ) : ((seg R d r).map Prod.fst).Nodup := by
  unfold seg; split <;> simp [segT, segF]

lemma nodup_snd_seg (d : ℕ → Bool) (r : ℕ) : ((seg R d r).map Prod.snd).Nodup := by
  unfold seg; split <;> simp [segT, segF]

lemma length_seg (d : ℕ → Bool) (r : ℕ) : (seg R d r).length = if d r then 12 else 10 := by
  unfold seg; split <;> simp [segT, segF]

lemma isEdge_of_mem_seg {d : ℕ → Bool} {r : ℕ} (hr : r < R.length) {e : Node × Node}
    (h : e ∈ seg R d r) : IsEdge R e.1 e.2 := by
  unfold seg at h
  split at h
  · simp only [segT, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEdge, hr]
  · simp only [segF, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsEdge, hr]

/-- The forward rows have distinct row indices and distinct column indices. -/
def Distinct (R : List (ℕ × ℕ)) (d : ℕ → Bool) : Prop :=
  ∀ r < R.length, ∀ r' < R.length, d r = true → d r' = true →
    (rU R r = rU R r' ∨ rV R r = rV R r') → r = r'

theorem canon_swin {cd : Node → ℕ} (hcd : Function.Injective cd) {d : ℕ → Bool}
    (hd : Distinct R d) :
    SWin (Hs R cd) (cd (.top 0)) (cd .fin) ((canon R d).map (cdE cd)) := by
  refine ⟨⟨isWalk_map cd (nwalk_canon d), by simp [canon], ?_, ?_⟩, ?_⟩
  · rw [List.map_map, show Fact.src ∘ cdE cd = cd ∘ Prod.fst from rfl, ← List.map_map]
    refine List.Nodup.map hcd ?_
    rw [canon, List.map_append, List.map_flatMap, List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun r _ => nodup_fst_seg d r, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun r hr r' hr' hne => ?_
      rw [List.mem_range] at hr hr'
      intro x hx hx'
      rcases fst_mem_seg hx with rfl | ⟨a, rfl⟩ | ⟨hdr, rfl | rfl⟩ <;>
        rcases fst_mem_seg hx' with h | ⟨a', h⟩ | ⟨hdr', h | h⟩ <;> simp at h
      all_goals first
        | omega
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inl h))
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inr h))
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inl h.symm))
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inr h.symm))
    · intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy hxy
      rw [List.mem_flatMap] at hx
      obtain ⟨r, hr, hx⟩ := hx
      rw [List.mem_range] at hr
      rcases fst_mem_seg hx with h | ⟨a, h⟩ | ⟨-, h | h⟩ <;> simp at h
      omega
  · rw [List.map_map, show Fact.tgt ∘ cdE cd = cd ∘ Prod.snd from rfl, ← List.map_map]
    refine List.Nodup.map hcd ?_
    rw [canon, List.map_append, List.map_flatMap, List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun r _ => nodup_snd_seg d r, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun r hr r' hr' hne => ?_
      rw [List.mem_range] at hr hr'
      intro x hx hx'
      rcases snd_mem_seg hx with rfl | ⟨a, rfl⟩ | ⟨hdr, rfl | rfl⟩ <;>
        rcases snd_mem_seg hx' with h | ⟨a', h⟩ | ⟨hdr', h | h⟩ <;> simp at h
      all_goals first
        | omega
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inl h))
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inr h))
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inl h.symm))
        | exact hne (hd r hr r' hr' hdr hdr' (Or.inr h.symm))
    · intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy hxy
      rw [List.mem_flatMap] at hx
      obtain ⟨r, hr, hx⟩ := hx
      rcases snd_mem_seg hx with h | ⟨a, h⟩ | ⟨-, h | h⟩ <;> simp at h
  · intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
    rw [cdE_mem_Hs hcd]
    rcases mem_canon.1 he with ⟨r, hr, he⟩ | rfl
    · exact isEdge_of_mem_seg hr he
    · simp [IsEdge]

lemma length_range (d : ℕ → Bool) : ∀ m,
    ((List.range m).flatMap (seg R d)).length =
      10 * m + 2 * ((Finset.range m).filter fun r => d r = true).card
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_range d m,
      Finset.range_add_one, Finset.filter_insert]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, length_seg]
    split
    · rename_i h
      rw [Finset.card_insert_of_notMem (by simp)]
      ring
    · rename_i h
      skip
      ring

lemma length_canon (d : ℕ → Bool) :
    (canon R d).length =
      10 * R.length + 2 * ((Finset.range R.length).filter fun r => d r = true).card + 1 := by
  rw [canon, List.length_append, length_range]; rfl

end Diam

end Proof
