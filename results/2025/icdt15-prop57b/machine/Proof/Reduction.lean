import Proof.Basic
import Proof.Compute
import Proof.Verifier

/-!
# The NP lower bound: correctness of the reduction from `Clique`

The paper reduces subgraph isomorphism: the queries are the overlays of the two graphs with
cliques, they are cores, and `G₁` is isomorphic to a subgraph of `G₂` iff
`edit-dist(q₁, q₂) ≤ |e_{q₂}| - |e_{q₁}|`. We use the special case `G₁ = K_m` (which is the
`Clique` problem), and add unary markers `P(u)` on all vertices so that isolated vertices count
(this handles `m = 1`). When `m` exceeds the number of vertices the reduction outputs a fixed
no-instance, which keeps the output polynomially bounded.
-/

namespace Proof

open Problem Turing.MultiTapeTM Spec Cslib.Complexity

theorem mem_overlay {U : List ℕ} {adj : ℕ → ℕ → Bool} {α : Atom} :
    α ∈ overlay U adj ↔
      (∃ u ∈ U, (⟨0, [u]⟩ : Atom) = α) ∨
      (∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ (⟨1, [u, v]⟩ : Atom) = α) ∨
      (∃ u ∈ U, ∃ v ∈ U, adj u v = true ∧ (⟨2, [u, v]⟩ : Atom) = α) := by
  simp only [overlay, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    Bool.not_eq_true', decide_eq_false_iff_not, or_assoc]
  constructor
  · rintro (h | ⟨u, hu, v, ⟨hv, h⟩, e⟩ | ⟨u, hu, v, ⟨hv, h⟩, e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, v, hv, h, e⟩)
    · exact Or.inr (Or.inr ⟨u, hu, v, hv, h, e⟩)
  · rintro (h | ⟨u, hu, v, hv, h, e⟩ | ⟨u, hu, v, hv, h, e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, v, ⟨hv, h⟩, e⟩)
    · exact Or.inr (Or.inr ⟨u, hu, v, ⟨hv, h⟩, e⟩)

theorem mem_adom_overlay {U : List ℕ} {adj : ℕ → ℕ → Bool} {v : ℕ} :
    v ∈ adom (overlay U adj).toFinset ↔ v ∈ U := by
  constructor
  · rintro ⟨α, hα, hv⟩
    rcases mem_overlay.1 (List.mem_toFinset.1 hα) with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, -, rfl⟩ |
      ⟨u, hu, w, hw, -, rfl⟩ <;> simp at hv <;> rcases hv with rfl | rfl <;> assumption
  · intro hv
    exact ⟨⟨0, [v]⟩, List.mem_toFinset.2 (mem_overlay.2 (Or.inl ⟨v, hv, rfl⟩)), by simp⟩

/-- Overlays with a clique are cores. -/
theorem overlay_isCore (U : List ℕ) (adj : ℕ → ℕ → Bool) :
    (⟨[], overlay U adj⟩ : CQ).IsCore := by
  refine isCoreExample_of_injOn fun g hg u hu v hv e => ?_
  simp only [CQ.canonicalInstance] at hu hv hg
  by_contra hne
  have hR : (⟨1, [u, v]⟩ : Atom) ∈ (overlay U adj).toFinset :=
    List.mem_toFinset.2 (mem_overlay.2 (Or.inr (Or.inl
      ⟨u, mem_adom_overlay.1 hu, v, mem_adom_overlay.1 hv, hne, rfl⟩)))
  have := List.mem_toFinset.1 (hg.1 _ hR)
  rcases mem_overlay.1 this with ⟨a, -, h⟩ | ⟨a, -, b, -, hab, h⟩ | ⟨a, -, b, -, -, h⟩ <;>
    simp [Atom.rename] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hab e

theorem length_args_of_mem_overlay {U : List ℕ} {adj : ℕ → ℕ → Bool} {α : Atom}
    (h : α ∈ overlay U adj) : α.args.length = if α.rel = 0 then 1 else 2 := by
  rcases mem_overlay.1 h with ⟨u, -, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ <;> simp

theorem wellFormed_overlays (U1 U2 : List ℕ) (adj1 adj2 : ℕ → ℕ → Bool) (n : ℕ) :
    WellFormed ⟨⟨[], overlay U1 adj1⟩, ⟨[], overlay U2 adj2⟩, n⟩ := by
  refine ⟨rfl, List.nodup_nil, List.nodup_nil, fun _ h => by simp at h,
    fun _ h => by simp at h, fun α hα β hβ e => ?_⟩
  have hα' : α.args.length = if α.rel = 0 then 1 else 2 := by
    rcases List.mem_append.1 hα with h | h
    exacts [length_args_of_mem_overlay h, length_args_of_mem_overlay h]
  have hβ' : β.args.length = if β.rel = 0 then 1 else 2 := by
    rcases List.mem_append.1 hβ with h | h
    exacts [length_args_of_mem_overlay h, length_args_of_mem_overlay h]
  rw [hα', hβ', e]

/-- For instances of two Boolean overlays, the yes-instances are those with a renaming of cost at
most `n`. -/
theorem isYes_overlays_iff (U1 U2 : List ℕ) (adj1 adj2 : ℕ → ℕ → Bool) (n : ℕ) :
    IsYes ⟨⟨[], overlay U1 adj1⟩, ⟨[], overlay U2 adj2⟩, n⟩ ↔
      ∃ ρ : Equiv.Perm ℕ, (symmDiffFacts (overlay U1 adj1).toFinset
        ((overlay U2 adj2).toFinset.image (Atom.rename ρ))).card ≤ n := by
  rw [isYes_iff ⟨overlay_isCore _ _, overlay_isCore _ _⟩]
  simp only [wellFormed_overlays, true_and, List.map_nil]
  rfl

theorem card_image_perm (I : Finset Atom) (ρ : Equiv.Perm ℕ) :
    (I.image (Atom.rename ρ)).card = I.card :=
  Finset.card_image_of_injOn (rename_injOn (ρ.injective.injOn))

theorem promise_red (x : CliqueInstance) : Promise (red x) := by
  unfold red noInst
  split_ifs <;> exact ⟨overlay_isCore _ _, overlay_isCore _ _⟩

theorem noInst_not_isYes : ¬ IsYes noInst := by
  unfold noInst
  rw [isYes_overlays_iff]
  rintro ⟨ρ, h⟩
  have : (overlay [] fun u v => !decide (u = v)).toFinset = ∅ := by simp [overlay]
  rw [this, Finset.image_empty] at h
  have h' := (card_symmDiffFacts_le_iff
    (overlay [0] fun u v => !decide (u = v)).toFinset ∅).1
    (by rw [Finset.card_empty, Nat.zero_sub]; exact h)
  have : (⟨0, [0]⟩ : Atom) ∈ (overlay [0] fun u v => !decide (u = v)).toFinset :=
    List.mem_toFinset.2 (mem_overlay.2 (Or.inl ⟨0, by simp, rfl⟩))
  simpa using h' this

theorem mem_initSeg {L m i : ℕ} (h : m ≤ L) : i ∈ initSeg L m ↔ i < m := by
  simp only [initSeg, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- The core of the reduction: `K_m` (with markers) embeds into the overlay of `G` iff `G` has a
clique of `m` declared vertices. -/
theorem exists_embed_iff (G : Graph) (m : ℕ) (hm : m ≤ G.distinctVertices.length) :
    (∃ ρ : Equiv.Perm ℕ,
      (overlay (initSeg G.distinctVertices.length m) fun u v => !decide (u = v)).toFinset ⊆
        (overlay G.distinctVertices G.adjBool).toFinset.image (Atom.rename ρ)) ↔
      (⟨G, m⟩ : CliqueInstance) ∈ Clique := by
  rw [mem_Clique_iff_mk]
  constructor
  · rintro ⟨ρ, hρ⟩
    -- every atom of `q₁` comes from an atom of `q₂`
    have hpre : ∀ α ∈ overlay (initSeg G.distinctVertices.length m) (fun u v => !decide (u = v)),
        ∃ β ∈ overlay G.distinctVertices G.adjBool, β.rename ρ = α := fun α hα => by
      obtain ⟨β, hβ, e⟩ := Finset.mem_image.1 (hρ (List.mem_toFinset.2 hα))
      exact ⟨β, List.mem_toFinset.1 hβ, e⟩
    have hP : ∀ i < m, ρ.symm i ∈ G.distinctVertices := by
      intro i hi
      obtain ⟨β, hβ, e⟩ := hpre ⟨0, [i]⟩ (mem_overlay.2 (Or.inl ⟨i, (mem_initSeg hm).2 hi, rfl⟩))
      rcases mem_overlay.1 hβ with ⟨u, hu, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ <;>
        simp [Atom.rename] at e
      rw [← e]; simpa using hu
    have hE : ∀ i < m, ∀ j < m, i ≠ j → G.adjBool (ρ.symm i) (ρ.symm j) = true := by
      intro i hi j hj hij
      obtain ⟨β, hβ, e⟩ := hpre ⟨2, [i, j]⟩ (mem_overlay.2 (Or.inr (Or.inr
        ⟨i, (mem_initSeg hm).2 hi, j, (mem_initSeg hm).2 hj, by simpa using hij, rfl⟩)))
      rcases mem_overlay.1 hβ with ⟨u, -, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ | ⟨u, -, v, -, huv, rfl⟩ <;>
        simp [Atom.rename] at e
      obtain ⟨rfl, rfl⟩ := e
      simpa using huv
    refine ⟨(Finset.range m).image ρ.symm, fun v hv => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact Graph.mem_distinctVertices.1 (hP i (Finset.mem_range.1 hi))
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
        exact (Graph.adjBool_eq_true_iff _ _ _).1 (hE i (Finset.mem_range.1 hi) j
          (Finset.mem_range.1 hj) fun e => hab (e ▸ rfl))
      · rw [Finset.card_image_of_injective _ ρ.symm.injective, Finset.card_range]
  · rintro ⟨S, hSV, hS⟩
    rw [SimpleGraph.isNClique_iff] at hS
    obtain ⟨hcl, hcard⟩ := hS
    set s := S.toList with hs
    have hsnd : s.Nodup := Finset.nodup_toList S
    have hslen : s.length = m := by rw [hs, Finset.length_toList, hcard]
    have hinj : Set.InjOn (fun v => s.idxOf v) (S : Set ℕ) := fun u hu v hv e =>
      (List.idxOf_inj (Finset.mem_toList.2 hu)).1 e
    obtain ⟨ρ, hρ⟩ := exists_perm_extend S _ hinj
    have hρs : ∀ i (h : i < s.length), ρ s[i] = i := fun i h => by
      rw [hρ _ (Finset.mem_toList.1 (List.getElem_mem h))]
      exact List.Nodup.idxOf_getElem hsnd i h
    have hsV : ∀ i (h : i < s.length), s[i] ∈ G.distinctVertices := fun i h =>
      Graph.mem_distinctVertices.2 (hSV _ (Finset.mem_toList.1 (List.getElem_mem h)))
    refine ⟨ρ, fun α hα => ?_⟩
    rw [Finset.mem_image]
    rcases mem_overlay.1 (List.mem_toFinset.1 hα) with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩ |
      ⟨i, hi, j, hj, hij, rfl⟩
    · rw [mem_initSeg hm, ← hslen] at hi
      refine ⟨⟨0, [s[i]]⟩, List.mem_toFinset.2 (mem_overlay.2 (Or.inl ⟨_, hsV i hi, rfl⟩)), ?_⟩
      simp [Atom.rename, hρs i hi]
    · rw [mem_initSeg hm, ← hslen] at hi hj
      refine ⟨⟨1, [s[i], s[j]]⟩, List.mem_toFinset.2 (mem_overlay.2 (Or.inr (Or.inl
        ⟨_, hsV i hi, _, hsV j hj, fun e => hij ((hsnd.getElem_inj_iff).1 e), rfl⟩))), ?_⟩
      simp [Atom.rename, hρs i hi, hρs j hj]
    · rw [mem_initSeg hm, ← hslen] at hi hj
      have hij' : i ≠ j := by simpa using hij
      have hne : s[i] ≠ s[j] := fun e => hij' ((hsnd.getElem_inj_iff).1 e)
      have hadj : G.adjBool s[i] s[j] = true :=
        (Graph.adjBool_eq_true_iff _ _ _).2 (hcl (Finset.mem_toList.1 (List.getElem_mem hi))
          (Finset.mem_toList.1 (List.getElem_mem hj)) hne)
      refine ⟨⟨2, [s[i], s[j]]⟩, List.mem_toFinset.2 (mem_overlay.2 (Or.inr (Or.inr
        ⟨_, hsV i hi, _, hsV j hj, hadj, rfl⟩))), ?_⟩
      simp [Atom.rename, hρs i hi, hρs j hj]

theorem isYes_red_iff (x : CliqueInstance) : IsYes (red x) ↔ x ∈ Clique := by
  obtain ⟨G, m⟩ := x
  unfold red
  split_ifs with hm
  · simp only at hm
    rw [isYes_overlays_iff, ← exists_embed_iff G m hm, card'_eq, card'_eq]
    refine exists_congr fun ρ => ?_
    rw [← card_symmDiffFacts_le_iff, card_image_perm]
  · simp only [not_le] at hm
    refine iff_of_false noInst_not_isYes fun h => ?_
    have := Graph.le_card_of_mem_Clique h
    rw [← Graph.length_distinctVertices] at this
    omega

/-- Every set agreeing with the yes-instances under the promise is a target of a
polynomial-time reduction from `Clique`. -/
theorem clique_reduces (T : Set Instance) (hT : ∀ i, Promise i → (i ∈ T ↔ IsYes i)) :
    PolyTimeReducible encCliqueInstance Spec.enc Clique T :=
  ⟨red, red_polyTime, fun x => by rw [hT _ (promise_red x), isYes_red_iff]⟩

end Proof
