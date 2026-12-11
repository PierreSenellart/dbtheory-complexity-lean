import Proof.MemTree

open Problem

namespace ProofAux

variable {Q : Param}

theorem labelOccurs_self' (T : PTree) : LabelOccurs T.label T := by
  cases T; exact .root _

theorem inBase_label {D : Finset Fact} {T : PTree} (hT : IsProofTree Q D T) : InBase Q D T.label :=
  inBase_of_labelOccurs hT _ (labelOccurs_self' T)

theorem leaf_of_not_int {D : Finset Fact} {c : PTree} (hc : IsProofTree Q D c)
    (hi : isInt Q c.label = false) : c = .node c.label [] := by
  cases hc with
  | leaf a _ _ => rfl
  | step a cs σ h _ _ hσ ha _ _ =>
    exfalso
    simp only [label_node] at hi
    rw [ha, isInt_inst hσ] at hi
    exact Bool.noConfusion hi

theorem filter_eq_singleton {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hlen : (l.filter p).length ≤ 1) (hx : x ∈ l) (hp : p x = true) : l.filter p = [x] := by
  have hmem : x ∈ l.filter p := List.mem_filter.2 ⟨hx, hp⟩
  match h : l.filter p, hlen, hmem with
  | [], _, hm => simp at hm
  | [y], _, hm => simp at hm; rw [hm]
  | _ :: _ :: _, hl, _ => simp at hl

theorem mem_vars {σ : Rule} (hσ : σ ∈ Q.program) {x : ℕ}
    (hx : x ∈ (σ.head :: σ.body).flatMap (·.args)) : x ∈ vars Q := by
  unfold vars
  exact List.mem_flatMap.2 ⟨σ, hσ, hx⟩

theorem hOf_eq {σ : Rule} (hσ : σ ∈ Q.program) (h : ℕ → ℕ) {x : ℕ}
    (hx : x ∈ (σ.head :: σ.body).flatMap (·.args)) :
    hOf Q ((vars Q).map fun y => if y ∈ (σ.head :: σ.body).flatMap (·.args) then h y else 0) x =
      h x := by
  have hv := mem_vars hσ hx
  have hl : (vars Q).idxOf x < (vars Q).length := List.idxOf_lt_length_iff.2 hv
  unfold hOf
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_idxOf hl]
  exact if_pos hx

theorem inst_eq {σ : Rule} (hσ : σ ∈ Q.program) (h : ℕ → ℕ) {b : Atom}
    (hb : b ∈ σ.head :: σ.body) :
    b.inst (hOf Q ((vars Q).map fun y => if y ∈ (σ.head :: σ.body).flatMap (·.args) then h y else 0)) =
      b.inst h := by
  unfold Atom.inst
  congr 1
  apply List.map_congr_left
  intro x hx
  exact hOf_eq hσ h (List.mem_flatMap.2 ⟨b, hb, hx⟩)

theorem extract {D : Finset Fact} (hD : ∀ f ∈ D, isInt Q f = false) {T : PTree}
    (hT : IsProofTree Q D T) : isInt Q T.label = true →
    ∃ w : List Step, w ≠ [] ∧ buildT Q w = T ∧ (∀ s ∈ w, stepValid Q s = true) ∧ ChainP Q w ∧
      ∀ s ∈ w, s.1.length = (vars Q).length ∧ ∀ c ∈ s.1, c = 0 ∨ InDom D c := by
  induction hT with
  | leaf a _ ha =>
    intro hi
    simp only [label_node] at hi
    rw [hD a ha] at hi; exact Bool.noConfusion hi
  | step a cs σ h hbase hcs hσ ha hl hc ih =>
    intro _
    set σv := (σ.head :: σ.body).flatMap (·.args) with hσv
    set hs := (vars Q).map fun y => if y ∈ σv then h y else 0 with hhs
    set s : Step := (hs, (a, cs.map PTree.label)) with hs_def
    have hvalid : stepValid Q s = true := by
      refine stepValid_iff.2 ⟨σ, hσ, ?_, ?_⟩
      · simp only [hs_def]; rw [inst_eq hσ h (by simp), ha]
      · simp only [hs_def]; rw [hl]
        apply List.map_congr_left
        intro b hb
        exact inst_eq hσ h (List.mem_cons_of_mem _ hb)
    have hsinfo : s.1.length = (vars Q).length ∧ ∀ c ∈ s.1, c = 0 ∨ InDom D c := by
      refine ⟨by simp [s, hs], fun c hc' => ?_⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hc'
      split_ifs with hy
      · right
        obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.1 hy
        have hmem : h y ∈ (b.inst h).args := List.mem_map_of_mem hyb
        rcases List.mem_cons.1 hb with rfl | hb
        · rw [← ha] at hmem
          exact hbase.2.2 _ hmem
        · have : b.inst h ∈ cs.map PTree.label := by rw [hl]; exact List.mem_map_of_mem hb
          obtain ⟨c, hcm, hce⟩ := List.mem_map.1 this
          rw [← hce] at hmem
          exact (inBase_label (hc c hcm)).2.2 _ hmem
      · left; rfl
    have hlin : (cs.filter fun c => isInt Q c.label).length ≤ 1 := by
      have h1 : (cs.filter fun c => isInt Q c.label).length =
          ((cs.map PTree.label).filter (isInt Q)).length := by
        rw [List.filter_map, List.length_map]; rfl
      rw [h1, hl, List.filter_map, List.length_map]
      exact Q.linear σ hσ
    have hleaf : ∀ c ∈ cs, isInt Q c.label = false → c = .node c.label [] :=
      fun c hcm hi => leaf_of_not_int (hc c hcm) hi
    by_cases hex : ∃ c0 ∈ cs, isInt Q c0.label = true
    · obtain ⟨c0, hc0, hi0⟩ := hex
      obtain ⟨w0, hw0, hb0, hv0, hch0, hinfo0⟩ := ih c0 hc0 hi0
      have hfilt := filter_eq_singleton hlin hc0 hi0
      refine ⟨s :: w0, by simp, ?_, ?_, ?_, ?_⟩
      · simp only [buildT, s, List.map_map]
        congr 1
        conv_rhs => rw [← List.map_id cs]
        apply List.map_congr_left
        intro c hcm
        simp only [Function.comp_apply, id]
        split_ifs with hi
        · have : c ∈ cs.filter fun c => isInt Q c.label := List.mem_filter.2 ⟨hcm, hi⟩
          rw [hfilt] at this
          simp only [List.mem_singleton] at this
          rw [this, hb0]
        · exact (hleaf c hcm (by simpa using hi)).symm
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hvalid
        · exact hv0 t ht
      · obtain ⟨t, r, rfl⟩ := List.exists_cons_of_ne_nil hw0
        refine ⟨?_, hch0⟩
        have : t.2.1 = c0.label := by rw [← hb0]; rfl
        simp only [s]
        rw [List.filter_map]
        have h2 : cs.filter (isInt Q ∘ PTree.label) = [c0] := hfilt
        rw [h2, this]; rfl
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hsinfo
        · exact hinfo0 t ht
    · push_neg at hex
      refine ⟨[s], by simp, ?_, by simpa using hvalid, ?_, by simpa using hsinfo⟩
      · simp only [buildT, s, List.map_map]
        congr 1
        conv_rhs => rw [← List.map_id cs]
        apply List.map_congr_left
        intro c hcm
        simp only [Function.comp_apply, id]
        have hi : isInt Q c.label = false := by simpa using hex c hcm
        rw [hi]
        exact (hleaf c hcm hi).symm
      · simp only [ChainP, s]
        rw [List.filter_eq_nil_iff]
        intro f hf
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hf
        simpa using hex c hcm

end ProofAux
