import Proof.Mem.Defs

/-!
# Membership in PSPACE: the semantics of game states

`WinP L B P`: the facts of `L` have proof trees avoiding `P` (non-recursive, no node labeled in
`P`), whose leaves, all in the bag, have the multiplicities `B` (aligned with `bf a`).
-/

namespace Mem

open Problem

variable (Q : Param) (a : Instance)

noncomputable def cnts (lv : List Fact) : List ℕ := (bf a).map fun f => lv.count f

def WinP (L : List Fact) (B : List ℕ) (P : List Fact) : Prop :=
  ∃ ts : List PTree, ts.map PTree.label = L ∧ (∀ t ∈ ts, IsProofTree Q a.db t ∧ Avoid P t) ∧
    (∀ f ∈ (ts.map PTree.leaves).flatten, f ∈ bf a) ∧ B = cnts a (ts.map PTree.leaves).flatten

/-! ### The extensional predicates -/

theorem mem_preds_iff {p : ℕ} : p ∈ preds Q ↔ ∃ n, HasArity Q p n := by
  simp only [preds, List.mem_dedup, List.mem_flatMap, List.mem_map, mem_rl, HasArity]
  constructor
  · rintro ⟨σ, hσ, b, hb, rfl⟩; exact ⟨_, σ, hσ, b, hb, rfl, rfl⟩
  · rintro ⟨n, σ, hσ, b, hb, rfl, -⟩; exact ⟨σ, hσ, b, hb, rfl⟩

theorem mem_heads_iff {p : ℕ} : p ∈ heads Q ↔ IsIdb Q p := by
  simp only [heads, List.mem_map, mem_rl, IsIdb]

theorem mem_edbL_iff {p : ℕ} : p ∈ edbL Q ↔ IsEdb Q p := by
  simp only [edbL, List.mem_filter, decide_eq_true_eq, mem_preds_iff, mem_heads_iff, IsEdb]

theorem mem_rv {σ : Rule} {v : ℕ} : v ∈ rv σ ↔ ∃ b ∈ σ.atoms, v ∈ b.vars := by
  simp [rv]

/-! ### Data of a well-formed instance -/

theorem mem_bagL {p : Fact × ℕ} : p ∈ bagL a ↔ p ∈ a.bag := mem_elems _ _ _
theorem mem_dbL {f : Fact} : f ∈ dbL a ↔ f ∈ a.db := mem_elems _ _ _

theorem mem_bf {f : Fact} : f ∈ bf a ↔ ∃ k, (f, k) ∈ a.bag := by
  simp [bf, mem_bagL]

theorem mem_domL {c : ℕ} : c ∈ domL a ↔ InDom a.db c := by
  simp [domL, mem_dbL, InDom]

theorem cnts_nil : cnts a [] = (bf a).map fun _ => 0 := by simp [cnts]

theorem cnts_append (l1 l2 : List Fact) :
    cnts a (l1 ++ l2) = List.zipWith (· + ·) (cnts a l1) (cnts a l2) := by
  simp [cnts, List.zipWith_map, List.count_append]

theorem length_cnts (l : List Fact) : (cnts a l).length = (bf a).length := by simp [cnts]

/-! ### The cases of a round -/

theorem winP_nil (B : List ℕ) (P : List Fact) (hB : B.length = (bf a).length) :
    WinP Q a [] B P ↔ B.all (· == 0) = true := by
  constructor
  · rintro ⟨ts, hts, -, -, rfl⟩
    rw [List.map_eq_nil_iff] at hts
    subst hts
    simp [cnts]
  · intro h
    refine ⟨[], rfl, by simp, by simp, ?_⟩
    simp only [List.map_nil, List.flatten_nil, cnts_nil]
    apply List.ext_getElem (by simp [hB])
    intro j h1 h2
    simp only [List.all_eq_true, beq_iff_eq] at h
    simp [h _ (List.getElem_mem h1)]

/-- The tree of a fact `IsEdb` is a leaf. -/
theorem leaf_of_isEdb {t : PTree} (ht : IsProofTree Q a.db t) (he : IsEdb Q t.label.pred) :
    t = .node t.label [] := by
  obtain ⟨b, cs⟩ := t
  rcases ht.inv with ⟨rfl, -⟩ | ⟨-, -, σ, hσ, g, hbg, -, -⟩
  · rfl
  · exact absurd ⟨σ, hσ, by simp [hbg, RAtom.inst]⟩ he.2

theorem winP_edb (hwf : WellFormed Q a) (β : Fact) (B : List ℕ) (P : List Fact)
    (he : IsEdb Q β.pred) (hβP : β ∉ P) :
    WinP Q a [β] B P ↔ β ∈ bf a ∧ B = ind (bf a) β := by
  have hind : cnts a [β] = ind (bf a) β := by
    simp only [cnts, ind, List.count_singleton']
    apply List.map_congr_left; intro f _; by_cases h : f = β
    · subst h; simp
    · simp [h, Ne.symm h]
  constructor
  · rintro ⟨ts, hts, hval, hbf, rfl⟩
    obtain ⟨t, rfl, rfl⟩ : ∃ t, ts = [t] ∧ t.label = β := by
      match ts, hts with
      | [t], h => exact ⟨t, rfl, by simpa using h⟩
    have := leaf_of_isEdb Q a (hval t (by simp)).1 he
    rw [this] at hbf ⊢
    simp only [List.map_cons, List.map_nil, PTree.leaves_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil] at hbf ⊢
    exact ⟨hbf _ (by simp), hind⟩
  · rintro ⟨hbf, rfl⟩
    obtain ⟨k, hk⟩ := (mem_bf a).1 hbf
    have hD : β ∈ a.db := (hwf.2.2.2.1 _ hk).1
    have hbase : InBase Q a.db β := ⟨(hwf.1 β hD).2, fun c hc => ⟨β, hD, hc⟩⟩
    refine ⟨[.node β []], rfl, ?_, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨IsProofTree.leaf β hbase hD, Avoid.of_children hβP (by simp)⟩
    · simp [hbf]
    · simp [hind]

theorem winP_split (β γ : Fact) (rest : List Fact) (B : List ℕ) (P : List Fact)
    (hB : B.length = (bf a).length) :
    WinP Q a (β :: γ :: rest) B P ↔ ∃ B1 : List ℕ, B1.length = (bf a).length ∧
      (B1.zip B).all (fun u => decide (u.1 ≤ u.2)) = true ∧ WinP Q a [β] B1 P ∧
        WinP Q a (γ :: rest) (List.zipWith (· - ·) B B1) P := by
  constructor
  · rintro ⟨ts, hts, hval, hbf, rfl⟩
    obtain ⟨t, ts', rfl, ht, hts'⟩ : ∃ t ts', ts = t :: ts' ∧ t.label = β ∧
        ts'.map PTree.label = γ :: rest := by
      match ts, hts with
      | t :: ts', h => simp only [List.map_cons, List.cons.injEq] at h; exact ⟨t, ts', rfl, h.1, h.2⟩
    simp only [List.map_cons, List.flatten_cons, List.mem_append] at hbf
    refine ⟨cnts a t.leaves, length_cnts _ _, ?_, ⟨[t], by simp [ht], ?_, ?_, by simp⟩,
      ⟨ts', hts', ?_, ?_, ?_⟩⟩
    · simp only [List.map_cons, List.flatten_cons, cnts_append, List.all_eq_true]
      intro u hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      simp
    · simp only [List.mem_singleton, forall_eq]; exact hval t (by simp)
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact fun f hf => hbf f (Or.inl hf)
    · exact fun t' ht' => hval t' (by simp [ht'])
    · exact fun f hf => hbf f (Or.inr hf)
    · simp only [List.map_cons, List.flatten_cons, cnts_append]
      apply List.ext_getElem (by simp [length_cnts])
      intro j h1 h2
      simp
  · rintro ⟨B1, hB1, hle, ⟨ts1, hts1, hval1, hbf1, rfl⟩, ⟨ts2, hts2, hval2, hbf2, hB2⟩⟩
    obtain ⟨t, rfl, ht⟩ : ∃ t, ts1 = [t] ∧ t.label = β := by
      match ts1, hts1 with
      | [t], h => exact ⟨t, rfl, by simpa using h⟩
    refine ⟨t :: ts2, by simp [ht, hts2], ?_, ?_, ?_⟩
    · intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact hval1 _ (by simp)
      · exact hval2 t' ht'
    · intro f hf
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hf
      rcases hf with hf | hf
      · exact hbf1 f (by simpa using hf)
      · exact hbf2 f hf
    · simp only [List.map_cons, List.flatten_cons, cnts_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hle hB2
      rw [← hB2]
      apply List.ext_getElem (by simp [hB, length_cnts])
      intro j h1 h2
      have hj : j < (cnts a t.leaves).length := by simp [length_cnts] at h2 ⊢; omega
      have := List.all_eq_true.1 hle ((cnts a t.leaves)[j], B[j])
        (List.mem_iff_getElem.2 ⟨j, by simp [length_cnts, hB]; simp [length_cnts] at h2; omega,
          by simp⟩)
      simp only [decide_eq_true_eq] at this
      simp only [List.getElem_zipWith]
      omega

theorem winP_expand (hwf : WellFormed Q a) (β : Fact) (B : List ℕ) (P : List Fact)
    (he : ¬ IsEdb Q β.pred) (hβP : β ∉ P) (hβb : InBase Q a.db β) :
    WinP Q a [β] B P ↔ ∃ σ ∈ Q.program, ∃ h : ℕ → ℕ, (∀ v ∈ rv σ, h v ∈ domL a) ∧
      σ.head.inst h = β ∧ (∀ f ∈ σ.body.map (RAtom.inst h), f ∉ β :: P) ∧
      WinP Q a (σ.body.map (RAtom.inst h)) B (β :: P) := by
  constructor
  · rintro ⟨ts, hts, hval, hbf, rfl⟩
    obtain ⟨t, rfl, rfl⟩ : ∃ t, ts = [t] ∧ t.label = β := by
      match ts, hts with
      | [t], h => exact ⟨t, rfl, by simpa using h⟩
    obtain ⟨hT, hav⟩ := hval t (by simp)
    obtain ⟨b, cs⟩ := t
    rcases hT.inv with ⟨rfl, hD, -⟩ | ⟨hne, -, σ, hσ, g, hbg, hcs, hc⟩
    · exact absurd (hwf.1 _ hD).1 he
    · refine ⟨σ, hσ, g, ?_, hbg.symm, ?_, cs, hcs, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨at', hat, hv⟩ := (mem_rv).1 hv
        have hbody : ∃ c ∈ σ.body, v ∈ c.vars := by
          rcases List.mem_cons.1 hat with rfl | hat
          · exact Q.safe σ hσ v hv
          · exact ⟨at', hat, hv⟩
        obtain ⟨c, hc', hvc⟩ := hbody
        have hmem : c.inst g ∈ cs.map PTree.label := by rw [hcs]; exact List.mem_map_of_mem hc'
        obtain ⟨t', ht', hlab⟩ := List.mem_map.1 hmem
        have hb := (hc t' ht').inBase
        rw [hlab] at hb
        exact (mem_domL a).2 (hb.2 _ (by simp [RAtom.inst]; exact ⟨v, hvc, rfl⟩))
      · intro f hf
        rw [← hcs] at hf
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hf
        exact (hav.child ht').label_notMem
      · intro t' ht'
        exact ⟨hc t' ht', hav.child ht'⟩
      · intro f hf
        apply hbf
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, PTree.leaves_node hne]
        exact hf
      · simp [PTree.leaves_node hne]
  · rintro ⟨σ, hσ, h, -, hhead, hnot, ts, hts, hval, hbf, rfl⟩
    have hne : ts ≠ [] := by
      intro h0; subst h0
      simp only [List.map_nil] at hts
      exact Q.body_nonempty σ hσ (List.map_eq_nil_iff.1 hts.symm)
    refine ⟨[.node β ts], by simp, ?_, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      refine ⟨IsProofTree.step β ts σ h hβb hne hσ hhead.symm hts (fun t ht => (hval t ht).1),
        Avoid.of_children hβP (fun t ht => (hval t ht).2)⟩
    · simpa [PTree.leaves_node hne] using hbf
    · simp [PTree.leaves_node hne]

end Mem
