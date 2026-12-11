import Proof.Complete

/-! # The certificate has polynomial length -/

namespace Proof
open Problem Problem.PTree Turing.MultiTapeTM

theorem len_le_of_mem_encList {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  rw [Spec.length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (e a).length + 1) h)
  omega

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [Spec.length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem length_encRF (g : RFact) :
    (encRF g).length = 2 * g.1.size + 1 + (encList encNat g.2).length := by
  rw [Spec.length_encPair', Spec.length_encNat]

theorem flatMap_len_le (L : List RFact) :
    (L.flatMap (·.2)).length ≤ (encList encRF L).length := by
  rw [Spec.length_encList]
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := length_le_encList encNat g.2
    have := length_encRF g
    omega

theorem length_enc_eq (i : Instance) : (Spec.enc i).length =
    2 * (encList encRF (view i).1).length + 1 + (2 * (encList encNat (view i).2.1).length + 1 +
      (encList (encPair encRF encNat) (view i).2.2).length) := by
  rw [← encView_view]
  simp only [encView, Spec.length_encPair']

theorem size_le_of_mem_dom {i : Instance} {c : ℕ} (h : c ∈ dom i.db) :
    c.size ≤ (Spec.enc i).length := by
  obtain ⟨f, hf, hc⟩ := h
  have hg : raw f ∈ (view i).1 := mem_dbView.2 (by simpa using hf)
  have h1 := len_le_of_mem_encList encRF hg
  have h2 := len_le_of_mem_encList encNat (show c ∈ (raw f).2 from hc)
  rw [Spec.length_encNat] at h2
  have h3 := length_encRF (raw f)
  have h4 := length_enc_eq i
  omega

/-- The constants of the database, as a finite set. -/
def domF (i : Instance) : Finset ℕ := ((view i).1.flatMap (·.2)).toFinset

theorem mem_domF {i : Instance} {c : ℕ} : c ∈ domF i ↔ c ∈ dom i.db := by
  simp only [domF, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hc⟩
    exact ⟨ofRaw g, mem_dbView.1 hg, hc⟩
  · rintro ⟨f, hf, hc⟩
    exact ⟨raw f, mem_dbView.2 (by simpa using hf), hc⟩

theorem card_domF_le (i : Instance) : (domF i).card ≤ (Spec.enc i).length := by
  have h1 := List.toFinset_card_le ((view i).1.flatMap (·.2))
  have h2 := flatMap_len_le (view i).1
  have h3 := length_enc_eq i
  unfold domF; omega

theorem length_bag_le (i : Instance) : (bagView i.bag).length ≤ (Spec.enc i).length := by
  have h1 := length_le_encList (encPair encRF encNat) (view i).2.2
  have h3 := length_enc_eq i
  simp only [view] at h1 h3
  omega

/-! ### Counting the facts of `base(D, Σ)` -/

section Count
variable (prog : Program)

def aMax : ℕ := ((schAr prog).map Prod.snd).sum

theorem le_aMax {P a : ℕ} (h : (P, a) ∈ schAr prog) : a ≤ aMax prog :=
  List.le_sum_of_mem (List.mem_map.2 ⟨(P, a), h, rfl⟩)

/-- Raw facts over `sch(Σ)` with constants from `s`. -/
def baseSet (s : Finset ℕ) : Finset RFact :=
  (schAr prog).toFinset.biUnion fun pa =>
    (Fintype.piFinset fun _ : Fin pa.2 => s).image fun g => (pa.1, List.ofFn g)

theorem mem_baseSet {s : Finset ℕ} {g : RFact} (h1 : (g.1, g.2.length) ∈ schAr prog)
    (h2 : ∀ c ∈ g.2, c ∈ s) : g ∈ baseSet prog s := by
  simp only [baseSet, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image,
    Fintype.mem_piFinset]
  refine ⟨_, h1, fun k => g.2[k], fun k => h2 _ (List.getElem_mem _), ?_⟩
  simp

theorem card_baseSet_le (s : Finset ℕ) :
    (baseSet prog s).card ≤ (schAr prog).length * (s.card + 1) ^ aMax prog := by
  unfold baseSet
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ pa ∈ (schAr prog).toFinset,
        ((Fintype.piFinset fun _ : Fin pa.2 => s).image fun g => (pa.1, List.ofFn g)).card
      ≤ ∑ pa ∈ (schAr prog).toFinset, (s.card + 1) ^ aMax prog := by
        apply Finset.sum_le_sum
        intro pa hpa
        refine Finset.card_image_le.trans ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc s.card ^ pa.2 ≤ (s.card + 1) ^ pa.2 := Nat.pow_le_pow_left (by omega) _
          _ ≤ (s.card + 1) ^ aMax prog := Nat.pow_le_pow_right (by omega)
              (le_aMax prog (P := pa.1) (by simpa using hpa))
    _ = (schAr prog).toFinset.card * (s.card + 1) ^ aMax prog := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le _)

end Count

theorem encList_len_le {α : Type} (e : α ↪ List Bool) {l : List α} {s : ℕ}
    (h : ∀ a ∈ l, (e a).length ≤ s) : (encList e l).length ≤ l.length * (2 * s + 1) := by
  rw [Spec.length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

theorem encNatList_len_le {l : List ℕ} {s : ℕ} (h : ∀ c ∈ l, c.size ≤ s) :
    (encList encNat l).length ≤ l.length * (2 * s + 1) :=
  encList_len_le encNat fun c hc => by rw [Spec.length_encNat]; exact h c hc

theorem size_le_self' (k : ℕ) : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self

/-- The arithmetic of the final bound. -/
theorem final_arith (n N nS A K Bb E0 : ℕ) (hN : N ≤ nS * (n + 1) ^ A)
    (hE : E0 ≤ K * (n + 1) + 2 * Bb * (n + 1) * N) :
    N * (2 * E0 + 1) ≤ ((2 * K + 1) * nS + 4 * Bb * nS ^ 2) * (n + 1) ^ (2 * A + 1) := by
  set M := n + 1 with hM
  set X := M ^ A with hX
  have hM1 : 1 ≤ M := by omega
  have h1 : 2 * E0 + 1 ≤ (2 * K + 1) * M + 4 * Bb * M * N := by nlinarith
  have h2 : N * (2 * E0 + 1) ≤ (nS * X) * ((2 * K + 1) * M + 4 * Bb * M * (nS * X)) := by
    calc N * (2 * E0 + 1) ≤ N * ((2 * K + 1) * M + 4 * Bb * M * N) := Nat.mul_le_mul_left _ h1
      _ ≤ (nS * X) * ((2 * K + 1) * M + 4 * Bb * M * (nS * X)) := by
        apply Nat.mul_le_mul hN
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_left _ hN
  have h3 : X * M ≤ M ^ (2 * A + 1) := by
    rw [hX, ← pow_succ]; exact Nat.pow_le_pow_right hM1 (by omega)
  have h4 : M * X ^ 2 = M ^ (2 * A + 1) := by
    rw [hX, ← pow_mul, pow_succ]; ring_nf
  calc N * (2 * E0 + 1) ≤ (nS * X) * ((2 * K + 1) * M + 4 * Bb * M * (nS * X)) := h2
    _ = (2 * K + 1) * nS * (X * M) + 4 * Bb * nS ^ 2 * (M * X ^ 2) := by ring
    _ ≤ (2 * K + 1) * nS * M ^ (2 * A + 1) + 4 * Bb * nS ^ 2 * M ^ (2 * A + 1) := by
        rw [h4]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _
    _ = _ := by ring

section CertBound
variable (prog : Program)

def bodyBound : ℕ := (prog.rules.map fun r => r.body.length).sum + 1

theorem body_lt {r : Rule} (hr : r ∈ prog.rules) : r.body.length < bodyBound prog := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : Rule => r.body.length) hr)
  unfold bodyBound; omega

def pMax : ℕ := ((schAr prog).map fun pa => pa.1.size).sum

theorem size_le_pMax {P a : ℕ} (h : (P, a) ∈ schAr prog) : P.size ≤ pMax prog :=
  List.le_sum_of_mem (List.mem_map.2 ⟨(P, a), h, rfl⟩)

theorem sum_le_mul {α : Type*} (l : List α) (g : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, g a ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    nlinarith

variable {q : Param} {i : Instance} {T : Problem.PTree}
  (hT : IsUnambiguousProofTree q.query.program i.db ⟨q.query.answerPred, i.tuple⟩ T)
include hT

theorem localOK_of_label {f : Fact} (hf : f ∈ (PTree.subtrees T).map label) :
    LocalOK q.query.program i.db (ch T f) :=
  hT.1.2 _ (ch_spec T hf).1

theorem inBase_of_label {f : Fact} (hf : f ∈ (PTree.subtrees T).map label) :
    InBase q.query.program i.db f := by
  have := (localOK_of_label hT hf).1
  rwa [(ch_spec T hf).2] at this

theorem length_labelsSorted_le :
    (labelsSorted T).length ≤ (schAr q.query.program).length *
      ((domF i).card + 1) ^ aMax q.query.program := by
  have hnd : ((labelsSorted T).map raw).Nodup := (nodup_labelsSorted T).map raw_injective
  have hsub : ((labelsSorted T).map raw).toFinset ⊆ baseSet q.query.program (domF i) := by
    intro g hg
    simp only [List.mem_toFinset, List.mem_map] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    obtain ⟨hsch, hdom⟩ := inBase_of_label hT ((mem_labelsSorted T).1 hf)
    exact mem_baseSet _ ((factOverSch_iff (raw f)).1 (by simpa using hsch))
      fun c hc => mem_domF.2 (hdom c hc)
  calc (labelsSorted T).length = ((labelsSorted T).map raw).length := by simp
    _ = ((labelsSorted T).map raw).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ _ := (Finset.card_le_card hsub).trans (card_baseSet_le _ _)

theorem child_index {f : Fact} {j : ℕ} (hj : j < (labelsSorted T).length)
    (hfj : (labelsSorted T)[j] = f) {c : Problem.PTree} (hc : c ∈ (ch T f).children) :
    IsSubtree T c ∧ ∃ k, ∃ hk : k < (labelsSorted T).length, k < j ∧ (labelsSorted T)[k] = c.label := by
  have hf : f ∈ (PTree.subtrees T).map label := by
    rw [← mem_labelsSorted, ← hfj]; exact List.getElem_mem _
  have hsub := (ch_spec T hf).1
  have hcsub : IsSubtree T c := by
    apply PTree.isSubtree_trans hsub
    rw [node_eq (ch T f)]
    exact IsSubtree.child _ _ c c hc (IsSubtree.refl c)
  refine ⟨hcsub, ?_⟩
  have hcl : c.label ∈ (PTree.subtrees T).map label := label_mem_of_isSubtree hcsub
  rw [← mem_labelsSorted] at hcl
  obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.1 hcl
  refine ⟨k, hk, idx_lt_of_size_lt T hk hj ?_, hkc⟩
  rw [hkc, ← Proof.PTree.Iso.size_eq (iso_ch hT.2 hcsub), hfj, node_eq (ch T f)]
  exact PTree.size_lt_of_mem hc

theorem leaves_bound : ∀ j (hj : j < (labelsSorted T).length),
    (ch T (labelsSorted T)[j]).leaves.length ≤ bodyBound q.query.program ^ (j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  set f := (labelsSorted T)[j] with hfdef
  have hf : f ∈ (PTree.subtrees T).map label := by
    rw [← mem_labelsSorted]; exact List.getElem_mem _
  have hB : 1 ≤ bodyBound q.query.program := by unfold bodyBound; omega
  by_cases hc : (ch T f).children = []
  · rw [node_eq (ch T f), hc, Proof.PTree.leaves_node_nil]
    simpa using Nat.one_le_pow _ _ hB
  · obtain ⟨r, hr, hf', -, hperm⟩ := (localOK_of_label hT hf).2.2 hc
    rw [node_eq (ch T f), Proof.PTree.leaves_node, Proof.PTree.if_neg' hc, List.length_flatMap]
    have hlen : (ch T f).children.length = r.body.length := by
      have := hperm.length_eq; simpa using this
    calc ((ch T f).children.map fun c => c.leaves.length).sum
        ≤ (ch T f).children.length * bodyBound q.query.program ^ j := by
          apply sum_le_mul
          intro c hc'
          obtain ⟨hcsub, k, hk, hkj, hkc⟩ := child_index hT hj rfl hc'
          have h1 := (Proof.PTree.Iso.leaves_perm (iso_ch hT.2 hcsub)).length_eq
          rw [h1, ← hkc]
          exact (ih k hkj hk).trans (Nat.pow_le_pow_right hB (by omega))
      _ ≤ bodyBound q.query.program * bodyBound q.query.program ^ j := by
          rw [hlen]; exact Nat.mul_le_mul_right _ (body_lt _ hr).le
      _ = _ := by ring

omit hT in
theorem len_encEntry (e : Entry) : (encEntry e).length = 2 * (encRF e.1).length + 1 +
    (2 * e.2.1.size + 1 + (2 * (encList encNat e.2.2.1).length + 1 +
      (encList encNat e.2.2.2).length)) := by
  simp only [encEntry, Spec.length_encPair', Spec.length_encNat]

/-- The bound on one entry. -/
def eBound (prog : Program) (n N : ℕ) : ℕ :=
  2 * (2 * pMax prog + 1 + aMax prog * (2 * n + 1)) + 1 +
    (2 * prog.rules.length + 1 + (2 * (varBound prog * (2 * n + 1)) + 1 +
      n * (2 * (bodyBound prog * N + 1) + 1)))

theorem entry_bound {j : ℕ} (hj : j < (labelsSorted T).length) :
    (encEntry (entryOf q i T (labelsSorted T)[j])).length ≤
      eBound q.query.program (Spec.enc i).length (labelsSorted T).length := by
  set f := (labelsSorted T)[j] with hfdef
  set n := (Spec.enc i).length
  set N := (labelsSorted T).length
  have hf : f ∈ (PTree.subtrees T).map label := by
    rw [← mem_labelsSorted]; exact List.getElem_mem _
  obtain ⟨hsch, hdom⟩ := inBase_of_label hT hf
  have hsch' := (factOverSch_iff (raw f)).1 (by simpa using hsch)
  -- the fact
  have c1 : (encRF (raw f)).length ≤ 2 * pMax q.query.program + 1 +
      aMax q.query.program * (2 * n + 1) := by
    rw [length_encRF]
    have h1 := size_le_pMax _ hsch'
    have h2 := le_aMax _ hsch'
    have h3 : (encList encNat (raw f).2).length ≤ (raw f).2.length * (2 * n + 1) :=
      encNatList_len_le fun c hc => size_le_of_mem_dom (hdom c hc)
    have h4 : (raw f).2.length * (2 * n + 1) ≤ aMax q.query.program * (2 * n + 1) :=
      Nat.mul_le_mul_right _ (by simpa using h2)
    simp only [raw] at h1 h3 h4 ⊢
    omega
  -- the counts
  have hB : 1 ≤ bodyBound q.query.program := by unfold bodyBound; omega
  have c4 : (encList encNat (vv i T f)).length ≤ n * (2 * (bodyBound q.query.program * N + 1) + 1) := by
    refine (encNatList_len_le (s := bodyBound q.query.program * N + 1) fun x hx => ?_).trans ?_
    · simp only [vv, List.mem_map] at hx
      obtain ⟨p, -, rfl⟩ := hx
      have h1 := List.count_le_length (a := ofRaw p.1) (l := (ch T f).leaves)
      have h2 := leaves_bound hT j hj
      have h3 : bodyBound q.query.program ^ (j + 1) ≤ bodyBound q.query.program ^ N :=
        Nat.pow_le_pow_right hB (by omega)
      have h4 : bodyBound q.query.program ^ N ≤ 2 ^ (bodyBound q.query.program * N) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      apply Nat.size_le.2
      have : (ch T f).leafCount (ofRaw p.1) ≤ 2 ^ (bodyBound q.query.program * N) :=
        h1.trans (h2.trans (h3.trans h4))
      calc _ ≤ 2 ^ (bodyBound q.query.program * N) := this
        _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
    · rw [length_vv]
      exact Nat.mul_le_mul_right _ (length_bag_le i)
  unfold entryOf
  split
  · rw [len_encEntry]
    simp only [Nat.size_zero]
    have : (encList encNat ([] : List ℕ)).length = 0 := rfl
    rw [this]
    unfold eBound
    nlinarith
  · rename_i hc
    have hc' : (ch T f).children ≠ [] := by simpa using hc
    obtain ⟨hr, -, hperm⟩ := ruleData_spec q.query.program ((localOK_of_label hT hf).2.2 hc')
    set r := (ruleData q.query.program (ch T f)).1
    set hf' := (ruleData q.query.program (ch T f)).2
    rw [len_encEntry]
    have c2 : (q.query.program.rules.idxOf r + 1).size ≤ q.query.program.rules.length := by
      have := List.idxOf_lt_length_of_mem hr
      exact (size_le_self' _).trans (by omega)
    have c3 : (encList encNat (hsOf q.query.program r hf')).length ≤
        varBound q.query.program * (2 * n + 1) := by
      refine (encNatList_len_le (s := n) fun x hx => ?_).trans (by simp [hsOf])
      simp only [hsOf, List.mem_map, List.mem_range] at hx
      obtain ⟨v, -, rfl⟩ := hx
      split
      · rename_i hv
        obtain ⟨a, ha, hva⟩ := List.mem_flatMap.1 hv
        have : a.ground hf' ∈ ((ch T f).children.map label) :=
          hperm.symm.subset (List.mem_map.2 ⟨a, ha, rfl⟩)
        obtain ⟨c, hc'', hcl⟩ := List.mem_map.1 this
        obtain ⟨hcsub, -⟩ := child_index hT hj rfl hc''
        have hcb := (hT.1.2 c hcsub).1.2
        rw [hcl] at hcb
        exact size_le_of_mem_dom (hcb _ (List.mem_map_of_mem hva))
      · simp
    simp only
    unfold eBound
    nlinarith

theorem cert_bound :
    (encList encEntry (cert q i T)).length ≤
      (labelsSorted T).length * (2 * eBound q.query.program (Spec.enc i).length
        (labelsSorted T).length + 1) := by
  have := encList_len_le encEntry (l := cert q i T)
    (s := eBound q.query.program (Spec.enc i).length (labelsSorted T).length) (fun e he => by
      simp only [cert, List.mem_map] at he
      obtain ⟨f, hf, rfl⟩ := he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
      exact entry_bound hT hj)
  simpa [cert] using this

end CertBound

end Proof
