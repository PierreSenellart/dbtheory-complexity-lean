import Proof.Unpack
import Proof.Tree

/-! # Soundness of the check: a certificate yields an unambiguous proof tree -/

namespace Proof
open Problem Problem.PTree

/-! ### List helpers -/

theorem mem_take_iff_lt {α : Type*} {l : List α} {j : ℕ} {a : α} :
    a ∈ l.take j ↔ ∃ i, ∃ h : i < l.length, i < j ∧ l[i] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_take, lt_min_iff] at hi
    exact ⟨i, hi.2, hi.1, by simp⟩
  · rintro ⟨i, hi, hij, rfl⟩
    exact ⟨i, by simp [hi, hij], by simp⟩

theorem getD_zipAdd {v w : List ℕ} (h : v.length = w.length) (t : ℕ) :
    (zipAdd v w).getD t 0 = v.getD t 0 + w.getD t 0 := by
  induction v generalizing w t with
  | nil => cases w <;> simp_all [zipAdd]
  | cons a v ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases t with
      | zero => simp [zipAdd]
      | succ t => have := ih h t; simp_all [zipAdd]

theorem length_zipAdd {v w : List ℕ} : (zipAdd v w).length = min v.length w.length := by
  simp [zipAdd]

theorem sumBody_spec {m : ℕ} {g : Atom → List ℕ} :
    ∀ (body : List Atom), (∀ a ∈ body, (g a).length = m) →
      (sumBody m g body).length = m ∧
        ∀ t, (sumBody m g body).getD t 0 = (body.map fun a => (g a).getD t 0).sum
  | [], _ => by
    refine ⟨by simp [sumBody], fun t => ?_⟩
    simp only [sumBody, List.map_nil, List.sum_nil]
    rw [List.getD_eq_getElem?_getD]
    by_cases ht : t < m <;> simp [ht]
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := sumBody_spec as fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    refine ⟨by simp [sumBody, length_zipAdd, h1, ha], fun t => ?_⟩
    simp only [sumBody, List.map_cons, List.sum_cons]
    rw [getD_zipAdd (by rw [ha, h1]), h2]

/-! ### Unfolding a certificate -/

section Build
variable (prog : Program)

/-- The body of the rule with code `code` (`k + 1` for rule `k`). -/
def ruleBody (code : ℕ) : List Atom := ((prog.rules[code - 1]?).map Rule.body).getD []

/-- The tree described by a certificate, unfolded `n` times. -/
def build (ents : List Entry) : ℕ → RFact → Problem.PTree
  | 0, f => .node (ofRaw f) []
  | n + 1, f =>
    match ents.find? (fun e => decide (e.1 = f)) with
    | none => .node (ofRaw f) []
    | some e =>
      if e.2.1 = 0 then .node (ofRaw f) []
      else .node (ofRaw f) ((ruleBody prog e.2.1).map fun a => build ents n (rground e.2.2.1 a))

theorem label_build (ents : List Entry) (n : ℕ) (f : RFact) :
    (build prog ents n f).label = ofRaw f := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [build]
    split
    · rfl
    · split <;> rfl

end Build

theorem eq_of_nodup {ents : List Entry} (hnd : (ents.map Prod.fst).Nodup) {i j : ℕ}
    (hi : i < ents.length) (hj : j < ents.length) (h : ents[i].1 = ents[j].1) : i = j :=
  (hnd.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simpa using h)

theorem find?_of_nodup {ents : List Entry} (hnd : (ents.map Prod.fst).Nodup) {j : ℕ}
    (hj : j < ents.length) :
    ents.find? (fun e => decide (e.1 = ents[j].1)) = some ents[j] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, j, hj, rfl, fun i hij => ?_⟩
  have hi : i < ents.length := lt_trans hij hj
  have : ents[i].1 ≠ ents[j].1 := fun h => absurd (eq_of_nodup hnd hi hj h) (ne_of_lt hij)
  simpa using this

theorem vOf_eq (ents : List Entry) (c : RFact) :
    vOf ents c = ((ents.find? fun e => decide (e.1 = c)).map fun e => e.2.2.2).getD [] := by
  unfold vOf
  rw [List.headD_eq_head?_getD, List.head?_map, List.head?_filter]

theorem vOf_of_nodup {ents : List Entry} (hnd : (ents.map Prod.fst).Nodup) {j : ℕ}
    (hj : j < ents.length) : vOf ents ents[j].1 = ents[j].2.2.2 := by
  rw [vOf_eq, find?_of_nodup hnd hj]; rfl


/-! ### Unpacking the check -/

section Unpack
variable {prog : Program} {R : ℕ}

theorem ruleOK_iff {x : View} {ents : List Entry} {j : ℕ} {e : Entry} {r : Rule} :
    ruleOK x ents j e r = true ↔ rground e.2.2.1 r.head = e.1 ∧
      (∀ a ∈ r.body, ∃ e' ∈ ents.take j, e'.1 = rground e.2.2.1 a) ∧
      e.2.2.2 = sumBody x.2.2.length (fun a => vOf ents (rground e.2.2.1 a)) r.body := by
  simp only [ruleOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  tauto

theorem leafOK_iff {x : View} {e : Entry} :
    leafOK x e = true ↔ e.1 ∈ x.1 ∧ (∃ q ∈ x.2.2, q.1 = e.1) ∧
      e.2.2.2 = x.2.2.map fun q => if q.1 = e.1 then 1 else 0 := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  tauto

theorem rules_any_iff {x : View} {ents : List Entry} {j : ℕ} {e : Entry} :
    (prog.rules.zipIdx.any fun ri => decide (e.2.1 = ri.2 + 1) && ruleOK x ents j e ri.1) = true ↔
      ∃ r, prog.rules[e.2.1 - 1]? = some r ∧ e.2.1 ≠ 0 ∧ ruleOK x ents j e r = true := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r, k⟩, hmem, hk, hr⟩
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    simp only at hk hmem hr
    exact ⟨r, by rw [hk]; simpa using hmem, by omega, hr⟩
  · rintro ⟨r, hr, hne, hok⟩
    refine ⟨⟨r, e.2.1 - 1⟩, ?_, by simp only; omega, hok⟩
    rw [List.mem_zipIdx_iff_getElem?]
    exact hr

theorem entOK_iff {x : View} {ents : List Entry} {e : Entry} {j : ℕ} :
    entOK prog x ents (e, j) = true ↔
      (e.1.1, e.1.2.length) ∈ schAr prog ∧ (∀ c ∈ e.1.2, inDom x.1 c = true) ∧
      e.2.2.2.length = x.2.2.length ∧
      ((e.2.1 = 0 ∧ leafOK x e = true) ∨
        ∃ r, prog.rules[e.2.1 - 1]? = some r ∧ e.2.1 ≠ 0 ∧ ruleOK x ents j e r = true) := by
  rw [← rules_any_iff]
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  tauto

theorem nodupB_iff {ents : List Entry} : nodupB ents = true ↔ (ents.map Prod.fst).Nodup := by
  simp only [nodupB, List.all_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  constructor
  · intro h
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    have := h (ents[j], j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hj]) ents[i]
      (mem_take_iff_lt.2 ⟨i, hi, hij, rfl⟩)
    simpa using this
  · intro hnd p hp e' he' heq
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
    obtain ⟨hlt, hpe⟩ := hp
    obtain ⟨i, hi, hij, rfl⟩ := mem_take_iff_lt.1 he'
    have := eq_of_nodup hnd hi hlt (by rw [heq, hpe])
    omega

theorem rootB_iff {x : View} {ents : List Entry} :
    rootB R x ents = true ↔ ∃ e ∈ ents, e.1 = (R, x.2.1) ∧ e.2.2.2 = x.2.2.map Prod.snd := by
  simp [rootB]

theorem check_iff {y : View × List Entry} :
    check prog R y = true ↔ validB prog R y.1 = true ∧ (y.2.map Prod.fst).Nodup ∧
      (∀ j (hj : j < y.2.length), entOK prog y.1 y.2 (y.2[j], j) = true) ∧
      rootB R y.1 y.2 = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, nodupB_iff]
  have : (∀ p ∈ y.2.zipIdx, entOK prog y.1 y.2 p = true) ↔
      ∀ j (hj : j < y.2.length), entOK prog y.1 y.2 (y.2[j], j) = true := by
    constructor
    · intro h j hj; exact h _ (by rw [List.mem_zipIdx_iff_getElem?]; simp [hj])
    · intro h p hp
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
      obtain ⟨hlt, hpe⟩ := hp
      have := h p.2 hlt
      rwa [hpe] at this
  rw [this]; tauto

end Unpack


/-! ### The unfolded tree -/

section Main
variable {prog : Program} {x : View} {ents : List Entry}
  (hnd : (ents.map Prod.fst).Nodup)
  (hok : ∀ j (hj : j < ents.length), entOK prog x ents (ents[j], j) = true)
include hnd hok

omit hnd in
theorem entry_cases (j : ℕ) (hj : j < ents.length) :
    (ents[j].2.1 = 0 ∧ leafOK x ents[j] = true) ∨
    ∃ r ∈ prog.rules, ruleBody prog ents[j].2.1 = r.body ∧ ents[j].2.1 ≠ 0 ∧
      rground ents[j].2.2.1 r.head = ents[j].1 ∧
      (∀ a ∈ r.body, ∃ i, ∃ hi : i < ents.length, i < j ∧ ents[i].1 = rground ents[j].2.2.1 a) ∧
      ents[j].2.2.2 = sumBody x.2.2.length (fun a => vOf ents (rground ents[j].2.2.1 a)) r.body := by
  obtain ⟨-, -, -, h | ⟨r, hr, hne, hrule⟩⟩ := entOK_iff.1 (hok j hj)
  · exact Or.inl h
  · right
    obtain ⟨h1, h2, h3⟩ := ruleOK_iff.1 hrule
    refine ⟨r, List.mem_of_getElem? hr, by simp [ruleBody, hr], hne, h1, fun a ha => ?_, h3⟩
    obtain ⟨e', he', heq⟩ := h2 a ha
    obtain ⟨i, hi, hij, rfl⟩ := mem_take_iff_lt.1 he'
    exact ⟨i, hi, hij, heq⟩

theorem build_stable : ∀ j (hj : j < ents.length) (n m : ℕ), j < n → j < m →
    build prog ents n ents[j].1 = build prog ents m ents[j].1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj n m hn hm
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [build, find?_of_nodup hnd hj]
  rcases entry_cases hok j hj with ⟨h0, -⟩ | ⟨r, -, hb, hne, -, hch, -⟩
  · simp [h0]
  · simp only [hne, ite_false, hb]
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨i, hi, hij, hia⟩ := hch a ha
    rw [← hia]
    exact ih i hij hi n m (by omega) (by omega)

theorem build_eq (j : ℕ) (hj : j < ents.length) :
    build prog ents ents.length ents[j].1 = .node (ofRaw ents[j].1)
      (if ents[j].2.1 = 0 then [] else
        (ruleBody prog ents[j].2.1).map fun a => build prog ents ents.length (rground ents[j].2.2.1 a)) := by
  obtain ⟨N, hN⟩ : ∃ N, ents.length = N + 1 := ⟨ents.length - 1, by omega⟩
  conv_lhs => rw [hN]
  simp only [build, find?_of_nodup hnd hj]
  rcases entry_cases hok j hj with ⟨h0, -⟩ | ⟨r, -, hb, hne, -, hch, -⟩
  · simp [h0]
  · simp only [hne, ite_false, hb]
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨i, hi, hij, hia⟩ := hch a ha
    rw [← hia]
    exact build_stable hnd hok i hi N _ (by omega) (by omega)

theorem subtree_build {t S : Problem.PTree} (h : IsSubtree t S) :
    ∀ j (hj : j < ents.length), t = build prog ents ents.length ents[j].1 →
      ∃ i, ∃ hi : i < ents.length, S = build prog ents ents.length ents[i].1 := by
  induction h with
  | refl => intro j hj ht; exact ⟨j, hj, ht⟩
  | child a cs c t hc _ ih =>
    intro j hj ht
    rw [build_eq hnd hok j hj] at ht
    simp only [PTree.node.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    split_ifs at hc with h0
    · simp at hc
    · rcases entry_cases hok j hj with ⟨h0', -⟩ | ⟨r, -, hb, -, -, hch, -⟩
      · exact absurd h0' h0
      rw [hb, List.mem_map] at hc
      obtain ⟨a', ha', rfl⟩ := hc
      obtain ⟨i, hi, -, hia⟩ := hch a' ha'
      exact ih i hi (by rw [hia])

theorem localOK_build (hwf : prog.WellFormed) {D : Finset Fact} (hx : x.1 = dbView D)
    (j : ℕ) (hj : j < ents.length) :
    LocalOK prog D (build prog ents ents.length ents[j].1) := by
  obtain ⟨hsch, hdom, -, -⟩ := entOK_iff.1 (hok j hj)
  rw [build_eq hnd hok j hj]
  refine ⟨⟨(factOverSch_iff _).2 hsch, fun c hc => ?_⟩, fun hnil => ?_, fun hne => ?_⟩
  · have := hdom c hc
    rwa [hx, inDom_iff] at this
  · rcases entry_cases hok j hj with ⟨-, hleaf⟩ | ⟨r, hr, hb, hne, -, -, -⟩
    · have := (leafOK_iff.1 hleaf).1
      rw [hx, mem_dbView] at this
      exact this
    · simp only [PTree.children, hne, ite_false, hb, List.map_eq_nil_iff] at hnil
      exact absurd hnil (hwf.2 r hr).1
  · rcases entry_cases hok j hj with ⟨h0, -⟩ | ⟨r, hr, hb, hne', hhead, -, -⟩
    · simp [PTree.children, h0] at hne
    · refine ⟨r, hr, fun v => ents[j].2.2.1.getD v 0, ?_, ?_⟩
      · simp only [PTree.label]
        rw [← hhead]; rfl
      · simp only [PTree.children, hne', ite_false, hb, List.map_map]
        apply List.Perm.of_eq
        apply List.map_congr_left
        intro a _
        simp only [Function.comp_apply, label_build]
        rfl

theorem leafCount_build (hwf : prog.WellFormed) : ∀ j (hj : j < ents.length),
    (∀ t (ht : t < x.2.2.length),
      (build prog ents ents.length ents[j].1).leafCount (ofRaw x.2.2[t].1) = ents[j].2.2.2.getD t 0) ∧
    (∀ α, (build prog ents ents.length ents[j].1).leafCount α ≠ 0 → ∃ q ∈ x.2.2, ofRaw q.1 = α) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rw [build_eq hnd hok j hj]
  rcases entry_cases hok j hj with ⟨h0, hleaf⟩ | ⟨r, hr, hb, hne, -, hch, hv⟩
  · obtain ⟨-, ⟨q, hq, hqf⟩, hv⟩ := leafOK_iff.1 hleaf
    simp only [h0, ite_true]
    refine ⟨fun t ht => ?_, fun α hα => ?_⟩
    · rw [Proof.PTree.leafCount_node_nil, hv, List.getD_eq_getElem _ _ (by simpa using ht)]
      simp only [List.getElem_map]
      by_cases h : x.2.2[t].1 = ents[j].1
      · simp [h]
      · have : ofRaw x.2.2[t].1 ≠ ofRaw ents[j].1 := fun h' => h (by
          rw [← raw_ofRaw x.2.2[t].1, h', raw_ofRaw])
        simp [h, this]
    · rw [Proof.PTree.leafCount_node_nil] at hα
      split_ifs at hα with h
      · exact ⟨q, hq, by rw [hqf, h]⟩
      · exact absurd rfl hα
  · have hbody : r.body ≠ [] := (hwf.2 r hr).1
    have hcs : (ruleBody prog ents[j].2.1).map
        (fun a => build prog ents ents.length (rground ents[j].2.2.1 a)) ≠ [] := by
      rw [hb]; simpa using hbody
    simp only [hne, ite_false]
    have hcount : ∀ α, (PTree.node (ofRaw ents[j].1) ((ruleBody prog ents[j].2.1).map
        (fun a => build prog ents ents.length (rground ents[j].2.2.1 a)))).leafCount α =
        (r.body.map fun a => (build prog ents ents.length (rground ents[j].2.2.1 a)).leafCount α).sum := by
      intro α
      rw [Proof.PTree.leafCount_node_of_ne hcs, hb, List.map_map]
      rfl
    refine ⟨fun t ht => ?_, fun α hα => ?_⟩
    · rw [hcount, hv]
      have hlen : ∀ a ∈ r.body, (vOf ents (rground ents[j].2.2.1 a)).length = x.2.2.length := by
        intro a ha
        obtain ⟨i, hi, -, hia⟩ := hch a ha
        rw [← hia, vOf_of_nodup hnd hi]
        exact (entOK_iff.1 (hok i hi)).2.2.1
      rw [(sumBody_spec r.body hlen).2 t]
      congr 1
      apply List.map_congr_left
      intro a ha
      obtain ⟨i, hi, hij, hia⟩ := hch a ha
      rw [← hia, vOf_of_nodup hnd hi]
      exact (ih i hij hi).1 t ht
    · rw [hcount] at hα
      obtain ⟨n, hn, hn0⟩ : ∃ n ∈ (r.body.map fun a =>
          (build prog ents ents.length (rground ents[j].2.2.1 a)).leafCount α), n ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hα (List.sum_eq_zero hcon)
      rw [List.mem_map] at hn
      obtain ⟨a, ha, rfl⟩ := hn
      obtain ⟨i, hi, hij, hia⟩ := hch a ha
      rw [← hia] at hn0
      exact (ih i hij hi).2 α hn0

end Main

/-! ### Soundness -/

theorem sound (q : Param) (i : Instance) (ents : List Entry) (h : checkI q (i, ents) = true) :
    IsYes q i := by
  obtain ⟨hv, hnd, hok, hroot⟩ := check_iff.1 h
  simp only at hv hnd hok hroot
  refine ⟨(validB_iff q i).1 hv, ?_⟩
  obtain ⟨e, he, he1, he2⟩ := rootB_iff.1 hroot
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
  have hwf := q.wf.1
  refine ⟨build q.query.program ents ents.length ents[j].1, ⟨⟨?_, fun S hS => ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [label_build, he1]; rfl
  · obtain ⟨k, hk, rfl⟩ := subtree_build hnd hok hS j hj rfl
    exact localOK_build hnd hok hwf rfl k hk
  · intro S₁ S₂ h₁ h₂ hl
    obtain ⟨k₁, hk₁, rfl⟩ := subtree_build hnd hok h₁ j hj rfl
    obtain ⟨k₂, hk₂, rfl⟩ := subtree_build hnd hok h₂ j hj rfl
    rw [label_build, label_build] at hl
    have : ents[k₁].1 = ents[k₂].1 := by rw [← raw_ofRaw ents[k₁].1, hl, raw_ofRaw]
    rw [this]
    exact PTree.Iso.refl _
  · intro p hp
    have hmem : rawPair p ∈ (view i).2.2 := mem_bagView.2 (by simpa [rawPair] using hp)
    obtain ⟨t, ht, hpt⟩ := List.mem_iff_getElem.1 hmem
    have := (leafCount_build hnd hok hwf j hj).1 t ht
    rw [hpt] at this
    simp only [rawPair, ofRaw_raw] at this
    rw [this, he2, List.getD_eq_getElem _ _ (by simpa using ht)]
    simp [hpt, rawPair]
  · intro α hα
    obtain ⟨q', hq', rfl⟩ := (leafCount_build hnd hok hwf j hj).2 α hα
    exact ⟨q'.2, mem_bagView.1 hq'⟩

end Proof
