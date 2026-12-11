import Proof.Sem

/-!
# Facts about the semantics of queries

Schemas are duplicate-free, a result tuple is defined exactly on the schema,
its values occur in the graph, and named tuples listed along a schema behave
as expected.
-/

namespace GQLProof

open Problem

/-! ### Named tuples along a schema -/

theorem lookup_zip_getElem : ∀ (s : List Attr) (vals : List Value) (_ : s.Nodup)
    (hlen : vals.length = s.length) (i : ℕ) (hi : i < s.length),
      (s.zip vals).lookup s[i] = some (vals[i]'(by omega))
  | [], _, _, _, i, hi => by simp at hi
  | a :: s, [], _, h, _, _ => by simp at h
  | a :: s, w :: vals, hnd, hlen, i, hi => by
    rcases i with _ | i
    · simp
    · have hne : (a :: s)[i + 1] ≠ a := by
        intro h
        simp only [List.getElem_cons_succ] at h
        exact (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem _)
      simp only [List.zip_cons_cons, List.lookup_cons]
      have : ((a :: s)[i + 1] == a) = false := by simpa using hne
      rw [this]
      simp only [List.getElem_cons_succ]
      exact lookup_zip_getElem s vals (List.nodup_cons.mp hnd).2 (by simpa using hlen) i
        (by simpa using hi)

theorem lookup_zip_not_mem : ∀ (s : List Attr) (vals : List Value) (a : Attr), a ∉ s →
    (s.zip vals).lookup a = none
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | b :: s, w :: vals, a, ha => by
    have hne : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup_cons]
    have : (a == b) = false := by simpa using hne
    rw [this]
    exact lookup_zip_not_mem s vals a (fun h => ha (List.mem_cons_of_mem _ h))

theorem tupleOf_getElem {s : List Attr} (hnd : s.Nodup) {n : ℕ} (hn : n = s.length)
    (g : Fin n → Value) (i : ℕ) (hi : i < s.length) :
    tupleOf s (List.ofFn g) s[i] = some (g ⟨i, by omega⟩) := by
  unfold tupleOf
  rw [lookup_zip_getElem s _ hnd (by simp [hn]) i hi]
  simp

theorem tupleOf_not_mem (s : List Attr) (vals : List Value) {a : Attr} (ha : a ∉ s) :
    tupleOf s vals a = none :=
  lookup_zip_not_mem s vals a ha

theorem getElem_idxOf_nodup {s : List Attr} (hnd : s.Nodup) (i : ℕ) (hi : i < s.length) :
    s.idxOf s[i] = i := by
  have h1 : s.idxOf s[i] < s.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have h2 := List.getElem_idxOf h1
  exact (List.Nodup.getElem_inj_iff hnd).mp h2

theorem tupleOf_apply {s : List Attr} (hnd : s.Nodup) {n : ℕ} (hn : n = s.length)
    (g : Fin n → Value) (a : Attr) :
    tupleOf s (List.ofFn g) a =
      if h : s.idxOf a < n then some (g ⟨s.idxOf a, h⟩) else none := by
  split_ifs with h
  · have hi : s.idxOf a < s.length := by omega
    have := tupleOf_getElem hnd hn g _ hi
    rwa [List.getElem_idxOf hi] at this
  · exact tupleOf_not_mem s _ fun ha => h (hn ▸ List.idxOf_lt_length_iff.mpr ha)

/-- A tuple defined exactly on a duplicate-free schema is listed along it. -/
theorem eq_tupleOf {s : List Attr} (hnd : s.Nodup) (t : Tuple)
    (hdom : ∀ a, (t a).isSome ↔ a ∈ s) :
    t = tupleOf s (List.ofFn fun i : Fin s.length => (t s[(i : ℕ)]).get ((hdom _).mpr (List.getElem_mem _))) := by
  funext a
  by_cases ha : a ∈ s
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [tupleOf_getElem hnd rfl _ i hi]
    simp
  · rw [tupleOf_not_mem s _ ha]
    exact Option.not_isSome_iff_eq_none.mp fun h => ha ((hdom a).mp h)

/-! ### Schemas and result tuples -/

theorem sch_nodup : ∀ Q : Query, Q.WellFormed → Q.sch.Nodup
  | .pat _ _, _ => List.nodup_dedup _
  | .union Q₁ _, ⟨h₁, _, _⟩ => sch_nodup Q₁ h₁
  | .prod Q₁ Q₂, ⟨h₁, h₂, hd⟩ => by
      simp only [Query.sch]
      exact List.nodup_append.mpr ⟨sch_nodup Q₁ h₁, sch_nodup Q₂ h₂,
        fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
  | .diff Q₁ _, ⟨h₁, _, _⟩ => sch_nodup Q₁ h₁
  | .proj _ _, _ => List.nodup_dedup _
  | .sel _ Q, ⟨h, _⟩ => sch_nodup Q h

/-- A value occurs in the graph. -/
def InGraph (G : Graph) : Value → Prop
  | .node n => n ∈ G.nodes
  | .edge e => ∃ s t, (e, s, t) ∈ G.edges
  | .data v => ∃ o k, (o, k, v) ∈ G.props

theorem Obj.inGraph {G : Graph} {o : Obj} (h : G.IsObj o) : InGraph G o.toValue := by
  rcases o with n | e
  · exact h
  · exact h

variable {G : Graph}

theorem eval_dom : ∀ Q : Query, Q.WellFormed → ∀ t ∈ Q.eval G, ∀ a, (t a).isSome ↔ a ∈ Q.sch
  | .pat π Ω, _, t, ht, a => by
    obtain ⟨p, μ, _, hc, rfl⟩ := ht
    simp only [Query.sch, List.mem_dedup, projectOmega]
    split_ifs with ha
    · simp only [ha, iff_true]
      have := hc a ha
      rcases a with x | ⟨x, k⟩
      · obtain ⟨o, ho⟩ := this
        simp [ho]
      · obtain ⟨o, v, ho, hv⟩ := this
        simp [ho, hv]
    · simp [ha]
  | .union Q₁ Q₂, ⟨h₁, h₂, he⟩, t, ht, a => by
    rcases ht with ht | ht
    · exact eval_dom Q₁ h₁ t ht a
    · exact (eval_dom Q₂ h₂ t ht a).trans (he a).symm
  | .prod Q₁ Q₂, ⟨h₁, h₂, _⟩, t, ht, a => by
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    simp only [Query.sch, List.mem_append]
    rw [← eval_dom Q₁ h₁ t₁ ht₁ a, ← eval_dom Q₂ h₂ t₂ ht₂ a]
    rcases t₁ a with _ | v <;> simp
  | .diff Q₁ _, ⟨h₁, _, _⟩, t, ht, a => eval_dom Q₁ h₁ t ht.1 a
  | .proj xs Q, ⟨h, hxs⟩, t, ht, a => by
    obtain ⟨t', ht', rfl⟩ := ht
    simp only [Query.sch, List.mem_dedup]
    split_ifs with ha
    · simp only [ha, iff_true]
      exact (eval_dom Q h t' ht' a).mpr (hxs a ha)
    · simp [ha]
  | .sel _ Q, ⟨h, _⟩, t, ht, a => eval_dom Q h t ht.1 a

theorem eval_inGraph (hG : G.WellFormed) : ∀ Q : Query, ∀ t ∈ Q.eval G, ∀ a v, t a = some v →
    InGraph G v
  | .pat π Ω, t, ht, a, v, hv => by
    obtain ⟨p, μ, hp, _, rfl⟩ := ht
    simp only [projectOmega] at hv
    split_ifs at hv with ha
    rcases a with x | ⟨x, k⟩
    · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact Obj.inGraph (sem_obj π p μ hp x o ho)
    · obtain ⟨o, -, hv'⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv'
      exact ⟨o, k, (propOf_eq_some_iff hG o k w).mp hw⟩
  | .union Q₁ Q₂, t, ht, a, v, hv => by
    rcases ht with ht | ht
    · exact eval_inGraph hG Q₁ t ht a v hv
    · exact eval_inGraph hG Q₂ t ht a v hv
  | .prod Q₁ Q₂, t, ht, a, v, hv => by
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    simp only at hv
    rcases h : t₁ a with _ | w
    · rw [h] at hv; exact eval_inGraph hG Q₂ t₂ ht₂ a v hv
    · rw [h] at hv; cases hv; exact eval_inGraph hG Q₁ t₁ ht₁ a _ h
  | .diff Q₁ _, t, ht, a, v, hv => eval_inGraph hG Q₁ t ht.1 a v hv
  | .proj xs Q, t, ht, a, v, hv => by
    obtain ⟨t', ht', rfl⟩ := ht
    simp only at hv
    split_ifs at hv
    exact eval_inGraph hG Q t' ht' a v hv
  | .sel _ Q, t, ht, a, v, hv => eval_inGraph hG Q t ht.1 a v hv

end GQLProof
