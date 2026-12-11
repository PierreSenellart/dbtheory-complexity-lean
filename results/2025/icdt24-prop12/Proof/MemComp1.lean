import Proof.MemSound

/-!
# Membership in NP: completeness, preliminaries

Addresses of nodes, inversion of the match predicates, and the segments into which a
matched sequence of children is cut.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

/-! ### Inversion of the match predicates -/

section Inv

variable {θ : Valuation}

theorem inv_nil {ps : List Pattern} {es : List (OTree ℕ)} (h : MatchesSeq θ ps es) (hp : ps = []) :
    es = [] := by
  cases h with
  | nil => rfl
  | interval => simp at hp
  | single => simp at hp

theorem inv_interval {ps cs : List Pattern} {es : List (OTree ℕ)} {Z : ℕ} (h : MatchesSeq θ ps es)
    (hp : ps = .node (.intVar Z) [] :: cs) : ∃ es', es = θ.intVal Z ++ es' ∧ MatchesSeq θ cs es' := by
  cases h with
  | nil => simp at hp
  | interval Z' cs' ds h' =>
    simp only [List.cons.injEq, OTree.node.injEq, PLabel.intVar.injEq] at hp
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hp
    exact ⟨ds, rfl, h'⟩
  | single c cs' d ds hm _ =>
    simp only [List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases hm

theorem inv_single {ps cs : List Pattern} {es : List (OTree ℕ)} {σ : Pattern}
    (h : MatchesSeq θ ps es) (hp : ps = σ :: cs) (hσ : ∀ Z, σ ≠ .node (.intVar Z) []) :
    ∃ d es', es = d :: es' ∧ Matches θ σ d ∧ MatchesSeq θ cs es' := by
  cases h with
  | nil => simp at hp
  | interval Z' cs' ds h' =>
    simp only [List.cons.injEq] at hp
    exact absurd hp.1.symm (hσ Z')
  | single c cs' d ds hm hs =>
    simp only [List.cons.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨d, ds, rfl, hm, hs⟩

theorem inv_sym {a : ℕ} {cs : List Pattern} {t : OTree ℕ} (h : Matches θ (.node (.sym a) cs) t) :
    ∃ ds, t = .node a ds ∧ MatchesSeq θ cs ds := by
  cases h with
  | sym _ _ ds h => exact ⟨ds, rfl, h⟩

theorem inv_nvar {x : ℕ} {cs : List Pattern} {t : OTree ℕ} (h : Matches θ (.node (.nodeVar x) cs) t) :
    ∃ ds, t = .node (θ.nodeVal x) ds ∧ MatchesSeq θ cs ds := by
  cases h with
  | nodeVar _ _ ds h => exact ⟨ds, rfl, h⟩

theorem inv_tvar {X : ℕ} {cs : List Pattern} {t : OTree ℕ} (h : Matches θ (.node (.treeVar X) cs) t) :
    cs = [] ∧ t = θ.treeVal X := by
  cases h with
  | treeVar => exact ⟨rfl, rfl⟩

end Inv

/-! ### Addresses -/

section Addr

variable {S : FinPresentation L}

/-- The node at an address below `x`. -/
def nodeAt (S : FinPresentation L) (x : Fin S.card) : List ℕ → Option (Fin S.card)
  | [] => some x
  | i :: p => ((kids S x)[i]?).bind fun c => nodeAt S c p

theorem nodeAt_append (x : Fin S.card) (p q : List ℕ) :
    nodeAt S x (p ++ q) = (nodeAt S x p).bind fun y => nodeAt S y q := by
  induction p generalizing x with
  | nil => simp [nodeAt]
  | cons i p ih =>
    simp only [List.cons_append, nodeAt]
    cases (kids S x)[i]? with
    | none => rfl
    | some c => simp [ih]

variable (hw : WF S)
include hw

theorem subtreeAt_tau {β : Type} (lab : Fin S.card → β) :
    ∀ (p : List ℕ) (x : Fin S.card), (tau S lab x).subtreeAt p = (nodeAt S x p).map (tau S lab)
  | [], x => rfl
  | i :: p, x => by
    rw [tau_eq hw, OTree.subtreeAt, nodeAt, List.getElem?_map]
    cases (kids S x)[i]? with
    | none => rfl
    | some c => exact subtreeAt_tau lab p c

theorem nodeAt_desc : ∀ (p : List ℕ) (x y : Fin S.card), nodeAt S x p = some y →
    Desc S x y ∧ (p ≠ [] → x < y ∧ ∃ z, Ch S z y)
  | [], x, y, h => by
    simp only [nodeAt, Option.some.injEq] at h
    subst h
    exact ⟨Relation.ReflTransGen.refl, fun h => absurd rfl h⟩
  | i :: p, x, y, h => by
    simp only [nodeAt] at h
    cases hc : (kids S x)[i]? with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      have hch : Ch S x c := (mem_kids S).mp (List.mem_of_getElem? hc)
      obtain ⟨h1, h2⟩ := nodeAt_desc p c y h
      refine ⟨Relation.ReflTransGen.head hch h1, fun _ => ⟨lt_of_lt_of_le (hw.ch_lt _ _ hch)
        (desc_le hw h1), ?_⟩⟩
      by_cases hp : p = []
      · subst hp
        simp only [nodeAt, Option.some.injEq] at h
        subst h
        exact ⟨x, hch⟩
      · exact (h2 hp).2

end Addr

/-! ### Replacement -/

theorem subtreeAt_replaceAt {α : Type} :
    ∀ (t : OTree α) (p r : List ℕ) (s : OTree α), (t.subtreeAt p).isSome →
      (t.replaceAt (p ++ r) s).subtreeAt p = (t.subtreeAt p).map fun u => u.replaceAt r s
  | t, [], r, s, _ => rfl
  | .node a cs, i :: p, r, s, h => by
    simp only [List.cons_append, OTree.replaceAt, OTree.subtreeAt] at h ⊢
    cases hc : cs[i]? with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      have hi : i < cs.length := (List.getElem?_eq_some_iff.mp hc).1
      have : (cs.mapIdx fun j c => if j = i then c.replaceAt (p ++ r) s else c)[i]? =
          some (c.replaceAt (p ++ r) s) := by
        rw [List.getElem?_mapIdx, hc]; simp
      rw [this]
      exact subtreeAt_replaceAt c p r s h

/-! ### Segments -/

section Segs

variable {S : FinPresentation L} (θ : Valuation)

/-- The number of children captured by a pattern node. -/
noncomputable def len (k : Fin S.card) : ℕ :=
  if kI S k then (θ.intVal (numOf S k)).length else 1

/-- Cutting a list of children into the segments captured by a list of pattern nodes. -/
noncomputable def segs : List (Fin S.card) → List (Fin S.card) → List (List (Fin S.card))
  | [], _ => []
  | k :: ks, ds => ds.take (len θ k) :: segs ks (ds.drop (len θ k))

theorem segs_length : ∀ (ks ds : List (Fin S.card)), (segs θ ks ds).length = ks.length
  | [], _ => rfl
  | _ :: ks, ds => by simp [segs, segs_length ks]

variable (hw : WF S)
include hw

/-- The decomposition of a matched sequence of children. -/
theorem decomp : ∀ (ks ds : List (Fin S.card)), (∀ k ∈ ks, kI S k → kids S k = []) →
    MatchesSeq θ (ks.map (tau S (plabOf S))) (ds.map (tau S (numOf S))) →
    (segs θ ks ds).flatten = ds ∧ ∀ i (hi : i < ks.length),
      (kI S ks[i] → ((segs θ ks ds)[i]'(by rw [segs_length]; exact hi)).map (tau S (numOf S)) =
        θ.intVal (numOf S ks[i])) ∧
      (¬ kI S ks[i] → ∃ c, (segs θ ks ds)[i]'(by rw [segs_length]; exact hi) = [c] ∧
        Matches θ (tau S (plabOf S) ks[i]) (tau S (numOf S) c))
  | [], ds, _, h => by
    have := inv_nil h rfl
    simp only [List.map_eq_nil_iff] at this
    subst this
    exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | k :: ks, ds, hl, h => by
    rw [List.map_cons] at h
    by_cases hI : kI S k
    · have hleaf : tau S (plabOf S) k = .node (.intVar (numOf S k)) [] := by
        rw [tau_eq hw, hl k (by simp) hI, plab_kI hw k hI]; rfl
      rw [hleaf] at h
      obtain ⟨es', hes, hs⟩ := inv_interval h rfl
      have hlen : len θ k = (θ.intVal (numOf S k)).length := by simp [len, hI]
      have h1 : (ds.take (len θ k)).map (tau S (numOf S)) = θ.intVal (numOf S k) := by
        rw [List.map_take, hes, hlen, List.take_left]
      have h2 : (ds.drop (len θ k)).map (tau S (numOf S)) = es' := by
        rw [List.map_drop, hes, hlen, List.drop_left]
      rw [← h2] at hs
      obtain ⟨ih1, ih2⟩ := decomp ks (ds.drop (len θ k)) (fun k' hk' => hl k' (by simp [hk'])) hs
      refine ⟨?_, ?_⟩
      · simp only [segs, List.flatten_cons, ih1, List.take_append_drop]
      · intro i hi
        cases i with
        | zero =>
          refine ⟨fun _ => ?_, fun h' => absurd hI h'⟩
          simpa [segs] using h1
        | succ i =>
          simp only [List.getElem_cons_succ, segs]
          exact ih2 i (by simpa using hi)
    · have hσ : ∀ Z, tau S (plabOf S) k ≠ .node (.intVar Z) [] := by
        intro Z hZ
        rw [tau_eq hw] at hZ
        exact plab_not_int k hI Z (OTree.node.inj hZ).1
      obtain ⟨d, es', hes, hm, hs⟩ := inv_single h rfl hσ
      cases ds with
      | nil => simp at hes
      | cons c ds' =>
        simp only [List.map_cons, List.cons.injEq] at hes
        obtain ⟨rfl, rfl⟩ := hes
        have hlen : len θ k = 1 := by simp [len, hI]
        obtain ⟨ih1, ih2⟩ := decomp ks ds' (fun k' hk' => hl k' (by simp [hk'])) hs
        refine ⟨?_, ?_⟩
        · simp only [segs, hlen, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, List.flatten_cons, ih1, List.singleton_append]
        · intro i hi
          cases i with
          | zero =>
            refine ⟨fun h' => absurd h' hI, fun _ => ⟨c, ?_, hm⟩⟩
            simp [segs, hlen]
          | succ i =>
            simp only [List.getElem_cons_succ, segs, hlen, List.drop_succ_cons, List.drop_zero]
            exact ih2 i (by simpa using hi)

end Segs

end PF
