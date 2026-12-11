import Proof.Game

/-!
# Case II: `Q` all-hierarchical, not q-hierarchical

A free variable `xe` (elements) and an existential variable `ys` (sets) with
`atoms(xe) ⊊ atoms(ys)`. The chosen atom `aY` contains `ys` but not `xe`; its facts are the sets,
the endogenous ones being the players. The value function is `τ(t) = [t_{i₀} < 0]`, `xe` being
entry `i₀` of the head.
-/

open Finset

namespace Problem

/-- The data of case II. -/
structure IIData (Q : CQ) where
  xe : ℕ
  ys : ℕ
  aY : Atom
  aXY : Atom
  hxy : xe ≠ ys
  hQ : Q.Safe
  hsj : Q.SelfJoinFree
  haY : aY ∈ Q.body
  hyY : ys ∈ aY.vars
  hxY : xe ∉ aY.vars
  haXY : aXY ∈ Q.body
  hxXY : xe ∈ aXY.vars
  hyXY : ys ∈ aXY.vars
  hys : ys ∉ Q.head
  i0 : Fin Q.head.length
  hi0 : Q.head.get i0 = xe

/-- The value function of case II. -/
def tauII {Q : CQ} (D : IIData Q) : (Fin Q.head.length → ℤ) → ℚ :=
  fun t => if t D.i0 < 0 then 1 else 0

/-- The (atom, key) pair of a set. -/
def setKP {Q : CQ} (D : IIData Q) (v : ℤ) : KP := (D.aY, (0, v))

/-- The instance of case II: the sets `Vp` are endogenous, the sets `Ve` exogenous, all the other
atoms are full for the membership pairs `M`, and the fact is the set `vf`. -/
def instII {Q : CQ} (D : IIData Q) (M : Finset (ℤ × ℤ)) (Vp Ve : Finset ℤ) (vf : ℤ) : Instance where
  endo := DBof D.xe D.ys (Vp.image (setKP D))
  exo := DBof D.xe D.ys (fullPart D.xe D.ys Q {D.aY} M ∪ Ve.image (setKP D))
  fact := toFact D.xe D.ys (setKP D vf)

/-- The elements covered by the sets `V`. -/
def covered (M : Finset (ℤ × ℤ)) (V : Finset ℤ) : Finset ℤ :=
  (M.filter fun p => p.2 ∈ V).image Prod.fst

/-- The bag of values `τ` of the covered elements: zeros for the nonnegative ones, ones for the
negative ones. -/
def bagII (M : Finset (ℤ × ℤ)) (V : Finset ℤ) : Multiset ℚ :=
  bag01 ((covered M V).filter fun u => 0 ≤ u).card ((covered M V).filter fun u => u < 0).card

theorem map_ite_neg (s : Finset ℤ) :
    s.val.map (fun u => if u < 0 then (1 : ℚ) else 0) =
      bag01 (s.filter fun u => 0 ≤ u).card (s.filter fun u => u < 0).card := by
  have hs : s.val = (s.filter fun u => u < 0).val + (s.filter fun u => 0 ≤ u).val := by
    rw [Finset.filter_val, Finset.filter_val,
      Multiset.filter_congr (p := fun u : ℤ => 0 ≤ u) (q := fun u => ¬ u < 0)
        (fun u _ => not_lt.symm), Multiset.filter_add_not]
  rw [hs, Multiset.map_add, bag01, add_comm]
  congr 1
  · rw [Multiset.map_congr rfl (fun u hu => if_neg (not_lt.2 (by
        rw [Finset.mem_val, Finset.mem_filter] at hu; exact hu.2))),
      Multiset.map_const']
    rfl
  · rw [Multiset.map_congr rfl (fun u hu => if_pos (by
        rw [Finset.mem_val, Finset.mem_filter] at hu; exact hu.2)),
      Multiset.map_const']
    rfl

variable {Q : CQ} (D : IIData Q)

theorem keyOf_aY (u v : ℤ) : keyOf D.xe D.ys D.aY u v = (0, v) := by
  simp [keyOf, D.hyY, D.hxY]

theorem normalOn_setKP (V : Finset ℤ) : NormalOn D.xe D.ys Q (V.image (setKP D)) := by
  intro p hp
  simp only [mem_image] at hp
  obtain ⟨v, _, rfl⟩ := hp
  exact ⟨D.haY, keyOf_aY D 0 v⟩

theorem setKP_injective : Function.Injective (setKP D) := by
  intro v w h
  simpa [setKP] using h

theorem headImage_asg (u v : ℤ) :
    Q.headImage (asg D.xe D.ys u v) = Q.headImage (asg D.xe D.ys u 0) := by
  funext i
  unfold CQ.headImage
  have : Q.head.get i ≠ D.ys := fun h => D.hys (h ▸ List.get_mem _ _)
  unfold asg
  simp only [List.get_eq_getElem] at this
  simp [this]

theorem headImage_i0 (u : ℤ) : Q.headImage (asg D.xe D.ys u 0) D.i0 = u := by
  unfold CQ.headImage
  rw [D.hi0, asg_x]

theorem cond_iff_existsII (M : Finset (ℤ × ℤ)) (V : Finset ℤ) (t : Fin Q.head.length → ℤ) :
    (∃ u v : ℤ, (∀ a ∈ Q.body, (a, keyOf D.xe D.ys a u v) ∈
        fullPart D.xe D.ys Q {D.aY} M ∪ V.image (setKP D)) ∧
        Q.headImage (asg D.xe D.ys u v) = t) ↔
      ∃ u v : ℤ, ((u, v) ∈ M ∧ v ∈ V) ∧ Q.headImage (asg D.xe D.ys u 0) = t := by
  have hXY : ∃ a ∈ Q.body, a ∉ ({D.aY} : Finset Atom) ∧ D.xe ∈ a.vars ∧ D.ys ∈ a.vars :=
    ⟨D.aXY, D.haXY, by
      rw [mem_singleton]; intro h; exact D.hxY (h ▸ D.hxXY), D.hxXY, D.hyXY⟩
  have hT : ∀ p ∈ V.image (setKP D), p.1 ∈ ({D.aY} : Finset Atom) := by
    intro p hp
    simp only [mem_image] at hp
    obtain ⟨v, _, rfl⟩ := hp
    simp [setKP]
  apply exists_congr; intro u; apply exists_congr; intro v
  rw [cond_iff hXY hT, headImage_asg D u v]
  apply and_congr_left'
  apply and_congr_right'
  simp only [mem_singleton, forall_eq, keyOf_aY, mem_image]
  constructor
  · intro h
    obtain ⟨w, hw, hwe⟩ := h D.haY
    rw [← (setKP_injective D) hwe]
    exact hw
  · intro hv _
    exact ⟨v, hv, rfl⟩

theorem answers_instII (M : Finset (ℤ × ℤ)) (V : Finset ℤ) :
    Q.answers (DBof D.xe D.ys (fullPart D.xe D.ys Q {D.aY} M ∪ V.image (setKP D))) =
      (covered M V).image fun u => Q.headImage (asg D.xe D.ys u 0) := by
  ext t
  have hS : NormalOn D.xe D.ys Q (fullPart D.xe D.ys Q {D.aY} M ∪ V.image (setKP D)) :=
    (normalOn_fullPart _ _).union (normalOn_setKP D V)
  rw [mem_answers_DBof D.hQ D.hsj D.hxy hS]
  rw [cond_iff_existsII D M V t]
  simp only [mem_image, covered, mem_filter]
  constructor
  · rintro ⟨u, v, ⟨hM, hv⟩, rfl⟩
    exact ⟨u, ⟨(u, v), ⟨hM, hv⟩, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨p, ⟨hM, hv⟩, rfl⟩, rfl⟩
    exact ⟨p.1, p.2, ⟨hM, hv⟩, rfl⟩

theorem aggQuery_instII (p : Param) (D : IIData p.case.val.1) (hτ : p.tau = tauII D)
    (M : Finset (ℤ × ℤ)) (V : Finset ℤ) :
    aggQuery p (DBof D.xe D.ys (fullPart D.xe D.ys p.case.val.1 {D.aY} M ∪ V.image (setKP D))) =
      p.case.val.2.eval (bagII M V) := by
  unfold aggQuery
  rw [answers_instII D M V, image_val_of_injOn, Multiset.map_map, hτ]
  · unfold bagII
    rw [← map_ite_neg]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp only [Function.comp, tauII, headImage_i0]
  · intro u _ w _ h
    have := congrFun h D.i0
    simp only [headImage_i0] at this
    exact this

end Problem

namespace Problem

open Finset

theorem conforms_toFact (p : Param) (x y : ℕ) {a : Atom} (ha : a ∈ p.case.val.1.body) (k : ℤ × ℤ) :
    Conforms p.schema (toFact x y (a, k)) := by
  unfold Conforms toFact Atom.ground
  simpa using p.query_over_schema a ha

theorem conforms_DBof (p : Param) (x y : ℕ) {S : Finset KP} (hS : ∀ q ∈ S, q.1 ∈ p.case.val.1.body) :
    ∀ g ∈ DBof x y S, Conforms p.schema g := by
  intro g hg
  unfold DBof at hg
  rw [mem_image] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  exact conforms_toFact p x y (hS q hq) q.2

theorem disjoint_DBof {Q : CQ} {x y : ℕ} (hsj : Q.SelfJoinFree) (hxy : x ≠ y) {S T : Finset KP}
    (hS : NormalOn x y Q S) (hT : NormalOn x y Q T) (hST : Disjoint S T) :
    Disjoint (DBof x y S) (DBof x y T) := by
  rw [disjoint_left]
  intro g hgS hgT
  unfold DBof at hgS hgT
  rw [mem_image] at hgS hgT
  obtain ⟨p, hp, rfl⟩ := hgS
  obtain ⟨q, hq, hpq⟩ := hgT
  have := toFact_injOn hsj hxy (hS.union hT) (mem_coe.2 (mem_union_right _ hq))
    (mem_coe.2 (mem_union_left _ hp)) hpq
  subst this
  exact disjoint_left.1 hST hp hq

theorem fullPart_atoms (x y : ℕ) (Q : CQ) (Ch : Finset Atom) (M : Finset (ℤ × ℤ)) :
    ∀ q ∈ fullPart x y Q Ch M, q.1 ∈ Q.body ∧ q.1 ∉ Ch := by
  intro q hq
  unfold fullPart at hq
  simp only [mem_biUnion, mem_filter, mem_image] at hq
  obtain ⟨a, ⟨ha, hCh⟩, _, _, rfl⟩ := hq
  exact ⟨ha, hCh⟩

theorem valid_instII (p : Param) (D : IIData p.case.val.1) (M : Finset (ℤ × ℤ)) (Vp Ve : Finset ℤ)
    (vf : ℤ) (hd : Disjoint Vp Ve) (hvf : vf ∈ Vp) : Valid p (instII D M Vp Ve vf) := by
  have hPl : ∀ q ∈ Vp.image (setKP D), q.1 ∈ p.case.val.1.body := by
    intro q hq; simp only [mem_image] at hq; obtain ⟨v, _, rfl⟩ := hq; exact D.haY
  have hEx : ∀ q ∈ fullPart D.xe D.ys p.case.val.1 {D.aY} M ∪ Ve.image (setKP D),
      q.1 ∈ p.case.val.1.body := by
    intro q hq
    rcases mem_union.1 hq with h | h
    · exact (fullPart_atoms _ _ _ _ _ q h).1
    · simp only [mem_image] at h; obtain ⟨v, _, rfl⟩ := h; exact D.haY
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases mem_union.1 hg with h | h
    · exact conforms_DBof p _ _ hPl g h
    · exact conforms_DBof p _ _ hEx g h
  · apply disjoint_DBof D.hsj D.hxy (normalOn_setKP D Vp)
      ((normalOn_fullPart _ _).union (normalOn_setKP D Ve))
    rw [disjoint_left]
    intro q hq hq'
    simp only [mem_image] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    rcases mem_union.1 hq' with h | h
    · exact (fullPart_atoms _ _ _ _ _ _ h).2 (by simp [setKP])
    · simp only [mem_image] at h
      obtain ⟨w, hw, hwe⟩ := h
      rw [setKP_injective D hwe] at hw
      exact disjoint_left.1 hd hv hw
  · unfold instII DBof
    exact mem_image.2 ⟨_, mem_image.2 ⟨vf, hvf, rfl⟩, rfl⟩

theorem shapley_instII (p : Param) (D : IIData p.case.val.1) (hτ : p.tau = tauII D)
    (M : Finset (ℤ × ℤ)) (Vp Ve : Finset ℤ) (vf : ℤ) (hvf : vf ∈ Vp) :
    shapley p (instII D M Vp Ve vf) =
      shap Vp vf (fun W => p.case.val.2.eval (bagII M (W ∪ Ve))) := by
  rw [shapley_eq_shap]
  have hinj : Set.InjOn (toFact D.xe D.ys ∘ setKP D) Vp := by
    intro v hv w hw h
    have := toFact_injOn D.hsj D.hxy (normalOn_setKP D Vp)
      (mem_coe.2 (mem_image_of_mem _ hv)) (mem_coe.2 (mem_image_of_mem _ hw)) h
    exact setKP_injective D this
  have hendo : (instII D M Vp Ve vf).endo = Vp.image (toFact D.xe D.ys ∘ setKP D) := by
    unfold instII DBof; rw [image_image]
  have hfact : (instII D M Vp Ve vf).fact = (toFact D.xe D.ys ∘ setKP D) vf := rfl
  rw [hendo, hfact, shap_image _ _ _ hvf hinj]
  congr 1
  funext W
  rw [← aggQuery_instII p D hτ M (W ∪ Ve)]
  congr 1
  show W.image (toFact D.xe D.ys ∘ setKP D) ∪
      (fullPart D.xe D.ys p.case.val.1 {D.aY} M ∪ Ve.image (setKP D)).image (toFact D.xe D.ys) = _
  unfold DBof
  rw [← image_image, image_union, image_union, image_union, image_union]
  ac_rfl

end Problem
