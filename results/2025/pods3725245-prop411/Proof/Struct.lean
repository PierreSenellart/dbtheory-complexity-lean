import Proof.Interp

/-!
# Structure of the encoding of a graph with a gadget

The database interpreted from a marked graph is `Ξ`: the endpoint facts `s_u -a-> t_u`,
and one copy of the gadget's completion for each edge. We check the hypotheses of
`count_iff`, among them Claim 4.6 (walks do not leave a copy of the gadget).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem

section Struct

variable {n : ℕ} (Γ : PreGadget n) (N c : ℕ) {A : Type}

/-- A fact of `D`, lifted to the completion. -/
def lift (g : ℕ × Fin n × ℕ) : Fct n := (Sum.inl g.1, g.2.1, Sum.inl g.2.2)

theorem mem_completion (f : Fct n) :
    f ∈ Γ.completion ↔ (∃ g ∈ Γ.D, f = lift g) ∨ f = Γ.fIn ∨ f = Γ.fOut := by
  unfold PreGadget.completion lift
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem lift_mem {g : ℕ × Fin n × ℕ} (hg : g ∈ Γ.D) : lift g ∈ Γ.completion :=
  (mem_completion Γ _).mpr (Or.inl ⟨g, hg, rfl⟩)

theorem fIn_mem : Γ.fIn ∈ Γ.completion := (mem_completion Γ _).mpr (Or.inr (Or.inl rfl))

theorem fOut_mem : Γ.fOut ∈ Γ.completion := (mem_completion Γ _).mpr (Or.inr (Or.inr rfl))

theorem lift_ne_fIn (g : ℕ × Fin n × ℕ) : lift g ≠ Γ.fIn := by
  simp [lift, PreGadget.fIn]

theorem lift_ne_fOut (g : ℕ × Fin n × ℕ) : lift g ≠ Γ.fOut := by
  simp [lift, PreGadget.fOut]

variable {Γ}

theorem img_tIn (u v : A) : img Γ N c u v Γ.tIn = (GTag.tgt, ![u, u]) := by
  simp [img]

theorem img_tOut (hV : Γ.Valid) (u v : A) : img Γ N c u v Γ.tOut = (GTag.tgt, ![v, v]) := by
  simp [img, Ne.symm hV.1]

theorem img_internal {x : ℕ} (h1 : x ≠ Γ.tIn) (h2 : x ≠ Γ.tOut) (h : x < N) (u v : A) :
    img Γ N c u v x = (GTag.int ⟨x, h⟩, ![u, v]) := by
  simp [img, h1, h2, h]

theorem img_head (hV : Γ.Valid) (hN : ∀ g ∈ Γ.D, g.1 < N ∧ g.2.2 < N) {g : ℕ × Fin n × ℕ}
    (hg : g ∈ Γ.D) (u v : A) :
    img Γ N c u v g.2.2 = (GTag.int ⟨g.2.2, (hN g hg).2⟩, ![u, v]) :=
  img_internal N c (hV.2 g hg).1 (hV.2 g hg).2 _ u v

theorem img_tag_ne_src (u v : A) (x : ℕ) : (img Γ N c u v x).1 ≠ GTag.src := by
  unfold img
  split_ifs <;> simp

theorem img_tag_tgt {u v : A} {x : ℕ} (h : (img Γ N c u v x).1 = GTag.tgt) :
    x = Γ.tIn ∨ x = Γ.tOut := by
  unfold img at h
  split_ifs at h with h1 h2 <;> simp_all

theorem iota_fIn (e : A × A) : iota Γ N c e Γ.fIn = bfact Γ N c e.1 := by
  simp [iota, Spec.tmap, PreGadget.fIn, iotaE, bfact, img_tIn]

theorem iota_fOut (hV : Γ.Valid) (e : A × A) : iota Γ N c e Γ.fOut = bfact Γ N c e.2 := by
  simp [iota, Spec.tmap, PreGadget.fOut, iotaE, bfact, img_tOut N c hV]

theorem iota_lift (e : A × A) (g : ℕ × Fin n × ℕ) :
    iota Γ N c e (lift g) = (img Γ N c e.1 e.2 g.1, g.2.1, img Γ N c e.1 e.2 g.2.2) := rfl

/-- The elements of the completion that are below `N`. -/
def Good (N : ℕ) : Set CDom := {z | ∀ x, z = Sum.inl x → x < N}

theorem iotaE_injOn {e : A × A} (he : e.1 ≠ e.2) :
    Set.InjOn (iotaE Γ N c e) (Good N) := by
  have key : ∀ x y : ℕ, x < N → y < N →
      img Γ N c e.1 e.2 x = img Γ N c e.1 e.2 y → x = y := by
    intro x y hx hy hxy
    unfold img at hxy
    split_ifs at hxy <;> simp_all
  rintro (x | ⟨⟩ | ⟨⟩) hx (y | ⟨⟩ | ⟨⟩) hy hxy <;>
    simp only [iotaE] at hxy
  · exact congrArg _ (key x y (hx x rfl) (hy y rfl) hxy)
  · exact absurd (congrArg Prod.fst hxy) (img_tag_ne_src N c _ _ x)
  · exact absurd (congrArg Prod.fst hxy) (img_tag_ne_src N c _ _ x)
  · exact absurd (congrArg Prod.fst hxy).symm (img_tag_ne_src N c _ _ y)
  · rfl
  · simp at hxy
    exact absurd hxy he
  · exact absurd (congrArg Prod.fst hxy).symm (img_tag_ne_src N c _ _ y)
  · simp at hxy
    exact absurd hxy.symm he
  · rfl

variable (hV : Γ.Valid) (hN : ∀ g ∈ Γ.D, g.1 < N ∧ g.2.2 < N) (hNi : Γ.tIn < N)
  (hNo : Γ.tOut < N)

include hN hNi hNo in
theorem completion_good {f : Fct n} (hf : f ∈ Γ.completion) :
    f.1 ∈ Good N ∧ f.2.2 ∈ Good N := by
  rcases (mem_completion Γ f).mp hf with ⟨g, hg, rfl⟩ | rfl | rfl
  · exact ⟨fun x hx => by cases hx; exact (hN g hg).1,
      fun x hx => by cases hx; exact (hN g hg).2⟩
  · refine ⟨fun x hx => by simp [PreGadget.fIn] at hx, fun x hx => ?_⟩
    simp only [PreGadget.fIn, Sum.inl.injEq] at hx
    exact hx ▸ hNi
  · refine ⟨fun x hx => by simp [PreGadget.fOut] at hx, fun x hx => ?_⟩
    simp only [PreGadget.fOut, Sum.inl.injEq] at hx
    exact hx ▸ hNo

include hN hNi hNo in
theorem iota_injOn {e : A × A} (he : e.1 ≠ e.2) :
    Set.InjOn (iota Γ N c e) Γ.completion := by
  intro f hf f' hf' h
  have hg := completion_good N hN hNi hNo hf
  have hg' := completion_good N hN hNi hNo hf'
  simp only [iota, Spec.tmap, Prod.mk.injEq, id] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (iotaE_injOn N c he hg.1 hg'.1 h1)
    (Prod.ext h2 (iotaE_injOn N c he hg.2 hg'.2 h3))

include hV hN in
theorem iota_lift_head {g : ℕ × Fin n × ℕ} (hg : g ∈ Γ.D) (e : A × A) :
    (iota Γ N c e (lift g)).2.2 = (GTag.int ⟨g.2.2, (hN g hg).2⟩, ![e.1, e.2]) :=
  img_head N c hV hN hg e.1 e.2

include hV hN in
theorem copy_edge_unique {g g' : ℕ × Fin n × ℕ} (hg : g ∈ Γ.D) (hg' : g' ∈ Γ.D)
    {e e' : A × A} (h : (iota Γ N c e (lift g)).2.2 = (iota Γ N c e' (lift g')).2.2) :
    e = e' := by
  rw [iota_lift_head N c hV hN hg, iota_lift_head N c hV hN hg'] at h
  simp only [Prod.mk.injEq, vec2_eq] at h
  exact Prod.ext h.2.1 h.2.2

include hV hN in
theorem copy_ne_bfact {g : ℕ × Fin n × ℕ} (hg : g ∈ Γ.D) (e : A × A) (u : A) :
    iota Γ N c e (lift g) ≠ bfact Γ N c u := by
  intro h
  have : (iota Γ N c e (lift g)).2.2.1 = (bfact Γ N c u).2.2.1 := by rw [h]
  rw [iota_lift_head N c hV hN hg] at this
  simp [bfact] at this

theorem bfact_injective : Function.Injective (bfact Γ N c (A := A)) := by
  intro u u' h
  simp only [bfact, Prod.mk.injEq, vec2_eq] at h
  exact h.1.2.1

/-- The encoding `Ξ` of the graph with edges `E`. -/
def Xi (E : Set (A × A)) : Set (MU N c A × Fin n × MU N c A) :=
  Set.range (bfact Γ N c) ∪ ⋃ e ∈ E, iota Γ N c e '' Γ.completion

include hV in
theorem mem_Xi (E : Set (A × A)) (x : MU N c A × Fin n × MU N c A) :
    x ∈ Xi N c E (Γ := Γ) ↔
      (∃ u, x = bfact Γ N c u) ∨ ∃ e ∈ E, ∃ g ∈ Γ.D, x = iota Γ N c e (lift g) := by
  unfold Xi
  simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨e, he, f, hf, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    rcases (mem_completion Γ f).mp hf with ⟨g, hg, rfl⟩ | rfl | rfl
    · exact Or.inr ⟨e, he, g, hg, rfl⟩
    · exact Or.inl ⟨e.1, iota_fIn N c e⟩
    · exact Or.inl ⟨e.2, iota_fOut N c hV e⟩
  · rintro (⟨u, rfl⟩ | ⟨e, he, g, hg, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨e, he, lift g, lift_mem Γ hg, rfl⟩

include hV hN in
/-- Two consecutive facts of `Ξ`: the second is in a copy, and the first is in the same
copy (Claim 4.6). -/
theorem link (E : Set (A × A)) {x₁ x₂ : MU N c A × Fin n × MU N c A}
    (h₁ : x₁ ∈ Xi N c E (Γ := Γ)) (h₂ : x₂ ∈ Xi N c E (Γ := Γ)) (h : x₁.2.2 = x₂.1) :
    ∃ e₂ ∈ E, ∃ g₂ ∈ Γ.D, x₂ = iota Γ N c e₂ (lift g₂) ∧
      x₁ ∈ iota Γ N c e₂ '' Γ.completion ∧
      ∀ e₁ ∈ E, ∀ g₁ ∈ Γ.D, x₁ = iota Γ N c e₁ (lift g₁) → e₁ = e₂ := by
  rcases (mem_Xi N c hV E x₂).mp h₂ with ⟨u, rfl⟩ | ⟨e₂, he₂, g₂, hg₂, rfl⟩
  · exfalso
    rcases (mem_Xi N c hV E x₁).mp h₁ with ⟨u', rfl⟩ | ⟨e₁, he₁, g₁, hg₁, rfl⟩
    · simp [bfact] at h
    · rw [iota_lift_head N c hV hN hg₁] at h
      simp [bfact] at h
  refine ⟨e₂, he₂, g₂, hg₂, rfl, ?_⟩
  have htail : (iota Γ N c e₂ (lift g₂)).1 = img Γ N c e₂.1 e₂.2 g₂.1 := rfl
  rw [htail] at h
  rcases (mem_Xi N c hV E x₁).mp h₁ with ⟨u, rfl⟩ | ⟨e₁, he₁, g₁, hg₁, rfl⟩
  · refine ⟨?_, fun e₁ _ g₁ hg₁ h' => absurd h'.symm (copy_ne_bfact N c hV hN hg₁ e₁ u)⟩
    have htag : (img Γ N c e₂.1 e₂.2 g₂.1).1 = GTag.tgt := by
      rw [← h]
      rfl
    rcases img_tag_tgt N c htag with h' | h'
    · rw [h', img_tIn] at h
      simp only [bfact, Prod.mk.injEq, vec2_eq] at h
      rw [h.2.1]
      exact ⟨Γ.fIn, fIn_mem Γ, iota_fIn N c e₂⟩
    · rw [h', img_tOut N c hV] at h
      simp only [bfact, Prod.mk.injEq, vec2_eq] at h
      rw [h.2.1]
      exact ⟨Γ.fOut, fOut_mem Γ, iota_fOut N c hV e₂⟩
  · rw [iota_lift_head N c hV hN hg₁] at h
    have hne1 : g₂.1 ≠ Γ.tIn := by
      intro h'
      rw [h', img_tIn] at h
      simp at h
    have hne2 : g₂.1 ≠ Γ.tOut := by
      intro h'
      rw [h', img_tOut N c hV] at h
      simp at h
    rw [img_internal N c hne1 hne2 (hN g₂ hg₂).1] at h
    simp only [Prod.mk.injEq, vec2_eq] at h
    have he : e₁ = e₂ := Prod.ext h.2.1 h.2.2
    subst he
    refine ⟨⟨lift g₁, lift_mem Γ hg₁, rfl⟩, fun e₁' _ g₁' hg₁' h' => ?_⟩
    exact copy_edge_unique N c hV hN hg₁' hg₁ (congrArg (fun x => x.2.2) h').symm

theorem getElem_idx_eq {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by
  subst h
  rfl

include hV hN in
/-- Claim 4.6: a walk of `Ξ` that is neither empty nor a single endpoint fact stays inside
one copy of the completion. -/
theorem walk_in_copy (E : Set (A × A)) {w : List (MU N c A × Fin n × MU N c A)}
    (hw : IsWalk (Xi N c E (Γ := Γ)) w) (hne : w ≠ [])
    (hnb : ¬ ∃ u, w = [bfact Γ N c u]) :
    ∃ e ∈ E, ∀ x ∈ w, x ∈ iota Γ N c e '' Γ.completion := by
  obtain ⟨hmem, hcons⟩ := hw
  have hlen : 0 < w.length := List.length_pos_iff.mpr hne
  have hlast : ∃ e ∈ E, ∃ g ∈ Γ.D, w[w.length - 1] = iota Γ N c e (lift g) := by
    by_cases h1 : w.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rcases (mem_Xi N c hV E a).mp (hmem a List.mem_cons_self) with ⟨u, rfl⟩ | h
      · exact absurd ⟨u, rfl⟩ hnb
      · simpa using h
    · have h2 : w.length - 2 + 1 < w.length := by omega
      have hc := hcons (w.length - 2) h2
      rw [getElem_idx_eq (show w.length - 2 + 1 = w.length - 1 by omega) h2] at hc
      obtain ⟨e₂, he₂, g₂, hg₂, h, -⟩ :=
        link N c hV hN E (hmem _ (List.getElem_mem _)) (hmem _ (List.getElem_mem _)) hc
      exact ⟨e₂, he₂, g₂, hg₂, h⟩
  obtain ⟨es, hes, gs, hgs, hlast⟩ := hlast
  have claim : ∀ d, ∀ i (hi : i < w.length), i + d = w.length - 1 →
      w[i] ∈ iota Γ N c es '' Γ.completion ∧
        ∀ e₁ ∈ E, ∀ g₁ ∈ Γ.D, w[i] = iota Γ N c e₁ (lift g₁) → e₁ = es := by
    intro d
    induction d with
    | zero =>
      intro i hi hid
      rw [getElem_idx_eq (show i = w.length - 1 by omega) hi, hlast]
      refine ⟨⟨lift gs, lift_mem Γ hgs, rfl⟩, fun e₁ _ g₁ hg₁ h => ?_⟩
      exact copy_edge_unique N c hV hN hg₁ hgs (congrArg (fun x => x.2.2) h).symm
    | succ d ih =>
      intro i hi hid
      have hi1 : i + 1 < w.length := by omega
      obtain ⟨-, huniq⟩ := ih (i + 1) hi1 (by omega)
      obtain ⟨e₂, he₂, g₂, hg₂, h, hmem₁, huniq₁⟩ :=
        link N c hV hN E (hmem _ (List.getElem_mem hi)) (hmem _ (List.getElem_mem hi1))
          (hcons i hi1)
      have : e₂ = es := huniq e₂ he₂ g₂ hg₂ h
      subst this
      exact ⟨hmem₁, huniq₁⟩
  refine ⟨es, hes, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact (claim (w.length - 1 - i) i hi (by omega)).1

theorem walkLabel_iota (e : A × A) (w : List (Fct n)) :
    walkLabel (w.map (iota Γ N c e)) = walkLabel w := by
  unfold iota
  rw [Spec.walkLabel_map, List.map_id]

include hV hN hNi hNo in
/-- The satisfaction of `Q_L` on `Ξ` minus a set of facts. -/
theorem sat_Xi (E : Set (A × A)) (hE : ∀ e ∈ E, e.1 ≠ e.2) (L : Set (List (Fin n)))
    (hε : [] ∉ L) (ha : [Γ.a] ∉ L) (C : Set (MU N c A × Fin n × MU N c A)) :
    Satisfies L (Xi N c E (Γ := Γ) \ C) ↔
      ∃ e ∈ E, Satisfies L (Γ.completion \ iota Γ N c e ⁻¹' C) := by
  constructor
  · rintro ⟨w, ⟨hmem, hcons⟩, hlab⟩
    have hne : w ≠ [] := by
      rintro rfl
      exact hε hlab
    have hnb : ¬ ∃ u, w = [bfact Γ N c u] := by
      rintro ⟨u, rfl⟩
      exact ha hlab
    obtain ⟨e, he, hin⟩ :=
      walk_in_copy N c hV hN E ⟨fun x hx => (hmem x hx).1, hcons⟩ hne hnb
    obtain ⟨w', hw'D, rfl⟩ := Spec.lift_list (iota Γ N c e) Γ.completion w hin
    refine ⟨e, he, w', ⟨fun f hf => ⟨hw'D f hf, fun hC => ?_⟩, fun i h => ?_⟩, ?_⟩
    · exact (hmem _ (List.mem_map_of_mem hf)).2 hC
    · have hc := hcons i (by simpa using h)
      simp only [List.getElem_map, iota, Spec.tmap] at hc
      have g1 := completion_good N hN hNi hNo (hw'D _ (List.getElem_mem (Nat.lt_of_succ_lt h)))
      have g2 := completion_good N hN hNi hNo (hw'D _ (List.getElem_mem h))
      exact iotaE_injOn N c (hE e he) g1.2 g2.1 hc
    · rwa [walkLabel_iota] at hlab
  · rintro ⟨e, he, w', ⟨hmem, hcons⟩, hlab⟩
    refine ⟨w'.map (iota Γ N c e), ⟨fun x hx => ?_, fun i h => ?_⟩, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hfD, hfC⟩ := hmem f hf
      refine ⟨Or.inr ?_, hfC⟩
      simp only [Set.mem_iUnion]
      exact ⟨e, he, f, hfD, rfl⟩
    · simp only [List.getElem_map, iota, Spec.tmap]
      rw [hcons i (by simpa using h)]
    · rwa [walkLabel_iota]

end Struct

end Proof
