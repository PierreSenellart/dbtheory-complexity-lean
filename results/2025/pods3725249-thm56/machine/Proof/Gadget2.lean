import Proof.Gadget

/-!
# Counting the simple walks of the gadget of an arc
-/

namespace Proof

open Problem

/-- The gadgets are disjoint when each of their facts touches an inner vertex, or joins the ends
of an edge that is the only one with these ends. -/
lemma hdisj_of_touch {S : Finset Fact} {F : Fact → Finset Fact} {I : Fact → Set ℕ}
    (hF : ∀ e ∈ S, ∀ f ∈ F e, (f.src = e.src ∨ f.src ∈ I e) ∧ (f.tgt = e.tgt ∨ f.tgt ∈ I e))
    (hV : ∀ e ∈ S, ∀ e' ∈ S, e'.src ∉ I e ∧ e'.tgt ∉ I e)
    (hI : ∀ e ∈ S, ∀ e' ∈ S, ∀ x, x ∈ I e → x ∈ I e' → e = e')
    (htouch : ∀ e ∈ S, ∀ g ∈ F e, g.src ∈ I e ∨ g.tgt ∈ I e ∨
      (g.src = e.src ∧ g.tgt = e.tgt ∧ ∀ e' ∈ S, e'.src = e.src → e'.tgt = e.tgt → e' = e)) :
    ∀ e ∈ S, ∀ e' ∈ S, ∀ f, f ∈ F e → f ∈ F e' → e = e' := by
  intro e he e' he' g hg hg'
  rcases htouch e he g hg with h | h | ⟨h1, h2, h3⟩
  · rcases (hF e' he' g hg').1 with h' | h'
    · exact absurd (h' ▸ h) (hV e he e' he').1
    · exact hI e he e' he' _ h h'
  · rcases (hF e' he' g hg').2 with h' | h'
    · exact absurd (h' ▸ h) (hV e he e' he').2
    · exact hI e he e' he' _ h h'
  · rcases (hF e' he' g hg').1 with h' | h'
    · rcases (hF e' he' g hg').2 with h'' | h''
      · exact (h3 e' he' (h'.symm.trans h1) (h''.symm.trans h2)).symm
      · exact absurd (h2 ▸ h'') (hV e' he' e he).2
    · exact absurd (h1 ▸ h') (hV e' he' e he).1

/-- Gadgets whose facts touch their inner vertices. -/
def Gadgets.ofTouch (S : Finset Fact) (F : Fact → Finset Fact) (I : Fact → Set ℕ)
    (hF : ∀ e ∈ S, ∀ f ∈ F e, (f.src = e.src ∨ f.src ∈ I e) ∧ (f.tgt = e.tgt ∨ f.tgt ∈ I e))
    (hV : ∀ e ∈ S, ∀ e' ∈ S, e'.src ∉ I e ∧ e'.tgt ∉ I e)
    (hI : ∀ e ∈ S, ∀ e' ∈ S, ∀ x, x ∈ I e → x ∈ I e' → e = e')
    (htouch : ∀ e ∈ S, ∀ g ∈ F e, g.src ∈ I e ∨ g.tgt ∈ I e ∨
      (g.src = e.src ∧ g.tgt = e.tgt ∧ ∀ e' ∈ S, e'.src = e.src → e'.tgt = e.tgt → e' = e))
    (hloop : ∀ e ∈ S, e.src ≠ e.tgt) : Gadgets :=
  ⟨S, F, I, hF, hV, hI, hdisj_of_touch hF hV hI htouch, hloop⟩

namespace DB

variable {M0 : ℕ} {βs : List ℕ} {u v L : ℕ} (hβ : βs ≠ []) (hu : NotInt M0 u) (hv : NotInt M0 v)
  (huv : u ≠ v)

/-! ### One layer -/

/-- The two copies of a layer, as a skeleton. -/
def cS (M0 : ℕ) (u v L ℓ : ℕ) : Finset Fact :=
  {(0, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1)), (1, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1))}

include hβ in
/-- The facts of a copy of a layer touch its inner vertices. -/
lemma dPath_facts {ℓ b : ℕ} {g : Fact} (hg : g ∈ dPath M0 βs u v L ℓ b) :
    (g.src = chX M0 u v L ℓ ∨
        ∃ i, 0 < i ∧ i < 2 * βs.length ∧ g.src = vY M0 (Nat.pair u v) ℓ b i) ∧
      (g.tgt = chX M0 u v L (ℓ + 1) ∨
        ∃ i, 0 < i ∧ i < 2 * βs.length ∧ g.tgt = vY M0 (Nat.pair u v) ℓ b i) ∧
      ((∃ i, 0 < i ∧ i < 2 * βs.length ∧ g.src = vY M0 (Nat.pair u v) ℓ b i) ∨
        ∃ i, 0 < i ∧ i < 2 * βs.length ∧ g.tgt = vY M0 (Nat.pair u v) ℓ b i) := by
  have hβ' : 0 < βs.length := List.length_pos_of_ne_nil hβ
  rw [mem_dPath] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  simp only [Fact.src, Fact.tgt]
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : i = 0
    · subst h1; left; simp [dY]
    · right; exact ⟨i, by omega, hi, by simp [dY, h1, show i ≠ 2 * βs.length by omega]⟩
  · by_cases h2 : i + 1 = 2 * βs.length
    · left; simp only [dY]; rw [if_neg (by omega), if_pos h2]
    · right; exact ⟨i + 1, by omega, by omega, by simp [dY, h2]⟩
  · by_cases h0 : i = 0
    · subst h0
      right
      exact ⟨1, by omega, by omega, by simp [dY, show (1 : ℕ) ≠ 2 * βs.length by omega]⟩
    · left
      exact ⟨i, by omega, hi, by simp [dY, h0, show i ≠ 2 * βs.length by omega]⟩

include hβ hu hv huv in
/-- The gadget substitution of a layer. -/
def gLayer {ℓ : ℕ} (hℓ : ℓ < L) : Gadgets :=
  Gadgets.ofTouch (cS M0 u v L ℓ) (fun f => (dPath M0 βs u v L ℓ f.rel).toFinset)
    (fun f => {z | ∃ i, 0 < i ∧ i < 2 * βs.length ∧ z = vY M0 (Nat.pair u v) ℓ f.rel i})
    (by
      intro e he f hf
      rw [List.mem_toFinset] at hf
      have h := dPath_facts hβ hf
      simp only [cS, Finset.mem_insert, Finset.mem_singleton] at he
      have hes : e.src = chX M0 u v L ℓ := by rcases he with rfl | rfl <;> rfl
      have het : e.tgt = chX M0 u v L (ℓ + 1) := by rcases he with rfl | rfl <;> rfl
      rw [hes, het]
      exact ⟨h.1, h.2.1⟩)
    (by
      intro e he e' he'
      simp only [cS, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl <;>
      exact ⟨fun ⟨i, _, _, h⟩ => chX_ne_vY (L := L) (ℓ := ℓ) hu hv h,
        fun ⟨i, _, _, h⟩ => chX_ne_vY (L := L) (ℓ := ℓ + 1) hu hv h⟩)
    (by
      intro e he e' he' x hx hx'
      obtain ⟨i, -, -, rfl⟩ := hx
      obtain ⟨i', -, -, h⟩ := hx'
      simp only [vY_inj] at h
      simp only [cS, Finset.mem_insert, Finset.mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all [Fact.rel])
    (by
      intro e he g hg
      rw [List.mem_toFinset] at hg
      rcases (dPath_facts hβ hg).2.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    (by
      intro e he
      simp only [cS, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
      exact fun h => by
        have := chX_inj (L := L) (ℓ := ℓ) (ℓ' := ℓ + 1) hu hv huv (by omega) (by omega) h; omega)

lemma sw_two {X X' : ℕ} (hX : X ≠ X') {es : List Fact}
    (h : SWin {(0, X, X'), (1, X, X')} X X' es) : es = [(0, X, X')] ∨ es = [(1, X, X')] := by
  obtain ⟨⟨hw, hne, -⟩, hS⟩ := h
  obtain ⟨g, es', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hg := hS g (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  have hgt : g.tgt = X' := by rcases hg with rfl | rfl <;> rfl
  have hes' : es' = [] := by
    cases es' with
    | nil => rfl
    | cons g' es'' =>
      exfalso
      have hg' := hS g' (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
      have : g'.src = X := by rcases hg' with rfl | rfl <;> rfl
      exact hX (this.symm.trans (hw.2.1.trans hgt))
  subst hes'
  rcases hg with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

include hβ hu hv huv in
lemma gLayer_D {ℓ : ℕ} (hℓ : ℓ < L) :
    (gLayer hβ hu hv huv hℓ).D = (layer M0 βs u v L ℓ).toFinset := by
  ext g
  simp only [Gadgets.D, gLayer, Gadgets.ofTouch, cS, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, List.mem_toFinset, layer, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨e, rfl | rfl, hg⟩
    · exact ⟨0, by omega, hg⟩
    · exact ⟨1, by omega, hg⟩
  · rintro ⟨b, hb, hg⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · exact ⟨_, Or.inl rfl, hg⟩
    · exact ⟨_, Or.inr rfl, hg⟩

include hβ hu hv huv in
/-- The simple walks through a layer are its two copies. -/
theorem swFin_layer {ℓ : ℕ} (hℓ : ℓ < L) :
    swFin (layer M0 βs u v L ℓ).toFinset (chX M0 u v L ℓ) (chX M0 u v L (ℓ + 1)) =
      {dPath M0 βs u v L ℓ 0, dPath M0 βs u v L ℓ 1} := by
  have hXX : chX M0 u v L ℓ ≠ chX M0 u v L (ℓ + 1) := fun h => by
    have := chX_inj (L := L) (ℓ := ℓ) (ℓ' := ℓ + 1) hu hv huv (by omega) (by omega) h; omega
  set G := gLayer hβ hu hv huv hℓ with hG
  have hD := gLayer_D hβ hu hv huv hℓ
  have hXV : chX M0 u v L ℓ ∈ G.V := ⟨(0, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1)),
    by simp [G, gLayer, Gadgets.ofTouch, cS], Or.inl rfl⟩
  have hXV' : chX M0 u v L (ℓ + 1) ∈ G.V := ⟨(0, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1)),
    by simp [G, gLayer, Gadgets.ofTouch, cS], Or.inr rfl⟩
  ext Q
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hQ
    rw [← hD, mem_swFin] at hQ
    obtain ⟨zs, hdec, hsk, rfl⟩ := G.dec_exists hXV hXV' Q.length _ le_rfl hQ
    have hsk' : SWin {(0, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1)),
        (1, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1))} _ _ (zs.map Prod.fst) := hsk
    have hz : ∀ z ∈ zs, z.2 = dPath M0 βs u v L ℓ z.1.rel := by
      intro z hz
      obtain ⟨-, hw⟩ := hdec z hz
      have hsrc : z.1.src = chX M0 u v L ℓ ∧ z.1.tgt = chX M0 u v L (ℓ + 1) := by
        have := (hdec z hz).1
        simp only [G, gLayer, Gadgets.ofTouch, cS, Finset.mem_insert,
          Finset.mem_singleton] at this
        rcases this with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
      have hw' : SWin (dPath M0 βs u v L ℓ z.1.rel).toFinset z.1.src z.1.tgt z.2 := hw
      rw [hsrc.1, hsrc.2, ← mem_swFin, swFin_of_sw (sw_dPath hβ hu hv huv hℓ),
        Finset.mem_singleton] at hw'
      exact hw'
    rcases sw_two hXX hsk' with h | h
    · obtain ⟨z, rfl⟩ : ∃ z, zs = [z] := by
        cases zs with
        | nil => simp at h
        | cons z zs => simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h;
                       exact ⟨z, by rw [h.2]⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      left
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [hz z (by simp), h]; rfl
    · obtain ⟨z, rfl⟩ : ∃ z, zs = [z] := by
        cases zs with
        | nil => simp at h
        | cons z zs => simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h;
                       exact ⟨z, by rw [h.2]⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      right
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [hz z (by simp), h]; rfl
  · rintro (rfl | rfl)
    · exact mem_swFin.2 ⟨sw_dPath hβ hu hv huv hℓ, fun g hg => List.mem_toFinset.2
        (List.mem_flatMap.2 ⟨0, by simp, hg⟩)⟩
    · exact mem_swFin.2 ⟨sw_dPath hβ hu hv huv hℓ, fun g hg => List.mem_toFinset.2
        (List.mem_flatMap.2 ⟨1, by simp, hg⟩)⟩

include hβ hu hv huv in
lemma dPath_ne {ℓ : ℕ} : dPath M0 βs u v L ℓ 0 ≠ dPath M0 βs u v L ℓ 1 := by
  have hβ' : 0 < βs.length := List.length_pos_of_ne_nil hβ
  intro h
  have hg : ((lsB βs).getD 0 0, dY M0 βs u v L ℓ 0 0, dY M0 βs u v L ℓ 0 1) ∈
      dPath M0 βs u v L ℓ 0 := mem_dPath.2 ⟨0, by omega, rfl⟩
  rw [h] at hg
  have ht := (dPath_facts hβ hg).2.1
  simp only [Fact.tgt, dY, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * βs.length by omega,
    if_false] at ht
  rcases ht with ht | ⟨i, -, -, ht⟩
  · exact chX_ne_vY hu hv ht.symm
  · simp at ht

end DB

end Proof
