import Proof.KLang

/-!
# Correctness of the reduction

For a wide tile system `A`, the interpreted query is equivalent to a query with at
most one atom exactly when the wide corridor of `A` cannot be tiled.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical

/-! ### The `Lⱼ`-atoms -/

theorem jl_kind (j : JL A) : ∃ k, j.1.1.1 = .aL k := ⟨j.2.choose, j.2.choose_spec.1⟩

theorem mem_LsL (j : JL A) {k : LK} (hk : j.1.1.1 = .aL k) (f : List (Fin 10)) :
    f ∈ LsL A j ↔ f.map Lt.ofFin ∈ (ENFA j.1.1.2).accepts ∨
      f.map Lt.ofFin ∈ (GNFA k j.1.1.2).accepts := by
  unfold LsL
  rw [lang_L hk, mem_comap_accepts]
  exact mem_accepts_sum' _ _ _

theorem jl_dig (j : JL A) (hk : j.1.1.1 = .aL .dg) : WTDig (j.1.1.2 0) := by
  obtain ⟨-, -, hs⟩ := j.2
  rw [src_iff, hk] at hs
  simpa [srcG, varE, Gd.sem, WTDig] using hs

/-- An `Lⱼ`-atom of each kind (for `dg`, at a digit). -/
noncomputable def jOf (k : LK) (v : Fin 2 → A) (hv : k = .dg → WTDig (v 0)) : JL A :=
  ⟨mk (.aL k) v trivial, k, rfl, by
    rw [src_iff]
    cases k <;> simp [mk, varE, srcG, Gd.sem]
    simpa [WTDig] using hv rfl⟩

theorem jOf_tag (k : LK) (v : Fin 2 → A) (hv : k = .dg → WTDig (v 0)) :
    (jOf k v hv).1.1.1 = .aL k := rfl

theorem jOf_tuple (k : LK) (v : Fin 2 → A) (hv : k = .dg → WTDig (v 0)) :
    (jOf k v hv).1.1.2 = v := rfl

theorem map_toFin_ofFin (u : List (Fin 10)) : (u.map Lt.ofFin).map Lt.toFin = u := by
  simp [List.map_map, Function.comp_def]

theorem map_ofFin_toFin (u : List Lt) : (u.map Lt.toFin).map Lt.ofFin = u := by
  simp [List.map_map, Function.comp_def]

/-- Factors of a word, read on letters. -/
theorem hasFactor_map {u : List Lt} {f : List (Fin 10)} {p s : List (Fin 10)}
    (h : u.map Lt.toFin = p ++ f ++ s) : u = p.map Lt.ofFin ++ f.map Lt.ofFin ++ s.map Lt.ofFin := by
  have := congrArg (List.map Lt.ofFin) h
  rw [map_ofFin_toFin] at this
  rw [this]; simp

/-! ### Words of the encoding -/

section Enc

variable {es : List A}

theorem kInner_rowW (r : List (Cell A)) : ∀ a ∈ rowW es r, kInner a = true := by
  induction r with
  | nil => simp
  | cons β r ih =>
    intro a ha
    simp only [rowW_cons, List.cons_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · rfl
    · simp only [blkw, List.mem_map] at ha
      obtain ⟨x, -, rfl⟩ := ha
      rfl
    · exact ih a ha

theorem tl_kset (rows : List (List (Cell A))) (hne : rows ≠ []) :
    ∃ m, tl es rows = m ++ [.stop] ∧ ∀ a ∈ m, kInner a = true := by
  obtain ⟨r, R, rfl⟩ : ∃ r R, rows = r :: R := by
    rcases rows with _ | ⟨r, R⟩
    · exact absurd rfl hne
    · exact ⟨r, R, rfl⟩
  refine ⟨rowW es r ++ R.flatMap (fun r => .sep :: rowW es r), ?_, ?_⟩
  · rw [tl_cons]; simp [postW]
  · intro a ha
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at ha
    rcases ha with ha | ⟨r', -, rfl | ha⟩
    · exact kInner_rowW r a ha
    · rfl
    · exact kInner_rowW r' a ha

theorem not_mem_tl {y : Lt} (hy : kInner y = false) (hys : y ≠ .stop) (rows : List (List (Cell A)))
    (hne : rows ≠ []) : y ∉ tl es rows := by
  obtain ⟨m, hm, hmk⟩ := tl_kset (es := es) rows hne
  rw [hm]
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨fun h => by rw [hmk y h] at hy; exact absurd hy (by decide), hys⟩

theorem shape_unique (hes : IsEs es) {β1 β1' β2 β2' : Cell A} {u1 u2 : List Lt}
    (h : .cel :: blkw es β1 ++ u1 ++ .cel :: blkw es β1' = .cel :: blkw es β2 ++ u2 ++ .cel :: blkw es β2') :
    β1 = β2 ∧ u1 = u2 ∧ β1' = β2' := by
  simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := blkw_eq_of_append h
  have := List.append_inj' h2 (by simp)
  obtain ⟨h3, h4⟩ := this
  simp only [List.cons.injEq, true_and] at h4
  exact ⟨cell_eq_of_blkw hes h1, h3, cell_eq_of_blkw hes h4⟩

end Enc

end Proof

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical

/-! ### Decoding: a word without error is a tiling -/

theorem dec {u : List (Fin 10)} (hu : u ∈ KL A)
    (hno : ¬HasFactorIn u (Inter (JL A) (LsL A))) : WideCorridor A := by
  obtain ⟨m, hm, hmk⟩ := (mem_KNFA _).mp ((mem_comap_accepts _ _).mp hu)
  have hu' : u = (Lt.start :: m ++ [Lt.stop]).map Lt.toFin := by
    rw [← hm, map_toFin_ofFin]
  have hEall : ∀ x : List Lt, (∀ va : Fin 2 → A, x ∈ (ENFA va).accepts) →
      x.map Lt.toFin ∈ Inter (JL A) (LsL A) := by
    intro x hx j
    obtain ⟨k, hk⟩ := jl_kind j
    rw [mem_LsL j hk, map_ofFin_toFin]
    exact Or.inl (hx _)
  have hfac : ∀ p x s : List Lt, Lt.start :: m ++ [Lt.stop] = p ++ x ++ s →
      x.map Lt.toFin ∉ Inter (JL A) (LsL A) := by
    intro p x s h hx
    exact hno ⟨p.map Lt.toFin, _, s.map Lt.toFin, by rw [hu', h]; simp, hx⟩
  have hl : IsLinOrd (WTLe (A := A)) := by
    by_contra hl
    exact hfac [] [Lt.start] (m ++ [Lt.stop]) (by simp)
      (hEall _ fun va => ENFA_bad va (fun _ => Classical.arbitrary A) hl)
  obtain ⟨es, hes⟩ := exists_es hl
  have hN : 0 < es.length := by
    rcases es_pos hl hes with h | h
    · exact h
    · exact absurd (inferInstance : Nonempty A) h
  have hE : ∀ x s, Lt.start :: m ++ [Lt.stop] = Lt.start :: x ++ s → ¬ESem es x := by
    intro x s h hx
    refine hfac [] (Lt.start :: x) s (by rw [h]; simp) (hEall _ fun va => ?_)
    exact (mem_ENFA hl hes hN va _).mpr ⟨x, rfl, hx⟩
  obtain ⟨rows, hne, hrne, hrows⟩ := parse hes hN rfl hmk hE
  have hNoE : NoE es rows := fun x s h => hE x s (by rw [hrows, h]; simp)
  have hNoV : NoV es rows := by
    intro p β u'' β' s h hcount hz1 hz2 hbits t e ht he
    by_contra hv
    refine hfac (Lt.start :: p) (.cel :: blkw es β ++ u'' ++ .cel :: blkw es β') s
      (by rw [hrows, h]; simp) (fun j => ?_)
    obtain ⟨k, hk⟩ := jl_kind j
    rw [mem_LsL j hk, map_ofFin_toFin]
    right
    refine (mem_GNFA hl hes hN k _ _).mpr ⟨β, u'', β', t, by simp, hcount, ?_⟩
    cases k
    · exact hz1
    · exact hz2
    · exact Or.inl ⟨ht, e, he, hv⟩
    · exact Or.inl (hbits _ (jl_dig j hk))
  have hv := valid_of_noErr hes hN hne hrne hNoE hNoV
  exact ⟨wf_of_lin hl, tileable_of_valid hl hv (Classical.arbitrary A)⟩

end Proof

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical

/-! ### Encoding: a tiling gives a word without error -/

section

variable {es : List A} (hes : IsEs es) (hN : 0 < es.length)
include hes hN

theorem witness_factor {β0 β1 β1' : Cell A} {u1 p s : List Lt} {z : Lt}
    (h : .cel :: blkw es β0 ++ [z, .sep] ++ .cel :: blkw es β0 =
      p ++ (.cel :: blkw es β1 ++ u1 ++ .cel :: blkw es β1') ++ s)
    (hc : u1.count .sep = 1) : z ∈ u1 := by
  have hu1 : u1 ≠ [] := by rintro rfl; simp at hc
  have hlen := congrArg List.length h
  simp only [List.length_cons, List.length_append, blkw_length, List.length_nil] at hlen
  have hu1l : 1 ≤ u1.length := List.length_pos_of_ne_nil hu1
  rcases p with _ | ⟨a, p⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and,
      List.append_assoc] at h
    obtain ⟨-, h2⟩ := blkw_eq_of_append h
    rcases u1 with _ | ⟨b, u1⟩
    · exact absurd rfl hu1
    · simp only [List.cons_append, List.cons.injEq] at h2
      rw [h2.1]; exact List.mem_cons_self ..
  · rcases p with _ | ⟨a', p⟩
    · simp only [List.singleton_append, List.cons_append, List.cons.injEq, List.append_assoc,
        List.nil_append] at h
      obtain ⟨-, h2⟩ := h
      -- the first letter of the block would be the cell delimiter
      exfalso
      rcases hes0 : es with _ | ⟨e0, es'⟩
      · rw [hes0] at hN; simp at hN
      · rw [hes0] at h2
        simp only [blkw, List.map_cons, List.cons_append, List.cons.injEq] at h2
        exact absurd h2.1 nofun
    · simp only [List.length_cons] at hlen
      omega

end

/-- The kind of an `Lⱼ`-atom. -/
noncomputable def kindOf (j : JL A) : LK := (jl_kind j).choose

theorem kindOf_spec (j : JL A) : j.1.1.1 = .aL (kindOf j) := (jl_kind j).choose_spec

/-- The poison letter of a witness. -/
def zOf : LK → Lt
  | .d1 => .z2
  | _ => .z1

theorem enc (hwc : WideCorridor A) :
    ∃ u ∈ KL A, ¬HasFactorIn u (Inter (JL A) (LsL A)) ∧
      ∃ v : JL A → List (Fin 10), (∀ j, v j ∈ LsL A j) ∧ (∀ j, v j ≠ []) ∧
        ∀ j, ¬HasFactorIn (v j) (Inter (JL A) (LsL A)) := by
  obtain ⟨hwf, h, τ, hc⟩ := hwc
  have hl := lin_of_wf hwf.1
  obtain ⟨es, hes⟩ := exists_es hl
  have hN : 0 < es.length := by
    rcases es_pos hl hes with h | h
    · exact h
    · exact absurd (inferInstance : Nonempty A) h
  obtain ⟨cols, hcols⟩ := exists_chain hl
  let a0 := Classical.arbitrary A
  let rows := rowsOf τ a0 h cols
  have hv : ValidRows rows := valid_of_tiling hl hc hcols
  have hNoE := noE_of_valid hes hN hv
  have hNoV := noV_of_valid hes hN hv
  let v0 : Fin 2 → A := fun _ => a0
  let jD1 := jOf .d1 v0 (by simp)
  let jD2 := jOf .d2 v0 (by simp)
  let jTl := jOf .tl v0 (by simp)
  -- the vertical-check part of an atom's language, for a word starting with a delimiter
  have hG : ∀ (j : JL A) (k : LK), j.1.1.1 = .aL k → ∀ f : List (Fin 10), f ∈ LsL A j →
      (∃ y, f.map Lt.ofFin = .cel :: y) → f.map Lt.ofFin ∈ (GNFA k j.1.1.2).accepts := by
    intro j k hk f hf ⟨y, hy⟩
    rcases (mem_LsL j hk f).mp hf with h1 | h1
    · obtain ⟨x, hx⟩ := ENFA_start _ h1
      rw [hy] at hx; simp at hx
    · exact h1
  refine ⟨(Lt.start :: tl es rows).map Lt.toFin, ?_, ?_, ?_⟩
  · rw [KL, mem_comap_accepts, map_ofFin_toFin, mem_KNFA]
    obtain ⟨m, hm, hmk⟩ := tl_kset (es := es) rows hv.ne
    exact ⟨m, by rw [hm]; simp, hmk⟩
  · rintro ⟨p, f, s, hu, hf⟩
    have hu' := hasFactor_map hu
    have h1 := hf jD1
    rw [mem_LsL jD1 (jOf_tag _ _ _)] at h1
    rcases h1 with h1 | h1
    · obtain ⟨x, hx, hxe⟩ := (mem_ENFA hl hes hN _ _).mp h1
      rw [hx] at hu'
      rcases hp : p.map Lt.ofFin with _ | ⟨a, p''⟩
      · rw [hp] at hu'
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and,
          List.append_assoc] at hu'
        exact hNoE x _ hu' hxe
      · rw [hp] at hu'
        simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hu'
        exact not_mem_tl (y := .start) rfl (by decide) rows hv.ne (by rw [hu'.2]; simp)
    · obtain ⟨β, u1, β', x, hf1, hcount, hz1⟩ := (mem_GNFA hl hes hN _ _ _).mp h1
      rw [hf1] at hu'
      have hfy : ∃ y, f.map Lt.ofFin = .cel :: y :=
        ⟨blkw es β ++ u1 ++ .cel :: blkw es β', by rw [hf1]; simp⟩
      rcases hp : p.map Lt.ofFin with _ | ⟨a, p''⟩
      · rw [hp] at hu'; simp at hu'
      rw [hp] at hu'
      simp only [List.cons_append, List.cons.injEq] at hu'
      obtain ⟨-, htl⟩ := hu'
      have hz2 : Lt.z2 ∉ u1 := fun hm => not_mem_tl (y := .z2) rfl (by decide) rows hv.ne
        (by rw [htl]; simp [hm])
      -- the tile condition
      have h2 := hG jTl .tl (jOf_tag _ _ _) f (hf jTl) hfy
      obtain ⟨β2, u2, β2', x2, hf2, -, hc2⟩ := (mem_GNFA hl hes hN _ _ _).mp h2
      obtain ⟨rfl, rfl, rfl⟩ := shape_unique hes (hf1.symm.trans hf2)
      rcases hc2 with ⟨hx2, e, he, hve⟩ | hz
      · refine hve (hNoV p'' β u1 β' (s.map Lt.ofFin) ?_ hcount hz1 hz2 (fun j hj => ?_) x2 e hx2 he)
        · rw [htl]; simp
        · have h3 := hG (jOf .dg ![j, j] (by simpa using hj)) .dg (jOf_tag _ _ _) f
            (hf _) hfy
          obtain ⟨β3, u3, β3', x3, hf3, -, hc3⟩ := (mem_GNFA hl hes hN _ _ _).mp h3
          obtain ⟨rfl, rfl, rfl⟩ := shape_unique hes (hf1.symm.trans hf3)
          rcases hc3 with h' | h'
          · simpa [jOf_tuple] using h'
          · exact absurd h' hz1
      · exact absurd hz hz1
  · -- the witnesses
    let β0 : Cell A := fun _ => (false, false)
    refine ⟨fun j => (.cel :: blkw es β0 ++ [zOf (kindOf j), .sep] ++ .cel :: blkw es β0).map Lt.toFin,
      fun j => ?_, fun j => by simp, fun j => ?_⟩
    · rw [mem_LsL j (kindOf_spec j), map_ofFin_toFin]
      right
      refine (mem_GNFA hl hes hN _ _ _).mpr ⟨β0, [zOf (kindOf j), .sep], β0, a0, by simp, ?_, ?_⟩
      · cases kindOf j <;> simp [zOf]
      · cases kindOf j <;> simp [GCond, zOf]
    · rintro ⟨p, f, s, hu, hf⟩
      have hu' := hasFactor_map hu
      have hfy : ∃ y, f.map Lt.ofFin = .cel :: y := by
        have h1 := hf jD1
        rw [mem_LsL jD1 (jOf_tag _ _ _)] at h1
        rcases h1 with h1 | h1
        · obtain ⟨x, hx⟩ := ENFA_start _ h1
          exfalso
          have : Lt.start ∈ (Lt.cel :: blkw es β0 ++ [zOf (kindOf j), Lt.sep] ++ Lt.cel :: blkw es β0) := by
            rw [hu', hx]; simp
          have hbl : ∀ a ∈ blkw es β0, a ≠ Lt.start := fun a hm h => by
            subst h; simpa [Lt.isBl] using blkw_all_bl es β0 _ hm
          have hz : zOf (kindOf j) ≠ .start := by cases kindOf j <;> simp [zOf]
          have key : ∀ a ∈ (Lt.cel :: blkw es β0 ++ [zOf (kindOf j), Lt.sep] ++ Lt.cel :: blkw es β0),
              a ≠ Lt.start := by
            simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append]
            exact ⟨by decide, ⟨hbl, hz, by decide, fun a ha => absurd ha (by simp)⟩, by decide, hbl⟩
          exact key _ this rfl
        · obtain ⟨β, u1, β', x, hf1, -, -⟩ := (mem_GNFA hl hes hN _ _ _).mp h1
          exact ⟨blkw es β ++ u1 ++ .cel :: blkw es β', by rw [hf1]; simp⟩
      have h1 := hG jD1 .d1 (jOf_tag _ _ _) f (hf jD1) hfy
      have h2 := hG jD2 .d2 (jOf_tag _ _ _) f (hf jD2) hfy
      obtain ⟨β1, u1, β1', x1, hf1, hc1, hz1⟩ := (mem_GNFA hl hes hN _ _ _).mp h1
      obtain ⟨β2, u2, β2', x2, hf2, -, hz2⟩ := (mem_GNFA hl hes hN _ _ _).mp h2
      obtain ⟨rfl, rfl, rfl⟩ := shape_unique hes (hf1.symm.trans hf2)
      rw [hf1] at hu'
      have := witness_factor hes hN hu' hc1
      simp only [GCond] at hz1 hz2
      revert this
      cases kindOf j <;> intro this <;> simp only [zOf] at this
      all_goals first | exact hz1 this | exact hz2 this

end Proof
