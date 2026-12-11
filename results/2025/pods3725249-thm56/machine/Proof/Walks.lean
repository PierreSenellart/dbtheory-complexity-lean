import Problem

/-!
# Simple walks in sets of facts and gadget substitution

A *simple walk* from `a` to `b` is a nonempty walk whose sources are distinct and whose targets
are distinct (`SW`). We count the simple walks in a set of facts obtained by replacing every edge
`e` of a skeleton by a gadget `F e` with private internal vertices: they correspond to the simple
walks of the skeleton together with a choice of a simple walk through the gadget of each of its
edges (`Gadgets.card_swFin`).
-/

namespace Proof

open Problem

/-! ### Walks -/

lemma isWalk_append {a b : ℕ} {xs ys : List Fact} :
    IsWalk a (xs ++ ys) b ↔ ∃ m, IsWalk a xs m ∧ IsWalk m ys b := by
  induction xs generalizing a with
  | nil => simp [IsWalk]
  | cons x xs ih =>
    simp only [List.cons_append, IsWalk, ih]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

lemma isWalk_cons {a b : ℕ} {f : Fact} {fs : List Fact} :
    IsWalk a (f :: fs) b ↔ f.src = a ∧ IsWalk f.tgt fs b := Iff.rfl

lemma isWalk_nil {a b : ℕ} : IsWalk a [] b ↔ a = b := Iff.rfl

lemma _root_.Problem.IsWalk.unique {a b b' : ℕ} {fs : List Fact} (h : IsWalk a fs b) (h' : IsWalk a fs b') :
    b = b' := by
  induction fs generalizing a with
  | nil => exact h.symm.trans h'
  | cons f fs ih => exact ih h.2 h'.2

lemma _root_.Problem.IsWalk.getLast_tgt {a b : ℕ} {fs : List Fact} (h : IsWalk a fs b) (hne : fs ≠ []) :
    (fs.getLast hne).tgt = b := by
  induction fs generalizing a with
  | nil => exact absurd rfl hne
  | cons f fs ih =>
    cases fs with
    | nil => simpa [IsWalk] using h.2
    | cons g gs => rw [List.getLast_cons (List.cons_ne_nil g gs)]; exact ih h.2 _

lemma _root_.Problem.IsWalk.head_src {a b : ℕ} {fs : List Fact} (h : IsWalk a fs b) (hne : fs ≠ []) :
    (fs.head hne).src = a := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f fs => exact h.1

/-! ### Simple walks -/

/-- A simple walk from `a` to `b`: nonempty, with distinct sources and distinct targets. -/
def SW (a : ℕ) (fs : List Fact) (b : ℕ) : Prop :=
  IsWalk a fs b ∧ fs ≠ [] ∧ (fs.map Fact.src).Nodup ∧ (fs.map Fact.tgt).Nodup

/-- A simple walk from `a` to `b` all of whose facts are in `X`. -/
def SWin (X : Finset Fact) (a b : ℕ) (fs : List Fact) : Prop :=
  SW a fs b ∧ ∀ f ∈ fs, f ∈ X

lemma SW.nodup {a b : ℕ} {fs : List Fact} (h : SW a fs b) : fs.Nodup :=
  List.Nodup.of_map _ h.2.2.1

/-- The lists without repetition of elements of `X` (with repetitions in the enumeration). -/
noncomputable def nodupLists (X : Finset Fact) : Finset (List Fact) :=
  (X.toList.sublists.flatMap List.permutations).toFinset

lemma mem_nodupLists {X : Finset Fact} {l : List Fact} (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ X) :
    l ∈ nodupLists X := by
  obtain ⟨t, hpt, ht⟩ := hl.subperm (l₂ := X.toList) (fun x hx => Finset.mem_toList.2 (h x hx))
  exact List.mem_toFinset.2
    (List.mem_flatMap.2 ⟨t, List.mem_sublists.2 ht, List.mem_permutations.2 hpt.symm⟩)

open Classical in
/-- The finite set of simple walks from `a` to `b` in `X`. -/
noncomputable def swFin (X : Finset Fact) (a b : ℕ) : Finset (List Fact) :=
  (nodupLists X).filter (SWin X a b)

lemma mem_swFin {X : Finset Fact} {a b : ℕ} {fs : List Fact} :
    fs ∈ swFin X a b ↔ SWin X a b fs := by
  classical
  unfold swFin
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_nodupLists h.1.nodup h.2, h⟩⟩

lemma swFin_mono {X Y : Finset Fact} (hXY : X ⊆ Y) {a b : ℕ} : swFin X a b ⊆ swFin Y a b := by
  intro fs hfs
  rw [mem_swFin] at hfs ⊢
  exact ⟨hfs.1, fun f hf => hXY (hfs.2 f hf)⟩

/-! ### Segments -/

/-- `w` is a nonempty list whose targets lie in `I`, except the last, which does not. -/
def Seg (I : Set ℕ) (w : List Fact) : Prop :=
  ∃ hne : w ≠ [], (∀ f ∈ w.dropLast, f.tgt ∈ I) ∧ (w.getLast hne).tgt ∉ I

lemma Seg.eq_of_append_eq {I : Set ℕ} {w w' R R' : List Fact} (hw : Seg I w) (hw' : Seg I w')
    (h : w ++ R = w' ++ R') : w = w' ∧ R = R' := by
  induction w generalizing w' with
  | nil => exact absurd rfl hw.1
  | cons f ws ih =>
    obtain ⟨hne', hd', hl'⟩ := hw'
    obtain ⟨hne, hd, hl⟩ := hw
    cases w' with
    | nil => exact absurd rfl hne'
    | cons g gs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases ws with
      | nil =>
        cases gs with
        | nil => simpa using h
        | cons g' gs' =>
          exfalso
          simp only [List.getLast_singleton] at hl
          exact hl (hd' f (by simp))
      | cons f' ws' =>
        cases gs with
        | nil =>
          exfalso
          simp only [List.getLast_singleton] at hl'
          exact hl' (hd f (by simp))
        | cons g' gs' =>
          have := ih (w' := g' :: gs')
            ⟨List.cons_ne_nil _ _, fun x hx => hd x (by
              rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx),
              by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hl⟩
            ⟨List.cons_ne_nil _ _, fun x hx => hd' x (by
              rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx),
              by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hl'⟩ h
          exact ⟨by rw [this.1], this.2⟩

/-! ### Gadget substitution -/

/-- A skeleton `S` whose edges `e` are replaced by gadgets `F e` with internal vertices `I e`. -/
structure Gadgets where
  /-- the skeleton edges -/
  S : Finset Fact
  /-- the gadget of an edge -/
  F : Fact → Finset Fact
  /-- the internal vertices of the gadget of an edge -/
  I : Fact → Set ℕ
  hF : ∀ e ∈ S, ∀ f ∈ F e, (f.src = e.src ∨ f.src ∈ I e) ∧ (f.tgt = e.tgt ∨ f.tgt ∈ I e)
  hV : ∀ e ∈ S, ∀ e' ∈ S, e'.src ∉ I e ∧ e'.tgt ∉ I e
  hI : ∀ e ∈ S, ∀ e' ∈ S, ∀ x, x ∈ I e → x ∈ I e' → e = e'
  hdisj : ∀ e ∈ S, ∀ e' ∈ S, ∀ f, f ∈ F e → f ∈ F e' → e = e'
  hloop : ∀ e ∈ S, e.src ≠ e.tgt

namespace Gadgets

variable (G : Gadgets)

/-- The substituted set of facts. -/
def D : Finset Fact := G.S.biUnion G.F

/-- The vertices of the skeleton. -/
def V : Set ℕ := {x | ∃ e ∈ G.S, x = e.src ∨ x = e.tgt}

lemma src_mem_V {e : Fact} (he : e ∈ G.S) : e.src ∈ G.V := ⟨e, he, Or.inl rfl⟩

lemma tgt_mem_V {e : Fact} (he : e ∈ G.S) : e.tgt ∈ G.V := ⟨e, he, Or.inr rfl⟩

lemma not_mem_I_of_mem_V {e : Fact} (he : e ∈ G.S) {x : ℕ} (hx : x ∈ G.V) : x ∉ G.I e := by
  obtain ⟨e', he', rfl | rfl⟩ := hx
  · exact (G.hV e he e' he').1
  · exact (G.hV e he e' he').2

lemma mem_D {f : Fact} : f ∈ G.D ↔ ∃ e ∈ G.S, f ∈ G.F e := by
  simp [D]

/-- A decomposition: skeleton edges paired with simple walks through their gadgets. -/
def Dec (zs : List (Fact × List Fact)) : Prop :=
  ∀ z ∈ zs, z.1 ∈ G.S ∧ SWin (G.F z.1) z.1.src z.1.tgt z.2

/-- A simple walk through a gadget is a segment for its internal vertices. -/
lemma seg_of_swin {e : Fact} (he : e ∈ G.S) {w : List Fact}
    (hw : SWin (G.F e) e.src e.tgt w) : Seg (G.I e) w := by
  obtain ⟨⟨hwalk, hne, -, htgt⟩, hF⟩ := hw
  refine ⟨hne, fun f hf => ?_, ?_⟩
  · have hfw : f ∈ w := List.dropLast_subset _ hf
    rcases (G.hF e he f (hF f hfw)).2 with h | h
    · exfalso
      -- the last target is `e.tgt` too
      have hlast := hwalk.getLast_tgt hne
      have hw' : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
      rw [hw', List.map_append, List.nodup_append] at htgt
      exact htgt.2.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩) _ (List.mem_singleton.2 rfl)
        (by rw [h, ← hlast])
    · exact h
  · rw [hwalk.getLast_tgt hne]
    exact G.not_mem_I_of_mem_V he (G.tgt_mem_V he)

/-- Uniqueness of decompositions. -/
theorem dec_unique : ∀ {zs zs' : List (Fact × List Fact)}, G.Dec zs → G.Dec zs' →
    (zs.map Prod.snd).flatten = (zs'.map Prod.snd).flatten → zs = zs'
  | [], [], _, _, _ => rfl
  | [], z' :: zs', _, h', h => by
    exfalso
    have := (h' z' (by simp)).2.1.2.1
    simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
    exact this (List.append_eq_nil_iff.1 h.symm).1
  | z :: zs, [], h, _, h' => by
    exfalso
    have := (h z (by simp)).2.1.2.1
    simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h'
    exact this (List.append_eq_nil_iff.1 h').1
  | (e, w) :: zs, (e', w') :: zs', h, h', heq => by
    have hz := h (e, w) (by simp)
    have hz' := h' (e', w') (by simp)
    simp only [List.map_cons, List.flatten_cons] at heq
    -- the first facts agree, so the edges agree
    have hee' : e = e' := by
      obtain ⟨f, w1, rfl⟩ := List.exists_cons_of_ne_nil hz.2.1.2.1
      obtain ⟨f', w1', rfl⟩ := List.exists_cons_of_ne_nil hz'.2.1.2.1
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact G.hdisj e hz.1 e' hz'.1 f (hz.2.2 f (by simp)) (hz'.2.2 f (by simp))
    subst hee'
    obtain ⟨hww', hrest⟩ :=
      (G.seg_of_swin hz.1 hz.2).eq_of_append_eq (G.seg_of_swin hz'.1 hz'.2) heq
    subst hww'
    rw [dec_unique (fun z hz => h z (List.mem_cons_of_mem _ hz))
      (fun z hz => h' z (List.mem_cons_of_mem _ hz)) hrest]

/-- A walk in `D` from an internal vertex of the gadget of `e` stays in that gadget until it
reaches `e.tgt`. -/
lemma run {e : Fact} (he : e ∈ G.S) {b : ℕ} (hb : b ∈ G.V) :
    ∀ (gs : List Fact) (x : ℕ), x ∈ G.I e → IsWalk x gs b → (∀ f ∈ gs, f ∈ G.D) →
      ∃ w r, gs = w ++ r ∧ w ≠ [] ∧ IsWalk x w e.tgt ∧ (∀ f ∈ w, f ∈ G.F e) ∧
        IsWalk e.tgt r b
  | [], x, hx, hw, _ => absurd (hw ▸ hx) (G.not_mem_I_of_mem_V he hb)
  | g :: gs, x, hx, hw, hD => by
    obtain ⟨e', he', hg⟩ := G.mem_D.1 (hD g (by simp))
    have hsrc : g.src = x := hw.1
    have hee' : e' = e := by
      rcases (G.hF e' he' g hg).1 with h | h
      · exact absurd (h ▸ hsrc ▸ hx) (G.hV e he e' he').1
      · exact G.hI e' he' e he x (hsrc ▸ h) hx
    subst hee'
    rcases (G.hF e' he' g hg).2 with h | h
    · exact ⟨[g], gs, rfl, by simp, ⟨hsrc, h⟩, by simpa using hg, h ▸ hw.2⟩
    · obtain ⟨w, r, rfl, hne, hwalk, hF, hr⟩ :=
        run he hb gs g.tgt h hw.2 (fun f hf => hD f (List.mem_cons_of_mem _ hf))
      refine ⟨g :: w, r, rfl, by simp, ⟨hsrc, hwalk⟩, ?_, hr⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hg
      · exact hF f hf

/-- First step of a decomposition. -/
lemma first_segment {a b : ℕ} (ha : a ∈ G.V) (hb : b ∈ G.V) {fs : List Fact}
    (hfs : IsWalk a fs b) (hne : fs ≠ []) (hD : ∀ f ∈ fs, f ∈ G.D) :
    ∃ e ∈ G.S, ∃ w r, e.src = a ∧ fs = w ++ r ∧ w ≠ [] ∧ IsWalk a w e.tgt ∧
      (∀ f ∈ w, f ∈ G.F e) ∧ IsWalk e.tgt r b := by
  obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨e, he, hg⟩ := G.mem_D.1 (hD g (by simp))
  have hsrc : g.src = a := hfs.1
  have hea : e.src = a := by
    rcases (G.hF e he g hg).1 with h | h
    · exact h ▸ hsrc
    · exact absurd (hsrc ▸ h) (G.not_mem_I_of_mem_V he ha)
  refine ⟨e, he, ?_⟩
  rcases (G.hF e he g hg).2 with h | h
  · exact ⟨[g], gs, hea, rfl, by simp, ⟨hsrc, h⟩, by simpa using hg, h ▸ hfs.2⟩
  · obtain ⟨w, r, rfl, -, hwalk, hF, hr⟩ :=
      G.run he hb gs g.tgt h hfs.2 (fun f hf => hD f (List.mem_cons_of_mem _ hf))
    refine ⟨g :: w, r, hea, rfl, by simp, ⟨hsrc, hwalk⟩, ?_, hr⟩
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hg
    · exact hF f hf

lemma dec_src_subset {zs : List (Fact × List Fact)} (h : G.Dec zs) :
    ∀ x ∈ (zs.map Prod.fst).map Fact.src, x ∈ ((zs.map Prod.snd).flatten).map Fact.src := by
  intro x hx
  rw [List.map_map] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨⟨hw, hne, -⟩, -⟩ := (h z hz).2
  exact List.mem_map.2 ⟨z.2.head hne, List.mem_flatten.2 ⟨z.2, List.mem_map.2 ⟨z, hz, rfl⟩,
    List.head_mem hne⟩, hw.head_src hne⟩

lemma dec_tgt_subset {zs : List (Fact × List Fact)} (h : G.Dec zs) :
    ∀ x ∈ (zs.map Prod.fst).map Fact.tgt, x ∈ ((zs.map Prod.snd).flatten).map Fact.tgt := by
  intro x hx
  rw [List.map_map] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨⟨hw, hne, -⟩, -⟩ := (h z hz).2
  exact List.mem_map.2 ⟨z.2.getLast hne, List.mem_flatten.2 ⟨z.2, List.mem_map.2 ⟨z, hz, rfl⟩,
    List.getLast_mem hne⟩, hw.getLast_tgt hne⟩

/-- Existence of decompositions. -/
theorem dec_exists {a b : ℕ} (ha : a ∈ G.V) (hb : b ∈ G.V) :
    ∀ (n : ℕ) (fs : List Fact), fs.length ≤ n → SWin G.D a b fs →
      ∃ zs, G.Dec zs ∧ SWin G.S a b (zs.map Prod.fst) ∧ fs = (zs.map Prod.snd).flatten
  | 0, fs, hn, hfs => absurd (List.eq_nil_of_length_eq_zero (by omega)) hfs.1.2.1
  | n + 1, fs, hn, ⟨⟨hwalk, hne, hsrc, htgt⟩, hD⟩ => by
    obtain ⟨e, he, w, r, hea, rfl, hwne, hw, hwF, hr⟩ := G.first_segment ha hb hwalk hne hD
    rw [List.map_append, List.nodup_append] at hsrc htgt
    have hwsw : SWin (G.F e) e.src e.tgt w := ⟨⟨hea ▸ hw, hwne, hsrc.1, htgt.1⟩, hwF⟩
    by_cases hrne : r = []
    · subst hrne
      have hbt : b = e.tgt := hr.symm
      refine ⟨[(e, w)], ?_, ?_, by simp⟩
      · intro z hz
        rw [List.mem_singleton] at hz
        subst hz
        exact ⟨he, hwsw⟩
      · refine ⟨⟨⟨hea, hbt ▸ rfl⟩, by simp, by simp, by simp⟩, ?_⟩
        intro f hf
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hf
        subst hf; exact he
    · have hrsw : SWin G.D e.tgt b r :=
        ⟨⟨hr, hrne, hsrc.2.1, htgt.2.1⟩, fun f hf => hD f (List.mem_append_right _ hf)⟩
      obtain ⟨zs, hdec, hsk, hflat⟩ := dec_exists (G.tgt_mem_V he) hb n r
        (by rw [List.length_append] at hn; have := List.length_pos_of_ne_nil hwne; omega) hrsw
      refine ⟨(e, w) :: zs, ?_, ?_, by simp [hflat]⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨he, hwsw⟩
        · exact hdec z hz
      · obtain ⟨⟨hskw, hskne, hsks, hskt⟩, hskS⟩ := hsk
        refine ⟨⟨⟨hea, hskw⟩, by simp, ?_, ?_⟩, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, hsks⟩
          have h1 := G.dec_src_subset hdec _ hmem
          rw [← hflat] at h1
          have h2 : e.src ∈ w.map Fact.src := by
            rw [← hea] at hw
            exact List.mem_map.2 ⟨w.head hwne, List.head_mem hwne, hw.head_src hwne⟩
          exact hsrc.2.2 _ h2 _ h1 rfl
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, hskt⟩
          have h1 := G.dec_tgt_subset hdec _ hmem
          rw [← hflat] at h1
          have h2 : e.tgt ∈ w.map Fact.tgt :=
            List.mem_map.2 ⟨w.getLast hwne, List.getLast_mem hwne, hw.getLast_tgt hwne⟩
          exact htgt.2.2 _ h2 _ h1 rfl
        · intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact he
          · exact hskS f hf

/-- Facts of a gadget walk: their sources are the source of the edge or internal vertices. -/
lemma src_of_mem {e : Fact} (he : e ∈ G.S) {w : List Fact} (hw : ∀ f ∈ w, f ∈ G.F e)
    {x : ℕ} (hx : x ∈ w.map Fact.src) : x = e.src ∨ x ∈ G.I e := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  exact (G.hF e he f (hw f hf)).1

lemma tgt_of_mem {e : Fact} (he : e ∈ G.S) {w : List Fact} (hw : ∀ f ∈ w, f ∈ G.F e)
    {x : ℕ} (hx : x ∈ w.map Fact.tgt) : x = e.tgt ∨ x ∈ G.I e := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  exact (G.hF e he f (hw f hf)).2

lemma dec_walk : ∀ {a b : ℕ} {zs : List (Fact × List Fact)}, G.Dec zs →
    IsWalk a (zs.map Prod.fst) b → IsWalk a (zs.map Prod.snd).flatten b
  | _, _, [], _, h => h
  | a, b, z :: zs, hdec, h => by
    simp only [List.map_cons, isWalk_cons] at h
    simp only [List.map_cons, List.flatten_cons]
    rw [isWalk_append]
    exact ⟨z.1.tgt, h.1 ▸ (hdec z (by simp)).2.1.1,
      dec_walk (fun z hz => hdec z (List.mem_cons_of_mem _ hz)) h.2⟩

/-- Composition of decompositions. -/
theorem dec_compose {a b : ℕ} {zs : List (Fact × List Fact)} (hdec : G.Dec zs)
    (hsk : SWin G.S a b (zs.map Prod.fst)) : SWin G.D a b (zs.map Prod.snd).flatten := by
  obtain ⟨⟨hskw, hskne, hsks, hskt⟩, hskS⟩ := hsk
  have hne' : zs.Pairwise (fun z z' => z.1 ≠ z'.1) := by
    have : (zs.map Prod.fst).Nodup := List.Nodup.of_map _ hsks
    unfold List.Nodup at this
    exact List.pairwise_map.1 this
  refine ⟨⟨G.dec_walk hdec hskw, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨z, zs', rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hskne)
    simp only [List.map_cons, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h => absurd h (hdec z (by simp)).2.1.2.1
  · -- sources distinct
    rw [List.map_flatten, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.map_map] at hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
      exact (hdec z hz).2.1.2.2.1
    · rw [List.map_map, List.pairwise_map]
      have hp : zs.Pairwise (fun z z' => z.1.src ≠ z'.1.src) := by
        rw [List.map_map] at hsks
        unfold List.Nodup at hsks
        exact List.pairwise_map.1 hsks
      refine (hp.and hne').imp_of_mem ?_
      rintro z z' hz hz' ⟨hne, hne'⟩
      simp only [Function.comp]
      intro x hx hx'
      have h1 := G.src_of_mem (hdec z hz).1 (hdec z hz).2.2 hx
      have h2 := G.src_of_mem (hdec z' hz').1 (hdec z' hz').2.2 hx'
      have he := (hdec z hz).1
      have he' := (hdec z' hz').1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne (h1.symm.trans h2)
      · exact (G.hV z'.1 he' z.1 he).1 (h1 ▸ h2)
      · exact (G.hV z.1 he z'.1 he').1 (h2 ▸ h1)
      · exact hne' (G.hI _ he _ he' x h1 h2)
  · -- targets distinct
    rw [List.map_flatten, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.map_map] at hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
      exact (hdec z hz).2.1.2.2.2
    · rw [List.map_map, List.pairwise_map]
      have hp : zs.Pairwise (fun z z' => z.1.tgt ≠ z'.1.tgt) := by
        rw [List.map_map] at hskt
        unfold List.Nodup at hskt
        exact List.pairwise_map.1 hskt
      refine (hp.and hne').imp_of_mem ?_
      rintro z z' hz hz' ⟨hne, hne'⟩
      simp only [Function.comp]
      intro x hx hx'
      have h1 := G.tgt_of_mem (hdec z hz).1 (hdec z hz).2.2 hx
      have h2 := G.tgt_of_mem (hdec z' hz').1 (hdec z' hz').2.2 hx'
      have he := (hdec z hz).1
      have he' := (hdec z' hz').1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne (h1.symm.trans h2)
      · exact (G.hV z'.1 he' z.1 he).2 (h1 ▸ h2)
      · exact (G.hV z.1 he z'.1 he').2 (h2 ▸ h1)
      · exact hne' (G.hI _ he _ he' x h1 h2)
  · intro f hf
    obtain ⟨l, hl, hfl⟩ := List.mem_flatten.1 hf
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
    exact G.mem_D.2 ⟨z.1, (hdec z hz).1, (hdec z hz).2.2 f hfl⟩

/-- The decompositions over a given list of skeleton edges. -/
noncomputable def choices : List Fact → Finset (List (Fact × List Fact))
  | [] => {[]}
  | e :: es => (swFin (G.F e) e.src e.tgt ×ˢ choices es).image (fun p => (e, p.1) :: p.2)

lemma mem_choices : ∀ (es : List Fact) (zs : List (Fact × List Fact)),
    zs ∈ G.choices es ↔ zs.map Prod.fst = es ∧ ∀ z ∈ zs, z.2 ∈ swFin (G.F z.1) z.1.src z.1.tgt
  | [], zs => by
    simp only [choices, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.map_eq_nil_iff.1 h
  | e :: es, zs => by
    simp only [choices, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨w, zs', ⟨hw, hzs'⟩, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_choices es zs').1 hzs'
      refine ⟨by simp [h1], ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hw
      · exact h2 z hz
    · rintro ⟨h1, h2⟩
      cases zs with
      | nil => simp at h1
      | cons z zs' =>
        simp only [List.map_cons, List.cons.injEq] at h1
        refine ⟨z.2, zs', ⟨?_, (mem_choices es zs').2 ⟨h1.2, fun z hz => h2 z
          (List.mem_cons_of_mem _ hz)⟩⟩, ?_⟩
        · rw [← h1.1]; exact h2 z (by simp)
        · rw [← h1.1]
lemma card_choices : ∀ (es : List Fact),
    (G.choices es).card = (es.map fun e => (swFin (G.F e) e.src e.tgt).card).prod
  | [] => by simp [choices]
  | e :: es => by
    rw [choices, Finset.card_image_of_injective, Finset.card_product, card_choices es]
    · simp
    · rintro ⟨w, zs⟩ ⟨w', zs'⟩ h
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
      rw [h.1, h.2]

/-- **Counting the simple walks of a gadget substitution.** -/
theorem card_swFin {a b : ℕ} (ha : a ∈ G.V) (hb : b ∈ G.V) :
    (swFin G.D a b).card =
      ∑ es ∈ swFin G.S a b, (es.map fun e => (swFin (G.F e) e.src e.tgt).card).prod := by
  classical
  have hset : swFin G.D a b = (swFin G.S a b).biUnion
      (fun es => (G.choices es).image fun zs => (zs.map Prod.snd).flatten) := by
    ext fs
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_swFin]
    constructor
    · intro hfs
      obtain ⟨zs, hdec, hsk, rfl⟩ := G.dec_exists ha hb fs.length fs le_rfl hfs
      exact ⟨zs.map Prod.fst, hsk, zs, (G.mem_choices _ zs).2 ⟨rfl, fun z hz =>
        mem_swFin.2 (hdec z hz).2⟩, rfl⟩
    · rintro ⟨es, hes, zs, hzs, rfl⟩
      obtain ⟨h1, h2⟩ := (G.mem_choices es zs).1 hzs
      have hdec : G.Dec zs := fun z hz =>
        ⟨hes.2 z.1 (h1 ▸ List.mem_map.2 ⟨z, hz, rfl⟩), mem_swFin.1 (h2 z hz)⟩
      exact G.dec_compose hdec (h1 ▸ hes)
  have hdec_of : ∀ es ∈ swFin G.S a b, ∀ zs ∈ G.choices es, G.Dec zs := by
    intro es hes zs hzs
    obtain ⟨h1, h2⟩ := (G.mem_choices es zs).1 hzs
    exact fun z hz => ⟨(mem_swFin.1 hes).2 z.1 (h1 ▸ List.mem_map.2 ⟨z, hz, rfl⟩),
      mem_swFin.1 (h2 z hz)⟩
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun es hes => ?_
    rw [Finset.card_image_of_injOn, card_choices]
    intro zs hzs zs' hzs' h
    exact G.dec_unique (hdec_of es hes zs hzs) (hdec_of es hes zs' hzs') h
  · intro es hes es' hes' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro fs h1 h2
    obtain ⟨zs, hzs, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨zs', hzs', h⟩ := Finset.mem_image.1 h2
    have := G.dec_unique (hdec_of es hes zs hzs) (hdec_of es' hes' zs' hzs') h.symm
    apply hne
    rw [← ((G.mem_choices es zs).1 hzs).1, ← ((G.mem_choices es' zs').1 hzs').1, this]

end Gadgets

end Proof
