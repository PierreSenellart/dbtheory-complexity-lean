import Proof.Tree
import Proof.Pat

/-!
# The certificate, and its soundness

A certificate for a finite well-formed structure consists of relations on its universe:

* `idx`: the "same sibling index" relation;
* `e`: a subtree-equality relation;
* `c`: the correspondence between source and target trees outside the rewritten subtree;
* `rb m r`, `rh m r'`: the body and head of the transformation of mark `m` are read off the
  subtrees rooted at `r` and `r'` (nodes marked `tv` are tree-variable leaves, nodes marked `nv`
  are node variables, `vn x z` names the variable of `x` by the element `z`);
* `mb`, `mh`: the matches of bodies and heads;
* `hs`, `ht`: the roots of the rewritten subtrees in source and target trees.
-/

open FirstOrder Language Structure Spec Problem

open Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace LTT

variable {A : Type} [L.Structure A]

/-- `y` and `y2` lie in the same tree. -/
def SameTree (y y2 : A) : Prop := ∃ r, InT r y ∧ InT r y2

/-- `y` lies in the source tree and `y'` in the target tree of the same pair. -/
def SamePair (y y' : A) : Prop := ∃ p u w, Fst p u ∧ Snd p w ∧ InT u y ∧ InT w y'

/-- `x` is a node of the pattern read from `r`: not strictly below a tree-variable node. -/
def InPat (TV : A → Prop) (r x : A) : Prop := InT r x ∧ ∀ x0, ¬(TV x0 ∧ InT r x0 ∧ Anc x0 x)

/-- The relations of a certificate. -/
structure Rels (A : Type) where
  idx : A → A → Prop
  e : A → A → Prop
  c : A → A → Prop
  mb : A → A → Prop
  mh : A → A → Prop
  vn : A → A → Prop
  rb : A → A → Prop
  rh : A → A → Prop
  hs : A → Prop
  ht : A → Prop
  tv : A → Prop
  nv : A → Prop

/-- The conditions on a certificate. -/
structure Cert (R : Rels A) : Prop where
  idxOK : IdxOK R.idx
  eC : ∀ x y, R.e x y → LabEq x y ∧ CC R.idx R.e x y
  cC : ∀ x y, R.c x y → (R.hs x → R.ht y) ∧ (¬R.hs x → LabEq x y ∧ CC R.idx R.c x y)
  mbC : ∀ x y, R.mb x y →
    (R.tv x → ∀ x2 y2 z, R.mb x2 y2 → R.tv x2 → R.vn x z → R.vn x2 z → SameTree y y2 →
      R.e y y2) ∧
    (¬R.tv x → CC R.idx R.mb x y ∧
      (R.nv x → ∀ x2 y2 z, R.mb x2 y2 → R.nv x2 → R.vn x z → R.vn x2 z → SameTree y y2 →
        LabEq y y2) ∧
      (¬R.nv x → LabEq x y))
  mhC : ∀ x y, R.mh x y →
    (R.tv x → ∃ x2 y2 z, R.vn x z ∧ R.vn x2 z ∧ R.tv x2 ∧ R.mb x2 y2 ∧ SamePair y2 y ∧
      R.e y2 y) ∧
    (¬R.tv x → CC R.idx R.mh x y ∧
      (R.nv x → ∃ x2 y2 z, R.vn x z ∧ R.vn x2 z ∧ R.nv x2 ∧ R.mb x2 y2 ∧ SamePair y2 y ∧
        LabEq y2 y) ∧
      (¬R.nv x → LabEq x y))
  kindC : ∀ x, ¬(R.tv x ∧ R.nv x)
  nameC : ∀ x, R.tv x ∨ R.nv x → ∃ z, R.vn x z
  vnFun : ∀ x z z', R.vn x z → R.vn x z' → z = z'
  rbFun : ∀ m x x', R.rb m x → R.rb m x' → x = x'
  rhFun : ∀ m x x', R.rh m x → R.rh m x' → x = x'
  validC : ∀ m r x, R.rh m r → InPat R.tv r x → R.tv x ∨ R.nv x →
    ∃ r' x' z, R.rb m r' ∧ InPat R.tv r' x' ∧ R.vn x z ∧ R.vn x' z ∧
      ((R.tv x ∧ R.tv x') ∨ (R.nv x ∧ R.nv x'))
  pairC : ∀ p u w, Fst p u → Snd p w → R.e u w ∨
    ∃ m r r' y y', IsMark m ∧ R.rb m r ∧ R.rh m r' ∧ InT u y ∧ InT w y' ∧ R.hs y ∧ R.ht y' ∧
      (∀ y2, InT u y2 → R.hs y2 → y2 = y) ∧ (∀ y2, InT w y2 → R.ht y2 → y2 = y') ∧
      R.mb r y ∧ R.mh r' y' ∧ R.c u w

/-! ### Facts on pairs -/

section Pairs

variable (hW : WF A)
include hW

theorem fst_root {p u : A} (h : Fst p u) : IsRoot u := (hW.2.2.2.2.2.2.1 p u).1 h
theorem snd_root {p u : A} (h : Snd p u) : IsRoot u := (hW.2.2.2.2.2.2.1 p u).2 h

theorem fst_unique {p u u' : A} (h : Fst p u) (h' : Fst p u') : u' = u := by
  obtain ⟨⟨v, hv, hv'⟩, -⟩ := hW.2.2.2.2.2.1 p ((hW.2.1 p u).2.2.2.2.1 h).1
  rw [hv' u' h', hv' u h]

theorem snd_unique {p u u' : A} (h : Snd p u) (h' : Snd p u') : u' = u := by
  obtain ⟨-, ⟨v, hv, hv'⟩⟩ := hW.2.2.2.2.2.1 p ((hW.2.1 p u).2.2.2.2.2 h).1
  rw [hv' u' h', hv' u h]

theorem fst_pair_unique {p p' u : A} (h : Fst p u) (h' : Fst p' u) : p = p' :=
  (hW.2.2.2.2.2.2.2.2 p p' u).1 h h'

theorem snd_pair_unique {p p' u : A} (h : Snd p u) (h' : Snd p' u) : p = p' :=
  (hW.2.2.2.2.2.2.2.2 p p' u).2.1 h h'

theorem not_fst_snd {p p' u : A} (h : Fst p u) (h' : Snd p' u) : False :=
  (hW.2.2.2.2.2.2.2.2 p p' u).2.2 ⟨h, h'⟩

/-- In a `SamePair` statement, the source side is in the source tree of the pair. -/
theorem samePair_src {p u w y2 y : A} (hu : Fst p u) (hw : Snd p w) (hs : SamePair y2 y)
    (hy : InT w y) : InT u y2 := by
  obtain ⟨p', u', w', hu', hw', h1, h2⟩ := hs
  have e1 : w' = w := root_unique hW (snd_root hW hw') (snd_root hW hw) h2 hy
  subst e1
  have e2 : p' = p := snd_pair_unique hW hw' hw
  subst e2
  rw [← fst_unique hW hu hu']
  exact h1

end Pairs

/-! ### Reading patterns -/

variable [Fintype A]

/-- An injection of the universe into `ℕ`, to name variables. -/
def enc (x : A) : ℕ := (Fintype.equivFin A x : ℕ)

theorem enc_inj {x y : A} (h : enc x = enc y) : x = y :=
  (Fintype.equivFin A).injective (Fin.ext h)

/-- The variable name of `x`. -/
def name (R : Rels A) (x : A) : A := if h : ∃ z, R.vn x z then Classical.choose h else x

/-- The variable index of `x`. -/
def nm (R : Rels A) (x : A) : ℕ := enc (name R x)

/-- The pattern label of `x`. -/
def lbl (R : Rels A) (x : A) : PLabel :=
  if R.tv x then .tvar (nm R x) else if R.nv x then .nvar (nm R x) else .sym (lab x)

/-- The pattern read from `x`. -/
def pat (R : Rels A) (x : A) : Pattern :=
  if R.tv x then .node (.tvar (nm R x)) []
  else .node (if R.nv x then .nvar (nm R x) else .sym (lab x))
    ((kids x).map fun c => if h : desc c < desc x then pat R c else .node (.sym 0) [])
termination_by desc x

theorem pat_tv (R : Rels A) {x : A} (h : R.tv x) : pat R x = .node (.tvar (nm R x)) [] := by
  rw [pat, if_pos h]

theorem pat_ntv (hW : WF A) (R : Rels A) {x : A} (h : ¬R.tv x) :
    pat R x = .node (lbl R x) ((kids x).map (pat R)) := by
  rw [pat, if_neg h, lbl, if_neg h]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [dif_pos (desc_lt hW ((mem_kids x c).mp hc).1)]

theorem pat_isTreePattern (hW : WF A) (R : Rels A) : ∀ n (x : A), desc x < n →
    IsTreePattern (pat R x)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, h => by
    by_cases ht : R.tv x
    · rw [pat_tv R ht]; exact IsTreePattern.tvar _
    · rw [pat_ntv hW R ht]
      have hc : ∀ c ∈ (kids x).map (pat R), IsTreePattern c := by
        intro c hc
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
        exact pat_isTreePattern hW R n c
          (by have := desc_lt hW ((mem_kids x c).mp hc').1; omega)
      unfold lbl
      rw [if_neg ht]
      split
      · exact IsTreePattern.nvar _ _ hc
      · exact IsTreePattern.sym _ _ hc

theorem inPat_self (hW : WF A) (TV : A → Prop) (r : A) : InPat TV r r :=
  ⟨Or.inl rfl, fun x0 ⟨_, h1, h2⟩ => by
    rcases h1 with rfl | h1
    · exact anc_irrefl hW _ h2
    · exact anc_irrefl hW _ (anc_trans hW h1 h2)⟩

theorem inPat_of_child (hW : WF A) {TV : A → Prop} {r c x : A} (hr : ¬TV r) (hc : Child r c)
    (hx : InPat TV c x) : InPat TV r x := by
  refine ⟨inT_trans hW (Or.inr hc.1) hx.1, fun x0 ⟨h0, h1, h2⟩ => ?_⟩
  rcases h1 with rfl | h1
  · exact hr h0
  rcases hx.1 with rfl | hcx
  · exact hc.2 x0 ⟨h1, h2⟩
  rcases anc_comp hW hcx h2 with rfl | h3 | h3
  · exact hx.2 c ⟨h0, Or.inl rfl, h2⟩
  · exact hx.2 x0 ⟨h0, Or.inr h3, h2⟩
  · exact hc.2 x0 ⟨h1, h3⟩

theorem inPat_child (hW : WF A) {TV : A → Prop} {r c x : A} (hc : Child r c)
    (hcx : InT c x) (hx : InPat TV r x) : InPat TV c x :=
  ⟨hcx, fun x0 ⟨h0, h1, h2⟩ => hx.2 x0 ⟨h0, inT_trans hW (Or.inr hc.1) h1, h2⟩⟩

theorem pat_labels (hW : WF A) (R : Rels A) : ∀ n (r : A), desc r < n → ∀ l,
    l ∈ (pat R r).labels ↔ ∃ x, InPat R.tv r x ∧ lbl R x = l
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, r, h => by
    intro l
    have IH : ∀ c ∈ kids r, ∀ l, l ∈ (pat R c).labels ↔ ∃ x, InPat R.tv c x ∧ lbl R x = l :=
      fun c hc => pat_labels hW R n c (by have := desc_lt hW ((mem_kids r c).mp hc).1; omega)
    by_cases ht : R.tv r
    · rw [pat_tv R ht]
      simp only [OTree.labels, List.map_nil, List.flatten_nil, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨r, inPat_self hW _ r, by rw [lbl, if_pos ht]⟩
      · rintro ⟨x, hx, rfl⟩
        rcases hx.1 with rfl | hrx
        · rw [lbl, if_pos ht]
        · exact absurd ⟨ht, Or.inl rfl, hrx⟩ (hx.2 r)
    · rw [pat_ntv hW R ht]
      simp only [OTree.labels, List.mem_cons, List.mem_flatten, List.map_map, List.mem_map,
        Function.comp_apply]
      constructor
      · rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hl⟩)
        · exact ⟨r, inPat_self hW _ r, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := (IH c hc l).mp hl
          exact ⟨x, inPat_of_child hW ht ((mem_kids r c).mp hc) hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases hx.1 with rfl | hrx
        · exact Or.inl rfl
        · obtain ⟨c, hc, hcx⟩ := exists_child_of_anc hW hrx
          refine Or.inr ⟨_, ⟨c, (mem_kids r c).mpr hc, rfl⟩, ?_⟩
          exact (IH c ((mem_kids r c).mpr hc) _).mpr ⟨x, inPat_child hW hc hcx hx, rfl⟩

theorem map_eq_of_forall₂ {β : Type} {P : A → A → Prop} {f : A → β} {g : A → β} :
    ∀ {l1 l2 : List A}, List.Forall₂ P l1 l2 → (∀ a b, a ∈ l1 → b ∈ l2 → P a b → f a = g b) →
      l1.map f = l2.map g
  | [], [], _, _ => rfl
  | a :: l1, b :: l2, .cons hab hl, h => by
    rw [List.map_cons, List.map_cons, h a b List.mem_cons_self List.mem_cons_self hab,
      map_eq_of_forall₂ hl fun a' b' ha' hb' hab' =>
        h a' b' (List.mem_cons_of_mem _ ha') (List.mem_cons_of_mem _ hb') hab']

/-! ### Soundness of the matches -/

section Sound

variable (hW : WF A) (R : Rels A) (hC : Cert R)
include hW hC

theorem name_spec {x : A} (h : R.tv x ∨ R.nv x) : R.vn x (name R x) := by
  have hex := hC.nameC x h
  rw [name, dif_pos hex]
  exact Classical.choose_spec hex

theorem name_eq {x z : A} (h : R.vn x z) : name R x = z := by
  have hex : ∃ z, R.vn x z := ⟨z, h⟩
  rw [name, dif_pos hex]
  exact hC.vnFun _ _ _ (Classical.choose_spec hex) h

theorem e_sound : ∀ n (x y : A), desc x < n → R.e x y → T x = T y
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, y, h, he => by
    obtain ⟨hl, hcc⟩ := hC.eC x y he
    rw [cc_iff hW hC.idxOK] at hcc
    rw [T_eq hW x, T_eq hW y, (labEq_iff hW x y).mp hl]
    congr 1
    exact map_eq_of_forall₂ hcc fun a b ha _ hab =>
      e_sound n a b (by have := desc_lt hW ((mem_kids x a).mp ha).1; omega) hab

/-- The valuation of the pair with source root `u`. -/
def βof (R : Rels A) (u : A) : Valuation :=
  ⟨fun n => if h : ∃ x y, R.nv x ∧ nm R x = n ∧ R.mb x y ∧ InT u y then
      lab (Classical.choose (Classical.choose_spec h)) else 0,
    fun n => if h : ∃ x y, R.tv x ∧ nm R x = n ∧ R.mb x y ∧ InT u y then
      T (Classical.choose (Classical.choose_spec h)) else .node 0 []⟩

/-- The tree value of a tree variable, from any of its occurrences. -/
theorem βof_tree {u x y : A} (htv : R.tv x) (hmb : R.mb x y) (hy : InT u y) :
    (βof R u).tree (nm R x) = T y := by
  have hex : ∃ x' y', R.tv x' ∧ nm R x' = nm R x ∧ R.mb x' y' ∧ InT u y' :=
    ⟨x, y, htv, rfl, hmb, hy⟩
  simp only [βof, dif_pos hex]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec hex)
  set x' := Classical.choose hex
  set y' := Classical.choose (Classical.choose_spec hex)
  have hname : name R x' = name R x := enc_inj h2
  have he := (hC.mbC x y hmb).1 htv x' y' (name R x) h3 h1 (name_spec hW R hC (Or.inl htv))
    (hname ▸ name_spec hW R hC (Or.inl h1)) ⟨u, hy, h4⟩
  exact (e_sound hW R hC _ y y' (Nat.lt_succ_self _) he).symm

/-- The label value of a node variable, from any of its occurrences. -/
theorem βof_node {u x y : A} (hnv : R.nv x) (hmb : R.mb x y) (hy : InT u y) :
    (βof R u).node (nm R x) = lab y := by
  have hex : ∃ x' y', R.nv x' ∧ nm R x' = nm R x ∧ R.mb x' y' ∧ InT u y' :=
    ⟨x, y, hnv, rfl, hmb, hy⟩
  simp only [βof, dif_pos hex]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec hex)
  set x' := Classical.choose hex
  set y' := Classical.choose (Classical.choose_spec hex)
  have hname : name R x' = name R x := enc_inj h2
  have hntv : ¬R.tv x := fun h => hC.kindC x ⟨h, hnv⟩
  have hl := (hC.mbC x y hmb).2 hntv |>.2.1 hnv x' y' (name R x) h3 h1
    (name_spec hW R hC (Or.inr hnv)) (hname ▸ name_spec hW R hC (Or.inr h1)) ⟨u, hy, h4⟩
  exact ((labEq_iff hW y y').mp hl).symm

theorem inst_ntv {x : A} (hnt : ¬R.tv x) (β : Valuation) :
    (pat R x).inst β = .node (if R.nv x then β.node (nm R x) else lab x)
      ((kids x).map fun c => (pat R c).inst β) := by
  rw [pat_ntv hW R hnt, lbl, if_neg hnt]
  split <;> simp [Pattern.inst, List.map_map, Function.comp_def]

theorem mb_sound (u : A) : ∀ n (x y : A), desc x < n → R.mb x y → InT u y →
    T y = (pat R x).inst (βof R u)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, y, h, hmb, hy => by
    by_cases ht : R.tv x
    · rw [pat_tv R ht]
      simp only [Pattern.inst]
      exact (βof_tree hW R hC ht hmb hy).symm
    · obtain ⟨hcc, hnv, hsym⟩ := (hC.mbC x y hmb).2 ht
      rw [cc_iff hW hC.idxOK] at hcc
      rw [inst_ntv hW R hC ht, T_eq hW y]
      congr 1
      · split
        · rename_i hn
          exact (βof_node hW R hC hn hmb hy).symm
        · rename_i hn
          exact ((labEq_iff hW x y).mp (hsym hn)).symm
      · exact (map_eq_of_forall₂ hcc fun a b ha hb hab =>
          (mb_sound u n a b (by have := desc_lt hW ((mem_kids x a).mp ha).1; omega) hab
            (inT_trans hW hy (Or.inr ((mem_kids y b).mp hb).1))).symm).symm

theorem mh_sound {p u w : A} (hu : Fst p u) (hw : Snd p w) : ∀ n (x y : A), desc x < n →
    R.mh x y → InT w y → T y = (pat R x).inst (βof R u)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, y, h, hmh, hy => by
    by_cases ht : R.tv x
    · rw [pat_tv R ht]
      simp only [Pattern.inst]
      obtain ⟨x2, y2, z, h1, h2, h3, h4, h5, h6⟩ := (hC.mhC x y hmh).1 ht
      have hy2 : InT u y2 := samePair_src hW hu hw h5 hy
      have hnm : nm R x = nm R x2 := by
        unfold nm; rw [name_eq hW R hC h1, name_eq hW R hC h2]
      rw [hnm, βof_tree hW R hC h3 h4 hy2]
      exact (e_sound hW R hC _ y2 y (Nat.lt_succ_self _) h6).symm
    · obtain ⟨hcc, hnv, hsym⟩ := (hC.mhC x y hmh).2 ht
      rw [cc_iff hW hC.idxOK] at hcc
      rw [inst_ntv hW R hC ht, T_eq hW y]
      congr 1
      · split
        · rename_i hn
          obtain ⟨x2, y2, z, h1, h2, h3, h4, h5, h6⟩ := hnv hn
          have hy2 : InT u y2 := samePair_src hW hu hw h5 hy
          have hnm : nm R x = nm R x2 := by
            unfold nm; rw [name_eq hW R hC h1, name_eq hW R hC h2]
          rw [hnm, βof_node hW R hC h3 h4 hy2]
          exact ((labEq_iff hW y2 y).mp h6).symm
        · rename_i hn
          exact ((labEq_iff hW x y).mp (hsym hn)).symm
      · exact (map_eq_of_forall₂ hcc fun a b ha hb hab =>
          (mh_sound hu hw n a b (by have := desc_lt hW ((mem_kids x a).mp ha).1; omega) hab
            (inT_trans hW hy (Or.inr ((mem_kids y b).mp hb).1))).symm).symm

theorem c_sound {u w y y' : A} (hhs : R.hs y) (huniq : ∀ y2, InT u y2 → R.hs y2 → y2 = y)
    (hht : R.ht y') (huniq' : ∀ y2, InT w y2 → R.ht y2 → y2 = y') :
    ∀ n (x x' : A), desc x < n → R.c x x' → InT u x → InT w x' →
      (∀ π, nodeOf x π = some y → T x' = (T x).replaceAt π (T y')) ∧
      (¬InT x y → T x' = T x)
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, x', h, hc, hx, hx' => by
    by_cases hh : R.hs x
    · have e1 : x = y := huniq x hx hh
      subst e1
      have e2 : x' = y' := huniq' x' hx' ((hC.cC x x' hc).1 hh)
      subst e2
      refine ⟨fun π hπ => ?_, fun h => absurd (Or.inl rfl) h⟩
      rw [nodeOf_inj hW π [] x x hπ rfl]
      rfl
    · obtain ⟨hl, hcc⟩ := (hC.cC x x' hc).2 hh
      rw [cc_iff hW hC.idxOK] at hcc
      have IH : ∀ a b, a ∈ kids x → b ∈ kids x' → R.c a b →
          (∀ π, nodeOf a π = some y → T b = (T a).replaceAt π (T y')) ∧
          (¬InT a y → T b = T a) := fun a b ha hb hab =>
        c_sound hhs huniq hht huniq' n a b
          (by have := desc_lt hW ((mem_kids x a).mp ha).1; omega) hab
          (inT_trans hW hx (Or.inr ((mem_kids x a).mp ha).1))
          (inT_trans hW hx' (Or.inr ((mem_kids x' b).mp hb).1))
      have hlab := (labEq_iff hW x x').mp hl
      refine ⟨fun π hπ => ?_, fun hn => ?_⟩
      · cases π with
        | nil =>
          simp only [nodeOf_nil, Option.some.injEq] at hπ
          exact absurd (hπ ▸ hhs) hh
        | cons i π' =>
          rw [nodeOf_cons] at hπ
          cases hai : (kids x)[i]? with
          | none => rw [hai] at hπ; simp at hπ
          | some a =>
            rw [hai, Option.bind_some] at hπ
            rw [T_eq hW x', T_eq hW x, OTree.replaceAt, hlab]
            congr 1
            have hlen := hcc.length_eq
            apply List.ext_getElem (by simp [hlen])
            intro k h1 h2
            simp only [List.length_map] at h1
            rw [List.getElem_map, List.getElem_modify, List.getElem_map]
            have hk : k < (kids x).length := by omega
            have hcab : R.c (kids x)[k] (kids x')[k] := by
              rw [List.forall₂_iff_get] at hcc
              exact hcc.2 k hk h1
            have hm1 := List.getElem_mem hk
            have hm2 := List.getElem_mem h1
            split
            · rename_i hik
              subst hik
              have ea : (kids x)[i] = a := by
                rw [List.getElem?_eq_some_iff] at hai; exact hai.2
              rw [ea] at hcab hm1 ⊢
              exact (IH a _ hm1 hm2 hcab).1 π' hπ
            · rename_i hik
              refine (IH _ _ hm1 hm2 hcab).2 fun hin => ?_
              obtain ⟨π'', hπ''⟩ := (inT_iff_nodeOf hW _ _).mp hin
              have h3 : nodeOf x (k :: π'') = some y := by
                rw [nodeOf_cons, List.getElem?_eq_getElem hk, Option.bind_some]
                exact hπ''
              have h4 : nodeOf x (i :: π') = some y := by
                rw [nodeOf_cons, hai, Option.bind_some]
                exact hπ
              have := nodeOf_inj hW _ _ x y h3 h4
              simp only [List.cons.injEq] at this
              exact hik this.1.symm
      · rw [T_eq hW x', T_eq hW x, hlab]
        congr 1
        exact (map_eq_of_forall₂ hcc fun a b ha hb hab =>
          ((IH a b ha hb hab).2 fun hin =>
            hn (inT_trans hW (Or.inr ((mem_kids x a).mp ha).1) hin)).symm).symm

end Sound

/-- The transformation of mark `m`. -/
def ρof (R : Rels A) (m : A) : Transformation :=
  if h : (∃ r, R.rb m r) ∧ (∃ r', R.rh m r') then
    ⟨pat R (Classical.choose h.1), pat R (Classical.choose h.2)⟩
  else ⟨.node (.sym 0) [], .node (.sym 0) []⟩

theorem ρof_eq (R : Rels A) (hC : Cert R) {m r r' : A} (hr : R.rb m r) (hr' : R.rh m r') :
    ρof R m = ⟨pat R r, pat R r'⟩ := by
  have h : (∃ r, R.rb m r) ∧ (∃ r', R.rh m r') := ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩
  rw [ρof, dif_pos h, hC.rbFun m _ _ (Classical.choose_spec h.1) hr,
    hC.rhFun m _ _ (Classical.choose_spec h.2) hr']

theorem lbl_var (R : Rels A) {x : A} (h : (lbl R x).IsVar) : R.tv x ∨ R.nv x := by
  unfold lbl at h
  split at h
  · exact Or.inl ‹_›
  · split at h
    · exact Or.inr ‹_›
    · exact absurd h id

theorem ρof_valid (hW : WF A) (R : Rels A) (hC : Cert R) (m : A) : (ρof R m).IsValid := by
  by_cases h : (∃ r, R.rb m r) ∧ (∃ r', R.rh m r')
  · obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := h
    rw [ρof_eq R hC hr hr']
    refine ⟨pat_isTreePattern hW R _ r (Nat.lt_succ_self _),
      pat_isTreePattern hW R _ r' (Nat.lt_succ_self _), fun l hl hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (pat_labels hW R _ r' (Nat.lt_succ_self _) l).mp hl
    obtain ⟨r'', x', z, hrb, hx', hvn, hvn', hk⟩ := hC.validC m r' x hr' hx (lbl_var R hv)
    rw [hC.rbFun m _ _ hrb hr] at hx'
    refine (pat_labels hW R _ r (Nat.lt_succ_self _) _).mpr ⟨x', hx', ?_⟩
    have hnm : nm R x' = nm R x := by
      unfold nm; rw [name_eq hW R hC hvn, name_eq hW R hC hvn']
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [lbl, if_pos h1, if_pos h2, hnm]
    · have n1 : ¬R.tv x := fun h => hC.kindC x ⟨h, h1⟩
      have n2 : ¬R.tv x' := fun h => hC.kindC x' ⟨h, h2⟩
      simp only [lbl, if_neg n1, if_neg n2, if_pos h1, if_pos h2, hnm]
  · rw [ρof, dif_neg h]
    refine ⟨IsTreePattern.sym _ _ (by simp), IsTreePattern.sym _ _ (by simp), fun l hl hv => ?_⟩
    simp only [OTree.labels, List.map_nil, List.flatten_nil, List.mem_singleton] at hl
    subst hl
    exact absurd hv id

/-- **Soundness**: a certificate gives a yes-instance. -/
theorem holds_of_cert (hW : WF A) (R : Rels A) (hC : Cert R) : Holds A := by
  let marks := (Finset.univ.filter fun m : A => IsMark m).toList
  refine ⟨marks.map (ρof R), ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro ρ hρ
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hρ
    exact ρof_valid hW R hC m
  · intro p u w hu hw
    refine ⟨T u, T w, repr_T hW u, repr_T hW w, ?_⟩
    rcases hC.pairC p u w hu hw with he | ⟨m, r, r', y, y', hm, hrb, hrh, hy, hy', hhs, hht,
      hu1, hu2, hmb, hmh, hc⟩
    · exact ⟨0, Nat.zero_le _, e_sound hW R hC _ u w (Nat.lt_succ_self _) he⟩
    · refine ⟨1, le_refl _, T w, ⟨ρof R m, List.mem_map.mpr ⟨m, ?_, rfl⟩, ?_⟩, rfl⟩
      · simp [marks, hm]
      · rw [transforms_iff (ρof_valid hW R hC m), ρof_eq R hC hrb hrh]
        obtain ⟨v, hv⟩ := (inT_iff_nodeOf hW u y).mp hy
        refine ⟨v, βof R u, ?_, ?_⟩
        · rw [subtree_T hW, hv, Option.map_some]
          exact congrArg some (mb_sound hW R hC u _ r y (Nat.lt_succ_self _) hmb hy)
        · have h1 := (c_sound hW R hC hhs hu1 hht hu2 _ u w (Nat.lt_succ_self _) hc
            (Or.inl rfl) (Or.inl rfl)).1 v hv
          rw [h1, mh_sound hW R hC hu hw _ r' y' (Nat.lt_succ_self _) hmh hy']

end LTT
