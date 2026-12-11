import Proof.HSem6

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem arity_pos {p : ℕ} (hp : p ∈ edbPreds qH) : 0 < arity qH p := by
  rw [edb_eq] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem bag_iff_db (p : Edb qH) (l : List (Out A)) : RelOn (rBag p) l ↔ RelOn (rDb p) l := Iff.rfl

theorem tgt_exists [Finite A] (hwf : QsatWf A) (m : A) (hm : ∀ y, m ≤ y) (S : Set A)
    (hS : ∀ u ∈ S, Univ u) : ∃ z : Out A, TgtOK S z := by
  by_cases hne : ∃ u, u ∈ S
  · have : IsTrans A (fun a b => QPrec b a) := ⟨fun a b c h1 h2 => hwf.trans _ _ _ h2 h1⟩
    have : Std.Irrefl (fun a b : A => QPrec b a) := ⟨hwf.irrefl⟩
    have wf : WellFounded (fun a b : A => QPrec b a) := Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨u, huS, hmax⟩ := wf.has_min S hne
    exact ⟨pU u (hS u huS), Or.inr ⟨rfl, huS, fun u' hu' h => hmax u' hu' h⟩⟩
  · push Not at hne
    exact ⟨pB m hm, Or.inl ⟨rfl, hne⟩⟩

theorem tgtOK_pos {S : Set A} {z : Out A} (h : TgtOK S z) : IsPos qH z := by
  rw [isPos_iff]
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem wf_out [Finite A] (hwf : QsatWf A) (m : A) (hm : ∀ y, m ≤ y) : WF qH (Out A) where
  noJunk x h := by
    unfold IsJunk at h
    rw [RelFOInterpretation.relMap_mapRel] at h
    simp only [hInterp, rJunk, hRel, Formula.realize_not, realize_wfF] at h
    exact h hwf
  le_pos x y h := by
    rw [leRel_iff] at h
    rw [isPos_iff, isPos_iff]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
  le_refl x h := by
    rw [isPos_iff] at h
    rw [leRel_iff]
    rcases h with h | h
    · exact Or.inl ⟨h, Or.inl h⟩
    · exact Or.inr ⟨h, h, Or.inl rfl⟩
  le_trans x y z h1 h2 := by
    rw [leRel_iff] at h1 h2 ⊢
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · exact Or.inl ⟨a1, b2⟩
    · exact Or.inl ⟨a1, Or.inr b2⟩
    · rw [a2] at b1; simp at b1
    · refine Or.inr ⟨a1, b2, ?_⟩
      rcases a3 with e | p1 <;> rcases b3 with e' | p2
      · exact Or.inl (e.trans e')
      · exact Or.inr (e ▸ p2)
      · exact Or.inr (e' ▸ p1)
      · exact Or.inr (hwf.trans _ _ _ p1 p2)
  le_antisymm x y h1 h2 := by
    rw [leRel_iff] at h1 h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · exact (pB_unique m hm a1).trans (pB_unique m hm b1).symm
    · rw [a1] at b2; simp at b2
    · rw [a2] at b1; simp at b1
    · rw [pU_eq a1, pU_eq a2]
      have : co x 0 = co y 0 := by
        rcases a3 with e | p1
        · exact e
        · rcases b3 with e | p2
          · exact e.symm
          · exact absurd (hwf.trans _ _ _ p1 p2) (hwf.irrefl _)
      simp only [this]
  le_total x y hx hy := by
    rw [isPos_iff] at hx hy
    rw [leRel_iff, leRel_iff]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (Or.inl ⟨hx, Or.inl hy⟩)
    · exact Or.inl (Or.inl ⟨hx, Or.inr hy⟩)
    · exact Or.inr (Or.inl ⟨hy, Or.inr hx⟩)
    · by_cases he : co x 0 = co y 0
      · exact Or.inl (Or.inr ⟨hx, hy, Or.inl he⟩)
      · rcases hwf.total _ _ (coord_univ x hx).1 (coord_univ y hy).1 he with h | h
        · exact Or.inl (Or.inr ⟨hx, hy, Or.inr h⟩)
        · exact Or.inr (Or.inr ⟨hy, hx, Or.inr h⟩)
  ans_exists := by
    refine ⟨fun _ => fC m hm .s, ?_⟩
    rw [← Spec.relOn_ofFn, ans_iff]
    refine ⟨fC m hm .s, ?_, rfl⟩
    rw [List.ofFn_const, arAns]; rfl
  ans_unique t t' h h' j := by
    rw [← Spec.relOn_ofFn, ans_iff] at h h'
    obtain ⟨x0, hx, h0⟩ := h
    obtain ⟨x0', hx', h0'⟩ := h'
    have e1 : x0 = fC m hm .s := by
      rw [← fC_gC m hm (e := x0) (nonPos_of (by simp [h0])), (gC_s (nonPos_of (by simp [h0]))).mpr h0]
    have e2 : x0' = fC m hm .s := by
      rw [← fC_gC m hm (e := x0') (nonPos_of (by simp [h0'])),
        (gC_s (nonPos_of (by simp [h0']))).mpr h0']
    have : List.ofFn t = List.ofFn t' := by rw [hx, hx', e1, e2]
    rw [List.ofFn_inj.mp this]
  ans_dom t h j := by
    rw [← Spec.relOn_ofFn, ans_iff] at h
    obtain ⟨x0, hx, h0⟩ := h
    have htj : t j = x0 := by
      have : t j ∈ List.ofFn t := List.mem_ofFn.mpr ⟨j, rfl⟩
      rw [hx] at this; simpa using this
    have hx0 : x0 = fC m hm .s := by
      rw [← fC_gC m hm (e := x0) (nonPos_of (by simp [h0])), (gC_s (nonPos_of (by simp [h0]))).mpr h0]
    refine ⟨by rw [htj, isPos_iff, h0]; simp, ?_⟩
    -- the root fact
    have hroot : ∃ g : GFact (Cst A), HDb g ∧ (g.pred = 10 ∨ g.pred = 11) := by
      by_cases hv : ∃ x : A, IsQVar x
      · obtain ⟨x1, hx1⟩ := qfirst_exists hwf hv
        exact ⟨_, .st x1 hx1, Or.inl rfl⟩
      · obtain ⟨u0, hu0⟩ := clStart_exists (A := A)
        exact ⟨_, .st0 u0 (fun x hx => hv ⟨x, hx⟩) hu0, Or.inr rfl⟩
    obtain ⟨g, hg, hgp⟩ := hroot
    have hp := hdb_edb hwf m hm hg
    obtain ⟨y, hy, hyR⟩ := (Spec.relOn_iff _ _).mp (db_fC m hm hg hp)
    have hpos := arity_pos hp
    refine ⟨⟨g.pred, hp⟩, ⟨0, hpos⟩, y, hyR, ?_⟩
    have hhead : g.args.head? = some .s := by
      rcases hgp with h10 | h11
      · obtain ⟨p, l⟩ := g
        simp only at h10; subst h10
        obtain ⟨x, rfl, -⟩ := hdb10.mp hg; rfl
      · obtain ⟨p, l⟩ := g
        simp only at h11; subst h11
        obtain ⟨u, rfl, -⟩ := hdb11.mp hg; rfl
    obtain ⟨rest, hrest⟩ : ∃ rest, g.args = .s :: rest := by
      cases hga : g.args with
      | nil => rw [hga] at hhead; simp at hhead
      | cons a rest => rw [hga] at hhead; simp at hhead; exact ⟨rest, by rw [hhead]⟩
    have h1 : (List.ofFn y)[0]? = some (fC m hm .s) := by rw [← hy, hrest]; rfl
    rw [List.getElem?_ofFn] at h1
    simp only [hpos, dite_true, Option.some.injEq] at h1
    rw [htj, hx0, ← h1]
  db_nonpos p y h j := by
    rw [← Spec.relOn_ofFn, db_iff] at h
    have := h.1 (y j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [isPos_iff]
    exact fun h' => by rcases h' with h' | h' <;> simp_all [NonPos]
  bag_db p y h := by
    have hdb : RelMap (rDb p) y := h
    refine ⟨hdb, ?_⟩
    have hl : 0 < (List.ofFn y).length := by simpa using arity_pos p.2
    obtain ⟨z, hz⟩ := tgt_exists hwf m hm (tgtSet p.1 (co ((List.ofFn y).get ⟨0, hl⟩) 0))
      (tgtSet_univ _ _)
    refine ⟨z, tgtOK_pos hz, ?_⟩
    rw [← Spec.relOn_ofFn, Spec.ofFn_snoc, bit_iff p _ z hl]
    exact ⟨(Spec.relOn_ofFn _ _).mpr hdb, hz⟩
  bit_bag p w h := by
    have hw : w = Fin.snoc (fun j => w (Fin.castSucc j)) (w (Fin.last _)) :=
      (Fin.snoc_init_self w).symm
    rw [hw, ← Spec.relOn_ofFn, Spec.ofFn_snoc] at h
    have hl : 0 < (List.ofFn fun j => w (Fin.castSucc j)).length := by simpa using arity_pos p.2
    rw [bit_iff p _ _ hl] at h
    exact ⟨(Spec.relOn_ofFn _ _).mp h.1, tgtOK_pos h.2⟩

end Hard
