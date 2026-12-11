import Proof.HSem5

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

section PosBin

variable [Finite A] (hwf : QsatWf A) (m : A) (hm : ∀ y, m ≤ y)
include hwf hm

theorem posbin (S : Set A) (hS : ∀ u ∈ S, Univ u)
    (hdown : ∀ u ∈ S, ∀ u', Univ u' → QPrec u' u → u' ∈ S) :
    binNum (LeRel qH) (IsPos qH) (TgtOK (A := A) S) = 2 ^ S.ncard := by
  by_cases hne : ∃ u, u ∈ S
  · have : IsTrans A (fun a b => QPrec b a) := ⟨fun a b c h1 h2 => hwf.trans _ _ _ h2 h1⟩
    have : Std.Irrefl (fun a b : A => QPrec b a) := ⟨hwf.irrefl⟩
    have wf : WellFounded (fun a b : A => QPrec b a) := Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨u, huS, hmax⟩ := wf.has_min S hne
    have hu := hS u huS
    have key : ∀ x : Out A, IsPos qH x ∧ TgtOK S x ↔ x = pU u hu := by
      intro x
      constructor
      · rintro ⟨-, ⟨-, hno⟩ | ⟨h1, h2, h3⟩⟩
        · exact absurd huS (hno u)
        · have : co x 0 = u := by
            by_contra hne'
            rcases hwf.total _ _ (hS _ h2).1 hu.1 hne' with h | h
            · exact h3 u huS h
            · exact hmax _ h2 h
          rw [pU_eq h1]; subst this; rfl
      · rintro rfl
        refine ⟨(isPos_iff _).mpr (Or.inr rfl), Or.inr ⟨rfl, huS, fun u' hu' h => hmax u' hu' h⟩⟩
    rw [binNum_single _ _ _ _ key, rank_pU hwf m hm u hu]
    have hSeq : S = insert u {u' | Univ u' ∧ QPrec u' u} := by
      ext u'
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases he : u' = u
        · exact Or.inl he
        · right
          refine ⟨hS u' h, ?_⟩
          rcases hwf.total _ _ (hS u' h).1 hu.1 he with h' | h'
          · exact h'
          · exact absurd h' (hmax u' h)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact huS
        · exact hdown u huS u' h1 h2
    rw [hSeq, Set.ncard_insert_of_notMem (fun h => hwf.irrefl u (show Univ u ∧ QPrec u u from h).2)
      (Set.toFinite _), add_comm]
  · push Not at hne
    have key : ∀ x : Out A, IsPos qH x ∧ TgtOK S x ↔ x = pB m hm := by
      intro x
      constructor
      · rintro ⟨-, ⟨h1, -⟩ | ⟨-, h2, -⟩⟩
        · exact pB_unique m hm h1
        · exact absurd h2 (hne _)
      · rintro rfl
        exact ⟨(isPos_iff _).mpr (Or.inl rfl), Or.inl ⟨rfl, hne⟩⟩
    rw [binNum_single _ _ _ _ key, rank_pB hwf m hm]
    have : S = ∅ := Set.eq_empty_of_forall_notMem hne
    simp [this]

theorem tgtSet_down (p : ℕ) (w : A) : ∀ u ∈ tgtSet p w, ∀ u', Univ u' → QPrec u' u →
    u' ∈ tgtSet p w := by
  intro u hu u' hu' h
  unfold tgtSet at *
  split_ifs at hu ⊢
  · exact hu
  · exact ⟨hu', hwf.trans _ _ _ h hu.2⟩
  · rcases hu.2 with h2 | rfl
    · exact ⟨hu', Or.inl (hwf.trans _ _ _ h h2)⟩
    · exact ⟨hu', Or.inl h⟩
  · exact hu'

omit hwf hm in
theorem tgtSet_univ (p : ℕ) (w : A) : ∀ u ∈ tgtSet p w, Univ u := by
  intro u hu
  unfold tgtSet at hu
  split_ifs at hu
  · exact absurd hu (Set.notMem_empty u)
  · exact hu.1
  · exact hu.1
  · exact hu

theorem ncard_le_set (x : A) :
    Set.ncard {u : A | Univ u ∧ (QPrec u x ∨ u = x)} = cntU x + if Univ x then 1 else 0 := by
  unfold cntU
  split_ifs with hx
  · have : {u : A | Univ u ∧ (QPrec u x ∨ u = x)} = insert x {u | Univ u ∧ QPrec u x} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨h1, h2 | rfl⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hx, Or.inr rfl⟩
        · exact ⟨h1, Or.inl h2⟩
    rw [this, Set.ncard_insert_of_notMem (fun h => hwf.irrefl x (show Univ x ∧ QPrec x x from h).2)
      (Set.toFinite _), add_comm]
  · congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2 | rfl⟩
      · exact ⟨h1, h2⟩
      · exact absurd h1 hx
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩

theorem hdb_edb {g : GFact (Cst A)} (hg : HDb g) : g.pred ∈ edbPreds qH := by
  rw [edb_eq]; cases hg <;> simp

omit hwf in
theorem db_fC {g : GFact (Cst A)} (hg : HDb g) (hp : g.pred ∈ edbPreds qH) :
    RelOn (rDb ⟨g.pred, hp⟩) (g.args.map (fC m hm)) := by
  rw [db_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
    exact nonPos_fC m hm a
  · simp only [List.map_map]
    have : (gC ∘ fC m hm) = id := funext fun a => gC_fC m hm a
    rw [this, List.map_id]
    exact hg

theorem mult_fC {g : GFact (Cst A)} (hg : HDb g) :
    (sInst qH (Out A)).mult (g.map (fC m hm)) = hMult g := by
  have hp := hdb_edb hwf m hm hg
  have hl : 0 < (g.args.map (fC m hm)).length := by cases hg <;> simp
  simp only [sInst, GFact.map]
  rw [dif_pos hp]
  have hdb := db_fC m hm hg hp
  rw [binNum_congr (b' := TgtOK (tgtSet g.pred (co ((g.args.map (fC m hm)).get ⟨0, hl⟩) 0)))
    (fun x => by rw [bit_iff _ _ _ hl]; exact and_iff_right hdb)]
  rw [posbin hwf m hm _ (tgtSet_univ _ _) (tgtSet_down hwf m hm _ _)]
  cases hg with
  | st x _ => simp [tgtSet, hMult]
  | st0 u _ _ => simp [tgtSet, hMult]
  | qe x _ _ =>
    have : co ((([Cst.var x, .z, .o] : List (Cst A)).map (fC m hm)).get ⟨0, hl⟩) 0 = x := rfl
    simp only [GFact.pred, GFact.args] at this ⊢
    rw [this]; simp [tgtSet, hMult, headVar, cntU]
  | qa x _ _ =>
    have : co ((([Cst.var x, .z, .o] : List (Cst A)).map (fC m hm)).get ⟨0, hl⟩) 0 = x := rfl
    simp only [GFact.pred, GFact.args] at this ⊢
    rw [this]; simp [tgtSet, hMult, headVar, cntU]
  | f x y _ =>
    have : co ((([Cst.var x, .z, .o, .var y] : List (Cst A)).map (fC m hm)).get ⟨0, hl⟩) 0 = x :=
      rfl
    simp only [GFact.pred, GFact.args] at this ⊢
    rw [this]; simp [tgtSet, hMult, headVar, ncard_le_set hwf m hm x]
  | fl x u _ _ =>
    have : co ((([Cst.var x, .z, .o, u] : List (Cst A)).map (fC m hm)).get ⟨0, hl⟩) 0 = x := rfl
    simp only [GFact.pred, GFact.args] at this ⊢
    rw [this]; simp [tgtSet, hMult, headVar, ncard_le_set hwf m hm x]
  | chkn c u _ _ => simp [tgtSet, hMult, cntK]
  | chke => simp [tgtSet, hMult, cntK]
  | occf c x n _ => simp [tgtSet, hMult, cntK]
  | oc c x n u _ _ => simp [tgtSet, hMult, cntK]
  | ocw c x n _ => simp [tgtSet, hMult, cntK]
  | cend c _ => simp [tgtSet, hMult, cntK]

end PosBin

end Hard
