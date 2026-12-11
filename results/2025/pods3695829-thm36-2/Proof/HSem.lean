import Proof.HInterp
import Proof.HAbsMain

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

variable (A) in
abbrev Out : Type := hInterp.MapRel A

abbrev tg (e : Out A) : HTag := e.1.1
abbrev co (e : Out A) (j : Fin 2) : A := e.1.2 j

def NonPos (e : Out A) : Prop := tg e ≠ .posB ∧ tg e ≠ .posU

def gC (e : Out A) : Cst A :=
  match tg e with
  | .s => .s | .z => .z | .o => .o | .e => .e
  | .var => .var (co e 0) | .cl => .cl (co e 0)
  | .ocP => .oc (co e 0) (co e 1) false | .ocN => .oc (co e 0) (co e 1) true
  | .posB => .s | .posU => .s

theorem gC_var {e : Out A} {x : A} : gC e = .var x ↔ tg e = .var ∧ co e 0 = x := by
  unfold gC; split <;> simp_all
theorem gC_cl {e : Out A} {c : A} : gC e = .cl c ↔ tg e = .cl ∧ co e 0 = c := by
  unfold gC; split <;> simp_all
theorem gC_oc {e : Out A} {c x : A} {n : Bool} :
    gC e = .oc c x n ↔ tg e = ocTag n ∧ co e 0 = c ∧ co e 1 = x := by
  unfold gC; split <;> cases n <;> simp_all [ocTag]
theorem gC_z {e : Out A} : gC e = .z ↔ tg e = .z := by unfold gC; split <;> simp_all
theorem gC_o {e : Out A} : gC e = .o ↔ tg e = .o := by unfold gC; split <;> simp_all
theorem gC_e {e : Out A} : gC e = .e ↔ tg e = .e := by unfold gC; split <;> simp_all
theorem gC_s {e : Out A} (h : NonPos e) : gC e = .s ↔ tg e = .s := by
  obtain ⟨h1, h2⟩ := h
  unfold gC; split <;> simp_all
theorem gC_bn {e : Out A} {n : Bool} : gC e = bn n ↔ tg e = bnTag n := by
  cases n <;> simp [bn, bnTag, gC_z, gC_o]

theorem relOn_iff {n : ℕ} (R : (L qH).Relations n) (l : List (Out A)) :
    RelOn R l ↔ ∃ h : l.length = n, (hRel R fun i => tg (l.get (Fin.cast h.symm i))).Realize
      fun ij => co (l.get (Fin.cast h.symm ij.1)) ij.2 := Iff.rfl

macro "lsimp" : tactic => `(tactic| simp only [I, List.get_eq_getElem, Fin.val_cast,
  List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *)

theorem db10 (h : 10 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨10, h⟩) l ↔ ∃ x0 x1, l = [x0, x1] ∧ tg x0 = .s ∧ tg x1 = .var ∧ QFirst (co x1 0) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.mp (hl.trans ar10)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      exact ⟨x0, x1, rfl, hc.1, hc.2, by simpa using hR⟩
    · simp at hR
  · rintro ⟨x0, x1, rfl, h0, h1, hq⟩
    refine ⟨ar10.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp; simpa using hq
    · exfalso; apply hc; lsimp; exact ⟨h0, h1⟩


theorem realize_clStartF {β : Type} (t : HTag) (x : β) (v : β → A) :
    (clStartF t x).Realize v ↔ (t = .cl ∧ ClMin (v x)) ∨ (t = .e ∧ ∀ c : A, ¬ IsCl c) := by
  unfold clStartF
  by_cases h1 : t = .cl
  · subst h1; simp
  · by_cases h2 : t = .e
    · subst h2; simp
    · simp [h1, h2]

theorem length_eq_four {α : Type} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem length_eq_one' {α : Type} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  match l, h with
  | [a], _ => exact ⟨a, rfl⟩

theorem db11 (h : 11 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨11, h⟩) l ↔ ∃ x0 x1, l = [x0, x1] ∧ tg x0 = .s ∧ NoVar A ∧
      ((tg x1 = .cl ∧ ClMin (co x1 0)) ∨ (tg x1 = .e ∧ ∀ c : A, ¬ IsCl c)) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.mp (hl.trans ar11)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      simp only [Formula.realize_inf, realize_novarF, realize_clStartF] at hR
      exact ⟨x0, x1, rfl, hc, hR.1, by simpa using hR.2⟩
    · simp at hR
  · rintro ⟨x0, x1, rfl, h0, hnv, h1⟩
    refine ⟨ar11.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp
      simp only [Formula.realize_inf, realize_novarF, realize_clStartF]
      exact ⟨hnv, by simpa using h1⟩
    · exfalso; apply hc; lsimp; exact h0

theorem db12 (h : 12 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨12, h⟩) l ↔ ∃ x0 x1 x2, l = [x0, x1, x2] ∧ tg x0 = .var ∧ tg x1 = .z ∧
      tg x2 = .o ∧ IsQVar (co x0 0) ∧ ¬ IsQAll (co x0 0) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, x2, rfl⟩ := List.length_eq_three.mp (hl.trans ar12)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      simp only [Formula.realize_inf, Formula.realize_not, realize_varF, realize_allF] at hR
      exact ⟨x0, x1, x2, rfl, hc.1, hc.2.1, hc.2.2, by simpa using hR.1, by simpa using hR.2⟩
    · simp at hR
  · rintro ⟨x0, x1, x2, rfl, h0, h1, h2, hv, ha⟩
    refine ⟨ar12.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp
      simp only [Formula.realize_inf, Formula.realize_not, realize_varF, realize_allF]
      exact ⟨by simpa using hv, by simpa using ha⟩
    · exfalso; apply hc; lsimp; exact ⟨h0, h1, h2⟩

theorem db13 (h : 13 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨13, h⟩) l ↔ ∃ x0 x1 x2, l = [x0, x1, x2] ∧ tg x0 = .var ∧ tg x1 = .z ∧
      tg x2 = .o ∧ IsQVar (co x0 0) ∧ IsQAll (co x0 0) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, x2, rfl⟩ := List.length_eq_three.mp (hl.trans ar13)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      simp only [Formula.realize_inf, realize_varF, realize_allF] at hR
      exact ⟨x0, x1, x2, rfl, hc.1, hc.2.1, hc.2.2, by simpa using hR.1, by simpa using hR.2⟩
    · simp at hR
  · rintro ⟨x0, x1, x2, rfl, h0, h1, h2, hv, ha⟩
    refine ⟨ar13.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp
      simp only [Formula.realize_inf, realize_varF, realize_allF]
      exact ⟨by simpa using hv, by simpa using ha⟩
    · exfalso; apply hc; lsimp; exact ⟨h0, h1, h2⟩

theorem db14 (h : 14 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨14, h⟩) l ↔ ∃ x0 x1 x2 x3, l = [x0, x1, x2, x3] ∧ tg x0 = .var ∧ tg x1 = .z ∧
      tg x2 = .o ∧ tg x3 = .var ∧ QSucc (co x0 0) (co x3 0) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (hl.trans ar14)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      exact ⟨x0, x1, x2, x3, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, by simpa using hR⟩
    · simp at hR
  · rintro ⟨x0, x1, x2, x3, rfl, h0, h1, h2, h3, hs⟩
    refine ⟨ar14.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp; simpa using hs
    · exfalso; apply hc; lsimp; exact ⟨h0, h1, h2, h3⟩

theorem db15 (h : 15 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨15, h⟩) l ↔ ∃ x0 x1 x2 x3, l = [x0, x1, x2, x3] ∧ tg x0 = .var ∧ tg x1 = .z ∧
      tg x2 = .o ∧ QLast (co x0 0) ∧
      ((tg x3 = .cl ∧ ClMin (co x3 0)) ∨ (tg x3 = .e ∧ ∀ c : A, ¬ IsCl c)) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (hl.trans ar15)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      simp only [Formula.realize_inf, realize_qlastF, realize_clStartF] at hR
      exact ⟨x0, x1, x2, x3, rfl, hc.1, hc.2.1, hc.2.2, by simpa using hR.1, by simpa using hR.2⟩
    · simp at hR
  · rintro ⟨x0, x1, x2, x3, rfl, h0, h1, h2, hq, h3⟩
    refine ⟨ar15.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp
      simp only [Formula.realize_inf, realize_qlastF, realize_clStartF]
      exact ⟨by simpa using hq, by simpa using h3⟩
    · exfalso; apply hc; lsimp; exact ⟨h0, h1, h2⟩

theorem db16 (h : 16 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨16, h⟩) l ↔ ∃ x0 x1, l = [x0, x1] ∧ tg x0 = .cl ∧ IsCl (co x0 0) ∧
      ((tg x1 = .cl ∧ ClSucc (co x0 0) (co x1 0)) ∨ (tg x1 = .e ∧ ClMax (co x0 0))) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.mp (hl.trans ar16)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc h1 h2
    · lsimp
      simp only [Formula.realize_inf, realize_clF, realize_clsuccF] at hR
      exact ⟨x0, x1, rfl, hc, by simpa using hR.1, Or.inl ⟨h1, by simpa using hR.2⟩⟩
    · lsimp
      simp only [Formula.realize_inf, realize_clF, realize_clmaxF] at hR
      exact ⟨x0, x1, rfl, hc, by simpa using hR.1, Or.inr ⟨h2, by simpa using hR.2⟩⟩
    · simp at hR
    · simp at hR
  · rintro ⟨x0, x1, rfl, h0, hcl, h1⟩
    refine ⟨ar16.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc hc1 hc2
    · lsimp
      simp only [Formula.realize_inf, realize_clF, realize_clsuccF]
      refine ⟨by simpa using hcl, ?_⟩
      rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
      · simpa using h
      · lsimp; rw [h] at hc1; simp at hc1
    · lsimp
      simp only [Formula.realize_inf, realize_clF, realize_clmaxF]
      refine ⟨by simpa using hcl, ?_⟩
      rcases h1 with ⟨h, -⟩ | ⟨-, h⟩
      · lsimp; exact absurd h hc1
      · simpa using h
    · exfalso; lsimp; rcases h1 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hc1 h
      · exact hc2 h
    · exfalso; apply hc; lsimp; exact h0

theorem db17 (h : 17 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨17, h⟩) l ↔ ∃ x0, l = [x0] ∧ tg x0 = .e := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, rfl⟩ := length_eq_one' (hl.trans ar17)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp; exact ⟨x0, rfl, hc⟩
    · simp at hR
  · rintro ⟨x0, rfl, h0⟩
    refine ⟨ar17.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · simp
    · exfalso; apply hc; lsimp; exact h0

theorem db21 (h : 21 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨21, h⟩) l ↔ ∃ x0, l = [x0] ∧ tg x0 = .cl ∧ IsCl (co x0 0) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, rfl⟩ := length_eq_one' (hl.trans ar21)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp; exact ⟨x0, rfl, hc, by simpa using hR⟩
    · simp at hR
  · rintro ⟨x0, rfl, h0, hc0⟩
    refine ⟨ar21.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp; simpa using hc0
    · exfalso; apply hc; lsimp; exact h0


theorem ocTag_inj {n m : Bool} : ocTag n = ocTag m ↔ n = m := by
  cases n <;> cases m <;> simp [ocTag]
theorem ocTag_ne_cl {n : Bool} : ocTag n ≠ .cl := by cases n <;> simp [ocTag]
theorem ocTag_cases (t : HTag) : t = .ocP ∨ t = .ocN ↔ ∃ n, t = ocTag n := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨n, rfl⟩; cases n <;> simp [ocTag]
theorem decide_ocN (n : Bool) : decide (ocTag n = HTag.ocN) = n := by cases n <;> simp [ocTag]

theorem db18 (h : 18 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨18, h⟩) l ↔ ∃ x0 x1, l = [x0, x1] ∧ tg x0 = .cl ∧ ∃ n, tg x1 = ocTag n ∧
      co x0 0 = co x1 0 ∧ OcFirst (co x1 0) (co x1 1) n := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.mp (hl.trans ar18)
    simp only [rDb, hRel, dbF] at hR
    split_ifs at hR with hc
    · lsimp
      obtain ⟨n, hn⟩ := (ocTag_cases _).mp hc.2
      simp only [Formula.realize_inf, realize_eqF0, realize_ocfirstF, hn, decide_ocN] at hR
      exact ⟨x0, x1, rfl, hc.1, n, hn, by simpa using hR.1, by simpa using hR.2⟩
    · simp at hR
  · rintro ⟨x0, x1, rfl, h0, n, h1, heq, hf⟩
    refine ⟨ar18.symm, ?_⟩
    simp only [rDb, hRel, dbF]
    split_ifs with hc
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_ocfirstF, h1, decide_ocN]
      exact ⟨by simpa using heq, by simpa using hf⟩
    · exfalso; apply hc; lsimp; exact ⟨h0, (ocTag_cases _).mpr ⟨n, h1⟩⟩

theorem db20 (h : 20 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨20, h⟩) l ↔ ∃ x0 x1 x2, l = [x0, x1, x2] ∧ ∃ n, tg x0 = ocTag n ∧
      tg x1 = .var ∧ tg x2 = bnTag n ∧ IsOcc (co x0 0) (co x0 1) n ∧ co x1 0 = co x0 1 := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, x2, rfl⟩ := List.length_eq_three.mp (hl.trans ar20)
    simp only [rDb, hRel, dbF, Formula.realize_iSup] at hR
    obtain ⟨n, hR⟩ := hR
    split_ifs at hR with hc
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_occF] at hR
      exact ⟨x0, x1, x2, rfl, n, hc.1, hc.2.1, hc.2.2, by simpa using hR.1, by simpa using hR.2⟩
    · simp at hR
  · rintro ⟨x0, x1, x2, rfl, n, h0, h1, h2, ho, heq⟩
    refine ⟨ar20.symm, ?_⟩
    simp only [rDb, hRel, dbF, Formula.realize_iSup]
    refine ⟨n, ?_⟩
    split_ifs with hc
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_occF]
      exact ⟨by simpa using ho, by simpa using heq⟩
    · exfalso; apply hc; lsimp; exact ⟨h0, h1, h2⟩

theorem db19 (h : 19 ∈ edbPreds qH) (l : List (Out A)) :
    RelOn (rDb ⟨19, h⟩) l ↔ ∃ x0 x1 x2 x3, l = [x0, x1, x2, x3] ∧ ∃ n, tg x0 = ocTag n ∧
      tg x1 = .var ∧ tg x2 = bnTag n ∧ IsOcc (co x0 0) (co x0 1) n ∧ co x1 0 = co x0 1 ∧
      ((tg x3 = .cl ∧ co x3 0 = co x0 0 ∧ OcMax (co x0 0) (co x0 1) n) ∨
       (∃ n', tg x3 = ocTag n' ∧ co x3 0 = co x0 0 ∧
          OcSucc (co x0 0) (co x0 1) n (co x3 1) n')) := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (hl.trans ar19)
    simp only [rDb, hRel, dbF, Formula.realize_iSup] at hR
    obtain ⟨n, hR⟩ := hR
    split_ifs at hR with hc hc3
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_occF, realize_ocmaxF] at hR
      exact ⟨x0, x1, x2, x3, rfl, n, hc.1, hc.2.1, hc.2.2, by simpa using hR.1,
        by simpa using hR.2.1, Or.inl ⟨hc3, by simpa using hR.2.2.1, by simpa using hR.2.2.2⟩⟩
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_occF, Formula.realize_iSup] at hR
      obtain ⟨h1, h2, n', h3⟩ := hR
      by_cases hc4 : tg x3 = ocTag n'
      · simp only [hc4, ↓reduceIte, Formula.realize_inf, realize_eqF0, realize_ocsuccF] at h3
        exact ⟨x0, x1, x2, x3, rfl, n, hc.1, hc.2.1, hc.2.2, by simpa using h1,
          by simpa using h2, Or.inr ⟨n', hc4, by simpa using h3.1, by simpa using h3.2⟩⟩
      · simp only [hc4, ↓reduceIte] at h3; simp at h3
    · simp at hR
  · rintro ⟨x0, x1, x2, x3, rfl, n, h0, h1, h2, ho, heq, h3⟩
    refine ⟨ar19.symm, ?_⟩
    simp only [rDb, hRel, dbF, Formula.realize_iSup]
    refine ⟨n, ?_⟩
    split_ifs with hc hc3
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_occF, realize_ocmaxF]
      rcases h3 with ⟨-, h3a, h3b⟩ | ⟨n', h3t, -, -⟩
      · exact ⟨by simpa using ho, by simpa using heq, by simpa using h3a, by simpa using h3b⟩
      · exfalso; rw [h3t] at hc3; exact ocTag_ne_cl hc3
    · lsimp
      simp only [Formula.realize_inf, realize_eqF0, realize_occF, Formula.realize_iSup]
      rcases h3 with ⟨h3t, -, -⟩ | ⟨n', h3t, h3a, h3b⟩
      · exact absurd h3t hc3
      · refine ⟨by simpa using ho, by simpa using heq, n', ?_⟩
        simp only [h3t, ↓reduceIte, Formula.realize_inf, realize_eqF0, realize_ocsuccF]
        exact ⟨by simpa using h3a, by simpa using h3b⟩
    · exfalso; apply hc; lsimp; exact ⟨h0, h1, h2⟩

end Hard
