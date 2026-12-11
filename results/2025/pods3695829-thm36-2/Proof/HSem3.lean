import Proof.HSem2

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem realize_hDom (t : HTag) (w : Fin 2 → A) : (hDom t).Realize w ↔
    match t with
    | .s | .z | .o | .e | .posB => w 0 = w 1 ∧ ∀ y, w 0 ≤ y
    | .var | .cl => w 0 = w 1
    | .ocP | .ocN => True
    | .posU => w 0 = w 1 ∧ Univ (w 0) := by
  cases t <;> simp [hDom]

theorem dom_of (e : Out A) : (hDom (tg e)).Realize (fun j => co e j) := e.2

theorem coords_eq (e : Out A) (h : tg e ≠ .ocP ∧ tg e ≠ .ocN) : co e 0 = co e 1 := by
  have := (realize_hDom _ _).mp (dom_of e)
  obtain ⟨h1, h2⟩ := h
  revert this
  cases htg : tg e <;> simp_all

theorem coord_min (e : Out A) (h : tg e = .s ∨ tg e = .z ∨ tg e = .o ∨ tg e = .e ∨ tg e = .posB) :
    ∀ y, co e 0 ≤ y := by
  have := (realize_hDom _ _).mp (dom_of e)
  rcases h with h|h|h|h|h <;> rw [h] at this <;> exact this.2

theorem coord_univ (e : Out A) (h : tg e = .posU) : Univ (co e 0) := by
  have := (realize_hDom _ _).mp (dom_of e)
  rw [h] at this; exact this.2

theorem out_ext {e e' : Out A} (ht : tg e = tg e') (h0 : co e 0 = co e' 0) (h1 : co e 1 = co e' 1) :
    e = e' := by
  apply Subtype.ext
  apply Prod.ext ht
  funext j
  fin_cases j
  · exact h0
  · exact h1

section Enc

variable (m : A) (hm : ∀ y, m ≤ y)
include hm

def mkOut (t : HTag) (w : Fin 2 → A) (h : (hDom t).Realize w) : Out A := ⟨(t, w), h⟩

def fC : Cst A → Out A
  | .s => mkOut .s ![m, m] ((realize_hDom _ _).mpr ⟨rfl, hm⟩)
  | .z => mkOut .z ![m, m] ((realize_hDom _ _).mpr ⟨rfl, hm⟩)
  | .o => mkOut .o ![m, m] ((realize_hDom _ _).mpr ⟨rfl, hm⟩)
  | .e => mkOut .e ![m, m] ((realize_hDom _ _).mpr ⟨rfl, hm⟩)
  | .var x => mkOut .var ![x, x] ((realize_hDom _ _).mpr rfl)
  | .cl c => mkOut .cl ![c, c] ((realize_hDom _ _).mpr rfl)
  | .oc c x n => mkOut (ocTag n) ![c, x] ((realize_hDom _ _).mpr (by cases n <;> simp [ocTag]))

def pB : Out A := mkOut .posB ![m, m] ((realize_hDom _ _).mpr ⟨rfl, hm⟩)

omit hm in
def pU (u : A) (hu : Univ u) : Out A := mkOut .posU ![u, u] ((realize_hDom _ _).mpr ⟨rfl, hu⟩)

theorem gC_fC (a : Cst A) : gC (fC m hm a) = a := by
  cases a with
  | oc c x n => cases n <;> simp [fC, mkOut, gC, ocTag, co, tg]
  | _ => simp [fC, mkOut, gC, co, tg]

theorem fC_inj : Function.Injective (fC m hm) := fun a b h => by
  rw [← gC_fC m hm a, ← gC_fC m hm b, h]

theorem nonPos_fC (a : Cst A) : NonPos (fC m hm a) := by
  cases a with
  | oc c x n => cases n <;> simp [fC, mkOut, NonPos, ocTag]
  | _ => simp [fC, mkOut, NonPos]

theorem fC_gC {e : Out A} (he : NonPos e) : fC m hm (gC e) = e := by
  obtain ⟨hb, hu⟩ := he
  have hmin : (tg e = .s ∨ tg e = .z ∨ tg e = .o ∨ tg e = .e) → co e 0 = m ∧ co e 1 = m := by
    intro h
    have h1 := coord_min e (by rcases h with h|h|h|h <;> simp [h])
    have h2 := coords_eq e (by rcases h with h|h|h|h <;> simp [h])
    have : co e 0 = m := le_antisymm (h1 m) (hm _)
    exact ⟨this, h2 ▸ this⟩
  have key : ∀ t (w : Fin 2 → A) (h : (hDom t).Realize w), tg e = t → co e 0 = w 0 →
      co e 1 = w 1 → fC m hm (gC e) = mkOut t w h → fC m hm (gC e) = e := by
    intro t w h h1 h2 h3 h4
    rw [h4]; exact (out_ext h1.symm h2.symm h3.symm)
  cases ht : tg e
  · obtain ⟨a, b⟩ := hmin (by simp [ht])
    exact key .s ![m, m] _ ht (by simp [a]) (by simp [b]) (by rw [gC_of_s ht]; rfl)
  · obtain ⟨a, b⟩ := hmin (by simp [ht])
    exact key .z ![m, m] _ ht (by simp [a]) (by simp [b]) (by rw [gC_of_z ht]; rfl)
  · obtain ⟨a, b⟩ := hmin (by simp [ht])
    exact key .o ![m, m] _ ht (by simp [a]) (by simp [b]) (by rw [gC_of_o ht]; rfl)
  · obtain ⟨a, b⟩ := hmin (by simp [ht])
    exact key .e ![m, m] _ ht (by simp [a]) (by simp [b]) (by rw [gC_of_e ht]; rfl)
  · have h2 := coords_eq e (by simp [ht])
    exact key .var ![co e 0, co e 0] _ ht (by simp) (by simp [h2]) (by rw [gC_of_var ht]; rfl)
  · have h2 := coords_eq e (by simp [ht])
    exact key .cl ![co e 0, co e 0] _ ht (by simp) (by simp [h2]) (by rw [gC_of_cl ht]; rfl)
  · exact key (ocTag false) ![co e 0, co e 1] _ (by rw [ht]; rfl) (by simp) (by simp)
      (by rw [gC_of_oc (n := false) (by rw [ht]; rfl)]; rfl)
  · exact key (ocTag true) ![co e 0, co e 1] _ (by rw [ht]; rfl) (by simp) (by simp)
      (by rw [gC_of_oc (n := true) (by rw [ht]; rfl)]; rfl)
  · exact absurd ht hb
  · exact absurd ht hu

theorem pB_unique {e : Out A} (h : tg e = .posB) : e = pB m hm := by
  have h1 := coord_min e (by simp [h])
  have h2 := coords_eq e (by simp [h])
  have : co e 0 = m := le_antisymm (h1 m) (hm _)
  exact out_ext (by simp [pB, mkOut, h, tg]) (by simp [pB, mkOut, this, co])
    (by simp [pB, mkOut, ← h2, this, co])

omit hm in
theorem pU_eq {e : Out A} (h : tg e = .posU) : e = pU (co e 0) (coord_univ e h) := by
  have h2 := coords_eq e (by simp [h])
  exact out_ext (by simp [pU, mkOut, h, tg]) (by simp [pU, mkOut, co])
    (by simp [pU, mkOut, h2, co])

end Enc

/-! ### The other relations -/

theorem ans_iff (t : List (Out A)) : RelOn (rAns qH) t ↔ ∃ x0, t = [x0] ∧ tg x0 = .s := by
  rw [relOn_iff]
  constructor
  · rintro ⟨hl, hR⟩
    obtain ⟨x0, rfl⟩ := length_eq_one' (hl.trans arAns)
    simp only [rAns, hRel] at hR
    split_ifs at hR with hc
    · exact ⟨x0, rfl, hc⟩
    · simp at hR
  · rintro ⟨x0, rfl, h0⟩
    refine ⟨arAns.symm, ?_⟩
    simp only [rAns, hRel]
    split_ifs with hc
    · simp
    · exact absurd h0 hc

theorem isPos_iff (x : Out A) : IsPos qH x ↔ tg x = .posB ∨ tg x = .posU := by
  unfold IsPos
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [hInterp, rPos, hRel]
  split_ifs with hc
  · simpa using hc
  · simpa using hc

theorem leRel_iff (x y : Out A) : LeRel qH x y ↔
    (tg x = .posB ∧ (tg y = .posB ∨ tg y = .posU)) ∨
    (tg x = .posU ∧ tg y = .posU ∧ (co x 0 = co y 0 ∨ QPrec (co x 0) (co y 0))) := by
  unfold LeRel
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [hInterp, rLe, hRel, leRelF]
  split_ifs with h1 h2
  · simp only [Formula.realize_top, true_iff]; exact Or.inl (by simpa using h1)
  · simp only [Formula.realize_sup, realize_eqF0, realize_precF]
    simp at h2
    simp [h2]
  · simp only [Formula.realize_bot, false_iff]
    simp at h1 h2
    rintro (⟨a, b⟩ | ⟨a, b, -⟩)
    · have := h1 a; tauto
    · exact h2 a b

end Hard
