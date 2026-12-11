import Proof.Keys
import Proof.Blocks

/-!
# Reading a structure isomorphic to the word structure of `ser j`

Each element `a` sits at digit `dg a` of the token number `ti a` of `kt j`.
-/

namespace FCD

open Problem Spec FirstOrder Language Structure

/-- The letters of an annotated token. -/
def F (x : List ℕ × Tok) : List Sym := x.2.syms

theorem ser_eq (j : Instance) : ser j = (kt j).flatMap F := by
  rw [ser, ← map_snd_kt, List.flatMap_map]
  rfl

theorem syms_ne_nil' (t : Tok) : t.syms ≠ [] := syms_ne_nil t

theorem syms_length_pos (t : Tok) : 0 < t.syms.length :=
  List.length_pos_iff.mpr (syms_ne_nil' t)

/-- Keys determine annotated tokens. -/
theorem kt_key_inj (j : Instance) {m m' : ℕ} (hm : m < (kt j).length) (hm' : m' < (kt j).length)
    (h : ((kt j)[m]).1 = ((kt j)[m']).1) : m = m' := by
  have hp := List.pairwise_iff_getElem.mp (pairwise_kt j)
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · have := hp m m' hm hm' hlt; simp [KLt, h] at this
  · rfl
  · have := hp m' m hm' hm hgt; simp [KLt, h] at this

theorem kt_key_lt_iff (j : Instance) {m m' : ℕ} (hm : m < (kt j).length)
    (hm' : m' < (kt j).length) : ((kt j)[m]).1 < ((kt j)[m']).1 ↔ m < m' := by
  have hp := List.pairwise_iff_getElem.mp (pairwise_kt j)
  constructor
  · intro h
    rcases lt_trichotomy m m' with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (hp m' m hm' hm hgt) (not_lt.mpr h.le)
  · intro h; exact hp m m' hm hm' h

theorem kt_tok_unique (j : Instance) {k : List ℕ} {t t' : Tok} (h : (k, t) ∈ kt j)
    (h' : (k, t') ∈ kt j) : t = t' := by
  obtain ⟨m, hm, hme⟩ := List.getElem_of_mem h
  obtain ⟨m', hm', hme'⟩ := List.getElem_of_mem h'
  have := kt_key_inj j hm hm' (by rw [hme, hme'])
  subst this
  rw [hme] at hme'
  exact (Prod.mk.inj hme').2

section View

variable {j : Instance} {A : Type} [L.Structure A] (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem idx_lt (a : A) : (e a).val < ((kt j).flatMap F).length := by
  have := (e a).isLt
  rw [← ser_eq]
  exact this

theorem view_exists (a : A) :
    ∃ m d, ∃ hm : m < (kt j).length, d < (F (kt j)[m]).length ∧
      (e a).val = bstart F (kt j) m + d :=
  exists_bstart F (kt j) (e a).val (idx_lt e a)

/-- The token index of an element. -/
noncomputable def ti (a : A) : ℕ := (view_exists e a).choose

/-- The digit of an element within its token. -/
noncomputable def dg (a : A) : ℕ := (view_exists e a).choose_spec.choose

theorem ti_lt (a : A) : ti e a < (kt j).length :=
  (view_exists e a).choose_spec.choose_spec.choose

theorem dg_lt (a : A) : dg e a < (F ((kt j)[ti e a]'(ti_lt e a))).length :=
  (view_exists e a).choose_spec.choose_spec.choose_spec.1

theorem idx_eq (a : A) : (e a).val = bstart F (kt j) (ti e a) + dg e a :=
  (view_exists e a).choose_spec.choose_spec.choose_spec.2

/-- The key of the token of an element. -/
noncomputable def kk (a : A) : List ℕ := ((kt j)[ti e a]'(ti_lt e a)).1

/-- The token of an element. -/
noncomputable def tk (a : A) : Tok := ((kt j)[ti e a]'(ti_lt e a)).2

theorem mem_kt_kk (a : A) : (kk e a, tk e a) ∈ kt j := List.getElem_mem _

theorem valid_kk (a : A) : Valid j (kk e a) (tk e a) := (mem_kt j _ _).mp (mem_kt_kk e a)

theorem dg_lt' (a : A) : dg e a < (tk e a).syms.length := dg_lt e a

theorem lt_iff (a b : A) :
    RelMap ltR ![a, b] ↔ ti e a < ti e b ∨ (ti e a = ti e b ∧ dg e a < dg e b) := by
  rw [← e.map_rel ltR (![a, b])]
  have : (e ∘ ![a, b]) = ![e a, e b] := by ext i; fin_cases i <;> rfl
  rw [this, word_lt, Fin.lt_def, idx_eq, idx_eq]
  exact bstart_add_lt_iff F (kt j) (ti_lt e a) (ti_lt e b) (dg_lt e a) (dg_lt e b)

theorem sym_iff (c : Sym) (a : A) :
    RelMap (symR c) ![a] ↔ (tk e a).syms[dg e a]'(dg_lt' e a) = c := by
  rw [← e.map_rel (symR c) (![a])]
  have : (e ∘ ![a]) = ![e a] := by ext i; fin_cases i; rfl
  rw [this, word_sym]
  have key : ∀ (s s' : List Sym) (_ : s = s') (i : ℕ) (hi : i < s.length) (hi' : i < s'.length),
      s[i] = s'[i] := by intros; subst_vars; rfl
  have h1 : (ser j).get (e a) = ((kt j).flatMap F)[(e a).val]'(idx_lt e a) :=
    key _ _ (ser_eq j) _ _ _
  rw [h1]
  have h2 := getElem_flatMap_bstart F (kt j) (ti e a) (dg e a) (ti_lt e a) (dg_lt e a)
    (by rw [← idx_eq]; exact idx_lt e a)
  have h3 : ((kt j).flatMap F)[(e a).val]'(idx_lt e a) =
      ((kt j).flatMap F)[bstart F (kt j) (ti e a) + dg e a]'(by rw [← idx_eq]; exact idx_lt e a) := by
    congr 1; exact idx_eq e a
  rw [h3, h2]
  rfl

theorem ext_of (a b : A) (h1 : ti e a = ti e b) (h2 : dg e a = dg e b) : a = b := by
  apply e.injective
  apply Fin.ext
  rw [idx_eq, idx_eq, h1, h2]

theorem exists_of (m d : ℕ) (hm : m < (kt j).length) (hd : d < (F (kt j)[m]).length) :
    ∃ a : A, ti e a = m ∧ dg e a = d := by
  have hlt := bstart_add_lt F (kt j) m d hm hd
  rw [← ser_eq] at hlt
  let i : Fin (wordPres (ser j)).card := ⟨bstart F (kt j) m + d, hlt⟩
  refine ⟨e.symm i, ?_⟩
  have h := idx_eq e (e.symm i)
  rw [show e (e.symm i) = i from e.apply_symm_apply i] at h
  exact (bstart_add_inj F (kt j) hm (ti_lt e _) hd (dg_lt e _) h).imp Eq.symm Eq.symm

theorem kk_lt_iff (a b : A) : kk e a < kk e b ↔ ti e a < ti e b :=
  kt_key_lt_iff j (ti_lt e a) (ti_lt e b)

theorem kk_eq_iff (a b : A) : kk e a = kk e b ↔ ti e a = ti e b :=
  ⟨kt_key_inj j (ti_lt e a) (ti_lt e b), fun h => by simp only [kk, h]⟩

theorem tk_eq_of_kk (a b : A) (h : kk e a = kk e b) : tk e a = tk e b := by
  have := (kk_eq_iff e a b).mp h
  simp only [tk, this]

/-- Every valid key, at every digit, is the key of some element. -/
theorem exists_of_valid (k : List ℕ) (t : Tok) (h : Valid j k t) (d : ℕ)
    (hd : d < t.syms.length) : ∃ a : A, kk e a = k ∧ tk e a = t ∧ dg e a = d := by
  obtain ⟨m, hm, hme⟩ := List.getElem_of_mem ((mem_kt j k t).mpr h)
  obtain ⟨a, ha1, ha2⟩ := exists_of e m d hm (by simp only [F, hme]; exact hd)
  refine ⟨a, ?_, ?_, ha2⟩
  · simp only [kk, ha1, hme]
  · simp only [tk, ha1, hme]

end View

end FCD
