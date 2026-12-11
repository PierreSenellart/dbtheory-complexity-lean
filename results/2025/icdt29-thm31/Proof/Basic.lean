import Proof.View
import Proof.Fo

/-!
# Basic predicates on positions and their reading on the view
-/

namespace FCD

open Problem Spec FirstOrder Language Structure

/-! ### Letters of tokens -/

/-- The digit class of a letter, forgetting the kind. -/
def dcl : Sym → ℕ
  | .zero _ => 0
  | .one _ => 1
  | .bit _ false => 2
  | .bit _ true => 3
  | .tally => 4

/-- The letter of a given kind and digit class. -/
def ofDcl (k : Kind) : ℕ → Sym
  | 0 => .zero k
  | 1 => .one k
  | 2 => .bit k false
  | 3 => .bit k true
  | _ => .tally

/-- The digit classes of the binary writing of `n`. -/
def dclList (n : ℕ) : List ℕ :=
  if n = 0 then [0] else 1 :: (binTail n).map (fun b => if b then 3 else 2)

theorem map_dcl_numSyms (k : Kind) (n : ℕ) : (numSyms k n).map dcl = dclList n := by
  unfold numSyms dclList
  split_ifs
  · rfl
  · simp only [List.map_cons, List.map_map, List.cons.injEq]
    exact ⟨rfl, List.map_congr_left fun b _ => by cases b <;> rfl⟩

theorem numSyms_eq_map (k : Kind) (n : ℕ) : numSyms k n = (dclList n).map (ofDcl k) := by
  unfold numSyms dclList
  split_ifs
  · rfl
  · simp only [List.map_cons, List.map_map, List.cons.injEq]
    exact ⟨rfl, List.map_congr_left fun b _ => by cases b <;> rfl⟩

theorem numSyms_dcl_inj {k k' : Kind} {n n' : ℕ}
    (h : (numSyms k n).map dcl = (numSyms k' n').map dcl) : n = n' := by
  rw [map_dcl_numSyms, map_dcl_numSyms] at h
  have h1 : numSyms k n = numSyms k n' := by rw [numSyms_eq_map, numSyms_eq_map, h]
  have h2 := decodeTok_syms (.num k n)
  have h3 := decodeTok_syms (.num k n')
  simp only [Tok.syms] at h2 h3
  rw [h1, h3] at h2
  exact (Tok.num.inj h2).2.symm

theorem numSyms_dcl_iff (k k' : Kind) (n n' : ℕ) :
    (numSyms k n).map dcl = (numSyms k' n').map dcl ↔ n = n' :=
  ⟨numSyms_dcl_inj, fun h => by rw [h, map_dcl_numSyms, map_dcl_numSyms]⟩

theorem isStart_getElem_syms (t : Tok) (d : ℕ) (hd : d < t.syms.length) :
    (t.syms[d]).isStart = true ↔ d = 0 := by
  cases t with
  | num k n =>
    simp only [Tok.syms, numSyms] at hd ⊢
    split_ifs at hd ⊢ with hn
    · simp at hd; subst hd; simp [Sym.isStart]
    · cases d with
      | zero => simp [Sym.isStart]
      | succ d => simp [Sym.isStart]
  | tally =>
    simp only [Tok.syms, List.length_singleton] at hd
    have : d = 0 := by omega
    subst this; simp [Tok.syms, Sym.isStart]

theorem kind_getElem_syms (t : Tok) (d : ℕ) (hd : d < t.syms.length) :
    (t.syms[d]).kind = t.kind :=
  kind_of_mem_syms t _ (List.getElem_mem hd)

theorem syms_eq_tally_iff (t : Tok) (d : ℕ) (hd : d < t.syms.length) :
    t.syms[d] = .tally ↔ t = .tally := by
  constructor
  · intro h
    have := kind_getElem_syms t d hd
    rw [h] at this
    cases t with
    | num k n => simp [Sym.kind, Tok.kind] at this
    | tally => rfl
  · rintro rfl
    simp only [Tok.syms, List.length_singleton] at hd
    have : d = 0 := by omega
    subst this; rfl

/-! ### Predicates on elements of a word structure -/

section Preds

variable {A : Type} [Spec.L.Structure A]

/-- `a` begins a token. -/
def TS (a : A) : Prop := ∃ c : Sym, c.isStart = true ∧ RelMap (symR c) ![a]

/-- `a` has kind `K`. -/
def KindIs (K : Kind) (a : A) : Prop := ∃ c : Sym, c.kind = some K ∧ RelMap (symR c) ![a]

/-- `a` is a tally. -/
def IsTal (a : A) : Prop := RelMap (symR .tally) ![a]

variable {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem ts_iff (a : A) : TS a ↔ dg e a = 0 := by
  unfold TS
  simp only [sym_iff e]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact (isStart_getElem_syms _ _ _).mp hc
  · intro h; exact ⟨_, (isStart_getElem_syms _ _ (dg_lt' e a)).mpr h, rfl⟩

theorem kindIs_iff (K : Kind) (a : A) : KindIs K a ↔ (tk e a).kind = some K := by
  unfold KindIs
  simp only [sym_iff e]
  constructor
  · rintro ⟨c, hc, rfl⟩; rwa [kind_getElem_syms] at hc
  · intro h; exact ⟨_, by rw [kind_getElem_syms]; exact h, rfl⟩

theorem isTal_iff (a : A) : IsTal a ↔ tk e a = .tally := by
  unfold IsTal
  rw [sym_iff e]
  exact syms_eq_tally_iff _ _ _

end Preds

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure

section Idx

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- The index of an element in the word. -/
def idx (a : A) : ℕ := (e a).val

theorem idx_lt_iff (a b : A) : RelMap ltR ![a, b] ↔ idx e a < idx e b := by
  rw [← e.map_rel ltR (![a, b])]
  have : (e ∘ ![a, b]) = ![e a, e b] := by ext i; fin_cases i <;> rfl
  rw [this, word_lt, Fin.lt_def]
  rfl

theorem idx_inj {a b : A} (h : idx e a = idx e b) : a = b :=
  e.injective (Fin.ext h)

theorem idx_lt_card (a : A) : idx e a < (ser j).length := (e a).isLt

theorem exists_idx (i : ℕ) (hi : i < (ser j).length) : ∃ a : A, idx e a = i :=
  ⟨e.symm ⟨i, hi⟩, by simp [idx]⟩

theorem idx_eq' (a : A) : idx e a = bstart F (kt j) (ti e a) + dg e a := idx_eq e a

theorem len_tk (a : A) : (F ((kt j)[ti e a]'(ti_lt e a))).length = (tk e a).syms.length := rfl

theorem tk_eq_of_ti' (a b : A) (h : ti e a = ti e b) : tk e a = tk e b := by
  simp only [tk, h]

/-- Elements of the same token as a token start, by index. -/
theorem ti_eq_iff_idx (p x : A) (hp : dg e p = 0) :
    ti e x = ti e p ↔ idx e p ≤ idx e x ∧ idx e x < idx e p + (tk e p).syms.length := by
  rw [idx_eq', idx_eq', hp, Nat.add_zero]
  constructor
  · intro h
    have hx := dg_lt' e x
    rw [tk_eq_of_ti' e x p h] at hx
    rw [h]
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    have hx := dg_lt' e x
    rcases lt_trichotomy (ti e x) (ti e p) with hlt | heq | hgt
    · have hl := bstart_succ F (kt j) (ti e x) (ti_lt e x)
      rw [len_tk] at hl
      have := bstart_mono F (kt j) (show ti e x + 1 ≤ ti e p by omega)
      omega
    · exact heq
    · have hl := bstart_succ F (kt j) (ti e p) (ti_lt e p)
      rw [len_tk] at hl
      have := bstart_mono F (kt j) (show ti e p + 1 ≤ ti e x by omega)
      omega

/-- The element at a given digit of the token of a token start. -/
theorem exists_digit (p : A) (hp : dg e p = 0) (d : ℕ) (hd : d < (tk e p).syms.length) :
    ∃ x : A, ti e x = ti e p ∧ dg e x = d ∧ idx e x = idx e p + d := by
  obtain ⟨x, h1, h2⟩ := exists_of e (ti e p) d (ti_lt e p) hd
  refine ⟨x, h1, h2, ?_⟩
  rw [idx_eq', idx_eq', h1, h2, hp]
  omega

theorem tk_eq_of_ti (a b : A) (h : ti e a = ti e b) : tk e a = tk e b := by
  simp only [tk, h]

theorem kk_eq_of_ti (a b : A) (h : ti e a = ti e b) : kk e a = kk e b := by
  simp only [kk, h]

end Idx

/-! ### Shapes of keys -/

theorem atomHd_kind (φ : Atom) : (atomHd φ).kind = some .eqv ∨ (atomHd φ).kind = some .rsym := by
  cases φ <;> simp [atomHd, Tok.kind]

theorem atomIt_kind (φ : Atom) (t : Tok) (h : t ∈ atomIt φ) :
    t.kind = some .pterm ∨ t.kind = some .pvar ∨ t.kind = some .rarg := by
  cases φ with
  | eq x α =>
    simp only [atomIt, List.mem_map] at h
    obtain ⟨s, -, rfl⟩ := h
    cases s <;> simp [psymTok, Tok.kind]
  | rel R args =>
    simp only [atomIt, List.mem_map] at h
    obtain ⟨y, -, rfl⟩ := h
    simp [Tok.kind]

theorem valid_cases {j : Instance} {k : List ℕ} {t : Tok} (h : Valid j k t) :
    (k = [0] ∧ t.kind = some .univ) ∨ (∃ m, k = [1, m, 0] ∧ t.kind = some .rel) ∨
    (∃ m i, k = [1, m, 1, i] ∧ t = .tally) ∨ (k = [2] ∧ t.kind = some .ans) ∨
    (∃ r, k = [3, r, 0] ∧ t.kind = some .head) ∨ (∃ r i, k = [3, r, 1, i] ∧ t.kind = some .harg) ∨
    (∃ r a, k = [3, r, 2, a, 0] ∧ (t.kind = some .eqv ∨ t.kind = some .rsym)) ∨
    (∃ r a i, k = [3, r, 2, a, 1, i] ∧
      (t.kind = some .pterm ∨ t.kind = some .pvar ∨ t.kind = some .rarg)) ∨
    (∃ l, k = [4, l] ∧ t.kind = some .letter) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨m, p, -, rfl, rfl⟩ | ⟨m, p, i, -, -, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨r, ρ, -, rfl, rfl⟩ | ⟨r, ρ, i, x, -, -, rfl, rfl⟩ | ⟨r, ρ, a, φ, -, -, rfl, rfl⟩ |
    ⟨r, ρ, a, φ, i, -, hφ, ht, rfl⟩ | ⟨l, a, -, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨m, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, i, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, i, rfl, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a, rfl, atomHd_kind φ⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨r, a, i, rfl, atomIt_kind φ t (List.mem_of_getElem? ht)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl, rfl⟩)))))))

end FCD
