import Proof.Spider.Sem

/-!
# Compiling a swarm into a structure (Lemma 27(i) of the paper)

Every edge `(S, t, a)` of a finite swarm becomes a real spider: a head with an `H` atom to
`t, a` and thighs to *shared* knees, one knee per (leg, upper/lower, colour of the calf).
A homomorphic image of a spider query is then exactly an edge whose spider is in the domain of
the query, so the structure satisfies the TGDs of the compiled rules whenever the swarm satisfies
the rules.
-/

set_option linter.unusedSectionVars false

namespace Spider

open CQ3 ColoredStructure

/-- Indices of a spider are `< s`. -/
def SpBnd (s : ℕ) (S : Sp) : Prop := obnd s S.up ∧ obnd s S.lo

theorem spBnd_app {s : ℕ} {f : Q1} (hf : f.Bnd s) (S : Sp) : SpBnd s (app f S) := by
  obtain ⟨hI, hJ⟩ := hf
  constructor
  · simp only [app, odiff]; split <;> simp_all [obnd]
  · simp only [app, odiff]; split <;> simp_all [obnd]

theorem finite_spBnd (s : ℕ) : {S : Sp | SpBnd s S}.Finite := by
  have : {S : Sp | SpBnd s S} ⊆ Set.range (fun p : Color × Option (Fin s) × Option (Fin s) =>
      (⟨p.1, p.2.1.map (↑), p.2.2.map (↑)⟩ : Sp)) := by
    rintro ⟨c, u, l⟩ ⟨hu, hl⟩
    refine ⟨(c, u.pmap (fun i h => (⟨i, h⟩ : Fin s)) (fun i hi => by cases hi; simpa [obnd] using hu),
      l.pmap (fun i h => (⟨i, h⟩ : Fin s)) (fun i hi => by cases hi; simpa [obnd] using hl)), ?_⟩
    cases u <;> cases l <;> simp
  exact (Set.finite_range _).subset this

variable (s : ℕ) {V : Type} (E : Sp → V → V → Prop)

/-- The bounded edges of the swarm. -/
def Edge : Type := {e : Sp × V × V // E e.1 e.2.1 e.2.2 ∧ SpBnd s e.1}

theorem finite_edge [Finite V] : Finite (Edge s E) := by
  have hf : {e : Sp × V × V | E e.1 e.2.1 e.2.2 ∧ SpBnd s e.1}.Finite :=
    ((finite_spBnd s).prod (Set.finite_univ.prod Set.finite_univ)).subset
      (fun e he => ⟨he.2, trivial, trivial⟩)
  exact hf.to_subtype

/-- The domain: swarm vertices, heads (one per edge), knees, constants. -/
abbrev CDom : Type := V ⊕ Edge s E ⊕ (Fin s × Bool × Color) ⊕ Fin (2 * s)

variable {s E}

def head (e : Edge s E) : CDom s E := .inr (.inl e)
def knee (i : Fin s) (low : Bool) (c : Color) : CDom s E := .inr (.inr (.inl (i, low, c)))
def cst (c : Fin (2 * s)) : CDom s E := .inr (.inr (.inr c))
def vtx (x : V) : CDom s E := .inl x

def Edge.sp (e : Edge s E) : Sp := e.1.1
def Edge.t (e : Edge s E) : V := e.1.2.1
def Edge.a (e : Edge s E) : V := e.1.2.2

theorem head_inj {e e' : Edge s E} (h : (head e : CDom s E) = head e') : e = e' := by
  simpa [head] using h

variable (s E)

theorem cL_lt2 {s : ℕ} (i : Fin s) : cL i < 2 * s := by simp only [cL]; omega
theorem cU_lt2 {s : ℕ} (i : Fin s) : cU i < 2 * s := by simp only [cU]; omega

/-- The relations of the compiled structure. -/
def cRel (col : Color) (r : ℕ) : Set (List (CDom s E)) := {l |
  (r = rH ∧ ∃ e : Edge s E, e.sp.col = col ∧ l = [head e, vtx e.t, vtx e.a]) ∨
  (∃ i : Fin s, r = rTL i ∧ ∃ e : Edge s E, e.sp.col = col ∧
    l = [head e, knee i true (calfL e.sp i)]) ∨
  (∃ i : Fin s, r = rTU i ∧ ∃ e : Edge s E, e.sp.col = col ∧
    l = [head e, knee i false (calfU e.sp i)]) ∨
  (∃ i : Fin s, r = rCL i ∧ l = [knee i true col, cst ⟨cL i, cL_lt2 i⟩]) ∨
  (∃ i : Fin s, r = rCU i ∧ l = [knee i false col, cst ⟨cU i, cU_lt2 i⟩])}

theorem sig_get (s r : ℕ) (h : r + 1 < (sig s).arities.length) :
    (sig s).arities.get ⟨r + 1, h⟩ = 2 := by
  simp only [sig, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_replicate]

theorem cRel_typed (col : Color) (r : ℕ) (l : List (CDom s E)) (h : l ∈ cRel s E col r) :
    ∃ h : r < (sig s).arities.length, l.length = (sig s).arities.get ⟨r, h⟩ := by
  have hlen : (sig s).arities.length = 4 * s + 1 := by simp [sig]
  rcases h with ⟨rfl, e, -, rfl⟩ | ⟨i, rfl, e, -, rfl⟩ | ⟨i, rfl, e, -, rfl⟩ | ⟨i, rfl, rfl⟩ |
    ⟨i, rfl, rfl⟩
  · exact ⟨by simp [rH, hlen], by simp [sig, rH]⟩
  · have : rTL i < (sig s).arities.length := by simp [rTL, hlen]; omega
    refine ⟨this, ?_⟩
    have e : rTL ↑i = (4 * ↑i) + 1 := by simp [rTL]; omega
    simp only [e] at this ⊢; rw [sig_get]; rfl
  · have : rTU i < (sig s).arities.length := by simp [rTU, hlen]; omega
    refine ⟨this, ?_⟩
    have e : rTU ↑i = (4 * ↑i + 1) + 1 := by simp [rTU]; omega
    simp only [e] at this ⊢; rw [sig_get]; rfl
  · have : rCL i < (sig s).arities.length := by simp [rCL, hlen]; omega
    refine ⟨this, ?_⟩
    have e : rCL ↑i = (4 * ↑i + 2) + 1 := by simp [rCL]; omega
    simp only [e] at this ⊢; rw [sig_get]; rfl
  · have : rCU i < (sig s).arities.length := by simp [rCU, hlen]; omega
    refine ⟨this, ?_⟩
    have e : rCU ↑i = (4 * ↑i + 3) + 1 := by simp [rCU]; omega
    simp only [e] at this ⊢; rw [sig_get]; rfl

/-- The compiled structure. -/
def compile [Finite V] : ColoredStructure (sig s) where
  Dom := CDom s E
  finite := by
    have := finite_edge s E
    infer_instance
  const := cst
  const_injective := fun a b h => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
  green := cRel s E .green
  red := cRel s E .red
  green_typed := cRel_typed s E .green
  red_typed := cRel_typed s E .red

variable [Finite V]

theorem compile_interp (col : Color) : (compile s E).interp col = cRel s E col := by
  cases col <;> rfl

variable {s E}

/-- The values of the real spider of an edge. -/
def valsOf (e : Edge s E) : Vals (CDom s E) :=
  ⟨head e, vtx e.t, vtx e.a,
    fun i => if h : i < s then knee ⟨i, h⟩ true (calfL e.sp i) else vtx e.t,
    fun i => if h : i < s then knee ⟨i, h⟩ false (calfU e.sp i) else vtx e.t⟩

theorem rTL_inj {i j : ℕ} : rTL i = rTL j ↔ i = j := by simp [rTL]
theorem rTU_inj {i j : ℕ} : rTU i = rTU j ↔ i = j := by simp [rTU]
theorem rCL_inj {i j : ℕ} : rCL i = rCL j ↔ i = j := by simp [rCL]
theorem rCU_inj {i j : ℕ} : rCU i = rCU j ↔ i = j := by simp [rCU]

theorem cRel_H {col : Color} {l : List (CDom s E)} :
    l ∈ cRel s E col rH ↔ ∃ e : Edge s E, e.sp.col = col ∧ l = [head e, vtx e.t, vtx e.a] := by
  constructor
  · rintro (⟨-, h⟩ | ⟨i, h, -⟩ | ⟨i, h, -⟩ | ⟨i, h, -⟩ | ⟨i, h, -⟩)
    · exact h
    all_goals (simp only [rH, rTL, rTU, rCL, rCU] at h; omega)
  · intro h; exact Or.inl ⟨rfl, h⟩

theorem cRel_TL {col : Color} {i : Fin s} {l : List (CDom s E)} :
    l ∈ cRel s E col (rTL i) ↔ ∃ e : Edge s E, e.sp.col = col ∧
      l = [head e, knee i true (calfL e.sp i)] := by
  constructor
  · rintro (⟨h, -⟩ | ⟨j, h, hj⟩ | ⟨j, h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, -⟩)
    · simp [rH, rTL] at h
    · rw [rTL_inj, Fin.val_inj] at h; subst h; exact hj
    all_goals simp [rTU, rTL, rCL, rCU] at h; omega
  · intro h; exact Or.inr (Or.inl ⟨i, rfl, h⟩)

theorem cRel_TU {col : Color} {i : Fin s} {l : List (CDom s E)} :
    l ∈ cRel s E col (rTU i) ↔ ∃ e : Edge s E, e.sp.col = col ∧
      l = [head e, knee i false (calfU e.sp i)] := by
  constructor
  · rintro (⟨h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, hj⟩ | ⟨j, h, -⟩ | ⟨j, h, -⟩)
    · simp [rH, rTU] at h
    · simp [rTU, rTL] at h; omega
    · rw [rTU_inj, Fin.val_inj] at h; subst h; exact hj
    all_goals simp [rTU, rCL, rCU] at h; omega
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨i, rfl, h⟩))

theorem cRel_CL {col : Color} {i : Fin s} {l : List (CDom s E)} :
    l ∈ cRel s E col (rCL i) ↔ l = [knee i true col, cst ⟨cL i, cL_lt2 i⟩] := by
  constructor
  · rintro (⟨h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, hj⟩ | ⟨j, h, -⟩)
    · simp [rH, rCL] at h
    · simp [rCL, rTL] at h; omega
    · simp [rCL, rTU] at h; omega
    · rw [rCL_inj, Fin.val_inj] at h; subst h; exact hj
    · simp [rCL, rCU] at h; omega
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, h⟩)))

theorem cRel_CU {col : Color} {i : Fin s} {l : List (CDom s E)} :
    l ∈ cRel s E col (rCU i) ↔ l = [knee i false col, cst ⟨cU i, cU_lt2 i⟩] := by
  constructor
  · rintro (⟨h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, -⟩ | ⟨j, h, hj⟩)
    · simp [rH, rCU] at h
    · simp [rCU, rTL] at h; omega
    · simp [rCU, rTU] at h; omega
    · simp [rCU, rCL] at h; omega
    · rw [rCU_inj, Fin.val_inj] at h; subst h; exact hj
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, h⟩)))

theorem list3_eq {α : Type} {a b c a' b' c' : α} (h : [a, b, c] = [a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' := by simpa using h

theorem list2_eq {α : Type} {a b a' b' : α} (h : [a, b] = [a', b']) : a = a' ∧ b = b' := by
  simpa using h

/-- Real spiders of the compiled structure are exactly the edges. -/
theorem spAt_compile_iff (col : Color) (v : Vals (CDom s E)) (oU oL : Option ℕ) :
    SpAt (compile s E) col v (qcl col oL) (qcl col oU) ↔
      ∃ e : Edge s E, e.sp.col = col ∧ appl ⟨oU, oL⟩ e.sp ∧ v.z = head e ∧ v.t = vtx e.t ∧
        v.a = vtx e.a ∧ ∀ i < s, v.kl i = (valsOf e).kl i ∧ v.ku i = (valsOf e).ku i := by
  simp only [SpAt, compile_interp]
  constructor
  · rintro ⟨hH, hL⟩
    obtain ⟨e, hcol, he⟩ := cRel_H.1 hH
    obtain ⟨hz, ht, ha⟩ := list3_eq (α := CDom s E) he
    have hkl : ∀ i (hi : i < s), v.kl i = knee ⟨i, hi⟩ true (calfL e.sp i) := by
      intro i hi
      obtain ⟨e', -, he'⟩ := (cRel_TL (i := ⟨i, hi⟩)).1 (hL i hi).1
      have he' := list2_eq (α := CDom s E) he'
      rw [he'.1] at hz; rw [head_inj hz] at he'; exact he'.2
    have hku : ∀ i (hi : i < s), v.ku i = knee ⟨i, hi⟩ false (calfU e.sp i) := by
      intro i hi
      obtain ⟨e', -, he'⟩ := (cRel_TU (i := ⟨i, hi⟩)).1 (hL i hi).2.1
      have he' := list2_eq (α := CDom s E) he'
      rw [he'.1] at hz; rw [head_inj hz] at he'; exact he'.2
    refine ⟨e, hcol, ⟨?_, ?_⟩, hz, ht, ha, fun i hi => ⟨?_, ?_⟩⟩
    · rcases hu : e.sp.up with _ | j
      · exact Or.inl rfl
      · by_cases hj : oU = some j
        · exact Or.inr hj.symm
        · exfalso
          have hb : j < s := by have := e.2.2.1; rw [Edge.sp] at hu; rw [hu] at this; exact this
          have h3 := (hL j hb).2.2.2 col (by simp [qcl, hj])
          have h4 := (cRel_CU (i := ⟨j, hb⟩)).1 h3
          have h4 := (list2_eq (α := CDom s E) h4).1
          rw [hku j hb] at h4
          simp only [knee, calfU, hu, if_true, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
            true_and, hcol] at h4
          exact Color.flip_ne _ h4
    · rcases hu : e.sp.lo with _ | j
      · exact Or.inl rfl
      · by_cases hj : oL = some j
        · exact Or.inr hj.symm
        · exfalso
          have hb : j < s := by have := e.2.2.2; rw [Edge.sp] at hu; rw [hu] at this; exact this
          have h3 := (hL j hb).2.2.1 col (by simp [qcl, hj])
          have h4 := (cRel_CL (i := ⟨j, hb⟩)).1 h3
          have h4 := (list2_eq (α := CDom s E) h4).1
          rw [hkl j hb] at h4
          simp only [knee, calfL, hu, if_true, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
            true_and, hcol] at h4
          exact Color.flip_ne _ h4
    · simp [valsOf, hi, hkl i hi]
    · simp [valsOf, hi, hku i hi]
  · rintro ⟨e, hcol, happ, hz, ht, ha, hk⟩
    refine ⟨cRel_H.2 ⟨e, hcol, by rw [hz, ht, ha]; rfl⟩, fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
    · refine (cRel_TL (i := ⟨i, hi⟩)).2 ⟨e, hcol, ?_⟩
      rw [hz, (hk i hi).1]; simp only [valsOf, hi, dite_true]; rfl
    · refine (cRel_TU (i := ⟨i, hi⟩)).2 ⟨e, hcol, ?_⟩
      rw [hz, (hk i hi).2]; simp only [valsOf, hi, dite_true]; rfl
    · intro c hc
      simp only [qcl] at hc
      split_ifs at hc with hO
      cases hc
      refine (cRel_CL (i := ⟨i, hi⟩)).2 ?_
      rw [(hk i hi).1]
      simp only [valsOf, hi, dite_true]
      rw [calfL_of_appl happ (by simpa using hO), hcol]
      rfl
    · intro c hc
      simp only [qcl] at hc
      split_ifs at hc with hO
      cases hc
      refine (cRel_CU (i := ⟨i, hi⟩)).2 ?_
      rw [(hk i hi).2]
      simp only [valsOf, hi, dite_true]
      rw [calfU_of_appl happ (by simpa using hO), hcol]
      rfl

theorem appl_app {f : Q1} {S : Sp} (h : appl f S) : appl f (app f S) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · simp only [app, odiff, osub]; split <;> simp
  · simp only [app, odiff, osub]; split <;> simp

theorem kneeVals_eq {f : Q1} (hf : f.Bnd s) {v : Vals (CDom s E)} {e e' : Edge s E}
    (happ : appl f e.sp) (he' : e'.sp = app f e.sp)
    (hk : ∀ i < s, v.kl i = (valsOf e).kl i ∧ v.ku i = (valsOf e).ku i) :
    kneeVals v f = kneeVals (valsOf e') f := by
  obtain ⟨hI, hJ⟩ := hf
  unfold kneeVals
  congr 1
  · rcases hJ' : f.J with _ | j
    · rfl
    · rw [hJ'] at hJ
      simp only [obnd] at hJ
      simp only [(hk j hJ).1, valsOf, hJ, dite_true, he', calfL_app happ hJ']
  · rcases hI' : f.I with _ | j
    · rfl
    · rw [hI'] at hI
      simp only [obnd] at hI
      simp only [(hk j hI).2, valsOf, hI, dite_true, he', calfU_app happ hI']

/-- One TGD of a compiled rule holds in the compiled structure. -/
theorem compile_tgd (ρ : Rule) (hρ : ρ.Bnd s) (hsat : Rule.Sat E ρ) (col : Color)
    (b : List (compile s E).Dom) :
    (compile s E).SatCQ col (query s ρ) b → (compile s E).SatCQ col.flip (query s ρ) b := by
  rw [query_iff _ ρ hρ, query_iff _ ρ hρ]
  rintro ⟨v0, v1, hsh, hS0, hS1, rfl⟩
  obtain ⟨e1, hc1, hap1, -, ht1, ha1, hk1⟩ := (spAt_compile_iff col v0 _ _).1 hS0
  obtain ⟨e2, hc2, hap2, -, ht2, ha2, hk2⟩ := (spAt_compile_iff col v1 _ _).1 hS1
  have hcol : e1.sp.col = e2.sp.col := by rw [hc1, hc2]
  unfold Rule.Sat at hsat
  cases hamp : ρ.amp with
  | true =>
    rw [hamp] at hsat
    simp only [Shared, hamp] at hsh
    rw [ha1, ha2] at hsh
    have hy : e2.a = e1.a := Sum.inl_injective hsh
    obtain ⟨y', h1, h2⟩ := hsat e1.sp e2.sp e1.t e2.t e1.a e1.2.1 (by rw [← hy]; exact e2.2.1)
      hcol hap1 hap2
    let e1' : Edge s E := ⟨(app ρ.f1 e1.sp, e1.t, y'), h1, spBnd_app hρ.1 _⟩
    let e2' : Edge s E := ⟨(app ρ.f2 e2.sp, e2.t, y'), h2, spBnd_app hρ.2 _⟩
    refine ⟨valsOf e1', valsOf e2', ?_, ?_, ?_, ?_⟩
    · simp only [Shared, hamp]; rfl
    · refine (spAt_compile_iff col.flip _ _ _).2 ⟨e1', ?_, appl_app hap1, rfl, rfl, rfl,
        fun i _ => ⟨rfl, rfl⟩⟩
      show (app _ e1.sp).col = col.flip
      simp only [app, hc1]
    · refine (spAt_compile_iff col.flip _ _ _).2 ⟨e2', ?_, appl_app hap2, rfl, rfl, rfl,
        fun i _ => ⟨rfl, rfl⟩⟩
      show (app _ e2.sp).col = col.flip
      simp only [app, hc2]
    · have k1 : kneeVals v0 ρ.f1 = kneeVals (valsOf e1') ρ.f1 := kneeVals_eq hρ.1 hap1 rfl hk1
      have k2 : kneeVals v1 ρ.f2 = kneeVals (valsOf e2') ρ.f2 := kneeVals_eq hρ.2 hap2 rfl hk2
      simp only [freeVals, endsV, hamp, k1, k2, ht1, ht2]
      rfl
  | false =>
    rw [hamp] at hsat
    simp only [Shared, hamp] at hsh
    rw [ht1, ht2] at hsh
    have hx : e2.t = e1.t := Sum.inl_injective hsh
    obtain ⟨x', h1, h2⟩ := hsat e1.sp e2.sp e1.t e1.a e2.a e1.2.1 (by rw [← hx]; exact e2.2.1)
      hcol hap1 hap2
    let e1' : Edge s E := ⟨(app ρ.f1 e1.sp, x', e1.a), h1, spBnd_app hρ.1 _⟩
    let e2' : Edge s E := ⟨(app ρ.f2 e2.sp, x', e2.a), h2, spBnd_app hρ.2 _⟩
    refine ⟨valsOf e1', valsOf e2', ?_, ?_, ?_, ?_⟩
    · simp only [Shared, hamp]; rfl
    · refine (spAt_compile_iff col.flip _ _ _).2 ⟨e1', ?_, appl_app hap1, rfl, rfl, rfl,
        fun i _ => ⟨rfl, rfl⟩⟩
      show (app _ e1.sp).col = col.flip
      simp only [app, hc1]
    · refine (spAt_compile_iff col.flip _ _ _).2 ⟨e2', ?_, appl_app hap2, rfl, rfl, rfl,
        fun i _ => ⟨rfl, rfl⟩⟩
      show (app _ e2.sp).col = col.flip
      simp only [app, hc2]
    · have k1 : kneeVals v0 ρ.f1 = kneeVals (valsOf e1') ρ.f1 := kneeVals_eq hρ.1 hap1 rfl hk1
      have k2 : kneeVals v1 ρ.f2 = kneeVals (valsOf e2') ρ.f2 := kneeVals_eq hρ.2 hap2 rfl hk2
      simp only [freeVals, endsV, hamp, k1, k2, ha1, ha2]
      rfl

theorem compile_satTQ (R : List Rule) (hR : ∀ ρ ∈ R, ρ.Bnd s ∧ Rule.Sat E ρ) :
    (compile s E).SatTQ (R.map (query s)) := by
  intro q hq b _
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hq
  exact ⟨compile_tgd ρ (hR ρ hρ).1 (hR ρ hρ).2 .green b,
    compile_tgd ρ (hR ρ hρ).1 (hR ρ hρ).2 .red b⟩

theorem compile_query0 (col : Color) :
    (compile s E).SatCQ col (query0 s) [] ↔ ∃ x y, E (full col) x y := by
  rw [query0_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨e, hc, ⟨hu, hl⟩, -⟩ := (spAt_compile_iff col v none none).1 hv
    have : e.sp = full col := by
      have h1 : e.sp.up = none := by rcases hu with h | h <;> exact h
      have h2 : e.sp.lo = none := by rcases hl with h | h <;> exact h
      have e0 : e.sp = ⟨e.sp.col, e.sp.up, e.sp.lo⟩ := rfl
      rw [e0, hc, h1, h2]; rfl
    refine ⟨e.t, e.a, ?_⟩
    rw [← this]; exact e.2.1
  · rintro ⟨x, y, h⟩
    let e : Edge s E := ⟨(full col, x, y), h, trivial, trivial⟩
    exact ⟨valsOf e, (spAt_compile_iff col _ _ _).2 ⟨e, rfl, ⟨Or.inl rfl, Or.inl rfl⟩, rfl, rfl,
      rfl, fun i _ => ⟨rfl, rfl⟩⟩⟩

variable (s) in
/-- **L01, compile direction**: a finite swarm satisfying the rules, with a full green spider and
no full red spider, gives a no-instance. -/
theorem not_isYes_of_swarm (R : List Rule) (hR : ∀ ρ ∈ R, ρ.Bnd s)
    (hsat : ∀ ρ ∈ R, Rule.Sat E ρ) (hg : ∃ x y, E (full .green) x y)
    (hr : ¬ ∃ x y, E (full .red) x y) : ¬ IsYes (inst s R) := by
  rintro ⟨-, -, h⟩
  have := h (compile s E) [] rfl (compile_satTQ R fun ρ hρ => ⟨hR ρ hρ, hsat ρ hρ⟩)
    ((compile_query0 .green).2 hg)
  exact hr ((compile_query0 .red).1 this)

end Spider
