import Problem

/-!
# The gadget: minimization of a two-atom forest-shaped CRPQ is language containment

For regular expressions `F` and `R` over letters other than `$ = 13` and `c = 14`, the
Boolean CRPQ `γ() = x —$F$→ y ∧ x' —$(R + c)$→ y'` is equivalent to a (U)CRPQ with at most
one atom (per disjunct) iff `L(F) ⊆ L(R)` (this is the idea of Theorem 6.2 of the paper).
-/

namespace Gadget

open Problem

abbrev RE := RegularExpression ℕ

/-- The alphabet of the constructed instances. -/
def A0 : Finset ℕ := {8, 9, 10, 11, 12, 13, 14}

def r1 (F : RE) : RE := .comp (.char 13) (.comp F (.char 13))
def r2 (R : RE) : RE := .comp (.char 13) (.comp (.plus R (.char 14)) (.char 13))

def gam (F R : RE) : CRPQ := ⟨[], [⟨0, r1 F, 1⟩, ⟨2, r2 R, 3⟩]⟩

def inst (F R : RE) : Instance := ⟨A0, [gam F R], 1⟩

/-! ## Letters of matched words -/

theorem mem_letters_of_matches (r : RE) :
    ∀ w ∈ r.matches', ∀ a ∈ w, a ∈ regLetters r := by
  induction r with
  | zero => intro w hw; simp [RegularExpression.matches'] at hw
  | epsilon =>
    intro w hw a ha
    simp [RegularExpression.matches'] at hw
    subst hw; simp at ha
  | char b =>
    intro w hw a ha
    simp [RegularExpression.matches'] at hw
    subst hw; simp at ha; simp [regLetters, ha]
  | plus P Q ihP ihQ =>
    intro w hw a ha
    simp only [RegularExpression.matches', Language.mem_add] at hw
    simp only [regLetters, List.mem_append]
    rcases hw with h | h
    · exact Or.inl (ihP w h a ha)
    · exact Or.inr (ihQ w h a ha)
  | comp P Q ihP ihQ =>
    intro w hw a ha
    simp only [RegularExpression.matches', Language.mem_mul] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    simp only [regLetters, List.mem_append]
    rcases List.mem_append.mp ha with h | h
    · exact Or.inl (ihP u hu a h)
    · exact Or.inr (ihQ v hv a h)
  | star P ih =>
    intro w hw a ha
    simp only [RegularExpression.matches', Language.mem_kstar] at hw
    obtain ⟨S, rfl, hS⟩ := hw
    obtain ⟨u, huS, hau⟩ := List.mem_flatten.mp ha
    exact ih u (hS u huS) a hau

/-! ## Databases made of two paths -/

/-- Two disjoint directed paths, labelled `u` and `v`. -/
def twoDB (u v : List ℕ) (hu : ∀ a ∈ u, a ∈ A0) (hv : ∀ a ∈ v, a ∈ A0) : GraphDB A0 where
  V := Fin (u.length + 1) ⊕ Fin (v.length + 1)
  finite := inferInstance
  E x a y := match x, y with
    | .inl i, .inl j => j.val = i.val + 1 ∧ u[i.val]? = some a
    | .inr i, .inr j => j.val = i.val + 1 ∧ v[i.val]? = some a
    | _, _ => False
  label_mem x a y h := by
    match x, y, h with
    | .inl i, .inl j, ⟨_, h⟩ => exact hu a (List.mem_of_getElem? h)
    | .inr i, .inr j, ⟨_, h⟩ => exact hv a (List.mem_of_getElem? h)

/-- Where a path of `twoDB` can go. -/
def PathShape (u v w : List ℕ) {n m : ℕ} : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop
  | .inl i, .inl j => i.val + w.length = j.val ∧ w = (u.drop i.val).take w.length
  | .inr i, .inr j => i.val + w.length = j.val ∧ w = (v.drop i.val).take w.length
  | _, _ => False

theorem take_cons_aux (u : List ℕ) (i : ℕ) (a : ℕ) (w : List ℕ) (h : u[i]? = some a)
    (hw : w = (u.drop (i + 1)).take w.length) :
    a :: w = (u.drop i).take (a :: w).length := by
  have hi : i < u.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.length_cons, List.take_succ_cons]
  rw [List.getElem?_eq_getElem hi] at h
  cases h
  rw [← hw]

theorem pathLabel_shape {u v : List ℕ} {hu hv} {x y : (twoDB u v hu hv).V} {w : List ℕ}
    (h : PathLabel (twoDB u v hu hv) x w y) : PathShape u v w x y := by
  induction h with
  | nil x => cases x <;> simp [PathShape]
  | @cons x z t a w he _ ih =>
    match x, z, t, he, ih with
    | .inl i, .inl j, .inl k, ⟨hj, ha⟩, ⟨hk, hw⟩ =>
      refine ⟨by simp; omega, ?_⟩
      exact take_cons_aux u i a w ha (by rw [← hj]; exact hw)
    | .inr i, .inr j, .inr k, ⟨hj, ha⟩, ⟨hk, hw⟩ =>
      refine ⟨by simp; omega, ?_⟩
      exact take_cons_aux v i a w ha (by rw [← hj]; exact hw)

theorem take_drop_infix (u : List ℕ) (i n : ℕ) : (u.drop i).take n <:+: u :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem pathLabel_infix {u v : List ℕ} {hu hv} {x y : (twoDB u v hu hv).V} {w : List ℕ}
    (h : PathLabel (twoDB u v hu hv) x w y) : (w <:+: u ∨ w <:+: v) ∧ (x = y → w = []) := by
  have hs := pathLabel_shape h
  match x, y, hs with
  | .inl i, .inl j, ⟨h1, h2⟩ =>
    refine ⟨Or.inl (h2 ▸ take_drop_infix u _ _), fun he => ?_⟩
    cases he; exact List.eq_nil_of_length_eq_zero (by omega)
  | .inr i, .inr j, ⟨h1, h2⟩ =>
    refine ⟨Or.inr (h2 ▸ take_drop_infix v _ _), fun he => ?_⟩
    cases he; exact List.eq_nil_of_length_eq_zero (by omega)

theorem pathLabel_full_inl (u v : List ℕ) (hu hv) :
    PathLabel (twoDB u v hu hv) (.inl (0 : Fin (u.length + 1))) u (.inl (Fin.last u.length)) := by
  suffices ∀ (i : ℕ) (hi : i ≤ u.length), PathLabel (twoDB u v hu hv)
      (.inl (⟨i, by omega⟩ : Fin (u.length + 1))) (u.drop i) (.inl (Fin.last u.length)) by
    simpa using this 0 (by omega)
  intro i hi
  induction h : u.length - i generalizing i with
  | zero =>
    have : i = u.length := by omega
    subst this
    simp only [List.drop_length]
    exact PathLabel.nil _
  | succ n ih =>
    have hlt : i < u.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    refine PathLabel.cons (v := (Sum.inl ⟨i + 1, by omega⟩ : (twoDB u v hu hv).V)) ?_ (ih (i + 1) (by omega) (by omega))
    exact ⟨rfl, List.getElem?_eq_getElem hlt⟩

theorem pathLabel_full_inr (u v : List ℕ) (hu hv) :
    PathLabel (twoDB u v hu hv) (.inr (0 : Fin (v.length + 1))) v (.inr (Fin.last v.length)) := by
  suffices ∀ (i : ℕ) (hi : i ≤ v.length), PathLabel (twoDB u v hu hv)
      (.inr (⟨i, by omega⟩ : Fin (v.length + 1))) (v.drop i) (.inr (Fin.last v.length)) by
    simpa using this 0 (by omega)
  intro i hi
  induction h : v.length - i generalizing i with
  | zero =>
    have : i = v.length := by omega
    subst this
    simp only [List.drop_length]
    exact PathLabel.nil _
  | succ n ih =>
    have hlt : i < v.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    refine PathLabel.cons (v := (Sum.inr ⟨i + 1, by omega⟩ : (twoDB u v hu hv).V)) ?_ (ih (i + 1) (by omega) (by omega))
    exact ⟨rfl, List.getElem?_eq_getElem hlt⟩

/-! ## Words delimited by `$` -/

theorem delim_infix {w y : List ℕ} (hw : 13 ∉ w)
    (h : 13 :: y ++ [13] <:+: 13 :: w ++ [13]) : y = w := by
  obtain ⟨p, s, hps⟩ := h
  have hc := congrArg (List.count 13) hps
  simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
    ite_true, List.count_eq_zero_of_not_mem hw] at hc
  have hp : List.count 13 p = 0 := by omega
  have hs : List.count 13 s = 0 := by omega
  have hp' : p = [] := by
    cases p with
    | nil => rfl
    | cons a p =>
      exfalso
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hps
      rw [← hps.1] at hp
      simp at hp
  subst hp'
  have hs' : s = [] := by
    rcases List.eq_nil_or_concat s with h | ⟨L, b, rfl⟩
    · exact h
    · exfalso
      have e : (13 :: y ++ [13] ++ L) ++ [b] = (13 :: w) ++ [13] := by
        simpa [List.concat_eq_append] using hps
      have hb := (List.append_inj' e rfl).2
      simp at hb
      subst hb
      simp [List.concat_eq_append] at hs
  subst hs'
  simpa using hps

/-! ## Satisfaction helpers -/

theorem r1_mem {F : RE} {x : List ℕ} : x ∈ (r1 F).matches' ↔ ∃ y ∈ F.matches', x = 13 :: y ++ [13] := by
  simp only [r1, RegularExpression.matches', Language.mem_mul]
  constructor
  · rintro ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    obtain rfl : a = [13] := ha
    obtain rfl : d = [13] := hd
    exact ⟨c, hc, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨[13], rfl, y ++ [13], ⟨y, hy, [13], rfl, rfl⟩, by simp⟩

theorem r2_mem {R : RE} {x : List ℕ} :
    x ∈ (r2 R).matches' ↔ ∃ y, (y ∈ R.matches' ∨ y = [14]) ∧ x = 13 :: y ++ [13] := by
  simp only [r2, RegularExpression.matches', Language.mem_mul, Language.mem_add]
  constructor
  · rintro ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    obtain rfl : a = [13] := ha
    obtain rfl : d = [13] := hd
    refine ⟨c, ?_, by simp⟩
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨y, hy, rfl⟩
    refine ⟨[13], rfl, y ++ [13], ⟨y, ?_, [13], rfl, rfl⟩, by simp⟩
    rcases hy with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- What a satisfying assignment of `gam` gives on any database. -/
theorem gam_sat {F R : RE} {G : GraphDB A0} (h : CRPQ.Sat (gam F R) G []) :
    ∃ s t, ∃ x ∈ (r1 F).matches', PathLabel G s x t ∧
      ∃ s' t', ∃ y ∈ (r2 R).matches', PathLabel G s' y t' := by
  obtain ⟨f, -, hat⟩ := h
  obtain ⟨s, t, -, -, x, hx, hp⟩ := hat ⟨0, r1 F, 1⟩ (by simp [gam])
  obtain ⟨s', t', -, -, y, hy, hp'⟩ := hat ⟨2, r2 R, 3⟩ (by simp [gam])
  exact ⟨s, t, x, hx, hp, s', t', y, hy, hp'⟩

/-! ## Forest shape -/

theorem gam_forest (F R : RE) : (gam F R).ForestShaped := by
  rintro ⟨n, hn, e, he, v, hv0, hj⟩
  have hlen : ∀ i : Fin (gam F R).underlyingEdges.length, i.val < 2 := fun i => by
    simpa [CRPQ.underlyingEdges, gam] using i.isLt
  have hcard : n ≤ 2 := by
    have := Fintype.card_le_of_injective e he
    simpa [CRPQ.underlyingEdges, gam] using this
  have key : ∀ i : Fin (gam F R).underlyingEdges.length,
      (gam F R).underlyingEdges.get i = if i.val = 0 then (0, 1) else (2, 3) := by
    rintro ⟨i, hi⟩
    have : i < 2 := by simpa [CRPQ.underlyingEdges, gam] using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  interval_cases n
  · have h0 := hj 0
    rw [key] at h0
    have : v 0 = v 1 := hv0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    split_ifs at h0 <;> simp only [Joins] at h0 <;> omega
  · have h0 := hj 0
    have h1 := hj 1
    rw [key] at h0 h1
    have h02 : v 0 = v 2 := hv0
    have e1 : (Fin.castSucc (1 : Fin 2)) = 1 := rfl
    have e2 : (Fin.succ (1 : Fin 2)) = 2 := rfl
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, e1, e2] at h0 h1
    have hne : (e 0).val ≠ (e 1).val := fun h => by
      have := he (Fin.ext h); simp at this
    have g0 := hlen (e 0)
    have g1 := hlen (e 1)
    split_ifs at h0 h1 <;> simp only [Joins] at h0 h1 <;> omega

/-! ## The equivalence -/

theorem gam_letters {F R : RE} (hF : ∀ a ∈ regLetters F, a ∈ A0)
    (hR : ∀ a ∈ regLetters R, a ∈ A0) : (gam F R).OverAlphabet A0 := by
  intro α hα a ha
  simp [gam] at hα
  rcases hα with rfl | rfl
  · simp [r1, regLetters] at ha
    rcases ha with h | h | h
    · subst h; decide
    · exact hF a h
    · subst h; decide
  · simp [r2, regLetters] at ha
    rcases ha with h | h | h | h
    · subst h; decide
    · exact hR a h
    · subst h; decide
    · subst h; decide

/-- The one-atom witness. -/
def del (F : RE) : CRPQ := ⟨[], [⟨0, r1 F, 1⟩]⟩

theorem r1_sub_r2 {F R : RE} (h : F.matches' ≤ R.matches') {x : List ℕ}
    (hx : x ∈ (r1 F).matches') : x ∈ (r2 R).matches' := by
  obtain ⟨y, hy, rfl⟩ := r1_mem.mp hx
  exact r2_mem.mpr ⟨y, Or.inl (h hy), rfl⟩

theorem equiv_del {F R : RE} (h : F.matches' ≤ R.matches') :
    UCRPQ.Equiv A0 [gam F R] [del F] := by
  constructor
  · intro G u hs
    obtain ⟨γ, hγ, f, hout, hat⟩ := hs
    simp at hγ; subst hγ
    refine ⟨del F, by simp, f, hout, ?_⟩
    intro α hα
    simp [del] at hα; subst hα
    exact hat _ (by simp [gam])
  · intro G u hs
    obtain ⟨γ, hγ, f, hout, hat⟩ := hs
    simp at hγ; subst hγ
    refine ⟨gam F R, by simp, fun n => if n = 2 then f 0 else if n = 3 then f 1 else f n,
      ?_, ?_⟩
    · simpa [del, gam] using hout
    · intro α hα
      obtain ⟨s, t, hs, ht, x, hx, hp⟩ := hat ⟨0, r1 F, 1⟩ (by simp [del])
      simp [gam] at hα
      rcases hα with rfl | rfl
      · exact ⟨s, t, by simpa using hs, by simpa using ht, x, hx, hp⟩
      · exact ⟨s, t, by simpa using hs, by simpa using ht, x, r1_sub_r2 h hx, hp⟩

/-- A CRPQ with at most one atom that holds on a two-path database holds on a database made
of a factor of one of the two paths. -/
theorem one_atom {u v : List ℕ} {hu hv} (δ : CRPQ) (hout : δ.out = []) (hat : δ.numAtoms ≤ 1)
    (hs : δ.Sat (twoDB u v hu hv) []) :
    ∃ m, (m <:+: u ∨ m <:+: v) ∧ ∃ hm hm', δ.Sat (twoDB m m hm hm') [] := by
  obtain ⟨f, -, hsat⟩ := hs
  rcases hδ : δ.atoms with _ | ⟨α, _ | ⟨β, rest⟩⟩
  · refine ⟨[], Or.inl List.nil_infix, by simp, by simp, fun _ => some (.inl 0), ?_, ?_⟩
    · rw [hout]; exact List.Forall₂.nil
    · intro α hα; rw [hδ] at hα; simp at hα
  · obtain ⟨s, t, hs, ht, m, hm, hp⟩ := hsat α (by rw [hδ]; simp)
    obtain ⟨hinf, heq⟩ := pathLabel_infix hp
    have hmA : ∀ a ∈ m, a ∈ A0 := by
      rcases hinf with h | h
      · exact fun a ha => hu a (h.subset ha)
      · exact fun a ha => hv a (h.subset ha)
    refine ⟨m, hinf, hmA, hmA, fun n => some (if n = α.tgt then Sum.inl (Fin.last _) else
      Sum.inl 0), ?_, ?_⟩
    · rw [hout]; exact List.Forall₂.nil
    · intro β hβ
      rw [hδ] at hβ; simp at hβ; subst hβ
      refine ⟨_, _, rfl, rfl, m, hm, ?_⟩
      by_cases hst : β.src = β.tgt
      · have : s = t := by rw [hst] at hs; rw [hs] at ht; exact Option.some.inj ht
        have hm0 := heq this
        subst hm0
        simp only [hst]
        exact PathLabel.nil _
      · simp only [hst, ite_false, ite_true]
        exact pathLabel_full_inl m m hmA hmA
  · exfalso
    unfold CRPQ.numAtoms at hat
    rw [hδ] at hat
    simp at hat

/-- The core of the hard direction. -/
theorem no_small {F R : RE} (hF : ∀ w ∈ F.matches', 13 ∉ w ∧ 14 ∉ w)
    (hFA : ∀ a ∈ regLetters F, a ∈ A0)
    (hcont : ∀ (G : GraphDB A0), (∃ δ : CRPQ, δ.out = [] ∧ δ.numAtoms ≤ 1 ∧ δ.Sat G [] ∧
        ∀ (G' : GraphDB A0), δ.Sat G' [] → (gam F R).Sat G' []) ∨ ¬ (gam F R).Sat G [])
    : F.matches' ≤ R.matches' := by
  intro w hw
  by_contra hwR
  obtain ⟨h13, h14⟩ := hF w hw
  have hwA : ∀ a ∈ w, a ∈ A0 := fun a ha => hFA a (mem_letters_of_matches F w hw a ha)
  let u := 13 :: w ++ [13]
  let v := [13, 14, 13]
  have hu : ∀ a ∈ u, a ∈ A0 := by
    intro a ha
    have : a = 13 ∨ a ∈ w := by simp [u] at ha; tauto
    rcases this with h | h
    · subst h; decide
    · exact hwA a h
  have hv : ∀ a ∈ v, a ∈ A0 := by decide
  have hγ : (gam F R).Sat (twoDB u v hu hv) [] := by
    refine ⟨fun n => if n = 0 then some (.inl 0) else if n = 1 then some (.inl (Fin.last _))
      else if n = 2 then some (.inr 0) else some (.inr (Fin.last _)), List.Forall₂.nil, ?_⟩
    intro α hα
    simp [gam] at hα
    rcases hα with rfl | rfl
    · exact ⟨_, _, rfl, rfl, u, r1_mem.mpr ⟨w, hw, rfl⟩, pathLabel_full_inl u v hu hv⟩
    · exact ⟨_, _, rfl, rfl, v, r2_mem.mpr ⟨[14], Or.inr rfl, rfl⟩,
        pathLabel_full_inr u v hu hv⟩
  rcases hcont (twoDB u v hu hv) with ⟨δ, hout, hat, hδ, himp⟩ | hn
  · obtain ⟨m, hinf, hm, hm', hsm⟩ := one_atom δ hout hat hδ
    obtain ⟨_, _, x, hx, hpx, _, _, y, hy, hpy⟩ := gam_sat (himp _ hsm)
    obtain ⟨x', hx', rfl⟩ := r1_mem.mp hx
    obtain ⟨y', hy', rfl⟩ := r2_mem.mp hy
    have ix : 13 :: x' ++ [13] <:+: m := by
      rcases (pathLabel_infix hpx).1 with h | h <;> exact h
    have iy : 13 :: y' ++ [13] <:+: m := by
      rcases (pathLabel_infix hpy).1 with h | h <;> exact h
    rcases hinf with h | h
    · have e2 := delim_infix h13 (iy.trans h)
      subst e2
      rcases hy' with h1 | h1
      · exact hwR h1
      · subst h1; exact h14 (by simp)
    · have e1 := delim_infix (w := [14]) (by decide) (ix.trans h)
      subst e1
      exact (hF _ hx').2 (by simp)
  · exact hn hγ

theorem isYes_iff (q : Param) {F R : RE} (hF : ∀ w ∈ F.matches', 13 ∉ w ∧ 14 ∉ w)
    (hFA : ∀ a ∈ regLetters F, a ∈ A0) (hRA : ∀ a ∈ regLetters R, a ∈ A0) :
    IsYes q (inst F R) ↔ F.matches' ≤ R.matches' := by
  cases q with
  | crpq =>
    constructor
    · rintro ⟨γ, hq, -, -, δ, -, hat, hlen, heq⟩
      simp [inst] at hq; subst hq
      refine no_small hF hFA fun G => ?_
      by_cases hG : (gam F R).Sat G []
      · refine Or.inl ⟨δ, ?_, hat, ?_, fun G' h => ?_⟩
        · simpa [gam] using hlen
        · obtain ⟨δ', hδ', h'⟩ := heq.1 G [] ⟨_, by simp, hG⟩
          simp at hδ'; subst hδ'; exact h'
        · obtain ⟨δ', hδ', h'⟩ := heq.2 G' [] ⟨_, by simp, h⟩
          simp at hδ'; subst hδ'; exact h'
      · exact Or.inr hG
    · intro h
      exact ⟨gam F R, rfl, gam_letters hFA hRA, gam_forest F R, del F,
        fun α hα => (gam_letters hFA hRA) α (by simp [del] at hα; simp [gam, hα]),
        by simp [del, CRPQ.numAtoms, inst], rfl, equiv_del h⟩
  | ucrpq =>
    constructor
    · rintro ⟨-, -, Δ, hΔ, -, harity, heq⟩
      refine no_small hF hFA fun G => ?_
      by_cases hG : (gam F R).Sat G []
      · obtain ⟨δ, hδ, h'⟩ := heq.1 G [] ⟨_, by simp [inst], hG⟩
        refine Or.inl ⟨δ, ?_, (hΔ δ hδ).2, h', fun G' h => ?_⟩
        · have := harity (gam F R) (by simp [inst]) δ hδ
          simpa [gam] using this.symm
        · obtain ⟨γ', hγ', h''⟩ := heq.2 G' [] ⟨δ, hδ, h⟩
          simp [inst] at hγ'; subst hγ'; exact h''
      · exact Or.inr hG
    · intro h
      refine ⟨fun γ hγ => ?_, fun γ hγ γ' hγ' => ?_, [del F], fun δ hδ => ?_,
        fun δ hδ δ' hδ' => ?_, fun γ hγ δ hδ => ?_, equiv_del h⟩
      · simp [inst] at hγ; subst hγ; exact ⟨gam_letters hFA hRA, gam_forest F R⟩
      · simp [inst] at hγ hγ'; subst hγ hγ'; rfl
      · simp at hδ; subst hδ
        exact ⟨fun α hα => (gam_letters hFA hRA) α (by simp [del] at hα; simp [gam, hα]),
          by simp [del, CRPQ.numAtoms, inst]⟩
      · simp at hδ hδ'; subst hδ hδ'; rfl
      · simp [inst] at hγ hδ; subst hγ hδ; rfl

end Gadget
