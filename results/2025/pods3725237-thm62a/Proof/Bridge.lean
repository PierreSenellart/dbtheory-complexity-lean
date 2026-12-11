import Proof.WF
import Proof.Min

/-!
# The interpreted structure as an instance of the minimization problem
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance : Nonempty (B A) := ⟨boundE⟩

theorem exists_reading : ∃ I, Nonempty (Reading (B A) I) := by
  classical
  have : Fintype (B A) := Fintype.ofFinite _
  let S := FinPresentation.ofStructure (L := Spec.L) (B A)
  let g := FinPresentation.equivOfStructure (L := Spec.L) (B A)
  have hpos : 0 < S.card := Fintype.card_pos
  have hW : WFProp (Fin S.card) :=
    wellFormed_iff.mp ((wellFormed.iso_invariant g).mp wellFormed_B)
  exact ⟨_, ⟨(decReading S hpos hW).map g.symm⟩⟩

/-- The index type of the atoms `x' —Lⱼ→ y'`. -/
abbrev J (A : Type) [Language.wtile.Structure A] := Bool ⊕ {d : A // WTDig d}

/-- The element of the atom `j`. -/
noncomputable def eJ : J A → B A
  | .inl b => eL0 b
  | .inr d => eLD d.1 d.2

/-- The language of the atom `j`. -/
def LJ : J A → List (FL A) → Prop
  | .inl b, w => (LFull0 b).Acc w
  | .inr d, w => (LFullD d.1).Acc w

theorem accA_J (j : J A) (w : List (B A)) :
    AccA (eJ j) w ↔ (∀ x ∈ w, CMLetter x) ∧ LJ j (w.map decLtr) := by
  rcases j with b | ⟨d, hd⟩
  · exact accA_L0 b w
  · exact accA_LD d hd w

theorem lAll_iff (v : List (FL A)) : LAll v ↔ ∀ j : J A, LJ j v := by
  constructor
  · rintro ⟨h1, h2⟩ (b | ⟨d, hd⟩)
    · exact h1 b
    · exact h2 d hd
  · intro h
    exact ⟨fun b => h (.inl b), fun d hd => h (.inr ⟨d, hd⟩)⟩

theorem letter_ltrE (ℓ : FL A) (h : ℓ.Valid) : CMLetter (ltrE ℓ h) := (letter_iff _).mpr ⟨_, rfl⟩

theorem valid_decLtr {x : B A} (hx : CMLetter x) : (decLtr x).Valid := (ltrE_decLtr x hx).1

open Classical in
/-- A letter of the alphabet, or junk. -/
noncomputable def ltrE' (ℓ : FL A) : B A := if h : ℓ.Valid then ltrE ℓ h else boundE

theorem ltrE'_eq {ℓ : FL A} (h : ℓ.Valid) : ltrE' ℓ = ltrE ℓ h := by
  classical
  simp [ltrE', h]

theorem decLtr_map_ltrE' (w : List (FL A)) (hw : ∀ ℓ ∈ w, ℓ.Valid) :
    (w.map ltrE').map decLtr = w := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun ℓ hℓ => ?_
  simp only [Function.comp, ltrE'_eq (hw ℓ hℓ), decLtr_ltrE, id]

theorem letters_map_ltrE' (w : List (FL A)) (hw : ∀ ℓ ∈ w, ℓ.Valid) :
    ∀ x ∈ w.map ltrE', CMLetter x := by
  intro x hx
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
  rw [ltrE'_eq (hw ℓ hℓ)]
  exact letter_ltrE _ _

theorem infix_map {α β : Type} (f : α → β) {v : List β} {u : List α} (h : v <:+: u.map f) :
    ∃ v', v = v'.map f ∧ v' <:+: u := by
  obtain ⟨x, -, hx⟩ := infix_sub _ h
  refine ⟨sub u x (x + v.length), ?_, sub_infix _ _ _⟩
  rw [hx]
  simp only [sub, List.map_take, List.map_drop]
  simp

section Reading

variable {I : Problem.Instance} (R : Reading (B A) I)

theorem name_inj {x y : B A} (hx : CMLetter x) (hy : CMLetter y) (h : R.name x = R.name y) :
    x = y := by
  obtain ⟨a, rfl⟩ := (R.letter_iff x).mp hx
  obtain ⟨b, rfl⟩ := (R.letter_iff y).mp hy
  rw [R.name_letterOf, R.name_letterOf] at h
  rw [Fin.ext h]

theorem map_name_inj {w w' : List (B A)} (hw : ∀ x ∈ w, CMLetter x) (hw' : ∀ x ∈ w', CMLetter x)
    (h : w.map R.name = w'.map R.name) : w = w' := by
  induction w generalizing w' with
  | nil => simpa using h.symm
  | cons x w ih =>
    rcases w' with _ | ⟨y, w'⟩
    · simp at h
    · simp only [List.map_cons, List.cons.injEq] at h
      rw [name_inj R (hw x (by simp)) (hw' y (by simp)) h.1,
        ih (fun z hz => hw z (by simp [hz])) (fun z hz => hw' z (by simp [hz])) h.2]

/-- The language of the atom `K`, on numbered letters. -/
def KL (word : List ℕ) : Prop := ∃ w : List (B A), w.map R.name = word ∧ AccA eK w

/-- The language of the atom `j`, on numbered letters. -/
def LL (j : J A) (word : List ℕ) : Prop := ∃ w : List (B A), w.map R.name = word ∧ AccA (eJ j) w

theorem path_lt {n : ℕ} (G : Problem.GraphDB n) :
    ∀ (word : List ℕ) (a b : G.V), G.Path a word b → ∀ c ∈ word, c < n
  | [], _, _, _ => by simp
  | c :: word, a, b, ⟨t, he, hp⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨G.label_lt _ _ _ he, path_lt G word t b hp⟩

/-- Every path is labelled by letters. -/
theorem lift_word (word : List ℕ) (hw : ∀ c ∈ word, c < I.numLetters) :
    ∃ w : List (B A), w.map R.name = word ∧ ∀ x ∈ w, CMLetter x := by
  induction word with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons c word ih =>
    obtain ⟨w, hw', hl⟩ := ih (fun c' hc' => hw c' (by simp [hc']))
    refine ⟨R.letterOf ⟨c, hw c (by simp)⟩ :: w, by simp [R.name_letterOf, hw'], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨(R.letter_iff _).mpr ⟨_, rfl⟩, hl⟩

theorem accA_U' (a : AT) (ha : a ≠ .LD) (hU : a = .U1 ∨ a = .U2) (w : List (B A)) :
    AccA (atE a ha) w ↔ ∀ x ∈ w, CMLetter x := accA_U a hU w

/-- **Satisfaction of the query**. -/
theorem satA_iff {n : ℕ} (G : Problem.GraphDB n) (hn : n = I.numLetters) (u : List G.V) :
    SatA R.name G u ↔ u = [] ∧ Min.Q G (KL R) (LL R) := by
  subst hn
  classical
  constructor
  · rintro ⟨g, ⟨ps, -, hmem, -, hf2⟩, hat⟩
    have hps : ps = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
      pos_iff x ((hmem x).mpr hx)
    subst hps
    refine ⟨(List.forall₂_nil_left_iff.mp hf2), ?_⟩
    have hget : ∀ e : B A, CMAtom e → ∀ a : AT, tg e = .atom a →
        ∃ p q, g (varE (srcV a)) = some p ∧ g (varE (tgtV a)) = some q ∧
          ∃ w, AccA e w ∧ G.Path p (w.map R.name) q := by
      intro e he a hea
      obtain ⟨x, y, hx, hy, p, q, hp, hq, w, hw, hpath⟩ := hat e he
      obtain ⟨a', ha', hx'⟩ := (src_iff e x).mp hx
      obtain ⟨a'', ha'', hy'⟩ := (tgt_iff e y).mp hy
      rw [hea] at ha' ha''
      cases ha'; cases ha''
      rw [var_eq hx'] at hp
      rw [var_eq hy'] at hq
      exact ⟨p, q, hp, hq, w, hw, hpath⟩
    obtain ⟨a, b, ha, hb, wK, hK, hpK⟩ := hget eK ((atom_iff _).mpr ⟨_, rfl⟩) .K rfl
    obtain ⟨a₁, a', ha₁, ha', w₁, -, hp₁⟩ :=
      hget (atE .U1 (by decide)) ((atom_iff _).mpr ⟨_, rfl⟩) .U1 rfl
    obtain ⟨b', b₂, hb', hb₂, w₂, -, hp₂⟩ :=
      hget (atE .U2 (by decide)) ((atom_iff _).mpr ⟨_, rfl⟩) .U2 rfl
    simp only [srcV, tgtV] at ha hb ha₁ ha' hb' hb₂
    rw [ha] at ha₁
    rw [hb] at hb₂
    cases ha₁; cases hb₂
    refine ⟨a, a', b', b, ⟨_, ⟨wK, rfl, hK⟩, hpK⟩, ⟨_, hp₁⟩, fun j => ?_, ⟨_, hp₂⟩⟩
    have hj : ∃ aj, tg (eJ j) = .atom aj ∧ srcV aj = .x' ∧ tgtV aj = .y' := by
      rcases j with b | d
      · exact ⟨.L0 b, rfl, rfl, rfl⟩
      · exact ⟨.LD, rfl, rfl, rfl⟩
    obtain ⟨aj, hej, hs, ht⟩ := hj
    obtain ⟨p, q, hp, hq, w, hw, hpath⟩ := hget (eJ j) ((atom_iff _).mpr ⟨_, hej⟩) aj hej
    rw [hs] at hp
    rw [ht] at hq
    rw [hp] at ha'
    rw [hq] at hb'
    cases ha'; cases hb'
    exact ⟨_, ⟨w, rfl, hw⟩, hpath⟩
  · rintro ⟨rfl, a, a', b', b, ⟨_, ⟨wK, rfl, hK⟩, hpK⟩, ⟨w₁, hp₁⟩, hL, ⟨w₂, hp₂⟩⟩
    let val : VT → G.V := fun v => match v with
      | .x => a | .x' => a' | .y' => b' | .y => b
    let g : B A → Option G.V := fun z => match tg z with
      | .var v => some (val v)
      | _ => none
    have hg : ∀ v, g (varE v) = some (val v) := fun v => rfl
    refine ⟨g, ⟨[], List.nodup_nil, fun x => iff_of_false (pos_iff x) (by simp),
      List.Pairwise.nil, List.Forall₂.nil⟩, fun e he => ?_⟩
    obtain ⟨at_, hat⟩ := (atom_iff e).mp he
    refine ⟨varE (srcV at_), varE (tgtV at_), (src_iff e _).mpr ⟨at_, hat, rfl⟩,
      (tgt_iff e _).mpr ⟨at_, hat, rfl⟩, val (srcV at_), val (tgtV at_), hg _, hg _, ?_⟩
    have hU : ∀ (word : List ℕ) (p q : G.V), G.Path p word q → ∀ (a : AT) (ha : a ≠ .LD),
        (a = .U1 ∨ a = .U2) → ∃ w, AccA (atE a ha) w ∧ G.Path p (w.map R.name) q := by
      intro word p q hpq a ha hU
      obtain ⟨w, hw, hl⟩ := lift_word R word (path_lt G word p q hpq)
      exact ⟨w, (accA_U' a ha hU w).mpr hl, hw ▸ hpq⟩
    cases at_ with
    | K =>
      rw [atom_eq hat (by decide)]
      exact ⟨wK, hK, hpK⟩
    | U1 =>
      rw [atom_eq hat (by decide)]
      exact hU w₁ a a' hp₁ .U1 (by decide) (Or.inl rfl)
    | U2 =>
      rw [atom_eq hat (by decide)]
      exact hU w₂ b' b hp₂ .U2 (by decide) (Or.inr rfl)
    | L0 bb =>
      rw [atom_eq hat (by simp)]
      obtain ⟨_, ⟨w, rfl, hw⟩, hp⟩ := hL (.inl bb)
      exact ⟨w, hw, hp⟩
    | LD =>
      obtain ⟨hd, he'⟩ := atomLD_eq hat
      rw [he']
      obtain ⟨_, ⟨w, rfl, hw⟩, hp⟩ := hL (.inr ⟨c0 e, hd⟩)
      exact ⟨w, hw, hp⟩

end Reading

end Rd
