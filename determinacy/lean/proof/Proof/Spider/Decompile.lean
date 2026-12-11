import Proof.Spider.Sem

/-!
# Decompiling a structure into a swarm (Lemma 27(ii) of the paper)

For a structure `D`, the swarm whose edges `(S, t, a)` are the homomorphic images in `D` of the
ideal spider `S` with tail `t` and antenna `a` satisfies every rule whose compiled query is a
view of `D` (both TGDs hold).
-/

set_option linter.unusedSectionVars false

namespace Spider

open CQ3 ColoredStructure

variable {s : ℕ} (D : ColoredStructure (sig s))

/-- The swarm of a structure. -/
def dEdge (S : Sp) (x y : D.Dom) : Prop :=
  ∃ v : Vals D.Dom, v.t = x ∧ v.a = y ∧
    SpAt D S.col v (fun i => some (calfL S i)) (fun i => some (calfU S i))

variable {D}

theorem spAt_mono {col : Color} {v : Vals D.Dom} {cl cu cl' cu' : ℕ → Option Color}
    (h : SpAt D col v cl cu) (hl : ∀ i c, cl' i = some c → cl i = some c)
    (hu : ∀ i c, cu' i = some c → cu i = some c) : SpAt D col v cl' cu' :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.1, fun c hc => (h.2 i hi).2.2.1 c (hl i c hc),
    fun c hc => (h.2 i hi).2.2.2 c (hu i c hc)⟩⟩

theorem query_spAt {f : Q1} {S : Sp} (happ : appl f S) {v : Vals D.Dom}
    (h : SpAt D S.col v (fun i => some (calfL S i)) (fun i => some (calfU S i))) :
    SpAt D S.col v (qcl S.col f.J) (qcl S.col f.I) := by
  refine spAt_mono h (fun i c hc => ?_) (fun i c hc => ?_)
  · simp only [qcl] at hc
    split_ifs at hc with hO
    cases hc
    rw [calfL_of_appl happ hO]
  · simp only [qcl] at hc
    split_ifs at hc with hO
    cases hc
    rw [calfU_of_appl happ hO]

theorem kneeVals_kl {α : Type} {f : Q1} {v v' : Vals α} (h : kneeVals v f = kneeVals v' f)
    {j : ℕ} (hj : f.J = some j) : v.kl j = v'.kl j := by
  unfold kneeVals at h
  rw [hj] at h
  rcases hI : f.I with _ | i <;> simp [hI] at h
  · exact h
  · exact h.1

theorem kneeVals_ku {α : Type} {f : Q1} {v v' : Vals α} (h : kneeVals v f = kneeVals v' f)
    {j : ℕ} (hj : f.I = some j) : v.ku j = v'.ku j := by
  unfold kneeVals at h
  rw [hj] at h
  rcases hJ : f.J with _ | i <;> simp [hJ] at h
  · exact h
  · exact h.2

/-- The image of `f(S)`: produced by the TGD from the image of `S`. -/
theorem spAt_app {f : Q1} {S : Sp} (happ : appl f S) {v v' : Vals D.Dom}
    (h : SpAt D S.col v (fun i => some (calfL S i)) (fun i => some (calfU S i)))
    (h' : SpAt D S.col.flip v' (qcl S.col.flip f.J) (qcl S.col.flip f.I))
    (hk : kneeVals v f = kneeVals v' f) :
    SpAt D (app f S).col v' (fun i => some (calfL (app f S) i))
      (fun i => some (calfU (app f S) i)) := by
  refine ⟨h'.1, fun i hi => ⟨(h'.2 i hi).1, (h'.2 i hi).2.1, fun c hc => ?_, fun c hc => ?_⟩⟩
  · cases hc
    by_cases hJ : f.J = some i
    · rw [calfL_app happ hJ, ← kneeVals_kl hk hJ]
      exact (h.2 i hi).2.2.1 _ rfl
    · rw [calfL_app_ne f S hJ]
      exact (h'.2 i hi).2.2.1 _ (by simp [qcl, hJ])
  · cases hc
    by_cases hI : f.I = some i
    · rw [calfU_app happ hI, ← kneeVals_ku hk hI]
      exact (h.2 i hi).2.2.2 _ rfl
    · rw [calfU_app_ne f S hI]
      exact (h'.2 i hi).2.2.2 _ (by simp [qcl, hI])

theorem satCQ_flip {q : CQ} (hq : D.SatTGDs q) {col : Color} {b : List D.Dom}
    (hb : b.length = q.free.length) (h : D.SatCQ col q b) : D.SatCQ col.flip q b := by
  cases col
  · exact (hq b hb).1 h
  · exact (hq b hb).2 h

theorem freeVals_length {α : Type} (amp : Bool) (f1 f2 : Q1) (v0 v1 : Vals α) :
    (freeVals amp f1 f2 v0 v1).length = (query s ⟨amp, f1, f2⟩).free.length := by
  simp only [freeVals, endsV, query, kneeFree, kneeVals, List.length_append]
  cases amp <;> cases f1.J <;> cases f1.I <;> cases f2.J <;> cases f2.I <;> simp

theorem kneeVals_length {α β : Type} (f : Q1) (v : Vals α) (w : Vals β) :
    (kneeVals v f).length = (kneeVals w f).length := by
  simp only [kneeVals, List.length_append]
  cases f.J <;> cases f.I <;> simp

theorem freeVals_inj {α : Type} {amp : Bool} {f1 f2 : Q1} {v0 v1 w0 w1 : Vals α}
    (h : freeVals amp f1 f2 v0 v1 = freeVals amp f1 f2 w0 w1) :
    endsV amp v0 v1 = endsV amp w0 w1 ∧
    kneeVals v0 f1 = kneeVals w0 f1 ∧ kneeVals v1 f2 = kneeVals w1 f2 := by
  unfold freeVals at h
  have l0 : (endsV amp v0 v1).length = (endsV amp w0 w1).length := by
    cases amp <;> rfl
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [l0, kneeVals_length f1 v0 w0])
  obtain ⟨h3, h4⟩ := List.append_inj h1 l0
  exact ⟨h3, h4, h2⟩

/-- The swarm of a model of the compiled rules satisfies the rules. -/
theorem dEdge_sat (ρ : Rule) (hρ : ρ.Bnd s) (hq : D.SatTGDs (query s ρ)) :
    Rule.Sat (dEdge D) ρ := by
  obtain ⟨amp, f1, f2⟩ := ρ
  have key : ∀ S1 S2 : Sp, S1.col = S2.col → appl f1 S1 → appl f2 S2 → ∀ v0 v1 : Vals D.Dom,
      Shared amp v0 v1 →
      SpAt D S1.col v0 (fun i => some (calfL S1 i)) (fun i => some (calfU S1 i)) →
      SpAt D S2.col v1 (fun i => some (calfL S2 i)) (fun i => some (calfU S2 i)) →
      ∃ w0 w1 : Vals D.Dom, Shared amp w0 w1 ∧
        SpAt D (app f1 S1).col w0 (fun i => some (calfL (app f1 S1) i))
          (fun i => some (calfU (app f1 S1) i)) ∧
        SpAt D (app f2 S2).col w1 (fun i => some (calfL (app f2 S2) i))
          (fun i => some (calfU (app f2 S2) i)) ∧
        endsV amp v0 v1 = endsV amp w0 w1 := by
    intro S1 S2 hc ha1 ha2 v0 v1 hsh h0 h1
    have hS : D.SatCQ S1.col (query s ⟨amp, f1, f2⟩) (freeVals amp f1 f2 v0 v1) :=
      (query_iff D ⟨amp, f1, f2⟩ hρ S1.col _).2 ⟨v0, v1, hsh, query_spAt ha1 h0,
        by rw [hc]; exact query_spAt ha2 h1, rfl⟩
    have hS' := satCQ_flip hq (freeVals_length amp f1 f2 v0 v1) hS
    obtain ⟨w0, w1, hsh', g0, g1, hb⟩ := (query_iff D ⟨amp, f1, f2⟩ hρ _ _).1 hS'
    obtain ⟨e1, e2, e3⟩ := freeVals_inj hb
    refine ⟨w0, w1, hsh', spAt_app ha1 h0 g0 e2, spAt_app ha2 h1 ?_ e3, e1⟩
    rw [← hc]; exact g1
  cases amp with
  | true =>
    intro S1 S2 x x' y ⟨v0, ht0, ha0, h0⟩ ⟨v1, ht1, ha1, h1⟩ hc hap1 hap2
    obtain ⟨w0, w1, hsh, g0, g1, he⟩ := key S1 S2 hc hap1 hap2 v0 v1
      (by simp only [Shared]; rw [ha0, ha1]) h0 h1
    simp only [endsV, List.cons.injEq, and_true] at he
    refine ⟨w0.a, ⟨w0, by rw [← he.1, ht0], rfl, g0⟩, ⟨w1, by rw [← he.2, ht1], ?_, g1⟩⟩
    simpa [Shared] using hsh
  | false =>
    intro S1 S2 x y y' ⟨v0, ht0, ha0, h0⟩ ⟨v1, ht1, ha1, h1⟩ hc hap1 hap2
    obtain ⟨w0, w1, hsh, g0, g1, he⟩ := key S1 S2 hc hap1 hap2 v0 v1
      (by simp only [Shared]; rw [ht0, ht1]) h0 h1
    simp only [endsV, List.cons.injEq, and_true] at he
    refine ⟨w0.t, ⟨w0, rfl, by rw [← he.1, ha0], g0⟩, ⟨w1, ?_, by rw [← he.2, ha1], g1⟩⟩
    simpa [Shared] using hsh

theorem dEdge_full (col : Color) :
    (∃ x y, dEdge D (full col) x y) ↔ D.SatCQ col (query0 s) [] := by
  rw [query0_iff]
  constructor
  · rintro ⟨x, y, v, -, -, h⟩
    exact ⟨v, spAt_mono h (fun i c hc => by simpa [qcl, calfL, full] using hc)
      (fun i c hc => by simpa [qcl, calfU, full] using hc)⟩
  · rintro ⟨v, h⟩
    exact ⟨v.t, v.a, v, rfl, rfl, spAt_mono h (fun i c hc => by simpa [qcl, calfL, full] using hc)
      (fun i c hc => by simpa [qcl, calfU, full] using hc)⟩

end Spider
