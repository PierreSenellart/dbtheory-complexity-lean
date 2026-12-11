import Proof.MSim3

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A] {N : ℕ} {e : Fin N → A}

def canon (e : Fin N → A) (s : State q A) : MSt q A := fun i =>
  match i with
  | .inl ⟨σ, j⟩ => fun z => ∃ F ∈ s.1, F.σ = σ ∧ F.j = j.val ∧ F.y = z
  | .inr (.inl (σ1, σ2)) => fun w => ∃ z1 z2, w = Fin.append z1 z2 ∧ AncIdx s.1 σ1 σ2 z1 z2
  | .inr (.inr p) => fun w => ∃ i : Fin N, w (Fin.last _) = e i ∧
      (s.2 ⟨p.1, List.ofFn (Fin.init w)⟩).testBit i

theorem canon_fr (s : State q A) (σ : Prog q) (j : Fin (σ.1.body.length + 1)) (z : Fin (NN q) → A) :
    FrR (canon e s) σ j z ↔ ∃ F ∈ s.1, F.σ = σ ∧ F.j = j.val ∧ F.y = z := Iff.rfl

theorem append_inj {n m : ℕ} {a a' : Fin n → A} {b b' : Fin m → A}
    (h : Fin.append a b = Fin.append a' b') : a = a' ∧ b = b' := by
  constructor
  · funext i
    have := congrFun h (Fin.castAdd m i)
    simpa using this
  · funext i
    have := congrFun h (Fin.natAdd n i)
    simpa using this

theorem canon_anc (s : State q A) (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) :
    AncR (canon e s) σ1 σ2 z1 z2 ↔ AncIdx s.1 σ1 σ2 z1 z2 := by
  constructor
  · rintro ⟨z1', z2', he', h⟩
    obtain ⟨rfl, rfl⟩ := append_inj he'
    exact h
  · intro h; exact ⟨z1, z2, rfl, h⟩

theorem canon_cnt (s : State q A) (p : Edb q) (c : Fin (arity q p) → A) (x : A) :
    CntR (canon e s) p c x ↔ ∃ i : Fin N, x = e i ∧ (s.2 ⟨p.1, List.ofFn c⟩).testBit i := by
  show (∃ i : Fin N, (Fin.snoc c x : Fin (arity q p + 1) → A) (Fin.last _) = e i ∧
    (s.2 ⟨p.1, List.ofFn (Fin.init (Fin.snoc c x : Fin (arity q p + 1) → A))⟩).testBit i) ↔ _
  simp only [Fin.snoc_last, Fin.init_snoc]

/-- The canonical assignment encodes the state. -/
theorem enc_canon [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) (s : State q A)
    (hb : ∀ F ∈ s.1, F.j ≤ F.σ.1.body.length) (hnd : (s.1.map Frame.fact).Nodup)
    (hcs : ∀ γ, s.2 γ ≠ 0 → ∃ hp : γ.pred ∈ edbPreds q, γ.args.length = arity q γ.pred)
    (hlt : ∀ γ, s.2 γ < 2 ^ N) : Enc (canon e s) s where
  bound := hb
  nodup := hnd
  fr := fun _ _ _ => Iff.rfl
  anc := fun σ1 σ2 z1 z2 => canon_anc s σ1 σ2 z1 z2
  cpos p c x hc := by
    obtain ⟨i, rfl, -⟩ := (canon_cnt s p c x).mp hc
    exact (he.posn_iff _).mpr ⟨i, rfl⟩
  cval p c := by
    refine he.binNum_eq_of_testBit _ (hlt _) _ fun i => ?_
    rw [canon_cnt]
    constructor
    · rintro ⟨k, hk, hb⟩; rw [he.injective hk]; exact hb
    · intro hb; exact ⟨i, rfl, hb⟩
  csupp := hcs

theorem enc_lt [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) {ρ : MSt q A} {s : State q A}
    (h : Enc ρ s) (γ : GFact A) : s.2 γ < 2 ^ N := by
  by_cases h0 : s.2 γ = 0
  · rw [h0]; positivity
  · obtain ⟨hp, hl⟩ := h.csupp γ h0
    let c : Fin (arity q γ.pred) → A := fun i => γ.args.get (Fin.cast hl.symm i)
    have hc : List.ofFn c = γ.args := List.ext_getElem (by simp [hl]) (fun n h1 h2 => by simp [c])
    have := h.cval ⟨γ.pred, hp⟩ c
    rw [hc] at this
    rw [← this]
    exact binNum_lt he _

theorem canon_cnt_iff [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) {ρ : MSt q A}
    {s : State q A} (h : Enc ρ s) (p : Edb q) (c : Fin (arity q p) → A) (x : A) :
    CntR (canon e s) p c x ↔ CntR ρ p c x := by
  rw [canon_cnt]
  constructor
  · rintro ⟨i, rfl, hb⟩
    rw [bit_iff_testBit he (CntR ρ p c) i, h.cval]; exact hb
  · intro hc
    obtain ⟨i, rfl⟩ := (he.posn_iff x).mp (h.cpos p c x hc)
    refine ⟨i, rfl, ?_⟩
    rw [← h.cval]; exact (bit_iff_testBit he _ i).mp hc

theorem exists_bit [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) {b : A → Prop}
    (hpos : 0 < binNum (LeRel q) (IsPos q) b) : ∃ x, IsPos q x ∧ b x := by
  by_contra hno
  push Not at hno
  have : binNum (LeRel q) (IsPos q) b = 0 := by
    rw [binNum_congr_on (b' := fun _ => False) fun x hx => ⟨fun hb => hno x hx hb, False.elim⟩]
    exact binNum_bot _ _
  omega

theorem top_of_last {ρ : MSt q A} {s : State q A} (h : Enc ρ s) {pre : List (Frame q A)}
    {F : Frame q A} (hs : s.1 = pre ++ [F]) : ∀ σ2 y2, ¬ AncR ρ F.σ σ2 F.y y2 := by
  intro σ2 y2 ha
  obtain ⟨k1, k2, hk1, hk2, hlt, e1, e2, -, -⟩ := (h.anc _ _ _ _).mp ha
  have hnd := h.nodup
  rw [hs] at hnd
  have hlen : s.1.length = pre.length + 1 := by rw [hs]; simp
  have hk1' : k1 < pre.length := by omega
  have hg : s.1[k1] = pre[k1] := by
    rw [List.getElem_of_eq hs]; exact List.getElem_append_left hk1'
  rw [hg] at e1 e2
  exact same_ne_of_pre hnd (List.getElem_mem hk1') ⟨e1, e2⟩

end Mem
