import Proof.MemPoints

/-!
# Membership: the relations of the expansion, at the points
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] [Nonempty A]

open Classical

attribute [local instance] xStr

theorem fn_v {f : XM A} (hf : f.1.1 = .v) {b : A} {o : A} (hb : Factor b) :
    Rr f.1.2 b o ↔ o = fnOf f ⟨b, hb⟩ := by
  rw [rr_v hf]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hb, h⟩⟩

theorem fn_c {c : XM A} (hc : c.1.1 = .c) {b : A} {o : A} (hb : Factor b) :
    Rr c.1.2 b o ↔ o = fnOf c ⟨b, hb⟩ := by
  rw [rr_c hc]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hb, h⟩⟩

theorem argOf_iff (f c s : XM A) : RelMap rArgOf ![f, c, s] ↔
    (f.1.1 = .v ∧ c.1.1 = .c ∧ s.1.1 = .s) ∧ Pt (elemOf s) ∧
      ∀ b : FB A, RelMap cgArg ![fnOf f b, fnOf c b] ∧ Idx (fnOf f b) (elemOf s) := by
  rw [rm_argOf]
  refine and_congr_right fun ⟨hf, hc, hs⟩ => ?_
  unfold ArgOfP
  constructor
  · rintro ⟨p, hp, hpt, h⟩
    rw [((rr_s hs p p).mp hp).1] at hpt h
    exact ⟨hpt, fun b => h b.1 _ _ b.2 ((rr_v hf _ _).mpr ⟨b.2, rfl⟩)
      ((rr_c hc _ _).mpr ⟨b.2, rfl⟩)⟩
  · rintro ⟨hpt, h⟩
    refine ⟨elemOf s, (rr_s hs _ _).mpr ⟨rfl, rfl⟩, hpt, fun b o a hb ho ha => ?_⟩
    rw [(fn_v hf hb).mp ho, (fn_c hc hb).mp ha]
    exact h ⟨b, hb⟩

theorem tupOf_iff (f s : XM A) : RelMap rTupOf ![f, s] ↔
    (f.1.1 = .v ∧ s.1.1 = .s) ∧ Pt (elemOf s) ∧
      ∀ b : FB A, RelMap cgTup ![fnOf f b, b.1] ∧ Idx (fnOf f b) (elemOf s) := by
  rw [rm_tupOf]
  refine and_congr_right fun ⟨hf, hs⟩ => ?_
  unfold TupOfP
  constructor
  · rintro ⟨p, hp, hpt, h⟩
    rw [((rr_s hs p p).mp hp).1] at hpt h
    exact ⟨hpt, fun b => h b.1 _ b.2 ((rr_v hf _ _).mpr ⟨b.2, rfl⟩)⟩
  · rintro ⟨hpt, h⟩
    refine ⟨elemOf s, (rr_s hs _ _).mpr ⟨rfl, rfl⟩, hpt, fun b o hb ho => ?_⟩
    rw [(fn_v hf hb).mp ho]
    exact h ⟨b, hb⟩

theorem eqv_iff (f f' : XM A) : RelMap rEqv ![f, f'] ↔
    (f.1.1 = .v ∧ f'.1.1 = .v) ∧ ∀ b : FB A, SameV (fnOf f b) (fnOf f' b) := by
  rw [rm_eqv]
  refine and_congr_right fun ⟨hf, hf'⟩ => ?_
  unfold EqvP
  constructor
  · intro h b
    exact h b.1 _ _ b.2 ((rr_v hf _ _).mpr ⟨b.2, rfl⟩) ((rr_v hf' _ _).mpr ⟨b.2, rfl⟩)
  · intro h b o o' hb ho ho'
    rw [(fn_v hf hb).mp ho, (fn_v hf' hb).mp ho']
    exact h ⟨b, hb⟩

theorem nb_iff (s : XM A) : RelMap rNb ![s] ↔ s.1.1 = .s ∧ Nex (elemOf s) := by
  rw [rm_nb]
  refine and_congr_right fun hs => ?_
  unfold NbP
  constructor
  · rintro ⟨u, hu, hn⟩; rwa [((rr_s hs u u).mp hu).1] at hn
  · intro hn; exact ⟨_, (rr_s hs _ _).mpr ⟨rfl, rfl⟩, hn⟩

theorem fact_iff (hne : Nonempty (FB A)) (c sb sa : XM A) : RelMap rFact ![c, sb, sa] ↔
    (c.1.1 = .c ∧ sb.1.1 = .s ∧ sa.1.1 = .s) ∧ Inb (elemOf sa) (elemOf sb) ∧
      ∀ b : FB A, SameV (fnOf c b) (elemOf sa) ∧ SameL cgArg (fnOf c b) (elemOf sa) := by
  rw [rm_fact]
  refine and_congr_right fun ⟨hc, hsb, hsa⟩ => ?_
  unfold FactP
  constructor
  · rintro ⟨b, a, hb, ha, hi, h⟩
    rw [((rr_s hsb b b).mp hb).1] at hi
    rw [((rr_s hsa a a).mp ha).1] at hi h
    exact ⟨hi, fun b' => h b'.1 _ ((rr_c hc _ _).mpr ⟨b'.2, rfl⟩)⟩
  · rintro ⟨hi, h⟩
    refine ⟨elemOf sb, elemOf sa, (rr_s hsb _ _).mpr ⟨rfl, rfl⟩, (rr_s hsa _ _).mpr ⟨rfl, rfl⟩,
      hi, fun b' a' ha' => ?_⟩
    obtain ⟨hb', rfl⟩ := (rr_c hc _ _).mp ha'
    exact h _

theorem argAt_iff (so sa sp : XM A) : RelMap rArgAt ![so, sa, sp] ↔
    (so.1.1 = .s ∧ sa.1.1 = .s ∧ sp.1.1 = .s) ∧ RelMap cgArg ![elemOf so, elemOf sa] ∧
      Idx (elemOf so) (elemOf sp) ∧ Pt (elemOf sp) := by
  rw [rm_argAt]
  refine and_congr_right fun ⟨h1, h2, h3⟩ => ?_
  unfold ArgAtP
  constructor
  · rintro ⟨o, a, p, ho, ha, hp, h⟩
    rw [((rr_s h1 o o).mp ho).1, ((rr_s h2 a a).mp ha).1, ((rr_s h3 p p).mp hp).1] at h
    exact h
  · intro h
    exact ⟨_, _, _, (rr_s h1 _ _).mpr ⟨rfl, rfl⟩, (rr_s h2 _ _).mpr ⟨rfl, rfl⟩,
      (rr_s h3 _ _).mpr ⟨rfl, rfl⟩, h⟩

theorem tupAt_iff (so sb sp : XM A) : RelMap rTupAt ![so, sb, sp] ↔
    (so.1.1 = .s ∧ sb.1.1 = .s ∧ sp.1.1 = .s) ∧ RelMap cgTup ![elemOf so, elemOf sb] ∧
      Idx (elemOf so) (elemOf sp) ∧ Pt (elemOf sp) := by
  rw [rm_tupAt]
  refine and_congr_right fun ⟨h1, h2, h3⟩ => ?_
  unfold TupAtP
  constructor
  · rintro ⟨o, a, p, ho, ha, hp, h⟩
    rw [((rr_s h1 o o).mp ho).1, ((rr_s h2 a a).mp ha).1, ((rr_s h3 p p).mp hp).1] at h
    exact h
  · intro h
    exact ⟨_, _, _, (rr_s h1 _ _).mpr ⟨rfl, rfl⟩, (rr_s h2 _ _).mpr ⟨rfl, rfl⟩,
      (rr_s h3 _ _).mpr ⟨rfl, rfl⟩, h⟩

theorem samev_iff (so so' : XM A) : RelMap rSamev ![so, so'] ↔
    (so.1.1 = .s ∧ so'.1.1 = .s) ∧ SameV (elemOf so) (elemOf so') := by
  rw [rm_samev]
  refine and_congr_right fun ⟨h1, h2⟩ => ?_
  unfold SamevP
  constructor
  · rintro ⟨o, o', ho, ho', h⟩
    rwa [((rr_s h1 o o).mp ho).1, ((rr_s h2 o' o').mp ho').1] at h
  · intro h
    exact ⟨_, _, (rr_s h1 _ _).mpr ⟨rfl, rfl⟩, (rr_s h2 _ _).mpr ⟨rfl, rfl⟩, h⟩

end Proof
