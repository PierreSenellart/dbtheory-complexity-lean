import Proof.Der
import DescriptiveComplexity.OrderWalk

/-!
# The linear program used for the lower bound

The program, with `R` the answer predicate:

```
R(y)    :- R(x), E(x, y).
R(x)    :- S(x, y), Ls(x, y).
S(c, d) :- S(a, b), X(a, b, c, d), E(c, d).
S(c, d) :- S(a, b), X(a, b, c, d), N(c, d).
S(a, b) :- F(a, b), E(a, b).
S(a, b) :- F(a, b), N(a, b).
```

On the databases produced by the reduction, `X` is the successor relation of a linear order on
pairs, `F` holds of its least pair, `Ls` of its greatest, and every pair carries exactly one of
`E` and `N`. A derivation of `R` must scan all pairs (`S`), so that it uses every fact of the
database (this is the role of the `First`/`Last`/`S⋆` facts in the paper's Lemma 4.4), and then
follows a path along `E`.
-/

open Problem Spec.Gen

namespace WhyMin.Hard

/-- `E/2`. -/
def pE : Pred := ⟨0, 2⟩
/-- `N/2`. -/
def pN : Pred := ⟨1, 2⟩
/-- `F/2`. -/
def pF : Pred := ⟨2, 2⟩
/-- `X/4`. -/
def pX : Pred := ⟨3, 4⟩
/-- `Ls/2`. -/
def pL : Pred := ⟨4, 2⟩
/-- `R/1`. -/
def pR : Pred := ⟨5, 1⟩
/-- `S/2`. -/
def pS : Pred := ⟨6, 2⟩

/-- `R(y) :- R(x), E(x, y)`. -/
def r1 : Rule := ⟨⟨pR, [1]⟩, [⟨pR, [0]⟩, ⟨pE, [0, 1]⟩]⟩
/-- `R(x) :- S(x, y), Ls(x, y)`. -/
def r2 : Rule := ⟨⟨pR, [0]⟩, [⟨pS, [0, 1]⟩, ⟨pL, [0, 1]⟩]⟩
/-- `S(c, d) :- S(a, b), X(a, b, c, d), E(c, d)`. -/
def r3 : Rule := ⟨⟨pS, [2, 3]⟩, [⟨pS, [0, 1]⟩, ⟨pX, [0, 1, 2, 3]⟩, ⟨pE, [2, 3]⟩]⟩
/-- `S(c, d) :- S(a, b), X(a, b, c, d), N(c, d)`. -/
def r4 : Rule := ⟨⟨pS, [2, 3]⟩, [⟨pS, [0, 1]⟩, ⟨pX, [0, 1, 2, 3]⟩, ⟨pN, [2, 3]⟩]⟩
/-- `S(a, b) :- F(a, b), E(a, b)`. -/
def r5 : Rule := ⟨⟨pS, [0, 1]⟩, [⟨pF, [0, 1]⟩, ⟨pE, [0, 1]⟩]⟩
/-- `S(a, b) :- F(a, b), N(a, b)`. -/
def r6 : Rule := ⟨⟨pS, [0, 1]⟩, [⟨pF, [0, 1]⟩, ⟨pN, [0, 1]⟩]⟩

/-- The program. -/
def prog : Program := {r1, r2, r3, r4, r5, r6}

theorem mem_prog {σ : Rule} : σ ∈ prog ↔ σ = r1 ∨ σ = r2 ∨ σ = r3 ∨ σ = r4 ∨ σ = r5 ∨ σ = r6 := by
  simp [prog]

theorem mem_idb {P : Pred} : P ∈ idb prog ↔ P = pR ∨ P = pS := by
  simp only [idb, Set.mem_ofPred_eq, mem_prog]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r1, r2, r3, r4, r5, r6]
  · rintro (rfl | rfl)
    · exact ⟨r1, Or.inl rfl, rfl⟩
    · exact ⟨r3, Or.inr (Or.inr (Or.inl rfl)), rfl⟩

theorem mem_edb {P : Pred} : P ∈ edb prog ↔ P = pE ∨ P = pN ∨ P = pF ∨ P = pX ∨ P = pL := by
  simp only [edb, sch, Set.mem_diff, Set.mem_ofPred_eq, mem_prog, mem_idb]
  constructor
  · rintro ⟨⟨σ, hσ, h⟩, hn⟩
    push Not at hn
    obtain ⟨hn1, hn2⟩ := hn
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [r1, r2, r3, r4, r5, r6, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at h <;> aesop
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ⟨r1, by simp, Or.inr ⟨⟨pE, [0, 1]⟩, by simp [r1], rfl⟩⟩
      · exact ⟨r4, by simp, Or.inr ⟨⟨pN, [2, 3]⟩, by simp [r4], rfl⟩⟩
      · exact ⟨r5, by simp, Or.inr ⟨⟨pF, [0, 1]⟩, by simp [r5], rfl⟩⟩
      · exact ⟨r3, by simp, Or.inr ⟨⟨pX, [0, 1, 2, 3]⟩, by simp [r3], rfl⟩⟩
      · exact ⟨r2, by simp, Or.inr ⟨⟨pL, [0, 1]⟩, by simp [r2], rfl⟩⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [pE, pN, pF, pX, pL, pR, pS]

theorem prog_wellFormed : prog.WellFormed := by
  intro σ hσ
  rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Rule.WellFormed, Atom.WellFormed, r1, r2, r3, r4, r5, r6, pE, pN, pF, pX, pL, pR, pS]

theorem prog_linear : prog.Linear := by
  intro σ hσ a ha b hb hai hbi
  rw [mem_idb] at hai hbi
  rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [r1, r2, r3, r4, r5, r6] at ha hb <;>
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [pE, pN, pF, pX, pL, pR, pS]

theorem pR_idb : pR ∈ idb prog := mem_idb.mpr (Or.inl rfl)

/-! ### The abstract setting -/

/-- The properties of the databases produced by the reduction. -/
structure Setting {M W : Type} [LinearOrder W] (pk : M × M → W) (Eg : M → M → Prop)
    (F : Set (Atom M)) : Prop where
  pk_inj : Function.Injective pk
  pk_surj : Function.Surjective pk
  memE : ∀ a b, (⟨pE, [a, b]⟩ : Atom M) ∈ F ↔ Eg a b
  memN : ∀ a b, (⟨pN, [a, b]⟩ : Atom M) ∈ F ↔ ¬ Eg a b
  memF : ∀ a b, (⟨pF, [a, b]⟩ : Atom M) ∈ F ↔ ∀ p, pk (a, b) ≤ pk p
  memX : ∀ a b c d, (⟨pX, [a, b, c, d]⟩ : Atom M) ∈ F ↔ pk (a, b) ⋖ pk (c, d)
  memL : ∀ a b, (⟨pL, [a, b]⟩ : Atom M) ∈ F ↔ ∀ p, pk p ≤ pk (a, b)
  cover : ∀ g ∈ F, (∃ a b, g = ⟨pE, [a, b]⟩) ∨ (∃ a b, g = ⟨pN, [a, b]⟩) ∨
    (∃ a b, g = ⟨pF, [a, b]⟩) ∨ (∃ a b c d, g = ⟨pX, [a, b, c, d]⟩) ∨ ∃ a b, g = ⟨pL, [a, b]⟩

variable {M W : Type} [LinearOrder W] {pk : M × M → W} {Eg : M → M → Prop} {F : Set (Atom M)}

/-- The facts of `F` read by the scan up to the pair `p₀`. -/
def InScope (pk : M × M → W) (p₀ : M × M) (g : Atom M) : Prop :=
  (∃ p : M × M, pk p ≤ pk p₀ ∧ (g = ⟨pE, [p.1, p.2]⟩ ∨ g = ⟨pN, [p.1, p.2]⟩)) ∨
  (∃ p p' : M × M, pk p ⋖ pk p' ∧ pk p' ≤ pk p₀ ∧ g = ⟨pX, [p.1, p.2, p'.1, p'.2]⟩) ∨
  (∃ p : M × M, (∀ p', pk p ≤ pk p') ∧ g = ⟨pF, [p.1, p.2]⟩)

theorem not_idb_of_mem (hS : S ⊆ F) (hF : Setting pk Eg F) {g : Atom M} (hg : g ∈ S) :
    g.pred ∉ idb prog := by
  rw [mem_idb]
  rcases hF.cover g (hS hg) with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
    ⟨a, b, rfl⟩ <;> simp [pE, pN, pF, pX, pL, pR, pS]

theorem edb_mem {S : Set (Atom M)} {g : Atom M} (h : Der prog S g) (hg : g.pred ∉ idb prog) :
    g ∈ S := h.mem_of_not_idb hg

private theorem covBy_unique {a b c : W} (h1 : a ⋖ c) (h2 : b ⋖ c) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd h2.1 (h1.2 h)
  · exact h
  · exact absurd h1.1 (h2.2 h)

theorem en_eq (hF : Setting pk Eg F) {a b : M} {g g' : Atom M} (hg : g ∈ F) (hg' : g' ∈ F)
    (h1 : g = ⟨pE, [a, b]⟩ ∨ g = ⟨pN, [a, b]⟩) (h2 : g' = ⟨pE, [a, b]⟩ ∨ g' = ⟨pN, [a, b]⟩) :
    g = g' := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · rfl
  · exact absurd ((hF.memE a b).mp hg) ((hF.memN a b).mp hg')
  · exact absurd ((hF.memE a b).mp hg') ((hF.memN a b).mp hg)
  · rfl

/-- The scan reads every fact up to the current pair. -/
theorem scan_used {S : Set (Atom M)} (hS : S ⊆ F) (hF : Setting pk Eg F) {f : Atom M}
    (hf : Der prog S f) : ∀ a b, f = ⟨pS, [a, b]⟩ → ∀ g ∈ F, InScope pk (a, b) g → g ∈ S := by
  induction hf with
  | base hf =>
    intro a b he
    subst he
    exact absurd (mem_idb.mpr (Or.inr rfl)) (not_idb_of_mem hS hF hf)
  | @rule σ hσ h hbody ih =>
    intro a b he g hg hsc
    have hni : ∀ g, Der prog S g → g.pred ∉ idb prog → g ∈ S := fun g hg hn => edb_mem hg hn
    have hni' : ∀ (P : Pred) (l : List Var), (⟨P, l⟩ : Atom Var) ∈ σ.body → P ≠ pR → P ≠ pS →
        (⟨P, l.map h⟩ : Atom M) ∈ S := by
      intro P l hb h1 h2
      exact hni _ (hbody _ hb) (by rw [mem_idb]; exact fun h => h.elim h1 h2)
    have ihS : (⟨pS, [0, 1]⟩ : Atom Var) ∈ σ.body → ∀ g ∈ F, InScope pk (h 0, h 1) g → g ∈ S :=
      fun hb => ih _ hb (h 0) (h 1) (by simp [sub])
    rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [sub, r1, pR, pS] at he
    · simp [sub, r2, pR, pS] at he
    -- r3, r4: a step of the scan
    all_goals simp only [sub, r3, r4, r5, r6, List.map_cons, List.map_nil, Atom.mk.injEq,
      List.cons.injEq, and_true, true_and] at he
    all_goals obtain ⟨rfl, rfl⟩ := he
    · have hX := hni' pX [0, 1, 2, 3] (by simp [r3]) (by decide) (by decide)
      have hEN := hni' pE [2, 3] (by simp [r3]) (by decide) (by decide)
      have ihS := ihS (by simp [r3])
      simp only [List.map_cons, List.map_nil] at hX hEN
      have hcov := (hF.memX _ _ _ _).mp (hS hX)
      rcases hsc with ⟨p, hp, hg'⟩ | ⟨p, p', hpp', hp', rfl⟩ | hbot
      · rcases hp.lt_or_eq with hlt | heq
        · exact ihS g hg (Or.inl ⟨p, hcov.le_of_lt hlt, hg'⟩)
        · obtain rfl := hF.pk_inj heq
          rw [en_eq hF hg (hS hEN) hg' (Or.inl rfl)]
          exact hEN
      · rcases hp'.lt_or_eq with hlt | heq
        · exact ihS _ hg (Or.inr (Or.inl ⟨p, p', hpp', hcov.le_of_lt hlt, rfl⟩))
        · obtain rfl := hF.pk_inj heq
          obtain rfl := hF.pk_inj (covBy_unique hpp' hcov)
          exact hX
      · exact ihS g hg (Or.inr (Or.inr hbot))
    · have hX := hni' pX [0, 1, 2, 3] (by simp [r4]) (by decide) (by decide)
      have hEN := hni' pN [2, 3] (by simp [r4]) (by decide) (by decide)
      have ihS := ihS (by simp [r4])
      simp only [List.map_cons, List.map_nil] at hX hEN
      have hcov := (hF.memX _ _ _ _).mp (hS hX)
      rcases hsc with ⟨p, hp, hg'⟩ | ⟨p, p', hpp', hp', rfl⟩ | hbot
      · rcases hp.lt_or_eq with hlt | heq
        · exact ihS g hg (Or.inl ⟨p, hcov.le_of_lt hlt, hg'⟩)
        · obtain rfl := hF.pk_inj heq
          rw [en_eq hF hg (hS hEN) hg' (Or.inr rfl)]
          exact hEN
      · rcases hp'.lt_or_eq with hlt | heq
        · exact ihS _ hg (Or.inr (Or.inl ⟨p, p', hpp', hcov.le_of_lt hlt, rfl⟩))
        · obtain rfl := hF.pk_inj heq
          obtain rfl := hF.pk_inj (covBy_unique hpp' hcov)
          exact hX
      · exact ihS g hg (Or.inr (Or.inr hbot))
    -- r5, r6: the first pair
    all_goals
      have hFa := hni' pF [0, 1] (by simp [r5, r6]) (by decide) (by decide)
      simp only [List.map_cons, List.map_nil] at hFa
      have hbot := (hF.memF _ _).mp (hS hFa)
      rcases hsc with ⟨p, hp, hg'⟩ | ⟨p, p', hpp', hp', rfl⟩ | ⟨p, hp, rfl⟩
      · obtain rfl := hF.pk_inj (le_antisymm hp (hbot p))
        first
        | (have hEN := hni' pE [0, 1] (by simp [r5]) (by decide) (by decide)
           simp only [List.map_cons, List.map_nil] at hEN
           rw [en_eq hF hg (hS hEN) hg' (Or.inl rfl)]
           exact hEN)
        | (have hEN := hni' pN [0, 1] (by simp [r6]) (by decide) (by decide)
           simp only [List.map_cons, List.map_nil] at hEN
           rw [en_eq hF hg (hS hEN) hg' (Or.inr rfl)]
           exact hEN)
      · exact absurd (lt_of_lt_of_le hpp'.1 (hp'.trans (hbot p))) (lt_irrefl _)
      · obtain rfl := hF.pk_inj (le_antisymm (hp _) (hbot p))
        exact hFa

/-- Every derivation of `R` uses every fact. -/
theorem all_used {S : Set (Atom M)} (hS : S ⊆ F) (hF : Setting pk Eg F) {f : Atom M}
    (hf : Der prog S f) : f.pred = pR → F ⊆ S := by
  induction hf with
  | base hf =>
    intro he
    exact absurd (mem_idb.mpr (Or.inl he)) (not_idb_of_mem hS hF hf)
  | @rule σ hσ h hbody ih =>
    intro he
    rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ih ⟨pR, [0]⟩ (by simp [r1]) (by simp [sub])
    · have hL : (⟨pL, [h 0, h 1]⟩ : Atom M) ∈ S :=
        edb_mem (hbody ⟨pL, [0, 1]⟩ (by simp [r2])) (by rw [mem_idb]; simp [pE, pL, pR, pS])
      have htop := (hF.memL _ _).mp (hS hL)
      have hscan := scan_used hS hF (hbody ⟨pS, [0, 1]⟩ (by simp [r2])) (h 0) (h 1)
        (by simp [sub])
      intro g hg
      rcases hF.cover g hg with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
        ⟨a, b, rfl⟩
      · exact hscan _ hg (Or.inl ⟨(a, b), htop _, Or.inl rfl⟩)
      · exact hscan _ hg (Or.inl ⟨(a, b), htop _, Or.inr rfl⟩)
      · exact hscan _ hg (Or.inr (Or.inr ⟨(a, b), (hF.memF a b).mp hg, rfl⟩))
      · exact hscan _ hg (Or.inr (Or.inl ⟨(a, b), (c, d), (hF.memX a b c d).mp hg, htop _, rfl⟩))
      · have := hF.pk_inj (le_antisymm (htop _) ((hF.memL a b).mp hg _))
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact hL
    all_goals simp [sub, r3, r4, r5, r6, pR, pS] at he

/-- Derivations of `R` follow paths along `E` from the first component of the last pair. -/
theorem der_path (hF : Setting pk Eg F) {s : M} (hs : ∀ p, pk p ≤ pk (s, s)) {f : Atom M}
    (hf : Der prog F f) : ∀ y, f = ⟨pR, [y]⟩ → Relation.ReflTransGen Eg s y := by
  induction hf with
  | base hf =>
    intro y he
    subst he
    exact absurd (mem_idb.mpr (Or.inl rfl)) (not_idb_of_mem subset_rfl hF hf)
  | @rule σ hσ h hbody ih =>
    intro y he
    rcases mem_prog.mp hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [sub, r1, List.map_cons, List.map_nil, Atom.mk.injEq, List.cons.injEq,
        and_true, true_and] at he
      subst he
      have hE : (⟨pE, [h 0, h 1]⟩ : Atom M) ∈ F :=
        edb_mem (hbody ⟨pE, [0, 1]⟩ (by simp [r1])) (by rw [mem_idb]; simp [pE, pL, pR, pS])
      exact (ih ⟨pR, [0]⟩ (by simp [r1]) (h 0) (by simp [sub])).tail ((hF.memE _ _).mp hE)
    · simp only [sub, r2, List.map_cons, List.map_nil, Atom.mk.injEq, List.cons.injEq,
        and_true, true_and] at he
      subst he
      have hL : (⟨pL, [h 0, h 1]⟩ : Atom M) ∈ F :=
        edb_mem (hbody ⟨pL, [0, 1]⟩ (by simp [r2])) (by rw [mem_idb]; simp [pE, pL, pR, pS])
      have := hF.pk_inj (le_antisymm (hs _) ((hF.memL _ _).mp hL _))
      simp only [Prod.mk.injEq] at this
      rw [this.1]
    all_goals simp [sub, r3, r4, r5, r6, pR, pS] at he

/-- The scan can be completed. -/
theorem der_scan [Finite W] (hF : Setting pk Eg F) (p : M × M) :
    Der prog F ⟨pS, [p.1, p.2]⟩ := by
  obtain ⟨w, rfl⟩ : ∃ w, Function.surjInv hF.pk_surj w = p :=
    ⟨pk p, hF.pk_inj (Function.surjInv_eq hF.pk_surj _)⟩
  have hen : ∀ a b, Der prog F ⟨pE, [a, b]⟩ ∨ Der prog F ⟨pN, [a, b]⟩ := by
    intro a b
    by_cases he : Eg a b
    · exact Or.inl (Der.base ((hF.memE a b).mpr he))
    · exact Or.inr (Der.base ((hF.memN a b).mpr he))
  induction w using DescriptiveComplexity.order_induction with
  | hmin z hz =>
    set p := Function.surjInv hF.pk_surj z
    have hpz : pk p = z := Function.surjInv_eq hF.pk_surj z
    have hFa : (⟨pF, [p.1, p.2]⟩ : Atom M) ∈ F := (hF.memF _ _).mpr fun p' => by
      rw [hpz]; exact hz _
    rcases hen p.1 p.2 with h | h
    · have := Der.rule (prog := prog) (S := F) (σ := r5) (by simp [prog])
        (fun x => if x = 0 then p.1 else p.2) (fun b hb => by
          simp only [r5, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact Der.base (by simpa [sub] using hFa)
          · simpa [sub] using h)
      simpa [sub, r5] using this
    · have := Der.rule (prog := prog) (S := F) (σ := r6) (by simp [prog])
        (fun x => if x = 0 then p.1 else p.2) (fun b hb => by
          simp only [r6, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact Der.base (by simpa [sub] using hFa)
          · simpa [sub] using h)
      simpa [sub, r6] using this
  | hstep w z hwz hnb ih =>
    set p := Function.surjInv hF.pk_surj w
    set p' := Function.surjInv hF.pk_surj z
    have hp : pk p = w := Function.surjInv_eq hF.pk_surj w
    have hp' : pk p' = z := Function.surjInv_eq hF.pk_surj z
    have hX : (⟨pX, [p.1, p.2, p'.1, p'.2]⟩ : Atom M) ∈ F := (hF.memX _ _ _ _).mpr (by
      rw [hp, hp']
      exact ⟨hwz, fun c h1 h2 => hnb c ⟨h1, h2⟩⟩)
    let hv : Var → M := fun x => if x = 0 then p.1 else if x = 1 then p.2 else if x = 2 then p'.1
      else p'.2
    rcases hen p'.1 p'.2 with h | h
    · have := Der.rule (prog := prog) (S := F) (σ := r3) (by simp [prog]) hv (fun b hb => by
          simp only [r3, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · simpa [sub, hv] using ih
          · exact Der.base (by simpa [sub, hv] using hX)
          · simpa [sub, hv] using h)
      simpa [sub, r3, hv] using this
    · have := Der.rule (prog := prog) (S := F) (σ := r4) (by simp [prog]) hv (fun b hb => by
          simp only [r4, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · simpa [sub, hv] using ih
          · exact Der.base (by simpa [sub, hv] using hX)
          · simpa [sub, hv] using h)
      simpa [sub, r4, hv] using this

/-- Derivations along paths. -/
theorem der_of_path [Finite W] (hF : Setting pk Eg F) {s : M} (hs : ∀ p, pk p ≤ pk (s, s))
    {y : M} (hy : Relation.ReflTransGen Eg s y) : Der prog F ⟨pR, [y]⟩ := by
  induction hy with
  | refl =>
    have hL : (⟨pL, [s, s]⟩ : Atom M) ∈ F := (hF.memL _ _).mpr hs
    have := Der.rule (prog := prog) (S := F) (σ := r2) (by simp [prog]) (fun _ => s)
      (fun b hb => by
        simp only [r2, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · simpa [sub] using der_scan hF (s, s)
        · exact Der.base (by simpa [sub] using hL))
    simpa [sub, r2] using this
  | @tail b c _ hbc ih =>
    have := Der.rule (prog := prog) (S := F) (σ := r1) (by simp [prog])
      (fun x => if x = 0 then b else c) (fun b' hb => by
        simp only [r1, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · simpa [sub] using ih
        · exact Der.base (by simpa [sub] using (hF.memE _ _).mpr hbc))
    simpa [sub, r1] using this

end WhyMin.Hard
