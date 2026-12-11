import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Hierarchy

/-!
# WhyMultiplicity_ALL[C], C ∈ {Dat, LDat}, on finite structures

Statement of Theorem 3.6 (1) of Calautti, Livshits, Pieris, Schneider, *Below and Above
Why-Provenance for Datalog Queries* (PODS 2024), over the problems of `Problem`.

For each value `q` of the fixed part (a class `C` and a query `Q = (Σ, R)` from `C`):

* `Spec.L q` is a relational vocabulary with four unary sorts (`cst`, `entry`, `posn`,
  `foreign`), the order `le` and the bits `bit` of the bit positions, the tuple relation `ans`
  of arity `ar(R)`, and, for each predicate `P ∈ edb(Σ)`, a relation `db P` of arity `ar(P)`
  (the facts of `D` over `P`) and a relation `bag P` of arity `ar(P) + 1` (a bag entry and the
  arguments of its fact).
* `Spec.problem q` reads a structure as a concrete instance through an injective naming of its
  elements by natural numbers (`Spec.Reads`), the multiplicity of a bag entry being the number
  written in binary by its bits (`Spec.mult`), and asks that no element be `foreign` and that
  the instance read be a yes-instance of `Problem.IsYes q`.
* `Spec.wfSentence q` is the first-order well-formedness sentence: the sorts partition the
  universe, `le` is a linear order of the bit positions, `bit` relates entries to positions, and
  the arguments of `ans`, `db P` and `bag P` have the expected sorts.
* `Spec.encoding q` encodes a concrete instance on its constants, its bag entries, its facts
  outside the schema of `Q`, and `size I` bit positions; multiplicities are written in binary.
* `Spec.decoding q` reads a presented structure back, naming each element by its index.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### Decidability of the schema predicates of a program -/

instance (P : Problem.Program) (R : Problem.Pred) : Decidable (Problem.idb P R) :=
  inferInstanceAs (Decidable (∃ σ ∈ P, σ.head.pred = R))

instance (P : Problem.Program) (R : Problem.Pred) : Decidable (Problem.sch P R) :=
  inferInstanceAs (Decidable (∃ σ ∈ P, σ.head.pred = R ∨ ∃ a ∈ σ.body, a.pred = R))

instance (P : Problem.Program) (R : Problem.Pred) : Decidable (Problem.edb P R) :=
  inferInstanceAs (Decidable (Problem.sch P R ∧ ¬ Problem.idb P R))

/-- `R ∈ edb(Σ)` for the program of the fixed query. -/
abbrev IsEdb (q : Problem.Param) (R : Problem.Pred) : Prop := Problem.edb q.query.prog R

/-! ### The vocabulary -/

/-- The relation symbols, indexed by their arity:
* `cst a`: `a` is a constant;
* `entry e`: `e` is an entry `(α, k)` of the bag;
* `posn p`: `p` is a bit position;
* `foreign a`: `a` stands for a piece of the input outside the schema of the query: a fact of
  `D`, or the fact of a bag entry, whose predicate is not in `edb(Σ)` or whose number of
  arguments is not the arity of its predicate;
* `le p p'`: the linear order of the bit positions;
* `bit e p`: the multiplicity of the bag entry `e` has bit `1` at position `p`;
* `ans c̄`: `c̄` is the tuple `t̄` (arity `ar(R)`; no tuple if `t̄` does not have length `ar(R)`);
* `db P c̄`, for `P ∈ edb(Σ)`: `P(c̄)` is a fact of `D` (arity `ar(P)`);
* `bag P e c̄`, for `P ∈ edb(Σ)`: `P(c̄)` is the fact of the bag entry `e` (arity `ar(P) + 1`). -/
inductive Sym (q : Problem.Param) : ℕ → Type
  | cst : Sym q 1
  | entry : Sym q 1
  | posn : Sym q 1
  | foreign : Sym q 1
  | le : Sym q 2
  | bit : Sym q 2
  | ans : Sym q q.query.ans.arity
  | db (P : Problem.Pred) (h : IsEdb q P) : Sym q P.arity
  | bag (P : Problem.Pred) (h : IsEdb q P) : Sym q (P.arity + 1)

/-- The relational vocabulary of the instances of `WhyMultiplicity_ALL[Q]`. -/
abbrev L (q : Problem.Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Sym q⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

section Shorthands

/-- `a` is a constant. -/
def Cst (q : Problem.Param) {A : Type} [(L q).Structure A] (a : A) : Prop :=
  RelMap (L := L q) Sym.cst ![a]
/-- `e` is a bag entry. -/
def Entry (q : Problem.Param) {A : Type} [(L q).Structure A] (a : A) : Prop :=
  RelMap (L := L q) Sym.entry ![a]
/-- `p` is a bit position. -/
def Posn (q : Problem.Param) {A : Type} [(L q).Structure A] (a : A) : Prop :=
  RelMap (L := L q) Sym.posn ![a]
/-- `a` stands for a piece of the input outside the schema of the query. -/
def Foreign (q : Problem.Param) {A : Type} [(L q).Structure A] (a : A) : Prop :=
  RelMap (L := L q) Sym.foreign ![a]
/-- The order of the bit positions. -/
def Le (q : Problem.Param) {A : Type} [(L q).Structure A] (a b : A) : Prop :=
  RelMap (L := L q) Sym.le ![a, b]
/-- `bit e p`: the multiplicity of the bag entry `e` has bit `1` at position `p`. -/
def Bit (q : Problem.Param) {A : Type} [(L q).Structure A] (a b : A) : Prop :=
  RelMap (L := L q) Sym.bit ![a, b]

/-- The multiplicity of the bag entry `e`: the number whose binary digits are its bits, the
place value of a position being given by its rank in the order of the positions. -/
noncomputable def mult (q : Problem.Param) {A : Type} [(L q).Structure A] (e : A) : ℕ :=
  binNum (Le q (A := A)) (Posn q) (Bit q e)

end Shorthands

/-! ### Reading a structure as a concrete instance -/

/-- `Reads q A ν J`: through the naming `ν` of the elements of `A` by natural numbers, the
structure `A` is the concrete instance `J`: the facts of `J.db` are the `ν`-images of the
`db` tuples, `J.tuple` is the `ν`-image of the `ans` tuple (if `ans` holds of no tuple, `J.tuple`
is none of the images), and the pairs of `J.bag` are the `ν`-images of the facts of the bag
entries, each with the multiplicity of its entry. -/
def Reads (q : Problem.Param) (A : Type) [(L q).Structure A] (ν : A → ℕ)
    (J : Problem.Instance) : Prop :=
  (∀ f, f ∈ J.db ↔ ∃ (P : Problem.Pred) (hP : IsEdb q P) (x : Fin P.arity → A),
      RelMap (L := L q) (Sym.db P hP) x ∧ f = ⟨P, List.ofFn (ν ∘ x)⟩) ∧
  (∀ x : Fin q.query.ans.arity → A,
      RelMap (L := L q) Sym.ans x ↔ J.tuple = List.ofFn (ν ∘ x)) ∧
  (∀ β k, (β, k) ∈ J.bag ↔ ∃ (P : Problem.Pred) (hP : IsEdb q P) (e : A)
      (x : Fin P.arity → A), RelMap (L := L q) (Sym.bag P hP) (Fin.cons e x : Fin _ → A) ∧
      β = ⟨P, List.ofFn (ν ∘ x)⟩ ∧ k = mult q e)

/-- The semantics on structures: no element stands for a piece of the input outside the schema
of the query, and, through some injective naming of its elements by natural numbers, the
structure is read as a concrete yes-instance. -/
def Holds (q : Problem.Param) (A : Type) [(L q).Structure A] : Prop :=
  (∀ a : A, ¬ Foreign q a) ∧
    ∃ ν : A → ℕ, Function.Injective ν ∧ ∃ J, Reads q A ν J ∧ Problem.IsYes q J

/-! ### Transport along isomorphisms -/

section Iso

variable {q : Problem.Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

private theorem relMap_symm (e : A ≃[L q] B) {n} (r : (L q).Relations n) (x : Fin n → B) :
    RelMap r x ↔ RelMap r (e.symm ∘ x) := by
  rw [← e.map_rel r (e.symm ∘ x)]
  have : (e ∘ e.symm ∘ x) = x := by funext i; simp
  rw [this]

private theorem comp_vec1 (f : A → B) (a : A) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

private theorem comp_vec2 (f : A → B) (a b : A) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

private theorem mult_equiv (e : A ≃[L q] B) (b : B) : mult q b = mult q (e.symm b) := by
  unfold mult
  refine binNum_equiv e.symm.toEquiv (fun x y => ?_) (fun x => ?_) (fun x => ?_)
  · simp only [Le]; rw [relMap_symm e, comp_vec2]; rfl
  · simp only [Posn]; rw [relMap_symm e, comp_vec1]; rfl
  · simp only [Bit]; rw [relMap_symm e, comp_vec2]; rfl

private theorem reads_equiv (e : A ≃[L q] B) {ν : A → ℕ} {J : Problem.Instance}
    (h : Reads q A ν J) : Reads q B (ν ∘ e.symm) J := by
  obtain ⟨hdb, htup, hbag⟩ := h
  refine ⟨fun f => ?_, fun x => ?_, fun β k => ?_⟩
  · rw [hdb f]
    constructor
    · rintro ⟨P, hP, x, hx, rfl⟩
      refine ⟨P, hP, e ∘ x, ?_, ?_⟩
      · rwa [e.map_rel]
      · congr 2; funext i; simp
    · rintro ⟨P, hP, x, hx, rfl⟩
      exact ⟨P, hP, e.symm ∘ x, (relMap_symm e _ x).mp hx, rfl⟩
  · rw [relMap_symm e, htup]; rfl
  · rw [hbag β k]
    constructor
    · rintro ⟨P, hP, a, x, hx, rfl, rfl⟩
      refine ⟨P, hP, e a, e ∘ x, ?_, ?_, ?_⟩
      · rw [relMap_symm e]
        have : (e.symm ∘ (Fin.cons (e a) (e ∘ x) : Fin _ → B)) = Fin.cons a x := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rwa [this]
      · congr 2; funext i; simp
      · rw [mult_equiv e]; simp
    · rintro ⟨P, hP, b, x, hx, rfl, rfl⟩
      refine ⟨P, hP, e.symm b, e.symm ∘ x, ?_, rfl, mult_equiv e b⟩
      rw [relMap_symm e] at hx
      have : (e.symm ∘ (Fin.cons b x : Fin _ → B)) = Fin.cons (e.symm b) (e.symm ∘ x) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rwa [this] at hx

private theorem holds_equiv (e : A ≃[L q] B) (h : Holds q A) : Holds q B := by
  obtain ⟨hfor, ν, hν, J, hJ, hy⟩ := h
  refine ⟨fun b hb => hfor (e.symm b) ?_, ν ∘ e.symm, hν.comp e.symm.injective, J,
    reads_equiv e hJ, hy⟩
  simp only [Foreign] at hb ⊢
  rw [relMap_symm e, comp_vec1] at hb
  exact hb

end Iso

/-! ### Renaming the constants of a concrete instance -/

section Rename

open Problem

/-- Renaming the constants of a fact. -/
def renF (g : ℕ → ℕ) (f : Fact) : Fact := ⟨f.pred, f.args.map g⟩

mutual
/-- Renaming the constants of the labels of a tree. -/
def renT (g : ℕ → ℕ) : PTree → PTree
  | .node α cs => .node (renF g α) (renTs g cs)
/-- Renaming the constants of the labels of a list of trees. -/
def renTs (g : ℕ → ℕ) : List PTree → List PTree
  | [] => []
  | c :: cs => renT g c :: renTs g cs
end

private theorem renTs_eq (g : ℕ → ℕ) : ∀ cs, renTs g cs = cs.map (renT g)
  | [] => rfl
  | c :: cs => by rw [renTs, renTs_eq g cs, List.map_cons]

private theorem label_renT (g : ℕ → ℕ) (T : PTree) : (renT g T).label = renF g T.label := by
  cases T; rfl

mutual
private theorem leaves_renT (g : ℕ → ℕ) : ∀ T, (renT g T).leaves = T.leaves.map (renF g)
  | .node α [] => by simp [renT, renTs, PTree.leaves]
  | .node α (c :: cs) => by
    have h := leavesList_renTs g (c :: cs)
    simp only [renT, renTs] at h ⊢
    simp only [PTree.leaves]
    exact h
private theorem leavesList_renTs (g : ℕ → ℕ) :
    ∀ cs, PTree.leavesList (renTs g cs) = (PTree.leavesList cs).map (renF g)
  | [] => rfl
  | c :: cs => by
    simp only [renTs, PTree.leavesList, List.map_append, leaves_renT g c, leavesList_renTs g cs]
end

private theorem mem_leavesList (α : Fact) :
    ∀ cs, α ∈ PTree.leavesList cs ↔ ∃ c ∈ cs, α ∈ c.leaves
  | [] => by simp [PTree.leavesList]
  | c :: cs => by simp [PTree.leavesList, mem_leavesList α cs]

private theorem leaves_mem {P : Program} {D : List Fact} {T : PTree} (h : IsProofTree P D T) :
    ∀ α ∈ T.leaves, α ∈ D := by
  induction h with
  | leaf α _ hα => intro β hβ; simp [PTree.leaves] at hβ; exact hβ ▸ hα
  | step α cs σ hh _ hne _ _ _ _ ih =>
    intro β hβ
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [PTree.leaves] at hβ
    obtain ⟨c'', hc, hβ'⟩ := (mem_leavesList β _).mp hβ
    exact ih c'' hc β hβ'

private theorem inBase_ren {P : Program} {D D' : List Fact} (g : ℕ → ℕ)
    (hD : ∀ f ∈ D, renF g f ∈ D') {α : Fact} (h : inBase P D α) : inBase P D' (renF g α) := by
  obtain ⟨hs, hl, hd⟩ := h
  refine ⟨hs, by simpa [renF] using hl, fun c hc => ?_⟩
  simp only [renF, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨f, hf, hcf⟩ := hd c₀ hc₀
  exact ⟨renF g f, hD f hf, List.mem_map_of_mem hcf⟩

private theorem inst_ren (g h : ℕ → ℕ) (a : RAtom) : renF g (a.inst h) = a.inst (g ∘ h) := by
  simp [renF, RAtom.inst, List.map_map]

private theorem isProofTree_ren {P : Program} {D D' : List Fact} (g : ℕ → ℕ)
    (hD : ∀ f ∈ D, renF g f ∈ D') {T : PTree} (h : IsProofTree P D T) :
    IsProofTree P D' (renT g T) := by
  induction h with
  | leaf α hb hα =>
    simp only [renT, renTs]
    exact IsProofTree.leaf _ (inBase_ren g hD hb) (hD _ hα)
  | step α cs σ hh hb hne hσ hhead hbody _ ih =>
    simp only [renT, renTs_eq]
    refine IsProofTree.step _ _ σ (g ∘ hh) (inBase_ren g hD hb) (by simpa using hne) hσ
      (by rw [← inst_ren, hhead]) ?_ ?_
    · have : (PTree.label ∘ renT g) = renF g ∘ PTree.label := by
        funext T; exact label_renT g T
      rw [List.map_map, this, ← List.map_map, ← hbody, List.map_map]
      congr 1; funext a; exact (inst_ren g hh a).symm
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ih c₀ hc₀

private theorem count_map_of_injOn {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (F : α → β) (a : α) : ∀ (l : List α), (∀ x ∈ l, F x = F a → x = a) →
      (l.map F).count (F a) = l.count a
  | [] => fun _ => rfl
  | x :: l => fun h => by
    rw [List.map_cons, List.count_cons, List.count_cons,
      count_map_of_injOn F a l (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    by_cases hx : x = a
    · subst hx; simp
    · have : F x ≠ F a := fun he => hx (h x (List.mem_cons_self) he)
      simp [hx, this]

private theorem map_injOn {g : ℕ → ℕ} {S : ℕ → Prop}
    (hg : ∀ a b, S a → S b → g a = g b → a = b) :
    ∀ (as bs : List ℕ), (∀ a ∈ as, S a) → (∀ b ∈ bs, S b) → as.map g = bs.map g → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, ha, hb, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hg a b (ha a List.mem_cons_self) (hb b List.mem_cons_self) h.1,
      map_injOn hg as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h.2]

/-- **Renaming the constants of a yes-instance.** If `J` is, up to the order and repetitions
of its lists, the image of `I` under a renaming `g` of the constants that is injective on the
active domain of `I`, then `J` is a yes-instance when `I` is. -/
theorem isYes_transfer (q : Param) (I J : Instance) (g : ℕ → ℕ)
    (hdb : ∀ f, f ∈ J.db ↔ ∃ f₀ ∈ I.db, f = renF g f₀)
    (htup : J.tuple = I.tuple.map g)
    (hbag : ∀ β k, (β, k) ∈ J.bag ↔ ∃ α, (α, k) ∈ I.bag ∧ β = renF g α)
    (hinj : ∀ a b, inDom I.db a → inDom I.db b → g a = g b → a = b)
    (h : IsYes q I) : IsYes q J := by
  obtain ⟨hdbI, hlen, htupI, hbagI, hfun, T, hT, hlab, hcnt, hzero⟩ := h
  have hD : ∀ f ∈ I.db, renF g f ∈ J.db := fun f hf => (hdb _).mpr ⟨f, hf, rfl⟩
  have hF : ∀ x y, x ∈ I.db → y ∈ I.db → renF g x = renF g y → x = y := by
    intro x y hx hy hxy
    obtain ⟨xp, xa⟩ := x
    obtain ⟨yp, ya⟩ := y
    simp only [renF, Fact.mk.injEq] at hxy
    obtain ⟨rfl, ha⟩ := hxy
    rw [map_injOn hinj xa ya (fun a ha => ⟨_, hx, ha⟩) (fun a ha => ⟨_, hy, ha⟩) ha]
  have hcount : ∀ α ∈ I.db, (renT g T).leaves.count (renF g α) = T.leaves.count α := by
    intro α hα
    rw [leaves_renT]
    exact count_map_of_injOn (renF g) α _ fun x hx he => hF x α (leaves_mem hT x hx) hα he
  refine ⟨?_, ?_, ?_, ?_, ?_, renT g T, isProofTree_ren g hD hT, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := (hdb f).mp hf
    simpa [renF] using hdbI f₀ hf₀
  · simpa [htup] using hlen
  · intro c hc
    rw [htup] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨f, hf, hcf⟩ := htupI c₀ hc₀
    exact ⟨renF g f, hD f hf, List.mem_map_of_mem hcf⟩
  · rintro ⟨β, k⟩ hβ
    obtain ⟨α, hα, rfl⟩ := (hbag β k).mp hβ
    exact ⟨hD α (hbagI _ hα).1, (hbagI _ hα).2⟩
  · intro β k k' h1 h2
    obtain ⟨α, hα, rfl⟩ := (hbag _ k).mp h1
    obtain ⟨α', hα', he⟩ := (hbag _ k').mp h2
    rw [hF α' α (hbagI _ hα').1 (hbagI _ hα).1 he.symm] at hα'
    exact hfun α k k' hα hα'
  · rw [label_renT, hlab, htup]; rfl
  · intro β k hβ
    obtain ⟨α, hα, rfl⟩ := (hbag β k).mp hβ
    rw [hcount α (hbagI _ hα).1]
    exact hcnt α k hα
  · intro β hβ
    by_contra hne
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ T.leaves, renF g x = β := by
      have hpos := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
      rw [leaves_renT] at hpos
      exact List.mem_map.mp hpos
    have hx0 : T.leaves.count x = 0 :=
      hzero x fun k hk => hβ k ((hbag _ k).mpr ⟨x, hk, rfl⟩)
    exact (List.count_eq_zero.mp hx0) hx

end Rename

/-! ### The reading does not depend on the naming -/

section Unique

variable {q : Problem.Param} {A : Type} [(L q).Structure A]

private theorem exists_ofFn {ν : A → ℕ} (l : List ℕ) (h : ∀ c ∈ l, ∃ a, ν a = c) {n : ℕ}
    (hn : l.length = n) : ∃ x : Fin n → A, l = List.ofFn (ν ∘ x) := by
  subst hn
  refine ⟨fun i => (h l[i] (List.getElem_mem _)).choose, ?_⟩
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [(h l[i] (List.getElem_mem _)).choose_spec]

private theorem mem_range_of_reads {ν : A → ℕ} {J : Problem.Instance} (hR : Reads q A ν J)
    {c : ℕ} (hc : Problem.inDom J.db c) : ∃ a, ν a = c := by
  obtain ⟨f, hf, hcf⟩ := hc
  obtain ⟨P, hP, x, -, rfl⟩ := (hR.1 f).mp hf
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hcf
  exact ⟨x i, hi⟩

/-- Two injective readings of the same structure are equally yes-instances. -/
theorem isYes_of_reads {ν ν' : A → ℕ} (hν : Function.Injective ν) (hν' : Function.Injective ν')
    {J J' : Problem.Instance} (hR : Reads q A ν J) (hR' : Reads q A ν' J')
    (h : Problem.IsYes q J) : Problem.IsYes q J' := by
  classical
  let g : ℕ → ℕ := fun n => if hn : ∃ a, ν a = n then ν' hn.choose else n
  have hg : ∀ a, g (ν a) = ν' a := by
    intro a
    have hex : ∃ b, ν b = ν a := ⟨a, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    rw [hν hex.choose_spec]
  have hmap : ∀ {n} (x : Fin n → A), (List.ofFn (ν ∘ x)).map g = List.ofFn (ν' ∘ x) := by
    intro n x
    simp [List.map_ofFn, Function.comp_def, hg]
  obtain ⟨hdb, htup, hbag⟩ := hR
  obtain ⟨hdb', htup', hbag'⟩ := hR'
  refine isYes_transfer q J J' g (fun f => ?_) ?_ (fun β k => ?_) ?_ h
  · rw [hdb' f]
    constructor
    · rintro ⟨P, hP, x, hx, rfl⟩
      exact ⟨_, (hdb _).mpr ⟨P, hP, x, hx, rfl⟩, by simp [renF, hmap]⟩
    · rintro ⟨f₀, hf₀, rfl⟩
      obtain ⟨P, hP, x, hx, rfl⟩ := (hdb f₀).mp hf₀
      exact ⟨P, hP, x, hx, by simp [renF, hmap]⟩
  · obtain ⟨-, hlen, htupI, -⟩ := h
    obtain ⟨x, hx⟩ := exists_ofFn J.tuple
      (fun c hc => mem_range_of_reads ⟨hdb, htup, hbag⟩ (htupI c hc)) hlen
    rw [(htup' x).mp ((htup x).mpr hx), hx, hmap]
  · rw [hbag' β k]
    constructor
    · rintro ⟨P, hP, e, x, hx, rfl, rfl⟩
      exact ⟨_, (hbag _ _).mpr ⟨P, hP, e, x, hx, rfl, rfl⟩, by simp [renF, hmap]⟩
    · rintro ⟨α, hα, rfl⟩
      obtain ⟨P, hP, e, x, hx, rfl, rfl⟩ := (hbag α _).mp hα
      exact ⟨P, hP, e, x, hx, by simp [renF, hmap], rfl⟩
  · intro a b ha hb hab
    obtain ⟨u, rfl⟩ := mem_range_of_reads ⟨hdb, htup, hbag⟩ ha
    obtain ⟨v, rfl⟩ := mem_range_of_reads ⟨hdb, htup, hbag⟩ hb
    rw [hg, hg] at hab
    rw [hν' hab]

/-- Along any injective reading, the semantics on structures is the concrete one. -/
theorem holds_iff_of_reads {ν : A → ℕ} (hν : Function.Injective ν) {J : Problem.Instance}
    (hR : Reads q A ν J) : Holds q A ↔ (∀ a : A, ¬ Foreign q a) ∧ Problem.IsYes q J := by
  constructor
  · rintro ⟨hfor, ν', hν', J', hR', hy⟩
    exact ⟨hfor, isYes_of_reads hν' hν hR' hR hy⟩
  · rintro ⟨hfor, hy⟩
    exact ⟨hfor, ν, hν, J, hR, hy⟩

end Unique

/-- `WhyMultiplicity_ALL[Q]` on finite structures of the vocabulary `L q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := Holds q A
  iso_invariant e := ⟨holds_equiv e, holds_equiv e.symm⟩

end Spec

namespace Spec

/-! ### The encoding -/

section Encoder

open Problem

/-- A fact is over a predicate of `edb(Σ)` and has as many arguments as the arity of its
predicate. The facts that are not are represented by `foreign` elements. -/
def Typed (q : Param) (f : Fact) : Prop := IsEdb q f.pred ∧ f.args.length = f.pred.arity

instance (q : Param) (f : Fact) : Decidable (Typed q f) :=
  inferInstanceAs (Decidable (IsEdb q f.pred ∧ f.args.length = f.pred.arity))

/-- The constants of an instance: those of the facts of `D`, of `t̄`, and of the facts of the
bag. -/
def consts (I : Instance) : Finset ℕ :=
  (I.db.flatMap Fact.args ++ I.tuple ++ I.bag.flatMap (fun p => p.1.args)).toFinset

/-- The facts of `D` that are not typed, in order. -/
def foreignDb (q : Param) (I : Instance) : List Fact := I.db.filter (fun f => !decide (Typed q f))

/-- The universe of the encoding of `I`: one element per constant of `I`, one per entry of the
bag list, one per untyped fact of the `D` list, and `size I` bit positions. -/
def Univ (q : Param) (I : Instance) : Type :=
  {c : ℕ // c ∈ consts I} ⊕ (Fin I.bag.length ⊕ (Fin (foreignDb q I).length ⊕ Fin (size I)))

instance (q : Param) (I : Instance) : DecidableEq (Univ q I) :=
  inferInstanceAs (DecidableEq ({c : ℕ // c ∈ consts I} ⊕ _))

instance (q : Param) (I : Instance) : Fintype (Univ q I) :=
  inferInstanceAs (Fintype ({c : ℕ // c ∈ consts I} ⊕ _))

/-- The constant an element stands for, if it is a constant element. -/
def cval {q : Param} {I : Instance} : Univ q I → Option ℕ
  | .inl c => some c.1
  | .inr _ => none

/-- The index in the bag list of a bag-entry element. -/
def eidx {q : Param} {I : Instance} : Univ q I → Option (Fin I.bag.length)
  | .inr (.inl j) => some j
  | _ => none

/-- The index in the list of untyped facts of `D` of an element standing for one. -/
def fidx {q : Param} {I : Instance} : Univ q I → Option (Fin (foreignDb q I).length)
  | .inr (.inr (.inl k)) => some k
  | _ => none

/-- The index of a bit position. -/
def pidx {q : Param} {I : Instance} : Univ q I → Option (Fin (size I))
  | .inr (.inr (.inr p)) => some p
  | _ => none

/-- `argsEq l x`: the elements `x 0, …, x (n - 1)` are constant elements standing for the
constants of the list `l`, in order. It is computed by going through the list `l`. -/
def argsEq {q : Param} {I : Instance} {n : ℕ} (l : List ℕ) (x : Fin n → Univ q I) : Bool :=
  decide (l.length = n) &&
    l.zipIdx.all fun p => if h : p.2 < n then cval (x ⟨p.2, h⟩) == some p.1 else false

theorem argsEq_iff {q : Param} {I : Instance} {n : ℕ} (l : List ℕ) (x : Fin n → Univ q I) :
    argsEq l x = true ↔ l.map some = List.ofFn (cval ∘ x) := by
  unfold argsEq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.length_map] at h1
    have hm : (l[i], i) ∈ l.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [h1])
    have := hall _ hm
    have hi : i < n := hlen ▸ h1
    simp only [hi, ↓reduceDIte, beq_iff_eq] at this
    simp [this]
  · intro h
    have hlen : l.length = n := by simpa using congrArg List.length h
    refine ⟨hlen, fun p hp => ?_⟩
    obtain ⟨c, i⟩ := p
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    have hi : i < l.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    have hin : i < n := hlen ▸ hi
    simp only [hin, ↓reduceDIte, beq_iff_eq]
    have h3 := congrArg (fun m => m[i]?) h
    simp only [List.getElem?_map, hget, List.getElem?_ofFn] at h3
    simp only [Option.map_some, hin, ↓reduceDIte] at h3
    simpa using h3.symm

/-- The relations of the encoding of `I`, as computations. -/
def relBool (q : Param) (I : Instance) : ∀ {n}, Sym q n → (Fin n → Univ q I) → Bool
  | _, .cst, x => (cval (x 0)).isSome
  | _, .entry, x =>
    match eidx (x 0) with
    | some j => decide (Typed q I.bag[j].1)
    | none => false
  | _, .posn, x => (pidx (x 0)).isSome
  | _, .foreign, x =>
    match eidx (x 0) with
    | some j => !decide (Typed q I.bag[j].1)
    | none => (fidx (x 0)).isSome
  | _, .le, x =>
    match pidx (x 0), pidx (x 1) with
    | some p, some p' => decide (p ≤ p')
    | _, _ => false
  | _, .bit, x =>
    match eidx (x 0), pidx (x 1) with
    | some j, some p => decide (Typed q I.bag[j].1) && I.bag[j].2.testBit p
    | _, _ => false
  | _, .ans, x => decide (List.ofFn (cval ∘ x) = I.tuple.map some)
  | _, .db P _, x => I.db.any fun f => decide (f.pred = P) && argsEq f.args x
  | _, .bag P _, x =>
    match eidx (x 0) with
    | some j =>
      decide (I.bag[j].1.pred = P) && argsEq I.bag[j].1.args (Fin.tail x)
    | none => false

private theorem length_le_factSize (f : Fact) : f.args.length ≤ factSize f := by
  have h := List.length_le_sum_of_one_le (f.args.map numSize)
    (fun i hi => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
      exact le_max_left _ _)
  simp only [List.length_map] at h
  unfold factSize
  omega

private theorem sum_map_le {α : Type} (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => le_rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) (sum_map_le f g h l)

private theorem length_le_sum_map {α : Type} (f : α → ℕ) (h : ∀ a, 1 ≤ f a) :
    ∀ l : List α, l.length ≤ (l.map f).sum
  | [] => le_rfl
  | a :: l => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := length_le_sum_map f h l
    have := h a
    omega

private theorem flatMap_length_le {α : Type} (f : α → List ℕ) (g : α → ℕ)
    (h : ∀ a, (f a).length ≤ g a) : ∀ l : List α, (l.flatMap f).length ≤ (l.map g).sum
  | [] => le_rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := flatMap_length_le f g h l
    have := h a
    omega

private theorem one_le_factSize (f : Fact) : 1 ≤ factSize f := by unfold factSize; omega

private theorem card_consts_le (I : Instance) : (consts I).card ≤ size I := by
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append]
  have h1 := flatMap_length_le Fact.args factSize length_le_factSize I.db
  have h2 := List.length_le_sum_of_one_le (I.tuple.map numSize)
    (fun i hi => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
      exact le_max_left _ _)
  have h3 := flatMap_length_le (fun p : Fact × ℕ => p.1.args) (fun p => factSize p.1 + numSize p.2)
    (fun p => (length_le_factSize p.1).trans (Nat.le_add_right _ _)) I.bag
  simp only [List.length_map] at h2
  unfold size
  omega

private theorem bag_length_le (I : Instance) : I.bag.length ≤ size I := by
  have := length_le_sum_map (fun p : Fact × ℕ => factSize p.1 + numSize p.2)
    (fun p => (one_le_factSize p.1).trans (Nat.le_add_right _ _)) I.bag
  unfold size
  omega

private theorem foreignDb_length_le (q : Param) (I : Instance) :
    (foreignDb q I).length ≤ size I := by
  have h1 : (foreignDb q I).length ≤ I.db.length := List.length_filter_le _ _
  have := length_le_sum_map factSize one_le_factSize I.db
  unfold size
  omega

private theorem card_univ (q : Param) (I : Instance) :
    Nat.card (Univ q I) = (consts I).card + (I.bag.length + ((foreignDb q I).length + size I)) := by
  unfold Univ
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp [Nat.card_eq_fintype_card]

/-- The encoding of the instances of `WhyMultiplicity_ALL[Q]`: the constants are elements,
the facts of `D` and the tuple `t̄` are tuples of the relations `db P` and `ans`, each entry
`(α, k)` of the bag list is an element linked to the arguments of `α` by `bag P`, and whose
multiplicity `k` is written in binary on the `size I` bit positions. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => relBool q I R x
  card_le := Encoding.linear_bound (c := 4) fun I => by
    rw [card_univ]
    have := card_consts_le I
    have := bag_length_le I
    have := foreignDb_length_le q I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! #### The encoded relations -/

variable {q : Param} {I : Instance}

/-- The element of a constant. -/
def cPt (q : Param) (I : Instance) (c : ℕ) (h : c ∈ consts I) : (encoding q).Univ I :=
  Sum.inl ⟨c, h⟩
/-- The element of an entry of the bag list. -/
def ePt (q : Param) (I : Instance) (j : Fin I.bag.length) : (encoding q).Univ I :=
  Sum.inr (Sum.inl j)
/-- The element of an untyped fact of `D`. -/
def fPt (q : Param) (I : Instance) (k : Fin (foreignDb q I).length) : (encoding q).Univ I :=
  Sum.inr (Sum.inr (Sum.inl k))
/-- The bit position of index `p`. -/
def posPt (q : Param) (I : Instance) (p : Fin (size I)) : (encoding q).Univ I :=
  Sum.inr (Sum.inr (Sum.inr p))

@[simp] private theorem cval_cPt (c h) : cval (cPt q I c h) = some c := rfl
@[simp] private theorem cval_ePt (j) : cval (ePt q I j) = none := rfl
@[simp] private theorem cval_fPt (k) : cval (fPt q I k) = none := rfl
@[simp] private theorem cval_posPt (p) : cval (posPt q I p) = none := rfl
@[simp] private theorem eidx_cPt (c h) : eidx (cPt q I c h) = none := rfl
@[simp] private theorem eidx_ePt (j) : eidx (ePt q I j) = some j := rfl
@[simp] private theorem eidx_fPt (k) : eidx (fPt q I k) = none := rfl
@[simp] private theorem eidx_posPt (p) : eidx (posPt q I p) = none := rfl
@[simp] private theorem fidx_cPt (c h) : fidx (cPt q I c h) = none := rfl
@[simp] private theorem fidx_ePt (j) : fidx (ePt q I j) = none := rfl
@[simp] private theorem fidx_fPt (k) : fidx (fPt q I k) = some k := rfl
@[simp] private theorem fidx_posPt (p) : fidx (posPt q I p) = none := rfl
@[simp] private theorem pidx_cPt (c h) : pidx (cPt q I c h) = none := rfl
@[simp] private theorem pidx_ePt (j) : pidx (ePt q I j) = none := rfl
@[simp] private theorem pidx_fPt (k) : pidx (fPt q I k) = none := rfl
@[simp] private theorem pidx_posPt (p) : pidx (posPt q I p) = some p := rfl

/-- Every element of an encoded universe is one of the four kinds. -/
theorem pt_cases (u : (encoding q).Univ I) :
    (∃ c h, u = cPt q I c h) ∨ (∃ j, u = ePt q I j) ∨ (∃ k, u = fPt q I k) ∨
      ∃ p, u = posPt q I p := by
  rcases u with ⟨c, h⟩ | j | k | p
  · exact Or.inl ⟨c, h, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))

private theorem eq_ePt_iff {u : (encoding q).Univ I} {j} : u = ePt q I j ↔ eidx u = some j := by
  rcases pt_cases u with ⟨c, h, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩
  · simp only [eidx_cPt, reduceCtorEq, iff_false]; exact fun h => by cases h
  · simp only [eidx_ePt, Option.some.injEq]
    exact ⟨fun h => Sum.inl.inj (Sum.inr.inj h), fun h => h ▸ rfl⟩
  · simp only [eidx_fPt, reduceCtorEq, iff_false]; exact fun h => by cases h
  · simp only [eidx_posPt, reduceCtorEq, iff_false]; exact fun h => by cases h

private theorem eq_posPt_iff {u : (encoding q).Univ I} {p} :
    u = posPt q I p ↔ pidx u = some p := by
  rcases pt_cases u with ⟨c, h, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨p', rfl⟩
  · simp only [pidx_cPt, reduceCtorEq, iff_false]; exact fun h => by cases h
  · simp only [pidx_ePt, reduceCtorEq, iff_false]; exact fun h => by cases h
  · simp only [pidx_fPt, reduceCtorEq, iff_false]; exact fun h => by cases h
  · simp only [pidx_posPt, Option.some.injEq]
    exact ⟨fun h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)), fun h => h ▸ rfl⟩

/-- The naming of the elements of an encoded universe used to read it back: a constant element
is named by its constant, the other elements by numbers above all the constants. -/
def nu0 (q : Param) (I : Instance) (u : (encoding q).Univ I) : ℕ :=
  match (u : Univ q I) with
  | .inl c => c.1
  | .inr r => (consts I).sup id + 1 + Encodable.encode r

private theorem lt_nu0_inr {c : ℕ} (hc : c ∈ consts I) (r) : c < nu0 q I (.inr r) := by
  have : c ≤ (consts I).sup id := Finset.le_sup (f := id) hc
  simp only [nu0]
  omega

private theorem nu0_injective : Function.Injective (nu0 q I) := by
  rintro (c | r) (c' | r') h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd h (ne_of_lt (lt_nu0_inr c.2 r'))
  · exact absurd h.symm (ne_of_lt (lt_nu0_inr c'.2 r))
  · simp only [nu0, Nat.add_left_cancel_iff] at h
    exact congrArg Sum.inr (Encodable.encode_injective h)

private theorem nu0_of_cval {u : (encoding q).Univ I} {m : ℕ} (h : cval u = some m) : nu0 q I u = m := by
  cases u with
  | inl c => simpa [cval, nu0] using h
  | inr r => simp [cval] at h

private theorem cval_of_mem {u : (encoding q).Univ I} (h : nu0 q I u ∈ consts I) :
    cval u = some (nu0 q I u) := by
  cases u with
  | inl c => rfl
  | inr r => exact absurd (lt_nu0_inr h r) (lt_irrefl _)

private theorem ofFn_cval {n : ℕ} {x : Fin n → (encoding q).Univ I} {l : List ℕ}
    (h : List.ofFn (cval ∘ x) = l.map some) : l = List.ofFn (nu0 q I ∘ x) := by
  have hlen : l.length = n := by simpa using (congrArg List.length h).symm
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have hi := List.getElem_of_eq h (by simpa using h2)
  simp only [List.getElem_ofFn, List.getElem_map] at hi
  simp [nu0_of_cval hi]

private theorem cval_ofFn {n : ℕ} {x : Fin n → (encoding q).Univ I} {l : List ℕ}
    (hl : ∀ c ∈ l, c ∈ consts I) (h : l = List.ofFn (nu0 q I ∘ x)) :
    List.ofFn (cval ∘ x) = l.map some := by
  subst h
  rw [List.map_ofFn]
  congr 1
  funext i
  exact cval_of_mem (hl _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

private theorem exists_nu0 {l : List ℕ} (hl : ∀ c ∈ l, c ∈ consts I) {n : ℕ} (hn : l.length = n) :
    ∃ x : Fin n → (encoding q).Univ I, l = List.ofFn (nu0 q I ∘ x) := by
  subst hn
  refine ⟨fun i => cPt q I l[i] (hl _ (List.getElem_mem _)), ?_⟩
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rfl

private theorem mem_consts_db {f : Fact} (hf : f ∈ I.db) {c : ℕ} (hc : c ∈ f.args) :
    c ∈ consts I := by
  simp only [consts, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl ⟨f, hf, hc⟩)

private theorem mem_consts_tuple {c : ℕ} (hc : c ∈ I.tuple) : c ∈ consts I := by
  simp only [consts, List.mem_toFinset, List.mem_append]
  exact Or.inl (Or.inr hc)

private theorem mem_consts_bag {p : Fact × ℕ} (hp : p ∈ I.bag) {c : ℕ} (hc : c ∈ p.1.args) :
    c ∈ consts I := by
  simp only [consts, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨p, hp, hc⟩

private theorem enc_rel {n} (R : Sym q n) (x : Fin n → (encoding q).Univ I) :
    RelMap (L := L q) R x ↔ relBool q I R x = true := Iff.rfl

private theorem enc_db {P : Pred} {hP : IsEdb q P} (x : Fin P.arity → (encoding q).Univ I) :
    RelMap (L := L q) (Sym.db P hP) x ↔
      ∃ f ∈ I.db, f.pred = P ∧ f.args.map some = List.ofFn (cval ∘ x) := by
  rw [enc_rel]
  simp only [relBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => argsEq_iff _ _

private theorem enc_ans (x : Fin q.query.ans.arity → (encoding q).Univ I) :
    RelMap (L := L q) Sym.ans x ↔ List.ofFn (cval ∘ x) = I.tuple.map some := by
  rw [enc_rel]
  simp [relBool]

private theorem enc_bag' {P : Pred} {hP : IsEdb q P}
    (x : Fin (P.arity + 1) → (encoding q).Univ I) :
    RelMap (L := L q) (Sym.bag P hP) x ↔
      ∃ j, eidx (x 0) = some j ∧ I.bag[j].1.pred = P ∧
        I.bag[j].1.args.map some = List.ofFn (cval ∘ Fin.tail x) := by
  rw [enc_rel]
  simp only [relBool]
  generalize eidx (x 0) = e
  rcases e with _ | j <;> simp
  exact fun _ => argsEq_iff _ _

private theorem enc_bag {P : Pred} {hP : IsEdb q P} (e : (encoding q).Univ I)
    (x : Fin P.arity → (encoding q).Univ I) :
    RelMap (L := L q) (Sym.bag P hP) (Fin.cons e x : Fin _ → (encoding q).Univ I) ↔
      ∃ j, e = ePt q I j ∧ I.bag[j].1.pred = P ∧
        I.bag[j].1.args.map some = List.ofFn (cval ∘ x) := by
  rw [enc_bag']
  simp only [Fin.cons_zero, Fin.tail_cons, eq_ePt_iff]

private theorem enc_foreign (u : (encoding q).Univ I) :
    Foreign q u ↔ ((∃ j, eidx u = some j ∧ ¬ Typed q I.bag[j].1) ∨
      (eidx u = none ∧ (fidx u).isSome)) := by
  simp only [Foreign, enc_rel, relBool, Matrix.cons_val_zero]
  generalize eidx u = e
  rcases e with _ | j <;> simp

private theorem binEnum : BinEnum (Le q (A := (encoding q).Univ I)) (Posn q) (posPt q I) where
  injective p p' h := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
  posn_iff u := by
    simp only [Posn, enc_rel, relBool, Matrix.cons_val_zero, Option.isSome_iff_exists,
      eq_posPt_iff]
  le_iff p p' := by
    simp only [Le, enc_rel, relBool]
    simp

private theorem numSize_le_size {p : Fact × ℕ} (hp : p ∈ I.bag) : numSize p.2 ≤ size I := by
  have hmem : factSize p.1 + numSize p.2 ∈ I.bag.map (fun p => factSize p.1 + numSize p.2) :=
    List.mem_map_of_mem hp
  have hle := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
  unfold size
  omega

private theorem mult_enc (j : Fin I.bag.length) (hj : Typed q I.bag[j].1) :
    mult q (ePt q I j) = I.bag[j].2 := by
  refine binEnum.binNum_eq_of_testBit _ ?_ _ fun p => ?_
  · have h1 := Nat.lt_size_self I.bag[j].2
    have h2 : Nat.size I.bag[j].2 ≤ size I :=
      (le_max_right _ _).trans (numSize_le_size (List.getElem_mem _))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  · simp only [Bit, enc_rel, relBool]
    simp only [eidx_ePt, pidx_posPt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.and_eq_true, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun _ => hj

private theorem noForeign_iff :
    (∀ u : (encoding q).Univ I, ¬ Foreign q u) ↔
      (∀ f ∈ I.db, Typed q f) ∧ ∀ p ∈ I.bag, Typed q p.1 := by
  constructor
  · intro h
    refine ⟨fun f hf => ?_, fun p hp => ?_⟩
    · by_contra hT
      have hmem : f ∈ foreignDb q I := List.mem_filter.mpr ⟨hf, by simpa using hT⟩
      obtain ⟨k, hk, -⟩ := List.mem_iff_getElem.mp hmem
      exact h (fPt q I ⟨k, hk⟩) ((enc_foreign _).mpr (Or.inr (by simp)))
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      by_contra hT
      exact h (ePt q I ⟨j, hj⟩) ((enc_foreign _).mpr (Or.inl ⟨⟨j, hj⟩, by simp, hT⟩))
  · rintro ⟨hdb, hbag⟩ u hu
    rw [enc_foreign] at hu
    rcases pt_cases u with ⟨c, h, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩
    · simp at hu
    · simp only [eidx_ePt, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
        or_false] at hu
      exact hu (hbag _ (List.getElem_mem _))
    · have hmem : (foreignDb q I)[k] ∈ foreignDb q I := List.getElem_mem _
      obtain ⟨hf, hT⟩ := List.mem_filter.mp hmem
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hT
      exact hT (hdb _ hf)
    · simp at hu

/-- Without untyped pieces, the encoding of `I` is read back as `I` itself. -/
private theorem reads_enc (hdbT : ∀ f ∈ I.db, Typed q f) (hbagT : ∀ p ∈ I.bag, Typed q p.1) :
    Reads q ((encoding q).Univ I) (nu0 q I) I := by
  refine ⟨fun f => ?_, fun x => ?_, fun β k => ?_⟩
  · constructor
    · intro hf
      obtain ⟨hP, hlen⟩ := hdbT f hf
      obtain ⟨x, hx⟩ := exists_nu0 (fun c hc => mem_consts_db hf hc) hlen
      refine ⟨f.pred, hP, x, (enc_db x).mpr ⟨f, hf, rfl, ?_⟩, by rw [← hx]⟩
      exact (cval_ofFn (fun c hc => mem_consts_db hf hc) hx).symm
    · rintro ⟨P, hP, x, hx, rfl⟩
      obtain ⟨f, hf, rfl, hfx⟩ := (enc_db x).mp hx
      rw [← ofFn_cval hfx.symm]
      exact hf
  · rw [enc_ans]
    constructor
    · exact ofFn_cval
    · exact cval_ofFn fun c hc => mem_consts_tuple hc
  · constructor
    · intro hβ
      obtain ⟨j, hj, hjβ⟩ := List.mem_iff_getElem.mp hβ
      have hT := hbagT _ hβ
      rw [← hjβ] at hT
      obtain ⟨hP, hlen⟩ := hT
      have hc : ∀ c ∈ I.bag[j].1.args, c ∈ consts I :=
        fun c hc => mem_consts_bag (List.getElem_mem hj) hc
      obtain ⟨x, hx⟩ := exists_nu0 hc hlen
      refine ⟨_, hP, ePt q I ⟨j, hj⟩, x, (enc_bag _ x).mpr ⟨⟨j, hj⟩, rfl, rfl, ?_⟩, ?_, ?_⟩
      · exact (cval_ofFn hc hx).symm
      · rw [← hx, hjβ]
      · rw [mult_enc ⟨j, hj⟩ ⟨hP, hlen⟩]
        exact (congrArg Prod.snd hjβ).symm
    · rintro ⟨P, hP, e, x, hx, rfl, rfl⟩
      obtain ⟨j, rfl, hjP, hjx⟩ := (enc_bag e x).mp hx
      have hargs := ofFn_cval hjx.symm
      have hT : Typed q I.bag[j].1 := by
        refine ⟨hjP ▸ hP, ?_⟩
        rw [hargs, hjP]; simp
      rw [mult_enc j hT]
      have : (⟨P, List.ofFn (nu0 q I ∘ x)⟩ : Fact) = I.bag[j].1 := by
        rw [← hargs, ← hjP]
      rw [this]
      exact List.getElem_mem _

/-- **The encoding is faithful for the semantics on structures.** -/
theorem faithful_problem (q : Param) : (encoding q).Faithful (IsYes q) (problem q) := by
  intro I
  change IsYes q I ↔ Holds q ((encoding q).Univ I)
  constructor
  · intro hy
    have hdbT : ∀ f ∈ I.db, Typed q f := fun f hf => hy.1 f hf
    have hbagT : ∀ p ∈ I.bag, Typed q p.1 := fun p hp => hdbT _ (hy.2.2.2.1 p hp).1
    exact ⟨noForeign_iff.mpr ⟨hdbT, hbagT⟩, nu0 q I, nu0_injective, I, reads_enc hdbT hbagT, hy⟩
  · intro h
    obtain ⟨hdbT, hbagT⟩ := noForeign_iff.mp h.1
    exact ((holds_iff_of_reads nu0_injective (reads_enc hdbT hbagT)).mp h).2

end Encoder

end Spec

namespace Spec

/-! ### Well-formedness -/

section WellFormed

open Problem

variable {q : Param}

/-- The predicates occurring in the program of the query. -/
def predsOf (q : Param) : List Pred :=
  q.query.prog.flatMap (fun σ => σ.head.pred :: σ.body.map RAtom.pred)

/-- The predicates of `edb(Σ)`, as a list. -/
def edbList (q : Param) : List Pred := (predsOf q).filter (fun P => decide (IsEdb q P))

theorem mem_edbList {P : Pred} : P ∈ edbList q ↔ IsEdb q P := by
  simp only [edbList, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨⟨σ, hσ, h⟩, -⟩
  simp only [predsOf, List.mem_flatMap, List.mem_cons, List.mem_map]
  rcases h with h | ⟨a, ha, h⟩
  · exact ⟨σ, hσ, Or.inl h.symm⟩
  · exact ⟨σ, hσ, Or.inr ⟨a, ha, h⟩⟩

instance (q : Param) : Finite {P : Pred // IsEdb q P} :=
  Finite.of_injective (fun P : {P : Pred // IsEdb q P} =>
    (⟨P.1, List.mem_toFinset.mpr (mem_edbList.mpr P.2)⟩ : {P // P ∈ (edbList q).toFinset}))
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h :))

section Formulas

variable {n : ℕ}

/-- The atomic formula `cst t`. -/
def cstF (t : (L q).Term (Empty ⊕ Fin n)) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (Sym.cst : (L q).Relations 1) t
/-- The atomic formula `entry t`. -/
def entryF (t : (L q).Term (Empty ⊕ Fin n)) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (Sym.entry : (L q).Relations 1) t
/-- The atomic formula `posn t`. -/
def posnF (t : (L q).Term (Empty ⊕ Fin n)) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (Sym.posn : (L q).Relations 1) t
/-- The atomic formula `foreign t`. -/
def foreignF (t : (L q).Term (Empty ⊕ Fin n)) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (Sym.foreign : (L q).Relations 1) t
/-- The atomic formula `le t t'`. -/
def leF (t t' : (L q).Term (Empty ⊕ Fin n)) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₂ (Sym.le : (L q).Relations 2) t t'
/-- The atomic formula `bit t t'`. -/
def bitF (t t' : (L q).Term (Empty ⊕ Fin n)) : (L q).BoundedFormula Empty n :=
  Relations.boundedFormula₂ (Sym.bit : (L q).Relations 2) t t'

end Formulas

/-- Every element has exactly one of the four sorts. -/
def sortsF : (L q).BoundedFormula Empty 1 :=
  (cstF &0 ⊔ entryF &0 ⊔ posnF &0 ⊔ foreignF &0) ⊓
    ∼(cstF &0 ⊓ entryF &0) ⊓ ∼(cstF &0 ⊓ posnF &0) ⊓ ∼(cstF &0 ⊓ foreignF &0) ⊓
    ∼(entryF &0 ⊓ posnF &0) ⊓ ∼(entryF &0 ⊓ foreignF &0) ⊓ ∼(posnF &0 ⊓ foreignF &0)

/-- The arguments of the `ans` tuples are constants. -/
noncomputable def ansF (q : Param) : (L q).Sentence :=
  BoundedFormula.alls (n := q.query.ans.arity)
    (Relations.boundedFormula (Sym.ans : (L q).Relations _) (fun i => &i) ⟹
      BoundedFormula.iInf (fun i : Fin q.query.ans.arity => cstF &i))

/-- The arguments of the `db P` tuples are constants. -/
noncomputable def dbF (P : Pred) (hP : IsEdb q P) : (L q).Sentence :=
  BoundedFormula.alls (n := P.arity)
    (Relations.boundedFormula (Sym.db P hP : (L q).Relations _) (fun i => &i) ⟹
      BoundedFormula.iInf (fun i : Fin P.arity => cstF &i))

/-- The first argument of the `bag P` tuples is a bag entry, the others are constants. -/
noncomputable def bagF (P : Pred) (hP : IsEdb q P) : (L q).Sentence :=
  BoundedFormula.alls (n := P.arity + 1)
    (Relations.boundedFormula (Sym.bag P hP : (L q).Relations _) (fun i => &i) ⟹
      (entryF &0 ⊓ BoundedFormula.iInf (fun i : Fin P.arity => cstF &(i.succ))))

/-- The well-formedness sentence: the four sorts partition the universe; `le` is a linear order
of the bit positions; `bit` relates bag entries to bit positions; the arguments of `ans`, of
`db P` and of `bag P` are constants, except the first argument of `bag P`, a bag entry. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  ∀' sortsF ⊓
  ∀' ∀' (leF &0 &1 ⟹ (posnF &0 ⊓ posnF &1)) ⊓
  ∀' ∀' (bitF &0 &1 ⟹ (entryF &0 ⊓ posnF &1)) ⊓
  ∀' (posnF &0 ⟹ leF &0 &0) ⊓
  ∀' ∀' ∀' (leF &0 &1 ⟹ (leF &1 &2 ⟹ leF &0 &2)) ⊓
  ∀' ∀' (leF &0 &1 ⟹ (leF &1 &0 ⟹ (&0 =' &1))) ⊓
  ∀' ∀' (posnF &0 ⟹ (posnF &1 ⟹ (leF &0 &1 ⊔ leF &1 &0))) ⊓
  ansF q ⊓
  Formula.iInf (fun P : {P : Pred // IsEdb q P} => dbF P.1 P.2 ⊓ bagF P.1 P.2)

/-- Well-formed structures. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness condition, as a property of a structure. -/
def WF (q : Param) (A : Type) [(L q).Structure A] : Prop :=
  (∀ a : A, (Cst q a ∨ Entry q a ∨ Posn q a ∨ Foreign q a) ∧ ¬(Cst q a ∧ Entry q a) ∧
    ¬(Cst q a ∧ Posn q a) ∧ ¬(Cst q a ∧ Foreign q a) ∧ ¬(Entry q a ∧ Posn q a) ∧
    ¬(Entry q a ∧ Foreign q a) ∧ ¬(Posn q a ∧ Foreign q a)) ∧
  (∀ a b : A, Le q a b → Posn q a ∧ Posn q b) ∧
  (∀ a b : A, Bit q a b → Entry q a ∧ Posn q b) ∧
  (∀ a : A, Posn q a → Le q a a) ∧
  (∀ a b c : A, Le q a b → Le q b c → Le q a c) ∧
  (∀ a b : A, Le q a b → Le q b a → a = b) ∧
  (∀ a b : A, Posn q a → Posn q b → Le q a b ∨ Le q b a) ∧
  (∀ x : Fin q.query.ans.arity → A, RelMap (L := L q) Sym.ans x → ∀ i, Cst q (x i)) ∧
  (∀ (P : Pred) (hP : IsEdb q P) (x : Fin P.arity → A),
    RelMap (L := L q) (Sym.db P hP) x → ∀ i, Cst q (x i)) ∧
  (∀ (P : Pred) (hP : IsEdb q P) (x : Fin (P.arity + 1) → A),
    RelMap (L := L q) (Sym.bag P hP) x → Entry q (x 0) ∧ ∀ i : Fin P.arity, Cst q (x i.succ))

section Realize

variable (A : Type) [(L q).Structure A]

private theorem realize_ansF :
    A ⊨ ansF q ↔ ∀ x : Fin q.query.ans.arity → A, RelMap (L := L q) Sym.ans x → ∀ i, Cst q (x i) := by
  simp only [Sentence.Realize, ansF, BoundedFormula.realize_alls]
  simp [cstF, Cst]

private theorem realize_dbF (P : Pred) (hP : IsEdb q P) :
    A ⊨ dbF P hP ↔ ∀ x : Fin P.arity → A, RelMap (L := L q) (Sym.db P hP) x → ∀ i, Cst q (x i) := by
  simp only [Sentence.Realize, dbF, BoundedFormula.realize_alls]
  simp [cstF, Cst]

private theorem realize_bagF (P : Pred) (hP : IsEdb q P) :
    A ⊨ bagF P hP ↔ ∀ x : Fin (P.arity + 1) → A, RelMap (L := L q) (Sym.bag P hP) x →
      Entry q (x 0) ∧ ∀ i : Fin P.arity, Cst q (x i.succ) := by
  simp only [Sentence.Realize, bagF, BoundedFormula.realize_alls]
  simp [cstF, Cst, entryF, Entry]

private theorem realize_iInfS {β : Type} [Finite β] (f : β → (L q).Sentence) :
    A ⊨ Formula.iInf f ↔ ∀ b, A ⊨ f b := Formula.realize_iInf

theorem realize_wfSentence : A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, Sentence.realize_inf, realize_ansF, realize_iInfS, realize_dbF,
    realize_bagF]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_bdEqual, Term.realize_var, Function.comp_apply, Sum.elim_inr,
    sortsF, cstF, entryF, posnF, foreignF, leF, bitF]
  simp [Fin.snoc, WF, Cst, Entry, Posn, Foreign, Le, Bit, and_assoc, or_assoc, forall_and]

end Realize

/-! #### Encoded structures are well-formed -/

section Enc

variable {I : Instance}

private theorem cst_enc (u : (encoding q).Univ I) : Cst q u ↔ (cval u).isSome := Iff.rfl

private theorem entry_enc (u : (encoding q).Univ I) :
    Entry q u ↔ ∃ j, eidx u = some j ∧ Typed q I.bag[j].1 := by
  simp only [Entry, enc_rel, relBool, Matrix.cons_val_zero]
  generalize eidx u = e
  rcases e with _ | j <;> simp

private theorem posn_enc (u : (encoding q).Univ I) : Posn q u ↔ (pidx u).isSome := Iff.rfl

private theorem le_enc (u v : (encoding q).Univ I) :
    Le q u v ↔ ∃ p p', pidx u = some p ∧ pidx v = some p' ∧ p ≤ p' := by
  simp only [Le, enc_rel, relBool, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize pidx u = e
  generalize pidx v = e'
  rcases e with _ | p <;> rcases e' with _ | p' <;> simp

private theorem bit_enc (u v : (encoding q).Univ I) :
    Bit q u v ↔ ∃ j p, eidx u = some j ∧ pidx v = some p ∧ Typed q I.bag[j].1 ∧
      I.bag[j].2.testBit p = true := by
  simp only [Bit, enc_rel, relBool, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize eidx u = e
  generalize pidx v = e'
  rcases e with _ | j <;> rcases e' with _ | p <;> simp

private theorem isSome_of_ofFn {n : ℕ} {x : Fin n → (encoding q).Univ I} {l : List ℕ}
    (h : List.ofFn (cval ∘ x) = l.map some) (i : Fin n) : (cval (x i)).isSome := by
  have hmem : cval (x i) ∈ List.ofFn (cval ∘ x) := List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [h] at hmem
  obtain ⟨c, -, hc⟩ := List.mem_map.mp hmem
  rw [← hc]
  rfl

theorem wf_enc (I : Instance) : WF q ((encoding q).Univ I) := by
  refine ⟨fun a => ?_, fun a b h => ?_, fun a b h => ?_, fun a h => ?_, fun a b c h h' => ?_,
    fun a b h h' => ?_, fun a b h h' => ?_, fun x hx i => ?_, fun P hP x hx i => ?_,
    fun P hP x hx => ?_⟩
  · rcases pt_cases a with ⟨c, h, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩
    · simp [cst_enc, entry_enc, posn_enc, enc_foreign]
    · simp [cst_enc, entry_enc, posn_enc, enc_foreign]
      exact em _
    · simp [cst_enc, entry_enc, posn_enc, enc_foreign]
    · simp [cst_enc, entry_enc, posn_enc, enc_foreign]
  · obtain ⟨p, p', hp, hp', -⟩ := (le_enc a b).mp h
    simp [posn_enc, hp, hp']
  · obtain ⟨j, p, hj, hp, hT, -⟩ := (bit_enc a b).mp h
    exact ⟨(entry_enc a).mpr ⟨j, hj, hT⟩, by simp [posn_enc, hp]⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((posn_enc a).mp h)
    exact (le_enc a a).mpr ⟨p, p, hp, hp, le_rfl⟩
  · obtain ⟨p, p', hp, hp', hle⟩ := (le_enc a b).mp h
    obtain ⟨r, r', hr, hr', hle'⟩ := (le_enc b c).mp h'
    rw [hp'] at hr
    cases hr
    exact (le_enc a c).mpr ⟨p, r', hp, hr', le_trans hle hle'⟩
  · obtain ⟨p, p', hp, hp', hle⟩ := (le_enc a b).mp h
    obtain ⟨r, r', hr, hr', hle'⟩ := (le_enc b a).mp h'
    rw [hp'] at hr
    rw [hp] at hr'
    cases hr
    cases hr'
    rw [eq_posPt_iff.mpr hp, eq_posPt_iff.mpr hp', le_antisymm hle hle']
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((posn_enc a).mp h)
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp ((posn_enc b).mp h')
    rcases le_total p p' with hle | hle
    · exact Or.inl ((le_enc a b).mpr ⟨p, p', hp, hp', hle⟩)
    · exact Or.inr ((le_enc b a).mpr ⟨p', p, hp', hp, hle⟩)
  · exact (cst_enc _).mpr (isSome_of_ofFn ((enc_ans x).mp hx) i)
  · obtain ⟨f, -, -, hf⟩ := (enc_db x).mp hx
    exact (cst_enc _).mpr (isSome_of_ofFn hf.symm i)
  · obtain ⟨j, hj, hjP, hjx⟩ := (enc_bag' x).mp hx
    refine ⟨(entry_enc _).mpr ⟨j, hj, hjP ▸ hP, ?_⟩, fun i => ?_⟩
    · have := congrArg List.length hjx
      simp only [List.length_map, List.length_ofFn] at this
      rw [this, hjP]
    · exact (cst_enc _).mpr (isSome_of_ofFn hjx.symm i)

end Enc

/-- **The encoding is faithful** for the problem restricted to well-formed structures. -/
theorem faithful (q : Param) : (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) :=
  (faithful_problem q).inf (wellFormed q) fun I => (realize_wfSentence _).mpr (wf_enc I)

end WellFormed

end Spec

namespace Spec

/-! ### The decoding -/

section Decoder

open Problem

variable {q : Param}

/-- All the tuples of length `n` of elements of a presented structure `S`, as a list: the
numbers below `S.card ^ n`, each read as the tuple of its digits in base `S.card`. -/
def tuples (S : FinPresentation (L q)) (n : ℕ) : List (Fin n → Fin S.card) :=
  (List.finRange (S.card ^ n)).map fun k => finFunctionFinEquiv.symm k

theorem mem_tuples {S : FinPresentation (L q)} {n : ℕ} (x : Fin n → Fin S.card) :
    x ∈ tuples S n := by
  simp only [tuples, List.mem_map, List.mem_finRange, true_and]
  exact ⟨finFunctionFinEquiv x, Equiv.symm_apply_apply _ _⟩

variable (S : FinPresentation (L q))

/-- The rank of a bit position of a presented structure: the number of positions below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun r : Fin S.card => S.relBool (Sym.posn : (L q).Relations 1) ![r] = true ∧
    S.relBool (Sym.le : (L q).Relations 2) ![r, p] = true ∧ r ≠ p).card

/-- The multiplicity of a bag entry of a presented structure, computed. -/
def multB (e : Fin S.card) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin S.card =>
      S.relBool (Sym.posn : (L q).Relations 1) ![p] = true ∧
        S.relBool (Sym.bit : (L q).Relations 2) ![e, p] = true),
    2 ^ rankB S p

theorem multB_eq (e : Fin S.card) : multB S e = mult q e := by
  unfold multB mult binNum
  rw [show {p : Fin S.card | Posn q p ∧ Bit q e p} = ↑(Finset.univ.filter (fun p : Fin S.card =>
      S.relBool (Sym.posn : (L q).Relations 1) ![p] = true ∧
        S.relBool (Sym.bit : (L q).Relations 2) ![e, p] = true)) by
    ext p; simp [Posn, Bit], finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  unfold bitRank rankB
  rw [show {r : Fin S.card | Posn q r ∧ Le q r p ∧ r ≠ p} = ↑(Finset.univ.filter
      fun r : Fin S.card => S.relBool (Sym.posn : (L q).Relations 1) ![r] = true ∧
        S.relBool (Sym.le : (L q).Relations 2) ![r, p] = true ∧ r ≠ p) by
    ext r; simp [Posn, Le], Set.ncard_coe_finset]

/-- A fixed no-instance: its tuple has the wrong length. -/
def noInst (q : Param) : Instance :=
  ⟨[], List.replicate (q.query.ans.arity + 1) 0, []⟩

/-- The instance read from a presented structure, naming each element by its index. -/
def readInst : Instance where
  db := (edbList q).attach.flatMap fun P =>
    ((tuples S P.1.arity).filter fun x =>
        S.relBool (Sym.db P.1 (mem_edbList.mp P.2) : (L q).Relations _) x).map
      fun x => (⟨P.1, List.ofFn (Fin.val ∘ x)⟩ : Fact)
  tuple :=
    match (tuples S q.query.ans.arity).find? (fun x =>
        S.relBool (Sym.ans : (L q).Relations _) x) with
    | some x => List.ofFn (Fin.val ∘ x)
    | none => List.replicate (q.query.ans.arity + 1) 0
  bag := (edbList q).attach.flatMap fun P =>
    ((tuples S (P.1.arity + 1)).filter fun x =>
        S.relBool (Sym.bag P.1 (mem_edbList.mp P.2) : (L q).Relations _) x).map
      fun x => ((⟨P.1, List.ofFn (Fin.val ∘ Fin.tail x)⟩ : Fact), multB S (x 0))

/-- The decoder: a presented structure with a `foreign` element, or whose `ans` relation holds of
two different tuples, is decoded to a fixed no-instance; any other is read by `readInst`. -/
def decode (q : Param) (S : FinPresentation (L q)) : Option Instance :=
  if (∃ a : Fin S.card, S.relBool (Sym.foreign : (L q).Relations 1) ![a] = true) ∨
      (∃ x y : Fin q.query.ans.arity → Fin S.card,
        S.relBool (Sym.ans : (L q).Relations _) x = true ∧
          S.relBool (Sym.ans : (L q).Relations _) y = true ∧ x ≠ y) then
    some (noInst q)
  else
    some (readInst S)

private theorem not_isYes_noInst : ¬ IsYes q (noInst q) := by
  rintro ⟨-, hlen, -⟩
  simp [noInst] at hlen

private theorem reads_readInst
    (hans : ∀ x y : Fin q.query.ans.arity → Fin S.card,
      RelMap (L := L q) Sym.ans x → RelMap (L := L q) Sym.ans y → x = y) :
    Reads q (Fin S.card) Fin.val (readInst S) := by
  refine ⟨fun f => ?_, fun x => ?_, fun β k => ?_⟩
  · simp only [readInst, List.mem_flatMap, List.mem_attach, true_and, List.mem_map,
      List.mem_filter, mem_tuples, FinPresentation.relMap_iff]
    constructor
    · rintro ⟨⟨P, hP⟩, x, hx, rfl⟩
      exact ⟨P, mem_edbList.mp hP, x, hx, rfl⟩
    · rintro ⟨P, hP, x, hx, rfl⟩
      exact ⟨⟨P, mem_edbList.mpr hP⟩, x, hx, rfl⟩
  · simp only [readInst]
    split
    · next x₀ hx₀ =>
      have h₀ : RelMap (L := L q) Sym.ans x₀ := by
        rw [FinPresentation.relMap_iff]; exact List.find?_some hx₀
      constructor
      · intro hx
        rw [hans x₀ x h₀ hx]
      · intro he
        have : x₀ = x := by
          have h1 := List.ofFn_injective he
          funext i
          exact Fin.val_injective (congrFun h1 i)
        rw [← this]; exact h₀
    · next hnone =>
      have hx : ¬ RelMap (L := L q) Sym.ans x := by
        rw [FinPresentation.relMap_iff]
        have := List.find?_eq_none.mp hnone x (mem_tuples x)
        simpa using this
      refine iff_of_false hx fun he => ?_
      have := congrArg List.length he
      simp at this
  · simp only [readInst, List.mem_flatMap, List.mem_attach, true_and, List.mem_map,
      List.mem_filter, mem_tuples, FinPresentation.relMap_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨P, hP⟩, x, hx, rfl, rfl⟩
      refine ⟨P, mem_edbList.mp hP, x 0, Fin.tail x, ?_, rfl, multB_eq S _⟩
      rw [Fin.cons_self_tail]; exact hx
    · rintro ⟨P, hP, e, x, hx, rfl, rfl⟩
      refine ⟨⟨P, mem_edbList.mpr hP⟩, Fin.cons e x, hx, ?_, ?_⟩
      · simp [Fin.tail_cons]
      · rw [Fin.cons_zero, multB_eq]

theorem decode_sound (S : FinPresentation (L q)) (i : Instance) (hi : i ∈ decode q S) :
    IsYes q i ↔ (problem q) (Fin S.card) := by
  change IsYes q i ↔ Holds q (Fin S.card)
  unfold decode at hi
  split_ifs at hi with hbad
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    refine iff_of_false not_isYes_noInst ?_
    rintro ⟨hfor, ν, hν, J, hR, -⟩
    rcases hbad with ⟨a, ha⟩ | ⟨x, y, hx, hy, hxy⟩
    · exact hfor a ha
    · have h1 := (hR.2.1 x).mp hx
      have h2 := (hR.2.1 y).mp hy
      have h3 := List.ofFn_injective (h1.symm.trans h2)
      exact hxy (funext fun j => hν (congrFun h3 j))
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    push Not at hbad
    obtain ⟨hfor, hans⟩ := hbad
    have hR := reads_readInst S fun x y hx hy => hans x y hx hy
    rw [holds_iff_of_reads Fin.val_injective hR]
    exact ⟨fun h => ⟨fun a ha => hfor a ha, h⟩, And.right⟩

/-- **The decoding**: every presented structure decodes, to a concrete instance with the same
answer. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound
  total S _ _ := by
    unfold decode
    split_ifs <;> rfl

end Decoder

end Spec

open DescriptiveComplexity in
/-- Theorem 3.6 (1): for each `C ∈ {Dat, LDat}`, `WhyMultiplicity_ALL[C]` is NP-complete in data
complexity: in NP for every query, and NP-hard for some query of each class. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NP) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
