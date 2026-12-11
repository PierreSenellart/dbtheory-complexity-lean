import Proof.Query
import Proof.TokIface
import Proof.Logspace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure

/-!
# Evaluation of a fixed PGQext query is in NL
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Turing.MultiTapeTM

namespace PGQ

/-- A definition exact everywhere under a definable hypothesis that implies the class of another
definition. -/
theorem Def.combine {L : FirstOrder.Language.{0, 0}} {ι : Type} {M : ι → Ordered.Structure L}
    {C : ι → Prop} {α : Type} {A B : ∀ i, (α → Fin (M i).size) → Prop}
    (hA : Def M (fun _ => True) A) (hB : Def M C B) (hAC : ∀ i v, A i v → C i) :
    Def M (fun _ => True) (fun i v => A i v ∧ B i v) := by
  obtain ⟨φ, hφ⟩ := hA
  obtain ⟨ψ, hψ⟩ := hB
  refine ⟨.conj φ ψ, fun i _ v => ?_⟩
  simp only [Operator.Formula.Realize]
  rw [hφ i trivial v]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hψ i (hAC i v h1) v).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hψ i (hAC i v h1) v).mpr h2⟩

variable {S : List ℕ} {n : ℕ}

/-- The sentence for the answer of a query, on the good instances. -/
theorem def_answer (hS : ∀ a ∈ S, 1 ≤ a) {Q : Problem.Query} (hQ : Q.HasArity S n) :
    Def (tokStruct S n) (Good S n) (fun i (_ : Empty → Fin (tokStruct S n i).size) =>
      i.tuple ∈ Problem.Rsel i.db Q) := by
  let I := tokIface S n hS
  obtain ⟨hR, -⟩ := I.defQuery Q n hQ
  have h := ((hR.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).and
    ((Def.cand (S := S) (n := n)).relabel (Sum.inr : Fin n → Empty ⊕ Fin n))).exFin
  refine h.congr fun i hi _ => ?_
  simp only [Function.comp_def, Sum.elim_inr]
  change (∃ x : Fin n → Fin (tokStruct S n i).size, ((∀ j, numP S n i (x j)) ∧
      I.tv i x ∈ Problem.Rsel i.db Q) ∧ (∀ j, numP S n i (x j)) ∧
        ∀ j : Fin n, i.tuple[j.1]? = some (valP S n i (x j))) ↔ _
  constructor
  · rintro ⟨x, ⟨hx, hm⟩, -, hc⟩
    have : I.tv i x = i.tuple := by
      apply List.ext_getElem (by rw [I.length_tv, hi.2])
      intro j h1 h2
      have := hc ⟨j, by rwa [I.length_tv] at h1⟩
      rw [List.getElem?_eq_getElem h2, Option.some.injEq] at this
      rw [I.getElem_tv i x j (by rwa [I.length_tv] at h1), this]
      rfl
    rwa [← this]
  · intro hm
    obtain ⟨hl, had⟩ := Problem.Rsel_arity hi.1 hQ _ hm
    obtain ⟨x, hx, hxt⟩ := I.exists_rep' hi hl had
    refine ⟨x, ⟨hx, by rw [hxt]; exact hm⟩, hx, fun j => ?_⟩
    rw [← hxt]
    simp [Iface.tv]
    rfl

/-- **Evaluation of a fixed PGQext query is in `NL`.** -/
theorem mem_NL (q : Problem.Param) : {i | Problem.IsYes q i} ∈ Cslib.Complexity.NL Spec.enc := by
  obtain ⟨⟨S, Q⟩, hS, n, hQ⟩ := q
  have hfin := Def.combine ((Def.okdb (S := S) (n := n)).and (Def.okc (S := S) (n := n)))
    (def_answer hS hQ) (fun i v h => h)
  obtain ⟨φ, hφ⟩ := hfin
  let K : Query (tokLang (bound S n)) :=
    {M | φ.Realize (M := M) TC.interpretation Operator.RelEnv.empty Empty.elim}
  have hK : K.encodedLanguage (voc (bound S n)) ∈ Cslib.Complexity.NL encStructure :=
    TCModelChecker.encodedLanguage_mem_NL (voc (bound S n)) (K := K) fun M => Iff.rfl
  refine Cslib.Complexity.LogSpaceReducible.mem_NL ⟨g S n, logspace_g, fun i => ?_⟩ hK
  have e : ∀ hn, decoded (voc (bound S n)) (g S n i) hn = tokStruct S n i := fun _ => rfl
  simp only [Set.mem_setOf_eq, Query.encodedLanguage, e, K]
  have hr := hφ i trivial Empty.elim
  simp only at hr
  constructor
  · rintro ⟨hc, R, hR, ht⟩
    have hl := (Problem.Query.denotes_arity hc hQ hR _ ht).1
    exact ⟨wellFormed_g S n i, two_le_length_W S n i, hr.mpr ⟨⟨hc, hl⟩, R, hR, ht⟩⟩
  · rintro ⟨-, hn, h⟩
    obtain ⟨⟨hc, -⟩, R, hR, ht⟩ := hr.mp h
    exact ⟨hc, R, hR, ht⟩

end PGQ
