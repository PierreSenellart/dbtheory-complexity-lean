import Proof.Mem.Rank
import Proof.Mem.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Deciding `⇝⁺` in polynomial time by breadth-first search
-/

open Turing.MultiTapeTM Problem

namespace Mem

/-- The symbols called by the rules with head `A`. -/
def succs (P : Program) (A : ℕ) : List ℕ :=
  P.rules.flatMap fun r => if r.headRel = A then relSyms r.body else []

/-- Successors, carrying the program. -/
def succP (q : Program × ℕ) : List (Program × ℕ) := (succs q.1 q.2).map fun C => (q.1, C)

/-- The pairs found by breadth-first search from `C`. -/
def reachSet (q : Program × ℕ) : List (Program × ℕ) :=
  Cslib.Reachability.search succP ((syms q.1).length + 1) q

/-- Decide `A ⇝⁺ B`. -/
def tReach (P : Program) (A B : ℕ) : Bool :=
  (succs P A).any fun C => decide ((P, B) ∈ reachSet (P, C))

variable {P : Program}

theorem mem_succs {A C : ℕ} : C ∈ succs P A ↔ P.Calls A C := by
  simp only [succs, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    split_ifs at h with hA
    · obtain ⟨ys, hys⟩ := mem_relSyms.1 h
      exact ⟨r, hr, hA, ys, hys⟩
    · simp at h
  · rintro ⟨r, hr, hA, ys, hys⟩
    exact ⟨r, hr, by rw [if_pos hA]; exact mem_relSyms.2 ⟨ys, hys⟩⟩

theorem reach_succP {C : ℕ} {q : Program × ℕ}
    (h : Relation.ReflTransGen (fun b c => c ∈ succP b) (P, C) q) :
    q.1 = P ∧ Relation.ReflTransGen P.Calls C q.2 := by
  induction h with
  | refl => exact ⟨rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hstep
    rw [ih.1] at hC'
    exact ⟨ih.1, ih.2.tail (mem_succs.1 hC')⟩

theorem succP_reach {C B : ℕ} (h : Relation.ReflTransGen P.Calls C B) :
    Relation.ReflTransGen (fun b c => c ∈ succP b) (P, C) (P, B) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (List.mem_map.2 ⟨_, mem_succs.2 hstep, rfl⟩)

theorem reach_mem {C : ℕ} {q : Program × ℕ}
    (h : Relation.ReflTransGen (fun b c => c ∈ succP b) (P, C) q) :
    q ∈ (C :: syms P).map fun S => (P, S) := by
  obtain ⟨h1, h2⟩ := reach_succP h
  obtain ⟨Q, S⟩ := q
  dsimp only at h1 h2
  subst h1
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h'
  · exact List.mem_map.2 ⟨S, List.mem_cons_self .., rfl⟩
  · obtain ⟨D, -, hD⟩ := Relation.TransGen.tail'_iff.1 h'
    exact List.mem_map.2 ⟨S, List.mem_cons_of_mem _ (calls_mem_syms hD), rfl⟩

theorem nodup_reach_length {C : ℕ} (l : List (Program × ℕ)) (hl : l.Nodup)
    (h : ∀ b ∈ l, Relation.ReflTransGen (fun b c => c ∈ succP b) (P, C) b) :
    l.length ≤ (syms P).length + 1 := by
  have := (hl.subperm fun b hb => reach_mem (h b hb)).length_le
  simpa using this

theorem mem_reachSet {C B : ℕ} : (P, B) ∈ reachSet (P, C) ↔ Relation.ReflTransGen P.Calls C B := by
  unfold reachSet
  rw [Cslib.Reachability.mem_search_iff (bound := (syms P).length + 1)
    (fun l hl h => nodup_reach_length l hl h) le_rfl]
  exact ⟨fun h => (reach_succP h).2, succP_reach⟩

theorem tReach_iff {A B : ℕ} : tReach P A B = true ↔ Relation.TransGen P.Calls A B := by
  unfold tReach
  rw [List.any_eq_true, Relation.TransGen.head'_iff]
  simp only [decide_eq_true_eq, mem_reachSet, mem_succs]

end Mem

namespace Mem

open ComputableInPolyTime

abbrev encPS : Program × ℕ ↪ List Bool := encPair Spec.encProgram encNat

/-! ### Sizes -/

theorem relSyms_le {body : List Atom} : (relSyms body).length ≤ body.length := by
  induction body with
  | nil => simp [relSyms]
  | cons a body ih =>
    cases a with
    | eq x α =>
      have h : relSyms (.eq x α :: body) = relSyms body := rfl
      rw [h, List.length_cons]; omega
    | rel R ys =>
      have h : relSyms (.rel R ys :: body) = R :: relSyms body := rfl
      rw [h, List.length_cons, List.length_cons]; omega

theorem rule_size_le (r : Rule) : 1 + r.body.length ≤ (Spec.encRule r).length := by
  have := length_le_encList Spec.encAtom r.body
  rw [Spec.encRule_apply]; simp only [length_encPair]; omega

theorem rules_le_program : (encList Spec.encRule P.rules).length ≤ (Spec.encProgram P).length := by
  rw [Spec.encProgram_apply]; simp only [length_encPair]; omega

theorem syms_length_le : (syms P).length ≤ (Spec.encProgram P).length := by
  refine le_trans ?_ (rules_le_program)
  rw [length_encList]
  unfold syms
  induction P.rules with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons]
    have := relSyms_le (body := r.body)
    have := rule_size_le r
    omega

theorem sym_le {S : ℕ} (hS : S ∈ syms P) : (encNat S).length ≤ (Spec.encProgram P).length := by
  obtain ⟨r, hr, hS⟩ := List.mem_flatMap.1 hS
  have h1 := (len_le_of_mem Spec.encRule hr).trans rules_le_program
  rw [Spec.encRule_apply] at h1
  simp only [length_encPair] at h1
  rcases List.mem_cons.1 hS with rfl | hS
  · omega
  · obtain ⟨ys, hys⟩ := mem_relSyms.1 hS
    have h2 := len_le_of_mem Spec.encAtom hys
    rw [Spec.encAtom_apply] at h2
    simp only [Spec.atomBits, List.length_cons, length_encPair] at h2
    omega

/-! ### Certificates -/

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem relSyms_eq (body : List Atom) :
    relSyms body = body.flatMap fun a => (atomView a).elim (fun _ => []) (fun p => [p.1]) := by
  unfold relSyms; congr 1; funext a; cases a <;> rfl

@[fun_prop]
theorem polyTime_relSyms {body : γ → List Atom}
    (hb : ComputableInPolyTime body encIn (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => relSyms (body x)) encIn (encList encNat) := by
  simp only [relSyms_eq]
  exact flatMapWithInput hb (polyTime_sumElim (polyTime_atomView (snd _ _)) (const [])
    (cons' ((fst _ _).comp (snd _ _)) (const [])))

@[fun_prop]
theorem polyTime_syms {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => syms (P x)) encIn (encList encNat) := by
  unfold syms
  exact flatMapWithInput (polyTime_rules hP) (cons' (polyTime_headRel (snd _ _))
    (polyTime_relSyms (polyTime_body (snd _ _))))

@[fun_prop]
theorem polyTime_succs {P : γ → Program} {A : γ → ℕ}
    (hP : ComputableInPolyTime P encIn Spec.encProgram) (hA : ComputableInPolyTime A encIn encNat) :
    ComputableInPolyTime (fun x => succs (P x) (A x)) encIn (encList encNat) := by
  unfold succs
  exact flatMapWithInput (polyTime_rules hP) (ite_decide
    (decide_eq' (polyTime_headRel (snd _ _)) (hA.comp (fst _ _)))
    (polyTime_relSyms (polyTime_body (snd _ _))) (const []))

theorem polyTime_succP : ComputableInPolyTime succP encPS (encList encPS) := by
  unfold succP
  exact mapWithInput (polyTime_succs (fst _ _) (snd _ _)) (((fst _ _).comp (fst _ _)).prod (snd _ _))

theorem polyTime_reachSet' : ComputableInPolyTime reachSet encPS (encList encPS) := by
  unfold reachSet Cslib.Reachability.search
  refine iterate (unary_succ.comp ((length_list _).comp (polyTime_syms (fst _ _))))
    (cons' id' (const [])) (expand polyTime_succP)
    (bound := fun q => ((encPS q).length + 1) * (4 * (encPS q).length + 1)) (by growth_poly) ?_
  intro q i _
  obtain ⟨Q, C⟩ := q
  have hsrch := Cslib.Reachability.nodup_search (succ := succP) i (Q, C)
  have hreach := fun b hb => Cslib.Reachability.reflTransGen_of_mem_search
    (succ := succP) (rounds := i) (start := (Q, C)) (a := b) hb
  change (encList encPS (Cslib.Reachability.search succP i (Q, C))).length ≤ _
  have hlen := nodup_reach_length _ hsrch hreach
  have hL : (encPS (Q, C)).length = 2 * (Spec.encProgram Q).length + 1 + (encNat C).length := by
    simp [length_encPair]
  have hsy := syms_length_le (P := Q)
  have helem : ∀ b ∈ Cslib.Reachability.search succP i (Q, C),
      (encPS b).length ≤ 2 * (encPS (Q, C)).length := by
    intro b hb
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 (reach_mem (hreach b hb))
    simp only [length_encPair]
    rcases List.mem_cons.1 hS with rfl | hS
    · omega
    · have := sym_le hS; omega
  refine (encList_le_of_forall _ helem).trans ?_
  have : (Cslib.Reachability.search succP i (Q, C)).length ≤ (encPS (Q, C)).length + 1 := by
    omega
  calc _ ≤ ((encPS (Q, C)).length + 1) * (2 * (2 * (encPS (Q, C)).length) + 1) :=
        Nat.mul_le_mul_right _ this
    _ = _ := by ring

@[fun_prop]
theorem polyTime_tReach {P : γ → Program} {A B : γ → ℕ}
    (hP : ComputableInPolyTime P encIn Spec.encProgram) (hA : ComputableInPolyTime A encIn encNat)
    (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => tReach (P x) (A x) (B x)) encIn encBool := by
  unfold tReach
  exact anyWithInput (polyTime_succs hP hA) (decide_mem
    (polyTime_reachSet'.comp ((hP.comp (fst _ _)).prod (snd _ _)))
    ((hP.comp (fst _ _)).prod (hB.comp (fst _ _))))

end Mem
