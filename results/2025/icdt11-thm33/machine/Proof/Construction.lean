import Proof.Basic
import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-!
# The reduction from PCP (Appendix D.2 of the paper)

Symbols: `goal = 0`, `k = 1`, `r = 2`, `ε = 3`, letters `false ↦ 4`, `true ↦ 5`, and the
index of the `j`-th domino is `j + 6`.
-/

set_option linter.unusedSimpArgs false

namespace Proof

open Problem Cslib.PostCorrespondence

abbrev Dom := Domino Bool

/-- Arity of each symbol. -/
def arity (f : ℕ) : ℕ := if f = 1 ∨ f = 2 then 2 else if f = 0 ∨ f = 3 then 0 else 1

/-- The signature for `n` dominoes. -/
def sigOf (n : ℕ) : Signature := (List.range (n + 6)).map arity

def letS (b : Bool) : ℕ := if b then 5 else 4

def goalP : Pat := .app 0 []
def epsP : Pat := .app 3 []

/-- The word `w` applied on top of `p` (first letter outermost). -/
def wordP (w : List Bool) (p : Pat) : Pat := w.foldr (fun b acc => .app (letS b) [acc]) p

/-- The index sequence `I` (first index outermost), ending with `ε`. -/
def idxP (I : List ℕ) : Pat := I.foldr (fun j acc => .app (j + 6) [acc]) epsP

def r1 (j : ℕ) (d : Dom) : Rule :=
  ⟨.app 1 [.var 0, .var 1], .app 1 [.app (j + 6) [.var 0], wordP d.top (.var 1)]⟩
def r2 (j : ℕ) : Rule :=
  ⟨.app 1 [.app (j + 6) [.var 0], .var 1], .app 2 [.app (j + 6) [.var 0], .var 1]⟩
def r3 (j : ℕ) (d : Dom) : Rule :=
  ⟨.app 2 [.app (j + 6) [.var 0], wordP d.bottom (.var 2)], .app 2 [.var 0, .var 2]⟩
def r4 : Rule := ⟨.app 2 [epsP, epsP], goalP⟩
def rst1 : Rule := ⟨.app 1 [.var 0, .var 1], .app 1 [epsP, epsP]⟩
def rst2 : Rule := ⟨.app 2 [.var 0, .var 1], .app 1 [epsP, epsP]⟩
def rgoal (f : ℕ) : Rule := ⟨goalP, .app f (List.replicate (arity f) goalP)⟩

def domRules (j : ℕ) (d : Dom) : List Rule := [r1 j d, r2 j, r3 j d]

def dflt : Dom := ⟨[], []⟩

/-- The `j`-th domino. -/
def dom (P : List Dom) (j : ℕ) : Dom := P.getD j dflt

def rulesOf (P : List Dom) : List Rule :=
  (List.range P.length).flatMap (fun j => domRules j (P.getD j dflt)) ++ [r4, rst1, rst2] ++
    (List.range (P.length + 6)).map rgoal

/-- The bad instance, used for the empty PCP instance: its rule is not well formed. -/
def badInst : Instance := ⟨[], [⟨.var 0, .var 1⟩]⟩

def inst (P : List Dom) : Instance :=
  if P = [] then badInst else ⟨sigOf P.length, rulesOf P⟩

/-! ## Basic facts -/

theorem mem_rulesOf {P : List Dom} {r : Rule} :
    r ∈ rulesOf P ↔ (∃ j < P.length, r = r1 j (dom P j) ∨ r = r2 j ∨ r = r3 j (dom P j)) ∨
      r = r4 ∨ r = rst1 ∨ r = rst2 ∨ ∃ f < P.length + 6, r = rgoal f := by
  simp only [rulesOf, List.mem_append, List.mem_flatMap, List.mem_range, domRules,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, dom]
  constructor
  · rintro ((⟨j, hj, h⟩ | h) | ⟨f, hf, rfl⟩)
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr (by tauto)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩)))
  · rintro (⟨j, hj, h⟩ | h | h | h | ⟨f, hf, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, hj, h⟩)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr ⟨f, hf, rfl⟩

theorem dom_mem {P : List Dom} {j : ℕ} (hj : j < P.length) : dom P j ∈ P := by
  simp only [dom, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

@[simp] theorem sigOf_length (n : ℕ) : (sigOf n).length = n + 6 := by simp [sigOf]

theorem sigOf_getElem {n f : ℕ} (h : f < (sigOf n).length) : (sigOf n)[f] = arity f := by
  simp [sigOf]

@[simp] theorem wordP_nil (p : Pat) : wordP [] p = p := rfl
@[simp] theorem wordP_cons (b : Bool) (w : List Bool) (p : Pat) :
    wordP (b :: w) p = .app (letS b) [wordP w p] := rfl
theorem wordP_append (u v : List Bool) (p : Pat) : wordP (u ++ v) p = wordP u (wordP v p) := by
  simp [wordP, List.foldr_append]

@[simp] theorem idxP_nil : idxP [] = epsP := rfl
@[simp] theorem idxP_cons (j : ℕ) (I : List ℕ) : idxP (j :: I) = .app (j + 6) [idxP I] := rfl

@[simp] theorem subst_wordP (s : ℕ → Pat) (w : List Bool) (p : Pat) :
    (wordP w p).subst s = wordP w (p.subst s) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

@[simp] theorem subst_epsP (s : ℕ → Pat) : epsP.subst s = epsP := by simp [epsP]
@[simp] theorem subst_goalP (s : ℕ → Pat) : goalP.subst s = goalP := by simp [goalP]

@[simp] theorem nodes_wordP (w : List Bool) (p : Pat) :
    (wordP w p).nodes = w.length + p.nodes := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih]; omega

@[simp] theorem nodes_epsP : epsP.nodes = 1 := by simp [epsP]

@[simp] theorem nodes_idxP (I : List ℕ) : (idxP I).nodes = I.length + 1 := by
  induction I with
  | nil => simp
  | cons j I ih => simp [ih]

theorem letS_ne_three (b : Bool) : letS b ≠ 3 := by cases b <;> simp [letS]

theorem letS_inj {b c : Bool} (h : letS b = letS c) : b = c := by
  cases b <;> cases c <;> simp_all [letS]

/-! ## Decoding -/

theorem idxP_eq_app {I : List ℕ} {j : ℕ} {x : Pat} (h : idxP I = .app (j + 6) [x]) :
    ∃ I', I = j :: I' ∧ x = idxP I' := by
  cases I with
  | nil => simp [epsP] at h
  | cons j' I =>
    simp only [idxP_cons, Pat.app.injEq, List.cons.injEq, and_true] at h
    exact ⟨I, by rw [show j' = j by omega], h.2.symm⟩

theorem idxP_eq_eps {I : List ℕ} (h : idxP I = epsP) : I = [] := by
  cases I with
  | nil => rfl
  | cons j I => simp [epsP] at h

theorem wordP_eps_eq_wordP {w : List Bool} {β : List Bool} {z : Pat}
    (h : wordP w epsP = wordP β z) : ∃ w', w = β ++ w' ∧ z = wordP w' epsP := by
  induction β generalizing w with
  | nil => exact ⟨w, rfl, h.symm⟩
  | cons b β ih =>
    cases w with
    | nil =>
      simp only [wordP_nil, wordP_cons, epsP, Pat.app.injEq] at h
      exact absurd h.1.symm (letS_ne_three b)
    | cons c w =>
      simp only [wordP_cons, Pat.app.injEq, List.cons.injEq, and_true] at h
      obtain ⟨w', rfl, rfl⟩ := ih h.2
      exact ⟨w', by simp [letS_inj h.1], rfl⟩

theorem wordP_eq_eps {w : List Bool} (h : wordP w epsP = epsP) : w = [] := by
  cases w with
  | nil => rfl
  | cons b w =>
    simp only [wordP_cons, epsP, Pat.app.injEq] at h
    exact absurd h.1 (letS_ne_three b)

/-! ## Well-formedness -/

section WF

variable {n : ℕ}

theorem wf_wordP {w : List Bool} {p : Pat} (hp : p.WF (sigOf n)) : (wordP w p).WF (sigOf n) := by
  induction w with
  | nil => exact hp
  | cons b w ih =>
    have hb : letS b < (sigOf n).length := by cases b <;> simp [letS]
    refine .app _ _ hb ?_ ?_
    · rw [sigOf_getElem]; cases b <;> simp [letS, arity]
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ih

theorem wf_app1 {f : ℕ} {p : Pat} (hf : f < n + 6) (ha : arity f = 1) (hp : p.WF (sigOf n)) :
    (Pat.app f [p]).WF (sigOf n) :=
  .app _ _ (by simpa using hf) (by rw [sigOf_getElem]; simp [ha]) (by simpa using hp)

theorem wf_app2 {f : ℕ} {p q : Pat} (hf : f = 1 ∨ f = 2) (hp : p.WF (sigOf n))
    (hq : q.WF (sigOf n)) : (Pat.app f [p, q]).WF (sigOf n) :=
  .app _ _ (by simp only [sigOf_length]; omega) (by rw [sigOf_getElem]; simp [arity, hf])
    (by simp; exact ⟨hp, hq⟩)

theorem wf_epsP : epsP.WF (sigOf n) :=
  .app _ _ (by simp) (by rw [sigOf_getElem]; simp [arity]) (by simp)

theorem wf_goalP : goalP.WF (sigOf n) :=
  .app _ _ (by simp) (by rw [sigOf_getElem]; simp [arity]) (by simp)

theorem not_occurs_epsP (x : ℕ) : ¬ epsP.Occurs x := by
  simp [epsP, Pat.occurs_app_iff]

theorem not_occurs_goalP (x : ℕ) : ¬ goalP.Occurs x := by
  simp [goalP, Pat.occurs_app_iff]

theorem occurs_wordP {x : ℕ} {w : List Bool} {p : Pat} : (wordP w p).Occurs x ↔ p.Occurs x := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [Pat.occurs_app_iff, ih]

theorem arity_idx (j : ℕ) : arity (j + 6) = 1 := by simp [arity]

theorem rulesOf_wf (P : List Dom) : ∀ r ∈ rulesOf P, r.WF (sigOf P.length) := by
  intro r hr
  have hv : ∀ x, (Pat.var x).WF (sigOf P.length) := fun x => .var x
  rcases mem_rulesOf.mp hr with ⟨j, hj, rfl | rfl | rfl⟩ | rfl | rfl | rfl | ⟨f, hf, rfl⟩
  · refine ⟨wf_app2 (by simp) (hv _) (hv _),
      wf_app2 (by simp) (wf_app1 (by omega) (arity_idx j) (hv _)) (wf_wordP (hv _)), ?_⟩
    intro x hx
    simp only [r1, r2, r3, r4, rst1, rst2, rgoal] at hx ⊢
    simp only [Pat.occurs_app_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, occurs_wordP, Pat.occurs_var_iff] at hx ⊢
    omega
  · refine ⟨wf_app2 (by simp) (wf_app1 (by omega) (arity_idx j) (hv _)) (hv _),
      wf_app2 (by simp) (wf_app1 (by omega) (arity_idx j) (hv _)) (hv _), ?_⟩
    intro x hx
    simp only [r1, r2, r3, r4, rst1, rst2, rgoal] at hx ⊢
    simpa [Pat.occurs_app_iff] using hx
  · refine ⟨wf_app2 (by simp) (wf_app1 (by omega) (arity_idx j) (hv _)) (wf_wordP (hv _)),
      wf_app2 (by simp) (hv _) (hv _), ?_⟩
    intro x hx
    simp only [r1, r2, r3, r4, rst1, rst2, rgoal] at hx ⊢
    simp only [Pat.occurs_app_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, occurs_wordP, Pat.occurs_var_iff] at hx ⊢
    omega
  · refine ⟨wf_app2 (by simp) wf_epsP wf_epsP, wf_goalP, ?_⟩
    intro x hx
    simp only [r1, r2, r3, r4, rst1, rst2, rgoal] at hx ⊢
    exact absurd hx (not_occurs_goalP x)
  · refine ⟨wf_app2 (by simp) (hv _) (hv _), wf_app2 (by simp) wf_epsP wf_epsP, ?_⟩
    intro x hx
    simp only [r1, r2, r3, r4, rst1, rst2, rgoal] at hx ⊢
    simp [Pat.occurs_app_iff, not_occurs_epsP] at hx
  · refine ⟨wf_app2 (by simp) (hv _) (hv _), wf_app2 (by simp) wf_epsP wf_epsP, ?_⟩
    intro x hx
    simp only [r1, r2, r3, r4, rst1, rst2, rgoal] at hx ⊢
    simp [Pat.occurs_app_iff, not_occurs_epsP] at hx
  · refine ⟨wf_goalP, .app _ _ (by simpa using hf) (by rw [sigOf_getElem]; simp) ?_, ?_⟩
    · intro p hp
      rw [List.eq_of_mem_replicate hp]
      exact wf_goalP
    · intro x hx
      simp only [rgoal, Pat.occurs_app_iff] at hx
      obtain ⟨p, hp, hx⟩ := hx
      rw [List.eq_of_mem_replicate hp] at hx
      exact absurd hx (not_occurs_goalP x)

end WF

/-! ## Terms without `goal`, `k` and `r` -/

/-- A ground term over `sigOf n` that uses none of the symbols `goal`, `k`, `r`. -/
inductive Free (n : ℕ) : Pat → Prop
  | app (f : ℕ) (ts : List Pat) (h3 : 3 ≤ f) (hf : f < n + 6) (hlen : ts.length = arity f)
      (hts : ∀ t ∈ ts, Free n t) : Free n (.app f ts)

theorem Free.groundWF {n : ℕ} {t : Pat} (h : Free n t) : t.GroundWF (sigOf n) := by
  induction h with
  | app f ts h3 hf hlen hts ih =>
    exact .app f ts (by simpa using hf) (by rw [sigOf_getElem]; exact hlen) ih

theorem Free.root {n : ℕ} {f : ℕ} {ts : List Pat} (h : Free n (.app f ts)) : 3 ≤ f := by
  cases h with
  | app _ _ h3 _ _ _ => exact h3

theorem Free.args {n : ℕ} {f : ℕ} {ts : List Pat} (h : Free n (.app f ts)) :
    ∀ t ∈ ts, Free n t := by
  cases h with
  | app _ _ _ _ _ hts => exact hts

theorem free_epsP {n : ℕ} : Free n epsP := .app _ _ le_rfl (by omega) (by simp [arity]) (by simp)

theorem free_wordP {n : ℕ} {w : List Bool} {p : Pat} (hp : Free n p) : Free n (wordP w p) := by
  induction w with
  | nil => exact hp
  | cons b w ih =>
    refine .app _ _ (by cases b <;> simp [letS]) (by cases b <;> simp [letS])
      (by cases b <;> simp [letS, arity]) ?_
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ih

theorem free_idxP {n : ℕ} {I : List ℕ} (hI : ∀ j ∈ I, j < n) : Free n (idxP I) := by
  induction I with
  | nil => exact free_epsP
  | cons j I ih =>
    refine .app _ _ (by omega) (by simp at hI; omega) (by simp [arity_idx]) ?_
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ih (fun j' hj' => hI j' (List.mem_cons_of_mem _ hj'))

theorem groundWF_goalP {n : ℕ} : goalP.GroundWF (sigOf n) :=
  .app _ _ (by simp) (by rw [sigOf_getElem]; simp [arity]) (by simp)

/-- A substitution with three given values. -/
def sub3 (a b c : Pat) : ℕ → Pat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => epsP

@[simp] theorem sub3_zero (a b c : Pat) : sub3 a b c 0 = a := rfl
@[simp] theorem sub3_one (a b c : Pat) : sub3 a b c 1 = b := rfl
@[simp] theorem sub3_two (a b c : Pat) : sub3 a b c 2 = c := rfl

theorem sub3_ground {sig : Signature} {a b c : Pat} (ha : a.GroundWF sig) (hb : b.GroundWF sig)
    (hc : c.GroundWF sig) (he : epsP.GroundWF sig) : ∀ x, (sub3 a b c x).GroundWF sig
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | _ + 3 => he

/-- The concatenated tops and bottoms of an index sequence. -/
def tp (P : List Dom) (J : List ℕ) : List Bool := tops (J.map (dom P))
def bt (P : List Dom) (J : List ℕ) : List Bool := bottoms (J.map (dom P))

@[simp] theorem tp_nil (P : List Dom) : tp P [] = [] := rfl
@[simp] theorem bt_nil (P : List Dom) : bt P [] = [] := rfl
@[simp] theorem tp_cons (P : List Dom) (j : ℕ) (J : List ℕ) :
    tp P (j :: J) = (dom P j).top ++ tp P J := by simp [tp]
@[simp] theorem bt_cons (P : List Dom) (j : ℕ) (J : List ℕ) :
    bt P (j :: J) = (dom P j).bottom ++ bt P J := by simp [bt]
theorem bt_append (P : List Dom) (J J' : List ℕ) : bt P (J ++ J') = bt P J ++ bt P J' := by
  simp [bt]

/-- The configuration `k(I, α_I)`. -/
def kTerm (P : List Dom) (J : List ℕ) : Pat := .app 1 [idxP J, wordP (tp P J) epsP]

theorem solvable_iff (P : List Dom) :
    Solvable P ↔ ∃ I : List ℕ, I ≠ [] ∧ (∀ j ∈ I, j < P.length) ∧ tp P I = bt P I := by
  rw [solvable_iff_exists_indices]
  constructor
  · rintro ⟨is, hne, heq⟩
    have hmap : (is.map Fin.val).map (dom P) = is.map P.get := by
      rw [List.map_map]
      congr 1
      funext i
      simp [dom, List.getD_eq_getElem _ _ i.isLt]
    refine ⟨is.map Fin.val, by simpa using hne, by simp, ?_⟩
    simp only [tp, bt, hmap, heq]
  · rintro ⟨I, hne, hI, heq⟩
    refine ⟨I.attach.map fun j => ⟨j.1, hI j.1 j.2⟩, by simpa using hne, ?_⟩
    have hmap : (I.attach.map fun j => (⟨j.1, hI j.1 j.2⟩ : Fin P.length)).map P.get =
        I.map (dom P) := by
      rw [List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val I, List.map_map]
      congr 1
      funext j
      simp [dom, List.getElem?_eq_getElem (hI j.1 j.2)]
    rw [hmap]
    exact heq

end Proof
