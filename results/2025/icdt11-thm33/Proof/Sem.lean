import Proof.Basic

/-!
# The term rewriting system of the reduction, and its semantics

Following the proof of Theorem 33 (Appendix D.2), for a PCP instance with dominoes `ds`
(with top words `α d` and bottom words `β d`, written with unary symbols) the TRS is

* `k(x, y) → k(d(x), α_d(y))` and `k(x, y) → r(d(x), α_d(y))` for every domino `d`
  (the second rule makes the sequence of dominoes nonempty, merged with the rule
  `k(d(x), y) → r(d(x), y)` of the paper);
* `r(d(x), β_d(y)) → r(x, y)` for every domino `d`;
* `r(ε, ε) → goal`;
* `goal → ε`, `goal → k(goal, goal)`, `goal → r(goal, goal)`, `goal → u(goal)` for every
  unary symbol `u`;
* `k(x, y) → k(ε, ε)` and `r(x, y) → k(ε, ε)`.

It terminates on every E-graph iff the PCP instance has a match.
-/

namespace Sem

open Problem

/-- The term `a₁(a₂(⋯ aₙ(b)))`. -/
def wordT (w : List ℕ) (b : Pat) : Pat := w.foldr (fun a t => .app a [t]) b

@[simp] theorem wordT_nil (b : Pat) : wordT [] b = b := rfl

@[simp] theorem wordT_cons (a : ℕ) (w : List ℕ) (b : Pat) :
    wordT (a :: w) b = .app a [wordT w b] := rfl

theorem wordT_append (w w' : List ℕ) (b : Pat) : wordT (w ++ w') b = wordT w (wordT w' b) := by
  simp [wordT, List.foldr_append]

@[simp] theorem subst_wordT (s : ℕ → Pat) (w : List ℕ) (b : Pat) :
    (wordT w b).subst s = wordT w (b.subst s) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem wordT_eq_wordT {e : ℕ} :
    ∀ {l p : List ℕ} {t : Pat}, wordT l (.app e []) = wordT p t →
      ∃ z, l = p ++ z ∧ t = wordT z (.app e [])
  | l, [], t, h => ⟨l, rfl, h.symm⟩
  | [], a :: p, t, h => by simp at h
  | b :: l, a :: p, t, h => by
    simp only [wordT_cons, Pat.app.injEq, List.cons.injEq, and_true] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨z, rfl, rfl⟩ := wordT_eq_wordT h
    exact ⟨z, rfl, rfl⟩

theorem wordT_inj {e : ℕ} {l p : List ℕ} (h : wordT l (.app e []) = wordT p (.app e [])) :
    l = p := by
  obtain ⟨z, rfl, hz⟩ := wordT_eq_wordT h
  cases z with
  | nil => exact (List.append_nil p)
  | cons a z => simp at hz

/-! ### The data of the reduction -/

/-- The parameters of the TRS: a signature, the indices of the symbols `ε`, `goal`, `k`, `r`,
the unary symbols `IsU`, and the dominoes with their symbols and words. -/
structure Params (ι : Type) where
  sig : List ℕ
  e : ℕ
  g : ℕ
  k : ℕ
  r : ℕ
  IsU : ℕ → Prop
  ds : List ι
  us : ι → ℕ
  α : ι → List ℕ
  β : ι → List ℕ

variable {ι : Type} (Q : Params ι)

/-- The conditions on the parameters. -/
structure Params.Good : Prop where
  e_lt : Q.e < Q.sig.length
  g_lt : Q.g < Q.sig.length
  k_lt : Q.k < Q.sig.length
  r_lt : Q.r < Q.sig.length
  u_lt : ∀ f, Q.IsU f → f < Q.sig.length
  ar_e : Q.sig[Q.e]? = some 0
  ar_g : Q.sig[Q.g]? = some 0
  ar_k : Q.sig[Q.k]? = some 2
  ar_r : Q.sig[Q.r]? = some 2
  ar_u : ∀ f, Q.IsU f → Q.sig[f]? = some 1
  cover : ∀ f < Q.sig.length, f = Q.e ∨ f = Q.g ∨ f = Q.k ∨ f = Q.r ∨ Q.IsU f
  e_g : Q.e ≠ Q.g
  e_k : Q.e ≠ Q.k
  e_r : Q.e ≠ Q.r
  g_k : Q.g ≠ Q.k
  g_r : Q.g ≠ Q.r
  k_r : Q.k ≠ Q.r
  u_e : ∀ f, Q.IsU f → f ≠ Q.e
  u_g : ∀ f, Q.IsU f → f ≠ Q.g
  u_k : ∀ f, Q.IsU f → f ≠ Q.k
  u_r : ∀ f, Q.IsU f → f ≠ Q.r
  ds_ne : Q.ds ≠ []
  ds_u : ∀ d ∈ Q.ds, Q.IsU (Q.us d)
  α_u : ∀ d ∈ Q.ds, ∀ a ∈ Q.α d, Q.IsU a
  β_u : ∀ d ∈ Q.ds, ∀ a ∈ Q.β d, Q.IsU a
  us_inj : ∀ d ∈ Q.ds, ∀ d' ∈ Q.ds, Q.us d = Q.us d' → d = d'

/-- `ε`. -/
def Params.E : Pat := .app Q.e []
/-- `goal`. -/
def Params.G : Pat := .app Q.g []
/-- The variable `x`. -/
def X : Pat := .var 0
/-- The variable `y`. -/
def Y : Pat := .var 1

/-- The rule `k(x, y) → k(d(x), α_d(y))` (`h = k`) or `k(x, y) → r(d(x), α_d(y))`
(`h = r`). -/
def Params.ruleW (h : ℕ) (d : ι) : Rule :=
  ⟨.app Q.k [X, Y], .app h [.app (Q.us d) [X], wordT (Q.α d) Y]⟩

/-- The rule `r(d(x), β_d(y)) → r(x, y)`. -/
def Params.ruleB (d : ι) : Rule :=
  ⟨.app Q.r [.app (Q.us d) [X], wordT (Q.β d) Y], .app Q.r [X, Y]⟩

/-- The rules of the TRS. -/
def Params.RuleSet (ρ : Rule) : Prop :=
  ρ = ⟨.app Q.k [X, Y], .app Q.k [Q.E, Q.E]⟩ ∨
  ρ = ⟨.app Q.r [X, Y], .app Q.k [Q.E, Q.E]⟩ ∨
  ρ = ⟨.app Q.r [Q.E, Q.E], Q.G⟩ ∨
  ρ = ⟨Q.G, Q.E⟩ ∨
  ρ = ⟨Q.G, .app Q.k [Q.G, Q.G]⟩ ∨
  ρ = ⟨Q.G, .app Q.r [Q.G, Q.G]⟩ ∨
  (∃ f, Q.IsU f ∧ ρ = ⟨Q.G, .app f [Q.G]⟩) ∨
  ∃ d ∈ Q.ds, ρ = Q.ruleW Q.k d ∨ ρ = Q.ruleW Q.r d ∨ ρ = Q.ruleB d

/-- The PCP instance has a match. -/
def Params.HasMatch : Prop :=
  ∃ t : List ι, t ≠ [] ∧ (∀ d ∈ t, d ∈ Q.ds) ∧ (t.map Q.α).flatten = (t.map Q.β).flatten

variable {Q}

/-! ### Well-formedness of the rules -/

theorem wf_app0 {f : ℕ} (hf : f < Q.sig.length) (ha : Q.sig[f]? = some 0) :
    (Pat.app f []).GroundWF Q.sig :=
  .app f [] hf (by rw [List.getElem?_eq_getElem hf] at ha; simp at ha; simp [ha]) (by simp)

theorem wf_app1 {f : ℕ} (hf : f < Q.sig.length) (ha : Q.sig[f]? = some 1) {p : Pat}
    (hp : p.WF Q.sig) : (Pat.app f [p]).WF Q.sig :=
  .app f [p] hf (by rw [List.getElem?_eq_getElem hf] at ha; simp at ha; simp [ha])
    (by simpa using hp)

theorem wf_app2 {f : ℕ} (hf : f < Q.sig.length) (ha : Q.sig[f]? = some 2) {p p' : Pat}
    (hp : p.WF Q.sig) (hp' : p'.WF Q.sig) : (Pat.app f [p, p']).WF Q.sig :=
  .app f [p, p'] hf (by rw [List.getElem?_eq_getElem hf] at ha; simp at ha; simp [ha])
    (by simp [hp, hp'])

theorem gwf_app1 {f : ℕ} (hf : f < Q.sig.length) (ha : Q.sig[f]? = some 1) {p : Pat}
    (hp : p.GroundWF Q.sig) : (Pat.app f [p]).GroundWF Q.sig :=
  .app f [p] hf (by rw [List.getElem?_eq_getElem hf] at ha; simp at ha; simp [ha])
    (by simpa using hp)

theorem gwf_app2 {f : ℕ} (hf : f < Q.sig.length) (ha : Q.sig[f]? = some 2) {p p' : Pat}
    (hp : p.GroundWF Q.sig) (hp' : p'.GroundWF Q.sig) : (Pat.app f [p, p']).GroundWF Q.sig :=
  .app f [p, p'] hf (by rw [List.getElem?_eq_getElem hf] at ha; simp at ha; simp [ha])
    (by simp [hp, hp'])

section WF

variable (hQ : Q.Good)
include hQ

theorem wf_wordT {w : List ℕ} (hw : ∀ a ∈ w, Q.IsU a) {b : Pat} (hb : b.WF Q.sig) :
    (wordT w b).WF Q.sig := by
  induction w with
  | nil => exact hb
  | cons a w ih =>
    exact wf_app1 (hQ.u_lt a (hw a (by simp))) (hQ.ar_u a (hw a (by simp)))
      (ih fun a ha => hw a (by simp [ha]))

theorem gwf_wordT {w : List ℕ} (hw : ∀ a ∈ w, Q.IsU a) {b : Pat} (hb : b.GroundWF Q.sig) :
    (wordT w b).GroundWF Q.sig := by
  induction w with
  | nil => exact hb
  | cons a w ih =>
    exact gwf_app1 (hQ.u_lt a (hw a (by simp))) (hQ.ar_u a (hw a (by simp)))
      (ih fun a ha => hw a (by simp [ha]))

theorem gwf_E : Q.E.GroundWF Q.sig := wf_app0 hQ.e_lt hQ.ar_e
theorem gwf_G : Q.G.GroundWF Q.sig := wf_app0 hQ.g_lt hQ.ar_g

end WF

theorem occurs_app {x f : ℕ} {ps : List Pat} (h : (Pat.app f ps).Occurs x) :
    ∃ p ∈ ps, p.Occurs x := by
  cases h with
  | app _ _ p hp h => exact ⟨p, hp, h⟩

theorem occurs_var {x y : ℕ} (h : (Pat.var y).Occurs x) : x = y := by
  cases h; rfl

theorem not_occurs_ground {x : ℕ} {sig : Signature} :
    ∀ {t : Pat}, t.GroundWF sig → ¬ t.Occurs x
  | _, .app f ts _ _ hts, h => by
    obtain ⟨p, hp, h⟩ := occurs_app h
    exact not_occurs_ground (hts p hp) h

theorem occurs_wordT {x : ℕ} {w : List ℕ} {b : Pat} (h : (wordT w b).Occurs x) : b.Occurs x := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨p, hp, h⟩ := occurs_app h
    simp only [List.mem_singleton] at hp
    subst hp
    exact ih h

theorem occurs_wordT' {x : ℕ} {w : List ℕ} {b : Pat} (h : b.Occurs x) : (wordT w b).Occurs x := by
  induction w with
  | nil => exact h
  | cons a w ih => exact .app a [wordT w b] _ (List.mem_singleton_self _) ih

theorem occurs_X : X.Occurs 0 := .var
theorem occurs_Y : Y.Occurs 1 := .var

theorem rules_wf (hQ : Q.Good) {ρ : Rule} (hρ : Q.RuleSet ρ) : ρ.WF Q.sig := by
  have hX : X.WF Q.sig := .var 0
  have hY : Y.WF Q.sig := .var 1
  have hE := (gwf_E hQ).wf
  have hG := (gwf_G hQ).wf
  have hkxy : (Pat.app Q.k [X, Y]).WF Q.sig := wf_app2 hQ.k_lt hQ.ar_k hX hY
  have hrxy : (Pat.app Q.r [X, Y]).WF Q.sig := wf_app2 hQ.r_lt hQ.ar_r hX hY
  have occ_xy : ∀ h x, (Pat.app h [X, Y]).Occurs x → (x = 0 ∨ x = 1) := by
    intro h x hx
    obtain ⟨p, hp, hx⟩ := occurs_app hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl (occurs_var hx)
    · exact Or.inr (occurs_var hx)
  have occ_kxy : ∀ h x, x = 0 ∨ x = 1 → (Pat.app h [X, Y]).Occurs x := by
    rintro h x (rfl | rfl)
    · exact .app h _ X (by simp) occurs_X
    · exact .app h _ Y (by simp) occurs_Y
  have noocc : ∀ t : Pat, t.GroundWF Q.sig → ∀ x, t.Occurs x → ρ.lhs.Occurs x :=
    fun t ht x hx => (not_occurs_ground ht hx).elim
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩ | ⟨d, hd, rfl | rfl | rfl⟩
  · exact ⟨hkxy, wf_app2 hQ.k_lt hQ.ar_k hE hE,
      noocc _ (gwf_app2 hQ.k_lt hQ.ar_k (gwf_E hQ) (gwf_E hQ))⟩
  · exact ⟨hrxy, wf_app2 hQ.k_lt hQ.ar_k hE hE,
      noocc _ (gwf_app2 hQ.k_lt hQ.ar_k (gwf_E hQ) (gwf_E hQ))⟩
  · exact ⟨wf_app2 hQ.r_lt hQ.ar_r hE hE, hG, noocc _ (gwf_G hQ)⟩
  · exact ⟨hG, hE, noocc _ (gwf_E hQ)⟩
  · exact ⟨hG, wf_app2 hQ.k_lt hQ.ar_k hG hG,
      noocc _ (gwf_app2 hQ.k_lt hQ.ar_k (gwf_G hQ) (gwf_G hQ))⟩
  · exact ⟨hG, wf_app2 hQ.r_lt hQ.ar_r hG hG,
      noocc _ (gwf_app2 hQ.r_lt hQ.ar_r (gwf_G hQ) (gwf_G hQ))⟩
  · exact ⟨hG, wf_app1 (hQ.u_lt f hf) (hQ.ar_u f hf) hG,
      noocc _ (gwf_app1 (hQ.u_lt f hf) (hQ.ar_u f hf) (gwf_G hQ))⟩
  · refine ⟨hkxy, wf_app2 hQ.k_lt hQ.ar_k
      (wf_app1 (hQ.u_lt _ (hQ.ds_u d hd)) (hQ.ar_u _ (hQ.ds_u d hd)) hX)
      (wf_wordT hQ (hQ.α_u d hd) hY), fun x hx => occ_kxy _ x ?_⟩
    obtain ⟨p, hp, hx⟩ := occurs_app hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · obtain ⟨p, hp, hx⟩ := occurs_app hx
      simp only [List.mem_singleton] at hp
      subst hp
      exact Or.inl (occurs_var hx)
    · exact Or.inr (occurs_var (occurs_wordT hx))
  · refine ⟨hkxy, wf_app2 hQ.r_lt hQ.ar_r
      (wf_app1 (hQ.u_lt _ (hQ.ds_u d hd)) (hQ.ar_u _ (hQ.ds_u d hd)) hX)
      (wf_wordT hQ (hQ.α_u d hd) hY), fun x hx => occ_kxy _ x ?_⟩
    obtain ⟨p, hp, hx⟩ := occurs_app hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · obtain ⟨p, hp, hx⟩ := occurs_app hx
      simp only [List.mem_singleton] at hp
      subst hp
      exact Or.inl (occurs_var hx)
    · exact Or.inr (occurs_var (occurs_wordT hx))
  · refine ⟨wf_app2 hQ.r_lt hQ.ar_r
      (wf_app1 (hQ.u_lt _ (hQ.ds_u d hd)) (hQ.ar_u _ (hQ.ds_u d hd)) hX)
      (wf_wordT hQ (hQ.β_u d hd) hY), hrxy, fun x hx => ?_⟩
    rcases occ_xy _ x hx with rfl | rfl
    · exact .app _ _ (.app (Q.us d) [X]) (by simp)
        (.app _ _ _ (List.mem_singleton_self _) occurs_X)
    · exact .app _ _ (wordT (Q.β d) Y) (by simp) (occurs_wordT' occurs_Y)

/-! ### Reversed sequences of dominoes and the terms they label -/

/-- The term `dₙ(⋯ d₁(ε))` for the list `[dₙ, …, d₁]`. -/
def Params.seqR (v : List ι) : Pat := wordT (v.map Q.us) Q.E
/-- The top words of a list of dominoes, concatenated. -/
def Params.AR (v : List ι) : List ℕ := (v.map Q.α).flatten
/-- The bottom words of a list of dominoes, concatenated. -/
def Params.BR (v : List ι) : List ℕ := (v.map Q.β).flatten
/-- The term `k(dₙ(⋯ d₁(ε)), α_{dₙ}⋯α_{d₁}(ε))`. -/
def Params.kR (v : List ι) : Pat := .app Q.k [Q.seqR v, wordT (Q.AR v) Q.E]
/-- The term `r(dₙ(⋯ d₁(ε)), β_{dₙ}⋯β_{d₁}(ε))`. -/
def Params.rR (v : List ι) : Pat := .app Q.r [Q.seqR v, wordT (Q.BR v) Q.E]

@[simp] theorem seqR_nil : Q.seqR [] = Q.E := rfl
@[simp] theorem seqR_cons (d : ι) (v : List ι) :
    Q.seqR (d :: v) = .app (Q.us d) [Q.seqR v] := rfl
@[simp] theorem AR_cons (d : ι) (v : List ι) : Q.AR (d :: v) = Q.α d ++ Q.AR v := rfl
@[simp] theorem BR_cons (d : ι) (v : List ι) : Q.BR (d :: v) = Q.β d ++ Q.BR v := rfl
@[simp] theorem AR_nil : Q.AR [] = [] := rfl
@[simp] theorem BR_nil : Q.BR [] = [] := rfl

@[simp] theorem subst_E (s : ℕ → Pat) : Q.E.subst s = Q.E := by simp [Params.E]
@[simp] theorem subst_G (s : ℕ → Pat) : Q.G.subst s = Q.G := by simp [Params.G]
@[simp] theorem subst_X (s : ℕ → Pat) : X.subst s = s 0 := by simp [X]
@[simp] theorem subst_Y (s : ℕ → Pat) : Y.subst s = s 1 := by simp [Y]

/-- The substitution `x ↦ a, y ↦ b`. -/
def Params.sub2 (a b : Pat) : ℕ → Pat
  | 0 => a
  | 1 => b
  | _ => Q.E

section Aux

variable (hQ : Q.Good)
include hQ

theorem sub2_ground {a b : Pat} (ha : a.GroundWF Q.sig) (hb : b.GroundWF Q.sig) :
    ∀ x, (Q.sub2 a b x).GroundWF Q.sig
  | 0 => ha
  | 1 => hb
  | _ + 2 => gwf_E hQ

theorem gwf_seqR {v : List ι} (hv : ∀ d ∈ v, d ∈ Q.ds) : (Q.seqR v).GroundWF Q.sig := by
  refine gwf_wordT hQ ?_ (gwf_E hQ)
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  exact hQ.ds_u d (hv d hd)

theorem AR_u {v : List ι} (hv : ∀ d ∈ v, d ∈ Q.ds) : ∀ a ∈ Q.AR v, Q.IsU a := by
  intro a ha
  obtain ⟨w, hw, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
  exact hQ.α_u d (hv d hd) a ha

theorem BR_u {v : List ι} (hv : ∀ d ∈ v, d ∈ Q.ds) : ∀ a ∈ Q.BR v, Q.IsU a := by
  intro a ha
  obtain ⟨w, hw, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
  exact hQ.β_u d (hv d hd) a ha

end Aux

section Run

variable (hQ : Q.Good) {R : List Rule} (hR : ∀ ρ, ρ ∈ R ↔ Q.RuleSet ρ)
include hQ hR

variable {G : FinAutomaton} (hG : G.OverSig Q.sig)
include hG

/-- One rewriting step of the run. -/
theorem run_step {ρ : Rule} (hρ : Q.RuleSet ρ) {a b : Pat} (ha : a.GroundWF Q.sig)
    (hb : b.GroundWF Q.sig) {n : ℕ}
    (h : icoIter Q.sig R G n (ρ.lhs.subst (Q.sub2 a b)) (ρ.lhs.subst (Q.sub2 a b))) :
    icoIter Q.sig R G (n + 1) (ρ.rhs.subst (Q.sub2 a b)) (ρ.rhs.subst (Q.sub2 a b)) :=
  have hwf : ∀ ρ ∈ R, ρ.WF Q.sig := fun ρ h => rules_wf hQ ((hR ρ).mp h)
  (icoIter_isPCR hwf hG n).refl_right (rule_ico ((hR ρ).mpr hρ) (sub2_ground hQ ha hb) h)

theorem run_k {v : List ι} (hv : ∀ d ∈ v, d ∈ Q.ds) {n : ℕ}
    (h : icoIter Q.sig R G n (Q.kR []) (Q.kR [])) :
    icoIter Q.sig R G (n + v.length) (Q.kR v) (Q.kR v) := by
  induction v with
  | nil => exact h
  | cons d v ih =>
    have hv' : ∀ d ∈ v, d ∈ Q.ds := fun d' h' => hv d' (by simp [h'])
    have hd := hv d (by simp)
    have := run_step hQ hR hG (ρ := Q.ruleW Q.k d) (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr ⟨d, hd, Or.inl rfl⟩) (gwf_seqR hQ hv')
      (gwf_wordT hQ (AR_u hQ hv') (gwf_E hQ)) (n := n + v.length)
      (by simpa [Params.ruleW, Params.sub2, Params.kR] using ih hv')
    simpa [Params.ruleW, Params.sub2, Params.kR, wordT_append, ← add_assoc] using this

theorem run_r {v : List ι} (hv : ∀ d ∈ v, d ∈ Q.ds) {n : ℕ}
    (h : icoIter Q.sig R G n (Q.rR v) (Q.rR v)) :
    icoIter Q.sig R G (n + v.length) (Q.rR []) (Q.rR []) := by
  induction v generalizing n with
  | nil => exact h
  | cons d v ih =>
    have hv' : ∀ d ∈ v, d ∈ Q.ds := fun d' h' => hv d' (by simp [h'])
    have hd := hv d (by simp)
    have := run_step hQ hR hG (ρ := Q.ruleB d) (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr ⟨d, hd, Or.inr (Or.inr rfl)⟩) (gwf_seqR hQ hv')
      (gwf_wordT hQ (BR_u hQ hv') (gwf_E hQ)) (n := n)
      (by simpa [Params.ruleB, Params.sub2, Params.rR, wordT_append] using h)
    have := ih hv' (by simpa [Params.ruleB, Params.sub2, Params.rR] using this)
    simpa [add_assoc, add_comm 1] using this

/-- If `k(ε, ε)` is represented and the PCP instance has a match, `goal` is eventually
represented. -/
theorem run_goal (hm : Q.HasMatch) {n : ℕ} (h : icoIter Q.sig R G n (Q.kR []) (Q.kR [])) :
    ∃ m, icoIter Q.sig R G m Q.G Q.G := by
  obtain ⟨t, htne, htds, heq⟩ := hm
  obtain ⟨d, v, rfl⟩ := List.exists_cons_of_ne_nil htne
  have hv : ∀ d ∈ v, d ∈ Q.ds := fun d' h' => htds d' (by simp [h'])
  have hd := htds d (by simp)
  have h1 := run_k hQ hR hG hv h
  have h2 := run_step hQ hR hG (ρ := Q.ruleW Q.r d) (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr ⟨d, hd, Or.inr (Or.inl rfl)⟩) (gwf_seqR hQ hv)
      (gwf_wordT hQ (AR_u hQ hv) (gwf_E hQ)) (n := n + v.length)
      (by simpa [Params.ruleW, Params.sub2, Params.kR] using h1)
  have hAB : Q.AR (d :: v) = Q.BR (d :: v) := heq
  have h3 : icoIter Q.sig R G (n + v.length + 1) (Q.rR (d :: v)) (Q.rR (d :: v)) := by
    have : Q.rR (d :: v) = .app Q.r [Q.seqR (d :: v), wordT (Q.AR (d :: v)) Q.E] := by
      rw [hAB]; rfl
    rw [this]
    simpa [Params.ruleW, Params.sub2, wordT_append] using h2
  have h4 := run_r hQ hR hG htds h3
  have h5 := run_step hQ hR hG (ρ := ⟨.app Q.r [Q.E, Q.E], Q.G⟩) (Or.inr <| Or.inr <| Or.inl rfl)
    (gwf_E hQ) (gwf_E hQ) (by simpa [Params.rR] using h4)
  exact ⟨_, by simpa using h5⟩

/-- Once `goal` is represented, every ground term is equal to it at the next step. -/
theorem collapse {n : ℕ} (hg : icoIter Q.sig R G n Q.G Q.G) :
    ∀ t : Pat, t.GroundWF Q.sig → icoIter Q.sig R G (n + 1) t Q.G := by
  have hwf : ∀ ρ ∈ R, ρ.WF Q.sig := fun ρ h => rules_wf hQ ((hR ρ).mp h)
  have hP := icoIter_isPCR hwf hG n
  have step : ∀ (rhs : Pat), Q.RuleSet ⟨Q.G, rhs⟩ →
      icoIter Q.sig R G (n + 1) Q.G (rhs.subst (Q.sub2 Q.E Q.E)) := by
    intro rhs hρ
    have : icoIter Q.sig R G (n + 1) _ _ := rule_ico (P := icoIter Q.sig R G n) ((hR _).mpr hρ)
      (sub2_ground hQ (gwf_E hQ) (gwf_E hQ)) (by simpa using hg)
    simpa using this
  intro t ht
  induction ht with
  | app f ts hf hlen hts ih =>
    let gs := List.replicate ts.length Q.G
    have hgs : icoIter Q.sig R G (n + 1) Q.G (.app f gs) := by
      rcases hQ.cover f hf with rfl | rfl | rfl | rfl | hu
      · have : ts.length = 0 := by
          have := hQ.ar_e; rw [List.getElem?_eq_getElem hf] at this; simp at this; omega
        have := step Q.E (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
        simpa [gs, Params.E, ‹ts.length = 0›] using this
      · have : ts.length = 0 := by
          have := hQ.ar_g; rw [List.getElem?_eq_getElem hf] at this; simp at this; omega
        have : icoIter Q.sig R G (n + 1) Q.G Q.G := le_ico hg
        simpa [gs, Params.G, ‹ts.length = 0›] using this
      · have : ts.length = 2 := by
          have := hQ.ar_k; rw [List.getElem?_eq_getElem hf] at this; simp at this; omega
        have := step (.app Q.k [Q.G, Q.G]) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
        simpa [gs, ‹ts.length = 2›, List.replicate] using this
      · have : ts.length = 2 := by
          have := hQ.ar_r; rw [List.getElem?_eq_getElem hf] at this; simp at this; omega
        have := step (.app Q.r [Q.G, Q.G])
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
        simpa [gs, ‹ts.length = 2›, List.replicate] using this
      · have : ts.length = 1 := by
          have := hQ.ar_u f hu; rw [List.getElem?_eq_getElem hf] at this; simp at this; omega
        have := step (.app f [Q.G])
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨f, hu, rfl⟩)
        simpa [gs, ‹ts.length = 1›, List.replicate] using this
    have hc := hP.congr f gs ts (by simp [gs]) (fun i h1 h2 => by
      have := ih ts[i] (List.getElem_mem h2)
      simpa [gs] using hP.symm _ _ this) (hP.refl_right hgs)
    exact hP.symm _ _ (hP.trans _ _ _ hgs hc)

/-- From a represented `k`- or `r`-term, `k(ε, ε)` gets represented. -/
theorem kr_to_kee {h : ℕ} (hh : h = Q.k ∨ h = Q.r) {a b : Pat} (ha : a.GroundWF Q.sig)
    (hb : b.GroundWF Q.sig) {n : ℕ}
    (hab : icoIter Q.sig R G n (.app h [a, b]) (.app h [a, b])) :
    icoIter Q.sig R G (n + 1) (Q.kR []) (Q.kR []) := by
  rcases hh with rfl | rfl
  · have := run_step hQ hR hG (ρ := ⟨.app Q.k [X, Y], .app Q.k [Q.E, Q.E]⟩ ) (Or.inl rfl) ha hb
      (by simpa [Params.sub2] using hab)
    simpa [Params.kR] using this
  · have := run_step hQ hR hG (ρ := ⟨.app Q.r [X, Y], .app Q.k [Q.E, Q.E]⟩ ) (Or.inr (Or.inl rfl))
      ha hb (by simpa [Params.sub2] using hab)
    simpa [Params.kR] using this

end Run

/-- **Termination**: if the PCP instance has a match, EqSat terminates on every E-graph. -/
theorem terminates (hQ : Q.Good) {R : List Rule} (hR : ∀ ρ, ρ ∈ R ↔ Q.RuleSet ρ)
    (hm : Q.HasMatch) {G : FinAutomaton} (hG : G.IsEGraph Q.sig) :
    EqSatTerminates Q.sig R G := by
  have hwf : ∀ ρ ∈ R, ρ.WF Q.sig := fun ρ h => rules_wf hQ ((hR ρ).mp h)
  have hGs := hG.1
  by_cases hgoal : ∃ m, icoIter Q.sig R G m Q.G Q.G
  · obtain ⟨m, hm⟩ := hgoal
    have hP := icoIter_isPCR hwf hGs m
    have h1 : icoIter Q.sig R G (m + 1) = Tot Q.sig := by
      funext a b
      apply propext
      refine ⟨icoIter_tot hwf hGs (m + 1) a b, fun ⟨ha, hb⟩ => ?_⟩
      exact hP.trans _ _ _ (collapse hQ hR hGs hm a ha) (hP.symm _ _ (collapse hQ hR hGs hm b hb))
    have h2 : icoIter Q.sig R G (m + 1 + 1) = Tot Q.sig := by
      change ico Q.sig R (icoIter Q.sig R G (m + 1)) = Tot Q.sig
      rw [h1]
      exact ico_eq_self isPCR_tot fun ρ hρ s hs hl => ⟨hl.1, subst_ground hs (hwf ρ hρ).2.1⟩
    exact ⟨m + 1, h2.trans h1.symm⟩
  · have hP := icoIter_isPCR hwf hGs 0
    have hkr : ∀ h, (h = Q.k ∨ h = Q.r) → ∀ a b : Pat,
        ¬ icoIter Q.sig R G 1 (.app h [a, b]) (.app h [a, b]) := by
      intro h hh a b hab
      obtain ⟨_, _, hall⟩ := Pat.GroundWF.app_inv (hP.supp_ground _ hab)
      have := kr_to_kee hQ hR hGs hh (hall a (by simp)) (hall b (by simp)) hab
      exact hgoal (run_goal hQ hR hGs hm this)
    refine ⟨1, ico_eq_self hP ?_⟩
    intro ρ hρ s hs hl
    exfalso
    rcases (hR ρ).mp hρ with rfl | rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩ |
      ⟨d, hd, rfl | rfl | rfl⟩
    · exact hkr Q.k (Or.inl rfl) _ _ (by simpa using hl)
    · exact hkr Q.r (Or.inr rfl) _ _ (by simpa using hl)
    · exact hkr Q.r (Or.inr rfl) _ _ (by simpa using hl)
    · exact hgoal ⟨1, by simpa using hl⟩
    · exact hgoal ⟨1, by simpa using hl⟩
    · exact hgoal ⟨1, by simpa using hl⟩
    · exact hgoal ⟨1, by simpa using hl⟩
    · exact hkr Q.k (Or.inl rfl) _ _ (by simpa [Params.ruleW] using hl)
    · exact hkr Q.k (Or.inl rfl) _ _ (by simpa [Params.ruleW] using hl)
    · exact hkr Q.r (Or.inr rfl) _ _ (by simpa [Params.ruleB] using hl)

/-! ### Non-termination without a match -/

/-- `u` is a subterm of `t`. -/
inductive Sub (u : Pat) : Pat → Prop
  | refl : Sub u u
  | arg {f : ℕ} {ts : List Pat} {t : Pat} : t ∈ ts → Sub u t → Sub u (.app f ts)

theorem Sub.trans' {u t w : Pat} (h1 : Sub u t) (h2 : Sub t w) : Sub u w := by
  induction h2 with
  | refl => exact h1
  | arg hm _ ih => exact .arg hm ih

theorem Sub.ground {sig : Signature} {u t : Pat} (h : Sub u t) (ht : t.GroundWF sig) :
    u.GroundWF sig := by
  induction h with
  | refl => exact ht
  | arg hm _ ih =>
    obtain ⟨_, _, hall⟩ := Pat.GroundWF.app_inv ht
    exact ih (hall _ hm)

/-- A term `a₁(⋯ aₙ(ε))` with unary symbols `aᵢ`. -/
def Params.WordLike (t : Pat) : Prop := ∃ l, (∀ a ∈ l, Q.IsU a) ∧ t = wordT l Q.E

theorem wordLike_sub {u t : Pat} (h : Sub u t) (ht : Q.WordLike t) : Q.WordLike u := by
  induction h with
  | refl => exact ht
  | @arg f ts t hm _ ih =>
    obtain ⟨l, hl, heq⟩ := ht
    apply ih
    cases l with
    | nil =>
      simp only [wordT_nil, Params.E, Pat.app.injEq] at heq
      rw [heq.2] at hm
      simp at hm
    | cons a l =>
      simp only [wordT_cons, Pat.app.injEq] at heq
      rw [heq.2] at hm
      simp only [List.mem_singleton] at hm
      exact ⟨l, fun b hb => hl b (by simp [hb]), hm⟩

theorem wordLike_head {f : ℕ} {ts : List Pat} (h : Q.WordLike (.app f ts)) :
    f = Q.e ∨ Q.IsU f := by
  obtain ⟨l, hl, heq⟩ := h
  cases l with
  | nil => simp only [wordT_nil, Params.E, Pat.app.injEq] at heq; exact Or.inl heq.1
  | cons a l =>
    simp only [wordT_cons, Pat.app.injEq] at heq
    exact Or.inr (heq.1 ▸ hl a (by simp))

theorem wordLike_args {f : ℕ} {ts : List Pat} (h : Q.WordLike (.app f ts)) :
    ∀ t ∈ ts, Q.WordLike t :=
  fun _ ht => wordLike_sub (.arg ht .refl) h

/-- All the elements of a list are dominoes. -/
def Params.AllDs (v : List ι) : Prop := ∀ d ∈ v, d ∈ Q.ds

/-- Good `k`-terms: `k(dₙ(⋯ d₁(ε)), α_{dₙ}⋯α_{d₁}(ε))` with `n ≤ N`. -/
def Params.GoodK (N : ℕ) (t : Pat) : Prop :=
  ∃ v, Q.AllDs v ∧ v.length ≤ N ∧ t = Q.kR v

/-- Good `r`-terms: the terms `r(v, z)` reachable after peeling `w` off a sequence `w ++ v`. -/
def Params.GoodR (N : ℕ) (t : Pat) : Prop :=
  ∃ v w z, Q.AllDs v ∧ Q.AllDs w ∧ (∀ a ∈ z, Q.IsU a) ∧ w ++ v ≠ [] ∧
    w.length + v.length ≤ N ∧ t = .app Q.r [Q.seqR v, wordT z Q.E] ∧ Q.AR (w ++ v) = Q.BR w ++ z

/-- The support of the invariant. -/
def Params.Supp (N : ℕ) (t : Pat) : Prop := ∃ g, (Q.GoodK N g ∨ Q.GoodR N g) ∧ Sub t g

/-- Terms rooted at `k` or `r`. -/
def Params.IsKR (t : Pat) : Prop := ∃ ts, t = .app Q.k ts ∨ t = .app Q.r ts

/-- The invariant: the subterms of good terms, all good terms being equal. -/
def Params.Inv (N : ℕ) (a b : Pat) : Prop :=
  Q.Supp N a ∧ Q.Supp N b ∧ (a = b ∨ (Q.IsKR a ∧ Q.IsKR b))

section Inv

variable (hQ : Q.Good)
include hQ

theorem wordLike_seqR {v : List ι} (hv : Q.AllDs v) : Q.WordLike (Q.seqR v) := by
  refine ⟨v.map Q.us, ?_, rfl⟩
  intro a ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  exact hQ.ds_u d (hv d hd)

theorem supp_cases {N : ℕ} {t : Pat} (h : Q.Supp N t) :
    Q.GoodK N t ∨ Q.GoodR N t ∨ Q.WordLike t := by
  obtain ⟨g, hg, hsub⟩ := h
  cases hsub with
  | refl => exact hg.elim Or.inl (fun h => Or.inr (Or.inl h))
  | arg hm hs =>
    right; right
    refine wordLike_sub hs ?_
    rcases hg with ⟨v, hv, _, heq⟩ | ⟨v, w, z, hv, _, hz, _, _, heq, _⟩
    · simp only [Params.kR, Pat.app.injEq] at heq
      rw [heq.2] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact wordLike_seqR hQ hv
      · exact ⟨_, AR_u hQ hv, rfl⟩
    · simp only [Pat.app.injEq] at heq
      rw [heq.2] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact wordLike_seqR hQ hv
      · exact ⟨_, hz, rfl⟩

theorem wordLike_not_KR {t : Pat} (h : Q.WordLike t) : ¬ Q.IsKR t := by
  rintro ⟨ts, rfl | rfl⟩
  · rcases wordLike_head h with h | h
    · exact hQ.e_k h.symm
    · exact hQ.u_k _ h rfl
  · rcases wordLike_head h with h | h
    · exact hQ.e_r h.symm
    · exact hQ.u_r _ h rfl

theorem supp_args {N : ℕ} {f : ℕ} {ss : List Pat} (h : Q.Supp N (.app f ss)) :
    ∀ s ∈ ss, Q.WordLike s ∧ Q.Supp N s := by
  intro s hs
  refine ⟨?_, ?_⟩
  · rcases supp_cases hQ h with ⟨v, hv, _, heq⟩ | ⟨v, w, z, hv, _, hz, _, _, heq, _⟩ | hw
    · simp only [Params.kR, Pat.app.injEq] at heq
      rw [heq.2] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact wordLike_seqR hQ hv
      · exact ⟨_, AR_u hQ hv, rfl⟩
    · simp only [Pat.app.injEq] at heq
      rw [heq.2] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact wordLike_seqR hQ hv
      · exact ⟨_, hz, rfl⟩
    · exact wordLike_args hw s hs
  · obtain ⟨g, hg, hsub⟩ := h
    exact ⟨g, hg, Sub.trans' (.arg hs .refl) hsub⟩

theorem supp_ground {N : ℕ} {t : Pat} (h : Q.Supp N t) : t.GroundWF Q.sig := by
  obtain ⟨g, hg, hsub⟩ := h
  refine hsub.ground ?_
  rcases hg with ⟨v, hv, _, rfl⟩ | ⟨v, w, z, hv, _, hz, _, _, rfl, _⟩
  · exact gwf_app2 hQ.k_lt hQ.ar_k (gwf_seqR hQ hv) (gwf_wordT hQ (AR_u hQ hv) (gwf_E hQ))
  · exact gwf_app2 hQ.r_lt hQ.ar_r (gwf_seqR hQ hv) (gwf_wordT hQ hz (gwf_E hQ))

theorem isPCR_inv (N : ℕ) : IsPCR Q.sig (Q.Inv N) where
  symm _ _ h := ⟨h.2.1, h.1, h.2.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)⟩
  trans a b c h1 h2 := by
    refine ⟨h1.1, h2.2.1, ?_⟩
    rcases h1.2.2 with rfl | ⟨ha, hb⟩
    · exact h2.2.2
    · rcases h2.2.2 with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩
  supp_ground t h := supp_ground hQ h.1
  congr f ss ts hlen hall hss := by
    have : ss = ts := by
      apply List.ext_getElem hlen
      intro i h1 h2
      have hi := hall i h1 h2
      rcases hi.2.2 with h | ⟨h, _⟩
      · exact h
      · exact (wordLike_not_KR hQ (supp_args hQ hss.1 _ (List.getElem_mem h1)).1 h).elim
    subst this
    exact hss
  reach f ss h s hs := by
    have := (supp_args hQ h.1 s hs).2
    exact ⟨this, this, Or.inl rfl⟩

theorem supp_mono {N : ℕ} {t : Pat} (h : Q.Supp N t) : Q.Supp (N + 1) t := by
  obtain ⟨g, hg, hsub⟩ := h
  refine ⟨g, ?_, hsub⟩
  rcases hg with ⟨v, hv, hl, rfl⟩ | ⟨v, w, z, hv, hw, hz, hne, hl, rfl, heq⟩
  · exact Or.inl ⟨v, hv, by omega, rfl⟩
  · exact Or.inr ⟨v, w, z, hv, hw, hz, hne, by omega, rfl, heq⟩

theorem supp_k {N : ℕ} {a b : Pat} (h : Q.Supp N (.app Q.k [a, b])) :
    ∃ v, Q.AllDs v ∧ v.length ≤ N ∧ a = Q.seqR v ∧ b = wordT (Q.AR v) Q.E := by
  rcases supp_cases hQ h with ⟨v, hv, hl, heq⟩ | ⟨v, w, z, _, _, _, _, _, heq, _⟩ | hw
  · simp only [Params.kR, Pat.app.injEq, List.cons.injEq, and_true, true_and] at heq
    exact ⟨v, hv, hl, heq.1, heq.2⟩
  · simp only [Pat.app.injEq] at heq
    exact (hQ.k_r heq.1).elim
  · exact (wordLike_not_KR hQ hw ⟨_, Or.inl rfl⟩).elim

theorem supp_r {N : ℕ} {a b : Pat} (h : Q.Supp N (.app Q.r [a, b])) :
    ∃ v w z, Q.AllDs v ∧ Q.AllDs w ∧ (∀ a ∈ z, Q.IsU a) ∧ w ++ v ≠ [] ∧
      w.length + v.length ≤ N ∧ a = Q.seqR v ∧ b = wordT z Q.E ∧ Q.AR (w ++ v) = Q.BR w ++ z := by
  rcases supp_cases hQ h with ⟨v, hv, hl, heq⟩ | ⟨v, w, z, hv, hw, hz, hne, hl, heq, hAB⟩ | hw
  · simp only [Params.kR, Pat.app.injEq] at heq
    exact (hQ.k_r heq.1.symm).elim
  · simp only [Pat.app.injEq, List.cons.injEq, and_true, true_and] at heq
    exact ⟨v, w, z, hv, hw, hz, hne, hl, heq.1, heq.2, hAB⟩
  · exact (wordLike_not_KR hQ hw ⟨_, Or.inr rfl⟩).elim

theorem not_supp_G {N : ℕ} : ¬ Q.Supp N Q.G := by
  intro h
  rcases supp_cases hQ h with ⟨v, _, _, heq⟩ | ⟨v, w, z, _, _, _, _, _, heq, _⟩ | hw
  · simp only [Params.G, Params.kR, Pat.app.injEq] at heq
    exact hQ.g_k heq.1
  · simp only [Params.G, Pat.app.injEq] at heq
    exact hQ.g_r heq.1
  · rcases wordLike_head hw with h | h
    · exact hQ.e_g h.symm
    · exact hQ.u_g _ h rfl

theorem supp_kR {N : ℕ} {v : List ι} (hv : Q.AllDs v) (hl : v.length ≤ N) :
    Q.Supp N (Q.kR v) :=
  ⟨_, Or.inl ⟨v, hv, hl, rfl⟩, .refl⟩

theorem inv_KR {N : ℕ} {a b : Pat} (ha : Q.Supp N a) (hb : Q.Supp N b) (hka : Q.IsKR a)
    (hkb : Q.IsKR b) : Q.Inv N a b := ⟨ha, hb, Or.inr ⟨hka, hkb⟩⟩

theorem seqR_eq_nil {v : List ι} (h : Q.seqR v = Q.E) : v = [] := by
  have : v.map Q.us = [] := wordT_inj (p := []) h
  simpa using this

/-- The invariant is preserved by `ico`. -/
theorem ico_inv {R : List Rule} (hR : ∀ ρ, ρ ∈ R ↔ Q.RuleSet ρ) (hno : ¬ Q.HasMatch) (N : ℕ)
    {a b : Pat} (h : ico Q.sig R (Q.Inv N) a b) : Q.Inv (N + 1) a b := by
  refine ico_le (isPCR_inv hQ (N + 1)) (fun a b h => ⟨supp_mono hQ h.1, supp_mono hQ h.2.1, h.2.2⟩)
    ?_ h
  intro ρ hρ s hs hl
  have hl := hl.1
  have hkee : Q.Supp (N + 1) (.app Q.k [Q.E, Q.E]) := supp_kR hQ (v := []) (by simp [Params.AllDs])
    (by simp)
  rcases (hR ρ).mp hρ with rfl | rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩ |
    ⟨d, hd, rfl | rfl | rfl⟩
  · simp only [subst_app, List.map_cons, subst_X, subst_Y, List.map_nil, subst_E] at hl ⊢
    exact inv_KR hQ (supp_mono hQ hl) hkee ⟨_, Or.inl rfl⟩ ⟨_, Or.inl rfl⟩
  · simp only [subst_app, List.map_cons, subst_X, subst_Y, List.map_nil, subst_E] at hl ⊢
    exact inv_KR hQ (supp_mono hQ hl) hkee ⟨_, Or.inr rfl⟩ ⟨_, Or.inl rfl⟩
  · simp only [subst_app, List.map_cons, List.map_nil, subst_E] at hl
    exfalso
    obtain ⟨v, w, z, hv, hw, hz, hne, _, h1, h2, hAB⟩ := supp_r hQ hl
    have hv0 := seqR_eq_nil hQ h1.symm
    subst hv0
    have hz0 : z = [] := (wordT_inj (p := []) h2.symm)
    subst hz0
    refine hno ⟨w, by simpa using hne, hw, ?_⟩
    simpa [Params.AR, Params.BR] using hAB
  all_goals try (simp only [subst_G] at hl; exact (not_supp_G hQ hl).elim)
  · simp only [Params.ruleW, subst_app, List.map_cons, subst_X, subst_Y, List.map_nil,
      subst_wordT] at hl ⊢
    obtain ⟨v, hv, hlen, h1, h2⟩ := supp_k hQ hl
    rw [h1, h2]
    have hv' : Q.AllDs (d :: v) := by
      intro d' hd'; simp only [List.mem_cons] at hd'; rcases hd' with rfl | h; exact hd; exact hv _ h
    have : Q.Supp (N + 1) (Q.kR (d :: v)) := supp_kR hQ hv' (by simp; omega)
    simp only [Params.kR, seqR_cons, AR_cons, wordT_append] at this
    exact inv_KR hQ (supp_mono hQ (h1 ▸ h2 ▸ hl)) this ⟨_, Or.inl rfl⟩ ⟨_, Or.inl rfl⟩
  · simp only [Params.ruleW, subst_app, List.map_cons, subst_X, subst_Y, List.map_nil,
      subst_wordT] at hl ⊢
    obtain ⟨v, hv, hlen, h1, h2⟩ := supp_k hQ hl
    rw [h1, h2]
    have hv' : Q.AllDs (d :: v) := by
      intro d' hd'; simp only [List.mem_cons] at hd'; rcases hd' with rfl | h; exact hd; exact hv _ h
    have : Q.Supp (N + 1) (.app Q.r [Q.seqR (d :: v), wordT (Q.AR (d :: v)) Q.E]) :=
      ⟨_, Or.inr ⟨d :: v, [], Q.AR (d :: v), hv', by simp [Params.AllDs], AR_u hQ hv',
        by simp, by simp; omega, rfl, by simp⟩, .refl⟩
    simp only [seqR_cons, AR_cons, wordT_append] at this
    exact inv_KR hQ (supp_mono hQ (h1 ▸ h2 ▸ hl)) this ⟨_, Or.inl rfl⟩ ⟨_, Or.inr rfl⟩
  · simp only [Params.ruleB, subst_app, List.map_cons, subst_X, subst_Y, List.map_nil,
      subst_wordT] at hl ⊢
    obtain ⟨v, w, z, hv, hw, hz, hne, hlen, h1, h2, hAB⟩ := supp_r hQ hl
    cases v with
    | nil => simp [Params.E] at h1
    | cons d' v =>
      simp only [seqR_cons, Pat.app.injEq, List.cons.injEq, and_true] at h1
      obtain ⟨hdd, h1⟩ := h1
      have hd' : d' = d := hQ.us_inj d' (hv d' (by simp)) d hd hdd.symm
      subst hd'
      obtain ⟨z', rfl, h3⟩ := wordT_eq_wordT h2.symm
      have hv' : Q.AllDs v := fun d'' h => hv d'' (by simp [h])
      have hw' : Q.AllDs (w ++ [d']) := by
        intro d'' h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl; exact hw _ h; exact hd
      have : Q.Supp (N + 1) (.app Q.r [Q.seqR v, wordT z' Q.E]) :=
        ⟨_, Or.inr ⟨v, w ++ [d'], z', hv', hw', fun a ha => hz a (by simp [ha]), by simp,
          by simp at hlen ⊢; omega, rfl, by
            simp only [Params.AR, Params.BR, List.map_append, List.flatten_append, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hAB ⊢
            simpa [List.append_assoc] using hAB⟩, .refl⟩
      have hl' := supp_mono hQ hl
      rw [h1, h3] at hl' ⊢
      exact inv_KR hQ hl' this ⟨_, Or.inr rfl⟩ ⟨_, Or.inr rfl⟩

end Inv

/-- The E-graph representing the single term `k(ε, ε)`. -/
abbrev Params.G0 : FinAutomaton := ⟨2, [(Q.e, [], 0), (Q.k, [0, 0], 1)]⟩

theorem G0_accepts : ∀ {t : Pat} {q : Fin 2}, Q.G0.Accepts t q →
    (t = Q.E ∧ q = 0) ∨ (t = .app Q.k [Q.E, Q.E] ∧ q = 1)
  | _, _, .step f ts qs q hτ hlen hargs => by
    have ih := fun i h₁ h₂ => G0_accepts (hargs i h₁ h₂)
    simp only [Params.G0, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hτ
    rcases hτ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left
      simp at hlen
      subst hlen
      exact ⟨rfl, rfl⟩
    · right
      refine ⟨?_, rfl⟩
      match ts, hlen, ih with
      | [t1, t2], _, ih =>
        have h1 := ih 0 (by simp) (by simp)
        have h2 := ih 1 (by simp) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        rcases h1 with ⟨rfl, _⟩ | ⟨_, h⟩
        · rcases h2 with ⟨rfl, _⟩ | ⟨_, h⟩
          · rfl
          · exact absurd h (by decide)
        · exact absurd h (by decide)

theorem G0_isEGraph (hQ : Q.Good) : Q.G0.IsEGraph Q.sig := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    simp only [Params.G0, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨hQ.e_lt, ?_⟩
      have := hQ.ar_e
      rw [List.getElem?_eq_getElem hQ.e_lt] at this
      simp only [Option.some.injEq] at this
      simp [getElem!_pos Q.sig Q.e hQ.e_lt, this]
    · refine ⟨hQ.k_lt, ?_⟩
      have := hQ.ar_k
      rw [List.getElem?_eq_getElem hQ.k_lt] at this
      simp only [Option.some.injEq] at this
      simp [getElem!_pos Q.sig Q.k hQ.k_lt, this]
  · intro t q₁ q₂ h₁ h₂
    rcases G0_accepts h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases G0_accepts h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · simp [Params.E] at h
    · simp [Params.E] at h
    · rfl
  · intro q
    match q with
    | 0 => exact ⟨Q.E, .step Q.e [] [] 0 (by simp [Params.G0]) rfl (by simp)⟩
    | 1 =>
      refine ⟨.app Q.k [Q.E, Q.E], .step Q.k _ [0, 0] 1 (by simp [Params.G0]) rfl ?_⟩
      intro i h₁ h₂
      have hE : Q.G0.Accepts Q.E 0 := .step Q.e [] [] 0 (by simp [Params.G0]) rfl (by simp)
      match i, h₁ with
      | 0, _ => exact hE
      | 1, _ => exact hE

/-- **Non-termination**: without a match, EqSat does not terminate on `k(ε, ε)`. -/
theorem not_terminates (hQ : Q.Good) {R : List Rule} (hR : ∀ ρ, ρ ∈ R ↔ Q.RuleSet ρ)
    (hno : ¬ Q.HasMatch) : ¬ EqSatTerminates Q.sig R Q.G0 := by
  have hGs := (G0_isEGraph hQ).1
  have hinv : ∀ n a b, icoIter Q.sig R Q.G0 n a b → Q.Inv n a b := by
    intro n
    induction n with
    | zero =>
      rintro a b ⟨q, ha, hb⟩
      have hkee : Q.Supp 0 (.app Q.k [Q.E, Q.E]) := supp_kR hQ (v := []) (by simp [Params.AllDs])
        (by simp)
      rcases G0_accepts ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases G0_accepts hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨(supp_args hQ hkee _ (by simp)).2, (supp_args hQ hkee _ (by simp)).2, Or.inl rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨hkee, hkee, Or.inl rfl⟩
    | succ n ih =>
      intro a b h
      exact ico_inv hQ hR hno n (ico_mono ih h)
  obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil _ hQ.ds_ne
  rintro ⟨N, hN⟩
  have hstab : ∀ m, icoIter Q.sig R Q.G0 (N + m) = icoIter Q.sig R Q.G0 N := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change ico Q.sig R (icoIter Q.sig R Q.G0 (N + m)) = _
      rw [ih]
      exact hN
  let v := List.replicate (N + 1) d0
  have hv : Q.AllDs v := fun d h => (List.eq_of_mem_replicate h) ▸ hd0
  have h0 : icoIter Q.sig R Q.G0 0 (Q.kR []) (Q.kR []) := by
    have hE : Q.G0.Accepts Q.E 0 := .step Q.e [] [] 0 (by simp [Params.G0]) rfl (by simp)
    refine ⟨1, .step Q.k _ [0, 0] 1 (by simp [Params.G0]) rfl ?_,
      .step Q.k _ [0, 0] 1 (by simp [Params.G0]) rfl ?_⟩ <;>
    · intro i h₁ h₂
      match i, h₁ with
      | 0, _ => exact hE
      | 1, _ => exact hE
  have h1 := run_k hQ hR hGs hv h0
  have h2 : icoIter Q.sig R Q.G0 N (Q.kR v) (Q.kR v) := by
    have : 0 + v.length = N + 1 := by simp [v]
    rw [this, hstab 1] at h1
    exact h1
  obtain ⟨v', _, hl, h3, _⟩ := supp_k hQ (hinv N _ _ h2).1
  have := congrArg List.length (wordT_inj h3)
  simp [v] at this
  omega

/-- **The TRS terminates on all E-graphs iff the PCP instance has a match.** -/
theorem isYes_iff (hQ : Q.Good) {R : List Rule} (hR : ∀ ρ, ρ ∈ R ↔ Q.RuleSet ρ) :
    IsYes ⟨Q.sig, R⟩ ↔ Q.HasMatch := by
  constructor
  · rintro ⟨_, hall⟩
    by_contra hno
    exact not_terminates hQ hR hno (hall _ (G0_isEGraph hQ))
  · intro hm
    exact ⟨fun ρ h => rules_wf hQ ((hR ρ).mp h), fun G hG => terminates hQ hR hm hG⟩

end Sem
