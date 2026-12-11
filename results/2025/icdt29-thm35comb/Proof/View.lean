import Proof.Grammar

/-!
# The reading of a well-formed token string, position by position

For a token string satisfying the grammar, `parse l` is `viewInst l`: rules are read at the
rule markers, atoms at the atom markers, names from the digit runs (`nameAt`).
-/

namespace FCD

open Spec Problem

/-- The next top-level marker after position `i`. -/
def nextTop (l : List Token) (i : ℕ) : ℕ := firstFrom IsTop l (i + 1) l.length

/-- Markers cutting a rule body. -/
def isRuleK (κ : Kind) : Bool := κ == .head || κ == .eqAtom || κ == .relAtom

/-- Markers of pattern symbols. -/
def isSymK (κ : Kind) : Bool := κ == .term || κ == .var

/-- Atom markers. -/
def isAtomK (κ : Kind) : Bool := κ == .eqAtom || κ == .relAtom

/-- Markers ending an atom. -/
def isAtomEndK (κ : Kind) : Bool := isRuleK κ || IsTop κ

/-- The end of the atom at position `q`. -/
def atomEnd (l : List Token) (q : ℕ) : ℕ := firstFrom isAtomEndK l (q + 1) l.length

def symV (l : List Token) (s : ℕ) : Sym :=
  if kk l s = .term then .term (nameAt l s) else .var (nameAt l s)

def atomV (l : List Token) (q : ℕ) : Atom :=
  if kk l q = .eqAtom then .eq (nameAt l q) ((posIn isSymK l (q + 1) (atomEnd l q)).map (symV l))
  else .rel (nameAt l q) ((posIn (· == .arg) l (q + 1) (atomEnd l q)).map (nameAt l))

def ruleV (l : List Token) (r : ℕ) : Rule :=
  ⟨nameAt l r, (posIn (· == .head) l (r + 1) (nextTop l r)).map (nameAt l),
    (posIn isAtomK l (r + 1) (nextTop l r)).map (atomV l)⟩

/-- The number of arity ticks of the declaration at position `d`. -/
def ticks (l : List Token) (d : ℕ) : ℕ := digEnd l (digEnd l d) - (digEnd l d + 1)

def viewInst (l : List Token) : Instance :=
  ⟨⟨nameAt l 0, (posIn (· == .decl) l 0 l.length).map (fun d => (nameAt l d, ticks l d)),
    nameAt l (digEnd l 0), (posIn (· == .rule) l 0 l.length).map (ruleV l)⟩,
    (posIn (· == .letter) l 0 l.length).map (nameAt l)⟩

/-! ### Generic lemmas -/

theorem posIn_skip {P : Kind → Bool} {l : List Token} {a c b : ℕ} (hac : a ≤ c)
    (h : ∀ j, a ≤ j → j < c → P (kk l j) = false) : posIn P l a b = posIn P l c b := by
  obtain ⟨k, rfl⟩ : ∃ k, c = a + k := ⟨c - a, by omega⟩
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    by_cases hab : a < b
    · rw [posIn_cons P l hab, h a le_rfl (by omega)]
      simp only [Bool.false_eq_true, if_false]
      rw [ih (by omega) (fun j h1 h2 => h j (by omega) (by omega))]
      congr 1; omega
    · rw [posIn_of_ge P l (by omega), posIn_of_ge P l (by omega)]

theorem posIn_at_first {P : Kind → Bool} {l : List Token} {a b : ℕ}
    (h : firstFrom P l a b < b) :
    posIn P l a b = firstFrom P l a b :: posIn P l (firstFrom P l a b + 1) b := by
  have hab : a ≤ b := by
    by_contra h'; rw [firstFrom_of_ge (by omega)] at h; omega
  rw [posIn_skip (le_firstFrom hab) (fun j h1 h2 => firstFrom_not h1 h2), posIn_cons P l h,
    firstFrom_hit h, if_pos rfl]

theorem filterMap_filter_eq {L : List ℕ} {P Q : ℕ → Bool} {β : Type} (F : ℕ → β)
    (hQP : ∀ i, Q i = true → P i = true) :
    (L.filter P).filterMap (fun i => if Q i then some (F i) else none) = (L.filter Q).map F := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hq : Q x = true
    · simp [hq, hQP x hq, ih]
    · by_cases hp : P x = true
      · simp [hq, hp, ih]
      · simp [hq, hp, ih]

theorem posIn_filterMap {P Q : Kind → Bool} {l : List Token} {a b : ℕ} {β : Type} (F : ℕ → β)
    (hQP : ∀ κ, Q κ = true → P κ = true) :
    (posIn P l a b).filterMap (fun i => if Q (kk l i) then some (F i) else none) =
      (posIn Q l a b).map F :=
  filterMap_filter_eq F fun i => hQP (kk l i)

theorem map_congr_posIn {P : Kind → Bool} {l : List Token} {a b : ℕ} {β : Type} {F G : ℕ → β}
    (h : ∀ i, a ≤ i → i < b → P (kk l i) = true → F i = G i) :
    (posIn P l a b).map F = (posIn P l a b).map G :=
  List.map_congr_left fun i hi => by
    obtain ⟨h1, h2, h3⟩ := mem_posIn.mp hi
    exact h i h1 h2 h3

/-! ### Digit runs as chunk bodies -/

variable {l : List Token}

/-- A chunk body cut at markers `P` ends at the digit run when the marker after the run is in
`P` (or the cut ends there). -/
theorem firstFrom_eq_digEnd {P : Kind → Bool} {m E : ℕ} (hP : ∀ κ, P κ = true → κ.IsMarker = true)
    (hm : m < l.length) (hdE : digEnd l m ≤ E)
    (hhit : digEnd l m < E → P (kk l (digEnd l m)) = true) :
    firstFrom P l (m + 1) E = digEnd l m := by
  apply firstFrom_eq_of (m_lt_digEnd_le m hm).1 hdE
  · intro j h1 h2
    have := not_marker_of_lt_digEnd (l := l) (m := m) (by omega) h2
    cases hPj : P (kk l j)
    · rfl
    · rw [hP _ hPj] at this; exact absurd this (by decide)
  · exact hhit

theorem top_isMarker : ∀ κ, IsTop κ = true → κ.IsMarker = true := by decide
theorem atomEnd_isMarker : ∀ κ, isAtomEndK κ = true → κ.IsMarker = true := by decide
theorem ruleK_isMarker : ∀ κ, isRuleK κ = true → κ.IsMarker = true := by decide
theorem symK_isMarker : ∀ κ, isSymK κ = true → κ.IsMarker = true := by decide

/-- No marker of a kind implying `IsMarker` lies inside a digit run. -/
theorem digEnd_le_firstFrom {Q : Kind → Bool} (hQ : ∀ κ, Q κ = true → κ.IsMarker = true)
    {a m : ℕ} (hml : m < l.length) (ham : a ≤ m + 1) (hm : ∀ j, a ≤ j → j ≤ m → Q (kk l j) = false) :
    digEnd l m ≤ firstFrom Q l a l.length := by
  by_contra hlt
  rw [not_le] at hlt
  have hfl : firstFrom Q l a l.length < l.length := lt_of_lt_of_le hlt (digEnd_le m)
  have hq := firstFrom_hit hfl
  have hge : a ≤ firstFrom Q l a l.length := le_firstFrom (by omega)
  by_cases hle : firstFrom Q l a l.length ≤ m
  · rw [hm _ hge hle] at hq; exact absurd hq (by decide)
  · have := not_marker_of_lt_digEnd (l := l) (m := m) (by omega) hlt
    rw [hQ _ hq] at this; exact absurd this (by decide)

section WithGrammar

variable (hg : GrammarOK l)
include hg

/-- The body of a chunk with marker `m`, cut at markers `P`, inside an enclosing chunk ending at
`E = firstFrom Q a n` (`a ≤ m + 1`, no `Q` in `[a, m]`), is the digit run of `m` provided every
marker that may follow `m` is in `P` or in `Q`. -/
theorem body_eq_digEnd {P Q : Kind → Bool} (hP : ∀ κ, P κ = true → κ.IsMarker = true)
    (hQ : ∀ κ, Q κ = true → κ.IsMarker = true) {a m : ℕ} (hm : m < l.length) (ham : a ≤ m + 1)
    (hmQ : ∀ j, a ≤ j → j ≤ m → Q (kk l j) = false)
    (hnext : ∀ κ, Kind.MarkerNext (kk l m).base κ = true → P κ = true ∨ Q κ = true) :
    firstFrom P l (m + 1) (firstFrom Q l a l.length) = digEnd l m := by
  have hdE := digEnd_le_firstFrom hQ hm ham hmQ
  apply firstFrom_eq_digEnd hP hm hdE
  intro hlt
  have hdn : digEnd l m < l.length := lt_of_lt_of_le hlt (firstFrom_le _ _ _ _)
  rcases hnext _ (g_after hg hdn) with h | h
  · exact h
  · exfalso
    have hge : a ≤ digEnd l m := by have := (m_lt_digEnd_le (l := l) m hm).1; omega
    have := firstFrom_not (b := l.length) hge hlt
    rw [h] at this; exact absurd this (by decide)

omit hg in
theorem firstFrom_skip' {P : Kind → Bool} {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (h : ∀ j, a ≤ j → j < c → P (kk l j) = false) : firstFrom P l a b = firstFrom P l c b := by
  apply firstFrom_eq_of (le_trans hac (le_firstFrom hcb)) (firstFrom_le _ _ _ _)
  · intro j h1 h2
    by_cases hj : j < c
    · exact h j h1 hj
    · exact firstFrom_not (by omega) h2
  · exact firstFrom_hit

end WithGrammar

/-! ### Kind facts -/

theorem mn_univ : ∀ κ, Kind.MarkerNext .univ κ = true → IsTop κ = true := by decide
theorem mn_ans : ∀ κ, Kind.MarkerNext .ans κ = true → IsTop κ = true := by decide
theorem mn_decl : ∀ κ, Kind.MarkerNext .decl κ = true → κ = .arity := by decide
theorem mn_arity : ∀ κ, Kind.MarkerNext .arity κ = true → IsTop κ = true := by decide
theorem mn_letter : ∀ κ, Kind.MarkerNext .letter κ = true → IsTop κ = true := by decide
theorem mn_rule : ∀ κ, Kind.MarkerNext .rule κ = true → isRuleK κ = true ∨ IsTop κ = true := by
  decide
theorem mn_head : ∀ κ, Kind.MarkerNext .head κ = true → isRuleK κ = true ∨ IsTop κ = true := by
  decide
theorem mn_eqAtom : ∀ κ, Kind.MarkerNext .eqAtom κ = true →
    isSymK κ = true ∨ isAtomEndK κ = true := by decide
theorem mn_sym : ∀ κ, isSymK κ = true → ∀ κ', Kind.MarkerNext κ κ' = true →
    isSymK κ' = true ∨ isAtomEndK κ' = true := by decide
theorem mn_relAtom : ∀ κ, Kind.MarkerNext .relAtom κ = true →
    (κ == .arg) = true ∨ isAtomEndK κ = true := by decide
theorem mn_arg : ∀ κ, Kind.MarkerNext .arg κ = true →
    (κ == .arg) = true ∨ isAtomEndK κ = true := by decide
theorem arity_isMarker : ∀ κ : Kind, (κ == .arity) = true → κ.IsMarker = true := by decide
theorem arg_isMarker : ∀ κ : Kind, (κ == .arg) = true → κ.IsMarker = true := by decide
theorem isMarker_base_eq : ∀ κ : Kind, κ.IsMarker = true → κ.base = κ := by decide

end FCD
