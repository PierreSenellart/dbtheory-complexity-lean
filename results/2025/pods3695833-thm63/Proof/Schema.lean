import Proof.Ultra

/-!
# The implicit schema of the proof of Theorem 6.3

An implicit representation is a CNF formula over the variables `x₁, …, xₙ` (`n ≥ 1`),
written as a binary word: every clause is a pair `(ps, qs)` of words of length `n`
(`ps j` : `x_j` occurs positively, `qs j` : `x_j` occurs negatively), the clauses are
written one after the other (`ps` then `qs`), and the word ends with the trailer
`false :: true^(n-1)`, which gives `n`.

As in the paper, `⟦φ⟧` consists of all `(α, 0)` for assignments `α`, and of `(α, 1)` for the
models `α` of `φ`. The element `(α, b)` is the word `(α ++ [b]).reverse`, whose path is
`α ++ [b]`.
-/

namespace Proof

open Problem

/-- A clause: the words of the positive and of the negative occurrences. -/
abbrev Clause := List Bool × List Bool

/-- The clauses, written one after the other. -/
def flat (cls : List Clause) : List Bool := cls.flatMap (fun c => c.1 ++ c.2)

/-- The word of a CNF formula with `n` variables. -/
def encode (n : ℕ) (cls : List Clause) : List Bool :=
  flat cls ++ false :: List.replicate (n - 1) true

/-- Well-formed formulas: at least one variable, and clauses of the right length. -/
def Valid (n : ℕ) (cls : List Clause) : Prop :=
  1 ≤ n ∧ ∀ c ∈ cls, c.1.length = n ∧ c.2.length = n

/-- The clause `c` is satisfied by the assignment `α`. -/
def clauseSat (c : Clause) (α : List Bool) : Bool :=
  (List.zipWith (fun p v => p && v) c.1 α).any id ||
    (List.zipWith (fun q v => q && !v) c.2 α).any id

/-- `α` satisfies every clause. -/
def modelB (cls : List Clause) (α : List Bool) : Bool := cls.all (fun c => clauseSat c α)

/-- The words of length `n`. -/
def words (n : ℕ) : Finset (List Bool) := (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

theorem mem_words {n : ℕ} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨fun i => w[i], List.ofFn_getElem⟩

theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The paths of the elements of `⟦φ⟧`. -/
def pathsOf (n : ℕ) (cls : List Clause) : Finset (List Bool) :=
  (words n).image (· ++ [false]) ∪ ((words n).filter (fun α => modelB cls α)).image (· ++ [true])

/-- `⟦φ⟧`. -/
def semOf (n : ℕ) (cls : List Clause) : Finset (List Bool) :=
  (pathsOf n cls).image List.reverse

theorem mem_pathsOf {n : ℕ} {cls : List Clause} {p : List Bool} :
    p ∈ pathsOf n cls ↔ ∃ α b, p = α ++ [b] ∧ α.length = n ∧ (b = true → modelB cls α) := by
  simp only [pathsOf, Finset.mem_union, Finset.mem_image, Finset.mem_filter, mem_words]
  constructor
  · rintro (⟨α, hα, rfl⟩ | ⟨α, ⟨hα, hm⟩, rfl⟩)
    · exact ⟨α, false, rfl, hα, by simp⟩
    · exact ⟨α, true, rfl, hα, fun _ => hm⟩
  · rintro ⟨α, b, rfl, hα, hm⟩
    cases b
    · exact Or.inl ⟨α, hα, rfl⟩
    · exact Or.inr ⟨α, ⟨hα, hm rfl⟩, rfl⟩

theorem mem_semOf {n : ℕ} {cls : List Clause} {e : List Bool} :
    e ∈ semOf n cls ↔ e.reverse ∈ pathsOf n cls := by
  simp only [semOf, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro h; exact ⟨e.reverse, h, by simp⟩

theorem semOf_path_length {n : ℕ} {cls : List Clause} :
    ∀ e ∈ semOf n cls, e.reverse.length = n + 1 := by
  intro e he
  obtain ⟨α, b, h, hα, _⟩ := mem_pathsOf.mp (mem_semOf.mp he)
  rw [h]; simp [hα]

theorem card_semOf (n : ℕ) (cls : List Clause) :
    (semOf n cls).card = 2 ^ n + ((words n).filter (fun α => modelB cls α)).card := by
  rw [semOf, Finset.card_image_of_injective _ List.reverse_injective, pathsOf,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (List.append_left_injective _),
      Finset.card_image_of_injective _ (List.append_left_injective _), card_words]
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
    rintro _ ⟨α, _, rfl⟩ β _ h
    have := congrArg List.getLast? h
    simp at this

theorem semOf_nonempty (n : ℕ) (cls : List Clause) : (semOf n cls).Nonempty :=
  ⟨(List.replicate n false ++ [false]).reverse, mem_semOf.mpr (by
    rw [List.reverse_reverse]
    exact mem_pathsOf.mpr ⟨_, false, rfl, by simp, by simp⟩)⟩

/-- There are more than `2 ^ n` elements iff the formula has a model. -/
theorem card_semOf_gt_iff (n : ℕ) (cls : List Clause) :
    2 ^ n + 1 ≤ (semOf n cls).card ↔ ∃ α, α.length = n ∧ modelB cls α = true := by
  rw [card_semOf, Nat.add_le_add_iff_left, Nat.one_le_iff_ne_zero, Ne,
    Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨α, hα⟩
    rw [Finset.mem_filter, mem_words] at hα
    exact ⟨α, hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨mem_words.mpr hα.1, hα.2⟩⟩

/-! ### Injectivity of the encoding -/

theorem flat_inj {n : ℕ} (hn : 1 ≤ n) : ∀ (cls cls' : List Clause),
    (∀ c ∈ cls, c.1.length = n ∧ c.2.length = n) →
    (∀ c ∈ cls', c.1.length = n ∧ c.2.length = n) → flat cls = flat cls' → cls = cls'
  | [], [], _, _, _ => rfl
  | [], c :: cls', _, h', heq => by
    have := congrArg List.length heq
    simp [flat, (h' c (by simp)).1] at this
    omega
  | c :: cls, [], h, _, heq => by
    have := congrArg List.length heq
    simp [flat, (h c (by simp)).1] at this
    omega
  | c :: cls, c' :: cls', h, h', heq => by
    simp only [flat, List.flatMap_cons] at heq
    have hc := h c (by simp)
    have hc' := h' c' (by simp)
    obtain ⟨h1, h2⟩ := List.append_inj heq (by simp [hc.1, hc.2, hc'.1, hc'.2])
    obtain ⟨h11, h12⟩ := List.append_inj h1 (by rw [hc.1, hc'.1])
    have := flat_inj hn cls cls' (fun x hx => h x (by simp [hx]))
      (fun x hx => h' x (by simp [hx])) h2
    rw [Prod.ext h11 h12, this]

theorem encode_reverse (n : ℕ) (cls : List Clause) :
    (encode n cls).reverse = List.replicate (n - 1) true ++ false :: (flat cls).reverse := by
  simp [encode]

theorem takeWhile_replicate_false (k : ℕ) (l : List Bool) :
    (List.replicate k true ++ false :: l).takeWhile (· = true) = List.replicate k true := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem encode_inj {n n' : ℕ} {cls cls' : List Clause} (h : Valid n cls) (h' : Valid n' cls')
    (heq : encode n cls = encode n' cls') : n = n' ∧ cls = cls' := by
  have hn : n = n' := by
    have := congrArg (fun l => (l.reverse.takeWhile (· = true)).length) heq
    simp only [encode_reverse, takeWhile_replicate_false, List.length_replicate] at this
    have := h.1; have := h'.1; omega
  subst hn
  refine ⟨rfl, flat_inj h.1 _ _ h.2 h'.2 ?_⟩
  unfold encode at heq
  exact List.append_cancel_right heq

/-! ### The schema -/

/-- The implicit representations: the words of well-formed formulas. -/
def reprs : Set (List Bool) := {I | ∃ n cls, Valid n cls ∧ encode n cls = I}

open Classical in
/-- `⟦·⟧`, read off the formula a word encodes. -/
noncomputable def sem (I : List Bool) : Finset (List Bool) :=
  if h : ∃ p : ℕ × List Clause, Valid p.1 p.2 ∧ encode p.1 p.2 = I then
    semOf h.choose.1 h.choose.2 else {[]}

theorem sem_encode {n : ℕ} {cls : List Clause} (h : Valid n cls) :
    sem (encode n cls) = semOf n cls := by
  have hex : ∃ p : ℕ × List Clause, Valid p.1 p.2 ∧ encode p.1 p.2 = encode n cls :=
    ⟨(n, cls), h, rfl⟩
  rw [sem, dif_pos hex]
  obtain ⟨h1, h2⟩ := encode_inj hex.choose_spec.1 h hex.choose_spec.2
  rw [h1, h2]

/-- The ball represented by an ID: the elements whose path starts with the ID. -/
noncomputable def idBall (I id : List Bool) : Finset (List Bool) := Bw (sem I) id

/-! ### Facts used by the algorithms -/

section Facts

variable {n : ℕ} {cls : List Clause}

theorem Bw_semOf_length {w : List Bool} (hne : (Bw (semOf n cls) w).Nonempty) :
    w.length ≤ n + 1 := by
  obtain ⟨e, he⟩ := hne
  rw [← semOf_path_length e (mem_Bw.mp he).1]
  exact (mem_Bw.mp he).2.length_le

theorem zeros_mem {w : List Bool} (hw : w.length ≤ n) (b : Bool) (hb : b = true → modelB cls w)
    (hbw : b = true → w.length = n) :
    (w ++ List.replicate (n - w.length) false ++ [b]).reverse ∈ Bw (semOf n cls) w := by
  refine mem_Bw.mpr ⟨mem_semOf.mpr ?_, ?_⟩
  · rw [List.reverse_reverse]
    refine mem_pathsOf.mpr ⟨_, b, rfl, by simp; omega, fun hb' => ?_⟩
    have := hbw hb'
    rw [show n - w.length = 0 by omega, List.replicate_zero, List.append_nil]
    exact hb hb'
  · rw [List.reverse_reverse, List.append_assoc]
    exact List.prefix_append _ _

/-- What Member outputs is in the ball. -/
theorem member_mem {w : List Bool} (hne : (Bw (semOf n cls) w).Nonempty) :
    List.replicate (n + 1 - w.length) false ++ w.reverse ∈ Bw (semOf n cls) w := by
  have hl := Bw_semOf_length hne
  rcases Nat.lt_or_ge w.length (n + 1) with h | h
  · have := zeros_mem (n := n) (cls := cls) (w := w) (by omega) false (by simp) (by simp)
    convert this using 1
    rw [List.reverse_append, List.reverse_append, List.reverse_replicate,
      show n + 1 - w.length = n - w.length + 1 by omega, List.replicate_succ]
    simp
  · have hw : w.length = n + 1 := by omega
    rw [hw, Nat.sub_self, List.replicate_zero, List.nil_append]
    obtain ⟨e, he⟩ := hne
    have hpre := (mem_Bw.mp he).2
    have heq : w = e.reverse := hpre.eq_of_length (by
      rw [semOf_path_length e (mem_Bw.mp he).1, hw])
    rw [show w.reverse = e by rw [heq, List.reverse_reverse]]
    exact he

/-- The children of a ball, as computed by Children: two children, or none. -/
def childrenOut (n : ℕ) (cls : List Clause) (id : List Bool) : List (List Bool) :=
  if id.length < n ∨ (id.length = n ∧ modelB cls id = true) then
    [id ++ [false], id ++ [true]] else []

theorem childrenOut_spec {w : List Bool} (hne : (Bw (semOf n cls) w).Nonempty) :
    ((childrenOut n cls w).map (Bw (semOf n cls))).Nodup ∧
      ∀ B', B' ∈ (childrenOut n cls w).map (Bw (semOf n cls)) ↔
        IsChildBall uD (semOf n cls) (Bw (semOf n cls) w) B' := by
  have hl := Bw_semOf_length hne
  unfold childrenOut
  split_ifs with h
  · have hb : ∀ b, (Bw (semOf n cls) (w ++ [b])).Nonempty := by
      intro b
      rcases h with h | ⟨h1, h2⟩
      · exact ⟨_, zeros_mem (w := w ++ [b]) (by simp; omega) false (by simp) (by simp)⟩
      · refine ⟨(w ++ [b]).reverse, mem_Bw.mpr ⟨mem_semOf.mpr ?_, by simp⟩⟩
        rw [List.reverse_reverse]
        exact mem_pathsOf.mpr ⟨w, b, rfl, h1, fun _ => h2⟩
    refine ⟨?_, fun B' => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
      intro heq
      obtain ⟨e, he⟩ := hb false
      rw [heq] at he
      have he' : e ∈ Bw (semOf n cls) (w ++ [!true]) := by
        rw [← heq] at he; simpa using he
      exact Bw_disjoint he he'
    · rw [isChildBall_iff_of_two semOf_path_length (hb false) (hb true)]
      simp
  · refine ⟨by simp, fun B' => ?_⟩
    simp only [List.map_nil, List.not_mem_nil, false_iff]
    apply not_isChildBall_of_card_le_one
    rw [Finset.card_le_one]
    intro a ha b hb
    have hpa := (mem_Bw.mp ha).2
    have hpb := (mem_Bw.mp hb).2
    obtain ⟨α, c, hα, hαl, hαm⟩ := mem_pathsOf.mp (mem_semOf.mp (mem_Bw.mp ha).1)
    obtain ⟨β, d, hβ, hβl, hβm⟩ := mem_pathsOf.mp (mem_semOf.mp (mem_Bw.mp hb).1)
    push_neg at h
    have hwn : n ≤ w.length := h.1
    -- both paths have `w` as a prefix and length `n + 1`
    have key : ∀ (e : List Bool) (γ : List Bool) (g : Bool), w <+: e.reverse →
        e.reverse = γ ++ [g] → γ.length = n → (g = true → modelB cls γ) →
        e.reverse = w ++ List.drop w.length e.reverse ∧ (w.length = n → g = false ∧ γ = w) := by
      intro e γ g hp he hγ hg
      refine ⟨(List.prefix_iff_eq_append.mp hp).symm, fun hwl => ?_⟩
      have : γ = w := by
        have h1 : w <+: γ ++ [g] := he ▸ hp
        rcases List.prefix_concat_iff.mp h1 with h2 | h2
        · have := congrArg List.length h2; simp at this; omega
        · exact (h2.eq_of_length (by omega)).symm
      subst this
      refine ⟨?_, rfl⟩
      cases g
      · rfl
      · have := h.2 hwl; rw [hg rfl] at this; exact absurd this (by simp)
    apply List.reverse_injective
    rcases Nat.lt_or_ge n w.length with hlt | hle
    · -- `w` is a whole path
      have ha' : a.reverse = w := (hpa.eq_of_length (by
        rw [hα]; simp [hαl]; omega)).symm
      have hb' : b.reverse = w := (hpb.eq_of_length (by
        rw [hβ]; simp [hβl]; omega)).symm
      rw [ha', hb']
    · have hwl : w.length = n := by omega
      obtain ⟨_, hc⟩ := key a α c hpa hα hαl hαm
      obtain ⟨_, hd⟩ := key b β d hpb hβ hβl hβm
      obtain ⟨rfl, rfl⟩ := hc hwl
      obtain ⟨rfl, rfl⟩ := hd hwl
      rw [hα, hβ]

end Facts

end Proof
