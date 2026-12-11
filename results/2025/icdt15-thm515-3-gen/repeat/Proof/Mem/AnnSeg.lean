import Proof.Mem.Ann

/-!
# Segmentations of the annotated encoding
-/

set_option linter.unusedSimpArgs false

namespace Mem

open Spec

/-! ### Elements -/

theorem numToks_shape (k : Kind) (c : Ctx) (n : ℕ) :
    ∃ b rest, numToks k c n = Tok.lead k c b :: rest ∧ ∀ t ∈ rest, ∃ b', t = Tok.bit k c b' := by
  unfold numToks
  split
  · exact ⟨false, [], rfl, by simp⟩
  · refine ⟨true, _, rfl, ?_⟩
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨b, -, rfl⟩ := ht
    exact ⟨b, rfl⟩

theorem mem_numA {k : Kind} {c : Ctx} {n i : ℕ} {l : Loc} {e : Ann} (h : e ∈ numA k c n i l) :
    e.blk = i ∧ e.loc = l ∧ e.val = n ∧ ∃ b, e.tok = Tok.lead k c b ∨ e.tok = Tok.bit k c b := by
  simp only [numA, List.mem_mapIdx] at h
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨b, rest, he, hr⟩ := numToks_shape k c n
  simp only [he]
  cases d with
  | zero => exact ⟨b, Or.inl rfl⟩
  | succ d =>
    obtain ⟨b', hb'⟩ := hr _ (List.getElem_mem (by simp [he] at hd; omega))
    exact ⟨b', Or.inr (by simpa using hb')⟩

theorem mem_tupA {k : Kind} {i : ℕ} : ∀ {j : ℕ} {t : List ℕ} {e : Ann}, e ∈ tupA k i j t →
    e.blk = i ∧ (∃ j', j ≤ j' ∧ e.loc = .tup j') ∧ ∃ b, e.tok = Tok.lead k .tup b ∨ e.tok = Tok.bit k .tup b
  | _, [], _, h => by simp [tupA] at h
  | j, n :: t, e, h => by
    simp only [tupA, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2, -, h3⟩ := mem_numA h
      exact ⟨h1, ⟨j, le_rfl, h2⟩, h3⟩
    · obtain ⟨h1, ⟨j', hj', h2⟩, h3⟩ := mem_tupA h
      exact ⟨h1, ⟨j', by omega, h2⟩, h3⟩

theorem mem_argA {k : Kind} {i a : ℕ} : ∀ {m : ℕ} {t : List ℕ} {e : Ann}, e ∈ argA k i a m t →
    e.blk = i ∧ (∃ m', m ≤ m' ∧ e.loc = .arg a m') ∧ ∃ b, e.tok = Tok.lead k .arg b ∨ e.tok = Tok.bit k .arg b
  | _, [], _, h => by simp [argA] at h
  | m, n :: t, e, h => by
    simp only [argA, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2, -, h3⟩ := mem_numA h
      exact ⟨h1, ⟨m, le_rfl, h2⟩, h3⟩
    · obtain ⟨h1, ⟨m', hm', h2⟩, h3⟩ := mem_argA h
      exact ⟨h1, ⟨m', by omega, h2⟩, h3⟩

theorem mem_atomA {k : Kind} {i a : ℕ} {at' : Problem.Atom} {e : Ann} (h : e ∈ atomA k i a at') :
    e.blk = i ∧ (e.loc = .sym a ∨ ∃ m, e.loc = .arg a m) ∧
      ((∃ b, e.tok = Tok.lead k .sym b ∨ e.tok = Tok.bit k .sym b) ∨
        ∃ b, e.tok = Tok.lead k .arg b ∨ e.tok = Tok.bit k .arg b) := by
  simp only [atomA, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨h1, h2, -, h3⟩ := mem_numA h
    exact ⟨h1, Or.inl h2, Or.inl h3⟩
  · obtain ⟨h1, ⟨m', -, h2⟩, h3⟩ := mem_argA h
    exact ⟨h1, Or.inr ⟨m', h2⟩, Or.inr h3⟩

theorem mem_atomsA {k : Kind} {i : ℕ} : ∀ {a : ℕ} {ats : List Problem.Atom} {e : Ann},
    e ∈ atomsA k i a ats → e.blk = i ∧ ∃ a', a ≤ a' ∧ (e.loc = .sym a' ∨ ∃ m, e.loc = .arg a' m) ∧
      ((∃ b, e.tok = Tok.lead k .sym b ∨ e.tok = Tok.bit k .sym b) ∨
        ∃ b, e.tok = Tok.lead k .arg b ∨ e.tok = Tok.bit k .arg b)
  | _, [], _, h => by simp [atomsA] at h
  | a, at' :: ats, e, h => by
    simp only [atomsA, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := mem_atomA h
      exact ⟨h1, a, le_rfl, h2, h3⟩
    · obtain ⟨h1, a', ha', h2, h3⟩ := mem_atomsA h
      exact ⟨h1, a', by omega, h2, h3⟩

theorem mem_blocksA : ∀ {i : ℕ} {bs : List (Kind × Block)} {e : Ann}, e ∈ blocksA i bs → i ≤ e.blk
  | _, [], _, h => by simp [blocksA] at h
  | i, kb :: bs, e, h => by
    simp only [blocksA, blockA, List.mem_append, List.mem_cons] at h
    rcases h with (rfl | h | h) | h
    · simp [headA]
    · exact (mem_tupA h).1.ge
    · exact (mem_atomsA h).1.ge
    · have := mem_blocksA h; omega

/-! ### The segmentations -/

def blocksSB : ℕ → List (Kind × Block) → List (List Ann)
  | _, [] => []
  | i, kb :: bs => blockA i kb :: blocksSB (i + 1) bs

def atomSegs (k : Kind) (i : ℕ) : ℕ → List Problem.Atom → List (List Ann)
  | _, [] => []
  | a, at' :: ats => atomA k i a at' :: atomSegs k i (a + 1) ats

def blocksSA : ℕ → List (Kind × Block) → List (List Ann)
  | _, [] => []
  | i, kb :: bs => ((headA kb.1 i :: tupA kb.1 i 0 kb.2.1) :: atomSegs kb.1 i 0 kb.2.2) ++
      blocksSA (i + 1) bs

def tupSegs (k : Kind) (i : ℕ) : ℕ → List ℕ → List (List Ann)
  | _, [] => []
  | j, n :: t => numA k .tup n i (.tup j) :: tupSegs k i (j + 1) t

def argSegs (k : Kind) (i a : ℕ) : ℕ → List ℕ → List (List Ann)
  | _, [] => []
  | m, n :: t => numA k .arg n i (.arg a m) :: argSegs k i a (m + 1) t

def atomNSegs (k : Kind) (i : ℕ) : ℕ → List Problem.Atom → List (List Ann)
  | _, [] => []
  | a, at' :: ats => (numA k .sym at'.1 i (.sym a) :: argSegs k i a 0 at'.2) ++
      atomNSegs k i (a + 1) ats

def blocksSN : ℕ → List (Kind × Block) → List (List Ann)
  | _, [] => []
  | i, kb :: bs => ([headA kb.1 i] :: (tupSegs kb.1 i 0 kb.2.1 ++ atomNSegs kb.1 i 0 kb.2.2)) ++
      blocksSN (i + 1) bs

theorem blocksSB_flatten : ∀ i bs, (blocksSB i bs).flatten = blocksA i bs
  | _, [] => rfl
  | i, kb :: bs => by simp [blocksSB, blocksA, blocksSB_flatten (i + 1) bs]

theorem atomSegs_flatten (k : Kind) (i : ℕ) : ∀ a ats, (atomSegs k i a ats).flatten = atomsA k i a ats
  | _, [] => rfl
  | a, at' :: ats => by simp [atomSegs, atomsA, atomSegs_flatten k i (a + 1) ats]

theorem blocksSA_flatten : ∀ i bs, (blocksSA i bs).flatten = blocksA i bs
  | _, [] => rfl
  | i, kb :: bs => by
    simp [blocksSA, blocksA, blockA, atomSegs_flatten, blocksSA_flatten (i + 1) bs]

theorem tupSegs_flatten (k : Kind) (i : ℕ) : ∀ j t, (tupSegs k i j t).flatten = tupA k i j t
  | _, [] => rfl
  | j, n :: t => by simp [tupSegs, tupA, tupSegs_flatten k i (j + 1) t]

theorem argSegs_flatten (k : Kind) (i a : ℕ) : ∀ m t, (argSegs k i a m t).flatten = argA k i a m t
  | _, [] => rfl
  | m, n :: t => by simp [argSegs, argA, argSegs_flatten k i a (m + 1) t]

theorem atomNSegs_flatten (k : Kind) (i : ℕ) : ∀ a ats,
    (atomNSegs k i a ats).flatten = atomsA k i a ats
  | _, [] => rfl
  | a, at' :: ats => by
    simp [atomNSegs, atomsA, atomA, argSegs_flatten, atomNSegs_flatten k i (a + 1) ats]

theorem blocksSN_flatten : ∀ i bs, (blocksSN i bs).flatten = blocksA i bs
  | _, [] => rfl
  | i, kb :: bs => by
    simp [blocksSN, blocksA, blockA, tupSegs_flatten, atomNSegs_flatten, blocksSN_flatten (i + 1) bs]

end Mem

namespace Mem

open Spec

/-! ### Segment properties -/

theorem numA_shape (k : Kind) (c : Ctx) (n i : ℕ) (l : Loc) :
    ∃ b rest, numA k c n i l = ⟨Tok.lead k c b, i, l, 0, n⟩ :: rest ∧
      ∀ e ∈ rest, ∃ b', e.tok = Tok.bit k c b' := by
  obtain ⟨b, rest, he, hr⟩ := numToks_shape k c n
  refine ⟨b, rest.mapIdx fun d t => ⟨t, i, l, d + 1, n⟩, ?_, ?_⟩
  · simp only [numA, he, List.mapIdx_cons]
  · intro e he'
    simp only [List.mem_mapIdx] at he'
    obtain ⟨d, hd, rfl⟩ := he'
    exact hr _ (List.getElem_mem _)

theorem nodup_of_disj {segs : List (List Ann)} {β : Type} {sid : Ann → β}
    (hne : ∀ s ∈ segs, s ≠ [])
    (h : segs.Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s', sid e ≠ sid e') :
    (segs.map fun s => s.head?.map sid).Pairwise (· ≠ ·) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ h
  intro s s' hs hs' hd
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hne s hs)
  obtain ⟨a', l', rfl⟩ := List.exists_cons_of_ne_nil (hne s' hs')
  simpa using hd a (List.mem_cons_self ..) a' (List.mem_cons_self ..)

theorem blockA_blk {i : ℕ} {kb : Kind × Block} {e : Ann} (he : e ∈ blockA i kb) : e.blk = i := by
  simp only [blockA, List.mem_cons, List.mem_append] at he
  rcases he with rfl | he | he
  · rfl
  · exact (mem_tupA he).1
  · exact (mem_atomsA he).1

theorem segsB (i : ℕ) (bs : List (Kind × Block)) : Segs (blocksSB i bs) startB Ann.blk := by
  have hdisj : ∀ i bs, (blocksSB i bs).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s', e.blk ≠ e'.blk := by
    intro i bs
    induction bs generalizing i with
    | nil => simp [blocksSB]
    | cons kb bs ih =>
      rw [blocksSB, List.pairwise_cons]
      refine ⟨fun s hs e he e' he' => ?_, ih (i + 1)⟩
      have : e' ∈ blocksA (i + 1) bs := by
        rw [← blocksSB_flatten]; exact List.mem_flatten.mpr ⟨s, hs, he'⟩
      have := mem_blocksA this
      rw [blockA_blk he]; omega
  have hall : ∀ i bs, ∀ s ∈ blocksSB i bs, ∃ i' kb, s = blockA i' kb := by
    intro i bs
    induction bs generalizing i with
    | nil => simp [blocksSB]
    | cons kb bs ih =>
      intro s hs
      simp only [blocksSB, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨i, kb, rfl⟩
      · exact ih (i + 1) s hs
  refine ⟨?_, ?_, nodup_of_disj ?_ (hdisj i bs)⟩
  · intro s hs
    obtain ⟨i', kb, rfl⟩ := hall i bs s hs
    refine ⟨_, _, rfl, by simp [startB, headA, isHd], ?_⟩
    intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · obtain ⟨-, -, b, hb | hb⟩ := mem_tupA he <;> simp [startB, hb, isHd]
    · obtain ⟨-, -, -, -, (⟨b, hb | hb⟩ | ⟨b, hb | hb⟩)⟩ := mem_atomsA he <;>
        simp [startB, hb, isHd]
  · intro s hs e he e' he'
    obtain ⟨i', kb, rfl⟩ := hall i bs s hs
    rw [blockA_blk he, blockA_blk he']
  · intro s hs
    obtain ⟨i', kb, rfl⟩ := hall i bs s hs
    simp [blockA]

theorem mem_flat {segs : List (List Ann)} {s : List Ann} (hs : s ∈ segs) {e : Ann} (he : e ∈ s) :
    e ∈ segs.flatten := List.mem_flatten.mpr ⟨s, hs, he⟩

theorem not_start_tup {k : Kind} {b : Bool} :
    (isHd (Tok.lead k .tup b) || isSymLd (Tok.lead k .tup b)) = false ∧
    (isHd (Tok.bit k .tup b) || isSymLd (Tok.bit k .tup b)) = false := by
  simp [isHd, isSymLd]

theorem segsA (i : ℕ) (bs : List (Kind × Block)) :
    Segs (blocksSA i bs) startA (fun e => (e.blk, e.loc.aid)) := by
  -- the segments
  have hallA : ∀ k i a ats, ∀ s ∈ atomSegs k i a ats, ∃ a' at', s = atomA k i a' at' := by
    intro k i a ats
    induction ats generalizing a with
    | nil => simp [atomSegs]
    | cons at' ats ih =>
      intro s hs
      simp only [atomSegs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨a, at', rfl⟩
      · exact ih (a + 1) s hs
  have hall : ∀ i bs, ∀ s ∈ blocksSA i bs, (∃ k i' t, s = headA k i' :: tupA k i' 0 t) ∨
      (∃ k i' a at', s = atomA k i' a at') := by
    intro i bs
    induction bs generalizing i with
    | nil => simp [blocksSA]
    | cons kb bs ih =>
      intro s hs
      simp only [blocksSA, List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hs) | hs
      · exact Or.inl ⟨_, _, _, rfl⟩
      · obtain ⟨a', at', rfl⟩ := hallA _ _ _ _ s hs; exact Or.inr ⟨_, _, _, _, rfl⟩
      · exact ih (i + 1) s hs
  have hdisjA : ∀ k i a ats, (atomSegs k i a ats).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s',
      (e.blk, e.loc.aid) ≠ (e'.blk, e'.loc.aid) := by
    intro k i a ats
    induction ats generalizing a with
    | nil => simp [atomSegs]
    | cons at' ats ih =>
      rw [atomSegs, List.pairwise_cons]
      refine ⟨fun s hs e he e' he' => ?_, ih (a + 1)⟩
      have h1 := mem_atomA he
      have h2 := mem_atomsA (k := k) (i := i) (a := a + 1) (ats := ats)
        (by rw [← atomSegs_flatten]; exact mem_flat hs he')
      obtain ⟨-, a', ha', hl', -⟩ := h2
      intro heq
      simp only [Prod.mk.injEq] at heq
      rcases h1.2.1 with hl | ⟨m, hl⟩ <;> rcases hl' with hl' | ⟨m', hl'⟩ <;>
        simp [hl, hl', Loc.aid] at heq <;> omega
  have hdisj : ∀ i bs, (blocksSA i bs).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s',
      (e.blk, e.loc.aid) ≠ (e'.blk, e'.loc.aid) := by
    intro i bs
    induction bs generalizing i with
    | nil => simp [blocksSA]
    | cons kb bs ih =>
      rw [blocksSA, List.pairwise_append]
      refine ⟨?_, ih (i + 1), ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun s hs e he e' he' => ?_, hdisjA _ _ _ _⟩
        have h2 := mem_atomsA (k := kb.1) (i := i) (a := 0) (ats := kb.2.2)
          (by rw [← atomSegs_flatten]; exact mem_flat hs he')
        obtain ⟨-, a', -, hl', -⟩ := h2
        have hl : e.loc.aid = 0 := by
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · rfl
          · obtain ⟨-, ⟨j', -, hj⟩, -⟩ := mem_tupA he; simp [hj, Loc.aid]
        intro heq
        simp only [Prod.mk.injEq] at heq
        have h2 := heq.2
        rw [hl] at h2
        rcases hl' with hl' | ⟨m, hl'⟩ <;> rw [hl'] at h2 <;> simp [Loc.aid] at h2
      · intro s hs s' hs' e he e' he'
        have hb : e.blk = i := by
          have : e ∈ blockA i kb := by
            simp only [blockA]
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · simp only [List.mem_cons] at he
              rcases he with rfl | he
              · simp
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ he)
            · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
              rw [← atomSegs_flatten]; exact mem_flat hs he
          exact blockA_blk this
        have : e' ∈ blocksA (i + 1) bs := by rw [← blocksSA_flatten]; exact mem_flat hs' he'
        have := mem_blocksA this
        intro heq; simp only [Prod.mk.injEq] at heq; omega
  refine ⟨?_, ?_, nodup_of_disj ?_ (hdisj i bs)⟩
  · intro s hs
    rcases hall i bs s hs with ⟨k, i', t, rfl⟩ | ⟨k, i', a, at', rfl⟩
    · refine ⟨_, _, rfl, by simp [startA, headA, isHd], ?_⟩
      intro e he
      obtain ⟨-, -, b, hb | hb⟩ := mem_tupA he <;> simp [startA, hb, isHd, isSymLd]
    · obtain ⟨b, rest, hr, hrest⟩ := numA_shape k .sym at'.1 i' (.sym a)
      refine ⟨⟨Tok.lead k .sym b, i', .sym a, 0, at'.1⟩, rest ++ argA k i' a 0 at'.2,
        by simp [atomA, hr], by simp [startA, isSymLd], ?_⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨b', hb'⟩ := hrest e he; simp [startA, hb', isHd, isSymLd]
      · obtain ⟨-, -, b', hb' | hb'⟩ := mem_argA he <;> simp [startA, hb', isHd, isSymLd]
  · intro s hs e he e' he'
    rcases hall i bs s hs with ⟨k, i', t, rfl⟩ | ⟨k, i', a, at', rfl⟩
    · have key : ∀ e ∈ headA k i' :: tupA k i' 0 t, (e.blk, e.loc.aid) = (i', 0) := by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · obtain ⟨h1, ⟨j', -, hj⟩, -⟩ := mem_tupA he; simp [h1, hj, Loc.aid]
      rw [key e he, key e' he']
    · have key : ∀ e ∈ atomA k i' a at', (e.blk, e.loc.aid) = (i', a + 1) := by
        intro e he
        obtain ⟨h1, hl | ⟨m, hl⟩, -⟩ := mem_atomA he <;> simp [h1, hl, Loc.aid]
      rw [key e he, key e' he']
  · intro s hs
    rcases hall i bs s hs with ⟨k, i', t, rfl⟩ | ⟨k, i', a, at', rfl⟩
    · simp
    · obtain ⟨b, rest, hr, -⟩ := numA_shape k .sym at'.1 i' (.sym a)
      simp [atomA, hr]

theorem segsN (i : ℕ) (bs : List (Kind × Block)) :
    Segs (blocksSN i bs) startN (fun e => (e.blk, e.loc)) := by
  -- the shapes of the segments
  have hallT : ∀ k i j t, ∀ s ∈ tupSegs k i j t, ∃ c n l, s = numA k c n i l := by
    intro k i j t
    induction t generalizing j with
    | nil => simp [tupSegs]
    | cons n t ih =>
      intro s hs
      simp only [tupSegs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨_, _, _, rfl⟩
      · exact ih (j + 1) s hs
  have hallR : ∀ k i a m t, ∀ s ∈ argSegs k i a m t, ∃ c n l, s = numA k c n i l := by
    intro k i a m t
    induction t generalizing m with
    | nil => simp [argSegs]
    | cons n t ih =>
      intro s hs
      simp only [argSegs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨_, _, _, rfl⟩
      · exact ih (m + 1) s hs
  have hallA : ∀ k i a ats, ∀ s ∈ atomNSegs k i a ats, ∃ c n l, s = numA k c n i l := by
    intro k i a ats
    induction ats generalizing a with
    | nil => simp [atomNSegs]
    | cons at' ats ih =>
      intro s hs
      simp only [atomNSegs, List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hs) | hs
      · exact ⟨_, _, _, rfl⟩
      · exact hallR _ _ _ _ _ s hs
      · exact ih (a + 1) s hs
  have hall : ∀ i bs, ∀ s ∈ blocksSN i bs, (∃ k i', s = [headA k i']) ∨
      (∃ k c n i' l, s = numA k c n i' l) := by
    intro i bs
    induction bs generalizing i with
    | nil => simp [blocksSN]
    | cons kb bs ih =>
      intro s hs
      simp only [blocksSN, List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hs | hs) | hs
      · exact Or.inl ⟨_, _, rfl⟩
      · obtain ⟨c, n, l, rfl⟩ := hallT _ _ _ _ s hs; exact Or.inr ⟨_, _, _, _, _, rfl⟩
      · obtain ⟨c, n, l, rfl⟩ := hallA _ _ _ _ s hs; exact Or.inr ⟨_, _, _, _, _, rfl⟩
      · exact ih (i + 1) s hs
  -- disjointness
  have hdT : ∀ k i j t, (tupSegs k i j t).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s',
      (e.blk, e.loc) ≠ (e'.blk, e'.loc) := by
    intro k i j t
    induction t generalizing j with
    | nil => simp [tupSegs]
    | cons n t ih =>
      rw [tupSegs, List.pairwise_cons]
      refine ⟨fun s hs e he e' he' => ?_, ih (j + 1)⟩
      obtain ⟨-, hl, -⟩ := mem_numA he
      obtain ⟨-, ⟨j', hj', hl'⟩, -⟩ := mem_tupA (k := k) (i := i) (j := j + 1) (t := t)
        (by rw [← tupSegs_flatten]; exact mem_flat hs he')
      intro heq; simp only [Prod.mk.injEq, hl, hl', Loc.tup.injEq] at heq; omega
  have hdR : ∀ k i a m t, (argSegs k i a m t).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s',
      (e.blk, e.loc) ≠ (e'.blk, e'.loc) := by
    intro k i a m t
    induction t generalizing m with
    | nil => simp [argSegs]
    | cons n t ih =>
      rw [argSegs, List.pairwise_cons]
      refine ⟨fun s hs e he e' he' => ?_, ih (m + 1)⟩
      obtain ⟨-, hl, -⟩ := mem_numA he
      obtain ⟨-, ⟨m', hm', hl'⟩, -⟩ := mem_argA (k := k) (i := i) (a := a) (m := m + 1) (t := t)
        (by rw [← argSegs_flatten]; exact mem_flat hs he')
      intro heq; simp only [Prod.mk.injEq, hl, hl', Loc.arg.injEq] at heq; omega
  have hdA : ∀ k i a ats, (atomNSegs k i a ats).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s',
      (e.blk, e.loc) ≠ (e'.blk, e'.loc) := by
    intro k i a ats
    induction ats generalizing a with
    | nil => simp [atomNSegs]
    | cons at' ats ih =>
      rw [atomNSegs, List.pairwise_append, List.pairwise_cons]
      refine ⟨⟨fun s hs e he e' he' => ?_, hdR _ _ _ _ _⟩, ih (a + 1), ?_⟩
      · obtain ⟨-, hl, -⟩ := mem_numA he
        obtain ⟨-, ⟨m', -, hl'⟩, -⟩ := mem_argA (k := k) (i := i) (a := a) (m := 0) (t := at'.2)
          (by rw [← argSegs_flatten]; exact mem_flat hs he')
        intro heq; simp only [Prod.mk.injEq, hl, hl', reduceCtorEq, and_false] at heq
      · intro s hs s' hs' e he e' he'
        have hl : e.loc = .sym a ∨ ∃ m, e.loc = .arg a m := by
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact Or.inl (mem_numA he).2.1
          · obtain ⟨-, ⟨m', -, hl⟩, -⟩ := mem_argA (k := k) (i := i) (a := a) (m := 0)
              (t := at'.2) (by rw [← argSegs_flatten]; exact mem_flat hs he)
            exact Or.inr ⟨m', hl⟩
        obtain ⟨-, a', ha', hl', -⟩ := mem_atomsA (k := k) (i := i) (a := a + 1) (ats := ats)
          (by rw [← atomNSegs_flatten]; exact mem_flat hs' he')
        intro heq
        simp only [Prod.mk.injEq] at heq
        have h2 := heq.2
        rcases hl with hl | ⟨m, hl⟩ <;> rcases hl' with hl' | ⟨m', hl'⟩ <;> rw [hl, hl'] at h2 <;>
          simp at h2 <;> omega
  have hdisj : ∀ i bs, (blocksSN i bs).Pairwise fun s s' => ∀ e ∈ s, ∀ e' ∈ s',
      (e.blk, e.loc) ≠ (e'.blk, e'.loc) := by
    intro i bs
    induction bs generalizing i with
    | nil => simp [blocksSN]
    | cons kb bs ih =>
      rw [blocksSN, List.pairwise_append, List.pairwise_cons, List.pairwise_append]
      refine ⟨⟨?_, hdT _ _ _ _, hdA _ _ _ _, ?_⟩, ih (i + 1), ?_⟩
      · intro s hs e he e' he'
        simp only [List.mem_singleton] at he; subst he
        have : e' ∈ tupA kb.1 i 0 kb.2.1 ∨ e' ∈ atomsA kb.1 i 0 kb.2.2 := by
          rcases List.mem_append.mp hs with hs | hs
          · left; rw [← tupSegs_flatten]; exact mem_flat hs he'
          · right; rw [← atomNSegs_flatten]; exact mem_flat hs he'
        intro heq
        simp only [Prod.mk.injEq, headA] at heq
        rcases this with h | h
        · obtain ⟨-, ⟨j', -, hl⟩, -⟩ := mem_tupA h; rw [hl] at heq; simp at heq
        · obtain ⟨-, a', -, hl | ⟨m, hl⟩, -⟩ := mem_atomsA h <;> rw [hl] at heq <;> simp at heq
      · intro s hs s' hs' e he e' he'
        obtain ⟨-, ⟨j', -, hl⟩, -⟩ := mem_tupA (k := kb.1) (i := i) (j := 0) (t := kb.2.1)
          (by rw [← tupSegs_flatten]; exact mem_flat hs he)
        obtain ⟨-, a', -, hl' | ⟨m, hl'⟩, -⟩ := mem_atomsA (k := kb.1) (i := i) (a := 0)
          (ats := kb.2.2) (by rw [← atomNSegs_flatten]; exact mem_flat hs' he') <;>
          (intro heq; simp only [Prod.mk.injEq] at heq; rw [hl, hl'] at heq; simp at heq)
      · intro s hs s' hs' e he e' he'
        have hb : e.blk = i := by
          apply blockA_blk (kb := kb)
          have hb : blockA i kb = ([headA kb.1 i] :: (tupSegs kb.1 i 0 kb.2.1 ++
              atomNSegs kb.1 i 0 kb.2.2)).flatten := by
            simp [blockA, tupSegs_flatten, atomNSegs_flatten]
          rw [hb]
          exact mem_flat hs he
        have : e' ∈ blocksA (i + 1) bs := by rw [← blocksSN_flatten]; exact mem_flat hs' he'
        have := mem_blocksA this
        intro heq; simp only [Prod.mk.injEq] at heq; omega
  refine ⟨?_, ?_, nodup_of_disj ?_ (hdisj i bs)⟩
  · intro s hs
    rcases hall i bs s hs with ⟨k, i', rfl⟩ | ⟨k, c, n, i', l, rfl⟩
    · exact ⟨_, [], rfl, by simp [startN, headA, isHd], by simp⟩
    · obtain ⟨b, rest, hr, hrest⟩ := numA_shape k c n i' l
      refine ⟨_, rest, hr, by simp [startN, isLd], ?_⟩
      intro e he
      obtain ⟨b', hb'⟩ := hrest e he
      simp [startN, hb', isHd, isLd]
  · intro s hs e he e' he'
    rcases hall i bs s hs with ⟨k, i', rfl⟩ | ⟨k, c, n, i', l, rfl⟩
    · simp only [List.mem_singleton] at he he'; rw [he, he']
    · obtain ⟨h1, h2, -⟩ := mem_numA he
      obtain ⟨h1', h2', -⟩ := mem_numA he'
      rw [h1, h2, h1', h2']
  · intro s hs
    rcases hall i bs s hs with ⟨k, i', rfl⟩ | ⟨k, c, n, i', l, rfl⟩
    · simp
    · obtain ⟨b, rest, hr, -⟩ := numA_shape k c n i' l
      simp [hr]

end Mem
