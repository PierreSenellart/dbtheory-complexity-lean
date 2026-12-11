import Proof.Comb

/-! # Answers and balls of the constructed database -/

open Cslib.Logic.PL Cslib.Complexity

namespace Thm61

variable {φ : CNF ℕ}

theorem tup_length (occs : List Occ) (o : Occ) : (tup occs o).length = 3 := rfl

theorem mem_facts {t : Problem.Tuple} : t ∈ facts φ ↔
    (t.1 = 0 ∧ ∃ o ∈ occurrences φ, t.2 = tup (occurrences φ) o) ∨
    (t.1 = 1 ∧ ∃ o ∈ occurrences φ, ∃ v ∈ tup (occurrences φ) o, t.2 = [v]) := by
  obtain ⟨n, l⟩ := t
  simp only [facts, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq]
  constructor
  · rintro (⟨o, ho, rfl, rfl⟩ | ⟨v, ⟨o, ho, hv⟩, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, o, ho, rfl⟩
    · exact Or.inr ⟨rfl, o, ho, v, hv, rfl⟩
  · rintro (⟨rfl, o, ho, rfl⟩ | ⟨rfl, o, ho, v, hv, rfl⟩)
    · exact Or.inl ⟨o, ho, rfl, rfl⟩
    · exact Or.inr ⟨v, ⟨o, ho, hv⟩, rfl, rfl⟩

theorem facts_isOver (φ : CNF ℕ) : Problem.Database.IsOver (facts φ).toFinset schema := by
  intro t ht
  rw [List.mem_toFinset, mem_facts] at ht
  rcases ht with ⟨h1, o, -, h2⟩ | ⟨h1, o, -, v, -, h2⟩
  · simp [schema, h1, h2, tup_length]
  · simp [schema, h1, h2]

/-- Homomorphisms of `query`: the body atoms are mapped into the database. -/
theorem isHom_iff (D : Problem.Database) (h : ℕ → ℕ) :
    query.IsHom D h ↔ (0, [h 0, h 1, h 2]) ∈ D ∧ (1, [h 0]) ∈ D ∧ (1, [h 1]) ∈ D ∧
      (1, [h 2]) ∈ D := by
  simp [Problem.CQ.IsHom, query]

theorem head_map (h : ℕ → ℕ) : query.head.map h = [h 0, h 1, h 2] := rfl

theorem answers_eq (φ : CNF ℕ) :
    query.answers (facts φ).toFinset =
      {a | ∃ o ∈ occurrences φ, a = tup (occurrences φ) o} := by
  ext a
  simp only [Problem.CQ.answers, Set.mem_ofPred_eq, isHom_iff, head_map, List.mem_toFinset]
  constructor
  · rintro ⟨h, ⟨h0, -⟩, rfl⟩
    rw [mem_facts] at h0
    rcases h0 with ⟨-, o, ho, he⟩ | ⟨h1, -⟩
    · exact ⟨o, ho, he⟩
    · simp at h1
  · rintro ⟨o, ho, rfl⟩
    refine ⟨fun x => (tup (occurrences φ) o).getD x 0, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · exact mem_facts.2 (Or.inl ⟨rfl, o, ho, rfl⟩)
    all_goals exact mem_facts.2 (Or.inr ⟨rfl, o, ho, _, by simp [tup], rfl⟩)

/-! ### The provenance ball -/

def provBall (a : List ℕ) : Finset Problem.Tuple :=
  insert (0, a) (a.toFinset.image fun v => (1, [v]))

theorem ballProv_eq {D : Problem.Database} {a : List ℕ} (ha : a ∈ query.answers D) :
    Problem.ballProv query D a = ↑(provBall a) := by
  obtain ⟨h₀, hh₀, rfl⟩ := ha
  ext t
  simp only [Problem.ballProv, Set.mem_ofPred_eq, provBall, head_map, Finset.coe_insert,
    Finset.coe_image, List.coe_toFinset, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h, -, he, atom, hatom, rfl⟩
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨e0, e1, e2⟩ := he
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at hatom
    rcases hatom with rfl | rfl | rfl | rfl
    · left; simp [e0, e1, e2]
    · right; exact ⟨h₀ 0, by simp, by simp [e0]⟩
    · right; exact ⟨h₀ 1, by simp, by simp [e1]⟩
    · right; exact ⟨h₀ 2, by simp, by simp [e2]⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨h₀, hh₀, rfl, (0, [0, 1, 2]), by simp [query], rfl⟩
    · refine ⟨h₀, hh₀, rfl, ?_⟩
      rcases hv with rfl | rfl | rfl
      · exact ⟨(1, [0]), by simp [query], rfl⟩
      · exact ⟨(1, [1]), by simp [query], rfl⟩
      · exact ⟨(1, [2]), by simp [query], rfl⟩

/-! ### Cardinalities and disjointness of the balls of the tuples -/

theorem mem_ballPos {l : List ℕ} {a j : ℕ} :
    (a, j) ∈ Problem.ballPos l ↔ 1 ≤ j ∧ l[j - 1]? = some a := by
  simp only [Problem.ballPos, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    simp
  · rintro ⟨hj, he⟩
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 he
    exact ⟨⟨j - 1, hlt⟩, he, by simp; omega⟩

theorem card_ballPos (l : List ℕ) : (Problem.ballPos l).card = l.length := by
  unfold Problem.ballPos
  rw [List.toFinset_card_of_nodup, List.length_map, List.length_finRange]
  refine List.Nodup.map (fun i j h => ?_) (List.nodup_finRange _)
  simp only [Prod.mk.injEq] at h
  exact Fin.ext (by omega)

theorem ballElem_tup (occs : List Occ) (o : Occ) :
    Problem.ballElem (tup occs o) = (tup occs o).toFinset := rfl

variable (h3 : ∀ v, φ.vars.count v ≤ 3)
include h3

theorem card_elem {o : Occ} (ho : o ∈ occurrences φ) :
    (Problem.ballElem (tup (occurrences φ) o)).card = 3 := by
  rw [ballElem_tup, List.toFinset_card_of_nodup (tup_nodup h3 ho), tup_length]

omit h3 in
theorem card_pos {o : Occ} (_ho : o ∈ occurrences φ) :
    (Problem.ballPos (tup (occurrences φ) o)).card = 3 := by
  rw [card_ballPos, tup_length]

theorem card_prov {o : Occ} (ho : o ∈ occurrences φ) :
    (provBall (tup (occurrences φ) o)).card = 4 := by
  unfold provBall
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
    (fun x y h => by simpa using h), ← ballElem_tup, card_elem h3 ho]

theorem disj_elem {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hne : o ≠ o') :
    Disjoint (Problem.ballElem (tup (occurrences φ) o))
      (Problem.ballElem (tup (occurrences φ) o')) ↔ ¬ Conf o o' := by
  rw [ballElem_tup, ballElem_tup, Finset.disjoint_left]
  constructor
  · intro hd hc
    obtain ⟨p, hp, hs⟩ := tup_share h3 ho ho' hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
    exact hd (List.mem_toFinset.2 (List.mem_of_getElem? ha))
      (List.mem_toFinset.2 (List.mem_of_getElem? (hp ▸ ha)))
  · intro hnc a ha ha'
    exact tup_disjoint ho ho' hne hnc (List.mem_toFinset.1 ha) (List.mem_toFinset.1 ha')

theorem disj_pos {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hne : o ≠ o') :
    Disjoint (Problem.ballPos (tup (occurrences φ) o))
      (Problem.ballPos (tup (occurrences φ) o')) ↔ ¬ Conf o o' := by
  rw [Finset.disjoint_left]
  constructor
  · intro hd hc
    obtain ⟨p, hp, hs⟩ := tup_share h3 ho ho' hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
    exact hd (a := (a, p + 1)) (mem_ballPos.2 ⟨by omega, by simpa using ha⟩)
      (mem_ballPos.2 ⟨by omega, by simpa [← hp] using ha⟩)
  · rintro hnc ⟨a, j⟩ ha ha'
    obtain ⟨-, ha⟩ := mem_ballPos.1 ha
    obtain ⟨-, ha'⟩ := mem_ballPos.1 ha'
    exact tup_disjoint ho ho' hne hnc (List.mem_of_getElem? ha) (List.mem_of_getElem? ha')

theorem disj_prov {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hne : o ≠ o') :
    Disjoint (provBall (tup (occurrences φ) o)) (provBall (tup (occurrences φ) o')) ↔
      ¬ Conf o o' := by
  rw [← disj_elem h3 ho ho' hne, ballElem_tup, ballElem_tup, Finset.disjoint_left,
    Finset.disjoint_left]
  constructor
  · intro hd a ha ha'
    exact hd (a := (1, [a])) (by simp [provBall]; exact List.mem_toFinset.1 ha)
      (by simp [provBall]; exact List.mem_toFinset.1 ha')
  · intro hd t ht ht'
    simp only [provBall, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at ht ht'
    rcases ht with rfl | ⟨v, hv, rfl⟩ <;> rcases ht' with h | ⟨v', hv', h⟩
    · simp only [Prod.mk.injEq, true_and] at h
      have hm : Nat.pair 0 o.clause ∈ tup (occurrences φ) o := by simp [tup]
      exact hd (List.mem_toFinset.2 hm) (List.mem_toFinset.2 (h ▸ hm))
    · simp at h
    · simp at h
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      subst h
      exact hd (List.mem_toFinset.2 hv) (List.mem_toFinset.2 hv')

end Thm61
