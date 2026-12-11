import Proof.Reduction
import Proof.Tree

/-! # Basic facts about the reduction of Lemma 5.4 -/

namespace Proof.Hard
open Problem Problem.PTree Cslib.Complexity

theorem exists_perm_map {α β : Type*} (f : α → β) :
    ∀ (ls : List β) (cs : List α), (cs.map f).Perm ls → ∃ cs', cs.Perm cs' ∧ cs'.map f = ls
  | [], cs, h => ⟨[], by simpa using h, rfl⟩
  | a :: ls, cs, h => by
    classical
    have ha : a ∈ cs.map f := h.symm.subset (by simp)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    have hp : cs.Perm (c :: cs.erase c) := List.perm_cons_erase hc
    have h2 : (f c :: (cs.erase c).map f).Perm (f c :: ls) := (hp.map f).symm.trans h
    obtain ⟨cs'', h3, h4⟩ := exists_perm_map f ls (cs.erase c) (List.Perm.cons_inv h2)
    exact ⟨c :: cs'', hp.trans (h3.cons c), by simp [h4]⟩

theorem mem_db {G : Graph} {f : Fact} : f ∈ (reduce G).db ↔ raw f ∈ dbRaw G := by
  simp only [reduce, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩; simpa using hr
  · intro h; exact ⟨raw f, h, rfl⟩

theorem mem_bag {G : Graph} {p : Fact × ℕ} : p ∈ (reduce G).bag ↔ (raw p.1, p.2) ∈ bagRaw G := by
  simp only [reduce, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩; simpa [ofRawPair] using hr
  · intro h; exact ⟨(raw p.1, p.2), h, by simp [ofRawPair]⟩

theorem mem_dbRaw {G : Graph} {r : RFact} : r ∈ dbRaw G ↔ r = (4, [1]) ∨
    (∃ v ∈ G.vertices, r = (2, [v])) ∨
    ∃ j, ∃ hj : j < G.edges.length, r = eFact G.edges.length (G.edges[j], j) := by
  simp only [dbRaw, List.mem_cons, List.mem_append, List.mem_map]
  apply or_congr Iff.rfl
  apply or_congr (by constructor <;> rintro ⟨v, hv, rfl⟩ <;> exact ⟨v, hv, rfl⟩)
  constructor
  · rintro ⟨⟨e, j⟩, hmem, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    obtain ⟨hj, he⟩ := hmem
    exact ⟨j, hj, by simp [he]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(G.edges[j], j), by rw [List.mem_zipIdx_iff_getElem?]; simp [hj], rfl⟩

theorem mem_bagRaw {G : Graph} {r : RFact} {k : ℕ} : (r, k) ∈ bagRaw G ↔ (r = (4, [1]) ∧ k = 1) ∨
    (∃ v ∈ G.vertices, r = (2, [v]) ∧ k = 1) ∨
    ∃ j, ∃ hj : j < G.edges.length, r = eFact G.edges.length (G.edges[j], j) ∧ k = 2 := by
  simp only [bagRaw, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq]
  apply or_congr Iff.rfl
  apply or_congr (by
    constructor <;> rintro ⟨v, hv, h1, h2⟩ <;> exact ⟨v, hv, h1.symm, h2.symm⟩)
  constructor
  · rintro ⟨⟨e, j⟩, hmem, h1, h2⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    obtain ⟨hj, he⟩ := hmem
    exact ⟨j, hj, by rw [← h1]; simp [he], h2.symm⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨(G.edges[j], j), by rw [List.mem_zipIdx_iff_getElem?]; simp [hj], rfl, rfl⟩

theorem pred_of_mem_db {G : Graph} {f : Fact} (h : f ∈ (reduce G).db) :
    f.pred = 1 ∨ f.pred = 2 ∨ f.pred = 4 := by
  rw [mem_db, mem_dbRaw] at h
  rcases h with h | ⟨v, -, h⟩ | ⟨j, hj, h⟩
  · right; right; simpa [raw] using congrArg Prod.fst h
  · right; left; simpa [raw] using congrArg Prod.fst h
  · left; simpa [raw, eFact] using congrArg Prod.fst h

theorem N_mem_db {G : Graph} {v : ℕ} : (⟨2, [v]⟩ : Fact) ∈ (reduce G).db ↔ v ∈ G.vertices := by
  rw [mem_db, mem_dbRaw]
  simp [raw, eFact]

theorem E_mem_db {G : Graph} {x y a b c : ℕ} (h : (⟨1, [x, y, a, b, c]⟩ : Fact) ∈ (reduce G).db) :
    (x, y) ∈ G.edges := by
  rw [mem_db, mem_dbRaw] at h
  rcases h with h | ⟨v, -, h⟩ | ⟨j, hj, h⟩
  · simp [raw] at h
  · simp [raw] at h
  · simp only [raw, eFact, Prod.mk.injEq, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2, -⟩ := h
    have : G.edges[j] = (x, y) := Prod.ext h1.symm h2.symm
    rw [← this]; exact List.getElem_mem _

theorem rules_eq : prog.rules = [σ1, σ2, σ3, σ4, σ5] := rfl

theorem head_pred {r : Rule} (hr : r ∈ prog.rules) : r.head.pred = 0 ∨ r.head.pred = 3 := by
  simp only [rules_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [σ1, σ2, σ3, σ4, σ5]

/-- An edb-labelled node of a proof tree is a leaf. -/
theorem children_nil_of_pred {G : Graph} {S : Problem.PTree}
    (h : LocalOK prog (reduce G).db S) (hp : S.label.pred ≠ 0 ∧ S.label.pred ≠ 3) :
    S.children = [] := by
  by_contra hne
  obtain ⟨r, hr, hf, hl, -⟩ := h.2.2 hne
  rw [hl] at hp
  rcases head_pred hr with h' | h' <;> simp [Atom.ground, h'] at hp

/-- An idb-labelled node of a proof tree is not a leaf. -/
theorem children_ne_nil_of_pred {G : Graph} {S : Problem.PTree}
    (h : LocalOK prog (reduce G).db S) (hp : S.label.pred = 0 ∨ S.label.pred = 3) :
    S.children ≠ [] := by
  intro hnil
  have := pred_of_mem_db (h.2.1 hnil)
  omega

theorem node_eq (S : Problem.PTree) : S = .node S.label S.children := by cases S; rfl

end Proof.Hard
