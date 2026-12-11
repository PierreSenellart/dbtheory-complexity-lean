import Proof.SymSound

/-!
# The gadgets of the paper, as symbolic gadgets

Figures 5 and 6 (four-legged languages, Theorem 5.3), 7 and 8 (Lemma 6.6, with variants for an
empty `γ`), 9 (Claim 6.10) and 12 (Claim 6.13). Each passes the symbolic checker, evaluated by the
kernel.
-/

namespace Res

open Problem

/-- Symbols: 0 = a, 1 = b, 2 = c, 3 = d, 4 = x, 5 = al, 6 = be, 7 = ga, 8 = de. -/
def gFig5 : MG where
  edges := [(0, [0], 1),
    (1, [5, 4], 4),
    (4, [6, 1], 5),
    (4, [8, 3], 6),
    (7, [0, 5], 8),
    (9, [2, 7], 8),
    (8, [4], 4),
    (10, [2, 7], 11),
    (11, [4], 12),
    (11, [4], 4),
    (13, [4], 12),
    (13, [4], 14),
    (12, [6, 1], 15),
    (12, [8, 3], 16),
    (17, [0, 5], 13),
    (18, [2, 7], 13),
    (2, [0], 3),
    (3, [5, 4], 14),
    (14, [6, 1], 19)]
  kind := [0, 0, 0, 0, 0, 2, 2, 2, 2]
  fin := 0
  fout := 16
  mid := [(2, true), (6, false), (3, true), (7, false), (13, true), (10, false), (14, false), (18, true)]
  known := [[0, 5, 4, 6, 1], [2, 7, 4, 8, 3]]
  noinf := [[0, 5, 4, 8, 3], [2, 7, 4, 6, 1]]
  mt := [([0, 1, 2], false), ([4, 6, 2], false), ([5, 6, 3], false), ([7, 9, 3], false), ([7, 8, 13], false), ([15, 10, 13], false), ([14, 10, 12], false), ([14, 11, 18], false), ([16, 17, 18], false)]
  phi := [0, 0, 1, 3, 2, 2, 2, 4, 4, 4, 6, 7, 6, 5, 7, 6, 0, 9, 8]

/-- Symbols: 0 = a, 1 = b, 2 = c1, 3 = c2, 4 = d, 5 = x, 6 = al, 7 = be, 8 = g1, 9 = g2, 10 = de. -/
def gFig6 : MG where
  edges := [(0, [2], 1),
    (1, [8, 5], 4),
    (4, [10, 4], 5),
    (6, [9, 3], 7),
    (8, [0, 6], 7),
    (7, [5], 4),
    (7, [5], 9),
    (9, [10, 4], 10),
    (9, [1, 7], 11),
    (12, [0, 6], 13),
    (13, [5], 9),
    (13, [5], 14),
    (14, [1, 7], 15),
    (16, [9, 3], 17),
    (17, [5], 14),
    (17, [5], 18),
    (18, [10, 4], 19),
    (2, [2], 3),
    (3, [8, 5], 18)]
  kind := [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2]
  fin := 0
  fout := 17
  mid := [(2, true), (3, true), (6, false), (8, false), (9, false), (12, false), (13, true), (16, true)]
  known := [[0, 6, 5, 1, 7], [2, 8, 5, 10, 4], [9, 3, 5, 10, 4]]
  noinf := [[0, 6, 5, 10, 4]]
  mt := [([0, 1, 2], false), ([3, 5, 2], false), ([3, 6, 7], false), ([4, 6, 8], false), ([9, 10, 8], false), ([9, 11, 12], false), ([13, 14, 12], true), ([13, 15, 16], false), ([17, 18, 16], false)]
  phi := [0, 0, 1, 2, 3, 1, 3, 2, 4, 5, 4, 5, 6, 7, 6, 7, 8, 0, 9]

/-- Symbols: 0 = a, 1 = g. -/
def gFig7w : MG where
  edges := [(0, [0], 1),
    (1, [1], 4),
    (4, [0], 5),
    (5, [1], 6),
    (6, [0], 7),
    (7, [1], 8),
    (8, [0], 9),
    (2, [0], 3),
    (3, [1], 10),
    (10, [0], 11),
    (11, [1], 8)]
  kind := [0, 1]
  fin := 0
  fout := 7
  mid := [(2, false), (4, false), (6, false), (9, false)]
  known := [[0, 1, 0]]
  noinf := [[1, 0, 1]]
  mt := [([0, 1, 2], false), ([2, 3, 4], false), ([4, 5, 6], false), ([9, 10, 6], false), ([7, 8, 9], false)]
  phi := [0, 0, 0, 1, 0, 2, 0, 0, 4, 0, 3]

/-- Symbols: 0 = a. -/
def gFig7e : MG where
  edges := [(0, [0], 1),
    (1, [0], 4),
    (4, [0], 5),
    (5, [0], 6),
    (2, [0], 3),
    (3, [0], 5)]
  kind := [0]
  fin := 0
  fout := 4
  mid := [(1, false), (2, false), (3, false), (5, false)]
  known := [[0, 0]]
  noinf := [[0]]
  mt := [([0, 1], false), ([1, 2], false), ([2, 3], false), ([5, 3], false), ([4, 5], false)]
  phi := [0, 0, 0, 0, 0, 0]

/-- Symbols: 0 = a, 1 = g, 2 = de. -/
def gFig8w : MG where
  edges := [(0, [0], 1),
    (1, [1], 4),
    (4, [0], 5),
    (5, [1], 6),
    (6, [0], 7),
    (7, [1], 8),
    (8, [0], 9),
    (2, [0], 3),
    (3, [1], 10),
    (10, [0], 11),
    (11, [1], 8),
    (5, [2], 12),
    (7, [2], 13),
    (9, [2], 14),
    (11, [2], 15)]
  kind := [0, 1, 1]
  fin := 0
  fout := 7
  mid := [(2, false), (4, false), (6, false), (9, false)]
  known := [[0, 1, 0, 2]]
  noinf := [[1, 0, 1]]
  mt := [([0, 1, 2, 11], false), ([2, 3, 4, 12], false), ([4, 5, 6, 13], false), ([9, 10, 6, 13], false), ([7, 8, 9, 14], false)]
  phi := [0, 0, 0, 1, 0, 2, 0, 0, 4, 0, 3, 1, 2, 3, 4]

/-- Symbols: 0 = a, 1 = de. -/
def gFig8e : MG where
  edges := [(0, [0], 1),
    (1, [0], 4),
    (4, [0], 5),
    (5, [0], 6),
    (2, [0], 3),
    (3, [0], 5),
    (4, [1], 7),
    (5, [1], 8),
    (6, [1], 9),
    (5, [1], 10)]
  kind := [0, 1]
  fin := 0
  fout := 4
  mid := [(1, false), (2, false), (3, false), (5, false)]
  known := [[0, 0, 1]]
  noinf := [[0]]
  mt := [([0, 1, 6], false), ([1, 2, 7], false), ([2, 3, 8], false), ([5, 3, 8], false), ([4, 5, 9], false)]
  phi := [0, 0, 0, 0, 0, 0, 1, 2, 3, 4]

/-- Symbols: 0 = a, 1 = b. -/
def gFig9 : MG where
  edges := [(0, [0], 1),
    (1, [1], 4),
    (5, [1], 4),
    (4, [0], 6),
    (6, [1], 7),
    (7, [0], 8),
    (8, [1], 9),
    (10, [1], 11),
    (11, [0], 8),
    (3, [1], 11),
    (2, [0], 3)]
  kind := [0, 0]
  fin := 0
  fout := 10
  mid := [(3, false), (4, false), (6, false), (8, false)]
  known := [[0, 1, 0], [1, 0, 1]]
  noinf := []
  mt := [([0, 1, 3], false), ([2, 3, 4], false), ([4, 5, 6], false), ([7, 8, 6], false), ([10, 9, 8], false)]
  phi := [0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0]

/-- Symbols: 0 = a, 1 = x, 2 = y, 3 = eta. -/
def gFig12 : MG where
  edges := [(0, [0], 1),
    (1, [1, 3, 2], 4),
    (4, [0], 5),
    (5, [1, 3, 2], 6),
    (6, [0], 7),
    (8, [0], 9),
    (9, [1, 3, 2], 10),
    (10, [0], 11),
    (11, [1, 3, 2], 12),
    (12, [0], 13),
    (10, [0], 5),
    (2, [0], 3),
    (3, [1, 3, 2], 12)]
  kind := [0, 0, 0, 2]
  fin := 0
  fout := 11
  mid := [(2, false), (3, false), (10, false), (6, true), (7, false), (9, false)]
  known := [[0, 1, 3, 2, 0], [2, 0, 1]]
  noinf := []
  mt := [([0, 1, 2], false), ([1, 2, 3], true), ([10, 3, 4], false), ([5, 6, 10], false), ([6, 7, 8], true), ([7, 8, 9], false), ([11, 12, 9], false)]
  phi := [0, 1, 0, 2, 2, 3, 4, 0, 5, 0, 0, 0, 6]

theorem gFig5_check : gFig5.check = true := by decide +kernel

theorem gFig6_check : gFig6.check = true := by decide +kernel

theorem gFig7w_check : gFig7w.check = true := by decide +kernel

theorem gFig7e_check : gFig7e.check = true := by decide +kernel

theorem gFig8w_check : gFig8w.check = true := by decide +kernel

theorem gFig8e_check : gFig8e.check = true := by decide +kernel

theorem gFig9_check : gFig9.check = true := by decide +kernel

theorem gFig12_check : gFig12.check = true := by decide +kernel

end Res
