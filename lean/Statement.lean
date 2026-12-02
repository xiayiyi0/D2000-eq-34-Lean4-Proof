import PhaseDSwar.All24

/-!
# Reviewer Entry Point: `D(2000) = 34`

This standalone file states the final theorem in minimal-area (`IsLeast`) form
so reviewers can inspect the exact mathematical specification and run
`#print axioms Statement.D_2000_eq_34` without reading the internal proof modules.
-/

namespace Statement

open Domino32

/-- A canonical (strictly lexicographically sorted) connected `k`-cell polyomino
    admitting exactly `n` domino tilings exists. -/
def Achievable (n k : Nat) : Prop :=
  ∃ cells : List Cell,
    List.Pairwise (fun a b => cellLt a b = true) cells ∧
    BoardConnected cells ∧
    cells.length = k ∧
    TilingCount cells = n

/-- `k` is the least number of cells of a connected polyomino with exactly `n`
    domino tilings (`D(n) = k`). -/
def IsMinDominoArea (n k : Nat) : Prop :=
  Achievable n k ∧ ∀ m < k, ¬ Achievable n m

/-- Unconditional main theorem: `D(2000) = 34`. -/
theorem D_2000_eq_34 : IsMinDominoArea 2000 34 := by
  refine ⟨?_, ?_⟩
  · refine ⟨kotaniCells, kotani_sorted, kotani_witness.2.1, kotani_witness.1, kotani_witness.2.2⟩
  · intro m hm ⟨cells, hsorted, hconn, hlen, hcnt⟩
    have hlt : cells.length < 34 := by omega
    exact PhaseDSwar.All24.no_below_34 hsorted hconn hlt hcnt

end Statement
