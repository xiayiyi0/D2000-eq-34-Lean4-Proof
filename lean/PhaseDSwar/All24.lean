import Domino32
import PhaseDSwar.BridgeCompute
import All24Numeric

namespace PhaseDSwar.All24

open Domino32
open PhaseDSwar
open PhaseDSwar.BridgeCompute

private theorem mem_compute_of_mem_domino32 {a b : Int}
    (h : (a, b) ∈ Domino32.boxDimensions24) :
    ∃ (an bn : Nat),
      a = (an : Int) ∧ b = (bn : Int) ∧ an + bn ≤ 17 ∧
      (an, bn) ∈ PhaseDCompute.All24.boxDimensions24 := by
  simp only [Domino32.boxDimensions24, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
    | exact ⟨4, 8, rfl, rfl, by decide, by decide⟩
    | exact ⟨5, 7, rfl, rfl, by decide, by decide⟩
    | exact ⟨6, 6, rfl, rfl, by decide, by decide⟩
    | exact ⟨4, 9, rfl, rfl, by decide, by decide⟩
    | exact ⟨5, 8, rfl, rfl, by decide, by decide⟩
    | exact ⟨6, 7, rfl, rfl, by decide, by decide⟩
    | exact ⟨4, 10, rfl, rfl, by decide, by decide⟩
    | exact ⟨5, 9, rfl, rfl, by decide, by decide⟩
    | exact ⟨4, 11, rfl, rfl, by decide, by decide⟩
    | exact ⟨4, 13, rfl, rfl, by decide, by decide⟩
    | exact ⟨5, 12, rfl, rfl, by decide, by decide⟩
    | exact ⟨6, 11, rfl, rfl, by decide, by decide⟩
    | exact ⟨7, 10, rfl, rfl, by decide, by decide⟩
    | exact ⟨8, 9, rfl, rfl, by decide, by decide⟩
    | exact ⟨4, 12, rfl, rfl, by decide, by decide⟩
    | exact ⟨5, 11, rfl, rfl, by decide, by decide⟩
    | exact ⟨6, 10, rfl, rfl, by decide, by decide⟩
    | exact ⟨7, 9, rfl, rfl, by decide, by decide⟩
    | exact ⟨8, 8, rfl, rfl, by decide, by decide⟩
    | exact ⟨5, 10, rfl, rfl, by decide, by decide⟩
    | exact ⟨6, 9, rfl, rfl, by decide, by decide⟩
    | exact ⟨7, 8, rfl, rfl, by decide, by decide⟩
    | exact ⟨6, 8, rfl, rfl, by decide, by decide⟩
    | exact ⟨7, 7, rfl, rfl, by decide, by decide⟩

/-- All 24 bounding boxes in `Domino32.boxDimensions24` cannot realize 2000 domino tilings on 32 cells. -/
theorem hPillar4 :
    ∀ (a b : Int), (a, b) ∈ Domino32.boxDimensions24 →
      ∀ (cells : List Domino32.Cell),
        List.Pairwise (fun x y => Domino32.cellLt x y = true) cells →
          Domino32.BoardConnected cells →
            cells.length = 32 →
              Domino32.InTrueBox a b cells →
                Domino32.TilingCount cells ≠ 2000 := by
  intro a b hab
  obtain ⟨an, bn, rfl, rfl, hsum, hmem⟩ := mem_compute_of_mem_domino32 hab
  have hrootCompute := PhaseDCompute.All24.all24_validRoot (an, bn) hmem
  have hrootSwar := validSearchState_e0_of_compute hrootCompute
  exact box_ne_2000_of_validRoot hsum hrootSwar

/-- Unconditional: no connected 32-cell polyomino has 2000 domino tilings. -/
theorem no32 :
    ∀ {cells : List Domino32.Cell},
      List.Pairwise (fun a b => Domino32.cellLt a b = true) cells →
        Domino32.BoardConnected cells →
          cells.length = 32 →
            Domino32.TilingCount cells ≠ 2000 :=
  Domino32.no32_of_pillar4 hPillar4

/-- Unconditional: no connected polyomino with fewer than 34 cells has 2000 domino tilings. -/
theorem no_below_34 :
    ∀ {cells : List Domino32.Cell},
      List.Pairwise (fun a b => Domino32.cellLt a b = true) cells →
        Domino32.BoardConnected cells →
          cells.length < 34 →
            Domino32.TilingCount cells ≠ 2000 :=
  Domino32.no_below_34_of_pillar4 hPillar4

/-- Unconditional theorem `D(2000) = 34`:
    (1) There exists a connected 34-cell polyomino with exactly 2000 domino tilings (`Domino32.kotaniCells`).
    (2) Every canonical connected polyomino with fewer than 34 cells has tiling count ≠ 2000. -/
theorem D_2000_eq_34 :
    (∃ cells : List Domino32.Cell,
      cells.length = 34 ∧ Domino32.BoardConnected cells ∧ Domino32.TilingCount cells = 2000) ∧
    (∀ cells : List Domino32.Cell,
      List.Pairwise (fun a b => Domino32.cellLt a b = true) cells →
        Domino32.BoardConnected cells →
          cells.length < 34 →
            Domino32.TilingCount cells ≠ 2000) :=
  ⟨⟨Domino32.kotaniCells, Domino32.kotani_witness⟩, fun _ hs hc hlt => no_below_34 hs hc hlt⟩

end PhaseDSwar.All24
