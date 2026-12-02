import Domino32.ProfileDP

namespace Domino32

/-- The 34-cell board specified by the spanning tree in `Connectivity`. -/
def kotaniMasks : List Nat := [31, 31, 12, 15, 15, 15, 31, 31]

def kotaniCells : List Cell := boardOfMasks 0 kotaniMasks

 theorem kotani_sorted :
    kotaniCells.Pairwise (fun a b => cellLt a b = true) := by
  decide

 theorem kotani_profileDP_eq_2000 : profileDP kotaniMasks = 2000 := by
  decide

 theorem kotani_T_eq_2000 : TilingCount kotaniCells = 2000 := by
  have h := profileDP_eq_tilingCount (r := 0) (ms := kotaniMasks) (by decide)
  exact h.symm.trans kotani_profileDP_eq_2000

end Domino32
