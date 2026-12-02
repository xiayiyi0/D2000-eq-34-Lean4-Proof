import Domino32.Pillar3

namespace Domino32

/-- Translation of a cell by vector `d = (d.1, d.2)`. -/
def translateCell (d : Cell) (p : Cell) : Cell := (p.1 + d.1, p.2 + d.2)

theorem translateCell_injective (d : Cell) :
    ∀ a b : Cell, translateCell d a = translateCell d b → a = b := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [translateCell] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem adjacent_translateCell (d : Cell) (a b : Cell) :
    adjacent (translateCell d a) (translateCell d b) = adjacent a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent, translateCell, Cell.row, Cell.col, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  omega

theorem translateCell_translateCell_neg (d p : Cell) :
    translateCell (-d.1, -d.2) (translateCell d p) = p := by
  apply Prod.ext <;> simp only [translateCell] <;> omega

theorem transposeCell_transposeCell (p : Cell) : transposeCell (transposeCell p) = p := rfl

theorem transposeCell_injective :
    ∀ a b : Cell, transposeCell a = transposeCell b → a = b := by
  intro a b h
  have h' := congrArg transposeCell h
  simpa only [transposeCell_transposeCell] using h'

theorem adjacent_transposeCell (a b : Cell) :
    adjacent (transposeCell a) (transposeCell b) = adjacent a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent, transposeCell, Cell.row, Cell.col, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  omega

end Domino32
