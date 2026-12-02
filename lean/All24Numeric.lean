import Box_4x8.Search
import Box_4x9.Search
import Box_4x10.Search
import Box_4x11.Search
import Box_4x12.Search
import Box_4x13.Search
import Box_5x7.Search
import Box_5x8.Search
import Box_5x9.Search
import Box_5x10.Search
import Box_5x11.Search
import Box_5x12.Search
import Box_6x6.Search
import Box_6x7.Search
import Box_6x8.Search
import Box_6x9.Search
import Box_6x10.Search
import Box_6x11.Search
import Box_7x7.Search
import Box_7x8.Search
import Box_7x9.Search
import Box_7x10.Search
import Box_8x8.Search
import Box_8x9.Search

namespace PhaseDCompute.All24
open PhaseDCompute

def boxDimensions24 : List (Nat × Nat) :=
  [(4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 7), (7, 8), (7, 9), (7, 10), (8, 8), (8, 9)]

theorem all24_validRoot : ∀ p ∈ boxDimensions24,
    ValidSearchState p.1 (17 - p.1 - p.2) p.2 0 0 0 0 (Vec.e0 p.1) := by
  intro p hp
  simp only [boxDimensions24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Box_4x8.validRoot
  · exact Box_4x9.validRoot
  · exact Box_4x10.validRoot
  · exact Box_4x11.validRoot
  · exact Box_4x12.validRoot
  · exact Box_4x13.validRoot
  · exact Box_5x7.validRoot
  · exact Box_5x8.validRoot
  · exact Box_5x9.validRoot
  · exact Box_5x10.validRoot
  · exact Box_5x11.validRoot
  · exact Box_5x12.validRoot
  · exact Box_6x6.validRoot
  · exact Box_6x7.validRoot
  · exact Box_6x8.validRoot
  · exact Box_6x9.validRoot
  · exact Box_6x10.validRoot
  · exact Box_6x11.validRoot
  · exact Box_7x7.validRoot
  · exact Box_7x8.validRoot
  · exact Box_7x9.validRoot
  · exact Box_7x10.validRoot
  · exact Box_8x8.validRoot
  · exact Box_8x9.validRoot

theorem all24_numericCount_ne_2000 : ∀ p ∈ boxDimensions24, ∀ cols : List Nat,
    ValidRest p.1 (17 - p.1 - p.2) p.2 0 0 0 0 cols →
    numericCount p.1 cols ≠ 2000 := by
  intro p hp cols hrest
  exact numericCount_ne_2000_of_validRoot (all24_validRoot p hp) hrest

end PhaseDCompute.All24
