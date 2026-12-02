import PhaseDCompute.Checker

namespace PhaseDCompute

/-- Exact numeric value of the independent backward fold at the zero profile. -/
def numericCount (a : Nat) (cols : List Nat) : Nat := suffixCount a cols 0

/-- A conditional numeric root interface, not a geometric box theorem.
Both the valid root state and the valid remaining column list are hypotheses. -/
theorem numericCount_ne_2000_of_validRoot {a S b : Nat} {cols : List Nat}
    (hroot : ValidSearchState a S b 0 0 0 0 (Vec.e0 a))
    (hrest : ValidRest a S b 0 0 0 0 cols) :
    numericCount a cols ≠ 2000 := by
  have hne := hroot.2 cols hrest
  have ⟨_, he0_ev⟩ := Vec.e0_spec a
  have hdot_eq :
      dotSum (2 ^ a) ((Vec.e0 a).eval a) (suffixCount a cols) =
        dotSum (2 ^ a) e0Vec (suffixCount a cols) := by
    unfold dotSum
    exact sumFin_congr (fun m hm => by rw [he0_ev m hm])
  rw [hdot_eq, dotSum_e0_left] at hne
  exact hne

end PhaseDCompute
