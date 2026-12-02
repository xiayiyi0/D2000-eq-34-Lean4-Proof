import PhaseDSwar.PlainChecker
import PhaseDCompute.NumericRoot

namespace PhaseDSwar.BridgeCompute

private theorem bit_eq (m i : Nat) : PhaseDSwar.bit m i = PhaseDCompute.bit m i := rfl

private theorem e0Vec_eq (m : Nat) : PhaseDSwar.e0Vec m = PhaseDCompute.e0Vec m := rfl

private theorem bwdRowStep_congr {a r col : Nat} (hr : r < a) {f g : Nat → Nat}
    (hfg : ∀ m < 2 ^ a, f m = g m) :
    ∀ m < 2 ^ a, PhaseDSwar.bwdRowStep a r col f m = PhaseDCompute.bwdRowStep a r col g m := by
  intro m hm
  unfold PhaseDSwar.bwdRowStep PhaseDCompute.bwdRowStep
  rw [bit_eq]
  split
  · unfold PhaseDSwar.bwdRowStepPresent PhaseDCompute.bwdRowStepPresent
    rw [bit_eq]
    by_cases hmr : PhaseDCompute.bit m r = true
    · rw [if_pos hmr, if_pos hmr]
      exact hfg _ (PhaseDSwar.sub_pow2_lt hm)
    · have hmf : PhaseDSwar.bit m r = false := by
        rw [bit_eq]; exact Bool.eq_false_iff.mpr hmr
      rw [if_neg hmr, if_neg hmr]
      have h1 := hfg _ (PhaseDSwar.add_pow2_lt hm hr hmf)
      rw [h1]
      congr 1
      rw [bit_eq]
      by_cases h2 : r + 1 < a ∧ PhaseDCompute.bit m (r + 1) = false
      · have hb : (decide (r + 1 < a) && !PhaseDCompute.bit m (r + 1)) = true := by
          simp [h2.1, h2.2]
        rw [if_pos hb, if_pos hb]
        have hmf2 : PhaseDSwar.bit m (r + 1) = false := by rw [bit_eq]; exact h2.2
        exact hfg _ (PhaseDSwar.add_pow2_lt hm h2.1 hmf2)
      · have hb : (decide (r + 1 < a) && !PhaseDCompute.bit m (r + 1)) = false := by
          by_cases hr1 : r + 1 < a
          · have hmt : PhaseDCompute.bit m (r + 1) = true := by
              cases hm1 : PhaseDCompute.bit m (r + 1) with
              | true => rfl
              | false => exact absurd ⟨hr1, hm1⟩ h2
            simp [hr1, hmt]
          · simp [hr1]
        rw [if_neg (by simp [hb]), if_neg (by simp [hb])]
  · unfold PhaseDSwar.rowStepAbsent PhaseDCompute.rowStepAbsent
    rw [bit_eq]
    split
    · rfl
    · exact hfg m hm

private theorem bwdColFrom_congr {a col : Nat} : ∀ k ≤ a, ∀ {f g : Nat → Nat},
    (∀ m < 2 ^ a, f m = g m) →
    ∀ m < 2 ^ a, PhaseDSwar.bwdColFrom a col k f m = PhaseDCompute.bwdColFrom a col k g m
  | 0, _, _, _, hfg, m, hm => hfg m hm
  | k + 1, hk, _, _, hfg, m, hm => by
    simp only [PhaseDSwar.bwdColFrom, PhaseDCompute.bwdColFrom]
    exact bwdColFrom_congr k (by omega) (bwdRowStep_congr (by omega) hfg) m hm

private theorem bwdCol_congr {a col : Nat} {f g : Nat → Nat}
    (hfg : ∀ m < 2 ^ a, f m = g m) :
    ∀ m < 2 ^ a, PhaseDSwar.bwdCol a col f m = PhaseDCompute.bwdCol a col g m :=
  bwdColFrom_congr a (Nat.le_refl _) hfg

theorem suffixCount_eq (a : Nat) : ∀ (cols : List Nat) (m : Nat), m < 2 ^ a →
    PhaseDSwar.suffixCount a cols m = PhaseDCompute.suffixCount a cols m
  | [], m, _ => e0Vec_eq m
  | col :: rest, m, hm => by
    rw [← PhaseDSwar.bwdCol_suffixCount rest hm]
    exact bwdCol_congr (suffixCount_eq a rest) m hm

private theorem popcount_eq : ∀ n x, PhaseDSwar.popcount n x = PhaseDCompute.popcount n x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [PhaseDSwar.popcount, PhaseDCompute.popcount, popcount_eq n x, bit_eq]

private theorem sumPopcount_eq (a : Nat) : ∀ cols,
    PhaseDSwar.sumPopcount a cols = PhaseDCompute.sumPopcount a cols
  | [] => rfl
  | col :: rest => by
    simp only [PhaseDSwar.sumPopcount, PhaseDCompute.sumPopcount, popcount_eq, sumPopcount_eq a rest]

private theorem vRunsAux_eq (a col : Nat) : ∀ i,
    PhaseDSwar.vRunsAux a col i = PhaseDCompute.vRunsAux a col i
  | 0 => rfl
  | i + 1 => by
    simp only [PhaseDSwar.vRunsAux, PhaseDCompute.vRunsAux, vRunsAux_eq a col i, bit_eq]

private theorem vCost_eq (a col : Nat) :
    PhaseDSwar.vCost a col = PhaseDCompute.vCost a col := by
  simp only [PhaseDSwar.vCost, PhaseDCompute.vCost, PhaseDSwar.vRuns, PhaseDCompute.vRuns, vRunsAux_eq]

private theorem hExtraAux_eq (prev seen col : Nat) : ∀ i,
    PhaseDSwar.hExtraAux prev seen col i = PhaseDCompute.hExtraAux prev seen col i
  | 0 => rfl
  | i + 1 => by
    simp only [PhaseDSwar.hExtraAux, PhaseDCompute.hExtraAux, hExtraAux_eq prev seen col i, bit_eq]

private theorem hExtra_eq (a prev seen col : Nat) :
    PhaseDSwar.hExtra a prev seen col = PhaseDCompute.hExtra a prev seen col :=
  hExtraAux_eq prev seen col a

private theorem spentCols_eq (a : Nat) : ∀ prev seen cols,
    PhaseDSwar.spentCols a prev seen cols = PhaseDCompute.spentCols a prev seen cols
  | _, _, [] => rfl
  | prev, seen, col :: rest => by
    simp only [PhaseDSwar.spentCols, PhaseDCompute.spentCols, vCost_eq, hExtra_eq,
      spentCols_eq a col (seen ||| col) rest]

private theorem adjColsIntersect_to_compute : ∀ {cols : List Nat},
    PhaseDSwar.AdjColsIntersect cols → PhaseDCompute.AdjColsIntersect cols
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2⟩ => ⟨h1, adjColsIntersect_to_compute h2⟩

theorem validRest_to_compute {a S r used spent prev seen : Nat} {rest : List Nat}
    (h : PhaseDSwar.ValidRest a S r used spent prev seen rest) :
    PhaseDCompute.ValidRest a S r used spent prev seen rest := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, ?_, ?_, ?_, h6, adjColsIntersect_to_compute h7⟩
  · rwa [← sumPopcount_eq]
  · rwa [← spentCols_eq]
  · intro i hi
    simpa [bit_eq] using h5 i hi

theorem validSearchState_e0_of_compute {a S b : Nat}
    (h : PhaseDCompute.ValidSearchState a S b 0 0 0 0 (PhaseDCompute.Vec.e0 a)) :
    PhaseDSwar.ValidSearchState a S b 0 0 0 0 (PhaseDSwar.Vec.e0 a) := by
  refine ⟨(PhaseDSwar.Vec.e0_spec a).1, fun rest hvr => ?_⟩
  have hne : PhaseDCompute.numericCount a rest ≠ 2000 :=
    PhaseDCompute.numericCount_ne_2000_of_validRoot h (validRest_to_compute hvr)
  have ⟨_, he0_ev⟩ := PhaseDSwar.Vec.e0_spec a
  have hdot_eq :
      PhaseDSwar.dotSum (2 ^ a) ((PhaseDSwar.Vec.e0 a).eval a) (PhaseDSwar.suffixCount a rest) =
        PhaseDCompute.numericCount a rest := by
    have h1 :
        PhaseDSwar.dotSum (2 ^ a) ((PhaseDSwar.Vec.e0 a).eval a) (PhaseDSwar.suffixCount a rest) =
          PhaseDSwar.dotSum (2 ^ a) PhaseDSwar.e0Vec (PhaseDSwar.suffixCount a rest) := by
      unfold PhaseDSwar.dotSum
      exact PhaseDSwar.sumFin_congr (fun m hm => by rw [he0_ev m hm])
    rw [h1, PhaseDSwar.dotSum_e0_left, suffixCount_eq a rest 0 (PhaseDSwar.pow2_pos a)]
    rfl
  rwa [hdot_eq]

end PhaseDSwar.BridgeCompute
