import PhaseDCompute.NatDP

namespace PhaseDCompute

theorem bit_eq_testBit (m i : Nat) : bit m i = m.testBit i := by
  simp [bit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

theorem bit_lor (x y i : Nat) : bit (x ||| y) i = (bit x i || bit y i) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or]

theorem bit_land (x y i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit, Nat.testBit_and]

theorem bit_pow2 (k i : Nat) : bit (2 ^ k) i = decide (k = i) := by
  rw [bit_eq_testBit, Nat.testBit_two_pow]

theorem lor_lt_pow2 {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : (x ||| y) < 2 ^ n :=
  Nat.or_lt_two_pow hx hy

theorem ne_zero_of_bit_true {m i : Nat} (h : bit m i = true) : m ≠ 0 := by
  intro hm
  subst hm
  simp [bit_zero] at h

theorem exists_bit_true_of_pos {a m : Nat} (hpos : 0 < m) (hlt : m < 2 ^ a) :
    ∃ i < a, bit m i = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i < a, bit m i = false := by
    intro i hi
    cases hb : bit m i with
    | false => rfl
    | true => exact (hno ⟨i, hi, hb⟩).elim
  have hm0 := eq_zero_of_all_bit_false hlt hall
  omega

/-! # Column-level geometric quantities -/

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => popcount n x + (if bit x n then 1 else 0)

def missingRows : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, seen => missingRows n seen + (if bit seen n then 0 else 1)

def vRunsAux (a col : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => vRunsAux a col i +
      (if bit col i && !(decide (i + 1 < a) && bit col (i + 1)) then 1 else 0)

def vRuns (a col : Nat) : Nat := vRunsAux a col a

def vCost (a col : Nat) : Nat := vRuns a col - 1

def hExtraAux (prev seen col : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => hExtraAux prev seen col i +
      (if bit col i && !bit prev i && bit seen i then 1 else 0)

def hExtra (a prev seen col : Nat) : Nat := hExtraAux prev seen col a

def bandMaskAux (a nb col : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let acc := bandMaskAux a nb col i
    if bit col i then acc ||| (2 ^ ((i * nb) / a)) else acc

def bandMask (a nb col : Nat) : Nat := bandMaskAux a nb col a

def nextQ (trackEnds : Bool) (a q col : Nat) : Nat :=
  if !trackEnds then 0
  else
    (if bit q 0 && !bit col 0 then 1 else 0) +
    (if bit q 1 && !bit col (a - 1) then 2 else 0)

def reqQ (trackEnds : Bool) (a seen : Nat) : Nat :=
  if !trackEnds then 0
  else
    (if bit seen 0 then 0 else 1) +
    (if bit seen (a - 1) then 0 else 2)

/-! # Basic properties of `popcount`, `missingRows`, `vRuns`, `bandMask` -/

theorem popcount_le (n x : Nat) : popcount n x ≤ n := by
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    simp only [popcount]
    split <;> omega

theorem popcount_pos_of_bit {n x i : Nat} (hi : i < n) (hb : bit x i = true) :
    0 < popcount n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [popcount]
    by_cases h : i = n
    · subst h; simp [hb]
    · have := ih (by omega); omega

theorem missingRows_zero_of_all_true : ∀ {n seen : Nat},
    (∀ i < n, bit seen i = true) → missingRows n seen = 0
  | 0, _, _ => rfl
  | n + 1, seen, h => by
    simp only [missingRows, h n (by omega), ↓reduceIte, Nat.add_zero]
    exact missingRows_zero_of_all_true (fun i hi => h i (by omega))

theorem missingRows_le_add_popcount (n seen col : Nat) :
    missingRows n seen ≤ missingRows n (seen ||| col) + popcount n col := by
  induction n with
  | zero => simp [missingRows, popcount]
  | succ n ih =>
    simp only [missingRows, popcount, bit_lor]
    cases bit seen n <;> cases bit col n <;> simp <;> omega

theorem bit_bandMaskAux_of_bit (a nb col i : Nat) :
    ∀ {n : Nat}, i < n → bit col i = true →
      bit (bandMaskAux a nb col n) ((i * nb) / a) = true
  | 0, hi, _ => by omega
  | n + 1, hi, hbi => by
    simp only [bandMaskAux]
    by_cases h : i = n
    · subst h
      simp only [hbi, ↓reduceIte, bit_lor, bit_pow2, decide_true, Bool.or_true]
    · have ih := bit_bandMaskAux_of_bit a nb col i (n := n) (by omega) hbi
      split
      · rw [bit_lor, ih, Bool.true_or]
      · exact ih

theorem bandMaskAux_lt (a nb col : Nat) (ha : 0 < a) (hnb : 0 < nb) :
    ∀ {n : Nat}, n ≤ a → bandMaskAux a nb col n < 2 ^ nb
  | 0, _ => pow2_pos nb
  | n + 1, hle => by
    simp only [bandMaskAux]
    have ih := bandMaskAux_lt a nb col ha hnb (n := n) (by omega)
    split
    · apply lor_lt_pow2 ih
      have hdiv : n * nb / a < nb := by
        apply Nat.div_lt_of_lt_mul
        have h1 : n < a := by omega
        exact Nat.mul_lt_mul_of_pos_right h1 hnb
      exact Nat.pow_lt_pow_right (by decide) hdiv
    · exact ih

theorem bandMask_pos {a nb col : Nat} (hpos : 0 < col) (hlt : col < 2 ^ a) :
    0 < bandMask a nb col := by
  obtain ⟨i, hi, hbi⟩ := exists_bit_true_of_pos hpos hlt
  have hbm := bit_bandMaskAux_of_bit a nb col i hi hbi
  have hne := ne_zero_of_bit_true hbm
  unfold bandMask
  omega

theorem bandMask_lt {a nb col : Nat} (ha : 0 < a) (hnb : 0 < nb) :
    bandMask a nb col < 2 ^ nb :=
  bandMaskAux_lt a nb col ha hnb (Nat.le_refl a)

theorem bandMask_land_pos_of_common_bit {a nb col1 col2 i : Nat}
    (hi : i < a) (h1 : bit col1 i = true) (h2 : bit col2 i = true) :
    0 < (bandMask a nb col1 &&& bandMask a nb col2) := by
  have hb1 : bit (bandMask a nb col1) ((i * nb) / a) = true :=
    bit_bandMaskAux_of_bit a nb col1 i hi h1
  have hb2 : bit (bandMask a nb col2) ((i * nb) / a) = true :=
    bit_bandMaskAux_of_bit a nb col2 i hi h2
  have hband : bit (bandMask a nb col1 &&& bandMask a nb col2) ((i * nb) / a) = true := by
    rw [bit_land, hb1, hb2]; rfl
  have hne := ne_zero_of_bit_true hband
  omega

def sumPopcount (a : Nat) : List Nat → Nat
  | [] => 0
  | col :: rest => popcount a col + sumPopcount a rest

def sumVCost (a : Nat) : List Nat → Nat
  | [] => 0
  | col :: rest => vCost a col + sumVCost a rest

def sumHExtra (a : Nat) : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | prev, seen, col :: rest => hExtra a prev seen col + sumHExtra a col (seen ||| col) rest

def spentCols (a : Nat) : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | prev, seen, col :: rest =>
    vCost a col + hExtra a prev seen col + spentCols a col (seen ||| col) rest

theorem spentCols_eq (a : Nat) : ∀ (prev seen : Nat) (cols : List Nat),
    spentCols a prev seen cols = sumVCost a cols + sumHExtra a prev seen cols
  | _, _, [] => rfl
  | prev, seen, col :: rest => by
    simp only [spentCols, sumVCost, sumHExtra, spentCols_eq a col (seen ||| col) rest]
    omega

def AdjColsIntersect : List Nat → Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: rest => (0 < (c1 &&& c2)) ∧ AdjColsIntersect (c2 :: rest)

end PhaseDCompute
