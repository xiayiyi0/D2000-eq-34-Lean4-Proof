import Std

namespace PhaseDCompute

def bit (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1

theorem bit_zero (i : Nat) : bit 0 i = false := by
  simp [bit]

theorem bit_eq_true_iff (m i : Nat) : bit m i = true ↔ (m / 2 ^ i) % 2 = 1 := by
  simp [bit]

theorem bit_eq_false_iff (m i : Nat) : bit m i = false ↔ (m / 2 ^ i) % 2 = 0 := by
  unfold bit
  cases h : (m / 2 ^ i) % 2 with
  | zero => simp
  | succ k =>
    have hlt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : k = 0 := by omega
    subst this
    simp

theorem pow2_pos (i : Nat) : 0 < 2 ^ i := Nat.two_pow_pos i

theorem pow2_le_of_bit {m i : Nat} (h : bit m i = true) : 2 ^ i ≤ m := by
  rw [bit_eq_true_iff] at h
  apply Classical.byContradiction
  intro hlt
  have h1 : m < 2 ^ i := by omega
  have hdiv : m / 2 ^ i = 0 := Nat.div_eq_of_lt h1
  omega

theorem bit_eq_false_of_lt {m i : Nat} (h : m < 2 ^ i) : bit m i = false := by
  rw [bit_eq_false_iff, Nat.div_eq_of_lt h]

theorem bit_add_pow2_self {m i : Nat} (h : bit m i = false) : bit (m + 2 ^ i) i = true := by
  rw [bit_eq_false_iff] at h
  rw [bit_eq_true_iff]
  have hp := pow2_pos i
  rw [Nat.add_div_right m hp]
  omega

theorem bit_sub_pow2_self {m i : Nat} (h : bit m i = true) : bit (m - 2 ^ i) i = false := by
  have hle := pow2_le_of_bit h
  rw [bit_eq_true_iff] at h
  rw [bit_eq_false_iff]
  have hp := pow2_pos i
  have h1 : (m - 2 ^ i + 2 ^ i) / 2 ^ i = (m - 2 ^ i) / 2 ^ i + 1 := Nat.add_div_right _ hp
  rw [Nat.sub_add_cancel hle] at h1
  omega

theorem bit_add_pow2_ne {m i j : Nat} (hi : bit m i = false) (hne : j ≠ i) :
    bit (m + 2 ^ i) j = bit m j := by
  apply Bool.eq_iff_iff.mpr
  simp only [bit_eq_true_iff]
  by_cases hlt : j < i
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + (k + 1) := ⟨i - j - 1, by omega⟩
    have hpow : 2 ^ (j + (k + 1)) = 2 ^ j * (2 * 2 ^ k) := by
      rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    rw [hpow, Nat.add_mul_div_left m _ (pow2_pos j)]
    have : (m / 2 ^ j + 2 * 2 ^ k) % 2 = (m / 2 ^ j) % 2 := by omega
    rw [this]
  · have hgt : i < j := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    rw [bit_eq_false_iff] at hi
    have hdiv : (m + 2 ^ i) / 2 ^ (i + (k + 1)) = m / 2 ^ (i + (k + 1)) := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_div_right m (pow2_pos i)]
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h2 : (m / 2 ^ i + 1) / 2 = (m / 2 ^ i) / 2 := by omega
      rw [h2]
    rw [hdiv]

theorem bit_sub_pow2_ne {m i j : Nat} (hi : bit m i = true) (hne : j ≠ i) :
    bit (m - 2 ^ i) j = bit m j := by
  have hle := pow2_le_of_bit hi
  have h0 : bit (m - 2 ^ i) i = false := bit_sub_pow2_self hi
  have h1 := bit_add_pow2_ne h0 hne
  rw [Nat.sub_add_cancel hle] at h1
  exact h1.symm

theorem add_pow2_lt {a m i : Nat} (hm : m < 2 ^ a) (hi : i < a) (hb : bit m i = false) :
    m + 2 ^ i < 2 ^ a := by
  rw [bit_eq_false_iff] at hb
  obtain ⟨k, rfl⟩ : ∃ k, a = i + (k + 1) := ⟨a - i - 1, by omega⟩
  have hpow : 2 ^ (i + (k + 1)) = 2 ^ i * (2 * 2 ^ k) := by
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  rw [hpow] at hm ⊢
  have hq : m / 2 ^ i < 2 * 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (pow2_pos i), Nat.mul_comm]
    exact hm
  have hr : m % 2 ^ i < 2 ^ i := Nat.mod_lt m (pow2_pos i)
  have hdecomp : m = 2 ^ i * (m / 2 ^ i) + m % 2 ^ i := (Nat.div_add_mod m (2 ^ i)).symm
  have hle : m / 2 ^ i + 2 ≤ 2 * 2 ^ k := by omega
  have hmul : 2 ^ i * (m / 2 ^ i + 2) ≤ 2 ^ i * (2 * 2 ^ k) := Nat.mul_le_mul_left (2 ^ i) hle
  rw [Nat.mul_add] at hmul
  omega

theorem sub_pow2_lt {a m i : Nat} (hm : m < 2 ^ a) : m - 2 ^ i < 2 ^ a :=
  Nat.lt_of_le_of_lt (Nat.sub_le m (2 ^ i)) hm

theorem eq_zero_of_all_bit_false {a m : Nat} (hm : m < 2 ^ a)
    (h : ∀ i < a, bit m i = false) : m = 0 := by
  induction a generalizing m with
  | zero => simp at hm; omega
  | succ a ih =>
    have h0 : m % 2 = 0 := by
      have := h 0 (by omega)
      rw [bit_eq_false_iff] at this
      simpa using this
    have hdiv_lt : m / 2 < 2 ^ a := by
      rw [Nat.pow_succ] at hm; omega
    have hdiv_bits : ∀ i < a, bit (m / 2) i = false := by
      intro i hi
      have h1 := h (i + 1) (by omega)
      rw [bit_eq_false_iff] at h1 ⊢
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at h1
      exact h1
    have hq0 := ih hdiv_lt hdiv_bits
    omega

def rowStepAbsent (r : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if bit m r then 0 else f m

def bwdRowStepPresent (a r : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if bit m r then f (m - 2 ^ r)
  else f (m + 2 ^ r) +
    if r + 1 < a && !bit m (r + 1) then f (m + 2 ^ (r + 1)) else 0

def bwdRowStep (a r : Nat) (col : Nat) (f : Nat → Nat) : Nat → Nat :=
  if bit col r then bwdRowStepPresent a r f else rowStepAbsent r f

def fwdRowStepAbsent (r : Nat) (v : Nat → Nat) (m : Nat) : Nat :=
  if bit m r then 0 else v m

def fwdRowStepPresent (a r : Nat) (v : Nat → Nat) (m : Nat) : Nat :=
  if bit m r then v (m - 2 ^ r)
  else v (m + 2 ^ r) +
    if r + 1 < a && bit m (r + 1) then v (m - 2 ^ (r + 1)) else 0

def fwdRowStep (a r col : Nat) (v : Nat → Nat) : Nat → Nat :=
  if bit col r then fwdRowStepPresent a r v else fwdRowStepAbsent r v

def fwdColFrom (a : Nat) (col : Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, v => v
  | k + 1, v => fwdRowStep a k col (fwdColFrom a col k v)

def fwdCol (a col : Nat) (v : Nat → Nat) : Nat → Nat :=
  fwdColFrom a col a v

def bwdColFrom (a col : Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, f => f
  | k + 1, f => bwdColFrom a col k (bwdRowStep a k col f)

def bwdCol (a col : Nat) (f : Nat → Nat) : Nat → Nat :=
  bwdColFrom a col a f

def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

def dotSum (N : Nat) (v f : Nat → Nat) : Nat :=
  sumFin N (fun m => v m * f m)

theorem sumFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumFin_add (n : Nat) (f g : Nat → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_le_sumFin {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumFin_single_le {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    f k ≤ sumFin n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumFin]
    by_cases hkn : k = n
    · subst hkn; omega
    · have := ih (by omega); omega

/-- Swap-pairing bijection on `m < 2^a` flipping bit `r`. -/
theorem sumFin_flip_bit {a r : Nat} (hr : r < a) (g : Nat → Nat) :
    sumFin (2 ^ a) (fun m => if bit m r then g (m - 2 ^ r) else 0) =
      sumFin (2 ^ a) (fun m => if bit m r then 0 else g m) := by
  have hblock : ∀ k : Nat,
      sumFin (k * 2 ^ (r + 1)) (fun m => if bit m r then g (m - 2 ^ r) else 0) =
        sumFin (k * 2 ^ (r + 1)) (fun m => if bit m r then 0 else g m) := by
    intro k
    induction k with
    | zero => simp [sumFin]
    | succ k ih =>
      have hsplit : ∀ (base len : Nat) (h : Nat → Nat),
          sumFin (base + len) h = sumFin base h + sumFin len (fun t => h (base + t)) := by
        intro base len h
        induction len with
        | zero => simp [sumFin]
        | succ len ih2 =>
          rw [← Nat.add_assoc, sumFin, ih2, sumFin, Nat.add_assoc]
      have hstep : (k + 1) * 2 ^ (r + 1) = k * 2 ^ (r + 1) + 2 ^ r + 2 ^ r := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ]; omega
      rw [hstep, hsplit, hsplit, hsplit, hsplit, ih]
      have hlo : ∀ t < 2 ^ r, bit (k * 2 ^ (r + 1) + t) r = false := by
        intro t ht
        rw [bit_eq_false_iff]
        have h1 : k * 2 ^ (r + 1) = 2 ^ r * (2 * k) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm k (2 ^ r), Nat.mul_assoc, Nat.mul_comm k 2]
        rw [h1, Nat.mul_add_div (pow2_pos r), Nat.div_eq_of_lt ht]
        omega
      have hhi : ∀ t < 2 ^ r, bit (k * 2 ^ (r + 1) + 2 ^ r + t) r = true := by
        intro t ht
        rw [bit_eq_true_iff]
        have h1 : k * 2 ^ (r + 1) + 2 ^ r = 2 ^ r * (2 * k + 1) := by
          have hk2 : k * 2 ^ (r + 1) = 2 ^ r * (2 * k) := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm k (2 ^ r), Nat.mul_assoc, Nat.mul_comm k 2]
          rw [Nat.mul_add, Nat.mul_one, hk2]
        rw [h1, Nat.mul_add_div (pow2_pos r), Nat.div_eq_of_lt ht]
        omega
      have hL1 : sumFin (2 ^ r) (fun t => if bit (k * 2 ^ (r + 1) + t) r then
          g (k * 2 ^ (r + 1) + t - 2 ^ r) else 0) = 0 :=
        Eq.trans (sumFin_congr (fun t ht => by simp [hlo t ht])) (sumFin_zero (2 ^ r))
      have hR2 : sumFin (2 ^ r) (fun t => if bit (k * 2 ^ (r + 1) + 2 ^ r + t) r then 0 else
          g (k * 2 ^ (r + 1) + 2 ^ r + t)) = 0 :=
        Eq.trans (sumFin_congr (fun t ht => by simp [hhi t ht])) (sumFin_zero (2 ^ r))
      have hMatch :
          sumFin (2 ^ r) (fun t => if bit (k * 2 ^ (r + 1) + 2 ^ r + t) r then
            g (k * 2 ^ (r + 1) + 2 ^ r + t - 2 ^ r) else 0) =
          sumFin (2 ^ r) (fun t => if bit (k * 2 ^ (r + 1) + t) r then 0 else
            g (k * 2 ^ (r + 1) + t)) := by
        apply sumFin_congr
        intro t ht
        simp only [hhi t ht, hlo t ht, ↓reduceIte, Bool.false_eq_true]
        congr 1; omega
      rw [hL1, hR2, hMatch]
      omega
  obtain ⟨j, rfl⟩ : ∃ j, a = (r + 1) + j := ⟨a - (r + 1), by omega⟩
  have hpow : 2 ^ ((r + 1) + j) = 2 ^ j * 2 ^ (r + 1) := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  exact hblock (2 ^ j)

theorem dotSum_fwdRowStepAbsent {a r : Nat} (v f : Nat → Nat) :
    dotSum (2 ^ a) (fwdRowStepAbsent r v) f = dotSum (2 ^ a) v (rowStepAbsent r f) := by
  unfold dotSum fwdRowStepAbsent rowStepAbsent
  apply sumFin_congr
  intro m _
  cases bit m r <;> simp

theorem dotSum_fwdRowStepPresent {a r : Nat} (hr : r < a) (v f : Nat → Nat) :
    dotSum (2 ^ a) (fwdRowStepPresent a r v) f = dotSum (2 ^ a) v (bwdRowStepPresent a r f) := by
  unfold dotSum fwdRowStepPresent bwdRowStepPresent
  have hLHS :
      sumFin (2 ^ a) (fun m =>
        (if bit m r then v (m - 2 ^ r)
         else v (m + 2 ^ r) + if r + 1 < a && bit m (r + 1) then v (m - 2 ^ (r + 1)) else 0) * f m) =
      sumFin (2 ^ a) (fun m => if bit m r then v (m - 2 ^ r) * f m else 0) +
      sumFin (2 ^ a) (fun m => if bit m r then 0 else v (m + 2 ^ r) * f m) +
      sumFin (2 ^ a) (fun m =>
        if !bit m r && decide (r + 1 < a) && bit m (r + 1) then v (m - 2 ^ (r + 1)) * f m else 0) := by
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr
    intro m _
    cases hmr : bit m r <;> simp [Nat.add_mul]
    split <;> simp
  have hRHS :
      sumFin (2 ^ a) (fun m =>
        v m * (if bit m r then f (m - 2 ^ r)
               else f (m + 2 ^ r) + if r + 1 < a && !bit m (r + 1) then f (m + 2 ^ (r + 1)) else 0)) =
      sumFin (2 ^ a) (fun m => if bit m r then 0 else v m * f (m + 2 ^ r)) +
      sumFin (2 ^ a) (fun m => if bit m r then v m * f (m - 2 ^ r) else 0) +
      sumFin (2 ^ a) (fun m =>
        if !bit m r && decide (r + 1 < a) && !bit m (r + 1) then v m * f (m + 2 ^ (r + 1)) else 0) := by
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr
    intro m _
    cases hmr : bit m r <;> simp [Nat.mul_add]
    split <;> simp
  rw [hLHS, hRHS]
  have h1 : sumFin (2 ^ a) (fun m => if bit m r then v (m - 2 ^ r) * f m else 0) =
      sumFin (2 ^ a) (fun m => if bit m r then 0 else v m * f (m + 2 ^ r)) := by
    have hs := sumFin_flip_bit hr (fun m => v m * f (m + 2 ^ r))
    rw [← hs]
    apply sumFin_congr
    intro m _
    by_cases hmr : bit m r = true
    · simp only [hmr, ↓reduceIte, Nat.sub_add_cancel (pow2_le_of_bit hmr)]
    · simp [hmr]
  have h2 : sumFin (2 ^ a) (fun m => if bit m r then 0 else v (m + 2 ^ r) * f m) =
      sumFin (2 ^ a) (fun m => if bit m r then v m * f (m - 2 ^ r) else 0) := by
    have hs := sumFin_flip_bit hr (fun m => v (m + 2 ^ r) * f m)
    rw [← hs]
    apply sumFin_congr
    intro m _
    by_cases hmr : bit m r = true
    · simp only [hmr, ↓reduceIte, Nat.sub_add_cancel (pow2_le_of_bit hmr)]
    · simp [hmr]
  have h3 :
      sumFin (2 ^ a) (fun m =>
        if !bit m r && decide (r + 1 < a) && bit m (r + 1) then v (m - 2 ^ (r + 1)) * f m else 0) =
      sumFin (2 ^ a) (fun m =>
        if !bit m r && decide (r + 1 < a) && !bit m (r + 1) then v m * f (m + 2 ^ (r + 1)) else 0) := by
    by_cases hr1 : r + 1 < a
    · have hs := sumFin_flip_bit hr1 (fun m => if !bit m r then v m * f (m + 2 ^ (r + 1)) else 0)
      have hL : sumFin (2 ^ a) (fun m =>
          if !bit m r && decide (r + 1 < a) && bit m (r + 1) then v (m - 2 ^ (r + 1)) * f m else 0) =
        sumFin (2 ^ a) (fun m =>
          if bit m (r + 1) then
            (if !bit (m - 2 ^ (r + 1)) r then v (m - 2 ^ (r + 1)) * f (m - 2 ^ (r + 1) + 2 ^ (r + 1)) else 0)
          else 0) := by
        apply sumFin_congr
        intro m _
        by_cases hm1 : bit m (r + 1) = true
        · rw [bit_sub_pow2_ne hm1 (by omega), Nat.sub_add_cancel (pow2_le_of_bit hm1)]
          simp [hr1, hm1]
        · simp [hm1]
      have hR : sumFin (2 ^ a) (fun m =>
          if !bit m r && decide (r + 1 < a) && !bit m (r + 1) then v m * f (m + 2 ^ (r + 1)) else 0) =
        sumFin (2 ^ a) (fun m =>
          if bit m (r + 1) then 0 else (if !bit m r then v m * f (m + 2 ^ (r + 1)) else 0)) := by
        apply sumFin_congr
        intro m _
        cases bit m (r + 1) <;> simp [hr1]
      rw [hL, hR, hs]
    · simp [hr1]
  rw [h1, h2, h3]

theorem dotSum_fwdRowStep {a r col : Nat} (hr : r < a) (v f : Nat → Nat) :
    dotSum (2 ^ a) (fwdRowStep a r col v) f = dotSum (2 ^ a) v (bwdRowStep a r col f) := by
  unfold fwdRowStep bwdRowStep
  split
  · exact dotSum_fwdRowStepPresent hr v f
  · exact dotSum_fwdRowStepAbsent v f

theorem dotSum_fwdColFrom {a col : Nat} : ∀ (k : Nat), k ≤ a → ∀ (v f : Nat → Nat),
    dotSum (2 ^ a) (fwdColFrom a col k v) f = dotSum (2 ^ a) v (bwdColFrom a col k f)
  | 0, _, _, _ => rfl
  | k + 1, hk, v, f => by
    simp only [fwdColFrom, bwdColFrom]
    rw [dotSum_fwdRowStep (by omega), dotSum_fwdColFrom k (by omega)]

theorem dotSum_fwdCol {a col : Nat} (v f : Nat → Nat) :
    dotSum (2 ^ a) (fwdCol a col v) f = dotSum (2 ^ a) v (bwdCol a col f) :=
  dotSum_fwdColFrom a (Nat.le_refl _) v f

def e0Vec (m : Nat) : Nat := if m == 0 then 1 else 0

def fwdCols (a : Nat) : List Nat → (Nat → Nat) → (Nat → Nat)
  | [], v => v
  | col :: rest, v => fwdCols a rest (fwdCol a col v)

theorem dotSum_e0_left {a : Nat} (f : Nat → Nat) :
    dotSum (2 ^ a) e0Vec f = f 0 := by
  have h1 : ∀ n : Nat, 0 < n → sumFin n (fun m => e0Vec m * f m) = f 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [sumFin, e0Vec]
      | succ n =>
        rw [sumFin, ih (by omega)]
        simp [e0Vec]
  exact h1 (2 ^ a) (pow2_pos a)

theorem dotSum_e0_right {a : Nat} (v : Nat → Nat) :
    dotSum (2 ^ a) v e0Vec = v 0 := by
  have h1 : ∀ n : Nat, 0 < n → sumFin n (fun m => v m * e0Vec m) = v 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [sumFin, e0Vec]
      | succ n =>
        rw [sumFin, ih (by omega)]
        simp [e0Vec]
  exact h1 (2 ^ a) (pow2_pos a)

/-- Monotonicity of `bwdRowStep` and `bwdCol`. -/
theorem bwdRowStep_mono {a r col : Nat} {f g : Nat → Nat}
    (h : ∀ m < 2 ^ a, f m ≤ g m) (hr : r < a) :
    ∀ m < 2 ^ a, bwdRowStep a r col f m ≤ bwdRowStep a r col g m := by
  intro m hm
  simp only [bwdRowStep]
  split
  · simp only [bwdRowStepPresent]
    by_cases hmr : bit m r = true
    · rw [if_pos hmr, if_pos hmr]; exact h _ (sub_pow2_lt hm)
    · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
      rw [if_neg hmr, if_neg hmr]
      have h1 := h _ (add_pow2_lt hm hr hmf)
      by_cases h2 : r + 1 < a ∧ bit m (r + 1) = false
      · have hb : (decide (r + 1 < a) && !bit m (r + 1)) = true := by simp [h2.1, h2.2]
        rw [if_pos hb, if_pos hb]
        have h3 := h _ (add_pow2_lt hm h2.1 h2.2)
        omega
      · have hb : (decide (r + 1 < a) && !bit m (r + 1)) = false := by
          by_cases hr1 : r + 1 < a
          · have hmt : bit m (r + 1) = true := by
              cases hm1 : bit m (r + 1) with
              | true => rfl
              | false => exact absurd ⟨hr1, hm1⟩ h2
            simp [hr1, hmt]
          · simp [hr1]
        simp [hb]; exact h1
  · simp only [rowStepAbsent]
    by_cases hmr : bit m r = true
    · simp [hmr]
    · simp [hmr]; exact h m hm

theorem bwdCol_mono {a col : Nat} {f g : Nat → Nat}
    (h : ∀ m < 2 ^ a, f m ≤ g m) :
    ∀ m < 2 ^ a, bwdCol a col f m ≤ bwdCol a col g m := by
  have haux : ∀ k, k ≤ a → ∀ f g : Nat → Nat,
      (∀ m < 2 ^ a, f m ≤ g m) → ∀ m < 2 ^ a, bwdColFrom a col k f m ≤ bwdColFrom a col k g m := by
    intro k
    induction k with
    | zero => intro _ _ _ hle m hm; exact hle m hm
    | succ k ih =>
      intro hk f g hle m hm
      simp only [bwdColFrom]
      exact ih (by omega) _ _ (bwdRowStep_mono hle (by omega)) m hm
  exact haux a (Nat.le_refl _) f g h

/-- Numeric semantics only: an independent exact backward fold over column masks.
The empty suffix is `e0Vec`; a cons applies `bwdCol` to the remaining suffix.
No equivalence with a geometric counting function is asserted. -/
def suffixCount (a : Nat) : List Nat → Nat → Nat
  | [] => e0Vec
  | col :: rest => bwdCol a col (suffixCount a rest)

/-- Definitional numeric recurrence; the bound parameter preserves the caller interface. -/
theorem bwdCol_suffixCount {a col : Nat} (rest : List Nat) {m : Nat}
    (_hm : m < 2 ^ a) :
    bwdCol a col (suffixCount a rest) m = suffixCount a (col :: rest) m := by
  rfl

end PhaseDCompute
