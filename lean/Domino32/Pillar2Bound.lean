import Domino32.MatrixDet

namespace Domino32

/-! # Pillar 2 Degree-Sequence Reduction & Pure-Kernel 15-Point Verification

Pure rational (`Q`) and natural-number (`Nat`) arithmetic proving that for every
32-vertex degree sequence `(n₁, n₂, n₃, n₄)` with `n₁ + n₂ + n₃ + n₄ = 32` and
even degree sum `n₁ + 2*n₂ + 3*n₃ + 4*n₄ ≤ 92` (i.e. `E ≤ 46`):

  `2^(2*n₂) * 3^(2*n₃) * 4^(2*n₄) * (32 - X n₃ n₄)^32 < 32^32 * 1895^8`,

where `X n₃ n₄ = max((2*n₃ + 2*n₄) / 9, (5*n₃ + 6*n₄) / 24)`.

All numerical checks use pure-kernel `decide` on `Nat` (0 `Lean.ofReduceBool`).
-/

/-! ## Elementary `Q` arithmetic helpers -/

theorem q_add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  change Q.nonneg ((b + c) - (a + c))
  have heq : (b + c) - (a + c) = b - a := by domino_ring
  rw [heq]; exact h

theorem q_add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  change Q.nonneg ((c + b) - (c + a))
  have heq : (c + b) - (c + a) = b - a := by domino_ring
  rw [heq]; exact h

theorem q_mul_lt_mul_of_pos_right {a b c : Q} (hab : a < b) (hc : (0 : Q) < c) :
    a * c < b * c := by
  refine ⟨Q.mul_le_mul_of_nonneg_right hab.1 hc.1, ?_⟩
  intro hle
  have hinv : (0 : Q) ≤ Q.inv c := (Q.inv_pos hc).1
  have hm := Q.mul_le_mul_of_nonneg_right hle hinv
  have hba : b ≤ a := by
    have h1 : b * c * Q.inv c = b := by
      calc b * c * Q.inv c = b * (c * Q.inv c) := by domino_ring
        _ = b * 1 := by rw [Q.mul_inv_cancel c (Q.ne_zero_of_pos hc)]
        _ = b := by domino_ring
    have h2 : a * c * Q.inv c = a := by
      calc a * c * Q.inv c = a * (c * Q.inv c) := by domino_ring
        _ = a * 1 := by rw [Q.mul_inv_cancel c (Q.ne_zero_of_pos hc)]
        _ = a := by domino_ring
    rwa [h1, h2] at hm
  exact hab.2 hba

private theorem q_nat_ne_zero {n : Nat} (h : 0 < n) : ((n : Nat) : Q) ≠ 0 :=
  Q.ne_zero_of_pos (Q.natCast_pos h)

private theorem q_mul_inv_nat {n : Nat} (h : 0 < n) : ((n : Nat) : Q) * Q.inv ((n : Nat) : Q) = 1 :=
  Q.mul_inv_cancel _ (q_nat_ne_zero h)

private theorem q_frac_nat {a b q : Nat} (hb : 0 < b) (heq : a = q * b) :
    ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) = ((q : Nat) : Q) := by
  have ha : ((a : Nat) : Q) = ((q : Nat) : Q) * ((b : Nat) : Q) := by rw [heq, Q.natCast_mul]
  calc ((a : Nat) : Q) * Q.inv ((b : Nat) : Q)
      = ((q : Nat) : Q) * (((b : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by rw [ha]; domino_ring
    _ = ((q : Nat) : Q) * 1 := by rw [q_mul_inv_nat hb]
    _ = ((q : Nat) : Q) := by domino_ring

private theorem q_frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) ≤ ((c : Nat) : Q) * Q.inv ((d : Nat) : Q) := by
  have hq : ((a * d : Nat) : Q) ≤ ((c * b : Nat) : Q) := (Q.natCast_le_iff _ _).mpr h
  have hinv : (0 : Q) ≤ Q.inv ((b : Nat) : Q) * Q.inv ((d : Nat) : Q) :=
    Q.mul_nonneg (Q.inv_pos (Q.natCast_pos hb)).1 (Q.inv_pos (Q.natCast_pos hd)).1
  have hm := Q.mul_le_mul_of_nonneg_right hq hinv
  rw [Q.natCast_mul, Q.natCast_mul] at hm
  have hl : ((a : Nat) : Q) * ((d : Nat) : Q) * (Q.inv ((b : Nat) : Q) * Q.inv ((d : Nat) : Q)) =
      ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by
    calc ((a : Nat) : Q) * ((d : Nat) : Q) * (Q.inv ((b : Nat) : Q) * Q.inv ((d : Nat) : Q))
        = (((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) * (((d : Nat) : Q) * Q.inv ((d : Nat) : Q)) := by domino_ring
      _ = (((a : Nat) : Q) * Q.inv ((b : Nat) : Q)) * 1 := by rw [q_mul_inv_nat hd]
      _ = ((a : Nat) : Q) * Q.inv ((b : Nat) : Q) := by domino_ring
  have hr : ((c : Nat) : Q) * ((b : Nat) : Q) * (Q.inv ((b : Nat) : Q) * Q.inv ((d : Nat) : Q)) =
      ((c : Nat) : Q) * Q.inv ((d : Nat) : Q) := by
    calc ((c : Nat) : Q) * ((b : Nat) : Q) * (Q.inv ((b : Nat) : Q) * Q.inv ((d : Nat) : Q))
        = (((c : Nat) : Q) * Q.inv ((d : Nat) : Q)) * (((b : Nat) : Q) * Q.inv ((b : Nat) : Q)) := by domino_ring
      _ = (((c : Nat) : Q) * Q.inv ((d : Nat) : Q)) * 1 := by rw [q_mul_inv_nat hb]
      _ = ((c : Nat) : Q) * Q.inv ((d : Nat) : Q) := by domino_ring
  rwa [hl, hr] at hm

private theorem q_pow_one_left : ∀ k : Nat, (1 : Q) ^ k = 1
  | 0 => rfl
  | k + 1 => by
    change (1 : Q) ^ k * 1 = 1
    rw [q_pow_one_left k]; domino_ring

/-! ## Exact Pillar 2 `X(n3, n4)` and `F8(n2, n3, n4)` definitions -/

noncomputable def pillar2X1 (n3 n4 : Nat) : Q := ((2 * n3 + 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)
noncomputable def pillar2X2 (n3 n4 : Nat) : Q := ((5 * n3 + 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q)

noncomputable def pillar2X (n3 n4 : Nat) : Q :=
  if 16 * (n3 + n4) ≥ 15 * n3 + 18 * n4 then pillar2X1 n3 n4 else pillar2X2 n3 n4

theorem pillar2X_ge_left (n3 n4 : Nat) : pillar2X1 n3 n4 ≤ pillar2X n3 n4 := by
  unfold pillar2X pillar2X1 pillar2X2
  by_cases h : 16 * (n3 + n4) ≥ 15 * n3 + 18 * n4
  · rw [if_pos h]; exact Q.le_refl _
  · rw [if_neg h]
    exact q_frac_le (by omega) (by omega) (by omega)

theorem pillar2X_ge_right (n3 n4 : Nat) : pillar2X2 n3 n4 ≤ pillar2X n3 n4 := by
  unfold pillar2X pillar2X1 pillar2X2
  by_cases h : 16 * (n3 + n4) ≥ 15 * n3 + 18 * n4
  · rw [if_pos h]
    exact q_frac_le (by omega) (by omega) (by omega)
  · rw [if_neg h]; exact Q.le_refl _

theorem pillar2X_le_of_both {n3 n4 : Nat} {y : Q}
    (h1 : pillar2X1 n3 n4 ≤ y) (h2 : pillar2X2 n3 n4 ≤ y) :
    pillar2X n3 n4 ≤ y := by
  unfold pillar2X
  split
  · exact h1
  · exact h2

theorem pillar2X_le_8 {n3 n4 : Nat} (hle : n3 + n4 ≤ 32) :
    pillar2X n3 n4 ≤ ((8 : Nat) : Q) := by
  apply pillar2X_le_of_both
  · unfold pillar2X1
    have hq : ((2 * n3 + 2 * n4 : Nat) : Q) ≤ ((72 : Nat) : Q) := (Q.natCast_le_iff _ _).mpr (by omega)
    have hm := Q.mul_le_mul_of_nonneg_right hq (Q.inv_pos (Q.natCast_pos (by omega : 0 < 9))).1
    have h8 := q_frac_nat (a := 72) (b := 9) (q := 8) (by omega) (by omega)
    rwa [h8] at hm
  · unfold pillar2X2
    have hq : ((5 * n3 + 6 * n4 : Nat) : Q) ≤ ((192 : Nat) : Q) := (Q.natCast_le_iff _ _).mpr (by omega)
    have hm := Q.mul_le_mul_of_nonneg_right hq (Q.inv_pos (Q.natCast_pos (by omega : 0 < 24))).1
    have h8 := q_frac_nat (a := 192) (b := 24) (q := 8) (by omega) (by omega)
    rwa [h8] at hm

theorem sub_pillar2X_ge_24 {n3 n4 : Nat} (hle : n3 + n4 ≤ 32) :
    ((24 : Nat) : Q) ≤ ((32 : Nat) : Q) - pillar2X n3 n4 := by
  have hx := pillar2X_le_8 hle
  change Q.nonneg ((((32 : Nat) : Q) - pillar2X n3 n4) - ((24 : Nat) : Q))
  have h1 : (((32 : Nat) : Q) - pillar2X n3 n4) - ((24 : Nat) : Q) = ((8 : Nat) : Q) - pillar2X n3 n4 := by
    have hadd : ((24 : Nat) : Q) + ((8 : Nat) : Q) = ((32 : Nat) : Q) := by rw [← Q.natCast_add]
    rw [← hadd]; domino_ring
  rw [h1]; exact hx

theorem pillar2X_step_n3 (n3 n4 : Nat) :
    pillar2X (n3 + 1) n4 ≤ pillar2X n3 n4 + ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by
  apply pillar2X_le_of_both
  · have h1 : pillar2X1 (n3 + 1) n4 = pillar2X1 n3 n4 + ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by
      unfold pillar2X1
      rw [show 2 * (n3 + 1) + 2 * n4 = (2 * n3 + 2 * n4) + 2 by omega, Q.natCast_add]
      domino_ring
    rw [h1]
    exact q_add_le_add_right (pillar2X_ge_left n3 n4) _
  · have h2 : pillar2X2 (n3 + 1) n4 = pillar2X2 n3 n4 + ((5 : Nat) : Q) * Q.inv ((24 : Nat) : Q) := by
      unfold pillar2X2
      rw [show 5 * (n3 + 1) + 6 * n4 = (5 * n3 + 6 * n4) + 5 by omega, Q.natCast_add]
      domino_ring
    have hcmp : ((5 : Nat) : Q) * Q.inv ((24 : Nat) : Q) ≤ ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) :=
      q_frac_le (by omega) (by omega) (by omega)
    rw [h2]
    exact Q.le_trans (q_add_le_add_right (pillar2X_ge_right n3 n4) _)
      (q_add_le_add_left hcmp _)

theorem pillar2X_step_2n3 (n3 n4 : Nat) :
    pillar2X (n3 + 2) n4 ≤ pillar2X n3 n4 + ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by
  have h1 := pillar2X_step_n3 n3 n4
  have h2 := pillar2X_step_n3 (n3 + 1) n4
  have h3 := Q.le_trans h2 (q_add_le_add_right h1 _)
  have h22 : ((2 : Nat) : Q) + ((2 : Nat) : Q) = ((4 : Nat) : Q) := by rw [← Q.natCast_add]
  have h4 : (pillar2X n3 n4 + ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) +
      ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) =
      pillar2X n3 n4 + ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by
    rw [← h22]; domino_ring
  rwa [h4] at h3

theorem pillar2X_mono_n3 (n3 n4 : Nat) :
    pillar2X n3 n4 ≤ pillar2X (n3 + 1) n4 := by
  apply pillar2X_le_of_both
  · apply Q.le_trans _ (pillar2X_ge_left (n3 + 1) n4)
    unfold pillar2X1
    exact Q.mul_le_mul_of_nonneg_right
      ((Q.natCast_le_iff _ _).mpr (by omega))
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < 9))).1
  · apply Q.le_trans _ (pillar2X_ge_right (n3 + 1) n4)
    unfold pillar2X2
    exact Q.mul_le_mul_of_nonneg_right
      ((Q.natCast_le_iff _ _).mpr (by omega))
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < 24))).1

theorem pillar2X_swap_4_to_3 (n3 n4 : Nat) (h4 : 1 ≤ n4) :
    pillar2X (n3 + 1) (n4 - 1) ≤ pillar2X n3 n4 := by
  apply pillar2X_le_of_both
  · apply Q.le_trans _ (pillar2X_ge_left n3 n4)
    unfold pillar2X1
    exact Q.mul_le_mul_of_nonneg_right
      ((Q.natCast_le_iff _ _).mpr (by omega))
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < 9))).1
  · apply Q.le_trans _ (pillar2X_ge_right n3 n4)
    unfold pillar2X2
    exact Q.mul_le_mul_of_nonneg_right
      ((Q.natCast_le_iff _ _).mpr (by omega))
      (Q.inv_pos (Q.natCast_pos (by omega : 0 < 24))).1

/-- The exact 8th-power upper bound expression `F8(n₂, n₃, n₄)` in `Q` (without dividing by `32^32`). -/
noncomputable def pillar2F8 (n2 n3 n4 : Nat) : Q :=
  ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4) *
    (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32

theorem pillar2_base_nonneg (n2 n3 n4 : Nat) :
    (0 : Q) ≤ ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4) :=
  Q.mul_nonneg (Q.mul_nonneg (Q.pow_nonneg (Q.natCast_nonneg 2) _) (Q.pow_nonneg (Q.natCast_nonneg 3) _))
    (Q.pow_nonneg (Q.natCast_nonneg 4) _)

/-- Helper: if `24 ≤ u`, `u - δ ≤ v`, and `1 ≤ c * (1 - δ/24)^32` with `0 ≤ c`, then `u^32 ≤ c * v^32`. -/
theorem pow32_shift_bound {u v c δ : Q}
    (hu : ((24 : Nat) : Q) ≤ u) (hδ : (0 : Q) ≤ δ) (huv : u - δ ≤ v)
    (hc_nn : (0 : Q) ≤ c)
    (hratio : (0 : Q) ≤ (1 : Q) - δ * Q.inv ((24 : Nat) : Q))
    (hfactor : (1 : Q) ≤ c * ((1 : Q) - δ * Q.inv ((24 : Nat) : Q)) ^ 32) :
    u ^ 32 ≤ c * v ^ 32 := by
  have hu_nn : (0 : Q) ≤ u := Q.le_trans (Q.natCast_nonneg 24) hu
  have hstep : u * ((1 : Q) - δ * Q.inv ((24 : Nat) : Q)) ≤ v := by
    have h1 : δ ≤ u * (δ * Q.inv ((24 : Nat) : Q)) := by
      have hm := Q.mul_le_mul_of_nonneg_right hu (Q.mul_nonneg hδ (Q.inv_pos (Q.natCast_pos (by omega : 0 < 24))).1)
      have h24 : ((24 : Nat) : Q) * (δ * Q.inv ((24 : Nat) : Q)) = δ := by
        calc ((24 : Nat) : Q) * (δ * Q.inv ((24 : Nat) : Q))
            = (((24 : Nat) : Q) * Q.inv ((24 : Nat) : Q)) * δ := by domino_ring
          _ = 1 * δ := by rw [q_mul_inv_nat (by omega : 0 < 24)]
          _ = δ := by domino_ring
      rwa [h24] at hm
    have h2 : u * ((1 : Q) - δ * Q.inv ((24 : Nat) : Q)) ≤ u - δ := by
      change Q.nonneg ((u - δ) - u * ((1 : Q) - δ * Q.inv ((24 : Nat) : Q)))
      have heq : (u - δ) - u * ((1 : Q) - δ * Q.inv ((24 : Nat) : Q)) =
          u * (δ * Q.inv ((24 : Nat) : Q)) - δ := by domino_ring
      rw [heq]; exact h1
    exact Q.le_trans h2 huv
  have hpow : (u * ((1 : Q) - δ * Q.inv ((24 : Nat) : Q))) ^ 32 ≤ v ^ 32 :=
    Q.pow_le_pow (Q.mul_nonneg hu_nn hratio) hstep 32
  rw [Q.pow_mul_distrib] at hpow
  have hm1 := Q.mul_le_mul_of_nonneg_left hpow hc_nn
  have hm2 := Q.mul_le_mul_of_nonneg_right hfactor (Q.pow_nonneg hu_nn 32)
  generalize u ^ 32 = u32 at hm1 hm2 ⊢
  generalize v ^ 32 = v32 at hm1 ⊢
  generalize ((1 : Q) - δ * Q.inv ((24 : Nat) : Q)) ^ 32 = r32 at hm1 hm2 ⊢
  have hstep1 : u32 ≤ c * (u32 * r32) := by
    have heq1 : 1 * u32 = u32 := by domino_ring
    have heq2 : (c * r32) * u32 = c * (u32 * r32) := by domino_ring
    rwa [heq1, heq2] at hm2
  exact Q.le_trans hstep1 hm1

/-! ## Pure-kernel numeric factor checks (0 `Lean.ofReduceBool`) -/

private theorem one_sub_2_216 :
    (1 : Q) - (((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) * Q.inv ((24 : Nat) : Q) =
      ((107 : Nat) : Q) * Q.inv ((108 : Nat) : Q) := by
  have h216 : ((9 : Nat) : Q) * ((24 : Nat) : Q) = ((216 : Nat) : Q) := by rw [← Q.natCast_mul]
  have h108 : ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q) = Q.inv ((108 : Nat) : Q) := by
    have hmul : ((2 : Nat) : Q) * ((108 : Nat) : Q) = ((9 : Nat) : Q) * ((24 : Nat) : Q) := by
      rw [← Q.natCast_mul, ← Q.natCast_mul]
    calc ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q)
        = ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q) *
            (((108 : Nat) : Q) * Q.inv ((108 : Nat) : Q)) := by rw [q_mul_inv_nat (by omega : 0 < 108)]; domino_ring
      _ = (((2 : Nat) : Q) * ((108 : Nat) : Q)) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q) * Q.inv ((108 : Nat) : Q) := by domino_ring
      _ = (((9 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) * (((24 : Nat) : Q) * Q.inv ((24 : Nat) : Q)) * Q.inv ((108 : Nat) : Q) := by rw [hmul]; domino_ring
      _ = 1 * 1 * Q.inv ((108 : Nat) : Q) := by rw [q_mul_inv_nat (by omega : 0 < 9), q_mul_inv_nat (by omega : 0 < 24)]
      _ = Q.inv ((108 : Nat) : Q) := by domino_ring
  rw [h108]
  have hsum : ((107 : Nat) : Q) + ((1 : Nat) : Q) = ((108 : Nat) : Q) := by rw [← Q.natCast_add]
  have h1 : ((1 : Nat) : Q) = 1 := rfl
  rw [h1] at hsum
  calc (1 : Q) - Q.inv ((108 : Nat) : Q)
      = ((108 : Nat) : Q) * Q.inv ((108 : Nat) : Q) - Q.inv ((108 : Nat) : Q) := by rw [q_mul_inv_nat (by omega : 0 < 108)]
    _ = (((107 : Nat) : Q) + 1) * Q.inv ((108 : Nat) : Q) - Q.inv ((108 : Nat) : Q) := by rw [hsum]
    _ = ((107 : Nat) : Q) * Q.inv ((108 : Nat) : Q) := by domino_ring

private theorem one_sub_4_216 :
    (1 : Q) - (((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) * Q.inv ((24 : Nat) : Q) =
      ((53 : Nat) : Q) * Q.inv ((54 : Nat) : Q) := by
  have h54 : ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q) = Q.inv ((54 : Nat) : Q) := by
    have hmul : ((4 : Nat) : Q) * ((54 : Nat) : Q) = ((9 : Nat) : Q) * ((24 : Nat) : Q) := by
      rw [← Q.natCast_mul, ← Q.natCast_mul]
    calc ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q)
        = ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q) *
            (((54 : Nat) : Q) * Q.inv ((54 : Nat) : Q)) := by rw [q_mul_inv_nat (by omega : 0 < 54)]; domino_ring
      _ = (((4 : Nat) : Q) * ((54 : Nat) : Q)) * Q.inv ((9 : Nat) : Q) * Q.inv ((24 : Nat) : Q) * Q.inv ((54 : Nat) : Q) := by domino_ring
      _ = (((9 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) * (((24 : Nat) : Q) * Q.inv ((24 : Nat) : Q)) * Q.inv ((54 : Nat) : Q) := by rw [hmul]; domino_ring
      _ = 1 * 1 * Q.inv ((54 : Nat) : Q) := by rw [q_mul_inv_nat (by omega : 0 < 9), q_mul_inv_nat (by omega : 0 < 24)]
      _ = Q.inv ((54 : Nat) : Q) := by domino_ring
  rw [h54]
  have hsum : ((53 : Nat) : Q) + ((1 : Nat) : Q) = ((54 : Nat) : Q) := by rw [← Q.natCast_add]
  have h1 : ((1 : Nat) : Q) = 1 := rfl
  rw [h1] at hsum
  calc (1 : Q) - Q.inv ((54 : Nat) : Q)
      = ((54 : Nat) : Q) * Q.inv ((54 : Nat) : Q) - Q.inv ((54 : Nat) : Q) := by rw [q_mul_inv_nat (by omega : 0 < 54)]
    _ = (((53 : Nat) : Q) + 1) * Q.inv ((54 : Nat) : Q) - Q.inv ((54 : Nat) : Q) := by rw [hsum]
    _ = ((53 : Nat) : Q) * Q.inv ((54 : Nat) : Q) := by domino_ring

private theorem check_factor_12_to_23 :
    (1 : Q) ≤ ((9 : Nat) : Q) * ((1 : Q) - (((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) * Q.inv ((24 : Nat) : Q)) ^ 32 := by
  rw [one_sub_2_216, Q.pow_mul_distrib]
  have hnat : 108 ^ 32 ≤ 9 * 107 ^ 32 := by decide
  have hq : ((108 ^ 32 : Nat) : Q) ≤ ((9 * 107 ^ 32 : Nat) : Q) := (Q.natCast_le_iff _ _).mpr hnat
  have hinv_pos : (0 : Q) < (Q.inv ((108 : Nat) : Q)) ^ 32 :=
    Q.pow_pos (Q.inv_pos (Q.natCast_pos (by omega : 0 < 108))) 32
  have hm := Q.mul_le_mul_of_nonneg_right hq hinv_pos.1
  have hlhs : ((108 ^ 32 : Nat) : Q) * (Q.inv ((108 : Nat) : Q)) ^ 32 = 1 := by
    rw [Q.natCast_pow, ← Q.pow_mul_distrib, q_mul_inv_nat (by omega : 0 < 108), q_pow_one_left]
  have hrhs : ((9 * 107 ^ 32 : Nat) : Q) * (Q.inv ((108 : Nat) : Q)) ^ 32 =
      ((9 : Nat) : Q) * (((107 : Nat) : Q) ^ 32 * (Q.inv ((108 : Nat) : Q)) ^ 32) := by
    rw [Q.natCast_mul, Q.natCast_pow]
    generalize ((107 : Nat) : Q) ^ 32 = a
    generalize (Q.inv ((108 : Nat) : Q)) ^ 32 = b
    domino_ring
  rwa [hlhs, hrhs] at hm

private theorem check_factor_22_to_33 :
    (1 : Q) ≤ (((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) *
      ((1 : Q) - (((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) * Q.inv ((24 : Nat) : Q)) ^ 32 := by
  rw [one_sub_4_216, Q.pow_mul_distrib]
  have hnat : 16 * 54 ^ 32 ≤ 81 * 53 ^ 32 := by decide
  have hq : ((16 * 54 ^ 32 : Nat) : Q) ≤ ((81 * 53 ^ 32 : Nat) : Q) := (Q.natCast_le_iff _ _).mpr hnat
  have hinv_pos : (0 : Q) < Q.inv ((16 : Nat) : Q) * (Q.inv ((54 : Nat) : Q)) ^ 32 :=
    Q.mul_pos (Q.inv_pos (Q.natCast_pos (by omega : 0 < 16)))
      (Q.pow_pos (Q.inv_pos (Q.natCast_pos (by omega : 0 < 54))) 32)
  have hm := Q.mul_le_mul_of_nonneg_right hq hinv_pos.1
  have hlhs : ((16 * 54 ^ 32 : Nat) : Q) * (Q.inv ((16 : Nat) : Q) * (Q.inv ((54 : Nat) : Q)) ^ 32) = 1 := by
    rw [Q.natCast_mul, Q.natCast_pow]
    have h54 : ((54 : Nat) : Q) ^ 32 * (Q.inv ((54 : Nat) : Q)) ^ 32 = 1 := by
      rw [← Q.pow_mul_distrib, q_mul_inv_nat (by omega : 0 < 54), q_pow_one_left]
    generalize ((54 : Nat) : Q) ^ 32 = p54 at h54 ⊢
    generalize (Q.inv ((54 : Nat) : Q)) ^ 32 = q54 at h54 ⊢
    calc ((16 : Nat) : Q) * p54 * (Q.inv ((16 : Nat) : Q) * q54)
        = (((16 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) * (p54 * q54) := by domino_ring
      _ = 1 * 1 := by rw [q_mul_inv_nat (by omega : 0 < 16), h54]
      _ = 1 := by domino_ring
  have hrhs : ((81 * 53 ^ 32 : Nat) : Q) * (Q.inv ((16 : Nat) : Q) * (Q.inv ((54 : Nat) : Q)) ^ 32) =
      (((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) * (((53 : Nat) : Q) ^ 32 * (Q.inv ((54 : Nat) : Q)) ^ 32) := by
    rw [Q.natCast_mul, Q.natCast_pow]
    generalize ((53 : Nat) : Q) ^ 32 = a
    generalize (Q.inv ((54 : Nat) : Q)) ^ 32 = b
    domino_ring
  rwa [hlhs, hrhs] at hm

/-! ## Step 4a: Reduce `s ≤ 92` (even) to `s = 92` -/

theorem pillar2_reduce_to_92 :
    ∀ (d : Nat) (n1 n2 n3 n4 : Nat),
      n1 + n2 + n3 + n4 = 32 →
      n1 + 2 * n2 + 3 * n3 + 4 * n4 + 2 * d = 92 →
      ∃ n1' n2' n3' n4' : Nat,
        n1' + n2' + n3' + n4' = 32 ∧
        n1' + 2 * n2' + 3 * n3' + 4 * n4' = 92 ∧
        pillar2F8 n2 n3 n4 ≤ pillar2F8 n2' n3' n4'
  | 0, n1, n2, n3, n4, hsum, hdeg =>
    ⟨n1, n2, n3, n4, hsum, by omega, Q.le_refl _⟩
  | d + 1, n1, n2, n3, n4, hsum, hdeg => by
    have hlow : 2 ≤ n1 + n2 := by omega
    by_cases h11 : 2 ≤ n1
    · -- Move `(1, 1) → (2, 2)`
      obtain ⟨n1', n2', n3', n4', hs', hd', hle'⟩ :=
        pillar2_reduce_to_92 d (n1 - 2) (n2 + 2) n3 n4 (by omega) (by omega)
      refine ⟨n1', n2', n3', n4', hs', hd', Q.le_trans ?_ hle'⟩
      unfold pillar2F8
      have hpow : ((2 : Nat) : Q) ^ (2 * (n2 + 2)) = ((16 : Nat) : Q) * ((2 : Nat) : Q) ^ (2 * n2) := by
        rw [show 2 * (n2 + 2) = 4 + 2 * n2 by omega, Q.pow_add_eq, ← Q.natCast_pow]
      rw [hpow]
      have hterm_nn : (0 : Q) ≤ ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4) *
          (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 :=
        Q.mul_nonneg (pillar2_base_nonneg n2 n3 n4)
          (Q.pow_nonneg (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 (by omega))) 32)
      have h116 : (1 : Q) ≤ ((16 : Nat) : Q) := (Q.natCast_le_iff 1 16).mpr (by omega)
      have hm := Q.mul_le_mul_of_nonneg_right h116 hterm_nn
      generalize ((2 : Nat) : Q) ^ (2 * n2) = p2 at hm ⊢
      generalize ((3 : Nat) : Q) ^ (2 * n3) = p3 at hm ⊢
      generalize ((4 : Nat) : Q) ^ (2 * n4) = p4 at hm ⊢
      generalize (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 = qx at hm ⊢
      calc p2 * p3 * p4 * qx = 1 * (p2 * p3 * p4 * qx) := by domino_ring
        _ ≤ ((16 : Nat) : Q) * (p2 * p3 * p4 * qx) := hm
        _ = ((16 : Nat) : Q) * p2 * p3 * p4 * qx := by domino_ring
    · by_cases h12 : 1 ≤ n1 ∧ 1 ≤ n2
      · -- Move `(1, 2) → (2, 3)`: `(n1-1, n2, n3+1, n4)`
        obtain ⟨n1', n2', n3', n4', hs', hd', hle'⟩ :=
          pillar2_reduce_to_92 d (n1 - 1) n2 (n3 + 1) n4 (by omega) (by omega)
        refine ⟨n1', n2', n3', n4', hs', hd', Q.le_trans ?_ hle'⟩
        unfold pillar2F8
        have hpow : ((3 : Nat) : Q) ^ (2 * (n3 + 1)) = ((9 : Nat) : Q) * ((3 : Nat) : Q) ^ (2 * n3) := by
          rw [show 2 * (n3 + 1) = 2 + 2 * n3 by omega, Q.pow_add_eq, ← Q.natCast_pow]
        rw [hpow]
        have hshift : (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤
            ((9 : Nat) : Q) * (((32 : Nat) : Q) - pillar2X (n3 + 1) n4) ^ 32 := by
          apply pow32_shift_bound (sub_pillar2X_ge_24 (by omega))
            (Q.mul_nonneg (Q.natCast_nonneg 2) (Q.inv_pos (Q.natCast_pos (by omega : 0 < 9))).1)
          · have hst := pillar2X_step_n3 n3 n4
            change Q.nonneg ((((32 : Nat) : Q) - pillar2X (n3 + 1) n4) -
              ((((32 : Nat) : Q) - pillar2X n3 n4) - ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q)))
            have heq : (((32 : Nat) : Q) - pillar2X (n3 + 1) n4) -
                ((((32 : Nat) : Q) - pillar2X n3 n4) - ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) =
                (pillar2X n3 n4 + ((2 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) - pillar2X (n3 + 1) n4 := by domino_ring
            rw [heq]; exact hst
          · exact Q.natCast_nonneg 9
          · rw [one_sub_2_216]
            exact Q.mul_nonneg (Q.natCast_nonneg 107) (Q.inv_pos (Q.natCast_pos (by omega : 0 < 108))).1
          · exact check_factor_12_to_23
        have hm := Q.mul_le_mul_of_nonneg_left hshift (pillar2_base_nonneg n2 n3 n4)
        generalize ((2 : Nat) : Q) ^ (2 * n2) = p2 at hm ⊢
        generalize ((3 : Nat) : Q) ^ (2 * n3) = p3 at hm ⊢
        generalize ((4 : Nat) : Q) ^ (2 * n4) = p4 at hm ⊢
        generalize (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 = q1 at hm ⊢
        generalize (((32 : Nat) : Q) - pillar2X (n3 + 1) n4) ^ 32 = q2 at hm ⊢
        calc p2 * p3 * p4 * q1 ≤ p2 * p3 * p4 * (((9 : Nat) : Q) * q2) := hm
          _ = p2 * (((9 : Nat) : Q) * p3) * p4 * q2 := by domino_ring
      · -- Must have `2 ≤ n2`: move `(2, 2) → (3, 3)`
        have h22 : 2 ≤ n2 := by omega
        obtain ⟨n1', n2', n3', n4', hs', hd', hle'⟩ :=
          pillar2_reduce_to_92 d n1 (n2 - 2) (n3 + 2) n4 (by omega) (by omega)
        refine ⟨n1', n2', n3', n4', hs', hd', Q.le_trans ?_ hle'⟩
        unfold pillar2F8
        have hpow2 : ((2 : Nat) : Q) ^ (2 * n2) = ((16 : Nat) : Q) * ((2 : Nat) : Q) ^ (2 * (n2 - 2)) := by
          rw [show 2 * n2 = 4 + 2 * (n2 - 2) by omega, Q.pow_add_eq, ← Q.natCast_pow]
        have hpow3 : ((3 : Nat) : Q) ^ (2 * (n3 + 2)) = ((81 : Nat) : Q) * ((3 : Nat) : Q) ^ (2 * n3) := by
          rw [show 2 * (n3 + 2) = 4 + 2 * n3 by omega, Q.pow_add_eq, ← Q.natCast_pow]
        rw [hpow2, hpow3]
        have hshift : (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤
            (((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) * (((32 : Nat) : Q) - pillar2X (n3 + 2) n4) ^ 32 := by
          apply pow32_shift_bound (sub_pillar2X_ge_24 (by omega))
            (Q.mul_nonneg (Q.natCast_nonneg 4) (Q.inv_pos (Q.natCast_pos (by omega : 0 < 9))).1)
          · have hst := pillar2X_step_2n3 n3 n4
            change Q.nonneg ((((32 : Nat) : Q) - pillar2X (n3 + 2) n4) -
              ((((32 : Nat) : Q) - pillar2X n3 n4) - ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)))
            have heq : (((32 : Nat) : Q) - pillar2X (n3 + 2) n4) -
                ((((32 : Nat) : Q) - pillar2X n3 n4) - ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) =
                (pillar2X n3 n4 + ((4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)) - pillar2X (n3 + 2) n4 := by domino_ring
            rw [heq]; exact hst
          · exact Q.mul_nonneg (Q.natCast_nonneg 81) (Q.inv_pos (Q.natCast_pos (by omega : 0 < 16))).1
          · rw [one_sub_4_216]
            exact Q.mul_nonneg (Q.natCast_nonneg 53) (Q.inv_pos (Q.natCast_pos (by omega : 0 < 54))).1
          · exact check_factor_22_to_33
        have hb_nn : (0 : Q) ≤ ((16 : Nat) : Q) * ((2 : Nat) : Q) ^ (2 * (n2 - 2)) *
            ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4) :=
          Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.natCast_nonneg 16)
            (Q.pow_nonneg (Q.natCast_nonneg 2) _)) (Q.pow_nonneg (Q.natCast_nonneg 3) _))
            (Q.pow_nonneg (Q.natCast_nonneg 4) _)
        have hm := Q.mul_le_mul_of_nonneg_left hshift hb_nn
        have h16 : ((16 : Nat) : Q) * (((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) = ((81 : Nat) : Q) := by
          calc ((16 : Nat) : Q) * (((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q))
              = (((16 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) * ((81 : Nat) : Q) := by domino_ring
            _ = 1 * ((81 : Nat) : Q) := by rw [q_mul_inv_nat (by omega : 0 < 16)]
            _ = ((81 : Nat) : Q) := by domino_ring
        generalize ((2 : Nat) : Q) ^ (2 * (n2 - 2)) = p2 at hm ⊢
        generalize ((3 : Nat) : Q) ^ (2 * n3) = p3 at hm ⊢
        generalize ((4 : Nat) : Q) ^ (2 * n4) = p4 at hm ⊢
        generalize (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 = q1 at hm ⊢
        generalize (((32 : Nat) : Q) - pillar2X (n3 + 2) n4) ^ 32 = q2 at hm ⊢
        calc ((16 : Nat) : Q) * p2 * p3 * p4 * q1
            ≤ ((16 : Nat) : Q) * p2 * p3 * p4 * ((((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q)) * q2) := hm
          _ = (((16 : Nat) : Q) * (((81 : Nat) : Q) * Q.inv ((16 : Nat) : Q))) * (p2 * p3 * p4 * q2) := by domino_ring
          _ = ((81 : Nat) : Q) * (p2 * p3 * p4 * q2) := by rw [h16]
          _ = p2 * (((81 : Nat) : Q) * p3) * p4 * q2 := by domino_ring

/-! ## Step 4b: Reduce `n₁ > 0` at `s = 92` to `n₁ = 0` -/

theorem pillar2_reduce_n1_zero :
    ∀ (n1 n2 n3 n4 : Nat),
      n1 + n2 + n3 + n4 = 32 →
      n1 + 2 * n2 + 3 * n3 + 4 * n4 = 92 →
      ∃ k : Nat, k < 15 ∧ pillar2F8 n2 n3 n4 ≤ pillar2F8 (k + 4) (28 - 2 * k) k
  | 0, n2, n3, n4, hsum, hdeg => by
    refine ⟨n4, by omega, ?_⟩
    have hn2 : n2 = n4 + 4 := by omega
    have hn3 : n3 = 28 - 2 * n4 := by omega
    rw [hn2, hn3]; exact Q.le_refl _
  | n1 + 1, n2, n3, n4, hsum, hdeg => by
    by_cases h3 : 1 ≤ n3
    · -- Move `(1, 3) → (2, 2)`: `(n1, n2 + 2, n3 - 1, n4)`
      obtain ⟨k, hk, hle⟩ := pillar2_reduce_n1_zero n1 (n2 + 2) (n3 - 1) n4 (by omega) (by omega)
      refine ⟨k, hk, Q.le_trans ?_ hle⟩
      unfold pillar2F8
      have hpow2 : ((2 : Nat) : Q) ^ (2 * (n2 + 2)) = ((16 : Nat) : Q) * ((2 : Nat) : Q) ^ (2 * n2) := by
        rw [show 2 * (n2 + 2) = 4 + 2 * n2 by omega, Q.pow_add_eq, ← Q.natCast_pow]
      have hpow3 : ((3 : Nat) : Q) ^ (2 * n3) = ((9 : Nat) : Q) * ((3 : Nat) : Q) ^ (2 * (n3 - 1)) := by
        rw [show 2 * n3 = 2 + 2 * (n3 - 1) by omega, Q.pow_add_eq, ← Q.natCast_pow]
      rw [hpow2, hpow3]
      have hx_le : pillar2X (n3 - 1) n4 ≤ pillar2X n3 n4 := by
        have := pillar2X_mono_n3 (n3 - 1) n4
        rwa [show n3 - 1 + 1 = n3 by omega] at this
      have hsub_le : ((32 : Nat) : Q) - pillar2X n3 n4 ≤ ((32 : Nat) : Q) - pillar2X (n3 - 1) n4 := by
        change Q.nonneg ((((32 : Nat) : Q) - pillar2X (n3 - 1) n4) - (((32 : Nat) : Q) - pillar2X n3 n4))
        have heq : (((32 : Nat) : Q) - pillar2X (n3 - 1) n4) - (((32 : Nat) : Q) - pillar2X n3 n4) =
            pillar2X n3 n4 - pillar2X (n3 - 1) n4 := by domino_ring
        rw [heq]; exact hx_le
      have hpow_le : (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤ (((32 : Nat) : Q) - pillar2X (n3 - 1) n4) ^ 32 :=
        Q.pow_le_pow (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 (by omega))) hsub_le 32
      have hbase_nn : (0 : Q) ≤ ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * (n3 - 1)) * ((4 : Nat) : Q) ^ (2 * n4) :=
        pillar2_base_nonneg n2 (n3 - 1) n4
      have h916 : ((9 : Nat) : Q) * (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤
          ((16 : Nat) : Q) * (((32 : Nat) : Q) - pillar2X (n3 - 1) n4) ^ 32 :=
        Q.mul_le_mul ((Q.natCast_le_iff 9 16).mpr (by omega)) hpow_le
          (Q.pow_nonneg (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 (by omega))) 32)
          (Q.natCast_nonneg 16)
      have hm := Q.mul_le_mul_of_nonneg_left h916 hbase_nn
      generalize ((2 : Nat) : Q) ^ (2 * n2) = p2 at hm ⊢
      generalize ((3 : Nat) : Q) ^ (2 * (n3 - 1)) = p3 at hm ⊢
      generalize ((4 : Nat) : Q) ^ (2 * n4) = p4 at hm ⊢
      generalize (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 = q1 at hm ⊢
      generalize (((32 : Nat) : Q) - pillar2X (n3 - 1) n4) ^ 32 = q2 at hm ⊢
      calc p2 * (((9 : Nat) : Q) * p3) * p4 * q1
          = (p2 * p3 * p4) * (((9 : Nat) : Q) * q1) := by domino_ring
        _ ≤ (p2 * p3 * p4) * (((16 : Nat) : Q) * q2) := hm
        _ = (((16 : Nat) : Q) * p2) * p3 * p4 * q2 := by domino_ring
    · -- `n3 = 0`, so `1 ≤ n4`: move `(1, 4) → (2, 3)`
      have h4 : 1 ≤ n4 := by omega
      obtain ⟨k, hk, hle⟩ := pillar2_reduce_n1_zero n1 (n2 + 1) (n3 + 1) (n4 - 1) (by omega) (by omega)
      refine ⟨k, hk, Q.le_trans ?_ hle⟩
      unfold pillar2F8
      have hpow2 : ((2 : Nat) : Q) ^ (2 * (n2 + 1)) = ((4 : Nat) : Q) * ((2 : Nat) : Q) ^ (2 * n2) := by
        rw [show 2 * (n2 + 1) = 2 + 2 * n2 by omega, Q.pow_add_eq, ← Q.natCast_pow]
      have hpow3 : ((3 : Nat) : Q) ^ (2 * (n3 + 1)) = ((9 : Nat) : Q) * ((3 : Nat) : Q) ^ (2 * n3) := by
        rw [show 2 * (n3 + 1) = 2 + 2 * n3 by omega, Q.pow_add_eq, ← Q.natCast_pow]
      have hpow4 : ((4 : Nat) : Q) ^ (2 * n4) = ((16 : Nat) : Q) * ((4 : Nat) : Q) ^ (2 * (n4 - 1)) := by
        rw [show 2 * n4 = 2 + 2 * (n4 - 1) by omega, Q.pow_add_eq, ← Q.natCast_pow]
      rw [hpow2, hpow3, hpow4]
      have hx_le := pillar2X_swap_4_to_3 n3 n4 h4
      have hsub_le : ((32 : Nat) : Q) - pillar2X n3 n4 ≤ ((32 : Nat) : Q) - pillar2X (n3 + 1) (n4 - 1) := by
        change Q.nonneg ((((32 : Nat) : Q) - pillar2X (n3 + 1) (n4 - 1)) - (((32 : Nat) : Q) - pillar2X n3 n4))
        have heq : (((32 : Nat) : Q) - pillar2X (n3 + 1) (n4 - 1)) - (((32 : Nat) : Q) - pillar2X n3 n4) =
            pillar2X n3 n4 - pillar2X (n3 + 1) (n4 - 1) := by domino_ring
        rw [heq]; exact hx_le
      have hpow_le : (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤ (((32 : Nat) : Q) - pillar2X (n3 + 1) (n4 - 1)) ^ 32 :=
        Q.pow_le_pow (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 (by omega))) hsub_le 32
      have hbase_nn : (0 : Q) ≤ ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * (n4 - 1)) :=
        pillar2_base_nonneg n2 n3 (n4 - 1)
      have h1636 : ((16 : Nat) : Q) * (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤
          ((36 : Nat) : Q) * (((32 : Nat) : Q) - pillar2X (n3 + 1) (n4 - 1)) ^ 32 :=
        Q.mul_le_mul ((Q.natCast_le_iff 16 36).mpr (by omega)) hpow_le
          (Q.pow_nonneg (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 (by omega))) 32)
          (Q.natCast_nonneg 36)
      have hm := Q.mul_le_mul_of_nonneg_left h1636 hbase_nn
      have h49 : ((4 : Nat) : Q) * ((9 : Nat) : Q) = ((36 : Nat) : Q) := by rw [← Q.natCast_mul]
      generalize ((2 : Nat) : Q) ^ (2 * n2) = p2 at hm ⊢
      generalize ((3 : Nat) : Q) ^ (2 * n3) = p3 at hm ⊢
      generalize ((4 : Nat) : Q) ^ (2 * (n4 - 1)) = p4 at hm ⊢
      generalize (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 = q1 at hm ⊢
      generalize (((32 : Nat) : Q) - pillar2X (n3 + 1) (n4 - 1)) ^ 32 = q2 at hm ⊢
      calc p2 * p3 * (((16 : Nat) : Q) * p4) * q1
          = (p2 * p3 * p4) * (((16 : Nat) : Q) * q1) := by domino_ring
        _ ≤ (p2 * p3 * p4) * (((36 : Nat) : Q) * q2) := hm
        _ = (p2 * p3 * p4) * ((((4 : Nat) : Q) * ((9 : Nat) : Q)) * q2) := by rw [h49]
        _ = (((4 : Nat) : Q) * p2) * (((9 : Nat) : Q) * p3) * p4 * q2 := by domino_ring

/-! ## Step 5: Pure-kernel `decide` verification of all 15 extreme points `k ∈ {0..14}` -/

def pillar2CheckPoint (k : Nat) : Bool :=
  let n2 := k + 4
  let n3 := 28 - 2 * k
  let n4 := k
  let base := (2 ^ (2 * n2)) * (3 ^ (2 * n3)) * (4 ^ (2 * n4))
  decide (base * (288 - 2 * n3 - 2 * n4) ^ 32 < (32 ^ 32) * (9 ^ 32) * (1895 ^ 8)) ||
  decide (base * (768 - 5 * n3 - 6 * n4) ^ 32 < (32 ^ 32) * (24 ^ 32) * (1895 ^ 8))

theorem pillar2_check15_all : (List.range 15).all pillar2CheckPoint = true := by decide

theorem pillar2F8_lt_of_point {k : Nat} (hk : k < 15) :
    pillar2F8 (k + 4) (28 - 2 * k) k < ((32 : Nat) : Q) ^ 32 * ((1895 : Nat) : Q) ^ 8 := by
  have hck : pillar2CheckPoint k = true :=
    List.all_eq_true.mp pillar2_check15_all k (List.mem_range.mpr hk)
  let n2 := k + 4
  let n3 := 28 - 2 * k
  let n4 := k
  have h34 : n3 + n4 ≤ 32 := by omega
  have hbase_eq : (((2 ^ (2 * n2)) * (3 ^ (2 * n3)) * (4 ^ (2 * n4)) : Nat) : Q) =
      ((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4) := by
    rw [Q.natCast_mul, Q.natCast_mul, Q.natCast_pow, Q.natCast_pow, Q.natCast_pow]
  simp only [pillar2CheckPoint, Bool.or_eq_true, decide_eq_true_eq] at hck
  rcases hck with h1 | h2
  · -- Branch 1: `X ≥ X1 = (2*n3 + 2*n4)/9`
    have hsub_le : ((32 : Nat) : Q) - pillar2X n3 n4 ≤ ((32 : Nat) : Q) - pillar2X1 n3 n4 := by
      have hx := pillar2X_ge_left n3 n4
      change Q.nonneg ((((32 : Nat) : Q) - pillar2X1 n3 n4) - (((32 : Nat) : Q) - pillar2X n3 n4))
      have heq : (((32 : Nat) : Q) - pillar2X1 n3 n4) - (((32 : Nat) : Q) - pillar2X n3 n4) =
          pillar2X n3 n4 - pillar2X1 n3 n4 := by domino_ring
      rw [heq]; exact hx
    have hsub_eq : ((32 : Nat) : Q) - pillar2X1 n3 n4 = ((288 - 2 * n3 - 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by
      unfold pillar2X1
      have hadd : (288 - 2 * n3 - 2 * n4) + (2 * n3 + 2 * n4) = 288 := by omega
      have hq : ((288 - 2 * n3 - 2 * n4 : Nat) : Q) + ((2 * n3 + 2 * n4 : Nat) : Q) = ((288 : Nat) : Q) := by
        rw [← Q.natCast_add, hadd]
      have h32 := q_frac_nat (a := 288) (b := 9) (q := 32) (by omega) (by omega)
      calc ((32 : Nat) : Q) - ((2 * n3 + 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q)
          = ((288 : Nat) : Q) * Q.inv ((9 : Nat) : Q) - ((2 * n3 + 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by rw [← h32]
        _ = (((288 - 2 * n3 - 2 * n4 : Nat) : Q) + ((2 * n3 + 2 * n4 : Nat) : Q)) * Q.inv ((9 : Nat) : Q) -
              ((2 * n3 + 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by rw [hq]
        _ = ((288 - 2 * n3 - 2 * n4 : Nat) : Q) * Q.inv ((9 : Nat) : Q) := by domino_ring
    have hpow_le : (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤
        (((288 - 2 * n3 - 2 * n4 : Nat) : Q) ^ 32) * (Q.inv ((9 : Nat) : Q)) ^ 32 := by
      rw [← Q.pow_mul_distrib, ← hsub_eq]
      exact Q.pow_le_pow (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 h34)) hsub_le 32
    have hlt_q : ((((2 ^ (2 * n2)) * (3 ^ (2 * n3)) * (4 ^ (2 * n4)) * (288 - 2 * n3 - 2 * n4) ^ 32 : Nat)) : Q) <
        (((32 ^ 32) * (9 ^ 32) * (1895 ^ 8) : Nat) : Q) := (Q.natCast_lt_iff _ _).mpr h1
    have hinv_pos : (0 : Q) < (Q.inv ((9 : Nat) : Q)) ^ 32 :=
      Q.pow_pos (Q.inv_pos (Q.natCast_pos (by omega : 0 < 9))) 32
    have hlt_mul := q_mul_lt_mul_of_pos_right hlt_q hinv_pos
    have h9 : ((9 : Nat) : Q) ^ 32 * (Q.inv ((9 : Nat) : Q)) ^ 32 = 1 := by
      rw [← Q.pow_mul_distrib, q_mul_inv_nat (by omega : 0 < 9), q_pow_one_left]
    have hlhs : ((((2 ^ (2 * n2)) * (3 ^ (2 * n3)) * (4 ^ (2 * n4)) * (288 - 2 * n3 - 2 * n4) ^ 32 : Nat)) : Q) * (Q.inv ((9 : Nat) : Q)) ^ 32 =
        (((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4)) *
        (((288 - 2 * n3 - 2 * n4 : Nat) : Q) ^ 32 * (Q.inv ((9 : Nat) : Q)) ^ 32) := by
      rw [Q.natCast_mul, hbase_eq, Q.natCast_pow]
      generalize ((2 : Nat) : Q) ^ (2 * n2) = p2
      generalize ((3 : Nat) : Q) ^ (2 * n3) = p3
      generalize ((4 : Nat) : Q) ^ (2 * n4) = p4
      generalize ((288 - 2 * n3 - 2 * n4 : Nat) : Q) ^ 32 = a
      generalize (Q.inv ((9 : Nat) : Q)) ^ 32 = b
      domino_ring
    have hrhs : (((32 ^ 32) * (9 ^ 32) * (1895 ^ 8) : Nat) : Q) * (Q.inv ((9 : Nat) : Q)) ^ 32 =
        ((32 : Nat) : Q) ^ 32 * ((1895 : Nat) : Q) ^ 8 := by
      rw [Q.natCast_mul, Q.natCast_mul, Q.natCast_pow, Q.natCast_pow, Q.natCast_pow]
      generalize ((32 : Nat) : Q) ^ 32 = p32
      generalize ((9 : Nat) : Q) ^ 32 = p9 at h9 ⊢
      generalize ((1895 : Nat) : Q) ^ 8 = p1895
      generalize (Q.inv ((9 : Nat) : Q)) ^ 32 = q9 at h9 ⊢
      calc (p32 * p9 * p1895) * q9 = (p9 * q9) * (p32 * p1895) := by domino_ring
        _ = 1 * (p32 * p1895) := by rw [h9]
        _ = p32 * p1895 := by domino_ring
    rw [hlhs, hrhs] at hlt_mul
    have hstep := Q.mul_le_mul_of_nonneg_left hpow_le (pillar2_base_nonneg n2 n3 n4)
    exact Q.lt_of_le_of_lt hstep hlt_mul
  · -- Branch 2: `X ≥ X2 = (5*n3 + 6*n4)/24`
    have hsub_le : ((32 : Nat) : Q) - pillar2X n3 n4 ≤ ((32 : Nat) : Q) - pillar2X2 n3 n4 := by
      have hx := pillar2X_ge_right n3 n4
      change Q.nonneg ((((32 : Nat) : Q) - pillar2X2 n3 n4) - (((32 : Nat) : Q) - pillar2X n3 n4))
      have heq : (((32 : Nat) : Q) - pillar2X2 n3 n4) - (((32 : Nat) : Q) - pillar2X n3 n4) =
          pillar2X n3 n4 - pillar2X2 n3 n4 := by domino_ring
      rw [heq]; exact hx
    have hsub_eq : ((32 : Nat) : Q) - pillar2X2 n3 n4 = ((768 - 5 * n3 - 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q) := by
      unfold pillar2X2
      have hadd : (768 - 5 * n3 - 6 * n4) + (5 * n3 + 6 * n4) = 768 := by omega
      have hq : ((768 - 5 * n3 - 6 * n4 : Nat) : Q) + ((5 * n3 + 6 * n4 : Nat) : Q) = ((768 : Nat) : Q) := by
        rw [← Q.natCast_add, hadd]
      have h32 := q_frac_nat (a := 768) (b := 24) (q := 32) (by omega) (by omega)
      calc ((32 : Nat) : Q) - ((5 * n3 + 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q)
          = ((768 : Nat) : Q) * Q.inv ((24 : Nat) : Q) - ((5 * n3 + 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q) := by rw [← h32]
        _ = (((768 - 5 * n3 - 6 * n4 : Nat) : Q) + ((5 * n3 + 6 * n4 : Nat) : Q)) * Q.inv ((24 : Nat) : Q) -
              ((5 * n3 + 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q) := by rw [hq]
        _ = ((768 - 5 * n3 - 6 * n4 : Nat) : Q) * Q.inv ((24 : Nat) : Q) := by domino_ring
    have hpow_le : (((32 : Nat) : Q) - pillar2X n3 n4) ^ 32 ≤
        (((768 - 5 * n3 - 6 * n4 : Nat) : Q) ^ 32) * (Q.inv ((24 : Nat) : Q)) ^ 32 := by
      rw [← Q.pow_mul_distrib, ← hsub_eq]
      exact Q.pow_le_pow (Q.le_trans (Q.natCast_nonneg 24) (sub_pillar2X_ge_24 h34)) hsub_le 32
    have hlt_q : ((((2 ^ (2 * n2)) * (3 ^ (2 * n3)) * (4 ^ (2 * n4)) * (768 - 5 * n3 - 6 * n4) ^ 32 : Nat)) : Q) <
        (((32 ^ 32) * (24 ^ 32) * (1895 ^ 8) : Nat) : Q) := (Q.natCast_lt_iff _ _).mpr h2
    have hinv_pos : (0 : Q) < (Q.inv ((24 : Nat) : Q)) ^ 32 :=
      Q.pow_pos (Q.inv_pos (Q.natCast_pos (by omega : 0 < 24))) 32
    have hlt_mul := q_mul_lt_mul_of_pos_right hlt_q hinv_pos
    have h24 : ((24 : Nat) : Q) ^ 32 * (Q.inv ((24 : Nat) : Q)) ^ 32 = 1 := by
      rw [← Q.pow_mul_distrib, q_mul_inv_nat (by omega : 0 < 24), q_pow_one_left]
    have hlhs : ((((2 ^ (2 * n2)) * (3 ^ (2 * n3)) * (4 ^ (2 * n4)) * (768 - 5 * n3 - 6 * n4) ^ 32 : Nat)) : Q) * (Q.inv ((24 : Nat) : Q)) ^ 32 =
        (((2 : Nat) : Q) ^ (2 * n2) * ((3 : Nat) : Q) ^ (2 * n3) * ((4 : Nat) : Q) ^ (2 * n4)) *
        (((768 - 5 * n3 - 6 * n4 : Nat) : Q) ^ 32 * (Q.inv ((24 : Nat) : Q)) ^ 32) := by
      rw [Q.natCast_mul, hbase_eq, Q.natCast_pow]
      generalize ((2 : Nat) : Q) ^ (2 * n2) = p2
      generalize ((3 : Nat) : Q) ^ (2 * n3) = p3
      generalize ((4 : Nat) : Q) ^ (2 * n4) = p4
      generalize ((768 - 5 * n3 - 6 * n4 : Nat) : Q) ^ 32 = a
      generalize (Q.inv ((24 : Nat) : Q)) ^ 32 = b
      domino_ring
    have hrhs : (((32 ^ 32) * (24 ^ 32) * (1895 ^ 8) : Nat) : Q) * (Q.inv ((24 : Nat) : Q)) ^ 32 =
        ((32 : Nat) : Q) ^ 32 * ((1895 : Nat) : Q) ^ 8 := by
      rw [Q.natCast_mul, Q.natCast_mul, Q.natCast_pow, Q.natCast_pow, Q.natCast_pow]
      generalize ((32 : Nat) : Q) ^ 32 = p32
      generalize ((24 : Nat) : Q) ^ 32 = p24 at h24 ⊢
      generalize ((1895 : Nat) : Q) ^ 8 = p1895
      generalize (Q.inv ((24 : Nat) : Q)) ^ 32 = q24 at h24 ⊢
      calc (p32 * p24 * p1895) * q24 = (p24 * q24) * (p32 * p1895) := by domino_ring
        _ = 1 * (p32 * p1895) := by rw [h24]
        _ = p32 * p1895 := by domino_ring
    rw [hlhs, hrhs] at hlt_mul
    have hstep := Q.mul_le_mul_of_nonneg_left hpow_le (pillar2_base_nonneg n2 n3 n4)
    exact Q.lt_of_le_of_lt hstep hlt_mul

/-- Global degree-sequence theorem for Pillar 2: for every 32-vertex degree sequence
    `(n₁, n₂, n₃, n₄)` with `n₁ + n₂ + n₃ + n₄ = 32` and `n₁ + 2*n₂ + 3*n₃ + 4*n₄ = 2 * E ≤ 92`,
    `pillar2F8 n2 n3 n4 < 32^32 * 1895^8`. -/
theorem pillar2_degseq_bound {n1 n2 n3 n4 E : Nat}
    (hsum : n1 + n2 + n3 + n4 = 32)
    (hdeg : n1 + 2 * n2 + 3 * n3 + 4 * n4 = 2 * E)
    (hE : E ≤ 46) :
    pillar2F8 n2 n3 n4 < ((32 : Nat) : Q) ^ 32 * ((1895 : Nat) : Q) ^ 8 := by
  obtain ⟨n1', n2', n3', n4', hs', hd', hle1⟩ :=
    pillar2_reduce_to_92 (46 - E) n1 n2 n3 n4 hsum (by omega)
  obtain ⟨k, hk, hle2⟩ := pillar2_reduce_n1_zero n1' n2' n3' n4' hs' hd'
  exact Q.lt_of_le_of_lt (Q.le_trans hle1 hle2) (pillar2F8_lt_of_point hk)

end Domino32
