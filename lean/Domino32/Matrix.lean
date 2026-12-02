import Domino32.Q

namespace Domino32

abbrev Vector (n : Nat) := Fin n → Q
abbrev Matrix (m n : Nat) := Fin m → Fin n → Q

namespace Matrix

def sum {n : Nat} (f : Fin n → Q) : Q :=
  (List.finRange n).foldr (fun i acc => f i + acc) 0

def prod {n : Nat} (f : Fin n → Q) : Q :=
  (List.finRange n).foldr (fun i acc => f i * acc) 1

theorem sum_zero {n : Nat} : sum (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show sum (fun _ : Fin (n + 1) => (0 : Q)) = (0 : Q) + sum (fun _ : Fin n => (0 : Q)) from by
      unfold sum; rw [List.finRange_succ, List.foldr_cons, List.foldr_map]]
    rw [ih]; domino_ring

theorem sum_succ {n : Nat} (f : Fin (n + 1) → Q) :
    sum f = f 0 + sum (fun i : Fin n => f i.succ) := by
  unfold sum
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

theorem sum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) : sum f = sum g := by
  have : f = g := funext h
  rw [this]

theorem sum_add_distrib {n : Nat} (f g : Fin n → Q) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => change (0 : Q) = 0 + 0; domino_ring
  | succ n ih =>
    rw [sum_succ, sum_succ, sum_succ, ih (fun i => f i.succ) (fun i => g i.succ)]
    domino_ring

theorem sum_neg {n : Nat} (f : Fin n → Q) : sum (fun i => -f i) = -sum f := by
  induction n with
  | zero => change (0 : Q) = -(0 : Q); domino_ring
  | succ n ih =>
    rw [sum_succ, sum_succ, ih (fun i => f i.succ)]
    domino_ring

theorem sum_mul_left {n : Nat} (a : Q) (f : Fin n → Q) :
    sum (fun i => a * f i) = a * sum f := by
  induction n with
  | zero => change (0 : Q) = a * 0; domino_ring
  | succ n ih =>
    rw [sum_succ, sum_succ, ih (fun i => f i.succ)]
    domino_ring

theorem sum_eq_zero_of_eq_zero {n : Nat} {f : Fin n → Q} (h : ∀ i, f i = 0) : sum f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ, h 0, ih (fun i => h i.succ)]
    domino_ring

theorem sum_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih =>
    rw [sum_succ]
    have h0 := h 0
    have hr := ih (fun i => h i.succ)
    have h1 := Q.add_le_add_left hr (f 0)
    have h2 : f 0 + 0 = f 0 := Q.add_zero (f 0)
    rw [h2] at h1
    exact Q.le_trans h0 h1

theorem prod_zero (f : Fin 0 → Q) : prod f = 1 := rfl

theorem prod_succ {n : Nat} (f : Fin (n + 1) → Q) :
    prod f = f 0 * prod (fun i : Fin n => f i.succ) := by
  unfold prod
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

theorem prod_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) : prod f = prod g := by
  have : f = g := funext h
  rw [this]

theorem prod_one {n : Nat} : prod (fun _ : Fin n => (1 : Q)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_succ, ih]
    exact show (1 : Q) * 1 = 1 by domino_ring

def dot {n : Nat} (u v : Vector n) : Q :=
  sum (fun i => u i * v i)

theorem dot_comm {n : Nat} (u v : Vector n) : dot u v = dot v u := by
  apply sum_congr; intro i; domino_ring

def matvec {m n : Nat} (A : Matrix m n) (v : Vector n) : Vector m :=
  fun i => dot (fun j => A i j) v

def transpose {m n : Nat} (A : Matrix m n) : Matrix n m :=
  fun i j => A j i

def mul {m k n : Nat} (A : Matrix m k) (B : Matrix k n) : Matrix m n :=
  fun i j => dot (fun r => A i r) (fun r => B r j)

def one (n : Nat) : Matrix n n :=
  fun i j => if i = j then 1 else 0

def diagProduct {n : Nat} (A : Matrix n n) : Q :=
  prod (fun i => A i i)

def updateRow {m n : Nat} (A : Matrix m n) (r : Fin m) (v : Vector n) : Matrix m n :=
  fun i j => if i = r then v j else A i j

def swapRows {m n : Nat} (A : Matrix m n) (r s : Fin m) : Matrix m n :=
  fun i j => if i = r then A s j else if i = s then A r j else A i j

def addRowMul {m n : Nat} (A : Matrix m n) (r s : Fin m) (c : Q) : Matrix m n :=
  updateRow A r (fun j => A r j + c * A s j)

theorem transpose_transpose {m n : Nat} (A : Matrix m n) : transpose (transpose A) = A := rfl

theorem transpose_mul {m k n : Nat} (A : Matrix m k) (B : Matrix k n) :
    transpose (mul A B) = mul (transpose B) (transpose A) := by
  funext i j
  apply sum_congr; intro r
  change A j r * B r i = B r i * A j r
  domino_ring

def Symmetric {n : Nat} (A : Matrix n n) : Prop :=
  transpose A = A

def PositiveDefinite {n : Nat} (A : Matrix n n) : Prop :=
  Symmetric A ∧
  (∀ v : Vector n, 0 ≤ dot v (matvec A v)) ∧
  (∀ v : Vector n, dot v (matvec A v) = 0 → v = fun _ => 0)

def skipFin {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if _ : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_zero {n : Nat} (i : Fin n) : skipFin (0 : Fin (n + 1)) i = i.succ := by
  apply Fin.ext
  simp [skipFin, Fin.succ]

theorem skipFin_succ_zero {n : Nat} (k : Fin (n + 1)) :
    skipFin k.succ (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext
  simp [skipFin, Fin.succ]

theorem skipFin_succ_succ {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    skipFin k.succ i.succ = (skipFin k i).succ := by
  apply Fin.ext
  simp only [skipFin, Fin.succ]
  split <;> split <;> simp <;> omega

theorem skipFin_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : skipFin k i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipFin] at hv
  split at hv <;> dsimp only at hv <;> omega

def minor {m n : Nat} (A : Matrix (m + 1) (n + 1)) (r : Fin (m + 1)) (c : Fin (n + 1)) : Matrix m n :=
  fun i j => A (skipFin r i) (skipFin c j)

def alternatingSign (k : Nat) : Q :=
  if k % 2 = 0 then 1 else -1

def det : ∀ {n : Nat}, Matrix n n → Q
  | 0, _ => 1
  | _ + 1, A => sum (fun j => alternatingSign j.val * A 0 j * det (minor A 0 j))

theorem det_zero (A : Matrix 0 0) : det A = 1 := rfl

theorem det_one (A : Matrix 1 1) : det A = A 0 0 := by
  rw [det, sum_succ]
  change (1 : Q) * A 0 0 * 1 + 0 = A 0 0
  domino_ring

theorem det_two (A : Matrix 2 2) : det A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  rw [det, sum_succ, sum_succ]
  simp only [det_one, minor, skipFin_zero, skipFin_succ_zero]
  change (1 : Q) * A 0 0 * A 1 1 + ((-1 : Q) * A 0 1 * A 1 0 + 0) = A 0 0 * A 1 1 - A 0 1 * A 1 0
  domino_ring

theorem det_three (A : Matrix 3 3) :
    det A = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
            A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
            A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [det, sum_succ, sum_succ, sum_succ]
  simp only [det_two, minor]
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  change (1 : Q) * A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
         ((-1 : Q) * A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
          ((1 : Q) * A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) + 0)) = _
  domino_ring

theorem det_congr {n : Nat} {A B : Matrix n n} (h : ∀ i j, A i j = B i j) : det A = det B := by
  have : A = B := funext (fun i => funext (fun j => h i j))
  rw [this]

private theorem minor_updateRow_zero {n : Nat} (A : Matrix (n + 1) (n + 1)) (v : Vector (n + 1))
    (j : Fin (n + 1)) : minor (updateRow A 0 v) 0 j = minor A 0 j := by
  funext i k
  simp only [minor, updateRow, skipFin_zero]
  rw [if_neg (Fin.succ_ne_zero i)]

private theorem minor_updateRow_succ {n : Nat} (A : Matrix (n + 1) (n + 1)) (r : Fin n)
    (v : Vector (n + 1)) (j : Fin (n + 1)) :
    minor (updateRow A r.succ v) 0 j = updateRow (minor A 0 j) r (fun k => v (skipFin j k)) := by
  funext i k
  simp only [minor, updateRow, skipFin_zero]
  by_cases h : i = r
  · subst h; simp
  · have h' : i.succ ≠ r.succ := fun heq => h (Fin.succ_inj.mp heq)
    simp [h, h']

theorem det_updateRow_add : ∀ {n : Nat} (A : Matrix n n) (r : Fin n) (v w : Vector n),
    det (updateRow A r (fun j => v j + w j)) = det (updateRow A r v) + det (updateRow A r w)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, A, r, v, w => by
    refine Fin.cases ?_ ?_ r
    · rw [det, det, det, ← sum_add_distrib]
      apply sum_congr; intro j
      simp only [minor_updateRow_zero, updateRow, ↓reduceIte]
      domino_ring
    · intro r'
      rw [det, det, det, ← sum_add_distrib]
      apply sum_congr; intro j
      have h0 : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
      simp only [updateRow, h0, ↓reduceIte, minor_updateRow_succ]
      rw [det_updateRow_add (minor A 0 j) r' (fun k => v (skipFin j k)) (fun k => w (skipFin j k))]
      exact show _ = _ by domino_ring

theorem det_updateRow_smul : ∀ {n : Nat} (A : Matrix n n) (r : Fin n) (c : Q) (v : Vector n),
    det (updateRow A r (fun j => c * v j)) = c * det (updateRow A r v)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, A, r, c, v => by
    refine Fin.cases ?_ ?_ r
    · rw [det, det, ← sum_mul_left]
      apply sum_congr; intro j
      simp only [minor_updateRow_zero, updateRow, ↓reduceIte]
      domino_ring
    · intro r'
      rw [det, det, ← sum_mul_left]
      apply sum_congr; intro j
      have h0 : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
      simp only [updateRow, h0, ↓reduceIte, minor_updateRow_succ]
      rw [det_updateRow_smul (minor A 0 j) r' c (fun k => v (skipFin j k))]
      exact show _ = _ by domino_ring

theorem det_updateRow_zero {n : Nat} (A : Matrix n n) (r : Fin n) :
    det (updateRow A r (fun _ => 0)) = 0 := by
  have h1 : updateRow A r (fun _ => (0 : Q)) = updateRow A r (fun j => (0 : Q) * A r j) := by
    funext i j; simp only [updateRow]
    by_cases h : i = r
    · rw [if_pos h, if_pos h]; domino_ring
    · rw [if_neg h, if_neg h]
  rw [h1, det_updateRow_smul]
  domino_ring

-- Double-skip symmetry for proving det_eq_zero_of_adj_eq_rows
private theorem skipFin_skipFin_lt {n : Nat} {j1 j2 : Fin (n + 2)} (h : j1.val < j2.val) :
    ∀ k : Fin n,
      skipFin j1 (skipFin ⟨j2.val - 1, by omega⟩ k) =
      skipFin j2 (skipFin ⟨j1.val, by omega⟩ k) := by
  intro k
  apply Fin.ext
  by_cases h1 : k.val < j1.val
  · have h2 : k.val < j2.val - 1 := by omega
    have h3 : k.val < j2.val := by omega
    simp [skipFin, h1, h2, h3]
  · by_cases h2 : k.val < j2.val - 1
    · have h3 : k.val + 1 < j2.val := by omega
      simp [skipFin, h1, h2, h3]
    · have h3 : ¬ (k.val + 1 < j1.val) := by omega
      have h4 : ¬ (k.val + 1 < j2.val) := by omega
      simp [skipFin, h1, h2, h3, h4]

private theorem minor_minor_swap {n : Nat} (A : Matrix (n + 2) (n + 2))
    {j1 j2 : Fin (n + 2)} (h : j1.val < j2.val) :
    minor (minor A 0 j1) 0 ⟨j2.val - 1, by omega⟩ =
    minor (minor A 0 j2) 0 ⟨j1.val, by omega⟩ := by
  funext i k
  simp only [minor, skipFin_zero]
  rw [skipFin_skipFin_lt h k]

private theorem alternatingSign_succ (k : Nat) : alternatingSign (k + 1) = -alternatingSign k := by
  unfold alternatingSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    domino_ring

private theorem sum_pair_cancel : ∀ {n : Nat} (f : Fin (n + 1) → Fin n → Q),
    (∀ (j1 : Fin (n + 1)) (j2 : Fin n),
      let j2' := skipFin j1 j2
      if h : j1.val < j2'.val then
        f j1 j2 + f j2' ⟨j1.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ j2'.isLt)⟩ = 0
      else True) →
    sum (fun j1 : Fin (n + 1) => sum (fun j2 : Fin n => f j1 j2)) = 0
  | 0, _, _ => by
    rw [sum_succ]
    change (0 : Q) + 0 = 0
    domino_ring
  | n + 1, f, hcancel => by
    rw [sum_succ]
    have hrest : sum (fun i : Fin (n + 1) => sum (fun j : Fin (n + 1) => f i.succ j)) =
        sum (fun i : Fin (n + 1) => f i.succ 0) +
        sum (fun i : Fin (n + 1) => sum (fun j : Fin n => f i.succ j.succ)) := by
      rw [← sum_add_distrib]
      apply sum_congr; intro i
      exact sum_succ (fun j => f i.succ j)
    rw [hrest]
    have hfirst_cancel : sum (fun j : Fin (n + 1) => f 0 j) +
        sum (fun i : Fin (n + 1) => f i.succ 0) = 0 := by
      rw [← sum_add_distrib]
      apply sum_eq_zero_of_eq_zero; intro i
      have hc := hcancel 0 i
      have hskip : skipFin (0 : Fin (n + 2)) i = i.succ := skipFin_zero i
      simp only [hskip] at hc
      have hlt : (0 : Fin (n + 2)).val < i.succ.val := by simp [Fin.succ]
      rw [dif_pos hlt] at hc
      exact hc
    have htail_zero : sum (fun i : Fin (n + 1) => sum (fun j : Fin n => f i.succ j.succ)) = 0 := by
      apply sum_pair_cancel (fun i j => f i.succ j.succ)
      intro j1 j2
      dsimp only
      split
      · rename_i hlt
        have hc := hcancel j1.succ j2.succ
        have hskip : skipFin j1.succ j2.succ = (skipFin j1 j2).succ := skipFin_succ_succ j1 j2
        simp only [hskip] at hc
        have hlt' : j1.succ.val < (skipFin j1 j2).succ.val := by simp [Fin.succ]; omega
        rw [dif_pos hlt'] at hc
        exact hc
      · trivial
    rw [htail_zero]
    have hsum : sum (fun j : Fin (n + 1) => f 0 j) +
        (sum (fun i : Fin (n + 1) => f i.succ 0) + 0) =
        (sum (fun j : Fin (n + 1) => f 0 j) + sum (fun i : Fin (n + 1) => f i.succ 0)) := by domino_ring
    rw [hsum, hfirst_cancel]

private theorem det_eq_zero_of_row0_eq_row1 {n : Nat} (A : Matrix (n + 2) (n + 2))
    (heq : ∀ j, A 0 j = A 1 j) : det A = 0 := by
  rw [det]
  have hexp : sum (fun j1 : Fin (n + 2) => alternatingSign j1.val * A 0 j1 * det (minor A 0 j1)) =
      sum (fun j1 : Fin (n + 2) => sum (fun j2 : Fin (n + 1) =>
        alternatingSign j1.val * A 0 j1 *
        (alternatingSign j2.val * minor A 0 j1 0 j2 * det (minor (minor A 0 j1) 0 j2)))) := by
    apply sum_congr; intro j1
    rw [det, ← sum_mul_left]
  rw [hexp]
  apply sum_pair_cancel
  intro j1 j2
  dsimp only
  split
  · rename_i hlt
    have hsub : (skipFin j1 j2).val = j2.val + 1 := by
      by_cases hlt' : j2.val < j1.val
      · simp [skipFin, hlt'] at hlt; omega
      · simp [skipFin, hlt']
    have hlt2 : j1.val < (skipFin j1 j2).val := hlt
    have hidx : (⟨(skipFin j1 j2).val - 1, by omega⟩ : Fin (n + 1)) = j2 := by
      apply Fin.ext; dsimp; omega
    have hmin := minor_minor_swap A hlt2
    rw [hidx] at hmin
    rw [hmin]
    have hm1 : minor A 0 j1 0 j2 = A 1 (skipFin j1 j2) := by
      simp only [minor, skipFin_zero]; rfl
    have hm2 : minor A 0 (skipFin j1 j2) 0 ⟨j1.val, by omega⟩ = A 1 j1 := by
      simp only [minor, skipFin_zero]
      have hsk : skipFin (skipFin j1 j2) ⟨j1.val, by omega⟩ = j1 := by
        apply Fin.ext
        change (if _ : j1.val < (skipFin j1 j2).val then (⟨j1.val, by omega⟩ : Fin (n + 2)) else ⟨j1.val + 1, by omega⟩).val = j1.val
        rw [dif_pos hlt2]
      rw [hsk]; rfl
    rw [hm1, hm2, ← heq (skipFin j1 j2), ← heq j1]
    have hsign : alternatingSign (skipFin j1 j2).val = -alternatingSign j2.val := by
      rw [hsub, alternatingSign_succ]
    rw [hsign]
    exact show _ = _ by domino_ring
  · trivial

private theorem det_swap_adj : ∀ {n : Nat} (A : Matrix n n) (k : Fin n) (hk : k.val + 1 < n),
    det (swapRows A k ⟨k.val + 1, hk⟩) = -det A
  | 0, _, k, _ => Fin.elim0 k
  | 1, _, k, hk => by omega
  | n + 2, A, k, hk => by
    revert hk
    refine Fin.cases ?_ ?_ k
    · intro hk
      let B := updateRow (updateRow A 0 (fun j => A 0 j + A 1 j)) 1 (fun j => A 0 j + A 1 j)
      have hB0 : det B = 0 := by
        apply det_eq_zero_of_row0_eq_row1 B
        intro j; simp [B, updateRow]
      have hB1 : det B =
          det (updateRow (updateRow A 0 (fun j => A 0 j)) 1 (fun j => A 0 j + A 1 j)) +
          det (updateRow (updateRow A 0 (fun j => A 1 j)) 1 (fun j => A 0 j + A 1 j)) := by
        have hcomm : ∀ (v : Vector (n + 2)),
            updateRow (updateRow A 0 v) 1 (fun j => A 0 j + A 1 j) =
            updateRow (updateRow A 1 (fun j => A 0 j + A 1 j)) 0 v := by
          intro v; funext i j; simp only [updateRow]
          by_cases h0 : i = 0
          · subst h0; simp
          · by_cases h1 : i = 1
            · subst h1; simp [h0]
            · simp [h0, h1]
        rw [show B = updateRow (updateRow A 1 (fun j => A 0 j + A 1 j)) 0 (fun j => A 0 j + A 1 j) from hcomm _]
        rw [det_updateRow_add]
        rw [← hcomm, ← hcomm]
      have hB2 : det (updateRow (updateRow A 0 (fun j => A 0 j)) 1 (fun j => A 0 j + A 1 j)) =
          det (updateRow (updateRow A 0 (fun j => A 0 j)) 1 (fun j => A 0 j)) +
          det (updateRow (updateRow A 0 (fun j => A 0 j)) 1 (fun j => A 1 j)) :=
        det_updateRow_add _ 1 (fun j => A 0 j) (fun j => A 1 j)
      have hB3 : det (updateRow (updateRow A 0 (fun j => A 1 j)) 1 (fun j => A 0 j + A 1 j)) =
          det (updateRow (updateRow A 0 (fun j => A 1 j)) 1 (fun j => A 0 j)) +
          det (updateRow (updateRow A 0 (fun j => A 1 j)) 1 (fun j => A 1 j)) :=
        det_updateRow_add _ 1 (fun j => A 0 j) (fun j => A 1 j)
      rw [hB2, hB3] at hB1
      have h00 : det (updateRow (updateRow A 0 (fun j => A 0 j)) 1 (fun j => A 0 j)) = 0 :=
        det_eq_zero_of_row0_eq_row1 _ (fun j => by simp [updateRow])
      have h11 : det (updateRow (updateRow A 0 (fun j => A 1 j)) 1 (fun j => A 1 j)) = 0 :=
        det_eq_zero_of_row0_eq_row1 _ (fun j => by simp [updateRow])
      have h01 : updateRow (updateRow A 0 (fun j => A 0 j)) 1 (fun j => A 1 j) = A := by
        funext i j; simp only [updateRow]
        by_cases h1 : i = 1
        · subst h1; simp
        · by_cases h0 : i = 0
          · subst h0; simp [h1]
          · simp [h0, h1]
      have h10 : updateRow (updateRow A 0 (fun j => A 1 j)) 1 (fun j => A 0 j) =
          swapRows A 0 ⟨0 + 1, hk⟩ := by
        funext i j; simp only [updateRow, swapRows]
        have h1eq : (⟨0 + 1, hk⟩ : Fin (n + 2)) = 1 := rfl
        rw [h1eq]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = 1
          · subst h1; simp [h0]
          · simp [h0, h1]
      rw [h00, h11, h01, h10] at hB1
      rw [hB0] at hB1
      calc det (swapRows A 0 ⟨0 + 1, hk⟩)
          = (0 + det A) + (det (swapRows A 0 ⟨0 + 1, hk⟩) + 0) - det A := by domino_ring
        _ = 0 - det A := by rw [← hB1]
        _ = -det A := by domino_ring
    · -- k = k'.succ
      intro k' hk
      have hk' : k'.val + 1 < n + 1 := by simp [Fin.succ] at hk; omega
      rw [det, det, ← sum_neg]
      apply sum_congr; intro j
      have h0ne1 : (0 : Fin (n + 2)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      have h0ne2 : (0 : Fin (n + 2)) ≠ ⟨k'.succ.val + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp [Fin.succ] at this
      have hrow0 : swapRows A k'.succ ⟨k'.succ.val + 1, hk⟩ 0 j = A 0 j := by
        simp [swapRows, h0ne1, h0ne2]
      have hmin : minor (swapRows A k'.succ ⟨k'.succ.val + 1, hk⟩) 0 j =
          swapRows (minor A 0 j) k' ⟨k'.val + 1, hk'⟩ := by
        funext i c
        simp only [minor, swapRows, skipFin_zero]
        have heq1 : (i.succ = k'.succ) ↔ (i = k') := Fin.succ_inj
        have heq2 : (i.succ = ⟨k'.succ.val + 1, hk⟩) ↔ (i = ⟨k'.val + 1, hk'⟩) := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.succ] at this ⊢; omega
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.succ] at this ⊢; omega
        by_cases h1 : i = k'
        · rw [if_pos (heq1.mpr h1), if_pos h1]
          rfl
        · rw [if_neg (fun hc => h1 (heq1.mp hc)), if_neg h1]
          by_cases h2 : i = ⟨k'.val + 1, hk'⟩
          · rw [if_pos (heq2.mpr h2), if_pos h2]
          · rw [if_neg (fun hc => h2 (heq2.mp hc)), if_neg h2]
      rw [hrow0, hmin, det_swap_adj (minor A 0 j) k' hk']
      domino_ring

private theorem swapRows_symm {n : Nat} (A : Matrix n n) (r s : Fin n) :
    swapRows A r s = swapRows A s r := by
  funext i j
  simp only [swapRows]
  by_cases hr : i = r
  · subst hr
    by_cases hs : i = s
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  · by_cases hs : i = s
    · subst hs; simp [hr, Ne.symm hr]
    · simp [hr, hs]

private theorem det_swapRows_lt {n : Nat} (A : Matrix n n) :
    ∀ (d : Nat) (r s : Fin n), s.val = r.val + d + 1 → det (swapRows A r s) = -det A
  | 0, r, s, h => by
    have hlt : r.val + 1 < n := by omega
    have hs : s = ⟨r.val + 1, hlt⟩ := Fin.ext (by dsimp; omega)
    rw [hs]
    exact det_swap_adj A r hlt
  | d + 1, r, s, h => by
    let m : Fin n := ⟨s.val - 1, by omega⟩
    have hm1 : m.val + 1 < n := by simp [m]; omega
    have hs_eq : s = ⟨m.val + 1, hm1⟩ := Fin.ext (by simp [m]; omega)
    have hcomp : swapRows A r s =
        swapRows (swapRows (swapRows A m s) r m) m s := by
      funext i j
      have hrm : r ≠ m := by intro heq; have := congrArg Fin.val heq; simp [m] at this; omega
      have hrs : r ≠ s := by intro heq; have := congrArg Fin.val heq; omega
      have hms : m ≠ s := by intro heq; have := congrArg Fin.val heq; simp [m] at this; omega
      simp only [swapRows]
      by_cases hir : i = r
      · subst hir; simp [hrm, hrs, hms, Ne.symm hrm, Ne.symm hrs, Ne.symm hms]
      · by_cases his : i = s
        · subst his; simp [hir, hrm, hrs, hms, Ne.symm hrm, Ne.symm hrs, Ne.symm hms]
        · by_cases him : i = m
          · subst him; simp [hir, his, hrm, hrs, hms, Ne.symm hrm, Ne.symm hrs, Ne.symm hms]
          · simp [hir, his, him]
    rw [hcomp, hs_eq, det_swap_adj _ m hm1, ← hs_eq]
    rw [det_swapRows_lt (swapRows A m s) d r m (by simp [m]; omega)]
    rw [hs_eq, det_swap_adj A m hm1]
    exact show - -(-A.det) = -A.det by domino_ring

theorem det_swapRows {n : Nat} (A : Matrix n n) (r s : Fin n) (hne : r ≠ s) :
    det (swapRows A r s) = -det A := by
  have hval : r.val ≠ s.val := fun hv => hne (Fin.ext hv)
  by_cases hlt : r.val < s.val
  · exact det_swapRows_lt A (s.val - r.val - 1) r s (by omega)
  · rw [swapRows_symm]
    exact det_swapRows_lt A (r.val - s.val - 1) s r (by omega)

theorem det_eq_zero_of_eq_rows {n : Nat} (A : Matrix n n) (r s : Fin n) (hne : r ≠ s)
    (heq : ∀ j, A r j = A s j) : det A = 0 := by
  have hsw : swapRows A r s = A := by
    funext i j
    simp only [swapRows]
    by_cases hir : i = r
    · subst hir; simp [heq j]
    · by_cases his : i = s
      · subst his; simp [hir, heq j]
      · simp [hir, his]
  have hneg := det_swapRows A r s hne
  rw [hsw] at hneg
  have h2 : (2 : Q) * det A = 0 := by
    calc (2 : Q) * det A = det A + det A := by domino_ring
      _ = det A + (-det A) := by conv => lhs; arg 2; rw [hneg]
      _ = 0 := by domino_ring
  have h2ne : (2 : Q) ≠ 0 := by
    intro h; have := Quotient.exact h
    change (2 : Int) * (1 : Nat) = (0 : Int) * (1 : Nat) at this; omega
  by_cases hd : det A = 0
  · exact hd
  · exact absurd h2 (Q.mul_ne_zero h2ne hd)

theorem det_addRowMul {n : Nat} (A : Matrix n n) (r s : Fin n) (hne : r ≠ s) (c : Q) :
    det (addRowMul A r s c) = det A := by
  unfold addRowMul
  rw [det_updateRow_add, det_updateRow_smul]
  have hA : updateRow A r (fun j => A r j) = A := by
    funext i j; simp only [updateRow]
    by_cases h : i = r
    · subst h; simp
    · simp [h]
  have hzero : det (updateRow A r (fun j => A s j)) = 0 := by
    apply det_eq_zero_of_eq_rows _ r s hne
    intro j; simp [updateRow, Ne.symm hne]
  rw [hA, hzero]
  domino_ring

private theorem det_smul_prefix {n : Nat} (c : Q) (A : Matrix n n) :
    ∀ k : Nat, k ≤ n →
      det (fun i j => if i.val < k then c * A i j else A i j) = c ^ k * det A
  | 0, _ => by
    have h : (fun i j => if i.val < 0 then c * A i j else A i j) = A := by
      funext i j; simp
    rw [h]; change det A = (1 : Q) * det A; domino_ring
  | k + 1, hk => by
    let r : Fin n := ⟨k, by omega⟩
    let prev : Matrix n n := fun i j => if i.val < k then c * A i j else A i j
    have hstep : (fun i j => if i.val < k + 1 then c * A i j else A i j) =
        updateRow prev r (fun j => c * A r j) := by
      funext i j
      simp only [updateRow, prev]
      by_cases hir : i = r
      · subst hir; simp [r]
      · have hne : i.val ≠ k := fun hv => hir (Fin.ext (by simpa [r] using hv))
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        by_cases h : i.val < k
        · rw [if_pos (hiff.mpr h), if_neg hir, if_pos h]
        · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg hir, if_neg h]
    have hprev : updateRow prev r (fun j => A r j) = prev := by
      funext i j; simp only [updateRow, prev]
      by_cases hir : i = r
      · subst hir; simp [r]
      · simp [hir]
    rw [hstep, det_updateRow_smul, hprev, det_smul_prefix c A k (by omega)]
    change c * (c ^ k * det A) = (c ^ k * c) * det A
    domino_ring

theorem det_smul {n : Nat} (c : Q) (A : Matrix n n) :
    det (fun i j => c * A i j) = c ^ n * det A := by
  have h : (fun i j => c * A i j) = (fun i j => if i.val < n then c * A i j else A i j) := by
    funext i j; rw [if_pos i.isLt]
  rw [h]
  exact det_smul_prefix c A n (Nat.le_refl n)

theorem det_lowerTriangular : ∀ {n : Nat} (A : Matrix n n),
    (∀ i j : Fin n, i.val < j.val → A i j = 0) → det A = diagProduct A
  | 0, _, _ => rfl
  | n + 1, A, htri => by
    rw [det, sum_succ]
    have hrest : sum (fun j : Fin n =>
        alternatingSign j.succ.val * A 0 j.succ * det (minor A 0 j.succ)) = 0 := by
      apply sum_eq_zero_of_eq_zero; intro j
      have h0 : A 0 j.succ = 0 := htri 0 j.succ (by simp [Fin.succ])
      rw [h0]; domino_ring
    rw [hrest]
    have hmin_tri : ∀ i j : Fin n, i.val < j.val → minor A 0 0 i j = 0 := by
      intro i j hij
      simp only [minor, skipFin_zero]
      exact htri i.succ j.succ (by simp [Fin.succ]; omega)
    rw [det_lowerTriangular (minor A 0 0) hmin_tri]
    unfold diagProduct
    rw [prod_succ]
    change (1 : Q) * A 0 0 * prod (fun i : Fin n => A i.succ i.succ) + 0 =
           A 0 0 * prod (fun i : Fin n => A i.succ i.succ)
    domino_ring

theorem det_diagonal {n : Nat} (d : Fin n → Q) :
    det (fun i j => if i = j then d i else 0) = prod d := by
  rw [det_lowerTriangular]
  · unfold diagProduct
    apply prod_congr; intro i; simp
  · intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [hne]

theorem det_identity (n : Nat) : det (one n) = 1 := by
  rw [show one n = (fun i j => if i = j then (1 : Q) else 0) from rfl, det_diagonal]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_succ, ih]
    exact show (1 : Q) * 1 = 1 by domino_ring

def SchurMonotone {n : Nat} (A : Matrix n n) (k : Nat) : Prop :=
  (hk : k ≤ n) →
    det A ≤ det (fun i j : Fin k => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
            det (fun i j : Fin (n - k) => A ⟨i.val + k, by omega⟩ ⟨j.val + k, by omega⟩)

end Matrix
end Domino32
