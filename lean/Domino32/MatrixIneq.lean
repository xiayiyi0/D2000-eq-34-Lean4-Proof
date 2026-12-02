import Domino32.MatrixDet

namespace Domino32
namespace Matrix

/-! ## Quadratic form helpers and `PositiveDefinite` properties -/

theorem sum_sq_nonneg {n : Nat} (v : Vector n) : 0 ≤ dot v v := by
  change 0 ≤ sum (fun i => v i * v i)
  exact sum_nonneg (fun i => Q.sq_nonneg (v i))

theorem sum_nonneg_eq_zero_iff {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) :
    sum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum i
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      rw [sum_succ] at hsum
      have h0 : 0 ≤ f 0 := hf 0
      have hr : 0 ≤ sum (fun j : Fin n => f j.succ) := sum_nonneg (fun j => hf j.succ)
      have hf0 : f 0 = 0 := by
        apply Classical.byContradiction
        intro hne
        have hpos : 0 < f 0 := Q.lt_of_le_of_ne h0 (Ne.symm hne)
        have hgt : 0 < f 0 + sum (fun j : Fin n => f j.succ) := Q.add_pos_of_pos_of_nonneg hpos hr
        rw [hsum] at hgt
        exact hgt.2 (Q.le_refl 0)
      have hrem : sum (fun j : Fin n => f j.succ) = 0 := by
        rw [hf0] at hsum
        simpa only [show (0 : Q) + sum (fun j : Fin n => f j.succ) = sum (fun j : Fin n => f j.succ) by domino_ring] using hsum
      refine Fin.cases hf0 ?_ i
      intro j
      exact ih (fun k => hf k.succ) hrem j
  · intro hz
    exact sum_eq_zero_of_eq_zero hz

theorem dot_self_eq_zero_iff {n : Nat} (v : Vector n) : dot v v = 0 ↔ v = fun _ => 0 := by
  constructor
  · intro h
    have h0 := (sum_nonneg_eq_zero_iff (f := fun i => v i * v i) (fun i => Q.sq_nonneg (v i))).mp h
    funext i
    have hi := h0 i
    apply Classical.byContradiction
    intro hne
    exact Q.mul_ne_zero hne hne hi
  · intro hv
    subst hv
    exact sum_eq_zero_of_eq_zero (fun _ => by change (0 : Q) * 0 = 0; domino_ring)

theorem dot_matvec_transpose_mul {m n : Nat} (K : Matrix m n) (v : Vector n) :
    dot v (matvec (mul (transpose K) K) v) = dot (matvec K v) (matvec K v) := by
  change sum (fun i : Fin n => v i * sum (fun j : Fin n => sum (fun r : Fin m => K r i * K r j) * v j)) =
         sum (fun r : Fin m => sum (fun i : Fin n => K r i * v i) * sum (fun j : Fin n => K r j * v j))
  have hL : sum (fun i : Fin n => v i * sum (fun j : Fin n => sum (fun r : Fin m => K r i * K r j) * v j)) =
      sum (fun i : Fin n => sum (fun j : Fin n => sum (fun r : Fin m => (K r i * v i) * (K r j * v j)))) := by
    apply sum_congr; intro i
    rw [← sum_mul_left]
    apply sum_congr; intro j
    rw [← sum_mul_right, ← sum_mul_left]
    apply sum_congr; intro r; domino_ring
  have hR : sum (fun r : Fin m => sum (fun i : Fin n => K r i * v i) * sum (fun j : Fin n => K r j * v j)) =
      sum (fun r : Fin m => sum (fun i : Fin n => sum (fun j : Fin n => (K r i * v i) * (K r j * v j)))) := by
    apply sum_congr; intro r
    rw [← sum_mul_right]
    apply sum_congr; intro i
    rw [← sum_mul_left]
  rw [hL, hR]
  calc sum (fun i : Fin n => sum (fun j : Fin n => sum (fun r : Fin m => (K r i * v i) * (K r j * v j))))
      = sum (fun i : Fin n => sum (fun r : Fin m => sum (fun j : Fin n => (K r i * v i) * (K r j * v j)))) := by
        apply sum_congr; intro i; exact sum_swap _
    _ = sum (fun r : Fin m => sum (fun i : Fin n => sum (fun j : Fin n => (K r i * v i) * (K r j * v j)))) :=
        sum_swap _

/-- Adding a linear combination of rows `j ≠ r` to row `r` preserves `det`. -/
private theorem det_addRow_ne_prefix {n : Nat} (A : Matrix n n) (r : Fin n) (coeff : Fin n → Q) :
    ∀ k : Nat, k ≤ n →
      det (updateRow A r (fun c => A r c + sum (fun j : Fin n =>
          if j ≠ r ∧ j.val < k then coeff j * A j c else 0))) = det A
  | 0, _ => by
    have h0 : ∀ c, sum (fun j : Fin n => if j ≠ r ∧ j.val < 0 then coeff j * A j c else 0) = 0 := by
      intro c; apply sum_eq_zero_of_eq_zero; intro j; simp
    have hm : updateRow A r (fun c => A r c + sum (fun j : Fin n =>
        if j ≠ r ∧ j.val < 0 then coeff j * A j c else 0)) = A := by
      funext i c; simp only [updateRow, h0]; by_cases h : i = r
      · rw [h, if_pos rfl]; domino_ring
      · rw [if_neg h]
    rw [hm]
  | k + 1, hk => by
    let s : Fin n := ⟨k, by omega⟩
    by_cases hsr : s ≠ r
    · let M := updateRow A r (fun c => A r c + sum (fun j : Fin n =>
          if j ≠ r ∧ j.val < k then coeff j * A j c else 0))
      have hstep : updateRow A r (fun c => A r c + sum (fun j : Fin n =>
            if j ≠ r ∧ j.val < k + 1 then coeff j * A j c else 0)) =
          addRowMul M r s (coeff s) := by
        funext i c
        simp only [addRowMul, updateRow, M]
        by_cases hir : i = r
        · rw [hir, if_pos rfl, if_pos rfl, if_neg hsr]
          have hsplit : sum (fun j : Fin n =>
              if j ≠ r ∧ j.val < k + 1 then coeff j * A j c else 0) =
              sum (fun j : Fin n =>
                (if j ≠ r ∧ j.val < k then coeff j * A j c else 0) +
                (if j = s then coeff j * A j c else 0)) := by
            apply sum_congr; intro j
            by_cases hjs : j = s
            · rw [hjs]
              have h1 : s ≠ r ∧ s.val < k + 1 := ⟨hsr, by simp [s]⟩
              have h2 : ¬ (s ≠ r ∧ s.val < k) := by simp [s]
              rw [if_pos h1, if_neg h2, if_pos rfl]; domino_ring
            · have hne : j.val ≠ k := fun hv => hjs (Fin.ext (by simpa [s] using hv))
              have hiff : (j ≠ r ∧ j.val < k + 1) ↔ (j ≠ r ∧ j.val < k) := by omega
              by_cases hj : j ≠ r ∧ j.val < k
              · rw [if_pos (hiff.mpr hj), if_pos hj, if_neg hjs]; domino_ring
              · rw [if_neg (fun hc => hj (hiff.mp hc)), if_neg hj, if_neg hjs]; domino_ring
          rw [hsplit, sum_add_distrib, sum_ite_eq s (fun j => coeff j * A j c)]
          simp only [↓reduceIte]
          domino_ring
        · rw [if_neg hir, if_neg hir, if_neg hir]
      rw [hstep, det_addRowMul M r s hsr.symm]
      exact det_addRow_ne_prefix A r coeff k (by omega)
    · have hsreq : s = r := Classical.byContradiction hsr
      have heq : updateRow A r (fun c => A r c + sum (fun j : Fin n =>
            if j ≠ r ∧ j.val < k + 1 then coeff j * A j c else 0)) =
          updateRow A r (fun c => A r c + sum (fun j : Fin n =>
            if j ≠ r ∧ j.val < k then coeff j * A j c else 0)) := by
        funext i c; simp only [updateRow]
        by_cases hir : i = r
        · rw [hir, if_pos rfl, if_pos rfl]; congr 1
          apply sum_congr; intro j
          have hiff : (j ≠ r ∧ j.val < k + 1) ↔ (j ≠ r ∧ j.val < k) := by
            have hrv : r.val = k := by rw [← hsreq]
            constructor
            · rintro ⟨hjn, hlt⟩
              have : j.val ≠ k := fun hv => hjn (Fin.ext (by omega))
              exact ⟨hjn, by omega⟩
            · rintro ⟨hjn, hlt⟩; exact ⟨hjn, by omega⟩
          by_cases hj : j ≠ r ∧ j.val < k
          · rw [if_pos (hiff.mpr hj), if_pos hj]
          · rw [if_neg (fun hc => hj (hiff.mp hc)), if_neg hj]
        · rw [if_neg hir, if_neg hir]
      rw [heq]
      exact det_addRow_ne_prefix A r coeff k (by omega)

/-- Invertible matrices (`det K ≠ 0`) have trivial kernel: `matvec K v = 0 → v = 0`. -/
theorem eq_zero_of_matvec_eq_zero {n : Nat} {K : Matrix n n} (hdet : det K ≠ 0)
    {v : Vector n} (hv : matvec K v = fun _ => 0) : v = fun _ => 0 := by
  funext r
  apply Classical.byContradiction
  intro hvr
  let A := transpose K
  let M := updateRow A r (fun c => v r * A r c)
  have hdetM : det M = v r * det A := by
    have hA : updateRow A r (A r) = A := by
      funext i j; simp only [updateRow]; by_cases h : i = r <;> simp [h]
    have h := det_updateRow_smul A r (v r) (A r)
    rw [hA] at h
    exact h
  have hrow0 : updateRow M r (fun c => M r c + sum (fun j : Fin n =>
        if j ≠ r ∧ j.val < n then v j * M j c else 0)) =
      updateRow M r (fun _ => 0) := by
    funext i c
    simp only [updateRow]
    by_cases hir : i = r
    · rw [hir, if_pos rfl, if_pos rfl]
      have hMr : M r c = v r * A r c := by simp [M, updateRow]
      rw [hMr]
      have hsum : v r * A r c + sum (fun j : Fin n => if j ≠ r ∧ j.val < n then v j * M j c else 0) =
          matvec K v c := by
        change v r * K c r + sum (fun j : Fin n => if j ≠ r ∧ j.val < n then v j * M j c else 0) =
          sum (fun j : Fin n => K c j * v j)
        have hs : sum (fun j : Fin n => K c j * v j) =
            sum (fun j : Fin n => (if j = r then v r * K c r else 0) +
              (if j ≠ r ∧ j.val < n then v j * M j c else 0)) := by
          apply sum_congr; intro j
          by_cases hjr : j = r
          · rw [hjr]
            have hnot : ¬ (r ≠ r ∧ r.val < n) := by simp
            rw [if_pos rfl, if_neg hnot]; domino_ring
          · have hcond : j ≠ r ∧ j.val < n := ⟨hjr, j.isLt⟩
            have hMj : M j c = K c j := by simp [M, updateRow, hjr, A, transpose]
            rw [if_neg hjr, if_pos hcond, hMj]; domino_ring
        rw [hs, sum_add_distrib, sum_ite_eq r (fun _ => v r * K c r)]
      rw [hsum, hv]
    · rw [if_neg hir, if_neg hir]
  have hzero : det M = 0 := by
    have h1 := det_addRow_ne_prefix M r v n (Nat.le_refl n)
    rw [hrow0, det_updateRow_zero] at h1
    exact h1.symm
  rw [hdetM, det_transpose] at hzero
  exact Q.mul_ne_zero hvr hdet hzero

/-- If `det K ≠ 0`, then `Kᵀ K` is positive definite with `det (Kᵀ K) = (det K)^2`. -/
theorem gram_right_pd {n : Nat} {K : Matrix n n} (hdet : det K ≠ 0) :
    PositiveDefinite (mul (transpose K) K) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Symmetric
    rw [transpose_mul, transpose_transpose]
  · intro v
    rw [dot_matvec_transpose_mul]
    exact sum_sq_nonneg (matvec K v)
  · intro v hv
    rw [dot_matvec_transpose_mul] at hv
    have hKv : matvec K v = fun _ => 0 := (dot_self_eq_zero_iff (matvec K v)).mp hv
    exact eq_zero_of_matvec_eq_zero hdet hKv

/-- If `det K ≠ 0`, then `K Kᵀ` is positive definite with `det (K Kᵀ) = (det K)^2`. -/
theorem gram_left_pd {n : Nat} {K : Matrix n n} (hdet : det K ≠ 0) :
    PositiveDefinite (mul K (transpose K)) := by
  have hdetT : det (transpose K) ≠ 0 := by rwa [det_transpose]
  have h := gram_right_pd hdetT
  rwa [transpose_transpose] at h

theorem det_gram_left {n : Nat} (K : Matrix n n) :
    det (mul K (transpose K)) = det K * det K := by
  rw [det_mul, det_transpose]

theorem det_gram_right {n : Nat} (K : Matrix n n) :
    det (mul (transpose K) K) = det K * det K := by
  rw [det_mul, det_transpose]

/-- Every diagonal entry of a positive-definite matrix is strictly positive. -/
theorem pd_diag_pos {n : Nat} {A : Matrix n n} (hpd : PositiveDefinite A) (i : Fin n) :
    0 < A i i := by
  let e : Vector n := fun j => if j = i then 1 else 0
  have hquad : dot e (matvec A e) = A i i := by
    have hmv : ∀ r : Fin n, matvec A e r = A r i := by
      intro r
      change sum (fun j : Fin n => A r j * (if j = i then (1 : Q) else 0)) = A r i
      have hs : (fun j : Fin n => A r j * (if j = i then (1 : Q) else 0)) =
          (fun j : Fin n => if j = i then A r j else 0) := by
        funext j; by_cases h : j = i <;> simp [h] <;> domino_ring
      rw [hs, sum_ite_eq]
    change sum (fun r : Fin n => (if r = i then (1 : Q) else 0) * matvec A e r) = A i i
    have hs : (fun r : Fin n => (if r = i then (1 : Q) else 0) * matvec A e r) =
        (fun r : Fin n => if r = i then A r i else 0) := by
      funext r; rw [hmv r]; by_cases h : r = i <;> simp [h] <;> domino_ring
    rw [hs, sum_ite_eq]
  have hnn : 0 ≤ A i i := by rw [← hquad]; exact hpd.2.1 e
  apply Q.lt_of_le_of_ne hnn
  intro h0
  have he0 : e = fun _ => 0 := hpd.2.2 e (by rw [hquad, ← h0])
  have h10 : e i = 0 := congrFun he0 i
  simp [e] at h10
  exact Q.zero_ne_one h10.symm

/-- Any principal submatrix (or permutation congruence) of a PD matrix via an injective index map is PD. -/
theorem pd_submatrix {m n : Nat} {A : Matrix n n} (hpd : PositiveDefinite A)
    (f : Fin m → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    PositiveDefinite (fun i j => A (f i) (f j)) := by
  have hsym : Symmetric (fun i j => A (f i) (f j)) := by
    funext i j
    exact congrFun (congrFun hpd.1 (f i)) (f j)
  have hquad : ∀ w : Vector m,
      dot w (matvec (fun i j => A (f i) (f j)) w) =
      dot (fun k : Fin n => sum (fun i : Fin m => if f i = k then w i else 0))
          (matvec A (fun k : Fin n => sum (fun j : Fin m => if f j = k then w j else 0))) := by
    intro w
    let v : Vector n := fun k => sum (fun i : Fin m => if f i = k then w i else 0)
    have hmv : ∀ r : Fin n, matvec A v r = sum (fun j : Fin m => A r (f j) * w j) := by
      intro r
      change sum (fun k : Fin n => A r k * sum (fun j : Fin m => if f j = k then w j else 0)) = _
      have h1 : sum (fun k : Fin n => A r k * sum (fun j : Fin m => if f j = k then w j else 0)) =
          sum (fun k : Fin n => sum (fun j : Fin m => if f j = k then A r k * w j else 0)) := by
        apply sum_congr; intro k
        rw [← sum_mul_left]
        apply sum_congr; intro j
        by_cases h : f j = k <;> simp [h] <;> domino_ring
      rw [h1, sum_swap]
      apply sum_congr; intro j
      exact sum_ite_eq' (f j) (fun k => A r k * w j)
    have hdot : dot v (matvec A v) =
        sum (fun k : Fin n => sum (fun i : Fin m => if f i = k then w i * matvec A v k else 0)) := by
      change sum (fun k : Fin n => sum (fun i : Fin m => if f i = k then w i else 0) * matvec A v k) = _
      apply sum_congr; intro k
      rw [← sum_mul_right]
      apply sum_congr; intro i
      by_cases h : f i = k <;> simp [h] <;> domino_ring
    rw [hdot, sum_swap]
    change sum (fun i : Fin m => w i * sum (fun j : Fin m => A (f i) (f j) * w j)) =
           sum (fun i : Fin m => sum (fun k : Fin n => if f i = k then w i * matvec A v k else 0))
    apply sum_congr; intro i
    rw [sum_ite_eq' (f i) (fun k => w i * matvec A v k), hmv (f i)]
  refine ⟨hsym, ?_, ?_⟩
  · intro w; rw [hquad w]; exact hpd.2.1 _
  · intro w hw
    rw [hquad w] at hw
    have hv0 := hpd.2.2 _ hw
    funext i
    have hfi : sum (fun j : Fin m => if f j = f i then w j else 0) = 0 := congrFun hv0 (f i)
    have hrewrite : (fun j : Fin m => if f j = f i then w j else 0) =
        (fun j : Fin m => if j = i then w j else 0) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · have hf : f j ≠ f i := fun heq => h (hinj j i heq)
        simp [h, hf]
    rw [hrewrite, sum_ite_eq] at hfi
    exact hfi

/-- 1-step Schur complement preserves `PositiveDefinite` (completing the square). -/
theorem pd_trueSchur {n : Nat} {A : Matrix (n + 1) (n + 1)} (hpd : PositiveDefinite A) :
    PositiveDefinite (trueSchur A) := by
  have ha0 : 0 < A 0 0 := pd_diag_pos hpd 0
  have ha0_ne : A 0 0 ≠ 0 := Q.ne_zero_of_pos ha0
  have hsymA : ∀ i j, A i j = A j i := fun i j => (congrFun (congrFun hpd.1 i) j).symm
  have hsymS : Symmetric (trueSchur A) := by
    funext i j
    change A j.succ i.succ - A j.succ 0 * Q.inv (A 0 0) * A 0 i.succ =
           A i.succ j.succ - A i.succ 0 * Q.inv (A 0 0) * A 0 j.succ
    rw [hsymA j.succ i.succ, hsymA j.succ 0, hsymA 0 i.succ]
    domino_ring
  have hquad : ∀ w : Vector n,
      let t := sum (fun j : Fin n => A 0 j.succ * w j)
      let v : Vector (n + 1) := Fin.cases (-(Q.inv (A 0 0) * t)) w
      dot w (matvec (trueSchur A) w) = dot v (matvec A v) := by
    intro w
    dsimp only
    let t := sum (fun j : Fin n => A 0 j.succ * w j)
    let v0 : Q := -(Q.inv (A 0 0) * t)
    let v : Vector (n + 1) := Fin.cases v0 w
    have hv0_eq : v 0 = v0 := rfl
    have hvs_eq : ∀ i : Fin n, v i.succ = w i := fun _ => rfl
    have hmv0 : matvec A v 0 = A 0 0 * v0 + t := by
      change sum (fun j : Fin (n + 1) => A 0 j * v j) = A 0 0 * v0 + t
      rw [sum_succ]
      rfl
    have hmvs : ∀ i : Fin n, matvec A v i.succ = A i.succ 0 * v0 + sum (fun j : Fin n => A i.succ j.succ * w j) := by
      intro i
      change sum (fun j : Fin (n + 1) => A i.succ j * v j) = _
      rw [sum_succ]
      rfl
    have hdot_v : dot v (matvec A v) =
        v0 * (A 0 0 * v0 + t) +
        v0 * sum (fun i : Fin n => w i * A i.succ 0) +
        sum (fun i : Fin n => w i * sum (fun j : Fin n => A i.succ j.succ * w j)) := by
      change sum (fun i : Fin (n + 1) => v i * matvec A v i) = _
      rw [sum_succ, hv0_eq, hmv0]
      have htail : sum (fun i : Fin n => v i.succ * matvec A v i.succ) =
          sum (fun i : Fin n => w i * (A i.succ 0 * v0) + w i * sum (fun j : Fin n => A i.succ j.succ * w j)) := by
        apply sum_congr; intro i
        rw [hvs_eq i, hmvs i]; domino_ring
      rw [htail, sum_add_distrib]
      have hmid : sum (fun i : Fin n => w i * (A i.succ 0 * v0)) = v0 * sum (fun i : Fin n => w i * A i.succ 0) := by
        rw [← sum_mul_left]; apply sum_congr; intro i; domino_ring
      rw [hmid]; domino_ring
    have ht_sym : sum (fun i : Fin n => w i * A i.succ 0) = t := by
      apply sum_congr; intro i; rw [hsymA i.succ 0]; domino_ring
    have hcancel : A 0 0 * v0 = -t := by
      calc A 0 0 * v0 = -((A 0 0 * Q.inv (A 0 0)) * t) := by dsimp only [v0]; domino_ring
        _ = -(1 * t) := by rw [Q.mul_inv_cancel (A 0 0) ha0_ne]
        _ = -t := by domino_ring
    have hquad_rhs : dot v (matvec A v) =
        sum (fun i : Fin n => w i * sum (fun j : Fin n => A i.succ j.succ * w j)) - Q.inv (A 0 0) * t * t := by
      rw [hdot_v, ht_sym, hcancel]
      dsimp only [v0]
      domino_ring
    have hquad_lhs : dot w (matvec (trueSchur A) w) =
        sum (fun i : Fin n => w i * sum (fun j : Fin n => A i.succ j.succ * w j)) - Q.inv (A 0 0) * t * t := by
      change sum (fun i : Fin n => w i * sum (fun j : Fin n =>
        (A i.succ j.succ - A i.succ 0 * Q.inv (A 0 0) * A 0 j.succ) * w j)) = _
      have h1 : sum (fun i : Fin n => w i * sum (fun j : Fin n =>
            (A i.succ j.succ - A i.succ 0 * Q.inv (A 0 0) * A 0 j.succ) * w j)) =
          sum (fun i : Fin n => w i * sum (fun j : Fin n => A i.succ j.succ * w j) -
            (w i * A i.succ 0) * (Q.inv (A 0 0) * t)) := by
        apply sum_congr; intro i
        have hinner : sum (fun j : Fin n => (A i.succ j.succ - A i.succ 0 * Q.inv (A 0 0) * A 0 j.succ) * w j) =
            sum (fun j : Fin n => A i.succ j.succ * w j) - (A i.succ 0 * Q.inv (A 0 0)) * t := by
          have hs : (fun j : Fin n => (A i.succ j.succ - A i.succ 0 * Q.inv (A 0 0) * A 0 j.succ) * w j) =
              (fun j : Fin n => A i.succ j.succ * w j - (A i.succ 0 * Q.inv (A 0 0)) * (A 0 j.succ * w j)) := by
            funext j; domino_ring
          rw [hs, sum_sub_distrib, sum_mul_left]
        rw [hinner]; domino_ring
      rw [h1, sum_sub_distrib, sum_mul_right, ht_sym]
      domino_ring
    rw [hquad_lhs, hquad_rhs]
  refine ⟨hsymS, ?_, ?_⟩
  · intro w; rw [hquad w]; exact hpd.2.1 _
  · intro w hw
    rw [hquad w] at hw
    have hv0 := hpd.2.2 _ hw
    funext i
    exact congrFun hv0 i.succ

/-- Every positive-definite matrix has strictly positive determinant. -/
theorem pd_det_pos : ∀ {n : Nat} {A : Matrix n n}, PositiveDefinite A → 0 < det A
  | 0, _, _ => Q.zero_lt_one
  | _ + 1, A, hpd => by
    have ha0 : 0 < A 0 0 := pd_diag_pos hpd 0
    rw [det_trueSchur A (Q.ne_zero_of_pos ha0)]
    exact Q.mul_pos ha0 (pd_det_pos (pd_trueSchur hpd))

/-! ## Elementary 1-row Fischer, Hadamard, and General Fischer inequalities -/

/-- Key 1-row Fischer inequality: for any `(m+1)×(m+1)` PD matrix `R`,
    `det R ≤ R 0 0 * det (minor R 0 0)`. -/
theorem det_le_entry00_mul_minor00 : ∀ {m : Nat} {R : Matrix (m + 1) (m + 1)},
    PositiveDefinite R → det R ≤ R 0 0 * det (minor R 0 0)
  | 0, R, _ => by
    rw [det_one, det_zero]
    rw [show R 0 0 * 1 = R 0 0 by domino_ring]
    exact Q.le_refl _
  | m + 1, R, hpd => by
    let idx0 : Fin (m + 2) := 0
    let idx1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
    have h01 : idx0 ≠ idx1 := (Fin.succ_ne_zero 0).symm
    let σ : Fin (m + 2) → Fin (m + 2) := fun i =>
      if i = idx0 then idx1 else if i = idx1 then idx0 else i
    have hσ_inv : ∀ i, σ (σ i) = i := by
      intro i; simp only [σ]
      by_cases h0 : i = idx0
      · subst h0; simp [h01.symm]
      · by_cases h1 : i = idx1
        · subst h1; simp
        · simp [h0, h1]
    let R' : Matrix (m + 2) (m + 2) := fun i j => R (σ i) (σ j)
    have hpd' : PositiveDefinite R' := pd_submatrix hpd σ (fun a b h => by
      have := congrArg σ h; rwa [hσ_inv, hσ_inv] at this)
    have hdet' : det R' = det R := det_symSwap R idx0 idx1
    have hR'00 : R' 0 0 = R idx1 idx1 := by simp [R', σ, idx0]
    have hR11_pos : 0 < R idx1 idx1 := pd_diag_pos hpd idx1
    have hR11_ne : R idx1 idx1 ≠ 0 := Q.ne_zero_of_pos hR11_pos
    let S : Matrix (m + 1) (m + 1) := trueSchur R'
    have hpdS : PositiveDefinite S := pd_trueSchur hpd'
    have hih : det S ≤ S 0 0 * det (minor S 0 0) := det_le_entry00_mul_minor00 hpdS
    have hS00 : S 0 0 ≤ R 0 0 := by
      have hsym : R idx0 idx1 = R idx1 idx0 := (congrFun (congrFun hpd.1 idx0) idx1).symm
      have hEq : S 0 0 = R 0 0 - (R idx0 idx1 * R idx0 idx1) * Q.inv (R idx1 idx1) := by
        simp only [S, trueSchur, R']
        have hσ0 : σ 0 = idx1 := by simp [σ, idx0]
        have hσ1 : σ (0 : Fin (m + 1)).succ = idx0 := by simp [σ, idx1, h01.symm]
        rw [hσ0, hσ1, hsym]
        change R idx0 idx0 - R idx1 idx0 * Q.inv (R idx1 idx1) * R idx1 idx0 =
          R idx0 idx0 - (R idx1 idx0 * R idx1 idx0) * Q.inv (R idx1 idx1)
        domino_ring
      rw [hEq]
      apply Q.sub_nonneg_iff.mp
      have hnn : 0 ≤ (R idx0 idx1 * R idx0 idx1) * Q.inv (R idx1 idx1) :=
        Q.mul_nonneg (Q.sq_nonneg _) (Q.inv_pos hR11_pos).1
      rwa [show R 0 0 - (R 0 0 - R idx0 idx1 * R idx0 idx1 * Q.inv (R idx1 idx1)) =
        R idx0 idx1 * R idx0 idx1 * Q.inv (R idx1 idx1) by domino_ring]
    have hminS : minor S 0 0 = trueSchur (minor R 0 0) := by
      funext i j
      simp only [minor, skipFin_zero, S, trueSchur, R']
      have hσ0 : σ 0 = idx1 := by simp [σ, idx0]
      have hσ_ss : ∀ k : Fin m, σ k.succ.succ = k.succ.succ := by
        intro k
        have hne0 : k.succ.succ ≠ idx0 := Fin.succ_ne_zero _
        have hne1 : k.succ.succ ≠ idx1 := fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h)
        simp [σ, hne0, hne1]
      rw [hσ0, hσ_ss i, hσ_ss j]
    have hminS_pos : 0 < det (minor S 0 0) := pd_det_pos (pd_submatrix hpdS Fin.succ (fun _ _ h => Fin.succ_inj.mp h))
    have hstep1 : det S ≤ R 0 0 * det (minor S 0 0) :=
      Q.le_trans hih (Q.mul_le_mul_of_nonneg_right hS00 hminS_pos.1)
    have hstep2 : R idx1 idx1 * det S ≤ R idx1 idx1 * (R 0 0 * det (trueSchur (minor R 0 0))) := by
      rw [← hminS]
      exact Q.mul_le_mul_of_nonneg_left hstep1 hR11_pos.1
    have hdet_lhs : det R = R idx1 idx1 * det S := by
      rw [← hdet', det_trueSchur R' (by rw [hR'00]; exact hR11_ne), hR'00]
    have hdet_min : det (minor R 0 0) = R idx1 idx1 * det (trueSchur (minor R 0 0)) := by
      have hm00 : minor R 0 0 0 0 = R idx1 idx1 := rfl
      rw [det_trueSchur (minor R 0 0) (by rw [hm00]; exact hR11_ne), hm00]
    rw [hdet_lhs, hdet_min]
    rwa [show R idx1 idx1 * (R 0 0 * det (trueSchur (minor R 0 0))) =
      R 0 0 * (R idx1 idx1 * det (trueSchur (minor R 0 0))) by domino_ring] at hstep2

/-- Hadamard's inequality for positive-definite matrices over `Q`: `det A ≤ diagProduct A`. -/
theorem hadamard_ineq : ∀ {n : Nat} {A : Matrix n n}, PositiveDefinite A → det A ≤ diagProduct A
  | 0, _, _ => Q.le_refl 1
  | _ + 1, A, hpd => by
    have h1 := det_le_entry00_mul_minor00 hpd
    have hmin_pd : PositiveDefinite (minor A 0 0) :=
      pd_submatrix hpd Fin.succ (fun _ _ h => Fin.succ_inj.mp h)
    have hih := hadamard_ineq hmin_pd
    have ha0 : 0 < A 0 0 := pd_diag_pos hpd 0
    have h2 : A 0 0 * det (minor A 0 0) ≤ A 0 0 * diagProduct (minor A 0 0) :=
      Q.mul_le_mul_of_nonneg_left hih ha0.1
    have hdp : A 0 0 * diagProduct (minor A 0 0) = diagProduct A := by
      unfold diagProduct
      rw [prod_succ]
      congr 1
    rw [hdp] at h2
    exact Q.le_trans h1 h2

/-- General Fischer's inequality for a `(k+m)×(k+m)` positive-definite matrix `A`:
    `det A ≤ det (topLeft A) * det (botRight A)`. -/
theorem fischer_ineq : ∀ (k m : Nat) (A : Matrix (k + m) (k + m)), PositiveDefinite A →
    det A ≤ det (fun i j : Fin k => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
            det (fun i j : Fin m => A ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩)
  | 0, m, A, _ => by
    rw [det_zero]
    have hEq : det (fun i j : Fin m => A ⟨0 + i.val, by omega⟩ ⟨0 + j.val, by omega⟩) = det A := by
      have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (M : Matrix n1 n1),
          det (fun i j : Fin n2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det M := by
        intro n1 n2 heq M; subst heq; rfl
      have h0 : (fun i j : Fin m => A ⟨0 + i.val, by omega⟩ ⟨0 + j.val, by omega⟩) =
          (fun i j : Fin m => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
        funext i j; congr 1 <;> (apply Fin.ext; dsimp; omega)
      rw [h0]
      exact hcast (0 + m) m (Nat.zero_add m) A
    rw [hEq, show (1 : Q) * det A = det A by domino_ring]
    exact Q.le_refl _
  | k + 1, m, A, hpd => by
    -- Reindex `Fin ((k + 1) + m)` as `Fin ((k + m) + 1)` cleanly via `det_congr`
    let A1 : Matrix ((k + m) + 1) ((k + m) + 1) := fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hA1_det : det A1 = det A := by
      have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (M : Matrix n1 n1),
          det (fun i j : Fin n2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det M := by
        intro n1 n2 heq M; subst heq; rfl
      exact hcast ((k + 1) + m) ((k + m) + 1) (by omega) A
    have hA1_pd : PositiveDefinite A1 :=
      pd_submatrix hpd (fun i => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have ha0_pos : 0 < A1 0 0 := pd_diag_pos hA1_pd 0
    have ha0_ne : A1 0 0 ≠ 0 := Q.ne_zero_of_pos ha0_pos
    let S : Matrix (k + m) (k + m) := trueSchur A1
    have hpdS : PositiveDefinite S := pd_trueSchur hA1_pd
    have hih := fischer_ineq k m S hpdS
    -- Top-left of S is trueSchur of top-left of A
    let TL : Matrix (k + 1) (k + 1) := fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hTL_schur : (fun i j : Fin k => S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = trueSchur TL := by
      funext i j
      simp only [S, trueSchur, A1, TL]
      rfl
    have hTL_det : A1 0 0 * det (fun i j : Fin k => S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det TL := by
      rw [hTL_schur]
      have h00 : TL 0 0 = A1 0 0 := rfl
      rw [det_trueSchur TL (by rw [h00]; exact ha0_ne), h00]
    -- Bottom-right of S is trueSchur of the (1+m) principal submatrix R on {0} ∪ {k+1..k+m}
    let idxR : Fin (m + 1) → Fin ((k + m) + 1) :=
      Fin.cases 0 (fun j => ⟨(k + j.val) + 1, by omega⟩)
    have hidxR_inj : ∀ a b, idxR a = idxR b → a = b := by
      intro a b
      refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
      · intro _; rfl
      · intro j h; have hv := congrArg Fin.val h; simp [idxR] at hv
      · intro i h; have hv := congrArg Fin.val h; simp [idxR] at hv
      · intro i j h; have hv := congrArg Fin.val h; simp [idxR] at hv
        exact congrArg Fin.succ (Fin.ext (by omega))
    let R : Matrix (m + 1) (m + 1) := fun i j => A1 (idxR i) (idxR j)
    have hpdR : PositiveDefinite R := pd_submatrix hA1_pd idxR hidxR_inj
    have hR00 : R 0 0 = A1 0 0 := rfl
    have hR_min : minor R 0 0 = fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ := by
      funext i j
      simp only [minor, skipFin_zero, R, idxR, A1]
      congr 1 <;> (apply Fin.ext; dsimp; omega)
    have hR_schur : trueSchur R = fun i j : Fin m => S ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by
      funext i j
      simp only [trueSchur, R, idxR, S, A1]
      rfl
    have h1row : A1 0 0 * det (fun i j : Fin m => S ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) ≤
        A1 0 0 * det (fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩) := by
      have h := det_le_entry00_mul_minor00 hpdR
      rw [det_trueSchur R (by rw [hR00]; exact ha0_ne), hR00, hR_schur, hR_min] at h
      exact h
    have hBR_le : det (fun i j : Fin m => S ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) ≤
        det (fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩) :=
      Q.le_of_mul_le_mul_left h1row ha0_pos
    have hTL_S_pos : 0 < det (fun i j : Fin k => S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) :=
      pd_det_pos (pd_submatrix hpdS (fun i => ⟨i.val, by omega⟩)
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)))
    have hstep1 : det S ≤ det (fun i j : Fin k => S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
        det (fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩) :=
      Q.le_trans hih (Q.mul_le_mul_of_nonneg_left hBR_le hTL_S_pos.1)
    have hstep2 := Q.mul_le_mul_of_nonneg_left hstep1 ha0_pos.1
    rw [← hA1_det, det_trueSchur A1 ha0_ne]
    calc A1 0 0 * det S
        ≤ A1 0 0 * (det (fun i j : Fin k => S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
            det (fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩)) := hstep2
      _ = (A1 0 0 * det (fun i j : Fin k => S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)) *
            det (fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩) := by domino_ring
      _ = det TL * det (fun i j : Fin m => A ⟨(k + 1) + i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩) := by
          rw [hTL_det]

/-- `SchurMonotone` holds for every positive-definite matrix and every split `k ≤ n`. -/
theorem pd_schurMonotone {n : Nat} {A : Matrix n n} (hpd : PositiveDefinite A) (k : Nat) :
    SchurMonotone A k := by
  intro hk
  let m := n - k
  have hkm : k + m = n := by omega
  let A' : Matrix (k + m) (k + m) := fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (M : Matrix n1 n1),
      det (fun i j : Fin n2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det M := by
    intro n1 n2 heq M; subst heq; rfl
  have hdetA' : det A' = det A := hcast n (k + m) hkm.symm A
  have hpdA' : PositiveDefinite A' :=
    pd_submatrix hpd (fun i => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hf := fischer_ineq k m A' hpdA'
  rw [hdetA'] at hf
  have hBR : (fun i j : Fin m => A' ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) =
      (fun i j : Fin (n - k) => A ⟨i.val + k, by omega⟩ ⟨j.val + k, by omega⟩) := by
    funext i j; simp only [A']; congr 1 <;> (apply Fin.ext; dsimp; omega)
  rw [hBR] at hf
  exact hf

/-! ## Bipartite diagonal-block Schur complement bound (Step 2 of Pillar 2) -/

/-- If `A` is a `(k+m)×(k+m)` PD matrix whose top-left `k×k` block is diagonal, then
    every bottom-right Schur-complement diagonal entry `s_j = A_{k+j,k+j} - ∑_{i<k} A_{i,k+j}^2 / A_{i,i}`
    is strictly positive, and `det A ≤ (∏_{i<k} A_{i,i}) * (∏_{j<m} s_j)`. -/
theorem bipartite_diag_schur_bound : ∀ (k m : Nat) (A : Matrix (k + m) (k + m)),
    PositiveDefinite A →
    (∀ i j : Fin k, i ≠ j → A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) →
    (∀ j : Fin m,
      0 < A ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
          sum (fun i : Fin k => A ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
              A ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
              Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))) ∧
    det A ≤
      prod (fun i : Fin k => A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
      prod (fun j : Fin m =>
        A ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
        sum (fun i : Fin k => A ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            A ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)))
  | 0, m, A, hpd, _ => by
    have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (M : Matrix n1 n1),
        det (fun i j : Fin n2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det M := by
      intro n1 n2 heq M; subst heq; rfl
    let B : Matrix m m := fun i j => A ⟨0 + i.val, by omega⟩ ⟨0 + j.val, by omega⟩
    have hpdB : PositiveDefinite B :=
      pd_submatrix hpd (fun i => ⟨0 + i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have hdetB : det B = det A := by
      have h0 : B = fun i j : Fin m => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
        funext i j; simp only [B]; congr 1 <;> (apply Fin.ext; dsimp; omega)
      rw [h0]
      exact hcast (0 + m) m (Nat.zero_add m) A
    constructor
    · intro j
      have h0 : sum (fun i : Fin 0 => A ⟨i.val, by omega⟩ ⟨0 + j.val, by omega⟩ *
          A ⟨i.val, by omega⟩ ⟨0 + j.val, by omega⟩ * Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) = 0 := rfl
      rw [h0]
      have hsub : B j j - 0 = B j j := by domino_ring
      exact hsub ▸ pd_diag_pos hpdB j
    · have hhad := hadamard_ineq hpdB
      rw [hdetB] at hhad
      have hp0 : prod (fun i : Fin 0 => A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) = 1 := rfl
      rw [hp0]
      have hprod_eq : prod (fun j : Fin m =>
          A ⟨0 + j.val, by omega⟩ ⟨0 + j.val, by omega⟩ -
          sum (fun i : Fin 0 => A ⟨i.val, by omega⟩ ⟨0 + j.val, by omega⟩ *
              A ⟨i.val, by omega⟩ ⟨0 + j.val, by omega⟩ *
              Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))) = diagProduct B := by
        unfold diagProduct
        apply prod_congr; intro j
        change B j j - 0 = B j j; domino_ring
      rw [hprod_eq, show (1 : Q) * diagProduct B = diagProduct B by domino_ring]
      exact hhad
  | k + 1, m, A, hpd, hdiag => by
    let A1 : Matrix ((k + m) + 1) ((k + m) + 1) := fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (M : Matrix n1 n1),
        det (fun i j : Fin n2 => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det M := by
      intro n1 n2 heq M; subst heq; rfl
    have hA1_det : det A1 = det A := hcast ((k + 1) + m) ((k + m) + 1) (by omega) A
    have hA1_pd : PositiveDefinite A1 :=
      pd_submatrix hpd (fun i => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have ha0_pos : 0 < A1 0 0 := pd_diag_pos hA1_pd 0
    have ha0_ne : A1 0 0 ≠ 0 := Q.ne_zero_of_pos ha0_pos
    have hsymA1 : ∀ i j, A1 i j = A1 j i := fun i j => (congrFun (congrFun hA1_pd.1 i) j).symm
    let S : Matrix (k + m) (k + m) := trueSchur A1
    have hpdS : PositiveDefinite S := pd_trueSchur hA1_pd
    have hzero0 : ∀ i : Fin k, A1 ⟨i.val + 1, by omega⟩ 0 = 0 ∧ A1 0 ⟨i.val + 1, by omega⟩ = 0 := by
      intro i
      have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have h0i : A ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ = 0 := hdiag 0 i.succ hne
      have hi0 : A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := hdiag i.succ 0 hne.symm
      exact ⟨hi0, h0i⟩
    have hS_tl : ∀ i j : Fin k, S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
      intro i j
      simp only [S, trueSchur]
      have hz' : A1 (⟨i.val, by omega⟩ : Fin (k + m)).succ 0 = 0 := (hzero0 i).1
      rw [hz']
      have h1 : A1 (⟨i.val, by omega⟩ : Fin (k + m)).succ (⟨j.val, by omega⟩ : Fin (k + m)).succ =
          A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := rfl
      rw [h1]
      generalize A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = x
      domino_ring
    have hS_tr : ∀ (i : Fin k) (j : Fin m),
        S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ = A ⟨i.val + 1, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ := by
      intro i j
      simp only [S, trueSchur]
      have hz : A1 (⟨i.val, by omega⟩ : Fin (k + m)).succ 0 = 0 := (hzero0 i).1
      rw [hz]
      have h1 : A1 (⟨i.val, by omega⟩ : Fin (k + m)).succ (⟨k + j.val, by omega⟩ : Fin (k + m)).succ =
          A ⟨i.val + 1, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ := by
        simp only [A1]; congr 1; apply Fin.ext; simp [Fin.succ]; omega
      rw [h1]
      generalize A ⟨i.val + 1, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ = x
      domino_ring
    have hS_diag : ∀ i j : Fin k, i ≠ j → S ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
      intro i j hij
      rw [hS_tl i j]
      have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      exact hdiag i.succ j.succ hne
    have hS_br_diag : ∀ j : Fin m,
        S ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ =
          A ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ -
          A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          Q.inv (A ⟨0, by omega⟩ ⟨0, by omega⟩) := by
      intro j
      simp only [S, trueSchur]
      have hidx : (⟨k + j.val, by omega⟩ : Fin (k + m)).succ = ⟨(k + 1) + j.val, by omega⟩ := by
        apply Fin.ext; simp [Fin.succ]; omega
      rw [hidx, hsymA1 ⟨(k + 1) + j.val, by omega⟩ 0]
      have hdiag_eq : A1 ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ =
          A ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ := rfl
      have hoff_eq : A1 0 ⟨(k + 1) + j.val, by omega⟩ = A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ := rfl
      have h00_eq : A1 0 0 = A ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
      rw [hdiag_eq, hoff_eq, h00_eq]
      generalize A ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ = d
      generalize A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ = c
      generalize Q.inv (A ⟨0, by omega⟩ ⟨0, by omega⟩) = v
      domino_ring
    obtain ⟨hih_pos, hih_det⟩ := bipartite_diag_schur_bound k m S hpdS hS_diag
    have hterm_eq : ∀ j : Fin m,
        S ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
          sum (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
              S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
              Q.inv (S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) =
        A ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ -
          sum (fun i : Fin (k + 1) => A ⟨i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
              A ⟨i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
              Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) := by
      intro j
      rw [hS_br_diag j, sum_succ (fun i : Fin (k + 1) =>
        A ⟨i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
        A ⟨i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
        Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))]
      have htail : sum (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            Q.inv (S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) =
          sum (fun i : Fin k => A ⟨i.succ.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
            A ⟨i.succ.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
            Q.inv (A ⟨i.succ.val, by omega⟩ ⟨i.succ.val, by omega⟩)) := by
        apply sum_congr; intro i
        rw [hS_tr i j, hS_tl i i]
        rfl
      rw [htail]
      have h0eq : A ⟨(0 : Fin (k + 1)).val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          A ⟨(0 : Fin (k + 1)).val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          Q.inv (A ⟨(0 : Fin (k + 1)).val, by omega⟩ ⟨(0 : Fin (k + 1)).val, by omega⟩) =
          A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          Q.inv (A ⟨0, by omega⟩ ⟨0, by omega⟩) := rfl
      rw [h0eq]
      generalize A ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ = d
      generalize A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          A ⟨0, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          Q.inv (A ⟨0, by omega⟩ ⟨0, by omega⟩) = t0
      generalize sum (fun i : Fin k => A ⟨i.succ.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          A ⟨i.succ.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
          Q.inv (A ⟨i.succ.val, by omega⟩ ⟨i.succ.val, by omega⟩)) = ts
      domino_ring
    constructor
    · intro j; rw [← hterm_eq j]; exact hih_pos j
    · have hprod_k : prod (fun i : Fin (k + 1) => A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) =
          A1 0 0 * prod (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) := by
        rw [prod_succ]
        congr 1
        apply prod_congr; intro i
        rw [hS_tl i i]; rfl
      have hprod_m : prod (fun j : Fin m =>
            S ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
            sum (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
                S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
                Q.inv (S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))) =
          prod (fun j : Fin m =>
            A ⟨(k + 1) + j.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ -
            sum (fun i : Fin (k + 1) => A ⟨i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
                A ⟨i.val, by omega⟩ ⟨(k + 1) + j.val, by omega⟩ *
                Q.inv (A ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))) :=
        prod_congr hterm_eq
      rw [← hA1_det, det_trueSchur A1 ha0_ne, hprod_k, ← hprod_m]
      have hmul := Q.mul_le_mul_of_nonneg_left hih_det ha0_pos.1
      calc A1 0 0 * det S
          ≤ A1 0 0 * (prod (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
              prod (fun j : Fin m =>
                S ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
                sum (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
                    S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
                    Q.inv (S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)))) := hmul
        _ = (A1 0 0 * prod (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) *
              prod (fun j : Fin m =>
                S ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
                sum (fun i : Fin k => S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
                    S ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
                    Q.inv (S ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))) := by domino_ring

/-- Bidirectional Schur-complement squared bound for a bipartite-structured PD matrix `M`
    on `k + m` indices where both the top-left `k×k` and bottom-right `m×m` blocks are diagonal:
    defining `x u = ∑_{v ≠ u} M_{u,v}^2 / (M_{u,u} M_{v,v})`, we have `0 < 1 - x u` for all `u`
    and `(det M)^2 ≤ (diagProduct M)^2 * ∏_u (1 - x u)`. -/
theorem bipartite_block_sq_bound (k m : Nat) (M : Matrix (k + m) (k + m))
    (hpd : PositiveDefinite M)
    (hdiag1 : ∀ i j : Fin k, i ≠ j → M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0)
    (hdiag2 : ∀ i j : Fin m, i ≠ j → M ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ = 0) :
    let x : Fin (k + m) → Q := fun u =>
      sum (fun v : Fin (k + m) =>
        if v = u then 0 else M u v * M u v * Q.inv (M u u) * Q.inv (M v v))
    (∀ u : Fin (k + m), 0 < 1 - x u) ∧
    det M * det M ≤ (diagProduct M * diagProduct M) * prod (fun u => 1 - x u) := by
  intro x
  have hsymM : ∀ u v, M u v = M v u := fun u v => (congrFun (congrFun hpd.1 u) v).symm
  -- Direction 1: eliminate top-left `k` onto bottom-right `m`
  obtain ⟨hpos1, hdet1⟩ := bipartite_diag_schur_bound k m M hpd hdiag1
  -- Direction 2: swap the two blocks to form `M' : Matrix (m + k) (m + k)`
  let swapF : Fin (m + k) → Fin (k + m) := fun u =>
    if h : u.val < m then ⟨k + u.val, by omega⟩ else ⟨u.val - m, by omega⟩
  let swapInv : Fin (k + m) → Fin (m + k) := fun u =>
    if h : u.val < k then ⟨m + u.val, by omega⟩ else ⟨u.val - k, by omega⟩
  have hswap_lr : ∀ u : Fin (m + k), swapInv (swapF u) = u := by
    intro u; simp only [swapF, swapInv]
    by_cases h : u.val < m
    · rw [dif_pos h]; dsimp only
      have h2 : ¬ (k + u.val < k) := by omega
      rw [dif_neg h2]; apply Fin.ext; dsimp; omega
    · rw [dif_neg h]; dsimp only
      have h2 : u.val - m < k := by omega
      rw [dif_pos h2]; apply Fin.ext; dsimp; omega
  let M' : Matrix (m + k) (m + k) := fun u v => M (swapF u) (swapF v)
  have hpd' : PositiveDefinite M' := pd_submatrix hpd swapF (fun a b h => by
    have := congrArg swapInv h; rwa [hswap_lr, hswap_lr] at this)
  have hdetM' : det M' = det M := by
    -- Cast `M'` to `Matrix (k + m) (k + m)` and apply `det_permCongr`
    have hcast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (A : Matrix n1 n1),
        det (fun i j : Fin n2 => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = det A := by
      intro n1 n2 heq A; subst heq; rfl
    let σ : Fin (k + m) → Fin (k + m) := fun i => swapF ⟨i.val, by omega⟩
    let τ : Fin (k + m) → Fin (k + m) := fun i => ⟨(swapInv i).val, by omega⟩
    have hτσ : ∀ i : Fin (k + m), τ (σ i) = i := by
      intro i
      have := congrArg Fin.val (hswap_lr ⟨i.val, by omega⟩)
      exact Fin.ext this
    have hM'cast : det M' = det (fun i j : Fin (k + m) => M (σ i) (σ j)) :=
      (hcast (m + k) (k + m) (Nat.add_comm m k) M').symm
    rw [hM'cast, det_permCongr M σ τ hτσ]
  have hdiag2' : ∀ i j : Fin m, i ≠ j → M' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j hij
    simp only [M', swapF, dif_pos i.isLt, dif_pos j.isLt]
    exact hdiag2 i j hij
  obtain ⟨hpos2, hdet2⟩ := bipartite_diag_schur_bound m k M' hpd' hdiag2'
  -- Express Schur diagonal entries as `M u u * (1 - x u)`
  have hfactor_right : ∀ j : Fin m,
      M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ -
        sum (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            M ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) =
      M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩ * (1 - x ⟨k + j.val, by omega⟩) := by
    intro j
    let u : Fin (k + m) := ⟨k + j.val, by omega⟩
    have hu_pos : 0 < M u u := pd_diag_pos hpd u
    have hu_ne : M u u ≠ 0 := Q.ne_zero_of_pos hu_pos
    have hx_split : x u = sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
        Q.inv (M u u) * Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) := by
      dsimp only [x]
      rw [sum_add_split]
      have h1 : sum (fun i : Fin k =>
            if (⟨i.val, by omega⟩ : Fin (k + m)) = u then 0 else
              M u ⟨i.val, by omega⟩ * M u ⟨i.val, by omega⟩ * Q.inv (M u u) *
              Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) =
          sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
            Q.inv (M u u) * Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) := by
        apply sum_congr; intro i
        have hne : (⟨i.val, by omega⟩ : Fin (k + m)) ≠ u := by
          intro h; have := congrArg Fin.val h; simp [u] at this; omega
        rw [if_neg hne, hsymM u ⟨i.val, by omega⟩]
      have h2 : sum (fun j' : Fin m =>
            if (⟨k + j'.val, by omega⟩ : Fin (k + m)) = u then 0 else
              M u ⟨k + j'.val, by omega⟩ * M u ⟨k + j'.val, by omega⟩ * Q.inv (M u u) *
              Q.inv (M ⟨k + j'.val, by omega⟩ ⟨k + j'.val, by omega⟩)) = 0 := by
        apply sum_eq_zero_of_eq_zero; intro j'
        by_cases hje : j' = j
        · subst hje; simp [u]
        · have hne : (⟨k + j'.val, by omega⟩ : Fin (k + m)) ≠ u := by
            intro h; apply hje; apply Fin.ext; have := congrArg Fin.val h; simp [u] at this; omega
          rw [if_neg hne, hdiag2 j j' (Ne.symm hje)]; domino_ring
      rw [h1, h2]; domino_ring
    rw [hx_split]
    have hmul : M u u * sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
          Q.inv (M u u) * Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) =
        sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
          Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) := by
      rw [← sum_mul_left]
      apply sum_congr; intro i
      calc M u u * (M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u * Q.inv (M u u) *
              Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))
          = (M u u * Q.inv (M u u)) * (M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
              Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) := by domino_ring
        _ = 1 * _ := by rw [Q.mul_inv_cancel (M u u) hu_ne]
        _ = _ := by domino_ring
    calc M u u - sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
            Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))
        = M u u - M u u * sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
            Q.inv (M u u) * Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩)) := by rw [hmul]
      _ = M u u * (1 - sum (fun i : Fin k => M ⟨i.val, by omega⟩ u * M ⟨i.val, by omega⟩ u *
            Q.inv (M u u) * Q.inv (M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩))) := by domino_ring
  have hfactor_left : ∀ i : Fin k,
      M' ⟨m + i.val, by omega⟩ ⟨m + i.val, by omega⟩ -
        sum (fun j : Fin m => M' ⟨j.val, by omega⟩ ⟨m + i.val, by omega⟩ *
            M' ⟨j.val, by omega⟩ ⟨m + i.val, by omega⟩ *
            Q.inv (M' ⟨j.val, by omega⟩ ⟨j.val, by omega⟩)) =
      M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ * (1 - x ⟨i.val, by omega⟩) := by
    intro i
    let u : Fin (k + m) := ⟨i.val, by omega⟩
    have hu_pos : 0 < M u u := pd_diag_pos hpd u
    have hu_ne : M u u ≠ 0 := Q.ne_zero_of_pos hu_pos
    have hsw_i : swapF ⟨m + i.val, by omega⟩ = u := by
      simp only [swapF]
      rw [dif_neg (by omega)]
      apply Fin.ext; dsimp [u]; omega
    have hsw_j : ∀ j : Fin m, swapF ⟨j.val, by omega⟩ = ⟨k + j.val, by omega⟩ := by
      intro j; simp only [swapF, dif_pos j.isLt]
    have hx_split : x u = sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
        Q.inv (M u u) * Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by
      dsimp only [x]
      rw [sum_add_split]
      have h1 : sum (fun i' : Fin k =>
            if (⟨i'.val, by omega⟩ : Fin (k + m)) = u then 0 else
              M u ⟨i'.val, by omega⟩ * M u ⟨i'.val, by omega⟩ * Q.inv (M u u) *
              Q.inv (M ⟨i'.val, by omega⟩ ⟨i'.val, by omega⟩)) = 0 := by
        apply sum_eq_zero_of_eq_zero; intro i'
        by_cases hie : i' = i
        · subst hie; simp [u]
        · have hne : (⟨i'.val, by omega⟩ : Fin (k + m)) ≠ u := by
            intro h; apply hie; apply Fin.ext; have := congrArg Fin.val h; simp [u] at this; omega
          rw [if_neg hne, hdiag1 i i' (Ne.symm hie)]; domino_ring
      have h2 : sum (fun j : Fin m =>
            if (⟨k + j.val, by omega⟩ : Fin (k + m)) = u then 0 else
              M u ⟨k + j.val, by omega⟩ * M u ⟨k + j.val, by omega⟩ * Q.inv (M u u) *
              Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) =
          sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
            Q.inv (M u u) * Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by
        apply sum_congr; intro j
        have hne : (⟨k + j.val, by omega⟩ : Fin (k + m)) ≠ u := by
          intro h; have := congrArg Fin.val h; simp [u] at this; omega
        rw [if_neg hne, hsymM u ⟨k + j.val, by omega⟩]
      rw [h1, h2]; domino_ring
    simp only [M', hsw_i]
    have hsum_eq : sum (fun j : Fin m => M (swapF ⟨j.val, by omega⟩) u *
          M (swapF ⟨j.val, by omega⟩) u * Q.inv (M (swapF ⟨j.val, by omega⟩) (swapF ⟨j.val, by omega⟩))) =
        sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
          Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by
      apply sum_congr; intro j; rw [hsw_j j]
    rw [hsum_eq, hx_split]
    have hmul : M u u * sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
          Q.inv (M u u) * Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) =
        sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
          Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by
      rw [← sum_mul_left]
      apply sum_congr; intro j
      calc M u u * (M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u * Q.inv (M u u) *
              Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩))
          = (M u u * Q.inv (M u u)) * (M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
              Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by domino_ring
        _ = 1 * _ := by rw [Q.mul_inv_cancel (M u u) hu_ne]
        _ = _ := by domino_ring
    calc M u u - sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
            Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩))
        = M u u - M u u * sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
            Q.inv (M u u) * Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by rw [hmul]
      _ = M u u * (1 - sum (fun j : Fin m => M ⟨k + j.val, by omega⟩ u * M ⟨k + j.val, by omega⟩ u *
            Q.inv (M u u) * Q.inv (M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩))) := by domino_ring
  -- Deduce `0 < 1 - x u` for all `u`
  have h1mx_pos : ∀ u : Fin (k + m), 0 < 1 - x u := by
    intro u
    have hu_pos : 0 < M u u := pd_diag_pos hpd u
    have hmul_pos : 0 < M u u * (1 - x u) := by
      by_cases huk : u.val < k
      · have h := hpos2 ⟨u.val, huk⟩
        rw [hfactor_left ⟨u.val, huk⟩] at h
        exact h
      · have h := hpos1 ⟨u.val - k, by omega⟩
        rw [hfactor_right ⟨u.val - k, by omega⟩] at h
        have hu_eq : (⟨k + (u.val - k), by omega⟩ : Fin (k + m)) = u := Fin.ext (by dsimp; omega)
        rwa [hu_eq] at h
    have hinv_pos : 0 < Q.inv (M u u) := Q.inv_pos hu_pos
    have h := Q.mul_pos hinv_pos hmul_pos
    rwa [show Q.inv (M u u) * (M u u * (1 - x u)) = (M u u * Q.inv (M u u)) * (1 - x u) by domino_ring,
         Q.mul_inv_cancel (M u u) (Q.ne_zero_of_pos hu_pos),
         show (1 : Q) * (1 - x u) = 1 - x u by domino_ring] at h
  -- Multiply the two directional bounds!
  have hbound1 : det M ≤ diagProduct M * prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩) := by
    rw [prod_congr hfactor_right, prod_mul_distrib] at hdet1
    have hdp : diagProduct M =
        prod (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
        prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩) :=
      prod_add_split (fun u : Fin (k + m) => M u u)
    rw [hdp]
    calc det M ≤ prod (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
            (prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩) *
             prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩)) := hdet1
      _ = (prod (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
           prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) *
          prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩) := by domino_ring
  have hbound2 : det M ≤ diagProduct M * prod (fun i : Fin k => 1 - x ⟨i.val, by omega⟩) := by
    rw [hdetM', prod_congr hfactor_left, prod_mul_distrib] at hdet2
    have hM'diag : prod (fun j : Fin m => M' ⟨j.val, by omega⟩ ⟨j.val, by omega⟩) =
        prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩) := by
      apply prod_congr; intro j; simp only [M', swapF, dif_pos j.isLt]
    rw [hM'diag] at hdet2
    have hdp : diagProduct M =
        prod (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
        prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩) :=
      prod_add_split (fun u : Fin (k + m) => M u u)
    rw [hdp]
    calc det M ≤ prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩) *
            (prod (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
             prod (fun i : Fin k => 1 - x ⟨i.val, by omega⟩)) := hdet2
      _ = (prod (fun i : Fin k => M ⟨i.val, by omega⟩ ⟨i.val, by omega⟩) *
           prod (fun j : Fin m => M ⟨k + j.val, by omega⟩ ⟨k + j.val, by omega⟩)) *
          prod (fun i : Fin k => 1 - x ⟨i.val, by omega⟩) := by domino_ring
  have hdet_pos : 0 < det M := pd_det_pos hpd
  have hrhs2_nn : 0 ≤ diagProduct M * prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩) :=
    Q.le_trans hdet_pos.1 hbound1
  have hprod_mul := Q.mul_le_mul hbound1 hbound2 hdet_pos.1 hrhs2_nn
  have hprod_split : prod (fun u : Fin (k + m) => 1 - x u) =
      prod (fun i : Fin k => 1 - x ⟨i.val, by omega⟩) *
      prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩) :=
    prod_add_split (fun u => 1 - x u)
  refine ⟨h1mx_pos, ?_⟩
  rw [hprod_split]
  calc det M * det M
      ≤ (diagProduct M * prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩)) *
        (diagProduct M * prod (fun i : Fin k => 1 - x ⟨i.val, by omega⟩)) := hprod_mul
    _ = (diagProduct M * diagProduct M) *
        (prod (fun i : Fin k => 1 - x ⟨i.val, by omega⟩) *
         prod (fun j : Fin m => 1 - x ⟨k + j.val, by omega⟩)) := by domino_ring

end Matrix
end Domino32
