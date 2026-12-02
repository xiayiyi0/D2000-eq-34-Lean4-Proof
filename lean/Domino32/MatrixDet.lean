import Domino32.Matrix

namespace Domino32

/-! ## Additional ordered-field and power-of-2 AM-GM lemmas for `Q` -/

namespace Q

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem ne_of_lt {a b : Q} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact h.2 (le_refl a)

theorem lt_of_le_of_ne {a b : Q} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  ⟨hle, fun hba => hne (le_antisymm hle hba)⟩

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c :=
  ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c :=
  ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ a + d := add_le_add_left hcd a
  have h2 : d + a ≤ d + b := add_le_add_left hab d
  rw [add_comm d a, add_comm d b] at h2
  exact le_trans h1 h2

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  simpa only [show (0 : Q) + 0 = 0 by domino_ring] using h

theorem add_pos_of_pos_of_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  refine ⟨add_nonneg ha.1 hb, ?_⟩
  intro hle
  have h1 : a ≤ 0 := by
    have h2 : a + b + (-b) ≤ 0 + (-b) := by
      have := add_le_add_left hle (-b)
      rwa [add_comm (-b), add_comm (-b)] at this
    have h3 : 0 + (-b) ≤ 0 := by
      have := add_le_add_left hb (-b)
      rw [show (-b) + 0 = -b by domino_ring, show (-b) + b = 0 by domino_ring] at this
      rwa [show (0 : Q) + -b = -b by domino_ring]
    have h4 : a + b + (-b) = a := by domino_ring
    rw [h4] at h2
    exact le_trans h2 h3
  exact ha.2 h1

theorem sub_nonneg_iff {a b : Q} : 0 ≤ b - a ↔ a ≤ b := by
  change Q.nonneg ((b - a) - 0) ↔ Q.nonneg (b - a)
  rw [show (b - a) - 0 = b - a by domino_ring]

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg_iff.mp
  have hsub : 0 ≤ b - a := sub_nonneg_iff.mpr hab
  have hmul : 0 ≤ c * (b - a) := mul_nonneg hc hsub
  rwa [show c * (b - a) = c * b - c * a by domino_ring] at hmul

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem mul_le_mul {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  apply lt_of_le_of_ne (mul_le_mul_of_nonneg_left hab.1 hc.1)
  intro heq
  have h0 : c * (b - a) = 0 := by
    calc c * (b - a) = c * b - c * a := by domino_ring
    _ = c * a - c * a := by rw [heq]
    _ = 0 := by domino_ring
  have hba : b - a ≠ 0 := by
    intro h
    apply ne_of_lt hab
    calc a = b - (b - a) := by domino_ring
    _ = b - 0 := by rw [h]
    _ = b := by domino_ring
  exact mul_ne_zero (ne_zero_of_pos hc) hba h0

theorem le_of_mul_le_mul_left {a b c : Q} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := (not_le_iff_lt a b).mp hab
    have hmul : c * b < c * a := mul_lt_mul_of_pos_left hlt hc
    exact absurd h hmul.2

theorem sq_nonneg (a : Q) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := sub_nonneg_iff.mpr h
      rwa [show (0 : Q) - a = -a by domino_ring] at this
    have hmul := mul_nonneg hn hn
    rwa [show (-a) * (-a) = a * a by domino_ring] at hmul

theorem zero_lt_one : (0 : Q) < 1 := by
  have hle : (0 : Q) ≤ 1 := by
    change (0 : Int) ≤ (1 : Int) * (1 : Nat) + (-(0 : Int)) * (1 : Nat)
    omega
  exact ⟨hle, fun h10 => zero_ne_one (le_antisymm hle h10)⟩

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  rcases le_total 0 (Q.inv a) with h | h
  · apply lt_of_le_of_ne h
    intro h0
    have h1 := mul_inv_cancel a (ne_zero_of_pos ha)
    rw [← h0] at h1
    have hz : a * 0 = 0 := by domino_ring
    rw [hz] at h1
    exact zero_ne_one h1
  · exfalso
    have hmul : a * Q.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel a (ne_zero_of_pos ha), show a * 0 = 0 by domino_ring] at hmul
    exact zero_lt_one.2 hmul

theorem inv_nonneg {a : Q} (ha : 0 ≤ a) : 0 ≤ Q.inv a := by
  by_cases h0 : a = 0
  · subst h0; rw [inv_zero]; exact le_refl 0
  · exact (inv_pos (lt_of_le_of_ne ha (Ne.symm h0))).1

theorem pow_nonneg {a : Q} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => zero_lt_one.1
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : Q} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem pow_le_pow {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => le_refl 1
  | n + 1 =>
    mul_le_mul (pow_le_pow ha hab n) hab ha (pow_nonneg (le_trans ha hab) n)

theorem pow_mul_distrib (a b : Q) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by change (1 : Q) = 1 * 1; domino_ring
  | n + 1 => by
    change (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b)
    rw [pow_mul_distrib a b n]
    generalize a ^ n = x
    generalize b ^ n = y
    domino_ring

theorem pow_add_eq (a : Q) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Q.mul_one (a ^ m)).symm
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pow_add_eq a m n, Q.mul_assoc]

theorem pow_mul_eq (a : Q) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp; rfl
  | n + 1 => by
    rw [Nat.mul_succ, pow_add_eq, pow_mul_eq a m n]
    rfl

theorem natCast_add (m n : Nat) : ((m + n : Nat) : Q) = (m : Q) + (n : Q) := by
  change Q.ofInt (m + n : Nat) = Q.ofInt m + Q.ofInt n
  unfold Q.ofInt
  rw [mk_add_mk]
  apply Quotient.sound
  change ((m + n : Nat) : Int) * (1 * 1 : Nat) =
    ((m : Int) * (1 : Nat) + (n : Int) * (1 : Nat)) * (1 : Nat)
  omega

theorem natCast_mul (m n : Nat) : ((m * n : Nat) : Q) = (m : Q) * (n : Q) := by
  change Q.ofInt (m * n : Nat) = Q.ofInt m * Q.ofInt n
  unfold Q.ofInt
  rw [mk_mul_mk]
  apply Quotient.sound
  change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * ((1 : Nat) : Int)
  simp only [Int.natCast_mul]
  change ((m : Int) * (n : Int)) * (1 * 1) = ((m : Int) * (n : Int)) * 1
  domino_ring

theorem natCast_pow (m n : Nat) : ((m ^ n : Nat) : Q) = (m : Q) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, natCast_mul, ih]
    rfl

theorem natCast_nonneg (n : Nat) : (0 : Q) ≤ (n : Q) := by
  change Q.nonneg (Q.ofInt n - 0)
  rw [show Q.ofInt n - 0 = Q.ofInt n by domino_ring]
  change (0 : Int) ≤ (n : Int)
  omega

theorem natCast_le_iff (m n : Nat) : ((m : Q) ≤ (n : Q)) ↔ m ≤ n := by
  change Q.nonneg (Q.ofInt n - Q.ofInt m) ↔ m ≤ n
  change (0 : Int) ≤ (n : Int) * (1 : Nat) + (-(m : Int)) * (1 : Nat) ↔ m ≤ n
  omega

theorem natCast_lt_iff (m n : Nat) : ((m : Q) < (n : Q)) ↔ m < n := by
  rw [lt_iff_le_not_le, natCast_le_iff, natCast_le_iff]
  omega

theorem natCast_pos {n : Nat} (h : 0 < n) : (0 : Q) < (n : Q) :=
  (natCast_lt_iff 0 n).mpr h

/-- Elementary 2-variable AM-GM over `Q`: `4ab ≤ (a+b)^2`. -/
theorem amgm_two (a b : Q) : 4 * a * b ≤ (a + b) ^ 2 := by
  apply sub_nonneg_iff.mp
  have hsq : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  rwa [show (a - b) * (a - b) = (a + b) ^ 2 - 4 * a * b by domino_ring] at hsq

end Q

namespace Matrix

/-! ## Additional `sum` and `prod` helpers -/

theorem sum_mul_right {n : Nat} (f : Fin n → Q) (a : Q) :
    sum (fun i => f i * a) = sum f * a := by
  have h : sum (fun i => f i * a) = sum (fun i => a * f i) :=
    sum_congr (fun i => by domino_ring)
  rw [h, sum_mul_left]
  domino_ring

theorem sum_sub_distrib {n : Nat} (f g : Fin n → Q) :
    sum (fun i => f i - g i) = sum f - sum g := by
  have h : sum (fun i => f i - g i) = sum (fun i => f i + (-g i)) := rfl
  rw [h, sum_add_distrib, sum_neg]
  rfl

theorem sum_swap {m n : Nat} (f : Fin m → Fin n → Q) :
    sum (fun i => sum (fun j => f i j)) = sum (fun j => sum (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : Q) = sum (fun _ : Fin n => (0 : Q))
    rw [sum_zero]
  | succ m ih =>
    rw [sum_succ, ih]
    have hr : sum (fun j : Fin n => sum (fun i : Fin (m + 1) => f i j)) =
        sum (fun j : Fin n => f 0 j + sum (fun i : Fin m => f i.succ j)) :=
      sum_congr (fun j => sum_succ (fun i => f i j))
    rw [hr, sum_add_distrib]

theorem sum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → Q) :
    sum (fun i : Fin n => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [sum_succ]
    refine Fin.cases ?_ ?_ k
    · simp only [↓reduceIte]
      have hz : sum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) = 0 := by
        apply sum_eq_zero_of_eq_zero
        intro i; simp [Fin.succ_ne_zero i]
      rw [hz]; domino_ring
    · intro k'
      have h0 : (0 : Fin (n + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      simp only [h0, ↓reduceIte]
      have htail : sum (fun i : Fin n => if i.succ = k'.succ then f i.succ else 0) =
          sum (fun i : Fin n => if i = k' then f i.succ else 0) := by
        apply sum_congr; intro i
        by_cases h : i = k'
        · subst h; simp
        · have h' : i.succ ≠ k'.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, h']
      rw [htail, ih k' (fun i => f i.succ)]
      domino_ring

theorem sum_ite_eq' {n : Nat} (k : Fin n) (f : Fin n → Q) :
    sum (fun i : Fin n => if k = i then f i else 0) = f k := by
  have h : (fun i : Fin n => if k = i then f i else 0) = (fun i : Fin n => if i = k then f i else 0) := by
    funext i
    by_cases he : i = k
    · subst he; simp
    · simp [he, Ne.symm he]
  rw [h, sum_ite_eq]

theorem sum_add_split {m n : Nat} (f : Fin (m + n) → Q) :
    sum f = sum (fun i : Fin m => f ⟨i.val, by omega⟩) +
            sum (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  induction m with
  | zero =>
    have h0 : sum (fun i : Fin 0 => f ⟨i.val, by omega⟩) = 0 := rfl
    rw [h0]
    have h1 : sum (fun j : Fin n => f ⟨0 + j.val, by omega⟩) = sum f := by
      unfold sum
      have hfr : (List.finRange n).map (fun j : Fin n => (⟨0 + j.val, by omega⟩ : Fin (0 + n))) =
          List.finRange (0 + n) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          apply Fin.ext
          simp
      rw [← hfr, List.foldr_map]
    rw [h1]; domino_ring
  | succ m ih =>
    have hL : sum f = f ⟨0, by omega⟩ + sum (fun i : Fin (m + n) => f ⟨i.val + 1, by omega⟩) := by
      let g : Fin ((m + n) + 1) → Q := fun i => f ⟨i.val, by omega⟩
      have hfg : sum f = sum g := by
        unfold sum
        have hfr : (List.finRange ((m + n) + 1)).map (fun i : Fin ((m + n) + 1) =>
            (⟨i.val, by omega⟩ : Fin (m + 1 + n))) = List.finRange (m + 1 + n) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2; apply Fin.ext; simp
        rw [← hfr, List.foldr_map]
      rw [hfg, sum_succ g]
      rfl
    rw [hL]
    have hih := ih (fun i : Fin (m + n) => f ⟨i.val + 1, by omega⟩)
    rw [hih]
    rw [sum_succ (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩)]
    have h0 : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (m + 1 + n)) = ⟨0, by omega⟩ := rfl
    have h1 : sum (fun i : Fin m => f ⟨(i.succ).val, by omega⟩) =
        sum (fun i : Fin m => f ⟨i.val + 1, by omega⟩) :=
      sum_congr (fun i => rfl)
    have h2 : sum (fun j : Fin n => f ⟨m + j.val + 1, by omega⟩) =
        sum (fun j : Fin n => f ⟨m + 1 + j.val, by omega⟩) :=
      sum_congr (fun j => by congr 1; apply Fin.ext; dsimp; omega)
    rw [h0, h1, h2]
    exact (Q.add_assoc _ _ _).symm

theorem prod_add_split {m n : Nat} (f : Fin (m + n) → Q) :
    prod f = prod (fun i : Fin m => f ⟨i.val, by omega⟩) *
             prod (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  induction m with
  | zero =>
    have h0 : prod (fun i : Fin 0 => f ⟨i.val, by omega⟩) = 1 := rfl
    rw [h0]
    have h1 : prod (fun j : Fin n => f ⟨0 + j.val, by omega⟩) = prod f := by
      unfold prod
      have hfr : (List.finRange n).map (fun j : Fin n => (⟨0 + j.val, by omega⟩ : Fin (0 + n))) =
          List.finRange (0 + n) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; apply Fin.ext; simp
      rw [← hfr, List.foldr_map]
    rw [h1]; domino_ring
  | succ m ih =>
    have hL : prod f = f ⟨0, by omega⟩ * prod (fun i : Fin (m + n) => f ⟨i.val + 1, by omega⟩) := by
      let g : Fin ((m + n) + 1) → Q := fun i => f ⟨i.val, by omega⟩
      have hfg : prod f = prod g := by
        unfold prod
        have hfr : (List.finRange ((m + n) + 1)).map (fun i : Fin ((m + n) + 1) =>
            (⟨i.val, by omega⟩ : Fin (m + 1 + n))) = List.finRange (m + 1 + n) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2; apply Fin.ext; simp
        rw [← hfr, List.foldr_map]
      rw [hfg, prod_succ g]
      rfl
    rw [hL, ih (fun i : Fin (m + n) => f ⟨i.val + 1, by omega⟩)]
    rw [prod_succ (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩)]
    have h0 : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (m + 1 + n)) = ⟨0, by omega⟩ := rfl
    have h1 : prod (fun i : Fin m => f ⟨(i.succ).val, by omega⟩) =
        prod (fun i : Fin m => f ⟨i.val + 1, by omega⟩) :=
      prod_congr (fun i => rfl)
    have h2 : prod (fun j : Fin n => f ⟨m + j.val + 1, by omega⟩) =
        prod (fun j : Fin n => f ⟨m + 1 + j.val, by omega⟩) :=
      prod_congr (fun j => by congr 1; apply Fin.ext; dsimp; omega)
    rw [h0, h1, h2]
    exact (Q.mul_assoc _ _ _).symm

theorem prod_mul_distrib {n : Nat} (f g : Fin n → Q) :
    prod (fun i => f i * g i) = prod f * prod g := by
  induction n with
  | zero => change (1 : Q) = 1 * 1; domino_ring
  | succ n ih =>
    rw [prod_succ, prod_succ, prod_succ, ih]
    domino_ring

theorem prod_nonneg {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) : 0 ≤ prod f := by
  induction n with
  | zero => exact Q.zero_lt_one.1
  | succ n ih =>
    rw [prod_succ]
    exact Q.mul_nonneg (hf 0) (ih (fun i => hf i.succ))

theorem prod_pos {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 < f i) : 0 < prod f := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ n ih =>
    rw [prod_succ]
    exact Q.mul_pos (hf 0) (ih (fun i => hf i.succ))

theorem prod_le_prod {n : Nat} {f g : Fin n → Q} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    prod f ≤ prod g := by
  induction n with
  | zero => exact Q.le_refl 1
  | succ n ih =>
    rw [prod_succ, prod_succ]
    have hg0 : 0 ≤ g 0 := Q.le_trans (hf 0) (hfg 0)
    have hpf : 0 ≤ prod (fun i : Fin n => f i.succ) := prod_nonneg (fun i => hf i.succ)
    exact Q.mul_le_mul (hfg 0) (ih (fun i => hf i.succ) (fun i => hfg i.succ)) hpf hg0

theorem sum_le_sum {n : Nat} {f g : Fin n → Q} (hfg : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih =>
    rw [sum_succ, sum_succ]
    exact Q.add_le_add (hfg 0) (ih (fun i => hfg i.succ))

/-- Pure-`Q` AM-GM inequality for `2^k` nonnegative rational numbers via binary halving:
    `(2^k)^(2^k) * ∏ f ≤ (∑ f)^(2^k)`. -/
theorem amgm_pow2 : ∀ (k : Nat) (f : Fin (2 ^ k) → Q), (∀ i, 0 ≤ f i) →
    ((2 ^ k : Nat) : Q) ^ (2 ^ k) * prod f ≤ (sum f) ^ (2 ^ k)
  | 0, f, _ => by
    have h1 : prod f = f ⟨0, by omega⟩ := by
      rw [prod_succ]
      change f ⟨0, by omega⟩ * 1 = f ⟨0, by omega⟩
      domino_ring
    have h2 : sum f = f ⟨0, by omega⟩ := by
      rw [sum_succ]
      change f ⟨0, by omega⟩ + 0 = f ⟨0, by omega⟩
      domino_ring
    rw [h1, h2]
    change (1 : Q) ^ 1 * f ⟨0, by omega⟩ ≤ (f ⟨0, by omega⟩) ^ 1
    rw [show (1 : Q) ^ 1 * f ⟨0, by omega⟩ = f ⟨0, by omega⟩ by domino_ring,
        show (f ⟨0, by omega⟩) ^ 1 = f ⟨0, by omega⟩ by domino_ring]
    exact Q.le_refl _
  | k + 1, f, hf => by
    let m := 2 ^ k
    have hm2 : 2 ^ (k + 1) = m + m := by
      change 2 ^ (k + 1) = 2 ^ k + 2 ^ k
      rw [Nat.pow_succ]; omega
    let f' : Fin (m + m) → Q := fun i => f ⟨i.val, by omega⟩
    let L : Fin m → Q := fun i => f' ⟨i.val, by omega⟩
    let R : Fin m → Q := fun i => f' ⟨m + i.val, by omega⟩
    have hprod_eq : prod f = prod f' := by
      unfold prod
      have hfr : (List.finRange (m + m)).map (fun i : Fin (m + m) => (⟨i.val, by omega⟩ : Fin (2 ^ (k + 1)))) =
          List.finRange (2 ^ (k + 1)) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2; apply Fin.ext; simp
      rw [← hfr, List.foldr_map]
    have hsum_eq : sum f = sum f' := by
      unfold sum
      have hfr : (List.finRange (m + m)).map (fun i : Fin (m + m) => (⟨i.val, by omega⟩ : Fin (2 ^ (k + 1)))) =
          List.finRange (2 ^ (k + 1)) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2; apply Fin.ext; simp
      rw [← hfr, List.foldr_map]
    have hL : ((m : Q) ^ m) * prod L ≤ (sum L) ^ m :=
      amgm_pow2 k L (fun i => hf ⟨i.val, by omega⟩)
    have hR : ((m : Q) ^ m) * prod R ≤ (sum R) ^ m :=
      amgm_pow2 k R (fun i => hf ⟨m + i.val, by omega⟩)
    have hsL : 0 ≤ sum L := sum_nonneg (fun i => hf ⟨i.val, by omega⟩)
    have hsR : 0 ≤ sum R := sum_nonneg (fun i => hf ⟨m + i.val, by omega⟩)
    have hpL : 0 ≤ prod L := prod_nonneg (fun i => hf ⟨i.val, by omega⟩)
    have hpR : 0 ≤ prod R := prod_nonneg (fun i => hf ⟨m + i.val, by omega⟩)
    have hm_nn : 0 ≤ (m : Q) ^ m := Q.pow_nonneg (Q.natCast_nonneg m) m
    have hmul1 : (((m : Q) ^ m) * prod L) * (((m : Q) ^ m) * prod R) ≤
        (sum L) ^ m * (sum R) ^ m :=
      Q.mul_le_mul hL hR (Q.mul_nonneg hm_nn hpR) (Q.pow_nonneg hsL m)
    have h4 : (4 : Q) * sum L * sum R ≤ (sum L + sum R) ^ 2 := Q.amgm_two (sum L) (sum R)
    have h4_nn : 0 ≤ (4 : Q) * sum L * sum R := by
      have h4p : (0 : Q) ≤ 4 := Q.natCast_nonneg 4
      exact Q.mul_nonneg (Q.mul_nonneg h4p hsL) hsR
    have h4_pow : ((4 : Q) * sum L * sum R) ^ m ≤ ((sum L + sum R) ^ 2) ^ m :=
      Q.pow_le_pow h4_nn h4 m
    have h4_lhs : ((4 : Q) * sum L * sum R) ^ m = (4 : Q) ^ m * ((sum L) ^ m * (sum R) ^ m) := by
      rw [show (4 : Q) * sum L * sum R = (4 : Q) * (sum L * sum R) by domino_ring]
      rw [Q.pow_mul_distrib, Q.pow_mul_distrib]
    have h4_rhs : ((sum L + sum R) ^ 2) ^ m = (sum L + sum R) ^ (2 ^ (k + 1)) := by
      rw [← Q.pow_mul_eq]
      congr 1
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
    have hstep1 : (4 : Q) ^ m * ((((m : Q) ^ m) * prod L) * (((m : Q) ^ m) * prod R)) ≤
        (4 : Q) ^ m * ((sum L) ^ m * (sum R) ^ m) :=
      Q.mul_le_mul_of_nonneg_left hmul1 (Q.pow_nonneg (Q.natCast_nonneg 4) m)
    rw [h4_lhs, h4_rhs] at h4_pow
    have hcomb : (4 : Q) ^ m * ((((m : Q) ^ m) * prod L) * (((m : Q) ^ m) * prod R)) ≤
        (sum L + sum R) ^ (2 ^ (k + 1)) :=
      Q.le_trans hstep1 h4_pow
    have hcoeff : ((2 ^ (k + 1) : Nat) : Q) ^ (2 ^ (k + 1)) =
        (4 : Q) ^ m * ((m : Q) ^ m * (m : Q) ^ m) := by
      rw [show (2 ^ (k + 1) : Nat) = 2 * m by change 2 ^ (k + 1) = 2 * 2 ^ k; rw [Nat.pow_succ, Nat.mul_comm]]
      rw [Q.natCast_mul, Q.pow_mul_eq]
      have hsq : (((2 : Nat) : Q) * (m : Q)) ^ 2 = (4 : Q) * ((m : Q) * (m : Q)) := by
        change (((2 : Q) * (m : Q)) ^ 2) = (4 : Q) * ((m : Q) * (m : Q))
        domino_ring
      rw [hsq, Q.pow_mul_distrib, Q.pow_mul_distrib]
    rw [hprod_eq, hsum_eq, prod_add_split f', sum_add_split f', hcoeff]
    have hlhs : ((4 : Q) ^ m * ((m : Q) ^ m * (m : Q) ^ m)) * (prod L * prod R) =
        (4 : Q) ^ m * ((((m : Q) ^ m) * prod L) * (((m : Q) ^ m) * prod R)) := by
      generalize (4 : Q) ^ m = a
      generalize (m : Q) ^ m = b
      domino_ring
    rw [hlhs]
    exact hcomb

/-! ## Column-0 zero lemmas, upper-triangular determinant, and 1-step Schur complement -/

/-- If column 0 is all zeros, then `det A = 0`. -/
theorem det_col0_zero : ∀ {n : Nat} (A : Matrix (n + 1) (n + 1)),
    (∀ i : Fin (n + 1), A i 0 = 0) → det A = 0
  | 0, A, h0 => by
    rw [det_one]
    exact h0 0
  | n + 1, A, h0 => by
    rw [det, sum_succ]
    have hfirst : alternatingSign (0 : Fin (n + 2)).val * A 0 0 * det (minor A 0 0) = 0 := by
      rw [h0 0]; domino_ring
    have hrest : sum (fun j : Fin (n + 1) =>
        alternatingSign j.succ.val * A 0 j.succ * det (minor A 0 j.succ)) = 0 := by
      apply sum_eq_zero_of_eq_zero
      intro j
      have hmin0 : det (minor A 0 j.succ) = 0 := by
        apply det_col0_zero (minor A 0 j.succ)
        intro i
        simp only [minor, skipFin_zero, skipFin_succ_zero]
        exact h0 i.succ
      rw [hmin0]; domino_ring
    rw [hfirst, hrest]; domino_ring

/-- If all entries in column 0 below row 0 are zero, `det A = A 0 0 * det (minor A 0 0)`. -/
theorem det_col0_zero_below {n : Nat} (A : Matrix (n + 1) (n + 1))
    (hbelow : ∀ i : Fin n, A i.succ 0 = 0) :
    det A = A 0 0 * det (minor A 0 0) := by
  cases n with
  | zero =>
    rw [det_one, det_zero]; exact (Q.mul_one (A 0 0)).symm
  | succ n' =>
    rw [det, sum_succ]
    have hrest : sum (fun j : Fin (n' + 1) =>
        alternatingSign j.succ.val * A 0 j.succ * det (minor A 0 j.succ)) = 0 := by
      apply sum_eq_zero_of_eq_zero
      intro j
      have hmin0 : det (minor A 0 j.succ) = 0 := by
        apply det_col0_zero (minor A 0 j.succ)
        intro i
        simp only [minor, skipFin_zero, skipFin_succ_zero]
        exact hbelow i
      rw [hmin0]; domino_ring
    rw [hrest]
    change (1 : Q) * A 0 0 * det (minor A 0 0) + 0 = A 0 0 * det (minor A 0 0)
    domino_ring

/-- Upper-triangular matrices have determinant equal to their diagonal product. -/
theorem det_upperTriangular : ∀ {n : Nat} (A : Matrix n n),
    (∀ i j : Fin n, j.val < i.val → A i j = 0) → det A = diagProduct A
  | 0, _, _ => rfl
  | n + 1, A, htri => by
    have hbelow : ∀ i : Fin n, A i.succ 0 = 0 := fun i =>
      htri i.succ 0 (by simp [Fin.succ])
    rw [det_col0_zero_below A hbelow]
    have hmin_tri : ∀ i j : Fin n, j.val < i.val → minor A 0 0 i j = 0 := by
      intro i j hij
      simp only [minor, skipFin_zero]
      exact htri i.succ j.succ (by simp [Fin.succ]; omega)
    rw [det_upperTriangular (minor A 0 0) hmin_tri]
    unfold diagProduct
    rw [prod_succ]
    congr 1

/-- True 1-step Schur complement of `A` with respect to pivot `A 0 0`. -/
noncomputable def trueSchur {n : Nat} (A : Matrix (n + 1) (n + 1)) : Matrix n n :=
  fun i j => A i.succ j.succ - A i.succ 0 * Q.inv (A 0 0) * A 0 j.succ

/-- Eliminating column 0 in rows `1..k` via `addRowMul` preserves `det`. -/
private theorem det_elimCol0_prefix {n : Nat} (A : Matrix (n + 1) (n + 1)) (hpiv : A 0 0 ≠ 0) :
    ∀ k : Nat, k ≤ n →
      det (fun i j =>
        if 0 < i.val ∧ i.val ≤ k then
          A i j - A i 0 * Q.inv (A 0 0) * A 0 j
        else A i j) = det A
  | 0, _ => by
    apply det_congr; intro i j
    have h : ¬ (0 < i.val ∧ i.val ≤ 0) := by omega
    rw [if_neg h]
  | k + 1, hk => by
    let r : Fin (n + 1) := ⟨k + 1, by omega⟩
    let prev : Matrix (n + 1) (n + 1) := fun i j =>
      if 0 < i.val ∧ i.val ≤ k then
        A i j - A i 0 * Q.inv (A 0 0) * A 0 j
      else A i j
    have hr0 : r ≠ 0 := by intro h; have := congrArg Fin.val h; simp [r] at this
    have hstep : (fun i j =>
        if 0 < i.val ∧ i.val ≤ k + 1 then
          A i j - A i 0 * Q.inv (A 0 0) * A 0 j
        else A i j) = addRowMul prev r 0 (-(A r 0 * Q.inv (A 0 0))) := by
      funext i j
      simp only [addRowMul, updateRow, prev]
      by_cases hir : i = r
      · rcases hir with rfl
        have h1 : 0 < r.val ∧ r.val ≤ k + 1 := by simp [r]
        have h2 : ¬ (0 < r.val ∧ r.val ≤ k) := by simp [r]
        have h0 : ¬ (0 < (0 : Fin (n + 1)).val ∧ (0 : Fin (n + 1)).val ≤ k) := by simp
        rw [if_pos h1, if_pos rfl, if_neg h2, if_neg h0]
        domino_ring
      · have hne : i.val ≠ k + 1 := fun hv => hir (Fin.ext (by simpa [r] using hv))
        have hiff : (0 < i.val ∧ i.val ≤ k + 1) ↔ (0 < i.val ∧ i.val ≤ k) := by omega
        by_cases h : 0 < i.val ∧ i.val ≤ k
        · rw [if_pos (hiff.mpr h), if_neg hir, if_pos h]
        · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg hir, if_neg h]
    rw [hstep, det_addRowMul prev r 0 hr0]
    exact det_elimCol0_prefix A hpiv k (by omega)

/-- Exact 1-step Schur complement determinant identity: when `A 0 0 ≠ 0`,
    `det A = A 0 0 * det (trueSchur A)`. -/
theorem det_trueSchur {n : Nat} (A : Matrix (n + 1) (n + 1)) (hpiv : A 0 0 ≠ 0) :
    det A = A 0 0 * det (trueSchur A) := by
  let B : Matrix (n + 1) (n + 1) := fun i j =>
    if 0 < i.val ∧ i.val ≤ n then
      A i j - A i 0 * Q.inv (A 0 0) * A 0 j
    else A i j
  have hdetB : det B = det A := det_elimCol0_prefix A hpiv n (Nat.le_refl n)
  have hbelow : ∀ i : Fin n, B i.succ 0 = 0 := by
    intro i
    have h1 : 0 < i.succ.val ∧ i.succ.val ≤ n := by simp [Fin.succ]; omega
    simp only [B]
    rw [if_pos h1]
    calc A i.succ 0 - A i.succ 0 * Q.inv (A 0 0) * A 0 0
        = A i.succ 0 - A i.succ 0 * (A 0 0 * Q.inv (A 0 0)) := by domino_ring
      _ = A i.succ 0 - A i.succ 0 * 1 := by rw [Q.mul_inv_cancel (A 0 0) hpiv]
      _ = 0 := by domino_ring
  have hB00 : B 0 0 = A 0 0 := by simp [B]
  have hminB : minor B 0 0 = trueSchur A := by
    funext i j
    simp only [minor, skipFin_zero, B, trueSchur]
    have h1 : 0 < i.succ.val ∧ i.succ.val ≤ n := by simp [Fin.succ]; omega
    rw [if_pos h1]
  rw [← hdetB, det_col0_zero_below B hbelow, hB00, hminB]

/-! ## Elementary row operations commute with right multiplication -/

theorem dot_add_left {n : Nat} (u v w : Vector n) :
    dot (fun i => u i + v i) w = dot u w + dot v w := by
  change sum (fun i => (u i + v i) * w i) = sum (fun i => u i * w i) + sum (fun i => v i * w i)
  rw [← sum_add_distrib]
  apply sum_congr; intro i; domino_ring

theorem dot_smul_left {n : Nat} (c : Q) (u w : Vector n) :
    dot (fun i => c * u i) w = c * dot u w := by
  change sum (fun i => (c * u i) * w i) = c * sum (fun i => u i * w i)
  rw [← sum_mul_left]
  apply sum_congr; intro i; domino_ring

theorem dot_add_right {n : Nat} (u v w : Vector n) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_smul_right {n : Nat} (c : Q) (u w : Vector n) :
    dot u (fun i => c * w i) = c * dot u w := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem mul_swapRows {m n p : Nat} (A : Matrix m n) (B : Matrix n p) (r s : Fin m) :
    mul (swapRows A r s) B = swapRows (mul A B) r s := by
  funext i k
  simp only [mul, swapRows]
  by_cases hir : i = r
  · subst hir; simp
  · by_cases his : i = s
    · subst his; simp [hir]
    · simp [hir, his]

theorem mul_addRowMul {m n p : Nat} (A : Matrix m n) (B : Matrix n p) (r s : Fin m) (c : Q) :
    mul (addRowMul A r s c) B = addRowMul (mul A B) r s c := by
  funext i k
  simp only [mul, addRowMul, updateRow]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte]
    rw [dot_add_left, dot_smul_left]
  · simp [hir]

theorem mul_assoc {m n p q : Nat} (A : Matrix m n) (B : Matrix n p) (C : Matrix p q) :
    mul (mul A B) C = mul A (mul B C) := by
  funext i l
  change sum (fun k => sum (fun j => A i j * B j k) * C k l) =
         sum (fun j => A i j * sum (fun k => B j k * C k l))
  have h1 : sum (fun k => sum (fun j => A i j * B j k) * C k l) =
      sum (fun k => sum (fun j => A i j * B j k * C k l)) := by
    apply sum_congr; intro k
    rw [← sum_mul_right]
  have h2 : sum (fun j => A i j * sum (fun k => B j k * C k l)) =
      sum (fun j => sum (fun k => A i j * B j k * C k l)) := by
    apply sum_congr; intro j
    rw [← sum_mul_left]
    apply sum_congr; intro k; domino_ring
  rw [h1, h2, sum_swap]

theorem mul_one_left {m n : Nat} (A : Matrix m n) : mul (Matrix.one m) A = A := by
  funext i k
  change sum (fun j : Fin m => (if i = j then (1 : Q) else 0) * A j k) = A i k
  have h : (fun j : Fin m => (if i = j then (1 : Q) else 0) * A j k) =
      (fun j : Fin m => if i = j then A j k else 0) := by
    funext j; by_cases hij : i = j <;> simp [hij] <;> domino_ring
  rw [h, sum_ite_eq']

theorem mul_one_right {m n : Nat} (A : Matrix m n) : mul A (Matrix.one n) = A := by
  funext i k
  change sum (fun j : Fin n => A i j * (if j = k then (1 : Q) else 0)) = A i k
  have h : (fun j : Fin n => A i j * (if j = k then (1 : Q) else 0)) =
      (fun j : Fin n => if j = k then A i j else 0) := by
    funext j; by_cases hjk : j = k <;> simp [hjk] <;> domino_ring
  rw [h, sum_ite_eq]

/-! ## `det_mul` via Gaussian reduction to upper-triangular form -/

/-- Adding a linear combination of rows `j > r` to row `r` preserves `det`. -/
private theorem det_addRow_above_prefix {n : Nat} (A : Matrix n n) (r : Fin n) (coeff : Fin n → Q) :
    ∀ k : Nat, k ≤ n →
      det (updateRow A r (fun c => A r c + sum (fun j : Fin n =>
          if r.val < j.val ∧ j.val < k then coeff j * A j c else 0))) = det A
  | 0, _ => by
    have h0 : ∀ c, sum (fun j : Fin n => if r.val < j.val ∧ j.val < 0 then coeff j * A j c else 0) = 0 := by
      intro c; apply sum_eq_zero_of_eq_zero; intro j; simp
    have hm : updateRow A r (fun c => A r c + sum (fun j : Fin n =>
        if r.val < j.val ∧ j.val < 0 then coeff j * A j c else 0)) = A := by
      funext i c; simp only [updateRow, h0]; by_cases h : i = r
      · rcases h with rfl; rw [if_pos rfl]; domino_ring
      · rw [if_neg h]
    rw [hm]
  | k + 1, hk => by
    by_cases hrk : r.val < k
    · let s : Fin n := ⟨k, by omega⟩
      have hrs : r ≠ s := by intro h; have := congrArg Fin.val h; simp [s] at this; omega
      let M := updateRow A r (fun c => A r c + sum (fun j : Fin n =>
          if r.val < j.val ∧ j.val < k then coeff j * A j c else 0))
      have hstep : updateRow A r (fun c => A r c + sum (fun j : Fin n =>
            if r.val < j.val ∧ j.val < k + 1 then coeff j * A j c else 0)) =
          addRowMul M r s (coeff s) := by
        funext i c
        simp only [addRowMul, updateRow, M]
        by_cases hir : i = r
        · rw [hir, if_pos rfl, if_pos rfl, if_neg hrs.symm]
          have hsplit : sum (fun j : Fin n =>
              if r.val < j.val ∧ j.val < k + 1 then coeff j * A j c else 0) =
              sum (fun j : Fin n =>
                (if r.val < j.val ∧ j.val < k then coeff j * A j c else 0) +
                (if j = s then coeff j * A j c else 0)) := by
            apply sum_congr; intro j
            by_cases hjs : j = s
            · rw [hjs]
              have h1 : r.val < s.val ∧ s.val < k + 1 := by simp [s]; omega
              have h2 : ¬ (r.val < s.val ∧ s.val < k) := by simp [s]
              rw [if_pos h1, if_neg h2, if_pos rfl]; domino_ring
            · have hne : j.val ≠ k := fun hv => hjs (Fin.ext (by simpa [s] using hv))
              have hiff : (r.val < j.val ∧ j.val < k + 1) ↔ (r.val < j.val ∧ j.val < k) := by omega
              by_cases hj : r.val < j.val ∧ j.val < k
              · rw [if_pos (hiff.mpr hj), if_pos hj, if_neg hjs]; domino_ring
              · rw [if_neg (fun hc => hj (hiff.mp hc)), if_neg hj, if_neg hjs]; domino_ring
          rw [hsplit, sum_add_distrib, sum_ite_eq s (fun j => coeff j * A j c)]
          simp only [↓reduceIte]
          domino_ring
        · rw [if_neg hir, if_neg hir, if_neg hir]
      rw [hstep, det_addRowMul M r s hrs]
      exact det_addRow_above_prefix A r coeff k (by omega)
    · have heq : updateRow A r (fun c => A r c + sum (fun j : Fin n =>
            if r.val < j.val ∧ j.val < k + 1 then coeff j * A j c else 0)) =
          updateRow A r (fun c => A r c + sum (fun j : Fin n =>
            if r.val < j.val ∧ j.val < k then coeff j * A j c else 0)) := by
        funext i c; simp only [updateRow]
        by_cases hir : i = r
        · rw [hir, if_pos rfl, if_pos rfl]; congr 1
          apply sum_congr; intro j
          have hiff : (r.val < j.val ∧ j.val < k + 1) ↔ (r.val < j.val ∧ j.val < k) := by omega
          by_cases hj : r.val < j.val ∧ j.val < k
          · rw [if_pos (hiff.mpr hj), if_pos hj]
          · rw [if_neg (fun hc => hj (hiff.mp hc)), if_neg hj]
        · rw [if_neg hir, if_neg hir]
      rw [heq]
      exact det_addRow_above_prefix A r coeff k (by omega)

/-- For upper-triangular `U`, `det (mul U B) = det U * det B` by row-by-row transition
    from `B` to `mul U B` (no case split on zero diagonal entries!). -/
theorem det_mul_upperTriangular {n : Nat} (U B : Matrix n n)
    (htri : ∀ i j : Fin n, j.val < i.val → U i j = 0) :
    det (mul U B) = det U * det B := by
  have hpref : ∀ k : Nat, k ≤ n →
      det (fun i c => if i.val < k then mul U B i c else B i c) =
      prod (fun i : Fin n => if i.val < k then U i i else 1) * det B := by
    intro k
    induction k with
    | zero =>
      intro _
      have hm : (fun i c => if i.val < 0 then mul U B i c else B i c) = B := by
        funext i c; simp
      have hp : prod (fun i : Fin n => if i.val < 0 then U i i else (1 : Q)) = 1 := by
        rw [prod_congr (fun i => by show (if i.val < 0 then U i i else (1 : Q)) = 1; simp), prod_one]
      rw [hm, hp]; domino_ring
    | succ k ih =>
      intro hk
      let r : Fin n := ⟨k, by omega⟩
      let Mk : Matrix n n := fun i c => if i.val < k then mul U B i c else B i c
      let N : Matrix n n := updateRow Mk r (fun c => U r r * B r c)
      have hdetN : det N = U r r * det Mk := by
        have hMk : updateRow Mk r (B r) = Mk := by
          funext i c; simp only [updateRow, Mk]
          by_cases hir : i = r
          · rcases hir with rfl; rw [if_pos rfl, if_neg (by simp [r])]
          · rw [if_neg hir]
        have h := det_updateRow_smul Mk r (U r r) (B r)
        rw [hMk] at h
        exact h
      have hnext : (fun i c => if i.val < k + 1 then mul U B i c else B i c) =
          updateRow N r (fun c => N r c + sum (fun j : Fin n =>
            if r.val < j.val ∧ j.val < n then U r j * N j c else 0)) := by
        funext i c
        simp only [updateRow]
        by_cases hir : i = r
        · rcases hir with rfl
          have hr1 : r.val < k + 1 := by simp [r]
          rw [if_pos hr1, if_pos rfl]
          have hNr : N r c = U r r * B r c := by simp [N, updateRow]
          rw [hNr]
          have hmul_def : mul U B r c = sum (fun j : Fin n => U r j * B j c) := rfl
          rw [hmul_def]
          have hsum : sum (fun j : Fin n => U r j * B j c) =
              sum (fun j : Fin n =>
                (if j = r then U r j * B j c else 0) +
                (if r.val < j.val ∧ j.val < n then U r j * N j c else 0)) := by
            apply sum_congr; intro j
            by_cases hjr : j = r
            · rcases hjr with rfl
              have hnot : ¬ (r.val < r.val ∧ r.val < n) := by omega
              rw [if_pos rfl, if_neg hnot]; domino_ring
            · by_cases hlt : j.val < r.val
              · have hnot : ¬ (r.val < j.val ∧ j.val < n) := by omega
                rw [htri r j hlt, if_neg hjr, if_neg hnot]; domino_ring
              · have hgt : r.val < j.val ∧ j.val < n := ⟨by
                  have : j.val ≠ r.val := fun hv => hjr (Fin.ext hv); omega, j.isLt⟩
                have hnotk : ¬ (j.val < k) := by simp [r] at hgt; omega
                have hNj : N j c = B j c := by
                  simp only [N, updateRow, Mk]
                  rw [if_neg hjr, if_neg hnotk]
                rw [if_neg hjr, if_pos hgt, hNj]; domino_ring
          rw [hsum, sum_add_distrib, sum_ite_eq r (fun j => U r j * B j c)]
        · have hne : i.val ≠ k := fun hv => hir (Fin.ext (by simpa [r] using hv))
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp only [N, updateRow, Mk]
          rw [if_neg hir, if_neg hir]
          by_cases hi : i.val < k
          · rw [if_pos (hiff.mpr hi), if_pos hi]
          · rw [if_neg (fun hc => hi (hiff.mp hc)), if_neg hi]
      rw [hnext, det_addRow_above_prefix N r (fun j => U r j) n (Nat.le_refl n), hdetN, ih (by omega)]
      have hprod : prod (fun i : Fin n => if i.val < k + 1 then U i i else 1) =
          U r r * prod (fun i : Fin n => if i.val < k then U i i else 1) := by
        have hmul : prod (fun i : Fin n => if i.val < k + 1 then U i i else 1) =
            prod (fun i : Fin n => (if i = r then U i i else 1) * (if i.val < k then U i i else 1)) := by
          apply prod_congr; intro i
          by_cases hir : i = r
          · rcases hir with rfl
            have h1 : r.val < k + 1 := by simp [r]
            have h2 : ¬ (r.val < k) := by simp [r]
            rw [if_pos h1, if_pos rfl, if_neg h2]; domino_ring
          · have hne : i.val ≠ k := fun hv => hir (Fin.ext (by simpa [r] using hv))
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            by_cases hi : i.val < k
            · rw [if_pos (hiff.mpr hi), if_neg hir, if_pos hi]; domino_ring
            · rw [if_neg (fun hc => hi (hiff.mp hc)), if_neg hir, if_neg hi]; domino_ring
        rw [hmul, prod_mul_distrib]
        congr 1
        have hsingle : ∀ (m : Nat) (x : Fin m) (g : Fin m → Q),
            prod (fun i : Fin m => if i = x then g i else 1) = g x := by
          intro m x g
          induction m with
          | zero => exact Fin.elim0 x
          | succ m ihm =>
            rw [prod_succ]
            refine Fin.cases ?_ ?_ x
            · simp only [↓reduceIte]
              have h1 : prod (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then g i.succ else 1) = 1 := by
                rw [prod_congr (fun i => by
                  show (if i.succ = (0 : Fin (m + 1)) then g i.succ else (1 : Q)) = 1
                  simp [Fin.succ_ne_zero i]), prod_one]
              rw [h1]; domino_ring
            · intro x'
              have h0 : (0 : Fin (m + 1)) ≠ x'.succ := (Fin.succ_ne_zero x').symm
              simp only [h0, ↓reduceIte]
              have ht : prod (fun i : Fin m => if i.succ = x'.succ then g i.succ else 1) =
                  prod (fun i : Fin m => if i = x' then g i.succ else 1) := by
                apply prod_congr; intro i
                by_cases h : i = x'
                · subst h; simp
                · have h' : i.succ ≠ x'.succ := fun heq => h (Fin.succ_inj.mp heq)
                  simp [h, h']
              rw [ht, ihm x' (fun i => g i.succ)]
              domino_ring
        exact hsingle n r (fun i => U i i)
      rw [hprod]
      domino_ring
  have hfull := hpref n (Nat.le_refl n)
  have hm : (fun i c => if i.val < n then mul U B i c else B i c) = mul U B := by
    funext i c; simp [i.isLt]
  have hp : prod (fun i : Fin n => if i.val < n then U i i else 1) = diagProduct U := by
    unfold diagProduct; apply prod_congr; intro i; simp [i.isLt]
  rw [hm, hp, ← det_upperTriangular U htri] at hfull
  exact hfull

/-- Clean Gaussian elimination to upper-triangular form using only `swapRows` and `addRowMul`. -/
private theorem exists_upper_triangular_row_ops {n : Nat} (A : Matrix n n) :
    ∃ (U : Matrix n n) (s : Q),
      s * s = 1 ∧
      (∀ i j : Fin n, j.val < i.val → U i j = 0) ∧
      (det U = s * det A) ∧
      (∀ B : Matrix n n, det (mul U B) = s * det (mul A B)) := by
  have hcol : ∀ c : Nat, c ≤ n →
      ∃ (M : Matrix n n) (s : Q),
        s * s = 1 ∧
        (∀ i j : Fin n, j.val < c → j.val < i.val → M i j = 0) ∧
        (det M = s * det A) ∧
        (∀ B : Matrix n n, det (mul M B) = s * det (mul A B)) := by
    intro c
    induction c with
    | zero =>
      intro _
      exact ⟨A, 1, by domino_ring, fun _ _ hj => by omega, by domino_ring, fun _ => by domino_ring⟩
    | succ c ih =>
      intro hc
      obtain ⟨M, s, hs_sq, hzero, hdetM, hdetMB⟩ := ih (by omega)
      let cf : Fin n := ⟨c, by omega⟩
      by_cases hex : ∃ p : Fin n, c ≤ p.val ∧ M p cf ≠ 0
      · obtain ⟨p, hp_ge, hp_nz⟩ := hex
        have hsw : ∃ (M1 : Matrix n n) (s1 : Q),
            s1 * s1 = 1 ∧
            M1 cf cf ≠ 0 ∧
            (∀ i j : Fin n, j.val < c → j.val < i.val → M1 i j = 0) ∧
            (det M1 = s1 * det A) ∧
            (∀ B : Matrix n n, det (mul M1 B) = s1 * det (mul A B)) := by
          by_cases hpc : p = cf
          · subst hpc
            exact ⟨M, s, hs_sq, hp_nz, hzero, hdetM, hdetMB⟩
          · refine ⟨swapRows M cf p, -s, by calc (-s)*(-s) = s*s := by domino_ring
                                            _ = 1 := hs_sq, ?_, ?_, ?_, ?_⟩
            · simp only [swapRows, ↓reduceIte]; exact hp_nz
            · intro i j hj hji
              simp only [swapRows]
              by_cases hic : i = cf
              · subst hic; simp only [↓reduceIte]; exact hzero p j hj (by omega)
              · by_cases hip : i = p
                · subst hip; simp only [hic, ↓reduceIte]; exact hzero cf j hj (by simp [cf]; omega)
                · simp only [hic, hip, ↓reduceIte]; exact hzero i j hj hji
            · rw [det_swapRows M cf p (Ne.symm hpc), hdetM]; domino_ring
            · intro B; rw [mul_swapRows, det_swapRows _ cf p (Ne.symm hpc), hdetMB B]; domino_ring
        obtain ⟨M1, s1, hs1_sq, hpiv, hzero1, hdetM1, hdetM1B⟩ := hsw
        have helim : ∀ k : Nat, k ≤ n →
            ∃ M2 : Matrix n n,
              M2 cf cf = M1 cf cf ∧
              (∀ j : Fin n, M2 cf j = M1 cf j) ∧
              (∀ i j : Fin n, j.val < c → j.val < i.val → M2 i j = 0) ∧
              (∀ i : Fin n, c < i.val → i.val < k → M2 i cf = 0) ∧
              det M2 = s1 * det A ∧
              (∀ B : Matrix n n, det (mul M2 B) = s1 * det (mul A B)) := by
          intro k
          induction k with
          | zero =>
            intro _
            exact ⟨M1, rfl, fun _ => rfl, hzero1, fun _ h1 h2 => by omega, hdetM1, hdetM1B⟩
          | succ k ihk =>
            intro hk
            obtain ⟨M2, hM2piv, hM2row, hM2z, hM2c, hdetM2, hdetM2B⟩ := ihk (by omega)
            by_cases hck : c < k
            · let rk : Fin n := ⟨k, by omega⟩
              have hrk_ne : rk ≠ cf := by intro h; have := congrArg Fin.val h; simp [rk, cf] at this; omega
              let fac : Q := -(M2 rk cf * Q.inv (M1 cf cf))
              let M3 := addRowMul M2 rk cf fac
              refine ⟨M3, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp [M3, addRowMul, updateRow, hrk_ne.symm, hM2piv]
              · intro j; simp [M3, addRowMul, updateRow, hrk_ne.symm, hM2row j]
              · intro i j hj hji
                simp only [M3, addRowMul, updateRow]
                by_cases hir : i = rk
                · subst hir
                  simp only [↓reduceIte]
                  rw [hM2z rk j hj (by simp [rk]; omega), hM2z cf j hj (by simp [cf]; omega)]
                  domino_ring
                · simp only [hir, ↓reduceIte]; exact hM2z i j hj hji
              · intro i hi1 hi2
                simp only [M3, addRowMul, updateRow]
                by_cases hir : i = rk
                · subst hir
                  simp only [↓reduceIte, hM2piv, fac]
                  calc M2 rk cf + -(M2 rk cf * Q.inv (M1 cf cf)) * M1 cf cf
                      = M2 rk cf - M2 rk cf * (M1 cf cf * Q.inv (M1 cf cf)) := by domino_ring
                    _ = M2 rk cf - M2 rk cf * 1 := by rw [Q.mul_inv_cancel (M1 cf cf) hpiv]
                    _ = 0 := by domino_ring
                · have hilt : i.val < k := by
                    have : i.val ≠ k := fun hv => hir (Fin.ext (by simpa [rk] using hv)); omega
                  simp only [hir, ↓reduceIte]; exact hM2c i hi1 hilt
              · rw [det_addRowMul M2 rk cf hrk_ne fac, hdetM2]
              · intro B; rw [mul_addRowMul, det_addRowMul _ rk cf hrk_ne fac, hdetM2B B]
            · refine ⟨M2, hM2piv, hM2row, hM2z, fun i hi1 hi2 => by omega, hdetM2, hdetM2B⟩
        obtain ⟨M2, _, _, hM2z, hM2c, hdetM2, hdetM2B⟩ := helim n (Nat.le_refl n)
        refine ⟨M2, s1, hs1_sq, ?_, hdetM2, hdetM2B⟩
        intro i j hj hji
        by_cases hjc : j.val < c
        · exact hM2z i j hjc hji
        · have hj_eq : j = cf := Fin.ext (by simp [cf]; omega)
          subst hj_eq
          exact hM2c i (by simp [cf] at hji; omega) i.isLt
      · refine ⟨M, s, hs_sq, ?_, hdetM, hdetMB⟩
        intro i j hj hji
        by_cases hjc : j.val < c
        · exact hzero i j hjc hji
        · have hj_eq : j = cf := Fin.ext (by simp [cf]; omega)
          subst hj_eq
          by_cases hnz : M i cf = 0
          · exact hnz
          · exfalso; exact hex ⟨i, by simp [cf] at hji; omega, hnz⟩
  obtain ⟨U, s, hs_sq, htri, hdetU, hdetUB⟩ := hcol n (Nat.le_refl n)
  exact ⟨U, s, hs_sq, fun i j hij => htri i j j.isLt hij, hdetU, hdetUB⟩

/-- Multiplicativity of the determinant: `det (mul A B) = det A * det B`. -/
theorem det_mul {n : Nat} (A B : Matrix n n) : det (mul A B) = det A * det B := by
  obtain ⟨U, s, hs_sq, htri, hdetU, hdetUB⟩ := exists_upper_triangular_row_ops A
  have h1 : det (mul U B) = det U * det B := det_mul_upperTriangular U B htri
  rw [hdetUB B, hdetU] at h1
  calc det (mul A B) = (s * s) * det (mul A B) := by rw [hs_sq]; domino_ring
    _ = s * (s * det (mul A B)) := by domino_ring
    _ = s * (s * det A * det B) := by rw [h1]
    _ = (s * s) * (det A * det B) := by domino_ring
    _ = det A * det B := by rw [hs_sq]; domino_ring

/-! ## `det_transpose` via elementary matrices and `det_mul` -/

theorem swapRows_eq_mul {n : Nat} (A : Matrix n n) (r s : Fin n) :
    swapRows A r s = mul (swapRows (Matrix.one n) r s) A := by
  rw [mul_swapRows, mul_one_left]

theorem addRowMul_eq_mul {n : Nat} (A : Matrix n n) (r s : Fin n) (c : Q) :
    addRowMul A r s c = mul (addRowMul (Matrix.one n) r s c) A := by
  rw [mul_addRowMul, mul_one_left]

theorem transpose_swapRows_one {n : Nat} (r s : Fin n) :
    transpose (swapRows (Matrix.one n) r s) = swapRows (Matrix.one n) r s := by
  funext i j
  simp only [transpose, swapRows, Matrix.one]
  by_cases hjr : j = r <;> by_cases hjs : j = s <;> by_cases hir : i = r <;>
    by_cases his : i = s <;> by_cases hij : i = j <;>
    (try subst_vars) <;>
    simp_all [eq_comm]

theorem transpose_addRowMul_one {n : Nat} (r s : Fin n) (hne : r ≠ s) (c : Q) :
    transpose (addRowMul (Matrix.one n) r s c) = addRowMul (Matrix.one n) s r c := by
  funext i j
  simp only [transpose, addRowMul, updateRow, Matrix.one]
  by_cases hjr : j = r <;> by_cases his : i = s <;> by_cases hir : i = r <;>
    by_cases hjs : j = s <;> by_cases hij : i = j <;>
    (try subst_vars) <;>
    simp_all [eq_comm] <;>
    try domino_ring

/-- Elementary row-reduction also yields an explicit invertible left factor `E` with
    `det E = det (transpose E) = s` (`s^2 = 1`) and `U = mul E A` upper-triangular. -/
private theorem exists_upper_triangular_with_E {n : Nat} (A : Matrix n n) :
    ∃ (U E : Matrix n n) (s : Q),
      s * s = 1 ∧
      U = mul E A ∧
      det E = s ∧
      det (transpose E) = s ∧
      (∀ i j : Fin n, j.val < i.val → U i j = 0) := by
  have hcol : ∀ c : Nat, c ≤ n →
      ∃ (M E : Matrix n n) (s : Q),
        s * s = 1 ∧
        M = mul E A ∧
        det E = s ∧
        det (transpose E) = s ∧
        (∀ i j : Fin n, j.val < c → j.val < i.val → M i j = 0) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨A, Matrix.one n, 1, by domino_ring, (mul_one_left A).symm, det_identity n, ?_, fun _ _ hj => by omega⟩
      have h1 : transpose (Matrix.one n) = Matrix.one n := by
        funext i j; simp only [transpose, Matrix.one]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [h1, det_identity]
    | succ c ih =>
      intro hc
      obtain ⟨M, E, s, hs_sq, hME, hdE, hdET, hzero⟩ := ih (by omega)
      let cf : Fin n := ⟨c, by omega⟩
      by_cases hex : ∃ p : Fin n, c ≤ p.val ∧ M p cf ≠ 0
      · obtain ⟨p, hp_ge, hp_nz⟩ := hex
        have hsw : ∃ (M1 E1 : Matrix n n) (s1 : Q),
            s1 * s1 = 1 ∧ M1 = mul E1 A ∧ det E1 = s1 ∧ det (transpose E1) = s1 ∧
            M1 cf cf ≠ 0 ∧ (∀ i j : Fin n, j.val < c → j.val < i.val → M1 i j = 0) := by
          by_cases hpc : p = cf
          · subst hpc; exact ⟨M, E, s, hs_sq, hME, hdE, hdET, hp_nz, hzero⟩
          · let S := swapRows (Matrix.one n) cf p
            refine ⟨swapRows M cf p, mul S E, -s,
              by calc (-s)*(-s) = s*s := by domino_ring
                 _ = 1 := hs_sq,
              by rw [hME, swapRows_eq_mul, mul_assoc],
              by rw [det_mul, det_swapRows (Matrix.one n) cf p (Ne.symm hpc), det_identity, hdE]; domino_ring,
              by rw [transpose_mul, det_mul, transpose_swapRows_one,
                     det_swapRows (Matrix.one n) cf p (Ne.symm hpc), det_identity, hdET]; domino_ring,
              by simp only [swapRows, ↓reduceIte]; exact hp_nz,
              ?_⟩
            intro i j hj hji
            simp only [swapRows]
            by_cases hic : i = cf
            · subst hic; simp only [↓reduceIte]; exact hzero p j hj (by omega)
            · by_cases hip : i = p
              · subst hip; simp only [hic, ↓reduceIte]; exact hzero cf j hj (by simp [cf]; omega)
              · simp only [hic, hip, ↓reduceIte]; exact hzero i j hj hji
        obtain ⟨M1, E1, s1, hs1_sq, hM1E, hdE1, hdE1T, hpiv, hzero1⟩ := hsw
        have helim : ∀ k : Nat, k ≤ n →
            ∃ (M2 E2 : Matrix n n),
              M2 = mul E2 A ∧ det E2 = s1 ∧ det (transpose E2) = s1 ∧
              M2 cf cf = M1 cf cf ∧
              (∀ i j : Fin n, j.val < c → j.val < i.val → M2 i j = 0) ∧
              (∀ i : Fin n, c < i.val → i.val < k → M2 i cf = 0) := by
          intro k
          induction k with
          | zero =>
            intro _
            exact ⟨M1, E1, hM1E, hdE1, hdE1T, rfl, hzero1, fun _ h1 h2 => by omega⟩
          | succ k ihk =>
            intro hk
            obtain ⟨M2, E2, hM2E, hdE2, hdE2T, hM2piv, hM2z, hM2c⟩ := ihk (by omega)
            by_cases hck : c < k
            · let rk : Fin n := ⟨k, by omega⟩
              have hrk_ne : rk ≠ cf := by intro h; have := congrArg Fin.val h; simp [rk, cf] at this; omega
              let fac : Q := -(M2 rk cf * Q.inv (M1 cf cf))
              let L := addRowMul (Matrix.one n) rk cf fac
              refine ⟨addRowMul M2 rk cf fac, mul L E2,
                by rw [hM2E, addRowMul_eq_mul, mul_assoc],
                by rw [det_mul, det_addRowMul (Matrix.one n) rk cf hrk_ne fac, det_identity, hdE2]; domino_ring,
                by rw [transpose_mul, det_mul, transpose_addRowMul_one rk cf hrk_ne fac,
                       det_addRowMul (Matrix.one n) cf rk hrk_ne.symm fac, det_identity, hdE2T]; domino_ring,
                by simp [addRowMul, updateRow, hrk_ne.symm, hM2piv],
                ?_, ?_⟩
              · intro i j hj hji
                simp only [addRowMul, updateRow]
                by_cases hir : i = rk
                · subst hir; simp only [↓reduceIte]
                  rw [hM2z rk j hj (by simp [rk]; omega), hM2z cf j hj (by simp [cf]; omega)]; domino_ring
                · simp only [hir, ↓reduceIte]; exact hM2z i j hj hji
              · intro i hi1 hi2
                simp only [addRowMul, updateRow]
                by_cases hir : i = rk
                · subst hir; simp only [↓reduceIte, hM2piv, fac]
                  calc M2 rk cf + -(M2 rk cf * Q.inv (M1 cf cf)) * M1 cf cf
                      = M2 rk cf - M2 rk cf * (M1 cf cf * Q.inv (M1 cf cf)) := by domino_ring
                    _ = M2 rk cf - M2 rk cf * 1 := by rw [Q.mul_inv_cancel (M1 cf cf) hpiv]
                    _ = 0 := by domino_ring
                · have hilt : i.val < k := by
                    have : i.val ≠ k := fun hv => hir (Fin.ext (by simpa [rk] using hv)); omega
                  simp only [hir, ↓reduceIte]; exact hM2c i hi1 hilt
            · exact ⟨M2, E2, hM2E, hdE2, hdE2T, hM2piv, hM2z, fun i hi1 hi2 => by omega⟩
        obtain ⟨M2, E2, hM2E, hdE2, hdE2T, _, hM2z, hM2c⟩ := helim n (Nat.le_refl n)
        refine ⟨M2, E2, s1, hs1_sq, hM2E, hdE2, hdE2T, ?_⟩
        intro i j hj hji
        by_cases hjc : j.val < c
        · exact hM2z i j hjc hji
        · have hj_eq : j = cf := Fin.ext (by simp [cf]; omega)
          subst hj_eq; exact hM2c i (by simp [cf] at hji; omega) i.isLt
      · refine ⟨M, E, s, hs_sq, hME, hdE, hdET, ?_⟩
        intro i j hj hji
        by_cases hjc : j.val < c
        · exact hzero i j hjc hji
        · have hj_eq : j = cf := Fin.ext (by simp [cf]; omega)
          subst hj_eq
          by_cases hnz : M i cf = 0
          · exact hnz
          · exfalso; exact hex ⟨i, by simp [cf] at hji; omega, hnz⟩
  obtain ⟨U, E, s, hs_sq, hU, hdE, hdET, htri⟩ := hcol n (Nat.le_refl n)
  exact ⟨U, E, s, hs_sq, hU, hdE, hdET, fun i j hij => htri i j j.isLt hij⟩

/-- Transpose invariance of the determinant: `det (transpose A) = det A`. -/
theorem det_transpose {n : Nat} (A : Matrix n n) : det (transpose A) = det A := by
  obtain ⟨U, E, s, hs_sq, hU, hdE, hdET, htri⟩ := exists_upper_triangular_with_E A
  have hUT_low : ∀ i j : Fin n, i.val < j.val → transpose U i j = 0 := fun i j hij =>
    htri j i hij
  have hdetUT : det (transpose U) = det U := by
    rw [det_lowerTriangular (transpose U) hUT_low, det_upperTriangular U htri]
    unfold diagProduct
    apply prod_congr; intro i; rfl
  have h1 : det (transpose U) = det (transpose A) * s := by
    rw [hU, transpose_mul, det_mul, hdET]
  have h2 : det U = s * det A := by
    rw [hU, det_mul, hdE]
  have h3 : s * det (transpose A) = s * det A := by
    calc s * det (transpose A) = det (transpose A) * s := by domino_ring
      _ = det (transpose U) := h1.symm
      _ = det U := hdetUT
      _ = s * det A := h2
  calc det (transpose A) = (s * s) * det (transpose A) := by rw [hs_sq]; domino_ring
    _ = s * (s * det (transpose A)) := by domino_ring
    _ = s * (s * det A) := by rw [h3]
    _ = (s * s) * det A := by domino_ring
    _ = det A := by rw [hs_sq]; domino_ring

/-- Determinant of a congruence by any injective map `σ : Fin n → Fin n` with left inverse `τ`
    is unchanged: `det (fun i j => A (σ i) (σ j)) = det A`. -/
theorem det_permCongr {n : Nat} (A : Matrix n n) (σ τ : Fin n → Fin n)
    (h1 : ∀ i, τ (σ i) = i) :
    det (fun i j => A (σ i) (σ j)) = det A := by
  let P : Matrix n n := fun i j => if j = σ i then 1 else 0
  have hPPT : mul P (transpose P) = Matrix.one n := by
    funext i k
    change sum (fun j : Fin n => (if j = σ i then (1 : Q) else 0) * (if j = σ k then 1 else 0)) =
      if i = k then 1 else 0
    have hs : (fun j : Fin n => (if j = σ i then (1 : Q) else 0) * (if j = σ k then 1 else 0)) =
        (fun j : Fin n => if j = σ i then (if i = k then (1 : Q) else 0) else 0) := by
      funext j
      by_cases hji : j = σ i
      · subst hji
        by_cases hik : i = k
        · subst hik; simp; domino_ring
        · have hne : σ i ≠ σ k := fun h => hik (by rw [← h1 i, ← h1 k, h])
          simp [hik, hne]; domino_ring
      · simp [hji]; domino_ring
    rw [hs, sum_ite_eq (σ i) (fun _ => if i = k then (1 : Q) else 0)]
  have hPAP : mul (mul P A) (transpose P) = fun i j => A (σ i) (σ j) := by
    funext i k
    have hPA : ∀ j, mul P A i j = A (σ i) j := by
      intro j
      change sum (fun r : Fin n => (if r = σ i then (1 : Q) else 0) * A r j) = A (σ i) j
      have hs : (fun r : Fin n => (if r = σ i then (1 : Q) else 0) * A r j) =
          (fun r : Fin n => if r = σ i then A r j else 0) := by
        funext r; by_cases h : r = σ i <;> simp [h] <;> domino_ring
      rw [hs, sum_ite_eq (σ i) (fun r => A r j)]
    change sum (fun j : Fin n => mul P A i j * (if j = σ k then (1 : Q) else 0)) = A (σ i) (σ k)
    have hs : (fun j : Fin n => mul P A i j * (if j = σ k then (1 : Q) else 0)) =
        (fun j : Fin n => if j = σ k then A (σ i) j else 0) := by
      funext j; rw [hPA j]; by_cases h : j = σ k <;> simp [h] <;> domino_ring
    rw [hs, sum_ite_eq (σ k) (fun j => A (σ i) j)]
  have hdetPsq : det P * det P = 1 := by
    calc det P * det P = det P * det (transpose P) := by rw [det_transpose]
      _ = det (mul P (transpose P)) := (det_mul P (transpose P)).symm
      _ = det (Matrix.one n) := by rw [hPPT]
      _ = 1 := det_identity n
  calc det (fun i j => A (σ i) (σ j))
      = det (mul (mul P A) (transpose P)) := by rw [hPAP]
    _ = det P * det A * det (transpose P) := by rw [det_mul, det_mul]
    _ = (det P * det P) * det A := by rw [det_transpose]; domino_ring
    _ = 1 * det A := by rw [hdetPsq]
    _ = det A := by domino_ring

/-- Simultaneous swap of rows and columns `r, s` preserves `det`. -/
theorem det_symSwap {n : Nat} (A : Matrix n n) (r s : Fin n) :
    det (fun i j =>
      A (if i = r then s else if i = s then r else i)
        (if j = r then s else if j = s then r else j)) = det A := by
  let σ : Fin n → Fin n := fun i => if i = r then s else if i = s then r else i
  have hinv : ∀ i, σ (σ i) = i := by
    intro i; simp only [σ]
    by_cases hir : i = r
    · subst hir
      by_cases hrs : i = s
      · subst hrs; simp
      · simp [Ne.symm hrs]
    · by_cases his : i = s
      · subst his; simp
      · simp [hir, his]
  exact det_permCongr A σ σ hinv

end Matrix
end Domino32
