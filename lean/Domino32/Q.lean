import Std
import Domino32.Ring

namespace Domino32

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRaw

def equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : QRaw) : equiv a a := rfl

theorem equiv_symm {a b : QRaw} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : QRaw} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hbpos := b.den_pos
  have hbd : (b.den : Int) ≠ 0 := by omega
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by domino_ring
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by domino_ring
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by domino_ring
  exact Int.eq_of_mul_eq_mul_right hbd h1

instance setoid : Setoid QRaw where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def add (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

end QRaw

def Q : Type := Quotient QRaw.setoid

namespace Q

def mk (n : Int) (d : Nat) (h : 0 < d) : Q :=
  Quotient.mk QRaw.setoid ⟨n, d, h⟩

def ofInt (z : Int) : Q :=
  mk z 1 (by omega)

instance (n : Nat) : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩
instance : NatCast Q := ⟨fun n => ofInt (Int.ofNat n)⟩
instance : IntCast Q := ⟨ofInt⟩

private theorem add_resp {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    Quotient.mk QRaw.setoid (QRaw.add a1 b1) = Quotient.mk QRaw.setoid (QRaw.add a2 b2) := by
  apply Quotient.sound
  change (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  unfold QRaw.equiv at ha hb
  calc (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by domino_ring
    _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [ha, hb]
    _ = (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by domino_ring

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QRaw.setoid (QRaw.add a b)) (fun _ _ _ _ ha hb => add_resp ha hb)

private theorem neg_resp {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    Quotient.mk QRaw.setoid (QRaw.neg a1) = Quotient.mk QRaw.setoid (QRaw.neg a2) := by
  apply Quotient.sound
  change (-a1.num) * (a2.den : Int) = (-a2.num) * (a1.den : Int)
  unfold QRaw.equiv at ha
  calc (-a1.num) * (a2.den : Int) = -(a1.num * (a2.den : Int)) := by domino_ring
    _ = -(a2.num * (a1.den : Int)) := by rw [ha]
    _ = (-a2.num) * (a1.den : Int) := by domino_ring

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QRaw.setoid (QRaw.neg a)) (fun _ _ ha => neg_resp ha)

private theorem mul_resp {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    Quotient.mk QRaw.setoid (QRaw.mul a1 b1) = Quotient.mk QRaw.setoid (QRaw.mul a2 b2) := by
  apply Quotient.sound
  change (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  unfold QRaw.equiv at ha hb
  calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by domino_ring
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by domino_ring

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QRaw.setoid (QRaw.mul a b)) (fun _ _ _ _ ha hb => mul_resp ha hb)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨fun a b => a + -b⟩
instance : Mul Q := ⟨mul⟩

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow Q Nat Q := ⟨pow⟩

theorem mk_add_mk (n1 : Int) (d1 : Nat) (h1 : 0 < d1) (n2 : Int) (d2 : Nat) (h2 : 0 < d2) :
    mk n1 d1 h1 + mk n2 d2 h2 = mk (n1 * (d2 : Int) + n2 * (d1 : Int)) (d1 * d2) (Nat.mul_pos h1 h2) :=
  rfl

theorem mk_mul_mk (n1 : Int) (d1 : Nat) (h1 : 0 < d1) (n2 : Int) (d2 : Nat) (h2 : 0 < d2) :
    mk n1 d1 h1 * mk n2 d2 h2 = mk (n1 * n2) (d1 * d2) (Nat.mul_pos h1 h2) :=
  rfl

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
          z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * ((y.den * z.den : Nat) : Int) +
          (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)) *
         (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  apply Quotient.sound
  change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int) =
         (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem add_zero (a : Q) : a + 0 = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change (x.num * (1 : Nat) + (0 : Int) * (x.den : Int)) * (x.den : Int) =
         x.num * ((x.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem neg_add_cancel (a : Q) : -a + a = 0 := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change ((-x.num) * (x.den : Int) + x.num * (x.den : Int)) * (1 : Nat) =
         (0 : Int) * ((x.den * x.den : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  apply Quotient.sound
  change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.num) * ((x.den * y.den : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem mul_one (a : Q) : a * 1 = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change (x.num * (1 : Int)) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  apply Quotient.sound
  change (x.num * (y.num * (z.den : Int) + z.num * (y.den : Int))) *
         (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * ((x.den * z.den : Nat) : Int) +
          (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
         ((x.den * (y.den * z.den) : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem zero_mul (a : Q) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun x => ?_)
  apply Quotient.sound
  change ((0 : Int) * x.num) * (1 : Nat) = (0 : Int) * ((1 * x.den : Nat) : Int)
  simp only [Int.natCast_mul]; domino_ring

theorem ofNat_succ (n : Nat) : (OfNat.ofNat (n + 1) : Q) = (OfNat.ofNat n : Q) + 1 := by
  apply Quotient.sound
  change ((n + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) =
         ((n : Int) * (1 : Nat) + (1 : Int) * (1 : Nat)) * (1 : Nat)
  omega

theorem intCast_neg (i : Int) : ((-i : Int) : Q) = -(i : Q) := rfl

instance : Lean.Grind.CommRing Q where
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  left_distrib := left_distrib
  zero_mul := zero_mul
  sub_eq_add_neg _ _ := rfl
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := ofNat_succ
  ofNat_eq_natCast _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := intCast_neg

private theorem nonneg_resp {a b : QRaw} (h : QRaw.equiv a b) :
    ((0 : Int) ≤ a.num) = ((0 : Int) ≤ b.num) := by
  apply propext
  unfold QRaw.equiv at h
  have ha : (0 : Int) < a.den := Int.ofNat_pos.mpr a.den_pos
  have hb : (0 : Int) < b.den := Int.ofNat_pos.mpr b.den_pos
  constructor
  · intro h0
    have hm : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg h0 (Int.le_of_lt hb)
    rw [h] at hm
    by_cases hbn : 0 ≤ b.num
    · exact hbn
    · have : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) ha
      omega
  · intro h0
    have hm : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg h0 (Int.le_of_lt ha)
    rw [← h] at hm
    by_cases han : 0 ≤ a.num
    · exact han
    · have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hb
      omega

def nonneg : Q → Prop :=
  Quotient.lift (fun a : QRaw => (0 : Int) ≤ a.num) (fun _ _ h => nonneg_resp h)

instance : LE Q := ⟨fun a b => nonneg (b - a)⟩
instance : LT Q := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

theorem lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := Iff.rfl

theorem le_refl (a : Q) : a ≤ a := by
  change nonneg (a - a)
  rw [show a - a = 0 by domino_ring]
  change (0 : Int) ≤ 0; omega

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hab hbc => ?_) hab hbc
  change (0 : Int) ≤ y.num * (x.den : Int) + (-x.num) * (y.den : Int) at hab
  change (0 : Int) ≤ z.num * (y.den : Int) + (-y.num) * (z.den : Int) at hbc
  change (0 : Int) ≤ z.num * (x.den : Int) + (-x.num) * (z.den : Int)
  have hx : (0 : Int) < x.den := Int.ofNat_pos.mpr x.den_pos
  have hy : (0 : Int) < y.den := Int.ofNat_pos.mpr y.den_pos
  have hz : (0 : Int) < z.den := Int.ofNat_pos.mpr z.den_pos
  have h1 : 0 ≤ (y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * (z.den : Int) :=
    Int.mul_nonneg hab (Int.le_of_lt hz)
  have h2 : 0 ≤ (z.num * (y.den : Int) + (-y.num) * (z.den : Int)) * (x.den : Int) :=
    Int.mul_nonneg hbc (Int.le_of_lt hx)
  have hsum : 0 ≤ (z.num * (x.den : Int) + (-x.num) * (z.den : Int)) * (y.den : Int) := by
    have heq : (z.num * (x.den : Int) + (-x.num) * (z.den : Int)) * (y.den : Int) =
        (y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * (z.den : Int) +
        (z.num * (y.den : Int) + (-y.num) * (z.den : Int)) * (x.den : Int) := by domino_ring
    rw [heq]; omega
  by_cases hgoal : 0 ≤ z.num * (x.den : Int) + (-x.num) * (z.den : Int)
  · exact hgoal
  · have : (z.num * (x.den : Int) + (-x.num) * (z.den : Int)) * (y.den : Int) < 0 :=
      Int.mul_neg_of_neg_of_pos (by omega) hy
    omega

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hab hba => ?_) hab hba
  change (0 : Int) ≤ y.num * (x.den : Int) + (-x.num) * (y.den : Int) at hab
  change (0 : Int) ≤ x.num * (y.den : Int) + (-y.num) * (x.den : Int) at hba
  simp only [Int.neg_mul] at hab hba
  apply Quotient.sound
  change x.num * (y.den : Int) = y.num * (x.den : Int)
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  change (0 : Int) ≤ y.num * (x.den : Int) + (-x.num) * (y.den : Int) ∨
         (0 : Int) ≤ x.num * (y.den : Int) + (-y.num) * (x.den : Int)
  simp only [Int.neg_mul]
  omega

theorem not_le_iff_lt (a b : Q) : ¬ (a ≤ b) ↔ b < a := by
  constructor
  · intro h
    rcases le_total a b with hab | hba
    · exact absurd hab h
    · exact ⟨hba, h⟩
  · intro h; exact h.2

theorem add_le_add_left {a b : Q} (hab : a ≤ b) (c : Q) : c + a ≤ c + b := by
  change nonneg ((c + b) - (c + a))
  rw [show (c + b) - (c + a) = b - a by domino_ring]
  exact hab

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have ha' : nonneg a := by
    change nonneg (a - 0) at ha; rwa [show a - 0 = a by domino_ring] at ha
  have hb' : nonneg b := by
    change nonneg (b - 0) at hb; rwa [show b - 0 = b by domino_ring] at hb
  change nonneg (a * b - 0)
  rw [show a * b - 0 = a * b by domino_ring]
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha' hb'
  change (0 : Int) ≤ x.num * y.num
  exact Int.mul_nonneg hx hy

theorem mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb hmul => ?_) ha hb
  have hEq : (x.num * y.num) * (1 : Nat) = (0 : Int) * ((x.den * y.den : Nat) : Int) :=
    Quotient.exact hmul
  have hxy : x.num * y.num = 0 := by omega
  rcases Int.mul_eq_zero.mp hxy with hx0 | hy0
  · apply ha; apply Quotient.sound
    change x.num * (1 : Nat) = (0 : Int) * (x.den : Int); omega
  · apply hb; apply Quotient.sound
    change y.num * (1 : Nat) = (0 : Int) * (y.den : Int); omega

theorem ne_zero_of_pos {a : Q} (ha : 0 < a) : a ≠ 0 := by
  intro h; subst h; exact ha.2 (le_refl 0)

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have hEq : (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) := Quotient.exact h
  omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro hle
  have h0 : a * b = 0 := le_antisymm hle (mul_nonneg ha.1 hb.1)
  exact mul_ne_zero (ne_zero_of_pos ha) (ne_zero_of_pos hb) h0

private noncomputable def invRaw (a : QRaw) : Q :=
  if h : a.num = 0 then 0
  else if hp : 0 < a.num then
    mk (a.den : Int) a.num.toNat (by omega)
  else
    mk (-(a.den : Int)) (-a.num).toNat (by omega)

private theorem invRaw_resp {a b : QRaw} (h : QRaw.equiv a b) : invRaw a = invRaw b := by
  unfold QRaw.equiv at h
  have had : (0 : Int) < a.den := Int.ofNat_pos.mpr a.den_pos
  have hbd : (0 : Int) < b.den := Int.ofNat_pos.mpr b.den_pos
  unfold invRaw
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      have : b.num * (a.den : Int) = 0 := by rw [← h, ha0]; simp
      rcases Int.mul_eq_zero.mp this with h1 | h2
      · exact h1
      · omega
    simp [ha0, hb0]
  · have hb0 : b.num ≠ 0 := by
      intro h0
      have : a.num * (b.den : Int) = 0 := by rw [h, h0]; simp
      rcases Int.mul_eq_zero.mp this with h1 | h2
      · exact ha0 h1
      · omega
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := by
        have hm : 0 < a.num * (b.den : Int) := Int.mul_pos hap hbd
        rw [h] at hm
        by_cases h1 : 0 < b.num
        · exact h1
        · have : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt had)
          omega
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte]
      apply Quotient.sound
      change (a.den : Int) * (b.num.toNat : Int) = (b.den : Int) * (a.num.toNat : Int)
      have ha_eq : (a.num.toNat : Int) = a.num := by omega
      have hb_eq : (b.num.toNat : Int) = b.num := by omega
      rw [ha_eq, hb_eq]
      calc (a.den : Int) * b.num = b.num * (a.den : Int) := by domino_ring
        _ = a.num * (b.den : Int) := h.symm
        _ = (b.den : Int) * a.num := by domino_ring
    · have hbp : ¬ 0 < b.num := by
        intro h1
        have hm : 0 < b.num * (a.den : Int) := Int.mul_pos h1 had
        rw [← h] at hm
        have : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hbd)
        omega
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte]
      apply Quotient.sound
      change (-(a.den : Int)) * ((-b.num).toNat : Int) = (-(b.den : Int)) * ((-a.num).toNat : Int)
      have ha_eq : ((-a.num).toNat : Int) = -a.num := by omega
      have hb_eq : ((-b.num).toNat : Int) = -b.num := by omega
      rw [ha_eq, hb_eq]
      calc (-(a.den : Int)) * (-b.num) = b.num * (a.den : Int) := by domino_ring
        _ = a.num * (b.den : Int) := h.symm
        _ = (-(b.den : Int)) * (-a.num) := by domino_ring

noncomputable def inv : Q → Q :=
  Quotient.lift invRaw (fun _ _ h => invRaw_resp h)

theorem inv_zero : inv 0 = 0 := by
  change invRaw ⟨0, 1, by omega⟩ = 0
  simp [invRaw]

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hx0 : x.num ≠ 0 := by
    intro h0; apply hx; apply Quotient.sound
    change x.num * (1 : Nat) = (0 : Int) * (x.den : Int); omega
  change mk x.num x.den x.den_pos * invRaw x = 1
  unfold invRaw
  by_cases hxp : 0 < x.num
  · rw [dif_neg hx0, dif_pos hxp, mk_mul_mk]
    apply Quotient.sound
    show (x.num * (x.den : Int)) * (1 : Nat) = (1 : Int) * ((x.den * x.num.toNat : Nat) : Int)
    rw [Int.natCast_mul]
    have heq : (x.num.toNat : Int) = x.num := by omega
    rw [heq]
    exact show (x.num * (x.den : Int)) * (1 : Int) = (1 : Int) * ((x.den : Int) * x.num) by domino_ring
  · rw [dif_neg hx0, dif_neg hxp, mk_mul_mk]
    apply Quotient.sound
    show (x.num * (-(x.den : Int))) * (1 : Nat) = (1 : Int) * ((x.den * (-x.num).toNat : Nat) : Int)
    rw [Int.natCast_mul]
    have heq : ((-x.num).toNat : Int) = -x.num := by omega
    rw [heq]
    exact show (x.num * (-(x.den : Int))) * (1 : Int) = (1 : Int) * ((x.den : Int) * (-x.num)) by domino_ring

end Q
end Domino32
