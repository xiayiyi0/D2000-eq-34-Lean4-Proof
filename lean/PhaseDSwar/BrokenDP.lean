import Domino32

namespace PhaseDSwar

open Domino32

/-! # General-height broken-profile DP and exact adjoint to `TilingCount` -/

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

/-! ## General-height column-encoded board and broken-profile DP -/

def colCells (a : Nat) (c : Int) (col : Nat) : List Cell :=
  ((List.range a).filter (fun i => bit col i)).map (fun (i : Nat) => (c, (i : Int)))

def colCellsFrom (a r : Nat) (c : Int) (col m : Nat) : List Cell :=
  ((List.range a).filter (fun i => decide (r ≤ i) && bit col i && !bit m i)).map
    (fun (i : Nat) => (c, (i : Int)))

def colCellsSkipBelow (a r : Nat) (c : Int) (col m : Nat) : List Cell :=
  ((List.range a).filter (fun i => bit col i && !(decide (i < r) && bit m i))).map
    (fun (i : Nat) => (c, (i : Int)))

def colBoard (a : Nat) (c : Int) : List Nat → List Cell
  | [] => []
  | col :: rest => colCells a c col ++ colBoard a (c + 1) rest

def brokenBoard (a r : Nat) (c : Int) (col : Nat) (rest : List Nat) (m : Nat) : List Cell :=
  match rest with
  | [] => colCellsFrom a r c col m
  | nextCol :: tail =>
    colCellsFrom a r c col m ++ colCellsSkipBelow a r (c + 1) nextCol m ++ colBoard a (c + 2) tail

def validBroken (a r : Nat) (col : Nat) (rest : List Nat) (m : Nat) : Bool :=
  (List.range a).all (fun i =>
    if !bit m i then true
    else if r ≤ i then bit col i
    else match rest with
      | [] => false
      | nextCol :: _ => bit nextCol i)

def brokenCount (a r : Nat) (col : Nat) (rest : List Nat) (m : Nat) : Nat :=
  if validBroken a r col rest m then TilingCount (brokenBoard a r 0 col rest m) else 0

def suffixCount (a : Nat) : List Nat → Nat → Nat
  | [], m => if m == 0 then 1 else 0
  | col :: rest, m => brokenCount a 0 col rest m

/-! ## Helper lemmas on `colCells`, `colCellsFrom`, `colCellsSkipBelow` -/

theorem validBroken_eq_true_iff (a r col : Nat) (rest : List Nat) (m : Nat) :
    validBroken a r col rest m = true ↔
      (∀ i < a, r ≤ i → bit m i = true → bit col i = true) ∧
      (∀ i < a, i < r → bit m i = true →
        match rest with | [] => False | nextCol :: _ => bit nextCol i = true) := by
  unfold validBroken
  rw [List.all_eq_true]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hri hmi
      have := h i (List.mem_range.mpr hi)
      simp [hmi, hri] at this
      exact this
    · intro i hi hir hmi
      have := h i (List.mem_range.mpr hi)
      have hnr : ¬(r ≤ i) := by omega
      simp [hmi, hnr] at this
      cases rest with
      | nil => simp at this
      | cons nc tl => exact this
  · intro ⟨h1, h2⟩ i hi
    have hlt := List.mem_range.mp hi
    by_cases hmi : bit m i = true
    · by_cases hri : r ≤ i
      · simp [hmi, hri, h1 i hlt hri hmi]
      · have hir : i < r := by omega
        have := h2 i hlt hir hmi
        simp only [hmi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hri]
        cases rest with
        | nil => exact this.elim
        | cons nc tl => exact this
    · have hmf : bit m i = false := Bool.eq_false_iff.mpr hmi
      simp [hmf]

private theorem mem_map_pair_iff {c : Int} {l : List Nat} {i : Nat} :
    (c, (i : Int)) ∈ l.map (fun (x : Nat) => (c, (x : Int))) ↔ i ∈ l := by
  constructor
  · intro h
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
    have h2 : (x : Int) = (i : Int) := congrArg Prod.snd heq
    have : x = i := by omega
    subst this; exact hx
  · intro h
    exact List.mem_map.mpr ⟨i, h, rfl⟩

private theorem erase_map_pair (c : Int) (l : List Nat) (i : Nat) :
    (l.map (fun (x : Nat) => (c, (x : Int)))).erase (c, (i : Int)) =
      (l.erase i).map (fun (x : Nat) => (c, (x : Int))) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases hxi : x = i
    · subst x; simp
    · have hne : ((c, (x : Int)) == (c, (i : Int))) = false := by
        apply beq_false_of_ne; intro h; have := congrArg Prod.snd h; omega
      have hne' : (x == i) = false := beq_false_of_ne hxi
      simp [hne, hne', ih]

private theorem filter_range_erase (a : Nat) (p : Nat → Bool) (k : Nat) :
    ((List.range a).filter p).erase k =
      (List.range a).filter (fun i => p i && !(i == k)) := by
  have hgen : ∀ (l : List Nat), l.Nodup →
      (l.filter p).erase k = l.filter (fun i => p i && !(i == k)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hrest⟩
      by_cases hpx : p x = true
      · by_cases hxk : x = k
        · subst x
          simp only [List.filter_cons, hpx, ↓reduceIte, List.erase_cons_head, beq_self_eq_true,
            Bool.not_true, Bool.and_false, Bool.false_eq_true]
          apply List.filter_congr
          intro y hy
          have hne : y ≠ k := fun h => hx_not (h ▸ hy)
          simp [hne]
        · have hne : (x == k) = false := beq_false_of_ne hxk
          simp only [List.filter_cons, hpx, ↓reduceIte, List.erase_cons, hne,
            Bool.false_eq_true, Bool.not_false, Bool.and_true]
          rw [ih hrest]
      · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ih hrest
  exact hgen (List.range a) List.nodup_range

private theorem range_split_at (a r : Nat) (hr : r < a) :
    List.range a = List.range r ++ r :: (List.range (a - (r + 1))).map (fun t => r + 1 + t) := by
  have h1 : r + 1 + (a - (r + 1)) = a := by omega
  have h2 : List.range (r + 1 + (a - (r + 1))) =
      List.range (r + 1) ++ (List.range (a - (r + 1))).map (fun t => r + 1 + t) :=
    List.range_add
  rw [h1] at h2
  rw [h2, List.range_succ, List.append_assoc]
  rfl

private theorem filter_range_cons_at (a r : Nat) (hr : r < a) (p : Nat → Bool)
    (hpr : p r = true) (hbelow : ∀ i < r, p i = false) :
    (List.range a).filter p = r :: (List.range a).filter (fun i => p i && !(i == r)) := by
  rw [range_split_at a r hr, List.filter_append, List.filter_append]
  have hleft1 : (List.range r).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp [hbelow i (List.mem_range.mp hi)]
  have hleft2 : (List.range r).filter (fun i => p i && !(i == r)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp [hbelow i (List.mem_range.mp hi)]
  rw [hleft1, hleft2, List.nil_append, List.nil_append]
  simp only [List.filter_cons, hpr, ↓reduceIte, beq_self_eq_true, Bool.not_true,
    Bool.and_false, Bool.false_eq_true]
  congr 1
  apply List.filter_congr
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  have hne : r + 1 + t ≠ r := by omega
  simp [hne]

theorem mem_colCells_row {a : Nat} {c : Int} {col : Nat} {p : Cell}
    (hp : p ∈ colCells a c col) : p.1 = c := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl

theorem mem_colCellsFrom_row {a r : Nat} {c : Int} {col m : Nat} {p : Cell}
    (hp : p ∈ colCellsFrom a r c col m) : p.1 = c := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl

theorem mem_colBoard_row_ge {a : Nat} {c : Int} {cols : List Nat} {p : Cell}
    (hp : p ∈ colBoard a c cols) : c ≤ p.1 := by
  induction cols generalizing c with
  | nil => simp [colBoard] at hp
  | cons col rest ih =>
    simp only [colBoard, List.mem_append] at hp
    rcases hp with h1 | h2
    · have := mem_colCells_row h1; omega
    · have := ih h2; omega

theorem colCellsFrom_eq_nil_of_ge (a r : Nat) (h : a ≤ r) (c : Int) (col m : Nat) :
    colCellsFrom a r c col m = [] := by
  unfold colCellsFrom
  have hnil : (List.range a).filter (fun i => decide (r ≤ i) && bit col i && !bit m i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have := List.mem_range.mp hi
    have hnr : ¬(r ≤ i) := by omega
    simp [hnr]
  rw [hnil]; rfl

theorem colCellsSkipBelow_zero (a : Nat) (c : Int) (col m : Nat) :
    colCellsSkipBelow a 0 c col m = colCells a c col := by
  unfold colCellsSkipBelow colCells
  congr 1; apply List.filter_congr; intro i _; simp

theorem colCellsSkipBelow_ge (a r : Nat) (h : a ≤ r) (c : Int) (col m : Nat) :
    colCellsSkipBelow a r c col m = colCellsFrom a 0 c col m := by
  unfold colCellsSkipBelow colCellsFrom
  congr 1; apply List.filter_congr
  intro i hi
  have hlt := List.mem_range.mp hi
  have hir : i < r := by omega
  simp [hir]

theorem colCellsFrom_step_skip (a r : Nat) (c : Int) (col m : Nat)
    (hskip : bit col r = false ∨ bit m r = true) :
    colCellsFrom a r c col m = colCellsFrom a (r + 1) c col m := by
  unfold colCellsFrom
  congr 1; apply List.filter_congr
  intro i _
  by_cases hir : i = r
  · subst i
    rcases hskip with h1 | h2
    · simp [h1]
    · simp [h2]
  · have : (r ≤ i) ↔ (r + 1 ≤ i) := by omega
    simp [this]

theorem colCellsSkipBelow_step_bit_false (a r : Nat) (c : Int) (col m : Nat)
    (hmr : bit m r = false) :
    colCellsSkipBelow a (r + 1) c col m = colCellsSkipBelow a r c col m := by
  unfold colCellsSkipBelow
  congr 1; apply List.filter_congr
  intro i _
  by_cases hir : i = r
  · subst i; simp [hmr]
  · have : (i < r + 1) ↔ (i < r) := by omega
    simp [this]

theorem colCellsFrom_bit_eq (a r : Nat) (c : Int) (col m m' : Nat)
    (heq : ∀ i < a, r ≤ i → bit m' i = bit m i) :
    colCellsFrom a r c col m' = colCellsFrom a r c col m := by
  unfold colCellsFrom
  congr 1; apply List.filter_congr
  intro i hi
  by_cases hri : r ≤ i
  · simp [hri, heq i (List.mem_range.mp hi) hri]
  · simp [hri]

theorem colCellsSkipBelow_bit_eq (a r : Nat) (c : Int) (col m m' : Nat)
    (heq : ∀ i < a, i < r → bit m' i = bit m i) :
    colCellsSkipBelow a r c col m' = colCellsSkipBelow a r c col m := by
  unfold colCellsSkipBelow
  congr 1; apply List.filter_congr
  intro i hi
  by_cases hir : i < r
  · simp [hir, heq i (List.mem_range.mp hi) hir]
  · simp [hir]

theorem colCellsFrom_cons_head (a r : Nat) (hr : r < a) (c : Int) (col m : Nat)
    (hcol : bit col r = true) (hm : bit m r = false) :
    colCellsFrom a r c col m = (c, (r : Int)) :: colCellsFrom a (r + 1) c col m := by
  unfold colCellsFrom
  have h1 := filter_range_cons_at a r hr (fun i => decide (r ≤ i) && bit col i && !bit m i)
    (by simp [hcol, hm])
    (fun i hi => by
      have hnr : ¬(r ≤ i) := by omega
      simp [hnr])
  rw [h1, List.map_cons]
  congr 2
  apply List.filter_congr
  intro i _
  by_cases hir : i = r
  · subst i
    have hnr : ¬(r + 1 ≤ r) := by omega
    simp [hnr]
  · have hne : (i == r) = false := beq_false_of_ne hir
    have hle : (r ≤ i) ↔ (r + 1 ≤ i) := by omega
    simp [hne, hle]

theorem colCellsFrom_erase_next (a r : Nat) (c : Int) (col m : Nat)
    (hmr : bit m (r + 1) = false) :
    (colCellsFrom a (r + 1) c col m).erase (c, ((r + 1 : Nat) : Int)) =
      colCellsFrom a (r + 1) c col (m + 2 ^ (r + 1)) := by
  unfold colCellsFrom
  rw [erase_map_pair, filter_range_erase]
  congr 1; apply List.filter_congr
  intro i _
  by_cases hi : i = r + 1
  · subst i
    simp [bit_add_pow2_self hmr]
  · have hne : (i == r + 1) = false := beq_false_of_ne hi
    rw [bit_add_pow2_ne hmr hi]
    simp [hne]

theorem colCellsSkipBelow_erase_at (a r : Nat) (c : Int) (col m : Nat)
    (hmr : bit m r = false) :
    (colCellsSkipBelow a r c col m).erase (c, (r : Int)) =
      colCellsSkipBelow a (r + 1) c col (m + 2 ^ r) := by
  unfold colCellsSkipBelow
  rw [erase_map_pair, filter_range_erase]
  congr 1; apply List.filter_congr
  intro i _
  by_cases hi : i = r
  · subst i
    simp [bit_add_pow2_self hmr]
  · have hne : (i == r) = false := beq_false_of_ne hi
    have hlt : (i < r + 1) ↔ (i < r) := by omega
    rw [bit_add_pow2_ne hmr hi]
    simp [hne, hlt]

private theorem filter_map_range_singleton (a k : Nat) (c : Int) (p : Nat → Bool)
    (q : Cell → Bool)
    (hq : ∀ i < a, p i = true → (q (c, (i : Int)) = true ↔ i = k)) :
    (((List.range a).filter p).map (fun (i : Nat) => (c, (i : Int)))).filter q =
      if k < a && p k then [(c, (k : Int))] else [] := by
  rw [List.filter_map]
  have hfilt : ((List.range a).filter p).filter (q ∘ fun (i : Nat) => (c, (i : Int))) =
      if k < a && p k then [k] else [] := by
    rw [List.filter_filter]
    have hcongr : (List.range a).filter (fun (i : Nat) => (q ∘ fun (i : Nat) => (c, (i : Int))) i && p i) =
        (List.range a).filter (fun (i : Nat) => decide (i = k) && p k) := by
      apply List.filter_congr
      intro i hi
      have hlt := List.mem_range.mp hi
      by_cases hpi : p i = true
      · have := hq i hlt hpi
        by_cases hik : i = k
        · subst i; simp [Function.comp, hpi, this]
        · have hqf : q (c, (i : Int)) = false := by
            apply Bool.eq_false_iff.mpr; intro h; exact hik (this.mp h)
          simp [Function.comp, hqf, hik]
      · have hpf : p i = false := Bool.eq_false_iff.mpr hpi
        by_cases hik : i = k
        · subst i; simp [hpf]
        · simp [hpf, hik]
    rw [hcongr]
    by_cases hk : k < a ∧ p k = true
    · have hb : (decide (k < a) && p k) = true := by simp [hk.1, hk.2]
      rw [if_pos hb, range_split_at a k hk.1, List.filter_append, List.filter_cons]
      have h1 : (List.range k).filter (fun i => decide (i = k) && p k) = [] := by
        rw [List.filter_eq_nil_iff]; intro i hi; have := List.mem_range.mp hi; simp; omega
      have h2 : ((List.range (a - (k + 1))).map (fun t => k + 1 + t)).filter
          (fun i => decide (i = k) && p k) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; simp; omega
      rw [h1, h2]
      simp [hk.2]
    · have hb : (decide (k < a) && p k) = false := by
        by_cases hka : k < a
        · have hpf : p k = false := Bool.eq_false_iff.mpr (fun h => hk ⟨hka, h⟩)
          simp [hka, hpf]
        · simp [hka]
      rw [if_neg (by simp [hb]), List.filter_eq_nil_iff]
      intro i hi
      have hlt := List.mem_range.mp hi
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hk ⟨h.1 ▸ hlt, h.2⟩
  rw [hfilt]
  split <;> rfl

/-! ## Core broken-profile recurrence theorems -/

def rowStepAbsent (r : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if bit m r then 0 else f m

def bwdRowStepPresent (a r : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if bit m r then f (m - 2 ^ r)
  else f (m + 2 ^ r) +
    if r + 1 < a && !bit m (r + 1) then f (m + 2 ^ (r + 1)) else 0

def bwdRowStep (a r : Nat) (col : Nat) (f : Nat → Nat) : Nat → Nat :=
  if bit col r then bwdRowStepPresent a r f else rowStepAbsent r f

theorem brokenCount_base (a col : Nat) (rest : List Nat) {m : Nat} (hm : m < 2 ^ a) :
    brokenCount a a col rest m = suffixCount a rest m := by
  cases rest with
  | nil =>
    simp only [brokenCount, suffixCount, brokenBoard]
    rw [colCellsFrom_eq_nil_of_ge a a (Nat.le_refl _)]
    by_cases hm0 : m = 0
    · subst hm0
      have hv : validBroken a a col [] 0 = true := by
        rw [validBroken_eq_true_iff]
        refine ⟨fun i _ _ hb => by simp [bit_zero] at hb,
                fun i _ _ hb => by simp [bit_zero] at hb⟩
      simp [hv, tilingCount_nil]
    · have hex : ∃ i < a, bit m i = true := by
        apply Classical.byContradiction
        intro hall
        have hzero : m = 0 := eq_zero_of_all_bit_false hm (fun i hi =>
          Bool.eq_false_iff.mpr (fun h => hall ⟨i, hi, h⟩))
        exact hm0 hzero
      obtain ⟨i, hi, hbi⟩ := hex
      have hvf : validBroken a a col [] m = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have ⟨_, h2⟩ := (validBroken_eq_true_iff a a col [] m).mp h
        exact h2 i hi hi hbi
      have hne : (m == 0) = false := beq_false_of_ne hm0
      simp [hvf, hne]
  | cons nextCol tail =>
    simp only [brokenCount, suffixCount, brokenBoard]
    rw [colCellsFrom_eq_nil_of_ge a a (Nat.le_refl _), List.nil_append,
        colCellsSkipBelow_ge a a (Nat.le_refl _)]
    have hv : validBroken a a col (nextCol :: tail) m = validBroken a 0 nextCol tail m := by
      apply Bool.eq_iff_iff.mpr
      rw [validBroken_eq_true_iff, validBroken_eq_true_iff]
      constructor
      · intro ⟨_, h2⟩
        exact ⟨fun i hi _ hb => h2 i hi hi hb, fun i _ h0 _ => by omega⟩
      · intro ⟨h1, _⟩
        exact ⟨fun i hi ha _ => by omega, fun i hi _ hb => h1 i hi (Nat.zero_le _) hb⟩
    rw [hv]
    by_cases hvt : validBroken a 0 nextCol tail m = true
    · rw [if_pos hvt, if_pos hvt]
      have hcb : ∀ (l : List Nat) (c : Int),
          (colBoard a c l).map (translateCell (-1, 0)) = colBoard a (c - 1) l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons hd tl ih =>
          intro c
          simp only [colBoard, List.map_append, ih]
          congr 1
          · unfold colCells
            rw [List.map_map]
            apply List.map_congr_left
            intro i _; simp [translateCell]; omega
          · have : c + 1 - 1 = c - 1 + 1 := by omega
            rw [this]
      have hcf : (colCellsFrom a 0 (0 + 1) nextCol m).map (translateCell (-1, 0)) =
          colCellsFrom a 0 0 nextCol m := by
        unfold colCellsFrom
        rw [List.map_map]
        apply List.map_congr_left
        intro i _; simp [translateCell]
      have hshift :
          (colCellsFrom a 0 (0 + 1) nextCol m ++ colBoard a (0 + 2) tail).map (translateCell (-1, 0)) =
            brokenBoard a 0 0 nextCol tail m := by
        cases tail with
        | nil =>
          simp only [brokenBoard, colBoard, List.append_nil, hcf]
        | cons nc2 tl2 =>
          rw [List.map_append, hcf, hcb]
          have h1 : ((0 : Int) + 2 - 1) = 0 + 1 := by omega
          have h2 : ((0 : Int) + 1 + 1) = 0 + 2 := by omega
          rw [h1]
          simp only [brokenBoard, colBoard, colCellsSkipBelow_zero, List.append_assoc, h2]
      change TilingCount (colCellsFrom a 0 (0 + 1) nextCol m ++ colBoard a (0 + 2) tail) =
        TilingCount (brokenBoard a 0 0 nextCol tail m)
      rw [← hshift, tilingCount_translate]
    · simp [hvt]

theorem brokenCount_step_absent {a r col : Nat} (hr : r < a) (habs : bit col r = false)
    (rest : List Nat) (m : Nat) :
    brokenCount a r col rest m = rowStepAbsent r (brokenCount a (r + 1) col rest) m := by
  simp only [rowStepAbsent]
  by_cases hmr : bit m r = true
  · rw [if_pos hmr]
    unfold brokenCount
    have hvf : validBroken a r col rest m = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have ⟨h1, _⟩ := (validBroken_eq_true_iff a r col rest m).mp h
      have := h1 r hr (Nat.le_refl _) hmr
      rw [habs] at this; contradiction
    simp [hvf]
  · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
    rw [if_neg hmr]
    unfold brokenCount
    have hv : validBroken a r col rest m = validBroken a (r + 1) col rest m := by
      apply Bool.eq_iff_iff.mpr
      rw [validBroken_eq_true_iff, validBroken_eq_true_iff]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨fun i hi hri hb => h1 i hi (by omega) hb, fun i hi hir hb => ?_⟩
        by_cases h : i = r
        · subst h; rw [hmf] at hb; contradiction
        · exact h2 i hi (by omega) hb
      · intro ⟨h1, h2⟩
        refine ⟨fun i hi hri hb => ?_, fun i hi hir hb => h2 i hi (by omega) hb⟩
        by_cases h : i = r
        · subst h; rw [hmf] at hb; contradiction
        · exact h1 i hi (by omega) hb
    rw [hv]
    have hbb : brokenBoard a r 0 col rest m = brokenBoard a (r + 1) 0 col rest m := by
      cases rest with
      | nil => exact colCellsFrom_step_skip a r 0 col m (Or.inl habs)
      | cons nc tl =>
        simp only [brokenBoard]
        rw [colCellsFrom_step_skip a r 0 col m (Or.inl habs),
            colCellsSkipBelow_step_bit_false a r (0 + 1) nc m hmf]
    rw [hbb]

theorem brokenCount_step_present {a r col : Nat} (hr : r < a) (hpres : bit col r = true)
    (rest : List Nat) (m : Nat) :
    brokenCount a r col rest m = bwdRowStepPresent a r (brokenCount a (r + 1) col rest) m := by
  simp only [bwdRowStepPresent]
  by_cases hmr : bit m r = true
  · rw [if_pos hmr]
    unfold brokenCount
    let m' := m - 2 ^ r
    have hmr' : bit m' r = false := bit_sub_pow2_self hmr
    have hv : validBroken a r col rest m = validBroken a (r + 1) col rest m' := by
      apply Bool.eq_iff_iff.mpr
      rw [validBroken_eq_true_iff, validBroken_eq_true_iff]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨fun i hi hri hb => ?_, fun i hi hir hb => ?_⟩
        · have hne : i ≠ r := by omega
          rw [bit_sub_pow2_ne hmr hne] at hb
          exact h1 i hi (by omega) hb
        · by_cases h : i = r
          · subst h; rw [hmr'] at hb; contradiction
          · rw [bit_sub_pow2_ne hmr h] at hb
            exact h2 i hi (by omega) hb
      · intro ⟨h1, h2⟩
        refine ⟨fun i hi hri hb => ?_, fun i hi hir hb => ?_⟩
        · by_cases h : i = r
          · subst h; exact hpres
          · have hb' : bit m' i = true := by rw [bit_sub_pow2_ne hmr h]; exact hb
            exact h1 i hi (by omega) hb'
        · have hne : i ≠ r := by omega
          have hb' : bit m' i = true := by rw [bit_sub_pow2_ne hmr hne]; exact hb
          exact h2 i hi (by omega) hb'
    rw [hv]
    have hbb : brokenBoard a r 0 col rest m = brokenBoard a (r + 1) 0 col rest m' := by
      cases rest with
      | nil =>
        simp only [brokenBoard]
        rw [colCellsFrom_step_skip a r 0 col m (Or.inr hmr)]
        exact (colCellsFrom_bit_eq a (r + 1) 0 col m m'
          (fun i _ hri => bit_sub_pow2_ne hmr (by omega))).symm
      | cons nc tl =>
        simp only [brokenBoard]
        rw [colCellsFrom_step_skip a r 0 col m (Or.inr hmr),
            colCellsSkipBelow_step_bit_false a r (0 + 1) nc m' hmr',
            colCellsFrom_bit_eq a (r + 1) 0 col m m' (fun i _ hri => bit_sub_pow2_ne hmr (by omega)),
            colCellsSkipBelow_bit_eq a r (0 + 1) nc m m' (fun i _ hir => bit_sub_pow2_ne hmr (by omega))]
    rw [hbb]
  · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
    rw [if_neg hmr]
    let mR := m + 2 ^ r
    have hbitR_self : bit mR r = true := bit_add_pow2_self hmf
    by_cases hvalid : validBroken a r col rest m = true
    · unfold brokenCount
      rw [if_pos hvalid]
      let cFrom := colCellsFrom a (r + 1) 0 col m
      have hhead : colCellsFrom a r 0 col m = (0, (r : Int)) :: cFrom :=
        colCellsFrom_cons_head a r hr 0 col m hpres hmf
      have hvalidD : ∀ (hr1 : r + 1 < a) (hm1 : bit m (r + 1) = false),
          validBroken a (r + 1) col rest (m + 2 ^ (r + 1)) = bit col (r + 1) := by
        intro hr1 hm1
        have hv0 := (validBroken_eq_true_iff a r col rest m).mp hvalid
        apply Bool.eq_iff_iff.mpr
        rw [validBroken_eq_true_iff]
        constructor
        · intro ⟨h1, _⟩
          exact h1 (r + 1) hr1 (Nat.le_refl _) (bit_add_pow2_self hm1)
        · intro hcol1
          refine ⟨fun i hi hri hb => ?_, fun i hi hir hb => ?_⟩
          · by_cases h : i = r + 1
            · subst h; exact hcol1
            · rw [bit_add_pow2_ne hm1 h] at hb
              exact hv0.1 i hi (by omega) hb
          · have hne1 : i ≠ r + 1 := by omega
            rw [bit_add_pow2_ne hm1 hne1] at hb
            by_cases h : i = r
            · subst h; rw [hmf] at hb; contradiction
            · exact hv0.2 i hi (by omega) hb
      have hfilt_cFrom : cFrom.filter (fun q => adjacent (0, (r : Int)) q) =
          if r + 1 < a && bit col (r + 1) && !bit m (r + 1) then [(0, ((r + 1 : Nat) : Int))] else [] := by
        unfold cFrom colCellsFrom
        have h := filter_map_range_singleton a (r + 1) 0
          (fun i => decide (r + 1 ≤ i) && bit col i && !bit m i)
          (fun q => adjacent (0, (r : Int)) q)
          (by
            intro i _ hpi
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpi
            simp [adjacent, Cell.row, Cell.col]
            omega)
        rw [h]
        by_cases hr1 : r + 1 < a <;> simp [hr1]
      cases rest with
      | nil =>
        have hvalidR_nil : validBroken a (r + 1) col [] (m + 2 ^ r) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have ⟨_, h2⟩ := (validBroken_eq_true_iff a (r + 1) col [] (m + 2 ^ r)).mp h
          exact h2 r hr (by omega) hbitR_self
        have hbb : brokenBoard a r 0 col [] m = (0, (r : Int)) :: cFrom := hhead
        rw [hbb, TilingCount, matchingEnum_cons_eq_flatMap, hfilt_cFrom]
        simp only [hvalidR_nil, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases h1 : r + 1 < a ∧ bit m (r + 1) = false
        · have hb1 : (decide (r + 1 < a) && !bit m (r + 1)) = true := by simp [h1.1, h1.2]
          rw [if_pos hb1, hvalidD h1.1 h1.2]
          by_cases hcol1 : bit col (r + 1) = true
          · simp only [h1.1, h1.2, hcol1, decide_true, Bool.not_false, Bool.and_true, ↓reduceIte,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, firstFiber_length]
            change TilingCount (cFrom.erase (0, ((r + 1 : Nat) : Int))) =
              TilingCount (colCellsFrom a (r + 1) 0 col (m + 2 ^ (r + 1)))
            rw [colCellsFrom_erase_next a r 0 col m h1.2]
          · have hcf : bit col (r + 1) = false := Bool.eq_false_iff.mpr hcol1
            simp [hcf]
        · have hb1 : (decide (r + 1 < a) && !bit m (r + 1)) = false := by
            by_cases hr1 : r + 1 < a
            · have hmt : bit m (r + 1) = true := by
                cases hm' : bit m (r + 1) with
                | true => rfl
                | false => exact absurd ⟨hr1, hm'⟩ h1
              simp [hr1, hmt]
            · simp [hr1]
          have hb2 : (decide (r + 1 < a) && bit col (r + 1) && !bit m (r + 1)) = false := by
            by_cases hr1 : r + 1 < a
            · have hmt : bit m (r + 1) = true := by
                cases hm' : bit m (r + 1) with
                | true => rfl
                | false => exact absurd ⟨hr1, hm'⟩ h1
              simp [hr1, hmt]
            · simp [hr1]
          simp [hb1, hb2]
      | cons nc tl =>
        have hvalidR_cons : validBroken a (r + 1) col (nc :: tl) mR = bit nc r := by
          have hv0 := (validBroken_eq_true_iff a r col (nc :: tl) m).mp hvalid
          apply Bool.eq_iff_iff.mpr
          rw [validBroken_eq_true_iff]
          constructor
          · intro ⟨_, h2⟩; exact h2 r hr (by omega) hbitR_self
          · intro hnc
            refine ⟨fun i hi hri hb => ?_, fun i hi hir hb => ?_⟩
            · have hne : i ≠ r := by omega
              rw [bit_add_pow2_ne hmf hne] at hb
              exact hv0.1 i hi (by omega) hb
            · by_cases h : i = r
              · subst h; exact hnc
              · rw [bit_add_pow2_ne hmf h] at hb
                exact hv0.2 i hi (by omega) hb
        let cNext := colCellsSkipBelow a r (0 + 1) nc m
        let tailCells := colBoard a (0 + 2) tl
        have hbb : brokenBoard a r 0 col (nc :: tl) m = (0, (r : Int)) :: (cFrom ++ cNext ++ tailCells) := by
          unfold brokenBoard
          rw [hhead]; simp [cFrom, cNext, tailCells]
        rw [hbb, TilingCount, matchingEnum_cons_eq_flatMap]
        have hfilt_cNext : cNext.filter (fun q => adjacent (0, (r : Int)) q) =
            if bit nc r then [(1, (r : Int))] else [] := by
          unfold cNext colCellsSkipBelow
          have h := filter_map_range_singleton a r (0 + 1)
            (fun i => bit nc i && !(decide (i < r) && bit m i))
            (fun q => adjacent (0, (r : Int)) q)
            (by
              intro i _ _
              simp [adjacent, Cell.row, Cell.col]
              omega)
          rw [h]
          have hlt_nr : ¬(r < r) := by omega
          simp [hr, hlt_nr]
        have hfilt_tail : tailCells.filter (fun q => adjacent (0, (r : Int)) q) = [] :=
          filter_tail_none (r := 0) (c := r) (fun p hp => by
            have := mem_colBoard_row_ge hp; omega)
        have hfilt_all : (cFrom ++ cNext ++ tailCells).filter (fun q => adjacent (0, (r : Int)) q) =
            (if r + 1 < a && bit col (r + 1) && !bit m (r + 1) then [(0, ((r + 1 : Nat) : Int))] else []) ++
            (if bit nc r then [(1, (r : Int))] else []) := by
          simp only [List.filter_append, hfilt_cFrom, hfilt_cNext, hfilt_tail, List.append_nil]
        rw [hfilt_all, List.flatMap_append, List.length_append, Nat.add_comm]
        congr 1
        · rw [hvalidR_cons]
          by_cases hnc : bit nc r = true
          · rw [if_pos hnc, if_pos hnc]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, firstFiber_length]
            have hnot_from : (1, (r : Int)) ∉ cFrom := by
              intro h; have := mem_colCellsFrom_row h; omega
            have hmem_next : ((0 : Int) + 1, (r : Int)) ∈ cNext := by
              unfold cNext colCellsSkipBelow
              rw [mem_map_pair_iff, List.mem_filter]
              have hlt_nr : ¬(r < r) := by omega
              exact ⟨List.mem_range.mpr hr, by simp [hnc, hlt_nr]⟩
            have hnot_from' : ((0 : Int) + 1, (r : Int)) ∉ cFrom := by
              simpa using hnot_from
            have herase : (cFrom ++ cNext ++ tailCells).erase ((0 : Int) + 1, (r : Int)) =
                brokenBoard a (r + 1) 0 col (nc :: tl) mR := by
              rw [List.append_assoc, erase_append_of_not_mem hnot_from',
                  erase_append_of_mem hmem_next]
              simp only [brokenBoard, cFrom, cNext, tailCells]
              rw [colCellsSkipBelow_erase_at a r (0 + 1) nc m hmf,
                  colCellsFrom_bit_eq a (r + 1) 0 col m mR
                    (fun i _ hri => bit_add_pow2_ne hmf (by omega)),
                  List.append_assoc]
            have h1eq : ((1 : Int), (r : Int)) = ((0 : Int) + 1, (r : Int)) := by simp
            change TilingCount ((cFrom ++ cNext ++ tailCells).erase (1, (r : Int))) = _
            rw [h1eq, herase]
          · have hncf : bit nc r = false := Bool.eq_false_iff.mpr hnc
            simp [hncf]
        · by_cases h1 : r + 1 < a ∧ bit m (r + 1) = false
          · have hb1 : (decide (r + 1 < a) && !bit m (r + 1)) = true := by simp [h1.1, h1.2]
            rw [if_pos hb1, hvalidD h1.1 h1.2]
            by_cases hcol1 : bit col (r + 1) = true
            · simp only [h1.1, h1.2, hcol1, decide_true, Bool.not_false, Bool.and_true, ↓reduceIte,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, firstFiber_length]
              have hmem_from : (0, ((r + 1 : Nat) : Int)) ∈ cFrom := by
                unfold cFrom colCellsFrom
                rw [mem_map_pair_iff, List.mem_filter]
                exact ⟨List.mem_range.mpr h1.1, by simp [hcol1, h1.2]⟩
              have herase : (cFrom ++ cNext ++ tailCells).erase (0, ((r + 1 : Nat) : Int)) =
                  brokenBoard a (r + 1) 0 col (nc :: tl) (m + 2 ^ (r + 1)) := by
                rw [List.append_assoc, erase_append_of_mem hmem_from]
                simp only [brokenBoard, cFrom, cNext, tailCells]
                rw [colCellsFrom_erase_next a r 0 col m h1.2,
                    colCellsSkipBelow_step_bit_false a r (0 + 1) nc (m + 2 ^ (r + 1))
                      (by rw [bit_add_pow2_ne h1.2 (by omega)]; exact hmf),
                    colCellsSkipBelow_bit_eq a r (0 + 1) nc m (m + 2 ^ (r + 1))
                      (fun i _ hir => bit_add_pow2_ne h1.2 (by omega)),
                    List.append_assoc]
              change TilingCount ((cFrom ++ cNext ++ tailCells).erase (0, ((r + 1 : Nat) : Int))) = _
              rw [herase]
            · have hcf : bit col (r + 1) = false := Bool.eq_false_iff.mpr hcol1
              simp [hcf]
          · have hb1 : (decide (r + 1 < a) && !bit m (r + 1)) = false := by
              by_cases hr1 : r + 1 < a
              · have hmt : bit m (r + 1) = true := by
                  cases hm' : bit m (r + 1) with
                  | true => rfl
                  | false => exact absurd ⟨hr1, hm'⟩ h1
                simp [hr1, hmt]
              · simp [hr1]
            have hb2 : (decide (r + 1 < a) && bit col (r + 1) && !bit m (r + 1)) = false := by
              by_cases hr1 : r + 1 < a
              · have hmt : bit m (r + 1) = true := by
                  cases hm' : bit m (r + 1) with
                  | true => rfl
                  | false => exact absurd ⟨hr1, hm'⟩ h1
                simp [hr1, hmt]
              · simp [hr1]
            simp [hb1, hb2]
    · unfold brokenCount
      rw [if_neg hvalid]
      have hbad : (∃ i < a, r < i ∧ bit m i = true ∧ bit col i = false) ∨
          (∃ i < a, i < r ∧ bit m i = true ∧
            match rest with | [] => True | nc :: _ => bit nc i = false) := by
        apply Classical.byContradiction
        intro hnone
        apply hvalid
        rw [validBroken_eq_true_iff]
        refine ⟨fun i hi hri hmi => ?_, fun i hi hir hmi => ?_⟩
        · by_cases hir : i = r
          · subst hir; exact hpres
          · cases hci : bit col i with
            | true => rfl
            | false => exact absurd (Or.inl ⟨i, hi, by omega, hmi, hci⟩) hnone
        · cases rest with
          | nil => exact absurd (Or.inr ⟨i, hi, hir, hmi, trivial⟩) hnone
          | cons nc tl =>
            cases hni : bit nc i with
            | true => exact hni
            | false => exact absurd (Or.inr ⟨i, hi, hir, hmi, hni⟩) hnone
      have hinvR : validBroken a (r + 1) col rest mR = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have ⟨h1, h2⟩ := (validBroken_eq_true_iff a (r + 1) col rest mR).mp h
        rcases hbad with ⟨i, hi, hri, hmi, hci⟩ | ⟨i, hi, hir, hmi, hni⟩
        · have := h1 i hi (by omega) (by rw [bit_add_pow2_ne hmf (by omega)]; exact hmi)
          rw [hci] at this; contradiction
        · have h2i := h2 i hi (by omega) (by rw [bit_add_pow2_ne hmf (by omega)]; exact hmi)
          cases rest with
          | nil => exact h2i
          | cons nc tl =>
            dsimp only at h2i hni
            rw [hni] at h2i; contradiction
      rw [hinvR]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases h1 : r + 1 < a ∧ bit m (r + 1) = false
      · have hb1 : (decide (r + 1 < a) && !bit m (r + 1)) = true := by simp [h1.1, h1.2]
        rw [if_pos hb1]
        have hinvD : validBroken a (r + 1) col rest (m + 2 ^ (r + 1)) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have ⟨h1', h2'⟩ := (validBroken_eq_true_iff a (r + 1) col rest (m + 2 ^ (r + 1))).mp h
          rcases hbad with ⟨i, hi, hri, hmi, hci⟩ | ⟨i, hi, hir, hmi, hni⟩
          · have hne : i ≠ r + 1 := by
              intro heq; subst heq; rw [h1.2] at hmi; contradiction
            have := h1' i hi (by omega) (by rw [bit_add_pow2_ne h1.2 hne]; exact hmi)
            rw [hci] at this; contradiction
          · have h2i := h2' i hi (by omega) (by rw [bit_add_pow2_ne h1.2 (by omega)]; exact hmi)
            cases rest with
            | nil => exact h2i
            | cons nc tl =>
              dsimp only at h2i hni
              rw [hni] at h2i; contradiction
        simp [hinvD]
      · have hb1 : (decide (r + 1 < a) && !bit m (r + 1)) = false := by
          by_cases hr1 : r + 1 < a
          · have hmt : bit m (r + 1) = true := by
              cases hm' : bit m (r + 1) with
              | true => rfl
              | false => exact absurd ⟨hr1, hm'⟩ h1
            simp [hr1, hmt]
          · simp [hr1]
        simp [hb1]

/-! ## Forward step, column operators, and exact adjoint identity -/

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

/-! ## Exact connection between `bwdCol`, `fwdCol`, and `TilingCount` -/

theorem bwdRowStep_brokenCount {a r col : Nat} (hr : r < a) (rest : List Nat) (m : Nat) :
    bwdRowStep a r col (brokenCount a (r + 1) col rest) m = brokenCount a r col rest m := by
  unfold bwdRowStep
  by_cases hc : bit col r = true
  · rw [if_pos hc]
    exact (brokenCount_step_present hr hc rest m).symm
  · have hcf : bit col r = false := Bool.eq_false_iff.mpr hc
    rw [if_neg hc]
    exact (brokenCount_step_absent hr hcf rest m).symm

theorem bwdColFrom_brokenCount {a col : Nat} (rest : List Nat) :
    ∀ (k : Nat), k ≤ a → ∀ (f : Nat → Nat),
      (∀ m < 2 ^ a, f m = brokenCount a k col rest m) →
      ∀ m < 2 ^ a, bwdColFrom a col k f m = brokenCount a 0 col rest m
  | 0, _, f, hf, m, hm => hf m hm
  | k + 1, hk, f, hf, m, hm => by
    simp only [bwdColFrom]
    apply bwdColFrom_brokenCount rest k (by omega)
    intro m' hm'
    have hcongr : bwdRowStep a k col f m' = bwdRowStep a k col (brokenCount a (k + 1) col rest) m' := by
      simp only [bwdRowStep]
      split
      · simp only [bwdRowStepPresent]
        by_cases hmk : bit m' k = true
        · rw [if_pos hmk, if_pos hmk]; exact hf _ (sub_pow2_lt hm')
        · have hmf : bit m' k = false := Bool.eq_false_iff.mpr hmk
          rw [if_neg hmk, if_neg hmk, hf _ (add_pow2_lt hm' (by omega) hmf)]
          congr 1
          by_cases h1 : k + 1 < a ∧ bit m' (k + 1) = false
          · have hb : (decide (k + 1 < a) && !bit m' (k + 1)) = true := by simp [h1.1, h1.2]
            rw [if_pos hb, if_pos hb]
            exact hf _ (add_pow2_lt hm' h1.1 h1.2)
          · have hb : (decide (k + 1 < a) && !bit m' (k + 1)) = false := by
              by_cases hk1 : k + 1 < a
              · have hmt : bit m' (k + 1) = true := by
                  cases hm1 : bit m' (k + 1) with
                  | true => rfl
                  | false => exact absurd ⟨hk1, hm1⟩ h1
                simp [hk1, hmt]
              · simp [hk1]
            simp [hb]
      · simp only [rowStepAbsent]
        by_cases hmk : bit m' k = true
        · simp [hmk]
        · simp [hmk, hf _ hm']
    rw [hcongr, bwdRowStep_brokenCount (by omega)]
    exact hm

theorem bwdCol_suffixCount {a col : Nat} (rest : List Nat) {m : Nat} (hm : m < 2 ^ a) :
    bwdCol a col (suffixCount a rest) m = suffixCount a (col :: rest) m := by
  unfold bwdCol suffixCount
  exact bwdColFrom_brokenCount rest a (Nat.le_refl _) (suffixCount a rest)
    (fun m' hm' => (brokenCount_base a col rest hm').symm) m hm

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

theorem suffixCount_zero_eq_tilingCount (a : Nat) (cols : List Nat) :
    suffixCount a cols 0 = TilingCount (colBoard a 0 cols) := by
  cases cols with
  | nil => simp [suffixCount, colBoard, tilingCount_nil]
  | cons col rest =>
    simp only [suffixCount, brokenCount]
    have hv : validBroken a 0 col rest 0 = true := by
      rw [validBroken_eq_true_iff]
      exact ⟨fun i _ _ hb => by simp [bit_zero] at hb, fun i _ _ hb => by simp [bit_zero] at hb⟩
    rw [if_pos hv]
    congr 1
    unfold brokenBoard colBoard
    have hcf : colCellsFrom a 0 0 col 0 = colCells a 0 col := by
      unfold colCellsFrom colCells
      congr 1; apply List.filter_congr; intro i _; simp [bit_zero]
    cases rest with
    | nil => simp [brokenBoard, colBoard, hcf]
    | cons nc tl =>
      simp only [brokenBoard, colBoard, hcf, colCellsSkipBelow_zero, List.append_assoc]
      have h2 : ((0 : Int) + 1 + 1) = 0 + 2 := by omega
      rw [h2]
      cases tl <;> rfl

/-- Master DP identity: for ANY prefix `pref` and suffix `suf` of height-`a` columns,
    `⟨fwdCols a pref e0Vec, suffixCount a suf⟩ = TilingCount (colBoard a 0 (pref ++ suf))`. -/
theorem dotSum_fwdCols_suffixCount (a : Nat) (pref suf : List Nat) :
    dotSum (2 ^ a) (fwdCols a pref e0Vec) (suffixCount a suf) =
      TilingCount (colBoard a 0 (pref ++ suf)) := by
  have hgen : ∀ (p s : List Nat) (v : Nat → Nat),
      dotSum (2 ^ a) (fwdCols a p v) (suffixCount a s) =
        dotSum (2 ^ a) v (suffixCount a (p ++ s)) := by
    intro p
    induction p with
    | nil => intro s v; rfl
    | cons col rest ih =>
      intro s v
      simp only [fwdCols, List.cons_append]
      rw [ih s (fwdCol a col v), dotSum_fwdCol]
      unfold dotSum
      exact sumFin_congr (fun m hm => by rw [bwdCol_suffixCount (rest ++ s) hm])
  rw [hgen pref suf e0Vec, dotSum_e0_left, suffixCount_zero_eq_tilingCount]

/-- Leaf corollary: at `suf = []`, `fwdCols a cols e0Vec 0 = TilingCount (colBoard a 0 cols)`. -/
theorem fwdCols_zero_eq_tilingCount (a : Nat) (cols : List Nat) :
    fwdCols a cols e0Vec 0 = TilingCount (colBoard a 0 cols) := by
  have h := dotSum_fwdCols_suffixCount a cols []
  rw [List.append_nil] at h
  have hsuf : suffixCount a [] = e0Vec := rfl
  rw [hsuf, dotSum_e0_right] at h
  exact h

/-- Threshold-capped pruning soundness. -/
theorem dotSum_lt_of_capped_bound {N C : Nat} {v f u : Nat → Nat}
    (hcap : ∀ m < N, min C (f m) ≤ u m)
    (hdot : dotSum N v u < C) :
    dotSum N v f < C := by
  have hle : dotSum N v f ≤ dotSum N v u := by
    unfold dotSum
    apply sumFin_le_sumFin
    intro m hm
    by_cases hv : v m = 0
    · simp [hv]
    · have hvu_le : v m * u m ≤ dotSum N v u := sumFin_single_le hm (fun i => v i * u i)
      have hu_lt : u m < C := by
        have h1 : 1 * u m ≤ v m * u m := Nat.mul_le_mul_right (u m) (by omega)
        omega
      have hfm : f m ≤ u m := by
        have hc := hcap m hm
        omega
      exact Nat.mul_le_mul_left (v m) hfm
  omega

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

/-- Capped monotonicity of `bwdCol`: if `∀ m < 2^a, min C (f m) ≤ u m`,
    then `∀ m < 2^a, min C (bwdCol a col f m) ≤ min C (bwdCol a col u m)`! -/
theorem bwdCol_capped_mono {a C col : Nat} {f u : Nat → Nat}
    (hcap : ∀ m < 2 ^ a, min C (f m) ≤ u m) :
    ∀ m < 2 ^ a, min C (bwdCol a col f m) ≤ min C (bwdCol a col u m) := by
  have hrow : ∀ r < a, ∀ f1 u1 : Nat → Nat,
      (∀ m < 2 ^ a, min C (f1 m) ≤ u1 m) →
      ∀ m < 2 ^ a, min C (bwdRowStep a r col f1 m) ≤ min C (bwdRowStep a r col u1 m) := by
    intro r hr f1 u1 h1 m hm
    simp only [bwdRowStep]
    split
    · simp only [bwdRowStepPresent]
      by_cases hmr : bit m r = true
      · rw [if_pos hmr, if_pos hmr]
        have := h1 (m - 2 ^ r) (sub_pow2_lt hm); omega
      · have hmf : bit m r = false := Bool.eq_false_iff.mpr hmr
        rw [if_neg hmr, if_neg hmr]
        have ha := h1 _ (add_pow2_lt hm hr hmf)
        by_cases h2 : r + 1 < a ∧ bit m (r + 1) = false
        · have hb : (decide (r + 1 < a) && !bit m (r + 1)) = true := by simp [h2.1, h2.2]
          rw [if_pos hb, if_pos hb]
          have hb2 := h1 _ (add_pow2_lt hm h2.1 h2.2)
          omega
        · have hb : (decide (r + 1 < a) && !bit m (r + 1)) = false := by
            by_cases hr1 : r + 1 < a
            · have hmt : bit m (r + 1) = true := by
                cases hm1 : bit m (r + 1) with
                | true => rfl
                | false => exact absurd ⟨hr1, hm1⟩ h2
              simp [hr1, hmt]
            · simp [hr1]
          simp [hb]; omega
    · simp only [rowStepAbsent]
      by_cases hmr : bit m r = true
      · simp [hmr]
      · simp [hmr]; have := h1 m hm; omega
  have haux : ∀ k, k ≤ a → ∀ f1 u1 : Nat → Nat,
      (∀ m < 2 ^ a, min C (f1 m) ≤ u1 m) →
      ∀ m < 2 ^ a, min C (bwdColFrom a col k f1 m) ≤ min C (bwdColFrom a col k u1 m) := by
    intro k
    induction k with
    | zero =>
      intro _ f1 u1 h1 m hm
      simp only [bwdColFrom]
      have := h1 m hm; omega
    | succ k ih =>
      intro hk f1 u1 h1 m hm
      simp only [bwdColFrom]
      exact ih (by omega) _ _
        (fun m' hm' => Nat.le_trans (hrow k (by omega) f1 u1 h1 m' hm') (Nat.min_le_right _ _))
        m hm
  exact haux a (Nat.le_refl _) f u hcap

end PhaseDSwar

