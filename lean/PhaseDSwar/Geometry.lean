import PhaseDSwar.PlainVec

namespace PhaseDSwar

open Domino32

/-! # Bitwise helpers connecting `bit` to `Nat.lor` / `Nat.land` -/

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

theorem popcount_eq_filter_range (n x : Nat) :
    popcount n x = ((List.range n).filter (fun i => bit x i)).length := by
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    simp only [popcount, List.filter_cons, List.filter_nil]
    cases bit x n <;> simp

theorem colCells_length (a : Nat) (c : Int) (col : Nat) :
    (colCells a c col).length = popcount a col := by
  unfold colCells
  rw [List.length_map, popcount_eq_filter_range]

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

theorem vRunsAux_pos_of_bit_false_above {a col : Nat} :
    ∀ {n : Nat}, n ≤ a → (∃ i < n, bit col i = true) →
      (n < a → bit col n = false) → 0 < vRunsAux a col n
  | 0, _, ⟨i, hi, _⟩, _ => by omega
  | n + 1, hle, ⟨i, hi, hbi⟩, habove => by
    simp only [vRunsAux]
    cases hbn : bit col n
    · have hin : i < n := by
        by_cases he : i = n
        · subst he; rw [hbn] at hbi; exact absurd hbi (by decide)
        · omega
      have ih := vRunsAux_pos_of_bit_false_above (a := a) (col := col) (n := n) (by omega) ⟨i, hin, hbi⟩ (fun _ => hbn)
      omega
    · have hcond : (!(decide (n + 1 < a) && bit col (n + 1))) = true := by
        by_cases hlt : n + 1 < a
        · simp [hlt, habove hlt]
        · simp [hlt]
      rw [hcond]
      simp

theorem vRuns_pos_of_pos {a col : Nat} (hpos : 0 < col) (hlt : col < 2 ^ a) :
    0 < vRuns a col := by
  exact vRunsAux_pos_of_bit_false_above (Nat.le_refl a)
    (exists_bit_true_of_pos hpos hlt) (fun h => absurd h (Nat.lt_irrefl a))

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

/-! # Extracting column masks from a board `cells : List Cell` -/

def colMaskAux (c : Int) (cells : List Cell) : Nat → Nat
  | 0 => 0
  | i + 1 => colMaskAux c cells i + (if ((i : Int), c) ∈ cells then 2 ^ i else 0)

def colMask (a : Nat) (c : Int) (cells : List Cell) : Nat := colMaskAux c cells a

def boardCols (a b : Nat) (cells : List Cell) : List Nat :=
  (List.range b).map (fun (j : Nat) => colMask a (j : Int) cells)

theorem colMaskAux_lt (c : Int) (cells : List Cell) : ∀ n, colMaskAux c cells n < 2 ^ n
  | 0 => by simp [colMaskAux]
  | n + 1 => by
    simp only [colMaskAux]
    have ih := colMaskAux_lt c cells n
    rw [Nat.pow_succ]
    split <;> omega

theorem colMask_lt (a : Nat) (c : Int) (cells : List Cell) : colMask a c cells < 2 ^ a :=
  colMaskAux_lt c cells a

theorem bit_colMaskAux_ge (c : Int) (cells : List Cell) {n i : Nat} (h : n ≤ i) :
    bit (colMaskAux c cells n) i = false := by
  apply bit_eq_false_of_lt
  exact Nat.lt_of_lt_of_le (colMaskAux_lt c cells n) (Nat.pow_le_pow_right (by decide) h)

theorem bit_colMaskAux (c : Int) (cells : List Cell) :
    ∀ {n i : Nat}, i < n → bit (colMaskAux c cells n) i = decide (((i : Int), c) ∈ cells)
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    simp only [colMaskAux]
    have hbn : bit (colMaskAux c cells n) n = false := bit_colMaskAux_ge c cells (Nat.le_refl n)
    by_cases h : i = n
    · subst h
      split
      · rename_i hm
        rw [bit_add_pow2_self hbn]
        simp [hm]
      · rename_i hm
        rw [Nat.add_zero, hbn]
        simp [hm]
    · have hin : i < n := by omega
      have ih := bit_colMaskAux c cells hin
      split
      · rw [bit_add_pow2_ne hbn h, ih]
      · rw [Nat.add_zero, ih]

theorem bit_colMask {a i : Nat} {c : Int} {cells : List Cell} (hi : i < a) :
    bit (colMask a c cells) i = decide (((i : Int), c) ∈ cells) :=
  bit_colMaskAux c cells hi

theorem boardCols_length (a b : Nat) (cells : List Cell) :
    (boardCols a b cells).length = b := by
  simp [boardCols]

/-! # Board permutation and `TilingCount` preservation -/

theorem mem_colCells_iff {a : Nat} {c : Int} {col : Nat} {p : Cell} :
    p ∈ colCells a c col ↔ ∃ i < a, bit col i = true ∧ p = (c, (i : Int)) := by
  unfold colCells
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_filter, List.mem_range] at hi
    exact ⟨i, hi.1, hi.2, rfl⟩
  · rintro ⟨i, hi, hbi, rfl⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hbi⟩, rfl⟩

theorem colCells_nodup (a : Nat) (c : Int) (col : Nat) : (colCells a c col).Nodup := by
  unfold colCells
  apply nodup_map_of_injective
  · intro i j h
    have h2 := congrArg Prod.snd h
    dsimp only at h2
    omega
  · exact List.Pairwise.filter _ List.nodup_range

theorem mem_colBoard_iff {a : Nat} : ∀ (c0 : Int) (cols : List Nat) (p : Cell),
    p ∈ colBoard a c0 cols ↔
      ∃ (j : Nat) (hj : j < cols.length) (i : Nat),
        i < a ∧ bit (cols[j]'hj) i = true ∧ p = (c0 + (j : Int), (i : Int))
  | c0, [], p => by simp [colBoard]
  | c0, col :: rest, p => by
    simp only [colBoard, List.mem_append, mem_colCells_iff]
    rw [mem_colBoard_iff (c0 + 1) rest p]
    constructor
    · rintro (⟨i, hi, hbi, rfl⟩ | ⟨j, hj, i, hi, hbi, rfl⟩)
      · exact ⟨0, by simp, i, hi, hbi, by simp⟩
      · refine ⟨j + 1, by simp [hj], i, hi, hbi, ?_⟩
        apply Prod.ext <;> dsimp only <;> omega
    · rintro ⟨j, hj, i, hi, hbi, hp⟩
      cases j with
      | zero =>
        left
        refine ⟨i, hi, hbi, ?_⟩
        simpa using hp
      | succ j' =>
        right
        refine ⟨j', by simp at hj; omega, i, hi, hbi, ?_⟩
        rw [hp]
        apply Prod.ext <;> dsimp only <;> omega

theorem colBoard_nodup (a : Nat) : ∀ (c0 : Int) (cols : List Nat), (colBoard a c0 cols).Nodup
  | _, [] => List.nodup_nil
  | c0, col :: rest => by
    simp only [colBoard]
    apply List.pairwise_append.mpr
    refine ⟨colCells_nodup a c0 col, colBoard_nodup a (c0 + 1) rest, ?_⟩
    intro p hp1 q hp2 hpq
    subst hpq
    rw [mem_colCells_iff] at hp1
    rw [mem_colBoard_iff] at hp2
    rcases hp1 with ⟨i1, _, _, rfl⟩
    rcases hp2 with ⟨j, _, i2, _, _, heq⟩
    have h1 := congrArg Prod.fst heq
    dsimp only at h1
    omega

theorem colBoard_boardCols_perm {a b : Nat} {cells : List Cell}
    (hn : cells.Nodup) (hbox : InBox (a : Int) (b : Int) cells) :
    (colBoard a 0 (boardCols a b cells)).Perm (cells.map transposeCell) := by
  apply perm_of_nodup_mem_iff
  · exact colBoard_nodup a 0 (boardCols a b cells)
  · exact nodup_map_of_injective transposeCell_injective hn
  · intro p
    rw [mem_colBoard_iff, List.mem_map]
    constructor
    · rintro ⟨j, hj, i, hi, hbi, rfl⟩
      simp only [boardCols, List.length_map, List.length_range] at hj
      have hget : (boardCols a b cells)[j]'(by simp [boardCols, hj]) = colMask a (j : Int) cells := by
        simp [boardCols]
      rw [hget, bit_colMask hi, decide_eq_true_eq] at hbi
      refine ⟨((i : Int), (j : Int)), hbi, ?_⟩
      simp [transposeCell]
    · rintro ⟨q, hq, rfl⟩
      have hqb := hbox q hq
      let i := q.1.toNat
      let j := q.2.toNat
      have hi_eq : (i : Int) = q.1 := Int.toNat_of_nonneg hqb.1
      have hj_eq : (j : Int) = q.2 := Int.toNat_of_nonneg hqb.2.2.1
      have hi : i < a := by omega
      have hj : j < b := by omega
      refine ⟨j, by simp [boardCols, hj], i, hi, ?_, ?_⟩
      · have hget : (boardCols a b cells)[j]'(by simp [boardCols, hj]) = colMask a (j : Int) cells := by
          simp [boardCols]
        rw [hget, bit_colMask hi, decide_eq_true_eq]
        have hqeq : ((i : Int), (j : Int)) = q := Prod.ext hi_eq hj_eq
        rwa [hqeq]
      · simp [transposeCell, hi_eq, hj_eq]

theorem tilingCount_colBoard_boardCols {a b : Nat} {cells : List Cell}
    (hn : cells.Nodup) (hbox : InBox (a : Int) (b : Int) cells) :
    TilingCount (colBoard a 0 (boardCols a b cells)) = TilingCount cells := by
  have hp := colBoard_boardCols_perm hn hbox
  rw [tilingCount_perm (colBoard_nodup a 0 (boardCols a b cells)) hp, tilingCount_transpose]

/-! # Sum of column popcounts equals `cells.length` -/

def sumPopcount (a : Nat) : List Nat → Nat
  | [] => 0
  | col :: rest => popcount a col + sumPopcount a rest

theorem colBoard_length (a : Nat) : ∀ (c0 : Int) (cols : List Nat),
    (colBoard a c0 cols).length = sumPopcount a cols
  | _, [] => rfl
  | c0, col :: rest => by
    simp only [colBoard, List.length_append, colCells_length, sumPopcount]
    rw [colBoard_length a (c0 + 1) rest]

theorem sumPopcount_boardCols {a b : Nat} {cells : List Cell}
    (hn : cells.Nodup) (hbox : InBox (a : Int) (b : Int) cells) :
    sumPopcount a (boardCols a b cells) = cells.length := by
  rw [← colBoard_length a 0 (boardCols a b cells)]
  have hp := (colBoard_boardCols_perm hn hbox).length_eq
  rw [List.length_map] at hp
  exact hp

/-! # Adjacent columns intersect in a connected board -/

theorem cellPath_cross_col : ∀ {path : List Cell} {p q : Cell} {c : Int},
    CellPath path → path.head? = some p → path.getLast? = some q →
    p.2 ≤ c → c + 1 ≤ q.2 →
    ∃ x y, x ∈ path ∧ y ∈ path ∧ x.2 = c ∧ y.2 = c + 1 ∧ x.1 = y.1
  | [], _, _, _, _, hh, _, _, _ => by simp at hh
  | [x], p, q, c, _, hh, hl, h1, h2 => by
    have hp : x = p := by simpa using hh
    have hq : x = q := by simpa using hl
    subst hp; subst hq; omega
  | x :: y :: rest, p, q, c, ⟨hadj, htail⟩, hh, hl, h1, h2 => by
    have hp : x = p := by simpa using hh
    subst hp
    by_cases hy : y.2 ≤ c
    · have hlast : (y :: rest).getLast? = some q := by
        simpa [List.getLast?_cons_cons] using hl
      obtain ⟨u, v, hu, hv, huc, hvc, hrow⟩ := cellPath_cross_col htail rfl hlast hy h2
      exact ⟨u, v, List.mem_cons_of_mem x hu, List.mem_cons_of_mem x hv, huc, hvc, hrow⟩
    · simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      refine ⟨x, y, by simp, by simp, by omega, by omega, by omega⟩

theorem connected_adj_cols_share_row {cells : List Cell} (hne : cells ≠ [])
    (hc : BoardConnected cells) {c : Int}
    (hc1 : minCol cells ≤ c) (hc2 : c + 1 ≤ maxCol cells) :
    ∃ r : Int, (r, c) ∈ cells ∧ (r, c + 1) ∈ cells := by
  obtain ⟨p, hp, hpc⟩ := connected_col_nonempty hne hc hc1 (by omega)
  obtain ⟨q, hq, hqc⟩ := connected_col_nonempty hne hc (by omega) hc2
  obtain ⟨path, hhead, hlast, hmem, hpath⟩ := hc p hp q hq
  obtain ⟨x, y, hx, hy, hxc, hyc, hrow⟩ := cellPath_cross_col (c := c) hpath hhead hlast (by omega) (by omega)
  refine ⟨x.1, ?_, ?_⟩
  · have hxeq : (x.1, c) = x := Prod.ext rfl hxc.symm
    rw [hxeq]; exact hmem x hx
  · have hyeq : (x.1, c + 1) = y := Prod.ext hrow hyc.symm
    rw [hyeq]; exact hmem y hy

/-! # Bijection `horizontalRuns cells = hRightEnds cells` -/

theorem countP_leftCell_eq_rightCell {cells : List Cell} (hn : cells.Nodup) :
    cells.countP (fun p => decide (leftCell p ∈ cells)) =
    cells.countP (fun p => decide (rightCell p ∈ cells)) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  let L := cells.filter (fun p => decide (leftCell p ∈ cells))
  let R := cells.filter (fun p => decide (rightCell p ∈ cells))
  have hLnd : L.Nodup := List.Pairwise.filter _ hn
  have hRnd : R.Nodup := List.Pairwise.filter _ hn
  have hmap_nd : (L.map leftCell).Nodup := nodup_map_of_injective leftCell_injective hLnd
  have hperm : (L.map leftCell).Perm R := by
    apply perm_of_nodup_mem_iff hmap_nd hRnd
    intro q
    rw [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_filter.mp hp with ⟨hp_in, hlp_in⟩
      rw [decide_eq_true_eq] at hlp_in
      refine List.mem_filter.mpr ⟨hlp_in, ?_⟩
      rw [decide_eq_true_eq, right_left]
      exact hp_in
    · intro hq
      rcases List.mem_filter.mp hq with ⟨hq_in, hrq_in⟩
      rw [decide_eq_true_eq] at hrq_in
      refine ⟨rightCell q, List.mem_filter.mpr ⟨hrq_in, ?_⟩, left_right q⟩
      rw [decide_eq_true_eq, left_right]
      exact hq_in
  have hlen := hperm.length_eq
  rw [List.length_map] at hlen
  exact hlen

theorem horizontalRuns_eq_hRightEnds {cells : List Cell} (hn : cells.Nodup) :
    horizontalRuns cells = hRightEnds cells := by
  have h1 := countP_present_absent (fun p => decide (leftCell p ∈ cells)) cells
  have h2 := countP_present_absent (fun p => decide (rightCell p ∈ cells)) cells
  have h3 := countP_leftCell_eq_rightCell hn
  have h1' : cells.countP (fun p => !decide (leftCell p ∈ cells)) = horizontalRuns cells := by
    unfold horizontalRuns
    apply List.countP_congr
    intro p _; by_cases h : leftCell p ∈ cells <;> simp [h]
  have h2' : cells.countP (fun p => !decide (rightCell p ∈ cells)) = hRightEnds cells := by
    unfold hRightEnds
    apply List.countP_congr
    intro p _; by_cases h : rightCell p ∈ cells <;> simp [h]
  omega

/-! # Exact vertical and horizontal excess decomposition of `spentCols` -/

def sumVRuns (a : Nat) : List Nat → Nat
  | [] => 0
  | col :: rest => vRuns a col + sumVRuns a rest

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

theorem sumVCost_add_length (a : Nat) : ∀ {cols : List Nat},
    (∀ col ∈ cols, 0 < col ∧ col < 2 ^ a) →
    sumVCost a cols + cols.length = sumVRuns a cols
  | [], _ => rfl
  | col :: rest, hall => by
    have ⟨hpos, hlt⟩ := hall col (by simp)
    have hvr := vRuns_pos_of_pos hpos hlt
    have ih := sumVCost_add_length a (cols := rest) (fun x hx => hall x (by simp [hx]))
    simp only [sumVCost, vCost, sumVRuns, List.length_cons]
    omega

theorem vRunsAux_eq_countP_colMask {a : Nat} {c : Int} {cells : List Cell}
    (hbox : InBox (a : Int) (b : Int) cells) :
    ∀ {n : Nat}, n ≤ a →
      vRunsAux a (colMask a c cells) n =
      (((List.range n).filter (fun i => bit (colMask a c cells) i)).map
        (fun (i : Nat) => ((i : Int), c))).countP (fun p => decide (upCell p ∉ cells))
  | 0, _ => rfl
  | n + 1, hle => by
    rw [List.range_succ, List.filter_append, List.map_append, List.countP_append]
    rw [← vRunsAux_eq_countP_colMask hbox (n := n) (by omega)]
    simp only [vRunsAux, List.filter_cons, List.filter_nil]
    have hbn : bit (colMask a c cells) n = decide (((n : Int), c) ∈ cells) :=
      bit_colMask (by omega)
    cases h : bit (colMask a c cells) n
    · simp
    · simp only [↓reduceIte, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
        Nat.zero_add, Bool.true_and]
      by_cases hlt : n + 1 < a
      · have hb1 : bit (colMask a c cells) (n + 1) = decide ((((n + 1 : Nat) : Int), c) ∈ cells) :=
          bit_colMask hlt
        have hup : upCell ((n : Int), c) = (((n + 1 : Nat) : Int), c) := by
          apply Prod.ext <;> simp [upCell] <;> omega
        rw [hup, hb1]
        by_cases hm : (((n + 1 : Nat) : Int), c) ∈ cells <;> simp [hlt, hm]
      · have hnot : upCell ((n : Int), c) ∉ cells := by
          intro hm
          have hb := hbox _ hm
          simp only [upCell] at hb
          omega
        simp [hlt, hnot]

theorem sumVRuns_boardCols_aux {a : Nat} {cells : List Cell}
    (hbox : InBox (a : Int) (b : Int) cells) :
    ∀ (k : Nat),
      sumVRuns a ((List.range k).map (fun (j : Nat) => colMask a (j : Int) cells)) =
      ((colBoard a 0 ((List.range k).map (fun (j : Nat) => colMask a (j : Int) cells))).map transposeCell).countP
        (fun p => decide (upCell p ∉ cells)) := by
  intro k
  -- Prove for general starting column `c0` over `List.range` shifted by `c0`
  have hgen : ∀ (c0 : Int) (cols : List Nat),
      (∀ (j : Nat) (hj : j < cols.length), cols[j]'hj = colMask a (c0 + (j : Int)) cells) →
      sumVRuns a cols =
      ((colBoard a c0 cols).map transposeCell).countP (fun p => decide (upCell p ∉ cells)) := by
    intro c0 cols
    induction cols generalizing c0 with
    | nil => intro _; rfl
    | cons col rest ih =>
      intro hall
      have hcol : col = colMask a c0 cells := by
        simpa using hall 0 (by simp)
      have hrest : ∀ (j : Nat) (hj : j < rest.length),
          rest[j]'hj = colMask a (c0 + 1 + (j : Int)) cells := by
        intro j hj
        have h1 := hall (j + 1) (by simp [hj])
        simp only [List.getElem_cons_succ] at h1
        have hcast : c0 + ((j + 1 : Nat) : Int) = c0 + 1 + (j : Int) := by omega
        rwa [hcast] at h1
      simp only [sumVRuns, colBoard, List.map_append, List.countP_append]
      rw [ih (c0 + 1) hrest, hcol]
      congr 1
      have hmap : (colCells a c0 (colMask a c0 cells)).map transposeCell =
          ((List.range a).filter (fun i => bit (colMask a c0 cells) i)).map
            (fun (i : Nat) => ((i : Int), c0)) := by
        unfold colCells
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp [transposeCell]
      rw [hmap]
      exact vRunsAux_eq_countP_colMask hbox (Nat.le_refl a)
  apply hgen 0
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  simp [hj]

theorem sumVRuns_boardCols {a b : Nat} {cells : List Cell}
    (hn : cells.Nodup) (hbox : InBox (a : Int) (b : Int) cells) :
    sumVRuns a (boardCols a b cells) = vUpEnds cells := by
  unfold boardCols
  rw [sumVRuns_boardCols_aux hbox b]
  have hp : ((colBoard a 0 (boardCols a b cells)).map transposeCell).Perm cells := by
    have h1 := (colBoard_boardCols_perm hn hbox).map transposeCell
    have h2 : (cells.map transposeCell).map transposeCell = cells := by
      rw [List.map_map]
      have hid : transposeCell ∘ transposeCell = id := by
        funext p; apply Prod.ext <;> rfl
      rw [hid, List.map_id]
    rwa [h2] at h1
  exact List.Perm.countP_eq _ hp

/-! ## Horizontal runs per row -/

def rowStarts (i : Nat) : Bool → List Nat → Nat
  | _, [] => 0
  | prevB, col :: rest =>
    (if bit col i && !prevB then 1 else 0) + rowStarts i (bit col i) rest

def rowHExtra (i : Nat) : Bool → Bool → List Nat → Nat
  | _, _, [] => 0
  | prevB, seenB, col :: rest =>
    (if bit col i && !prevB && seenB then 1 else 0) +
    rowHExtra i (bit col i) (seenB || bit col i) rest

theorem rowHExtra_of_seen_true (i : Nat) : ∀ (prevB : Bool) (cols : List Nat),
    rowHExtra i prevB true cols = rowStarts i prevB cols
  | _, [] => rfl
  | prevB, col :: rest => by
    simp only [rowHExtra, rowStarts, Bool.and_true, Bool.true_or]
    rw [rowHExtra_of_seen_true i (bit col i) rest]

theorem rowHExtra_add_one_of_hit (i : Nat) : ∀ {cols : List Nat},
    (∃ col ∈ cols, bit col i = true) →
    rowHExtra i false false cols + 1 = rowStarts i false cols
  | [], ⟨_, hm, _⟩ => by simp at hm
  | col :: rest, hhit => by
    simp only [rowHExtra, rowStarts, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_or]
    cases hb : bit col i
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hhit' : ∃ c ∈ rest, bit c i = true := by
        rcases hhit with ⟨c, hc, hbc⟩
        rcases List.mem_cons.mp hc with rfl | hcr
        · rw [hb] at hbc; exact absurd hbc (by decide)
        · exact ⟨c, hcr, hbc⟩
      exact rowHExtra_add_one_of_hit i hhit'
    · simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      rw [rowHExtra_of_seen_true i true rest]
      omega

def sumRowHExtraAux (prev seen : Nat) (cols : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sumRowHExtraAux prev seen cols i + rowHExtra i (bit prev i) (bit seen i) cols

def sumRowStartsAux (prev : Nat) (cols : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sumRowStartsAux prev cols i + rowStarts i (bit prev i) cols

theorem sumHExtra_eq_sumRowHExtraAux (a : Nat) : ∀ (prev seen : Nat) (cols : List Nat),
    sumHExtra a prev seen cols = sumRowHExtraAux prev seen cols a := by
  have hone : ∀ (n prev seen col : Nat) (rest : List Nat),
      hExtraAux prev seen col n + sumRowHExtraAux col (seen ||| col) rest n =
      sumRowHExtraAux prev seen (col :: rest) n := by
    intro n prev seen col rest
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [hExtraAux, sumRowHExtraAux, rowHExtra, bit_lor]
      omega
  intro prev seen cols
  induction cols generalizing prev seen with
  | nil =>
    have hz : ∀ n, sumRowHExtraAux prev seen [] n = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => simp [sumRowHExtraAux, rowHExtra, ih]
    rw [hz]; rfl
  | cons col rest ih =>
    simp only [sumHExtra, hExtra]
    rw [ih col (seen ||| col), hone a prev seen col rest]

theorem sumRowHExtraAux_add_eq_sumRowStartsAux {cols : List Nat} :
    ∀ {n : Nat}, (∀ i < n, ∃ col ∈ cols, bit col i = true) →
      sumRowHExtraAux 0 0 cols n + n = sumRowStartsAux 0 cols n
  | 0, _ => rfl
  | n + 1, hall => by
    simp only [sumRowHExtraAux, sumRowStartsAux, bit_zero]
    have ih := sumRowHExtraAux_add_eq_sumRowStartsAux (n := n) (fun i hi => hall i (by omega))
    have hn := rowHExtra_add_one_of_hit n (hall n (by omega))
    omega

def hStartsAux (prev col : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => hStartsAux prev col i + (if bit col i && !bit prev i then 1 else 0)

def sumHStarts (a : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | prev, col :: rest => hStartsAux prev col a + sumHStarts a col rest

theorem sumHStarts_eq_sumRowStartsAux (a : Nat) : ∀ (prev : Nat) (cols : List Nat),
    sumHStarts a prev cols = sumRowStartsAux prev cols a := by
  have hone : ∀ (n prev col : Nat) (rest : List Nat),
      hStartsAux prev col n + sumRowStartsAux col rest n =
      sumRowStartsAux prev (col :: rest) n := by
    intro n prev col rest
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [hStartsAux, sumRowStartsAux, rowStarts]
      omega
  intro prev cols
  induction cols generalizing prev with
  | nil =>
    have hz : ∀ n, sumRowStartsAux prev [] n = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => simp [sumRowStartsAux, rowStarts, ih]
    rw [hz]; rfl
  | cons col rest ih =>
    simp only [sumHStarts]
    rw [ih col, hone a prev col rest]

theorem hStartsAux_eq_countP_colMask {a : Nat} {c : Int} {prev : Nat} {cells : List Cell}
    (hprev : ∀ i < a, bit prev i = decide (((i : Int), c - 1) ∈ cells)) :
    ∀ {n : Nat}, n ≤ a →
      hStartsAux prev (colMask a c cells) n =
      (((List.range n).filter (fun i => bit (colMask a c cells) i)).map
        (fun (i : Nat) => ((i : Int), c))).countP (fun p => decide (leftCell p ∉ cells))
  | 0, _ => rfl
  | n + 1, hle => by
    rw [List.range_succ, List.filter_append, List.map_append, List.countP_append]
    rw [← hStartsAux_eq_countP_colMask hprev (n := n) (by omega)]
    simp only [hStartsAux, List.filter_cons, List.filter_nil]
    cases h : bit (colMask a c cells) n
    · simp
    · simp only [↓reduceIte, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
        Nat.zero_add, Bool.true_and]
      rw [hprev n (by omega)]
      have hl : leftCell ((n : Int), c) = ((n : Int), c - 1) := rfl
      rw [hl]
      by_cases hm : ((n : Int), c - 1) ∈ cells <;> simp [hm]

theorem sumHStarts_boardCols {a b : Nat} {cells : List Cell}
    (hn : cells.Nodup) (hbox : InBox (a : Int) (b : Int) cells) :
    sumHStarts a 0 (boardCols a b cells) = horizontalRuns cells := by
  have hgen : ∀ (c0 : Int) (prev : Nat) (cols : List Nat),
      (∀ i < a, bit prev i = decide (((i : Int), c0 - 1) ∈ cells)) →
      (∀ (j : Nat) (hj : j < cols.length), cols[j]'hj = colMask a (c0 + (j : Int)) cells) →
      sumHStarts a prev cols =
      ((colBoard a c0 cols).map transposeCell).countP (fun p => decide (leftCell p ∉ cells)) := by
    intro c0 prev cols
    induction cols generalizing c0 prev with
    | nil => intro _ _; rfl
    | cons col rest ih =>
      intro hprev hall
      have hcol : col = colMask a c0 cells := by
        simpa using hall 0 (by simp)
      have hrest : ∀ (j : Nat) (hj : j < rest.length),
          rest[j]'hj = colMask a (c0 + 1 + (j : Int)) cells := by
        intro j hj
        have h1 := hall (j + 1) (by simp [hj])
        simp only [List.getElem_cons_succ] at h1
        have hcast : c0 + ((j + 1 : Nat) : Int) = c0 + 1 + (j : Int) := by omega
        rwa [hcast] at h1
      have hprev_next : ∀ i < a, bit col i = decide (((i : Int), (c0 + 1) - 1) ∈ cells) := by
        intro i hi
        rw [hcol, bit_colMask hi]
        have hc : (c0 + 1) - 1 = c0 := by omega
        rw [hc]
      simp only [sumHStarts, colBoard, List.map_append, List.countP_append]
      rw [ih (c0 + 1) col hprev_next hrest, hcol]
      congr 1
      have hmap : (colCells a c0 (colMask a c0 cells)).map transposeCell =
          ((List.range a).filter (fun i => bit (colMask a c0 cells) i)).map
            (fun (i : Nat) => ((i : Int), c0)) := by
        unfold colCells
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp [transposeCell]
      rw [hmap]
      exact hStartsAux_eq_countP_colMask hprev (Nat.le_refl a)
  have hprev0 : ∀ i < a, bit 0 i = decide (((i : Int), (0 : Int) - 1) ∈ cells) := by
    intro i _
    rw [bit_zero]
    have hnot : ((i : Int), (0 : Int) - 1) ∉ cells := by
      intro hm
      have hb := hbox _ hm
      omega
    rw [decide_eq_false hnot]
  have hall0 : ∀ (j : Nat) (hj : j < (boardCols a b cells).length),
      (boardCols a b cells)[j]'hj = colMask a (0 + (j : Int)) cells := by
    intro j hj
    simp only [boardCols, List.length_map, List.length_range] at hj
    simp [boardCols, hj]
  rw [hgen 0 0 (boardCols a b cells) hprev0 hall0]
  have hp : ((colBoard a 0 (boardCols a b cells)).map transposeCell).Perm cells := by
    have h1 := (colBoard_boardCols_perm hn hbox).map transposeCell
    have h2 : (cells.map transposeCell).map transposeCell = cells := by
      rw [List.map_map]
      have hid : transposeCell ∘ transposeCell = id := by
        funext p; apply Prod.ext <;> rfl
      rw [hid, List.map_id]
    rwa [h2] at h1
  exact List.Perm.countP_eq _ hp

/-! # Combined geometric specification of `boardCols a b cells` -/

def AdjColsIntersect : List Nat → Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: rest => (0 < (c1 &&& c2)) ∧ AdjColsIntersect (c2 :: rest)

theorem adjColsIntersect_of_getElem : ∀ {cols : List Nat},
    (∀ (j : Nat) (hj : j + 1 < cols.length),
      0 < (cols[j]'(by omega) &&& cols[j + 1]'hj)) →
    AdjColsIntersect cols
  | [], _ => trivial
  | [_], _ => trivial
  | c1 :: c2 :: rest, h => by
    refine ⟨by simpa using h 0 (by simp), ?_⟩
    apply adjColsIntersect_of_getElem
    intro j hj
    simpa using h (j + 1) (by simp at hj ⊢; omega)

structure BoardColsSpec (a b : Nat) (cells : List Cell) (cols : List Nat) : Prop where
  len : cols.length = b
  bounds : ∀ col ∈ cols, 0 < col ∧ col < 2 ^ a
  pop_sum : sumPopcount a cols = 32
  all_rows : ∀ i < a, ∃ col ∈ cols, bit col i = true
  adj_inter : AdjColsIntersect cols
  spent_le : spentCols a 0 0 cols ≤ 17 - a - b
  tiling_eq : TilingCount (colBoard a 0 cols) = TilingCount cells

theorem boardCols_spec {a b : Nat} {cells : List Cell}
    (hsum : a + b ≤ 17)
    (hn : cells.Nodup) (hc : BoardConnected cells) (hlen : cells.length = 32)
    (htrue : InTrueBox (a : Int) (b : Int) cells) (hedge : 47 ≤ edgeCount cells) :
    BoardColsSpec a b cells (boardCols a b cells) := by
  have hbox : InBox (a : Int) (b : Int) cells := inBox_of_inTrueBox htrue
  rcases htrue with ⟨hne, hminR, hmaxR, hminC, hmaxC⟩
  have hbounds : ∀ col ∈ boardCols a b cells, 0 < col ∧ col < 2 ^ a := by
    intro col hcol
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hcol
    have hjlt : j < b := List.mem_range.mp hj
    refine ⟨?_, colMask_lt a (j : Int) cells⟩
    obtain ⟨p, hp, hpc⟩ := connected_col_nonempty hne hc (c := (j : Int)) (by omega) (by omega)
    have hpb := hbox p hp
    let i := p.1.toNat
    have hi_eq : (i : Int) = p.1 := Int.toNat_of_nonneg hpb.1
    have hi : i < a := by omega
    have hbi : bit (colMask a (j : Int) cells) i = true := by
      rw [bit_colMask hi, decide_eq_true_eq]
      have hpeq : ((i : Int), (j : Int)) = p := Prod.ext hi_eq hpc.symm
      rwa [hpeq]
    have hne0 := ne_zero_of_bit_true hbi
    omega
  have hall_rows : ∀ i < a, ∃ col ∈ boardCols a b cells, bit col i = true := by
    intro i hi
    obtain ⟨p, hp, hpr⟩ := connected_row_nonempty hne hc (r := (i : Int)) (by omega) (by omega)
    have hpb := hbox p hp
    let j := p.2.toNat
    have hj_eq : (j : Int) = p.2 := Int.toNat_of_nonneg hpb.2.2.1
    have hj : j < b := by omega
    refine ⟨colMask a (j : Int) cells, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
    rw [bit_colMask hi, decide_eq_true_eq]
    have hpeq : ((i : Int), (j : Int)) = p := Prod.ext hpr.symm hj_eq
    rwa [hpeq]
  have hadj : AdjColsIntersect (boardCols a b cells) := by
    apply adjColsIntersect_of_getElem
    intro j hj
    simp only [boardCols, List.length_map, List.length_range] at hj
    obtain ⟨r, hr1, hr2⟩ := connected_adj_cols_share_row hne hc (c := (j : Int))
      (by omega) (by omega)
    have hrb := hbox (r, (j : Int)) hr1
    let i := r.toNat
    have hi_eq : (i : Int) = r := Int.toNat_of_nonneg hrb.1
    have hi : i < a := by omega
    have hget1 : (boardCols a b cells)[j]'(by simp [boardCols]; omega) = colMask a (j : Int) cells := by
      simp [boardCols]
    have hget2 : (boardCols a b cells)[j + 1]'(by simp [boardCols]; omega) =
        colMask a (((j + 1 : Nat) : Int)) cells := by
      simp [boardCols]
    rw [hget1, hget2]
    have hb1 : bit (colMask a (j : Int) cells) i = true := by
      rw [bit_colMask hi, decide_eq_true_eq, hi_eq]; exact hr1
    have hb2 : bit (colMask a ((j + 1 : Nat) : Int) cells) i = true := by
      rw [bit_colMask hi, decide_eq_true_eq, hi_eq]
      have hc1 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rwa [hc1]
    have hband : bit (colMask a (j : Int) cells &&& colMask a ((j + 1 : Nat) : Int) cells) i = true := by
      rw [bit_land, hb1, hb2]; rfl
    have hne0 := ne_zero_of_bit_true hband
    omega
  have hspent : spentCols a 0 0 (boardCols a b cells) ≤ 17 - a - b := by
    rw [spentCols_eq]
    have hv := sumVCost_add_length a hbounds
    rw [boardCols_length, sumVRuns_boardCols hn hbox] at hv
    have hh1 := sumHExtra_eq_sumRowHExtraAux a 0 0 (boardCols a b cells)
    have hh2 := sumRowHExtraAux_add_eq_sumRowStartsAux (n := a) hall_rows
    have hh3 := sumHStarts_eq_sumRowStartsAux a 0 (boardCols a b cells)
    have hh4 := sumHStarts_boardCols hn hbox
    have hh5 := horizontalRuns_eq_hRightEnds hn
    have hperim := perimeter_sigma_32 hlen
    have hbr : bboxRows cells = (a : Int) := by
      rw [bboxRows_of_ne_nil hne, hminR, hmaxR]; omega
    have hbc : bboxCols cells = (b : Int) := by
      rw [bboxCols_of_ne_nil hne, hminC, hmaxC]; omega
    have hsum_ab := bboxShort_add_bboxLong cells
    unfold sigma hExcess vExcess at hperim
    omega
  refine ⟨boardCols_length a b cells, hbounds, ?_, hall_rows, hadj, hspent,
    tilingCount_colBoard_boardCols hn hbox⟩
  rw [sumPopcount_boardCols hn hbox, hlen]

end PhaseDSwar
