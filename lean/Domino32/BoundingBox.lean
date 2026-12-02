import Domino32.Invariance
import Domino32.ThreeRow

namespace Domino32

/-! # Real bounding box of a finite board -/

def listMinInt : List Int → Int
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (listMinInt (y :: rest))

def listMaxInt : List Int → Int
  | [] => 0
  | [x] => x
  | x :: y :: rest => max x (listMaxInt (y :: rest))

theorem listMinInt_mem : ∀ {l : List Int}, l ≠ [] → listMinInt l ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp [listMinInt]
  | x :: y :: rest, _ => by
    have ih := listMinInt_mem (l := y :: rest) (by simp)
    simp only [listMinInt]
    by_cases h : x ≤ listMinInt (y :: rest)
    · rw [Int.min_eq_left h]; simp
    · have h' : listMinInt (y :: rest) ≤ x := by omega
      rw [Int.min_eq_right h']
      exact List.mem_cons_of_mem x ih

theorem listMinInt_le : ∀ {l : List Int} {x : Int}, x ∈ l → listMinInt l ≤ x
  | [], _, hx => by simp at hx
  | [a], x, hx => by
    have : x = a := by simpa using hx
    subst this; simp [listMinInt]
  | a :: b :: rest, x, hx => by
    simp only [listMinInt]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (listMinInt_le hx)

theorem listMaxInt_mem : ∀ {l : List Int}, l ≠ [] → listMaxInt l ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp [listMaxInt]
  | x :: y :: rest, _ => by
    have ih := listMaxInt_mem (l := y :: rest) (by simp)
    simp only [listMaxInt]
    by_cases h : x ≤ listMaxInt (y :: rest)
    · rw [Int.max_eq_right h]
      exact List.mem_cons_of_mem x ih
    · have h' : listMaxInt (y :: rest) ≤ x := by omega
      rw [Int.max_eq_left h']; simp

theorem le_listMaxInt : ∀ {l : List Int} {x : Int}, x ∈ l → x ≤ listMaxInt l
  | [], _, hx => by simp at hx
  | [a], x, hx => by
    have : x = a := by simpa using hx
    subst this; simp [listMaxInt]
  | a :: b :: rest, x, hx => by
    simp only [listMaxInt]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Int.le_max_left _ _
    · exact Int.le_trans (le_listMaxInt hx) (Int.le_max_right _ _)

def minRow (cells : List Cell) : Int := listMinInt (cells.map Cell.row)
def maxRow (cells : List Cell) : Int := listMaxInt (cells.map Cell.row)
def minCol (cells : List Cell) : Int := listMinInt (cells.map Cell.col)
def maxCol (cells : List Cell) : Int := listMaxInt (cells.map Cell.col)

def bboxRows (cells : List Cell) : Int :=
  if cells = [] then 0 else maxRow cells - minRow cells + 1

def bboxCols (cells : List Cell) : Int :=
  if cells = [] then 0 else maxCol cells - minCol cells + 1

def bboxShort (cells : List Cell) : Int := min (bboxRows cells) (bboxCols cells)
def bboxLong (cells : List Cell) : Int := max (bboxRows cells) (bboxCols cells)

theorem minRow_le {cells : List Cell} {p : Cell} (hp : p ∈ cells) :
    minRow cells ≤ p.1 :=
  listMinInt_le (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem le_maxRow {cells : List Cell} {p : Cell} (hp : p ∈ cells) :
    p.1 ≤ maxRow cells :=
  le_listMaxInt (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem minCol_le {cells : List Cell} {p : Cell} (hp : p ∈ cells) :
    minCol cells ≤ p.2 :=
  listMinInt_le (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem le_maxCol {cells : List Cell} {p : Cell} (hp : p ∈ cells) :
    p.2 ≤ maxCol cells :=
  le_listMaxInt (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem exists_minRow {cells : List Cell} (hne : cells ≠ []) :
    ∃ p ∈ cells, p.1 = minRow cells := by
  have hm : (cells.map Cell.row) ≠ [] := by simp [hne]
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (listMinInt_mem hm)
  exact ⟨p, hp, hpe⟩

theorem exists_maxRow {cells : List Cell} (hne : cells ≠ []) :
    ∃ p ∈ cells, p.1 = maxRow cells := by
  have hm : (cells.map Cell.row) ≠ [] := by simp [hne]
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (listMaxInt_mem hm)
  exact ⟨p, hp, hpe⟩

theorem exists_minCol {cells : List Cell} (hne : cells ≠ []) :
    ∃ p ∈ cells, p.2 = minCol cells := by
  have hm : (cells.map Cell.col) ≠ [] := by simp [hne]
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (listMinInt_mem hm)
  exact ⟨p, hp, hpe⟩

theorem exists_maxCol {cells : List Cell} (hne : cells ≠ []) :
    ∃ p ∈ cells, p.2 = maxCol cells := by
  have hm : (cells.map Cell.col) ≠ [] := by simp [hne]
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (listMaxInt_mem hm)
  exact ⟨p, hp, hpe⟩

theorem minRow_le_maxRow {cells : List Cell} (hne : cells ≠ []) :
    minRow cells ≤ maxRow cells := by
  obtain ⟨p, hp, _⟩ := exists_minRow hne
  exact Int.le_trans (minRow_le hp) (le_maxRow hp)

theorem minCol_le_maxCol {cells : List Cell} (hne : cells ≠ []) :
    minCol cells ≤ maxCol cells := by
  obtain ⟨p, hp, _⟩ := exists_minCol hne
  exact Int.le_trans (minCol_le hp) (le_maxCol hp)

theorem bboxRows_of_ne_nil {cells : List Cell} (hne : cells ≠ []) :
    bboxRows cells = maxRow cells - minRow cells + 1 := by
  simp [bboxRows, hne]

theorem bboxCols_of_ne_nil {cells : List Cell} (hne : cells ≠ []) :
    bboxCols cells = maxCol cells - minCol cells + 1 := by
  simp [bboxCols, hne]

theorem bboxRows_pos {cells : List Cell} (hne : cells ≠ []) : 1 ≤ bboxRows cells := by
  rw [bboxRows_of_ne_nil hne]
  have := minRow_le_maxRow hne
  omega

theorem bboxCols_pos {cells : List Cell} (hne : cells ≠ []) : 1 ≤ bboxCols cells := by
  rw [bboxCols_of_ne_nil hne]
  have := minCol_le_maxCol hne
  omega

theorem bboxShort_le_bboxLong (cells : List Cell) : bboxShort cells ≤ bboxLong cells := by
  unfold bboxShort bboxLong
  exact Int.le_trans (Int.min_le_left _ _) (Int.le_max_left _ _)

theorem bboxShort_add_bboxLong (cells : List Cell) :
    bboxShort cells + bboxLong cells = bboxRows cells + bboxCols cells := by
  unfold bboxShort bboxLong
  by_cases h : bboxRows cells ≤ bboxCols cells
  · rw [Int.min_eq_left h, Int.max_eq_right h]
  · have h' : bboxCols cells ≤ bboxRows cells := by omega
    rw [Int.min_eq_right h', Int.max_eq_left h']
    omega

theorem bboxShort_mul_bboxLong (cells : List Cell) :
    bboxShort cells * bboxLong cells = bboxRows cells * bboxCols cells := by
  unfold bboxShort bboxLong
  by_cases h : bboxRows cells ≤ bboxCols cells
  · rw [Int.min_eq_left h, Int.max_eq_right h]
  · have h' : bboxCols cells ≤ bboxRows cells := by omega
    rw [Int.min_eq_right h', Int.max_eq_left h', Int.mul_comm]

/-! # Bounding-box area bound -/

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, ht⟩
    have ha₂ : a ∈ l₂ := hsub a (by simp)
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha₂
    have hlen : l₂.length = (l₂.erase a).length + 1 := by
      simpa using hperm.length_eq
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have := ih ht hsub'
    simp only [List.length_cons]
    omega

def rectCells (r0 : Int) (nr : Nat) (c0 : Int) (nc : Nat) : List Cell :=
  (List.range nr).flatMap (fun (dr : Nat) =>
    (List.range nc).map (fun (dc : Nat) => (r0 + (dr : Int), c0 + (dc : Int))))

theorem rectCells_length (r0 : Int) (nr : Nat) (c0 : Int) (nc : Nat) :
    (rectCells r0 nr c0 nc).length = nr * nc := by
  unfold rectCells
  have h : ∀ (l : List Nat),
      (l.flatMap (fun (dr : Nat) =>
        (List.range nc).map (fun (dc : Nat) => (r0 + (dr : Int), c0 + (dc : Int))))).length =
        l.length * nc := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [h, List.length_range]

theorem mem_rectCells {r0 c0 : Int} {nr nc : Nat} {p : Cell}
    (hr1 : r0 ≤ p.1) (hr2 : p.1 < r0 + (nr : Int))
    (hc1 : c0 ≤ p.2) (hc2 : p.2 < c0 + (nc : Int)) :
    p ∈ rectCells r0 nr c0 nc := by
  unfold rectCells
  apply List.mem_flatMap.mpr
  refine ⟨(p.1 - r0).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨(p.2 - c0).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply Prod.ext <;> dsimp only <;> omega

theorem length_le_bbox_area {cells : List Cell} (hn : cells.Nodup) :
    (cells.length : Int) ≤ bboxRows cells * bboxCols cells := by
  by_cases hne : cells = []
  · subst hne; simp [bboxRows, bboxCols]
  · have hrpos := bboxRows_pos hne
    have hcpos := bboxCols_pos hne
    have hr_eq := bboxRows_of_ne_nil hne
    have hc_eq := bboxCols_of_ne_nil hne
    let nr := (bboxRows cells).toNat
    let nc := (bboxCols cells).toNat
    have hnr : (nr : Int) = bboxRows cells := Int.toNat_of_nonneg (by omega)
    have hnc : (nc : Int) = bboxCols cells := Int.toNat_of_nonneg (by omega)
    have hsub : ∀ p ∈ cells, p ∈ rectCells (minRow cells) nr (minCol cells) nc := by
      intro p hp
      have h1 := minRow_le hp
      have h2 := le_maxRow hp
      have h3 := minCol_le hp
      have h4 := le_maxCol hp
      exact mem_rectCells h1 (by omega) h3 (by omega)
    have hle := length_le_of_nodup_subset hn hsub
    rw [rectCells_length] at hle
    have hcast : (cells.length : Int) ≤ (nr : Int) * (nc : Int) := by
      exact_mod_cast hle
    rw [hnr, hnc] at hcast
    exact hcast

theorem length_le_bboxShort_mul_bboxLong {cells : List Cell} (hn : cells.Nodup) :
    (cells.length : Int) ≤ bboxShort cells * bboxLong cells := by
  rw [bboxShort_mul_bboxLong]
  exact length_le_bbox_area hn

/-! # Canonical bounding-box normalization -/

def InBox (a b : Int) (cells : List Cell) : Prop :=
  ∀ p ∈ cells, 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

def InTrueBox (a b : Int) (cells : List Cell) : Prop :=
  cells ≠ [] ∧
  minRow cells = 0 ∧ maxRow cells = a - 1 ∧
  minCol cells = 0 ∧ maxCol cells = b - 1

theorem inBox_of_inTrueBox {a b : Int} {cells : List Cell} (h : InTrueBox a b cells) :
    InBox a b cells := by
  intro p hp
  have h1 := minRow_le hp
  have h2 := le_maxRow hp
  have h3 := minCol_le hp
  have h4 := le_maxCol hp
  rcases h with ⟨_, hr0, hr1, hc0, hc1⟩
  omega

theorem listMinInt_perm_eq {l₁ l₂ : List Int} (hp : l₁.Perm l₂) :
    listMinInt l₁ = listMinInt l₂ := by
  by_cases h1 : l₁ = []
  · subst h1
    have h2 : l₂ = [] := List.Perm.eq_nil hp.symm
    subst h2; rfl
  · have h2 : l₂ ≠ [] := fun he => h1 (List.Perm.eq_nil (he ▸ hp))
    have hle1 : listMinInt l₁ ≤ listMinInt l₂ :=
      listMinInt_le (hp.mem_iff.mpr (listMinInt_mem h2))
    have hle2 : listMinInt l₂ ≤ listMinInt l₁ :=
      listMinInt_le (hp.mem_iff.mp (listMinInt_mem h1))
    omega

theorem listMaxInt_perm_eq {l₁ l₂ : List Int} (hp : l₁.Perm l₂) :
    listMaxInt l₁ = listMaxInt l₂ := by
  by_cases h1 : l₁ = []
  · subst h1
    have h2 : l₂ = [] := List.Perm.eq_nil hp.symm
    subst h2; rfl
  · have h2 : l₂ ≠ [] := fun he => h1 (List.Perm.eq_nil (he ▸ hp))
    have hle1 : listMaxInt l₁ ≤ listMaxInt l₂ :=
      le_listMaxInt (hp.mem_iff.mp (listMaxInt_mem h1))
    have hle2 : listMaxInt l₂ ≤ listMaxInt l₁ :=
      le_listMaxInt (hp.mem_iff.mpr (listMaxInt_mem h2))
    omega

theorem minRow_perm_eq {c₁ c₂ : List Cell} (hp : c₁.Perm c₂) : minRow c₁ = minRow c₂ :=
  listMinInt_perm_eq (hp.map Cell.row)

theorem maxRow_perm_eq {c₁ c₂ : List Cell} (hp : c₁.Perm c₂) : maxRow c₁ = maxRow c₂ :=
  listMaxInt_perm_eq (hp.map Cell.row)

theorem minCol_perm_eq {c₁ c₂ : List Cell} (hp : c₁.Perm c₂) : minCol c₁ = minCol c₂ :=
  listMinInt_perm_eq (hp.map Cell.col)

theorem maxCol_perm_eq {c₁ c₂ : List Cell} (hp : c₁.Perm c₂) : maxCol c₁ = maxCol c₂ :=
  listMaxInt_perm_eq (hp.map Cell.col)

theorem minRow_eq_of_bounds {cells : List Cell} {m : Int}
    (hex : ∃ p ∈ cells, p.1 = m) (hle : ∀ p ∈ cells, m ≤ p.1) : minRow cells = m := by
  obtain ⟨p, hp, rfl⟩ := hex
  have h1 := minRow_le hp
  have hne : cells ≠ [] := fun h => by subst h; simp at hp
  obtain ⟨q, hq, hqm⟩ := exists_minRow hne
  have h2 := hle q hq
  omega

theorem maxRow_eq_of_bounds {cells : List Cell} {m : Int}
    (hex : ∃ p ∈ cells, p.1 = m) (hle : ∀ p ∈ cells, p.1 ≤ m) : maxRow cells = m := by
  obtain ⟨p, hp, rfl⟩ := hex
  have h1 := le_maxRow hp
  have hne : cells ≠ [] := fun h => by subst h; simp at hp
  obtain ⟨q, hq, hqm⟩ := exists_maxRow hne
  have h2 := hle q hq
  omega

theorem minCol_eq_of_bounds {cells : List Cell} {m : Int}
    (hex : ∃ p ∈ cells, p.2 = m) (hle : ∀ p ∈ cells, m ≤ p.2) : minCol cells = m := by
  obtain ⟨p, hp, rfl⟩ := hex
  have h1 := minCol_le hp
  have hne : cells ≠ [] := fun h => by subst h; simp at hp
  obtain ⟨q, hq, hqm⟩ := exists_minCol hne
  have h2 := hle q hq
  omega

theorem maxCol_eq_of_bounds {cells : List Cell} {m : Int}
    (hex : ∃ p ∈ cells, p.2 = m) (hle : ∀ p ∈ cells, p.2 ≤ m) : maxCol cells = m := by
  obtain ⟨p, hp, rfl⟩ := hex
  have h1 := le_maxCol hp
  have hne : cells ≠ [] := fun h => by subst h; simp at hp
  obtain ⟨q, hq, hqm⟩ := exists_maxCol hne
  have h2 := hle q hq
  omega

/-- Normalize a board by translating its bounding box to `(0, 0)`, transposing if
    `bboxCols < bboxRows` so that rows ≤ cols, and sorting into canonical order. -/
def normalizeToBox (cells : List Cell) : List Cell :=
  let shifted := cells.map (translateCell (-minRow cells, -minCol cells))
  if bboxRows cells ≤ bboxCols cells then
    sortCells shifted
  else
    sortCells (shifted.map transposeCell)

theorem normalizeToBox_sorted {cells : List Cell} (hn : cells.Nodup) :
    (normalizeToBox cells).Pairwise (fun a b => cellLt a b = true) := by
  unfold normalizeToBox
  have hn_shift : (cells.map (translateCell (-minRow cells, -minCol cells))).Nodup :=
    nodup_map_of_injective (translateCell_injective _) hn
  split
  · exact sortCells_sorted hn_shift
  · exact sortCells_sorted (nodup_map_of_injective transposeCell_injective hn_shift)

theorem normalizeToBox_length (cells : List Cell) :
    (normalizeToBox cells).length = cells.length := by
  unfold normalizeToBox
  split <;> simp [sortCells_length]

theorem normalizeToBox_tilingCount {cells : List Cell} (hn : cells.Nodup) :
    TilingCount (normalizeToBox cells) = TilingCount cells := by
  unfold normalizeToBox
  have hn_shift : (cells.map (translateCell (-minRow cells, -minCol cells))).Nodup :=
    nodup_map_of_injective (translateCell_injective _) hn
  split
  · exact tilingCount_sortCells_translate _ hn
  · rw [tilingCount_sortCells_transpose hn_shift, tilingCount_translate]

theorem normalizeToBox_connected {cells : List Cell} (hc : BoardConnected cells) :
    BoardConnected (normalizeToBox cells) := by
  unfold normalizeToBox
  split
  · exact boardConnected_sortCells_map (adjacent_translateCell _) hc
  · exact boardConnected_sortCells_map adjacent_transposeCell
      (boardConnected_map (adjacent_translateCell _) hc)

theorem normalizeToBox_inTrueBox {cells : List Cell} (hne : cells ≠ []) :
    InTrueBox (bboxShort cells) (bboxLong cells) (normalizeToBox cells) := by
  unfold normalizeToBox
  let d : Cell := (-minRow cells, -minCol cells)
  let shifted := cells.map (translateCell d)
  change InTrueBox (bboxShort cells) (bboxLong cells)
    (if bboxRows cells ≤ bboxCols cells then sortCells shifted else sortCells (shifted.map transposeCell))
  have hne_shift : shifted ≠ [] := by simp [shifted, hne]
  have hshift_r0 : minRow shifted = 0 := by
    apply minRow_eq_of_bounds
    · obtain ⟨p, hp, hpm⟩ := exists_minRow hne
      exact ⟨translateCell d p, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp only [translateCell, d, hpm]; omega⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := minRow_le hp
      simp only [translateCell, d]; omega
  have hshift_r1 : maxRow shifted = bboxRows cells - 1 := by
    rw [bboxRows_of_ne_nil hne]
    apply maxRow_eq_of_bounds
    · obtain ⟨p, hp, hpm⟩ := exists_maxRow hne
      exact ⟨translateCell d p, List.mem_map.mpr ⟨p, hp, rfl⟩,
        by simp only [translateCell, d, hpm]; omega⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := le_maxRow hp
      simp only [translateCell, d]; omega
  have hshift_c0 : minCol shifted = 0 := by
    apply minCol_eq_of_bounds
    · obtain ⟨p, hp, hpm⟩ := exists_minCol hne
      exact ⟨translateCell d p, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp only [translateCell, d, hpm]; omega⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := minCol_le hp
      simp only [translateCell, d]; omega
  have hshift_c1 : maxCol shifted = bboxCols cells - 1 := by
    rw [bboxCols_of_ne_nil hne]
    apply maxCol_eq_of_bounds
    · obtain ⟨p, hp, hpm⟩ := exists_maxCol hne
      exact ⟨translateCell d p, List.mem_map.mpr ⟨p, hp, rfl⟩,
        by simp only [translateCell, d, hpm]; omega⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := le_maxCol hp
      simp only [translateCell, d]; omega
  split
  · rename_i hle
    have hshort : bboxShort cells = bboxRows cells := Int.min_eq_left hle
    have hlong : bboxLong cells = bboxCols cells := Int.max_eq_right hle
    have hp := sortCells_perm shifted
    refine ⟨fun he => hne_shift (List.Perm.eq_nil (he ▸ hp.symm)), ?_, ?_, ?_, ?_⟩
    · rw [minRow_perm_eq hp, hshift_r0]
    · rw [maxRow_perm_eq hp, hshift_r1, hshort]
    · rw [minCol_perm_eq hp, hshift_c0]
    · rw [maxCol_perm_eq hp, hshift_c1, hlong]
  · rename_i hgt
    have hle : bboxCols cells ≤ bboxRows cells := by omega
    have hshort : bboxShort cells = bboxCols cells := Int.min_eq_right hle
    have hlong : bboxLong cells = bboxRows cells := Int.max_eq_left hle
    let tr := shifted.map transposeCell
    have hne_tr : tr ≠ [] := by simp [tr, hne_shift]
    have htr_r0 : minRow tr = 0 := by
      apply minRow_eq_of_bounds
      · obtain ⟨p, hp, hpm⟩ := exists_minCol hne_shift
        exact ⟨transposeCell p, List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simp [transposeCell, hpm, hshift_c0]⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := minCol_le hp
        simp only [transposeCell]; omega
    have htr_r1 : maxRow tr = bboxCols cells - 1 := by
      apply maxRow_eq_of_bounds
      · obtain ⟨p, hp, hpm⟩ := exists_maxCol hne_shift
        exact ⟨transposeCell p, List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simp [transposeCell, hpm, hshift_c1]⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := le_maxCol hp
        simp only [transposeCell]; omega
    have htr_c0 : minCol tr = 0 := by
      apply minCol_eq_of_bounds
      · obtain ⟨p, hp, hpm⟩ := exists_minRow hne_shift
        exact ⟨transposeCell p, List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simp [transposeCell, hpm, hshift_r0]⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := minRow_le hp
        simp only [transposeCell]; omega
    have htr_c1 : maxCol tr = bboxRows cells - 1 := by
      apply maxCol_eq_of_bounds
      · obtain ⟨p, hp, hpm⟩ := exists_maxRow hne_shift
        exact ⟨transposeCell p, List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simp [transposeCell, hpm, hshift_r1]⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := le_maxRow hp
        simp only [transposeCell]; omega
    have hp := sortCells_perm tr
    refine ⟨fun he => hne_tr (List.Perm.eq_nil (he ▸ hp.symm)), ?_, ?_, ?_, ?_⟩
    · rw [minRow_perm_eq hp, htr_r0]
    · rw [maxRow_perm_eq hp, htr_r1, hshort]
    · rw [minCol_perm_eq hp, htr_c0]
    · rw [maxCol_perm_eq hp, htr_c1, hlong]

/-! # Connecting arbitrary short-side ≤ 3 boards to the Three-Row Fibonacci Theorem -/

/-- Normalize a board so its short side lies on the second coordinate (`col ∈ {0, ..., short-1}`). -/
def normalizeToStrip (cells : List Cell) : List Cell :=
  let shifted := cells.map (translateCell (-minRow cells, -minCol cells))
  if bboxCols cells ≤ bboxRows cells then
    sortCells shifted
  else
    sortCells (shifted.map transposeCell)

theorem normalizeToStrip_sorted {cells : List Cell} (hn : cells.Nodup) :
    (normalizeToStrip cells).Pairwise (fun a b => cellLt a b = true) := by
  unfold normalizeToStrip
  have hn_shift : (cells.map (translateCell (-minRow cells, -minCol cells))).Nodup :=
    nodup_map_of_injective (translateCell_injective _) hn
  split
  · exact sortCells_sorted hn_shift
  · exact sortCells_sorted (nodup_map_of_injective transposeCell_injective hn_shift)

theorem normalizeToStrip_length (cells : List Cell) :
    (normalizeToStrip cells).length = cells.length := by
  unfold normalizeToStrip
  split <;> simp [sortCells_length]

theorem normalizeToStrip_tilingCount {cells : List Cell} (hn : cells.Nodup) :
    TilingCount (normalizeToStrip cells) = TilingCount cells := by
  unfold normalizeToStrip
  have hn_shift : (cells.map (translateCell (-minRow cells, -minCol cells))).Nodup :=
    nodup_map_of_injective (translateCell_injective _) hn
  split
  · exact tilingCount_sortCells_translate _ hn
  · rw [tilingCount_sortCells_transpose hn_shift, tilingCount_translate]

theorem normalizeToStrip_inStrip {cells : List Cell} (hshort : bboxShort cells ≤ 3) :
    InStrip (normalizeToStrip cells) := by
  by_cases hne : cells = []
  · subst hne
    intro p hp
    simp [normalizeToStrip, sortCells] at hp
  · unfold normalizeToStrip
    split
    · rename_i hle
      have hc_le : bboxCols cells ≤ 3 := by
        have : bboxShort cells = bboxCols cells := Int.min_eq_right hle
        omega
      rw [bboxCols_of_ne_nil hne] at hc_le
      intro q hq
      have hq' := (sortCells_perm _).mem_iff.mp hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
      have h1 := minCol_le hp
      have h2 := le_maxCol hp
      simp only [translateCell]
      omega
    · rename_i hgt
      have hle : bboxRows cells ≤ bboxCols cells := by omega
      have hr_le : bboxRows cells ≤ 3 := by
        have : bboxShort cells = bboxRows cells := Int.min_eq_left hle
        omega
      rw [bboxRows_of_ne_nil hne] at hr_le
      intro q hq
      have hq' := (sortCells_perm _).mem_iff.mp hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have h1 := minRow_le hp
      have h2 := le_maxRow hp
      simp only [translateCell, transposeCell]
      omega

/-- Pillar 1 for ANY duplicate-free board with true bounding-box short side ≤ 3. -/
theorem short_side_le_3_fibonacci {n : Nat} {cells : List Cell}
    (hn : cells.Nodup) (hshort : bboxShort cells ≤ 3) (hlen : cells.length = 2 * n) :
    TilingCount cells ≤ fib (n + 1) := by
  rw [← normalizeToStrip_tilingCount hn]
  exact three_row_fibonacci n (normalizeToStrip cells)
    (normalizeToStrip_sorted hn)
    (normalizeToStrip_inStrip hshort)
    (by rw [normalizeToStrip_length, hlen])

/-- Any duplicate-free 32-cell board with true bounding-box short side ≤ 3 has `T ≤ 1597`. -/
theorem short_side_le_3_32_bound {cells : List Cell}
    (hn : cells.Nodup) (hshort : bboxShort cells ≤ 3) (hlen : cells.length = 32) :
    TilingCount cells ≤ 1597 := by
  have h := short_side_le_3_fibonacci (n := 16) hn hshort (by omega)
  change TilingCount cells ≤ fib 17 at h
  simpa only [fib_seventeen] using h

/-- Any duplicate-free 32-cell board with true bounding-box short side ≤ 3 cannot have `T = 2000`. -/
theorem short_side_le_3_32_ne_2000 {cells : List Cell}
    (hn : cells.Nodup) (hshort : bboxShort cells ≤ 3) (hlen : cells.length = 32) :
    TilingCount cells ≠ 2000 := by
  have h := short_side_le_3_32_bound hn hshort hlen
  omega

end Domino32
