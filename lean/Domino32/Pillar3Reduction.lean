import Domino32.BoundingBox
import Domino32.TailIteration

namespace Domino32

/-! # Discrete Intermediate Value Theorem for grid paths -/

theorem adjacent_row_step {p q : Cell} (h : adjacent p q = true) :
    q.1 = p.1 ∨ q.1 = p.1 + 1 ∨ q.1 = p.1 - 1 := by
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem adjacent_col_step {p q : Cell} (h : adjacent p q = true) :
    q.2 = p.2 ∨ q.2 = p.2 + 1 ∨ q.2 = p.2 - 1 := by
  simp only [adjacent, Cell.row, Cell.col, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

theorem cellPath_row_ivt : ∀ {path : List Cell} {p q : Cell} {r : Int},
    CellPath path → path.head? = some p → path.getLast? = some q →
    p.1 ≤ r → r ≤ q.1 → ∃ x ∈ path, x.1 = r
  | [], _, _, _, _, hh, _, _, _ => by simp at hh
  | [a], p, q, r, _, hh, hl, h1, h2 => by
    have hp : a = p := by simpa using hh
    have hq : a = q := by simpa using hl
    subst hp; subst hq
    exact ⟨a, by simp, by omega⟩
  | a :: b :: rest, p, q, r, ⟨hadj, htail⟩, hh, hl, h1, h2 => by
    have hp : a = p := by simpa using hh
    subst hp
    by_cases hra : a.1 = r
    · exact ⟨a, by simp, hra⟩
    · have hstep := adjacent_row_step hadj
      have hb_le : b.1 ≤ r := by omega
      have hlast : (b :: rest).getLast? = some q := by
        simpa [List.getLast?_cons_cons] using hl
      obtain ⟨x, hx, hxr⟩ := cellPath_row_ivt htail rfl hlast hb_le h2
      exact ⟨x, List.mem_cons_of_mem a hx, hxr⟩

theorem cellPath_col_ivt : ∀ {path : List Cell} {p q : Cell} {c : Int},
    CellPath path → path.head? = some p → path.getLast? = some q →
    p.2 ≤ c → c ≤ q.2 → ∃ x ∈ path, x.2 = c
  | [], _, _, _, _, hh, _, _, _ => by simp at hh
  | [a], p, q, c, _, hh, hl, h1, h2 => by
    have hp : a = p := by simpa using hh
    have hq : a = q := by simpa using hl
    subst hp; subst hq
    exact ⟨a, by simp, by omega⟩
  | a :: b :: rest, p, q, c, ⟨hadj, htail⟩, hh, hl, h1, h2 => by
    have hp : a = p := by simpa using hh
    subst hp
    by_cases hca : a.2 = c
    · exact ⟨a, by simp, hca⟩
    · have hstep := adjacent_col_step hadj
      have hb_le : b.2 ≤ c := by omega
      have hlast : (b :: rest).getLast? = some q := by
        simpa [List.getLast?_cons_cons] using hl
      obtain ⟨x, hx, hxc⟩ := cellPath_col_ivt htail rfl hlast hb_le h2
      exact ⟨x, List.mem_cons_of_mem a hx, hxc⟩

/-- Connectivity implies every row between `minRow` and `maxRow` is nonempty. -/
theorem connected_row_nonempty {cells : List Cell} (hne : cells ≠ [])
    (hc : BoardConnected cells) {r : Int}
    (hr1 : minRow cells ≤ r) (hr2 : r ≤ maxRow cells) :
    ∃ x ∈ cells, x.1 = r := by
  obtain ⟨p, hp, hpr⟩ := exists_minRow hne
  obtain ⟨q, hq, hqr⟩ := exists_maxRow hne
  obtain ⟨path, hhead, hlast, hmem, hpath⟩ := hc p hp q hq
  obtain ⟨x, hx, hxr⟩ := cellPath_row_ivt (r := r) hpath hhead hlast (by omega) (by omega)
  exact ⟨x, hmem x hx, hxr⟩

/-- Connectivity implies every column between `minCol` and `maxCol` is nonempty. -/
theorem connected_col_nonempty {cells : List Cell} (hne : cells ≠ [])
    (hc : BoardConnected cells) {c : Int}
    (hc1 : minCol cells ≤ c) (hc2 : c ≤ maxCol cells) :
    ∃ x ∈ cells, x.2 = c := by
  obtain ⟨p, hp, hpc⟩ := exists_minCol hne
  obtain ⟨q, hq, hqc⟩ := exists_maxCol hne
  obtain ⟨path, hhead, hlast, hmem, hpath⟩ := hc p hp q hq
  obtain ⟨x, hx, hxc⟩ := cellPath_col_ivt (c := c) hpath hhead hlast (by omega) (by omega)
  exact ⟨x, hmem x hx, hxc⟩

/-! # Edge count, boundary runs, and the perimeter-sigma identity -/

/-- Total number of undirected grid edges in a duplicate-free board:
    horizontal edges counted by their left endpoint plus vertical edges counted by their lower-row endpoint. -/
def edgeCount (cells : List Cell) : Nat :=
  horizontalEdges cells + verticalEdges cells

/-- Number of right-ends of horizontal runs (cells whose right neighbor is absent). -/
def hRightEnds (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (rightCell p ∉ cells))

/-- Number of top-ends of vertical runs (cells whose upward neighbor is absent). -/
def vUpEnds (cells : List Cell) : Nat :=
  cells.countP (fun p => decide (upCell p ∉ cells))

/-- Excess horizontal runs beyond one per bounding-box row. -/
def hExcess (cells : List Cell) : Int := (hRightEnds cells : Int) - bboxRows cells

/-- Excess vertical runs beyond one per bounding-box column. -/
def vExcess (cells : List Cell) : Int := (vUpEnds cells : Int) - bboxCols cells

/-- Total non-convexity / extra-run defect `σ`. -/
def sigma (cells : List Cell) : Int := hExcess cells + vExcess cells

/-- Exact general perimeter identity: `2|V| - E = a + b + σ`, with no extra hypotheses. -/
theorem perimeter_sigma_identity (cells : List Cell) :
    2 * (cells.length : Int) - (edgeCount cells : Int) =
      bboxShort cells + bboxLong cells + sigma cells := by
  have hh := horizontal_perimeter_complement cells
  have hv := vertical_perimeter_complement cells
  have hsum := bboxShort_add_bboxLong cells
  change horizontalEdges cells + hRightEnds cells = cells.length at hh
  change verticalEdges cells + vUpEnds cells = cells.length at hv
  unfold edgeCount sigma hExcess vExcess
  omega

/-- The 32-cell perimeter identity `64 - E = a + b + σ`. -/
theorem perimeter_sigma_32 {cells : List Cell} (hlen : cells.length = 32) :
    64 - (edgeCount cells : Int) = bboxShort cells + bboxLong cells + sigma cells := by
  have h := perimeter_sigma_identity cells
  rw [hlen] at h
  omega

theorem exists_hRightEnd_in_row {cells : List Cell} {r : Int}
    (hex : ∃ p ∈ cells, p.1 = r) :
    ∃ p ∈ cells, p.1 = r ∧ rightCell p ∉ cells := by
  let rowCells := cells.filter (fun p => decide (p.1 = r))
  have hne : rowCells ≠ [] := by
    obtain ⟨p, hp, hpr⟩ := hex
    intro he
    have hm : p ∈ rowCells := List.mem_filter.mpr ⟨hp, by simp [hpr]⟩
    rw [he] at hm
    simp at hm
  obtain ⟨p, hp_row, hp_max⟩ := exists_maxCol hne
  rcases List.mem_filter.mp hp_row with ⟨hp_cells, hp_r⟩
  have hpr : p.1 = r := by simpa using hp_r
  refine ⟨p, hp_cells, hpr, ?_⟩
  intro hright
  have hright_row : rightCell p ∈ rowCells :=
    List.mem_filter.mpr ⟨hright, by simp [rightCell, hpr]⟩
  have hle := le_maxCol hright_row
  simp only [rightCell] at hle
  omega

theorem exists_vUpEnd_in_col {cells : List Cell} {c : Int}
    (hex : ∃ p ∈ cells, p.2 = c) :
    ∃ p ∈ cells, p.2 = c ∧ upCell p ∉ cells := by
  let colCells := cells.filter (fun p => decide (p.2 = c))
  have hne : colCells ≠ [] := by
    obtain ⟨p, hp, hpc⟩ := hex
    intro he
    have hm : p ∈ colCells := List.mem_filter.mpr ⟨hp, by simp [hpc]⟩
    rw [he] at hm
    simp at hm
  obtain ⟨p, hp_col, hp_max⟩ := exists_maxRow hne
  rcases List.mem_filter.mp hp_col with ⟨hp_cells, hp_c⟩
  have hpc : p.2 = c := by simpa using hp_c
  refine ⟨p, hp_cells, hpc, ?_⟩
  intro hup
  have hup_col : upCell p ∈ colCells :=
    List.mem_filter.mpr ⟨hup, by simp [upCell, hpc]⟩
  have hle := le_maxRow hup_col
  simp only [upCell] at hle
  omega

theorem nodup_intRange (start : Int) (n : Nat) :
    ((List.range n).map (fun (i : Nat) => start + (i : Int))).Nodup := by
  apply nodup_map_of_injective
  · intro a b h; omega
  · exact List.nodup_range

theorem bboxRows_le_hRightEnds_of_connected {cells : List Cell} (hc : BoardConnected cells) :
    bboxRows cells ≤ (hRightEnds cells : Int) := by
  by_cases hne : cells = []
  · subst hne; simp [bboxRows, hRightEnds]
  · have hpos := bboxRows_pos hne
    have hreq := bboxRows_of_ne_nil hne
    let nr := (bboxRows cells).toNat
    have hnr : (nr : Int) = bboxRows cells := Int.toNat_of_nonneg (by omega)
    let rList := (List.range nr).map (fun (i : Nat) => minRow cells + (i : Int))
    let endCells := cells.filter (fun p => decide (rightCell p ∉ cells))
    have hsub : ∀ r ∈ rList, r ∈ endCells.map Cell.row := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi_lt : i < nr := List.mem_range.mp hi
      have hex := connected_row_nonempty hne hc (r := minRow cells + (i : Int))
        (by omega) (by omega)
      obtain ⟨p, hp_cells, hpr, hnot⟩ := exists_hRightEnd_in_row hex
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_cells, by simp [hnot]⟩, hpr⟩
    have hle := length_le_of_nodup_subset (nodup_intRange (minRow cells) nr) hsub
    have hlen1 : rList.length = nr := by simp [rList]
    have hlen2 : (endCells.map Cell.row).length = hRightEnds cells := by
      rw [List.length_map, hRightEnds, List.countP_eq_length_filter]
    rw [hlen1, hlen2] at hle
    omega

theorem bboxCols_le_vUpEnds_of_connected {cells : List Cell} (hc : BoardConnected cells) :
    bboxCols cells ≤ (vUpEnds cells : Int) := by
  by_cases hne : cells = []
  · subst hne; simp [bboxCols, vUpEnds]
  · have hpos := bboxCols_pos hne
    have hceq := bboxCols_of_ne_nil hne
    let nc := (bboxCols cells).toNat
    have hnc : (nc : Int) = bboxCols cells := Int.toNat_of_nonneg (by omega)
    let cList := (List.range nc).map (fun (i : Nat) => minCol cells + (i : Int))
    let endCells := cells.filter (fun p => decide (upCell p ∉ cells))
    have hsub : ∀ c ∈ cList, c ∈ endCells.map Cell.col := by
      intro c hc_mem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc_mem
      have hi_lt : i < nc := List.mem_range.mp hi
      have hex := connected_col_nonempty hne hc (c := minCol cells + (i : Int))
        (by omega) (by omega)
      obtain ⟨p, hp_cells, hpc, hnot⟩ := exists_vUpEnd_in_col hex
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_cells, by simp [hnot]⟩, hpc⟩
    have hle := length_le_of_nodup_subset (nodup_intRange (minCol cells) nc) hsub
    have hlen1 : cList.length = nc := by simp [cList]
    have hlen2 : (endCells.map Cell.col).length = vUpEnds cells := by
      rw [List.length_map, vUpEnds, List.countP_eq_length_filter]
    rw [hlen1, hlen2] at hle
    omega

/-- Nonnegativity of `σ` for every connected board. -/
theorem sigma_nonneg_of_connected {cells : List Cell} (hc : BoardConnected cells) :
    0 ≤ sigma cells := by
  have h1 := bboxRows_le_hRightEnds_of_connected hc
  have h2 := bboxCols_le_vUpEnds_of_connected hc
  unfold sigma hExcess vExcess
  omega

/-! # Complete Pillar 3 reduction to the 24 bounding boxes -/

/-- Any duplicate-free connected 32-cell board with short side ≥ 4 and edge count ≥ 47
    has its ordered bounding-box dimensions in `boxDimensions24`. -/
theorem bbox_mem_boxDimensions24 {cells : List Cell}
    (hn : cells.Nodup) (hc : BoardConnected cells) (hlen : cells.length = 32)
    (hshort : 4 ≤ bboxShort cells) (hedge : 47 ≤ edgeCount cells) :
    (bboxShort cells, bboxLong cells) ∈ boxDimensions24 := by
  apply (mem_boxDimensions24_iff _ _).mpr
  have hperim := perimeter_sigma_32 hlen
  have hsig := sigma_nonneg_of_connected hc
  have harea := length_le_bboxShort_mul_bboxLong hn
  rw [hlen] at harea
  refine ⟨hshort, bboxShort_le_bboxLong cells, by omega, by omega⟩

/-- Complete geometric reduction of a connected 32-cell board with short side ≥ 4 and E ≥ 47
    to a canonically sorted connected 32-cell board in one of the 24 true bounding boxes,
    preserving `TilingCount` exactly. -/
theorem pillar3_reduce_to_24_boxes {cells : List Cell}
    (hn : cells.Nodup) (hc : BoardConnected cells) (hlen : cells.length = 32)
    (hshort : 4 ≤ bboxShort cells) (hedge : 47 ≤ edgeCount cells) :
    ∃ a b : Int, (a, b) ∈ boxDimensions24 ∧
      ∃ out : List Cell,
        out.Pairwise (fun x y => cellLt x y = true) ∧
        BoardConnected out ∧
        out.length = 32 ∧
        InTrueBox a b out ∧
        TilingCount out = TilingCount cells := by
  have hne : cells ≠ [] := by intro h; subst h; simp at hlen
  refine ⟨bboxShort cells, bboxLong cells,
    bbox_mem_boxDimensions24 hn hc hlen hshort hedge,
    normalizeToBox cells,
    normalizeToBox_sorted hn,
    normalizeToBox_connected hc,
    by rw [normalizeToBox_length, hlen],
    normalizeToBox_inTrueBox hne,
    normalizeToBox_tilingCount hn⟩

/-! # Conditional global 32-cell theorem (explicit Pillar 2 & Pillar 4 hypotheses only) -/

/-- Conditional 32-cell non-existence theorem.
    Pillar 1 (short side ≤ 3) and Pillar 3 (connectivity IVT, perimeter-sigma identity,
    and reduction to the 24 true bounding boxes) are fully discharged.
    Only two explicit hypotheses remain:
    - `hPillar2`: low-edge-count exclusion (`E ≤ 46 → T ≠ 2000`)
    - `hPillar4`: per-box certification across the 24 true boxes in `boxDimensions24`. -/
theorem no32_of_pillar2_pillar4
    (hPillar2 : ∀ cells : List Cell,
      cells.Pairwise (fun a b => cellLt a b = true) →
      BoardConnected cells → cells.length = 32 →
      edgeCount cells ≤ 46 → TilingCount cells ≠ 2000)
    (hPillar4 : ∀ a b : Int, (a, b) ∈ boxDimensions24 →
      ∀ cells : List Cell,
        cells.Pairwise (fun x y => cellLt x y = true) →
        BoardConnected cells → cells.length = 32 →
        InTrueBox a b cells → TilingCount cells ≠ 2000)
    {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hc : BoardConnected cells) (hlen : cells.length = 32) :
    TilingCount cells ≠ 2000 := by
  have hn : cells.Nodup := hs.imp (fun h => cellLt_ne h)
  by_cases hshort : bboxShort cells ≤ 3
  · exact short_side_le_3_32_ne_2000 hn hshort hlen
  · by_cases hedge : edgeCount cells ≤ 46
    · exact hPillar2 cells hs hc hlen hedge
    · obtain ⟨a, b, hmem, out, hso, hco, hlo, hbox, hto⟩ :=
        pillar3_reduce_to_24_boxes hn hc hlen (by omega) (by omega)
      intro ht
      exact hPillar4 a b hmem out hso hco hlo hbox (hto.trans ht)

/-- Conditional exclusion of all connected boards of area < 34, combining
    `no32_of_pillar2_pillar4` with the forced-tail iteration (`no_below_34_of_no_32`).
    Still explicitly conditional on `hPillar2` and `hPillar4`. -/
theorem no_below_34_of_pillar2_pillar4
    (hPillar2 : ∀ cells : List Cell,
      cells.Pairwise (fun a b => cellLt a b = true) →
      BoardConnected cells → cells.length = 32 →
      edgeCount cells ≤ 46 → TilingCount cells ≠ 2000)
    (hPillar4 : ∀ a b : Int, (a, b) ∈ boxDimensions24 →
      ∀ cells : List Cell,
        cells.Pairwise (fun x y => cellLt x y = true) →
        BoardConnected cells → cells.length = 32 →
        InTrueBox a b cells → TilingCount cells ≠ 2000)
    {cells : List Cell}
    (hs : cells.Pairwise (fun a b => cellLt a b = true))
    (hc : BoardConnected cells) (hlen : cells.length < 34) :
    TilingCount cells ≠ 2000 :=
  no_below_34_of_no_32
    (fun _ hso hco hlo => no32_of_pillar2_pillar4 hPillar2 hPillar4 hso hco hlo)
    hs hc hlen

end Domino32
