import Domino32.Invariance

namespace Domino32

/-- Add a vertical domino above the lexicographically least cell.  Prepending
cells with larger rows would contradict the ascending `cellLt` order. -/
def verticalTail (p : Cell) (cells : List Cell) : List Cell :=
  (p.1 - 2, p.2) :: (p.1 - 1, p.2) :: cells

theorem adjacent_tail_pair (p : Cell) :
    adjacent (p.1 - 2, p.2) (p.1 - 1, p.2) = true := by
  cases p with
  | mk pr pc =>
    simp [adjacent, Cell.row, Cell.col]
    omega

theorem adjacent_tail_base (p : Cell) :
    adjacent (p.1 - 1, p.2) p = true := by
  cases p with
  | mk pr pc =>
    simp [adjacent, Cell.row, Cell.col]

theorem row_le_of_sorted {p q : Cell} {rest : List Cell}
    (hs : (p :: rest).Pairwise (fun a b => cellLt a b = true))
    (hq : q ∈ p :: rest) : p.1 ≤ q.1 := by
  cases p with
  | mk pr pc =>
    cases q with
    | mk qr qc =>
      rcases List.mem_cons.mp hq with heq | hq
      · cases heq; exact Int.le_refl _
      · have h := head_lt_of_sorted hs hq
        simp only [cellLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, Cell.row, Cell.col] at h
        change pr ≤ qr
        omega

theorem verticalTail_sorted {p : Cell} {cells : List Cell}
    (hs : (p :: cells).Pairwise (fun a b => cellLt a b = true)) :
    (verticalTail p (p :: cells)).Pairwise (fun a b => cellLt a b = true) := by
  cases p with
  | mk pr pc =>
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      have hr : pr - 1 ≤ x.1 := by
        rcases List.mem_cons.mp hx with heq | hx
        · cases heq; exact Int.le_refl _
        · have h : pr ≤ x.fst := row_le_of_sorted hs hx
          omega
      change cellLt (pr - 2, pc) x = true
      simp only [cellLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, Cell.row, Cell.col]
      left
      omega
    · apply List.pairwise_cons.mpr
      constructor
      · intro x hx
        have h : pr ≤ x.fst := row_le_of_sorted hs hx
        change cellLt (pr - 1, pc) x = true
        simp only [cellLt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, Cell.row, Cell.col]
        left
        omega
      · exact hs

theorem verticalTail_unique {p q : Cell} {cells : List Cell}
    (hs : (p :: cells).Pairwise (fun a b => cellLt a b = true))
    (hq : q ∈ (p.1 - 1, p.2) :: p :: cells)
    (ha : adjacent (p.1 - 2, p.2) q = true) :
    q = (p.1 - 1, p.2) := by
  rcases List.mem_cons.mp hq with heq | hq
  · exact heq
  · have hr := row_le_of_sorted hs hq
    rw [adjacent_iff] at ha
    simp only [Adjacent, Cell.row, Cell.col] at ha
    cases p with
    | mk pr pc =>
      cases q with
      | mk qr qc =>
        simp only at ha hr
        exfalso
        omega

theorem verticalTail_count {p : Cell} {cells : List Cell}
    (hs : (p :: cells).Pairwise (fun a b => cellLt a b = true)) :
    TilingCount (verticalTail p (p :: cells)) = TilingCount (p :: cells) := by
  have ht : TilingCount (verticalTail p (p :: cells)) =
      TilingCount (((p.1 - 1, p.2) :: p :: cells).erase (p.1 - 1, p.2)) :=
    tilingCount_unique_neighbor (verticalTail_sorted hs) (by simp)
      (adjacent_tail_pair p) (fun q hq ha => verticalTail_unique hs hq ha)
  rw [ht]
  simp [verticalTail]

end Domino32

namespace Domino32

theorem tail_cellPath_cons {path : List Cell} {p q : Cell}
    (hhead : path.head? = some p) (hpath : CellPath path)
    (ha : adjacent q p = true) : CellPath (q :: path) := by
  cases path with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst x
    exact ⟨ha, hpath⟩

theorem tail_cellPath_append_single {path : List Cell} {p q : Cell}
    (hend : path.getLast? = some p) (hpath : CellPath path)
    (ha : adjacent p q = true) : CellPath (path ++ [q]) := by
  induction path with
  | nil => simp at hend
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hend
      subst p
      exact ⟨ha, trivial⟩
    | cons y ys => exact ⟨hpath.1, ih hend hpath.2⟩

/-- Adding one cell adjacent to an existing cell preserves path-connectedness. -/
theorem boardConnected_cons {cells : List Cell} {p q : Cell}
    (hc : BoardConnected cells) (hp : p ∈ cells)
    (ha : adjacent q p = true) : BoardConnected (q :: cells) := by
  intro x hx y hy
  rcases List.mem_cons.mp hx with hxq | hx0
  · subst x
    rcases List.mem_cons.mp hy with hyq | hy0
    · subst y
      refine ⟨[q], rfl, rfl, ?_, trivial⟩
      intro z hz
      have hz' := List.mem_singleton.mp hz
      subst z
      simp
    · rcases hc p hp y hy0 with ⟨path, hd, ht, hm, hpath⟩
      refine ⟨q :: path, rfl, ?_, ?_, tail_cellPath_cons hd hpath ha⟩
      · cases path with
        | nil => simp at hd
        | cons z zs => simpa only [List.getLast?_cons_cons] using ht
      · intro z hz
        rcases List.mem_cons.mp hz with hzq | hzp
        · subst z; simp
        · exact List.mem_cons_of_mem q (hm z hzp)
  · rcases List.mem_cons.mp hy with hyq | hy0
    · subst y
      rcases hc x hx0 p hp with ⟨path, hd, ht, hm, hpath⟩
      refine ⟨path ++ [q], ?_, ?_, ?_, ?_⟩
      · cases path with
        | nil => simp at hd
        | cons z zs => exact hd
      · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · intro z hz
        rcases List.mem_append.mp hz with hzp | hzq
        · exact List.mem_cons_of_mem q (hm z hzp)
        · have hz' := List.mem_singleton.mp hzq
          subst z
          simp
      · exact tail_cellPath_append_single ht hpath (by rw [adjacent_comm]; exact ha)
    · rcases hc x hx0 y hy0 with ⟨path, hd, ht, hm, hpath⟩
      exact ⟨path, hd, ht, fun z hz => List.mem_cons_of_mem q (hm z hz), hpath⟩

/-- The forced two-cell tail also preserves the mathematical connectivity predicate. -/
theorem verticalTail_connected {p : Cell} {rest : List Cell}
    (hc : BoardConnected (p :: rest)) :
    BoardConnected (verticalTail p (p :: rest)) := by
  have h1 := boardConnected_cons hc (List.mem_cons_self) (adjacent_tail_base p)
  exact boardConnected_cons h1 (List.mem_cons_self) (adjacent_tail_pair p)

end Domino32

namespace Domino32

/-- Repeatedly add the forced domino above the least cell. -/
def padTail : Nat → List Cell → List Cell
  | 0, cells => cells
  | k + 1, cells =>
    match padTail k cells with
    | [] => []
    | p :: rest => verticalTail p (p :: rest)

/-- Area, order, connectedness and the exact count are preserved as specified. -/
theorem padTail_spec {cells : List Cell} (hne : cells ≠ [])
    (hs : cells.Pairwise (fun x y => cellLt x y = true))
    (hc : BoardConnected cells) (k : Nat) :
    (padTail k cells).length = cells.length + 2*k ∧
    (padTail k cells).Pairwise (fun x y => cellLt x y = true) ∧
    BoardConnected (padTail k cells) ∧
    TilingCount (padTail k cells) = TilingCount cells := by
  induction k with
  | zero => exact ⟨rfl, hs, hc, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hl, hs', hc', ht⟩
    cases he : padTail k cells with
    | nil =>
      rw [he] at hl
      have hp := List.length_pos_iff.mpr hne
      simp only [List.length_nil] at hl
      omega
    | cons p rest =>
      rw [he] at hl hs' hc' ht
      simp only [padTail, he]
      refine ⟨?_, verticalTail_sorted hs', verticalTail_connected hc', ?_⟩
      · simp only [verticalTail, List.length_cons] at hl ⊢
        omega
      · rw [verticalTail_count hs', ht]

/-- Every nonempty even board of area at most 32 pads to a connected 32-cell
board without changing the count. -/
theorem pad_to_32 {cells : List Cell} {n : Nat} (hne : cells ≠ [])
    (hs : cells.Pairwise (fun x y => cellLt x y = true))
    (hc : BoardConnected cells) (hlen : cells.length = 2*n) (hn : n ≤ 16) :
    ∃ out : List Cell, out.length = 32 ∧
      out.Pairwise (fun x y => cellLt x y = true) ∧
      BoardConnected out ∧ TilingCount out = TilingCount cells := by
  have h := padTail_spec hne hs hc (16-n)
  exact ⟨padTail (16-n) cells, by omega, h.2⟩

theorem tail_tilingCells_length (m : Tiling) : (tilingCells m).length = 2*m.length := by
  induction m with
  | nil => rfl
  | cons d m ih =>
    have he : tilingCells (d :: m) = d.1 :: d.2 :: tilingCells m := rfl
    rw [he]
    simp only [List.length_cons]
    omega

/-- A nonzero target count entails even area via enumerator soundness. -/
theorem tilingCount_2000_even {cells : List Cell}
    (hs : cells.Pairwise (fun x y => cellLt x y = true))
    (ht : TilingCount cells = 2000) : ∃ n : Nat, cells.length = 2*n := by
  cases hm : matchingEnum cells with
  | nil =>
    have hz : TilingCount cells = 0 := by simp only [TilingCount, hm, List.length_nil]
    omega
  | cons m ms =>
    have hspec := matchingEnum_sound hs (m := m) (by rw [hm]; simp)
    have hl := hspec.covers.length_eq
    rw [tail_tilingCells_length] at hl
    exact ⟨m.length, hl.symm⟩

/-- The remaining global 32-cell theorem is an explicit hypothesis, NOT an axiom.
This lemma discharges all smaller areas once that theorem is supplied. -/
theorem no_below_34_of_no_32
    (no32 : ∀ out : List Cell,
      out.Pairwise (fun x y => cellLt x y = true) → BoardConnected out →
      out.length = 32 → TilingCount out ≠ 2000)
    {cells : List Cell} (hs : cells.Pairwise (fun x y => cellLt x y = true))
    (hc : BoardConnected cells) (hlen : cells.length < 34) :
    TilingCount cells ≠ 2000 := by
  intro ht
  have hne : cells ≠ [] := by
    intro he
    rw [he, tilingCount_nil] at ht
    omega
  rcases tilingCount_2000_even hs ht with ⟨n, heven⟩
  have hn : n ≤ 16 := by omega
  rcases pad_to_32 hne hs hc heven hn with ⟨out, hl, hso, hco, hto⟩
  exact no32 out hso hco hl (hto.trans ht)

end Domino32
