import Std

namespace Domino32

abbrev Cell := Int × Int

def Cell.row (p : Cell) : Int := p.1
def Cell.col (p : Cell) : Int := p.2

def cellLe (p q : Cell) : Bool := p.row < q.row || (p.row == q.row && p.col ≤ q.col)
def cellLt (p q : Cell) : Bool := p.row < q.row || (p.row == q.row && p.col < q.col)

theorem cellLe_refl (p : Cell) : cellLe p p = true := by simp [cellLe]
theorem cellLe_total (p q : Cell) : cellLe p q = true ∨ cellLe q p = true := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega
theorem cellLe_antisymm {p q : Cell} (hp : cellLe p q = true) (hq : cellLe q p = true) : p = q := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp hq
  apply Prod.ext <;> simp only [Cell.row, Cell.col] at hp hq ⊢ <;> omega
theorem cellLe_trans {p q r : Cell} (hpq : cellLe p q = true) (hqr : cellLe q r = true) : cellLe p r = true := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpq hqr ⊢
  omega
theorem cellLt_iff_le_ne (p q : Cell) : cellLt p q = true ↔ cellLe p q = true ∧ p ≠ q := by
  have heq : p = q ↔ p.row = q.row ∧ p.col = q.col := by
    constructor
    · intro h; exact ⟨congrArg Cell.row h, congrArg Cell.col h⟩
    · intro h; exact Prod.ext h.1 h.2
  simp only [cellLt, cellLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Cell.row, Cell.col]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    intro hpq
    have hc := heq.mp hpq
    simp only [Cell.row, Cell.col] at hc
    omega
  · intro h
    have hne : ¬ (p.fst = q.fst ∧ p.snd = q.snd) := by
      intro hc
      exact h.2 (heq.mpr hc)
    omega


theorem cellLt_ne {p q : Cell} (h : cellLt p q = true) : p ≠ q := (cellLt_iff_le_ne p q).mp h |>.2
theorem cellLt_le {p q : Cell} (h : cellLt p q = true) : cellLe p q = true := (cellLt_iff_le_ne p q).mp h |>.1

def Adjacent (p q : Cell) : Prop :=
  (p.row = q.row ∧ (p.col = q.col + 1 ∨ q.col = p.col + 1)) ∨
  (p.col = q.col ∧ (p.row = q.row + 1 ∨ q.row = p.row + 1))

def adjacent (p q : Cell) : Bool :=
  (p.row == q.row && (p.col == q.col + 1 || q.col == p.col + 1)) ||
  (p.col == q.col && (p.row == q.row + 1 || q.row == p.row + 1))

theorem adjacent_iff (p q : Cell) : adjacent p q = true ↔ Adjacent p q := by simp [adjacent, Adjacent]
theorem adjacent_irrefl (p : Cell) : adjacent p p = false := by
  simp only [adjacent, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨by intro h; omega, by intro h; omega⟩, ⟨by intro h; omega, by intro h; omega⟩⟩
theorem adjacent_comm (p q : Cell) : adjacent p q = adjacent q p := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Cell.row, Cell.col]
  omega
theorem adjacent_ne {p q : Cell} (h : adjacent p q = true) : p ≠ q := by
  intro heq; subst q; rw [adjacent_irrefl] at h; contradiction

structure Board where
  cells : List Cell
  sorted : cells.Pairwise (fun p q => cellLt p q = true)

theorem Board.nodup (b : Board) : b.cells.Nodup :=
  b.sorted.imp (fun h => cellLt_ne h)

abbrev Tiling := List (Cell × Cell)
def dominoCells (d : Cell × Cell) : List Cell := [d.1, d.2]
def tilingCells (m : Tiling) : List Cell := m.flatMap dominoCells

def DominoIn (cells : List Cell) (d : Cell × Cell) : Prop :=
  d.1 ∈ cells ∧ d.2 ∈ cells ∧ adjacent d.1 d.2 = true

/-- A canonical representative of an unoriented perfect matching.  Each
    domino has its lexicographically smaller endpoint first, and dominoes are
    ordered by their first endpoints. -/
structure CanonicalMatching (cells : List Cell) (m : Tiling) : Prop where
  valid : ∀ d ∈ m, DominoIn cells d ∧ cellLe d.1 d.2 = true
  nodup : m.Nodup
  disjoint : (tilingCells m).Nodup
  covers : (tilingCells m).Perm cells
  sorted : m.Pairwise (fun d e => cellLt d.1 e.1 = true)

def matchingEnum : (cells : List Cell) → List Tiling
  | [] => [[]]
  | p :: rest => (rest.filter (fun q => adjacent p q)).flatMap (fun q =>
      (matchingEnum (rest.erase q)).map (fun m => (p, q) :: m))
termination_by cells => cells.length
decreasing_by
  simp_wf
  have h := List.length_erase_le (a := q) (l := rest)
  omega

def TilingCount (cells : List Cell) : Nat := (matchingEnum cells).length

end Domino32
