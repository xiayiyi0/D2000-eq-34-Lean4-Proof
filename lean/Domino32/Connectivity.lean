import Domino32.Kotani
namespace Domino32

/-- A grid path: every successive pair of cells is an edge. -/
def CellPath : List Cell → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => adjacent p q = true ∧ CellPath (q :: rest)

/-- Edge connectivity of a finite board, using paths within the board. -/
def BoardConnected (cells : List Cell) : Prop :=
  ∀ p ∈ cells, ∀ q ∈ cells, ∃ path : List Cell,
    path.head? = some p ∧ path.getLast? = some q ∧
    (∀ x ∈ path, x ∈ cells) ∧ CellPath path

/-- Transitive-reflexive closure of the adjacency relation, bounded by the
    number of board cells. -/
def connectedStep (cells : List Cell) (seen : List Cell) : List Cell :=
  (seen ++ cells.filter (fun q => seen.any (fun p => adjacent p q))).eraseDups

def connectedFuel (cells : List Cell) : Nat → List Cell → List Cell
  | 0, seen => seen
  | fuel + 1, seen => connectedFuel cells fuel (connectedStep cells seen)

def boardConnected (cells : List Cell) : Bool :=
  match cells with
  | [] => true
  | p :: _ =>
      let reached := connectedFuel cells cells.length [p]
      cells.all (fun q => reached.contains q)

/-- Explicit spanning-tree step verifier for fast pure-kernel connectivity proofs. -/
def checkSpanningSteps (cells : List Cell) (reached : List Cell) : List (Cell × Cell) → List Cell
  | [] => reached
  | (u, v) :: rest =>
    if reached.contains u && cells.contains v && adjacent u v then
      checkSpanningSteps cells (v :: reached) rest
    else
      reached

def boardConnectedBySteps (cells : List Cell) (root : Cell) (steps : List (Cell × Cell)) : Bool :=
  cells.contains root &&
  let reached := checkSpanningSteps cells [root] steps
  cells.all (fun q => reached.contains q)

/-- Explicit 33-edge spanning tree of `kotaniCells` rooted at `(0, 0)`. -/
def kotaniSpanningSteps : List (Cell × Cell) :=
  [((0,0),(0,1)), ((0,1),(0,2)), ((0,2),(0,3)), ((0,3),(0,4)),
   ((0,0),(1,0)), ((1,0),(1,1)), ((1,1),(1,2)), ((1,2),(1,3)), ((1,3),(1,4)),
   ((1,2),(2,2)), ((2,2),(2,3)),
   ((2,2),(3,2)), ((3,2),(3,1)), ((3,1),(3,0)), ((3,2),(3,3)),
   ((3,0),(4,0)), ((4,0),(4,1)), ((4,1),(4,2)), ((4,2),(4,3)),
   ((4,0),(5,0)), ((5,0),(5,1)), ((5,1),(5,2)), ((5,2),(5,3)),
   ((5,0),(6,0)), ((6,0),(6,1)), ((6,1),(6,2)), ((6,2),(6,3)), ((6,3),(6,4)),
   ((6,0),(7,0)), ((7,0),(7,1)), ((7,1),(7,2)), ((7,2),(7,3)), ((7,3),(7,4))]

theorem kotani_area : kotaniCells.length = 34 := by decide

/-- Pure-kernel spanning-tree connectivity check for `kotaniCells` (zero `Lean.ofReduceBool`). -/
theorem kotani_spanning_computation :
    boardConnectedBySteps kotaniCells (0, 0) kotaniSpanningSteps = true := by
  decide

end Domino32
