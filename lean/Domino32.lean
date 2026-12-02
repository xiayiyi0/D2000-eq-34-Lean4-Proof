import Domino32.Basic
import Domino32.Matching
import Domino32.Counting
import Domino32.Ring
import Domino32.ProfileDP
import Domino32.Kotani
import Domino32.Q
import Domino32.Matrix
import Domino32.Pillar3
import Domino32.CellMaps
import Domino32.Connectivity
import Domino32.Invariance
import Domino32.Witness
import Domino32.ThreeRow
import Domino32.BoundingBox
import Domino32.TailIteration
import Domino32.Pillar3Reduction

import Domino32.MatrixDet
import Domino32.MatrixIneq
import Domino32.KasteleynCycle
import Domino32.Kasteleyn
import Domino32.Pillar2Bound
import Domino32.Pillar2

namespace Domino32
example (a b c : Int) : (a+b+c)^2 = a*a+b*b+c*c+2*(a*b+a*c+b*c) := by domino_ring
end Domino32
