#!/usr/bin/env bash
# End-to-end reproduction script for the unconditional Lean 4.20.0 proof of D(2000) = 34.
# Requirements:
#   - Lean 4.20.0 (`lean` on PATH or set LEAN_BIN=/path/to/lean)
#   - g++ (C++17) and python3
#   - Recommended: 16 CPU cores, 32+ GiB RAM (~3 hours wall time for all 24 boxes)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export REPO_ROOT
LEAN_BIN="${LEAN_BIN:-$(command -v lean)}"
export LEAN_BIN
JOBS="${JOBS:-$(nproc 2>/dev/null || echo 8)}"

OUT="${REPO_ROOT}/build/lib/lean"
mkdir -p "${OUT}"

compile_lean() {
  local mod="$1"
  local rel="${mod//./\/}"
  local src="${REPO_ROOT}/lean/${rel}.lean"
  local olean="${OUT}/${rel}.olean"
  mkdir -p "$(dirname "${olean}")"
  echo "[lean] ${mod}"
  LEAN_PATH="${OUT}" "${LEAN_BIN}" -j1 -s 65536 -R "${REPO_ROOT}/lean" -o "${olean}" "${src}"
}

echo "=== 1. Compiling Phase C (Domino32, 23 modules) ==="
for mod in \
  Domino32.Basic Domino32.Matching Domino32.Counting Domino32.Ring \
  Domino32.ProfileDP Domino32.Kotani Domino32.Q Domino32.Matrix \
  Domino32.Pillar3 Domino32.CellMaps Domino32.Connectivity Domino32.Invariance \
  Domino32.Witness Domino32.ThreeRow Domino32.BoundingBox Domino32.TailIteration \
  Domino32.Pillar3Reduction Domino32.MatrixDet Domino32.MatrixIneq \
  Domino32.KasteleynCycle Domino32.Kasteleyn Domino32.Pillar2Bound \
  Domino32.Pillar2 Domino32
do
  compile_lean "${mod}"
done

echo "=== 2. Compiling PhaseDCompute numeric checker ==="
for mod in \
  PhaseDCompute.NatDP PhaseDCompute.PlainVec PhaseDCompute.ColumnStats \
  PhaseDCompute.Checker PhaseDCompute.NumericRoot
do
  compile_lean "${mod}"
done

echo "=== 3. Compiling PhaseDSwar theory & bridge ==="
for mod in \
  PhaseDSwar.BrokenDP PhaseDSwar.PlainVec PhaseDSwar.Geometry \
  PhaseDSwar.PlainChecker PhaseDSwar.BridgeCompute
do
  compile_lean "${mod}"
done

echo "=== 4. Generating & verifying all 24 bounding-box certificates (${JOBS} workers) ==="
python3 "${REPO_ROOT}/tools/run_box.py" all24 --ns PhaseDCompute --jobs "${JOBS}" --resume --clean-shards

echo "=== 5. Compiling All24Numeric and unconditional PhaseDSwar.All24 ==="
BOX_PATHS=""
for b in 4x8 4x9 4x10 4x11 4x12 4x13 5x7 5x8 5x9 5x10 5x11 5x12 \
         6x6 6x7 6x8 6x9 6x10 6x11 7x7 7x8 7x9 7x10 8x8 8x9; do
  BOX_PATHS="${BOX_PATHS}:${REPO_ROOT}/boxes_20261202/PhaseDCompute/Box_${b}/build/lib/lean"
done
FULL_LP="${OUT}${BOX_PATHS}"

LEAN_PATH="${FULL_LP}" "${LEAN_BIN}" -j1 -s 65536 -R "${REPO_ROOT}/lean" \
  -o "${OUT}/All24Numeric.olean" "${REPO_ROOT}/lean/All24Numeric.lean"
LEAN_PATH="${FULL_LP}" "${LEAN_BIN}" -j1 -s 65536 -R "${REPO_ROOT}/lean" \
  -o "${OUT}/PhaseDSwar/All24.olean" "${REPO_ROOT}/lean/PhaseDSwar/All24.lean"

echo "=== 6. Final #print axioms audit ==="
LEAN_PATH="${FULL_LP}" "${LEAN_BIN}" -j1 -s 65536 --stdin <<'EOF'
import PhaseDSwar.All24
#check @PhaseDSwar.All24.D_2000_eq_34
#print axioms PhaseDSwar.All24.hPillar4
#print axioms PhaseDSwar.All24.no32
#print axioms PhaseDSwar.All24.no_below_34
#print axioms Domino32.kotani_witness
#print axioms PhaseDSwar.All24.D_2000_eq_34
EOF
