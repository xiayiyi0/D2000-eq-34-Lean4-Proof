# Unconditional Lean 4.20.0 Formal Proof of `D(2000) = 34`

This archive contains the complete, self-contained Lean 4.20.0 formalization and verification receipts for the unconditional proof of:

> **Theorem (`PhaseDSwar.All24.D_2000_eq_34`)**:
> 1. There exists a connected 34-cell polyomino (`Domino32.kotaniCells`) with exactly 2000 domino tilings.
> 2. Every canonical connected polyomino with strictly fewer than 34 cells has domino tiling count `≠ 2000`.

Hence $D(2000) = 34$ for Erich Friedman's *Math Magic* (May 2000) problem *"Counting Domino Tilings"*, settling the open gap between the previously known bounds $30 \le D(2000) \le 34$ (Kotani / Arimatsu).

## Axioms & Soundness Guarantees
- **Lean version**: `Lean 4.20.0` (zero external dependencies; **no Mathlib**).
- **Zero forbidden constructs**: no `sorry`, no `admit`, no `axiom`, no `sorryAx`, no `native_decide`, no `Lean.ofReduceBool`.
- **Verified axioms (`#print axioms`)**: every top-level theorem depends **strictly** on the three standard Lean 4 axioms:
  `[propext, Classical.choice, Quot.sound]`.

```text
'PhaseDSwar.All24.hPillar4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.no32' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.no_below_34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domino32.kotani_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.D_2000_eq_34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Directory Layout
- `lean/Domino32.lean` & `lean/Domino32/*.lean` (23 active modules + `PhaseCStrictAudit.lean`):
  - Upper bound witness (`Domino32.kotani_witness`), 3-row Fibonacci bound (`ThreeRow`), low-edge Kasteleyn/determinant bound `E ≤ 46` (`Kasteleyn`, `MatrixDet`, `MatrixIneq`, `Pillar2Bound`, `Pillar2`), and reduction of `|cells| < 34` to 24 bounding boxes of 32-cell boards (`Pillar3`, `BoundingBox`, `TailIteration`, `Pillar3Reduction`).
- `lean/PhaseDSwar/`:
  - `BrokenDP.lean`, `PlainVec.lean`, `Geometry.lean`, `PlainChecker.lean`: Exact broken-profile DP, binary-tree `Nat` vectors, column encoding (`E ≥ 47` σ-budget `spentCols ≤ 17 - a - b`), and sound certificate verifier.
  - `BridgeCompute.lean`: Definitional/structural isomorphism transferring `PhaseDCompute.ValidSearchState` to `PhaseDSwar.ValidSearchState`.
  - `All24.lean`: Unconditional closure (`hPillar4`, `no32`, `no_below_34`, `D_2000_eq_34`).
- `lean/PhaseDCompute/` & `lean/All24Numeric.lean`:
  - Standalone numeric certificate kernel and 24-box aggregator (916,134 search nodes + 902,805 exact `W`-table steps = 1,818,939 pure-kernel `decide` steps).
- `tools/`:
  - `gen_box.cpp`: Exact C++ certificate generator (no SWAR, no `min 2000` capping, no V4/D4 symmetry).
  - `run_box.py`: Multi-core parallel Lean 4 build & axiom verification runner.
- `receipts/`:
  - `FINAL-D2000-EQ-34-AXIOMS.log`: Verbatim `#check` and `#print axioms` output for the final unconditional theorems.
  - `ALL24-AXIOMS.log` & `ALL24-VERIFIED-SUMMARY.json`: Per-box statistics and axiom logs for all 24 bounding boxes.
  - `PHASE-C-DELIVERY.md`: Phase C strict audit summary (2,239 theorems, 0 forbidden axioms).
- `paper/main.tex`: arXiv-ready LaTeX paper (*An Unconditional Lean 4 Proof that $D(2000) = 34$*).
- `reproduce.sh`: End-to-end Lean 4.20.0 reproduction & axiom-audit script.
- `lean-toolchain`, `lakefile.toml`, `LICENSE`: Standard Lean 4.20.0 project metadata.
- `SHA256SUMS.txt`: SHA-256 checksums of all files in this archive.

## Reproduction

```bash
chmod +x reproduce.sh
./reproduce.sh
```

Requirements: `lean` 4.20.0 (`leanprover/lean4:v4.20.0`), `g++` (C++17), `python3`. On a 16-core machine (32+ GiB RAM), full generation and pure-kernel verification of all 24 boxes takes ~2.93 hours wall time (31.61 core-hours).
