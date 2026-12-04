# Unconditional Lean 4.20.0 Formal Proof of `D(2000) = 34`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24753020.svg)](https://doi.org/10.5281/zenodo.24753020)

This repository contains the complete, self-contained Lean 4.20.0 formalization, C++ certificate generator, verification receipts, and paper for the unconditional proof of:

> **Reviewer Entry Point (`lean/Statement.lean` — `Statement.D_2000_eq_34`)**:
> ```lean
> def Achievable (n k : Nat) : Prop :=
>   ∃ cells : List Cell,
>     List.Pairwise (fun a b => cellLt a b = true) cells ∧
>     BoardConnected cells ∧
>     cells.length = k ∧
>     TilingCount cells = n
>
> def IsMinDominoArea (n k : Nat) : Prop :=
>   Achievable n k ∧ ∀ m < k, ¬ Achievable n m
>
> theorem D_2000_eq_34 : IsMinDominoArea 2000 34
> ```

Hence $D(2000) = 34$ for Erich Friedman's May 2000 *Math Magic* Problem of the Month, settling the open gap between $30 \le D(2000) \le 34$.

## Axioms & Soundness Guarantees
- **Lean version**: `Lean 4.20.0` (`lean-toolchain` + `lake-manifest.json`, **zero external dependencies / no Mathlib**).
- **Zero forbidden constructs**: no `sorry`, no `admit`, no `axiom`, no `sorryAx`, no `native_decide`, no `Lean.ofReduceBool`.
- **Verified axioms (`#print axioms`)**: every top-level theorem depends **strictly** on the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`:

```text
'Statement.D_2000_eq_34' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.hPillar4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.no32' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.no_below_34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Domino32.kotani_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhaseDSwar.All24.D_2000_eq_34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Directory Layout
- `lean/Statement.lean`: Standalone reviewer entry point stating `IsMinDominoArea 2000 34` (`D(2000) = 34`).
- `lean/Domino32.lean` & `lean/Domino32/*.lean` (23 active modules + `PhaseCStrictAudit.lean`):
  - Kotani 34-cell witness (`Kotani`, `Witness`), 3-row Fibonacci bound (`ThreeRow`), low-edge Kasteleyn/determinant bound `E ≤ 46` (`Kasteleyn`, `MatrixDet`, `MatrixIneq`, `Pillar2Bound`, `Pillar2`), and reduction of `|cells| < 34` to 24 bounding boxes of 32-cell boards (`Pillar3`, `BoundingBox`, `TailIteration`, `Pillar3Reduction`).
- `lean/PhaseDCompute.lean` & `lean/PhaseDCompute/*.lean` & `lean/All24Numeric.lean`:
  - Standalone numeric certificate kernel and 24-box aggregator (916,134 search nodes + 902,805 exact `W`-table steps = 1,818,939 pure-kernel `decide` steps).
- `lean/PhaseDSwar/`:
  - `BrokenDP.lean`, `PlainVec.lean`, `Geometry.lean`, `PlainChecker.lean`: Exact broken-profile DP, binary-tree `Nat` vectors, column encoding (`E ≥ 47` $\sigma$-budget `spentCols ≤ 17 - a - b`), and sound certificate verifier.
  - `BridgeCompute.lean`: Structural isomorphism transferring `PhaseDCompute.ValidSearchState` to `PhaseDSwar.ValidSearchState`.
  - `All24.lean`: Unconditional closure (`hPillar4`, `no32`, `no_below_34`, `D_2000_eq_34`).
- `tools/`:
  - `gen_box.cpp`: Exact C++ certificate generator (no SWAR, no `min 2000` capping, no V4/D4 symmetry).
  - `run_box.py`: Multi-core parallel Lean 4 build & axiom verification runner.
- `paper/main.tex` & `paper/main.pdf`: arXiv-ready paper (*Determining $D(2000) = 34$: A Kasteleyn–Schur Bound and Verified Exhaustive Reduction*, 16 pages including formal-verification appendices).
- `receipts/`:
  - `FINAL-D2000-EQ-34-AXIOMS.log`: Verbatim `#check` and `#print axioms` output for `Statement.D_2000_eq_34` and `PhaseDSwar.All24.*`.
  - `ALL24-AXIOMS.log` & `ALL24-VERIFIED-SUMMARY.json`: Per-box statistics and axiom logs for all 24 bounding boxes.
  - `PHASE-C-DELIVERY.md`: Phase C strict audit summary (2,239 theorems, 0 forbidden axioms).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `reproduce.sh`, `LICENSE`, `SHA256SUMS.txt`.

## Building & Clean-Room Reproduction

### 1. Static theory, verifier, and bridge modules (via Lake)
```bash
lake build
```
This compiles all static modules (`Domino32`, `PhaseDCompute`, `PhaseDSwar.{BrokenDP, PlainVec, Geometry, PlainChecker, BridgeCompute}`).

### 2. Full end-to-end clean-room verification (all 24 boxes + `Statement.D_2000_eq_34`)
```bash
chmod +x reproduce.sh
./reproduce.sh
```
By default, `./reproduce.sh` wipes `build/` and `boxes_20261202/`, disables `--resume`, retains all generated shard `.lean` files, compiles every static and generated module from scratch, compiles `All24Numeric`, `PhaseDSwar.All24`, and `Statement`, and runs the final `#print axioms` audit. (Pass `RESUME=1` or `CLEAN_SHARDS=1` only if explicitly desired.)

Requirements: `lean` 4.20.0 (`leanprover/lean4:v4.20.0`), `g++` (C++17), `python3`. On a 16-core machine (32+ GiB RAM), full generation and pure-kernel verification of all 24 boxes takes ~2.93 hours wall time (31.61 core-hours).
