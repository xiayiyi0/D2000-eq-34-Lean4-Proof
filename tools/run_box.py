#!/usr/bin/env python3
"""
16-core parallel Lean 4.20.0 box certificate generator, compiler, and axiom auditor.
Runs on the remote Linux compute container.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time

BASE_DIR = pathlib.Path(os.environ.get("REPO_ROOT", str(pathlib.Path(__file__).resolve().parent.parent)))
LEAN_BIN = pathlib.Path(os.environ.get("LEAN_BIN", shutil.which("lean") or "lean"))
STANDALONE_LIB = pathlib.Path(os.environ.get("STANDALONE_LIB", str(BASE_DIR / "build/lib/lean")))
PHASESWAR_LIB = pathlib.Path(os.environ.get("PHASESWAR_LIB", str(BASE_DIR / "build/lib/lean")))
PHASEC_LIB = pathlib.Path(os.environ.get("PHASEC_LIB", str(BASE_DIR / "build/lib/lean")))

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Ordered roughly from smallest to largest total steps
ALL_24_BOXES = [
    (4, 8), (5, 7), (4, 9), (4, 13), (6, 6), (4, 12), (4, 10), (4, 11),
    (5, 12), (6, 11), (5, 8), (5, 11), (5, 9), (5, 10),
    (7, 10), (6, 7), (8, 9), (6, 10),
    (6, 9), (6, 8), (7, 9), (7, 7), (7, 8), (8, 8),
]


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_gen_box(tools_dir: pathlib.Path) -> pathlib.Path:
    src = tools_dir / "gen_box.cpp"
    exe = tools_dir / "gen_box"
    if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
        print(f"[build] compiling {src} -> {exe}", flush=True)
        r = subprocess.run(
            ["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)],
            capture_output=True, text=True
        )
        if r.returncode != 0:
            print(r.stderr, file=sys.stderr)
            raise RuntimeError("g++ failed")
    return exe


def compile_mod(box_dir: pathlib.Path, box_mod: str, sub_mod: str, lean_path: str, resume: bool):
    src = box_dir / "lean" / box_mod / f"{sub_mod}.lean"
    out = box_dir / "build/lib/lean" / box_mod / f"{sub_mod}.olean"
    if resume and out.exists() and out.stat().st_mtime >= src.stat().st_mtime:
        return (sub_mod, 0.0, True)
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    r = subprocess.run(
        [
            str(LEAN_BIN), "-j1", "-s", "65536",
            "-R", str(box_dir / "lean"),
            "-o", str(out),
            str(src),
        ],
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.monotonic() - t0
    if r.returncode != 0 or r.stderr.strip() or r.stdout.strip():
        msg = f"FAIL {box_mod}.{sub_mod} (rc={r.returncode}, {dt:.2f}s):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        raise RuntimeError(msg)
    return (sub_mod, dt, False)


def audit_axioms(box_dir: pathlib.Path, box_mod: str, lean_path: str) -> dict:
    audit_src = (
        f"import {box_mod}.Search\n"
        f"#print axioms {box_mod}.validRoot\n"
        f"#print axioms {box_mod}.box_ne_2000\n"
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    r = subprocess.run(
        [str(LEAN_BIN), "-j1", "-s", "65536", "--stdin"],
        input=audit_src,
        env=env,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0 or r.stderr.strip():
        raise RuntimeError(f"Axiom audit failed for {box_mod}:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
    lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
    parsed = {}
    for ln in lines:
        if "depends on axioms:" in ln:
            lhs, rhs = ln.split("depends on axioms:", 1)
            thm = lhs.strip().strip("'")
            rhs = rhs.strip().strip("[]")
            axs = [x.strip() for x in rhs.split(",") if x.strip()]
            bad = [x for x in axs if x not in ALLOWED_AXIOMS]
            if bad:
                raise RuntimeError(f"Disallowed axioms on {thm}: {bad}")
            parsed[thm] = axs
        elif "does not depend on any axioms" in ln:
            thm = ln.split("does not depend", 1)[0].strip().strip("'")
            parsed[thm] = []
    if f"{box_mod}.validRoot" not in parsed or f"{box_mod}.box_ne_2000" not in parsed:
        raise RuntimeError(f"Missing expected theorems in axiom audit output:\n{r.stdout}")
    return parsed


def run_one_box(a: int, b: int, ns: str, jobs: int, clean_shards: bool, resume: bool,
                w_chunk: int = 0, agg_chunk: int = 0, s_chunk: int = 0) -> dict:
    box_mod = f"Box_{a}x{b}"
    work_root = BASE_DIR / "boxes_20261202" / ns
    box_dir = work_root / box_mod
    verified_file = box_dir / "VERIFIED.json"
    if resume and verified_file.exists():
        data = json.loads(verified_file.read_text(encoding="utf-8"))
        print(f"[skip] {box_mod} already verified ({data['wall_sec']:.1f}s)", flush=True)
        return data

    t_start = time.monotonic()
    tools_dir = BASE_DIR / "tools"
    gen_exe = ensure_gen_box(tools_dir)

    manifest_path = box_dir / "manifest.json"
    if not (resume and manifest_path.exists()):
        if box_dir.exists():
            shutil.rmtree(box_dir)
        box_dir.mkdir(parents=True, exist_ok=True)
        cmd = [str(gen_exe), str(a), str(b), str(box_dir), "--ns", ns]
        if w_chunk > 0:
            cmd += ["--w-chunk", str(w_chunk)]
        if agg_chunk > 0:
            cmd += ["--agg-chunk", str(agg_chunk)]
        if s_chunk > 0:
            cmd += ["--s-chunk", str(s_chunk)]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"gen_box failed for {box_mod}:\n{r.stderr}\n{r.stdout}")
        print(f"[gen] {r.stdout.strip()}", flush=True)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if ns == "PhaseDCompute":
        lean_path = f"{box_dir / 'build/lib/lean'}:{STANDALONE_LIB}"
    else:
        lean_path = f"{box_dir / 'build/lib/lean'}:{PHASESWAR_LIB}:{PHASEC_LIB}"

    stage_timings = []
    total_cpu_sec = 0.0
    for stage in manifest["stages"]:
        sname = stage["name"]
        mods = stage["mods"]
        st0 = time.monotonic()
        if len(mods) == 1:
            _, dt, skipped = compile_mod(box_dir, box_mod, mods[0], lean_path, resume)
            total_cpu_sec += dt
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
                futs = [ex.submit(compile_mod, box_dir, box_mod, m, lean_path, resume) for m in mods]
                done_cnt = 0
                for f in concurrent.futures.as_completed(futs):
                    m, dt, skipped = f.result()
                    total_cpu_sec += dt
                    done_cnt += 1
                    if len(mods) >= 32 and (done_cnt % max(1, len(mods) // 4) == 0 or done_cnt == len(mods)):
                        print(f"  [{box_mod} {sname}] {done_cnt}/{len(mods)} ({time.monotonic()-st0:.1f}s)", flush=True)
        sdt = time.monotonic() - st0
        stage_timings.append({"stage": sname, "count": len(mods), "wall_sec": round(sdt, 2)})
        if sdt >= 2.0 or sname in ("Layers", "Search", "Search_shards"):
            print(f"[stage] {box_mod} {sname} ({len(mods)} mods): {sdt:.2f}s", flush=True)

    axioms = audit_axioms(box_dir, box_mod, lean_path)
    wall_sec = time.monotonic() - t_start
    search_olean = box_dir / "build/lib/lean" / box_mod / "Search.olean"
    receipt = {
        "box": f"{a}x{b}",
        "boxMod": box_mod,
        "namespace": ns,
        "stats": manifest["stats"],
        "wall_sec": round(wall_sec, 2),
        "cpu_sec": round(total_cpu_sec, 2),
        "speedup": round(total_cpu_sec / max(0.01, wall_sec), 2),
        "axioms": axioms,
        "search_olean_sha256": sha256_file(search_olean),
        "stages": stage_timings,
        "verified_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }

    if clean_shards:
        # Remove intermediate shard .lean sources (keep BandCols, W_*, Agg_*, Layers, Search .lean and all .olean)
        lean_dir = box_dir / "lean" / box_mod
        removed = 0
        for p in lean_dir.glob("*.lean"):
            if "_s" in p.stem or p.stem.startswith("S_"):
                p.unlink()
                removed += 1
        receipt["cleaned_shard_lean_files"] = removed

    verified_file.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"[VERIFIED] {box_mod} ({ns}): wall={wall_sec:.2f}s cpu={total_cpu_sec:.2f}s "
        f"({receipt['speedup']}x) axioms={axioms}",
        flush=True,
    )
    return receipt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("boxes", nargs="+", help="Box specs like 4x9, or 'all24'")
    ap.add_argument("--ns", default="PhaseDCompute", choices=["PhaseDCompute", "PhaseDSwar"])
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--clean-shards", action="store_true")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--w-chunk", type=int, default=0)
    ap.add_argument("--agg-chunk", type=int, default=0)
    ap.add_argument("--s-chunk", type=int, default=0)
    args = ap.parse_args()

    todo = []
    for spec in args.boxes:
        if spec == "all24":
            todo.extend(ALL_24_BOXES)
        else:
            a_s, b_s = spec.lower().split("x")
            todo.append((int(a_s), int(b_s)))

    t_all = time.monotonic()
    results = []
    for a, b in todo:
        res = run_one_box(a, b, args.ns, args.jobs, args.clean_shards, args.resume,
                          args.w_chunk, args.agg_chunk, args.s_chunk)
        results.append(res)

    tot_wall = time.monotonic() - t_all
    print(f"\n=== DONE {len(results)}/{len(todo)} boxes in {tot_wall:.2f}s ===", flush=True)


if __name__ == "__main__":
    main()
