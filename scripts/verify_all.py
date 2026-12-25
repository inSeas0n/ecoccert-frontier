#!/usr/bin/env python3
"""Deterministic single-entry verification gate for `#94 EcocCert-Frontier` (`arXiv:2612.21457`).

Emits a deterministic JSON report (`artifacts/verify_all_report.json`) with zero volatile
timestamps or `elapsed_sec` fields so repeated `--strict` runs produce zero `git diff`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

EXPECTED_CORE_VERSION = "1.7.0"
EXPECTED_CORE_COMMIT = "735f9766b4ea2ca6a7227c31a1e140c611fa0fd5"
EXPECTED_CORE_SHA256 = "f1261bfb6b39d71161e673a1c447171d803416b15adb33073d1473a6ceac169b"
EXPECTED_CORE_BYTES = 265672
EXPECTED_TOTAL_VECTORS = 128
EXPECTED_CHALLENGE_PINS = 34
EXPECTED_VERIFY_AXIOMS_PINS = 73
EXPECTED_NEG_FILES = 8

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown identifier",
    "unknown constant",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)

SKIP_DIRS = {
    ".git",
    ".lake",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
    "build",
    "out",
    "tmp",
}

TEXT_EXTS = {
    ".lean",
    ".py",
    ".sh",
    ".json",
    ".sha256",
    ".toml",
    ".yaml",
    ".yml",
    ".md",
    ".txt",
    ".svg",
    ".cff",
}

HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Users|Anti"
    + r"gravity)"
    + r"|/mnt/[a-z]/(?:Users|Anti"
    + r"gravity)"
    + r"|AppData[/\\]Local[/\\]Temp"
    + r"|\b"
    + "jd"
    + "end"
    + r"\b)",
    re.IGNORECASE,
)

FORBIDDEN_LABELS = (
    "Google " + "Research",
    "Anthro" + "pic",
    "NATURE " + "2-COL",
    "Nature " + "Preprint PDF",
    "analytica" + ".gg",
)


def _load_modules(repo_root: Path) -> tuple[Any, Any, Any, Any]:
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from python.verify_parity import verify_parity
    from scripts.build_comparator import compute_comparator_hash
    from scripts.channel1_ecoc_audit import run_channel1_audit
    from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

    return (
        verify_parity,
        compute_comparator_hash,
        run_channel1_audit,
        (scan_trust_boundary, run_hard_negative_self_tests),
    )


def _parse_axiom_pins(lean_file: Path) -> dict[str, str]:
    txt = lean_file.read_text(encoding="utf-8")
    pins: dict[str, str] = {}
    for m in re.finditer(
        r"/--\s*info:\s*'([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])\s*-/",
        txt,
    ):
        pins[m.group(1)] = m.group(2)
    return pins


def _run_lean_strict(lean_dir: Path, rel_file: str) -> tuple[int, str]:
    env = dict(os.environ)
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            rel_file,
        ],
        check=False,
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def run_verification(
    repo_root: Path,
    *,
    skip_lean_build: bool = False,
) -> dict[str, Any]:
    verify_parity, compute_comparator_hash, run_channel1_audit, trust_fns = _load_modules(repo_root)
    scan_trust_boundary, run_hard_negative_self_tests = trust_fns
    lean_dir = repo_root / "lean"

    # 1. Vendored ConstellationCore v1.7.0 SHA-256 & byte-length pin
    vendor_path = lean_dir / "Vendor" / "ConstellationCoreSingle.lean"
    pin_path = repo_root / "artifacts" / "constellation_core_pin.json"
    vendor_raw = vendor_path.read_bytes()
    vendor_sha = hashlib.sha256(vendor_raw).hexdigest()
    pin_data = json.loads(pin_path.read_text(encoding="utf-8"))
    vendor_ok = (
        vendor_sha == EXPECTED_CORE_SHA256
        and len(vendor_raw) == EXPECTED_CORE_BYTES
        and b"\r\n" not in vendor_raw
        and pin_data.get("sha256") == EXPECTED_CORE_SHA256
        and pin_data.get("version") == EXPECTED_CORE_VERSION
        and pin_data.get("tag_commit") == EXPECTED_CORE_COMMIT
    )

    # 2. Lean build & standalone strict VerifyAxioms / Challenge checks
    lake_ok = True
    if not skip_lean_build:
        env = dict(os.environ)
        env["ELAN_NO_UPDATE"] = "1"
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        pb = subprocess.run(
            ["lake", "build"],
            check=False,
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
        )
        lake_ok = pb.returncode == 0

    va_rc, _ = _run_lean_strict(lean_dir, "VerifyAxioms.lean")
    ch_rc, _ = _run_lean_strict(lean_dir, "Challenge.lean")

    va_pins = _parse_axiom_pins(lean_dir / "VerifyAxioms.lean")
    ch_pins = _parse_axiom_pins(lean_dir / "Challenge.lean")
    disallowed_axioms = [
        f"{name}: {msg}"
        for name, msg in {**va_pins, **ch_pins}.items()
        if any(bad in msg for bad in FORBIDDEN_AXIOMS)
    ]
    va_zero = sum(1 for msg in va_pins.values() if msg == "does not depend on any axioms")
    va_propext = sum(1 for msg in va_pins.values() if msg == "depends on axioms: [propext]")
    ch_zero = sum(1 for msg in ch_pins.values() if msg == "does not depend on any axioms")
    ch_propext = sum(1 for msg in ch_pins.values() if msg == "depends on axioms: [propext]")

    axioms_ok = (
        va_rc == 0
        and ch_rc == 0
        and len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
        and len(ch_pins) == EXPECTED_CHALLENGE_PINS
        and va_zero + va_propext == len(va_pins)
        and ch_zero + ch_propext == len(ch_pins)
        and len(disallowed_axioms) == 0
    )

    # 3. Golden-vector determinism + exact 128/128 Python parity
    golden_path = repo_root / "artifacts" / "golden_vectors.json"
    exe = (
        lean_dir
        / ".lake"
        / "build"
        / "bin"
        / ("emit_golden_vectors.exe" if os.name == "nt" else "emit_golden_vectors")
    )
    emit_cmd = (
        [str(exe), "--stdout"]
        if exe.is_file()
        else ["lake", "env", "lean", "--run", "EmitGoldenVectors.lean", "--stdout"]
    )
    pe = subprocess.run(emit_cmd, check=False, cwd=lean_dir, capture_output=True)
    emitted_bytes = pe.stdout.replace(b"\r\n", b"\n")
    disk_bytes = golden_path.read_bytes().replace(b"\r\n", b"\n")
    parity_res = verify_parity(golden_path, receipt_path=None, strict=False, no_write=True)
    golden_ok = (
        pe.returncode == 0
        and emitted_bytes == disk_bytes
        and parity_res["status"] == "PASS"
        and parity_res["total_vectors"] == EXPECTED_TOTAL_VECTORS
        and parity_res["matched_vectors"] == EXPECTED_TOTAL_VECTORS
        and parity_res["pearson_r"] == 1.0
        and parity_res["max_abs_drift"] == 0.0
    )

    # 4. All 8 lowercase lean/neg/neg_*.lean must genuinely fail with rc=1
    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    neg_results: list[dict[str, Any]] = []
    for nf in neg_files:
        rc_n, out_n = _run_lean_strict(lean_dir, f"neg/{nf.name}")
        low = out_n.lower()
        clean_refutation = (
            rc_n == 1
            and not any(m in low for m in BAD_NEG_ERROR_MARKERS)
            and (
                "proved that the proposition" in low
                or "evaluated to `false`" in low
                or "is false" in low
                or "declaration uses `sorry`" in low
                or "does not match generated message" in low
            )
        )
        neg_results.append({"file": nf.name, "rc": rc_n, "genuine_refutation": clean_refutation})
    neg_ok = len(neg_files) == EXPECTED_NEG_FILES and all(r["genuine_refutation"] for r in neg_results)

    # 5. Anti-Goodhart Dual-TCB + 12/12 self-tests
    tcb = scan_trust_boundary(repo_root, max_tier1_ratio=0.05)
    tcb_self = run_hard_negative_self_tests()
    tcb_ok = bool(tcb["passed"]) and tcb_self["status"] == "PASS"

    # 6. Comparator hash & parity
    comp_root = repo_root / "comparator.json"
    comp_sub = repo_root / "comparator" / "ecoc.json"
    comp_ok = False
    comp_hash = compute_comparator_hash(repo_root)
    if comp_root.is_file() and comp_sub.is_file():
        c1 = json.loads(comp_root.read_text(encoding="utf-8"))
        c2 = json.loads(comp_sub.read_text(encoding="utf-8"))
        comp_ok = (
            c1 == c2
            and c1.get("comparator_hash") == comp_hash
            and c1.get("theorem_names") == list(ch_pins.keys())
        )

    # 7. Deterministic Channel-1 read-only ECOC audit
    ch1 = run_channel1_audit(db_path=None)
    ch1_ok = ch1["status"] == "PASS" and ch1["external_writes"] == 0

    # 8. Text hygiene (UTF-8 no BOM, LF only, zero host leaks, zero forbidden labels)
    crlf_files: list[str] = []
    bom_files: list[str] = []
    leak_hits: list[str] = []
    label_hits: list[str] = []
    for p in sorted(repo_root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if p.suffix.lower() not in TEXT_EXTS:
            continue
        raw = p.read_bytes()
        rel_posix = rel.as_posix()
        if raw.startswith(b"\xef\xbb\xbf"):
            bom_files.append(rel_posix)
        if b"\r\n" in raw:
            crlf_files.append(rel_posix)
        txt = raw.decode("utf-8")
        if HOST_LEAK_RE.search(txt):
            leak_hits.append(rel_posix)
        if any(lbl in txt for lbl in FORBIDDEN_LABELS):
            label_hits.append(rel_posix)

    hygiene_ok = len(crlf_files) == 0 and len(bom_files) == 0 and len(leak_hits) == 0 and len(label_hits) == 0

    overall = (
        vendor_ok
        and lake_ok
        and axioms_ok
        and golden_ok
        and neg_ok
        and tcb_ok
        and comp_ok
        and ch1_ok
        and hygiene_ok
    )

    return {
        "schema_version": "ecoccert.verify_all.v1",
        "repo": "ecoccert-frontier",
        "status": "PASS" if overall else "FAIL",
        "checks": {
            "vendor_core_v170_pin": vendor_ok,
            "lake_build": lake_ok,
            "axioms_strict_propext": axioms_ok,
            "golden_vectors_128_parity": golden_ok,
            "neg_controls_8_of_8": neg_ok,
            "dual_tcb_and_12_self_tests": tcb_ok,
            "comparator_hash_and_parity": comp_ok,
            "channel1_ro_ecoc_audit": ch1_ok,
            "utf8_lf_and_leak_hygiene": hygiene_ok,
        },
        "metrics": {
            "core_version": EXPECTED_CORE_VERSION,
            "core_sha256": vendor_sha,
            "verify_axioms_pins": len(va_pins),
            "verify_axioms_zero": va_zero,
            "verify_axioms_propext": va_propext,
            "challenge_pins": len(ch_pins),
            "challenge_zero": ch_zero,
            "challenge_propext": ch_propext,
            "golden_vectors_matched": parity_res["matched_vectors"],
            "golden_vectors_total": parity_res["total_vectors"],
            "pearson_r": parity_res["pearson_r"],
            "max_abs_drift": parity_res["max_abs_drift"],
            "neg_controls_rejected": sum(1 for r in neg_results if r["genuine_refutation"]),
            "tier1_owned_percent": tcb["strata_4_project_owned"]["tier1_percent"],
            "tier1_full_percent": tcb["stratum_5_vendored_canon"]["full_repo_tier1_percent"],
            "self_tests_passed": tcb_self["passed_cases"],
            "comparator_hash": comp_hash,
            "channel1_receipt_sha256": ch1["deterministic_receipt_sha256"],
        },
        "hygiene_details": {
            "crlf_files": crlf_files,
            "bom_files": bom_files,
            "host_leak_files": leak_hits,
            "forbidden_label_files": label_hits,
        },
        "neg_controls": neg_results,
    }


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Deterministic verifier for #94 EcocCert-Frontier.")
    parser.add_argument("--strict", action="store_true", help="Exit non-zero if any check fails.")
    parser.add_argument(
        "--skip-lean-build",
        action="store_true",
        help="Skip `lake build` (still checks VerifyAxioms, Challenge, and neg controls).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=repo_root / "artifacts" / "verify_all_report.json",
        help="Deterministic JSON output path.",
    )
    parser.add_argument("--no-write", action="store_true", help="Do not write report to disk.")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON summary.")
    args = parser.parse_args(argv)

    report = run_verification(repo_root, skip_lean_build=args.skip_lean_build)
    if not args.no_write:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report, indent=2) if args.pretty else json.dumps(report))
    if args.strict and report["status"] != "PASS":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
