#!/usr/bin/env python3
"""Differential parity verifier between Lean 4.37.0 golden vectors and Python `ecoc_cert.py`."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path
from typing import Any


def _load_eval_vector() -> Any:
    repo_root = Path(__file__).resolve().parent.parent
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from python.ecoc_cert import eval_vector

    return eval_vector


def _pearson_binary(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n == 0:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def verify_parity(
    vectors_path: Path,
    receipt_path: Path | None = None,
    *,
    strict: bool = False,
    no_write: bool = False,
) -> dict[str, Any]:
    """Compare Lean-emitted golden vectors against exact Python `ecoc_cert.eval_vector`."""
    eval_vector = _load_eval_vector()
    raw_bytes = vectors_path.read_bytes()
    vectors_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    vectors: list[dict[str, Any]] = json.loads(raw_bytes.decode("utf-8"))

    matched = 0
    accept_count = 0
    reject_count = 0
    per_invariant: Counter[str] = Counter()
    mismatches: list[dict[str, Any]] = []
    lean_vals: list[float] = []
    py_vals: list[float] = []

    for row in vectors:
        expected = bool(row["expected"])
        actual = bool(eval_vector(row["params"]))
        inv = str(row["params"]["invariant"])
        per_invariant[inv] += 1
        if expected:
            accept_count += 1
        else:
            reject_count += 1
        lean_vals.append(1.0 if expected else 0.0)
        py_vals.append(1.0 if actual else 0.0)
        if actual == expected:
            matched += 1
        else:
            mismatches.append(
                {
                    "id": row["id"],
                    "label": row["label"],
                    "invariant": inv,
                    "expected": expected,
                    "actual": actual,
                }
            )

    total = len(vectors)
    max_abs_drift = max((abs(a - b) for a, b in zip(lean_vals, py_vals, strict=True)), default=0.0)
    pearson_r = _pearson_binary(lean_vals, py_vals)

    report: dict[str, Any] = {
        "schema_version": "ecoccert.parity.v1",
        "repo": "ecoccert-frontier",
        "vectors_sha256": vectors_sha256,
        "total_vectors": total,
        "matched_vectors": matched,
        "accept_vectors": accept_count,
        "reject_vectors": reject_count,
        "per_invariant_counts": dict(sorted(per_invariant.items())),
        "pearson_r": round(pearson_r, 12),
        "max_abs_drift": max_abs_drift,
        "mismatches": mismatches,
        "status": (
            "PASS"
            if total >= 128
            and matched == total
            and accept_count == reject_count
            and max_abs_drift == 0.0
            and abs(pearson_r - 1.0) < 1e-12
            else "FAIL"
        ),
    }

    if receipt_path is not None and not no_write:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(
            json.dumps(report, indent=2, sort_keys=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    if strict and report["status"] != "PASS":
        raise SystemExit(1)
    return report


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Verify Lean <-> Python ECOC golden-vector parity.")
    parser.add_argument(
        "--vectors",
        type=Path,
        default=repo_root / "artifacts" / "golden_vectors.json",
        help="Path to Lean-emitted golden_vectors.json.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=repo_root / "artifacts" / "parity_receipt.json",
        help="Path to write deterministic parity receipt JSON.",
    )
    parser.add_argument("--strict", action="store_true", help="Exit non-zero on any drift/mismatch.")
    parser.add_argument("--no-write", action="store_true", help="Do not write receipt to disk.")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON summary to stdout.")
    args = parser.parse_args(argv)

    report = verify_parity(
        args.vectors,
        receipt_path=args.out,
        strict=args.strict,
        no_write=args.no_write,
    )
    if args.pretty:
        print(json.dumps(report, indent=2))
    else:
        print(json.dumps(report))
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
