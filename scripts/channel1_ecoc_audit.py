#!/usr/bin/env python3
"""Strictly read-only Channel-1 ECOC Certified Robustness & Outward FP Audit.

Runs deterministic exact-rational ECOC-HD (order-statistic) and ECOC-SD (`QInterval`
pairwise margin) certification across Hadamard-7, Hadamard-8, BCH-(7,4,3), and One-Hot-4
codebooks, demonstrating:
1. ECOC-HD order-statistic certified radius amplification (`r_{(t+1)} > r_{(1)}`) vs One-Hot.
2. ECOC-SD strict soft-over-hard dominance when `> t` weak coordinates flip simultaneously.
3. Outward IEEE-754 ULP widening (`math.nextafter`) catching unpadded float rounding mirages.
4. Strictly read-only SQLite URI (`?mode=ro`) inspection if an optional read-only audit DB
   is supplied, with `0` external writes and `0` host-path leakage.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sqlite3
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


def _load_ecoc() -> Any:
    repo_root = Path(__file__).resolve().parent.parent
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    import python.ecoc_cert as ecoc

    return ecoc


def _audit_optional_ro_sqlite(db_path: Path | None) -> dict[str, Any]:
    """Open an optional SQLite file strictly with `?mode=ro` (`0` writes)."""
    if db_path is None or not db_path.is_file():
        return {"mode": "synthetic_deterministic", "external_db_opened": False, "external_writes": 0}
    uri = f"{db_path.resolve().as_uri()}?mode=ro"
    conn = sqlite3.connect(uri, uri=True)
    try:
        cur = conn.execute("SELECT COUNT(*) FROM sqlite_master WHERE type='table'")
        row = cur.fetchone()
        table_count = int(row[0]) if row else 0
    finally:
        conn.close()
    return {
        "mode": "sqlite_ro_plus_synthetic",
        "external_db_opened": True,
        "external_table_count": table_count,
        "external_writes": 0,
    }


def run_channel1_audit(db_path: Path | None = None) -> dict[str, Any]:
    """Execute deterministic Channel-1 ECOC-HD / ECOC-SD calibration audit."""
    ecoc = _load_ecoc()
    ro_info = _audit_optional_ro_sqlite(db_path)

    # Calibrated sorted per-bit certified radii (e.g. from randomized smoothing / IBP per bit)
    radii_4 = [Fraction(1, 10), Fraction(2, 10), Fraction(4, 10), Fraction(7, 10)]
    radii_7 = [
        Fraction(1, 10),
        Fraction(25, 100),
        Fraction(40, 100),
        Fraction(55, 100),
        Fraction(70, 100),
        Fraction(85, 100),
        Fraction(95, 100),
    ]
    radii_8 = [
        Fraction(8, 100),
        Fraction(24, 100),
        Fraction(36, 100),
        Fraction(50, 100),
        Fraction(64, 100),
        Fraction(76, 100),
        Fraction(88, 100),
        Fraction(96, 100),
    ]

    codebook_specs: list[tuple[str, int, int, Any, list[Fraction]]] = [
        ("OneHot-4", 4, 2, ecoc.ONEHOT4_MATRIX, radii_4),
        ("BCH-7-4-3", 7, 3, ecoc.BCH743_MATRIX, radii_7),
        ("Hadamard-7", 7, 4, ecoc.HADAMARD7_MATRIX, radii_7),
        ("Hadamard-8", 8, 4, ecoc.HADAMARD8_MATRIX, radii_8),
    ]

    codebook_rows: list[dict[str, Any]] = []
    for name, len_l, d_min, mat, radii in codebook_specs:
        valid = ecoc.ec08_check_code_matrix(len_l, d_min, mat)
        t_budget = ecoc.hard_flip_budget(d_min)
        r_onehot_base = radii[0]
        r_hard = ecoc.certified_hard_radius(d_min, radii)
        amp_ratio = r_hard / r_onehot_base
        eps_probe = r_hard - Fraction(1, 1000)
        order_cert = ecoc.ec03_check_order_stat_radius(d_min, eps_probe, radii)
        codebook_rows.append(
            {
                "codebook": name,
                "num_classes": len(mat),
                "code_length": len_l,
                "d_min": d_min,
                "flip_budget_t": t_budget,
                "matrix_valid": valid,
                "r_onehot_baseline": str(r_onehot_base),
                "r_hard_certified": str(r_hard),
                "radius_amplification_ratio": round(float(amp_ratio), 6),
                "order_stat_probe_certified": order_cert,
            }
        )

    # ECOC-SD vs ECOC-HD dominance probe on Hadamard-7 (target class 0 vs rival class 1, d_H = 4, t = 1)
    # Two disagreeing coordinates are weak/flipped [-1/4, 0], two are strong [4/5, 1] -> soft lo = +11/10 > 0
    h7_scores = [
        ecoc.QInterval(Fraction(-1, 4), Fraction(0)),
        ecoc.QInterval(Fraction(4, 5), Fraction(1)),
        ecoc.QInterval(Fraction(-1, 4), Fraction(0)),
        ecoc.QInterval(Fraction(4, 5), Fraction(1)),
        ecoc.QInterval(Fraction(4, 5), Fraction(1)),
        ecoc.QInterval(Fraction(4, 5), Fraction(1)),
        ecoc.QInterval(Fraction(4, 5), Fraction(1)),
    ]
    disagree_01 = ecoc.disagree_intervals(ecoc.HADAMARD7_MATRIX[0], ecoc.HADAMARD7_MATRIX[1], h7_scores)
    soft_iv = ecoc.soft_margin_interval(disagree_01)
    weak_bits = ecoc.count_weak_lower_bits(disagree_01)
    soft_beats_hard = ecoc.ec05_check_soft_over_hard(4, disagree_01)

    # Outward IEEE-754 rounding guard test (EC07): reject 0.0005 vs 0.001 pad; accept 0.5 margin
    fp_safe_iv = ecoc.fp_to_outward_interval(0.5, ulp_steps=4)
    fp_mirage_caught = not ecoc.ec07_check_fp_gate(Fraction(1, 2000), Fraction(1, 1000), Fraction(1, 1000))
    fp_safe_accepted = ecoc.ec07_check_fp_gate(fp_safe_iv.lo, Fraction(1, 1000000), Fraction(1, 1000))

    all_ok = (
        all(r["matrix_valid"] and r["order_stat_probe_certified"] for r in codebook_rows)
        and soft_beats_hard
        and fp_mirage_caught
        and fp_safe_accepted
        and ro_info["external_writes"] == 0
    )

    payload: dict[str, Any] = {
        "schema_version": "ecoccert.channel1_audit.v1",
        "repo": "ecoccert-frontier",
        "read_only": True,
        "external_writes": 0,
        "sqlite_audit": ro_info,
        "codebook_radius_amplification": codebook_rows,
        "soft_over_hard_hadamard7_probe": {
            "d_min": 4,
            "hard_flip_budget_t": 1,
            "disagree_coord_count": len(disagree_01),
            "weak_or_flipped_bits": weak_bits,
            "soft_margin_lo": str(soft_iv.lo),
            "soft_margin_hi": str(soft_iv.hi),
            "hard_decoding_certifies": weak_bits <= 1,
            "soft_decoding_certifies": ecoc.ec04_check_soft_cert(disagree_01),
            "soft_strictly_dominates_hard": soft_beats_hard,
        },
        "outward_ieee754_gate": {
            "mirage_1_2000_vs_1_1000_rejected": fp_mirage_caught,
            "ulp4_widened_0_5_accepted": fp_safe_accepted,
            "ulp4_interval_width_positive": fp_safe_iv.width() > 0,
        },
        "status": "PASS" if all_ok else "FAIL",
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    payload["deterministic_receipt_sha256"] = digest
    return payload


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Read-only Channel-1 ECOC certification audit.")
    parser.add_argument("--db", type=Path, default=None, help="Optional read-only SQLite DB path.")
    parser.add_argument(
        "--out",
        type=Path,
        default=repo_root / "artifacts" / "channel1_ecoc_audit_receipt.json",
        help="Output JSON receipt path.",
    )
    parser.add_argument("--no-write", action="store_true", help="Do not write receipt to disk.")
    parser.add_argument("--strict", action="store_true", help="Exit non-zero if audit fails.")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON output.")
    args = parser.parse_args(argv)

    receipt = run_channel1_audit(db_path=args.db)
    if not args.no_write:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2) if args.pretty else json.dumps(receipt))
    if args.strict and receipt["status"] != "PASS":
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
