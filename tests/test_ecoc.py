"""Comprehensive pytest suite for `#94 EcocCert-Frontier` (`arXiv:2612.21457`)."""

from __future__ import annotations

import json
import math
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path

from python.ecoc_cert import (
    BCH743_MATRIX,
    HADAMARD7_MATRIX,
    HADAMARD8_MATRIX,
    ONEHOT4_MATRIX,
    QInterval,
    certified_hard_radius,
    count_weak_lower_bits,
    disagree_intervals,
    ec01_check_ops,
    ec02_check_hard_cert,
    ec03_check_order_stat_radius,
    ec04_check_soft_cert,
    ec05_check_soft_over_hard,
    ec06_check_onehot_gen,
    ec07_check_fp_gate,
    ec08_check_code_matrix,
    fp_to_outward_interval,
    hamming_dist,
    hard_flip_budget,
    max_flips_at_radius,
    soft_margin_interval,
)
from python.verify_parity import verify_parity
from scripts.build_comparator import compute_comparator_hash
from scripts.channel1_ecoc_audit import run_channel1_audit
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent


def _assert_raises_value_error(fn: Callable[[], object]) -> None:
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("Expected ValueError was not raised")


def test_qinterval_pillar13_algebra_and_enclosure() -> None:
    iv_a = QInterval(Fraction(1, 2), Fraction(3, 2))
    iv_b = QInterval(Fraction(-1, 4), Fraction(3, 4))
    x, y, pad = Fraction(1, 1), Fraction(1, 4), Fraction(1, 8)
    assert iv_a.contains(x)
    assert iv_b.contains(y)
    assert iv_a.add(iv_b).contains(x + y)
    assert iv_a.neg().contains(-x)
    assert iv_a.sub(iv_b).contains(x - y)
    wide = iv_a.widen_pad(pad)
    assert wide.contains(x)
    assert iv_a.subset_of(wide)
    assert wide.width() == iv_a.width() + 2 * pad
    _assert_raises_value_error(lambda: iv_a.widen_pad(Fraction(-1, 8)))
    _assert_raises_value_error(lambda: QInterval(Fraction(2, 1), Fraction(1, 1)))


def test_outward_ieee754_nextafter_and_w7_mirage() -> None:
    iv = fp_to_outward_interval(0.1, ulp_steps=2)
    assert iv.lo < Fraction(0.1) < iv.hi
    assert iv.width() > 0
    _assert_raises_value_error(lambda: fp_to_outward_interval(math.nan))
    # W7: unpadded mirage 1/2000 vs eps=1/1000 must fail
    assert not ec07_check_fp_gate(Fraction(1, 2000), Fraction(1, 1000), Fraction(1, 1000))
    assert ec07_check_fp_gate(Fraction(1, 2), Fraction(1, 1000), Fraction(1, 1000))


def test_ecoc_hd_and_order_statistic_radius() -> None:
    assert hard_flip_budget(2) == 0
    assert hard_flip_budget(3) == 1
    assert hard_flip_budget(4) == 1
    assert hard_flip_budget(5) == 2
    assert ec02_check_hard_cert(4, 1, 1)
    assert not ec02_check_hard_cert(4, 2, 2)  # W2 tie boundary rejected
    radii = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(8, 10), Fraction(9, 10)]
    assert certified_hard_radius(5, radii) == Fraction(3, 10)
    assert ec03_check_order_stat_radius(5, Fraction(29, 100), radii)
    assert max_flips_at_radius(Fraction(29, 100), radii) == 2
    assert not ec03_check_order_stat_radius(5, Fraction(4, 10), radii)  # W3 rejected
    assert ec06_check_onehot_gen(2, 4)
    assert not ec06_check_onehot_gen(2, 2)  # W6 rejected


def test_ecoc_sd_dominates_hard_on_weak_flips() -> None:
    # W4: negative lower sum rejected even though upper sum is positive
    w4 = [
        QInterval(Fraction(-4, 5), Fraction(1, 5)),
        QInterval(Fraction(1, 5), Fraction(4, 5)),
        QInterval(Fraction(1, 5), Fraction(4, 5)),
    ]
    assert soft_margin_interval(w4).lo < 0 < soft_margin_interval(w4).hi
    assert not ec04_check_soft_cert(w4)

    # W5: 2 weak/flipped bits break hard decoding (d_min=3 -> t=1) yet soft certifies!
    w5 = [
        QInterval(Fraction(9, 10), Fraction(1, 1)),
        QInterval(Fraction(-1, 5), Fraction(0, 1)),
        QInterval(Fraction(-1, 5), Fraction(0, 1)),
    ]
    assert count_weak_lower_bits(w5) == 2
    assert ec04_check_soft_cert(w5)
    assert ec05_check_soft_over_hard(3, w5)


def test_concrete_codebooks_and_w8_duplicate_rejection() -> None:
    assert ec08_check_code_matrix(7, 4, HADAMARD7_MATRIX)
    assert ec08_check_code_matrix(8, 4, HADAMARD8_MATRIX)
    assert ec08_check_code_matrix(7, 3, BCH743_MATRIX)
    assert ec08_check_code_matrix(4, 2, ONEHOT4_MATRIX)
    # Verify cyclic BCH-(7,4,3) pairwise distances lie strictly in {3, 4} (never 5!)
    bch_dists = {
        hamming_dist(BCH743_MATRIX[i], BCH743_MATRIX[j])
        for i in range(len(BCH743_MATRIX))
        for j in range(i + 1, len(BCH743_MATRIX))
    }
    assert bch_dists == {3, 4}
    assert not ec08_check_code_matrix(3, 2, [[1, -1, 1], [1, -1, 1]])  # W8 duplicate rejected
    assert hamming_dist(HADAMARD7_MATRIX[0], HADAMARD7_MATRIX[1]) == 4
    dis = disagree_intervals(
        HADAMARD7_MATRIX[0],
        HADAMARD7_MATRIX[1],
        [QInterval(Fraction(1, 2), Fraction(1, 1)) for _ in range(7)],
    )
    assert len(dis) == 4
    assert ec04_check_soft_cert(dis)
    assert not ec01_check_ops(
        Fraction(1), Fraction(2), Fraction(3, 2), Fraction(0), Fraction(1), Fraction(1, 2), Fraction(-3, 4)
    )


def test_128_golden_vector_exact_parity() -> None:
    report = verify_parity(REPO_ROOT / "artifacts" / "golden_vectors.json", no_write=True, strict=True)
    assert report["status"] == "PASS"
    assert report["total_vectors"] == 128
    assert report["matched_vectors"] == 128
    assert report["accept_vectors"] == 64
    assert report["reject_vectors"] == 64
    assert report["pearson_r"] == 1.0
    assert report["max_abs_drift"] == 0.0


def test_dual_tcb_and_12_self_tests() -> None:
    self_test = run_hard_negative_self_tests()
    assert self_test["status"] == "PASS"
    assert self_test["passed_cases"] == 12
    bnd = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert bnd["passed"] is True
    assert bnd["anti_goodhart_vendor_excluded"] is True
    assert bnd["lean_holes_count"] == 0
    assert bnd["python_violations_count"] == 0
    assert bnd["strata_4_project_owned"]["tier1_percent"] <= 5.0


def test_channel1_audit_and_comparator_integrity() -> None:
    ch1 = run_channel1_audit(db_path=None)
    assert ch1["status"] == "PASS"
    assert ch1["external_writes"] == 0
    assert ch1["soft_over_hard_hadamard7_probe"]["soft_strictly_dominates_hard"] is True

    c1 = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    c2 = json.loads((REPO_ROOT / "comparator" / "ecoc.json").read_text(encoding="utf-8"))
    assert c1 == c2
    assert c1["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert len(c1["theorem_names"]) == 34
