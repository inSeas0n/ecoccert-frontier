"""Stdlib-only exact rational ECOC-HD / ECOC-SD certified robustness reference engine.

Mirrors the Pure-Init Lean 4.37.0 specification (`EcocCert.Spec.*`) and Pillar 13
`ConstellationCore.RatInterval` outward interval arithmetic using `fractions.Fraction`
and `math.nextafter` with zero third-party dependencies and zero rounding drift.
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


@dataclass(frozen=True)
class QInterval:
    """Closed exact rational interval `[lo, hi]` with `lo <= hi`."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid QInterval: lo={self.lo} > hi={self.hi}")

    @classmethod
    def singleton(cls, x: Fraction) -> QInterval:
        return cls(lo=x, hi=x)

    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi

    def subset_of(self, other: QInterval) -> bool:
        return other.lo <= self.lo and self.hi <= other.hi

    def neg(self) -> QInterval:
        return QInterval(lo=-self.hi, hi=-self.lo)

    def add(self, other: QInterval) -> QInterval:
        return QInterval(lo=self.lo + other.lo, hi=self.hi + other.hi)

    def sub(self, other: QInterval) -> QInterval:
        return self.add(other.neg())

    def widen_pad(self, pad: Fraction) -> QInterval:
        if pad < 0:
            raise ValueError(f"Negative outward padding rejected: pad={pad}")
        return QInterval(lo=self.lo - pad, hi=self.hi + pad)

    def hull(self, other: QInterval) -> QInterval:
        return QInterval(lo=min(self.lo, other.lo), hi=max(self.hi, other.hi))


def fp_to_outward_interval(val: float, ulp_steps: int = 1) -> QInterval:
    """Enclose an IEEE-754 float in an exact outward `QInterval` widened by `ulp_steps` ULPs."""
    if not math.isfinite(val):
        raise ValueError(f"Non-finite IEEE-754 input rejected: {val!r}")
    if ulp_steps < 0:
        raise ValueError(f"Negative ulp_steps rejected: {ulp_steps}")
    lo_f = val
    hi_f = val
    for _ in range(ulp_steps):
        lo_f = math.nextafter(lo_f, -math.inf)
        hi_f = math.nextafter(hi_f, math.inf)
    if not (math.isfinite(lo_f) and math.isfinite(hi_f)):
        raise ValueError("Outward ULP widening overflowed finite IEEE-754 range")
    return QInterval(lo=Fraction(lo_f), hi=Fraction(hi_f))


def parse_raw_frac(pair: Sequence[int]) -> Fraction | None:
    """Parse `[num, den]` into an exact `Fraction`, returning `None` on invalid denominator."""
    if len(pair) != 2:
        return None
    num, den = pair[0], pair[1]
    if isinstance(num, bool) or isinstance(den, bool) or den <= 0:
        return None
    return Fraction(int(num), int(den))


def parse_raw_intervals(raw_ivs: Sequence[Sequence[Sequence[int]]]) -> list[QInterval] | None:
    """Parse raw `[[lo_n, lo_d], [hi_n, hi_d]]` intervals, failing closed on invalid/inverted bounds."""
    out: list[QInterval] = []
    for item in raw_ivs:
        if len(item) != 2:
            return None
        lo = parse_raw_frac(item[0])
        hi = parse_raw_frac(item[1])
        if lo is None or hi is None or lo > hi:
            return None
        out.append(QInterval(lo=lo, hi=hi))
    return out


# Pillar P1: RatInterval Ops & Outward IEEE-754 Rounding (EC01, EC07)
def ec01_check_ops(
    a_lo: Fraction,
    a_hi: Fraction,
    a_x: Fraction,
    b_lo: Fraction,
    b_hi: Fraction,
    b_x: Fraction,
    pad: Fraction,
) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.IntervalMargin.ec01CheckOps`."""
    return a_lo <= a_x <= a_hi and b_lo <= b_x <= b_hi and Fraction(0) <= pad


def ec07_check_fp_gate(s_fp: Fraction, eps_fp: Fraction, eps_pad: Fraction) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.IntervalMargin.ec07CheckFpGate`."""
    return Fraction(0) <= eps_fp <= eps_pad and Fraction(0) < (s_fp - eps_pad)


# Pillar P2: ECOC-HD Hamming, Order-Statistic Certified Radius & One-Hot (EC02, EC03, EC06)
def hamming_dist(w1: Sequence[int], w2: Sequence[int]) -> int:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.hammingDist`."""
    return sum(0 if x == y else 1 for x, y in zip(w1, w2, strict=False))


def hard_flip_budget(d_min: int) -> int:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.hardFlipBudget`: `floor((d_min - 1) / 2)`."""
    return max(0, d_min - 1) // 2


def ec02_check_hard_cert(d_min: int, t: int, d_hy: int) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.ec02CheckHardCert`."""
    return 1 <= d_min and 2 * t < d_min and 0 <= t and 0 <= d_hy <= t


def is_sorted_fracs(radii: Sequence[Fraction]) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.isSortedRatQ`."""
    return all(radii[i] <= radii[i + 1] for i in range(len(radii) - 1))


def max_flips_at_radius(eps: Fraction, radii: Sequence[Fraction]) -> int:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.maxFlipsAtRadius`."""
    return sum(0 if eps < r else 1 for r in radii)


def certified_hard_radius(d_min: int, sorted_radii: Sequence[Fraction]) -> Fraction:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.certifiedHardRadius` (`r_{(t+1)}`)."""
    t = hard_flip_budget(d_min)
    if t < len(sorted_radii):
        return sorted_radii[t]
    return Fraction(0)


def ec03_check_order_stat_radius(
    d_min: int,
    eps: Fraction,
    sorted_radii: Sequence[Fraction],
) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.ec03CheckOrderStatRadius`."""
    t = hard_flip_budget(d_min)
    return (
        1 <= d_min
        and is_sorted_fracs(sorted_radii)
        and t < len(sorted_radii)
        and Fraction(0) <= eps
        and eps < sorted_radii[t]
    )


def ec06_check_onehot_gen(d_onehot: int, d_ecoc: int) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.HardDecoding.ec06CheckOneHotGen`."""
    return d_onehot == 2 and d_ecoc >= 3 and hard_flip_budget(d_onehot) == 0 and hard_flip_budget(d_ecoc) >= 1


# Pillar P3: ECOC-SD Exact RatInterval Soft Margin & Dominance (EC04, EC05)
def orient_interval(bit: int, iv: QInterval) -> QInterval:
    """Exact mirror of Lean `EcocCert.Spec.SoftDecoding.orientInterval`."""
    return iv if bit == 1 else iv.neg()


def disagree_intervals(
    w_y: Sequence[int],
    w_c: Sequence[int],
    ivs: Sequence[QInterval],
) -> list[QInterval]:
    """Exact mirror of Lean `EcocCert.Spec.SoftDecoding.disagreeIntervals`."""
    out: list[QInterval] = []
    for y, c, iv in zip(w_y, w_c, ivs, strict=False):
        if y != c:
            out.append(orient_interval(y, iv))
    return out


def soft_margin_interval(ivs: Sequence[QInterval]) -> QInterval:
    """Exact mirror of Lean `EcocCert.Spec.SoftDecoding.softMarginInterval`."""
    acc = QInterval.singleton(Fraction(0))
    for iv in ivs:
        acc = acc.add(iv)
    return acc


def ec04_check_soft_cert(ivs: Sequence[QInterval]) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.SoftDecoding.ec04CheckSoftCert`."""
    return Fraction(0) < soft_margin_interval(ivs).lo


def count_weak_lower_bits(ivs: Sequence[QInterval]) -> int:
    """Exact mirror of Lean `EcocCert.Spec.SoftDecoding.countWeakLowerBits`."""
    return sum(1 for iv in ivs if iv.lo <= Fraction(0))


def ec05_check_soft_over_hard(d_min: int, ivs: Sequence[QInterval]) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.SoftDecoding.ec05CheckSoftOverHard`."""
    return hard_flip_budget(d_min) < count_weak_lower_bits(ivs) and ec04_check_soft_cert(ivs)


# Pillar P4: Bipolar ECOC Code Matrix & Pairwise Separation (EC08)
def ec08_check_code_matrix(len_l: int, d_min: int, matrix: Sequence[Sequence[int]]) -> bool:
    """Exact mirror of Lean `EcocCert.Spec.CodeMatrix.ec08CheckCodeMatrix`."""
    if d_min < 2 or len(matrix) < 2:
        return False
    for row in matrix:
        if len(row) != len_l:
            return False
        if any(bit not in (-1, 1) for bit in row):
            return False
    for i in range(len(matrix)):
        for j in range(i + 1, len(matrix)):
            if hamming_dist(matrix[i], matrix[j]) < d_min:
                return False
    return True


HADAMARD7_MATRIX: tuple[tuple[int, ...], ...] = (
    (1, 1, 1, 1, 1, 1, 1),
    (-1, 1, -1, 1, -1, 1, -1),
    (1, -1, -1, 1, 1, -1, -1),
    (-1, -1, 1, 1, -1, -1, 1),
)

HADAMARD8_MATRIX: tuple[tuple[int, ...], ...] = (
    (1, 1, 1, 1, 1, 1, 1, 1),
    (1, -1, 1, -1, 1, -1, 1, -1),
    (1, 1, -1, -1, 1, 1, -1, -1),
    (1, -1, -1, 1, 1, -1, -1, 1),
    (1, 1, 1, 1, -1, -1, -1, -1),
    (1, -1, 1, -1, -1, 1, -1, 1),
    (1, 1, -1, -1, -1, -1, 1, 1),
    (1, -1, -1, 1, -1, 1, 1, -1),
)

BCH743_MATRIX: tuple[tuple[int, ...], ...] = (
    (1, 1, 1, 1, 1, 1, 1),
    (-1, -1, 1, -1, 1, 1, 1),
    (1, -1, -1, 1, -1, 1, 1),
    (1, 1, -1, -1, 1, -1, 1),
)

ONEHOT4_MATRIX: tuple[tuple[int, ...], ...] = (
    (1, -1, -1, -1),
    (-1, 1, -1, -1),
    (-1, -1, 1, -1),
    (-1, -1, -1, 1),
)


def eval_vector(params: Mapping[str, Any]) -> bool:
    """Evaluate a Lean-emitted golden vector `params` dictionary with exact rational semantics."""
    inv = params["invariant"]
    if inv == "EC01":
        a_lo = parse_raw_frac(params["a_lo"])
        a_hi = parse_raw_frac(params["a_hi"])
        a_x = parse_raw_frac(params["a_x"])
        b_lo = parse_raw_frac(params["b_lo"])
        b_hi = parse_raw_frac(params["b_hi"])
        b_x = parse_raw_frac(params["b_x"])
        pad = parse_raw_frac(params["pad"])
        if (
            a_lo is None
            or a_hi is None
            or a_x is None
            or b_lo is None
            or b_hi is None
            or b_x is None
            or pad is None
        ):
            return False
        return ec01_check_ops(a_lo, a_hi, a_x, b_lo, b_hi, b_x, pad)
    if inv == "EC02":
        return ec02_check_hard_cert(int(params["d_min"]), int(params["t"]), int(params["d_hy"]))
    if inv == "EC03":
        eps = parse_raw_frac(params["eps"])
        if eps is None:
            return False
        parsed_radii: list[Fraction] = []
        for raw_r in params["radii"]:
            fr = parse_raw_frac(raw_r)
            if fr is None:
                return False
            parsed_radii.append(fr)
        return ec03_check_order_stat_radius(int(params["d_min"]), eps, parsed_radii)
    if inv == "EC04":
        ivs = parse_raw_intervals(params["ivs"])
        if ivs is None:
            return False
        return ec04_check_soft_cert(ivs)
    if inv == "EC05":
        ivs = parse_raw_intervals(params["ivs"])
        if ivs is None:
            return False
        return ec05_check_soft_over_hard(int(params["d_min"]), ivs)
    if inv == "EC06":
        return ec06_check_onehot_gen(int(params["d_onehot"]), int(params["d_ecoc"]))
    if inv == "EC07":
        s_fp = parse_raw_frac(params["s_fp"])
        eps_fp = parse_raw_frac(params["eps_fp"])
        eps_pad = parse_raw_frac(params["eps_pad"])
        if s_fp is None or eps_fp is None or eps_pad is None:
            return False
        return ec07_check_fp_gate(s_fp, eps_fp, eps_pad)
    if inv == "EC08":
        return ec08_check_code_matrix(int(params["len_l"]), int(params["d_min"]), params["matrix"])
    raise ValueError(f"Unknown invariant tag in golden vector: {inv!r}")
