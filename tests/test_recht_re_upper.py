"""Pytest suite and strict AST zero-float / zero-true-division audit for Cycle #72."""

from __future__ import annotations

import ast
import sys
from pathlib import Path
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts import verify_zero_float as vzf
VERIFY_SCRIPT = REPO_ROOT / "scripts" / "verify_zero_float.py"


def test_ast_zero_float_and_zero_true_division() -> None:
    """Enforce zero float literals, zero float() calls, and zero '/' true-division
    operators in scripts/verify_zero_float.py."""
    source = VERIFY_SCRIPT.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(VERIFY_SCRIPT))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division '/' operator at line {node.lineno}")


def test_bargmann_octahedron_m6() -> None:
    res = vzf.verify_bargmann_octahedron_m6()
    assert res["W6_complex"] == sp.Rational(81, 80)
    assert res["W6_real"] == sp.Rational(81, 80)
    assert res["bargmann_014"] == 8 * sp.I


def test_fourier_exact_cyclotomic_witnesses() -> None:
    res = vzf.verify_fourier_exact_cyclotomic_witnesses()
    assert res[(7, 7)] == sp.Rational(437, 360)
    assert res[(8, 8)] == sp.Rational(131, 105)
    assert res[(9, 9)] == sp.Rational(1341, 1120)
    assert res[(10, 10)] == sp.Rational(1735, 1512)
    assert res[(11, 11)] == sp.Rational(677, 336)
    assert res[(12, 12)] == sp.Rational(2279, 1155)
    assert res[(13, 13)] == sp.Rational(146091083, 59875200)
    assert res[(6, 7)] == sp.Rational(127, 360)
    assert res[(7, 8)] == sp.Rational(221, 480)
    assert all(res[(m, m)] > 1 for m in range(7, 14))
    assert res[(7, 8)] < 1


def test_galois_ramanujan_mobius_formula() -> None:
    assert vzf.verify_galois_ramanujan_mobius_formula() is True


def test_transfer_rk_exact_symbolic() -> None:
    assert vzf.verify_transfer_rk_exact_symbolic() is True


def test_crt_cross_check_and_json_certificates() -> None:
    import json
    import math
    from fractions import Fraction
    from scripts import verify_high_m_exact_crt as crt

    # Verify all five 26-bit CRT moduli are genuinely prime and match the exact product M
    assert len(crt.CRT_PRIMES) == 5
    assert all(sp.isprime(p) for p in crt.CRT_PRIMES)
    assert math.prod(crt.CRT_PRIMES) == 1361124092852715706629727907285671442527

    # Independent cross-check between cyclic CRT DP and direct SymPy cyclotomic DP
    assert crt.certify_fourier_exact_rational([1, 2, 4], 7, [7], col_idx=0)[7] == Fraction(437, 360)
    assert crt.certify_fourier_exact_rational([0, 1, 3], 8, [8], col_idx=1)[8] == Fraction(131, 105)
    assert crt.certify_fourier_exact_rational([1, 3, 4, 5, 9], 11, [11], col_idx=0)[11] == Fraction(677, 336)

    data_path = REPO_ROOT / "data" / "fig1_upper_threshold.json"
    payload = json.loads(data_path.read_text(encoding="utf-8"))
    assert payload["crt_primes"] == crt.CRT_PRIMES
    panel_a = payload["panel_a_diagonal_m6_to_20"]
    panel_b = payload["panel_b_super_threshold_n_gt_m"]
    assert len(panel_a) == 15
    assert [row["m"] for row in panel_a] == list(range(6, 21))
    for row in panel_a:
        f = Fraction(int(row["exact_numerator"]), int(row["exact_denominator"]))
        assert f > 1
    assert len(panel_b) == 8
    for row in panel_b:
        f = Fraction(int(row["exact_numerator"]), int(row["exact_denominator"]))
        assert f > 1
        assert row["n"] * 197 > 10 * row["m"] * row["m"]
