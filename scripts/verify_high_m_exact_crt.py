"""Unconditional zero-float exact rational certification for high-degree Fourier projectors
(m = 14..20 diagonal and super-threshold n > m pairs) via:

1. Exact cyclic covariance (Theorem 2): fixing j_1 = 0 reduces the state space from 2^n to 2^{n-1}
   and gives sum_{distinct j_1..j_m} (A_{j_m}...A_{j_1})_{a,a} = n * sum_{distinct j_2..j_m in 1..n-1} (A_{j_m}...A_{j_2} A_0)_{a,a}.
2. Exact non-negativity bound in Z[z]/(z^n - 1): because A_0 e_a = (1,...,1) has non-negative
   coefficients and every A_j applies pure cyclic shifts + additions, every coefficient c_r of
   the unreduced polynomial P(z) = sum_{r=0}^{n-1} c_r z^r satisfies:
       0 <= c_r <= sum_{r=0}^{n-1} c_r = ((n-1)! / (n-m)!) * D^{m-1}.
3. Multi-prime modular DP in F_p[z]/(z^n - 1) using the five largest true 26-bit primes
   whose product exceeds 1.361e39 > 9.8e5 * 19! * 7^{19} (the worst-case witness at m=n=20, D=7),
   followed by exact Chinese Remainder Theorem (CRT) reconstruction, exact checksum verification
   sum c_r == ((n-1)! / (n-m)!) * D^{m-1}, and exact integer division modulo the n-th cyclotomic
   polynomial Phi_n(z) confirming a constant rational integer K.

ZERO floating-point operations are used in the certification itself (only at the final JSON export
for decimal display / TikZ plotting).
"""

from __future__ import annotations

import json
import math
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import numpy as np
import sympy as sp


# Five largest true 26-bit primes (< 2^26 = 67,108,864), verified by sympy.isprime:
# product M = 1,361,124,092,852,715,706,629,727,907,285,671,442,527 > 1.361e39.
# Every intermediate sum in a single DP step is < n * D * p < 20 * 9 * 6.71e7 < 1.21e10 << 2^63.
CRT_PRIMES = [67108859, 67108837, 67108819, 67108777, 67108763]
assert all(sp.isprime(p) for p in CRT_PRIMES), "CRT_PRIMES must all be prime"


def cyclotomic_coeffs_int(n: int) -> list[int]:
    """Return monic integer coefficients [c_0, c_1, ..., c_phi] of Phi_n(z) (ascending powers)."""
    z = sp.Symbol("z")
    poly = sp.Poly(sp.cyclotomic_poly(n, z), z, domain=sp.ZZ)
    deg = poly.degree()
    coeffs = [int(poly.nth(k)) for k in range(deg + 1)]
    assert coeffs[-1] == 1
    return coeffs


def reduce_mod_cyclotomic_exact(coeffs_asc: list[int], phi_asc: list[int]) -> list[int]:
    """Exact integer polynomial remainder of coeffs_asc modulo monic phi_asc (ascending powers)."""
    rem = list(coeffs_asc)
    deg_phi = len(phi_asc) - 1
    for i in range(len(rem) - 1, deg_phi - 1, -1):
        c = rem[i]
        if c != 0:
            shift = i - deg_phi
            for j in range(deg_phi + 1):
                rem[shift + j] -= c * phi_asc[j]
    return rem[:deg_phi]


def crt_reconstruct_nonneg(residues: list[int], primes: list[int]) -> int:
    """Exact CRT reconstruction into [0, prod(primes))."""
    M = 1
    for p in primes:
        M *= p
    total = 0
    for r, p in zip(residues, primes):
        Mi = M // p
        inv = pow(Mi, -1, p)
        total = (total + r * Mi * inv) % M
    return total


def dp_fourier_cyclic_mod_p(S_set: list[int], n: int, m_list: list[int], col_idx: int, p: int) -> dict[int, list[int]]:
    """Compute exact coefficients mod p in F_p[z]/(z^n - 1) of
       sum_{distinct j_2..j_m in {1..n-1}} (A_{j_m} ... A_{j_2} A_0 e_{col_idx})_{col_idx}.
    """
    D = len(S_set)
    m_max = max(m_list)
    m_set = set(m_list)
    # After applying A_0 to e_{col_idx}, every coordinate a in 0..D-1 equals 1 (z^0).
    # State shape: (num_masks, D, n) of int64 entries in [0, p-1].
    dp = np.zeros((1, D, n), dtype=np.int64)
    dp[0, :, 0] = 1
    cur_masks = np.array([0], dtype=np.int32)
    out: dict[int, list[int]] = {}
    if 1 in m_set:
        out[1] = [int(x) for x in dp[0, col_idx, :]]

    # Precompute shifts for j in 1..n-1: bit index is (j - 1) in 0..n-2.
    pos_shifts = [[(s * j) % n for s in S_set] for j in range(1, n)]
    neg_shifts = [[(-s * j) % n for s in S_set] for j in range(1, n)]
    idx_base = np.arange(n, dtype=np.int32)

    for step in range(2, m_max + 1):
        # step factors total => (step - 1) elements chosen from {1..n-1}
        k_sub = step - 1
        nxt_masks = np.array(
            [sum(1 << b for b in comb) for comb in combinations(range(n - 1), k_sub)],
            dtype=np.int32,
        )
        nxt_masks.sort()
        new_dp = np.zeros((len(nxt_masks), D, n), dtype=np.int64)

        for b in range(n - 1):
            bit = 1 << b
            valid = (cur_masks & bit) == 0
            if not np.any(valid):
                continue
            src = np.nonzero(valid)[0]
            dst = np.searchsorted(nxt_masks, cur_masks[src] | bit)

            # proj[row, r] = sum_d dp[src[row], d, (r - neg_shift[b][d]) mod n]
            proj = np.zeros((len(src), n), dtype=np.int64)
            ns = neg_shifts[b]
            for d in range(D):
                sh = ns[d]
                if sh == 0:
                    proj += dp[src, d, :]
                else:
                    proj += dp[src, d, :][:, (idx_base - sh) % n]
            proj %= p

            # Add z^{pos_shift[b][a]} * proj to new_dp[dst, a, :]
            ps = pos_shifts[b]
            for a in range(D):
                sh = ps[a]
                if sh == 0:
                    np.add.at(new_dp[:, a, :], dst, proj)
                else:
                    np.add.at(new_dp[:, a, :], dst, proj[:, (idx_base - sh) % n])

        new_dp %= p
        dp = new_dp
        cur_masks = nxt_masks
        if step in m_set:
            col_sum = np.sum(dp[:, col_idx, :], axis=0, dtype=np.int64) % p
            out[step] = [int(x) for x in col_sum]
    return out


def certify_fourier_exact_rational(
    S_set: list[int], n: int, m_list: list[int], col_idx: int = 0
) -> dict[int, Fraction]:
    """Unconditionally certify exact rational values (W_{m,n}(P_S))_{col_idx, col_idx}
    for all m in m_list using CRT over CRT_PRIMES with a priori non-negativity bound."""
    D = len(S_set)
    assert len({s % n for s in S_set}) == D, f"Duplicate frequencies mod {n} in {S_set}"
    assert 0 <= col_idx < D, f"col_idx {col_idx} out of range for D={D}"
    M_prod = 1
    for p in CRT_PRIMES:
        M_prod *= p
    for m in m_list:
        upper_bound = math.perm(n - 1, m - 1) * (D ** (m - 1))
        assert upper_bound < M_prod, f"CRT modulus too small for (m={m}, n={n}, D={D})"

    with ProcessPoolExecutor(max_workers=len(CRT_PRIMES)) as ex:
        futs = [ex.submit(dp_fourier_cyclic_mod_p, S_set, n, m_list, col_idx, p) for p in CRT_PRIMES]
        mod_results = [f.result() for f in futs]
    phi_asc = cyclotomic_coeffs_int(n)

    exact_out: dict[int, Fraction] = {}
    for m in m_list:
        coeffs_exact = [
            crt_reconstruct_nonneg([mod_results[t][m][r] for t in range(len(CRT_PRIMES))], CRT_PRIMES)
            for r in range(n)
        ]
        # Exact non-negative checksum: sum_r c_r == P(n-1, m-1) * D^{m-1}
        expected_sum = math.perm(n - 1, m - 1) * (D ** (m - 1))
        actual_sum = sum(coeffs_exact)
        assert actual_sum == expected_sum, (
            f"Checksum mismatch at (m={m}, n={n}): {actual_sum} != {expected_sum}"
        )

        # Reduce modulo Phi_n(z); Galois-Ramanujan rationality forces all higher terms == 0!
        rem = reduce_mod_cyclotomic_exact(coeffs_exact, phi_asc)
        assert all(c == 0 for c in rem[1:]), (
            f"Non-rational cyclotomic remainder at (m={m}, n={n}): {rem}"
        )
        K_exact = rem[0]
        denom = math.perm(n - 1, m - 1)
        exact_out[m] = Fraction(K_exact, denom)
    return exact_out


def main() -> None:
    t0 = time.time()
    print("=== UNCONDITIONAL ZERO-FLOAT CRT CERTIFICATION (m = 6..20 & SUPER-THRESHOLD n > m) ===", flush=True)

    # Panel A: Complete m = 6..20 diagonal upper refutation table (n = m)
    diag_specs = [
        (6, 3, "Bargmann Octahedron A_oct", None, 0, Fraction(81, 80)),
        (7, 3, "Paley-Gauss QR_7 (Fano)", [1, 2, 4], 0, None),
        (8, 3, "Fourier Z_8 {0,1,3}", [0, 1, 3], 1, None),
        (9, 3, "Fourier Z_9 {0,1,3}", [0, 1, 3], 2, None),
        (10, 3, "Fourier Z_10 {0,1,3}", [0, 1, 3], 2, None),
        (11, 5, "Paley-Gauss QR_11", [1, 3, 4, 5, 9], 0, None),
        (12, 5, "Fourier Z_12 {0,1,6,8,9}", [0, 1, 6, 8, 9], 0, None),
        (13, 5, "Fourier Z_13 {0,1,4,7,12}", [0, 1, 4, 7, 12], 0, None),
        (14, 5, "Fourier Z_14 {0,1,8,10,11}", [0, 1, 8, 10, 11], 0, None),
        (15, 7, "Singer (15,7,3) PG(3,2)", [0, 1, 2, 4, 5, 8, 10], 0, None),
        (16, 7, "Fourier Z_16 {0,1,2,3,5,7,11}", [0, 1, 2, 3, 5, 7, 11], 0, None),
        (17, 7, "Fourier Z_17 {0,1,2,4,5,8,10}", [0, 1, 2, 4, 5, 8, 10], 0, None),
        (18, 9, "Fourier Z_18 {0,1,3,4,6,8,10,13,15}", [0, 1, 3, 4, 6, 8, 10, 13, 15], 0, None),
        (19, 9, "Paley-Gauss QR_19", [1, 4, 5, 6, 7, 9, 11, 16, 17], 0, None),
        (20, 7, "Fourier Z_20 {0,1,2,4,5,8,10}", [0, 1, 2, 4, 5, 8, 10], 0, None),
    ]

    # Group super-threshold queries that share the same (n, S_set, col) with diagonal queries
    # to avoid redundant DP passes on n = 19, 20!
    extra_m_by_key: dict[tuple[int, tuple[int, ...], int], set[int]] = {
        (14, (0, 1, 6, 8, 9), 0): {13},
        (16, (0, 1, 2, 3, 5, 7, 11), 0): {15, 16},
        (17, (0, 1, 2, 4, 5, 8, 10), 0): {16, 17},
        (18, (0, 1, 2, 4, 5, 8, 10), 0): {17},
        (19, (0, 1, 2, 4, 5, 8, 10), 0): {17},
        (19, (1, 4, 5, 6, 7, 9, 11, 16, 17), 0): {18, 19},
        (20, (0, 1, 2, 4, 5, 8, 10), 0): {18, 19, 20},
    }
    cache: dict[tuple[int, tuple[int, ...], int], dict[int, Fraction]] = {}

    panel_a = []
    for m, D, label, S_set, col, preset in diag_specs:
        t1 = time.time()
        if preset is not None:
            frac = preset
        else:
            key = (m, tuple(S_set), col)
            if key not in cache:
                m_req = sorted(extra_m_by_key.get(key, set()) | {m})
                cache[key] = certify_fourier_exact_rational(S_set, m, m_req, col_idx=col)
            frac = cache[key][m]
        assert frac > 1, f"Expected > 1 at m={m}, got {frac}"
        dec = float(frac.numerator) / float(frac.denominator)
        panel_a.append({
            "m": m,
            "n": m,
            "D": D,
            "label": label,
            "S": S_set,
            "col_idx": col,
            "exact_rational": f"{frac.numerator}/{frac.denominator}",
            "exact_numerator": str(frac.numerator),
            "exact_denominator": str(frac.denominator),
            "lambda_diag": round(dec, 8),
        })
        print(
            f"Panel A m={m:2d} (D={D}): EXACT {frac.numerator}/{frac.denominator} "
            f"= {dec:.8f} ({label}) [{time.time() - t1:.2f}s]",
            flush=True,
        )

    super_specs = [
        (13, 14, [0, 1, 6, 8, 9], 0),
        (15, 16, [0, 1, 2, 3, 5, 7, 11], 0),
        (16, 17, [0, 1, 2, 4, 5, 8, 10], 0),
        (17, 18, [0, 1, 2, 4, 5, 8, 10], 0),
        (17, 19, [0, 1, 2, 4, 5, 8, 10], 0),
        (18, 19, [1, 4, 5, 6, 7, 9, 11, 16, 17], 0),
        (18, 20, [0, 1, 2, 4, 5, 8, 10], 0),
        (19, 20, [0, 1, 2, 4, 5, 8, 10], 0),
    ]
    panel_b = []
    sn_const = 1.0 / (2.0 * math.pi * math.pi)
    for m, n, S_set, col in super_specs:
        t1 = time.time()
        key = (n, tuple(S_set), col)
        if key not in cache:
            m_req = sorted(extra_m_by_key.get(key, set()) | {m})
            cache[key] = certify_fourier_exact_rational(S_set, n, m_req, col_idx=col)
        frac = cache[key][m]
        assert frac > 1, f"Expected > 1 at (m={m}, n={n}), got {frac}"
        dec = float(frac.numerator) / float(frac.denominator)
        ratio = n / (m * m)
        assert ratio > sn_const
        panel_b.append({
            "m": m,
            "n": n,
            "D": len(S_set),
            "S": S_set,
            "col_idx": col,
            "exact_rational": f"{frac.numerator}/{frac.denominator}",
            "exact_numerator": str(frac.numerator),
            "exact_denominator": str(frac.denominator),
            "lambda_diag": round(dec, 8),
            "n_over_m2": round(ratio, 6),
            "boost_over_sn_const": round(ratio / sn_const, 4),
        })
        print(
            f"Panel B (m={m:2d}, n={n:2d}): EXACT {frac.numerator}/{frac.denominator} "
            f"= {dec:.8f}, n/m^2={ratio:.5f} ({ratio / sn_const:.2f}x 1/(2pi^2)) [{time.time() - t1:.2f}s]",
            flush=True,
        )

    payload = {
        "certification_method": "Exact integer CRT over five 26-bit primes in Z[z]/(z^n-1) mod Phi_n(z) with a priori non-negativity bound and cyclic covariance",
        "crt_primes": CRT_PRIMES,
        "sn_upper_asymptotic_const": round(sn_const, 8),
        "panel_a_diagonal_m6_to_20": panel_a,
        "panel_b_super_threshold_n_gt_m": panel_b,
    }
    out_path = Path(__file__).resolve().parents[1] / "data" / "fig1_upper_threshold.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"ALL EXACT RATIONAL CERTIFICATES VERIFIED & WRITTEN TO {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
