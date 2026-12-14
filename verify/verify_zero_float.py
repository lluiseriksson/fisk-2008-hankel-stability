#!/usr/bin/env python3
"""
Zero-float exact-Q verification suite for:
  "Sharp Stability Thresholds and Refutations for Fisk's Derivative
   and Bivariate Hankel Determinant Questions"
Author: Lluis Eriksson

Strictly AST (0, 0, 0): zero float calls, zero float literals, zero
floating-point library imports (math/numpy/scipy/mpmath/cmath).
Every check runs in exact integer or rational (fractions.Fraction) arithmetic.
"""

import ast
import pathlib
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact integer / rational helpers (zero float)
# ---------------------------------------------------------------------------

def factorial_int(n: int) -> int:
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def bareiss_det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss determinant for an m x m integer matrix."""
    m = len(mat)
    if m == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(m - 1):
        if A[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, m):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j] = (A[i][j] * pivot - A[i][k] * A[k][j]) // prev_pivot
        prev_pivot = pivot
    return sign * A[m - 1][m - 1]


def det_frac(mat: list[list[Fraction]]) -> Fraction:
    """Exact rational determinant via common-denominator Bareiss."""
    m = len(mat)
    if m == 0:
        return Fraction(1)
    # Clear denominators per row using exact integer lcm
    def gcd_int(a: int, b: int) -> int:
        while b:
            a, b = b, a % b
        return abs(a)

    int_mat: list[list[int]] = []
    den_prod = 1
    for row in mat:
        row_lcm = 1
        for val in row:
            d = val.denominator
            row_lcm = (row_lcm // gcd_int(row_lcm, d)) * d
        den_prod *= row_lcm
        int_mat.append([int(val * row_lcm) for val in row])
    return Fraction(bareiss_det_int(int_mat), den_prod)


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    """Multiply polynomials in ascending order c_0 + c_1 x + ..."""
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_pow(p: list[Fraction], e: int) -> list[Fraction]:
    res = [Fraction(1)]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_der(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[k] * k for k in range(1, len(p))]


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def lagrange_interpolate_poly(xs: list[Fraction], ys: list[Fraction]) -> list[Fraction]:
    """Exact Lagrange interpolation returning ascending coefficients."""
    n = len(xs)
    res = [Fraction(0)] * n
    for i in range(n):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if i == j:
                continue
            basis = poly_mul(basis, [-xs[j], Fraction(1)])
            denom *= (xs[i] - xs[j])
        scale = ys[i] / denom
        for k, c in enumerate(basis):
            res[k] += scale * c
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def hankel_deriv_poly(f_asc: list[Fraction], d: int, normalized: bool = False) -> list[Fraction]:
    """
    Compute exact polynomial H_d(f)(x) = det(f^{(i+j)}(x))_{0<=i,j<=d}
    (or normalized H~_d(f)(x) = det(f^{(i+j)}(x)/(i+j)!)) via exact interpolation.
    """
    n = len(f_asc) - 1
    deg_bound = (d + 1) * (n - d)
    if deg_bound < 0:
        return [Fraction(0)]
    derivs = [f_asc]
    for _ in range(2 * d):
        derivs.append(poly_der(derivs[-1]))
    xs = [Fraction(t) for t in range(deg_bound + 1)]
    ys: list[Fraction] = []
    facts = [factorial_int(k) for k in range(2 * d + 1)]
    for xv in xs:
        dvals = [poly_eval(derivs[k], xv) for k in range(2 * d + 1)]
        if normalized:
            dvals = [dvals[k] / facts[k] for k in range(2 * d + 1)]
        M = [[dvals[i + j] for j in range(d + 1)] for i in range(d + 1)]
        ys.append(det_frac(M))
    return lagrange_interpolate_poly(xs, ys)


def hurwitz_minor_desc(desc_coeffs: list[Fraction], k: int) -> Fraction:
    """Exact k-th leading principal Hurwitz minor Delta_k for c_0 x^m + ... + c_m."""
    m = len(desc_coeffs) - 1
    def c(idx: int) -> Fraction:
        return desc_coeffs[idx] if 0 <= idx <= m else Fraction(0)
    M = [[c(2 * j + 1 - i) for j in range(k)] for i in range(k)]
    return det_frac(M)


def normalize_positive_leading(asc_coeffs: list[Fraction]) -> list[Fraction]:
    desc = list(reversed(asc_coeffs))
    while len(desc) > 1 and desc[0] == 0:
        desc.pop(0)
    if desc[0] < 0:
        desc = [-c for c in desc]
    return desc


# ---------------------------------------------------------------------------
# Check 1: Szego-Exponential Master Identity & Universal Delta_4 < 0 (d >= 4)
# ---------------------------------------------------------------------------

def check_1_szego_exponential() -> None:
    # 1a. Verify H_d(x^d(x+1)) = (-1)^{d(d+1)/2} (d!)^{d+1} e_{d+1}((d+1)x) for d = 1..7
    for d in range(1, 8):
        f = [Fraction(0)] * d + [Fraction(1), Fraction(1)]  # x^d + x^{d+1}
        Hd = hankel_deriv_poly(f, d, normalized=False)
        sign = -1 if ((d * (d + 1) // 2) % 2 == 1) else 1
        pref = Fraction(sign * (factorial_int(d) ** (d + 1)))
        expected = [
            pref * Fraction((d + 1) ** k, factorial_int(k))
            for k in range(d + 2)
        ]
        assert Hd == expected, f"Szego-exp mismatch at d={d}"

    # 1b. Verify exact closed-form Delta_4(m! e_m(u)) = -16 m^2(m-3)(m-2)(m-1)^2(2m-9) for m=0..12
    #     (13 points >= 11 independently determine the degree-<=10 polynomial identity in m)
    def falling_fact(m_val: int, j_val: int) -> int:
        res = 1
        for t in range(j_val):
            res *= (m_val - t)
        return res

    for m in range(0, 13):
        # Descending coeffs of m! e_m(u): c_j = (m)_j
        desc = [Fraction(falling_fact(m, j)) for j in range(8)]
        d4 = hurwitz_minor_desc(desc, 4)
        closed = Fraction(-16 * (m ** 2) * (m - 3) * (m - 2) * ((m - 1) ** 2) * (2 * m - 9))
        assert d4 == closed, f"Delta_4(e_m) mismatch at m={m}: {d4} vs {closed}"
        if m == 4:
            assert d4 == Fraction(4608) and d4 > 0
        elif m >= 5:
            assert d4 < 0, f"Expected Delta_4(e_{m}) < 0"

    # 1c. Verify explicit strictly-in-P_1^+ polynomials (Kx+1)^d(x+1) have Delta_4 < 0 for d=4,5,6
    for d, K in [(4, 100), (5, 50), (6, 50)]:
        f = poly_mul(poly_pow([Fraction(1), Fraction(K)], d), [Fraction(1), Fraction(1)])
        Hd = hankel_deriv_poly(f, d, normalized=False)
        desc = normalize_positive_leading(Hd)
        d4 = hurwitz_minor_desc(desc, 4)
        assert d4 < 0, f"Expected Delta_4(H_{d}((Kx+1)^{d}(x+1))) < 0"

    print("CHECK 1 PASS: Szego-Exponential Master Identity (d=1..7), Delta_4(e_m) closed form (m=4..12), and strict P_1^+ witnesses (d=4,5,6).")


# ---------------------------------------------------------------------------
# Check 2: Fisk Question 8 Definitive Refutations at d = 2 and d = 3
# ---------------------------------------------------------------------------

def check_2_fisk_q8_d2_d3() -> None:
    # d = 2: f(x) = (1000x + 1)^2 (x + 1)^5 in P_1^+, deg 7 -> H_2 has deg 15, Delta_14 < 0
    f2 = poly_mul(poly_pow([Fraction(1), Fraction(1000)], 2), poly_pow([Fraction(1), Fraction(1)], 5))
    H2 = hankel_deriv_poly(f2, 2, normalized=False)
    desc2 = normalize_positive_leading(H2)
    assert len(desc2) - 1 == 15
    d14 = hurwitz_minor_desc(desc2, 14)
    assert d14 < 0, f"Expected Delta_14 < 0 for H_2 witness, got {d14}"

    # d = 3: f(x) = (50x + 1)^3 (x + 1)^2 in P_1^+, deg 5 -> H_3 has deg 8, Delta_7 < 0
    f3 = poly_mul(poly_pow([Fraction(1), Fraction(50)], 3), poly_pow([Fraction(1), Fraction(1)], 2))
    H3 = hankel_deriv_poly(f3, 3, normalized=False)
    desc3 = normalize_positive_leading(H3)
    assert len(desc3) - 1 == 8
    d7 = hurwitz_minor_desc(desc3, 7)
    assert d7 < 0, f"Expected Delta_7 < 0 for H_3 witness, got {d7}"

    print("CHECK 2 PASS: Fisk Q8 strict P_1^+ refutations at d=2 (deg 7, Delta_14 < 0) and d=3 (deg 5, Delta_7 < 0).")


# ---------------------------------------------------------------------------
# Check 3: Truncated-Binomial Master Identity & Universal Delta_4 < 0 (d >= 6)
# ---------------------------------------------------------------------------

def check_3_truncated_binomial() -> None:
    # 3a. Verify H~_d(x^d(x+1)) = (-1)^{d(d+1)/2} sum_{k=0}^{d+1} C(2d+1, k) x^k for d=1..7
    for d in range(1, 8):
        f = [Fraction(0)] * d + [Fraction(1), Fraction(1)]
        Htd = hankel_deriv_poly(f, d, normalized=True)
        sign = -1 if ((d * (d + 1) // 2) % 2 == 1) else 1
        expected = [Fraction(sign * comb_int(2 * d + 1, k)) for k in range(d + 2)]
        assert Htd == expected, f"Truncated-binomial mismatch at d={d}"

    # 3b. Verify closed-form Delta_4(B_d) for d = 4..12
    for d in range(4, 13):
        asc = [Fraction(comb_int(2 * d + 1, k)) for k in range(d + 2)]
        desc = list(reversed(asc))
        d4 = hurwitz_minor_desc(desc, 4)
        c_top = Fraction(comb_int(2 * d + 1, d + 1))
        num = -128 * (d ** 2) * (d - 2) * (d - 1) * (d + 1) * (2 * d + 3) * (d ** 3 + 3 * (d ** 2) - 31 * d - 96)
        den = ((d + 2) ** 3) * ((d + 3) ** 3) * ((d + 4) ** 2) * ((d + 5) ** 2) * (d + 6) * (d + 7)
        closed = (c_top ** 4) * Fraction(num, den)
        assert d4 == closed, f"Delta_4(B_{d}) mismatch"
        if d <= 5:
            assert d4 > 0
        else:
            assert d4 < 0

    # 3b2. Verify complete exact Hurwitz minor sequences for strict stability of T_4 and T_5
    t4_desc = list(reversed([Fraction(comb_int(9, k)) for k in range(6)]))
    assert [hurwitz_minor_desc(t4_desc, k) for k in range(1, 6)] == [
        Fraction(126), Fraction(6048), Fraction(90720), Fraction(435456), Fraction(435456)
    ]
    t5_desc = list(reversed([Fraction(comb_int(11, k)) for k in range(7)]))
    assert [hurwitz_minor_desc(t5_desc, k) for k in range(1, 7)] == [
        Fraction(462), Fraction(76230), Fraction(3186414), Fraction(37063026), Fraction(170724708), Fraction(170724708)
    ]

    # 3c. Explicit strictly-in-P_1^+ witnesses (Kx+1)^d(x+1) at d = 6, 7
    for d, K in [(6, 100), (7, 50)]:
        f = poly_mul(poly_pow([Fraction(1), Fraction(K)], d), [Fraction(1), Fraction(1)])
        Htd = hankel_deriv_poly(f, d, normalized=True)
        desc = normalize_positive_leading(Htd)
        d4 = hurwitz_minor_desc(desc, 4)
        assert d4 < 0, f"Expected Delta_4 < 0 for H~_{d} strict P_1^+ witness"

    print("CHECK 3 PASS: Truncated-Binomial Master Identity (d=1..7), Delta_4(B_d) closed form (d=4..12), and strict P_1^+ witnesses (d=6,7).")


# ---------------------------------------------------------------------------
# Check 4: Normalized Fisk Q9 Remark Definitive Refutations at d = 4 and d = 5
# ---------------------------------------------------------------------------

def check_4_normalized_d4_d5() -> None:
    # d = 4: f(x) = (400x + 1)^4 (x + 1)^5 in P_1^+, deg 9 -> H~_4 has deg 25, Delta_24 < 0
    f4 = poly_mul(poly_pow([Fraction(1), Fraction(400)], 4), poly_pow([Fraction(1), Fraction(1)], 5))
    Ht4 = hankel_deriv_poly(f4, 4, normalized=True)
    desc4 = normalize_positive_leading(Ht4)
    assert len(desc4) - 1 == 25
    d24 = hurwitz_minor_desc(desc4, 24)
    assert d24 < 0, f"Expected Delta_24 < 0 for H~_4 witness"

    # d = 5: f(x) = (50x + 1)^5 (x + 1)^2 in P_1^+, deg 7 -> H~_5 has deg 12, Delta_11 < 0
    f5 = poly_mul(poly_pow([Fraction(1), Fraction(50)], 5), poly_pow([Fraction(1), Fraction(1)], 2))
    Ht5 = hankel_deriv_poly(f5, 5, normalized=True)
    desc5 = normalize_positive_leading(Ht5)
    assert len(desc5) - 1 == 12
    d11 = hurwitz_minor_desc(desc5, 11)
    assert d11 < 0, f"Expected Delta_11 < 0 for H~_5 witness"

    print("CHECK 4 PASS: Normalized Fisk Q9 Remark strict P_1^+ refutations at d=4 (deg 9, Delta_24 < 0) and d=5 (deg 7, Delta_11 < 0).")


# ---------------------------------------------------------------------------
# Check 5: Bivariate Fisk Q9 Minimal-Degree Identity & Universal d >= 3 Refutation
# ---------------------------------------------------------------------------

def bivariate_y_coeffs(factors_bc: list[tuple[Fraction, Fraction]]) -> list[list[Fraction]]:
    """
    Given f(x, y) = prod (x + b_m y + c_m), return list [f_0(x), f_1(x), ..., f_n(x)]
    where each f_k(x) is a polynomial in x in ascending order.
    """
    # Maintain list of polynomials in x indexed by power of y
    coeffs: list[list[Fraction]] = [[Fraction(1)]]
    for b, c in factors_bc:
        new_coeffs: list[list[Fraction]] = [[Fraction(0)] for _ in range(len(coeffs) + 1)]
        lin_x = [c, Fraction(1)]  # c + x
        for k, poly_k in enumerate(coeffs):
            # Contribution to y^k: (c + x) * poly_k
            prod_x = poly_mul(poly_k, lin_x)
            # Add to new_coeffs[k]
            L = max(len(new_coeffs[k]), len(prod_x))
            padded = [Fraction(0)] * L
            for idx, v in enumerate(new_coeffs[k]):
                padded[idx] += v
            for idx, v in enumerate(prod_x):
                padded[idx] += v
            new_coeffs[k] = padded
            # Contribution to y^{k+1}: b * poly_k
            scaled = [b * v for v in poly_k]
            L2 = max(len(new_coeffs[k + 1]), len(scaled))
            padded2 = [Fraction(0)] * L2
            for idx, v in enumerate(new_coeffs[k + 1]):
                padded2[idx] += v
            for idx, v in enumerate(scaled):
                padded2[idx] += v
            new_coeffs[k + 1] = padded2
        coeffs = new_coeffs
    return coeffs


def bivariate_G_poly(factors_bc: list[tuple[Fraction, Fraction]], d: int, i_shift: int) -> list[Fraction]:
    """Exact polynomial G_{i,d}(f)(x) = det(f_{i+r+s}(x))_{0<=r,s<=d} via exact interpolation."""
    n = len(factors_bc)
    fks = bivariate_y_coeffs(factors_bc)
    deg_bound = (d + 1) * (n - i_shift - d)
    if deg_bound < 0:
        return [Fraction(0)]
    xs = [Fraction(t) for t in range(deg_bound + 1)]
    ys: list[Fraction] = []
    for xv in xs:
        def fk_val(k: int) -> Fraction:
            return poly_eval(fks[k], xv) if 0 <= k <= n else Fraction(0)
        M = [[fk_val(i_shift + r + s) for s in range(d + 1)] for r in range(d + 1)]
        ys.append(det_frac(M))
    return lagrange_interpolate_poly(xs, ys)


def complete_homog_poly_eval(vs: list[Fraction], deg: int) -> Fraction:
    """Exact h_deg(v_1, ..., v_n) via DP."""
    dp = [Fraction(0)] * (deg + 1)
    dp[0] = Fraction(1)
    for v in vs:
        for k in range(1, deg + 1):
            dp[k] += v * dp[k - 1]
    return dp[deg]


def check_5_bivariate_fisk_q9() -> None:
    # 5a. Verify minimal-degree identity G_{i,d}(prod_{m=1}^{d+i+1}(x + b_m y + c_m))
    #     = (-1)^{d(d+1)/2} (prod b_m)^{d+1} h_{d+1}((x+c_m)/b_m)
    sample_bc = [
        (Fraction(2), Fraction(3)),
        (Fraction(5), Fraction(7)),
        (Fraction(3), Fraction(11)),
        (Fraction(7), Fraction(2)),
        (Fraction(11), Fraction(5)),
        (Fraction(13), Fraction(1)),
    ]
    for d, i_sh in [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]:
        n = d + i_sh + 1
        facs = sample_bc[:n]
        G_poly = bivariate_G_poly(facs, d, i_sh)
        sign = -1 if ((d * (d + 1) // 2) % 2 == 1) else 1
        prod_b = Fraction(1)
        for b, _ in facs:
            prod_b *= b
        pref = Fraction(sign) * (prod_b ** (d + 1))
        for xv in [Fraction(0), Fraction(1), Fraction(2), Fraction(5), Fraction(9)]:
            lhs = poly_eval(G_poly, xv)
            vs = [(xv + c) / b for b, c in facs]
            rhs = pref * complete_homog_poly_eval(vs, d + 1)
            assert lhs == rhs, f"Minimal-degree bivariate identity failed for d={d}, i={i_sh}"

    # 5b. Exact quartic bivariate refutation at (d=3, i=0): (x+10y+100)(x+y+1)(x+100y+1)^2
    facs_03 = [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)),
               (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1))]
    G03 = bivariate_G_poly(facs_03, 3, 0)
    desc03 = normalize_positive_leading(G03)
    assert len(desc03) - 1 == 4
    assert hurwitz_minor_desc(desc03, 3) < 0, "Expected Delta_3 < 0 for G_{0,3}"

    # 5c. Exact quartic bivariate refutation at (d=3, i=1): (x+10y+100)(x+y+1)(x+100y+1)^3
    facs_13 = [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)),
               (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1))]
    G13 = bivariate_G_poly(facs_13, 3, 1)
    desc13 = normalize_positive_leading(G13)
    assert len(desc13) - 1 == 4
    assert hurwitz_minor_desc(desc13, 3) < 0, "Expected Delta_3 < 0 for G_{1,3}"

    # 5d. Exact quintic bivariate refutation at (d=4, i=0): (x+10y+100)(x+y+1)(x+100y+1)^3
    G04 = bivariate_G_poly(facs_13, 4, 0)
    desc04 = normalize_positive_leading(G04)
    assert len(desc04) - 1 == 5
    d3_04 = hurwitz_minor_desc(desc04, 3)
    d4_04 = hurwitz_minor_desc(desc04, 4)
    assert d3_04 < 0 or d4_04 < 0, "Expected negative Hurwitz minor for G_{0,4}"

    # 5e. Exact rational cyclotomic margin check: (sqrt(5)-1)/4 > 3/10 <=> 5 > (11/5)^2 = 121/25,
    #     so 1010 * cos(2*pi/(d+2)) - 200 > 1010*(3/10) - 200 = 103 > 0 for all d >= 3.
    assert Fraction(5) > Fraction(11, 5) ** 2
    assert Fraction(1010) * Fraction(3, 10) - Fraction(200) == Fraction(103) > 0

    print("CHECK 5 PASS: Bivariate Fisk Q9 minimal-degree Schur identity, strict P_2^+ refutations at (0,3), (1,3), (0,4), and exact cyclotomic margin.")


# ---------------------------------------------------------------------------
# Check 6: Positive Minimal-Degree Algebraic Identities (h_3, cubic H_2, quartic H_3 & H~_3)
# ---------------------------------------------------------------------------

def check_6_positive_identities() -> None:
    # 6a. Exact h_3 positive-monomial identity over Q:
    #     6 * Im(h_3(x+iy) * conj(h_1(x+iy))) = 2 Y1(X1^3 - X3) + 2 X1(Y1^3 - Y3)
    #       + 6(X1^2 + Y1^2) M11 + 6 X1 M21 + 6 Y1 M12 > 0
    test_tuples = [
        ([Fraction(1), Fraction(2), Fraction(5)], [Fraction(3), Fraction(1), Fraction(4)]),
        ([Fraction(1, 3), Fraction(7, 2), Fraction(2), Fraction(9)],
         [Fraction(5), Fraction(1, 4), Fraction(3, 2), Fraction(2)]),
    ]
    for xs, ys in test_tuples:
        # Compute p1, p2, p3 as pairs (re, im)
        def cmul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
            return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
        def cadd(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
            return (a[0] + b[0], a[1] + b[1])
        p1 = (Fraction(0), Fraction(0))
        p2 = (Fraction(0), Fraction(0))
        p3 = (Fraction(0), Fraction(0))
        for xr, yr in zip(xs, ys):
            v = (xr, yr)
            v2 = cmul(v, v)
            v3 = cmul(v2, v)
            p1 = cadd(p1, v)
            p2 = cadd(p2, v2)
            p3 = cadd(p3, v3)
        p1_sq = cmul(p1, p1)
        p1_cu = cmul(p1_sq, p1)
        p1_p2 = cmul(p1, p2)
        six_h3 = (p1_cu[0] + 3 * p1_p2[0] + 2 * p3[0], p1_cu[1] + 3 * p1_p2[1] + 2 * p3[1])
        conj_p1 = (p1[0], -p1[1])
        lhs = cmul(six_h3, conj_p1)[1]
        X1 = sum(xs, Fraction(0))
        Y1 = sum(ys, Fraction(0))
        X3 = sum((v ** 3 for v in xs), Fraction(0))
        Y3 = sum((v ** 3 for v in ys), Fraction(0))
        M11 = sum((xr * yr for xr, yr in zip(xs, ys)), Fraction(0))
        M21 = sum(((xr ** 2) * yr for xr, yr in zip(xs, ys)), Fraction(0))
        M12 = sum((xr * (yr ** 2) for xr, yr in zip(xs, ys)), Fraction(0))
        rhs = (
            2 * Y1 * (X1 ** 3 - X3)
            + 2 * X1 * (Y1 ** 3 - Y3)
            + 6 * (X1 ** 2 + Y1 ** 2) * M11
            + 6 * X1 * M21
            + 6 * Y1 * M12
        )
        assert lhs == rhs and rhs > 0

    # 6b. Cubic H_2 positive Hurwitz check on sample positive roots + exact formula check
    for rts in [(Fraction(1), Fraction(2), Fraction(5)), (Fraction(1, 7), Fraction(3), Fraction(100))]:
        r1, r2, r3 = rts
        f = poly_mul(poly_mul([r1, Fraction(1)], [r2, Fraction(1)]), [r3, Fraction(1)])
        H2 = hankel_deriv_poly(f, 2, normalized=False)
        desc = normalize_positive_leading(H2)
        e1 = r1 + r2 + r3
        e2 = r1 * r2 + r1 * r3 + r2 * r3
        e3 = r1 * r2 * r3
        assert desc == [
            Fraction(36),
            Fraction(36) * e1,
            Fraction(12) * (2 * e1 ** 2 - 3 * e2),
            Fraction(4) * (2 * e1 ** 3 - 6 * e1 * e2 + 9 * e3),
        ]
        d2 = hurwitz_minor_desc(desc, 2)
        assert d2 == Fraction(144) * (4 * e1 ** 3 - 3 * e1 * e2 - 9 * e3) and d2 > 0

    # 6c. Quartic H_3 SOS decomposition for c_4 / 144 and full Hurwitz positivity
    for rts in [(Fraction(1), Fraction(2), Fraction(5), Fraction(13)),
                (Fraction(1, 10), Fraction(1, 5), Fraction(7), Fraction(20))]:
        r1, r2, r3, r4 = rts
        f = [Fraction(1)]
        for rv in rts:
            f = poly_mul(f, [rv, Fraction(1)])
        H3 = hankel_deriv_poly(f, 3, normalized=False)
        desc = normalize_positive_leading(H3)
        c4_div = desc[4] / Fraction(144)
        # SOS identity: sum_{i<j}(r_i^2 - r_j^2)^2 + 6[(r1^2-r2^2)^2 + (r3^2-r4^2)^2 + 2(r1 r2 - r3 r4)^2] + 8 m_(2,1,1)
        pair_sq = sum(((rts[i] ** 2 - rts[j] ** 2) ** 2 for i in range(4) for j in range(i + 1, 4)), Fraction(0))
        amgm_sos = 6 * ((r1 ** 2 - r2 ** 2) ** 2 + (r3 ** 2 - r4 ** 2) ** 2 + 2 * (r1 * r2 - r3 * r4) ** 2)
        m211 = (
            r1 ** 2 * (r2 * r3 + r2 * r4 + r3 * r4)
            + r2 ** 2 * (r1 * r3 + r1 * r4 + r3 * r4)
            + r3 ** 2 * (r1 * r2 + r1 * r4 + r2 * r4)
            + r4 ** 2 * (r1 * r2 + r1 * r3 + r2 * r3)
        )
        assert c4_div == pair_sq + amgm_sos + 8 * m211 and c4_div > 0
        for k in [1, 2, 3, 4]:
            assert hurwitz_minor_desc(desc, k) > 0

        # Also check quartic normalized H~_3
        Ht3 = hankel_deriv_poly(f, 3, normalized=True)
        desct = normalize_positive_leading(Ht3)
        for k in [1, 2, 3, 4]:
            assert hurwitz_minor_desc(desct, k) > 0

    # 6d. Universal symbolic exact-Q multivariate polynomial verification over ALL
    #     r_1, ..., r_4 > 0 (zero-float dict algebra in Q[r_1, r_2, r_3, r_4]):
    #     - Cubic H_2: c_0..c_3 and Delta_2 all have 0 negative monomials.
    #     - Quartic H_3: c_0..c_3, Delta_2, Delta_3 all have 0 negative monomials,
    #       and c_4/144 identically equals the explicit SOS + 8 m_(2,1,1) polynomial.
    #     - Quartic H~_3: c_0..c_4, Delta_2, Delta_3 all have 0 negative monomials.
    def mp_add(p: dict[tuple[int, ...], Fraction], q: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
        out = dict(p)
        for m, c in q.items():
            v = out.get(m, Fraction(0)) + c
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
        return out

    def mp_sub(p: dict[tuple[int, ...], Fraction], q: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
        out = dict(p)
        for m, c in q.items():
            v = out.get(m, Fraction(0)) - c
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
        return out

    def mp_mul(p: dict[tuple[int, ...], Fraction], q: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
        out: dict[tuple[int, ...], Fraction] = {}
        for m1, c1 in p.items():
            for m2, c2 in q.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                v = out.get(m, Fraction(0)) + c1 * c2
                if v == 0:
                    out.pop(m, None)
                else:
                    out[m] = v
        return out

    def mp_scale(p: dict[tuple[int, ...], Fraction], s: Fraction) -> dict[tuple[int, ...], Fraction]:
        if s == 0:
            return {}
        return {m: c * s for m, c in p.items()}

    def mp_det(M: list[list[dict[tuple[int, ...], Fraction]]], nvars: int) -> dict[tuple[int, ...], Fraction]:
        k = len(M)
        if k == 1:
            return M[0][0]
        if k == 2:
            return mp_sub(mp_mul(M[0][0], M[1][1]), mp_mul(M[0][1], M[1][0]))
        acc: dict[tuple[int, ...], Fraction] = {}
        for col in range(k):
            entry = M[0][col]
            if not entry:
                continue
            sub = [[M[r][c] for c in range(k) if c != col] for r in range(1, k)]
            cof = mp_mul(entry, mp_det(sub, nvars))
            acc = mp_add(acc, cof) if (col % 2 == 0) else mp_sub(acc, cof)
        return acc

    def check_all_monomials_positive(p: dict[tuple[int, ...], Fraction], label: str) -> None:
        assert len(p) > 0, f"{label} is identically zero"
        neg = [c for c in p.values() if c < 0]
        assert len(neg) == 0, f"{label} has {len(neg)} negative monomials"

    # Build symbolic f(x) = prod_{k=1}^4 (x + r_k) as list of x-coeffs in Q[r1,r2,r3,r4]
    zero4 = (0, 0, 0, 0)
    one4 = {zero4: Fraction(1)}
    rvars = [{tuple(1 if j == i else 0 for j in range(4)): Fraction(1)} for i in range(4)]

    def xpoly_mul(A: list[dict[tuple[int, ...], Fraction]], B: list[dict[tuple[int, ...], Fraction]]) -> list[dict[tuple[int, ...], Fraction]]:
        out: list[dict[tuple[int, ...], Fraction]] = [{} for _ in range(len(A) + len(B) - 1)]
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                if a and b:
                    out[i + j] = mp_add(out[i + j], mp_mul(a, b))
        return out

    def xpoly_der(A: list[dict[tuple[int, ...], Fraction]]) -> list[dict[tuple[int, ...], Fraction]]:
        if len(A) <= 1:
            return [{}]
        return [mp_scale(A[k], Fraction(k)) for k in range(1, len(A))]

    def xpoly_det(M: list[list[list[dict[tuple[int, ...], Fraction]]]]) -> list[dict[tuple[int, ...], Fraction]]:
        k = len(M)
        if k == 1:
            return M[0][0]
        def xpoly_add(P: list[dict[tuple[int, ...], Fraction]], Q: list[dict[tuple[int, ...], Fraction]], sign: int = 1) -> list[dict[tuple[int, ...], Fraction]]:
            L = max(len(P), len(Q))
            out: list[dict[tuple[int, ...], Fraction]] = [{} for _ in range(L)]
            for idx in range(L):
                a = P[idx] if idx < len(P) else {}
                b = Q[idx] if idx < len(Q) else {}
                out[idx] = mp_add(a, b) if sign > 0 else mp_sub(a, b)
            while len(out) > 1 and not out[-1]:
                out.pop()
            return out
        acc: list[dict[tuple[int, ...], Fraction]] = [{}]
        for col in range(k):
            sub = [[M[r][c] for c in range(k) if c != col] for r in range(1, k)]
            term = xpoly_mul(M[0][col], xpoly_det(sub))
            acc = xpoly_add(acc, term, 1 if col % 2 == 0 else -1)
        return acc

    f4_sym = [one4]
    for rv in rvars:
        f4_sym = xpoly_mul(f4_sym, [rv, one4])

    for label, norm_flag in [("Quartic H_3", False), ("Quartic H~_3", True)]:
        ders = [f4_sym]
        for _ in range(6):
            ders.append(xpoly_der(ders[-1]))
        if norm_flag:
            ders = [[mp_scale(c, Fraction(1, factorial_int(k))) for c in ders[k]] for k in range(7)]
        M4 = [[ders[i + j] for j in range(4)] for i in range(4)]
        P_asc = xpoly_det(M4)
        assert len(P_asc) == 5
        P_desc = list(reversed(P_asc))
        # Ensure leading coefficient (constant in r) is positive
        if P_desc[0][zero4] < 0:
            P_desc = [mp_scale(c, Fraction(-1)) for c in P_desc]
        c0, c1, c2, c3, c4 = P_desc
        for idx, ci in enumerate([c0, c1, c2, c3]):
            check_all_monomials_positive(ci, f"{label} c_{idx}")
        d2_sym = mp_sub(mp_mul(c1, c2), mp_mul(c0, c3))
        d3_sym = mp_sub(mp_mul(c3, d2_sym), mp_mul(mp_mul(c1, c1), c4))
        check_all_monomials_positive(d2_sym, f"{label} Delta_2")
        check_all_monomials_positive(d3_sym, f"{label} Delta_3")
        # Also assert exact monomial-symmetric basis expansions displayed in paper
        def to_mbasis(poly_dict: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
            out: dict[tuple[int, ...], Fraction] = {}
            for mon, coeff in poly_dict.items():
                part = tuple(sorted((k for k in mon if k > 0), reverse=True))
                if part in out:
                    assert out[part] == coeff, f"{label} symmetry failure at {part}"
                else:
                    out[part] = coeff
            return out

        if norm_flag:
            check_all_monomials_positive(c4, f"{label} c_4")
            assert to_mbasis(c0) == {(): Fraction(35)}
            assert to_mbasis(c1) == {(1,): Fraction(35)}
            assert to_mbasis(c2) == {(2,): Fraction(21), (1, 1): Fraction(21)}
            assert to_mbasis(c3) == {(3,): Fraction(7), (2, 1): Fraction(7), (1, 1, 1): Fraction(7)}
            assert to_mbasis(c4) == {
                (4,): Fraction(1), (3, 1): Fraction(1), (2, 2): Fraction(1),
                (2, 1, 1): Fraction(1), (1, 1, 1, 1): Fraction(1),
            }
            assert to_mbasis(d2_sym) == {
                (3,): Fraction(490), (2, 1): Fraction(1225), (1, 1, 1): Fraction(1960),
            }
            assert to_mbasis(d3_sym) == {
                (6,): Fraction(245 * 9), (5, 1): Fraction(245 * 34), (4, 2): Fraction(245 * 64),
                (4, 1, 1): Fraction(245 * 105), (3, 3): Fraction(245 * 78), (3, 2, 1): Fraction(245 * 170),
                (3, 1, 1, 1): Fraction(245 * 278), (2, 2, 2): Fraction(245 * 221), (2, 2, 1, 1): Fraction(245 * 364),
            }
        else:
            assert to_mbasis(c0) == {(): Fraction(13824)}
            assert to_mbasis(c1) == {(1,): Fraction(13824)}
            assert to_mbasis(c2) == {(2,): Fraction(3456 * 3), (1, 1): Fraction(3456 * 2)}
            assert to_mbasis(c3) == {(3,): Fraction(1728 * 3), (2, 1): Fraction(1728), (1, 1, 1): Fraction(1728 * 2)}
            assert to_mbasis(d2_sym) == {
                (3,): Fraction(23887872 * 3), (2, 1): Fraction(23887872 * 9), (1, 1, 1): Fraction(23887872 * 10),
            }
            assert to_mbasis(d3_sym) == {
                (6,): Fraction(13759414272 * 9), (5, 1): Fraction(13759414272 * 54),
                (4, 2): Fraction(13759414272 * 103), (4, 1, 1): Fraction(13759414272 * 110),
                (3, 3): Fraction(13759414272 * 116), (3, 2, 1): Fraction(13759414272 * 188),
                (3, 1, 1, 1): Fraction(13759414272 * 312), (2, 2, 2): Fraction(13759414272 * 138),
                (2, 2, 1, 1): Fraction(13759414272 * 340),
            }
            # Verify c4 / 144 == exact SOS + 8 m_(2,1,1) symbolically in Q[r1,r2,r3,r4]
            c4_div_sym = mp_scale(c4, Fraction(1, 144))
            r_sq = [mp_mul(rv, rv) for rv in rvars]
            pair_sq_sym: dict[tuple[int, ...], Fraction] = {}
            for i in range(4):
                for j in range(i + 1, 4):
                    diff = mp_sub(r_sq[i], r_sq[j])
                    pair_sq_sym = mp_add(pair_sq_sym, mp_mul(diff, diff))
            s12 = mp_sub(r_sq[0], r_sq[1])
            s34 = mp_sub(r_sq[2], r_sq[3])
            t1234 = mp_sub(mp_mul(rvars[0], rvars[1]), mp_mul(rvars[2], rvars[3]))
            amgm_sym = mp_scale(
                mp_add(mp_add(mp_mul(s12, s12), mp_mul(s34, s34)), mp_scale(mp_mul(t1234, t1234), Fraction(2))),
                Fraction(6),
            )
            m211_sym: dict[tuple[int, ...], Fraction] = {}
            for i in range(4):
                others = [j for j in range(4) if j != i]
                pair_sum: dict[tuple[int, ...], Fraction] = {}
                for a in range(3):
                    for b in range(a + 1, 3):
                        pair_sum = mp_add(pair_sum, mp_mul(rvars[others[a]], rvars[others[b]]))
                m211_sym = mp_add(m211_sym, mp_mul(r_sq[i], pair_sum))
            rhs_c4 = mp_add(mp_add(pair_sq_sym, amgm_sym), mp_scale(m211_sym, Fraction(8)))
            assert c4_div_sym == rhs_c4, "Symbolic Quartic H_3 c_4 SOS identity failed"

    print("CHECK 6 PASS: Positive minimal-degree identities (h_3 quadrant, cubic H_2, universal symbolic quartic H_3 SOS & H~_3).")


# ---------------------------------------------------------------------------
# Check 7: AST (0, 0, 0) Zero-Float Self-Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast(filepath: pathlib.Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_calls = 0
    float_literals = 0
    banned_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                float_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                banned_imports += 1
    return (float_calls, float_literals, banned_imports)


def main() -> None:
    ast_counts = audit_zero_float_ast(pathlib.Path(__file__))
    assert ast_counts == (0, 0, 0), f"AST zero-float violation: {ast_counts}"
    check_1_szego_exponential()
    check_2_fisk_q8_d2_d3()
    check_3_truncated_binomial()
    check_4_normalized_d4_d5()
    check_5_bivariate_fisk_q9()
    check_6_positive_identities()
    print(f"ALL ZERO-FLOAT CHECKS PASSED | AST={ast_counts}")


if __name__ == "__main__":
    main()
