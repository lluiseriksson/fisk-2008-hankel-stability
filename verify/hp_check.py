#!/usr/bin/env python3
"""
50-digit mpmath high-precision root localization & residual verification for:
  "Sharp Stability Thresholds and Refutations for Fisk's Derivative
   and Bivariate Hankel Determinant Conjectures"
Author: Lluis Eriksson
"""

import inspect
import pathlib
import sys
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from verify_zero_float import (
    bivariate_G_poly,
    comb_int,
    hankel_deriv_poly,
    normalize_positive_leading,
    poly_der,
    poly_mul,
    poly_pow,
)

mp.mp.dps = 60


def poly_divmod_asc(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    """Exact polynomial division in ascending order."""
    a = a[:]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    b = b[:]
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    db = len(b) - 1
    lb = b[-1]
    for i in range(len(a) - 1, db - 1, -1):
        if a[i] != 0:
            coef = a[i] / lb
            q[i - db] = coef
            for j in range(db + 1):
                a[i - db + j] -= coef * b[j]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return q, a


def poly_gcd_asc(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_asc(a, b)
        a, b = b, r
    lc = a[-1]
    return [c / lc for c in a]


def poly_sqf_part_desc(desc_fracs: list[Fraction]) -> list[Fraction]:
    """Exact squarefree part P / gcd(P, P') in descending order."""
    asc = list(reversed(desc_fracs))
    g = poly_gcd_asc(asc, poly_der(asc))
    sqf_asc, rem = poly_divmod_asc(asc, g)
    assert rem == [Fraction(0)]
    return normalize_positive_leading(sqf_asc)


def poly_roots_50(desc_fracs: list[Fraction]) -> tuple[list[mp.mpc], mp.mpf]:
    """Compute all distinct roots (via exact squarefree part) at 60-digit precision and verify residuals on full P."""
    sqf_desc = poly_sqf_part_desc(desc_fracs)
    lc_sqf = sqf_desc[0]
    monic_sqf = [
        (mp.mpf(c.numerator) / mp.mpf(c.denominator))
        / (mp.mpf(lc_sqf.numerator) / mp.mpf(lc_sqf.denominator))
        for c in sqf_desc
    ]
    if "asc" in inspect.signature(mp.polyroots).parameters:
        rts = mp.polyroots(list(reversed(monic_sqf)), maxsteps=1000, extraprec=60, asc=True)
    else:
        rts = mp.polyroots(monic_sqf, maxsteps=1000, extraprec=60)
    # Verify residuals on BOTH sqf and original full polynomial!
    lc_full = desc_fracs[0]
    monic_full = [
        (mp.mpf(c.numerator) / mp.mpf(c.denominator))
        / (mp.mpf(lc_full.numerator) / mp.mpf(lc_full.denominator))
        for c in desc_fracs
    ]
    max_res = mp.mpf(0)
    for z in rts:
        for coeffs in (monic_sqf, monic_full):
            val = mp.mpc(0)
            for c in coeffs:
                val = val * z + c
            scale = sum(abs(c) * (abs(z) ** (len(coeffs) - 1 - idx)) for idx, c in enumerate(coeffs))
            rel = abs(val) / max(mp.mpf(1), scale)
            if rel > max_res:
                max_res = rel
    assert max_res < mp.mpf("1e-45"), f"Residual too large: {max_res}"
    return rts, max_res


def main() -> None:
    print("=== 50-DIGIT MPMATH ROOT CERTIFICATION ===")

    # 1. Fisk Question 8 (unnormalized H_d) strict P_1^+ counterexamples for d = 2, 3, 4, 5, 6
    q8_cases = [
        ("H_2((1000x+1)^2(x+1)^5)", 2, 2, 5, 1000),
        ("H_3((50x+1)^3(x+1)^2)", 3, 3, 2, 50),
        ("H_4((100x+1)^4(x+1))", 4, 4, 1, 100),
        ("H_5((50x+1)^5(x+1))", 5, 5, 1, 50),
        ("H_6((50x+1)^6(x+1))", 6, 6, 1, 50),
    ]
    for label, d, a, b, K in q8_cases:
        f = poly_mul(poly_pow([Fraction(1), Fraction(K)], a), poly_pow([Fraction(1), Fraction(1)], b))
        Hd = hankel_deriv_poly(f, d, normalized=False)
        desc = normalize_positive_leading(Hd)
        rts, res = poly_roots_50(desc)
        max_re = max(z.real for z in rts)
        rhp_cnt = sum(1 for z in rts if z.real > mp.mpf("1e-30"))
        assert max_re > mp.mpf("1e-4") and rhp_cnt >= 2, f"Expected RHP roots for {label}"
        print(f"  [Q8 REFUTED]  {label:28s} | deg={len(desc)-1:2d} | RHP={rhp_cnt:2d} | max Re = +{mp.nstr(max_re, 15)} | rel_res={mp.nstr(res, 4)}")

    # 2. Normalized Fisk Question 9 Remark (H~_d) strict P_1^+ counterexamples for d = 4, 5, 6, 7
    q9r_cases = [
        ("H~_4((400x+1)^4(x+1)^5)", 4, 4, 5, 400),
        ("H~_5((50x+1)^5(x+1)^2)", 5, 5, 2, 50),
        ("H~_6((100x+1)^6(x+1))", 6, 6, 1, 100),
        ("H~_7((50x+1)^7(x+1))", 7, 7, 1, 50),
    ]
    for label, d, a, b, K in q9r_cases:
        f = poly_mul(poly_pow([Fraction(1), Fraction(K)], a), poly_pow([Fraction(1), Fraction(1)], b))
        Htd = hankel_deriv_poly(f, d, normalized=True)
        desc = normalize_positive_leading(Htd)
        rts, res = poly_roots_50(desc)
        max_re = max(z.real for z in rts)
        rhp_cnt = sum(1 for z in rts if z.real > mp.mpf("1e-30"))
        assert max_re > mp.mpf("1e-4") and rhp_cnt >= 2, f"Expected RHP roots for {label}"
        print(f"  [Q9R REFUTED] {label:28s} | deg={len(desc)-1:2d} | RHP={rhp_cnt:2d} | max Re = +{mp.nstr(max_re, 15)} | rel_res={mp.nstr(res, 4)}")

    # 3. Bivariate Fisk Question 9 (G_{i,d}) strict P_2^+ counterexamples for (0,3), (1,3), (0,4)
    biv_cases = [
        ("G_{0,3}((x+10y+100)(x+y+1)(x+100y+1)^2)", 3, 0,
         [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)), (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1))]),
        ("G_{1,3}((x+10y+100)(x+y+1)(x+100y+1)^3)", 3, 1,
         [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)), (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1))]),
        ("G_{0,4}((x+10y+100)(x+y+1)(x+100y+1)^3)", 4, 0,
         [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)), (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1))]),
    ]
    for label, d, i_sh, facs in biv_cases:
        Gp = bivariate_G_poly(facs, d, i_sh)
        desc = normalize_positive_leading(Gp)
        rts, res = poly_roots_50(desc)
        max_re = max(z.real for z in rts)
        rhp_cnt = sum(1 for z in rts if z.real > mp.mpf("1e-30"))
        assert max_re > mp.mpf("0.1") and rhp_cnt >= 2, f"Expected RHP roots for {label}"
        print(f"  [BIV REFUTED] {label:42s} | deg={len(desc)-1:2d} | RHP={rhp_cnt:2d} | max Re = +{mp.nstr(max_re, 15)} | rel_res={mp.nstr(res, 4)}")

    # 4. Positive stability controls (all roots strictly in LHP!)
    pos_cases = [
        ("H_2((1000x+1)^2(x+1)) [cubic]", hankel_deriv_poly(poly_mul(poly_pow([Fraction(1), Fraction(1000)], 2), [Fraction(1), Fraction(1)]), 2, False)),
        ("H_3((50x+1)^3(x+1)) [quartic]", hankel_deriv_poly(poly_mul(poly_pow([Fraction(1), Fraction(50)], 3), [Fraction(1), Fraction(1)]), 3, False)),
        ("H~_3((50x+1)^3(x+1)) [quartic]", hankel_deriv_poly(poly_mul(poly_pow([Fraction(1), Fraction(50)], 3), [Fraction(1), Fraction(1)]), 3, True)),
        ("G_{0,2}((x+10y+100)(x+y+1)(x+100y+1)) [d=2]", bivariate_G_poly([(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)), (Fraction(100), Fraction(1))], 2, 0)),
        ("B_5(x) [d=5 limit, stable]", [Fraction(comb_int(11, k)) for k in range(7)]),
    ]
    for label, poly_asc in pos_cases:
        desc = normalize_positive_leading(poly_asc)
        rts, res = poly_roots_50(desc)
        max_re = max(z.real for z in rts)
        assert max_re < mp.mpf("-1e-5"), f"Expected strict LHP stability for {label}, got {max_re}"
        print(f"  [STABLE OK]   {label:44s} | deg={len(desc)-1:2d} | max Re = {mp.nstr(max_re, 15)} | rel_res={mp.nstr(res, 4)}")

    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
