"""
Adversarial pytest suite (-W error) for:
  "Sharp Stability Thresholds and Refutations for Fisk's Derivative
   and Bivariate Hankel Determinant Conjectures"
Author: Lluis Eriksson
"""

import pathlib
import sys
from fractions import Fraction

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as zf
import hp_check as hp


def test_zero_float_ast_gate() -> None:
    counts = zf.audit_zero_float_ast(REPO_ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0)


def test_all_zero_float_checks() -> None:
    zf.check_1_szego_exponential()
    zf.check_2_fisk_q8_d2_d3()
    zf.check_3_truncated_binomial()
    zf.check_4_normalized_d4_d5()
    zf.check_5_bivariate_fisk_q9()
    zf.check_6_positive_identities()


def test_hp_50_digit_certification() -> None:
    hp.main()


def test_negative_control_boundary_thresholds() -> None:
    """Adversarial negative controls: boundary thresholds must NOT fail below the sharp cutoffs."""
    # Control 1: e_4(u) is strictly Hurwitz stable (Delta_1..Delta_4 all > 0), whereas e_5 has Delta_4 < 0
    desc_e4 = [Fraction(24 // zf.factorial_int(4 - j)) for j in range(5)]
    for k in [1, 2, 3, 4]:
        assert zf.hurwitz_minor_desc(desc_e4, k) > 0
    desc_e5 = [Fraction(120 // zf.factorial_int(5 - j)) for j in range(6)]
    assert zf.hurwitz_minor_desc(desc_e5, 4) < 0

    # Control 2: B_5(x) is strictly Hurwitz stable (Delta_1..Delta_6 all > 0), whereas B_6 has Delta_4 < 0
    desc_b5 = list(reversed([Fraction(zf.comb_int(11, k)) for k in range(7)]))
    for k in [1, 2, 3, 4, 5, 6]:
        assert zf.hurwitz_minor_desc(desc_b5, k) > 0
    desc_b6 = list(reversed([Fraction(zf.comb_int(13, k)) for k in range(8)]))
    assert zf.hurwitz_minor_desc(desc_b6, 4) < 0

    # Control 3: Reducing degree of H_2 witness from (1000x+1)^2(x+1)^5 (deg 7) to (1000x+1)^2(x+1)^4 (deg 6)
    # restores strict Hurwitz stability (all minors > 0)!
    f2_deg6 = zf.poly_mul(zf.poly_pow([Fraction(1), Fraction(1000)], 2), zf.poly_pow([Fraction(1), Fraction(1)], 4))
    desc2_deg6 = zf.normalize_positive_leading(zf.hankel_deriv_poly(f2_deg6, 2, False))
    for k in range(1, len(desc2_deg6)):
        assert zf.hurwitz_minor_desc(desc2_deg6, k) > 0

    # Control 4: Reducing degree of H_3 witness from (50x+1)^3(x+1)^2 (deg 5) to (50x+1)^3(x+1) (deg 4)
    # restores strict Hurwitz stability!
    f3_deg4 = zf.poly_mul(zf.poly_pow([Fraction(1), Fraction(50)], 3), [Fraction(1), Fraction(1)])
    desc3_deg4 = zf.normalize_positive_leading(zf.hankel_deriv_poly(f3_deg4, 3, False))
    for k in range(1, len(desc3_deg4)):
        assert zf.hurwitz_minor_desc(desc3_deg4, k) > 0

    # Control 5: Pure power f(x) = (x + 1)^n has H_d(f) proportional to (x+1)^{(d+1)(n-d)}, strictly Hurwitz stable
    for d, n in [(2, 5), (3, 6), (4, 6)]:
        fn = zf.poly_pow([Fraction(1), Fraction(1)], n)
        Hd = zf.normalize_positive_leading(zf.hankel_deriv_poly(fn, d, False))
        deg = (d + 1) * (n - d)
        lc = Hd[0]
        expected = [lc * Fraction(zf.comb_int(deg, k)) for k in range(deg + 1)]
        assert Hd == expected


def test_negative_control_bivariate_d2_vs_d3() -> None:
    """Adversarial control: dropping from d=3 to d=2 on the same (b_k, c_k) restores strict Hurwitz stability."""
    facs_d2 = [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)), (Fraction(100), Fraction(1))]
    desc_d2 = zf.normalize_positive_leading(zf.bivariate_G_poly(facs_d2, 2, 0))
    assert len(desc_d2) - 1 == 3
    for k in [1, 2, 3]:
        assert zf.hurwitz_minor_desc(desc_d2, k) > 0

    # Also verify shifted d=2, i=1 minimal degree (n=4) is strictly Hurwitz stable
    facs_d2_i1 = [(Fraction(10), Fraction(100)), (Fraction(1), Fraction(1)),
                  (Fraction(100), Fraction(1)), (Fraction(100), Fraction(1))]
    desc_d2_i1 = zf.normalize_positive_leading(zf.bivariate_G_poly(facs_d2_i1, 2, 1))
    assert len(desc_d2_i1) - 1 == 3
    for k in [1, 2, 3]:
        assert zf.hurwitz_minor_desc(desc_d2_i1, k) > 0


def test_negative_control_d1_all_positive_roots() -> None:
    """Verify Fisk Q8 and Q9 at d=1 preserve strict Hurwitz stability across wide root distributions."""
    for rts in [(Fraction(1), Fraction(1000)), (Fraction(1), Fraction(2), Fraction(100), Fraction(500))]:
        f = [Fraction(1)]
        for r in rts:
            f = zf.poly_mul(f, [r, Fraction(1)])
        for norm in (False, True):
            desc = zf.normalize_positive_leading(zf.hankel_deriv_poly(f, 1, norm))
            for k in range(1, len(desc)):
                assert zf.hurwitz_minor_desc(desc, k) > 0
