# Sharp Stability Thresholds and Refutations for Fisk's Derivative and Bivariate Hankel Determinant Questions

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and four-layer independent computational and formal verification suite resolving Steve Fisk's 2008 questions (Questions 8, 9, the Remark following Question 9, and Question 10 in *Questions about determinants and polynomials*, `arXiv:0808.1850`) on Hurwitz stability of derivative and bivariate Hankel determinants:

- **Theorem A (Complete classification of Fisk Question 8):** $H_d(P_1^+) \subseteq \mathcal{H}_1$ if and only if $d = 1$. Proves strict Hurwitz stability for $d = 1$ (all degrees) and minimal-degree $d = 2$ ($n = 3$) and $d = 3$ ($n = 4$); establishes the exact Szego exponential identity $H_d(x^d(x+1)) = (-1)^{\binom{d+1}{2}} (d!)^{d+1} e_{d+1}((d+1)x)$ and closed-form $\Delta_4 < 0$ refutation for all $d \ge 4$ at sharp minimal degree $n_{\min}(d) = d + 1$; and certifies explicit strict $P_1^+$ refutations at $d = 3$ (sharp $n_{\min}(3) = 5$) and $d = 2$ ($n = 7$).
- **Theorem B (Bivariate Fisk Question 9):** Proves the Helton-Vinnikov / dual Jacobi-Trudi Schur equivalence ($G_{i,d}(P_2^+) \subseteq \mathcal{H}_1 \iff s_{(d+1)^{i+d}} \ne 0$ on $\mathcal{Q}_4^n$); proves $G_{i,1}(P_2^+) \subseteq \mathcal{H}_1$ for all $i \ge 0$ and all degrees via Gauss-Lucas reduction; proves minimal-degree stability of $G_{i,2}$ ($n = i+3$, all $i \ge 0$) via an exact positive-monomial identity for $6\,\mathrm{Im}(h_3(v)\overline{h_1(v)})$; and refutes $G_{i,d}$ for every $d \ge 3$ and every $i \ge 0$ at sharp minimal degree $n_{\min}(i,d) = d + i + 1$ via a cyclotomic family with $\mathrm{Re}(x_\star) > 103/121 > 0$.
- **Theorem C (Normalized univariate Fisk Question 9 Remark):** Proves stability of $\widetilde{H}_d$ for $d = 1$ (all degrees) and minimal-degree $d = 2$ ($n = 3$) and $d = 3$ ($n = 4$, separating bivariate $G_{0,3}$ from univariate $\widetilde{H}_3$); establishes the truncated-binomial identity $\widetilde{H}_d(x^d(x+1)) = (-1)^{\binom{d+1}{2}}\sum_{k=0}^{d+1}\binom{2d+1}{k}x^k$ and closed-form $\Delta_4 < 0$ refutation for all $d \ge 6$ at sharp minimal degree $n_{\min}(d) = d + 1$; and certifies explicit strict $P_1^+$ refutations at $d = 5$ ($n = 7$) and $d = 4$ ($n = 9$).

## Verification Layers

1. **Zero-float exact rational arithmetic (`verify/verify_zero_float.py`):**
   - Self-enforced `AST=(0, 0, 0)` audit (zero `float`/`complex` calls, zero floating-point literals, zero floating-point library imports).
   - Fraction-free Bareiss elimination over $\mathbb{Z}$ and $\mathbb{Q}$, plus universal symbolic multivariate polynomial checks over $\mathbb{Q}[r_1, r_2, r_3, r_4]$.
   - Run: `python3 verify/verify_zero_float.py`
2. **High-precision numerical root corroboration (`verify/hp_check.py`):**
   - 60-digit working precision (`mpmath`) root corroboration of the exact squarefree parts of all 12 refutation witnesses and 5 stable boundary controls (all relative residuals $\le 4.8 \times 10^{-62}$ against both squarefree and full polynomials).
   - Run: `python3 verify/hp_check.py`
3. **Adversarial test suite (`tests/test_fisk_hankel.py`):**
   - Run: `pytest -W error -v`
4. **Pure-Init Lean 4.36.0 formalization (`lean/`):**
   - 20 formalized algebraic and sign theorems compiled with `-DwarningAsError=true`, zero external dependencies, zero `sorry`/`admit`/`native_decide`/`Classical.choice`, and axioms strictly $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$.
   - Run: `cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean`
