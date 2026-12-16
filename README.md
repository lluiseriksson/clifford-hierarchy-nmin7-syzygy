# Exterior Syzygy Cohomology, Universal Vanishing, and the Klein-Quadric Threshold of the Third Level of the Clifford Hierarchy

**Author:** Lluis Eriksson (Independent Researcher, Ostersund, Sweden; `editor@airr.science`)

This repository contains the complete LaTeX monograph, pure-`Init` Lean 4.36.0 formalization, zero-float exact integer certificate engine, and 85-digit interval-arithmetic test suite developing **exterior syzygy cohomology** $\mathcal{H}(W) = \mathcal{Z}(W)/\mathcal{B}(W)$ for monomial third-level Clifford hierarchy gates $U = U_{\mu_W} D \in \mathcal{C}_3(n)$.

This framework provides an independent, coordinate-free algebraic proof of $n_{\min}(3) = 7$ (independently confirming Anderson, Connelly, and Lovejoy-Johnson `arXiv:2507.14370` for $n \le 5$ and Wang and Zhang `arXiv:2610.06402`, October 2026, for $n = 6$), establishes new all-$r$ semi-Cliffordness theorems for arbitrary qubit count with $s \le 2$ target qubits, and proves an exact Klein-quadric Pfaffian dichotomy across all $1{,}395$ three-planes at $(r, s) = (4, 3)$.

## Main Results

1. **Universal Phase Quantization (all $n \ge 1$):** Every diagonal unitary $D$ with $U_\pi D \in \mathcal{C}_3(n)$ ($\pi(0) = 0$, $\theta(0) = 0$) is quantized to eighth roots of unity ($\theta(x) \in \frac{\pi}{4}\mathbb{Z} \pmod{2\pi}$).
2. **Self-Contained CSS-Lagrangian Shear Factorization (all $n \ge 1$):** Any third-level permutation stabilized by a CSS Lagrangian subgroup factors as $U_{\phi_1} U_{\mu_W} U_{\phi_2}$ with Clifford permutations $U_{\phi_1}, U_{\phi_2}$ (zero Hadamards), keeping $D$ strictly diagonal.
3. **Target-Block Rigidity and Exterior Syzygy Cohomology $\mathcal{H}(W)$:** Universal $R^{(v_j)}_{vv} = 0$, universal $uv$-block rigidity ($R^{(v_j)}_{uv} = 0$) for all $s \le 2$ ($r \ge 2$), $(3,3)$, and all six $(4,3)$ orbits, reduction to $\sum_j (\iota_v R_j) \wedge Q_j = \iota_v F_4$, and coboundary-to-Lagrangian lifting $L_M \subseteq \ker\Phi_U$.
4. **Universal Cohomology Vanishing:** Coordinate-free proofs that $\mathcal{H}(W) = 0$ for all $s = 1$ ($r \ge 2$), all $s = 2$ ($r \ge 2$), and all $r \le 3$, covering every $(r, s)$ with $r + s \le 6$ as well as arbitrarily many qubits with $s \le 2$.
5. **Sharp Klein-Quadric Dichotomy at $(r, s) = (4, 3)$ and Explicit Witnesses:** Across all $1{,}395$ three-planes $W \subseteq \Lambda^2(\mathbb{F}_2^4)$, $\dim_{\mathbb{F}_2}\mathcal{H}(W) = 1 \iff W$ is Lagrangian for $\omega_{\mathrm{Pf}}(A, B) = A \wedge B$ ($135$ Lagrangian in $3$ orbits, $1{,}260$ non-Lagrangian in $3$ orbits). All three Lagrangian orbits lift to order-$4$ gates in $\mathcal{C}_3(7) \setminus \mathrm{SC}(7)$ with $\dim\ker\Phi_U = 4 < 7$ and $U^\dagger \notin \mathcal{C}_3(7)$, including the compact six-gate witness $U_7^\star$ on the $\alpha$-plane orbit satisfying $C U_7^\star C = G_{\mathrm{GM}}$ for $C = \mathrm{CNOT}_{4\to 1}\mathrm{CNOT}_{5\to 2}\mathrm{CNOT}_{6\to 3}$, and a second $\mathrm{CCCZ}$-free witness $U_7^{\mathrm{mixed},0}$ on the mixed Lagrangian orbit.

## Repository Structure

- `paper/main.tex`: Complete publication monograph (`pdflatex` 0 warnings, 0 overfulls).
- `lean/`: Pure-`Init` Lean 4.36.0 formalization (`97` public theorem declarations = `40` audited headline theorems + `57` helper lemmas, plus `2` private Boolean helpers across `PhaseQuantization.lean`, `ExteriorSyzygy.lean`, `KleinQuadric7.lean`, `Staircase6.lean`, plus `AuditAxioms.lean`; zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, axioms strictly in `{propext, Quot.sound}`).
- `scripts/check_ast_zero_float.py`: AST verifier enforcing `AST = (0, 0, 0)` on `verify_zero_float.py`.
- `scripts/verify_zero_float.py`: Exact stdlib-integer certificate generator (all $10$ shear orbits at $n \in \{5, 6\}$, all $2^{20} = 1{,}048{,}576$ six-qubit staircases, all $1{,}395$ three-planes at $(4, 3)$, and all four $128 \times 128$ witness audits).
- `scripts/verify_mpmath_iv.py`: $85$-digit `mpmath.iv` complex interval audit of $U_7^\star$ and the non-rational $\pi/4$-phase product $U_7^\star T_0$.
- `tests/test_all.py`: End-to-end `pytest -W error` test suite.
- `certs/exact_certificate.json`: Deterministic exact certificate (payload `SHA-256: 544b602e129f05f74221ac332ce462f9483f257e57b662ef320486764c84d14a`, file `SHA-256: 4cbecb1abb99f5b866e45cf2c3f31cacd796cd308468b0eaf937fd74936199d6`).

## Reproduction

```bash
# 1. Exact Python + 85-dps interval verification
python3 scripts/check_ast_zero_float.py
pytest -W error -v tests/test_all.py

# 2. Pure-Init Lean 4.36.0 build and axiom audit
cd lean
lake build --wfail
lake env lean CliffordNMin7/AuditAxioms.lean
```
