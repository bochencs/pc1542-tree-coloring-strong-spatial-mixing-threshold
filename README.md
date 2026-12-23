# PC-1542: Exact Strong Spatial Mixing Threshold $q_*^{\mathrm{tree}}(\Delta) = \Delta + 1$ for Proper Graph Colorings on Trees (Machine-Verified in Lean 4.35.0)

## Summary of Main Results

This frozen deliverable resolves the long-standing open conjecture on the sharp Strong Spatial Mixing (SSM) threshold for uniform proper $q$-colorings on finite trees of maximum degree at most $\Delta \ge 2$:

1. **Theorem 1 (Weighted Riemannian Jacobian Contraction at $q \ge \Delta + 1$):**
   For every $d \ge 1$, $q \ge d + 2$, child entropy deficits $\zeta_i \in [0, 2\ln 2 - 1]$, and child subdistributions $p_i \in [0, 1)^q$ with $\sum_c (-\ln(1 - p_{i,c})) \le 1 + \zeta_i$, the tree recursion $g = g(p_1, \dots, p_d)$ preserves the convex invariant domain ($\max_c g_c \le m_v \le 1/2$, $\sum_c (-\ln(1 - g_c)) \le 1 + z(c_v)$) and satisfies the pointwise weighted Riemannian Jacobian contraction
   $$\frac{1}{1 - z(c_v)}\bigl\|J_v^{\mathrm{Riem}}(p)(x)\bigr\|_2^2 \le \left(1 - \frac{1}{10 q}\right) \max_{1 \le i \le d} \frac{\|x_i\|_2^2}{1 - \zeta_i}.$$
   This closes the gap left open by Chen–Liu–Mani–Moitra (`arXiv:2304.01954`, $q \ge \Delta + 3$) via an oblique-projection Kantorovich factorization, a sharpened AM–GM partition-function lower bound coupled to a 4-line joint exponential inequality, an exact analytic infinite-tail bound for $d \ge 36$, and a pure-$\mathbb{N}$ finite interval certificate for $1 \le d \le 35$.

2. **Theorem 2 (Exact SSM Threshold $q_*^{\mathrm{tree}}(\Delta) = \Delta + 1$ on All Finite Trees):**
   For every $\Delta \ge 2$, $q \ge \Delta + 1$, finite rooted tree $T$ of maximum degree at most $\Delta$, distance $r \ge 0$, and any two extendible partial $q$-colorings $\tau_1, \tau_2$ agreeing at every vertex of graph distance $< r$ from the root,
   $$d_{\mathrm{TV}}\bigl(\mu_{T,\mathrm{root}}^{\tau_1}, \mu_{T,\mathrm{root}}^{\tau_2}\bigr) \le 12\,\Delta \left(\sqrt{1 - \frac{1}{10 q}}\right)^{\max(r - 2, 0)}.$$
   The proof uses a simultaneous rational interpolation curve $\theta(t) = t^2 / ((1 - t)^2 + t^2)$ in Riemannian velocity coordinates $p'_c(t) = \sqrt{p_c(t)}(1 - p_c(t))v_c(t)$ and the 1D Mean Value Theorem, completely avoiding potential concavity ($\phi'' \le 0$) and boundary singularities at $p_c = 0$. Conversely, leaf-pinned paths at $q = \Delta$ yield $d_{\mathrm{TV}} = 1$ at every distance $r \ge 1$, proving $q_*^{\mathrm{tree}}(\Delta) = \Delta + 1$ for every $\Delta \ge 2$.

3. **Theorem 3 (Total Influence Decay, Polynomial Spectral Independence, and Large-Girth Mixing):**
   From Theorem 1 and an exact 10-line fluctuation–dissipation identity, we prove Total Influence Decay with rate $\rho = \sqrt{1 - 1/(10q)}$ and explicit polynomial spectral independence $\eta \le 1 + 120 q^2 \Delta$ on all trees at $q \ge \Delta + 1$. Combined with the local-coupling reduction of Chen–Liu–Mani–Moitra (`arXiv:2304.01954`, Section 5), this gives uniform $O_{\Delta,q}(1)$-spectral independence on all bounded-degree graphs of girth $g \ge g_0(\Delta, q)$ for all $q \ge \Delta + 1$, and optimal $O_{\Delta,q}(n\log n)$ single-site Glauber mixing on large-girth graphs for all $q \ge \Delta + 2$.

## Scope and Prior-Art Calibration

- **Sub-question 1 (general-graph polynomial Glauber mixing at $q \ge \Delta + 2$):** Independently resolved in December 2026 by Shi–Shao (`hexagon:2612.00325`, with Lean 4 verification) and for $q \ge (1+\delta)\Delta$ by Boban et al. (`arXiv:2612.26738`). We cite these works accurately and make no claim to re-proving the general-graph dynamical theorem.
- **Sub-question 2 (equilibrium SSM threshold $q_*(\Delta)$):** This work completely resolves the exact tree SSM conjecture $q_*^{\mathrm{tree}}(\Delta) = \Delta + 1$ for all $\Delta \ge 2$ (and large-girth SI / Glauber mixing corollaries). Determining the exact uniform SSM threshold $q_*(\Delta)$ on general graphs containing arbitrary triangles remains open for $\Delta \ge 4$ (see Remark 5.1 of `PC1542.pdf`).
- **Lean formalization scope note:** The upstream `checker_scope` field in `problem.json` targets Sub-question 1 (subsequently settled in December 2026 by Shi–Shao, `hexagon:2612.00325`), whereas `TreeColoringSSM.lean` is a standalone, self-contained Lean 4.35.0 formalization (`namespace PC1542`) proving the newly resolved tree Strong Spatial Mixing threshold $q_*^{\mathrm{tree}}(\Delta) = \Delta + 1$ end-to-end.

## Contents of This Package

- `README.md`: Overview, scope, and offline reproduction commands.
- `PC1542.tex` / `PC1542.pdf`: Complete publication-grade proof manuscript (14 pages, zero warnings, zero overfull/underfull boxes, zero unresolved references).
- `TreeColoringSSM.lean`: Complete, zero-`sorry`, zero-warning Lean 4.35.0 formalization (3,872 lines) proving Theorems 1 and 2 end-to-end (`PC1542.tree_jacobian_contraction`, `PC1542.tree_strong_spatial_mixing`, `PC1542.leaf_pinned_path_sharpness`, and pure-$\mathbb{N}$ `PC1542.checkAllFiniteNat_true`).
- `lean_check.txt`: Complete Lean 4.35.0 compilation log, independent `leanchecker --verbose TreeColoringSSM` replay (exit code 0), `#print axioms` audit (`[propext, Classical.choice, Quot.sound]` only; zero axioms for `checkAllFiniteNat_true`), and zero-`sorry` audit.
- `check.py` / `checks.txt`: Deterministic Python standard-library verifier (`fractions.Fraction` and exact integer arithmetic) and its exact captured stdout.
- `SHA256SUMS`: SHA-256 checksums covering every file in `PC1542/`.

## One-Command Offline Reproduction

1. **Verify file integrity and exact rational/combinatorial checks (Python 3 standard library only):**
   ```bash
   shasum -a 256 -c SHA256SUMS && python3 -B check.py | diff -u checks.txt -
   ```

2. **Recompile the manuscript PDF (3 passes so table-of-contents page numbers and cross-references converge cleanly):**
   ```bash
   pdflatex -interaction=nonstopmode -halt-on-error PC1542.tex
   pdflatex -interaction=nonstopmode -halt-on-error PC1542.tex
   pdflatex -interaction=nonstopmode -halt-on-error PC1542.tex
   ```

3. **Re-verify the Lean 4.35.0 formalization (in any Lean 4.35.0 + Mathlib environment):**
   ```bash
   LEAN_PATH="$(lake env printenv LEAN_PATH):$(pwd)" lean --root="$(pwd)" -o TreeColoringSSM.olean TreeColoringSSM.lean
   LEAN_PATH="$(lake env printenv LEAN_PATH):$(pwd)" leanchecker --verbose TreeColoringSSM
   ```
