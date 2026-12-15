# Stabilizer Restrictions, Operational Postselection, and Geometric Obstructions in the Asymptotic Spectrum of Tensors

This repository contains the standalone preprint (`paper/main.tex` and `paper/main.pdf`) and accompanying Lean `v4.36.0` formalization (`lean/`, 19 library modules plus root import, 19,679 lines, 83 audited headline declarations in `AxiomAudit.lean`, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) for **Stabilizer Restrictions, Operational Postselection, and Geometric Obstructions in the Asymptotic Spectrum of Tensors**.

## Overview of Results

We study which five-point metrics arise as wire metrics $d_F(i,j) = \log_2 F(E_{ij}(2))$ of points $F \in \Delta(\mathcal{T}_J(k))$ in Strassen's asymptotic spectrum of tensors over an arbitrary field $k$.

- **(A) Stabilizer restrictions & arbitrary-field spectral inequalities (Theorems A1–A2):** Using a $[[3,1,2]]_d$ stabilizer code and Weyl-operator maps indexed by a nonempty 3-AP-free set $G \subset \mathbb{Z}_d^2$ (for odd $d$), we prove the exact restriction $E_{01}(d) \otimes \mathrm{GHZ}_{234}(|G|) \le K_{2,3}(d)$ over any field containing $\zeta_d$. Combining Behrend sets with finite-extension descent yields, for every field $k$ and every $F \in \Delta(\mathcal{T}_{\{0,\dots,4\}}(k))$,
  $$d_{01} + 2\,\delta_{234} \le C, \qquad d_{01} + \frac{2}{\omega_k}\,P \le C,$$
  where $C = \sum_{i \in \{0,1\},\, j \in \{2,3,4\}} d_{ij}$ and $P = d_{23} + d_{24} + d_{34}$.
- **(B) Sharp $\mathrm{CAT}(0)$ five-point inequality & open book $B_3$ (Theorems B1–B2, Corollary 4.1):** Every five points $A,B,p_1,p_2,p_3$ in every $\mathrm{CAT}(0)$ space satisfy $C \ge d(A,B) + \frac{2\sqrt{2}}{3}P$, with equality on an explicit five-point configuration (`b3Extremizer`, $(d_{01}, C, P) = (2, 18, 12\sqrt{2})$) in the three-sheet open book $B_3 = \mathbb{R} \times_{\ell_2} T_3$. Unconditionally, any spectral point matching this configuration up to a common scale $c > 0$ satisfies $\delta_{234} \le 8c < 6\sqrt{2}\,c$ and therefore cannot be Steiner-priced on the triple. If $B_3$ is spectrally realizable over $k$ up to a common scale, then $\omega_k \ge 3/\sqrt{2} \approx 2.1213$ (a barrier against realizing $B_3$, not an unconditional lower bound on $\omega_k$). While $B_3$ is $\mathrm{CAT}(0)$ and both five-point witnesses are of negative type (though not $L^1$-embeddable), the full space $B_3$ is not of negative type (certified on 128 points with $Q(32) \ge 9.032 > 0$ in Lean 4).
- **(C) Okamura–Seymour rate & monomial barrier (Theorems C1–C2):** For $X(Q) = E_{01}(Q) \otimes K_3(Q)$ and $Y(q) = K_{2,3}(q)$, the optimal asymptotic restriction rate satisfies $\frac{\omega_k}{2(\omega_k-1)} \le R^*_k \le 1$ ($> 3/4$ over every field, and $> 0.86455$ whenever $\omega_k < 2.371552$), whereas every standard-basis monomial simulation with overhead $L$ satisfies $Q^7 \le q^6 L^3$, capping subexponential-overhead monomial schemes at $R_{\mathrm{mon}} \le 6/7 \approx 0.8571$.
- **(D) Quantitative LOCC vs. SLOCC postselection (Theorems D.1–D.5, Corollary D.3):** For trace-nonincreasing separable operations (hence LOCC) acting on $K_{2,3}(D)$ with reference target $E_{01}(Q) \otimes K_3(Q)$, success probability $p_{\mathrm{succ}}$, and squared fidelity $f$, we prove the one-shot bound $p_{\mathrm{succ}} f^2 \le D^6/Q^8$ (as a special case of general pure-input exact and fixed-fidelity converses). At rate $r \ge 3/4$, the optimal deterministic squared fidelity is $F^{\mathrm{opt}}_{\det} = D^{3-4r+o(1)}$. Conversely, a normalized one-way LOCC Fourier-phase stabilizer protocol converts $K_{2,3}(d)$ into $E_{01}(d) \otimes \mathrm{GHZ}_{234}(|G|)$ with fidelity $1$ and exact probability $|G|/d^4$, and composing it with Strassen's $2\times 2$ algorithm ($q_2 = 8/875$) gives exact conversion at every rate $r < \log_2 7 / (2(\log_2 7 - 1)) \approx 0.7766$ with $p_{\mathrm{succ}} \ge D^{-5.301 - o(1)}$. Thus
  $$R_{\mathrm{LOCC,det}} = R_{\mathrm{LOCC,subexp\text{-}post}} = R_{\mathrm{SEP,fixed\text{-}fid}} = \frac{3}{4} < \frac{\omega}{2(\omega-1)} \le R_{\mathrm{SLOCC}} = R^*_{\mathbb{C}}.$$
- **(E) Characteristic-free laminar tree spectral points (Theorem E, Corollary 7.3, Remarks 7.5–7.6):** Over every field $k$, weighted geometric means of laminar flattening ranks extend from shared-index monomials to spectral points via balanced-radix integer filtrations and Strassen's extension theorem, establishing Steiner-priced spectral realizability of all metric trees (including $\mathbb{R}$ and $T_3$) over every field, together with a characteristic-3 counterexample beyond monomials and an unbounded $r/2$ separation invisible to all bipartite flattening ranks.

## Reproducing the Lean 4 Formalization and Preprint

### 1. Lean `v4.36.0` Verification

The standalone Lean project in `lean/` pins `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`) and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lean/lakefile.toml` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans for rev fc4f59e577...
lake build HyperbolicTensorSpectrum HyperbolicTensorSpectrum.AxiomAudit
lake env lean HyperbolicTensorSpectrum/AxiomAudit.lean
```

Expected verification outcome:
- `lake build` exits `0` with `0 sorry`, `0 admit`, `0` custom axioms, and `0 native_decide`.
- `lake env lean HyperbolicTensorSpectrum/AxiomAudit.lean` prints `#print axioms` for all **83** audited headline declarations, every one depending strictly on `[propext, Classical.choice, Quot.sound]`.

### 2. Rebuilding the Preprint PDF

```bash
cd paper
TZ=UTC pdflatex -interaction=nonstopmode -halt-on-error main.tex
TZ=UTC pdflatex -interaction=nonstopmode -halt-on-error main.tex
TZ=UTC pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

### 3. Checking Bundle Integrity

```bash
sha256sum -c SHA256SUMS.txt
```

## Theorem-to-Lean Map & Trust Boundary

Section 8.1 of `paper/main.pdf` records the complete trust boundary separating machine-checked Lean statements from paper-level analytic proofs. Summary of machine-checked components (all `83/83` audited declarations strictly within `[propext, Classical.choice, Quot.sound]`):

| Paper result | Verification layer | Primary Lean module & declarations |
|---|---|---|
| Strassen monomial-subsemiring extension & strict comparison (Thm 2.1(ii) on monomials) | **Lean** (full non-strict duality Thm 2.1(i) & general subsemirings: **Paper** via [Str88]) | `StrassenExtension.lean`: `strassen_monomial_extension`, `strict_spectral_comparison` |
| Exact stabilizer restriction & finite-$d$ spectral inequality (Thm A1, $\mathbb{F}_7$ witness) | **Lean** (Behrend asymptotics, finite-extension descent, $\omega_k$ bridge: **Paper**) | `K23StabilizerCode.lean`: `k23_stabilizer_code_restriction`, `k23_stabilizer_spectral_ineq`, `k23_stabilizer_zmod7_d3_g4` |
| Open-book $B_3$ extremizer distances, $x=2\sqrt{2}$ optimality, $8 < 6\sqrt{2}$, $2 < 3/\sqrt{2}$, conditional contrapositive wrappers (Thm B2(a),(b),(c)) | **Lean** (conditional wrappers & inequalities; global CAT(0) Thm B1, ambient Steiner length, limit & $\omega_k$ bridge: **Paper**) | `K23StabilizerCode.lean`: `b3Extremizer`, `b3_extremizer_optimal_over_all_x`, `b3Extremizer_not_in_cutCone`, `eight_lt_six_sqrt_two`, `two_lt_three_div_sqrt_two`, `k23_b3Extremizer_no_spectral_realization_of_lt`, `k23_b3Extremizer_no_spectral_realization_omega_two` |
| First witness `b3Five` metric axioms, pentagonal violation, non-$L^1$ / non-cut-cone / non-Hilbert / non-tree (Thm B2(d2)) | **Lean** (5-point negative-type Gram checks: **Paper**) | `OpenBookB3Witness.lean`: `dB3_triangle`, `b3Five_isMetric`, `b3_pentagonal_neg`, `b3Five_not_embeddable_in_l1`, `b3Five_not_in_cutCone`, `b3_not_hilbert`, `b3_not_zeroHyperbolic` |
| Global $B_3$ not of negative type ($Q(32) \ge 9.032 > 0$ on 128 points) & universal non-Schoenberg product obstruction incl. $\mathbb{R} \times_{\ell_2} \mathbb{H}^2$ (Thm B2(d3), Rem. 4.3(i)) | **Lean** (Hilbertian converse, $L^1$ wedge/cone closure, $X_c \lesssim Y_c$: **Paper**) | `OpenBookB3Witness.lean`: `b3_negType_128_pos`, `b3_not_negative_type`, `b3_sqrt_not_hilbert`, `prod_l2_not_negative_type_of_non_schoenberg`, `prod_l2_hyp2_not_negative_type` |
| Exact pure-target cut-product SEP/LOCC postselection converse & exact $K_{2,3}$ bounds (Thm D.1, exact Cor. D.3 & Thm D.4 converse) | **Lean** (finite-family $\|\rho_i\|_\infty$/flat-marginal form; von Neumann entropy form, fixed-fidelity Thm D.2, Fourier-phase protocol Thm D.4: **Paper**) | `LOCCPostselection.lean`: `separable_postselection_prob_le`, `maxEntangled_separable_postselection_prob_le`, `k23_to_k2k3_separable_prob_le`, `k23_to_k2k3_deterministic_and_rate_bound`, `k23_to_epr_ghz_separable_prob_le` |
| Constructive Strassen $h=2, \mathsf{R}=7$ exact block-multiplication certificate ($q_2 = 8/875$, $3/4 < \log_2 7 / (2(\log_2 7 - 1))$; Thm D.5(i),(iii)) | **Lean** (asymptotic composition & phase transition Thm D.5(ii),(iv): **Paper**) | `LOCCPostselection.lean`: `strassen_k3Two_int_eq`, `strassen_adjoint_norm_sq_tight`, `strassenKraus_isSeparableOp`, `strassen_ghz7_to_k3Two_exact_prob`, `three_fourths_lt_strassen_rate` |
| Laminar small-rank obstruction, monotonicity, laminar spectral points & star-tree existence (Lemma 7.2, Thm E, Cor. 7.3) | **Lean** (finite $\mathbb{R}$-tree hull reduction & Steiner identification of Cor. 7.3: **Paper**) | `LaminarObstruction.lean`, `LaminarDecomposition.lean`, `LaminarMonotonicity.lean`, `LaminarCroftonStrassen.lean`: `laminar_small_rank_obstruction`, `laminar_monomial_sum_mono`, `laminar_crofton_strassen_theorem`, `star_tree_spectralPoint_exists` |
| Characteristic-3 abelian-code breakdown of laminar obstruction (Remark 7.5) | **Lean** (general char-$p$ extension & spectral consequence: **Paper**) | `CharPAbelianCounterexample.lean`: `char3_abelian_code_breaks_laminar_obstruction`, `zmod3_abelian_code_breaks_laminar_obstruction` |
| Beyond-all-flattening-ranks $r/2$ separation on $U_{\mathrm{eq}}(r,d)$ vs $\mathrm{GHZ}_r(d+1)$ (Remark 7.6) | **Lean** (exact limit upper bound $r/2$: **Paper**) | `UnboundedBeyondCut.lean`, `LaminarCroftonStrassen.lean`: `uEq_flatteningRank_eq`, `uEq_starTree_linear_separation`, `unconditional_linear_beyond_all_cuts_strict_separation` |
| Okamura–Seymour rate bound & monomial barrier (Thms C1–C2), global CAT(0) inequality (Thm B1) | **Paper** | — |

**Honest scope note:** We do not prove that $B_3$ fails to be spectrally realizable and we claim no new unconditional lower bound on $\omega_k$. In the conditional Lean wrappers (`k23_b3Extremizer_no_spectral_realization_of_lt` and `k23_b3Extremizer_no_spectral_realization_omega_two`), the asymptotic limit inequality (`hlim`) and matrix-multiplication rank bridge (`hω_bridge`) are explicit hypotheses and $\omega$ is a free positive real parameter.

## Repository Contents

- `paper/main.tex` & `paper/main.pdf` — Complete standalone LaTeX preprint and compiled 33-page PDF.
- `lean/` — Complete standalone Lean `v4.36.0` package `HyperbolicTensorSpectrum` (root import + 19 modules, 19,679 lines, `AxiomAudit.lean` checking 83 headline declarations).
- `HEXAGON_SUBMISSION.md` — Concise submission summary, abstract, key results, and Lean verification receipt.
- `IDENTITY_COMMITMENT.txt` — Public cryptographic identity commitment for the research alias `whetstone-math`.
- `LICENSE` — MIT License.
- `SHA256SUMS.txt` — SHA-256 manifest covering all files in the bundle.

## License & Provenance

This repository's preprint sources, Lean formalization, and documentation are released under the **MIT License** (`LICENSE`). Parts of the formalization, verification, and write-up were prepared with AI assistance under human direction and review.
