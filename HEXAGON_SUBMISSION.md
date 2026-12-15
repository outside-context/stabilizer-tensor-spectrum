# Hexagon Math Submission Summary

## Title

**Stabilizer Restrictions, Operational Postselection, and Geometric Obstructions in the Asymptotic Spectrum of Tensors**

## Author

`whetstone-math` (verifiable research alias; public cryptographic identity commitment SHA-256 `ee2c1eec300093b05b76bf00a57154c4fe6d465d73a50a618f21e97672070981` recorded in `IDENTITY_COMMITMENT.txt`).

## MSC 2020 / Keywords

- **MSC 2020:** 15A69; 81P45; 53C23; 68Q17; 68V20.
- **Keywords:** asymptotic spectrum of tensors; Strassen duality; stabilizer codes; $\mathrm{CAT}(0)$ geometry; open book; Okamura–Seymour instance; LOCC; separable operations; postselection; formal verification.

## Abstract

We study which five-point metrics arise as wire metrics $d_F(i,j) = \log_2 F(E_{ij}(2))$ of points $F$ in Strassen's asymptotic spectrum of tensors, over an arbitrary field $k$.

**(A)** Using a $[[3,1,2]]_d$ stabilizer code and Weyl-operator maps indexed by a nonempty 3-AP-free set $G \subset \mathbb{Z}_d^2$ (for odd $d$), we prove an exact restriction $E_{01}(d) \otimes \mathrm{GHZ}_{234}(|G|) \le K_{2,3}(d)$. With Behrend sets and a finite-extension descent this yields, for every spectral point over every field, $d_{01} + 2\delta_{234} \le \sum_{i \in \{0,1\},\, j \in \{2,3,4\}} d_{ij}$ and the $\omega_k$-deformed pentagonal inequality $d_{01} + \frac{2}{\omega_k}(d_{23} + d_{24} + d_{34}) \le \sum d_{ij}$.

**(B)** We prove that every five points in every $\mathrm{CAT}(0)$ space satisfy $C \ge d(A,B) + \frac{2\sqrt{2}}{3} P$, with equality on an explicit configuration in the three-sheet open book $B_3 = \mathbb{R} \times_{\ell_2} T_3$. Consequently no spectral point matches that configuration at scale $c > 0$ with Steiner pricing of the triple ($\delta_{234} \le 8c < 6\sqrt{2}\,c$, unconditionally). If $B_3$ is spectrally realizable over $k$ up to a common scale, then $\omega_k \ge 3/\sqrt{2}$. This is a barrier against realizing $B_3$, not a lower bound on $\omega_k$.

**(C)** On the Okamura–Seymour instance, the optimal asymptotic restriction rate satisfies $R^*_k \ge \frac{\omega_k}{2(\omega_k - 1)}$ ($> 0.86455$ whenever $\omega_k < 2.371552$), whereas every standard-basis monomial scheme, even with cancellations and subexponential direct-sum overhead, is capped at $6/7$.

**(D)** We make the gap between restriction and physical conversion quantitative. For separable operations (hence LOCC) acting on $K_{2,3}(D)$ with target $E_{01}(Q) \otimes K_3(Q)$, success probability $p_{\mathrm{succ}}$ and squared fidelity $f$, we prove the one-shot bound $p_{\mathrm{succ}} f^2 \le D^6 / Q^8$, as a special case of exact and fixed-fidelity converses for arbitrary pure inputs. It follows that the optimal deterministic squared fidelity at rate $r \ge 3/4$ is $F^{\mathrm{opt}}_{\det} = D^{3-4r+o(1)}$. Conversely, for every odd $d \ge 3$ and nonempty 3-AP-free $G \subset \mathbb{Z}_d^2$, a normalized Fourier-phase stabilizer protocol extracts $E_{01}(d) \otimes \mathrm{GHZ}_{234}(|G|)$ from $K_{2,3}(d)$ with success probability exactly $|G|/d^4$, and composing it with Strassen's algorithm gives exact conversion at every rate $r < \log_2 7 / (2(\log_2 7 - 1)) \approx 0.7766$ ($> 3/4$) with explicit success probability at least $D^{-5.301 - o(1)}$. Hence $R_{\mathrm{LOCC,subexp\text{-}post}} = 3/4 < \omega / (2(\omega - 1)) \le R_{\mathrm{SLOCC}}$: above rate $3/4$, any separable protocol maintaining conditional fidelity bounded below by a positive constant must incur an exponentially small success probability in the number of copies.

**(E)** As a supporting result, we give a characteristic-free proof that laminar weighted flattening ranks extend from shared-index monomials to spectral points, so metric trees are spectrally realizable over every field.

## Key Results & Verification Receipt

- **Preprint:** `paper/main.pdf` (33 pages, compiled cleanly from `paper/main.tex` with zero undefined references/citations).
- **Standalone Lean `v4.36.0` formalization:** `lean/` (`HyperbolicTensorSpectrum`, 19 library modules plus root import, **19,679 lines**, pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Fresh isolated rebuild & axiom audit receipt:** `lake build HyperbolicTensorSpectrum HyperbolicTensorSpectrum.AxiomAudit && lake env lean HyperbolicTensorSpectrum/AxiomAudit.lean` completed with **exit `0`** (6,860 jobs), verifying all **83/83** audited headline declarations strictly within Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with **`0 sorry`**, **`0 admit`**, **`0` custom axioms**, and **`0 native_decide`**.

| Result Group | Proof Layer | Machine-Checked Core (Lean `v4.36.0`) |
|---|---|---|
| **A.** Stabilizer restriction & spectral inequalities (Thms A1–A2) | Lean (Thm A1, finite-$d$ spectral inequality, $\mathbb{F}_7$ witness) + Paper (Behrend limit, finite-extension descent, $\omega_k$ bridge) | `k23_stabilizer_code_restriction`, `k23_stabilizer_spectral_ineq`, `k23_stabilizer_zmod7_d3_g4` |
| **B.** $\mathrm{CAT}(0)$ bound $3/\sqrt{2}$ & open book $B_3$ (Thms B1–B2, Cor. 4.1, Rem. 4.3) | Paper (global CAT(0) Thm B1, 5-pt negative type, ambient Steiner length) + Lean (extremizer distances & $x=2\sqrt{2}$ optimality, $8<6\sqrt{2}$, $2<3/\sqrt{2}$, conditional wrappers, `b3Five` non-$L^1$/non-cut-cone/non-Hilbert/non-tree, 128-pt $Q(32)\ge 9.032>0$ global non-negative-type of $B_3$ & universal $\mathbb{R}\times_{\ell_2} Y$ obstruction incl. $\mathbb{R}\times_{\ell_2}\mathbb{H}^2$) | `b3Extremizer`, `b3_extremizer_optimal_over_all_x`, `eight_lt_six_sqrt_two`, `two_lt_three_div_sqrt_two`, `k23_b3Extremizer_no_spectral_realization_of_lt`, `b3Five_not_in_cutCone`, `b3_negType_128_pos`, `b3_not_negative_type`, `prod_l2_not_negative_type_of_non_schoenberg`, `prod_l2_hyp2_not_negative_type` |
| **C.** Okamura–Seymour rate & $6/7$ monomial barrier (Thms C1–C2) | Paper (numerics conditional on [WXXZ], [ADWXXZ]) | — |
| **D.** Quantitative LOCC vs. SLOCC postselection (Thms D.1–D.5, Cor. D.3) | Lean (exact finite-family $\|\rho_i\|_\infty$/flat-marginal SEP converse Thm D.1, exact $K_{2,3}$ bounds, single-copy Strassen $h=2,\mathsf{R}=7$ certificate $q_2=8/875$ & $3/4 < \log_2 7/(2(\log_2 7-1))$) + Paper (von Neumann entropy form, fixed-fidelity Thm D.2, Fourier-phase protocol Thm D.4, asymptotic composition Thm D.5(ii),(iv)) | `separable_postselection_prob_le`, `k23_to_k2k3_separable_prob_le`, `k23_to_k2k3_deterministic_and_rate_bound`, `k23_to_epr_ghz_separable_prob_le`, `strassen_ghz7_to_k3Two_exact_prob`, `three_fourths_lt_strassen_rate` |
| **E.** Characteristic-free laminar tree spectral points & beyond-cut separations (Thm E, Lem. 7.2, Cor. 7.3, Rems. 7.5–7.6) | Lean (Strassen monomial extension & strict comparison, laminar small-rank obstruction, monotonicity, laminar spectral points, star-tree existence, char-3 abelian-code breakdown, $r/2$ beyond-all-cuts separation) + Paper (general Strassen duality Thm 2.1(i), finite $\mathbb{R}$-tree hull reduction, char-$p$ generalization) | `strassen_monomial_extension`, `strict_spectral_comparison`, `laminar_small_rank_obstruction`, `laminar_monomial_sum_mono`, `laminar_crofton_strassen_theorem`, `star_tree_spectralPoint_exists`, `char3_abelian_code_breaks_laminar_obstruction`, `uEq_flatteningRank_eq`, `unconditional_linear_beyond_all_cuts_strict_separation` |

**Scope of verification.** Machine-checked declarations in `lean/` cover the algebraic, combinatorial, metric, Strassen-monomial-extension, exact SEP/LOCC converse, and single-copy Strassen certificate layers itemized in Section 8.1 of `paper/main.pdf`. Analytic limit arguments, Behrend asymptotics, finite-extension descent, the global $\mathrm{CAT}(0)$ five-point inequality (Theorem B1), the Okamura–Seymour rate/monomial barrier (Theorems C1–C2), and the fixed-fidelity / Fourier-phase / asymptotic composition parts of Theorem D are established by the paper proofs and have not been machine-checked. No claim is made that $B_3$ fails to be spectrally realizable, and no new unconditional bound on $\omega_k$ is claimed.
