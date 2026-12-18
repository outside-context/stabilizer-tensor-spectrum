# Hexagon Math Submission Summary (Version 2 — Updating `hexagon:2612.02354v1`)

## Title

**Stabilizer Restrictions, Operational Postselection, and Geometric Obstructions in the Asymptotic Spectrum of Tensors**

## Author

`whetstone-math` (verifiable research alias; public cryptographic identity commitment SHA-256 `ee2c1eec300093b05b76bf00a57154c4fe6d465d73a50a618f21e97672070981` recorded in `IDENTITY_COMMITMENT.txt`).

## MSC 2020 / Keywords

- **MSC 2020:** 15A69; 81P45; 53C23; 68Q17; 68V20.
- **Keywords:** asymptotic spectrum of tensors; Strassen duality; stabilizer codes; $\mathrm{CAT}(0)$ geometry; open book; Okamura–Seymour instance; LOCC; separable operations; postselection; formal verification.

## Version 2 Revision Note

This Version 2 revision updates `hexagon:2612.02354v1`:
1. **Attribution & Nov 2026 spectral-geometry literature:** Explicitly cites OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (ETG, 24 Nov 2026) — reconciling `paper/main.tex` with the companion Lean library comments — together with OpenAI's *Arithmetic tensor geometry* (Dec 2026), Zhou (`arXiv:2610.34273`, `arXiv:2611.38525`), Anand (`arXiv:2611.36285`), Botero et al. (`arXiv:2604.18283`), Alderliefste (`hexagon:2612.01168`), and the Oct–Nov 2026 $\omega_k \le 9/4$ / claimed $\omega_k = 9/4$ literature (OpenAI Oct/Nov 2026, Pass `arXiv:2610.28627`, Amanov–van den Berg–Zuiddam `arXiv:2610.30054`, Doğan–Lysikov–Sakabe–Walter `arXiv:2611.09716`).
2. **Updated $\omega_k$ numerics & removal of vacuous conditional barrier:** Updates Theorem C1(a) and Theorem D.5(iv) from $\omega < 2.371552$ (`0.86455`) to $\omega_k \le 9/4 \Rightarrow R^*_k \ge 9/10 = 0.9$ over every field (and $11/12$ on $K_{3,3} \to K_3 \sqcup K_3$). Drops the former Theorem B2(c) conditional barrier ($\omega_k \ge 3/\sqrt{2} \approx 2.1213$) as a headline claim, noting in Remark 4.2(ii) that it is non-binding under OpenAI's claimed equality $\omega_k = 9/4$.
3. **Stronger elliptic $\mathrm{CAT}(0)$ frontier, $R^*_k \ge 3/\sqrt{10}$ corollary & Lean formalization (`CAT0FivePoint.lean`):** Upgrades Theorem B1 to the sharp elliptic frontier $C \ge \alpha\,d(A,B) + \beta\,P$ ($\alpha^2 + 9\beta^2 = 9$, $\alpha \in [0,1]$), formalizes the complete global proof from first principles in Lean `v4.36.0`, certifies the $B_3$ sharpness family (including $x=3$ for $3/\sqrt{10}$), and derives the stronger spectral lower bound $R^*_k \ge 3/\sqrt{10} \approx 0.948683$ over every field conditional on ETG Cor. 3.4 & Thm. 4.3 (formalized in explicit-hypothesis form in Lean).
4. **Corrected [VC17] summary & provenance disclosure:** Fixes the description of Vrana–Christandl 2017 (`arXiv:1603.03964`, SLOCC conversion of subset-shared GHZ states to full-party GHZ states at the bipartite min-cut rate) and adds an explicit AI-assistance disclosure in Section 8 matching the Hexagon metadata.

## Abstract

We study algebraic tensor restrictions, sharp $\mathrm{CAT}(0)$ five-point inequalities, and quantitative LOCC/separable postselection barriers on the Okamura–Seymour five-site network $K_{2,3}$, situated within the asymptotic spectral geometry of tensors.

**(A)** Using a $[[3,1,2]]_d$ stabilizer code and Weyl-operator maps indexed by a nonempty 3-AP-free set $G \subset \mathbb{Z}_d^2$ (for odd $d$), we prove an exact simultaneous restriction $E_{01}(d) \otimes \mathrm{GHZ}_{234}(|G|) \le K_{2,3}(d)$. With Behrend sets and finite-extension descent this yields, for every spectral point over every field $k$, $d_{01} + 2\delta_{234} \le C := \sum_{i \in \{0,1\},\, j \in \{2,3,4\}} d_{ij}$ and the $\omega_k$-deformed pentagonal inequality $d_{01} + \frac{2}{\omega_k} P \le C$, where $P := d_{23} + d_{24} + d_{34}$.

**(B)** We prove a sharp one-parameter elliptic frontier of global five-point inequalities in $\mathrm{CAT}(0)$ geometry (fully formalized in Lean 4): for every $\alpha \in [0, 1]$ and $\beta = \sqrt{1 - \alpha^2/9}$ (so $\alpha^2 + 9\beta^2 = 9$), every five points $A,B,p_1,p_2,p_3$ in every $\mathrm{CAT}(0)$ space satisfy $C \ge \alpha\,d(A,B) + \beta\,P$, with exact equality along the one-parameter family $A=(-1;o)$, $B=(1;o)$, $p_j=(0;j,3\beta/\alpha)$ in the three-sheet open book $B_3 = \mathbb{R} \times_{\ell_2} T_3$. At $(\alpha,\beta) = (1, \frac{2\sqrt{2}}{3})$ ($x = 2\sqrt{2}$), this yields $C \ge d(A,B) + \frac{2\sqrt{2}}{3}P$ and shows unconditionally that no spectral point matching that configuration up to a scale $c > 0$ can be Steiner-priced on the triple ($\delta_{234} \le 8c < 6\sqrt{2}\,c$). At the uniform optimum $\alpha = \beta = \frac{3}{\sqrt{10}}$ ($x = 3$, $(d_{01}, C, P) = (2, 6\sqrt{10}, 18)$), this yields $C \ge \frac{3}{\sqrt{10}}(d(A,B) + P)$. We also show that while $B_3$ is $\mathrm{CAT}(0)$ and its five-point witnesses are of negative type (though not $L^1$-embeddable), the full space $B_3$ fails negative type.

**(C)** On the Okamura–Seymour instance $X(Q) = E_{01}(Q) \otimes K_3(Q)$ versus $Y(q) = K_{2,3}(q)$, our stabilizer restriction gives the constructive algebraic lower bound $R^*_k \ge \frac{\omega_k}{2(\omega_k - 1)}$, hence $R^*_k \ge \frac{9}{10} = 0.9$ over every field by the established bound $\omega_k \le 9/4$. Combining our uniform $\mathrm{CAT}(0)$ bound $C \ge \frac{3}{\sqrt{10}}(d_{01} + P)$ with the $\mathrm{CAT}(0)$ curvature theorem for complete geodesic spectral spaces (OpenAI ETG, Cor. 3.4 & Thm. 4.3) yields the stronger non-constructive spectral bound $R^*_k \ge \frac{3}{\sqrt{10}} \approx 0.948683$ over every field. By contrast, every standard-basis monomial scheme, even with cancellations and subexponential direct-sum overhead, is capped at $R_{\mathrm{mon}} \le 6/7 \approx 0.8571$.

**(D)** We make the gap between algebraic restriction and physical conversion quantitative. For separable operations (hence LOCC) acting on $K_{2,3}(D)$ with target $E_{01}(Q) \otimes K_3(Q)$, success probability $p_{\mathrm{succ}}$ and squared fidelity $f$, we prove the one-shot bound $p_{\mathrm{succ}} f^2 \le D^6 / Q^8$, as a special case of exact and fixed-fidelity converses for arbitrary pure inputs. It follows that the optimal deterministic squared fidelity at rate $r \ge 3/4$ is $F^{\mathrm{opt}}_{\det} = D^{3-4r+o(1)}$. Conversely, for every odd $d \ge 3$ and nonempty 3-AP-free $G \subset \mathbb{Z}_d^2$, a normalized Fourier-phase stabilizer protocol extracts $E_{01}(d) \otimes \mathrm{GHZ}_{234}(|G|)$ from $K_{2,3}(d)$ with success probability exactly $|G|/d^4$, and composing it with Strassen's algorithm gives exact conversion at every rate $r < \log_2 7 / (2(\log_2 7 - 1)) \approx 0.7766$ ($> 3/4$) with explicit success probability at least $D^{-5.301 - o(1)}$. Hence $R_{\mathrm{LOCC,det}} = R_{\mathrm{LOCC,subexp\text{-}post}} = R_{\mathrm{SEP,fixed\text{-}fid}} = 3/4 < 6/7\;(\ge R_{\mathrm{mon}}) < 9/10 < 3/\sqrt{10} \le R_{\mathrm{SLOCC}} = R^*_{\mathbb{C}} \le 1$ (with $9/10 \le \omega/(2(\omega-1)) \le R^*_{\mathbb{C}}$ unconditional on ETG via $\omega \le 9/4$, and $3/\sqrt{10} \le R^*_{\mathbb{C}}$ conditional on ETG Thm. 4.3).

**(E)** As a supporting result, we give a characteristic-free proof via balanced-radix integer filtrations that laminar weighted flattening ranks extend from shared-index monomials to spectral points, so metric trees are spectrally realizable over every field.

## Key Results & Verification Receipt

- **Preprint:** `paper/main.pdf` (37 pages, compiled cleanly with 3-pass `TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex`, zero errors, zero warnings, zero overfulls, zero undefined references/citations).
- **Standalone Lean `v4.36.0` formalization:** `lean/` (`HyperbolicTensorSpectrum`, 20 library modules plus root import, **20,830 lines**, pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Fresh isolated rebuild & axiom audit receipt (`BUILD_RECEIPT.log`):** `lake build HyperbolicTensorSpectrum HyperbolicTensorSpectrum.AxiomAudit && lake env lean HyperbolicTensorSpectrum/AxiomAudit.lean` completed with **exit `0`**, verifying all **94/94** audited headline declarations strictly within `[propext, Classical.choice, Quot.sound]`, with **`0 sorry`**, **`0 admit`**, **`0` custom axioms**, and **`0 native_decide`**.
- **Provenance disclosure:** Primarily AI-generated paper and Lean `v4.36.0` formalization under human direction and review; human understanding covers selected parts alongside machine-checked verification of the Lean library and independent primary-source citation verification.
