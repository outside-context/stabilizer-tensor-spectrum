# Stabilizer Restrictions, Operational Postselection, and Geometric Obstructions in the Asymptotic Spectrum of Tensors

**Paper:** [paper/main.pdf](paper/main.pdf) (37 pp., Version 2 updating Hexagon `2612.02354v1`) · **Formalization:** Lean `v4.36.0` (94 audited declarations, `0 sorry`) · **License:** [MIT](LICENSE)

This archive establishes algebraic tensor restrictions, a sharp one-parameter $`\mathrm{CAT}(0)`$ five-point elliptic frontier, and quantitative LOCC vs. SLOCC postselection barriers on the Okamura–Seymour network $`K_{2,3}`$. Together with a characteristic-free laminar tree realization, these results separate deterministic LOCC, standard-basis monomial, constructive algebraic, and full spectral conversion rates across arbitrary fields.

> **Version 2 Revision Note:** Updates `hexagon:2612.02354v1` following blind referee review with full attribution to OpenAI's "Euclidean geometry in the asymptotic spectrum of tensors" (ETG) and "Arithmetic tensor geometry" (ATG), updated $`\omega_k \le 9/4`$ benchmarks, the unified Lean-proved $`\mathrm{CAT}(0)`$ elliptic frontier, and a corrected summary of Vrana–Christandl (`arXiv:1603.03964`). See [HEXAGON_SUBMISSION.md](HEXAGON_SUBMISSION.md) for the full revision log.

## Main Results

| Result | Summary | Paper & Verification |
|---|---|---|
| **Stabilizer restrictions** | A $`[[3,1,2]]_d`$ stabilizer code and 3-AP-free set $`G \subset \mathbb{Z}_d^2`$ give $`E_{01}(d) \otimes \mathrm{GHZ}_{234}(\lvert G \rvert) \le K_{2,3}(d)`$, yielding $`d_{01} + 2\delta_{234} \le C`$ and $`d_{01} + \frac{2}{\omega_k}P \le C`$ over every field $`k`$. | Thms. A1–A2 · Lean (`K23StabilizerCode.lean`) + Paper |
| **Sharp $`\mathrm{CAT}(0)`$ five-point frontier** | For every $`\alpha \in [0,1]`$ and $`\beta = \sqrt{1 - \alpha^2/9}`$, every five points in every $`\mathrm{CAT}(0)`$ space satisfy $`C \ge \alpha\,d(A,B) + \beta\,P`$, attained on the open book $`B_3 = \mathbb{R} \times_{\ell_2} T_3`$. | Thms. B1–B2, Cor. 4.1 · Lean (`CAT0FivePoint.lean`) |
| **Open-book $`B_3`$ obstructions** | At $`(\alpha,\beta) = (1, 2\sqrt{2}/3)`$ this rules out Steiner pricing ($`\delta_{234} \le 8c < 6\sqrt{2}\,c`$). Full $`B_3`$ is not of negative type, certified on 128 points ($`Q(32) \ge 9.032 > 0`$). | Thm. B2(b)–(c), Rem. 4.3(i) · Lean (`OpenBookB3Witness.lean`) + Paper |
| **Okamura–Seymour rate hierarchy** | Constructively $`R^*_k \ge \frac{\omega_k}{2(\omega_k-1)} \ge \frac{9}{10}`$ (from $`\omega_k \le 9/4`$). Non-constructively $`R^*_k \ge \frac{3}{\sqrt{10}} \approx 0.9487`$ via ETG Thm. 4.3, whereas monomials obey $`R_{\mathrm{mon}} \le \frac{6}{7}`$. | Thms. C1–C2 · Paper + Lean (explicit-hypothesis `hCAT0`) |
| **LOCC vs. SLOCC postselection** | Separable/LOCC maps obey $`p_{\mathrm{succ}} f^2 \le D^6 / Q^8`$ ($`R_{\mathrm{LOCC}} = \frac{3}{4}`$). A Fourier-phase + Strassen $`2\times 2`$ protocol ($`q_2 = \frac{8}{875}`$) exceeds $`\frac{3}{4}`$ up to $`\approx 0.7766`$. | Thms. D.1–D.5, Cor. D.3 · Lean (`LOCCPostselection.lean`) + Paper |
| **Laminar tree spectral points** | Balanced-radix integer filtrations realize all metric trees with Steiner pricing over every field, alongside a characteristic-3 non-monomial counterexample and an unbounded $`r/2`$ separation beyond all bipartite flattening ranks. | Thm. E, Cor. 7.3, Rems. 7.5–7.6 · Lean + Paper |

Combining Theorems C1–C2 and D.1–D.5 yields the strict operational rate hierarchy over $`\mathbb{C}`$:

```math
R_{\mathrm{LOCC,det}} = R_{\mathrm{LOCC,subexp\text{-}post}} = R_{\mathrm{SEP,fixed\text{-}fid}} = \frac{3}{4} < \frac{6}{7}\;(\ge R_{\mathrm{mon}}) < \frac{9}{10} < \frac{3}{\sqrt{10}} \le R_{\mathrm{SLOCC}} = R^*_{\mathbb{C}} \le 1.
```

Here $`\frac{9}{10} \le \frac{\omega}{2(\omega-1)} \le R^*_{\mathbb{C}}`$ is unconditional on ETG (via $`\omega \le \frac{9}{4}`$), while $`\frac{3}{\sqrt{10}} \le R^*_{\mathbb{C}}`$ is conditional on ETG Thm. 4.3. Full theorem-by-theorem links live in [THEOREM_MAP.json](THEOREM_MAP.json) and Section 8.1 of [paper/main.pdf](paper/main.pdf).

## Quick Start / Reproduce

Requires `elan` / Lean `v4.36.0` (pinned Mathlib `fc4f59e577`) and TeX Live `pdflatex` for rebuilding the manuscript.

```bash
# 1. Verify bundle checksums
sha256sum -c SHA256SUMS.txt

# 2. Build the Lean v4.36.0 library and run the 94-declaration axiom audit
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build HyperbolicTensorSpectrum HyperbolicTensorSpectrum.AxiomAudit
lake env lean HyperbolicTensorSpectrum/AxiomAudit.lean

# 3. (Optional) Recompile the 37-page manuscript deterministically in UTC
cd ../paper
for _ in 1 2 3; do TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex -interaction=nonstopmode -halt-on-error main.tex; done
```

Expected outcome (archived in [BUILD_RECEIPT.log](BUILD_RECEIPT.log)): `lake build` exits `0` with `0 sorry`, `0 admit`, and `0 native_decide`, and `AxiomAudit.lean` reports strictly `[propext, Classical.choice, Quot.sound]` for all 94 headline declarations.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf` — Version 2 LaTeX preprint and compiled 37-page PDF (`0` warnings, `0` overfulls).
- `lean/` — Standalone Lean `v4.36.0` package `HyperbolicTensorSpectrum` (20 library modules + root import, 20,830 lines, `AxiomAudit.lean`).
- `THEOREM_MAP.json` — Machine-readable correspondence from every paper theorem to Lean declarations and paper-level trust boundaries.
- `BUILD_RECEIPT.log` — Isolated Lean build and `#print axioms` verification transcript.
- `HEXAGON_SUBMISSION.md` — Version 2 submission abstract, revision summary, and verification receipt.
- `IDENTITY_COMMITMENT.txt` — Public cryptographic identity commitment for `whetstone-math`.
- `MANIFEST.json`, `SHA256SUMS.txt` — Bundle inventory and SHA-256 checksums.
- `LICENSE` — MIT License.

## Verification Scope & Trust Boundary

- **Lean `v4.36.0` kernel (94/94 audited declarations, standard axioms only):** Proves Theorem B1's global $`\mathrm{CAT}(0)`$ elliptic frontier from `HasCAT0Geodesic`, Theorem B2(a)'s $`B_3`$ sharpness family (incl. $`x = 3`$ optimality), Theorem A1's finite-$`d`$ stabilizer restriction, exact SEP/LOCC bounds and Strassen witness $`q_2 = 8/875`$ (Theorem D), the 128-point non-negative-type certificate on $`B_3`$, Strassen monomial extension, and Theorem E.
- **Lean explicit-hypothesis bridge:** Corollary 4.1 and Theorem C1(b) ($`R^*_k \ge 3/\sqrt{10}`$) are formalized in `CAT0FivePoint.lean` taking ETG Cor. 3.4 / Thm. 4.3 as an explicit hypothesis `hCAT0`.
- **Analytic proofs on paper (outside Lean):** General Strassen duality (Thm. 2.1(i)), Behrend asymptotics and finite-extension descent (Thm. A2), ambient Steiner length $`6\sqrt{2}`$ and 5-point Gram checks (Thm. B2), the monomial barrier $`Q^7 \le q^6 L^3`$ (Thm. C2), fixed-fidelity and asymptotic LOCC composition (Thms. D.2, D.4, D.5), and finite $`\mathbb{R}`$-tree hull reduction. See [THEOREM_MAP.json](THEOREM_MAP.json) and Section 8.1 of [paper/main.pdf](paper/main.pdf).

## Citation & Provenance

```bibtex
@misc{whetstone2026stabilizer,
  author       = {Whetstone Math},
  title        = {Stabilizer Restrictions, Operational Postselection, and Geometric Obstructions in the Asymptotic Spectrum of Tensors},
  year         = {2026},
  month        = dec,
  howpublished = {Preprint (Version 2, updating Hexagon 2612.02354v1)},
  note         = {Contact: whetstone@outside-context.dev}
}
```

**Authorship and AI Assistance:** Matching the Hexagon record for `2612.02354`, this manuscript and its companion Lean `v4.36.0` formalization were primarily AI-generated under human direction and review. Human understanding covers selected parts alongside machine-checked verification of the Lean library and independent verification of cited external literature.

Released under the [MIT License](LICENSE).
