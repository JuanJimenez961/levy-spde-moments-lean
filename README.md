# Moment estimates for solutions of SPDEs with Lévy colored noise

**Lean 4.36.0** · [Download ZIP](https://github.com/JuanJimenez961/levy-spde-moments-lean/archive/refs/heads/main.zip) · [Notes (PDF)](output/pdf/BJ2026.pdf) · [Lean statements](STATEMENTS.md) · [Audit](AUDIT.md) · [Build and checks](CHECKS.md)

This repository contains the Lean proofs and accompanying notes for the [article by Raluca M. Balan and Juan J. Jiménez](https://doi.org/10.1007/s40072-026-00412-4). The results concern stochastic heat and wave equations driven by spatially colored Lévy noise. They cover existence, uniqueness, moment bounds and the growth of the second moment.

**The evidence supports full formalization of all 31 numbered results under the hypotheses in the notes.** These comprise 12 theorems, 10 lemmas, 7 corollaries and 2 propositions. [Appendix B](output/pdf/BJ2026.pdf#page=47) summarizes the changes to the published statements. The proof of Example 12 uses a positive wave kernel in dimensions 1, 2 and 3. The positive growth result in Theorem 6.1 requires a nonzero initial value of either sign. Theorem 5.1 allows zero.

## Read a proof

In the [notes](output/pdf/BJ2026.pdf), select the **Lean** mark below a journal page number. It opens the corresponding row of Appendix C. **Covered** identifies an assertion proved under the listed hypotheses. **Defined** identifies a definition or assumption. Select the entry in the first column to return to the text.

For example, [Theorem 4.1(a)](STATEMENTS.md#r41) gives equality at *p* = 2. At *p* > 2, the [Lean theorem](BJ2026/GreenBound.lean#L87) requires positivity of the Green distribution. A [signed counterexample](BJ2026/SignedCounterexample.lean#L41) shows why this matters.

| To find | Open |
|---|---|
| The assumptions and conclusions printed by Lean | [58 principal statements](STATEMENTS.md) |
| A result, example, remark or definition by journal number | [67 entries](FORMALIZATION.md) |
| A formula and the declarations used to justify it | [135 numbered displays](EQUATIONS.md) |
| The manuscript source or the Lean imports | [BJ2026.tex](BJ2026.tex) · [BJ2026.lean](BJ2026.lean) · [Source guide](CHECKS.md#guide-to-the-source-files) |

For a side-by-side view, download and extract the project, then open [CORRESPONDENCE.html](CORRESPONDENCE.html) in a browser. The reader includes the pages of the mathematical text, the statements and the cited Lean files. It works offline.

## Download and verify

Sign in to GitHub with access to this repository. [Download the ZIP](https://github.com/JuanJimenez961/levy-spde-moments-lean/archive/refs/heads/main.zip) and extract it, or clone the repository with Git.

```sh
git clone https://github.com/JuanJimenez961/levy-spde-moments-lean.git
cd levy-spde-moments-lean
```

Install Git and [Lean with Elan](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) selects Lean 4.36.0. Run these commands from the folder containing [lakefile.toml](lakefile.toml).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean CheckIndex.lean
```

The first command downloads precompiled Mathlib files to shorten the build. The second builds the proofs. [Audit.lean](Audit.lean) checks the axioms used by every local declaration. It permits only `propext`, `Classical.choice` and `Quot.sound`. [CheckIndex.lean](CheckIndex.lean) checks the cited names, files and source lines and confirms that all 58 principal declarations are theorems.

Lake uses the revisions in [lake-manifest.json](lake-manifest.json). The first build needs access to the dependencies, including [LevyIntegration](https://github.com/JuanJimenez961/levy-integration-lean/tree/4273fef6637568a8d661c60d1fea1f27ef5ed4de), [LevySHE](https://github.com/JuanJimenez961/uniqueness-SHE-levy/tree/14a9030e9648263af6996c7b73a816a50c47ee28) and [WavePLC](https://github.com/JuanJimenez961/uniqueness_SWE_levy/tree/e18ae22d6fc7c7713bd1413f1433a02f423b836b).

## Optional checks

With Python 3.9 or later, `python3 verify.py` also checks the statement and formula indexes against Lean. For the PDF checks and two further checks of the compiled proofs, run the following in a Python virtual environment.

```sh
python3 -m pip install -r requirements-audit.txt
python3 verify.py --pdf --replay --fresh
```

The [audit](AUDIT.md) gives the findings and links to the recorded output. To check the downloaded files, see [checksums](CHECKS.md#checking-a-downloaded-copy). The [verification guide](CHECKS.md) explains how to rebuild the PDF and check the journal references.

## Conventions

- The driving noises are given. The Lévy noise is centered and has finite variance. The [Gaussian comparison](BJ2026/PhysicalGaussian.lean#L138) allows the two noises to live on different probability spaces.
- [Uniqueness](BJ2026/PhysicalStationarity.lean#L67) means equality almost surely at each fixed space-time point among mild solutions with uniformly bounded second moments on every finite time interval.
- The angular frequency in the article is 2π times the frequency used by Lean. The [distribution pairing](BJ2026/FourierConvention.lean#L76) is bilinear. The [spectral density](BJ2026/Phase.lean#L72) involves the squared modulus of the Fourier transform of the spatial kernel. [Assumption A2](BJ2026/SpatialRepresentative.lean#L34) imposes additional positivity and regularity conditions. For [product kernels](BJ2026/SpatialCases.lean#L28), these conditions apply to each factor.
- For a Poisson chaos expansion $F=\sum_{n\ge 0} I_n(f_n)$ with symmetric kernels, the [Malliavin derivative](BJ2026/PoissonDerivative.lean#L24) exists in mean square [exactly when](BJ2026/Malliavin.lean#L39) $\sum_{n\ge 1}n\,n!\,\lVert f_n\rVert_2^2<\infty$. [Theorem 7.3](STATEMENTS.md#r73) gives the derivatives of the finite Picard sums. Convergence in L² alone does not establish differentiability of the limit.

## Citation and disclosure

Raluca M. Balan and Juan J. Jiménez, *Moment estimates for solutions of SPDEs with Lévy colored noise*, *Stochastics and Partial Differential Equations: Analysis and Computations* **14** (2026), 1910–1969. [DOI](https://doi.org/10.1007/s40072-026-00412-4) · [BibTeX](CITATION.bib)

The [disclosure](output/pdf/BJ2026.pdf#page=2) describes the use of AI tools under Juan Jiménez’s guidance. The [mathematical review](REVIEW.md) records what the five reviewers examined and which changes followed. Lean checks the proofs against their formal statements. Comparing those statements with the article requires mathematical judgment.

The [Apache License 2.0](LICENSE) is included with this repository. The journal article is available through its [DOI](https://doi.org/10.1007/s40072-026-00412-4).
