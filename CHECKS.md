# Verification record

**Audit of 24 December 2026** &nbsp; [Manuscript](output/pdf/BJ2026.pdf) · [Formal statements](STATEMENTS.md) · [Mathematical review](REVIEW.md)

Lean checked the formal proofs under the hypotheses in their types. The [review](REVIEW.md) describes the comparison of those types with the mathematics. The journal reference check reads the heading and number on each cited page. It does not decide the meaning of mathematical prose.

## What was checked

| Check | Result |
|---|---|
| Journal concordance | 67 journal entries located on their cited pages in [the article](https://doi.org/10.1007/s40072-026-00412-4). |
| Manuscript | 60 PDF pages including the cover, 246 named LaTeX references, 555 PDF destinations, 1,036 internal links, 109 bookmarks and 12 embedded fonts. |
| Left margin | 67 marks below journal page numbers and 73 separate marks beside formulas. Their 140 rows contain 143 links back to the notes. |
| Formal statements | 31 results and 58 distinct principal theorems with their types printed by Lean. A statement may have several parts. Theorems 3.3 and 3.4 use the same declaration. |
| Full indexes | 1,284 citations of 813 distinct compiled declarations across 67 entries and 135 formulas. Each citation has the correct name, source file and line. |
| Reader | All 202 items, 43 pages of mathematical text, 813 exact types and 291 cited Lean files. |
| Local library | 524 modules containing 7,540 declarations. The 4,621 public theorem declarations include generated lemmas. These counts include intermediate definitions and results used in the proofs. |
| Axioms | Only `propext`, `Classical.choice` and `Quot.sound` were allowed in transitive dependencies. The [axiom report](evidence/axioms.txt) also gives the dependencies printed for 700 names, including the 58 principal ones. |
| Replay of the four projects | 7,533 local and 1,987 imported declarations checked again in 676 modules. The 9,520 reconstructed types agreed with the compiled types. Eight generated runtime definitions were excluded. |
| Replay from an empty environment | [Lean's checker](evidence/fresh-kernel.txt) finished successfully with the imported dependencies included. |

A journal mark covers the formulas in that statement. Of the 135 numbered displays, 59 share a statement's mark and 76 have a separate mark, with three pairs sharing one mark. The pairs are (2.7)–(2.8), (7.2)–(7.3) and (7.19)–(7.20). All 135 have their own entries in [EQUATIONS.md](EQUATIONS.md). A display that defines a quantity can occur inside a proved theorem. Its own index then describes the definition and the theorem's mark describes the conclusion.

## Guide to the source files

| Manuscript | Main points | Lean sources |
|---|---|---|
| §§1–2 | Mild equation, finite variance, jump moments and Fourier conventions | [Equation](BJ2026/Equation.lean), [Rosenthal](BJ2026/Rosenthal.lean), [Criterion](BJ2026/Criterion.lean), [Schwartz tests](BJ2026/SchwartzConvolution.lean) |
| §3 | The white noise representation and the two moment estimates | [Transfer](BJ2026/Transfer.lean), [Distributional integrands](BJ2026/DistributionProcess.lean), [Finite intervals](BJ2026/DistributionMoments.lean) |
| §4 | Convolution with a distribution, Riesz and Bessel kernels, and the signed counterexample | [Part (a)](BJ2026/GreenBound.lean), [Parts (b) and (c)](BJ2026/FunctionConvolution.lean), [Counterexample](BJ2026/SignedCounterexample.lean) |
| §5 | Existence, uniqueness, stationarity, moments and growth on nonnegative times | [Hypothesis B](BJ2026/Fundamental.lean), [Mild solutions](BJ2026/PhysicalTime.lean), [Stationarity](BJ2026/PhysicalStationarity.lean), [Growth](BJ2026/PhysicalGrowth.lean), [Examples 15–18](BJ2026/NonlinearTable.lean) |
| §6 | The lower bound and the five cases of weak intermittency | [Box condition](BJ2026/AngularCondition.lean), [Lower bounds](BJ2026/LowerStatements.lean), [Cases](BJ2026/Intermittency.lean), [Zero initial value](BJ2026/FreeSolution.lean) |
| Results 7.1–7.3 | Poisson chaos, derivative, adjoint and Anderson expansions | [Derivative](BJ2026/PoissonDerivative.lean), [Finite expansions](BJ2026/DerivativeCore.lean), [Filtrations](BJ2026/WhiteFiltration.lean), [Picard derivatives](BJ2026/PicardDerivative.lean), [Ordered kernels](BJ2026/AndersonExpansion.lean) |
| Results 7.4–7.10 | Second moments, Laplace transform, Gaussian comparison and asymptotics | [Series](BJ2026/LowerStatements.lean), [Spectral measure](BJ2026/AngularLaw.lean), [Gaussian solutions](BJ2026/PhysicalGaussian.lean), [Limits](BJ2026/PhysicalLimits.lean) |
| Appendix A | Plancherel for distributions and the predictable product σ-field | [Fourier](BJ2026/Fourier.lean), [Predictability](BJ2026/Predictable.lean) |

## Build

The [toolchain file](lean-toolchain) selects Lean 4.36.0. [Lake](lakefile.toml) is the build tool supplied with Lean. The [manifest](lake-manifest.json) fixes all twelve package revisions, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The build used isolated local copies of [LevyIntegration](https://github.com/JuanJimenez961/levy-integration-lean/tree/4273fef6637568a8d661c60d1fea1f27ef5ed4de), [LevySHE](https://github.com/JuanJimenez961/uniqueness-SHE-levy/tree/14a9030e9648263af6996c7b73a816a50c47ee28) and [WavePLC](https://github.com/JuanJimenez961/uniqueness_SWE_levy/tree/e18ae22d6fc7c7713bd1413f1433a02f423b836b).

In the [isolated build](evidence/build.txt), the local modules and all three direct dependencies started without compiled files. The other nine packages used existing build caches at the recorded revisions. The search path contained the isolated checkout and the Lean installation. No edits to the original libraries were needed. The originals are outside this distribution.

From the extracted project root, run the following with Python 3.9 or later, Git, Lean and Lake. The PDF check uses `pypdf`. The original article is needed only for `--journal`. To use the tested version of the Python package, run the following in a virtual environment.

```sh
python3 -m pip install -r requirements-audit.txt
```

To repeat both kernel checks and compare the notes with the Lean statements, run

```sh
python3 verify.py --replay --pdf
lake env leanchecker --fresh --verbose BJ2026
```

[verify.py](verify.py) runs the build and the proof checks. The flags `--replay` and `--fresh` can also be used in the same command. A normal run leaves the source indexes unchanged. The recorded output is in [verification.txt](evidence/verification.txt).

## What each program does

1. [check_concordance.py](check_concordance.py) compares the LaTeX entries, the page map and Appendix C. Each result and separate formula has exactly one mark and one matching row. The result and display indexes must contain the names cited in the row. The order in [BJ2026-map.json](BJ2026-map.json) is a reading order. The dependencies of the compiled proofs are checked separately.
2. [check_coverage.py](check_coverage.py) checks that all 524 Lean modules are reachable from [BJ2026.lean](BJ2026.lean) and reconstructs the entry index. [check_equations.py](check_equations.py) reconstructs the formula index, including the line of each label. [CheckIndex.lean](CheckIndex.lean) checks every cited name against the environment imported by Lean, including its module and declaration line. Each row marked as proved must include a theorem. For each of the 31 numbered results, the checker also reads the principal declarations from [the page map](BJ2026-map.json). It requires each one to be a theorem listed in the references for that result.
3. [check_statements.py](check_statements.py) issues `#check` for each principal statement. [check_alignment.py](check_alignment.py) repeats this for every distinct cited name. The reader includes the corresponding source files, the PDF checksum, the page images and the positions of the statements. The ordinary check compares the exact text and data. The optional `--images` check renders the pages again with `pdftoppm` and compares their PNG encodings. Different versions of that program can encode the same page differently.
4. [Audit.lean](Audit.lean) follows the axioms of every local declaration, including private definitions, generated declarations and dependencies in other packages. A proof using `sorry` would introduce `sorryAx` and fail the check. [verify.py](verify.py) also screens the mathematical source files for unfinished proofs, new axioms and commands that could bypass checking.
5. [Replay.lean](Replay.lean) constructs an environment containing the external imports. It checks that the four selected projects are absent from that environment. It resubmits their imported declarations to the kernel and compares each reconstructed type with its compiled type. It rejects new axioms. The excluded definitions have the generated suffix `_unsafe_rec` or the name `BJ2026.Dynamics.ctorIdx._impl`. Seven are local and one is imported. No theorem is among them.
6. [LeanChecker.lean, lines 41–43](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean#L41-L43) starts the additional `--fresh` check with an empty environment and replays the declarations from the root import. Lean's [replay implementation, lines 176–185](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean#L176-L185) skips constants marked `unsafe` or `partial`. Both replays use Lean's kernel. Neither is an independent implementation of the kernel.

For the meaning of a theorem type and the scope of these checks, see the Lean 4.36.0 reference on [elaboration and compilation](https://lean-lang.org/doc/reference/4.36.0/Elaboration-and-Compilation/), [interacting with Lean](https://lean-lang.org/doc/reference/4.36.0/Interacting-with-Lean/), [axioms](https://lean-lang.org/doc/reference/4.36.0/Axioms/) and [validating a proof](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/).

## Typesetting and cross-references

The cover and its figure are part of [BJ2026.tex](BJ2026.tex). Use pdfLaTeX with the packages in its preamble. Three passes resolve the references and the absolute positions of the margin marks. The tested versions are in [the environment record](evidence/tools.txt).

```sh
mkdir -p tmp/build
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=tmp/build BJ2026.tex || exit 1
done
python3 verify.py --pdf --aux tmp/build/BJ2026.aux --journal /path/to/s40072-026-00412-4.pdf
```

The last command checks the supplied PDF against the labels and pages in the new auxiliary file. It verifies the journal numbers, status words, target pages, positions of the marks and links in both directions. Different TeX installations can change line or page breaks. [The layout check](evidence/layout.txt) also records the monochrome rendering, page margins and cover QR code.

To check the embedded pages of the offline reader as well, use the Poppler version in [the environment record](evidence/tools.txt).

```sh
python3 check_alignment.py --images
```

## Checking a downloaded copy

From the project root, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. A match means that the files agree with this copy of the checksum list. The list is unsigned.

## After a deliberate revision

First rebuild the proofs with `lake build` and compile the revised LaTeX. Check any changed mathematical correspondence in the source lists. Update the explicit counts in the checking programs and text if the contents have changed. To publish the new PDF in the project and regenerate the indexes, use the commands below. The reader requires `pypdf` and Poppler's `pdftoppm` when generated.

```sh
cp tmp/build/BJ2026.pdf output/pdf/BJ2026.pdf
python3 check_concordance.py --write
python3 check_coverage.py --write
python3 check_equations.py --write --pdf --aux tmp/build/BJ2026.aux
python3 check_statements.py --write
python3 check_alignment.py --write
python3 verify.py --replay --pdf --aux tmp/build/BJ2026.aux
```

These commands update a working copy. The checksums and evidence in this distribution describe the files checked on 24 December 2026. A revised edition needs its own verification record and checksums.
