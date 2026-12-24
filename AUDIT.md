# Audit of the Lean formalization

**24 December 2026** · [Notes of 23 December](output/pdf/BJ2026.pdf) · [Formal statements](STATEMENTS.md) · [Reproduction instructions](CHECKS.md)

The evidence supports **full formalization of the 31 numbered results as stated in the corrected notes**. Lean checked the proofs. The mathematical comparison with the [published article](https://doi.org/10.1007/s40072-026-00412-4) concerns the hypotheses and conclusions of those proofs. The notes retain the numbering of the article.

The distinction matters in Example 14. The two-dimensional wave kernel [has infinite Lᵖ norm for p ≥ 2](BJ2026/WaveBoundary.lean#L66). The bound in that example therefore gives no answer for Bessel color and p > 2 in dimension two. The [notes](BJ2026.tex#L1927) and the [index](FORMALIZATION.md) record this limitation. No additional estimate is claimed.

## Main mathematical checks

| Reference | What the proof uses |
|---|---|
| Example 2 | The [Brownian drift](BJ2026/PathEvaluation.lean#L76) is θs. The [variance per unit volume](BJ2026/Gamma.lean#L101) is σ₀² + vθ². The time change gives [equality in law for each set](BJ2026/BrownianTransform.lean#L100). Using a single Brownian path for disjoint sets [changes their joint law](BJ2026/ClockCovariance.lean#L80). |
| Assumption A1 and journal formulas (26)–(27) | For complex tests, (26) on p. 1926 needs $\widehat{\varphi}(-\xi)$ in place of $\overline{\widehat{\varphi}(\xi)}$ in the [bilinear pairing](BJ2026/FourierConvention.lean#L76). The two expressions agree for real tests. The [convolution formula (27)](BJ2026/FourierConvention.lean#L112) is unchanged. [Dalang’s criterion](BJ2026/DalangPair.lean#L64) uses the squared modulus of the multiplier. The extra sign condition on the multiplier appears in [A2](BJ2026/SpatialRepresentative.lean#L34). |
| Theorem 4.1(a) and Example 12 | At p = 2, [equality holds for real signed inputs](BJ2026/GreenBound.lean#L87). At p > 2 the comparison requires positivity in general, as the [counterexample](BJ2026/SignedCounterexample.lean#L41) shows. The [wave kernel is positive](BJ2026/WaveSign.lean#L153) for positive times precisely in dimensions 1, 2 and 3. [Example 12](BJ2026/WaveExample.lean#L67) uses that range. |
| Proposition 5.5 | The [weighted norm of the input](BJ2026/GreenFamily.lean#L96) must be finite. |
| Theorems 5.1 and 6.1 | [Existence and uniqueness](BJ2026/PhysicalStationarity.lean#L67) allow any real initial value. [Positive growth](BJ2026/LowerStatements.lean#L37) requires η ≠ 0 and positive noise variance, along with the other stated assumptions. At η = 0 the [zero solution](BJ2026/FreeSolution.lean#L70) rules out the general lower bound. |

[Lemma 7.1](STATEMENTS.md#r71) characterizes the domain of the divergence, the adjoint of the Malliavin derivative. The [approximation theorem](BJ2026/DerivativeCore.lean#L89) controls the derivative for a variable already in the domain. The [finite Picard sums](BJ2026/PicardDerivative.lean#L22) have explicit derivatives. The proof of [Theorem 7.3](STATEMENTS.md#r73) does not infer differentiability of the limit from L² convergence alone.

## Results of the checks

Lean’s kernel checks that a proof establishes the stated conclusion from its hypotheses. A replay asks the kernel to check the compiled proofs again. Here one replay checked the four project libraries together. The other started from an empty environment and included the imported dependencies.

| Check | Finding |
|---|---|
| [Isolated build](evidence/build.txt) | Lean 4.36.0 built the 524 local modules, their main import and the imported parts of the three direct dependencies from source. The other nine packages used existing caches at the recorded revisions. |
| [Principal statements](CheckIndex.lean) | All 58 distinct principal declarations are theorems cited by their own entries. Theorems 3.3 and 3.4 use the same declaration. Separate test copies correctly failed when Proposition 2.1 pointed to a definition or to the theorem for Example 12. |
| [Axioms](Audit.lean) | All 7,540 local declarations passed. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. The [individual report](evidence/axioms.txt) lists 700 names, including all 58 principal theorems. |
| [Kernel replay](evidence/verification.txt) | Lean reconstructed 7,533 local and 1,987 imported declarations and found the same types. The check excluded seven local functions and one imported function generated for execution. All theorems were included. The [second replay](evidence/fresh-kernel.txt) also passed. |
| [Manuscript and sources](evidence/verification.txt) | All 67 entry numbers were located on the cited journal pages. The 67 entries and 135 formulas contain 1,284 references to 813 declarations. Each name, file and line agreed with Lean. |
| [PDF and offline reader](evidence/layout.txt) | Three LaTeX passes reproduced the text, page content, destinations and links of all 60 pages. The reader opened all 202 items offline. The cover code resolves to the article DOI. |

## Scope of the review

The [five earlier reviews](REVIEW.md) used separate sessions of one AI model. They covered an earlier draft. This audit checked the revised files, including the proofs added after that review. The comparison of prose with formal statements remains a project assessment. There is no external certification.

The journal PDF and dependency checkouts are excluded from this distribution. [SHA256SUMS](SHA256SUMS) covers every distributed file except the checksum list itself. The mathematical sources and the typeset notes are unchanged from the stamp edition.
