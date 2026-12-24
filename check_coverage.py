"""Cross-check the journal concordance and link the local proof declarations."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent
journal = json.loads((ROOT / "BJ2026-map.json").read_text())
# 'proved' means the indicated mathematical statement under its stated
# hypotheses. 'part' names an actual checked subresult. 'open' is explicit.
records = """
def1|definition|Equation lipValue lipValue_least Equation.optimal MildOn MildOn.initial MildOn.extension Mild.onNonneg UniformMoment LiftDomain lift Stochastic|A real initial constant, the white-noise convolution and the mild equation at each fixed nonnegative time and point. Both Lipschitz constants may be chosen as the exact suprema of the difference quotients.
ex1|proved|gammaMarkMoment gammaFirst gammaSecond gammaMoments gammaValue_integral gamma_centered_law gammaValue_law gamma_independent|The Gamma law includes the null set. The characteristic integral, compensator, moments and independence agree with the white noise basis.
ex2|proved|varianceGammaFactor varianceGammaSecond varianceGammaMoments varianceGammaLaw bilateral_centered_moment varianceGamma_charFun varianceGamma_centered_law varianceGamma_time_change gamma_clock_covariance gamma_clock_covariance_pos gamma_clock_joint_ne|Both half-lines, the drift and variance, all positive moments and equality in law for each set. The shared Brownian path gives strictly positive covariance for independent clocks of positive volume, excluding equality of the joint laws.
r21|proved|elementary_white white_integral white_test_levy poissonRosenthalAt poissonRosenthal rosB rosB_pos rosB_finite rosConstant compensatedRosenthal|The elementary formula, compensated representation, isometry and fixed-time bound. The proof chooses a finite coefficient depending only on p for the Poisson estimate. The general maximal martingale inequality quoted in the notes is a separate route.
r22|proved|largeJumpWhite|Large jumps in the deterministic integral.
r23|proved|detMomentIff detMomentCases detMomentNonzero zero_test_counterexample tailMarks_levy|Both zero cases, including the counterexample with second moment one and infinite third moment.
def2|definition|tempered|Polynomial weight formulation.
a1|definition|A1 SpectralPair WeakTransform SpectralPair.hermitian|Distributional transforms in unitary coordinates and Hermitian symmetry of the symbol.
r24|proved|SpectralPair.test paperFT_inversion paper_spectral_integral SpectralPair.angular_pairing A1.covariance_pairing SpectralPair.paper_inverse schwartzConvolution complex_colored_exists colored_spectral_pair colored_physical_pair covariance_integrable colored_spectral_isometry|Pointwise inversion in the paper’s Fourier convention, L² convolution and both covariance representations for complex tests.
rm1|proved|spectral_schwartz fractional_square_tempered fractional_hermitian fractional_riesz fractional_degree fractional_singular fractional_white intervalFT_eq fractional_unit_positive fractional_spectral_covariance fractional_noise|Unit multiplier in angular frequency. All three Hurst regimes, the distributional obstruction, the Dirac mass and the four-endpoint covariance of the real stochastic integrals are proved.
a2|definition|A2 SpatialA2 tensor_assumptions SpatialA2.nonneg SpatialA2.even SpatialA2.spectral SpatialA2.cov_even SpatialA2.continuity SpatialA2.even_ae SpatialA2.rootSpectrum auto A1.autocorrelation auto_sub auto_pair signed_pair A1.power_two A1.covSpectrum A2.rootSpectrum PositiveSpectrum.positive_energy PositiveSpectrum.complex_energy|SpatialA2 allows ordinary representatives and factorwise representatives for products. The extended autocorrelation represents f almost everywhere and fixes the values for singular measures. Both energy identities hold, including infinite nonnegative energies and the mixed complex form under finite energies of the moduli.
r25|proved|indicatorConvolution NoiseSet.spectral_pair IsColored.covariance IsColored.martingale IsColored.covariation IsColored.countably_additive IsColored.rectangle|Indicator tests, covariance, additivity and identification with the indicator of a space-time rectangle.
r26|proved|spacetimeTest spatial_inverse frequencyIntegral_exists colored_space_time colored_test_isometry spatial_test_completion deterministic_test_completion deterministic_operator fixed_time_operator SpatialColored.atTime|Smooth tests, jointly measurable inverse transforms and the deterministic completions. The Lean norms display the factor √m₂ explicitly.
ex3|proved|heat_fourier heat_A1 heat_A2 heat_auto heat_integral|Heat transform, spatial regularity, autocorrelation and normalization.
ex4|proved|riesz_mixture riesz_spectral riesz_A1 riesz_A2 riesz_semigroup riesz_auto riesz_origin|Fourier identity on Schwartz tests, exact Gamma constant, spatial regularity and convolution including the divergent diagonal.
ex5|proved|bessel_integral bessel_fourier bessel_A1 bessel_A2 bessel_semigroup bessel_origin bessel_auto|Mass, pointwise Fourier transform, off-origin continuity, semigroup and finiteness at zero precisely above the dimension.
ex6|proved|poisson_integral poisson_characteristic poisson_fourier poisson_semigroup poisson_auto poisson_A1 poisson_A2|Gamma normalization, isotropic Cauchy law, Fourier transform and convolution at every separation.
ex7|proved|tensor_transform tensor_A1 tensor_assumptions tensor_even tensor_autocorrelation tensor_auto tensor_continuity SpatialA2.continuity|The factorwise hypotheses imply A1 and the product case of SpatialA2. The extended covariance is specified even on coordinate hyperplanes.
r31|proved|IsColored.elementary coloredDensity integralTransfer physical_isometry Plus.inner_physical Plus.physical_energy CellDomain.density CellDomain.multiply_ofPlus CellDomain.integralAt_eq CellDomain.integralAt_isometry CellDomain.integral_process CellDomain.weighted_transfer weighted_physical_isometry weighted_measure IsWeighted.elementary_completion IsWeighted.block_span IsWeighted.countably_additive IsWeighted.covariation|Density, signed physical seminorms and transfer for both completions. The weighted measure acts on elementary fields with bounded random coefficients and has countable additivity in mean square and the physical predictable bracket.
rm2|proved|predLaw spectral_span_iff cell_gram spectralMap_elementary spectralMap_norm spectralMap_range spectralMap_energy PredictableDistribution.mem reciprocal_bound completion_distribution|The real elementary completion is isometric to the Hermitian part of predictable spectral L². The reciprocal condition gives a weakly predictable real tempered distribution with jointly measurable Fourier density.
rm3|proved|predictable_product Plus.mul_deterministic Plus.mul_bounded poisson_sqrt_summable MarkCell.heavy_tail block_energy MarkCell.product_counterexample|Both product rules and the predictable counterexample. A positive finite Poisson count yields the coefficient with finite second and infinite fourth moment.
hypa|definition|HypothesisA Stationary StationaryOn StationaryOn.slice StationaryOn.spectrum HypothesisA.spectralKernel HypothesisA.productSpectrum spectral_conv_tempered weighted_test_energy CellDomain.weighted_test_isometry|Uncentered stationary second moments. On a finite interval the spectral measure is uniquely determined at each positive time. Its convolution with the color spectrum is tempered and represents the product covariance.
rm4|proved|weighted_rescaling variance_finite_iff variance_null_iff same_cell_domain same_completion|For the fixed filtration, kernel and integrand, positive finite mark variance leaves null spaces, domains and the unscaled completion unchanged.
r32|proved|distribution_process PositiveFamily.kernel RepresentsOn.fourier RepresentsOn.energy measure_process measureRepresentation PositiveOnTests.radon rapid_of_smear RapidDistribution.measure RapidConvolver.measure rapid_distribution_kernel positive_green_kernel GreenSymbol.measureFT_eq spectralPower_auto spectralPower_auto_finite twisted_physical lift_spectral_at|On (0,T] a weakly measurable positive distribution determines a unique measure kernel. One predictable white integrand and one martingale give the exact second moment and the bound by the spatial supremum at every terminal time up to T.
r33|proved|distribution_moments kPower_column spatialSup_inside Stationary.iSup_pnorm HypothesisA.spatialSup momentOnInterval moment_estimates_at moment_finite_at|The finite-interval estimate uses the spatial supremum and the actual convolution norms for the process of Theorem 3.2, including zero time.
r34|proved|distribution_moments kPower_column momentIntegral moment_estimates_at moment_finite_at|The two terms use the exact spatial supremum and the same constant for every time horizon.
rm5|proved|distribution_criterion detProfile_moment deterministic_zero deterministic_criterion deterministic_criterion_at|With positive variance, both moment conditions are necessary and sufficient when the deterministic energy is positive. At zero energy the integral vanishes almost surely.
def3|definition|RapidConvolver ActsByConvolution.multiplier rapidConvolver_iff GreenSymbol GreenSymbol.unique GreenSymbol.convolve_test TransposedConvolution GreenSymbol.transpose RapidConvolver.convolution GreenSymbol.fourier_convolution GreenSymbol.real_iff distribution_linear_symbol LinearSymbol FourierColumn lagSymbol LinearSolution inverse_family linear_distribution_solution LinearSolution.zero LinearSolution.stationary|Rapid decrease, the unique Fourier multiplier, convolution by transposition, the L² integrand and the predictable, mean-square continuous and spatially stationary solution.
rm6|proved|linear_solution linear_iff_deterministic additive_iff_linear physical_column FourierColumn.plancherel LinearSolution.isometry Additive.isometry LinearSolution.criterion LinearSolution.bound|Spectral and physical forms of the stochastic integral, variance and the deterministic criterion.
a3|definition|A3 powerKernel_meas powerKernel_two A1.power_two A3.unique A3.two|The distributional transform is a unique positive tempered measure. At p = 2 it equals the original spectral measure.
ex8|proved|heat_powerKernel heat_A3|Explicit positive spectral measure and exact formula for the power kernel for any p > 0.
r41|proved|green_convolution_bound riesz_convolution_lp bessel_convolution_lp GreenSymbol.convolution_two GreenSymbol.convolution_positive GreenSymbol.convolution_lp linear_two powerKernel_bound convolutionEstimate hardyLittlewoodSobolev convolutionRiesz young_L1 signed_heat_input massDilation_lpSquare signed_heat_counterexample function_transpose riesz_convolution_transpose bessel_convolution_transpose GreenSymbol.transposed_eq heat_positive_on_tests wave_positive_on_tests_iff|For p = 2 the comparison is an equality for real signed inputs. For p > 2 it assumes positivity. A real Schwartz counterexample rules out an unconditional signed comparison. In parts (b) and (c) the ordinary convolutions exist absolutely almost everywhere and agree with transposition when the input acts by convolution on Schwartz tests.
rm7|proved|columnJ_power columnMoment_le LinearSolution.sufficient divergent_majorant|The time integral of the p/2 power of the bound suffices. At p = d = 2 the Bessel bound can diverge even for finite energy.
rm8|proved|A1.spatialDalang_eq bessel_two_formula bessel_two_decay dalang_dimension_one dalang_dimension_two dalang_dimension_high heat_dalang riesz_dalang_iff bessel_dalang_iff|Bessel representation, exponential decay, all three local criteria and the exact parameter ranges.
ex9|proved|heat_positive_on_tests heat_spectral_J heat_heat_J heat_heat_row kPower_heat_heat heat_power MomentRow.uniform heat_second_formula heat_variance_unbounded|Spectral comparison at shifted time, uniform moments on finite intervals and divergence of the variance in dimensions one and two for nonzero noise.
ex10|proved|heat_riesz_J SpatialBound.integral heat_riesz_time_iff heat_riesz_endpoint heat_riesz_row MomentRow.additive|Both powers and the excluded endpoint of the time integral used in the proof.
ex11|proved|heat_bessel_J heat_bessel_time_iff heat_bessel_dimensions heat_bessel_endpoint heat_bessel_row MomentRow.additive|The spatial bound in every dimension, the time integral and the one-dimensional estimate for 2 ≤ p < 3.
ex12|proved|wave_heat_example wave_heat_comparison wave_heat_positive_bounds wave_positive_on_tests_iff waveDistribution_fourier wave_heat_column waveH_bound heatPowerSpectrum_finite heat_A3 GreenSymbol.convolution_positive linear_solution|For 1 ≤ d ≤ 3 the wave fundamental solution is a positive measure. The proof applies Theorem 4.1(a), uses the finite mass of the heat spectrum and integrates the bound. The dimension restriction concerns this proof.
ex13|proved|wave1_riesz_J wave1_riesz_row greenTwo_power_iff planar_riesz_source_iff wave2_riesz_J wave2_riesz_row MomentRow.additive|Spatial and moment estimates and the exact source integrability threshold in dimension two.
ex14|proved|wave1_bessel_J wave1_bessel_row MomentRow.additive greenTwo_memLp_iff greenTwo_norm_infinite|The estimate in dimension one. In dimension two the uncolored wave kernel fails to belong to Lᵖ for p ≥ 2. The higher moments with Bessel color remain open in the paper.
hypb|definition|HypothesisB HypothesisB.data Rapid.multiplier RapidMeasure.symbol positive_rapid_iff positiveFamily_of_measure|The Fourier transform at each frequency need only admit a continuous extension to time zero. For positive distributions rapid decrease is equivalent to finite polynomial moments of the representing measure.
rm9|proved|heat_hypothesis heat_distribution_measure wave1_hypothesis wave2_hypothesis wave3_hypothesis wave_positive_family wave_one_test wave_two_test wave_three_surface wave_three_test wave_increment waveMajorant_energy waveG3_symbol heat_positive_on_tests wave_positive_on_tests_iff|All of Hypothesis B under Dalang’s condition for the named dimensions. The measure kernels represent the distributions with the specified normalization.
r51|proved|HypothesisB.mild MildOn.unique MildOn.continuous mildExistUnique Mild.unique Picard.fixed Picard.first Picard.recurrence_two volterra_summable|The half-line statement gives existence, the prescribed initial value, continuity into L² and uniqueness up to modification. The finite-interval recursion controls the differences.
def4|definition|PropertyS|Joint law of solution values and noise evaluations.
r52|proved|poissonTranslationLaw shiftNoiseLaw|Translation of the random measure and the colored noise.
r53|proved|MildOn.stationary jointStationary SpatialLawOn.moment SpatialLawOn.lyapunov noiseCoefficient_stationary Picard.equivariant Equivariant.increment|Joint stationarity at nonnegative times gives spatially constant moments and upper exponents. The increment identity holds at distinct times.
r54|proved|MildOn.moment solutionMoment Stochastic.interval_lip drift_interval_lip drift_interval_mass Picard.recurrence Picard.summable|The same solution works for all admissible orders. The finite-interval recursion includes both Lipschitz constants and the ordinary drift.
ex15|proved|NonlinearTable MomentRow.table heat_heat_table heat_riesz_table heat_bessel_table MomentRow.solution heat_heat_row heat_riesz_row heat_bessel_row heat_drift|All three heat cases include existence, uniqueness and uniform moments with drift allowed.
ex16|proved|NonlinearTable MomentRow.table wave1_heat_table wave2_heat_table wave3_heat_table wave1_riesz_table wave2_riesz_table wave1_bessel_table MomentRow.solution wave_heat_row wave1_riesz_row wave2_riesz_row wave1_bessel_row waveG1_mass waveG2_mass waveG3_mass wave_drift|All four wave rows, including the three dimensions of the heat color and the surface measure in dimension three.
r55|proved|distribution_young positive_family_global GreenFamily.transposed GreenFamily.linear young_column LinearData.column_power LinearData.cost stochasticYoung stochasticYoung_finite weightedSpace_iff weightedSpace_onto predictableSpace_complete IsVersion.eq_iff IsVersion.distance|A finite weighted input norm and two finite Laplace terms give the claimed bound. The proof by direct integration does not require stationarity. The predictable fields form a Banach space modulo modification.
r56|proved|HypothesisB.upper MildOn.upper MildOn.weighted upperExponent_optimal upperExponent lipValue_least Equation.optimal_rates column_admissible rates_eventually Additive.weighted Picard.weighted_first Step.weighted_lip Picard.weighted_series Picard.weighted_limit Mild.weighted growth_inf|The exponent divided by p is bounded by the infimum over the full admissible set. Each admissible rate gives the same solution with finite weighted norm.
ex17|proved|heat_heat_table heat_riesz_table heat_bessel_table MomentRow.column_rates MomentRow.admissible heat_heat_row heat_riesz_row heat_bessel_row MomentRow.rates RateEstimate.admissible|Both powers of the Laplace bound in all three rows, with the strict upper endpoints and the exponent bound for zero drift.
ex18|proved|wave1_heat_table wave2_heat_table wave3_heat_table wave1_riesz_table wave2_riesz_table wave1_bessel_table MomentRow.column_rates MomentRow.admissible wave_heat_row wave1_riesz_row wave2_riesz_row wave1_bessel_row MomentRow.rates waveG3_mass|Both positive exponents and the growth bound, including the sphere case and the strict two-dimensional Riesz endpoint.
r61|proved|FundamentalModel.lower AngularDecreasing.density Dynamics.boxCondition FundamentalModel.lowerCondition angularQ_box lowerExponent Mild.absolute_lower Mild.absolute_iterate physicalResolvent_fourier Represented.next Qterm_physical Qterm_product Qterm_box Mild.box_series HeatSymbol.angular_laplace WaveSymbol.angular_laplace free_solution Mild.zero_initial zero_initial_counterexample|The one-sided coefficient condition and the angular-frequency box give positivity for nonzero free value and positive variance. With zero free value and σ(r) = L times the absolute value of r, the heat example has exponent minus infinity.
r62|proved|MildOn.nonlinearWeak nonlinearWeak heat_case wave1_heat_case wave2_heat_case wave1_riesz_case wave1_bessel_case heat_condition wave_condition|All five cases with nonzero free value, positive variance and all required mark moments.
r71|proved|multiple_disjoint_ae poisson_chaos scalarKernels_zero_ae fieldKernels_zero_ae mallDerivative MalliavinDomain.hasSum_section derivative_domain_iff MalliavinDomain.norm derivative_dense derivative_closed MalliavinDomain.core skorohod_iff_partial divergenceDomainPoisson Skorohod.series noiseFieldSigma fieldSpace_eq MalliavinDomain Skorohod|Derivative and divergence on the completed Poisson space. Measurability of marked integrands refers to the Poisson and mark variables even when the displayed Lean type omits the implicit σ-field. The derivative domain and graph approximation concern the norms specified in Section 7.
r72|proved|basisPaths_exists BasisPaths.jump_count no_simultaneous_marks BasisPaths.filtration_eq BasisPaths.filtration_iff divergenceIto_ofWhite divergenceIto divergenceIto_exists|The jump count formula and absence of simultaneous marks give equality of the completed natural pasts. The divergence agrees with the predictable integral under the natural filtration of the white noise.
r73|proved|FundamentalModel.expansion MildOn.chaos orderedIntegral orderedIntegral_ae orderedIntegral_mem orderedIntegral_toLp orderedFn FundamentalModel.real_density orderedFn_integral orderedProduct_integrable orderedFn_support orderedFn_mem Picard.divergence_step Picard.chaos_coefficient Picard.chaos_truncation Picard.derivative_truncation marked_coefficient andersonChaos orderedFn_one|The natural white filtration suffices. The checked expansions include symmetrization, differentiation of each finite Picard sum and convergence in L² after subtracting the free value.
r74|proved|FundamentalModel.angular_second FundamentalModel.angular_laplace angularLaw_mp angularLaw_pi angularJ_eq angularQ_eq FundamentalModel.second FundamentalModel.laplace_second MildOn.second anderson_second ordered_factorial anderson_factorial anderson_first_energy Jterm_one momentSeries_split momentSeries_initial momentSeries_zero_coupling ordered_energy iterate_representation freqChain_finite freqChain_simplex Jterm_simplex laplace_Jterm laplace_series Qterm_product|The second moment and its Laplace transform use the paper’s angular frequencies. Every order includes its spectral normalization. The zero and first orders, initial time, vanishing coupling, cumulative frequencies and factorial cancellation are explicit.
r75|proved|FundamentalModel.andersonPositive FundamentalModel.angular_laplace anderson_positive laplace_series angularQ_box|The linear coefficient can change sign. The lower bound follows from the second moment with the exact spectral multiplier.
r76|proved|MildOn.andersonWeak andersonWeak anderson_positive heat_case wave1_heat_case wave2_heat_case wave1_riesz_case wave1_bessel_case|Same five cases for positive linear coefficient, with the second moment series.
r77|proved|GaussianOn.exponent gaussianExponent GaussianWhite.coloredEval_gaussian GaussianWhite.coloredEval_pair gaussianOn_exists_unique GaussianSolution.unit_data GaussianSolution.initial_log initial_log_vanishes gaussian_absorb_coefficient GaussianWhite.scaled_pair A1.amplitude A2.amplitude SpatialA2.amplitude Dalang.amplitude gaussian_spectral_limit variationalEnergy_eq realH1_iff variationalEnergy_physical variationalEnergy_scale twoParticleEnergy_scale A1.degree_lt HomogeneousSpectrum.measure_scale GaussianSolution.vanishing GaussianOn.null_rate Dynamics.gaussianRate Dynamics.rateStatement|Amplitude, initial factor, the real unit H¹ formula, both variational scalings, strict dimension and Dalang thresholds, heat limit and wave upper limit. The two-particle identity is proved directly.
r78|proved|MildOn.levy_exponent levyExponent A1.homogeneous anderson_spectral_limit Picard.gaussian_pair MildOn.gaussian_comparison GaussianOn.comparison second_moment_comparison Mild.vanishing MildOn.null_rate Dynamics.variationalRate|Spatial scaling passes from κ to f. Dalang’s condition forces d − α < 2 for nonzero color. The Gaussian comparison with θ² = m₂λ² includes the two-point recursion on different probability spaces.
r79|proved|GaussianOn.riesz_limit gaussianRiesz rieszRho_eq series_spectral_limit Similarity.series GaussianSolution.second gaussianOn_exists_unique gaussian_exists_unique|Gaussian white random measure with spatial lift. Predictable integral, Picard convergence, real variational constant and both limits are proved.
r710|proved|MildOn.riesz_limit levyRiesz anderson_spectral_limit rieszRho_eq rieszFormKernel_eq riesz_dalang|Heat in every positive dimension and waves in dimensions one and two. The angular-frequency form uses real unit vectors and the factor (2π)⁻ᵈ.
ra1|proved|fourierL2OfDistrib WeakTransform.energy|Extended Plancherel and uniqueness.
ra2|proved|predictableProd|Predictability with an extra spatial variable.
""".strip()


def declarations():
    locs = defaultdict(list)
    modules = {}
    for path in [ROOT / "BJ2026.lean", *sorted((ROOT / "BJ2026").rglob("*.lean"))]:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        lines = path.read_text().splitlines()
        modules[module] = [m[1] for text in lines if
                           (m := re.match(r"^(?:public )?import (BJ2026\.\S+)", text))]
        namespaces = []
        for num, line in enumerate(lines, 1):
            if m := re.fullmatch(r"namespace (\w+)", line):
                namespaces.append(m[1])
            if namespaces and line == "end " + namespaces[-1]:
                namespaces.pop()
            m = re.match(r"^(?:@\[[^\]]+\] )?(?:noncomputable )?(?:def|theorem|lemma|structure|abbrev|class|inductive|instance) ([^ ({:\[]+)", line)
            if m:
                full = ".".join(namespaces + [m[1]])
                if full.startswith("BJ2026."):
                    locs[full.removeprefix("BJ2026.")].append((str(path.relative_to(ROOT)), num))
    todo = ["BJ2026"]
    seen = set()
    while todo:
        module = todo.pop()
        if module not in seen:
            seen.add(module)
            todo.extend(modules[module])
    assert set(modules) == seen, ("Proof modules outside the root import tree", set(modules) - seen)
    return locs


def generate():
    targets = {}
    for row in records.splitlines():
        key, status, names, detail = row.split("|")
        assert key not in targets
        targets[key] = (status, names.split(), detail)
    assert set(targets) == {e["id"] for e in journal["entries"]}
    locs = declarations()
    rows = []
    data = []
    for entry in journal["entries"]:
        key = entry["id"]
        status, names, detail = targets[key]
        refs, links = [], []
        assert status == "open" or names, key
        for name in names:
            assert len(locs[name]) == 1, (name, locs[name])
            file, line = locs[name][0]
            refs.append(dict(name="BJ2026." + name, file=file, line=line))
            links.append(f"[§{name}§]({file}#L{line})")
        label = f"{entry['kind']} {entry['number']}"
        data.append(dict(id=key, label=label, title=entry["title"], journal=entry["journal_page"],
                         notes=entry["notes_pdf_page"], status=status, references=refs, scope=detail))
        if entry["kind"] in ("Lemma", "Theorem", "Proposition", "Corollary"):
            assert status in ("proved", "part", "open")
        dest = f"output/pdf/BJ2026.pdf#page={entry['notes_pdf_page']}"
        rows.append(f"| [{label}]({dest}) | {entry['journal_page']} | {status} | {', '.join(links) or '—'} | {detail} |")
    results = [e for e in data if e["id"].startswith("r") and not e["id"].startswith("rm")]
    assert len(results) == 31 and len(rows) == 67
    totals = Counter(e["status"] for e in results)
    counts = Counter(e["label"].split()[0] for e in data if e["status"] == "proved")
    definitions = sum(e["status"] == "definition" for e in data)
    assert definitions == 9
    md = f"""# Lean coverage

The table follows the printed numbering in [the notes](output/pdf/BJ2026.pdf). Each row links to the relevant PDF page. The page column refers to the journal. All declaration names are in the §BJ2026§ namespace.

| Entries | Lean coverage |
|---|---:|
| Theorems, propositions, corollaries and lemmas | {totals['proved']} of 31 proved |
| Examples | {counts['Example']} of 18 checked |
| Remarks | {counts['Remark']} of 9 checked |
| Definitions, assumptions and hypotheses | {definitions} of 9 defined |

Each result concerns the statement **under the hypotheses in the notes**. The last column specifies the scope, including restrictions and cases where a proof applies more generally. The [review record](REVIEW.md) lists the points that required clarification. Some proofs take a different route. In Example 14 the two-dimensional Bessel calculation gives no higher-moment conclusion by this method. No such conclusion is claimed here.

The [equation index](EQUATIONS.md) follows the labeled formulas, including the intermediate steps in the proofs. See [Appendix B](output/pdf/BJ2026.pdf#page=47) for the qualifications and corrections. [Build and verification](README.md) explains how to check the proof dependencies and every source link against the compiled Lean environment.

| Entry | Page | Status | Lean source | Scope |
|---|---:|---|---|---|
""" + "\n".join(rows) + "\n"
    return {"FORMALIZATION.md": md.replace("§", chr(96)),
            "BJ2026-lean.json": json.dumps(dict(doi=journal["article_doi"], results=totals,
                                               entries=data), ensure_ascii=False, indent=2)+"\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, expected in generate().items():
        path = ROOT / name
        if args.write:
            path.write_text(expected)
        if path.read_text() != expected:
            raise SystemExit(f"{name} is stale. Run python3 check_coverage.py --write")
    print("Checked all 67 entries against the journal concordance and local source locations.")
