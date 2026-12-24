"""Build the concordance for the labeled displays in BJ2026.tex."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_coverage import ROOT, declarations


records = """
introcolor|definition|complex_colored_exists spectralLaw angularLaw angularLaw_mp angularLaw_integral paper_spectral_integral|Spatial coloring and the exact angular spectral measure.
introm|definition|kernelMoment columnMoment physical_column|Integrated spatial pth power, with separate measure and Fourier representations.
introcrit|proved|LinearSolution.criterion additive_iff_linear|The linear moment criterion at positive energy.
introspde|definition|Equation Step Mild|The formal stochastic equation is interpreted in the mild sense.
D|definition|Dalang dalang_angular SpectralPair.heat_iff SpectralPair.wave_iff|Dalang’s integral in angular variables and the finite time criterion.
introlyap|proved|levyRiesz rieszRho_eq|The two limits for Riesz covariance, with the wave dimension restriction.
operators|definition|Equation.free Step.initial HeatSymbol WaveSymbol|Constant free data and the heat and wave propagators. The initial wave velocity is specified through the free solution.
convs|definition|lag Stochastic drift drift_eq LiftDomain lift|Both convolutions use positive lags. The stochastic term is defined directly by integrating the spatial integral against white noise. The weighted formula requires the hypotheses of Theorem 3.2.
mild|definition|MildOn MildOn.initial MildOn.extension Mild.onNonneg Mild Step|Equality almost surely at each fixed point of the closed half-line. Extending the field by the free value leaves both integrals unchanged.
class|definition|UniformMoment MildOn.unique MildOn.continuous freeExtension_uniform|Uniqueness up to modification in the indicated class. The bound does not involve negative times.
lyap|definition|scaledLog growthRate lyapunov WeaklyIntermittent SpatialLawOn.moment SpatialLawOn.lyapunov freeExtension_lyapunov|The extended logarithm includes zero moments. Spatial stationarity makes the upper limit independent of position.
mr|definition|markMoment variance_eq markMoment_eq_zero_iff variance_zero_iff variance_positive_iff BasisIncrement.zero_variance process_zero_variance|Absolute moments of the marks, variance and simultaneous vanishing of the càdlàg integral when the variance is zero.
white|proved|BasisIncrement.decompose BasisIncrement.mean BasisIncrement.cov increment_independence BasisIncrement.countably_additive BasisIncrement.additive_ae BasisIncrement.moment_positive_volume|Centered increments, disjoint sets and the large jump condition.
cf|proved|BasisIncrement.charFun BasisIncrement.infinitely_divisible|Characteristic function and infinite divisibility.
gamma|proved|gammaMarkMoment gamma_centered_law gammaValue_law|Gamma density, moments and centering, including null sets.
vg|proved|varianceGammaFactor varianceGamma_charFun varianceGamma_time_change gamma_clock_joint_ne|Factorization and equality in law for one set. The common Brownian clock construction has different joint laws.
vgvar|proved|varianceGammaLaw varianceGammaRate varianceGammaSecond|Drift and variance rates, including the squared drift contribution.
ito|proved|elementary_white white_integral white_test_levy|Past coefficients, compensated integral and càdlàg versions.
isom|proved|white_integral det_isometry ComplexWhiteTest.pair|Second moment identity and the complex covariance.
ros|proved|rosConstant poissonRosenthalAt|Two terms with the moments of the marks factored out. The proof uses the compensated integral directly.
cfphi|proved|WhiteTest.charFun compensatedTerm_difference|Characteristic function of a real space-time integral.
submult|proved|largeJumpWhite|The truncation is on the product with the mark.
criterion|proved|detMomentIff detMomentCases detMomentNonzero|The deterministic moment criterion, with the two degenerate cases separated.
ft|proved|paperFT paperInverse paperFT_unitary paperFT_inversion|Angular frequencies, the unitary change of variable and inversion.
pairing|proved|SpectralPair.angular_pairing A1.covariance_pairing|The pairings of κ and f with a Schwartz function in angular frequencies.
inverse|proved|SpectralPair.convolution_pointwise SpectralPair.paper_inverse schwartzConvolution|Pointwise inversion and the L² identity.
cov|proved|colored_spectral_pair colored_physical_pair covariance_integrable|Two-time covariance for complex Schwartz tests.
autocorr|proved|auto auto_sub A1.autocorrelation tensor_autocorrelation tensor_auto|The extended representative agrees with the covariance almost everywhere. For a product it also specifies the value on each coordinate hyperplane.
energy|proved|A1.covSpectrum SpatialA2.rootSpectrum PositiveSpectrum.positive_energy PositiveSpectrum.complex_energy|The positive identity includes infinite values. The mixed form requires finite energies of both moduli.
covset|proved|IsColored.covariance IsColored.covariation IsColored.countably_additive|Covariance, bracket and mean-square additivity for bounded Borel sets.
space|proved|spacetimeTest spaceFT_mem weightedFreq_power|Spatial Plancherel and finite time-integrated spectral energy on a compact test.
test|proved|colored_space_time frequencyIntegral_exists colored_test_isometry spatial_test_completion deterministic_test_completion RealDeterministic.unique RealDeterministic.isometry deterministic_operator fixed_time_operator SpatialColored.atTime IsColored.rectangle|The inverse acts in space. Both completions are Hermitian. The norm of evaluation at fixed time is bounded by √t in the variance-weighted norm.
heatkernel|definition|heat heat_fourier heat_auto|Heat density and autocorrelation.
riesz|definition|rieszScale riesz riesz_mixture riesz_spectral|Riesz normalization and the distributional transform.
bessel|definition|besselE bessel bessel_fourier bessel_origin|The extended mixture retains the possibly infinite value at zero.
pzero|proved|physicalPair Plus.inner_physical physical_isometry IsColored.elementary|The signed spatial quadratic form and its relation to elementary integrals.
transfer|proved|coloredDensity integralTransfer|Predictable white representative and equality at each time.
energyH|proved|Plus.physical_energy physical_isometry plusEnergy_eq|The quadratic form gives the squared seminorm ‖H‖₀², bounded by ‖H‖₊².
dist|proved|spectralMap_range spectralMap_energy PredictableDistribution.mem completion_distribution|The Hermitian spectral completion and distributional representatives.
z2|definition|StationaryOn StationaryOn.upper UniformMoment Plus.mul_deterministic MarkCell.product_counterexample|The uniform second moment assumption and the restriction on multiplying random fields.
weighted|proved|CellDomain.density CellDomain.weighted_transfer IsWeighted.elementary_completion weighted_physical_isometry|Weighted completion, action on bounded past coefficients, and the isometry.
weightediso|proved|HypothesisA.productSpectrum CellDomain.weighted_test_isometry weighted_spectral_energy|Jointly measurable spatial tests, the energy identity and the finite stochastic norm when the product is in the integrand space.
senergy|definition|PositiveFamily PositiveFamily.kernel RepresentsOn.energy RapidDistribution.measure RapidConvolver.measure rapid_distribution_kernel positive_green_kernel GreenSymbol.measureFT_eq spectralPower spectral_total|Finite energy on the time interval and the associated positive measure kernel with the prescribed Fourier transform.
measure|proved|distribution_process StationaryOn.spectrum measure_process moment_estimates_at|The exact second moment and its bound hold at every terminal time for a single càdlàg process.
measureenergy|proved|kPower_spectral spectralPower_auto spectralPower_auto_finite|Spectral and physical energies agree for singular spatial measures.
twisted|proved|twistedPower_conv twisted_physical twistedPower_le|The spatial integrand can be signed. The proof uses the actual convolution measure.
rep|proved|lift lift_predictable measureDensity measure_process RepresentsOn.lift_eq distribution_process|The predictable integrand is identified in white L², including when the spatial measure is singular.
liftG|proved|lag_in lift_reflect Stochastic lift_congr Stochastic.congr|Both spatial factors are inside the integral. Pointwise modifications are allowed.
zp|definition|spatialSup HypothesisA.spatialSup Stationary.iSup_pnorm spatialSup_inside kPower kPower_column|The supremum has a measurable version. At almost every time the integral of the absolute profile is the required power of the spatial norm.
finite|proved|distribution_moments jensen_energy momentOnInterval moment_estimates_at|Finite-interval estimate including the zero-energy case at p = 2.
main|proved|distribution_moments momentIntegral moment_estimates_at moment_finite_at distribution_criterion deterministic_criterion_at|The time-independent constant, both moment terms and the deterministic criterion.
linear|definition|LinearSymbol distribution_linear_symbol LinearSymbol.mem SpectralPair.linear_iff|Finite spectral energy on every bounded time interval and Hermitian symmetry from reality.
linearL|proved|GreenSymbol.fourier_convolution GreenSymbol.color_representative FourierColumn.transposed lagSymbol WeakTransform.sub_left FourierColumn.lag_transform FourierColumn.lag_hermitian linear_distribution_solution linear_iff_deterministic additive_iff_linear physical_column|The multiplier product represents the transposed convolution. The reflected symbol uses frequency −u and the negative translation character.
J|proved|columnJ columnJ_norm columnJ_power columnMoment columnJ_detProfile FourierColumn.plancherel LinearSolution.isometry|The time integrand is the p/2 power of the squared norm.
addbound|proved|LinearSolution.bound LinearSolution.sufficient|The two terms in the additive estimate.
K|definition|powerKernel A3 powerKernel_two powerKernel_meas A1.power_two A3.unique A3.two|The extended kernel and its a.e. tempered representative determine a unique spectral measure.
Kcomp|proved|green_convolution_bound SpatialA2.continuity GreenSymbol.convolution_positive GreenSymbol.convolution_two GreenSymbol.convolution_lp linear_two powerKernel_bound convolutionEstimate columnJ_spectral signed_heat_counterexample|The transposed convolution is represented by a real Lᵖ function. Plancherel allows signs at p = 2. The higher order comparison uses positivity. The continuity step applies to products.
hls|proved|riesz_convolution_lp hardyLittlewoodSobolev convolutionRiesz columnJ_riesz riesz_convolution_transpose GreenSymbol.transposed_eq|The ordinary convolution exists absolutely almost everywhere. Its distribution agrees with transposition when the input acts by convolution on Schwartz tests.
besselcomp|proved|bessel_convolution_lp bessel_mass young_L1 kPower_bessel columnJ_bessel bessel_convolution_transpose GreenSymbol.transposed_eq|The Bessel factor has mass one. The proof includes p = 1 and the identification with transposition whenever this is defined.
alpha|proved|heat_dalang riesz_dalang_iff bessel_dalang_iff|The three parameter ranges for Dalang’s condition.
hh|proved|heat_spectral_J heat_heat_J heat_heat_row MomentRow.uniform heat_variance_unbounded|The bound is uniform on finite intervals. The constant can depend on the interval.
hrJ|proved|riesz_range DensityEstimate.riesz_J heat_power heat_riesz_J|Heat density and fractional integration give the squared norm before time integration.
hr|proved|SpatialBound.integral heat_riesz_range heat_riesz_time_iff heat_riesz_endpoint heat_riesz_power heat_riesz_row MomentRow.additive|The strict upper endpoint is equivalent to integrability at zero of the majorant.
hbJ|proved|kPower_bessel heat_power heat_density heat_bessel_J|Young’s inequality and the heat scaling in every dimension.
hb|proved|heat_bessel_time_iff heat_bessel_dimensions heat_bessel_endpoint heat_bessel_power heat_bessel_row MomentRow.additive|Both powers in dimension one with p below three.
waveFT|proved|WaveSymbol waveDistribution_fourier sincSeries_sq radial_sinc_smooth waveH_multiplier waveDistribution_symbol waveDistribution_real SpectralPair.wave_iff|The sine propagator is a Schwartz multiplier with its continuous value at frequency zero.
wavekern|proved|wave_one_measure wave_two_measure wave_three_measure wave_one_test wave_two_test wave_three_surface wave_three_test wave_positive_family waveG1_apply waveG2_apply waveG3_apply waveG1_symbol waveG2_symbol waveG3_symbol|The interval, disc and sphere formulas represent the wave distribution on every Schwartz test.
wavehigh|proved|wave_high_odd wave_high_even wave_positive_on_tests_iff|Normalized averages and radial derivatives. At positive time the distribution is not a positive measure in dimension four or higher.
wh|proved|wave_heat_example wave_heat_comparison wave_heat_positive_bounds wave_heat_column wave_positive_on_tests_iff waveH_bound heatPowerSpectrum_finite SpatialBound.integral LinearSolution.bound|In dimensions one to three, Theorem 4.1(a) gives the first bound. Time integration gives the power p + 1 and the second moment gives 3p/2.
wr1|proved|waveG1_density wave1_riesz_J wave1_riesz_power wave1_riesz_row MomentRow.additive|Both time powers in dimension one.
wr2J|proved|greenTwo_power_iff planar_riesz_source_iff waveG2_density wave2_riesz_J wave2_riesz_power PowerEstimate.integral|The strict source range in dimension two and the time integral of the spatial power.
wr2|proved|wave2_riesz_row MomentRow.additive|The planar Riesz estimate with its strict endpoint.
wb|proved|wave1_bessel_J wave1_bessel_power wave1_bessel_row MomentRow.additive|The Bessel estimate for the one-dimensional wave equation.
mass|definition|HypothesisB HypothesisB.data driftMass|The local mass bound implies finite integrated mass on every finite interval.
domG|proved|HypothesisB positive_rapid_iff heat_hypothesis heat_distribution_measure wave_increment waveMajorant_energy wave3_hypothesis|The Fourier increment majorant in Hypothesis B for the heat and wave examples.
picard|proved|Picard picard_exists Step|A single sequence works on every finite interval.
station|proved|Picard.equivariant Mild.equivariant Equivariant.joint jointStationary|Translation of the iterates and the solution, jointly with the noise.
shift|proved|integral_pair shift_stochastic shift_drift|Translation acts on measurable functions of the noise, including the predictable integral.
translationZ|proved|Equivariant.increment Equivariant.comp Picard.equivariant|Equality of increment norms at two times after a common spatial shift.
first|proved|Picard.first drift_constant|The exact first increment for arbitrary real initial data and both coefficients.
rec2|proved|Picard.recurrence_two|The second moment recursion uses the kernel J₂ + 1.
summable|proved|volterra_geometric volterra_summable Picard.summable|Geometric control of the weighted differences, then summability of the unweighted roots.
up|proved|MildOn.moment solutionMoment Picard.local_bound Picard.pass_bound|The uniform pth moment of the same solution on each finite interval.
udiff|proved|Stochastic.interval_lip noiseConstant|The finite-interval stochastic estimate retains the maximum and the Lipschitz factor.
vdiff|proved|drift_interval_lip drift_interval_mass|Both inequalities for the drift with the integrated mass and the uniform mass bound.
Hrec|proved|recurrenceConstant Step.recurrence Picard.recurrence recurrenceKernel_finite|The exact spatial supremum obeys the convolution recursion with the stated constant.
norm|proved|weightedNorm predictableSpace_closed predictableSpace_complete weightedSpace_iff weightedSpace_onto IsVersion.eq_iff IsVersion.distance|Isometry onto a complete space of predictable families modulo modification.
A|definition|youngCost youngCost_components LinearData.column_power columnCost LinearData.cost|The two Laplace terms are identified in terms of J₂ and Jₚ, with the corresponding powers inside or outside the integral.
young|proved|distribution_young GreenFamily.transposed stochastic_weighted_exists young_column stochasticYoung stochasticYoung_finite Additive.weighted|Existence and the weighted inequality for a positive distribution family and finite input norm.
admissible|definition|lipValue lipValue_least admissibleSet admissibleRates column_admissible Equation.optimal_rates contraction_iff rates_eventually|The strict contraction condition in spatial norm notation uses the least Lipschitz constant.
upper|proved|HypothesisB.upper MildOn.upper MildOn.weighted Picard.weighted_first Step.weighted_lip Picard.weighted_series Picard.weighted_limit Mild.weighted growth_inf upperExponent upperExponent_optimal|The differences have summable norms at each admissible rate. Dividing the exponent by p and taking the infimum includes the zero solution.
gammaint|proved|gamma_laplace PowerEstimate.laplace_bound|Rescaling of the Gamma integral with an integrable power at zero.
rates|proved|MomentRow.column_rates MomentRow.admissible MomentRow.table power_rates MomentRow.rates RateEstimate.admissible|Both inverse powers with a common constant independent of the Laplace parameter. All sufficiently large rates are admissible.
lapG|proved|angularResolvent HeatSymbol.angular_laplace WaveSymbol.angular_laplace Dalang.angular_finite resolvent HeatSymbol.laplace WaveSymbol.laplace Dalang.cost|Both Laplace transforms, including frequency zero and finiteness under Dalang’s condition.
box|definition|PositiveBox PositiveBox.region angularUpsilon angularUpsilon_eq angularBoxIntegral angularBoxIntegral_eq upsilon boxIntegral|The exact change of variable for the box and the two weighted spectral integrals.
sigmalower|definition|Dominates Dominates.absolute|The coefficient dominates a strictly positive multiple of absolute value.
lowcond|proved|Dynamics.boxCondition FundamentalModel.lowerCondition FundamentalModel.lower LowerCondition LowerCondition.rate HeatSymbol.threshold WaveSymbol.threshold|Either box condition gives a positive Laplace parameter with ratio greater than one.
Top|proved|physicalResolvent timeTransform_propagate Mild.absolute_lower|The physical operator on nonnegative functions and its lower inequality.
Hiter|proved|Mild.absolute_iterate laplace_pairSum|Finite lower iteration of the absolute two-point function at arbitrary separation.
Tspectral|proved|physicalResolvent_fourier phaseWeight_finite Represented.next represented_iterate|The Fourier identity and the finite measure at each iteration.
Q|proved|angularQ angularQ_eq angularLaw_pi prefixFreq_angular Qterm_physical Qterm_product prefixFreq|The value at zero equals the product integral over cumulative frequencies.
Qbox|proved|AngularDecreasing.density CoordinateDecreasing.translate PositiveBox.shift Qterm_box angularQ_box|The shifted frequencies stay in the required coordinate ranges.
geometric|proved|Mild.box_series HeatSymbol.box WaveSymbol.box laplace_infinite lowerExponent|The geometric lower bound for every positive parameter and divergence under the box condition.
am|definition|Mild Mild.noDrift Mild.innovation free_solution Mild.zero_coupling|The Anderson equation with linear noise coefficient and zero drift. Zero coupling gives the free solution.
multi|proved|multiple_disjoint_ae multiple_constant multiple_ordered multiple_sym multiple_isometry multiple_orthogonal|Disjoint indicator tensors, constants, symmetrization and orthogonality. The symmetric isometry includes n factorial.
chaos|proved|poisson_chaos scalarKernels_zero_ae poisson_parseval kernels_expand|Expansion and Parseval on the completed noise-generated space. The zero-order coefficient equals the expectation.
diff|proved|mallDerivative MalliavinDomain.hasSum MalliavinDomain.hasSum_section tensorSection_ae MalliavinDomain.norm derivative_domain_iff derivative_finite chaosPartial_derivative derivative_dense derivative_closed MalliavinDomain.core Picard.derivative_truncation|The derivative series, its domain and closedness. The formula holds in product L² and in scalar L² at almost every mark. For a finite Picard sum it terminates after the preceding order.
sym|proved|lastAverage sym_last|All n+1 positions of the distinguished variable occur in the average.
domain|proved|poisson_field_expansion fieldKernels_zero_ae poisson_marked_section markedMultiple_section derivative_pair skorohod_iff_partial divergenceDomainPoisson Skorohod.series|Expansion with one distinguished mark, duality on finite sums, the adjoint domain and the convergent series with symmetrized coefficients.
divito|proved|BasisPaths.filtration_iff divergenceIto_ofWhite divergenceIto|Identification for predictable integrands under the completed natural filtration.
ordered|proved|orderedIntegral orderedIntegral_mem orderedIntegral_toLp FundamentalModel.expansion orderedFn FundamentalModel.real_density orderedFn_integral orderedProduct_integrable orderedFn_support|The spatial product integral gives an L² kernel. It agrees almost everywhere with the recursive kernel and retains the sign of every jump.
uexp|proved|FundamentalModel.expansion MildOn.chaos Picard.chaos_coefficient Picard.chaos_truncation Picard.chaos_increment anderson_coefficients andersonChaos orderedFn_one|The Picard iterates equal the finite truncations. After subtracting the free value the L² series starts at order one.
Vchaos|proved|nextField nextField_eq jump_lag_bound marked_coefficient marked_coefficient_zero Step.innovation Picard.divergence_step Mild.innovation|The Picard step equals the free value plus the coefficient times the divergence. The integrand contains one jump size.
jn|proved|angularJ angularJ_eq angularLaw_pi timeSimplex nextTime prefixFreq freqChain_simplex Jterm_simplex freqChain_finite Jterm_one_spectral Jterm_one|The normalized product spectral integral over ordered times has the indicated cumulative frequencies. The first order gives the integrated spatial square.
second|proved|FundamentalModel.angular_second FundamentalModel.second MildOn.second anderson_second Jterm_zero momentSeries_split anderson_first_energy momentSeries_initial momentSeries_zero_coupling|The second moment, the order-zero and first-order contributions, initial time and vanishing coefficient.
factorial|proved|anderson_ordered ordered_factorial anderson_factorial|Disjoint ordered supports cancel the factorial. Each coefficient has the indicated energy with its variance and amplitude factors.
lapseries|proved|FundamentalModel.angular_laplace FundamentalModel.laplace_second anderson_second laplace_Jterm laplace_series Qterm_product|The transform of the actual second moment has the stated product integrals and a single factor 1/β.
amcond|proved|Dynamics.boxCondition FundamentalModel.andersonPositive LowerCondition anderson_positive andersonWeak|The lower condition uses the square of the linear coefficient.
gauss|proved|GaussianWhite.coloredEval_gaussian GaussianWhite.coloredEval_pair GaussianWhite.coloredEval_scale GaussianWhite.scaled_pair spectralLaw_amplitude|The covariance of W on real tests and the factor θ² in the covariance of θW.
gaussam|proved|GaussianOn GaussianOn.initial GaussianOn.extension GaussianSolution gaussianOn_exists_unique gaussian_exists_unique GaussianSolution.unit_data gaussian_absorb_coefficient|Gaussian mild formulation on the half-line, existence, uniqueness, initial value scaling and equivalent noise amplitude.
compare|proved|Picard.gaussian_pair MildOn.gaussian_comparison GaussianOn.comparison second_moment_comparison GaussianSolution.second anderson_second|The second moments agree when θ² = m₂λ². The corresponding iterates have the same two-point moments. The solutions can live on different probability spaces.
E|proved|realH1_iff variationalEnergy_physical variationalEnergy_eq|The real unit Sobolev sphere and the one-particle variational formula.
E2|proved|PairH1 twoParticleEnergy twoParticleEnergy_eq|The two-particle variational formula uses weak derivatives in both variables.
hom|proved|SpatialHomogeneity SpectralPair.degree_lt_dim A1.degree_lt|The upper thresholds for nonzero homogeneous covariance.
GaussH|proved|GaussianOn.exponent GaussianSolution.initial_log initial_log_vanishes gaussianExponent Dynamics.gaussianRate Dynamics.rateStatement heat_variational|The Gaussian heat limit and the vanishing contribution of the nonzero initial factor.
GaussW|proved|GaussianOn.exponent gaussianExponent Dynamics.gaussianRate Dynamics.rateStatement wave_variational|The Gaussian wave upper limit.
scaling|proved|variationalEnergy_scale twoParticleEnergy_scale|Both scaling laws for the one- and two-particle problems.
kappascale|proved|A1.homogeneous SpectralPair.homogeneous|The homogeneity of the coloring kernel passes to the covariance and the spectrum.
LevyH|proved|MildOn.levy_exponent levyExponent Dynamics.variationalRate Dynamics.rateStatement|The heat limit with covariance multiplier m₂λ².
LevyW|proved|MildOn.levy_exponent levyExponent Dynamics.variationalRate Dynamics.rateStatement|The wave upper limit with the same covariance multiplier.
rho|proved|rieszRho rieszRho_eq rieszFormKernel_eq|The supremum is taken over real unit vectors with the angular-frequency normalization.
Griesz|proved|GaussianOn.riesz_limit gaussianRiesz rieszRho_eq|The two Gaussian limits in the Riesz case.
Lriesz|proved|MildOn.riesz_limit levyRiesz rieszRho_eq|The two Lévy limits in the Riesz case.
A1|proved|WeakTransform.inverse WeakTransform.pair angular_pair fourierL2OfDistrib|Inversion by duality and the extended Plancherel identity.
A2|proved|predictableProd|The predictable sigma field with a spatial variable.
""".strip()

SECTIONS = {
    "intro": "Introduction",
    "1": "The equation and the initial data",
    "2": "Lévy white noise and Lévy colored noise",
    "3": "Integration with respect to the colored noise",
    "4": "The linear equation",
    "5": "The nonlinear equation",
    "6": "Weak intermittency",
    "7": "The parabolic and hyperbolic Anderson models",
    "A": "Two auxiliary lemmas",
}


def displays(source):
    """Follow the explicit pagination of the note and its section counters."""
    section, number, page = 0, 0, 2
    appendix = False
    for line, text in enumerate(source.splitlines(), 1):
        text = re.split(r"(?<!\\)%", text)[0]
        if text.startswith(r"\section*{Contents}"):
            page = 3
        elif text.startswith(r"\appendix"):
            section, appendix = 0, True
        elif re.match(r"^\\(?:chapterpage|subpage|contpage)\{", text):
            page += 1
            if text.startswith(r"\chapterpage"):
                section, number = section + 1, 0
        for key in re.findall(r"\\label\{e:([A-Za-z0-9]+)\}", text):
            number += 1
            group = chr(64 + section) if appendix else str(section) if section else "intro"
            tag = chr(64 + number) if group == "intro" else f"{group}.{number}"
            dest = f"equation.{group}.{number}"
            yield dict(id=key, label=f"({tag})", section=group, tex_line=line,
                       printed_page=page, pdf_page=page + 1, destination=dest)


def verify_aux(path, entries):
    actual = re.findall(r"\\newlabel\{e:([^}]+)\}\{\{([^}]+)\}\{(\d+)\}.*?\{(equation\.[^}]+)\}",
                        path.read_text())
    expected = [(e["id"], e["label"][1:-1], str(e["printed_page"]), e["destination"])
                for e in entries]
    assert len(actual) == len(expected), (len(actual), len(expected))
    for row, check in zip(actual, expected):
        assert row == check, (row, check)
    print(f"Checked {len(actual)} labels, numbers, printed pages and destinations against {path}.")


def verify_pdf(path, entries):
    from pypdf import PdfReader
    pdf = PdfReader(path)
    links = pdf.named_destinations
    assert len(pdf.pages) == json.loads((ROOT / "BJ2026-map.json").read_text())["pdf_pages"]
    for e in entries:
        dest = e["destination"]
        assert dest in links, dest
        page = pdf.get_destination_page_number(links[dest]) + 1
        assert page == e["pdf_page"], (dest, page, e["pdf_page"])
    print(f"Checked all {len(entries)} destinations against the compiled PDF.")


def generate(aux=None, pdf=False):
    source = (ROOT / "BJ2026.tex").read_text()
    entries = list(displays(source))
    assert len(entries) == len(set(e["id"] for e in entries)) == 135
    assert len(entries) == len(re.findall(r"\\label\{e:", source))
    if aux is not None:
        verify_aux(aux, entries)
    if pdf:
        verify_pdf(ROOT / "output/pdf/BJ2026.pdf", entries)

    locs = declarations()
    rows = []
    group = None
    assert len(records.splitlines()) == len(entries)
    for row, entry in zip(records.splitlines(), entries):
        key, status, names, detail = row.split("|")
        assert entry["id"] == key, (entry, key)
        assert status in {"proved", "definition"} and names and detail
        references, links = [], []
        for name in names.split():
            assert len(locs[name]) == 1, (key, name, locs[name])
            file, line = locs[name][0]
            references.append(dict(name="BJ2026." + name, file=file, line=line))
            links.append(f"[§{name}§]({file}#L{line})")
        entry.update(status=status, scope=detail, references=references)
        if group != entry["section"]:
            group = entry["section"]
            heading = SECTIONS[group] if group == "intro" else group + ". " + SECTIONS[group]
            rows.extend(["", f"## {heading}", "", "| Display | Source | Status | Lean source | Scope |",
                         "|---|---|---|---|---|"])
        dest = f"output/pdf/BJ2026.pdf#page={entry['pdf_page']}"
        tex = f"[§e:{key}§](BJ2026.tex#L{entry['tex_line']})"
        rows.append(f"| [{entry['label']}]({dest}) | {tex} | {status} | {', '.join(links)} | {detail} |")

    totals = Counter(e["status"] for e in entries)
    intro = f"""# Equation index

All {len(entries)} labeled displays in the [manuscript](output/pdf/BJ2026.pdf) appear in source order. The display number links to its PDF page. The label links to its LaTeX source line. The Lean names link to their declarations in the §BJ2026§ namespace.

The index distinguishes {totals['definition']} definitions or hypotheses from {totals['proved']} identities, estimates and consequences. A display can use several declarations. The scope column explains how they fit together. A checked link verifies the declaration and its location. The mathematical correspondence also depends on the stated hypotheses and the [conventions](README.md#conventions).

See the [journal index](FORMALIZATION.md) for the numbered entries and [Appendix B](output/pdf/BJ2026.pdf#page=47) for the corrections.
"""
    data = dict(source="BJ2026.tex", source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                pdf="output/pdf/BJ2026.pdf", totals=totals, entries=entries)
    return {"EQUATIONS.md": (intro + "\n".join(rows) + "\n").replace("§", chr(96)),
            "BJ2026-equations.json": json.dumps(data, ensure_ascii=False, indent=2) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--aux", type=Path, help="Check the numbers and labels against a LaTeX .aux file")
    parser.add_argument("--pdf", action="store_true", help="Check PDF destinations with pypdf")
    args = parser.parse_args()
    for name, expected in generate(args.aux, args.pdf).items():
        path = ROOT / name
        if args.write:
            path.write_text(expected)
        if path.read_text() != expected:
            raise SystemExit(f"{name} is stale. Run python3 check_equations.py --write")
    print("Checked all 135 labeled displays against the manuscript and Lean source locations.")
