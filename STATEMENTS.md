# Statements checked by Lean

These 58 types accompany the 31 numbered results in the [manuscript](output/pdf/BJ2026.pdf). Each block gives the output of `#check` in the compiled project. The heading links to the text in the notes. Appendix C gives the source file and line of each declaration. Each declaration links to its proof.

Read the variables and hypotheses before the conclusion. An assumption such as `ξ.White` describes the given noise. [`SpatialA2`](BJ2026/SpatialCases.lean) admits ordinary kernels and the factorwise hypothesis in Example 7. `MildOn` refers to a solution at nonnegative times. `=ᵐ[P]` denotes equality almost everywhere for the measure `P`. For a statement with several components, the [coverage table](FORMALIZATION.md) lists the additional declarations. The [equation index](EQUATIONS.md) covers the intermediate formulas.

- [Proposition 2.1. Rosenthal's inequality](#r21)
- [Theorem 2.2. Large jumps of the integral](#r22)
- [Corollary 2.3. The moment criterion](#r23)
- [Lemma 2.4. Convolution with a test function](#r24)
- [Lemma 2.5. Indicators](#r25)
- [Lemma 2.6. Space-time test functions](#r26)
- [Lemma 3.1. Reduction to white noise](#r31)
- [Theorem 3.2. Isometry and representation](#r32)
- [Theorem 3.3. The estimate on a finite interval](#r33)
- [Theorem 3.4. A constant independent of time](#r34)
- [Theorem 4.1. Three convolution estimates](#r41)
- [Theorem 5.1. Existence and uniqueness](#r51)
- [Lemma 5.2. Spatial homogeneity of the noise](#r52)
- [Lemma 5.3. Stationarity of the solution](#r53)
- [Theorem 5.4. Uniform moments on finite intervals](#r54)
- [Proposition 5.5. Stochastic Young inequality](#r55)
- [Theorem 5.6. Exponential growth](#r56)
- [Theorem 6.1. Positivity of the upper exponent](#r61)
- [Corollary 6.2. Weak intermittency](#r62)
- [Lemma 7.1. Domain of the divergence](#r71)
- [Lemma 7.2. Predictable integrands](#r72)
- [Theorem 7.3. The symmetric kernels](#r73)
- [Corollary 7.4. A series of nonnegative terms](#r74)
- [Corollary 7.5. Positivity of the upper exponent](#r75)
- [Corollary 7.6. Weak intermittency](#r76)
- [Theorem 7.7. Homogeneous Gaussian covariance](#r77)
- [Corollary 7.8. Homogeneous kernel for the Lévy noise](#r78)
- [Theorem 7.9. The Gaussian equation with Riesz covariance](#r79)
- [Corollary 7.10. The Anderson models with Riesz color](#r710)
- [Lemma A.1. Plancherel's theorem for distributions](#ra1)
- [Lemma A.2. Predictability with a spatial variable](#ra2)

<a id="r21"></a>

## [Proposition 2.1. Rosenthal's inequality](output/pdf/BJ2026.pdf#page=8)

Journal p. 1922 · [Appendix C, p. 47](output/pdf/BJ2026.pdf#page=48) · [Manuscript source](BJ2026.tex#L829)

The elementary formula, compensated representation, isometry and fixed-time bound. The proof chooses a finite coefficient depending only on p for the Poisson estimate. The general maximal martingale inequality quoted in the notes is a separate route.

[`poissonRosenthalAt`](BJ2026/Rosenthal.lean#L98)

```lean
BJ2026.poissonRosenthalAt.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {H : LevyIntegration.Field d Ω} {p : ℝ} (hw : ξ.White) (hp : 2 ≤ p) (hH : ξ.Predictable H)
  (h₂ : LocallySquareIntegrable H P) {X : ℝ≥0 → Ω → ℝ} (hi : ξ.IsIntegralProcess H X) (t : ℝ≥0) :
  BJ2026.moment P p (X t) ≤ rosConstant ξ.ν p * whiteCost P (upTo t H) p
```

<a id="r22"></a>

## [Theorem 2.2. Large jumps of the integral](output/pdf/BJ2026.pdf#page=9)

Journal p. 1922 · [Appendix C, p. 47](output/pdf/BJ2026.pdf#page=48) · [Manuscript source](BJ2026.tex#L876)

Large jumps in the deterministic integral.

[`largeJumpWhite`](BJ2026/Criterion.lean#L39)

```lean
BJ2026.largeJumpWhite.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P} {I : Ω → ℝ}
  {φ : LevyIntegration.ST d → ℝ} (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
  (hi : ξ.IsIntegral (deterministic φ) I) {g : ℝ → ℝ≥0∞} {a : ℝ≥0∞} (hg : Measurable g) (hgf : ∀ (x : ℝ), g x ≠ ∞)
  (ha : a ≠ ∞) (hmul : ∀ (x y : ℝ), g (x + y) ≤ a * g x * g y) (hint : ∫⁻ (ω : Ω), g (I ω) ∂P ≠ ∞) :
  ∫⁻ (z : LevyIntegration.ST d × ℝ) in large (marked φ), g (marked φ z) ∂ξ.intensity ≠ ∞
```

<a id="r23"></a>

## [Corollary 2.3. The moment criterion](output/pdf/BJ2026.pdf#page=9)

Journal p. 1924 · [Appendix C, p. 47](output/pdf/BJ2026.pdf#page=48) · [Manuscript source](BJ2026.tex#L906)

Both zero cases, including the counterexample with second moment one and infinite third moment.

[`detMomentIff`](BJ2026/Criterion.lean#L53)

```lean
BJ2026.detMomentIff.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P} {I : Ω → ℝ}
  {φ : LevyIntegration.ST d → ℝ} {p : ℝ} (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
  (hi : ξ.IsIntegral (deterministic φ) I) (hp : 2 ≤ p) :
  BJ2026.moment P p I ≠ ∞ ↔ BJ2026.moment ξ.intensity p (marked φ) ≠ ∞
```

[`detMomentCases`](BJ2026/Criterion.lean#L72)

```lean
BJ2026.detMomentCases.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P} {I : Ω → ℝ}
  {φ : LevyIntegration.ST d → ℝ} {p : ℝ} (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
  (hi : ξ.IsIntegral (deterministic φ) I) (hp : 2 ≤ p) :
  MemLp I (ENNReal.ofReal p) P ↔ φ =ᵐ[base d] 0 ∨ ξ.ν = 0 ∨ markMoment ξ.ν p ≠ ∞ ∧ MemLp φ (ENNReal.ofReal p) (base d)
```

[`detMomentNonzero`](BJ2026/Criterion.lean#L82)

```lean
BJ2026.detMomentNonzero.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P} {I : Ω → ℝ}
  {φ : LevyIntegration.ST d → ℝ} {p : ℝ} (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
  (hi : ξ.IsIntegral (deterministic φ) I) (hp : 2 ≤ p) (hφ₀ : ¬φ =ᵐ[base d] 0) (hν : ξ.ν ≠ 0) :
  MemLp I (ENNReal.ofReal p) P ↔ markMoment ξ.ν p ≠ ∞ ∧ MemLp φ (ENNReal.ofReal p) (base d)
```

<a id="r24"></a>

## [Lemma 2.4. Convolution with a test function](output/pdf/BJ2026.pdf#page=10)

Journal p. 1927 · [Appendix C, p. 48](output/pdf/BJ2026.pdf#page=49) · [Manuscript source](BJ2026.tex#L965)

Pointwise inversion in the paper’s Fourier convention, L² convolution and both covariance representations for complex tests.

[`SpectralPair.test`](BJ2026/SchwartzConvolution.lean#L24)

```lean
BJ2026.SpectralPair.test {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} (a : SpectralPair κ h)
  (φ : SchwartzMap (Space d) ℂ) :
  WeakTransform (cConv ℙ (⇑φ) (complexify κ)) fun ξ => (FourierTransform.fourier φ) ξ * h ξ
```

[`schwartzConvolution`](BJ2026/SchwartzConvolution.lean#L43)

```lean
BJ2026.schwartzConvolution {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} (a : SpectralPair κ h)
  (b : tempered fun ξ => ‖h ξ‖ ^ 2) (φ : SchwartzMap (Space d) ℂ) :
  ∃ (hf : MemLp (cConv ℙ (⇑φ) (complexify κ)) 2 ℙ) (hg : MemLp (fun ξ => (FourierTransform.fourier φ) ξ * h ξ) 2 ℙ),
    FourierTransform.fourier (MemLp.toLp (cConv ℙ (⇑φ) (complexify κ)) hf) =
      MemLp.toLp (fun ξ => (FourierTransform.fourier φ) ξ * h ξ) hg
```

<a id="r25"></a>

## [Lemma 2.5. Indicators](output/pdf/BJ2026.pdf#page=12)

Journal p. 1929 · [Appendix C, p. 48](output/pdf/BJ2026.pdf#page=49) · [Manuscript source](BJ2026.tex#L1056)

Indicator tests, covariance, additivity and identification with the indicator of a space-time rectangle.

[`indicatorConvolution`](BJ2026/Indicators.lean#L66)

```lean
BJ2026.indicatorConvolution {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} (a : SpectralPair κ h)
  (b : tempered fun ξ => ‖h ξ‖ ^ 2) (hp : ∀ (y : Space d), 0 ≤ κ y) {D : Set (Space d)} (hm : MeasurableSet D)
  (hd : Bornology.IsBounded D) :
  have F := D.indicator fun x => 1;
  ∃ (hf : MemLp (cConv ℙ F (complexify κ)) 2 ℙ) (hg : MemLp (fun ξ => FourierTransform.fourier F ξ * h ξ) 2 ℙ),
    FourierTransform.fourier (MemLp.toLp (cConv ℙ F (complexify κ)) hf) =
      MemLp.toLp (fun ξ => FourierTransform.fourier F ξ * h ξ) hg
```

<a id="r26"></a>

## [Lemma 2.6. Space-time test functions](output/pdf/BJ2026.pdf#page=12)

Journal p. 1930 · [Appendix C, p. 48](output/pdf/BJ2026.pdf#page=49) · [Manuscript source](BJ2026.tex#L1083)

Smooth tests, jointly measurable inverse transforms and the deterministic completions. The Lean norms display the factor √m₂ explicitly.

[`spacetimeTest`](BJ2026/SpacetimeTest.lean#L82)

```lean
BJ2026.spacetimeTest {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ} {Φ : LevyIntegration.ST d → ℂ} (A : A1 κ h f)
  (hs : ContDiff ℝ (↑⊤) Φ) (hc : HasCompactSupport Φ) :
  MemLp (sectionConv κ Φ) 2 (base d) ∧
    power2 (base d) (sectionConv κ Φ) =
      ∫⁻ (s : ℝ), power2 ℙ fun ξ => FourierTransform.fourier (fun y => Φ (s, y)) ξ * h ξ ∂dt
```

<a id="r31"></a>

## [Lemma 3.1. Reduction to white noise](output/pdf/BJ2026.pdf#page=14)

Journal p. 1933 · [Appendix C, p. 49](output/pdf/BJ2026.pdf#page=50) · [Manuscript source](BJ2026.tex#L1209)

Density, signed physical seminorms and transfer for both completions. The weighted measure acts on elementary fields with bounded random coefficients and has countable additivity in mean square and the physical predictable bracket.

[`coloredDensity`](BJ2026/ColoredClosure.lean#L105)

```lean
BJ2026.coloredDensity.{u_1} {d : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {H : LevyIntegration.Field d Ω} {κ : Space d → ℝ} (hf : SpatialFinite κ) (hh : ξ.Predictable H)
  (a : Plus P (spaceVolume d) κ H) : a.vec ∈ (ordinary_cells ξ a.kernel hf).completion
```

[`integralTransfer`](BJ2026/Transfer.lean#L59)

```lean
BJ2026.integralTransfer.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {H : LevyIntegration.Field d Ω} {κ : Space d → ℝ} (hw : ξ.White) (hk : Measurable κ) (hh : ξ.Predictable H)
  (he : plusEnergy P (spaceVolume d) κ H ≠ ∞) :
  fieldEnergy (color κ H) P ≤ plusEnergy P (spaceVolume d) κ H ∧
    ∃ X,
      ξ.ColoredProcess κ H X ∧
        Martingale X ξ.F P ∧
          ∀ (t : ℝ≥0),
            ξ.IsIntegral (upTo t (color κ H)) (X t) ∧
              ∃ (h : ξ.ColorDomain κ (upTo t H)), X t =ᵐ[P] ↑↑((hw.coloredL2 κ) h.toColorSpace)
```

[`CellDomain.integralAt_eq`](BJ2026/WeightedIntegral.lean#L31)

```lean
BJ2026.CellDomain.integralAt_eq.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ : Space d → ℝ} {Z : LevyIntegration.Field d Ω} (b : CellDomain ξ κ Z) (hw : ξ.White) (hz : ξ.Predictable Z)
  (v : ↥b.completion) (t : ℝ≥0) : (b.integralAt hw hz t) v = (hw.coloredL2 κ) ((b.multiply hz) ((b.toTime t) v))
```

<a id="r32"></a>

## [Theorem 3.2. Isometry and representation](output/pdf/BJ2026.pdf#page=17)

Journal p. 1934 · [Appendix C, p. 49](output/pdf/BJ2026.pdf#page=50) · [Manuscript source](BJ2026.tex#L1369)

On (0,T] a weakly measurable positive distribution determines a unique measure kernel. One predictable white integrand and one martingale give the exact second moment and the bound by the spatial supremum at every terminal time up to T.

[`distribution_process`](BJ2026/DistributionProcess.lean#L58)

```lean
BJ2026.distribution_process.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z : LevyIntegration.Field d Ω} {C : ℝ≥0∞} {g : ℝ → Space d → ℝ} {T : ℝ≥0}
  {U : ℝ → TemperedDistribution (Space d) ℂ} {F : ℝ → Space d → ℂ} (hw : ξ.White) (hz : ξ.Predictable Z)
  (z : StationaryOn P Z g T C) (a : PositiveFamily U T) (hF : ∀ r ∈ Ioc 0 ↑T, GreenSymbol (U r) (F r)) (A : A1 κ h f)
  (hp : ∀ (x : Space d), 0 ≤ κ x) (he : ∫⁻ (r : ℝ) in Ioc 0 ↑T, power2 (spectralLaw h) (F r) ≠ ∞) :
  ∃ S,
    ∃ (b : RepresentsOn U S T),
      MemLp (detProfile S κ) 2 (base d) ∧
        ξ.Predictable (lift S κ Z) ∧
          fieldEnergy (lift S κ Z) P ≠ ∞ ∧
            ∃ (hc : CellDomain ξ κ (upTo T Z)) (hd : Plus P S κ (upTo T Z)) (hv : hd.vec ∈ hc.completion),
              ∃ σ X,
                (∀ (r : ℝ), IsFiniteMeasure (σ r)) ∧
                  (∀ r ∈ Ioc 0 ↑T, Spectrum (g r) (σ r)) ∧
                    ξ.IsIntegralProcess (lift S κ Z) X ∧
                      Martingale X ξ.F P ∧
                        (∀ (ω : Ω), IsCadlag fun t => X t ω) ∧
                          ∀ t ≤ T,
                            X t =ᵐ[P] ↑↑((hc.integralAt hw (Predictable.upTo hz T) t) ⟨hd.vec, hv⟩) ∧
                              ∫ (ω : Ω), X t ω ∂P = 0 ∧
                                BJ2026.moment P 2 (X t) =
                                    markMoment ξ.ν 2 * ∫⁻ (r : ℝ) in Ioc 0 ↑t, power2 (spectralLaw h ∗ σ r) (F r) ∧
                                  BJ2026.moment P 2 (X t) ≤
                                    markMoment ξ.ν 2 *
                                      ∫⁻ (r : ℝ) in Ioc 0 ↑t,
                                        (⨆ y, BJ2026.moment P 2 (timeSlice Z r y)) * power2 (spectralLaw h) (F r)
```

<a id="r33"></a>

## [Theorem 3.3. The estimate on a finite interval](output/pdf/BJ2026.pdf#page=19)

Journal p. 1936 · [Appendix C, p. 49](output/pdf/BJ2026.pdf#page=50) · [Manuscript source](BJ2026.tex#L1512)

The finite-interval estimate uses the spatial supremum and the actual convolution norms for the process of Theorem 3.2, including zero time.

[`distribution_moments`](BJ2026/DistributionMoments.lean#L70)

```lean
BJ2026.distribution_moments.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ : Space d → ℝ} {h : Space d → ℂ} {Z : LevyIntegration.Field d Ω} {C : ℝ≥0∞} {t : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
  {S : Kernel ℝ (Space d)} {g : ℝ → Space d → ℝ} {T : ℝ≥0} {U : ℝ → TemperedDistribution (Space d) ℂ}
  {F : ℝ → Space d → ℂ} {p : ℝ} {M : ℝ≥0∞} (hw : ξ.White) (hz : ξ.Predictable Z) (z : StationaryOn P Z g T C)
  (a : PositiveFamily U T) (b : RepresentsOn U S T) (hF : ∀ r ∈ Ioc 0 ↑T, GreenSymbol (U r) (F r))
  (A : SpectralPair κ h) (hn : ∀ (x : Space d), 0 ≤ κ x) (he : ∫⁻ (r : ℝ) in Ioc 0 ↑T, power2 (spectralLaw h) (F r) ≠ ∞)
  (hi : ξ.IsIntegralProcess (lift S κ Z) X) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hM : M ≠ ∞)
  (hu : ∀ r ∈ Ioc 0 ↑T, spatialSup P p Z r ≤ M) (hf : ∫⁻ (r : ℝ) in Ioc 0 ↑T, columnPower (detProfile S κ) p r ≠ ∞)
  (ht : t ≤ T) :
  have k := columnPower (detProfile S κ);
  have m := spatialSup P p Z;
  BJ2026.moment P p (X t) ≠ ∞ ∧
    BJ2026.moment P p (X t) ≤
        rosConstant ξ.ν p * max 1 ((∫⁻ (r : ℝ) in Ioc 0 ↑t, k 2 r) ^ (p / 2 - 1)) *
          ∫⁻ (r : ℝ) in Ioc 0 ↑t, m r ^ p * (k 2 r + k p r) ∧
      BJ2026.moment P p (X t) ≤
        rosConstant ξ.ν p *
          ((∫⁻ (r : ℝ) in Ioc 0 ↑t, m r ^ 2 * k 2 r) ^ (p / 2) + ∫⁻ (r : ℝ) in Ioc 0 ↑t, m r ^ p * k p r)
```

<a id="r34"></a>

## [Theorem 3.4. A constant independent of time](output/pdf/BJ2026.pdf#page=19)

Journal p. 1938 · [Appendix C, p. 49](output/pdf/BJ2026.pdf#page=50) · [Manuscript source](BJ2026.tex#L1522)

The two terms use the exact spatial supremum and the same constant for every time horizon.

The same declaration proves both inequalities. See [`distribution_moments` under Theorem 3.3](#r33).

<a id="r41"></a>

## [Theorem 4.1. Three convolution estimates](output/pdf/BJ2026.pdf#page=21)

Journal p. 1941 · [Appendix C, p. 50](output/pdf/BJ2026.pdf#page=51) · [Manuscript source](BJ2026.tex#L1640)

For p = 2 the comparison is an equality for real signed inputs. For p > 2 it assumes positivity. A real Schwartz counterexample rules out an unconditional signed comparison. In parts (b) and (c) the ordinary convolutions exist absolutely almost everywhere and agree with transposition when the input acts by convolution on Schwartz tests.

[`green_convolution_bound`](BJ2026/GreenBound.lean#L87)

```lean
BJ2026.green_convolution_bound {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ} {G : TemperedDistribution (Space d) ℂ}
  {τ : Measure (Space d)} {p : ℝ} {f : Space d → ℝ} [NeZero d] (H : GreenSymbol G g) (hG : RealDistribution G)
  (A : A1 κ h f) (B : SpatialA2 κ h f) (C : A3 κ p τ) (hp : 2 ≤ p) (hn : 2 < p → PositiveOnTests (realRestriction G))
  (hf : power2 τ g ≠ ∞) :
  have x := { out := ENNReal.one_le_ofReal.mpr (green_convolution_bound._proof_1 hp) };
  ∃ v,
    ∃ (hi : MemLp (complexify v) (ENNReal.ofReal p) ℙ),
      Measurable v ∧
        TransposedConvolution G (tempered.ofReal A.a.kernel).distribution
            (Lp.toTemperedDistribution (MemLp.toLp (complexify v) hi)) ∧
          lpSquare p (complexify v) ≤ power2 τ g ∧ (p = 2 → lpSquare p (complexify v) = power2 τ g)
```

[`riesz_convolution_lp`](BJ2026/FunctionConvolution.lean#L76)

```lean
BJ2026.riesz_convolution_lp {d : ℕ} {u : Space d → ℝ} {p q α : ℝ} (ha : 0 < α) (hd : α < ↑d) (hq : 1 < q)
  (hq' : q < 2 * ↑d / α) (he : 1 / p = 1 / q - α / (2 * ↑d)) (hu : MemLp u (ENNReal.ofReal q) ℙ) :
  have k := riesz d (α / 2);
  have C := rieszBound d (α / 2) p q ^ 2;
  C ≠ ∞ ∧
    (∀ᵐ (x : Space d), Integrable (fun y => u y * k (x - y)) ℙ) ∧
      MemLp (spConv k ℙ u) (ENNReal.ofReal p) ℙ ∧
        eLpNorm (spConv k ℙ u) (ENNReal.ofReal p) ℙ ^ 2 ≤ C * eLpNorm u (ENNReal.ofReal q) ℙ ^ 2
```

[`bessel_convolution_lp`](BJ2026/FunctionConvolution.lean#L95)

```lean
BJ2026.bessel_convolution_lp {d : ℕ} {u : Space d → ℝ} {p α : ℝ} (ha : 0 < α) (hp : 1 ≤ p)
  (hu : MemLp u (ENNReal.ofReal p) ℙ) :
  have k := bessel d (α / 2);
  (∀ᵐ (x : Space d), Integrable (fun y => u y * k (x - y)) ℙ) ∧
    MemLp (spConv k ℙ u) (ENNReal.ofReal p) ℙ ∧
      eLpNorm (spConv k ℙ u) (ENNReal.ofReal p) ℙ ^ 2 ≤ eLpNorm u (ENNReal.ofReal p) ℙ ^ 2
```

[`riesz_convolution_transpose`](BJ2026/ConvolutionAgreement.lean#L101)

```lean
BJ2026.riesz_convolution_transpose {d : ℕ} {u : Space d → ℝ} {p q α : ℝ} (ha : 0 < α) (hd : α < ↑d) (hq : 1 < q)
  (hq' : q < 2 * ↑d / α) (he : 1 / p = 1 / q - α / (2 * ↑d)) (hu : MemLp u (ENNReal.ofReal q) ℙ) :
  ∃ (hp : 1 ≤ ENNReal.ofReal p),
    TransposedConvolution (realLpDistribution (ENNReal.one_le_ofReal.mpr (LT.lt.le hq)) hu)
      (tempered.ofReal (riesz_spectral (half_pos ha) (riesz_convolution_transpose._proof_1 ha hd)).kernel).distribution
      (realLpDistribution hp (riesz_convolution_lp ha hd hq hq' he hu).right.right.left)
```

[`bessel_convolution_transpose`](BJ2026/ConvolutionAgreement.lean#L125)

```lean
BJ2026.bessel_convolution_transpose {d : ℕ} {u : Space d → ℝ} {p α : ℝ} (ha : 0 < α) (hp : 1 ≤ p)
  (hu : MemLp u (ENNReal.ofReal p) ℙ) :
  TransposedConvolution (realLpDistribution (ENNReal.one_le_ofReal.mpr hp) hu)
    (tempered.ofReal (bessel_spectral d (half_pos ha)).kernel).distribution
    (realLpDistribution (ENNReal.one_le_ofReal.mpr hp) (bessel_convolution_lp ha hp hu).right.left)
```

[`signed_heat_counterexample`](BJ2026/SignedCounterexample.lean#L41)

```lean
BJ2026.signed_heat_counterexample {d : ℕ} {p t : ℝ} (hd : 0 < d) (ht : 0 < t) (hp : 2 < p) :
  A3 (heat d t) p (heatPowerSpectrum d t p) ∧
    ∃ A,
      (∀ (x : Space d), (starRingEnd ℂ) (A x) = A x) ∧
        power2 (heatPowerSpectrum d t p) ⇑(FourierTransform.fourier A) <
            lpSquare p (cConv ℙ (⇑A) (complexify (heat d t))) ∧
          lpSquare p (cConv ℙ (⇑A) (complexify (heat d t))) < ∞
```

<a id="r51"></a>

## [Theorem 5.1. Existence and uniqueness](output/pdf/BJ2026.pdf#page=26)

Journal p. 1947 · [Appendix C, p. 51](output/pdf/BJ2026.pdf#page=52) · [Manuscript source](BJ2026.tex#L1983)

The half-line statement gives existence, the prescribed initial value, continuity into L² and uniqueness up to modification. The finite-interval recursion controls the differences.

[`HypothesisB.mild`](BJ2026/PhysicalStationarity.lean#L67)

```lean
BJ2026.HypothesisB.mild.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {h : Space d → ℂ} {c : Space d → ℝ} [IsSFiniteKernel G]
  (b : HypothesisB G h) (hw : ξ.White) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (e : Equation) :
  ∃ Z,
    MildOn ξ G κ e Z ∧
      UniformMoment P 2 Z ∧
        (∀ (x : Space d), pt Z (0, x) =ᵐ[P] fun x => e.η) ∧
          (∃ F, ContinuousOn F {a | 0 ≤ a.1} ∧ ∀ (a : LevyIntegration.ST d), 0 ≤ a.1 → ↑↑(F a) =ᵐ[P] pt Z a) ∧
            ∀ (Y : LevyIntegration.Field d Ω),
              MildOn ξ G κ e Y → UniformMoment P 2 Y → ∀ (a : LevyIntegration.ST d), 0 ≤ a.1 → pt Z a =ᵐ[P] pt Y a
```

<a id="r52"></a>

## [Lemma 5.2. Spatial homogeneity of the noise](output/pdf/BJ2026.pdf#page=27)

Journal p. 1948 · [Appendix C, p. 51](output/pdf/BJ2026.pdf#page=52) · [Manuscript source](BJ2026.tex#L2007)

Translation of the random measure and the colored noise.

[`shiftNoiseLaw`](BJ2026/ShiftNoise.lean#L99)

```lean
BJ2026.shiftNoiseLaw.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P} {κ : Space d → ℝ}
  {X : ColoredFamily d Ω} (h : IsColored ξ κ X) (hk : Measurable κ) (v : Space d) {n : ℕ} (D : Fin n → NoiseSet d)
  (t : Fin n → ℝ≥0) : IdentDistrib (fun ω i => X (D i) (t i) ω) (fun ω i => X ((D i).plus v) (t i) ω) P P
```

<a id="r53"></a>

## [Lemma 5.3. Stationarity of the solution](output/pdf/BJ2026.pdf#page=27)

Journal p. 1948 · [Appendix C, p. 51](output/pdf/BJ2026.pdf#page=52) · [Manuscript source](BJ2026.tex#L2020)

Joint stationarity at nonnegative times gives spatially constant moments and upper exponents. The increment identity holds at distinct times.

[`MildOn.stationary`](BJ2026/PhysicalStationarity.lean#L100)

```lean
BJ2026.MildOn.stationary.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} {W : ColoredFamily d Ω}
  [IsSFiniteKernel G] (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ) (hz : UniformMoment P 2 Z)
  (hx : IsColored ξ κ W) : PropertyS P Z W ∧ SpatialLawOn P Z ∧ HypothesisA P Z fun t y => uncentered P Z (t, y)
```

[`SpatialLawOn.lyapunov`](BJ2026/PhysicalStationarity.lean#L48)

```lean
BJ2026.SpatialLawOn.lyapunov.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : LevyIntegration.Field d Ω} (s : SpatialLawOn P Z) (p : ℝ) (x y : Space d) : lyapunov P p Z x = lyapunov P p Z y
```

<a id="r54"></a>

## [Theorem 5.4. Uniform moments on finite intervals](output/pdf/BJ2026.pdf#page=30)

Journal p. 1948 · [Appendix C, p. 51](output/pdf/BJ2026.pdf#page=52) · [Manuscript source](BJ2026.tex#L2172)

The same solution works for all admissible orders. The finite-interval recursion includes both Lipschitz constants and the ordinary drift.

[`MildOn.moment`](BJ2026/PhysicalGrowth.lean#L32)

```lean
BJ2026.MildOn.moment.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {p : ℝ} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} [IsSFiniteKernel G] (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : HypothesisB G h) (a₁ : A1 κ h c)
  (a₂ : SpatialA2 κ h c) (hz : UniformMoment P 2 Z) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
  (hg : ∀ (T : ℝ), 0 < T → columnMoment (detProfile G κ) p T ≠ ∞) : UniformMoment P p Z
```

<a id="r55"></a>

## [Proposition 5.5. Stochastic Young inequality](output/pdf/BJ2026.pdf#page=32)

Journal p. 1951 · [Appendix C, p. 51](output/pdf/BJ2026.pdf#page=52) · [Manuscript source](BJ2026.tex#L2297)

A finite weighted input norm and two finite Laplace terms give the claimed bound. The proof by direct integration does not require stationarity. The predictable fields form a Banach space modulo modification.

[`distribution_young`](BJ2026/GreenFamily.lean#L96)

```lean
BJ2026.distribution_young.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {p β : ℝ} {R : ℝ → TemperedDistribution (Space d) ℂ}
  {F : ℝ → Space d → ℂ} {h : Space d → ℂ} (hw : ξ.White) (hz : ξ.Predictable Z) (a : ∀ (T : ℝ≥0), PositiveFamily R T)
  (hF : ∀ (t : ℝ), 0 < t → GreenSymbol (R t) (F t)) (A : SpectralPair κ h) (hn : ∀ (x : Space d), 0 ≤ κ x)
  (hk : Function.Even κ) (he : ∀ (T : ℝ), 0 < T → ∫⁻ (t : ℝ), power2 (spectralLaw h) (F t) ∂during T ≠ ∞) (hp : 2 ≤ p)
  (hm : markMoment ξ.ν p ≠ ∞) (hβ : 0 < β) (hf : weightedNorm P p β Z ≠ ∞) :
  ∃ G,
    GreenFamily R G ∧
      (columnCost (detProfile G κ) p β ≠ ∞ →
        ∃ U,
          Stochastic ξ G κ Z U ∧
            weightedNorm P p β U ≠ ∞ ∧
              weightedNorm P p β U ^ p ≤ rosConstant ξ.ν p * columnCost (detProfile G κ) p β * weightedNorm P p β Z ^ p)
```

<a id="r56"></a>

## [Theorem 5.6. Exponential growth](output/pdf/BJ2026.pdf#page=33)

Journal p. 1951 · [Appendix C, p. 52](output/pdf/BJ2026.pdf#page=53) · [Manuscript source](BJ2026.tex#L2339)

The exponent divided by p is bounded by the infimum over the full admissible set. Each admissible rate gives the same solution with finite weighted norm.

[`HypothesisB.upper`](BJ2026/PhysicalGrowth.lean#L66)

```lean
BJ2026.HypothesisB.upper.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {p : ℝ} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} [IsSFiniteKernel G] (b : HypothesisB G h) (hw : ξ.White) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c)
  (s : MildOn ξ G κ e Z) (hz : UniformMoment P 2 Z) (hb : e.b = 0) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
  (hs : (admissibleSet ξ.ν (detProfile G κ) e.σ p).Nonempty) :
  (∀ β ∈ admissibleSet ξ.ν (detProfile G κ) e.σ p, weightedNorm P p β Z ≠ ∞) ∧
    ∀ (x : Space d), lyapunov P p Z x / ↑p ≤ ↑(sInf (admissibleSet ξ.ν (detProfile G κ) e.σ p))
```

<a id="r61"></a>

## [Theorem 6.1. Positivity of the upper exponent](output/pdf/BJ2026.pdf#page=35)

Journal p. 1955 · [Appendix C, p. 52](output/pdf/BJ2026.pdf#page=53) · [Manuscript source](BJ2026.tex#L2480)

The one-sided coefficient condition and the angular-frequency box give positivity for nonzero free value and positive variance. With zero free value and σ(r) = L times the absolute value of r, the heat example has exponent minus infinity.

[`FundamentalModel.lower`](BJ2026/LowerStatements.lean#L37)

```lean
BJ2026.FundamentalModel.lower.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} {l : ℝ} {J : Dynamics} [IsSFiniteKernel G] (B : FundamentalModel G J) (hw : ξ.White)
  (hv : 0 < ξ.variance) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h) (s : MildOn ξ G κ e Z)
  (hu : UniformMoment P 2 Z) (hb : e.b = 0) (hη : e.η ≠ 0) (hl : 0 < l) (hσ : ∀ (r : ℝ), l * |r| ≤ e.σ r)
  (hd : AngularDecreasing h) (hc : Dynamics.boxCondition h (ξ.variance * ‖l‖ₑ ^ 2) J) (x : Space d) :
  0 < lyapunov P 2 Z x
```

[`zero_initial_counterexample`](BJ2026/FreeSolution.lean#L70)

```lean
BJ2026.zero_initial_counterexample.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] {α : ℝ} {L : ℝ≥0} {P₁ : Measure Ω}
  {ξ₁ : Noise 1 P₁} (hw : ξ₁.White) (hv : ξ₁.variance ≠ 0) (ha : 0 < α) (hl : 0 < L) :
  have e := absoluteNoise L;
  have G := heatG 1;
  have κ := heat 1 (α / 2);
  IntermittencyCase G κ ∧
    Dominates e.σ ↑L ∧
      (∃ h, SpectralPair κ h ∧ CoordinateDecreasing h ∧ LowerCondition G h (ξ₁.variance * ‖↑L‖ₑ ^ 2)) ∧
        Mild ξ₁ G κ e 0 ∧
          UniformMoment P₁ 2 0 ∧
            ∀ (Z : LevyIntegration.Field 1 Ω),
              Mild ξ₁ G κ e Z → UniformMoment P₁ 2 Z → ∀ (x : Space 1), lyapunov P₁ 2 Z x = ⊥
```

<a id="r62"></a>

## [Corollary 6.2. Weak intermittency](output/pdf/BJ2026.pdf#page=37)

Journal p. 1957 · [Appendix C, p. 52](output/pdf/BJ2026.pdf#page=53) · [Manuscript source](BJ2026.tex#L2606)

All five cases with nonzero free value, positive variance and all required mark moments.

[`MildOn.nonlinearWeak`](BJ2026/LowerStatements.lean#L85)

```lean
BJ2026.MildOn.nonlinearWeak.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} {l : ℝ} [IsSFiniteKernel G]
  (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z) (b : IntermittencyCase G κ) (hw : ξ.White) (hv : 0 < ξ.variance)
  (hb : e.b = 0) (hη : e.η ≠ 0) (hl : 0 < l) (hσ : ∀ (r : ℝ), l * |r| ≤ e.σ r)
  (hm : ∀ (p : ℝ), 2 ≤ p → markMoment ξ.ν p ≠ ∞) : WeaklyIntermittent P Z
```

<a id="r71"></a>

## [Lemma 7.1. Domain of the divergence](output/pdf/BJ2026.pdf#page=39)

Journal p. 1960 · [Appendix C, p. 53](output/pdf/BJ2026.pdf#page=54) · [Manuscript source](BJ2026.tex#L2693)

Derivative and divergence on the completed Poisson space. Measurability of marked integrands refers to the Poisson and mark variables even when the displayed Lean type omits the implicit σ-field. The derivative domain and graph approximation concern the norms specified in Section 7.

**Measurability in the criterion.** Lean leaves the σ-field implicit when it prints `divergenceDomainPoisson`. The [source hypothesis](BJ2026/PoissonSpace.lean#L110) is `AEStronglyMeasurable[noiseFieldSigma ξ] V (P.prod ξ.intensity)`. The [σ-field](BJ2026/PoissonSpace.lean#L25) is generated by the Poisson measure and the mark variable, with equality up to null sets.

[`MalliavinDomain.hasSum_section`](BJ2026/ChaosSection.lean#L66)

```lean
BJ2026.MalliavinDomain.hasSum_section.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {X : ↥(Lp ℝ 2 P)} (h : MalliavinDomain ξ X) :
  ∀ᵐ (z : LevyIntegration.ST d × ℝ) ∂ξ.intensity,
    HasSum (fun n => (↑n + 1) • (multiple ξ n) (tensorSection (scalarKernels ξ X (n + 1)) z))
      (leftSection (mallDerivative ξ X) z)
```

[`MalliavinDomain.norm`](BJ2026/PoissonDerivative.lean#L41)

```lean
BJ2026.MalliavinDomain.norm.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {X : ↥(Lp ℝ 2 P)} (h : MalliavinDomain ξ X) :
  ‖mallDerivative ξ X‖ ^ 2 = ∑' (n : ℕ), ↑n * factorialWeight n * ‖scalarKernels ξ X n‖ ^ 2
```

[`derivative_domain_iff`](BJ2026/PoissonDerivative.lean#L138)

```lean
BJ2026.derivative_domain_iff.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {X : ↥(Lp ℝ 2 P)} (hx : X ∈ scalarSpace ξ) :
  MalliavinDomain ξ X ↔ Summable fun n => (↑n + 1) • (markedMultiple ξ n) (scalarKernels ξ X (n + 1))
```

[`derivative_dense`](BJ2026/DerivativeCore.lean#L81)

```lean
BJ2026.derivative_dense.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} (ξ : Noise d P) :
  closure {X | MalliavinDomain ξ X} = ↑(scalarSpace ξ)
```

[`MalliavinDomain.core`](BJ2026/DerivativeCore.lean#L89)

```lean
BJ2026.MalliavinDomain.core.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {X : ↥(Lp ℝ 2 P)} (h : MalliavinDomain ξ X) :
  Tendsto (chaosPartial ξ X) atTop (𝓝 X) ∧
    Tendsto (fun j => mallDerivative ξ (chaosPartial ξ X j)) atTop (𝓝 (mallDerivative ξ X))
```

[`skorohod_iff_partial`](BJ2026/DerivativeCore.lean#L97)

```lean
BJ2026.skorohod_iff_partial.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Y : ↥(Lp ℝ 2 P)} {V : ↥(Lp ℝ 2 (P.prod ξ.intensity))} (hv : V ∈ fieldSpace ξ) (hy : Y ∈ scalarSpace ξ) :
  Skorohod ξ V Y ↔ ∀ (X : ↥(Lp ℝ 2 P)) (j : ℕ), ⟪chaosPartial ξ X j, Y⟫ = ⟪mallDerivative ξ (chaosPartial ξ X j), V⟫
```

[`divergenceDomainPoisson`](BJ2026/PoissonSpace.lean#L109)

```lean
BJ2026.divergenceDomainPoisson.{u_1} {d : ℕ} {Ω : Type u_1} [m : MeasurableSpace Ω] {P : Measure Ω} (ξ : Noise d P)
  {V : ↥(Lp ℝ 2 (P.prod ξ.intensity))} (hv : AEStronglyMeasurable (↑↑V) (P.prod ξ.intensity)) :
  (∃ Y, Skorohod ξ V Y) ↔ Summable fun n => factorialWeight (n + 1) * ‖sym (fieldKernels ξ V n)‖ ^ 2
```

[`Skorohod.series`](BJ2026/PoissonDerivative.lean#L95)

```lean
BJ2026.Skorohod.series.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Y : ↥(Lp ℝ 2 P)} {V : ↥(Lp ℝ 2 (P.prod ξ.intensity))} (h : Skorohod ξ V Y) :
  HasSum (fun n => (multiple ξ (n + 1)) (sym (fieldKernels ξ V n))) Y
```

<a id="r72"></a>

## [Lemma 7.2. Predictable integrands](output/pdf/BJ2026.pdf#page=39)

Journal p. 1961 · [Appendix C, p. 53](output/pdf/BJ2026.pdf#page=54) · [Manuscript source](BJ2026.tex#L2730)

The jump count formula and absence of simultaneous marks give equality of the completed natural pasts. The divergence agrees with the predictable integral under the natural filtration of the white noise.

[`basisPaths_exists`](BJ2026/JumpHistory.lean#L26)

```lean
BJ2026.basisPaths_exists.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  (hw : ξ.White) : ∃ L, BasisPaths ξ L
```

[`BasisPaths.filtration_iff`](BJ2026/WhiteFiltration.lean#L77)

```lean
BJ2026.BasisPaths.filtration_iff.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {L : NoiseSet d → ℝ≥0 → Ω → ℝ} (h : BasisPaths ξ L) (hw : ξ.White) : WhiteFiltration ξ L ↔ PoissonFiltration ξ
```

[`divergenceIto_ofWhite`](BJ2026/WhiteFiltration.lean#L83)

```lean
BJ2026.divergenceIto_ofWhite.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {L : NoiseSet d → ℝ≥0 → Ω → ℝ} (h : BasisPaths ξ L) (hw : ξ.White) (hn : WhiteFiltration ξ L) {R : MarkField d Ω}
  {I : Ω → ℝ} (hp : ξ.RealPredictable R) (hf : MemLp (Function.uncurry R) 2 (P.prod ξ.intensity))
  (hi : ξ.CompensatedL2 R I) :
  Skorohod ξ (MemLp.toLp (Function.uncurry R) hf) (MemLp.toLp I (CompensatedL2.memLp_two hi))
```

<a id="r73"></a>

## [Theorem 7.3. The symmetric kernels](output/pdf/BJ2026.pdf#page=40)

Journal p. 1961 · [Appendix C, p. 53](output/pdf/BJ2026.pdf#page=54) · [Manuscript source](BJ2026.tex#L2770)

The natural white filtration suffices. The checked expansions include symmetrization, differentiation of each finite Picard sum and convergence in L² after subtracting the free value.

[`FundamentalModel.expansion`](BJ2026/AndersonExpansion.lean#L95)

```lean
BJ2026.FundamentalModel.expansion.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {t : ℝ} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} {R : NoiseSet d → ℝ≥0 → Ω → ℝ} {l : ℝ} {J : Dynamics} [IsSFiniteKernel G] (B : FundamentalModel G J)
  (hw : ξ.White) (hr : BasisPaths ξ R) (hf : WhiteFiltration ξ R) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
  (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0) (hl : ∀ (r : ℝ), e.σ r = l * r) (ht : 0 ≤ t)
  (x : Space d) :
  ∃ g,
    (∀ (r : ℝ) (y : Space d), 0 ≤ g r y) ∧
      (DensityOf G fun r y => ENNReal.ofReal (g r y)) ∧
        ∃ (hm : MemLp (pt Z (t, x)) 2 P),
          ∃ F,
            (∀ (n : ℕ), ↑↑(F n) =ᵐ[tensorMeasure ξ.intensity n] orderedIntegral g κ e.η l n t x) ∧
              (scalarKernels ξ (MemLp.toLp (pt Z (t, x)) hm) = fun n => sym (F n)) ∧
                HasSum (fun n => (multiple ξ (n + 1)) (sym (F (n + 1))))
                    (MemLp.toLp (pt Z (t, x)) hm - freeVector ξ e.η) ∧
                  ∀ (n : ℕ),
                    ENNReal.ofReal (factorialWeight n * ‖sym (F n)‖ ^ 2) =
                      ‖e.η‖ₑ ^ 2 * (ξ.variance * ‖l‖ₑ ^ 2) ^ n * Jterm G h n t
```

[`Picard.chaos_truncation`](BJ2026/PicardProjection.lean#L112)

```lean
BJ2026.Picard.chaos_truncation.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} {X : ℕ → LevyIntegration.Field d Ω} {l : ℝ}
  [IsSFiniteKernel G] (h : Picard ξ G κ e X) (hw : ξ.White) (hf : PoissonFiltration ξ) (b : LinearData G κ)
  (hb : e.b = 0) (hl : ∀ (r : ℝ), e.σ r = l * r) (j : ℕ) (a : LevyIntegration.ST d) (hm : MemLp (pt (X j) a) 2 P) :
  MemLp.toLp (pt (X j) a) hm = ∑ n ∈ Finset.range (j + 1), (multiple ξ n) (sym (andersonKernel hw b e.η l n a))
```

[`Picard.derivative_truncation`](BJ2026/PicardDerivative.lean#L22)

```lean
BJ2026.Picard.derivative_truncation.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {G : Kernel ℝ (Space d)} [IsSFiniteKernel G] {κ : Space d → ℝ} {e : Equation} {X : ℕ → LevyIntegration.Field d Ω}
  {l : ℝ} (h : Picard ξ G κ e X) (hw : ξ.White) (hf : PoissonFiltration ξ) (b : LinearData G κ) (hb : e.b = 0)
  (hl : ∀ (r : ℝ), e.σ r = l * r) (j : ℕ) (a : LevyIntegration.ST d) (hm : MemLp (pt (X j) a) 2 P) :
  MalliavinDomain ξ (MemLp.toLp (pt (X j) a) hm) ∧
    mallDerivative ξ (MemLp.toLp (pt (X j) a) hm) =
      ∑ n ∈ Finset.range j, (↑n + 1) • (markedMultiple ξ n) (sym (andersonKernel hw b e.η l (n + 1) a))
```

<a id="r74"></a>

## [Corollary 7.4. A series of nonnegative terms](output/pdf/BJ2026.pdf#page=41)

Journal p. 1962 · [Appendix C, p. 53](output/pdf/BJ2026.pdf#page=54) · [Manuscript source](BJ2026.tex#L2814)

The second moment and its Laplace transform use the paper’s angular frequencies. Every order includes its spectral normalization. The zero and first orders, initial time, vanishing coupling, cumulative frequencies and factorial cancellation are explicit.

[`FundamentalModel.angular_second`](BJ2026/LowerStatements.lean#L64)

```lean
BJ2026.FundamentalModel.angular_second.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {t : ℝ} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} {l : ℝ} {J : Dynamics} [IsSFiniteKernel G] (B : FundamentalModel G J) (hw : ξ.White) (a₁ : A1 κ h c)
  (a₂ : SpatialA2 κ h c) (D : Dalang h) (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0)
  (hl : ∀ (r : ℝ), e.σ r = l * r) (ht : 0 ≤ t) (x : Space d) :
  BJ2026.moment P 2 (pt Z (t, x)) =
      ‖e.η‖ₑ ^ 2 * (1 + ∑' (n : ℕ), (ξ.variance * ‖l‖ₑ ^ 2) ^ (n + 1) * angularJ G h (n + 1) t) ∧
    ∀ (n : ℕ), angularJ G h n t ≠ ∞
```

[`FundamentalModel.angular_laplace`](BJ2026/LowerStatements.lean#L75)

```lean
BJ2026.FundamentalModel.angular_laplace.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {β : ℝ} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} {l : ℝ} {J : Dynamics} [IsSFiniteKernel G] (B : FundamentalModel G J) (hw : ξ.White) (a₁ : A1 κ h c)
  (a₂ : SpatialA2 κ h c) (D : Dalang h) (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0)
  (hl : ∀ (r : ℝ), e.σ r = l * r) (hβ : 0 < β) (x : Space d) :
  (laplace dt β fun t => BJ2026.moment P 2 (pt Z (t, x))) =
    ‖e.η‖ₑ ^ 2 * (ENNReal.ofReal β)⁻¹ * ∑' (n : ℕ), (ξ.variance * ‖l‖ₑ ^ 2) ^ n * angularQ G h β n
```

<a id="r75"></a>

## [Corollary 7.5. Positivity of the upper exponent](output/pdf/BJ2026.pdf#page=42)

Journal p. 1963 · [Appendix C, p. 53](output/pdf/BJ2026.pdf#page=54) · [Manuscript source](BJ2026.tex#L2877)

The linear coefficient can change sign. The lower bound follows from the second moment with the exact spectral multiplier.

[`FundamentalModel.andersonPositive`](BJ2026/LowerStatements.lean#L51)

```lean
BJ2026.FundamentalModel.andersonPositive.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation}
  {h : Space d → ℂ} {c : Space d → ℝ} {l : ℝ} {J : Dynamics} [IsSFiniteKernel G] (B : FundamentalModel G J)
  (hw : ξ.White) (hv : 0 < ξ.variance) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h) (s : MildOn ξ G κ e Z)
  (hu : UniformMoment P 2 Z) (hb : e.b = 0) (hη : e.η ≠ 0) (hl : l ≠ 0) (hσ : ∀ (r : ℝ), e.σ r = l * r)
  (hd : AngularDecreasing h) (hc : Dynamics.boxCondition h (ξ.variance * ‖l‖ₑ ^ 2) J) (x : Space d) :
  0 < lyapunov P 2 Z x
```

<a id="r76"></a>

## [Corollary 7.6. Weak intermittency](output/pdf/BJ2026.pdf#page=42)

Journal p. 1963 · [Appendix C, p. 53](output/pdf/BJ2026.pdf#page=54) · [Manuscript source](BJ2026.tex#L2898)

Same five cases for positive linear coefficient, with the second moment series.

[`MildOn.andersonWeak`](BJ2026/LowerStatements.lean#L92)

```lean
BJ2026.MildOn.andersonWeak.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} {l : ℝ} [IsSFiniteKernel G]
  (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z) (b : IntermittencyCase G κ) (hw : ξ.White) (hv : 0 < ξ.variance)
  (hb : e.b = 0) (hη : e.η ≠ 0) (hl : 0 < l) (hσ : ∀ (r : ℝ), e.σ r = l * r)
  (hm : ∀ (p : ℝ), 2 ≤ p → markMoment ξ.ν p ≠ ∞) : WeaklyIntermittent P Z
```

<a id="r77"></a>

## [Theorem 7.7. Homogeneous Gaussian covariance](output/pdf/BJ2026.pdf#page=43)

Journal p. 1964 · [Appendix C, p. 54](output/pdf/BJ2026.pdf#page=55) · [Manuscript source](BJ2026.tex#L2960)

Amplitude, initial factor, the real unit H¹ formula, both variational scalings, strict dimension and Dalang thresholds, heat limit and wave upper limit. The two-particle identity is proved directly.

[`GaussianOn.exponent`](BJ2026/PhysicalLimits.lean#L55)

```lean
BJ2026.GaussianOn.exponent.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η : ℝ} {h : Space d → ℂ} {c : Space d → ℝ}
  {θ : ℝ} {J : Dynamics} {w : GaussianWhite d P} {a₀ : ℝ} [IsSFiniteKernel G] (s : GaussianOn w G κ η θ Z)
  (B : FundamentalModel G J) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h) (H : SpatialHomogeneity c a₀)
  (hp : 0 < a₀) (ha : a₀ < min (↑d) 2) (hη : η ≠ 0) (hθ : 0 < θ) (x : Space d) :
  Dynamics.rateStatement (fun t => BJ2026.moment P 2 (pt Z (t, x))) (Dynamics.gaussianRate a₀ θ (variationalEnergy c) J)
    J
```

[`GaussianOn.null_rate`](BJ2026/PhysicalLimits.lean#L78)

```lean
BJ2026.GaussianOn.null_rate.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η : ℝ} {h : Space d → ℂ} {c : Space d → ℝ}
  {θ : ℝ} {w : GaussianWhite d P} [IsSFiniteKernel G] (s : GaussianOn w G κ η θ Z) (a₁ : A1 κ h c) (h₀ : c =ᵐ[ℙ] 0)
  (hη : η ≠ 0) (x : Space d) : Tendsto (scaledLog fun t => BJ2026.moment P 2 (pt Z (t, x))) atTop (𝓝 0)
```

<a id="r78"></a>

## [Corollary 7.8. Homogeneous kernel for the Lévy noise](output/pdf/BJ2026.pdf#page=44)

Journal p. 1964 · [Appendix C, p. 54](output/pdf/BJ2026.pdf#page=55) · [Manuscript source](BJ2026.tex#L3020)

Spatial scaling passes from κ to f. Dalang’s condition forces d − α < 2 for nonzero color. The Gaussian comparison with θ² = m₂λ² includes the two-point recursion on different probability spaces.

[`MildOn.gaussian_comparison`](BJ2026/PhysicalGaussian.lean#L138)

```lean
BJ2026.MildOn.gaussian_comparison.{u_1, u_2} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} {l : ℝ} [IsSFiniteKernel G] {Ω' : Type u_2} [MeasurableSpace Ω'] {Q : Measure Ω'}
  (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z) (hw : ξ.White) (b : HypothesisB G h) (a₁ : A1 κ h c)
  (a₂ : SpatialA2 κ h c) (hb : e.b = 0) (hl : ∀ (r : ℝ), e.σ r = l * r) (w : GaussianWhite d Q) :
  ∃ Y,
    GaussianOn w G κ e.η (√ξ.variance.toReal * l) Y ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ (x : Space d), BJ2026.moment P 2 (pt Z (t, x)) = BJ2026.moment Q 2 (pt Y (t, x))
```

[`MildOn.levy_exponent`](BJ2026/PhysicalLimits.lean#L64)

```lean
BJ2026.MildOn.levy_exponent.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {α : ℝ} {e : Equation} {h : Space d → ℂ}
  {c : Space d → ℝ} {l : ℝ} {J : Dynamics} [IsSFiniteKernel G] (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
  (B : FundamentalModel G J) (hw : ξ.White) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
  (H : SpatialHomogeneity κ (↑d - α / 2)) (hp : 0 < α) (hd : α < ↑d) (hn : ¬κ =ᵐ[ℙ] 0) (hη : e.η ≠ 0) (hb : e.b = 0)
  (hpos : 0 < l) (hl : ∀ (r : ℝ), e.σ r = l * r) (x : Space d) :
  ↑d - α < 2 ∧
    Dynamics.rateStatement (fun t => BJ2026.moment P 2 (pt Z (t, x)))
      (Dynamics.variationalRate (↑d - α) (ξ.variance.toReal * l ^ 2) (variationalEnergy c) J) J
```

[`MildOn.null_rate`](BJ2026/PhysicalLimits.lean#L83)

```lean
BJ2026.MildOn.null_rate.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {e : Equation} [IsSFiniteKernel G]
  (s : MildOn ξ G κ e Z) (hk : Measurable κ) (h₀ : κ =ᵐ[ℙ] 0) (hb : e.b = 0) (hη : e.η ≠ 0) (x : Space d) :
  Tendsto (scaledLog fun t => BJ2026.moment P 2 (pt Z (t, x))) atTop (𝓝 0)
```

<a id="r79"></a>

## [Theorem 7.9. The Gaussian equation with Riesz covariance](output/pdf/BJ2026.pdf#page=45)

Journal p. 1965 · [Appendix C, p. 54](output/pdf/BJ2026.pdf#page=55) · [Manuscript source](BJ2026.tex#L3083)

Gaussian white random measure with spatial lift. Predictable integral, Picard convergence, real variational constant and both limits are proved.

[`GaussianOn.riesz_limit`](BJ2026/PhysicalLimits.lean#L88)

```lean
BJ2026.GaussianOn.riesz_limit.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : LevyIntegration.Field d Ω} {G : Kernel ℝ (Space d)} {η α θ : ℝ} {J : Dynamics} {w : GaussianWhite d P}
  [IsSFiniteKernel G] (s : GaussianOn w G (riesz d (α / 2)) η θ Z) (B : FundamentalModel G J) (ha : 0 < α) (hd : α < ↑d)
  (hD : ↑d - α < 2) (hη : η ≠ 0) (hθ : 0 < θ) (x : Space d) :
  Tendsto (scaledLog fun t => BJ2026.moment P 2 (pt Z (t, x))) atTop
    (𝓝 ↑(Dynamics.spectralRate (↑d - α) (θ ^ 2) (rieszRho d α).toReal J))
```

<a id="r710"></a>

## [Corollary 7.10. The Anderson models with Riesz color](output/pdf/BJ2026.pdf#page=45)

Journal p. 1965 · [Appendix C, p. 54](output/pdf/BJ2026.pdf#page=55) · [Manuscript source](BJ2026.tex#L3122)

Heat in every positive dimension and waves in dimensions one and two. The angular-frequency form uses real unit vectors and the factor (2π)⁻ᵈ.

[`MildOn.riesz_limit`](BJ2026/PhysicalLimits.lean#L95)

```lean
BJ2026.MildOn.riesz_limit.{u_1} {d : ℕ} {Ω : Type u_1} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {Z : LevyIntegration.Field d Ω} {G : Kernel ℝ (Space d)} {α : ℝ} {e : Equation} {l : ℝ} {J : Dynamics}
  [IsSFiniteKernel G] (s : MildOn ξ G (riesz d (α / 2)) e Z) (hu : UniformMoment P 2 Z) (B : FundamentalModel G J)
  (hw : ξ.White) (ha : 0 < α) (hd : α < ↑d) (ha₂ : α < 2) (hD : ↑d - α < 2) (hη : e.η ≠ 0) (hb : e.b = 0) (hpos : 0 < l)
  (he : ∀ (r : ℝ), e.σ r = l * r) (x : Space d) :
  Tendsto (scaledLog fun t => BJ2026.moment P 2 (pt Z (t, x))) atTop
    (𝓝 ↑(Dynamics.spectralRate (↑d - α) (ξ.variance.toReal * l ^ 2) (rieszRho d α).toReal J))
```

<a id="ra1"></a>

## [Lemma A.1. Plancherel's theorem for distributions](output/pdf/BJ2026.pdf#page=46)

Journal p. 1966 · [Appendix C, p. 54](output/pdf/BJ2026.pdf#page=55) · [Manuscript source](BJ2026.tex#L3147)

Extended Plancherel and uniqueness.

[`fourierL2OfDistrib`](BJ2026/Fourier.lean#L27)

```lean
BJ2026.fourierL2OfDistrib {d : ℕ} (U : TemperedDistribution (Space d) ℂ) (h : ↥(L2Space d))
  (hU : FourierTransform.fourier U = Lp.toTemperedDistribution h) :
  ∃! g, U = Lp.toTemperedDistribution g ∧ FourierTransform.fourier g = h
```

[`WeakTransform.energy`](BJ2026/WeakTransform.lean#L86)

```lean
BJ2026.WeakTransform.energy {d : ℕ} {f g : Space d → ℂ} (h : WeakTransform f g) : power2 ℙ f = power2 ℙ g
```

<a id="ra2"></a>

## [Lemma A.2. Predictability with a spatial variable](output/pdf/BJ2026.pdf#page=46)

Journal p. 1966 · [Appendix C, p. 54](output/pdf/BJ2026.pdf#page=55) · [Manuscript source](BJ2026.tex#L3170)

Predictability with an extra spatial variable.

[`predictableProd`](BJ2026/Predictable.lean#L79)

```lean
BJ2026.predictableProd.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m) (d : ℕ) :
  MeasurableSpace.generateFrom (image2 (fun x1 x2 => x1 ×ˢ x2) (pastCells F) (boundedBorel d)) =
    F.predictable.prod (borel (Space d))
```
