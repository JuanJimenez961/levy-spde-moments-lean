module

public import BJ2026.GreenUniqueness
public import BJ2026.FrequencyKernel
public import BJ2026.StoppedKernel
public import BJ2026.MeasureProcess

/-!
# A weakly measurable positive distribution on a finite time interval
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

variable {S σ : Kernel ℝ (Space d)} {g : ℝ → Space d → ℝ} {Φ : ST d → ℝ}
  {μ τ : Measure (Space d)} {Y₀ : Space d → Ω → ℝ} {g₀ : Space d → ℝ}
open FourierTransform SchwartzMap
open scoped ComplexConjugate
variable {T : ℝ≥0} {U : ℝ → 𝓢'(Space d,ℂ)} {F : ℝ → Space d → ℂ}

/-- Finite-horizon data for Theorem 3.2. Measurability is tested against
Schwartz functions. No assumption is imposed on the values off the interval. -/
structure PositiveFamily (U : ℝ → 𝓢'(Space d,ℂ)) (T : ℝ≥0) : Prop where
  rapid : ∀ r ∈ Ioc 0 (T:ℝ), RapidConvolver (U r)
  real : ∀ r ∈ Ioc 0 (T:ℝ), RealDistribution (U r)
  positive : ∀ r ∈ Ioc 0 (T:ℝ), PositiveOnTests (realRestriction (U r))
  weak : ∀ φ : 𝓢(Space d,ℂ), Measurable ((Ioc 0 (T:ℝ)).indicator (fun r => U r φ))

structure RepresentsOn (U : ℝ → 𝓢'(Space d,ℂ)) (S : Kernel ℝ (Space d)) (T : ℝ≥0) : Prop where
  rapid : ∀ r, RapidMeasure (S r)
  outside : ∀ r ∉ Ioc 0 (T:ℝ), S r = 0
  test : ∀ r ∈ Ioc 0 (T:ℝ), ∀ φ : 𝓢(Space d,ℂ), U r φ = ∫ x, φ x ∂S r

theorem PositiveFamily.kernel (a : PositiveFamily U T) :
    ∃! S : Kernel ℝ (Space d), RepresentsOn U S T := by
  have h (r : ℝ) : ∃ μ : Measure (Space d), RapidMeasure μ ∧
      (r ∉ Ioc 0 (T:ℝ) → μ = 0) ∧
      (r ∈ Ioc 0 (T:ℝ) → ∀ φ : 𝓢(Space d,ℂ), U r φ = ∫ x, φ x ∂μ) := by
    by_cases hr : r ∈ Ioc 0 (T:ℝ)
    · obtain ⟨μ,_,hb,he⟩ := (a.rapid r hr).measure (a.real r hr) (a.positive r hr)
      exact ⟨μ,hb,fun h' => (h' hr).elim,fun _ => he⟩
    exact ⟨0,⟨measurable_const,fun _ => integrable_zero_measure⟩,fun _ => rfl,
      fun h' => (hr h').elim⟩
  choose m hm ho ht using h
  let _ : ∀ r, IsFiniteMeasure (m r) := fun r => (hm r).finite
  have he : Measurable m := by
    apply measurable_of_schwartz
    intro φ
    convert a.weak φ using 1
    ext1 r
    by_cases hr : r ∈ Ioc 0 (T:ℝ)
    · simp only [indicator_of_mem hr,ht r hr φ]
    rw [indicator_of_notMem hr,ho r hr,integral_zero_measure]
  refine ⟨⟨m,he⟩,⟨hm,ho,ht⟩,fun R b => ?_⟩
  ext r D _
  change R r D = m r D
  by_cases hr : r ∈ Ioc 0 (T:ℝ)
  · let _ := (b.rapid r).finite
    have e : R r = m r := measure_eq_of_schwartz fun φ =>
      (b.test r hr φ).symm.trans (ht r hr φ)
    rw [e]
  rw [b.outside r hr,ho r hr]

theorem RepresentsOn.sfinite (b : RepresentsOn U S T) : IsSFiniteKernel S :=
  sFinite_of_finite_values (fun r => (b.rapid r).finite)

theorem RepresentsOn.symbol (b : RepresentsOn U S T) (a : PositiveFamily U T) :
    ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (measureFT (S r)) := by
  intro r hr
  let _ := (b.rapid r).finite
  obtain ⟨u,hu⟩ := (rapidConvolver_iff _).mp (a.rapid r hr)
  rwa [hu.measureFT_eq (b.test r hr)]

theorem RepresentsOn.fourier (b : RepresentsOn U S T) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) :
    (fun r => measureFT (S r)) = (Ioc 0 (T:ℝ)).indicator F := by
  funext r
  by_cases hr : r ∈ Ioc 0 (T:ℝ)
  · rw [indicator_of_mem hr]
    exact (b.symbol a r hr).unique (hF r hr)
  rw [indicator_of_notMem hr,b.outside r hr]
  ext1 u
  simp [measureFT,massFT]

theorem RepresentsOn.spectral (b : RepresentsOn U S T) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (hh : Measurable h) :
    (fun r => spectralPower (S r) h) =
      (Ioc 0 (T:ℝ)).indicator (fun r => power2 (spectralLaw h) (F r)) := by
  funext r
  by_cases hr : r ∈ Ioc 0 (T:ℝ)
  · have e : measureFT (S r) = F r := (b.symbol a r hr).unique (hF r hr)
    rw [indicator_of_mem hr,spectralPower,e]
    exact spectral_product_energy hh (hF r hr).choose.1.continuous.measurable
  rw [indicator_of_notMem hr,b.outside r hr]
  simp [spectralPower,power2,measureFT,massFT]

theorem RepresentsOn.energy (b : RepresentsOn U S T) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (hh : Measurable h) :
    (∫⁻ r, spectralPower (S r) h ∂dt) =
      ∫⁻ r in Ioc 0 (T:ℝ), power2 (spectralLaw h) (F r) := by
  rw [b.spectral a hF hh,lintegral_indicator measurableSet_Ioc,dt_window]

omit [MeasurableSpace Ω] in
theorem RepresentsOn.lift_eq (b : RepresentsOn U S T) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) :
    lift S κ (upTo T Z) = lift S κ Z := by
  funext z
  by_cases hr : z.1.1 ∈ Ioc 0 (T:ℝ)
  · simp only [lift,liftIntegrand,upTo,indicator,mem_ofPred_eq,ite_eq_left (show
      0 < z.1.1 ∧ z.1.1 ≤ (T:ℝ) from hr)]
  simp only [lift,b.outside _ hr,integral_zero_measure]

end BJ2026
