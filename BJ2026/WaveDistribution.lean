module

public import BJ2026.RadialWaveTest
public import BJ2026.RegularDistribution
public import BJ2026.IntegrableSymbol

/-!
# The wave fundamental solution as a tempered distribution
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped RealInnerProductSpace ComplexConjugate Topology Real
variable {d n : ℕ} {t s a b r : ℝ} {f g : ℝ → ℂ} {φ : 𝓢(Space d,ℂ)}
  {x : Space d} {u : Space d → ℂ} {k : Space d → ℝ}

theorem waveH_tempered (d : ℕ) (t : ℝ) : tempered (waveH d t) := by
  have hm : Measurable (fun u : Space d => waveFactor t (angular u)) := by
    simpa [waveH,Function.comp_def] using
      Complex.continuous_re.measurable.comp (waveH_continuous d t).measurable
  apply tempered.ofReal
  apply tempered_bounded hm (a := |t|)
  intro u
  rw [Real.norm_eq_abs,waveFactor_sinc,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- Inverse Fourier transform of the sine propagator, including its
continuous value t at zero angular frequency. -/
def waveDistribution (d : ℕ) (t : ℝ) : 𝓢'(Space d,ℂ) :=
  𝓕⁻ (waveH_tempered d t).distribution

theorem waveDistribution_fourier (d : ℕ) (t : ℝ) :
    𝓕 (waveDistribution d t) = (waveH_tempered d t).distribution :=
  fourier_fourierInv_eq _

theorem waveDistribution_apply (φ : 𝓢(Space d,ℂ)) (t : ℝ) :
    waveDistribution d t φ = ∫ u, 𝓕⁻ φ u * waveH d t u := by
  rw [waveDistribution,TemperedDistribution.fourierInv_apply,tempered.distribution_apply]

theorem waveDistribution_axis (φ : 𝓢(Space d,ℂ)) (ht : 0 < t) :
    waveDistribution d t φ = (2:ℝ)⁻¹ • ∫ s in -t..t, axisFunction φ s := by
  have hm : Integrable (fun _ => (1:ℂ)) (volume.restrict (Ioo (-t) t)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have he := axis_exchange φ measurable_id hm
  simp only [id_eq,mul_one,harmonic_interval ht] at he
  rw [waveDistribution_apply,intervalIntegral.integral_of_le (by linarith : -t ≤ t),
    integral_Ioc_eq_integral_Ioo,he,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards with u
  simp [Complex.real_smul,waveH]
  ring

theorem waveDistribution_chord (φ : 𝓢(Space d,ℂ)) (hn : 0 < n)
    (he : ∀ t, 0 < t → g t = chordConstant n • chordMoment n (axisFunction φ) t)
    (ht : 0 < t) :
    waveDistribution d t φ = (waveNormalizer n)⁻¹ • radialDeriv^[n] g t :=
  (waveDistribution_axis φ ht).trans
    (radialDeriv_normalized (axisFunction_continuous φ) n _ he (fun _ => chord_unit hn) ht).symm

end BJ2026
