module

public import BJ2026.SpectralProcess
public import BJ2026.FractionalCovariance

/-!
# Remark 1. Fractional spatial covariance for Lévy noise
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {a b c d s t r H : ℝ} {x : Space 1}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise 1 P}
  {X Y : ℝ≥0 → Ω → ℝ}

theorem fractional_noise_cov (hw : ξ.White) (hp : 0 < H) (hh : H < 1)
    (hx : SpectralProcess ξ (fractionalIncrement H a b) X)
    (hy : SpectralProcess ξ (fractionalIncrement H c d) Y) (t s : ℝ≥0) :
    covariance (X t) (Y s) P = ξ.variance.toReal * min (t:ℝ) (s:ℝ) *
      (incrementVariance H 0 1 * fractionalCovariance H a b c d) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,hx.cov hy hw,← fractional_covariance hp hh]
  rfl

/-- One family of real stochastic integrals realizes all the interval
covariances. Only second moments are identified with the fractional model. -/
theorem fractional_noise (hw : ξ.White) (hp : 0 < H) (hh : H < 1) :
    ∃ Z : ℝ → ℝ → ℝ≥0 → Ω → ℝ,
      (∀ a b, SpectralProcess ξ (fractionalIncrement H a b) (Z a b)) ∧
      (∀ a b t, (∫ ω, Z a b t ω ∂P) = 0) ∧
      (∀ a b c d t s, covariance (Z a b t) (Z c d s) P =
        ξ.variance.toReal * min (t:ℝ) (s:ℝ) *
          (incrementVariance H 0 1 * fractionalCovariance H a b c d)) := by
  choose Z hz using fun a b => spectralProcess_exists hw
    (fractionalIncrement_memLp hp hh a b) (ae_of_all _ (fractionalIncrement_hermitian H a b))
  refine ⟨Z,hz,fun a b t => ?_,fun a b c d => fractional_noise_cov hw hp hh (hz a b) (hz c d)⟩
  obtain ⟨_,hx,_⟩ := hz a b
  exact hx.centered hw t

end BJ2026
