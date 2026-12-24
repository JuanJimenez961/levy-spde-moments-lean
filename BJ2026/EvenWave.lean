module

public import BJ2026.HemisphereAverage
public import BJ2026.OddWave

/-!
# The distributional wave formula in even dimensions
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

theorem axisFunction_bound (φ : 𝓢(Space d,ℂ)) (s : ℝ) :
    ‖axisFunction φ s‖ ≤ ∫ u, ‖𝓕⁻ φ u‖ := by
  unfold axisFunction
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,harmonic_norm,mul_one,le_refl]

theorem even_ball_mean (φ : 𝓢(Space (2*n+2),ℂ)) (hn : 0 < n) (ht : 0 < t) :
    t^(2*n+1) • ballMean φ t = chordConstant n • chordMoment n (axisFunction φ) t := by
  rw [ballMean_scale φ ht,radial_projection φ (hemisphere_integrable ht)
    (hemisphere_radial _) (Fin.succ (0 : Fin (2*n+1))),
    hemisphere_projection ht _ (axisFunction_continuous φ) (axisFunction_bound φ),
    chord_slice hn ht (axisFunction_continuous φ),smul_smul π,smul_smul,chordConstant_even]

/-- Even dimensions d = 2n + 2 with n ≥ 1. The factor two in the
weighted ball integral counts both hemispheres. -/
theorem wave_high_even (hn : 0 < n) (ht : 0 < t) (φ : 𝓢(Space (2*n+2),ℂ)) :
    waveDistribution (2*n+2) t φ = (waveNormalizer n)⁻¹ •
      radialDeriv^[n] (fun r => r^(2*n+1) • ballMean φ r) t :=
  waveDistribution_chord φ hn (fun _ => even_ball_mean φ hn) ht

theorem wave_zero_frequency (d : ℕ) (t : ℝ) :
    waveH d t 0 = (t:ℂ) := by simp [waveH,waveFactor,angular]

end BJ2026
