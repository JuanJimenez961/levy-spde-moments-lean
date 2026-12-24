module

public import BJ2026.WaveDistribution

/-!
# The distributional wave formula in odd dimensions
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

def sphericalMean (f : Space (d+1) → ℂ) (t : ℝ) :=
  (sphereArea (d+1))⁻¹ • shellD f t

theorem sphericalMean_one (d : ℕ) (t : ℝ) :
    sphericalMean (fun _ : Space (d+1) => (1:ℂ)) t = 1 := by
  rw [sphericalMean,shellD,integral_const,smul_smul]
  change ((sphereArea (d+1))⁻¹ * sphereArea (d+1)) • (1:ℂ) = _
  rw [inv_mul_cancel₀ (sphereArea_pos (by omega)).ne',one_smul]

theorem odd_ball_deriv (φ : 𝓢(Space (2*n+3),ℂ)) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x in ball 0 r, φ x)
      ((ballVolume (2*n+2) * (2*((n:ℝ)+1)*t)) • chordMoment n (axisFunction φ) t) t := by
  have h := (chordMoment_deriv (axisFunction_continuous φ) t n).const_smul
    (ballVolume (2*n+2))
  rw [smul_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [ball_projection φ 0]
  exact chord_slice (Nat.succ_pos n) hr (axisFunction_continuous φ)

theorem odd_ball_mean (φ : 𝓢(Space (2*n+3),ℂ)) (ht : 0 < t) :
    t^(2*n+1) • sphericalMean φ t =
      chordConstant n • chordMoment n (axisFunction φ) t := by
  have hd := polarD_derivative φ.continuous (SchwartzMap.norm_le_seminorm ℂ φ) ht
  have he := hd.unique (odd_ball_deriv φ ht)
  have e := congrArg (fun v : ℂ => ((sphereArea (2*n+3))⁻¹*t⁻¹) • v) he
  rw [smul_smul,smul_smul,show ((sphereArea (2*n+3))⁻¹*t⁻¹) * t^(2*n+2) =
      t^(2*n+1)*(sphereArea (2*n+3))⁻¹ by
        rw [pow_succ]; field_simp,
    show ((sphereArea (2*n+3))⁻¹*t⁻¹) * (ballVolume (2*n+2)*(2*((n:ℝ)+1)*t)) =
      (sphereArea (2*n+3))⁻¹ * (ballVolume (2*n+2)*(2*((n:ℝ)+1))) by field_simp,
    chordConstant_odd] at e
  rw [sphericalMean,smul_smul]
  exact e

/-- Odd dimensions d = 2n + 3 with n ≥ 1. -/
theorem wave_high_odd (hn : 0 < n) (ht : 0 < t) (φ : 𝓢(Space (2*n+3),ℂ)) :
    waveDistribution (2*n+3) t φ = (waveNormalizer n)⁻¹ •
      radialDeriv^[n] (fun r => r^(2*n+1) • sphericalMean φ r) t :=
  waveDistribution_chord φ hn (fun _ => odd_ball_mean φ) ht

end BJ2026
