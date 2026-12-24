module

public import BJ2026.RadialSinc
public import BJ2026.WaveDistribution

/-!
# The sine propagator is a Schwartz multiplier in every dimension
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

open Function Metric

theorem radial_sinc_multiplier (d : ℕ) (a : ℝ) :
    HasTemperateGrowth (fun x : Space d => Real.sinc (a*‖x‖)) := by
  by_cases ha : a = 0
  · simp [ha]
  let b : ContDiffBump (0 : Space d) := ⟨1,2,by norm_num,by norm_num⟩
  let u (x : Space d) := ‖x‖^2 + b x
  have hu : u.HasTemperateGrowth :=
    (hasTemperateGrowth_norm_sq (Space d)).add (b.hasCompactSupport.hasTemperateGrowth b.contDiff)
  have hu' (x : Space d) : 1 ≤ u x := by
    unfold u
    rcases le_total ‖x‖ 1 with hl|hr
    · rw [b.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hl)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (one_le_pow₀ hr).trans (le_add_of_nonneg_right b.nonneg)
  let F (x : Space d) := Real.sinc (a*‖x‖)
  let V (x : Space d) := Real.sin (a*u x^((1:ℝ)/2)) * (a⁻¹ * u x^(-(1/2:ℝ)))
  have hv : V.HasTemperateGrowth := by
    have h₁ := rpow_growth_above_one hu hu' (by norm_num : (1:ℝ)/2 ≤ 1)
    have h₂ := rpow_growth_above_one hu hu' (by norm_num : -(1/2:ℝ) ≤ 1)
    exact (Real.hasTemperateGrowth_sin.comp ((HasTemperateGrowth.const a).mul h₁)).mul
      ((HasTemperateGrowth.const a⁻¹).mul h₂)
  have hs : HasCompactSupport (F - V) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 2) fun x hx => ?_
    rw [mem_closedBall,dist_zero_right,not_le] at hx
    have h₀ : 0 < ‖x‖ := zero_lt_two.trans hx
    have h₁ : u x = ‖x‖^2 := by
      unfold u
      rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le),add_zero]
    rw [Pi.sub_apply,sub_eq_zero]
    unfold F V
    rw [h₁,Real.rpow_neg (sq_nonneg _),← Real.sqrt_eq_rpow,Real.sqrt_sq h₀.le,
      Real.sinc_of_ne_zero (mul_ne_zero ha h₀.ne'),div_eq_mul_inv,mul_inv]
  have ht := hs.hasTemperateGrowth ((radial_sinc_smooth d a).sub hv.1)
  simpa only [sub_add_cancel] using ht.add hv

theorem waveH_multiplier (d : ℕ) (t : ℝ) : (waveH d t).HasTemperateGrowth := by
  have he : waveH d t = Complex.ofReal ∘ fun x : Space d => t*Real.sinc (t*(2*π)*‖x‖) := by
    funext x
    simp only [Function.comp_apply,waveH,waveFactor_sinc,angular,mul_assoc]
  rw [he]
  exact Complex.hasTemperateGrowth_ofReal.comp
    ((HasTemperateGrowth.const t).mul (radial_sinc_multiplier d _))

theorem waveDistribution_symbol (d : ℕ) (t : ℝ) :
    GreenSymbol (waveDistribution d t) (waveH d t) := by
  refine ⟨waveH_multiplier d t,?_⟩
  rw [waveDistribution_fourier]
  ext1 φ
  rw [tempered.distribution_apply]
  exact (HasTemperateGrowth.toTemperedDistribution_apply volume (waveH_multiplier d t) φ).symm

end BJ2026
