module

public import BJ2026.GaussianShift

/-!
# The Laplace transform of the mixing law for the Poisson kernel
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {a b r s t x u : ℝ} {d : ℕ}

theorem subordination_integral (hr : 0 < r) (hu : 0 ≤ u) :
    (∫ x in Ioi (0:ℝ), Real.exp (-((r/2)*x)^2 - (u/x)^2)) =
      Real.exp (-r*u) * (Real.sqrt π / r) := by
  have hh := integral_comp_mul_left_Ioi (shiftedBell (r/2*u)) 0 (half_pos hr)
  rw [mul_zero,shiftedBell_integral (by positivity),smul_eq_mul,
    show (r/2)⁻¹ * (Real.sqrt π/2) = Real.sqrt π/r by ring] at hh
  rw [← hh,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  dsimp only [shiftedBell,subInv]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

def poissonMixCoeff (r : ℝ) := r/(2*Real.sqrt π)

def poissonWeight (r t : ℝ) :=
  ENNReal.ofReal (poissonMixCoeff r) * timePower (-3/2) t * expo (-(r^2/4)) t⁻¹

theorem poissonWeight_meas (r : ℝ) : Measurable (poissonWeight r) :=
  (measurable_const.mul (timePower_meas _)).mul ((expo_meas _).comp measurable_inv)

theorem poissonWeight_finite (r : ℝ) : ∀ᵐ t ∂dt, poissonWeight r t ≠ ∞ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (timePower_finite _ ht)) (expo_fin _ _)

def subordinationDensity (r u t : ℝ) :=
  Real.exp (-(u^2)*t) * (poissonMixCoeff r * t^(-(3:ℝ)/2) * Real.exp (-(r^2/4)*t⁻¹))

theorem subordination_density (hr : 0 < r) (hu : 0 ≤ u) :
    (∫ t in Ioi (0:ℝ), subordinationDensity r u t) = Real.exp (-r*u) := by
  rw [← integral_comp_rpow_Ioi (subordinationDensity r u) (show (-2:ℝ) ≠ 0 by norm_num)]
  calc
    _ = 2 * poissonMixCoeff r * ∫ x in Ioi (0:ℝ), Real.exp (-((r/2)*x)^2 - (u/x)^2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change 0 < x at hx
      dsimp only [subordinationDensity]
      rw [smul_eq_mul,abs_neg,abs_of_pos zero_lt_two,← Real.rpow_mul hx.le,
        show -(2:ℝ)*(-3/2) = 3 by norm_num,show (-2:ℝ)-1 = -3 by norm_num,
        Real.rpow_neg hx.le,Real.rpow_neg hx.le,Real.rpow_two,inv_inv,
        show -((r/2)*x)^2 - (u/x)^2 = -(u^2)*(x^2)⁻¹ + -(r^2/4)*x^2 by
          rw [div_pow]; ring,Real.exp_add]
      have h : 0 < x^(3:ℝ) := by positivity
      field_simp
    _ = _ := by
      rw [subordination_integral hr hu,poissonMixCoeff]
      field_simp

theorem poisson_laplace (hr : 0 < r) (hu : 0 ≤ u) :
    laplace dt (u^2) (poissonWeight r) = ENNReal.ofReal (Real.exp (-r*u)) := by
  have hi : Integrable (subordinationDensity r u) dt :=
    Integrable.of_integral_ne_zero ((subordination_density hr hu).trans_ne (Real.exp_pos _).ne')
  have hn : ∀ᵐ t ∂dt, 0 ≤ subordinationDensity r u t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht
    unfold subordinationDensity poissonMixCoeff
    positivity
  rw [← subordination_density hr hu]
  change _ = ENNReal.ofReal (∫ t, subordinationDensity r u t ∂dt)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [subordinationDensity,poissonWeight,timePower,ENNReal.ofReal_rpow_of_pos ht,
    poissonMixCoeff,expo,expo,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]

theorem poissonWeight_mass (hr : 0 < r) : (∫⁻ t, poissonWeight r t ∂dt) = 1 := by
  simpa [laplace,expo] using poisson_laplace hr (le_refl (0:ℝ))

end BJ2026
