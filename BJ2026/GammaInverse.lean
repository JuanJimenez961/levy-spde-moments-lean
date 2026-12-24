module

public import BJ2026.Bessel
public import BJ2026.Riesz

/-!
# Inverse Gamma integral and the heat mixture representation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

theorem gamma_inversion (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), t^(-a-1) * Real.exp (-(b*t⁻¹))) = Real.Gamma a * b^(-a) := by
  let f (t : ℝ) := t^(a-1) * Real.exp (-(b*t))
  have h : (∫ t in Ioi 0, f t) = Real.Gamma a * b^(-a) := by
    rw [show f = _ from rfl,Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb,
      Real.div_rpow zero_le_one hb.le,Real.one_rpow,Real.rpow_neg hb.le]
    ring
  rw [← h,← integral_comp_rpow_Ioi f (show (-1:ℝ) ≠ 0 by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  dsimp only [f]
  rw [abs_neg,abs_one,one_mul,smul_eq_mul,← mul_assoc,← Real.rpow_mul ht.le,
    ← Real.rpow_add ht,Real.rpow_neg_one,show (-1:ℝ)-1 + -1*(a-1) = -a-1 by ring]

theorem gamma_inverse (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t, timePower (-a-1) t * expo (-b) t⁻¹ ∂dt) =
      ENNReal.ofReal (Real.Gamma a) * timePower (-a) b := by
  have e := gamma_inversion ha hb
  have hi : IntegrableOn (fun t : ℝ => t^(-a-1) * Real.exp (-(b*t⁻¹))) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [e]
    exact (by positivity : 0 < Real.Gamma a * b^(-a)).ne'
  rw [timePower,ENNReal.ofReal_rpow_of_pos hb,← ENNReal.ofReal_mul (by positivity),
    ← e,ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : 0 < t := ht
      positivity)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [timePower,ENNReal.ofReal_rpow_of_pos ht,expo,neg_mul,ENNReal.ofReal_mul (by positivity)]

def mixConstant (d : ℕ) (a : ℝ) :=
  (ENNReal.ofReal (Real.Gamma (a/2)))⁻¹ * timePower (-(d:ℝ)/2) (4*π)

theorem mixConstant_ne (d : ℕ) (a : ℝ) : mixConstant d a ≠ 0 :=
  mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (timePower_pos _ (by positivity)).ne'

theorem mixConstant_finite (d : ℕ) (ha : 0 < a) : mixConstant d a ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
    (timePower_finite _ (by positivity))

theorem heat_double_eNorm (ht : 0 < t) (x : Space d) :
    ‖heat d (2*t) x‖ₑ =
      timePower (-(d:ℝ)/2) (4*π) * timePower (-(d:ℝ)/2) t *
        expo (-(‖x‖^2/4)) t⁻¹ := by
  rw [Real.eNorm_of_nonneg (heat_pos (by positivity) _).le,heat,LevySHE.heat,
    show 2*π*(2*t) = 4*π*t by ring,show -‖x‖^2/(2*(2*t)) = -(‖x‖^2/4)*t⁻¹ by ring,
    ENNReal.ofReal_mul (by positivity),← timePower_scale _ (by positivity) ht,timePower,
    ENNReal.ofReal_rpow_of_pos (by positivity),expo]

theorem mixture_integrand (a b : ℝ) (ht : 0 < t) (x : Space d) :
    gammaWeight (a/2) b t * ‖heat d (2*t) x‖ₑ =
      mixConstant d a * (timePower ((a-d)/2-1) t * expo (-b) t *
        expo (-(‖x‖^2/4)) t⁻¹) := by
  rw [gammaWeight,heat_double_eNorm ht,mixConstant,
    show (a-d)/2-1 = (a/2-1) + (-(d:ℝ)/2) by ring,← timePower_mul _ _ ht]
  ring

theorem mixture_formula (d : ℕ) (ha : 0 < a) (b : ℝ) (x : Space d) :
    heatMix d (gammaWeight (a/2) b) x =
      mixConstant d a * ∫⁻ t, timePower ((a-d)/2-1) t * expo (-b) t *
        expo (-(‖x‖^2/4)) t⁻¹ ∂dt := by
  rw [← lintegral_const_mul' _ _ (mixConstant_finite d ha)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mixture_integrand a b ht x

end BJ2026
