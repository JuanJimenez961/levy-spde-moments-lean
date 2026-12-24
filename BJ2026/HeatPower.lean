module

public import BJ2026.Heat
public import BJ2026.ConvolutionEstimate

/-!
# Example 8. Heat convolution and the exact power kernel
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

theorem heat_eNorm_integral (d : ℕ) (ht : 0 < t) :
    (∫⁻ x, ‖heat d t x‖ₑ) = 1 := by
  simp only [Real.eNorm_of_nonneg (heat_pos ht _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal (heat_integrable d ht)
    (ae_of_all _ fun x => (heat_pos ht x).le),heat_integral d ht,ENNReal.ofReal_one]

theorem heat_eNorm_product (hs : 0 < s) (ht : 0 < t) (x y : Space d) :
    ‖heat d s x‖ₑ * ‖heat d t (x-y)‖ₑ =
      ‖heat d (s+t) y‖ₑ * ‖heat d (t*(s/(s+t))) (x-(s/(s+t)) • y)‖ₑ := by
  rw [← eNorm_mul,← eNorm_mul,heat,heat,LevySHE.heat_complete_square _ hs ht]

theorem heat_semigroup (hs : 0 < s) (ht : 0 < t) (y : Space d) :
    (∫⁻ x, ‖heat d s x‖ₑ * ‖heat d t (x-y)‖ₑ) = ‖heat d (s+t) y‖ₑ := by
  simp_rw [heat_eNorm_product hs ht]
  rw [lintegral_const_mul' _ _ eNorm_ne_top,
    lintegral_sub_right_eq_self (fun x => ‖heat d (t*(s/(s+t))) x‖ₑ),
    heat_eNorm_integral d (by positivity),mul_one]

theorem heat_auto (ht : 0 < t) (y : Space d) :
    auto (heat d t) y = ‖heat d (2*t) y‖ₑ := by
  simpa only [auto,sub_neg_eq_add,heat_even d (2*t) y,← two_mul] using
    heat_semigroup ht ht (-y)

theorem heat_power_finite (d : ℕ) (hp : 0 < p) (ht : 0 < t) :
    moment volume p (heat d t) ≠ ∞ := by
  rw [heat_power d hp ht,ENNReal.ofReal_rpow_of_pos ht,heatConstant]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def heatPowerScale (d : ℕ) (t p : ℝ) :=
  (moment volume (p/2) (heat d (t/2))) ^ (p/2)⁻¹

theorem heatPowerScale_finite (d : ℕ) (ht : 0 < t) (hp : 0 < p) :
    heatPowerScale d t p ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (heat_power_finite d (by positivity) (by positivity))

theorem heat_powerKernel (ht : 0 < t) (hp : 0 < p) (y : Space d) :
    powerKernel (heat d t) p y = heatPowerScale d t p * ‖heat d (2*t) y‖ₑ := by
  have he (w : Space d) :
      ‖heat d t w‖ₑ * ‖heat d t (w+y)‖ₑ =
      ‖heat d (2*t) y‖ₑ * ‖heat d (t/2) (w - (t/(t+t)) • (-y))‖ₑ := by
    have e := heat_eNorm_product ht ht w (-y)
    rw [sub_neg_eq_add,heat_even d (t+t) y,
      show t*(t/(t+t)) = t/2 by field_simp; ring] at e
    rwa [two_mul]
  have hq : 0 < p/2 := by positivity
  unfold powerKernel
  simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top),
    lintegral_sub_right_eq_self (fun w => ‖heat d (t/2) w‖ₑ ^ (p/2)),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.rpow_rpow_inv hq.ne',mul_comm]
  rfl

theorem posConv_heat (hs : 0 < s) (ht : 0 < t) (y : Space d) :
    posConv (fun x => ‖heat d s x‖ₑ) (fun x => ‖heat d t x‖ₑ) y =
      ‖heat d (s+t) y‖ₑ := by
  rw [← heat_semigroup hs ht]
  exact lintegral_congr fun x => by
    dsimp only
    rw [← neg_sub x y,heat_even d t (x-y)]

theorem kPower_heat_heat {G : Kernel ℝ (Space d)} (hs : 0 < s) (ht : 0 < t)
    (hg : G s = spatialLaw (fun x => ‖heat d s x‖ₑ)) (hp : 0 < p) :
    kPower G (heat d t) p s =
      heatConstant d p * ENNReal.ofReal (s+t) ^ ((d:ℝ)*(1-p)/2) := by
  rw [kPower_density (heat_continuous _ _).measurable.eNorm
    (heat_continuous _ _).measurable hg,← heat_power d hp (add_pos hs ht)]
  exact lintegral_congr fun x => congrArg (· ^ p) (posConv_heat hs ht x)

end BJ2026
