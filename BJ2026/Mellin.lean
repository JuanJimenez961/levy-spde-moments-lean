module

public import BJ2026.HeatKernel
public import BJ2026.LevelPower

/-!
# Gamma integrals and powers on finite and infinite time windows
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

def timePower (a t : ℝ) := ENNReal.ofReal t ^ a

theorem timePower_meas (a : ℝ) : Measurable (timePower a) :=
  measurable_id.ennreal_ofReal.pow_const a

theorem timePower_pos (a : ℝ) (ht : 0 < t) : 0 < timePower a t :=
  ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top

theorem timePower_finite (a : ℝ) (ht : 0 < t) : timePower a t ≠ ∞ := by
  rw [timePower,ENNReal.ofReal_rpow_of_pos ht]
  exact ENNReal.ofReal_ne_top

theorem timePower_mul (a b : ℝ) (ht : 0 < t) :
    timePower a t * timePower b t = timePower (a+b) t :=
  (ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).symm

theorem timePower_pow (a b t : ℝ) : timePower a t ^ b = timePower (a*b) t :=
  (ENNReal.rpow_mul _ _ _).symm

theorem timePower_scale (a : ℝ) (hs : 0 < s) (ht : 0 < t) :
    timePower a (s*t) = timePower a s * timePower a t := by
  simp only [timePower,ENNReal.ofReal_rpow_of_pos hs,ENNReal.ofReal_rpow_of_pos ht,
    ENNReal.ofReal_rpow_of_pos (mul_pos hs ht),Real.mul_rpow hs.le ht.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]

theorem timePower_integral (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ s, timePower (a-1) s ∂during t) = (ENNReal.ofReal a)⁻¹ * timePower a t := by
  have h : -1 < a-1 := by linarith
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr h
  calc
    _ = ENNReal.ofReal (∫ s in Ioo 0 t, s^(a-1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.rpow_nonneg hs.1.le _)]
      apply lintegral_congr_ae
      filter_upwards [during_mem t] with s hs
      exact ENNReal.ofReal_rpow_of_pos hs.1
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le,
        integral_rpow (Or.inl h),sub_add_cancel,Real.zero_rpow ha.ne',sub_zero,
        div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos ha,
        timePower,ENNReal.ofReal_rpow_of_pos ht]

theorem gamma_laplace (ha : 0 < a) (hb : 0 < b) :
    laplace dt b (timePower (a-1)) =
      ENNReal.ofReal (Real.Gamma a) * timePower (-a) b := by
  have he : (∫ s in Ioi 0, s^(a-1) * Real.exp (-(b*s))) = Real.Gamma a * b^(-a) := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb,Real.div_rpow zero_le_one hb.le,
      Real.one_rpow,Real.rpow_neg hb.le]
    ring
  have hi : IntegrableOn (fun s : ℝ => s^(a-1) * Real.exp (-(b*s))) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [he]
    exact (by positivity : 0 < Real.Gamma a * b^(-a)).ne'
  rw [timePower,ENNReal.ofReal_rpow_of_pos hb,← ENNReal.ofReal_mul (by positivity),
    ← he,ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have : 0 < s := hs
      positivity)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [timePower,ENNReal.ofReal_rpow_of_pos hs,expo,neg_mul,
    ENNReal.ofReal_mul (by positivity),mul_comm]

/-- Gamma density in the time variable, with the rate factor omitted.
The choice of c = 0 gives the Riesz integral and c = 1 the Bessel integral. -/
def gammaWeight (a c t : ℝ) :=
  (ENNReal.ofReal (Real.Gamma a))⁻¹ * (expo (-c) t * timePower (a-1) t)

theorem gammaWeight_meas (a c : ℝ) : Measurable (gammaWeight a c) :=
  measurable_const.mul ((expo_meas _).mul (timePower_meas _))

theorem gammaWeight_finite (ha : 0 < a) (c : ℝ) (ht : 0 < t) : gammaWeight a c t ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
    (ENNReal.mul_ne_top (expo_fin _ _) (timePower_finite _ ht))

theorem gammaWeight_integral (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t, gammaWeight a b t ∂dt) = timePower (-a) b := by
  unfold gammaWeight
  rw [lintegral_const_mul _ (show Measurable (fun t => expo (-b) t * timePower (a-1) t)
    from (expo_meas _).mul (timePower_meas _))]
  change _ * laplace dt b (timePower (a-1)) = _
  rw [gamma_laplace ha hb,← mul_assoc,ENNReal.inv_mul_cancel (by positivity)
    ENNReal.ofReal_ne_top,one_mul]

theorem gammaWeight_shift (a b c t : ℝ) :
    gammaWeight a b t * expo (-c) t = gammaWeight a (b+c) t := by
  rw [gammaWeight,gammaWeight,neg_add,expo_add]
  ring

theorem gammaWeight_power (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (∫⁻ t, gammaWeight a b t * timePower c t ∂dt) ≠ ∞ := by
  have he (t : ℝ) (ht : 0 < t) : gammaWeight a b t * timePower c t =
      (ENNReal.ofReal (Real.Gamma a))⁻¹ *
        (expo (-b) t * timePower (a+c-1) t) := by
    rw [gammaWeight,mul_assoc,mul_assoc,timePower_mul _ _ ht,show a-1+c = a+c-1 by ring]
  apply Eq.trans_ne (lintegral_congr_ae (μ := dt)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => he t ht))
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  change _ * laplace dt b (timePower (a+c-1)) ≠ ∞
  rw [gamma_laplace (by positivity) hb]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (timePower_finite _ hb))

end BJ2026
