module

public import BJ2026.PoissonSubordination

/-!
# Example 6. Evaluation and normalization of the Cauchy density
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {a b r s t x u : ℝ} {d : ℕ}

def poissonKernel (d : ℕ) (r : ℝ) (x : Space d) :=
  Real.Gamma (((d:ℝ)+1)/2) / π^(((d:ℝ)+1)/2) * r /
    (r^2+‖x‖^2)^(((d:ℝ)+1)/2)

theorem poissonKernel_pos (hr : 0 < r) (x : Space d) : 0 < poissonKernel d r x := by
  unfold poissonKernel
  positivity

theorem poissonKernel_even (d : ℕ) (r : ℝ) : Function.Even (poissonKernel d r) := by
  intro x
  simp only [poissonKernel,norm_neg]

theorem poissonKernel_cont (d : ℕ) (hr : 0 < r) : Continuous (poissonKernel d r) := by
  unfold poissonKernel
  fun_prop (disch := intros; positivity)

theorem poisson_constant (hr : 0 < r) (x : Space d) :
    poissonMixCoeff r * (4*π)^(-(d:ℝ)/2) *
      (Real.Gamma (((d:ℝ)+1)/2) * ((r^2+‖x‖^2)/4)^(-(((d:ℝ)+1)/2))) =
        poissonKernel d r x := by
  have h4 : (4*π)^(1/2:ℝ) = 2 * Real.sqrt π := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [poissonMixCoeff,poissonKernel,show -(d:ℝ)/2 = 1/2 + -(((d:ℝ)+1)/2) by ring,
    Real.rpow_add (by positivity),h4,Real.mul_rpow (by norm_num) Real.pi_pos.le,
    Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num),
    Real.rpow_neg Real.pi_pos.le,Real.rpow_neg (by positivity)]
  field_simp

theorem poisson_mixture (hr : 0 < r) (x : Space d) :
    heatMix d (poissonWeight r) x = ‖poissonKernel d r x‖ₑ := by
  let a : ℝ := ((d:ℝ)+1)/2
  let b := (r^2 + ‖x‖^2) / 4
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < poissonMixCoeff r := by unfold poissonMixCoeff; positivity
  rw [Real.eNorm_of_nonneg (poissonKernel_pos hr x).le,← poisson_constant hr,
    ENNReal.ofReal_mul (mul_pos hc (by positivity)).le,ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le,← ENNReal.ofReal_rpow_of_pos hb,
    ← timePower,← gamma_inverse ha hb,← ENNReal.ofReal_rpow_of_pos (show 0 < 4*π by positivity),
    ← timePower,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (timePower_finite _ (by positivity)))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [poissonWeight,heat_double_eNorm ht,show -a-1 = -3/2 + -(d:ℝ)/2 by unfold a; ring,
    ← timePower_mul _ _ ht,show -b = -(r^2/4) + -(‖x‖^2/4) by unfold b; ring,expo_add]
  ring

theorem poisson_mass (d : ℕ) (hr : 0 < r) :
    (∫⁻ x, ‖poissonKernel d r x‖ₑ) = 1 := by
  simp_rw [← poisson_mixture hr,heatMix_mass d (poissonWeight_meas _),poissonWeight_mass hr]

theorem poisson_integrable (d : ℕ) (hr : 0 < r) : Integrable (poissonKernel d r) :=
  ⟨(poissonKernel_cont d hr).aestronglyMeasurable,
    show (∫⁻ x, ‖poissonKernel d r x‖ₑ) < ∞ from (poisson_mass d hr).trans_lt ENNReal.one_lt_top⟩

theorem poisson_integral (d : ℕ) (hr : 0 < r) : ∫ x, poissonKernel d r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (poissonKernel_pos hr x).le)
    (poisson_integrable d hr).aestronglyMeasurable]
  simp_rw [← Real.eNorm_of_nonneg (poissonKernel_pos hr _).le,poisson_mass d hr,ENNReal.toReal_one]

end BJ2026
