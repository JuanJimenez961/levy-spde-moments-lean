module

public import BJ2026.SpatialRepresentative
public import BJ2026.RieszSpectrum
public import BJ2026.KernelSemigroup

/-!
# Spatial representatives in Examples 3–5
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {a b r s t x u : ℝ} {d : ℕ}

open Metric

theorem heat_A2 (d : ℕ) (ha : 0 < a) :
    A2 (heat d (a/2)) (heatH d (a/2)) (heat d a) := by
  refine ⟨fun x => (heat_pos (half_pos ha) x).le,heat_even _ _,fun x => ?_,
    fun _ _ => (heat_continuous _ _).continuousAt,fun _ _ => (heat_continuous _ _).continuousAt,
    heat_even _ _⟩
  rw [onPositiveAxis,heatH,Complex.norm_real,heatFactor,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem riesz_cont {y : Space d} (a : ℝ) (hy : y ≠ 0) : ContinuousAt (riesz d a) y :=
  continuousAt_const.mul (continuousAt_id.norm.rpow_const (.inl (norm_ne_zero_iff.mpr hy)))

theorem riesz_A2 (ha : 0 < a) (hd : a < d) :
    A2 (riesz d (a/2)) (rieszH d (a/2)) (riesz d a) := by
  refine ⟨riesz_nonneg (half_pos ha) (by linarith),riesz_even _ _,fun x => ?_,
    fun _ => riesz_cont _,fun _ => riesz_cont _,riesz_even _ _⟩
  rw [onPositiveAxis,rieszH,Complex.norm_real,rieszFactor,
    Real.norm_of_nonneg (Real.rpow_nonneg (angular_nonneg _) _)]

theorem heat_radial {y z : Space d} (ht : 0 < t) (hyz : ‖y‖ ≤ ‖z‖) :
    ‖heat d t z‖ₑ ≤ ‖heat d t y‖ₑ := by
  rw [Real.eNorm_of_nonneg (heat_pos ht _).le,Real.eNorm_of_nonneg (heat_pos ht _).le]
  unfold heat LevySHE.heat
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) hyz _)) (by positivity))) (by positivity))

theorem besselE_radial {y z : Space d} (a : ℝ) (hyz : ‖y‖ ≤ ‖z‖) :
    besselE d a z ≤ besselE d a y := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  exact mul_le_mul_right (heat_radial (by positivity : 0 < 2*t) hyz) _

theorem besselE_off_origin {z : Space d} (ha : 0 < a) (hz : z ≠ 0) :
    ∃ y : Space d, ‖y‖ < ‖z‖ ∧ besselE d a y ≠ ∞ := by
  obtain ⟨y,hy,hf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : Space d) (norm_pos_iff.mpr hz)).ne'
    (ae_restrict_of_ae (besselE_finite d ha))
  exact ⟨y,by simpa only [mem_ball,dist_zero_right] using hy,hf⟩

theorem besselE_cont {z : Space d} (ha : 0 < a) (hz : z ≠ 0) :
    ContinuousAt (besselE d a) z := by
  obtain ⟨y,hy,hf⟩ := besselE_off_origin ha hz
  let F (x : Space d) (t : ℝ) := gammaWeight (a/2) 1 t * ‖heat d (2*t) x‖ₑ
  have hm (x : Space d) : Measurable (F x) :=
    (gammaWeight_meas _ _).mul ((heat_double_joint d).comp measurable_prodMk_right).eNorm
  refine tendsto_lintegral_filter_of_dominated_convergence (F := F) (f := F z)
    (F y) (Eventually.of_forall hm) ?_ hf ?_
  · filter_upwards [continuousAt_id.norm.eventually_const_lt hy] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    exact mul_le_mul_right (heat_radial (by positivity : 0 < 2*t) hx.le) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    exact (ENNReal.tendsto_mul (.inr (eNorm_ne_top)) (.inr (gammaWeight_finite
      (half_pos ha) 1 ht))).comp (tendsto_const_nhds.prodMk_nhds
        ((heat_continuous d (2*t)).tendsto z).eNorm)

theorem bessel_cont {z : Space d} (ha : 0 < a) (hz : z ≠ 0) :
    ContinuousAt (bessel d a) z := by
  obtain ⟨y,hy,hf⟩ := besselE_off_origin ha hz
  exact (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top hf (besselE_radial a hy.le))).comp
    (besselE_cont ha hz)

theorem bessel_A2 (d : ℕ) (ha : 0 < a) :
    A2 (bessel d (a/2)) (besselH d (a/2)) (bessel d a) := by
  refine ⟨bessel_nonneg _,bessel_even _ _,fun x => ?_,fun _ => bessel_cont (half_pos ha),
    fun _ => bessel_cont ha,bessel_even _ _⟩
  rw [onPositiveAxis,besselH,Complex.norm_real,besselFactor,Real.norm_of_nonneg (by positivity)]

end BJ2026
