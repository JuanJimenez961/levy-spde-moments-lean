module

public import BJ2026.DalangPair

/-!
# Exponential decay of the order-two Bessel kernel and integrability at infinity
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

theorem exponent_split (ht : 0 < t) (hx : 1 ≤ ‖x‖) (hy : ‖y‖ ≤ 1/2) :
    expo (-1) t * expo (-(‖x‖^2/4)) t⁻¹ ≤
      expo (-1/2) ‖x‖ * (expo (-(1/2)) t * expo (-(‖y‖^2/4)) t⁻¹) := by
  unfold expo
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  field_simp
  nlinarith [sq_nonneg (2*t-‖x‖),sq_le_sq₀ (norm_nonneg y) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr hy]

theorem bessel_two_decay (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : Space d, 1 ≤ ‖x‖ →
      besselE d 2 x ≤ expo (-1/2) ‖x‖ * C := by
  let w := gammaWeight 1 (1/2)
  have hi : (∫⁻ t, w t ∂dt) ≠ ∞ := by
    rw [show w = _ from rfl,gammaWeight_integral zero_lt_one (by norm_num)]
    exact timePower_finite _ (by norm_num)
  obtain ⟨y,hy,hf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : Space d) (by norm_num : (0:ℝ) < 1/2)).ne'
    (ae_restrict_of_ae (heatMix_finite d (gammaWeight_meas _ _) hi))
  refine ⟨heatMix d w y,hf,fun x hx => ?_⟩
  rw [bessel_two_formula,heatMix,mixture,← lintegral_const_mul' _ _ (expo_fin _ _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [show w t = _ from gammaWeight_one (1/2) t,heat_double_eNorm ht,heat_double_eNorm ht]
  convert mul_le_mul_right (exponent_split ht hx (mem_ball_zero_iff.mp hy).le)
    (timePower (-(d:ℝ)/2) (4*π) * timePower (-(d:ℝ)/2) t) using 1 <;> ring

theorem weighted_exp_bound (n : ℕ) (x : Space d) :
    wt n x * Real.exp (-1/2 * ‖x‖) ≤ 2^n * (n.factorial:ℝ) * Real.exp (1/2) := by
  have h := Real.pow_div_factorial_le_exp ((1+‖x‖)/2) (by positivity) n
  rw [div_pow,div_div] at h
  have e : Real.exp ((1+‖x‖)/2) = Real.exp (1/2) * Real.exp (‖x‖/2) := by
    rw [← Real.exp_add,add_div]
  rw [e,div_le_iff₀ (by positivity)] at h
  rw [wt,show -1/2 * ‖x‖ = -(‖x‖/2) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  convert h using 1
  ring

theorem tempered.exp_tail (hf : tempered f) :
    (∫⁻ x, expo (-1/2) ‖x‖ * ‖f x‖ₑ) ≠ ∞ := by
  obtain ⟨n,hn⟩ := hf.weight
  have hi : Integrable (fun x => Real.exp (-1/2 * ‖x‖) * ‖f x‖) := by
    refine (hn.mul_const (2^n * (n.factorial:ℝ) * Real.exp (1/2))).mono'
      (((measurable_const.mul measurable_id.norm).exp).mul hf.1.norm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div ‖f x‖,le_div_iff₀ (wt_pos _ _)]
    convert mul_le_mul_of_nonneg_left (weighted_exp_bound n x) (norm_nonneg (f x)) using 1
    ring
  refine Eq.trans_ne (lintegral_congr (fun x => ?_)) hi.hasFiniteIntegral.ne
  rw [Real.eNorm_of_nonneg (show 0 ≤ Real.exp (-1/2 * ‖x‖) * ‖f x‖ by positivity),ENNReal.ofReal_mul (Real.exp_pos _).le,ofReal_norm]
  rfl

theorem tempered.bessel_tail (hf : tempered f) :
    (∫⁻ x in (ball 0 1)ᶜ, besselE d 2 x * ‖f x‖ₑ) ≠ ∞ := by
  obtain ⟨C,hC,hc⟩ := bessel_two_decay d
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hf.exp_tail)
  rw [← lintegral_const_mul' _ _ hC]
  refine le_trans ?_ (setLIntegral_le_lintegral (ball 0 1)ᶜ _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  have hx' : 1 ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
  rw [← mul_assoc,mul_comm C]
  exact mul_le_mul_left (hc x hx') _

theorem tempered.dalang_local (hf : tempered f) :
    spatialDalang f ≠ ∞ ↔ (∫⁻ x in ball 0 1, besselE d 2 x * ‖f x‖ₑ) ≠ ∞ := by
  rw [spatialDalang,← lintegral_add_compl _ measurableSet_ball,ENNReal.add_ne_top]
  exact and_iff_left hf.bessel_tail

end BJ2026
