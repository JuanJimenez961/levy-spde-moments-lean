module

public import BJ2026.HeatPower
public import BJ2026.Radial

/-!
# The heat measure and its polynomial moments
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

theorem rapidMeasure_of_pow
    (h : ∀ n : ℕ, (∫⁻ x, ‖x‖ₑ ^ n ∂μ) ≠ ∞) : RapidMeasure μ := by
  have hi (n : ℕ) : Integrable (fun x => ‖x‖^n) μ := by
    refine ⟨(continuous_norm.pow n).aestronglyMeasurable,?_⟩
    simp only [HasFiniteIntegral,Real.eNorm_of_nonneg
      (pow_nonneg (norm_nonneg _) _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    exact (h n).lt_top
  refine ⟨measurable_const,fun n => ?_⟩
  simp only [norm_one,mul_one]
  refine (((hi 0).add (hi n)).const_mul ((2:ℝ)^n)).mono'
    (wt_continuous n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (wt_pos _ _).le]
  simp only [Pi.add_apply,pow_zero,wt]
  rcases le_total ‖x‖ 1 with hx|hx
  · exact (pow_le_pow_left₀ (by positivity) (show 1+‖x‖ ≤ 2 by linarith) n).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  refine (pow_le_pow_left₀ (by positivity) (show 1+‖x‖ ≤ 2*‖x‖ by linarith) n).trans ?_
  rw [mul_pow]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

theorem gaussian_moment (hd : 0 < d) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : Space d => ‖x‖^n * Real.exp (-b * ‖x‖^2)) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => r^n * Real.exp (-b*r^2))]
  simp only [smul_eq_mul,← mul_assoc,← pow_add]
  simpa only [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq hb
    (show -1 < ((Module.finrank ℝ (Space d) - 1 + n : ℕ):ℝ) by
      exact neg_one_lt_zero.trans_le (Nat.cast_nonneg _))

theorem heat_moment (hd : 0 < d) (ht : 0 < t) (n : ℕ) :
    (∫⁻ x, ‖x‖ₑ ^ n * ‖heat d t x‖ₑ) ≠ ∞ := by
  have hi : Integrable (fun x : Space d => ‖x‖^n * heat d t x) := by
    refine ((gaussian_moment hd (show 0 < (2*t)⁻¹ by positivity) n).const_mul
      ((2*π*t)^(-(d:ℝ)/2))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [heat,LevySHE.heat,show -‖x‖^2 / (2*t) = -((2*t)⁻¹)*‖x‖^2 by ring,mul_left_comm]
  simpa only [eNorm_mul,Real.eNorm_of_nonneg (pow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hi.hasFiniteIntegral.ne

theorem heat_rapid (hd : 0 < d) (ht : 0 < t) :
    RapidMeasure (spatialLaw (fun x => ‖heat d t x‖ₑ)) := by
  apply rapidMeasure_of_pow
  intro n
  rw [spatialLaw,lintegral_withDensity_eq_lintegral_mul volume
    (heat_continuous d t).measurable.eNorm (show Measurable (fun x : Space d => ‖x‖ₑ ^ n) from
      measurable_id.eNorm.pow_const n)]
  simp only [Pi.mul_apply,mul_comm _ (‖_‖ₑ ^ n)]
  exact heat_moment hd ht n

theorem heat_dilate (ha : 0 < a) (ht : 0 < t) (x : Space d) :
    heat d (a^2*t) (a • x) = a ^ (-(d:ℝ)) * heat d t x := by
  rw [heat,heat,LevySHE.heat,LevySHE.heat,norm_smul,Real.norm_of_nonneg ha.le,
    show -(a*‖x‖)^2/(2*(a^2*t)) = -‖x‖^2/(2*t) by field_simp,
    show 2*π*(a^2*t) = a^2*(2*π*t) by ring,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_two a,← Real.rpow_mul ha.le,show (2:ℝ)*(-(d:ℝ)/2) = -(d:ℝ) by ring,mul_assoc]

theorem heat_moment_scale (d : ℕ) (ht : 0 < t) (n : ℕ) :
    (∫⁻ x, ‖x‖ₑ ^ n * ‖heat d t x‖ₑ) =
      ENNReal.ofReal t ^ ((n:ℝ)/2) * ∫⁻ x, ‖x‖ₑ ^ n * ‖heat d 1 x‖ₑ := by
  let r := t ^ (1/2:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he (x : Space d) : heat d t (r • x) = r ^ (-(d:ℝ)) * heat d 1 x := by
    have e := heat_dilate hr zero_lt_one x
    rw [mul_one,show r^2 = t by
      rw [← Real.rpow_two,show r = _ from rfl,← Real.rpow_mul ht.le]
      norm_num] at e
    exact e
  have hm : Measurable (fun x : Space d => ‖x‖ₑ ^ n * ‖heat d t x‖ₑ) :=
    (measurable_id.eNorm.pow_const n).mul (heat_continuous d t).measurable.eNorm
  rw [spatial_dilate hm hr,← lintegral_const_mul'
    _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  rw [he,eNorm_mul,Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _),
    ← ENNReal.ofReal_rpow_of_pos hr,← ofReal_norm (x := r • x),norm_smul,
    Real.norm_of_nonneg hr.le,ENNReal.ofReal_mul hr.le,ofReal_norm,mul_pow,
    ← ENNReal.rpow_natCast]
  have hcancel : ENNReal.ofReal r ^ (d:ℝ) * ENNReal.ofReal r ^ (-(d:ℝ)) = 1 := by
    rw [← ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top,add_neg_cancel,
      ENNReal.rpow_zero]
  have hrn : ENNReal.ofReal r ^ (n:ℝ) = ENNReal.ofReal t ^ ((n:ℝ)/2) := by
    rw [show r = t^(1/2:ℝ) from rfl,← ENNReal.ofReal_rpow_of_pos ht,← ENNReal.rpow_mul]
    ring_nf
  rw [hrn]
  calc
    _ = (ENNReal.ofReal r ^ (d:ℝ) * ENNReal.ofReal r ^ (-(d:ℝ))) *
        (ENNReal.ofReal t ^ ((n:ℝ)/2) * (‖x‖ₑ ^ n * ‖heat d 1 x‖ₑ)) := by ring
    _ = _ := by rw [hcancel,one_mul]

end BJ2026
