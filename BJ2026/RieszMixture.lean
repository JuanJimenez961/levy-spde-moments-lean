module

public import BJ2026.GammaInverse

/-!
# Examples 4 and 5. The Riesz constant and the value of the Bessel kernel at zero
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

theorem riesz_normalization (d : ℕ) (a : ℝ) (hu : 0 < u) :
    (Real.Gamma (a/2))⁻¹ * (4*π)^(-(d:ℝ)/2) *
      (Real.Gamma ((d-a)/2) * (u^2/4)^(-((d-a)/2))) =
    rieszScale d a * u^(a-d) := by
  have h₁ : (4*π)^(-(d:ℝ)/2) = ((2:ℝ)^(-(d:ℝ))) * (π^((d:ℝ)/2))⁻¹ := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le,show (4:ℝ) = 2^(2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num),show (2:ℝ)*(-(d:ℝ)/2) = -(d:ℝ) by ring,
      neg_div,Real.rpow_neg Real.pi_pos.le]
  have h₂ : (u^2/4)^(-((d-a)/2)) = u^(a-d) / (2:ℝ)^(a-d) := by
    rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_two,
      show (4:ℝ) = 2^(2:ℝ) by norm_num,← Real.rpow_mul hu.le,
      ← Real.rpow_mul (by norm_num),show 2*(-((d-a)/2)) = a-d by ring]
  rw [h₁,h₂,rieszScale,Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  have h : (2:ℝ)^(d:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem riesz_mixture (ha : 0 < a) (hd : a < d) (hx : x ≠ 0) :
    heatMix d (gammaWeight (a/2) 0) x = ‖riesz d a x‖ₑ := by
  have h := norm_pos_iff.mpr hx
  have hr : 0 < ((d:ℝ)-a)/2 := by linarith
  have hu : 0 < ‖x‖^2/4 := by positivity
  rw [mixture_formula d ha]
  simp_rw [neg_zero,expo_zero,mul_one,show (a-d)/2 = -((d-a)/2) by ring]
  rw [gamma_inverse hr hu,mixConstant,timePower,ENNReal.ofReal_rpow_of_pos (by positivity),
    timePower,ENNReal.ofReal_rpow_of_pos hu,← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),riesz_normalization d a h,
    Real.eNorm_of_nonneg (riesz_nonneg ha hd x)]
  rfl

theorem timePower_interval_iff_at (a : ℝ) (ht : 0 < t) :
    (∫⁻ s, timePower a s ∂during t) ≠ ∞ ↔ -1 < a := by
  have he : ∀ᵐ x ∂during t, timePower a x = ‖x^a‖ₑ := by
    filter_upwards [during_mem t] with x hx
    rw [timePower,ENNReal.ofReal_rpow_of_pos hx.1,
      Real.eNorm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  have h : Measurable (fun x : ℝ => x ^ a) := measurable_id.pow_const _
  rw [lintegral_congr_ae he,← intervalIntegral.integrableOn_Ioo_rpow_iff ht]
  simp only [IntegrableOn,Integrable,h.aestronglyMeasurable,true_and,HasFiniteIntegral,
    during,lt_top_iff_ne_top]

theorem timePower_interval_iff (a : ℝ) :
    (∫⁻ s, timePower a s ∂during 1) ≠ ∞ ↔ -1 < a :=
  timePower_interval_iff_at a zero_lt_one

theorem laplace_timePower_iff (a : ℝ) (hb : 0 < b) :
    laplace dt b (timePower (a-1)) ≠ ∞ ↔ 0 < a := by
  constructor
  · intro hf
    have h : (∫⁻ t, timePower (a-1) t ∂during 1) ≠ ∞ := by
      apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (expo_fin b 1) hf)
      rw [laplace,← lintegral_const_mul' _ _ (expo_fin _ _)]
      refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' (during_le 1) le_rfl)
      filter_upwards [during_mem 1] with t ht
      calc
        _ = expo b t * (expo (-b) t * timePower (a-1) t) := by
          rw [← mul_assoc,mul_comm (expo b t),expo_cancel,one_mul]
        _ ≤ _ := mul_le_mul_left (expo_mono hb.le ht.2.le) _
    linarith [(timePower_interval_iff _).mp h]
  · intro ha
    rw [gamma_laplace ha hb]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (timePower_finite _ hb)

theorem bessel_origin (d : ℕ) (ha : 0 < a) : besselE d a 0 ≠ ∞ ↔ (d:ℝ) < a := by
  have he : besselE d a 0 =
      mixConstant d a * laplace dt 1 (timePower ((a-d)/2-1)) := by
    rw [besselE,mixture_formula d ha,laplace]
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
      neg_zero,expo_zero,mul_one,mul_comm (timePower _ _)]
  rw [he]
  have h : ∀ y, mixConstant d a * y ≠ ∞ ↔ y ≠ ∞ := fun y =>
    ⟨fun hn hy => hn (by rw [hy,ENNReal.mul_top (mixConstant_ne _ _)]),
      ENNReal.mul_ne_top (mixConstant_finite d ha)⟩
  rw [h,laplace_timePower_iff _ zero_lt_one]
  constructor <;> intro h' <;> linarith

end BJ2026
