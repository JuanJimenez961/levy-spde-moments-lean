module

public import BJ2026.LaplaceLag
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Laplace integrals of the wave multiplier, including frequency zero
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {β : ℝ}

theorem laplace_cos (hb : 0 < β) (w : ℝ) :
    Integrable (fun t => Real.exp (-β*t) * Real.cos (w*t)) dt ∧
    (∫ t, Real.exp (-β*t) * Real.cos (w*t) ∂dt) = β / (β^2+w^2) := by
  let a : ℂ := -β + w * Complex.I
  have ha : a.re < 0 := by simp [a,hb]
  have hi : Integrable (fun t : ℝ => Complex.exp (a*t)) dt := integrableOn_exp_mul_complex_Ioi ha _
  have he : (fun t => Real.exp (-β*t) * Real.cos (w*t)) =
      fun t : ℝ => (Complex.exp (a*t)).re := by
    funext t
    rw [Complex.exp_re]
    simp [a]
  rw [he]
  refine ⟨hi.re,?_⟩
  have h := integral_re hi
  simp only [RCLike.re_to_complex] at h
  rw [h,dt,integral_exp_mul_complex_Ioi ha]
  simp [Complex.div_re,a,Complex.normSq_apply,sq]

theorem laplace_time_sq (hb : 0 < β) :
    (∫ t, t^2 * Real.exp (-β*t) ∂dt) = 2 / β^3 := by
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (by norm_num) (by norm_num) hb
  have hg : Real.Gamma (2+1) = 2 := by
    simpa using Real.Gamma_nat_eq_factorial 2
  rw [one_div_one,div_one,div_one,hg,Real.rpow_neg hb.le] at hi
  norm_num [Real.rpow_two,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast_mul] at hi
  simpa [dt,div_eq_mul_inv,mul_comm,Real.rpow_ofNat] using hi

def waveFactor (t w : ℝ) := if w = 0 then t else Real.sin (t*w)/w

theorem waveFactor_sinc (t w : ℝ) : waveFactor t w = t * Real.sinc (t*w) := by
  by_cases hw : w = 0
  · simp [waveFactor,hw]
  by_cases ht : t = 0
  · simp [waveFactor,ht]
  rw [waveFactor,ite_eq_right hw,Real.sinc_of_ne_zero (mul_ne_zero ht hw)]
  field_simp

theorem laplace_wave (hb : 0 < β) (w : ℝ) :
    (∫ t, Real.exp (-β*t) * waveFactor t w ^ 2 ∂dt) =
      (2*β)⁻¹ * (β^2/4 + w^2)⁻¹ := by
  by_cases hw : w = 0
  · subst w
    simp only [waveFactor,ite_true,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    simp_rw [mul_comm (Real.exp _)]
    rw [laplace_time_sq hb]
    field_simp
    ring
  have he : (fun t => Real.exp (-β*t) * waveFactor t w ^ 2) =
      (fun t => (Real.exp (-β*t) - Real.exp (-β*t) * Real.cos (2*w*t)) / (2*w^2)) := by
    funext t
    rw [waveFactor,ite_eq_right hw,div_pow,Real.sin_sq_eq_half_sub,show 2*(t*w) = 2*w*t by ring]
    ring
  have hi : Integrable (fun t => Real.exp (-β*t)) dt :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) _
  have hc := laplace_cos hb (2*w)
  rw [he,integral_div,integral_sub hi hc.1,hc.2,dt,integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
  simp only [mul_zero,Real.exp_zero]
  have h₁ : 0 < β^2 + (2*w)^2 := by positivity
  have h₂ : 0 < β^2/4+w^2 := by positivity
  field_simp
  ring

theorem laplace_wave_en (hb : 0 < β) (w : ℝ) :
    laplace dt β (fun t => ‖(waveFactor t w : ℂ)‖ₑ ^ (2:ℝ)) =
    ENNReal.ofReal ((2*β)⁻¹ * (β^2/4+w^2)⁻¹) := by
  have hi : Integrable (fun t => Real.exp (-β*t) * waveFactor t w ^ 2) dt := by
    by_contra hn
    have h := laplace_wave hb w
    rw [integral_undef hn] at h
    exact (ne_of_gt (show 0 < (2*β)⁻¹ * (β^2/4+w^2)⁻¹ by positivity)) h.symm
  rw [← laplace_wave hb w,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  apply lintegral_congr
  intro t
  dsimp only
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.rpow_two,← ofReal_norm,Complex.norm_real,
    Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  rfl

end BJ2026
