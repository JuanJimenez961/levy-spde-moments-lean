module

public import BJ2026.HeatMeasure

/-!
# Example 8. Spectral measure of the heat power kernel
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

theorem gaussian_integrable (d : ℕ) (hb : 0 < b) :
    Integrable (fun x : Space d => Real.exp (-b * ‖x‖^2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

theorem heatH_integrable (d : ℕ) (ht : 0 < t) :
    Integrable (fun x : Space d => heatFactor t (angular x)) := by
  refine (gaussian_integrable d (show 0 < t*(2*π)^2/2 by positivity)).congr
    (ae_of_all _ fun x => ?_)
  dsimp only [heatFactor,angular]
  congr 1
  ring

theorem heatH_energy (d : ℕ) (ht : 0 < t) : power2 volume (heatH d t) ≠ ∞ := by
  have he := (heatH_integrable d (show 0 < 2*t by positivity)).hasFiniteIntegral.ne
  simpa only [power2,← heatH_sq,Real.eNorm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two] using he

def heatPowerDensity (d : ℕ) (t p : ℝ) (x : Space d) :=
  (heatPowerScale d t p).toReal * heatFactor (2*t) (angular x)

def heatPowerSpectrum (d : ℕ) (t p : ℝ) :=
  spatialLaw (fun x => ENNReal.ofReal (heatPowerDensity d t p x))

theorem heatPowerDensity_meas (d : ℕ) (t p : ℝ) : Measurable (heatPowerDensity d t p) := by
  unfold heatPowerDensity heatFactor angular
  fun_prop

theorem heatPowerDensity_pos (t p : ℝ) (x : Space d) : 0 ≤ heatPowerDensity d t p x :=
  mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

theorem heatPowerSpectrum_finite (d : ℕ) (ht : 0 < t) (p : ℝ) :
    IsFiniteMeasure (heatPowerSpectrum d t p) := by
  have h : Integrable (heatPowerDensity d t p) := (heatH_integrable d (show 0 < 2*t by positivity)).const_mul
    (heatPowerScale d t p).toReal
  refine ⟨?_⟩
  rw [heatPowerSpectrum,spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (heatPowerDensity_pos t p))]
  exact ENNReal.ofReal_lt_top

theorem heat_powerKernel_real (ht : 0 < t) (hp : 0 < p) (y : Space d) :
    (powerKernel (heat d t) p y).toReal = (heatPowerScale d t p).toReal * heat d (2*t) y := by
  rw [heat_powerKernel ht hp,ENNReal.toReal_mul,
    Real.eNorm_of_nonneg (heat_pos (by positivity) _).le,
    ENNReal.toReal_ofReal (heat_pos (by positivity) _).le]

theorem heat_A3 (d : ℕ) (ht : 0 < t) (hp : 0 < p) :
    A3 (heat d t) p (heatPowerSpectrum d t p) := by
  let _ := heatPowerSpectrum_finite d ht p
  refine ⟨ae_of_all _ (fun x => ?_),?_,inferInstance,fun φ => ?_⟩
  · rw [heat_powerKernel ht hp]
    exact ENNReal.mul_ne_top (heatPowerScale_finite d ht hp) eNorm_ne_top
  · simp_rw [heat_powerKernel_real ht hp]
    exact tempered_integrable (measurable_const.mul (heat_continuous _ _).measurable)
      ((heat_integrable d (by positivity)).const_mul _)
  · have he := (heat_spectral d (show 0 < 2*t by positivity)).eq.test φ
    rw [heatPowerSpectrum,spatialLaw,integral_withDensity_eq_integral_toReal_smul
      (heatPowerDensity_meas d t p).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [heat_powerKernel_real ht hp,Complex.ofReal_mul,
      ENNReal.toReal_ofReal (heatPowerDensity_pos _ _ _),Complex.real_smul,heatPowerDensity,
      Complex.ofReal_mul]
    refine Eq.trans (b := ((heatPowerScale d t p).toReal : ℂ) *
      ∫ r, 𝓕 φ r * (heat d (2*t) r : ℂ)) ?_ ?_
    · rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
    · rw [he,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold heatH
      ring

end BJ2026
