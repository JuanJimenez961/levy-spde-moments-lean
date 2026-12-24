module

public import BJ2026.Dalang
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Bessel majorant and the wave hypotheses of Remark 9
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

open Metric
open scoped Topology


theorem bessel_one_square (w : ℝ) : besselFactor 1 w ^ 2 = (1+w^2)⁻¹ := by
  rw [besselFactor,← Real.rpow_two,← Real.rpow_mul (by positivity),
    show (-1:ℝ)/2*2 = -1 by ring,Real.rpow_neg_one]

theorem wave_increment_small (t w : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    |waveFactor (t+s) w - waveFactor t w| ≤ 1 := by
  by_cases h : w = 0
  · simp [waveFactor,h,abs_of_nonneg hs.1,hs.2]
  rw [waveFactor,waveFactor,ite_eq_right h,ite_eq_right h,← sub_div,abs_div,
    div_le_iff₀ (abs_pos.mpr h),one_mul]
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [add_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

theorem wave_increment_scaled (t w s : ℝ) :
    |(waveFactor (t+s) w - waveFactor t w)*w| ≤ 2 := by
  by_cases h : w = 0
  · simp [h]
  rw [waveFactor,waveFactor,ite_eq_right h,ite_eq_right h,← sub_div,div_mul_cancel₀ _ h]
  exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one ((t+s)*w),Real.abs_sin_le_one (t*w)])

theorem wave_increment (t w : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    |waveFactor (t+s) w - waveFactor t w| ≤ 3 * besselFactor 1 w := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (wave_increment_small t w hs) 2
  have h' := pow_le_pow_left₀ (abs_nonneg _) (wave_increment_scaled t w s) 2
  rw [sq_abs] at h
  rw [sq_abs,mul_pow] at h'
  have hb : 0 ≤ 3 * besselFactor 1 w := by unfold besselFactor; positivity
  rw [← sq_le_sq₀ (abs_nonneg _) hb,sq_abs,mul_pow,bessel_one_square,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add]
  linarith

def waveMajorant (d : ℕ) : Measure (Space d) :=
  (3:ℝ≥0∞) • spatialLaw (fun x => ‖bessel d 1 x‖ₑ)

theorem waveMajorant_rapid (hd : 0 < d) : RapidMeasure (waveMajorant d) :=
  ⟨measurable_const,fun n => (Rapid.weight (bessel_rapid hd zero_lt_one) n).smul_measure
    (by norm_num)⟩

theorem waveMajorant_symbol (x : Space d) :
    measureFT (waveMajorant d) x = (3:ℂ) * besselH d 1 x := by
  have he : measureFT (waveMajorant d) x = (3:ℝ≥0∞).toReal •
      measureFT (spatialLaw (fun x => ‖bessel d 1 x‖ₑ)) x := integral_smul_measure _ _
  rw [he,measureFT_density (bessel_meas _ _) (bessel_nonneg _),bessel_fourier d zero_lt_one]
  norm_num [Complex.real_smul]

theorem waveMajorant_energy (h : Space d → ℂ) :
    spectralPower (waveMajorant d) h =
      (9:ℝ≥0∞) * ∫⁻ u, greenWeight 1 u * symbolDensity h u := by
  rw [spectralPower,power2,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr
  intro u
  rw [waveMajorant_symbol,eNorm_mul,eNorm_mul,ENNReal.rpow_two,mul_pow,mul_pow,
    symbolDensity,ENNReal.rpow_two,← ofReal_norm (besselH d 1 u),← ENNReal.ofReal_pow
      (norm_nonneg _),besselH,Complex.norm_real,Real.norm_eq_abs,sq_abs,bessel_one_square,
      ENNReal.ofReal_inv_of_pos (by positivity),greenWeight,← mul_assoc]
  norm_num [← ofReal_norm]

theorem wave_hypothesis [IsSFiniteKernel G] (hd : 0 < d) (bg : WaveSymbol G)
    (hm : ∀ t, 0 < t → mass G t = ENNReal.ofReal t)
    (hr : ∀ t, 0 < t → RapidMeasure (G t)) (b : Dalang h) : HypothesisB G h := by
  let _ := (waveMajorant_rapid hd).finite
  refine ⟨hr,bg.local b,fun T _ => ⟨_,ENNReal.ofReal_ne_top (r := T),fun t ht =>
    (hm t ht.1).trans_le (ENNReal.ofReal_le_ofReal ht.2)⟩,?_,
    1,zero_lt_one,Kernel.const ℝ (waveMajorant d),inferInstance,
    fun _ _ => waveMajorant_rapid hd,?_,?_⟩
  · intro u
    have hc : Continuous (fun t => waveH d t u) := by
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using
        (waveH_joint d).comp (show Continuous (fun t : ℝ => (t,u)) by fun_prop)
    exact ⟨_,hc.continuousOn,fun t ht => (bg t ht u).symm⟩
  · intro t ht s hs u
    rw [Kernel.const_apply,waveMajorant_symbol,bg t ht,bg _ (by linarith [hs.1]),
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul,besselH,
      Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ besselFactor 1 (angular u) by
        unfold besselFactor; positivity)]
    simpa using wave_increment t (angular u) hs
  · intro T _
    simp only [Kernel.const_apply,lintegral_const,waveMajorant_energy,during_mass]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) b.finite) ENNReal.ofReal_ne_top

theorem wave1_hypothesis {h : Space 1 → ℂ} (b : Dalang h) : HypothesisB waveG1 h :=
  wave_hypothesis (by decide) waveG1_symbol waveG1_mass waveG1_rapid b

theorem wave2_hypothesis {h : Space 2 → ℂ} (b : Dalang h) : HypothesisB waveG2 h :=
  wave_hypothesis (by decide) waveG2_symbol waveG2_mass waveG2_rapid b

theorem wave3_hypothesis {h : Space 3 → ℂ} (b : Dalang h) : HypothesisB waveG3 h :=
  wave_hypothesis (by decide) waveG3_symbol waveG3_mass waveG3_rapid b

end BJ2026
