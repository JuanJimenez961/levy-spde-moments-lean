module

public import BJ2026.Hemisphere
public import BJ2026.RadialWaveTest

/-!
# The normalized weighted ball average and its one-dimensional projection
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped RealInnerProductSpace ComplexConjugate Topology Real
variable {d n : ℕ} {t s a b r : ℝ} {f g : ℝ → ℂ} {φ : 𝓢(Space d,ℂ)}
  {x : Space d} {u : Space d → ℂ} {k : Space d → ℝ}

def ballMean (u : Space d → ℂ) (t : ℝ) :=
  (2 / sphereArea (d+1)) • ∫ y in ball (0:Space d) 1,
    u (t • y) / ((Real.sqrt (1-‖y‖^2) : ℝ) : ℂ)

theorem ballMean_eq (u : Space d → ℂ) (t : ℝ) :
    ballMean u t = (2 / sphereArea (d+1)) •
      ∫ y, u (t • y) * (hemisphereWeight 1 y : ℂ) := by
  rw [ballMean,← integral_indicator measurableSet_ball]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards with y
  simp only [indicator,mem_ball_zero_iff,hemisphereWeight,one_pow,div_eq_mul_inv]
  split <;> simp

theorem ballMean_scale (u : Space (d+1) → ℂ) (ht : 0 < t) :
    t^d • ballMean u t = (2 / sphereArea (d+2)) •
      ∫ x, u x * (hemisphereWeight t x : ℂ) := by
  let v (x : Space (d+1)) := u x * (hemisphereWeight t x : ℂ)
  have h := Measure.integral_comp_smul_of_nonneg volume v t (hR := ht.le)
  rw [finrank_euclideanSpace_fin] at h
  have he : (∫ x, v x) = t^(d+1) • ∫ y, v (t • y) := by
    rw [h,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_smul]
  change _ = (2 / sphereArea (d+2)) • ∫ x, v x
  rw [he,ballMean_eq,smul_comm (t^d)]
  congr 1
  rw [← integral_smul,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp only [v,hemisphere_dilate ht,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,pow_succ]
  have hne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

theorem hemisphere_projection (ht : 0 < t) (i : Fin d) (hf : Continuous f)
    {C : ℝ} (hb : ∀ s, ‖f s‖ ≤ C) :
    (∫ x : Space (d+1), f (x i.succ) * (hemisphereWeight t x : ℂ)) =
      π • ∫ y : Space d in ball 0 t, f (y i) := by
  let v (x : Space (d+1)) := f (x i.succ) * (hemisphereWeight t x : ℂ)
  have hi : Integrable v := by
    apply ((hemisphere_integrable ht).norm.const_mul C).mono'
    · exact ((hf.measurable.comp (PiLp.continuous_apply _ _ i.succ).measurable).mul
        (Complex.continuous_ofReal.measurable.comp (hemisphere_meas t))).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      simp only [v,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have hp := (axisSplit_mp d).symm (axisSplit d)
  have hi' := (hp.integrable_comp_emb (axisSplit d).symm.measurableEmbedding).mpr hi
  simp only [Function.comp_def,Measure.volume_eq_prod] at hi'
  change (∫ x, v x) = _
  rw [← hp.integral_comp (axisSplit d).symm.measurableEmbedding,
    Measure.volume_eq_prod,integral_prod_symm _ hi',
    ← integral_indicator measurableSet_ball,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards with y
  simp only [v,axisSplit_succ,integral_const_mul,
    integral_complex_ofReal,hemisphere_section ht,indicator,Complex.real_smul]
  split <;> simp [mul_comm]

theorem ballMean_one (d : ℕ) (t : ℝ) :
    ballMean (fun _ : Space (d+2) => (1:ℂ)) t = 1 := by
  have he := hemisphere_projection zero_lt_one (0 : Fin (d+1))
    (continuous_const (y := (1:ℂ))) (C := 1) (by simp)
  rw [ballMean_eq,he,setIntegral_const,ball_volume (by omega) zero_le_one,
    one_pow,one_mul,smul_smul,smul_smul,sphereArea_succ (d+1)]
  have hp := ballVolume_pos (d+1)
  rw [show 2 / (2 * π * ballVolume (d+1)) * π * ballVolume (d+1) = 1 by
    field_simp,one_smul]

end BJ2026
