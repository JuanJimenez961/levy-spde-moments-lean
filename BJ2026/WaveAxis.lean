module

public import BJ2026.WaveMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Reduction of the wave transform to a one-dimensional integral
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

open scoped InnerProductSpace

def axisFreq (i : Fin d) (u : Space d) : Space d := EuclideanSpace.single i (-‖u‖)

theorem axisFreq_norm (i : Fin d) (u : Space d) : ‖axisFreq i u‖ = ‖u‖ := by
  simp [axisFreq,EuclideanSpace.single]

def harmonic (w z : ℝ) := Complex.exp (((z*w : ℝ) : ℂ) * Complex.I)

theorem harmonic_norm (w z : ℝ) : ‖harmonic w z‖ = 1 := by
  simp [harmonic,Complex.norm_exp]

theorem axis_phase (i : Fin d) (u x : Space d) :
    phase x (axisFreq i u) = harmonic (angular u) (x i) := by
  rw [phase,axisFreq,EuclideanSpace.inner_single_right,Real.fourierChar_apply,
    harmonic,angular]
  simp only [conj_trivial]
  congr 3
  ring

theorem radial_transform (k : Space d → ℝ) (hk : ∀ x y, ‖x‖ = ‖y‖ → k x = k y)
    (i : Fin d) (u : Space d) :
    𝓕 (complexify k) u = ∫ x, harmonic (angular u) (x i) * (k x : ℂ) := by
  let ρ := (ℝ ∙ (u - axisFreq i u))ᗮ.reflection
  have he : ρ u = axisFreq i u := Submodule.reflection_sub (axisFreq_norm i u).symm
  rw [← massFT_volume,massFT,← ρ.measurePreserving.integral_comp
    ρ.toHomeomorph.measurableEmbedding (fun x => harmonic (angular u) (x i) * (k x : ℂ))]
  apply integral_congr_ae
  filter_upwards with x
  rw [← axis_phase,← he,hk (ρ x) x (ρ.norm_map _),phase,phase,ρ.inner_map_map]
  rfl

theorem harmonic_interval (ht : 0 < t) (w : ℝ) :
    (∫ x in Ioo (-t) t, harmonic w x) = 2 * (waveFactor t w : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
  by_cases hw : w = 0
  · simp [harmonic,hw,waveFactor,intervalIntegral.integral_const,Complex.real_smul]
    ring
  have e := intervalIntegral.integral_comp_mul_right (a := -t) (b := t)
    (fun y : ℝ => Complex.exp ((y:ℂ) * Complex.I)) hw
  rw [neg_mul,integral_exp_mul_I_eq_sinc,Complex.real_smul] at e
  rw [waveFactor_sinc]
  refine e.trans ?_
  push_cast
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  field_simp

theorem harmonic_greenOne (ht : 0 < t) (w : ℝ) :
    (∫ x : ℝ, harmonic w x *
      ((if |x| < t then (1:ℝ)/2 else 0 : ℝ) : ℂ)) = (waveFactor t w : ℂ) := by
  have h (x : ℝ) : harmonic w x * ((if |x| < t then (1:ℝ)/2 else 0 : ℝ) : ℂ) =
      (Ioo (-t) t).indicator (harmonic w) x * (1/2:ℂ) := by
    by_cases h : -t < x ∧ x < t <;> simp [indicator,abs_lt,h]
  simp_rw [h]
  rw [integral_mul_const,integral_indicator measurableSet_Ioo,harmonic_interval ht]
  ring

theorem axis_value (z : ℝ) : WavePLC.axis z 0 = z := rfl

theorem axis_integral (F : Space 1 → ℂ) :
    (∫ x, F (WavePLC.axis x)) = ∫ y, F y :=
  WavePLC.axis.measurePreserving.integral_comp WavePLC.axis.toHomeomorph.measurableEmbedding F

theorem greenOne_meas (t : ℝ) : Measurable (WavePLC.greenOne t) := by
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using
    greenOne_joint.comp (show Measurable (fun x : Space 1 => (t,x)) from measurable_prodMk_left)

theorem greenOne_transform (ht : 0 < t) (u : Space 1) :
    𝓕 (complexify (WavePLC.greenOne t)) u = (waveFactor t (angular u) : ℂ) := by
  have hr (x y : Space 1) (he : ‖x‖ = ‖y‖) : WavePLC.greenOne t x = WavePLC.greenOne t y := by
    simp only [WavePLC.greenOne,he]
  rw [radial_transform _ hr 0,← axis_integral]
  simp only [WavePLC.greenOne,WavePLC.axis.norm_map,Real.norm_eq_abs,axis_value]
  exact harmonic_greenOne ht _

theorem waveG1_symbol : WaveSymbol waveG1 := by
  intro t ht u
  rw [waveG1_apply ht,measureFT_density (greenOne_meas t) (greenOne_nonneg t)]
  exact greenOne_transform ht u

end BJ2026
