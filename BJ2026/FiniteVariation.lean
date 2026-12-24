module

public import BJ2026.GammaTransform
public import LevyIntegration.Law.Exponent
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The characteristic exponent for a Lévy measure with finite first absolute moment
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

variable {ν : Measure ℝ} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ξ : Noise d P}

def rawExponent (ν : Measure ℝ) (u : ℝ) :=
  ∫ x, LevyIntegration.phase u x - 1 ∂ν

theorem first_integrable (hi : markMoment ν 1 ≠ ∞) : Integrable id ν := by
  refine ⟨measurable_id.aestronglyMeasurable,?_⟩
  simpa only [markMoment,moment,ENNReal.rpow_one,HasFiniteIntegral,lt_top_iff_ne_top] using hi

theorem rawExponent_integrable (hi : Integrable id ν) (u : ℝ) :
    Integrable (fun x => LevyIntegration.phase u x - 1) ν := by
  refine (hi.norm.mul_const ‖u‖).mono'
    ((LevyIntegration.phase_continuous u).sub continuous_const).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [LevyIntegration.phase,mul_comm _ I,id_eq,← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem phase_derivative (x u : ℝ) :
    HasDerivAt (fun r => LevyIntegration.phase r x - 1)
      (LevyIntegration.phase u x * ((x:ℂ) * I)) u := by
  simpa only [LevyIntegration.phase,id_eq,mul_one] using
    ((((hasDerivAt_id u).const_mul x).ofReal_comp.mul_const I).cexp.sub_const 1)

theorem rawExponent_deriv (hi : Integrable id ν) (u : ℝ) :
    HasDerivAt (rawExponent ν)
      (∫ x, LevyIntegration.phase u x * ((x:ℂ) * I) ∂ν) u := by
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => LevyIntegration.phase r x - 1)
    (F' := fun r x => LevyIntegration.phase r x * ((x:ℂ) * I))
    (μ := ν) (x₀ := u) (s := univ) univ_mem
    (Eventually.of_forall fun r => (rawExponent_integrable hi r).aestronglyMeasurable)
    (rawExponent_integrable hi u)
    ((LevyIntegration.phase_continuous u).mul
      (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x r _ => by simp)
    hi.norm (ae_of_all _ fun x r _ => phase_derivative x r)
  exact hh.2

theorem centered_exponent (hw : ξ.White) (hi : Integrable id ξ.ν) (u : ℝ) :
    ξ.exponent u = rawExponent ξ.ν u - (↑((∫ z, z ∂ξ.ν) * u) : ℂ) * I := by
  let B := {z : ℝ | 1 < |z|}
  have hb : MeasurableSet B := measurableSet_lt measurable_const (continuous_abs.measurable)
  have hi' : Integrable (fun z => χ z) ξ.ν := by
    apply hi.mono measurable_χ.aestronglyMeasurable
    filter_upwards with z
    simp only [χ,id_eq]
    split <;> simp
  have hm : (∫ z in B, z ∂ξ.ν) + (∫ z, χ z ∂ξ.ν) = ∫ z, z ∂ξ.ν := by
    have hB : Integrable (B.indicator (fun z => z)) ξ.ν := hi.indicator hb
    rw [← integral_indicator hb,← integral_add hB hi']
    apply integral_congr_ae
    filter_upwards with x
    simp only [B,indicator,mem_ofPred_eq,χ,lt_iff_not_ge]
    split <;> simp_all
  have hm' : (∫ z, (↑(χ z * u) : ℂ) * I ∂ξ.ν) = (↑((∫ z, χ z ∂ξ.ν) * u) : ℂ) * I := by
    rw [integral_mul_const,integral_complex_ofReal,integral_mul_const]
  rw [Noise.exponent,hw.centered,← hm,rawExponent]
  unfold jumpTerm
  have hi'' : Integrable (fun z => (↑(χ z * u) : ℂ) * I) ξ.ν := (hi'.mul_const u).ofReal.mul_const I
  rw [integral_sub (rawExponent_integrable hi u) hi'',hm']
  push_cast
  unfold B
  ring

end BJ2026
