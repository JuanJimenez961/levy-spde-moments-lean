module

public import BJ2026.AxisBall

/-!
# The singular density from projecting the two hemispheres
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

open WavePLC

def hemisphereWeight (t : ℝ) (x : Space d) : ℝ :=
  if ‖x‖ < t then (Real.sqrt (t^2-‖x‖^2))⁻¹ else 0

theorem hemisphere_meas (t : ℝ) : Measurable (hemisphereWeight (d := d) t) :=
  Measurable.ite (measurableSet_lt measurable_id.norm measurable_const)
    (by fun_prop) measurable_const

theorem hemisphere_nonneg (t : ℝ) (x : Space d) : 0 ≤ hemisphereWeight t x := by
  unfold hemisphereWeight
  split <;> positivity

theorem hemisphere_radial (t : ℝ) (x y : Space d) (h : ‖x‖ = ‖y‖) :
    hemisphereWeight t x = hemisphereWeight t y := by simp only [hemisphereWeight,h]

theorem hemisphere_split (ht : 0 < t) (s : ℝ) (y : Space d) :
    hemisphereWeight t ((axisSplit d).symm (s,y)) = 2*π * greenTwo t (plane (‖y‖,s)) := by
  have h : ‖(axisSplit d).symm (s,y)‖ < t ↔ ‖plane (‖y‖,s)‖ < t := by
    rw [← mem_ball_zero_iff,axisSplit_ball ht,plane_inside ht,add_comm]
  simp only [hemisphereWeight,h,axisSplit_inv_norm,greenTwo,plane_norm,add_comm (s^2)]
  split
  · rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  · rw [mul_zero]

theorem hemisphere_section (ht : 0 < t) (y : Space d) :
    (∫ s : ℝ, hemisphereWeight t ((axisSplit d).symm (s,y))) =
      (ball 0 t).indicator (fun _ => π) y := by
  simp_rw [hemisphere_split ht]
  rw [integral_const_mul,vertical_slice ht,planeCenter_eq,abs_of_nonneg (norm_nonneg _)]
  simp only [indicator,mem_ball_zero_iff]
  split <;> ring

theorem hemisphere_section_integrable (ht : 0 < t) (y : Space d) :
    Integrable (fun s : ℝ => hemisphereWeight t ((axisSplit d).symm (s,y))) := by
  by_cases hy : y ∈ ball 0 t
  · by_contra hh
    have he := integral_undef hh
    rw [hemisphere_section ht,indicator_of_mem hy] at he
    exact Real.pi_ne_zero he
  have h (s : ℝ) : t ≤ ‖(axisSplit d).symm (s,y)‖ := by
    rw [← not_lt,← mem_ball_zero_iff,axisSplit_ball ht]
    rw [mem_ball_zero_iff,not_lt] at hy
    exact not_lt.mpr ((pow_le_pow_left₀ ht.le hy 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
  simp only [hemisphereWeight,ite_eq_right (not_lt.mpr (h _))]
  exact integrable_zero _ _ _

theorem hemisphere_integrable (ht : 0 < t) :
    Integrable (hemisphereWeight (d := d+1) t) := by
  have hp := (axisSplit_mp d).symm (axisSplit d)
  rw [← hp.integrable_comp_emb (axisSplit d).symm.measurableEmbedding,Measure.volume_eq_prod]
  have hm := (hemisphere_meas t).comp (axisSplit d).symm.measurable
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (hemisphere_section_integrable ht),?_⟩
  simp only [Function.comp_apply,Real.norm_of_nonneg (hemisphere_nonneg _ _),
    hemisphere_section ht]
  exact (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

theorem hemisphere_dilate (ht : 0 < t) (x : Space d) :
    hemisphereWeight t (t • x) = t⁻¹ * hemisphereWeight 1 x := by
  simp only [hemisphereWeight,norm_smul,Real.norm_of_nonneg ht.le,mul_lt_iff_lt_one_right ht,
    mul_pow,one_pow,show t^2-t^2*‖x‖^2 = t^2*(1-‖x‖^2) by ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le,mul_inv,mul_ite,mul_zero]

end BJ2026
