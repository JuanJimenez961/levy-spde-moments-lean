module

public import BJ2026.RadialGrowth
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Smoothness of the sine propagator at the origin in every dimension
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

open scoped ContDiff
open FormalMultilinearSeries

def sincCoefficient (n : ℕ) : ℝ := (-1)^n / ↑(2*n+1).factorial

theorem sinc_radius : (ofScalars ℝ sincCoefficient).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial (r:ℝ))
  rw [ofScalars_norm,sincCoefficient,norm_div,norm_pow,norm_neg,norm_one,one_pow,
    Real.norm_of_nonneg (Nat.cast_nonneg _),one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega : n ≤ 2*n+1))

theorem sincSeries_smooth : ContDiff ℝ ∞ (ofScalarsSum sincCoefficient : ℝ → ℝ) := by
  have hp : 0 < (ofScalars ℝ sincCoefficient).radius := by simp [sinc_radius]
  rw [contDiff_iff_contDiffAt]
  intro x
  apply AnalyticAt.contDiffAt
  exact ((ofScalars ℝ sincCoefficient).hasFPowerSeriesOnBall hp).analyticAt_of_mem
    (by rw [sinc_radius]; exact edist_lt_top _ _)

theorem sincSeries_sq (r : ℝ) :
    ofScalarsSum sincCoefficient (r^2) = Real.sinc r := by
  by_cases hr : r = 0
  · simp [hr,ofScalarsSum_zero,sincCoefficient]
  rw [ofScalars_sum_eq,Real.sinc_of_ne_zero hr]
  exact HasSum.tsum_eq (((Real.hasSum_sin r).div_const r).congr_fun fun n => by
    rw [sincCoefficient,smul_eq_mul,← pow_mul,pow_succ]
    field_simp)

theorem radial_sinc_smooth (d : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : Space d => Real.sinc (a*‖x‖)) := by
  have he : (fun x : Space d => Real.sinc (a*‖x‖)) =
      ofScalarsSum sincCoefficient ∘ (fun x : Space d => a^2*‖x‖^2) := by
    funext x
    rw [Function.comp_apply,← mul_pow,sincSeries_sq]
  rw [he]
  exact sincSeries_smooth.comp (contDiff_const.mul
    (Function.hasTemperateGrowth_norm_sq (Space d)).1)

end BJ2026
