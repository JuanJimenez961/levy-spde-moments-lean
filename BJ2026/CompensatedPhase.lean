module

public import BJ2026.FiniteVariation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The second order remainder in the characteristic function of the compensated integral
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Complex
variable {u x y t : ℝ}

def compensatedTerm (u x : ℝ) := LevyIntegration.phase u x - 1 - (↑(x*u) : ℂ) * I

def phaseSlope (u x y t : ℝ) :=
  (LevyIntegration.phase u (y+t*(x-y)) - 1) * (↑((x-y)*u) * I)

theorem phaseSlope_deriv (u x y t : ℝ) :
    HasDerivAt (fun s => compensatedTerm u (y+s*(x-y))) (phaseSlope u x y t) t := by
  have h := (((((hasDerivAt_id' t).mul_const (x-y)).const_add y).mul_const u).ofReal_comp.mul_const I)
  simp only [one_mul] at h
  simpa only [compensatedTerm,LevyIntegration.phase,phaseSlope,sub_mul,one_mul] using!
    ((h.cexp.sub_const 1).sub h)

theorem compensatedTerm_sub (u x y : ℝ) :
    compensatedTerm u x - compensatedTerm u y = ∫ s in (0:ℝ)..1, phaseSlope u x y s := by
  have hc : Continuous (phaseSlope u x y) := by
    unfold phaseSlope LevyIntegration.phase
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => phaseSlope_deriv u x y s)
    (hc.intervalIntegrable 0 1)]
  simp

theorem phaseSlope_bound (u x y t : ℝ) :
    ‖phaseSlope u x y t‖ ≤ u^2 * |y+t*(x-y)| * |x-y| := by
  have h (z : ℝ) : ‖LevyIntegration.phase u z - 1‖ ≤ |z*u| := by
    rw [LevyIntegration.phase,mul_comm _ I,← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [phaseSlope,norm_mul]
  apply (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)).trans
  simp only [norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one,abs_mul]
  rw [← sq_abs u]
  exact le_of_eq (by ring)

theorem compensatedTerm_bound (u x : ℝ) : ‖compensatedTerm u x‖ ≤ (x*u)^2/2 := by
  have e := compensatedTerm_sub u x 0
  have h0 : compensatedTerm u 0 = 0 := by simp [compensatedTerm]
  rw [h0,sub_zero] at e
  rw [e]
  have h (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : ‖phaseSlope u x 0 s‖ ≤ s * (x*u)^2 := by
    apply (phaseSlope_bound u x 0 s).trans
    rw [zero_add,sub_zero,abs_mul,abs_of_pos hs.1]
    have := sq_abs x
    calc
      _ = s * u^2 * |x|^2 := by ring
      _ ≤ s * (x*u)^2 := le_of_eq (by rw [this]; ring)
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ h)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_mul_const,integral_id]
  exact le_of_eq (by ring)

theorem compensatedTerm_difference (u x y : ℝ) :
    ‖compensatedTerm u x - compensatedTerm u y‖ ≤ u^2 * (|x|+|y|) * |x-y| := by
  rw [compensatedTerm_sub]
  have h (s : ℝ) (hs : s ∈ Set.uIoc (0:ℝ) 1) :
      ‖phaseSlope u x y s‖ ≤ u^2 * (|x|+|y|) * |x-y| := by
    rw [Set.uIoc_of_le zero_le_one] at hs
    apply (phaseSlope_bound _ _ _ _).trans
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (abs_nonneg _)
    rw [show y+s*(x-y)=s*x+(1-s)*y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg x) hs.2)
      (mul_le_of_le_one_left (abs_nonneg y) (sub_le_self _ hs.1.le))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

end BJ2026
