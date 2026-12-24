module

public import BJ2026.FiniteVariation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Lévy integral for the Gamma law and its centered exponent
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

theorem gamma_mark_integrable (ha : 0 < a) (hb : 0 < b) : Integrable id (gammaMarks a b) :=
  first_integrable ((gammaFirst ha hb).trans_ne ENNReal.ofReal_ne_top)

theorem gamma_mark_integral (ha : 0 < a) (F : ℝ → ℂ) :
    (∫ x, F x ∂gammaMarks a b) =
      ∫ x in Ioi (0:ℝ), (↑(a * Real.exp (-(b*x)) / x) : ℂ) * F x := by
  rw [gammaMarks,integral_withDensity_eq_integral_toReal_smul (gammaDensity_meas _ _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  dsimp only [gammaDensity]
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul]

theorem gamma_mark_first (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x ∂gammaMarks a b) = a/b := by
  have hp : ∀ᵐ x ∂gammaMarks a b, 0 ≤ x := by
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => le_of_lt hx)
  rw [integral_eq_lintegral_of_nonneg_ae hp measurable_id.aestronglyMeasurable]
  rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ a/b),← gammaFirst ha hb]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hp] with x hx
  rw [id_eq,ENNReal.rpow_one,Real.eNorm_of_nonneg hx]

theorem gamma_right_half (b u : ℝ) : 0 < (1-I*u/b).re := by
  simp [Complex.div_ofReal_re]

theorem gamma_levy_derivative (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    HasDerivAt (rawExponent (gammaMarks a b)) (a * I / ((b:ℂ) - I*u)) u := by
  let z : ℂ := -(b:ℂ)+I*u
  have hz : z.re < 0 := by simp [z,hb]
  have e : (∫ x, LevyIntegration.phase u x * ((x:ℂ) * I) ∂gammaMarks a b) =
      a * I / ((b:ℂ) - I*u) := by
    rw [gamma_mark_integral ha]
    calc
      _ = (a:ℂ) * I * ∫ x in Ioi (0:ℝ), exp (z*x) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx' : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
        dsimp only [LevyIntegration.phase,z]
        push_cast
        rw [show (-(b:ℂ)+I*u)*x = -(b*x:ℂ) + (x:ℂ)*u*I by ring,exp_add]
        field_simp
      _ = _ := by
        rw [integral_exp_mul_complex_Ioi hz,ofReal_zero,mul_zero,exp_zero,
          show z = -((b:ℂ)- I*u) by unfold z; ring,neg_div_neg_eq,← mul_div_assoc,mul_one]
  rw [← e]
  exact rawExponent_deriv (gamma_mark_integrable ha hb) u

theorem gamma_log_derivative (hb : 0 < b) (a u : ℝ) :
    HasDerivAt (fun t : ℝ => -(a:ℂ) * log (1-I*t/b)) (a * I / ((b:ℂ) - I*u)) u := by
  have h := (((hasDerivAt_id' u).ofReal_comp.const_mul I).div_const (b:ℂ)).const_sub 1
  have hs : 1-I*u/b ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (gamma_right_half b u))
  have hb' := ofReal_ne_zero.mpr hb.ne'
  convert (h.clog_real hs).const_mul (-(a:ℂ)) using 1
  rw [ofReal_one,mul_one,show 1 - I*u/(b:ℂ) = ((b:ℂ) - I*u)/b by field_simp]
  rw [neg_div',div_div_div_cancel_right₀ hb']
  ring

theorem gamma_raw_exponent (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    rawExponent (gammaMarks a b) u = -(a:ℂ) * log (1-I*u/b) := by
  let F := fun t : ℝ => rawExponent (gammaMarks a b) t - (-(a:ℂ) * log (1-I*t/b))
  have he (r : ℝ) : HasDerivAt F 0 r := by
    simpa only [sub_self] using! (gamma_levy_derivative ha hb r).sub (gamma_log_derivative hb a r)
  have h := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt) (fun x => (he x).deriv) u 0
  have hz : F 0 = 0 := by simp [F,rawExponent,LevyIntegration.phase]
  exact sub_eq_zero.mp (h.trans hz)

end BJ2026
