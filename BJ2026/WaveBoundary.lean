module

public import BJ2026.DensityEstimate
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Examples 13 and 14. The strict endpoint of planar wave integrability
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Real WavePLC
variable {p t : ℝ}

/-- The boundary singularity is already nonintegrable at exponent two. -/
theorem greenTwo_power_iff (ht : 0 < t) (hp : 0 < p) :
    Integrable (fun x => greenTwo t x ^ p) ↔ p < 2 := by
  refine ⟨fun hi => ?_,fun h => greenTwo_power_integrable hp h ht⟩
  let F (s : ℝ) := (if s < t then (2 * π * √(t^2-s^2))⁻¹ else (0:ℝ))^p
  change Integrable (fun x : Space 2 => F ‖x‖) volume at hi
  rw [integrable_fun_norm_addHaar] at hi
  simp only [Space,finrank_euclideanSpace_fin,Nat.reduceSub,pow_one,smul_eq_mul] at hi
  let u (s : ℝ) := t^2-s^2
  let du (s : ℝ) := -(2*s)
  let g (x : ℝ) := x^(-(p/2))
  have hd : ∀ x ∈ Ioo (min 0 t) (max 0 t), HasDerivAt u (du x) x := by
    intro x _
    simpa [u,du] using (hasDerivAt_pow 2 x).const_sub (t^2)
  have hn : ∀ x ∈ Ioo (min 0 t) (max 0 t), du x ≤ 0 := by
    intro x hx
    rw [min_eq_left ht.le] at hx
    exact neg_nonpos.mpr (mul_nonneg zero_le_two hx.1.le)
  have hi' : IntervalIntegrable (fun x => (g ∘ u) x * du x) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    refine ((hi.mono_set Ioo_subset_Ioi_self).integrable.const_mul
      (-(2*(2*π)^p))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hu : 0 ≤ t^2-s^2 := sub_nonneg.mpr (pow_le_pow_left₀ hs.1.le hs.2.le _)
    simp only [F,hs.2,ite_true,Function.comp_apply,g,u,du]
    rw [Real.inv_rpow (by positivity),Real.mul_rpow (by positivity : 0 ≤ 2*π) (by positivity),
      Real.sqrt_eq_rpow,← Real.rpow_mul hu,show 1/2*p = p/2 by ring,
      Real.rpow_neg hu,mul_inv]
    have hπ : (2 * π)^p ≠ 0 := by positivity
    field_simp
  have he := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := g) (show ContinuousOn u (uIcc 0 t) by unfold u; fun_prop) hd hn).mp hi'
  simp only [u,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (sq_pos_of_pos ht)).mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sq_nonneg t)).mp he.symm)
  linarith

theorem greenTwo_memLp_iff (ht : 0 < t) (hp : 0 < p) :
    MemLp (greenTwo t) (ENNReal.ofReal p) volume ↔ p < 2 := by
  have hm : Measurable (greenTwo t) := by
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using!
      greenTwo_joint.comp (measurable_const (a := t) |>.prodMk (measurable_id (α := Space 2)))
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (greenTwo_nonneg _ _)]
  exact greenTwo_power_iff ht hp

theorem greenTwo_norm_infinite (ht : 0 < t) (hp : 2 ≤ p) :
    eLpNorm (greenTwo t) (ENNReal.ofReal p) volume = ∞ := by
  have hn := mt (greenTwo_memLp_iff ht (zero_lt_two.trans_le hp)).mp (not_lt.mpr hp)
  exact not_lt_top_iff.mp fun h => hn h

theorem planar_riesz_source_iff {q α : ℝ} (ht : 0 < t) (hd : α < 2)
    (r : RieszRange 2 (α/2) p q) :
    MemLp (greenTwo t) (ENNReal.ofReal q) volume ↔ p < 4/(2-α) := by
  have hq := zero_lt_one.trans r.source
  have hp := r.target
  have h := r.scale
  push_cast at h
  rw [greenTwo_memLp_iff ht hq,← inv_lt_inv₀ (by norm_num : (0:ℝ) < 2) hq,
    lt_div_iff₀ (by linarith : 0 < 2-α)]
  have e : (2-α)/4 < p⁻¹ ↔ p * (2-α) < 4 := by
    rw [← one_div,div_lt_div_iff₀ (by norm_num) hp]
    constructor <;> intro he <;> nlinarith
  rw [← e]
  constructor <;> intro he <;> linarith

end BJ2026
