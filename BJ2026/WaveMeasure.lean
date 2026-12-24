module

public import BJ2026.MomentTable

/-!
# The one- and two-dimensional wave measures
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

theorem waveG1_mass (t : ℝ) (ht : 0 < t) : mass waveG1 t = ENNReal.ofReal t := by
  rw [mass,waveG1_apply ht,spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simpa only [WavePLC.cost,ENNReal.rpow_one,sub_self,Real.rpow_zero,one_mul] using
    WavePLC.greenOne_power zero_lt_one ht

theorem waveG2_mass (t : ℝ) (ht : 0 < t) : mass waveG2 t = ENNReal.ofReal t := by
  rw [mass,waveG2_apply ht,spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simpa only [WavePLC.cost,ENNReal.rpow_one,sub_self,Real.rpow_zero,one_mul,div_one,
    show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] using
    WavePLC.greenTwo_mass zero_lt_one one_lt_two ht

theorem rapid_ball (hμ : μ univ ≠ ∞) (ht : ∀ᵐ x ∂μ, ‖x‖ ≤ t) :
    RapidMeasure μ := by
  refine rapidMeasure_of_pow (fun n => ?_)
  have hb := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := n) (ENNReal.ofReal_ne_top (r := t))) hμ
  rw [← lintegral_const] at hb
  refine ne_top_of_le_ne_top hb (lintegral_mono_ae ?_)
  filter_upwards [ht] with x hx
  rw [← ofReal_norm]
  exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hx) _

theorem rapid_density_ball {f : Space d → ℝ} (hm : Measurable f)
    (hg : μ = spatialLaw (fun x => ‖f x‖ₑ)) (hμ : μ univ ≠ ∞)
    (h : ∀ x, t ≤ ‖x‖ → f x = 0) : RapidMeasure μ := by
  apply rapid_ball (t := t) hμ
  rw [hg,spatialLaw,ae_withDensity_iff hm.eNorm]
  filter_upwards with x hx
  exact le_of_not_gt fun hb => hx (by rw [h x hb.le,eNorm_zero])

theorem waveG1_rapid (t : ℝ) (ht : 0 < t) : RapidMeasure (waveG1 t) := by
  refine rapid_density_ball (t := t) (greenOne_joint.comp measurable_prodMk_left)
    (waveG1_apply ht) ((waveG1_mass t ht).trans_ne ENNReal.ofReal_ne_top) (fun x hx => ?_)
  simp [WavePLC.greenOne,hx.not_gt]

theorem waveG2_rapid (t : ℝ) (ht : 0 < t) : RapidMeasure (waveG2 t) := by
  refine rapid_density_ball (t := t) (greenTwo_joint.comp measurable_prodMk_left)
    (waveG2_apply ht) ((waveG2_mass t ht).trans_ne ENNReal.ofReal_ne_top) (fun x hx => ?_)
  simp [WavePLC.greenTwo,hx.not_gt]

theorem greenOne_nonneg (t : ℝ) (x : Space 1) : 0 ≤ WavePLC.greenOne t x := by
  unfold WavePLC.greenOne
  split <;> norm_num

theorem greenTwo_integral (ht : 0 < t) : (∫ x, WavePLC.greenTwo t x) = t := by
  have hi : Integrable (WavePLC.greenTwo t) := by
    simpa only [Real.rpow_one] using WavePLC.greenTwo_power_integrable zero_lt_one one_lt_two ht
  have h := waveG2_mass t ht
  rw [mass,waveG2_apply ht,mass_density hi (WavePLC.greenTwo_nonneg t)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (WavePLC.greenTwo_nonneg t)) ht.le).mp h

end BJ2026
