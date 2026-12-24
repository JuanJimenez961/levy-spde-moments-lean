module

public import BJ2026.DalangLocal

/-!
# Comparison with the truncated heat potential
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

def shortPotential (x : Space d) := smallTime (fun t => ‖heat d (2*t) x‖ₑ) 1

theorem expo_le_one (ha : a ≤ 0) (ht : 0 ≤ t) : expo a t ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht))

theorem short_le_bessel (x : Space d) :
    shortPotential x ≤ expo 1 1 * besselE d 2 x := by
  rw [bessel_two_formula,← lintegral_const_mul' _ _ (expo_fin _ _)]
  refine le_trans ?_ (smallTime_le _ 1)
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  have e : 1 ≤ expo 1 1 * expo (-1) t := by
    rw [← expo_sub]
    exact one_le_expo zero_le_one (sub_nonneg.mpr ht.2)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' e

theorem bessel_le_short (x : Space d) :
    besselE d 2 x ≤ timePower (-(d:ℝ)/2) (4*π) + shortPotential x := by
  rw [bessel_two_formula,add_comm]
  refine (split_time _ zero_lt_one).trans (add_le_add ?_ ?_)
  · exact setLIntegral_mono' measurableSet_Ioc (fun _ ht =>
      mul_le_of_le_one_left' (expo_le_one (by norm_num) ht.1.le))
  have e : (∫⁻ t, expo (-1) t ∂dt) = 1 := by
    have hh := gammaWeight_integral zero_lt_one zero_lt_one
    simpa only [funext (gammaWeight_one _),timePower,ENNReal.ofReal_one,ENNReal.one_rpow] using hh
  have he : (∫⁻ t, expo (-1) t * timePower (-(d:ℝ)/2) (4*π) ∂dt) =
      timePower (-(d:ℝ)/2) (4*π) := by rw [lintegral_mul_const _ (expo_meas _),e,one_mul]
  refine le_trans ?_ he.le
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono_set volume
    (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))) le_rfl)
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  change 1 < t at ht
  have ht' := zero_lt_one.trans ht
  apply mul_le_mul_right
  rw [heat_double_eNorm ht']
  refine (mul_le_of_le_one_right' (expo_le_one (by exact neg_nonpos.mpr (by positivity))
    (by positivity))).trans ?_
  apply mul_le_of_le_one_right'
  rw [timePower,ENNReal.ofReal_rpow_of_pos ht']
  exact ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))

theorem tempered.dalang_short (hf : tempered f) [NeZero d] :
    spatialDalang f ≠ ∞ ↔ nearOrigin f shortPotential ≠ ∞ := by
  rw [hf.dalang_near]
  constructor
  · exact hf.near_transfer ENNReal.zero_ne_top (expo_fin 1 1)
      (fun x _ _ => by rw [zero_add]; exact short_le_bessel x)
  · exact hf.near_transfer (timePower_finite (-(d:ℝ)/2) (by positivity : 0 < 4*π))
      ENNReal.one_ne_top (fun x _ _ => by rw [one_mul]; exact bessel_le_short x)

theorem power_above_one (ha : a < -1) : (∫⁻ t in Ioi 1, timePower a t) ≠ ∞ := by
  have hi := (integrableOn_Ioi_rpow_iff zero_lt_one).mpr ha
  refine Eq.trans_ne (lintegral_congr_ae ?_) hi.hasFiniteIntegral.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  rw [timePower,ENNReal.ofReal_rpow_of_pos ht',Real.eNorm_of_nonneg (Real.rpow_nonneg ht'.le _)]

end BJ2026
