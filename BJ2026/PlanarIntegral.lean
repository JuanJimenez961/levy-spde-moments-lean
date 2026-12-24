module

public import BJ2026.HeatPotential

/-!
# The logarithmic singularity of the heat potential in the plane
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

def planeIntegrand (a t : ℝ) := ENNReal.ofReal t⁻¹ * expo (-(a/4)) t⁻¹

def planeIntegral (x : Space 2) := smallTime (planeIntegrand (‖x‖^2)) 1

def logWeight (x : Space 2) := ENNReal.ofReal (Real.log (1/‖x‖))

theorem plane_factor (x : Space 2) :
    shortPotential x = timePower (-1) (4*π) * planeIntegral x := by
  rw [shortPotential,planeIntegral,smallTime,smallTime,
    ← lintegral_const_mul' _ _ (timePower_finite _ (by positivity))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [heat_double_eNorm ht.1,show -((2:ℕ):ℝ)/2 = -1 by norm_num,planeIntegrand,
    mul_assoc,timePower,timePower,ENNReal.ofReal_rpow_of_pos ht.1,Real.rpow_neg_one]

theorem inverse_window (ha : 0 < a) (hu : a < 1) :
    (∫⁻ t in Ioc a 1, ENNReal.ofReal t⁻¹) = ENNReal.ofReal (Real.log (1/a)) := by
  have e : (∫ t in Ioc a 1, t⁻¹) = Real.log (1/a) := by
    rw [← intervalIntegral.integral_of_le hu.le,integral_inv]
    rw [uIcc_of_le hu.le]
    exact fun h => ha.not_ge h.1
  have hi : IntegrableOn (fun t => t⁻¹) (Ioc a 1) :=
    Integrable.of_integral_ne_zero (e.trans_ne
      (Real.log_pos ((one_lt_div ha).mpr hu)).ne')
  rw [← e,ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (inv_pos.mpr (ha.trans ht.1)).le)]

theorem plane_small (ha : 0 < a) :
    (∫⁻ t in Ioc 0 a, planeIntegrand a t) ≤ ENNReal.ofReal 4 := by
  have e : (∫⁻ _t in Ioc 0 a, ENNReal.ofReal (4/a)) = ENNReal.ofReal 4 := by
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ ha.ne']
  refine le_trans ?_ e.le
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  have ht' := ht.1
  rw [planeIntegrand,expo,← ENNReal.ofReal_mul (by positivity),neg_mul,Real.exp_neg]
  apply ENNReal.ofReal_le_ofReal
  have h := (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < a/4*t⁻¹)).mpr
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t⁻¹)).trans_eq ?_
  field_simp

theorem plane_bounds (ha : 0 < a) (hu : a < 1) :
    expo (-1/4) 1 * ENNReal.ofReal (Real.log (1/a)) ≤ smallTime (planeIntegrand a) 1 ∧
    smallTime (planeIntegrand a) 1 ≤ ENNReal.ofReal 4 + ENNReal.ofReal (Real.log (1/a)) := by
  rw [← inverse_window ha hu,smallTime]
  constructor
  · rw [← lintegral_const_mul' _ _ (expo_fin _ _)]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono_set volume
      (Ioc_subset_Ioc ha.le (le_refl (1:ℝ)))) le_rfl)
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    rw [planeIntegrand,mul_comm]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have : 0 < t := ha.trans ht.1
    field_simp
    linarith [ht.1]
  · rw [← Ioc_union_Ioc_eq_Ioc ha.le hu.le]
    refine (lintegral_union_le _ _ _).trans (add_le_add (plane_small ha) ?_)
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    exact mul_le_of_le_one_right' (expo_le_one (neg_nonpos.mpr (by positivity))
      (inv_nonneg.mpr (ha.trans ht.1).le))

theorem plane_log_bounds {x : Space 2} (hx : x ≠ 0) (hu : ‖x‖ < 1) :
    expo (-1/4) 1 * 2 * logWeight x ≤ planeIntegral x ∧
    planeIntegral x ≤ ENNReal.ofReal 4 + 2 * logWeight x := by
  have hp := norm_pos_iff.mpr hx
  have e := plane_bounds (by positivity : 0 < ‖x‖^2)
    (pow_lt_one₀ hp.le hu (by decide : (2:ℕ) ≠ 0))
  rw [show 1/‖x‖^2 = (1/‖x‖)^2 by rw [div_pow,one_pow],Real.log_pow,
    ENNReal.ofReal_mul (by positivity),← mul_assoc] at e
  norm_num only [Nat.cast_ofNat,ENNReal.ofReal_ofNat] at e
  simpa only [planeIntegral,logWeight,ENNReal.ofReal_ofNat,neg_div] using e

theorem tempered.dalang_log {f : Space 2 → ℝ} (hf : tempered f) :
    spatialDalang f ≠ ∞ ↔ nearOrigin f logWeight ≠ ∞ := by
  rw [hf.dalang_short,funext plane_factor,near_scale _ _ (timePower_pos _ (by positivity)).ne'
    (timePower_finite _ (by positivity))]
  constructor
  · intro hi
    rw [← near_scale f logWeight (mul_ne_zero (expo_pos (-1/4) 1).ne'
      (by norm_num : (2:ℝ≥0∞) ≠ 0)) (ENNReal.mul_ne_top (expo_fin _ _) (by norm_num))]
    exact hf.near_transfer ENNReal.zero_ne_top ENNReal.one_ne_top
      (fun _ hx hu => by rw [zero_add,one_mul]; exact (plane_log_bounds hx hu).1) hi
  · exact hf.near_transfer ENNReal.ofReal_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)
      (b := ENNReal.ofReal 4) (fun _ hx hu => (plane_log_bounds hx hu).2)

theorem dalang_dimension_two {κ f : Space 2 → ℝ} {h : Space 2 → ℂ} (A : A1 κ h f) :
    Dalang h ↔ (∫⁻ x in ball 0 1, ENNReal.ofReal (Real.log (1/‖x‖)) * ‖f x‖ₑ) ≠ ∞ :=
  A.dalang_iff.trans A.c.kernel.dalang_log

end BJ2026
