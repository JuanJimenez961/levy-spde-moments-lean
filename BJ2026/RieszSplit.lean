module

public import BJ2026.Radial

/-!
# The near and far parts of a homogeneous convolution kernel
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

open Metric

def radialSet (d : ℕ) (b : Bool) (r : ℝ) :=
  if b then ball (0 : Space d) r else (ball (0 : Space d) r)ᶜ

theorem radialSet_meas (d : ℕ) (b : Bool) (r : ℝ) : MeasurableSet (radialSet d b r) := by
  cases b <;> simp [radialSet,measurableSet_ball]

theorem radialSet_mem (b : Bool) (ht : 0 < t) (x : Space d) :
    t • x ∈ radialSet d b t ↔ x ∈ radialSet d b 1 := by
  have he : ‖t • x‖ < t ↔ ‖x‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_lt_iff_lt_one_right ht
  cases b <;> simp [radialSet,he]

def radialPart (d : ℕ) (b : Bool) (a r : ℝ) :=
  (radialSet d b r).indicator (radialPow d a)

theorem radialPart_meas (d : ℕ) (b : Bool) (a r : ℝ) :
    Measurable (radialPart d b a r) :=
  (radialPow_meas d a).indicator (radialSet_meas d b r)

theorem radial_near_meas {R : ℝ → ℝ} (hR : Measurable R) (a : ℝ) :
    Measurable (fun b : ℝ × Space d => radialPart d true a (R b.1) b.2) := by
  have he (b : ℝ × Space d) : radialPart d true a (R b.1) b.2 =
      if ‖b.2‖ < R b.1 then radialPow d a b.2 else 0 := by
    simp [radialPart,radialSet,indicator]
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt measurable_snd.norm (hR.comp measurable_fst))
    ((radialPow_meas _ _).comp measurable_snd) measurable_const

theorem radialPart_scale (d : ℕ) (b : Bool) (a : ℝ) (ht : 0 < t) (x : Space d) :
    radialPart d b a t (t • x) = ENNReal.ofReal t ^ a * radialPart d b a 1 x := by
  by_cases hx : x ∈ radialSet d b 1
  · rw [radialPart,indicator_of_mem ((radialSet_mem b ht x).mpr hx),radialPart,
      indicator_of_mem hx,radialPow_dilate ht]
  · rw [radialPart,indicator_of_notMem (mt (radialSet_mem b ht x).mp hx),radialPart,
      indicator_of_notMem hx,mul_zero]

theorem radialPart_power (b : Bool) (a r : ℝ) (hp : 0 < p) (x : Space d) :
    radialPart d b a r x ^ p = radialPart d b (a*p) r x := by
  unfold radialPart
  by_cases h : x ∈ radialSet d b r
  · rw [indicator_of_mem h,indicator_of_mem h,radialPow_power hp]
  · rw [indicator_of_notMem h,indicator_of_notMem h,ENNReal.zero_rpow_of_pos hp]

theorem radialPart_sum (a r : ℝ) (x : Space d) :
    radialPart d true a r x + radialPart d false a r x = radialPow d a x := by
  by_cases h : x ∈ ball (0 : Space d) r <;> simp [radialPart,radialSet,h]

theorem radialPart_integral (d : ℕ) (b : Bool) (a : ℝ) (ht : 0 < t) :
    (∫⁻ x, radialPart d b a t x) =
      ENNReal.ofReal t ^ ((d:ℝ)+a) * ∫⁻ x, radialPart d b a 1 x := by
  rw [spatial_dilate (radialPart_meas d b a t) ht]
  simp_rw [radialPart_scale d b a ht]
  rw [lintegral_const_mul _ (radialPart_meas d b a 1),← mul_assoc,
    ← ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top]

theorem radialPart_finite (hd : 0 < d) {b : Bool}
    (ha : if b then -(d:ℝ) < a else a < -(d:ℝ)) :
    (∫⁻ x, radialPart d b a 1 x) ≠ ∞ := by
  rw [radialPart,lintegral_indicator (radialSet_meas _ _ _),radial_lintegral]
  cases b
  · exact (radial_tail_iff hd zero_lt_one).mpr ha
  · exact (radial_integrable_iff hd zero_lt_one).mpr ha

/-- The radius which corresponds to the level t of the q-th power of the input. -/
def splitRadius (d : ℕ) (t : ℝ) := t ^ (-(d:ℝ)⁻¹)

theorem splitRadius_meas (d : ℕ) : Measurable (splitRadius d) :=
  measurable_id.pow_const _

theorem radial_near_level (d : ℕ) (ht : 0 < t) (a : ℝ) :
    (∫⁻ x, radialPart d true (a-d) (splitRadius d t) x) =
      ENNReal.ofReal t ^ (-a/d) * ∫⁻ x, radialPart d true (a-d) 1 x := by
  have hr : 0 < splitRadius d t := by unfold splitRadius; positivity
  rw [radialPart_integral _ _ _ hr,splitRadius,← ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.rpow_mul,show -(d:ℝ)⁻¹ * (d+(a-d)) = -a/d by ring]

theorem radial_far_level (ht : 0 < t) (hz : 0 < z) (a : ℝ) (d : ℕ) :
    spatialNorm z (radialPart d false (a-d) (splitRadius d t)) =
      ENNReal.ofReal t ^ (-(d:ℝ)⁻¹ * (d+(a-d)*z) * z⁻¹) *
      spatialNorm z (radialPart d false (a-d) 1) := by
  have hr : 0 < splitRadius d t := by unfold splitRadius; positivity
  simp_rw [spatialNorm,radialPart_power _ _ _ hz]
  rw [radialPart_integral _ _ _ hr,splitRadius,← ENNReal.ofReal_rpow_of_pos ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul,mul_assoc (-(d:ℝ)⁻¹)]

end BJ2026
