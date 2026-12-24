module

public import BJ2026.HeatPotential

/-!
# Remark 8. The Riesz condition in dimensions three and above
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

theorem riesz_two_formula (hd : (2:ℝ) < d) (hx : x ≠ 0) :
    ‖riesz d 2 x‖ₑ = ∫⁻ t, ‖heat d (2*t) x‖ₑ ∂dt := by
  rw [← riesz_mixture zero_lt_two hd hx]
  simp only [heatMix,mixture,show (2:ℝ)/2 = 1 by norm_num,gammaWeight_one,neg_zero,expo_zero,one_mul]

def heatPotentialTail (d : ℕ) := ∫⁻ t in Ioi (1:ℝ), ‖heat d (2*t) 0‖ₑ

theorem heatPotentialTail_finite (hd : (2:ℝ) < d) : heatPotentialTail d ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (timePower_finite (-(d:ℝ)/2) (show 0 < 4*π by positivity))
    (power_above_one (show -(d:ℝ)/2 < -1 by linarith)))
  rw [← lintegral_const_mul _ (timePower_meas _)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [heat_double_eNorm (zero_lt_one.trans ht)]
  exact mul_le_of_le_one_right' (expo_le_one (neg_nonpos.mpr (by positivity))
    (inv_nonneg.mpr (zero_lt_one.trans ht).le))

theorem short_riesz (hd : (2:ℝ) < d) (hx : x ≠ 0) :
    shortPotential x ≤ ‖riesz d 2 x‖ₑ ∧
      ‖riesz d 2 x‖ₑ ≤ heatPotentialTail d + shortPotential x := by
  rw [riesz_two_formula hd hx,add_comm]
  refine ⟨smallTime_le _ 1,(split_time _ zero_lt_one).trans (add_le_add le_rfl ?_)⟩
  exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
    heat_radial (mul_pos zero_lt_two (zero_lt_one.trans ht)) (by simp)

theorem tempered.dalang_riesz (hf : tempered f) (hd : (2:ℝ) < d) :
    spatialDalang f ≠ ∞ ↔ nearOrigin f (radialPow d (2-d)) ≠ ∞ := by
  let _ : NeZero d := ⟨(show 0 < d by exact_mod_cast zero_lt_two.trans hd).ne'⟩
  rw [hf.dalang_short,← near_scale f (radialPow d (2-d)) (eNorm_ne_zero.mpr
    (rieszScale_pos zero_lt_two hd).ne') eNorm_ne_top,
    show (fun x => ‖rieszScale d 2‖ₑ * radialPow d (2-d) x) =
      (fun x => ‖riesz d 2 x‖ₑ) from funext fun x => (riesz_norm d 2 x).symm]
  constructor
  · exact hf.near_transfer (heatPotentialTail_finite hd) ENNReal.one_ne_top
      (fun _ hx _ => by rw [one_mul]; exact (short_riesz hd hx).2)
  · exact hf.near_transfer ENNReal.zero_ne_top ENNReal.one_ne_top
      (fun _ hx _ => by rw [one_mul,zero_add]; exact (short_riesz hd hx).1)

theorem dalang_dimension_high (A : A1 κ h f) (hd : (2:ℝ) < d) :
    Dalang h ↔ (∫⁻ x in ball 0 1, ENNReal.ofReal (‖x‖ ^ ((2:ℝ)-d)) * ‖f x‖ₑ) ≠ ∞ :=
  A.dalang_iff.trans (A.c.kernel.dalang_riesz hd)

end BJ2026
