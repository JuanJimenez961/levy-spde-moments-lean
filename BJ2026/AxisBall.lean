module

public import BJ2026.AxisSplit

/-!
# The polynomial weight obtained by projecting an odd-dimensional ball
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

theorem chord_integral (hn : 0 < n) (ht : 0 < t) (f : ℝ → ℂ) (s : ℝ) :
    (∫ y : Space (2*n), (ball 0 t).indicator (fun x : Space (2*n+1) => f (x 0)) ((axisSplit (2*n)).symm (s,y))) =
      (Ioo (-t) t).indicator (fun r => (ballVolume (2*n) * (t^2-r^2)^n) • f r) s := by
  by_cases hs : s ∈ Ioo (-t) t
  · have hp : 0 < t^2 - s^2 :=
      sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos ht,abs_lt]))
    have he (y : Space (2*n)) : (axisSplit (2*n)).symm (s,y) ∈ ball 0 t ↔ y ∈ ball 0 √(t^2-s^2) := by
      rw [axisSplit_ball ht,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _)]
      exact ⟨fun h => by linarith,fun h => by linarith⟩
    rw [indicator_of_mem hs]
    have hi (y : Space (2*n)) : (ball 0 t).indicator (fun x : Space (2*n+1) => f (x 0))
        ((axisSplit (2*n)).symm (s,y)) = (ball 0 √(t^2-s^2)).indicator (fun _ => f s) y := by
      by_cases h : y ∈ ball 0 √(t^2-s^2)
      · rw [indicator_of_mem ((he y).mpr h),indicator_of_mem h,axisSplit_axis]
      · rw [indicator_of_notMem (mt (he y).mp h),indicator_of_notMem h]
    simp_rw [hi]
    rw [integral_indicator measurableSet_ball,setIntegral_const,
      ball_volume (by omega : 0 < 2*n) (Real.sqrt_nonneg _),pow_mul,Real.sq_sqrt hp.le,mul_comm]
  · have hb : t^2 ≤ s^2 := le_of_not_gt (fun h => hs
      (abs_lt.mp (by simpa only [abs_of_pos ht] using sq_lt_sq.mp h)))
    have he (y : Space (2*n)) : (axisSplit (2*n)).symm (s,y) ∉ ball 0 t :=
      mt (axisSplit_ball ht _ _).mp (by linarith [sq_nonneg ‖y‖])
    simp [indicator,he,hs]

theorem chord_slice (hn : 0 < n) (ht : 0 < t) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ x : Space (2*n+1) in ball 0 t, f (x 0)) = ballVolume (2*n) • chordMoment n f t := by
  have hc : Continuous (fun x : Space (2*n+1) => f (x 0)) := by fun_prop
  have hi : IntegrableOn (fun x : Space (2*n+1) => f (x 0)) (ball 0 t) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball,axisSplit_integral
    ((integrable_indicator_iff measurableSet_ball).mpr hi)]
  simp_rw [chord_integral hn ht f]
  rw [integral_indicator measurableSet_Ioo,chordMoment,
    ← intervalIntegral.integral_smul,intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]
  simp only [mul_smul]


theorem chord_unit (hn : 0 < n) (ht : 0 < t) :
    t^(2*n+1) • (1:ℂ) = chordConstant n • chordMoment n (fun _ => 1) t := by
  have h := chord_slice hn ht (continuous_const (y := (1:ℂ)))
  rw [setIntegral_const,ball_volume (by omega : 0 < 2*n+1) ht.le] at h
  rw [chordConstant,div_eq_inv_mul,mul_smul,← h,smul_smul,mul_left_comm,
    inv_mul_cancel₀ (ballVolume_pos _).ne',mul_one]

end BJ2026
