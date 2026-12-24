module

public import BJ2026.SchwartzShiftBound

/-!
# Approximation of the shifts in a compactly supported convolution
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {k n : ℕ} {φ ψ : 𝓢(Space d,ℂ)} {u v x y : Space d}
    {R C : ℝ} {q : SimpleFunc (Space d) (Space d)}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : 𝓢(Space d,F)}

def shiftGrid (d : ℕ) (hr : 0 ≤ R) (n : ℕ) : SimpleFunc (Space d) (Space d) :=
  SimpleFunc.approxOn id measurable_id (closedBall 0 R) 0 (mem_closedBall_self hr) n

theorem shiftGrid_norm (hr : 0 ≤ R) (n : ℕ) (y : Space d) : ‖shiftGrid d hr n y‖ ≤ R :=
  mem_closedBall_zero_iff.mp (SimpleFunc.approxOn_mem measurable_id (mem_closedBall_self hr) n y)

theorem shiftGrid_limit (hr : 0 ≤ R) (hy : ‖y‖ ≤ R) :
    Tendsto (fun n => shiftGrid d hr n y) atTop (𝓝 y) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_closedBall_self hr)
    (subset_closure (mem_closedBall_zero_iff.mpr hy))

def gridDistance (q : SimpleFunc (Space d) (Space d)) (φ : 𝓢(Space d,ℂ)) (y : Space d) :=
  ‖φ y‖ * ‖y - q y‖

theorem gridDistance_meas (q : SimpleFunc (Space d) (Space d)) (φ : 𝓢(Space d,ℂ)) :
    Measurable (gridDistance q φ) :=
  φ.continuous.measurable.norm.mul (measurable_id.sub q.measurable).norm

theorem gridDistance_le (hq : ∀ y, ‖q y‖ ≤ R)
    (hφ : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) (y : Space d) :
    ‖gridDistance q φ y‖ ≤ ‖φ y‖ * (R+R) := by
  by_cases hy : φ y = 0
  · simp [gridDistance,hy]
  rw [gridDistance,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hφ y hy) (hq y)))
    (norm_nonneg _)

theorem gridDistance_int (hq : ∀ y, ‖q y‖ ≤ R)
    (hφ : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) : Integrable (gridDistance q φ) :=
  (φ.integrable.norm.mul_const _).mono' (gridDistance_meas _ _).aestronglyMeasurable
    (ae_of_all _ (gridDistance_le hq hφ))

theorem gridDistance_limit (hr : 0 ≤ R) (hφ : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) :
    Tendsto (fun n => ∫ y, gridDistance (shiftGrid d hr n) φ y) atTop (𝓝 0) := by
  have he (y : Space d) :
      Tendsto (fun n => gridDistance (shiftGrid d hr n) φ y) atTop (𝓝 0) := by
    by_cases hy : φ y = 0
    · simp [gridDistance,hy]
    simpa only [gridDistance,sub_self,norm_zero,mul_zero] using
      ((tendsto_const_nhds (x := y)).sub (shiftGrid_limit hr (hφ y hy))).norm.const_mul ‖φ y‖
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (F := fun n => gridDistance (shiftGrid d hr n) φ) (fun y => ‖φ y‖ * (R+R))
    (fun _ => (gridDistance_meas _ _).aestronglyMeasurable) (φ.integrable.norm.mul_const _)
    (fun n => ae_of_all _ (gridDistance_le (shiftGrid_norm hr n) hφ)) (ae_of_all _ he)

end BJ2026
