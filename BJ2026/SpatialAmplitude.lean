module

public import BJ2026.SpatialCases
public import BJ2026.ScaledColor

/-!
# Scaling the color under the factorwise convention of Example 7
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ} {θ : ℝ}

theorem tensorFn_scale_real (a : Fin d → ℝ) (k : Fin d → Space 1 → ℝ) :
    tensorFn (fun i => a i • k i) = (∏ i, a i) • tensorFn k := by
  ext x
  simp only [tensorFn,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

theorem tensorFn_scale_complex (a : Fin d → ℝ) (k : Fin d → Space 1 → ℂ) :
    tensorFn (fun i => a i • k i) = (∏ i, a i) • tensorFn k := by
  funext x
  simp only [tensorFn,Pi.smul_apply,Complex.real_smul,Finset.prod_mul_distrib,Complex.ofReal_prod]

/-- A single factor carries the amplitude. The covariance of this factor
carries its square, as does the covariance of the product. -/
theorem SpatialA2.amplitude [NeZero d] (B : SpatialA2 κ h f) (hp : 0 ≤ θ) :
    SpatialA2 (θ • κ) (θ • h) (θ^2 • f) := by
  cases B with
  | ordinary b => exact .ordinary (b.amplitude hp)
  | @product k c g a b =>
    let m : Fin d → ℝ := fun i => if i = 0 then θ else 1
    have hm (i) : 0 ≤ m i := by unfold m; split <;> positivity
    have hprod : ∏ i, m i = θ := by simp [m]
    have A := SpatialA2.product (fun i => (a i).amplitude (m i))
      (fun i => (b i).amplitude (hm i))
    rw [tensorFn_scale_real m k,tensorFn_scale_complex m g,
      tensorFn_scale_real (fun i => m i ^ 2) c,Finset.prod_pow,hprod] at A
    exact A

end BJ2026
