module

public import BJ2026.SchwartzAverage

/-!
# A seminorm estimate for nearby translates of a Schwartz function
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

omit [CompleteSpace F] in
theorem weighted_schwartz_bound (f : 𝓢(Space d,F)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1+‖x‖)^k * ‖f x‖ ≤ C := by
  let C := 2 ^ k * (((Finset.Iic (k,0)).sup fun p => SchwartzMap.seminorm ℂ p.1 p.2) f)
  have h (x) : (1+‖x‖)^k * ‖f x‖ ≤ C := by
    simpa only [C,norm_iteratedFDeriv_zero] using
      (one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k,0)) (le_refl k) (le_refl 0) f x)
  exact ⟨C,(show 0 ≤ (1+‖(0:Space d)‖)^k * ‖f 0‖ by positivity).trans (h 0),h⟩

theorem weight_distant (k : ℕ) (hz : y ∈ closedBall x R) :
    ‖x‖^k ≤ (1+R)^k * (1+‖y‖)^k := by
  have hr := dist_nonneg.trans (mem_closedBall.mp hz)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right,dist_comm x y] at h
  have h' := mem_closedBall.mp hz
  nlinarith [mul_nonneg hr (norm_nonneg y)]

omit [CompleteSpace F] in
theorem weighted_shift_lipschitz (f : 𝓢(Space d,F)) (k : ℕ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y z : Space d), ‖y‖ ≤ R → ‖z‖ ≤ R →
      ‖x‖^k * ‖f (x-y) - f (x-z)‖ ≤ C * ‖z-y‖ := by
  obtain ⟨A,hA,h⟩ := weighted_schwartz_bound (fderivCLM ℂ (Space d) F f) k
  refine ⟨(1+R)^k*A,by positivity,fun x y z hy hz => ?_⟩
  let u (w : Space d) := ‖x‖^k • f w
  have hu (w) : DifferentiableAt ℝ u w := f.differentiableAt.const_smul _
  have hb (w) (hw : w ∈ closedBall x R) : ‖fderiv ℝ u w‖ ≤ (1+R)^k*A := by
    change ‖fderiv ℝ ((‖x‖^k) • (f : Space d → F)) w‖ ≤ _
    rw [fderiv_const_smul f.differentiableAt,norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (weight_distant k hw) (norm_nonneg _)).trans ?_
    rw [mul_assoc,← fderivCLM_apply ℂ]
    exact mul_le_mul_of_nonneg_left (h w) (by positivity)
  have h₁ : x-z ∈ closedBall x R := by simpa [mem_closedBall,dist_eq_norm] using hz
  have h₂ : x-y ∈ closedBall x R := by simpa [mem_closedBall,dist_eq_norm] using hy
  have e := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hu w) hb h₁ h₂
  unfold u at e
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),show x-y-(x-z) = z-y by abel] at e
  exact e

end BJ2026
