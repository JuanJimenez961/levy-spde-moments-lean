module

public import BJ2026.SchwartzGrid

/-!
# Convergence of finite translate sums in the Schwartz topology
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
theorem shift_integrable {p : Space d → Space d} (hp : Measurable p)
    (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F)) (x : Space d) :
    Integrable (fun y => φ y • f (x-p y)) := by
  have hm := f.continuous.stronglyMeasurable.comp_measurable (measurable_const (a := x) |>.sub hp)
  refine (φ.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 f)).mono'
    (φ.continuous.stronglyMeasurable.smul hm).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f _) (norm_nonneg _)

theorem gridAvg_error (f : 𝓢(Space d,F)) (k : ℕ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(Space d,ℂ)) (q : SimpleFunc (Space d) (Space d)),
      (∀ y, ‖q y‖ ≤ R) → (∀ y, φ y ≠ 0 → ‖y‖ ≤ R) → ∀ x,
        ‖x‖^k * ‖gridAvg q φ f x - schwartzAvg φ f x‖ ≤ C * ∫ y, gridDistance q φ y := by
  obtain ⟨C,hC,h⟩ := weighted_shift_lipschitz f k hr
  refine ⟨C,hC,fun φ q hq hφ x => ?_⟩
  have hi : Integrable (fun y => φ y • f (x-y)) := shift_integrable measurable_id φ f x
  rw [gridAvg_apply,schwartzAvg_apply,← integral_sub (shift_integrable q.measurable φ f x) hi,
    ← integral_const_mul]
  have e (v : F) : ‖x‖^k * ‖v‖ = ‖‖x‖^k • v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [e,← integral_smul]
  refine norm_integral_le_of_norm_le ((gridDistance_int hq hφ).const_mul C) (ae_of_all _ fun y => ?_)
  by_cases hy : φ y = 0
  · simp [gridDistance,hy]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),norm_smul,
    gridDistance,mul_left_comm,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h x (q y) y (hq y) (hφ y hy)) (norm_nonneg _)

omit [CompleteSpace F] in
theorem derivative_seminorm (f : 𝓢(Space d,F)) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k (n+1) f =
      SchwartzMap.seminorm ℝ k n (fderivCLM ℂ (Space d) F f) := by
  rw [SchwartzMap.seminorm_apply,SchwartzMap.seminorm_apply,
    show ⇑(fderivCLM ℂ (Space d) F f) = fderiv ℝ f by rfl]
  simp only [norm_iteratedFDeriv_fderiv]

theorem gridAvg_seminorm (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F))
    (hr : 0 ≤ R) (hφ : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) (k n : ℕ) :
    Tendsto (fun m => SchwartzMap.seminorm ℝ k n
      (gridAvg (shiftGrid d hr m) φ f - schwartzAvg φ f)) atTop (𝓝 0) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hC,h⟩ := gridAvg_error f k hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun m => C * ∫ y, gridDistance (shiftGrid d hr m) φ y)
        atTop (𝓝 0) by simpa only [mul_zero] using (gridDistance_limit hr hφ).const_mul C)
      (fun _ => apply_nonneg _ _) (fun m => ?_)
    have hn := integral_nonneg (μ := (volume : Measure (Space d)))
      (f := gridDistance (shiftGrid d hr m) φ) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine seminorm_le_bound ℝ k 0 _ (mul_nonneg hC hn) (fun x => ?_)
    rw [norm_iteratedFDeriv_zero,sub_apply]
    exact h φ _ (shiftGrid_norm hr m) hφ x
  | succ n ih =>
    simp_rw [derivative_seminorm,map_sub,gridAvg_deriv,schwartzAvg_deriv]
    exact ih (fderivCLM ℂ (Space d) F f)

theorem gridAvg_limit (φ : 𝓢(Space d,ℂ)) (f : 𝓢(Space d,F))
    (hr : 0 ≤ R) (hφ : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) :
    Tendsto (fun n => gridAvg (shiftGrid d hr n) φ f) atTop (𝓝 (schwartzAvg φ f)) := by
  rw [(schwartz_withSeminorms ℝ (Space d) F).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  simpa using (gridAvg_seminorm φ f hr hφ k n).eventually (isOpen_Iio.mem_nhds hε)

end BJ2026
