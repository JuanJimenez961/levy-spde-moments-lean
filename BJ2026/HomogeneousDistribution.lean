module

public import BJ2026.HomogeneousColor
public import BJ2026.RegularDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Homogeneous distributions and the restriction on a locally integrable representative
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

variable {A : 𝓢'(Space d,ℂ)} {H₀ : ℝ}

/-- A representative is required only on compactly supported smooth tests. -/
def LocalDistributionRep (A : 𝓢'(Space d,ℂ)) (g : Space d → ℂ) :=
  LocallyIntegrable g volume ∧ ∀ φ : 𝓢(Space d,ℂ), HasCompactSupport ⇑φ →
    A φ = ∫ x, φ x * g x

/-- The distribution has degree α. The test is dilated by t. -/
def DistDegree (A : 𝓢'(Space d,ℂ)) (α : ℝ) :=
  ∀ t (ht : 0 < t) (φ : 𝓢(Space d,ℂ)),
    A (scaleTest ht φ) = (↑(t^(-α-d) : ℝ) : ℂ) * A φ

theorem shrinking_pairing [NeZero d] (hg : LocallyIntegrable g volume)
    (φ : 𝓢(Space d,ℂ)) (hc : HasCompactSupport ⇑φ) :
    Tendsto (fun t : ℝ => ∫ x, φ (t • x) * g x) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall 0).mp hc.isCompact.isBounded
  have hz (t : ℝ) (ht : 0 ≤ t) (x : Space d) (hx : R < t * ‖x‖) : φ (t • x) = 0 := by
    by_contra h
    have e := hR (subset_tsupport _ (show t • x ∈ Function.support ⇑φ from h))
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht] at e
    exact hx.not_ge e
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous φ.continuous
  let D := closedBall (0:Space d) R
  have hi : Integrable (D.indicator (fun x => C * ‖g x‖)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hg.integrableOn_isCompact (isCompact_closedBall 0 R)).norm.const_mul C)
  rw [← integral_zero (μ := (volume : Measure (Space d))) (G := ℂ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall fun t => (show Continuous (fun x => φ (t • x)) by fun_prop).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    filter_upwards with x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    have hr : R < ‖x‖ := by simpa [D] using hx
    rw [indicator_of_notMem hx,hz t (zero_le_one.trans ht) x
      (hr.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht)),zero_mul,norm_zero]
  filter_upwards [show ∀ᵐ x : Space d, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  have hx' := norm_pos_iff.mpr hx
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (R / ‖x‖),eventually_ge_atTop (0:ℝ)] with t ht ht'
  rw [hz _ ht' _ ((div_lt_iff₀ hx').mp ht),zero_mul]

theorem DistDegree.regular_zero [NeZero d] (hA : DistDegree A α) (ha : α ≤ -(d:ℝ))
    (hg : LocalDistributionRep A g) : A = 0 := by
  have he : EqOn (⇑A) (fun _ => 0) {φ : 𝓢(Space d,ℂ) | HasCompactSupport ⇑φ} := by
    intro φ hφ
    change A φ = 0
    by_contra h
    have hc : HasCompactSupport ⇑φ := hφ
    have h₀ := (shrinking_pairing hg.1 φ hc).norm
    have hp : 0 < ‖A φ‖ := norm_pos_iff.mpr h
    rw [norm_zero] at h₀
    obtain ⟨t,ht,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and (h₀.eventually (gt_mem_nhds hp))).exists
    have ht' := zero_lt_one.trans_le ht
    have e := (hg.2 (scaleTest ht' φ) (hc.comp_smul ht'.ne')).symm.trans (hA _ ht' φ)
    simp only [scaleTest_apply] at e
    rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hl
    exact hl.not_ge (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow ht (by linarith)))
  ext φ
  exact he.closure A.continuous continuous_const (dense_hasCompactSupport φ)

theorem scaleTest_inverse (ht : 0 < t) (φ : 𝓢(Space d,ℂ)) (y : Space d) :
    𝓕⁻ (scaleTest ht φ) y = ((t^d : ℝ)⁻¹ : ℂ) * 𝓕⁻ φ (t⁻¹ • y) := by
  rw [fourierInv_coe,fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg,← smul_neg]
  exact fourier_dilate ht φ (-y)

theorem tempered.inverse_degree (hg : tempered g)
    (hd : ∀ t, 0 < t → ∀ᵐ x ∂volume, g (t • x) = (↑(t ^ α : ℝ) : ℂ) * g x) :
    DistDegree (𝓕⁻ hg.distribution) (-α-d) := by
  intro t ht φ
  rw [show -(-α-d)-(d:ℝ) = α by ring,TemperedDistribution.fourierInv_apply,
    TemperedDistribution.fourierInv_apply,hg.distribution_apply,hg.distribution_apply]
  simp_rw [scaleTest_inverse ht,mul_assoc]
  rw [integral_const_mul,← space_integral_dilate ht,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hd _ ht] with x hx
  rw [inv_smul_smul₀ ht.ne',hx,mul_left_comm]

theorem tempered.inverse_nonzero (hg : tempered g) (hn : ¬ g =ᵐ[volume] (fun _ => 0)) :
    𝓕⁻ hg.distribution ≠ 0 := by
  intro h
  apply hn
  apply schwartz_unique hg.local (integrable_zero _ _ _).locallyIntegrable
  intro φ
  have e := congrArg (fun T : 𝓢'(Space d,ℂ) => T (𝓕 φ)) h
  simpa [TemperedDistribution.fourierInv_apply,hg.distribution_apply] using e

theorem tempered.inverse_one (hg : tempered g) (he : ∀ x, g x = 1) :
    𝓕⁻ hg.distribution = TemperedDistribution.delta 0 := by
  ext φ
  rw [TemperedDistribution.fourierInv_apply,hg.distribution_apply,TemperedDistribution.delta_apply]
  have e := congrArg (fun u : 𝓢(Space d,ℂ) => u 0) (show 𝓕 (𝓕⁻ φ) = φ by rw [fourier_fourierInv_eq])
  simp only [he,mul_one]
  change 𝓕 (𝓕⁻ φ) (0 : Space d) = φ 0 at e
  rw [fourier_coe,Real.fourier_eq] at e
  simpa using e

end BJ2026
