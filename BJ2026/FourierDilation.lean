module

public import BJ2026.GaussianRate

/-!
# Dilation for Schwartz tests and locally integrable distributional transforms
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

theorem space_integral_dilate (ht : 0 < t) (g : Space d → ℂ) :
    (∫ x, g (t • x)) = ((t^d : ℝ)⁻¹ : ℂ) * ∫ x, g x := by
  simpa only [Space,finrank_euclideanSpace,Fintype.card_fin,Complex.real_smul,Complex.ofReal_inv] using
    Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le)

theorem locally_dilate (hf : LocallyIntegrable g volume) (ht : 0 < t) :
    LocallyIntegrable (fun x => g (t • x)) volume := by
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  have hi := hk.image (show Continuous (fun x : Space d => t • x) by fun_prop)
  have h := ((hf.integrableOn_isCompact hi).integrable_indicator hi.measurableSet).comp_smul ht.ne'
  refine h.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact (indicator_of_mem (mem_image_of_mem (fun x : Space d => t • x) hx) g)

theorem dilation_anti (ht : 0 < t) :
    AntilipschitzWith ⟨t⁻¹,(inv_pos.mpr ht).le⟩ (fun x : Space d => t • x) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  rw [dist_smul₀,Real.norm_of_nonneg ht.le]
  change dist x y ≤ t⁻¹ * (t * dist x y)
  rw [inv_mul_cancel_left₀ ht.ne']

open Function in
def scaleTest (ht : 0 < t) : 𝓢(Space d,ℂ) →L[ℂ] 𝓢(Space d,ℂ) :=
  compCLMOfAntilipschitz ℂ ((HasTemperateGrowth.const t).smul HasTemperateGrowth.id)
    (dilation_anti ht)

@[simp] theorem scaleTest_apply (ht : 0 < t) (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    scaleTest ht φ x = φ (t • x) := rfl

theorem fourier_dilate (ht : 0 < t) (φ : Space d → ℂ) (y : Space d) :
    𝓕 (fun x => φ (t • x)) y = ((t^d : ℝ)⁻¹ : ℂ) * 𝓕 φ (t⁻¹ • y) := by
  rw [Real.fourier_eq,Real.fourier_eq,← space_integral_dilate ht]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ ht.ne']

theorem scaleTest_fourier (ht : 0 < t) (φ : 𝓢(Space d,ℂ)) (y : Space d) :
    𝓕 (scaleTest ht φ) y = ((t^d : ℝ)⁻¹ : ℂ) * 𝓕 φ (t⁻¹ • y) := by
  rw [fourier_coe,fourier_coe]
  exact fourier_dilate ht φ y

theorem WeakTransform.dilate (H : WeakTransform φ ψ) (ht : 0 < t) :
    WeakTransform (fun x => φ (t • x)) (fun y => ((t^d : ℝ)⁻¹ : ℂ) * ψ (t⁻¹ • y)) := by
  have ht' := inv_pos.mpr ht
  refine ⟨locally_dilate H.left ht,(locally_dilate H.right ht').continuous_mul continuous_const,
    fun u => ?_⟩
  calc
    _ = ∫ x, 𝓕 (scaleTest ht u) x * φ x := by
      simp_rw [scaleTest_fourier ht,mul_assoc]
      rw [integral_const_mul,← space_integral_dilate ht]
      simp only [inv_smul_smul₀ ht.ne']
    _ = ∫ y, u (t • y) * ψ y := H.test (scaleTest ht u)
    _ = _ := by
      have e := space_integral_dilate ht (fun y => u y * ψ (t⁻¹ • y))
      simp only [inv_smul_smul₀ ht.ne'] at e
      rw [e,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem WeakTransform.mul (H : WeakTransform φ ψ) (c : ℂ) :
    WeakTransform (fun x => c*φ x) (fun y => c*ψ y) := by
  refine ⟨H.left.continuous_mul continuous_const,H.right.continuous_mul continuous_const,
    fun u => ?_⟩
  simp_rw [mul_left_comm _ c,integral_const_mul,H.test u]

theorem WeakTransform.unique_left (H : WeakTransform φ ψ) (J : WeakTransform g j)
    (he : ψ =ᵐ[volume] j) : φ =ᵐ[volume] g := by
  refine schwartz_unique H.left J.left fun u => ?_
  rw [H.inverse,J.inverse]
  exact integral_congr_ae (EventuallyEq.rfl.mul he)

theorem WeakTransform.unique_right (H : WeakTransform φ ψ) (J : WeakTransform g j)
    (he : φ =ᵐ[volume] g) : ψ =ᵐ[volume] j := by
  refine schwartz_unique H.right J.right fun u => ?_
  rw [← H.test,← J.test]
  exact integral_congr_ae (EventuallyEq.rfl.mul he)

end BJ2026
