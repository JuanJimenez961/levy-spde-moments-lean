module

public import BJ2026.PositiveGreen
public import BJ2026.Twisted

/-!
# The Fourier transform and measurability of positive rapidly decreasing distributions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

variable {μ : Measure (Space d)} {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

theorem measureFT_continuous (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Continuous (measureFT μ) := by
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro u
    exact ((phase_continuous.comp (continuous_id.prodMk (continuous_const (y := u)))).mul
      continuous_const).aestronglyMeasurable
  · exact fun u => ae_of_all _ fun x => by simp
  · exact ae_of_all _ fun x =>
      (phase_continuous.comp ((continuous_const (y := x)).prodMk continuous_id)).mul
        continuous_const

theorem measureFT_test (μ : Measure (Space d)) [IsFiniteMeasure μ] (φ : 𝓢(Space d,ℂ)) :
    (∫ x, 𝓕 φ x ∂μ) = ∫ u, φ u * measureFT μ u := by
  have hi : Integrable (fun z : Space d × Space d => phase z.1 z.2 * φ z.2)
      (μ.prod volume) := by
    refine ((integrable_const (μ := μ) (1:ℝ)).mul_prod
      (φ.integrable (μ := volume)).norm).mono'
      (phase_continuous.mul (φ.continuous.comp continuous_snd)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by simp
  have he (x : Space d) : 𝓕 φ x = ∫ u, phase x u * φ u := by
    rw [fourier_coe,← massFT_volume,massFT]
    exact integral_congr_ae (ae_of_all _ fun u => by dsimp only; rw [phase_symm])
  simp only [he,measureFT,massFT,mul_one]
  rw [integral_integral_swap (f := fun x u => phase x u * φ u) hi]
  simp only [integral_mul_const,mul_comm]

theorem GreenSymbol.measureFT_eq (H : GreenSymbol G g) [IsFiniteMeasure μ]
    (he : ∀ φ : 𝓢(Space d,ℂ), G φ = ∫ x, φ x ∂μ) : measureFT μ = g := by
  have hc := measureFT_continuous μ
  have hg := H.choose.1.continuous
  apply (hc.ae_eq_iff_eq volume hg).mp
  refine schwartz_unique hc.locallyIntegrable hg.locallyIntegrable fun φ => ?_
  rw [← measureFT_test,← he,H.on_test,fourierInv_fourier_eq]

theorem green_on_test_meas (H : ∀ t, GreenSymbol (U t) (F t))
    (hm : Measurable (Function.uncurry F)) (φ : 𝓢(Space d,ℂ)) :
    Measurable (fun t => U t φ) := by
  simp_rw [fun t => (H t).on_test]
  exact (((𝓕⁻ φ : 𝓢(Space d,ℂ)).continuous.measurable.comp
    measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'.measurable

theorem positive_green_kernel (H : ∀ t, GreenSymbol (U t) (F t))
    (hU : ∀ t, RealDistribution (U t)) (hp : ∀ t, PositiveOnTests (realRestriction (U t)))
    (hm : Measurable (Function.uncurry F)) :
    ∃ B : Kernel ℝ (Space d), IsSFiniteKernel B ∧ (∀ t, RapidMeasure (B t)) ∧
      (∀ t (φ : 𝓢(Space d,ℂ)), U t φ = ∫ x, φ x ∂B t) ∧
      ∀ t, measureFT (B t) = F t := by
  obtain ⟨B,hB,hr,he⟩ := rapid_distribution_kernel (fun t => (H t).rapid.real) hp
    (fun φ => Complex.continuous_re.measurable.comp
      (green_on_test_meas H hm (postcompCLM Complex.ofRealCLM φ)))
  let _ : ∀ t, IsFiniteMeasure (B t) := fun t => (hr t).finite
  have h (t) := (hU t).represent (he t)
  exact ⟨B,hB,hr,h,fun t => (H t).measureFT_eq (h t)⟩

end BJ2026
