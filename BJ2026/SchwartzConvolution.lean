module

public import BJ2026.WeightedConvolution

/-!
# Lemma 2.4 and spatial covariance for Schwartz tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {κ f : Space d → ℝ} {h : Space d → ℂ}

def complexify (f : Space d → ℝ) (x : Space d) : ℂ := f x

theorem SpectralPair.test (a : SpectralPair κ h) (φ : 𝓢(Space d,ℂ)) :
    WeakTransform (cConv volume φ (complexify κ)) (fun ξ => 𝓕 φ ξ * h ξ) := by
  have e := a.eq.conv a.kernel.ofReal a.symbol (rapid_schwartz φ)
  rw [massFT_volume,← fourier_coe] at e
  exact e

theorem spectral_integrable (b : tempered (fun ξ => ‖h ξ‖ ^ 2)) (φ : 𝓢(Space d,ℂ)) :
    Integrable (fun ξ => ‖φ ξ * h ξ‖^2) := by
  have hm : Measurable (fun ξ => ‖φ ξ * h ξ‖ ^ 2) := by
    simp only [norm_mul,mul_pow]
    exact (φ.continuous.measurable.norm.pow_const 2).mul b.1
  refine ((b.test φ).mul_const (SchwartzMap.seminorm ℂ 0 0 φ)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with ξ
  simp only [Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
  rw [mul_comm, sq ‖φ ξ‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_le_seminorm ℂ φ ξ) (by positivity)

/-- Lemma 2.4, L² equality following the distributional identity. -/
theorem schwartzConvolution (a : SpectralPair κ h) (b : tempered (fun ξ => ‖h ξ‖ ^ 2))
    (φ : 𝓢(Space d,ℂ)) :
    ∃ (hf : MemLp (cConv volume φ (complexify κ)) 2)
      (hg : MemLp (fun ξ => 𝓕 φ ξ * h ξ) 2),
      𝓕 (hf.toLp _) = hg.toLp _ := by
  have e := a.test φ
  have hg := (memLp_two_iff_integrable_sq_norm e.right.aestronglyMeasurable).mpr
    (spectral_integrable b (𝓕 φ))
  exact ⟨e.memLp.mpr hg,hg,e.plancherel _ _⟩

def barTest (ψ : 𝓢(Space d,ℂ)) := postcompCLM Complex.conjCLE.toContinuousLinearMap ψ

@[simp] theorem barTest_apply (ψ : 𝓢(Space d,ℂ)) (x) : barTest ψ x = conj (ψ x) := rfl

theorem inv_bar (ψ : 𝓢(Space d,ℂ)) (ξ : Space d) :
    𝓕⁻ (barTest ψ) ξ = conj (𝓕 ψ ξ) := by
  rw [fourierInv_coe,fourier_coe,Real.fourierInv_eq,Real.fourier_eq,← integral_conj]
  simp [Circle.smul_def]

theorem WeakTransform.pair {u v : Space d → ℂ} (e : WeakTransform u v)
    (ψ : 𝓢(Space d,ℂ)) :
    (∫ x, conj (ψ x) * u x) = ∫ ξ, conj (𝓕 ψ ξ) * v ξ := by
  simpa only [barTest_apply,inv_bar] using e.inverse (barTest ψ)

/-- Spatial covariance in unitary frequency coordinates. -/
theorem covariance_schwartz (A : A1 κ h f) (φ ψ : 𝓢(Space d,ℂ)) :
    (∫ x, conj (ψ x) * cConv volume φ (complexify f) x) =
    ∫ ξ, conj (𝓕 ψ ξ * h ξ) * (𝓕 φ ξ * h ξ) := by
  rw [(A.c.test φ).pair]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [map_mul,Complex.ofReal_pow,← Complex.mul_conj']
  ring

end BJ2026
