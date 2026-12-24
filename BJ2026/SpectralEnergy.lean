module

public import BJ2026.SchwartzConvolution
public import BJ2026.Pairing

/-!
# The real and complex forms of the spatial energy
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {u : α → E}

theorem power2_finite (hu : AEStronglyMeasurable u μ) :
    power2 μ u ≠ ∞ ↔ MemLp u 2 μ := by
  have e := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp) hu
  norm_num only [ENNReal.toReal_ofNat] at e
  exact lt_top_iff_ne_top.symm.trans e.symm

theorem power2_eq_integral (hu : MemLp u 2 μ) :
    power2 μ u = ENNReal.ofReal (∫ x, ‖u x‖^2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    (ae_of_all _ fun x => sq_nonneg _)]
  simp [power2,ENNReal.ofReal_pow (norm_nonneg _)]

theorem power2_complexify (μ : Measure (Space d)) (u : Space d → ℝ) :
    power2 μ (complexify u) = moment μ 2 u := by
  refine lintegral_congr fun x => ?_
  simp only [complexify,← ofReal_norm,Complex.norm_real]

theorem cConv_real (μ : Measure (Space d)) (F k : Space d → ℝ) :
    cConv μ (complexify F) (complexify k) = complexify (spConv k μ F) := by
  ext1 w
  simp only [cConv,complexify,spConv,← Complex.ofReal_mul,integral_complex_ofReal]

variable {κ f : Space d → ℝ} {h : Space d → ℂ}

/-- For real integrands the absolute power in the notes is the norm square. -/
theorem real_spectral_energy (a : SpectralPair κ h)
    {μ : Measure (Space d)} [SFinite μ] {F : Space d → ℝ}
    (hF : Rapid μ (complexify F)) :
    moment volume 2 (spConv κ μ F) =
      power2 volume (fun ξ => massFT μ (complexify F) ξ * h ξ) := by
  rw [← power2_complexify,← cConv_real]
  exact (a.eq.conv a.kernel.ofReal a.symbol hF).energy

theorem cov_sq (A : A1 κ h f) (φ : 𝓢(Space d,ℂ)) :
    (∫ x, conj (φ x) * cConv volume φ (complexify f) x) =
      ((∫ ξ, ‖𝓕 φ ξ * h ξ‖^2 : ℝ) : ℂ) := by
  rw [covariance_schwartz A,← integral_complex_ofReal]
  simp only [Complex.conj_mul',Complex.ofReal_pow]

theorem schwartz_cov_energy (A : A1 κ h f) (φ : 𝓢(Space d,ℂ)) :
    power2 volume (cConv volume φ (complexify κ)) =
      ENNReal.ofReal (∫ x, conj (φ x) * cConv volume φ (complexify f) x).re := by
  obtain ⟨_,hg,_⟩ := schwartzConvolution A.a A.b φ
  rw [(A.a.test φ).energy,power2_eq_integral hg,cov_sq A,Complex.ofReal_re]

end BJ2026
