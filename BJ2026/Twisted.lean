module

public import BJ2026.RandomFourier

/-!
# Theorem 3.2. Energy of the deterministic and modulated transforms

The two measures in the spectral convolution are integrated separately.
This also covers the zero kernel and zero spectral measure.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
    {g : Space d → ℝ} {τ μ : Measure (Space d)}

variable {κ : Space d → ℝ} {h : Space d → ℂ}

def measureFT (μ : Measure (Space d)) := massFT μ (fun _ => 1)

def spectralPower (μ : Measure (Space d)) (h : Space d → ℂ) :=
  power2 volume (fun ξ => measureFT μ ξ * h ξ)

def twistedPower (μ : Measure (Space d)) (h : Space d → ℂ) (τ : Measure (Space d)) :=
  ∫⁻ ξ, power2 τ (fun ζ => measureFT μ (ξ+ζ)) * ‖h ξ‖ₑ ^ (2:ℝ)

theorem measureFT_meas [SFinite μ] : Measurable (measureFT μ) :=
  massFT_meas measurable_const

theorem spectralPower_eq (μ : Measure (Space d)) (h : Space d → ℂ) :
    spectralPower μ h = ∫⁻ ξ, ‖measureFT μ ξ‖ₑ ^ (2:ℝ) * ‖h ξ‖ₑ ^ (2:ℝ) := by
  simp only [spectralPower,power2,eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]

theorem spatial_power [SFinite μ] (b : RapidMeasure μ) (hk : SpectralPair κ h)
    (hp : ∀ x, 0 ≤ κ x) :
    (∫⁻ w, (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ)) = spectralPower μ h := by
  have hb : Rapid μ (complexify (fun _ => 1)) := by
    unfold complexify
    simpa only [Complex.ofReal_one] using (show Rapid μ (fun _ => 1) from b)
  have e := real_spectral_energy hk hb
  unfold complexify spConv at e
  simp only [Complex.ofReal_one,one_mul] at e
  refine Eq.trans ?_ e
  apply lintegral_congr_ae
  filter_upwards [cConv_ae hb hk.kernel.ofReal] with w hw
  have hi : Integrable (fun y => κ (w-y)) μ := by
    apply (integrable_norm_iff ((hk.kernel.1.comp (measurable_const.sub
      measurable_id)).aestronglyMeasurable)).mp
    simpa [complexify] using hw.norm
  change (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ) = ‖∫ y, κ (w-y) ∂μ‖ₑ ^ (2:ℝ)
  rw [Real.eNorm_of_nonneg (integral_nonneg fun _ => hp _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => hp _)]
  simp only [Real.eNorm_of_nonneg (hp _)]

theorem kPower_spectral {S : Kernel ℝ (Space d)} [IsSFiniteKernel S] {s : ℝ}
    (b : RapidMeasure (S s)) (hk : SpectralPair κ h) (hp : ∀ x, 0 ≤ κ x) :
    kPower S κ 2 s = spectralPower (S s) h := spatial_power b hk hp

/-- The twisted isometry before integration in time. -/
theorem twisted_isometry [IsFiniteMeasure P] [IsFiniteMeasure τ]
    (a : Stationary P Z g) (b : RapidMeasure μ) (c : Spectrum g τ) (hk : SpectralPair κ h) :
    (∫⁻ ω, moment volume 2 (spConv κ μ (fun y => Z y ω)) ∂P) = twistedPower μ h τ := by
  let _ := b.finite
  rw [a.spatial b hk]
  refine lintegral_congr fun ξ => ?_
  exact congrArg (· * ‖h ξ‖ₑ ^ (2:ℝ)) (frequency_energy μ a c ξ)

end BJ2026
